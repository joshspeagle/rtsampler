# SPDX-License-Identifier: MIT
import numpy as np
import pytest
from scipy import signal

from rtsampler import diagnostics


def autoregression(rng, coefficient, n_chains, n_steps):
    """Stationary series with variance 1 and correlations coefficient^k."""
    noise = rng.standard_normal((n_chains, n_steps))
    if np.iscomplexobj(coefficient):
        noise = (noise + 1j * rng.standard_normal(noise.shape)) / np.sqrt(2)
    noise[:, 1:] *= np.sqrt(1 - abs(coefficient) ** 2)
    return signal.lfilter([1.0], [1.0, -coefficient], noise, axis=1)


def two_scales(rng, n_chains, n_steps):
    fast = autoregression(rng, 0.5, n_chains, n_steps)
    slow = autoregression(rng, 0.995, n_chains, n_steps)
    return np.sqrt(0.8) * fast + np.sqrt(0.2) * slow


def oscillation(rng, n_chains, n_steps):
    rotation = 0.99 * np.exp(0.1j)
    series = autoregression(rng, rotation, n_chains, n_steps)
    return np.sqrt(2) * series.real


def known_error(time, n_blocks):
    """Standard error of the estimate if `time` is the exact value."""
    return time * np.sqrt(2 / (n_blocks - 1))


def two_scale_correlations(lags):
    return 0.8 * 0.5**lags + 0.2 * 0.995**lags


def oscillating_correlations(lags):
    return 0.99**lags * np.cos(0.1 * lags)


SERIES = [
    (two_scales, two_scale_correlations, 82.2),
    (oscillation, oscillating_correlations, 1.9916),
]


@pytest.mark.parametrize(("series", "correlations", "exact"), SERIES)
def test_time_is_within_three_errors_of_the_exact_value(
    series, correlations, exact
):
    draws = series(np.random.default_rng(1), 8, 50_000)
    result = diagnostics.autocorrelation_time(draws)
    assert 1 + 2 * correlations(np.arange(1, 20_000)).sum() == pytest.approx(
        exact, abs=1e-3
    )
    assert result.enough
    assert abs(result.time - exact) < 3 * known_error(exact, 128)
    assert result.error == pytest.approx(known_error(result.time, 128))


@pytest.mark.parametrize(("series", "correlations", "exact"), SERIES)
def test_mean_estimate_equals_the_exact_variance_of_block_means(
    series, correlations, exact
):
    draws = series(np.random.default_rng(2), 400, 50_000)
    result = diagnostics.autocorrelation_time(draws)
    length = result.block_length
    lags = np.arange(1, length)
    expected = 1 + 2 * ((1 - lags / length) * correlations(lags)).sum()
    assert length == 3125
    assert abs(result.time - expected) < 4 * known_error(expected, 6400)


def test_time_equals_the_definition_written_as_loops():
    draws = np.random.default_rng(3).standard_normal((2, 323, 3))
    draws[..., 1] = signal.lfilter([1.0, -0.4], [1.0], draws[..., 1])
    draws[..., 2] = draws[..., 2].cumsum(1)
    draws[:, :3] += 9  # These steps do not fit into 8 blocks of 40.
    result = diagnostics.autocorrelation_time(draws, blocks_per_chain=8)
    for quantity in range(2):
        used = [list(chain[3:, quantity]) for chain in draws]
        mean = sum(map(sum, used)) / 640
        spread = total = 0.0
        for chain in used:
            spread += sum((value - mean) ** 2 for value in chain) / 640
            for start in range(0, 320, 40):
                total += (sum(chain[start : start + 40]) / 40 - mean) ** 2
        time = 40 * total / 15 / spread
        assert result.time[quantity] == pytest.approx(time, rel=1e-12)
    np.testing.assert_array_equal(result.enough, [True, True, False])
    assert np.isnan(result.time[2])


def test_antithetic_draws_have_a_time_below_one():
    draws = autoregression(np.random.default_rng(5), -0.5, 8, 20_000)
    result = diagnostics.autocorrelation_time(draws)
    assert abs(result.time - 1 / 3) < 3 * known_error(1 / 3, 128)
    assert diagnostics.effective_size(draws) == 160_000 / result.time


def test_short_runs_and_separate_chains_give_no_number():
    rng = np.random.default_rng(6)
    slow = autoregression(rng, 0.999, 4, 5_000)
    apart = rng.standard_normal((4, 5_000)) + 3 * np.arange(4)[:, None]
    stuck = np.ones((4, 5_000))
    fine = rng.standard_normal((4, 5_000))
    draws = np.stack([slow, apart, stuck, fine], axis=-1)
    result = diagnostics.autocorrelation_time(draws)
    np.testing.assert_array_equal(result.enough, [False, False, False, True])
    np.testing.assert_array_equal(np.isnan(result.time), ~result.enough)
    size = diagnostics.effective_size(draws)
    np.testing.assert_array_equal(np.isnan(size), ~result.enough)


def test_split_rhat_equals_the_closed_form():
    wave = np.random.default_rng(7).standard_normal(50)
    wave = (wave - wave.mean()) / wave.std(ddof=1)
    offsets = np.array([[0.0, 1.0], [-0.5, 0.3], [0.2, 0.7]])
    draws = (offsets[:, :, None] + 2 * wave).reshape(3, 100)
    expected = np.sqrt(49 / 50 + offsets.var(ddof=1) / 4)
    assert diagnostics.split_rhat(draws) == pytest.approx(expected, rel=1e-13)
    longer = np.concatenate([np.full((3, 1), 1e6), draws], axis=1)
    assert diagnostics.split_rhat(longer) == pytest.approx(expected, rel=1e-13)


def test_split_rhat_sees_a_drift_that_all_chains_share():
    draws = np.random.default_rng(8).standard_normal((4, 1_000))
    assert diagnostics.split_rhat(draws) < 1.01
    draws[:, 500:] += 1
    assert diagnostics.split_rhat(draws) > 1.1


def test_summary_reports_errors_sizes_and_costs():
    rng = np.random.default_rng(9)
    draws = np.stack(
        [
            2 + 3 * autoregression(rng, 0.9, 8, 40_000),
            rng.standard_normal((8, 40_000)),
        ],
        axis=-1,
    )
    result = diagnostics.summary(draws, cost=1e6, names=["slope", "offset"])
    times = diagnostics.autocorrelation_time(draws)
    np.testing.assert_array_equal(result.time, times.time)
    np.testing.assert_allclose(result.size, 320_000 / times.time)
    np.testing.assert_allclose(result.cost, 1e6 * times.time / 320_000)
    np.testing.assert_allclose(
        result.error, draws.std((0, 1)) * np.sqrt(times.time / 320_000)
    )
    assert (abs(result.mean - [2, 0]) < 4 * result.error).all()
    assert abs(result.time[0] - 19) < 3 * known_error(19, 128)
    assert not result.diverged.any()
    text = str(result)
    assert "slope" in text and "offset" in text
    assert "Not enough" not in text


def test_summary_names_diverged_chains_and_short_runs():
    draws = np.random.default_rng(10).standard_normal((4, 1_000, 30))
    draws[..., 7] = draws[..., 7].cumsum(1)
    text = str(diagnostics.summary(draws))
    assert "Not enough data for tau of 1 quantities" in text
    assert "The 20 slowest of 30 quantities" in text
    assert "x[7]" in text.splitlines()[1]
    draws[2, 900:, 3] = np.inf
    result = diagnostics.summary(draws)
    np.testing.assert_array_equal(result.diverged, [0, 0, 1, 0])
    assert "not finite: [2]" in str(result)


@pytest.mark.parametrize(
    ("call", "message"),
    [
        (lambda: diagnostics.autocorrelation_time(np.ones(50)), "shape"),
        (lambda: diagnostics.autocorrelation_time(np.ones((2, 9))), "16 steps"),
        (
            lambda: diagnostics.autocorrelation_time(np.ones((1, 9)), 1),
            "blocks_per_chain",
        ),
        (
            lambda: diagnostics.autocorrelation_time(np.ones((3, 9)), 0),
            "blocks_per_chain",
        ),
        (lambda: diagnostics.split_rhat(np.ones((2, 3))), "4 steps"),
        (
            lambda: diagnostics.summary(np.ones((2, 20, 3)), names=["a"]),
            "names",
        ),
    ],
)
def test_wrong_arguments_raise_an_error_that_names_them(call, message):
    with pytest.raises(ValueError, match=message):
        call()


# --- Verdicts ----------------------------------------------------------------


def verdicts(draws):
    return {item.name: item.passed for item in diagnostics.check_draws(draws)}


def test_checks_of_draws_find_each_problem():
    draws = autoregression(np.random.default_rng(20), 0.5, 4, 8_000)
    healthy = {
        "finite draws": True,
        "split R-hat": True,
        "effective size": True,
    }
    assert verdicts(draws) == healthy

    shifted = draws + np.array([0.0, 0.0, 0.0, 0.5])[:, None]
    # Chains that disagree also count as too little data.
    assert verdicts(shifted) == {
        "finite draws": True,
        "split R-hat": False,
        "effective size": False,
    }

    # The blocks of 800 / 16 draws are shorter than 20 times 3.
    assert verdicts(draws[:, :800])["effective size"] is False
    # Version 0.2.0 raised an error for fewer than 16 values per chain.
    assert verdicts(draws[:, :15]) == {
        "finite draws": True,
        "effective size": False,
    }
    short = diagnostics.check_draws(draws[:, :15])[1]
    assert short.value == "too short, 15 values per chain"
    assert "about 320 independent ones per chain" in short.advice

    broken = draws.copy()
    broken[1, -1] = np.nan
    assert verdicts(broken)["finite draws"] is False


def test_advice_for_a_short_run_names_the_factor_that_is_missing():
    """The blocks have to be 20 autocorrelation times long."""
    draws = autoregression(np.random.default_rng(22), 0.9, 4, 1_600)
    draws = np.stack([draws, draws**2, np.sign(draws)], axis=-1)
    blocks = draws.reshape(4, 16, 100, 3)
    times = 100 * blocks.mean(2).reshape(64, 3).var(0, ddof=1)
    times /= draws.reshape(-1, 3).var(0)
    factor = int(np.ceil(20 * times.max() / 100))
    assert factor > 2
    finding = diagnostics.check_draws(draws)[2]
    assert (finding.name, finding.passed) == ("effective size", False)
    assert f"at least {factor} times as many steps (n_steps)" in finding.advice


def test_quantities_that_never_change_do_not_hide_the_others():
    """Version 0.2.0 printed an R-hat of nan and the advice to run longer."""
    draws = autoregression(np.random.default_rng(23), 0.5, 4, 8_000)
    zeros = np.zeros_like(draws)
    both = {"never": zeros, "value": draws}
    findings = {item.name: item for item in diagnostics.check_draws(both)}
    constant = findings.pop("constant draws")
    assert constant.value == "1 of 2 quantities"
    assert (constant.passed, constant.is_clear) == (True, False)
    assert list(findings.values()) == diagnostics.check_draws(draws)
    stuck = diagnostics.check_draws(zeros)
    assert [item.name for item in stuck] == ["finite draws", "constant draws"]
    assert not stuck[1].passed


def test_checks_accept_a_pytree_of_draws():
    rng = np.random.default_rng(21)
    parts = [autoregression(rng, 0.5, 4, 4_000) for _ in range(7)]
    matrix = np.stack(parts[1:], axis=2).reshape(4, 4_000, 2, 3)
    nested = {"level": parts[0], "matrix": matrix}
    flat = np.stack(parts, axis=2)
    assert diagnostics.check_draws(nested) == diagnostics.check_draws(flat)
    assert not diagnostics.check_draws(())


def test_report_ends_with_a_verdict_and_the_advice():
    good = diagnostics.Finding("heat", "1.0", True, "unused advice")
    bad = diagnostics.Finding("size", "7", False, "Use more data.")
    lines = diagnostics.report("Title", [("step", "0.1")], [good]).split("\n")
    assert [line.split() for line in lines[:3]] == [
        ["Title"],
        ["step", "0.1"],
        ["heat", "1.0", "ok"],
    ]
    assert lines[3:] == ["All checks were passed."]
    lines = diagnostics.report("Title", [], [good, bad]).split("\n")
    assert lines[2].split() == ["size", "7", "FAILED"]
    assert lines[3:] == ["Do not trust these draws yet.", "- Use more data."]

    vague = diagnostics.Finding("noise", "3", True, "Wait.", is_clear=False)
    lines = diagnostics.report("Title", [], [vague, good]).split("\n")
    assert lines[1].split() == ["noise", "3", "not", "clear"]
    assert lines[3:] == [
        "No check failed, but not all results are clear.",
        "- Wait.",
    ]
    lines = diagnostics.report("Title", [], [vague, bad]).split("\n")
    assert lines[3:] == [
        "Do not trust these draws yet.",
        "- Use more data.",
        "- Wait.",
    ]
