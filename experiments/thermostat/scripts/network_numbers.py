"""Numbers of the figure "A network" from the runs of `network_runs.py`.

`network.py` draws the figure from these numbers and writes them into the file
`numbers/network.tex`. Every estimate is a mean over independent chains with
its standard error.
"""

from __future__ import annotations

import pathlib
from typing import Any, NamedTuple

import numpy as np
from rtsampler import diagnostics

import network_common

DATA = pathlib.Path(__file__).resolve().parent.parent / "data"
SAMPLERS = ("ours", "mccadl", "sgnht", "undamped")
# Widths of the hidden layers, with the endings of the names of their macros.
WIDTHS = {100: "", 300: "Large"}
# The timing also covers a network with a million weights.
TIMED_WIDTHS = WIDTHS | {1000: "Huge"}
N_NOISY = 32


class Estimate(NamedTuple):
    """A mean over chains and its standard error."""

    value: float
    error: float

    def __str__(self) -> str:
        """Write the error of the last digit in brackets, such as 1.007(4)."""
        if not self.error > 0:
            return f"{self.value:.3g}"
        digits = -int(np.floor(np.log10(self.error)))
        if round(self.error * 10**digits) == 10:
            digits -= 1
        digits = max(0, digits)
        return f"{self.value:.{digits}f}({round(self.error * 10**digits)})"


def over_chains(values: np.ndarray) -> Estimate:
    """Average numbers of independent chains, shape (C,)."""
    values = np.asarray(values, dtype=float)
    error = values.std(ddof=1) / np.sqrt(values.size)
    return Estimate(float(values.mean()), float(error))


def load(width: int, name: str) -> dict[str, np.ndarray]:
    """Read the file of a run."""
    with np.load(DATA / f"network_w{width}_{name}.npz") as file:
        return {key: file[key] for key in file.files}


def halves(blocks: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    """Average the two halves of the blocks of each chain, axis 1."""
    blocks = np.asarray(blocks, dtype=float)
    middle = blocks.shape[1] // 2
    return blocks[:, :middle].mean(1), blocks[:, middle:].mean(1)


def extremes(per_chain: np.ndarray) -> str:
    """Write the smallest and the largest mean over chains, shape (C, n)."""
    means = np.asarray(per_chain, dtype=float).mean(0)
    return f"{means.min():.2f} to {means.max():.2f}"


class Reference(NamedTuple):
    """The runs with full gradients.

    Attributes:
        chains: Mean probabilities of each chain, shape (4, 360, 10).
        probability: Their mean, shape (360, 10).
        distance: Total variation distance between one chain and the mean of
            the other three.
        halves: The same between the means of two pairs of chains.
        table: Further numbers for the report.
    """

    chains: np.ndarray
    probability: np.ndarray
    distance: Estimate
    halves: float
    table: dict[str, Any]


def read_reference(width: int, labels: np.ndarray) -> Reference:
    """Join the four chains of the reference and compare them."""
    runs = [load(width, f"reference{chain}") for chain in range(4)]
    joined = {
        name: np.stack([run[name] for run in runs]).astype(float)
        for name in ("probability", "misfit", "size", "identity")
    }
    blocks = joined["probability"]
    chains = blocks.mean(1)
    pooled = chains.mean(0)
    others = (4 * pooled - chains) / 3
    rhat = diagnostics.split_rhat(blocks.reshape(*blocks.shape[:2], -1))
    identity = joined["identity"].mean(1)
    table = {
        "misfit": over_chains(joined["misfit"].mean(1)),
        "size": over_chains(joined["size"].mean(1)),
        "rhat misfit": float(diagnostics.split_rhat(joined["misfit"])),
        "rhat size": float(diagnostics.split_rhat(joined["size"])),
        "rhat probability, 99 percent": float(np.nanquantile(rhat, 0.99)),
        "identity noisy": over_chains(identity[:, :N_NOISY].mean(1)),
        "identity random": over_chains(identity[:, N_NOISY:].mean(1)),
        "identity range": extremes(identity[:, :N_NOISY]),
        "agreement": over_chains(network_common.agreement(chains, others)),
        "log score": over_chains(network_common.log_score(chains, labels)),
        "calibration": network_common.calibration_error(pooled, labels),
        "accuracy": float(network_common.accuracy(pooled, labels)),
        "acceptance": float(np.mean([run["acceptance"] for run in runs])),
        "passes": float(np.mean([run["passes"] for run in runs])),
        "seconds": float(np.sum([run["seconds"] for run in runs])),
    }
    between = network_common.total_variation(chains, others)
    pairs = chains[:2].mean(0), chains[2:].mean(0)
    distance = float(network_common.total_variation(*pairs))
    return Reference(chains, pooled, over_chains(between), distance, table)


def distance_of_noise(*groups: np.ndarray) -> float:
    """Return the distance that two unbiased pooled means would have.

    The differences of two means are taken as normal, with the variances that
    follow from the scatter of the chains.

    Args:
        *groups: Mean probabilities of the chains of two samplers, each with
            the shape (C, 360, 10).
    """
    variance = sum(group.var(0, ddof=1) / len(group) for group in groups)
    return float(np.sqrt(2 / np.pi * variance).sum(-1).mean() / 2)


class Outcome(NamedTuple):
    """What a mini-batch sampler did on one network.

    Temperatures and the identity are averages over the second half of the run.

    Attributes:
        noisy: Temperature along the noise.
        average: Temperature over all directions, |v|^2 / D.
        identity: Mean of (w . x)(w . grad L) over the 32 noisy directions.
        budgets: Passes over the data since the common start, shape (K,).
        distances: Total variation distance of each chain, shape (C, K).
        table: Further numbers for the report.
    """

    noisy: Estimate
    average: Estimate
    identity: Estimate
    budgets: np.ndarray
    distances: np.ndarray
    table: dict[str, Any]


def read_sampler(
    width: int, name: str, reference: Reference, labels: np.ndarray
) -> Outcome:
    """Compare a mini-batch sampler with the reference and the known answers."""
    run = load(width, name)
    probability = run["probability"].astype(float)
    last = probability[:, -1]
    pooled = last.mean(0)
    truth = reference.probability
    variation = network_common.total_variation
    identity = halves(run["identity"])[1]
    kinetic = halves(run["kinetic"])[1]
    calibration = [network_common.calibration_error(p, labels) for p in last]
    table = {
        "identity random": over_chains(identity[:, N_NOISY:].mean(1)),
        "identity range": extremes(identity[:, :N_NOISY]),
        "kinetic noisy": over_chains(kinetic[:, :N_NOISY].mean(1)),
        "kinetic random": over_chains(kinetic[:, N_NOISY:].mean(1)),
        "misfit": over_chains(halves(run["misfit"])[1]),
        "size": over_chains(halves(run["size"])[1]),
        "distance pooled": float(variation(pooled, truth)),
        "distance from noise": distance_of_noise(last, reference.chains),
        "agreement": over_chains(network_common.agreement(last, truth)),
        "log score": over_chains(network_common.log_score(last, labels)),
        "calibration": over_chains(np.array(calibration)),
        "accuracy pooled": float(network_common.accuracy(pooled, labels)),
        "diverged": int(run["diverged"].sum()),
        "seconds": float(run["seconds"]),
    }
    return Outcome(
        over_chains(halves(run["thermometer"])[1]),
        over_chains(halves(run["average"])[1]),
        over_chains(identity[:, :N_NOISY].mean(1)),
        run["budgets"],
        variation(probability, truth),
        table,
    )


def excess_limit(warm_up: dict[str, np.ndarray]) -> float:
    """Return the largest mean excess that `directional.run` accepts."""
    turn = float(warm_up["friction"] * warm_up["step_size"]) / 2
    return 4 / 3 * 0.41 * float(np.tanh(turn))


def read_start(width: int, reference: Reference) -> dict[str, Any]:
    """Collect how the common start and the step size were found.

    The misfit is the loss without the prior, and the size is |x|^2 / D.
    """
    first, second = load(width, "first"), load(width, "second")
    settle, ours = load(width, "settle"), load(width, "ours")
    table: dict[str, Any] = {}
    for name in ("misfit", "size"):
        stages = {
            "after the descent": first[name][0],
            "after the default warm-up": first[name][1],
            "long run, first half": halves(settle[name])[0],
            "long run, second half": halves(settle[name])[1],
            "after the second warm-up": second[name][1],
            "ours, first half": halves(ours[name])[0],
            "ours, second half": halves(ours[name])[1],
        }
        table |= {f"{name} {k}": over_chains(v) for k, v in stages.items()}
        table[f"{name} of the reference"] = reference.table[name]
    for name, warm_up, run in (("long", first, settle), ("ours", second, ours)):
        table[f"step, {name}"] = float(warm_up["step_size"])
        table[f"step limited by, {name}"] = str(warm_up["limit"])
        table[f"passes of the warm-up, {name}"] = float(warm_up["passes"])
        table[f"excess, {name}"] = over_chains(run["excess"].mean(1))
        table[f"excess allowed, {name}"] = excess_limit(warm_up)
        table[f"passes of the run, {name}"] = float(run["budgets"][-1])
    table["thermometer, long"] = over_chains(halves(settle["thermometer"])[1])
    distances = network_common.total_variation(
        settle["probability"][:, -1].astype(float), reference.probability
    )
    table["distance, long"] = over_chains(distances)
    return table


class Network(NamedTuple):
    """All results for one width of the hidden layers."""

    reference: Reference
    outcomes: dict[str, Outcome]
    start: dict[str, Any]


def read_network(width: int) -> Network:
    """Read all runs of a network."""
    labels = network_common.digits().test_labels
    reference = read_reference(width, labels)
    outcomes = {
        name: read_sampler(width, name, reference, labels) for name in SAMPLERS
    }
    return Network(reference, outcomes, read_start(width, reference))


def time_ratios(timing: dict[str, np.ndarray]) -> np.ndarray:
    """Return median times over those of the plain step.

    Returns:
        Shape (counts of chains, widths, batch sizes, 3, 1 + 200). The axis of
        length 3 holds our step, our step without the thermometer, and the
        Langevin step that remains if the friction for the noise is left out,
        too. On the last axis the first entry uses all repeats, and the others
        use 200 random samples of the repeats.
    """
    n_repeats = timing["seconds"].shape[-1]
    chosen = np.random.default_rng(0).integers(n_repeats, size=(201, n_repeats))
    chosen[0] = np.arange(n_repeats)
    medians = np.median(timing["seconds"][..., chosen], axis=-1)
    return medians[..., :-1, :] / medians[..., -1:, :]


def from_samples(values: np.ndarray) -> Estimate:
    """Take the first number and the scatter of the others as its error."""
    return Estimate(float(values[0]), float(values[1:].std()))


def with_commas(number: float) -> str:
    """Write a whole number for LaTeX with commas, such as 17{,}610."""
    return f"{round(number):,}".replace(",", "{,}")


def two_digits(value: float) -> str:
    """Write a number below 1 with two significant digits, such as 0.0014."""
    return f"{value:.{1 - int(np.floor(np.log10(value)))}f}"


def sampler_macros(outcomes: dict[str, Outcome]) -> dict[str, Any]:
    """Name the numbers of the mini-batch samplers on one network."""
    rows: dict[str, Any] = {}
    for name, outcome in outcomes.items():
        tail = name.capitalize()
        rows |= {
            f"NoisyTemperature{tail}": outcome.noisy,
            f"MeanTemperature{tail}": outcome.average,
            f"Identity{tail}": outcome.identity,
            f"Distance{tail}": over_chains(outcome.distances[:, -1]),
            f"Score{tail}": outcome.table["log score"],
            f"Calibration{tail}": outcome.table["calibration"],
            f"Misfit{tail}": outcome.table["misfit"],
            f"Size{tail}": outcome.table["size"],
            f"Pooled{tail}": two_digits(outcome.table["distance pooled"]),
            f"Chance{tail}": two_digits(outcome.table["distance from noise"]),
        }
    return rows


def network_macros(width: int, network: Network) -> dict[str, Any]:
    """Name the numbers of one network that the text uses."""
    reference, outcomes, start = network
    data = network_common.digits()
    before = ("warm-up, long", "run, long", "warm-up, ours")
    # Distances of our chains after as many passes as the run that starts
    # directly after the first warm-up.
    ours, passes = outcomes["ours"], start["passes of the run, long"]
    later = [np.interp(passes, ours.budgets, one) for one in ours.distances]
    rows: dict[str, Any] = {
        "Dim": with_commas(load(width, "typical")["position"].size),
        "Train": with_commas(data.train_labels.size),
        "Test": with_commas(data.test_labels.size),
        "Step": f"{start['step, ours']:.4f}",
        "StepLimit": start["step limited by, ours"],
        "StepDefault": f"{start['step, long']:.4f}",
        "StepDefaultLimit": start["step limited by, long"],
        "PassesDefault": with_commas(start["passes of the warm-up, long"]),
        "PassesLong": with_commas(start["passes of the run, long"]),
        "PassesSecond": with_commas(start["passes of the warm-up, ours"]),
        "PassesStart": with_commas(
            sum(start[f"passes of the {k}"] for k in before)
        ),
        "Passes": with_commas(start["passes of the run, ours"]),
        "DistanceReference": reference.distance,
        "DistanceHalves": f"{reference.halves:.4f}",
        "DistanceDirect": start["distance, long"],
        "DistanceLater": over_chains(np.array(later)),
        "ScoreReference": reference.table["log score"],
        "CalibrationReference": f"{reference.table['calibration']:.3f}",
        "AccuracyReference": f"{reference.table['accuracy']:.3f}",
        "AcceptanceReference": f"{reference.table['acceptance']:.2f}",
        "PassesReference": with_commas(reference.table["passes"]),
        "MisfitReference": reference.table["misfit"],
        "SizeReference": reference.table["size"],
    }
    return rows | sampler_macros(outcomes)


def definitions(values: dict[str, Any]) -> str:
    """Define one LaTeX macro per value. Negative numbers get a real minus."""
    lines = []
    for name, value in values.items():
        text = str(value)
        if text.startswith("-"):
            text = f"\\ensuremath{{{text}}}"
        lines.append(f"\\newcommand{{\\{name}}}{{{text}}}\n")
    return "".join(lines)


def timing_macros(width: int, timing: dict[str, np.ndarray]) -> dict[str, Any]:
    """Name the times of a step on one network, for four chains."""
    row = list(timing["widths"]).index(width)
    rows: dict[str, Any] = {"Dim": with_commas(timing["dims"][row])}
    names = {16: "Sixteen", 32: "ThirtyTwo", 64: "SixtyFour"}
    ratios = time_ratios(timing)[-1, row]
    for batch_size, values in zip(timing["batch_sizes"], ratios, strict=True):
        ours, silent, langevin = values
        times = {
            "Time": ours,
            "TimeNoise": langevin,
            # Two parts of our step in percent of a plain step, and the
            # friction in percent of the Langevin step.
            "TimeFriction": 100 * (silent - langevin),
            "TimeThermometer": 100 * (ours - silent),
            "TimeFrictionLangevin": 100 * (silent / langevin - 1),
        }
        size = names[int(batch_size)]
        rows |= {f"{k}{size}": from_samples(v) for k, v in times.items()}
    return rows


def write_macros(
    networks: dict[int, Network],
    timing: dict[str, np.ndarray],
    file: pathlib.Path,
) -> None:
    """Write the numbers of the text as LaTeX macros."""
    found: dict[str, Any] = {}
    for width, tail in TIMED_WIDTHS.items():
        rows = timing_macros(width, timing)
        if width in networks:
            rows = network_macros(width, networks[width]) | rows
        found |= {f"Network{k}{tail}": v for k, v in rows.items()}
    file.write_text(definitions(found), encoding="utf-8")


def shown(value: Any) -> str:
    """Write a number of the tables."""
    return str(value) if isinstance(value, Estimate | str) else f"{value:.4g}"


def show(width: int, network: Network) -> None:
    """Print all numbers of a network."""
    reference, outcomes, start = network
    print(f"width {width}, reference")
    print(f"  distance of one chain to the others: {reference.distance}")
    print(f"  distance between two pairs of chains: {reference.halves:.4f}")
    for key, value in reference.table.items():
        print(f"  {key}: {shown(value)}")
    print(f"width {width}, start")
    for key, value in start.items():
        print(f"  {key}: {shown(value)}")
    for name, outcome in outcomes.items():
        print(f"width {width}, {name}")
        print(f"  temperature along the noise: {outcome.noisy}")
        print(f"  temperature over all directions: {outcome.average}")
        print(f"  identity along the noise: {outcome.identity}")
        print(f"  distance: {over_chains(outcome.distances[:, -1])}")
        for key, value in outcome.table.items():
            print(f"  {key}: {shown(value)}")
