import RTS.Paper.RayTracer.Algorithm
import RTS.Paper.RayTracer.Step
import RTS.Paper.RayTracer.WeakNoise
import RTS.Paper.RayTracer.OtherSamplers
import RTS.Paper.RayTracer.StrongNoise
import RTS.Paper.RayTracer.Times
import RTS.Paper.RayTracer.Refreshes
import RTS.Paper.RayTracer.Floor
import RTS.Paper.RayTracer.Temperatures
import RTS.Paper.RayTracer.Collapse
import RTS.Paper.RayTracer.Test
import RTS.Paper.RayTracer.BatchTest
import RTS.Paper.RayTracer.NoiseByPosition
import RTS.Paper.RayTracer.LongRuns
import RTS.Paper.RayTracer.RefreshCorrelations
import RTS.Paper.RayTracer.FullRefreshes
import RTS.Paper.RayTracer.StartAtMode
import RTS.Paper.RayTracer.StepBias

/-!
# The statements of "Why Constant-Speed Samplers Tolerate Gradient Noise, and When They Do Not"

Each file contains the text of a statement of the paper, the same statement in Lean, and a list of all differences between the two. The proofs refer
to the archive in the other folders of `RTS`. A reader who wants to know what has been proved needs only these files, and in each of them only the
first part up to the definitions and the theorem at the end.

| Statement of the paper | File | Theorem |
|---|---|---|
| Algorithm 1 and the equations (2) to (6) | `Algorithm.lean` | `step`, `pass`, `trajectory` (definitions) |
| Proposition 1, one step | `Step.lean` | `one_step` |
| Theorem 2, weak noise | `WeakNoise.lean` | `weak_noise` |
| Proposition 3, other samplers | `OtherSamplers.lean` | `other_samplers` |
| Theorem 4, strong noise | `StrongNoise.lean` | `strong_noise` |
| Proposition 5, variance and autocorrelation times | `Times.lean` | `times` |
| Proposition 6, partial refreshes | `Refreshes.lean` | `refreshes` |
| Theorem 7, a lower bound for the cost | `Floor.lean` | `floor` |
| Proposition 8, temperatures of the coordinates | `Temperatures.lean` | `temperatures` |
| Theorem 9, collapse | `Collapse.lean` | `collapse` |
| Theorem 10, a test with full gradients | `Test.lean` | `test` |
| Proposition 11, a test with batches | `BatchTest.lean` | `batch_test` |
| Proposition 12, noise that depends on the position | `NoiseByPosition.lean` | `noise_by_position` |

These files contain statements of the online appendix. The table gives their labels in the sources, because the numbers can change.

| Statement of the online appendix | Label | File | Theorem |
|---|---|---|---|
| Averages over long runs, for functions with several values | `thm:s-strong`(iii) | `LongRuns.lean` | `long_runs` |
| Autocorrelations at the full refreshes | `thm:s-refreshes`(ii) | `RefreshCorrelations.lean` | `refresh_correlations` |
| Full refreshes | `prop:s-full-refreshes` | `FullRefreshes.lean` | `full_refreshes` |
| A start at the mode | `prop:s-start` | `StartAtMode.lean` | `start_at_mode` |
| Noise levels with a slope | `prop:s-profile` | `NoiseByPosition.lean` | `noise_by_position_general` |
| Bias of the steps for unequal curvatures | `prop:f-unequal-steps` | `StepBias.lean` | `unequal_steps` |

`RefreshUnique.lean` proves a step of `thm:s-refreshes`(ii): the positions at the full refreshes have at most one stationary distribution, and it is invariant
under rotations. `Process.lean` says what the convergence to a process means in Theorem 9 and Proposition 12. The files `Lemmas`, `Endpoints`, `OrbitAttracts`,
`SmallStepLimit`, `CoordinateLimit` and `TimesLimit` contain only steps of proofs.
-/
