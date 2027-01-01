import RTS.Paper.Thermostat.Algorithm
import RTS.Paper.Thermostat.OneFriction
import RTS.Paper.Thermostat.Refresh
import RTS.Paper.Thermostat.Halves
import RTS.Paper.Thermostat.SkewedErrors
import RTS.Paper.Thermostat.Table
import RTS.Paper.Thermostat.Bias
import RTS.Paper.Thermostat.Epochs
import RTS.Paper.Thermostat.StepRule
import RTS.Paper.Thermostat.AutomaticStep
import RTS.Paper.Thermostat.ManyData
import RTS.Paper.Thermostat.Price
import RTS.Paper.Thermostat.Cost
import RTS.Paper.Thermostat.Coefficient
import RTS.Paper.Thermostat.OneParameter

/-!
# The statements of "A Directional Thermostat for Mini-Batch Posterior Sampling"

Each file contains the text of a statement of the paper, the same statement in Lean, and a list of all differences between the two. The proofs refer
to the archive in the other folders of `RTS`. A reader who wants to know what has been proved needs only these files and the definitions they name.

| Statement of the paper | File | Theorem |
|---|---|---|
| Algorithm 1 | `Algorithm.lean` | `step`, `kick`, `damping`, `cut` (definitions) |
| Proposition 1, one friction | `OneFriction.lean` | `one_friction_posterior`, `one_friction` (last sentence) |
| Proposition 2, noise as a refresh | `Refresh.lean` | `refresh` |
| Proposition 3, two halves | `Halves.lean` | `halves`, `halves_of_batch` |
| Text of `sec:algorithm`, eigenvalues of the damping matrix | `Halves.lean` | `friction_eigenvalues` |
| Text of `sec:thermostat`, mean of the kick | `SkewedErrors.lean` | `kick_mean`, `positions_mean` |
| Theorem 4, second-order bias, with Table 1 | `Bias.lean`, `Table.lean` | `bias_linear` and six more, one for each row |
| Proposition 5, shuffled epochs, parts (i) and (ii) | `Epochs.lean` | `plain_kick`, `friction_shuffled`, `friction_shuffled_normal` |
| Proposition 5, part (iii) | `Epochs.lean` | `shuffled_heat`, `shuffled_heat_limit`, `shuffled_heat_axis`, `shuffled_heat_axis_limit` |
| Proposition 5, independent batches with the undamped kick | `Epochs.lean` | `plain_independent`, `plain_independent_normal` |
| Theorem 6, step rule | `StepRule.lean` | `step_rule_separate`, `step_rule` (weaker conditions) |
| Theorem 7, automatic step, with Algorithm 2 | `AutomaticStep.lean` | `automatic_step`, `automaticStep` (definition) |
| Theorem 8, many data | `ManyData.lean` | `many_data` |
| Theorem 9, lower bound for the cost | `Price.lean` | `price` |
| Theorem 10, cost of the thermostat | `Cost.lean` | `cost_normal`, `cost_many_data` |
| Theorem 11, coefficient of the bias | `Coefficient.lean` | `bias_coefficient` |

These statements belong to the Online Supplement. The table gives their labels in the sources, because the numbers can change.

| Statement of the Online Supplement | Label | File | Theorem |
|---|---|---|---|
| Mean of the product of the estimate and the noise | `prop:s-skewed`(i) | `SkewedErrors.lean` | `skewed_product` |
| Size of the bias | `eq:size` in `thm:s-size`(ii) | `OneParameter.lean` | `bias_size` |
| One parameter among many | `prop:many` | `OneParameter.lean` | `one_parameter` |

The files `NormalPosterior`, `Calibration`, `ScalarFrictionLimit`, `Posterior`, `StationaryLaw`, `SmoothPosterior`, `EpochChain` and
`EpochHeat` contain definitions that the statements use, and the proofs that these definitions agree with those of the archive. The files
`Lemmas`, `AnyErrors`, `MeanEigenvalues`, `NormalMoments` and `SafeForms` contain lemmas for the proofs.
-/
