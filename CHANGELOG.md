# Changelog

## 0.2.1

This version repairs the choice of the step of the ray tracer and the start of the thermostat. With the same keys and arguments it gives the same numbers as 0.2.0 up to rounding errors, except where this list says otherwise.

### Different draws

- **Step of the ray tracer.** The third limit of the step is now 2 epsilon_0^(1/2) / omega. Here omega^2 is the largest eigenvalue of the Hessian of the loss at the mode in the new coordinates. The old limit (6 epsilon_0)^(1/2) assumed that all posterior standard deviations are 1 in these coordinates. If the prior determined a direction, variances could be wrong by a factor of two or more although all checks were passed. The pilot run uses the new limit too, so runs with a pilot run give other draws than before.
- **Starts of the ray tracer.** If omega exceeds 4, the chains start closer to the mode, by the factor 4 / omega.
- **Refreshes of the ray tracer.** `raytrace.choose_settings` recommends partial refreshes in every step whenever the friction of the noise is below 1. Before, it recommended full refreshes after a fixed number of steps if this friction was below 0.638. With them a narrow direction can be back at plus or minus its start at every refresh. It then hardly mixes, and the error of the step can be several times larger than expected. You can still write settings with full refreshes by hand.
- **Change to the thermostat.** If the coordinates of the ray tracer do not exist, `raytrace.sample` runs the thermostat with its own descent. Before, the chains started at draws from the prior and could stay far away from the bulk of the posterior.
- **Descent of the thermostat.** If chains get lost in the descent, all chains repeat it with steps of at most the length 0.02. If chains get lost again, there is a warning, and the run fails the new check "descent". `directional.WarmUp` has the new field `n_lost`.

### Speed

- **Thermometer.** The thermostat now computes the reading from products that its step needs anyway, without the means of the two halves of the batch. In a test on one CPU core with a network of 112,810 parameters and batches of 32, a step took 13% to 23% less time. For small models the time is the same.
- **Descent.** A step forms one mean score in place of two, which took less than half of the time in the same test. With an odd batch size `chains.descend` now also uses the last datum.
- Both changes alter the draws of the thermostat by rounding errors. In long runs of a network such errors can grow.

### Fewer errors

- `whitening.whiten` accepts a mode if no component of the score exceeds 0.1 in units of the inverse posterior standard deviation. The old limit was 0.01, which 32-bit numbers do not reach with many data. The error message says how to switch to 64 bits.
- The thermostat accepts a step size of 1 or more. Such a run has no restart rule, and the report says so.
- `print` works for runs with fewer than 16 kept values per chain and reports that they are too short.

### Reports and costs

- The report of the ray tracer gives the error of the step as "at most" omega^2 h^2 / 4.
- The check of the excess noise fails only if the noise is not finite. If its mean is above the limit, the new verdict is "not clear", because the thermostat paper shows that a larger excess can be harmless. The report then says how to repeat the run with half the step. `diagnostics.Finding` has the new field `is_clear`.
- Quantities that never change have a finding of their own, "constant draws". They no longer spoil the checks of the others.
- The advice names arguments and numbers, for example how many times more steps a run needs.
- The cost of the ray tracer contains the products with the Hessian that omega needs. After a change to the thermostat `warm_up.cost` contains both warm-ups.

### Interface

- `core.from_losses` has the argument `prior_loss` for the negative log density of the prior.
- `whitening.largest_curvature` computes omega^2. `raytrace.choose_settings` has the argument `largest_curvature`, and `raytrace.Settings` has a field with this name.
- `directional.run` has the argument `step_factor`. With 0.5 it repeats a run with half the step and without a new warm-up.
- `chains.descend` has the argument `max_length`.
- `core.Batch` no longer has the field `halves`. A batch of your own needs `gram`, `mv` and `rmv`. The mean score is `kicks.mean_score(batch)`.
- `kicks.thermometer` takes the batch and the velocity. The new function `kicks.thermometer_from_products` and `kicks.damping_weights` take the products of the scores with the velocity, `batch.mv(velocity)`.

### Documentation

- The docstrings cite the statements of the two papers by their present titles and say in which units the draws of the models are. The value 3/2, above which the damping lowers the noise, is called the cap as in the thermostat paper. The names `kicks.CUT` and `cut` stay.
- The README explains how to choose the batch size and the number of steps, what to do if a check fails, and when 64 bits are needed.
- `laws.sgnht_variance` uses a shorter formula, which changes its values by rounding errors only.
