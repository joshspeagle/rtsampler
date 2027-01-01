import RTS.Dynamics.ProductTargets.CoordinateMeans
import RTS.Dynamics.ProductTargets.KickInProductScaling

/-!
# Rules for the mean over the coordinates (paper: `thm:product`)

The mean `avg` of `KickStep` is linear and monotone.
-/

open Real Finset

namespace RTS.Coarse

open LeapMap KickStep

variable {L s s1 s2 s3 : ℝ → ℝ} {M : ℝ} {ι : Type*} [Fintype ι]

theorem avg_mono {f g : ι → ℝ} (h : ∀ i, f i ≤ g i) : avg f ≤ avg g := by
  unfold avg; gcongr; exact h _

theorem avg_abs (f : ι → ℝ) : |avg f| ≤ avg fun i => |f i| := by
  unfold avg; rw [abs_div, abs_of_nonneg (Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card ι)]
  gcongr; exact abs_sum_le_sum_abs _ _

theorem avg_sub (f g : ι → ℝ) : avg (fun i => f i - g i) = avg f - avg g := by
  unfold avg; rw [sum_sub_distrib, sub_div]

theorem avg_mul (a : ℝ) (f : ι → ℝ) : avg (fun i => a * f i) = a * avg f := by
  unfold avg; rw [← mul_sum, mul_div_assoc]

theorem avg_nonneg {f : ι → ℝ} (h : ∀ i, 0 ≤ f i) : 0 ≤ avg f := by
  unfold avg; exact div_nonneg (sum_nonneg fun i _ => h i) (Nat.cast_nonneg _)

end RTS.Coarse
