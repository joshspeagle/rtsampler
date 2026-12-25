import RTS.HighDim.ExactGradients.RefreshedMapAttraction
import RTS.HighDim.ExactGradients.StatisticConcentration
import RTS.Concentration.LimitMap.UniformDirectionCosine
import RTS.Dynamics.GaussianPlane.RadiusCosineChain

/-!
# The refreshed chain with exact gradients: concentration of the radius (paper: `hyp:L`)

On `N(0, I_D)` a trajectory of `K` DKD steps of arc `h√D` acts on `(|x|²/(D-1), x·u/√(D-1))` exactly by `K` steps of the limit
map `FF h° 0`, with `h° = h √(D/(D-1))` (`red_ray`). The only randomness is the cosine of the refreshed direction with `x`,
which is of order `D^{-1/2}`. The attraction of the refreshed limit map and a drift with an exponential rate proportional to
`D` give the concentration of every stationary law, with a rate that is uniform in the step and the number of steps
(`concentration`).
-/

open MeasureTheory Measure Real ProbabilityTheory Set
open scoped RealInnerProductSpace ENNReal

namespace RTS.RadiusChain

open Sampler RadialChain RadiusStep RadiusMap RadiusAttract RadiusRate RadiusCos RadiusSeries AdaptedDistance

/-! ### Exact scaling -/

theorem FF_measurable (h v : ℝ) : Measurable (FF h v) := by
  have m1 := b1_continuous.measurable
  have m2 := b2_continuous.measurable
  have mx : Measurable (xv h v) := by unfold xv LyapunovStep.rr; fun_prop
  have mZ : Measurable (Zv h v) := by
    unfold Zv LyapunovStep.pp
    have := m1.comp mx
    simp only [Function.comp_def] at this
    fun_prop
  have mK : Measurable (Kv h v) := by
    unfold Kv LyapunovStep.pp
    have := m1.comp mx
    have := m2.comp mx
    simp only [Function.comp_def] at *
    fun_prop
  unfold FF
  fun_prop

theorem G_measurable (h v : ℝ) (K : ℕ) : Measurable (G h v K) := by
  unfold G
  exact measurable_fst.comp (((FF_measurable h v).iterate K).comp (measurable_id.prodMk measurable_const))

/-- One DKD step of the reduced dynamics is the limit map in scaled variables. -/
theorem dkd_scale {s h : ℝ} (hs : 0 < s) (h0 : 0 < h) {z : ℝ × ℝ} (hz : z.2 ^ 2 ≤ z.1) :
    runR (1 / s) (DKD (√s * h)) (s * z.1, √s * z.2) = (s * (FF h 0 z).1, √s * (FF h 0 z).2) := by
  obtain ⟨R, Q⟩ := z
  obtain ⟨w, hw⟩ : ∃ w, w = √s := ⟨_, rfl⟩
  have w0 : 0 < w := by rw [hw]; exact sqrt_pos.mpr hs
  have ws : s = w ^ 2 := by rw [hw, sq_sqrt hs.le]
  have r0 := rr_nonneg (h := h) hz
  have e1 : w ^ 2 * R + 2 * (w * h / 2) * (w * Q) + (w * h / 2) ^ 2 = w ^ 2 * LyapunovStep.rr h R Q := by
    unfold LyapunovStep.rr; ring
  have e2 : w * Q + w * h / 2 = w * LyapunovStep.pp h Q := by unfold LyapunovStep.pp; ring
  have key : (w * LyapunovStep.pp h Q * cosh (w * h * (1 / w ^ 2) * √(w ^ 2 * LyapunovStep.rr h R Q)) -
      √(w ^ 2 * LyapunovStep.rr h R Q) * sinh (w * h * (1 / w ^ 2) * √(w ^ 2 * LyapunovStep.rr h R Q))) /
      (cosh (w * h * (1 / w ^ 2) * √(w ^ 2 * LyapunovStep.rr h R Q)) - w * LyapunovStep.pp h Q
          / √(w ^ 2 * LyapunovStep.rr h R Q) *
        sinh (w * h * (1 / w ^ 2) * √(w ^ 2 * LyapunovStep.rr h R Q))) = w * LyapunovStep.ee h (0 * h ^ 2) R Q := by
    have q1 : √(w ^ 2 * LyapunovStep.rr h R Q) = w * √(LyapunovStep.rr h R Q) := by
      rw [sqrt_mul (sq_nonneg w), sqrt_sq w0.le]
    have q2 : w * h * (1 / w ^ 2) * (w * √(LyapunovStep.rr h R Q)) = h * √(LyapunovStep.rr h R Q) := by field_simp
    rw [q1, q2]
    have sub := LyapunovStep.rr_sub h R Q
    rcases r0.eq_or_lt with r | r
    · have p1 : LyapunovStep.pp h Q = 0 := by
        have hz : Q ^ 2 ≤ R := hz
        have r : 0 = LyapunovStep.rr h R Q := r
        nlinarith [sq_nonneg (LyapunovStep.pp h Q)]
      have := ee_eq h0 le_rfl hz
      simp only at this r
      rw [this, ← r, p1, Kv]
      have m1 : R - Q ^ 2 = 0 := by rw [← sub, ← r, p1]; ring
      simp [m1]
    · simp only at r
      have t0 : 0 < √(LyapunovStep.rr h R Q) := sqrt_pos.mpr r
      have hZ := Zv_pos (h := h) (v := 0) le_rfl hz
      have x0 : 0 < xv h 0 (R, Q) := by unfold xv; simp only [add_zero]; positivity
      have sx : √(xv h 0 (R, Q)) = h * √(LyapunovStep.rr h R Q) := by
        unfold xv; simp only [add_zero]; rw [sqrt_mul (sq_nonneg h), sqrt_sq h0.le]
      have hb : b1 (xv h 0 (R, Q)) = sinh (h * √(LyapunovStep.rr h R Q)) / (h * √(LyapunovStep.rr h R Q)) := by
        rw [b1_of_pos x0, LyapunovStep.a1, sx]
      have t2 : √(LyapunovStep.rr h R Q) ^ 2 = LyapunovStep.rr h R Q := sq_sqrt r.le
      have := ee_eq h0 le_rfl hz
      simp only at this
      rw [this, Kv]
      simp only [zero_mul, add_zero]
      unfold Zv at hZ ⊢
      simp only at hZ ⊢
      rw [hb, sx] at hZ ⊢
      rw [← sub]
      generalize √(LyapunovStep.rr h R Q) = t at *
      rw [← t2]
      generalize LyapunovStep.pp h Q = p at *
      generalize sinh (h * t) = S at *
      generalize cosh (h * t) = C at *
      have e : C - h * p * (S / (h * t)) = C - p / t * S := by field_simp
      rw [e] at hZ ⊢
      have e3 : w * p / (w * t) = p / t := by field_simp
      rw [e3]
      have hZ' := hZ.ne'
      rw [show p - h * ((t ^ 2 - p ^ 2) * (S / (h * t)) / (C - p / t * S)) =
        (p * C - t * S) / (C - p / t * S) by
          rw [eq_div_iff hZ', sub_mul, mul_assoc, div_mul_cancel₀ _ hZ']; field_simp; ring]
      rw [← mul_div_assoc]; congr 1; ring
  rw [← hw, ws]
  simp only [DKD, runR, subR]
  rw [e1, e2, key, FF_eq h0 le_rfl hz]
  simp only [LyapunovStep.F1, LyapunovStep.F2]
  refine Prod.ext ?_ ?_ <;> simp only <;> ring

theorem runR_append (c : ℝ) (l l' : List Sub) (p : ℝ × ℝ) : runR c (l ++ l') p = runR c l' (runR c l p) := by
  induction l generalizing p with
  | nil => rfl
  | cons m l ih => exact ih _

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `K` DKD steps of arc `ε` on `N(0, I)` with exact gradients. -/
noncomputable def ray (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (ε : ℝ) (K : ℕ) : Phase E → Phase E :=
  run (fun _ : Unit => pull (1 / ((Module.finrank ℝ E : ℝ) - 1))) (moves (DKD ε) fun _ : Fin K => ())

theorem moves_succ (T : List Sub) (K : ℕ) : moves T (fun _ : Fin (K + 1) => ()) =
    (T.map fun m => (m, ())) ++ moves T fun _ : Fin K => () := by simp [moves, List.ofFn_succ]

/-- **The trajectory in scaled variables.** -/
theorem red_ray {s h : ℝ} (es : s = (Module.finrank ℝ E : ℝ) - 1) (hs : 0 < s) (h0 : 0 < h) (K : ℕ) (z : Phase E) :
    red (ray E (√s * h) K z) = (s * ((FF h 0)^[K] (‖z.1‖ ^ 2 / s, ⟪z.1, (z.2 : E)⟫ / √s)).1,
      √s * ((FF h 0)^[K] (‖z.1‖ ^ 2 / s, ⟪z.1, (z.2 : E)⟫ / √s)).2) := by
  have w0 : 0 < √s := sqrt_pos.mpr hs
  have key : ∀ (K : ℕ) (p : ℝ × ℝ), p.2 ^ 2 ≤ p.1 →
      runR (1 / s) ((moves (DKD (√s * h)) fun _ : Fin K => ()).map Prod.fst) (s * p.1, √s * p.2) =
        (s * ((FF h 0)^[K] p).1, √s * ((FF h 0)^[K] p).2) := fun K => by
    induction K with
    | zero => intro p _; rfl
    | succ K ih =>
      intro p hp
      rw [moves_succ, List.map_append, runR_append, Function.iterate_succ_apply, ← ih _ (FF_mem h0 le_rfl hp),
          ← dkd_scale hs h0 hp]
      congr 1
  have m := red_mem z
  simp only [red] at m
  have hp : (⟪z.1, (z.2 : E)⟫ / √s) ^ 2 ≤ ‖z.1‖ ^ 2 / s := by
    rw [div_pow, sq_sqrt hs.le]; gcongr
  rw [← key K (‖z.1‖ ^ 2 / s, ⟪z.1, (z.2 : E)⟫ / √s) hp, ray, ← es]
  have r := red_run (c := 1 / s) (moves (DKD (√s * h)) fun _ : Fin K => ()) z
  rw [show (fun _ : Unit => (pull (1 / s) : E → E)) = fun (_ : Unit) (x : E) => (-(1 / s)) • x from rfl, r]
  congr 1
  simp only [red]
  refine Prod.ext ?_ ?_ <;> simp only <;> field_simp

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem ray_measurable (ε : ℝ) (K : ℕ) : Measurable (ray E ε K) := by
  have hg : Measurable fun p : E × Unit => (pull (1 / ((Module.finrank ℝ E : ℝ) - 1)) p.1 : E) := by unfold pull; fun_prop
  exact (measurable_run' hg _).1

end RTS.RadiusChain
