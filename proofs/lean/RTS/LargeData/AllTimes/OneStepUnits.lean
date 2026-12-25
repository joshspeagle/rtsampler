import RTS.LargeData.AllTimes.OneStepChanges
import RTS.LargeData.AllTimes.NormalVectorsOneStep
import RTS.LargeData.AllTimes.LongLangevinDefinitions
/-!
# One step in units of `√D` (paper: `thm:long-langevin`)

The state `z = (x, u)` of the ray tracer and the state `w = (x', v')` of the reference chain give the vectors `X = (x - x')/√D`, `p = v'/√D` and the
scores `S`, `T` divided by `√D`. `err_facts`, `score_conv` and `score_lip` are the hypotheses of `LngDrift.drift_le` and of `LngStp.inc_of` for them,
and `stp_of` is the structure `LngKick.Stp` for one step of `rayP` and `refP`.
-/
open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.LngUnit
open Sampler NearFlow GelScore GelNoise GelVel GelRef GelRay GelPrStep GelPrRay LngDefs LngFluc LngKick LngNoise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {s : E → E} {U : E → ℝ} {m M γ h c₁ c₂ : ℝ}
local notation "dd" => (Module.finrank ℝ E : ℝ)

/-- A vector divided by `√D`. -/
noncomputable def un (x : E) : E := (√dd)⁻¹ • x

theorem un_sq (D0 : 0 < dd) (x : E) : ‖un x‖ ^ 2 = ‖x‖ ^ 2 / dd := norm_unit D0 x

theorem un_inner (D0 : 0 < dd) (x y : E) : ⟪un x, un y⟫ = ⟪x, y⟫ / dd := by
  rw [un, un, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq, inv_pow, sq_sqrt D0.le]; ring

theorem un_norm (x : E) : ‖un x‖ = (√dd)⁻¹ * ‖x‖ := by rw [un, norm_smul, Real.norm_of_nonneg (by positivity)]

/-- What the error term `err` says about the state of the reference chain. -/
theorem err_facts (D0 : 0 < dd) (M0 : 0 ≤ M) (w : E × E) {e : ℝ} (he : e = √(err s M h w)) :
    0 ≤ e ∧ e ^ 2 = err s M h w ∧ h ^ 2 + 1 / dd ≤ e ^ 2 ∧ |⟪un w.2, un (s w.1)⟫| ≤ e ∧ |1 - ‖un w.2‖ ^ 2| ≤ e ∧ ‖un (s w.1)‖ ≤ √(2 * M) + e := by
  have e0 : 0 ≤ e := by rw [he]; positivity
  have i0 : 0 ≤ 1 / dd := by positivity
  have h2 := sq_nonneg h
  have a := sq_nonneg (⟪w.2, s w.1⟫ / dd)
  have b := sq_nonneg (1 - ‖w.2‖ ^ 2 / dd)
  have c := le_max_right (‖s w.1‖ ^ 2 / dd - 2 * M) 0
  have c' := le_max_left (‖s w.1‖ ^ 2 / dd - 2 * M) 0
  have e2 : e ^ 2 = err s M h w := by rw [he]; exact sq_sqrt (by unfold err; positivity)
  have e3 := e2
  rw [err] at e3
  refine ⟨e0, e2, by linarith, ?_, ?_, ?_⟩
  · rw [un_inner D0]; exact abs_le_of_sq_le_sq (by linarith) e0
  · rw [un_sq D0]; exact abs_le_of_sq_le_sq (by linarith) e0
  · refine le_of_sq_le_sq ?_ (by positivity)
    have k : √(2 * M) ^ 2 = 2 * M := sq_sqrt (by positivity)
    have k' : 0 ≤ √(2 * M) * e := by positivity
    rw [un_sq D0]; nlinarith

/-- The distance of the midpoint, in units of `√D`. -/
theorem mid_le (D0 : 0 < dd) (h0 : 0 ≤ h) (H : Fld s M) (z : Phase E) : ‖un (s (mid h z)) - un (s z.1)‖ ≤ M * h / 2 := by
  have q0 : 0 < √dd := sqrt_pos.mpr D0
  have e : mid h z - z.1 = (h * √dd / 2) • (z.2 : E) := by rw [mid]; abel
  have a := H.lip (mid h z) z.1
  rw [e, norm_smul, norm_dir, mul_one, Real.norm_of_nonneg (by positivity)] at a
  rw [un, un, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc _ ≤ (√dd)⁻¹ * (M * (h * √dd / 2)) := by gcongr
    _ = _ := by field_simp

/-- The scores of the two chains, for a strongly log-concave target. -/
theorem score_conv (D0 : 0 < dd) (h0 : 0 ≤ h) (H : Fld s M)
    (hc : ∀ x y, ‖s x - s y + ((M + m) / 2) • (x - y)‖ ≤ (M - m) / 2 * ‖x - y‖) (z : Phase E) (w : E × E) :
    ‖un (s (mid h z)) - un (s w.1) + ((M + m) / 2) • (un z.1 - un w.1)‖ ≤ (M - m) / 2 * ‖un z.1 - un w.1‖ + M * h / 2 := by
  have q0 : 0 < √dd := sqrt_pos.mpr D0
  have e : un (s (mid h z)) - un (s w.1) + ((M + m) / 2) • (un z.1 - un w.1) =
      (√dd)⁻¹ • (s z.1 - s w.1 + ((M + m) / 2) • (z.1 - w.1)) + (un (s (mid h z)) - un (s z.1)) := by simp only [un]; module
  have e' : un z.1 - un w.1 = (√dd)⁻¹ • (z.1 - w.1) := by simp only [un]; module
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ (mid_le D0 h0 H z))
  rw [e', norm_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc _ ≤ (√dd)⁻¹ * ((M - m) / 2 * ‖z.1 - w.1‖) := by gcongr; exact hc z.1 w.1
    _ = _ := by ring

theorem score_lip (D0 : 0 < dd) (h0 : 0 ≤ h) (H : Fld s M) {Λ : ℝ} (hΛ : M ≤ Λ) (z : Phase E) (w : E × E) :
    ‖un (s (mid h z)) - un (s w.1)‖ ≤ Λ * (‖un z.1 - un w.1‖ + h / 2) := by
  have a := mid_le D0 h0 H z
  have b : ‖un (s z.1) - un (s w.1)‖ ≤ M * ‖un z.1 - un w.1‖ := by
    have e' : un z.1 - un w.1 = (√dd)⁻¹ • (z.1 - w.1) := by simp only [un]; module
    have e : un (s z.1) - un (s w.1) = (√dd)⁻¹ • (s z.1 - s w.1) := by simp only [un]; module
    rw [e, e', norm_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc _ ≤ (√dd)⁻¹ * (M * ‖z.1 - w.1‖) := by gcongr; exact H.lip z.1 w.1
      _ = _ := by ring
  have e : un (s (mid h z)) - un (s w.1) = (un (s (mid h z)) - un (s z.1)) + (un (s z.1) - un (s w.1)) := by abel
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add a b).trans ?_)
  have := mul_le_mul_of_nonneg_right hΛ (by positivity : 0 ≤ ‖un z.1 - un w.1‖ + h / 2)
  linarith

/-- The direction of a vector, or `0`. -/
noncomputable def dr (X : E) : E := ‖X‖⁻¹ • X

theorem dr_le (X : E) : ‖dr X‖ ≤ 1 := by rw [dr, norm_smul, norm_inv, norm_norm]; exact inv_mul_le_one

theorem dr_eq (X : E) : X = ‖X‖ • dr X := by
  rcases eq_or_ne X 0 with z | n
  · simp [z]
  · rw [dr, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr n), one_smul]

/-- The bound for all sizes in one step. -/
noncomputable def bB (s : E → E) (M γ : ℝ) (u x : E) (u₁ : E → Dir E) (w ω : E × E) : ℝ := lam M γ ^ 2 * siz s w * nN u x u₁ ω

theorem bB_ge (M0 : 0 ≤ M) (g0 : 0 ≤ γ) (u x : E) (u₁ : E → Dir E) (w ω : E × E) :
    lam M γ ≤ bB s M γ u x u₁ w ω ∧ lam M γ ^ 2 * siz s w ≤ bB s M γ u x u₁ w ω ∧ nN u x u₁ ω ≤ bB s M γ u x u₁ w ω ∧
      lam M γ * (siz s w + nN u x u₁ ω) ≤ 2 * bB s M γ u x u₁ w ω := by
  have L1 := (lam_facts M0 g0).1
  have A1 := siz_one s w
  have N1 := (nN_ge u x u₁ ω).1
  unfold bB
  generalize lam M γ = L at *
  generalize siz s w = A at *
  generalize nN u x u₁ ω = N at *
  have LL : L ≤ L ^ 2 := le_self_pow₀ L1 (by norm_num)
  have L2 : 1 ≤ L ^ 2 := one_le_pow₀ L1
  have AN : 1 ≤ A * N := one_le_mul_of_one_le_of_one_le A1 N1
  have LA : 1 ≤ L ^ 2 * A := one_le_mul_of_one_le_of_one_le L2 A1
  refine ⟨?_, le_mul_of_one_le_right (by positivity) N1, le_mul_of_one_le_left (by linarith) LA, ?_⟩
  · calc L ≤ L ^ 2 * 1 := by rw [mul_one]; exact LL
      _ ≤ L ^ 2 * (A * N) := by gcongr
      _ = _ := by ring
  · have a : A + N ≤ 2 * (A * N) := by nlinarith
    calc L * (A + N) ≤ L ^ 2 * (2 * (A * N)) := mul_le_mul LL a (by linarith) (by positivity)
      _ = _ := by ring

/-- **One step of the ray tracer and of the reference chain in units of `√D`.** -/
theorem stp_of [FiniteDimensional ℝ E] (H : Fld s M) (hD : 2 ≤ Module.finrank ℝ E) (g0 : 0 ≤ γ) (h0 : 0 < h) (h1 : h ≤ 1) (hc : 0 ≤ c₁)
    (hs : c₁ ^ 2 + c₂ ^ 2 = 1) (z : Phase E) (w ω : E × E) (n1 : ‖un z.1 - un w.1‖ ≤ 1) (x : E) :
    Stp γ h (lam M γ) c₁ c₂ (bB s M γ (z.2 : E) x (fun ζ => (ray s h √(2 * (c₁ ^ 2 * γ) / h) z ζ).2) w ω) (un w.2) (un (s (mid h z))) (un (s w.1)) x ω.1 ω.2
      z.2 (ray s h √(2 * (c₁ ^ 2 * γ) / h) z ω.1).2 (rayP s h √(2 * (c₁ ^ 2 * γ) / h) (c₂ * (√(2 * γ * h) / √dd)) z ω).2 (un (refP s γ h c₁ c₂ w ω).2)
      ((un (rayP s h √(2 * (c₁ ^ 2 * γ) / h) (c₂ * (√(2 * γ * h) / √dd)) z ω).1 - un (refP s γ h c₁ c₂ w ω).1) - (un z.1 - un w.1)) := by
  have d2 : (2 : ℝ) ≤ dd := by exact_mod_cast hD
  have D0 : (0 : ℝ) < dd := by linarith
  have q0 : 0 < √dd := sqrt_pos.mpr D0
  have M0 := H.M0
  have n0 : 0 ≤ c₁ ^ 2 * γ := by positivity
  obtain ⟨l1, l2, l3, l4⟩ := lam_facts M0 g0
  obtain ⟨u₁, hu₁⟩ : ∃ u₁ : E → Dir E, u₁ = fun ζ => (ray s h √(2 * (c₁ ^ 2 * γ) / h) z ζ).2 := ⟨_, rfl⟩
  obtain ⟨b1, b2, b3, b4⟩ := bB_ge (s := s) (γ := γ) M0 g0 (z.2 : E) x u₁ w ω
  obtain ⟨n1', n2, n3⟩ := nN_ge (z.2 : E) x u₁ ω
  have hS := score_lip D0 h0.le H l2 z w
  have p2 := un_sq D0 w.2
  have t2 := un_sq D0 (s w.1)
  have A : siz s w = 1 + ‖un (s w.1)‖ ^ 2 + ‖un w.2‖ ^ 2 := by rw [siz, p2, t2]
  have eB : bB s M γ (z.2 : E) x u₁ w ω = nN (z.2 : E) x u₁ ω * (lam M γ ^ 2 * siz s w) := by unfold bB; ring
  have B1 : 1 ≤ bB s M γ (z.2 : E) x u₁ w ω := l1.trans b1
  -- the reference chain
  have small : ∀ a : E, ‖a‖ ≤ rc M γ * h ^ 2 * (‖w.2‖ + ‖s w.1‖ + ‖c₁ • ω.1 + c₂ • ω.2‖) →
      ‖un a‖ ≤ 2 * bB s M γ (z.2 : E) x u₁ w ω ^ 2 * h ^ 2 := fun a ha => by
    have v1 : ‖un (c₁ • ω.1 + c₂ • ω.2)‖ ≤ nN (z.2 : E) x u₁ ω := by
      have a1 : ‖un (c₁ • ω.1 + c₂ • ω.2)‖ ^ 2 ≤ ‖ω.1‖ ^ 2 / dd + ‖ω.2‖ ^ 2 / dd := by
        rw [un_sq D0, ← add_div]; exact div_le_div_of_nonneg_right (comb_le hs ω.1 ω.2) D0.le
      have a2 : ‖ω.1‖ ^ 2 / dd ≤ nse (z.2 : E) x ω.1 := (bd_of le_rfl).z
      have a3 : ‖ω.2‖ ^ 2 / dd ≤ nse (u₁ ω.1 : E) x ω.2 := (bd_of le_rfl).z
      have a4 : nN (z.2 : E) x u₁ ω = 1 + (nse (z.2 : E) x ω.1 + nse (u₁ ω.1 : E) x ω.2) := rfl
      nlinarith [sq_nonneg (‖un (c₁ • ω.1 + c₂ • ω.2)‖ - 1)]
    have v2 : ‖un w.2‖ + ‖un (s w.1)‖ ≤ siz s w := by
      rw [A]; nlinarith [sq_nonneg (‖un w.2‖ - 1), sq_nonneg (‖un (s w.1)‖ - 1)]
    calc ‖un a‖ = (√dd)⁻¹ * ‖a‖ := un_norm a
      _ ≤ (√dd)⁻¹ * (rc M γ * h ^ 2 * (‖w.2‖ + ‖s w.1‖ + ‖c₁ • ω.1 + c₂ • ω.2‖)) := by gcongr
      _ = rc M γ * h ^ 2 * (‖un w.2‖ + ‖un (s w.1)‖ + ‖un (c₁ • ω.1 + c₂ • ω.2)‖) := by rw [un_norm, un_norm, un_norm]; ring
      _ ≤ lam M γ * h ^ 2 * (siz s w + nN (z.2 : E) x u₁ ω) := by gcongr
      _ = lam M γ * (siz s w + nN (z.2 : E) x u₁ ω) * h ^ 2 := by ring
      _ ≤ 2 * bB s M γ (z.2 : E) x u₁ w ω * h ^ 2 := by gcongr
      _ ≤ _ := by gcongr; exact le_self_pow₀ B1 (by norm_num)
  have r := ref_step H g0 h0.le h1 w (c₁ • ω.1 + c₂ • ω.2)
  rw [← hu₁]
  refine ⟨d2, g0, l3, l1, b1, h0.le, h1, hc, hs, ?_, rfl, ?_, bd_of (n2.trans b3), ?_, ?_, ?_⟩
  · rw [ray_eq, rapid hD h0 n0]; rfl
  · -- the score at the midpoint
    have a1 : ‖un (s (mid h z))‖ ≤ ‖un (s w.1)‖ + lam M γ * (3 / 2) := by
      have : lam M γ * (‖un z.1 - un w.1‖ + h / 2) ≤ lam M γ * (3 / 2) := by gcongr; linarith
      have := norm_sub_norm_le (un (s (mid h z))) (un (s w.1))
      linarith
    have a2 : ‖un (s (mid h z))‖ ^ 2 ≤ 8 * (lam M γ ^ 2 * siz s w) := by
      have k1 : ‖un (s w.1)‖ ^ 2 ≤ lam M γ ^ 2 * ‖un (s w.1)‖ ^ 2 := le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ l1)
      have k2 : 0 ≤ lam M γ ^ 2 * ‖un w.2‖ ^ 2 := by positivity
      calc _ ≤ (‖un (s w.1)‖ + lam M γ * (3 / 2)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) a1 2
        _ ≤ 2 * ‖un (s w.1)‖ ^ 2 + 2 * (lam M γ * (3 / 2)) ^ 2 := by nlinarith [sq_nonneg (‖un (s w.1)‖ - lam M γ * (3 / 2))]
        _ ≤ _ := by rw [A]; nlinarith
    exact a2.trans (mul_le_mul_of_nonneg_left b2 (by norm_num))
  · have := bd_of (n3.trans b3)
    have e : (u₁ ω.1 : E) = (ray s h √(2 * (c₁ ^ 2 * γ) / h) z ω.1).2 := by rw [hu₁]
    rwa [e] at this
  · have e : un (refP s γ h c₁ c₂ w ω).2 - (un w.2 + h • un (s w.1) - (γ * h) • un w.2 + alp dd γ h • (c₁ • ω.1 + c₂ • ω.2)) =
        un ((ref s γ h w (c₁ • ω.1 + c₂ • ω.2)).2 - (w.2 + h • s w.1 - (γ * h) • w.2 + √(1 - exp (-(2 * γ * h))) • (c₁ • ω.1 + c₂ • ω.2))) := by
      simp only [un, refP]; rw [alp, div_eq_mul_inv]; module
    rw [e]; exact small _ r.1
  · have e1 : (rayP s h √(2 * (c₁ ^ 2 * γ) / h) (c₂ * (√(2 * γ * h) / √dd)) z ω).1 = mid h z + (h * √dd / 2) • (u₁ ω.1 : E) := by
      rw [hu₁]; simp only [rayP]; rw [ray_eq]
    have k : (√dd)⁻¹ * (h * √dd / 2) = h / 2 := by field_simp
    have e2 : un (mid h z + (h * √dd / 2) • (u₁ ω.1 : E)) = un z.1 + (h / 2) • ((z.2 : E) + u₁ ω.1) := by
      rw [mid]; simp only [un, smul_add, smul_smul, k]; abel
    have e : (un (rayP s h √(2 * (c₁ ^ 2 * γ) / h) (c₂ * (√(2 * γ * h) / √dd)) z ω).1 - un (refP s γ h c₁ c₂ w ω).1) - (un z.1 - un w.1) -
        (h / 2) • (((z.2 : E) + (ray s h √(2 * (c₁ ^ 2 * γ) / h) z ω.1).2) - (un w.2 + un (refP s γ h c₁ c₂ w ω).2)) =
        -un ((ref s γ h w (c₁ • ω.1 + c₂ • ω.2)).1 - (w.1 + (h / 2) • (w.2 + (ref s γ h w (c₁ • ω.1 + c₂ • ω.2)).2))) := by
      rw [e1, e2, hu₁]; simp only [un, refP]; module
    rw [e, norm_neg]; exact small _ r.2

end RTS.LngUnit
