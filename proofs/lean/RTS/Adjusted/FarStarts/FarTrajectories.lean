import RTS.Dynamics.Step.RayTracer

/-!
# Trajectories that start far from the mode (paper: `prop:far-start`)

`L` has the gradient `-s`, and `s` is `M`-Lipschitz. A trajectory is a list of steps with exact gradients, each of them DKD
(`true`) or KDK (`false`). When `‖s x‖` is large, one kick turns almost every direction into the direction of `s x`. After
that every step has a small energy error (`word_al`). The half drift of a DKD step before its kick runs in the old direction,
and this makes the energy error of a first DKD step grow like `‖s x‖` (`word_dkd`). A first KDK step has no such term
(`word_kdk`).
-/

open Real Set Filter Topology
open scoped RealInnerProductSpace

namespace RTS.FarStep

open Sampler

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### One kick -/

/-- The kick of arc `a` for the score `σ`, with `c = 1/n`. -/
noncomputable def kk (n a : ℝ) (σ : E) (u : Dir E) : Dir E := KK (a • (1 / n) • σ) u

/-- Its share of the energy error, `n log Z`. -/
noncomputable def lk (n a : ℝ) (σ : E) (u : Dir E) : ℝ := n * log (ZK (a • (1 / n) • σ) u)

variable {n a η : ℝ} {σ : E} {u : Dir E}

theorem dir_norm (u : Dir E) : ‖(u : E)‖ = 1 := by simp

theorem inner_le (σ : E) (u : Dir E) : |⟪(u : E), σ⟫| ≤ ‖σ‖ := by
  simpa using abs_real_inner_le_norm (u : E) σ

theorem pol (n0 : 0 < n) (a0 : 0 < a) (hσ : σ ≠ 0) :
    ‖a • (1 / n) • σ‖ = a * ‖σ‖ / n ∧ ‖a • (1 / n) • σ‖⁻¹ • (a • (1 / n) • σ) = ‖σ‖⁻¹ • σ := by
  have e : ‖a • (1 / n) • σ‖ = a * ‖σ‖ / n := by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg a0.le, Real.norm_of_nonneg (by positivity)]; ring
  have p : 0 < ‖σ‖ := norm_pos_iff.mpr hσ
  refine ⟨e, ?_⟩
  rw [e, smul_smul, smul_smul]; congr 1; field_simp

/-- The normalizer and the new cosine in terms of the old cosine `q`. -/
theorem kick_eq (n0 : 0 < n) (a0 : 0 < a) (hσ : σ ≠ 0) (u : Dir E) : ∃ δ q : ℝ, δ = a * ‖σ‖ / n ∧ 0 < δ ∧
    q * ‖σ‖ = ⟪(u : E), σ⟫ ∧ -1 ≤ q ∧ q ≤ 1 ∧ 0 < cosh δ + q * sinh δ ∧ lk n a σ u = n * log (cosh δ + q * sinh δ) ∧
    ⟪(kk n a σ u : E), σ⟫ = ‖σ‖ * ((q * cosh δ + sinh δ) / (cosh δ + q * sinh δ)) := by
  obtain ⟨e1, e2⟩ := pol n0 a0 hσ
  have p : 0 < ‖σ‖ := norm_pos_iff.mpr hσ
  have he : ‖‖σ‖⁻¹ • σ‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ p.ne']
  have iq : ⟪(u : E), ‖σ‖⁻¹ • σ⟫ = ‖σ‖⁻¹ * ⟪(u : E), σ⟫ := inner_smul_right _ _ _
  have b := abs_le.mp (abs_real_inner_le_norm (u : E) (‖σ‖⁻¹ • σ))
  rw [he, dir_norm, mul_one] at b
  have hZ : ZK (a • (1 / n) • σ) u = cosh (a * ‖σ‖ / n) + ⟪(u : E), ‖σ‖⁻¹ • σ⟫ * sinh (a * ‖σ‖ / n) := by
    rw [ZK, e2, e1]; rfl
  refine ⟨a * ‖σ‖ / n, ⟪(u : E), ‖σ‖⁻¹ • σ⟫, rfl, by positivity, ?_, b.1, b.2, ?_, ?_, ?_⟩
  · rw [iq]; field_simp
  · rw [← hZ]; exact ZK_pos _ _
  · rw [lk, hZ]
  · have hk : (kk n a σ u : E) = kick (a * ‖σ‖ / n) (‖σ‖⁻¹ • σ) (u : E) := by
      change kick ‖a • (1 / n) • σ‖ (‖a • (1 / n) • σ‖⁻¹ • (a • (1 / n) • σ)) (u : E) = _
      rw [e2, e1]
    have : ⟪(kk n a σ u : E), σ⟫ = ‖σ‖ * ⟪(kk n a σ u : E), ‖σ‖⁻¹ • σ⟫ := by
      rw [inner_smul_right]; field_simp
    rw [this, hk, inner_kick _ he]; rfl

theorem kk_zero : kk n a (0 : E) u = u := by simp [kk, KK_zero]

theorem lk_zero : lk n a (0 : E) u = 0 := by simp [lk, ZK, Z]

/-- `n log Z ≤ a |σ|`. -/
theorem lk_le (n0 : 0 < n) (a0 : 0 < a) (σ : E) (u : Dir E) : lk n a σ u ≤ a * ‖σ‖ := by
  rcases eq_or_ne σ 0 with rfl | hσ
  · simp [lk_zero]
  obtain ⟨δ, q, hδ, d0, -, -, q1, zp, e, -⟩ := kick_eq n0 a0 hσ u
  have : log (cosh δ + q * sinh δ) ≤ δ := by
    rw [log_le_iff_le_exp zp, ← cosh_add_sinh]
    nlinarith [sinh_pos_iff.mpr d0]
  rw [e]
  calc n * _ ≤ n * δ := by gcongr
    _ = a * ‖σ‖ := by rw [hδ]; field_simp

/-- A kick turns the direction toward the score. -/
theorem kk_mono (n0 : 0 < n) (a0 : 0 < a) (σ : E) (u : Dir E) : ⟪(u : E), σ⟫ ≤ ⟪(kk n a σ u : E), σ⟫ := by
  rcases eq_or_ne σ 0 with rfl | hσ
  · simp
  obtain ⟨δ, q, -, d0, e0, q0, q1, zp, -, e⟩ := kick_eq n0 a0 hσ u
  rw [e, ← e0, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [le_div_iff₀ zp]
  nlinarith [sinh_pos_iff.mpr d0, mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - q) (by linarith : (0 : ℝ) ≤ 1 + q)]

/-- `n log Z ≥ a |σ| + n log (η/2)` if the cosine is at least `-1 + η`. -/
theorem lk_ge (n0 : 0 < n) (a0 : 0 < a) (hσ : σ ≠ 0) (η0 : 0 < η) (hu : (-1 + η) * ‖σ‖ ≤ ⟪(u : E), σ⟫) :
    a * ‖σ‖ + n * log (η / 2) ≤ lk n a σ u := by
  obtain ⟨δ, q, hδ, d0, e0, q0, q1, zp, e, -⟩ := kick_eq n0 a0 hσ u
  have p : 0 < ‖σ‖ := norm_pos_iff.mpr hσ
  have hq : -1 + η ≤ q := by rw [← e0] at hu; exact le_of_mul_le_mul_right hu p
  have : δ + log (η / 2) ≤ log (cosh δ + q * sinh δ) := by
    rw [le_log_iff_exp_le zp, exp_add, exp_log (by positivity), cosh_eq, sinh_eq]
    nlinarith [exp_pos δ, exp_pos (-δ), mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - q) (exp_pos (-δ)).le,
      mul_nonneg (by linarith : (0 : ℝ) ≤ q + 1 - η) (exp_pos δ).le]
  rw [e]
  calc a * ‖σ‖ + n * log (η / 2) = n * (δ + log (η / 2)) := by rw [hδ]; field_simp
    _ ≤ _ := by gcongr

/-- After the kick the direction is close to the one of the score. -/
theorem kk_al (n0 : 0 < n) (a0 : 0 < a) (hσ : σ ≠ 0) (η0 : 0 < η) (hu : (-1 + η) * ‖σ‖ ≤ ⟪(u : E), σ⟫) :
    ‖σ‖ - ⟪(kk n a σ u : E), σ⟫ ≤ 4 / η * (‖σ‖ * exp (-(2 * a / n * ‖σ‖))) := by
  obtain ⟨δ, q, hδ, d0, e0, q0, q1, zp, -, e⟩ := kick_eq n0 a0 hσ u
  have p : 0 < ‖σ‖ := norm_pos_iff.mpr hσ
  have hq : -1 + η ≤ q := by rw [← e0] at hu; exact le_of_mul_le_mul_right hu p
  have e1 : exp (-(2 * a / n * ‖σ‖)) = exp (-δ) * exp (-δ) := by rw [← exp_add]; congr 1; rw [hδ]; ring
  have z1 : η / 2 * exp δ ≤ cosh δ + q * sinh δ := by
    rw [cosh_eq, sinh_eq]
    nlinarith [exp_pos δ, exp_pos (-δ), mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - q) (exp_pos (-δ)).le,
      mul_nonneg (by linarith : (0 : ℝ) ≤ q + 1 - η) (exp_pos δ).le]
  have m1 : exp δ * exp (-δ) = 1 := by rw [← exp_add]; simp
  have e2 : 1 - (q * cosh δ + sinh δ) / (cosh δ + q * sinh δ) = (1 - q) * exp (-δ) / (cosh δ + q * sinh δ) := by
    rw [eq_div_iff zp.ne', sub_mul, div_mul_cancel₀ _ zp.ne', ← cosh_sub_sinh]; ring
  have e3 : (1 - q) * exp (-δ) / (cosh δ + q * sinh δ) ≤ 4 / η * (exp (-δ) * exp (-δ)) := by
    rw [div_le_iff₀ zp]
    have b1 : 4 / η * (exp (-δ) * exp (-δ)) * (η / 2 * exp δ) = 2 * exp (-δ) := by
      calc _ = 2 * exp (-δ) * (exp δ * exp (-δ)) * (η / η) := by ring
        _ = _ := by rw [m1, div_self η0.ne']; ring
    calc (1 - q) * exp (-δ) ≤ 2 * exp (-δ) := by nlinarith [exp_pos (-δ)]
      _ = 4 / η * (exp (-δ) * exp (-δ)) * (η / 2 * exp δ) := b1.symm
      _ ≤ _ := by gcongr
  rw [e, e1]
  calc ‖σ‖ - ‖σ‖ * _ = ‖σ‖ * (1 - (q * cosh δ + sinh δ) / (cosh δ + q * sinh δ)) := by ring
    _ ≤ ‖σ‖ * (4 / η * (exp (-δ) * exp (-δ))) := by rw [e2]; gcongr
    _ = _ := by ring

/-! ### One drift -/

/-- The alignment after a change of the score by at most `r`. -/
theorem drift_al {σ σ' : E} {r : ℝ} (u : Dir E) (hr : ‖σ' - σ‖ ≤ r) (h1 : 2 * r ≤ ‖σ‖) (h2 : 0 < ‖σ‖)
    (h3 : ‖σ‖ - ⟪(u : E), σ⟫ ≤ ‖σ‖ / 2) :
    ‖σ'‖ - ⟪(u : E), σ'⟫ ≤ 8 * (‖σ‖ - ⟪(u : E), σ⟫) + 4 * r ^ 2 / ‖σ‖ := by
  set p := ⟪(u : E), σ⟫ with hp
  set p' := ⟪(u : E), σ'⟫ with hp'
  have r0 : 0 ≤ r := (norm_nonneg _).trans hr
  have uu : ⟪(u : E), (u : E)⟫ = 1 := by rw [real_inner_self_eq_norm_sq, dir_norm]; norm_num
  have sq : ∀ (v : E) (t : ℝ), ‖v - t • (u : E)‖ ^ 2 = ‖v‖ ^ 2 - 2 * t * ⟪(u : E), v⟫ + t ^ 2 := fun v t => by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, uu, RCLike.conj_to_real,
      real_inner_comm (u : E) v]
    ring
  have a1 : ‖σ' - p • (u : E)‖ ≤ r + ‖σ - p • (u : E)‖ := by
    calc _ = ‖(σ' - σ) + (σ - p • (u : E))‖ := by congr 1; abel
      _ ≤ _ := (norm_add_le _ _).trans (by gcongr)
  have a2 : ‖σ' - p • (u : E)‖ ^ 2 ≤ 2 * r ^ 2 + 2 * ‖σ - p • (u : E)‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) a1 2
    nlinarith [sq_nonneg (r - ‖σ - p • (u : E)‖)]
  rw [sq, sq, ← hp, ← hp'] at a2
  have b := abs_le.mp (inner_le σ u)
  have b' := abs_le.mp (inner_le σ' u)
  rw [← hp] at b; rw [← hp'] at b'
  have c1 : ‖σ‖ - r ≤ ‖σ'‖ := by
    have := norm_sub_norm_le σ σ'
    rw [norm_sub_rev] at this; linarith
  have c2 : p - r ≤ p' := by
    have : ⟪(u : E), σ - σ'⟫ ≤ r := (le_abs_self _).trans ((inner_le _ u).trans (by rwa [norm_sub_rev]))
    rw [inner_sub_right] at this; linarith
  have d : (‖σ'‖ - p') * (‖σ‖ / 2) ≤ 2 * r ^ 2 + 4 * ‖σ‖ * (‖σ‖ - p) := by
    have e1 : (‖σ'‖ - p') * (‖σ'‖ + p') ≤ 2 * r ^ 2 + 2 * ((‖σ‖ - p) * (‖σ‖ + p)) := by nlinarith [sq_nonneg (p - p')]
    have e2 : ‖σ‖ / 2 ≤ ‖σ'‖ + p' := by linarith
    nlinarith [mul_le_mul_of_nonneg_left e2 (by linarith : (0 : ℝ) ≤ ‖σ'‖ - p'), mul_nonneg (by linarith : (0 : ℝ) ≤ ‖σ‖ - p)
      (by linarith : (0 : ℝ) ≤ ‖σ‖ - p)]
  have : ‖σ'‖ - p' ≤ (2 * r ^ 2 + 4 * ‖σ‖ * (‖σ‖ - p)) / (‖σ‖ / 2) := by rw [le_div_iff₀ (by positivity)]; exact d
  refine this.trans (le_of_eq ?_)
  field_simp; ring

end RTS.FarStep
