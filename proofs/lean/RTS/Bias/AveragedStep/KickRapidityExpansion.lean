import RTS.Bias.AveragedStep.KickRapidityVector
import RTS.Bias.AveragedStep.GaussianSecondDifferences

/-!
# Expansion of the kick in its rapidity vector (paper: `thm:averaged`, `lem:onestep-reg`, `lem:g4`)

With `a = u·w` and `p = |w|² - a²`, the kick `K = K^w u` and its normalizer satisfy, for all `w`,

* `log Z = a + p/2 - a p/3 + (2 a² p - p²)/12 + O(|w|⁵)`,
* `K = u + K₁ + K₂ + K₃ + O(|w|⁴)`, `K₁ = w - a u`, `2 K₂ = -p u - a K₁`, `3 K₃ = a p u - p K₁ - a K₂`.

`mean_one`: an isotropic Gaussian kick has mean Jacobian one for every direction.
-/

open Real MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal Nat

namespace RTS.AvgExpand

open Sampler AvgKick AvgTaylor

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `|P_u w|²`. -/
noncomputable def pp (w u : E) : ℝ := ‖w‖ ^ 2 - ⟪u, w⟫ ^ 2

/-- First term of the kick. -/
noncomputable def k1 (w u : E) : E := w - ⟪u, w⟫ • u
/-- Second term of the kick. -/
noncomputable def k2 (w u : E) : E := (1 / 2 : ℝ) • (-(pp w u) • u - ⟪u, w⟫ • k1 w u)
/-- Third term of the kick. -/
noncomputable def k3 (w u : E) : E :=
  (1 / 3 : ℝ) • ((⟪u, w⟫ * pp w u) • u - pp w u • k1 w u - ⟪u, w⟫ • k2 w u)

section ray
variable (w : E) (u : Dir E)

/-- Ray function. -/
noncomputable def sr (t : ℝ) : ℝ := ⟪(KK (t • w) u : E), w⟫
/-- Ray function. -/
noncomputable def pr (t : ℝ) : ℝ := ‖w‖ ^ 2 - sr w u t ^ 2
private noncomputable def v0 (t : ℝ) : E := (KK (t • w) u : E)
private noncomputable def v1 (t : ℝ) : E := w - sr w u t • v0 w u t
private noncomputable def v2 (t : ℝ) : E := -(pr w u t) • v0 w u t - sr w u t • v1 w u t
private noncomputable def v3 (t : ℝ) : E :=
  (2 * sr w u t * pr w u t) • v0 w u t - (2 * pr w u t) • v1 w u t - sr w u t • v2 w u t
private noncomputable def v4 (t : ℝ) : E :=
  (2 * pr w u t ^ 2 - 4 * sr w u t ^ 2 * pr w u t) • v0 w u t + (6 * sr w u t * pr w u t) • v1 w u t -
    (3 * pr w u t) • v2 w u t - sr w u t • v3 w u t

private theorem d_v0 (t : ℝ) : HasDerivAt (v0 w u) (v1 w u t) t := hasDerivAt_KK w u t

theorem d_sr (t : ℝ) : HasDerivAt (sr w u) (pr w u t) t := by
  have h := (d_v0 w u t).inner ℝ (hasDerivAt_const t w)
  refine h.congr_deriv ?_
  simp only [inner_zero_right, zero_add, v1, v0, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, pr, sr]
  ring

theorem d_pr (t : ℝ) : HasDerivAt (pr w u) (-(2 * sr w u t * pr w u t)) t := by
  have h := ((d_sr w u t).fun_pow 2).const_sub (‖w‖ ^ 2)
  refine h.congr_deriv ?_
  norm_num

private theorem d_v1 (t : ℝ) : HasDerivAt (v1 w u) (v2 w u t) t := by
  have h := ((d_sr w u t).fun_smul (d_v0 w u t)).const_sub w
  refine h.congr_deriv ?_
  simp only [v2]; module

private theorem d_v2 (t : ℝ) : HasDerivAt (v2 w u) (v3 w u t) t := by
  have h := ((d_pr w u t).fun_neg.fun_smul (d_v0 w u t)).fun_sub ((d_sr w u t).fun_smul (d_v1 w u t))
  refine h.congr_deriv ?_
  simp only [v3]; module

private theorem d_v3 (t : ℝ) : HasDerivAt (v3 w u) (v4 w u t) t := by
  have h := ((((((d_sr w u t).const_mul 2).fun_mul (d_pr w u t))).fun_smul (d_v0 w u t)).fun_sub
    (((d_pr w u t).const_mul 2).fun_smul (d_v1 w u t))).fun_sub ((d_sr w u t).fun_smul (d_v2 w u t))
  refine h.congr_deriv ?_
  simp only [v4]; module

theorem b_sr (t : ℝ) : |sr w u t| ≤ ‖w‖ := by
  have := abs_real_inner_le_norm (KK (t • w) u : E) w
  rwa [norm_dir, one_mul] at this

theorem b_pr (t : ℝ) : |pr w u t| ≤ ‖w‖ ^ 2 := by
  have h := b_sr w u t
  have h2 : sr w u t ^ 2 ≤ ‖w‖ ^ 2 := by rw [← sq_abs]; gcongr
  rw [pr, abs_of_nonneg (by linarith)]
  linarith [sq_nonneg (sr w u t)]

private theorem b_v0 (t : ℝ) : ‖v0 w u t‖ = 1 := norm_dir _

private theorem b_smul {a A B : ℝ} {x : E} (ha : |a| ≤ A) (hx : ‖x‖ ≤ B) : ‖a • x‖ ≤ A * B := by
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul ha hx (norm_nonneg _) ((abs_nonneg _).trans ha)

private theorem b_v1 (t : ℝ) : ‖v1 w u t‖ ≤ 2 * ‖w‖ := by
  have := b_smul (b_sr w u t) (b_v0 w u t).le
  calc _ ≤ ‖w‖ + ‖sr w u t • v0 w u t‖ := norm_sub_le _ _
    _ ≤ _ := by linarith

private theorem b_v2 (t : ℝ) : ‖v2 w u t‖ ≤ 3 * ‖w‖ ^ 2 := by
  have h1 := b_smul (a := -pr w u t) (A := ‖w‖ ^ 2) (by rw [abs_neg]; exact b_pr w u t) (b_v0 w u t).le
  have h2 := b_smul (b_sr w u t) (b_v1 w u t)
  calc _ ≤ ‖-(pr w u t) • v0 w u t‖ + ‖sr w u t • v1 w u t‖ := norm_sub_le _ _
    _ ≤ _ := by linarith

theorem b_sp (t : ℝ) : |sr w u t * pr w u t| ≤ ‖w‖ ^ 3 := by
  rw [abs_mul]
  calc |sr w u t| * |pr w u t| ≤ ‖w‖ * ‖w‖ ^ 2 :=
        mul_le_mul (b_sr w u t) (b_pr w u t) (abs_nonneg _) (norm_nonneg _)
    _ = _ := by ring

private theorem b_v3 (t : ℝ) : ‖v3 w u t‖ ≤ 9 * ‖w‖ ^ 3 := by
  have h1 := b_smul (a := 2 * sr w u t * pr w u t) (A := 2 * ‖w‖ ^ 3) (by
    rw [mul_assoc, abs_mul, abs_two]; linarith [b_sp w u t]) (b_v0 w u t).le
  have h2 := b_smul (a := 2 * pr w u t) (A := 2 * ‖w‖ ^ 2) (by
    rw [abs_mul, abs_two]; linarith [b_pr w u t]) (b_v1 w u t)
  have h3 := b_smul (b_sr w u t) (b_v2 w u t)
  calc _ ≤ ‖(2 * sr w u t * pr w u t) • v0 w u t‖ + ‖(2 * pr w u t) • v1 w u t‖ +
        ‖sr w u t • v2 w u t‖ := (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ _ := by linarith

private theorem b_v4 (t : ℝ) : ‖v4 w u t‖ ≤ 36 * ‖w‖ ^ 4 := by
  have s2 : sr w u t ^ 2 ≤ ‖w‖ ^ 2 := by rw [← sq_abs]; gcongr; exact b_sr w u t
  have p0 := abs_le.mp (b_pr w u t)
  have h1 := b_smul (a := 2 * pr w u t ^ 2 - 4 * sr w u t ^ 2 * pr w u t) (A := 6 * ‖w‖ ^ 4) (by
    have a1 : |2 * pr w u t ^ 2| ≤ 2 * ‖w‖ ^ 4 := by
      rw [abs_mul, abs_two, abs_pow]
      calc 2 * |pr w u t| ^ 2 ≤ 2 * (‖w‖ ^ 2) ^ 2 := by gcongr; exact b_pr w u t
        _ = _ := by ring
    have a2 : |4 * sr w u t ^ 2 * pr w u t| ≤ 4 * ‖w‖ ^ 4 := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc 4 * sr w u t ^ 2 * |pr w u t| ≤ 4 * ‖w‖ ^ 2 * ‖w‖ ^ 2 := by gcongr; exact b_pr w u t
        _ = _ := by ring
    exact (abs_sub _ _).trans (by linarith)) (b_v0 w u t).le
  have h2 := b_smul (a := 6 * sr w u t * pr w u t) (A := 6 * ‖w‖ ^ 3) (by
    rw [mul_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]; linarith [b_sp w u t]) (b_v1 w u t)
  have h3 := b_smul (a := 3 * pr w u t) (A := 3 * ‖w‖ ^ 2) (by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith [b_pr w u t]) (b_v2 w u t)
  have h4 := b_smul (b_sr w u t) (b_v3 w u t)
  calc _ ≤ ‖(2 * pr w u t ^ 2 - 4 * sr w u t ^ 2 * pr w u t) • v0 w u t‖ +
        ‖(6 * sr w u t * pr w u t) • v1 w u t‖ + ‖(3 * pr w u t) • v2 w u t‖ + ‖sr w u t • v3 w u t‖ :=
        (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
          (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    _ ≤ _ := by linarith

private noncomputable def vf : ℕ → ℝ → E
  | 0 => v0 w u
  | 1 => v1 w u
  | 2 => v2 w u
  | 3 => v3 w u
  | _ => v4 w u

private theorem d_vf : ∀ i < 4, ∀ t, HasDerivAt (vf w u i) (vf w u (i + 1) t) t
  | 0, _, t => d_v0 w u t
  | 1, _, t => d_v1 w u t
  | 2, _, t => d_v2 w u t
  | 3, _, t => d_v3 w u t

theorem sr0 : sr w u 0 = ⟪(u : E), w⟫ := by simp [sr, KK_zero]
theorem pr0 : pr w u 0 = pp w u := by rw [pr, sr0, pp]
private theorem v00 : v0 w u 0 = u := by simp [v0, KK_zero]
private theorem v10 : v1 w u 0 = k1 w u := by rw [v1, sr0, v00, k1]
private theorem v20 : v2 w u 0 = (2 : ℝ) • k2 w u := by
  rw [v2, sr0, v00, v10, pr0, k2, smul_smul]; norm_num
private theorem v30 : v3 w u 0 = (6 : ℝ) • k3 w u := by
  rw [v3, sr0, v00, v10, v20, pr0, k3]; module

/-- The kick to first order. -/
theorem kick_one : ‖(KK w u : E) - u‖ ≤ 2 * ‖w‖ := by
  have h := chain (T := 1) (t := 1) 1 (f := vf w u) (fun i hi t _ => d_vf w u i (by omega) t)
    (fun t _ => b_v1 w u t) (by simp)
  simpa [vf, v0, KK_zero] using h

/-- The kick to second order. -/
theorem kick_two : ‖(KK w u : E) - u - k1 w u‖ ≤ 3 * ‖w‖ ^ 2 := by
  have h := chain (T := 1) (t := 1) 2 (f := vf w u) (fun i hi t _ => d_vf w u i (by omega) t)
    (fun t _ => b_v2 w u t) (by simp)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, vf, v00, v10] at h
  norm_num at h
  simpa [v0, sub_sub] using h

/-- The kick to third order. -/
theorem kick_three : ‖(KK w u : E) - u - k1 w u - k2 w u‖ ≤ 9 * ‖w‖ ^ 3 := by
  have h := chain (T := 1) (t := 1) 3 (f := vf w u) (fun i hi t _ => d_vf w u i (by omega) t)
    (fun t _ => b_v3 w u t) (by simp)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, vf, v00, v10, v20, smul_smul] at h
  norm_num [Nat.factorial] at h
  simpa [v0, sub_sub, add_assoc] using h

/-- The kick to fourth order. -/
theorem kick_four : ‖(KK w u : E) - u - k1 w u - k2 w u - k3 w u‖ ≤ 36 * ‖w‖ ^ 4 := by
  have h := chain (T := 1) (t := 1) 4 (f := vf w u) (fun i hi t _ => d_vf w u i (by omega) t)
    (fun t _ => b_v4 w u t) (by simp)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, vf, v00, v10, v20, v30, smul_smul] at h
  norm_num [Nat.factorial] at h
  simpa [v0, sub_sub, add_assoc] using h

private noncomputable def lf : ℕ → ℝ → ℝ
  | 0 => fun t => log (ZK (t • w) u)
  | 1 => sr w u
  | 2 => pr w u
  | 3 => fun t => -(2 * sr w u t * pr w u t)
  | 4 => fun t => 4 * sr w u t ^ 2 * pr w u t - 2 * pr w u t ^ 2
  | _ => fun t => 16 * sr w u t * pr w u t ^ 2 - 8 * sr w u t ^ 3 * pr w u t

private theorem d_lf : ∀ i < 5, ∀ t, HasDerivAt (lf w u i) (lf w u (i + 1) t) t
  | 0, _, t => hasDerivAt_log_ZK w u t
  | 1, _, t => d_sr w u t
  | 2, _, t => d_pr w u t
  | 3, _, t => by
    have h := (((d_sr w u t).const_mul 2).fun_mul (d_pr w u t)).fun_neg
    refine h.congr_deriv ?_
    simp only [lf]; ring
  | 4, _, t => by
    have h := ((((d_sr w u t).fun_pow 2).const_mul 4).fun_mul (d_pr w u t)).fun_sub
      (((d_pr w u t).fun_pow 2).const_mul 2)
    refine h.congr_deriv ?_
    simp only [lf]; norm_num; ring

private theorem b_lf4 (t : ℝ) : |lf w u 4 t| ≤ 6 * ‖w‖ ^ 4 := by
  have s2 : sr w u t ^ 2 ≤ ‖w‖ ^ 2 := by rw [← sq_abs]; gcongr; exact b_sr w u t
  have a1 : |2 * pr w u t ^ 2| ≤ 2 * ‖w‖ ^ 4 := by
    rw [abs_mul, abs_two, abs_pow]
    calc 2 * |pr w u t| ^ 2 ≤ 2 * (‖w‖ ^ 2) ^ 2 := by gcongr; exact b_pr w u t
      _ = _ := by ring
  have a2 : |4 * sr w u t ^ 2 * pr w u t| ≤ 4 * ‖w‖ ^ 4 := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc 4 * sr w u t ^ 2 * |pr w u t| ≤ 4 * ‖w‖ ^ 2 * ‖w‖ ^ 2 := by gcongr; exact b_pr w u t
      _ = _ := by ring
  exact (abs_sub _ _).trans (by linarith)

private theorem b_lf5 (t : ℝ) : |lf w u 5 t| ≤ 24 * ‖w‖ ^ 5 := by
  have s2 : sr w u t ^ 2 ≤ ‖w‖ ^ 2 := by rw [← sq_abs]; gcongr; exact b_sr w u t
  have a1 : |16 * sr w u t * pr w u t ^ 2| ≤ 16 * ‖w‖ ^ 5 := by
    rw [show 16 * sr w u t * pr w u t ^ 2 = 16 * ((sr w u t * pr w u t) * pr w u t) by ring, abs_mul,
      abs_mul (sr w u t * pr w u t), abs_of_pos (by norm_num : (0 : ℝ) < 16)]
    calc 16 * (|sr w u t * pr w u t| * |pr w u t|) ≤ 16 * (‖w‖ ^ 3 * ‖w‖ ^ 2) := by
          gcongr; exacts [b_sp w u t, b_pr w u t]
      _ = _ := by ring
  have a2 : |8 * sr w u t ^ 3 * pr w u t| ≤ 8 * ‖w‖ ^ 5 := by
    rw [show 8 * sr w u t ^ 3 * pr w u t = 8 * (sr w u t ^ 2 * (sr w u t * pr w u t)) by ring, abs_mul,
      abs_mul (sr w u t ^ 2), abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_nonneg (sq_nonneg (sr w u t))]
    calc 8 * (sr w u t ^ 2 * |sr w u t * pr w u t|) ≤ 8 * (‖w‖ ^ 2 * ‖w‖ ^ 3) := by
          gcongr; exact b_sp w u t
      _ = _ := by ring
  exact (abs_sub _ _).trans (by linarith)

private theorem lf00 : lf w u 0 0 = 0 := by simp [lf, ZK, Z]

/-- The normalizer to fourth order. -/
theorem log_four : |log (ZK w u) - (⟪(u : E), w⟫ + pp w u / 2 - ⟪(u : E), w⟫ * pp w u / 3)| ≤
    6 * ‖w‖ ^ 4 := by
  have h := chain (T := 1) (t := 1) 4 (f := lf w u) (fun i hi t _ => d_lf w u i (by omega) t)
    (fun t _ => b_lf4 w u t) (by simp)
  have l0 := lf00 w u
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, l0] at h
  simp only [lf, sr0, pr0, one_smul, smul_eq_mul, Real.norm_eq_abs, abs_one, one_pow, mul_one] at h
  refine le_trans (le_of_eq ?_) h
  norm_num [Nat.factorial]; congr 1; ring

/-- The normalizer to fifth order. -/
theorem log_five : |log (ZK w u) - (⟪(u : E), w⟫ + pp w u / 2 - ⟪(u : E), w⟫ * pp w u / 3 +
    (2 * ⟪(u : E), w⟫ ^ 2 * pp w u - pp w u ^ 2) / 12)| ≤ 24 * ‖w‖ ^ 5 := by
  have h := chain (T := 1) (t := 1) 5 (f := lf w u) (fun i hi t _ => d_lf w u i (by omega) t)
    (fun t _ => b_lf5 w u t) (by simp)
  have l0 := lf00 w u
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, l0] at h
  simp only [lf, sr0, pr0, one_smul, smul_eq_mul, Real.norm_eq_abs, abs_one, one_pow, mul_one] at h
  refine le_trans (le_of_eq ?_) h
  norm_num [Nat.factorial]; congr 1; ring

end ray

/-! ### The mean Jacobian of an isotropic kick -/

variable [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem ZK_rot (g : E ≃ₗᵢ[ℝ] E) (w : E) (u : Dir E) : ZK (g w) (Existence.rotD g u) = ZK w u := by
  simp only [ZK, Existence.rotD, Z, g.norm_map, ← map_smul, g.inner_map_map]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Any two directions are related by an isometry. -/
theorem exists_rot [CompleteSpace E] (u v : Dir E) : ∃ g : E ≃ₗᵢ[ℝ] E, Existence.rotD g u = v := by
  have h : ‖(u : E)‖ = ‖(v : E)‖ := by rw [norm_dir, norm_dir]
  exact ⟨(ℝ ∙ ((u : E) - v))ᗮ.reflection, Subtype.ext (Submodule.reflection_sub h)⟩

theorem mean_map (g : E ≃ₗᵢ[ℝ] E) {f : E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ζ, f (g ζ) ∂stdGaussian E = ∫⁻ ζ, f ζ ∂stdGaussian E := by
  have mg : Measurable (g : E → E) := g.continuous.measurable
  have h := lintegral_map (μ := stdGaussian E) hf mg
  rw [← h, stdGaussian_map]

/-- The mean of a rotation invariant function of the noise and the direction does not depend on the
direction. -/
theorem mean_same {G : E → Dir E → ℝ≥0∞} (hG : ∀ v, Measurable fun ζ => G ζ v)
    (inv : ∀ (g : E ≃ₗᵢ[ℝ] E) ζ v, G (g ζ) (Existence.rotD g v) = G ζ v) (u v : Dir E) :
    ∫⁻ ζ, G ζ v ∂stdGaussian E = ∫⁻ ζ, G ζ u ∂stdGaussian E := by
  obtain ⟨g, gu⟩ := exists_rot u v
  rw [← mean_map g (hG v)]
  refine lintegral_congr fun ζ => ?_
  rw [← gu, inv]

/-- The Jacobian `Z^{-(D-1)}` of a kick. -/
noncomputable def jac (w : E) (u : Dir E) : ℝ := exp (-(cod E * log (ZK w u)))

theorem measurable_jac : Measurable fun p : E × Dir E => jac p.1 p.2 :=
  ((Real.measurable_log.comp measurable_ZK).const_mul _).neg.exp

omit [MeasurableSpace E] [BorelSpace E] in
theorem jac_pos (w : E) (u : Dir E) : 0 < jac w u := exp_pos _

theorem mean_jac (w : E) [Nontrivial E] : ∫⁻ v, ENNReal.ofReal (jac w v) ∂unif E = 1 := by
  haveI := SphereMoments.dir_nonempty (E := E)
  have := lintegral_KK w (f := fun _ : Dir E => (1 : ℝ≥0∞)) measurable_const
  simpa [jac] using this

omit [MeasurableSpace E] [BorelSpace E] in
theorem jac_rot (t : ℝ) (g : E ≃ₗᵢ[ℝ] E) (ζ : E) (v : Dir E) :
    jac (t • g ζ) (Existence.rotD g v) = jac (t • ζ) v := by
  rw [jac, jac, ← map_smul, ZK_rot]

theorem measurable_jac_smul (t : ℝ) : Measurable fun p : E × Dir E => ENNReal.ofReal (jac (t • p.1) p.2) :=
  (measurable_jac.comp ((measurable_fst.const_smul t).prodMk measurable_snd)).ennreal_ofReal

theorem jac_smul_right (t : ℝ) (v : Dir E) : Measurable fun ζ : E => ENNReal.ofReal (jac (t • ζ) v) := by
  unfold jac ZK Z
  fun_prop

omit [MeasurableSpace E] [BorelSpace E] in
theorem jac_inv (t : ℝ) (g : E ≃ₗᵢ[ℝ] E) (ζ : E) (v : Dir E) :
    ENNReal.ofReal (jac (t • g ζ) (Existence.rotD g v)) = ENNReal.ofReal (jac (t • ζ) v) := by
  rw [jac_rot]

theorem same_jac (t : ℝ) (u v : Dir E) : ∫⁻ ζ, ENNReal.ofReal (jac (t • ζ) v) ∂stdGaussian E =
    ∫⁻ ζ, ENNReal.ofReal (jac (t • ζ) u) ∂stdGaussian E :=
  mean_same (jac_smul_right t) (jac_inv t) u v

/-- **An isotropic Gaussian kick has mean Jacobian one**, for every direction and every size
(paper: `lem:onestep-reg`(ii)). -/
theorem mean_one [Nontrivial E] (t : ℝ) (u : Dir E) :
    ∫⁻ ζ, ENNReal.ofReal (jac (t • ζ) u) ∂stdGaussian E = 1 := by
  haveI := SphereMoments.dir_nonempty (E := E)
  have sw := lintegral_lintegral_swap (μ := unif E) (ν := stdGaussian E)
    (f := fun v ζ => ENNReal.ofReal (jac (t • ζ) v)) ((measurable_jac_smul t).comp measurable_swap).aemeasurable
  have e : ∀ ζ : E, ∫⁻ v, ENNReal.ofReal (jac (t • ζ) v) ∂unif E = 1 := fun ζ => mean_jac (t • ζ)
  rw [lintegral_congr (same_jac t u), lintegral_congr e, lintegral_const, lintegral_const, measure_univ,
    measure_univ, mul_one, mul_one] at sw
  exact sw

end RTS.AvgExpand
