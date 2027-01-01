import RTS.Optimality.StrongBatchNoise.StrongNoiseEnergy
import RTS.Optimality.StrongBatchNoise.StrongNoiseStepExpansion

/-!
# The size of the kick with strong noise (paper: `thm:strong-general`)

`kick_size`: with the batch noise `(c / e) n_b` and the step `e ^ 2` the kick changes the velocity by at most a multiple of `e`, up to terms
of second order in the energy. `coef` bounds the coefficients of the refresh for every friction `γ_r ≥ 0`. The weight contracts along the chain by
`CovaKick.Sk_drift`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.StrnKick

open StepLyap GrowWeight ChainStep RefreshExpansion KineticRefresh StrnExpand StrnDrift StepSplitting GrowKernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {V : E × E → ℝ} {Γ : Set E}
  {β : Type*} [Fintype β] [MeasurableSpace β] {s g : E → E} {W : E → ℝ} {n : β → E → E} {S : β → E → E →L[ℝ] E}
  {ν : Measure β} {Kh : ℝ → β → E → E →L[ℝ] E} {h₀ R c q γ γr a κ K L C l e : ℝ}

/-- The change of the velocity in the kick with the batch `b`. -/
noncomputable def rb (s : E → E) (n : β → E → E) (Kh : ℝ → β → E → E →L[ℝ] E) (c e : ℝ) (z : E × E) (b : β) : E :=
  nv s (fun b y => (c / e) • n b y) (fun _ => Kh (c * e)) (e ^ 2) b z - z.2

omit [Fintype β] [MeasurableSpace β] in
theorem rb_eq (he : e ≠ 0) (z : E × E) (b : β) : rb s n Kh c e z b =
    (Kh (c * e) b (mid (e ^ 2) z) - 1) z.2 + e ^ 2 • s (mid (e ^ 2) z) + (e * c) • n b (mid (e ^ 2) z) := by
  have q : e ^ 2 * (c / e) = e * c := by field_simp
  simp only [rb, nv, smul_add, smul_smul, q, _root_.sub_apply, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]
  abel

omit [Fintype β] [MeasurableSpace β] in
theorem mid_near (H : Conf s g W γ a κ K L C) (l0 : 0 ≤ l) (hl : ∀ x y, ‖s x - s y‖ ≤ l * ‖x - y‖) (z : E × E) :
    ‖s (mid (e ^ 2) z) - s z.1‖ ≤ l * (e ^ 2 * ((1 + C) * √(1 + Vq a W z))) := by
  have hv := (ChainLyap.root H z).2 (H.bv z)
  refine (hl _ _).trans (mul_le_mul_of_nonneg_left ?_ l0)
  rw [mid, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have p : 0 ≤ (1 + C) * √(1 + Vq a W z) := (norm_nonneg _).trans hv
  calc _ ≤ e ^ 2 / 2 * ((1 + C) * √(1 + Vq a W z)) := by gcongr
    _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg e) p]

/-- One kick has size `e`. -/
theorem kick_size (H : Conf s g W γ a κ K L C) (B : Noise V Γ s n S ν Kh h₀ R) (l0 : 0 ≤ l)
    (hl : ∀ x y, ‖s x - s y‖ ≤ l * ‖x - y‖) (c0 : 0 < c) (e0 : 0 < e) (e1 : e ≤ 1) (ce : c * e ≤ h₀) (ce1 : c * e ≤ 1)
    (z : E × E) (b : β) :
    ‖rb s n Kh c e z b‖ ≤ (2 * R * c ^ 2 * (1 + C) + (1 + l) * (1 + C) + c * R) * (e + e ^ 2 * √(1 + Vq a W z)) := by
  have R0 := B.R0
  have C0 := H.C0
  obtain ⟨-, rt⟩ := ChainLyap.root H z
  have hv := rt (H.bv z)
  have hs := rt (H.bs z)
  have near := mid_near (e := e) H l0 hl z
  obtain ⟨P, hP⟩ : ∃ P, P = √(1 + Vq a W z) := ⟨_, rfl⟩
  have P0 : 0 ≤ P := by rw [hP]; exact sqrt_nonneg _
  rw [← hP] at hv hs near ⊢
  obtain ⟨y, hy⟩ : ∃ y, y = mid (e ^ 2) z := ⟨_, rfl⟩
  rw [rb_eq e0.ne', ← hy]
  rw [← hy] at near
  have ce0 : 0 < c * e := by positivity
  have k1 : ‖(Kh (c * e) b y - 1) z.2‖ ≤ 2 * R * c ^ 2 * (1 + C) * (e ^ 2 * P) := by
    have d := B.damp (c * e) ce0 ce b y
    have t : ‖Kh (c * e) b y - 1‖ ≤ 2 * R * (c * e) ^ 2 := by
      have x : Kh (c * e) b y - 1 = (Kh (c * e) b y - (1 - ((c * e) ^ 2 / 2) • S b y)) - ((c * e) ^ 2 / 2) • S b y := by abel
      rw [x]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have a1 : (c * e) ^ 2 / 2 * ‖S b y‖ ≤ (c * e) ^ 2 / 2 * R := by gcongr; exact B.bS b y
      have a2 : R * (c * e) ^ 4 ≤ R * (c * e) ^ 2 := by
        gcongr R * ?_; exact pow_le_pow_of_le_one ce0.le ce1 (by norm_num)
      have a3 : 0 ≤ R * (c * e) ^ 2 := by positivity
      linarith
    calc _ ≤ ‖Kh (c * e) b y - 1‖ * ‖z.2‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 2 * R * (c * e) ^ 2 * ((1 + C) * P) := by gcongr
      _ = _ := by ring
  have k2 : ‖e ^ 2 • s y‖ ≤ (1 + l) * (1 + C) * (e ^ 2 * P) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have a1 : ‖s y‖ ≤ (1 + C) * P + l * (1 * ((1 + C) * P)) := by
      have : s y = s z.1 + (s y - s z.1) := by abel
      rw [this]
      refine (norm_add_le _ _).trans (add_le_add hs (near.trans ?_))
      gcongr; exact pow_le_one₀ e0.le e1
    calc _ ≤ e ^ 2 * ((1 + C) * P + l * (1 * ((1 + C) * P))) := by gcongr
      _ = _ := by ring
  have k3 : ‖(e * c) • n b y‖ ≤ c * R * e := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc _ ≤ e * c * R := by gcongr; exact B.bn b y
      _ = _ := by ring
  refine (norm_add₃_le).trans ((add_le_add (add_le_add k1 k2) k3).trans ?_)
  have p1 : 0 ≤ (2 * R * c ^ 2 * (1 + C) + (1 + l) * (1 + C)) * e := by positivity
  have p2 : 0 ≤ c * R * (e ^ 2 * P) := by positivity
  linarith

/-- The coefficients of the refresh, also without friction. -/
theorem coef (g : 0 ≤ γr) {h : ℝ} (h0 : 0 ≤ h) (h1 : γr * h ≤ 1) :
    0 ≤ RefreshExpansion.ca γr h ∧ RefreshExpansion.ca γr h ≤ 1 ∧ |RefreshExpansion.ca γr h - 1 + γr * h| ≤ γr ^ 2 * h ^ 2 ∧
      RefreshExpansion.cs γr h ^ 2 ≤ 2 * γr * h := by
  have p : 0 ≤ γr * h := by positivity
  refine ⟨(exp_pos _).le, exp_le_one_iff.mpr (by linarith), ?_, ?_⟩
  · have := abs_exp_sub_one_sub_id_le (x := -γr * h) (by rw [neg_mul, abs_neg, abs_of_nonneg p]; exact h1)
    rw [show RefreshExpansion.ca γr h - 1 + γr * h = exp (-γr * h) - 1 - (-γr * h) by
      unfold RefreshExpansion.ca; ring]
    exact this.trans_eq (by ring)
  · have := add_one_le_exp (-2 * γr * h)
    unfold RefreshExpansion.cs
    rw [sq_sqrt (by linarith [exp_le_one_iff.mpr (by linarith : -2 * γr * h ≤ 0)])]
    linarith

end RTS.StrnKick
