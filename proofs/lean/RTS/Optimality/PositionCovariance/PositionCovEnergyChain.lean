import RTS.Optimality.StrongBatchNoise.StrongNoiseEnergyChain
import RTS.Optimality.PositionCovariance.PositionCovDrift
import RTS.Optimality.PositionCovariance.PositionCovExpansion

/-!
# The energy along the chain when the covariance of the batch noise depends on the position (paper: `thm:strong-general`)

`kick_mean`: the mean of the kick is the force and the friction matrix `(c² / 2) A y` at the midpoint `y` of the step, up to `O(e⁴)`.
`Sk_drift`: the weight `(1 + e² V) ^ (θ / e²)` contracts along the chain with batch noise `(c / e) n_b` and the step `e ^ 2`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.CovaKick

open StepLyap GrowWeight ChainStep RefreshExpansion KineticRefresh StrnExpand StrnDrift StepSplitting GrowKernel StrnKick CovaStep

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {V : E × E → ℝ} {Γ : Set E}
  {β : Type*} [Fintype β] [MeasurableSpace β] {s g : E → E} {W : E → ℝ} {n : β → E → E} {S : β → E → E →L[ℝ] E}
  {ν : Measure β} {Kh : ℝ → β → E → E →L[ℝ] E} {A : E → E →L[ℝ] E} {h₀ R c γ γr a κ K κ₁ K₁ L C l e Am : ℝ}

/-- **The kick acts on average as the force and a friction matrix**, which is evaluated at the midpoint `mid (e ^ 2) z` of the step. -/
theorem kick_mean [MeasurableSingletonClass β] [IsProbabilityMeasure ν] (H : Conf s g W γ a κ K L C)
    (B : Noise V Γ s n S ν Kh h₀ R) (cv : ∀ x w, ∑ b, ν.real {b} • ⟪n b x, w⟫ • n b x = A x w) (l0 : 0 ≤ l)
    (hl : ∀ x y, ‖s x - s y‖ ≤ l * ‖x - y‖) (c0 : 0 < c) (e0 : 0 < e) (ce : c * e ≤ h₀) (z : E × E) :
    ‖∑ b, ν.real {b} • rb s n Kh c e z b - e ^ 2 • (s z.1 - (c ^ 2 / 2) • A (mid (e ^ 2) z) z.2)‖ ≤
      (R * c ^ 4 * (1 + C) + l * (1 + C)) * e ^ 4 * √(1 + Vq a W z) := by
  have R0 := B.R0
  have hv := (ChainLyap.root H z).2 (H.bv z)
  have near := mid_near (e := e) H l0 hl z
  obtain ⟨P, hP⟩ : ∃ P, P = √(1 + Vq a W z) := ⟨_, rfl⟩
  rw [← hP] at hv near ⊢
  obtain ⟨y, hy⟩ : ∃ y, y = mid (e ^ 2) z := ⟨_, rfl⟩
  rw [← hy] at near ⊢
  have m := GrowAverage.mass ν
  let D : β → E := fun b => (Kh (c * e) b y - ((1 : E →L[ℝ] E) - ((c * e) ^ 2 / 2) • S b y)) z.2
  have t : ∀ b, ν.real {b} • rb s n Kh c e z b = ν.real {b} • D b - ((c * e) ^ 2 / 2) • (ν.real {b} • S b y z.2) +
      ν.real {b} • (e ^ 2 • s y) + (e * c) • (ν.real {b} • n b y) := fun b => by
    rw [rb_eq e0.ne', ← hy]
    simp only [D, _root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]
    module
  have x : ∑ b, ν.real {b} • rb s n Kh c e z b - e ^ 2 • (s z.1 - (c ^ 2 / 2) • A y z.2) =
      ∑ b, ν.real {b} • D b + e ^ 2 • (s y - s z.1) := by
    simp only [t]
    rw [sum_add_distrib, sum_add_distrib, sum_sub_distrib, ← smul_sum, ← smul_sum, ← sum_smul, m, B.mean, B.cov, cv]
    module
  rw [x]
  refine (norm_add_le _ _).trans ?_
  have a1 : ‖∑ b, ν.real {b} • D b‖ ≤ R * (c * e) ^ 4 * ((1 + C) * P) := by
    calc _ ≤ ∑ b, ν.real {b} * (R * (c * e) ^ 4 * ((1 + C) * P)) := by
          refine norm_sum_le_of_le _ fun b _ => ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
          refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
          exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul (B.damp (c * e) (by positivity) ce b y) hv (norm_nonneg _) (by positivity))
      _ = _ := by rw [← sum_mul, m, one_mul]
  have a2 : ‖e ^ 2 • (s y - s z.1)‖ ≤ e ^ 2 * (l * (e ^ 2 * ((1 + C) * P))) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]; gcongr
  linarith

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSingletonClass β] [IsProbabilityMeasure ν]

/-- **The weight contracts along the chain**, for every refresh friction `γr ≥ 0`. The dissipation inequality `hd` is assumed for the
friction matrix at every point `y`, because the kick uses the midpoint of the step. -/
theorem Sk_drift (H : Conf s g W γ a κ K L C) (B : Noise (Vq a W) Γ s n S ν Kh h₀ R) (h00 : 0 < h₀)
    (cv : ∀ x w, ∑ b, ν.real {b} • ⟪n b x, w⟫ • n b x = A x w) (hA : ∀ x, ‖A x‖ ≤ Am) (κ0 : 0 < κ₁)
    (K0 : 0 ≤ K₁) (hd : ∀ (y : E) (z : E × E), 2 * ⟪z.2 + a • z.1, s z.1 - frc γr c A y z.2 + a • z.2⟫ + ⟪z.2, g z.1⟫ ≤
      -κ₁ * Vq a W z + K₁) (l0 : 0 ≤ l) (hl : ∀ x y, ‖s x - s y‖ ≤ l * ‖x - y‖) (g1 : 0 ≤ γr) (c0 : 0 < c) :
    ∃ θ₀, 0 < θ₀ ∧ ∀ θ, 0 < θ → θ ≤ θ₀ → ∃ e₁, 0 < e₁ ∧ e₁ ≤ 1 ∧ ∃ c₁, 0 < c₁ ∧ ∃ D, 0 ≤ D ∧ ∀ e, 0 < e → e ≤ e₁ →
      ∀ z, ∫⁻ y, ENNReal.ofReal (wt θ (e ^ 2) (Vq a W y)) ∂Sk s n ν Kh c γr e z ≤
        ENNReal.ofReal ((1 - c₁ * e ^ 2) * wt θ (e ^ 2) (Vq a W z) + D * e ^ 2) := by
  have R0 := B.R0
  have C0 := H.C0
  obtain ⟨R₁, h₁⟩ : ∃ x, x = 2 * R * c ^ 2 * (1 + C) + (1 + l) * (1 + C) + c * R := ⟨_, rfl⟩
  have R₁0 : 0 ≤ R₁ := by rw [h₁]; positivity
  obtain ⟨R₂, h₂⟩ : ∃ x, x = R * c ^ 4 * (1 + C) + l * (1 + C) := ⟨_, rfl⟩
  have R₂0 : 0 ≤ R₂ := by rw [h₂]; positivity
  have g3 : 0 ≤ γr ^ 2 := sq_nonneg _
  have Am0 : 0 ≤ Am := (norm_nonneg _).trans (hA 0)
  obtain ⟨θ₀, θ₀0, F⟩ := CovaDrift.drift (ν := ν) (R := R₁ + R₂ + γr ^ 2) (Bw := (1 + c ^ 2 / 2 * Am) * (1 + C)) H κ0 K0 g1 (by positivity)
    (by positivity)
  refine ⟨θ₀, θ₀0, fun θ θ0 hθ => ?_⟩
  obtain ⟨e₁, e10, e11, c₁, c10, D, D0, G⟩ := F θ θ0 hθ
  refine ⟨min e₁ (min (h₀ / c) (min (1 / c) (1 / (1 + γr)))), by positivity, (min_le_left _ _).trans e11, c₁, c10, D, D0,
    fun e e0 he z => ?_⟩
  have he1 : e ≤ e₁ := he.trans (min_le_left _ _)
  have e1 : e ≤ 1 := he1.trans e11
  have ce : c * e ≤ h₀ := by
    have := (le_div_iff₀ c0).mp (he.trans ((min_le_right _ _).trans (min_le_left _ _))); linarith
  have ce1 : c * e ≤ 1 := by
    have := (le_div_iff₀ c0).mp (he.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))); linarith
  have ge : γr * e ^ 2 ≤ 1 := by
    have x := (le_div_iff₀ (by positivity)).mp (he.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    have y : e ^ 2 ≤ e := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left y g1]
  obtain ⟨a1, a2, a3, a4⟩ := coef g1 (sq_nonneg e) ge
  have P0 := sqrt_nonneg (1 + Vq a W z)
  have k1 := kick_size H B l0 hl c0 e0 e1 ce ce1 z
  have k2 := kick_mean H B cv l0 hl c0 e0 ce z
  -- the mean of the kick
  have nw : ‖s z.1 - (c ^ 2 / 2) • A (mid (e ^ 2) z) z.2‖ ≤ (1 + c ^ 2 / 2 * Am) * (1 + C) * √(1 + Vq a W z) := by
    obtain ⟨-, rt⟩ := ChainLyap.root H z
    have hv := rt (H.bv z)
    have hs := rt (H.bs z)
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have b1 : ‖A (mid (e ^ 2) z) z.2‖ ≤ Am * ((1 + C) * √(1 + Vq a W z)) :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hA _) hv (norm_nonneg _) Am0)
    have b2 := mul_le_mul_of_nonneg_left b1 (by positivity : 0 ≤ c ^ 2 / 2)
    linarith
  have ds : 2 * ⟪z.2 + a • z.1, s z.1 - (c ^ 2 / 2) • A (mid (e ^ 2) z) z.2 - γr • z.2 + a • z.2⟫ + ⟪z.2, g z.1⟫ ≤
      -κ₁ * Vq a W z + K₁ := by
    have := hd (mid (e ^ 2) z) z
    rw [frc_apply] at this
    rwa [show s z.1 - (c ^ 2 / 2) • A (mid (e ^ 2) z) z.2 - γr • z.2 = s z.1 - (γr • z.2 + (c ^ 2 / 2) • A (mid (e ^ 2) z) z.2) by abel]
  rw [← h₁] at k1
  rw [← h₂] at k2
  have fin := G e e0 he1 z _ _ (rb s n Kh c e z) _ a1 a2
    (a3.trans (by
      have : (0 : ℝ) ≤ (R₁ + R₂) * e ^ 4 := by positivity
      nlinarith)) a4
    (fun b => (k1 b).trans (by gcongr; linarith)) (k2.trans (by gcongr; linarith)) nw ds
  refine le_trans (le_of_eq ?_) fin
  rw [Sk, lint_Pk (Kh := fun _ => Kh (c * e)) (msr_noise B (c / e) (c * e)) γr
    (f := fun y => ENNReal.ofReal (wt θ (e ^ 2) (Vq a W y))) ((wt_meas θ _).comp (Vq_cont H).measurable).ennreal_ofReal]
  refine sum_congr rfl fun b _ => ?_
  congr 1
  refine lintegral_congr fun ξ => ?_
  have : mv (GG s (fun b y => (c / e) • n b y) (fun _ => Kh (c * e)) (e ^ 2) b z) (RefreshExpansion.ca γr (e ^ 2))
      (RefreshExpansion.cs γr (e ^ 2)) ξ =
      nxt (e ^ 2) (RefreshExpansion.ca γr (e ^ 2)) (RefreshExpansion.cs γr (e ^ 2)) z (rb s n Kh c e z b) ξ := by
    refine Prod.ext ?_ ?_
    · simp only [mv, GG, nxt, rb]
      rw [show mid (e ^ 2) z = z.1 + (e ^ 2 / 2) • z.2 from rfl]; module
    · simp only [mv, GG, nxt, rb, add_sub_cancel]
  rw [this]

end RTS.CovaKick
