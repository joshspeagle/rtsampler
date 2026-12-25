import RTS.Optimality.StrongBatchNoise.StrongNoiseEnergy
import RTS.Optimality.StrongBatchNoise.StrongNoiseStepExpansion

/-!
# The energy along the chain with strong noise (paper: `thm:strong-general`)

`Sk_drift`: the weight `(1 + e² V) ^ (θ / e²)` contracts along the chain with batch noise `(c / e) n_b` and the step `e ^ 2`, for
every refresh friction `γ_r ≥ 0`. The friction in the energy is `γ_r + c² q / 2`, and its second part comes from the batches.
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

/-- The kick acts on average as the force and a friction. -/
theorem kick_mean [MeasurableSingletonClass β] [IsProbabilityMeasure ν] (H : Conf s g W γ a κ K L C)
    (B : Noise V Γ s n S ν Kh h₀ R) (iso : ∀ x w, ∑ b, ν.real {b} • ⟪n b x, w⟫ • n b x = q • w) (l0 : 0 ≤ l)
    (hl : ∀ x y, ‖s x - s y‖ ≤ l * ‖x - y‖) (c0 : 0 < c) (e0 : 0 < e) (ce : c * e ≤ h₀) (z : E × E) :
    ‖∑ b, ν.real {b} • rb s n Kh c e z b - e ^ 2 • (s z.1 - (c ^ 2 * q / 2) • z.2)‖ ≤
      (R * c ^ 4 * (1 + C) + l * (1 + C)) * e ^ 4 * √(1 + Vq a W z) := by
  have R0 := B.R0
  have hv := (ChainLyap.root H z).2 (H.bv z)
  have near := mid_near (e := e) H l0 hl z
  obtain ⟨P, hP⟩ : ∃ P, P = √(1 + Vq a W z) := ⟨_, rfl⟩
  rw [← hP] at hv near ⊢
  obtain ⟨y, hy⟩ : ∃ y, y = mid (e ^ 2) z := ⟨_, rfl⟩
  rw [← hy] at near
  have m := GrowAverage.mass ν
  let A : β → E := fun b => (Kh (c * e) b y - ((1 : E →L[ℝ] E) - ((c * e) ^ 2 / 2) • S b y)) z.2
  have t : ∀ b, ν.real {b} • rb s n Kh c e z b = ν.real {b} • A b - ((c * e) ^ 2 / 2) • (ν.real {b} • S b y z.2) +
      ν.real {b} • (e ^ 2 • s y) + (e * c) • (ν.real {b} • n b y) := fun b => by
    rw [rb_eq e0.ne', ← hy]
    simp only [A, _root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]
    module
  have x : ∑ b, ν.real {b} • rb s n Kh c e z b - e ^ 2 • (s z.1 - (c ^ 2 * q / 2) • z.2) =
      ∑ b, ν.real {b} • A b + e ^ 2 • (s y - s z.1) := by
    simp only [t]
    rw [sum_add_distrib, sum_add_distrib, sum_sub_distrib, ← smul_sum, ← smul_sum, ← sum_smul, m, B.mean, B.cov, iso]
    module
  rw [x]
  refine (norm_add_le _ _).trans ?_
  have a1 : ‖∑ b, ν.real {b} • A b‖ ≤ R * (c * e) ^ 4 * ((1 + C) * P) := by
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

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSingletonClass β] [IsProbabilityMeasure ν]

/-- **The weight contracts along the chain**, for every refresh friction `γr ≥ 0`. -/
theorem Sk_drift (H : Conf s g W (γr + c ^ 2 * q / 2) a κ K L C) (B : Noise (Vq a W) Γ s n S ν Kh h₀ R) (h00 : 0 < h₀)
    (iso : ∀ x w, ∑ b, ν.real {b} • ⟪n b x, w⟫ • n b x = q • w) (q0 : 0 ≤ q) (l0 : 0 ≤ l)
    (hl : ∀ x y, ‖s x - s y‖ ≤ l * ‖x - y‖) (g1 : 0 ≤ γr) (c0 : 0 < c) :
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
  obtain ⟨θ₀, θ₀0, F⟩ := drift (ν := ν) (R := R₁ + R₂ + γr ^ 2) H g1 (by positivity) (by positivity)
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
  have k2 := kick_mean H B iso l0 hl c0 e0 ce z
  rw [← h₁] at k1
  rw [← h₂] at k2
  have fin := G e e0 he1 z _ _ (rb s n Kh c e z) a1 a2
    (a3.trans (by
      have : (0 : ℝ) ≤ (R₁ + R₂) * e ^ 4 := by positivity
      nlinarith)) a4
    (fun b => (k1 b).trans (by gcongr; linarith)) (k2.trans (by gcongr; linarith))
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

end RTS.StrnKick
