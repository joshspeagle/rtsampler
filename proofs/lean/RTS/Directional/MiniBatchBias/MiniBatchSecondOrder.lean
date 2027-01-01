import RTS.Directional.MiniBatchBias.MiniBatchBiasFormula

/-!
# The bias of the mini-batch step to second order (paper: `thm:minibatch`)

`Sys` collects the conditions on the target (a smooth score with bounded derivatives and a Lyapunov
function), `Noise` those on the batch noise, its estimated covariance and the damping, and `Prd`
says that `pr` has score `s`. With `Γ` a lattice the target lives on a torus, with `Γ = {0}` on the
whole space.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.MinibatchBias

open DerivNorm ChainPoisson ChainGenerator StepExpansion CurveTaylor RandomStep GaussIBP StepBias KineticRefresh
  RefreshExpansion StepSplitting SplitStep BiasTerm BiasFormula

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {V : E × E → ℝ} {Γ : Set E} {Cv γ κ K θ₀ : ℝ} {n₀ : ℕ}
  {Sb : ℕ → ℝ} {s : E → E} {pr : Measure E}

theorem quad_of_sys (H : Sys s Sb γ V κ K θ₀ Cv n₀ Γ) : Quad V Cv :=
  ⟨H.lyap.cont, H.lyap.nonneg, H.lyap.Cv0, H.lyap.slow, fun z =>
    (le_add_of_nonneg_right (sq_nonneg _)).trans (H.grow z)⟩

theorem expands_congr {h₀ : ℝ} {k : ℝ → Kernel (E × E) (E × E)} {p₁ p₂ p₃ q : (E × E → ℝ) → E × E → ℝ}
    (h : Expands V Γ h₀ k p₁ p₂ p₃) (e : ∀ φ, Test V Γ φ → p₁ φ = q φ) : Expands V Γ h₀ k q p₂ p₃ :=
  ⟨h.tame, fun φ hφ => e φ hφ ▸ h.test₁ φ hφ, h.test₂, h.test₃, fun φ hφ => by
    have := h.rem φ hφ; rwa [e φ hφ] at this⟩

variable {β : Type*} [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] {n : β → E → E}
  {S : β → E → E →L[ℝ] E} {ν : Measure β} [IsProbabilityMeasure ν] {Kh : ℝ → β → E → E →L[ℝ] E} {h₀ R : ℝ}

/-- The third-order coefficient of the full-gradient step. -/
noncomputable def T0 (s : E → E) (γ : ℝ) (φ : E × E → ℝ) (z : E × E) : ℝ := (palF (tO γ) tA (tF s)).2.2 φ z

/-- **The mini-batch bias.** Every stationary law with a bounded exponential moment has the mean `E g + h² b + O(h³)`, where
`b = -E T₀ φ - E (noise term) φ`, for every solution `φ` of the Poisson equation. -/
theorem bias_every (Y : Sys s Sb γ V κ K θ₀ Cv n₀ Γ) (P : Prd V Γ s pr) (H : Noise V Γ s n S ν Kh h₀ R)
    (hh : h₀ ≤ 1) {θ : ℝ} (hθ : 0 < θ) {B : ℝ} (hB : 0 ≤ B) {g φ : E × E → ℝ} (hg : Test V Γ g) (t : Test V Γ φ)
    (e : ∀ z, gen s γ φ z = g z - ∫ y, g y ∂pr.prod (stdGaussian E)) :
    ∃ C, 0 ≤ C ∧ ∀ h, 0 < h → h ≤ h₀ → ∀ μ : Measure (E × E), IsProbabilityMeasure μ →
      Stat Γ (Qk s n ν Kh γ h) μ → ∫⁻ z, ENNReal.ofReal (exp (θ * V z)) ∂μ ≤ ENNReal.ofReal B →
      |∫ z, g z ∂μ - (∫ z, g z ∂pr.prod (stdGaussian E) +
        h ^ 2 * (-∫ z, T0 s γ φ z ∂pr.prod (stdGaussian E) -
          ∫ z, noiseTerm s n S ν φ z ∂pr.prod (stdGaussian E)))| ≤ C * h ^ 3 := by
  have Q := quad_of_sys Y
  obtain ⟨mk, ex⟩ := Qk_expands Q Y.fric hh H
  have ex' := expands_congr ex fun φ hφ => (step_coeffs (γ := γ) Q H ⟨φ, hφ⟩).1
  have hρ : Ref V Γ s γ (pr.prod (stdGaussian E)) :=
    ⟨by have := P.prob; infer_instance, P.int, fun φ hφ => int_gen Q P H hφ γ⟩
  obtain ⟨C, C0, hC⟩ := bias Y hρ hh ex' (fun φ hφ => second_mean Q P H γ hφ) hθ hB hg t e
  refine ⟨C, C0, fun h h0 h1 μ hμ hs hm => ?_⟩
  have := hC h h0 h1 μ hμ hs hm
  rw [third_mean Q P H γ t] at this
  refine le_trans (le_of_eq ?_) this
  congr 1
  simp only [T0]; ring

/-- The noise term vanishes when the third moments of the noise and the correlation of the noise with
its estimated covariance vanish, apart from the drag on the score. -/
theorem noiseTerm_symm (H : Noise V Γ s n S ν Kh h₀ R) {φ : E × E → ℝ} (hV : ∀ z, 0 ≤ V z) (h : SC V φ)
    (z : E × E)
    (h3 : ∀ a b c : E, ∑ i, ν.real {i} * (⟪n i z.1, a⟫ * ⟪n i z.1, b⟫ * ⟪n i z.1, c⟫) = 0)
    (h2 : ∀ a b w : E, ∑ i, ν.real {i} * (⟪S i z.1 w, a⟫ * ⟪n i z.1, b⟫) = 0) :
    noiseTerm s n S ν φ z = 1 / 4 * fderiv ℝ φ z (0, ∑ i, ν.real {i} • S i z.1 (s z.1)) := by
  let b := stdOrthonormalBasis ℝ E
  -- a derivative along the noise field is a sum over a basis
  have ex : ∀ (c : E), ((0 : E), c) = ∑ j, ⟪c, b j⟫ • ((0 : E), b j) := fun c => by
    have := congrArg (ContinuousLinearMap.inr ℝ E E) (b.sum_repr' c)
    rw [_root_.map_sum] at this
    simp only [map_smul] at this
    rw [← show _ = ((0 : E), c) from this]
    exact Finset.sum_congr rfl fun j _ => by rw [real_inner_comm]; rfl
  have scd : ∀ j {ψ : E × E → ℝ}, SC V ψ → SC V (dir (0, b j) ψ) := fun j ψ hψ => SC_dir hV _ hψ
  have dif : ∀ {ψ : E × E → ℝ}, SC V ψ → ∀ z, DifferentiableAt ℝ ψ z := fun hψ z =>
    (hψ.1.differentiable (by simp)).differentiableAt
  -- fields that depend on the position alone behave as constants
  have fr : ∀ i {ψ : E × E → ℝ}, SC V ψ → ∀ w : E, fderiv ℝ (along (nf n i) ψ) z (0, w) =
      ∑ j, ⟪n i z.1, b j⟫ * fderiv ℝ (dir (0, b j) ψ) z (0, w) := fun i ψ hψ w => by
    have q : ∀ (Y : E × E → E × E), ContDiff ℝ ∞ Y → (∀ x v w, Y (x, v) = Y (x, w)) →
        fderiv ℝ Y z (0, w) = 0 := fun Y hY hs => fderiv_froz hY fun t => by
      obtain ⟨x, v⟩ := z
      have : ((x, v) : E × E) + t • ((0 : E), w) = (x, v + t • w) := by simp
      rw [this]; exact hs _ _ _
    have e1 : fderiv ℝ (along (nf n i) ψ) z (0, w) =
        fderiv ℝ (fderiv ℝ ψ) z (0, w) (nf n i z) + fderiv ℝ ψ z (fderiv ℝ (nf n i) z (0, w)) :=
      fderiv_along hψ.1 (fld_nf hV H i).sc.1 z _
    rw [e1, q _ (fld_nf hV H i).sc.1 (fun _ _ _ => rfl), map_zero, add_zero, nf, ex (n i z.1), _root_.map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e2 : fderiv ℝ (dir (0, b j) ψ) z (0, w) =
        fderiv ℝ (fderiv ℝ ψ) z (0, w) (0, b j) + fderiv ℝ ψ z (fderiv ℝ (fun _ => ((0 : E), b j)) z (0, w)) :=
      fderiv_along hψ.1 contDiff_const z _
    have e3 : fderiv ℝ (fun _ : E × E => ((0 : E), b j)) z (0, w) = 0 := by simp
    rw [map_smul, smul_eq_mul, e2, e3, map_zero, add_zero]
  have sca : ∀ i {ψ : E × E → ℝ}, SC V ψ → SC V (along (nf n i) ψ) := fun i ψ hψ =>
    hψ.along (fld_nf hV H i).sc
  have ev : ∀ (ψ : E × E → ℝ) (c : E), fderiv ℝ ψ z (0, c) = ∑ j, ⟪c, b j⟫ * fderiv ℝ ψ z (0, b j) :=
    fun ψ c => by rw [ex, _root_.map_sum]; simp only [map_smul, smul_eq_mul]
  have cube : ∑ i, ν.real {i} * along (nf n i) (along (nf n i) (along (nf n i) φ)) z = 0 := by
    have c1 : ∀ i, along (nf n i) (along (nf n i) (along (nf n i) φ)) z =
        ∑ j, ∑ k, ∑ l, (⟪n i z.1, b j⟫ * ⟪n i z.1, b k⟫ * ⟪n i z.1, b l⟫) *
          fderiv ℝ (dir (0, b k) (dir (0, b l) φ)) z (0, b j) := fun i => by
      have F : Fields V Γ (velN E) (nf n) (fun _ _ => (0 : E × E)) (R ^ 2) := by
        refine ⟨by positivity, fun i => (fld_nf hV H i).sc, fun _ => SC.const hV _, fun i => (fld_nf hV H i).inv,
          fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun i y w hw => ?_, fun i y => ?_, fun i y => ?_⟩
        · have : w.1 = 0 := hw
          simp [nf, this]
        · rw [nf, norm_up]
          have a := H.bn i y.1
          have v := hV y
          calc _ ≤ R ^ 2 := by gcongr
            _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith)
        · have v := hV y
          have : 0 ≤ R ^ 2 * (1 + V y) := mul_nonneg (by positivity) (by linarith)
          exact (by simp : ‖(0 : E × E)‖ ^ 2 = 0).le.trans this
      rw [← (frozen F h i z).2.2.2.1]
      have lin : ∀ {ψ : E × E → ℝ} (c : E), dir (0, c) ψ = fun y => ∑ j, ⟪c, b j⟫ * dir (0, b j) ψ y :=
        fun {ψ} c => funext fun y => by
          rw [dir, ex c, _root_.map_sum]; simp only [map_smul, smul_eq_mul]; rfl
      have pull : ∀ (a : Fin (Module.finrank ℝ E) → ℝ) (f : Fin (Module.finrank ℝ E) → E × E → ℝ),
          (∀ k, SC V (f k)) → ∀ j, dir (0, b j) (fun y => ∑ k, a k * f k y) =
            fun y => ∑ k, a k * dir (0, b j) (f k) y := fun a f hf j => funext fun y => by
        rw [dir, fderiv_fun_sum fun k _ => (dif (hf k) y).const_mul (a k), _root_.sum_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [fderiv_const_mul (dif (hf k) y)]; rfl
      have w1 : dir (nf n i z) φ = fun y => ∑ l, ⟪n i z.1, b l⟫ * dir (0, b l) φ y := lin _
      have w2 : dir (nf n i z) (dir (nf n i z) φ) = fun y => ∑ k, ⟪n i z.1, b k⟫ *
          ∑ l, ⟪n i z.1, b l⟫ * dir (0, b k) (dir (0, b l) φ) y := by
        rw [w1]
        refine (lin (n i z.1)).trans (funext fun y => Finset.sum_congr rfl fun k _ => ?_)
        rw [pull _ _ (fun l => scd l h)]
      have s3 : ∀ k, SC V fun y => ∑ l, ⟪n i z.1, b l⟫ * dir (0, b k) (dir (0, b l) φ) y := fun k =>
        SC.sum _ hV fun l _ => (scd k (scd l h)).smul _
      rw [w2]
      refine (congrFun (lin (n i z.1)) z).trans (Finset.sum_congr rfl fun j _ => ?_)
      rw [pull _ _ s3, mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pull _ _ (fun l => scd k (scd l h)), mul_sum, mul_sum]
      exact Finset.sum_congr rfl fun l _ => by simp only [dir]; ring
    simp only [c1, mul_sum]
    rw [Finset.sum_comm]; refine sum_eq_zero fun j _ => ?_
    rw [Finset.sum_comm]; refine sum_eq_zero fun k _ => ?_
    rw [Finset.sum_comm]; refine sum_eq_zero fun l _ => ?_
    simp only [← mul_assoc]
    rw [← sum_mul]
    have := h3 (b j) (b k) (b l)
    simp only [← mul_assoc] at this
    rw [this, zero_mul]
  have mix : ∑ i, ν.real {i} * fderiv ℝ (along (nf n i) φ) z (0, S i z.1 z.2) = 0 := by
    have c1 : ∀ i, fderiv ℝ (along (nf n i) φ) z (0, S i z.1 z.2) =
        ∑ j, ∑ k, (⟪S i z.1 z.2, b k⟫ * ⟪n i z.1, b j⟫) * fderiv ℝ (dir (0, b j) φ) z (0, b k) := fun i => by
      rw [fr i h]
      refine sum_congr rfl fun j _ => ?_
      rw [ev (dir (0, b j) φ), mul_sum]
      exact sum_congr rfl fun k _ => by ring
    simp only [c1, mul_sum]
    rw [Finset.sum_comm]; refine sum_eq_zero fun j _ => ?_
    rw [Finset.sum_comm]; refine sum_eq_zero fun k _ => ?_
    simp only [← mul_assoc]
    rw [← sum_mul]
    have := h2 (b k) (b j) z.2
    simp only [← mul_assoc] at this
    rw [this, zero_mul]
  have drag : fderiv ℝ φ z (0, ∑ i, ν.real {i} • S i z.1 (s z.1)) =
      ∑ i, ν.real {i} * fderiv ℝ φ z (0, S i z.1 (s z.1)) := by
    have : ((0 : E), ∑ i, ν.real {i} • S i z.1 (s z.1)) = ∑ i, ν.real {i} • ((0 : E), S i z.1 (s z.1)) := by
      have := _root_.map_sum (ContinuousLinearMap.inr ℝ E E) (fun i => ν.real {i} • S i z.1 (s z.1)) univ
      simp only [map_smul] at this
      exact this
    rw [this, _root_.map_sum]; simp only [map_smul, smul_eq_mul]
  have sp : noiseTerm s n S ν φ z = 1 / 4 * ∑ i, ν.real {i} * fderiv ℝ φ z (0, S i z.1 (s z.1)) +
      1 / 6 * ∑ i, ν.real {i} * along (nf n i) (along (nf n i) (along (nf n i) φ)) z -
      1 / 2 * ∑ i, ν.real {i} * fderiv ℝ (along (nf n i) φ) z (0, S i z.1 z.2) := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [sp, cube, mix, ← drag]; ring

end RTS.MinibatchBias

alias RTS.NfxBias.bias_every := RTS.MinibatchBias.bias_every
