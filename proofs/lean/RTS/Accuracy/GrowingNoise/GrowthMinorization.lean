import RTS.Accuracy.GrowingNoise.GrowthKernels

/-!
# A common part of the two-step kernel, from conditions on a ball (paper: `thm:minibatch`)

One batch of positive probability has to have a Lipschitz step, and only on a ball. The proof is that of `ChainStep.minor`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal NNReal

namespace RTS.GrowMinor

open GrowKernel RandomStep KineticRefresh RefreshExpansion StepSplitting SplitStep
open ChainStep (mid nv GG Pk gauss_minor cover map_aff)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {β : Type*} [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
  {ν : Measure β} [IsProbabilityMeasure ν] {γ : ℝ}

/-- Bounds for the step with batch `b` on the ball of radius `ρ`. -/
structure Loc (s : E → E) (n : β → E → E) (Kh : ℝ → β → E → E →L[ℝ] E) (h : ℝ) (b : β) (ρ l Cg : ℝ) : Prop where
  sn : ∀ y y', ‖y‖ ≤ ρ → ‖y'‖ ≤ ρ → ‖(s y + n b y) - (s y' + n b y')‖ ≤ l * ‖y - y'‖
  K1 : ∀ y, ‖y‖ ≤ ρ → ‖Kh h b y - (1 : E →L[ℝ] E)‖ ≤ l * h
  K2 : ∀ y y', ‖y‖ ≤ ρ → ‖y'‖ ≤ ρ → ‖Kh h b y - Kh h b y'‖ ≤ l * h * ‖y - y'‖
  gr : ∀ y, ‖s y + n b y‖ ≤ Cg * (1 + ‖y‖)
  Kc : ∀ y w, ‖Kh h b y w‖ ≤ ‖w‖

set_option maxHeartbeats 1000000 in
/-- **The two-step kernel has a common part** over all starts in a ball, for small steps. The radius `ρ'` on which the step
has to be Lipschitz depends on `ρ` and the growth constant only. -/
theorem minor (hγ : 0 < γ) {ρ Cg : ℝ} (ρ0 : 0 ≤ ρ) (Cg0 : 0 ≤ Cg) : ∃ ρ', 0 ≤ ρ' ∧ ∀ l, 0 ≤ l → ∃ h₁, 0 < h₁ ∧ h₁ ≤ 1 ∧
    ∀ h, 0 < h → h ≤ h₁ → ∀ (s : E → E) (n : β → E → E) (Kh : ℝ → β → E → E →L[ℝ] E), Msr s n (Kh h) →
      ∀ b, ν {b} ≠ 0 → Loc s n Kh h b ρ' l Cg → ∃ η : Measure (E × E), η ≠ 0 ∧
        ∀ z : E × E, ‖z‖ ≤ ρ → η ≤ (Pk s n ν Kh γ h ∘ₖ Pk s n ν Kh γ h) z := by
  obtain ⟨δ, δ0, δ1, m, m0, mt, cov⟩ := cover (E := E)
  let M₁ := ρ + Cg * (1 + 2 * ρ)
  have M10 : 0 ≤ M₁ := by positivity
  let X₁ := 2 * ρ + M₁
  have X10 : 0 ≤ X₁ := by positivity
  let ρ' := X₁ + Cg + 1
  have ρ'0 : 0 ≤ ρ' := by positivity
  refine ⟨ρ', ρ'0, fun l l0 => ?_⟩
  let Λ := l + l * (ρ' + X₁) + l + 1
  have Λ0 : 0 < Λ := by positivity
  refine ⟨min 1 (δ / Λ), by positivity, min_le_left _ _, fun h h0 hh s n Kh M b hb L => ?_⟩
  have hh1 : h ≤ 1 := hh.trans (min_le_left _ _)
  have hhδ : h * Λ ≤ δ := (le_div_iff₀ Λ0).mp (hh.trans (min_le_right _ _))
  have h21 : h ^ 2 ≤ h := by nlinarith
  have σ0 : 0 < cs γ h := cs_pos hγ h0
  have ca1 := ca_mem hγ h0.le
  let r := 2 / h * (ρ' + X₁)
  let M₂ := r + Cg * (1 + ρ')
  obtain ⟨c₁, c10, hc₁⟩ := gauss_minor (E := E) σ0 M₁ r
  obtain ⟨c₂, c20, hc₂⟩ := gauss_minor (E := E) σ0 M₂ 1
  let J := ENNReal.ofReal |(h / 2) ^ Module.finrank ℝ E|⁻¹
  have J0 : J ≠ 0 := by simp only [J, ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  let B : Set E := Metric.closedBall 0 1
  have mB : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  let lB : Measure E := volume.restrict B
  have lB0 : lB ≠ 0 := by
    intro hz
    have : volume B = 0 := by
      have := congrArg (fun μ : Measure E => μ Set.univ) hz
      simpa [lB] using this
    exact (Metric.measure_closedBall_pos volume (0 : E) one_pos).ne' this
  refine ⟨(ν {b} * c₁ * (ν {b} * c₂) * (J * m⁻¹)) • lB.prod lB, ?_, fun z hz => ?_⟩
  · intro hz
    have h := congrArg (fun μ : Measure (E × E) => μ Set.univ) hz
    beta_reduce at h
    rw [Measure.smul_apply, ← Set.univ_prod_univ, Measure.prod_prod, smul_eq_mul, Measure.coe_zero,
      Pi.zero_apply] at h
    have u : lB Set.univ ≠ 0 := fun h => lB0 (Measure.measure_univ_eq_zero.mp h)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hb c10) (mul_ne_zero hb c20))
      (mul_ne_zero J0 (ENNReal.inv_ne_zero.mpr mt))) (mul_ne_zero u u) h
  · refine Measure.le_iff.mpr fun A hA => ?_
    let P := Pk s n ν Kh γ h
    have mk : IsMarkovKernel P := Pk_markov M γ
    let g : E × E → ℝ≥0∞ := A.indicator fun _ => 1
    have mg : Measurable g := measurable_const.indicator hA
    have z1 : ‖z.1‖ ≤ ρ := (norm_fst_le z).trans hz
    have z2 : ‖z.2‖ ≤ ρ := (norm_snd_le z).trans hz
    have low : ∀ (f : E × E → ℝ≥0∞), Measurable f → ∀ y,
        ν {b} * ∫⁻ ξ, f (mv (GG s n Kh h b y) (ca γ h) (cs γ h) ξ) ∂stdGaussian E ≤ ∫⁻ y, f y ∂P y :=
      fun f mf y => by
        rw [lint_Pk M γ mf, mul_comm]
        exact Finset.single_le_sum (f := fun b => (∫⁻ ξ, f (mv (GG s n Kh h b y) (ca γ h) (cs γ h) ξ)
          ∂stdGaussian E) * ν {b}) (fun _ _ => zero_le) (mem_univ b)
    obtain ⟨x₁, hx₁⟩ : ∃ x, x = (GG s n Kh h b z).1 := ⟨_, rfl⟩
    obtain ⟨w₁, hw₁⟩ : ∃ w, w = (GG s n Kh h b z).2 := ⟨_, rfl⟩
    have half : ∀ {a u : E} {p q : ℝ}, ‖a‖ ≤ p → ‖u‖ ≤ q → 0 ≤ q → ‖a + (h / 2) • u‖ ≤ p + q :=
      fun {a u p q} ha hu q0 => by
        refine (norm_add_le _ _).trans (add_le_add ha ?_)
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
        calc _ ≤ 1 * q := by gcongr; linarith
          _ = q := one_mul q
    have bm : ‖mid h z‖ ≤ 2 * ρ := (half z1 z2 ρ0).trans (by linarith)
    have bn : ∀ y (w : E) {p q : ℝ}, ‖w‖ ≤ p → ‖y‖ ≤ q →
        ‖Kh h b y w + h • (s y + n b y)‖ ≤ p + Cg * (1 + q) := fun y w {p q} hw hy => by
      refine (norm_add_le _ _).trans (add_le_add ((L.Kc y w).trans hw) ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos h0]
      calc _ ≤ 1 * (Cg * (1 + ‖y‖)) := by gcongr; exact L.gr y
        _ ≤ _ := by rw [one_mul]; gcongr
    have bw : ‖w₁‖ ≤ M₁ := by rw [hw₁]; exact bn _ _ z2 bm
    have bx : ‖x₁‖ ≤ X₁ := by rw [hx₁]; exact half bm (by rw [hw₁] at bw; exact bw) M10
    -- the position after two steps as a function of the second midpoint
    let v : E → E := fun y => (2 / h) • (y - x₁)
    have mv' : ∀ y, mid h (x₁, v y) = y := fun y => by
      simp only [mid, v, smul_smul]
      rw [show h / 2 * (2 / h) = 1 by field_simp, one_smul]; abel
    let F : E → E := fun y => (GG s n Kh h b (x₁, v y)).1
    have mF : Measurable F := measurable_fst.comp ((GG_meas M b).comp (by fun_prop))
    have eF : ∀ y, F y = y + Kh h b y (y - x₁) + (h ^ 2 / 2) • (s y + n b y) := fun y => by
      simp only [F, GG, nv, mv']
      simp only [v, map_smul, smul_add, smul_smul]
      rw [show h / 2 * (2 / h) = 1 by field_simp, one_smul, show h / 2 * h = h ^ 2 / 2 by ring]; abel
    have F1 : ∀ y ∈ Metric.closedBall (0 : E) ρ', ∀ y' ∈ Metric.closedBall (0 : E) ρ',
        ‖F y - F y' - (2 : ℝ) • (y - y')‖ ≤ δ * ‖y - y'‖ := fun y hy y' hy' => by
      rw [mem_closedBall_zero_iff] at hy hy'
      have e : F y - F y' - (2 : ℝ) • (y - y') = (Kh h b y - (1 : E →L[ℝ] E)) (y - y') +
          (Kh h b y - Kh h b y') (y' - x₁) + (h ^ 2 / 2) • ((s y + n b y) - (s y' + n b y')) := by
        have q1 : (Kh h b y - (1 : E →L[ℝ] E)) (y - y') = Kh h b y (y - x₁) - Kh h b y (y' - x₁) - (y - y') := by
          rw [_root_.sub_apply, ← map_sub]; simp
        rw [eF, eF, q1, _root_.sub_apply]; module
      have nx : ‖y' - x₁‖ ≤ ρ' + X₁ := (norm_sub_le _ _).trans (add_le_add hy' bx)
      rw [e]
      calc _ ≤ l * h * ‖y - y'‖ + l * h * ‖y - y'‖ * (ρ' + X₁) + h ^ 2 / 2 * (l * ‖y - y'‖) := by
            refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
            · exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; exact L.K1 y hy)
            · exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; exact L.K2 y y' hy hy')
            · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]; gcongr; exact L.sn y y' hy hy'
        _ ≤ l * h * ‖y - y'‖ + l * h * ‖y - y'‖ * (ρ' + X₁) + h * (l * ‖y - y'‖) := by
            gcongr; linarith [sq_nonneg h]
        _ ≤ h * Λ * ‖y - y'‖ := by
            have := mul_nonneg h0.le (norm_nonneg (y - y'))
            simp only [Λ]; nlinarith
        _ ≤ _ := by gcongr
    have F0 : ‖F 0‖ + 1 ≤ ρ' := by
      rw [eF, zero_add, zero_sub]
      have a : ‖Kh h b 0 (-x₁)‖ ≤ X₁ := (L.Kc 0 (-x₁)).trans (by rw [norm_neg]; exact bx)
      have c : ‖(h ^ 2 / 2) • (s 0 + n b 0)‖ ≤ Cg := by
        have g := L.gr 0
        rw [norm_zero, add_zero, mul_one] at g
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
        exact (mul_le_of_le_one_left (norm_nonneg _) (by nlinarith)).trans g
      have := norm_add_le (Kh h b 0 (-x₁)) ((h ^ 2 / 2) • (s 0 + n b 0))
      simp only [ρ']; linarith
    -- the second step
    have st2 : ∀ y ∈ Metric.closedBall (0 : E) ρ', ν {b} * (c₂ * ∫⁻ u in B, g (F y, u)) ≤ ∫⁻ q, g q ∂P (x₁, v y) :=
      fun y hy => by
        rw [mem_closedBall_zero_iff] at hy
        have nv' : ‖v y‖ ≤ r := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
          simp only [r]; gcongr; exact (norm_sub_le _ _).trans (add_le_add hy bx)
        have b2 : ‖ca γ h • (GG s n Kh h b (x₁, v y)).2‖ ≤ M₂ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ca1.1]
          refine (mul_le_of_le_one_left (norm_nonneg _) ca1.2).trans ?_
          have := bn y (v y) nv' hy
          simp only [GG, nv, mv']; exact this
        refine le_trans ?_ (low g mg (x₁, v y))
        gcongr
        exact hc₂ _ b2 (fun u => g (F y, u)) (mg.comp (by fun_prop))
    -- the first step
    have mPg : Measurable fun y => ∫⁻ q, g q ∂P y := mg.lintegral_kernel
    have st1 : ν {b} * (c₁ * ∫⁻ u in Metric.closedBall 0 r, ∫⁻ q, g q ∂P (x₁, u)) ≤ ∫⁻ y, ∫⁻ q, g q ∂P y ∂P z := by
      refine le_trans ?_ (low _ mPg z)
      gcongr
      have b1 : ‖ca γ h • (GG s n Kh h b z).2‖ ≤ M₁ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ca1.1, ← hw₁]
        exact (mul_le_of_le_one_left (norm_nonneg _) ca1.2).trans bw
      have := hc₁ _ b1 (fun u => ∫⁻ q, g q ∂P (x₁, u)) (mPg.comp (by fun_prop))
      rw [hx₁] at this ⊢; exact this
    -- change variables to the midpoint
    let Q : E → Set E := fun u => F ⁻¹' {x | (x, u) ∈ A} ∩ Metric.closedBall 0 ρ'
    let y : E → E := fun u => x₁ + (h / 2) • u
    have vy : ∀ u, v (y u) = u := fun u => by
      simp only [v, y, add_sub_cancel_left, smul_smul]
      rw [show 2 / h * (h / 2) = 1 by field_simp, one_smul]
    have my : Measurable y := by fun_prop
    have mBρ : MeasurableSet (Metric.closedBall (0 : E) ρ') := Metric.isClosed_closedBall.measurableSet
    let G : E → ℝ≥0∞ := (Metric.closedBall (0 : E) ρ').indicator fun y => ∫⁻ u in B, g (F y, u)
    have mFu : Measurable fun p : E × E => g (F p.1, p.2) := mg.comp ((mF.comp measurable_fst).prodMk measurable_snd)
    have mG : Measurable G := (mFu.lintegral_prod_right').indicator mBρ
    have cv : ν {b} * c₂ * (J * ∫⁻ y, G y) ≤ ∫⁻ u in Metric.closedBall 0 r, ∫⁻ q, g q ∂P (x₁, u) := by
      have e : J * ∫⁻ y, G y = ∫⁻ u, G (y u) := by
        rw [← lintegral_map mG my, map_aff (by positivity : 0 < h / 2) x₁, lintegral_smul_measure, smul_eq_mul]
      rw [e, ← lintegral_const_mul _ (show Measurable fun u => G (y u) from mG.comp my), ← lintegral_indicator
          Metric.isClosed_closedBall.measurableSet]
      refine lintegral_mono fun u => ?_
      by_cases hy : y u ∈ Metric.closedBall (0 : E) ρ'
      · have hu : u ∈ Metric.closedBall (0 : E) r := by
          rw [mem_closedBall_zero_iff] at hy ⊢
          rw [← vy u, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
          simp only [r]; gcongr; exact (norm_sub_le _ _).trans (add_le_add hy bx)
        simp only [G, Set.indicator_of_mem hy, Set.indicator_of_mem hu]
        have := st2 _ hy
        rw [vy] at this; rwa [mul_assoc]
      · simp only [G, Set.indicator_of_notMem hy, mul_zero]; exact zero_le
    have fub : ∫⁻ y, G y = ∫⁻ u in B, volume (Q u) := by
      simp only [G]
      rw [lintegral_indicator mBρ, lintegral_lintegral_swap mFu.aemeasurable]
      refine lintegral_congr fun u => ?_
      have mS : MeasurableSet (F ⁻¹' {x | (x, u) ∈ A}) := mF (measurable_prodMk_right hA)
      have : (fun y => g (F y, u)) = (F ⁻¹' {x | (x, u) ∈ A}).indicator fun _ => 1 := rfl
      rw [this, lintegral_indicator_const mS, one_mul, Measure.restrict_apply mS]
    have fin : (lB.prod lB) A ≤ m * ∫⁻ u in B, volume (Q u) := by
      rw [Measure.prod_apply_symm hA, ← lintegral_const_mul' _ _ mt]
      refine lintegral_mono fun u => ?_
      have := cov F ρ' ρ'0 F1 F0 {x | (x, u) ∈ A}
      have mS : MeasurableSet {x | (x, u) ∈ A} := measurable_prodMk_right hA
      rw [show (fun x => (x, u)) ⁻¹' A = {x | (x, u) ∈ A} from rfl, Measure.restrict_apply mS]
      exact this
    have ind : ∀ q, (P q) A = ∫⁻ y, g y ∂P q := fun q => by
      simp only [g]; rw [lintegral_indicator_const hA, one_mul]
    calc _ = ν {b} * c₁ * (ν {b} * c₂) * (J * m⁻¹) * (lB.prod lB) A := by rw [Measure.smul_apply, smul_eq_mul]
      _ ≤ ν {b} * c₁ * (ν {b} * c₂) * (J * m⁻¹) * (m * ∫⁻ u in B, volume (Q u)) := by gcongr
      _ = ν {b} * (c₁ * (ν {b} * c₂ * (J * ∫⁻ y, G y))) := by
          rw [fub]
          have : m⁻¹ * m = 1 := ENNReal.inv_mul_cancel m0 mt
          calc _ = ν {b} * c₁ * (ν {b} * c₂) * J * (m⁻¹ * m) * ∫⁻ u in B, volume (Q u) := by ring
            _ = _ := by rw [this]; ring
      _ ≤ ν {b} * (c₁ * ∫⁻ u in Metric.closedBall 0 r, ∫⁻ q, g q ∂P (x₁, u)) := by gcongr
      _ ≤ _ := st1
      _ = _ := by
          rw [Kernel.comp_apply' _ _ _ hA]
          exact lintegral_congr fun q => (ind q).symm

end RTS.GrowMinor
