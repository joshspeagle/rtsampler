import RTS.Directional.MiniBatchBias.MiniBatchSecondOrder

/-!
# The mini-batch chain (paper: `thm:minibatch`)

Half a drift, the kick with a random batch, half a drift, then a full refresh. The two-step kernel
has a density bounded below, uniformly over starts in a ball, once the step is small.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal NNReal

namespace RTS.ChainStep

open GaussianStart StepExpansion RandomStep KineticRefresh RefreshExpansion StepSplitting SplitStep

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {V : E × E → ℝ} {Γ : Set E}
  {β : Type*} [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] {s : E → E} {n : β → E → E}
  {S : β → E → E →L[ℝ] E} {ν : Measure β} [IsProbabilityMeasure ν] {Kh : ℝ → β → E → E →L[ℝ] E} {h₀ R γ : ℝ}

/-- The drift, kick, drift with batch `b`: midpoint, new velocity, new state. -/
noncomputable def mid (h : ℝ) (z : E × E) : E := z.1 + (h / 2) • z.2
noncomputable def nv (s : E → E) (n : β → E → E) (Kh : ℝ → β → E → E →L[ℝ] E) (h : ℝ) (b : β) (z : E × E) : E :=
  Kh h b (mid h z) z.2 + h • (s (mid h z) + n b (mid h z))
noncomputable def GG (s : E → E) (n : β → E → E) (Kh : ℝ → β → E → E →L[ℝ] E) (h : ℝ) (b : β) (z : E × E) : E × E :=
  (mid h z + (h / 2) • nv s n Kh h b z, nv s n Kh h b z)

/-- The kernel of the chain. -/
noncomputable def Pk (s : E → E) (n : β → E → E) (ν : Measure β) (Kh : ℝ → β → E → E →L[ℝ] E) (γ h : ℝ) :
    Kernel (E × E) (E × E) := refresh E γ h ∘ₖ (drK E h ∘ₖ (kK s n ν Kh h ∘ₖ drK E h))

theorem Pk_markov (H : Noise V Γ s n S ν Kh h₀ R) (γ h : ℝ) : IsMarkovKernel (Pk s n ν Kh γ h) := by
  have : IsMarkovKernel (drK E h) := rk_markov (drF_meas h)
  have : IsMarkovKernel (kK s n ν Kh h) := rk_markov (kF_meas H h)
  unfold Pk; infer_instance

omit [IsProbabilityMeasure ν] in
theorem GG_meas (H : Noise V Γ s n S ν Kh h₀ R) (h : ℝ) (b : β) : Measurable (GG s n Kh h b) := by
  have c0 : Continuous fun z : E × E => mid h z := by unfold mid; fun_prop
  have i : Continuous fun x : E => ((x, 0) : E × E) := by fun_prop
  have c1 : Continuous s := (H.scs.1.continuous).comp i
  have c2 : Continuous (n b) := ((H.scn b).1.continuous).comp i
  have c3 : Continuous (nv s n Kh h b) :=
    (((H.mK h b).comp c0).clm_apply continuous_snd).add (((c1.comp c0).add (c2.comp c0)).const_smul h)
  exact ((c0.add (c3.const_smul (h / 2))).prodMk c3).measurable

theorem lint_drK (h : ℝ) {f : E × E → ℝ≥0∞} (mf : Measurable f) (z : E × E) :
    ∫⁻ y, f y ∂drK E h z = f (mid h z, z.2) := by
  rw [drK, lint_rk (drF_meas h) mf, lintegral_dirac]; rfl

/-- **One step of the chain on functions.** -/
theorem lint_Pk (H : Noise V Γ s n S ν Kh h₀ R) (h : ℝ) {f : E × E → ℝ≥0∞} (mf : Measurable f) (z : E × E) :
    ∫⁻ y, f y ∂Pk s n ν Kh γ h z =
      ∑ b, (∫⁻ ξ, f (mv (GG s n Kh h b z) (ca γ h) (cs γ h) ξ) ∂stdGaussian E) * ν {b} := by
  have m1 : Measurable fun z => ∫⁻ y, f y ∂refresh E γ h z := mf.lintegral_kernel
  have m2 : Measurable fun z => ∫⁻ y, (∫⁻ y, f y ∂refresh E γ h y) ∂drK E h z := m1.lintegral_kernel
  have m3 : Measurable fun z => ∫⁻ y, (∫⁻ y, (∫⁻ y, f y ∂refresh E γ h y) ∂drK E h y) ∂kK s n ν Kh h z :=
    m2.lintegral_kernel
  rw [Pk, Kernel.lintegral_comp _ _ _ mf, Kernel.lintegral_comp _ _ _ m1, Kernel.lintegral_comp _ _ _ m2,
    lint_drK h m3, kK, lint_rk (kF_meas H h) m2, lintegral_fintype]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [lint_drK h m1, refresh, lint_rk (mv_meas2 _ _) mf]
  rfl

theorem map_aff {σ : ℝ} (hσ : 0 < σ) (m : E) : (volume : Measure E).map (fun ξ : E => m + σ • ξ) =
    ENNReal.ofReal |σ ^ Module.finrank ℝ E|⁻¹ • volume := by
  have e : (fun ξ : E => m + σ • ξ) = (fun y => m + y) ∘ fun ξ => σ • ξ := rfl
  rw [e, ← Measure.map_map (by fun_prop) (by fun_prop), Measure.map_addHaar_smul _ hσ.ne',
    Measure.map_smul _ (by fun_prop), map_add_left_eq_self]
  simp [abs_inv]

/-- A shifted and scaled Gaussian has a density bounded below on bounded sets. -/
theorem gauss_minor {σ : ℝ} (hσ : 0 < σ) (M r : ℝ) : ∃ c : ℝ≥0∞, c ≠ 0 ∧ ∀ m : E, ‖m‖ ≤ M →
    ∀ f : E → ℝ≥0∞, Measurable f →
      c * ∫⁻ u in Metric.closedBall 0 r, f u ≤ ∫⁻ ξ, f (m + σ • ξ) ∂stdGaussian E := by
  let q := (r + M) / σ
  let c₀ := ENNReal.ofReal (exp (-(q ^ 2 / 2 + Module.finrank ℝ E / 2 * log (2 * π))))
  let J := ENNReal.ofReal |σ ^ Module.finrank ℝ E|⁻¹
  refine ⟨c₀ * J, mul_ne_zero (by simp [c₀, exp_pos]) (by simp [J]; positivity), fun m hm f mf => ?_⟩
  have ph : Measurable fun ξ : E => m + σ • ξ := by fun_prop
  have mp := map_aff hσ m
  have mB : MeasurableSet (Metric.closedBall (0 : E) r) := Metric.isClosed_closedBall.measurableSet
  have mL := measurable_L0 (E := E)
  let g : E → ℝ≥0∞ := (Metric.closedBall (0 : E) r).indicator f
  have mg : Measurable g := mf.indicator mB
  calc c₀ * J * ∫⁻ u in Metric.closedBall 0 r, f u = c₀ * ∫⁻ ξ, g (m + σ • ξ) := by
        rw [← lintegral_map mg ph, mp, lintegral_smul_measure, lintegral_indicator mB, smul_eq_mul, mul_assoc]
    _ = ∫⁻ ξ, c₀ * g (m + σ • ξ) := (lintegral_const_mul _ (mg.comp ph)).symm
    _ ≤ ∫⁻ ξ, ENNReal.ofReal (exp (-L0 ξ)) * f (m + σ • ξ) := by
        refine lintegral_mono fun ξ => ?_
        by_cases hx : m + σ • ξ ∈ Metric.closedBall (0 : E) r
        · simp only [g, Set.indicator_of_mem hx]
          gcongr
          refine ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (neg_le_neg ?_))
          have b : ‖ξ‖ ≤ q := by
            rw [mem_closedBall_zero_iff] at hx
            rw [le_div_iff₀ hσ]
            have e : σ • ξ = (m + σ • ξ) - m := by abel
            calc ‖ξ‖ * σ = ‖σ • ξ‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hσ, mul_comm]
              _ ≤ ‖m + σ • ξ‖ + ‖m‖ := by rw [e]; exact (norm_sub_le _ _).trans (by simp)
              _ ≤ _ := by linarith
          unfold L0; gcongr
        · simp only [g, Set.indicator_of_notMem hx, mul_zero]; exact zero_le
    _ = _ := by
        rw [← withDensity_L0]
        exact (lintegral_withDensity_eq_lintegral_mul volume (f := fun x : E => ENNReal.ofReal (exp (-L0 x)))
          (by fun_prop) (g := fun ξ => f (m + σ • ξ)) (mf.comp ph)).symm

/-- A map close to `y ↦ 2 y` on a ball covers a ball and does not lose mass. -/
theorem cover : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∃ m : ℝ≥0∞, m ≠ 0 ∧ m ≠ ⊤ ∧ ∀ (F : E → E) (ρ : ℝ), 0 ≤ ρ →
    (∀ y ∈ Metric.closedBall (0 : E) ρ, ∀ y' ∈ Metric.closedBall (0 : E) ρ,
      ‖F y - F y' - (2 : ℝ) • (y - y')‖ ≤ δ * ‖y - y'‖) → ‖F 0‖ + 1 ≤ ρ →
    ∀ A : Set E, volume (A ∩ Metric.closedBall 0 1) ≤ m * volume (F ⁻¹' A ∩ Metric.closedBall 0 ρ) := by
  let L : E →L[ℝ] E := (2 : ℝ) • ContinuousLinearMap.id ℝ E
  obtain ⟨m, hm⟩ : ∃ m : ℝ≥0, ENNReal.ofReal |L.det| < m := ENNReal.lt_iff_exists_nnreal_btwn.mp
    ENNReal.ofReal_lt_top |>.imp fun _ h => h.1
  have ev := addHaar_image_le_mul_of_det_lt (volume : Measure E) L hm
  obtain ⟨δ, ⟨hδ, hd1⟩, hd0⟩ := ((ev.and (nhdsWithin_le_nhds (Iic_mem_nhds zero_lt_one))).and
    self_mem_nhdsWithin).exists
  refine ⟨δ, by exact_mod_cast hd0, by exact_mod_cast hd1, m, ?_, ENNReal.coe_ne_top, fun F ρ ρ0 hF h0 A => ?_⟩
  · intro h; rw [h] at hm; exact not_lt_zero hm
  have ap : ApproximatesLinearOn F L (Metric.closedBall 0 ρ) δ := fun y hy y' hy' => by
    simpa [L] using hF y hy y' hy'
  let inv : L.NonlinearRightInverse :=
    { toFun := fun y => (1 / 2 : ℝ) • y
      nnNorm := 1 / 2
      bound' := fun y => by rw [norm_smul]; norm_num
      right_inv' := fun y => by simp [L, smul_smul] }
  have sj := ap.surjOn_closedBall_of_nonlinearRightInverse inv ρ0 subset_rfl
  have cov : Metric.closedBall (0 : E) 1 ⊆ F '' Metric.closedBall 0 ρ := by
    refine fun x hx => sj ?_
    rw [mem_closedBall_zero_iff] at hx
    rw [Metric.mem_closedBall, dist_eq_norm]
    have d1 : (δ : ℝ) ≤ 1 := by exact_mod_cast hd1
    have e : (((inv.nnNorm : ℝ≥0) : ℝ))⁻¹ = 2 := by simp [inv]
    rw [e]
    calc _ ≤ ‖x‖ + ‖F 0‖ := norm_sub_le _ _
      _ ≤ 1 * ρ := by linarith
      _ ≤ _ := by gcongr; linarith
  have sub : A ∩ Metric.closedBall 0 1 ⊆ F '' (F ⁻¹' A ∩ Metric.closedBall 0 ρ) := by
    rintro x ⟨hA, hx⟩
    obtain ⟨y, hy, rfl⟩ := cov hx
    exact ⟨y, ⟨hA, hy⟩, rfl⟩
  exact (measure_mono sub).trans (hδ _ F (ap.mono_set Set.inter_subset_right))

/-- Lipschitz bounds in the position for the score, the noise and the damping. -/
structure Lip (s : E → E) (n : β → E → E) (Kh : ℝ → β → E → E →L[ℝ] E) (h₀ R l : ℝ) : Prop where
  l0 : 0 ≤ l
  sn : ∀ b x y, ‖(s x + n b x) - (s y + n b y)‖ ≤ l * ‖x - y‖
  K : ∀ h, 0 < h → h ≤ h₀ → ∀ b x y, ‖Kh h b x - Kh h b y‖ ≤ R * h * ‖x - y‖

/-- **The two-step kernel has a common part** over all starts in a ball, for small steps. -/
theorem minor (H : Noise V Γ s n S ν Kh h₀ R) {l : ℝ} (Li : Lip s n Kh h₀ R l) (h00 : 0 < h₀) (hγ : 0 < γ)
    (ρ : ℝ) (ρ0 : 0 ≤ ρ) : ∃ h₁, 0 < h₁ ∧ h₁ ≤ h₀ ∧ ∀ h, 0 < h → h ≤ h₁ → ∃ η : Measure (E × E), η ≠ 0 ∧
      ∀ z : E × E, ‖z‖ ≤ ρ → η ≤ (Pk s n ν Kh γ h ∘ₖ Pk s n ν Kh γ h) z := by
  have R0 := H.R0
  have l0 := Li.l0
  -- a batch with positive probability
  obtain ⟨b, hb⟩ : ∃ b, ν {b} ≠ 0 := by
    by_contra hh; push_neg at hh
    have : ν Set.univ = 0 := by
      rw [← lintegral_one, lintegral_fintype]; simp [hh]
    simp at this
  obtain ⟨δ, δ0, δ1, m, m0, mt, cov⟩ := cover (E := E)
  let D₀ := ‖s 0 + n b 0‖
  have D0 : 0 ≤ D₀ := norm_nonneg _
  have sn : ∀ y, ‖s y + n b y‖ ≤ D₀ + l * ‖y‖ := fun y => by
    have := Li.sn b y 0
    rw [sub_zero] at this
    calc _ = ‖(s y + n b y - (s 0 + n b 0)) + (s 0 + n b 0)‖ := by congr 1; abel
      _ ≤ _ := (norm_add_le _ _).trans (by linarith)
  let M₁ := (1 + 2 * R) * ρ + (D₀ + l * (2 * ρ))
  have M10 : 0 ≤ M₁ := by positivity
  let X₁ := 2 * ρ + M₁
  have X10 : 0 ≤ X₁ := by positivity
  let ρ' := (1 + 2 * R) * X₁ + D₀ + 1
  have ρ'0 : 0 ≤ ρ' := by positivity
  let Λ := 2 * R + R * (ρ' + X₁) + l + 1
  have Λ0 : 0 < Λ := by positivity
  refine ⟨min h₀ (min 1 (δ / Λ)), by positivity, min_le_left _ _, fun h h0 hh => ?_⟩
  have hh0 : h ≤ h₀ := hh.trans (min_le_left _ _)
  have hh1 : h ≤ 1 := hh.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hhδ : h * Λ ≤ δ := (le_div_iff₀ Λ0).mp (hh.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have h21 : h ^ 2 ≤ h := by nlinarith
  have h41 : h ^ 4 ≤ h := by nlinarith [pow_nonneg h0.le 2, pow_le_one₀ (n := 2) h0.le hh1]
  have K1 : ∀ x, ‖Kh h b x - (1 : E →L[ℝ] E)‖ ≤ 2 * R * h := fun x => by
    have a := H.damp h h0 hh0 b x
    have c := H.bS b x
    have e : Kh h b x - (1 : E →L[ℝ] E) = (Kh h b x - (1 - (h ^ 2 / 2) • S b x)) - (h ^ 2 / 2) • S b x := by abel
    rw [e]
    calc _ ≤ ‖Kh h b x - (1 - (h ^ 2 / 2) • S b x)‖ + ‖(h ^ 2 / 2) • S b x‖ := norm_sub_le _ _
      _ ≤ R * h ^ 4 + h ^ 2 / 2 * R := by
          refine add_le_add a ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]; gcongr
      _ ≤ _ := by nlinarith
  have K2 : ∀ x (w : E), ‖Kh h b x w‖ ≤ (1 + 2 * R) * ‖w‖ := fun x w => by
    have e : Kh h b x w = (Kh h b x - (1 : E →L[ℝ] E)) w + w := by
      rw [_root_.sub_apply]; simp
    rw [e]
    calc _ ≤ ‖(Kh h b x - (1 : E →L[ℝ] E)) w‖ + ‖w‖ := norm_add_le _ _
      _ ≤ 2 * R * h * ‖w‖ + ‖w‖ := by
          gcongr; exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; exact K1 x)
      _ ≤ 2 * R * 1 * ‖w‖ + ‖w‖ := by gcongr
      _ = _ := by ring
  have σ0 : 0 < cs γ h := cs_pos hγ h0
  have ca1 := ca_mem hγ h0.le
  let r := 2 / h * (ρ' + X₁)
  let M₂ := (1 + 2 * R) * r + (D₀ + l * ρ')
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
    have mk : IsMarkovKernel P := Pk_markov H γ h
    let g : E × E → ℝ≥0∞ := A.indicator fun _ => 1
    have mg : Measurable g := measurable_const.indicator hA
    have z1 : ‖z.1‖ ≤ ρ := (norm_fst_le z).trans hz
    have z2 : ‖z.2‖ ≤ ρ := (norm_snd_le z).trans hz
    have low : ∀ (f : E × E → ℝ≥0∞), Measurable f → ∀ y,
        ν {b} * ∫⁻ ξ, f (mv (GG s n Kh h b y) (ca γ h) (cs γ h) ξ) ∂stdGaussian E ≤ ∫⁻ y, f y ∂P y :=
      fun f mf y => by
        rw [lint_Pk H h mf, mul_comm]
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
        ‖Kh h b y w + h • (s y + n b y)‖ ≤ (1 + 2 * R) * p + (D₀ + l * q) := fun y w {p q} hw hy => by
      refine (norm_add_le _ _).trans (add_le_add ((K2 y w).trans (by gcongr)) ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos h0]
      calc _ ≤ 1 * (D₀ + l * ‖y‖) := by gcongr; exact sn y
        _ ≤ _ := by rw [one_mul]; gcongr
    have bw : ‖w₁‖ ≤ M₁ := by rw [hw₁]; exact bn _ _ z2 bm
    have bx : ‖x₁‖ ≤ X₁ := by rw [hx₁]; exact half bm (by rw [hw₁] at bw; exact bw) M10
    -- the position after two steps as a function of the second midpoint
    let v : E → E := fun y => (2 / h) • (y - x₁)
    have mv' : ∀ y, mid h (x₁, v y) = y := fun y => by
      simp only [mid, v, smul_smul]
      rw [show h / 2 * (2 / h) = 1 by field_simp, one_smul]; abel
    let F : E → E := fun y => (GG s n Kh h b (x₁, v y)).1
    have mF : Measurable F := measurable_fst.comp ((GG_meas H h b).comp (by fun_prop))
    have eF : ∀ y, F y = y + Kh h b y (y - x₁) + (h ^ 2 / 2) • (s y + n b y) := fun y => by
      simp only [F, GG, nv, mv']
      simp only [v, map_smul, smul_add, smul_smul]
      rw [show h / 2 * (2 / h) = 1 by field_simp, one_smul, show h / 2 * h = h ^ 2 / 2 by ring]; abel
    have F1 : ∀ y ∈ Metric.closedBall (0 : E) ρ', ∀ y' ∈ Metric.closedBall (0 : E) ρ',
        ‖F y - F y' - (2 : ℝ) • (y - y')‖ ≤ δ * ‖y - y'‖ := fun y hy y' hy' => by
      rw [mem_closedBall_zero_iff] at hy'
      have e : F y - F y' - (2 : ℝ) • (y - y') = (Kh h b y - (1 : E →L[ℝ] E)) (y - y') +
          (Kh h b y - Kh h b y') (y' - x₁) + (h ^ 2 / 2) • ((s y + n b y) - (s y' + n b y')) := by
        have q1 : (Kh h b y - (1 : E →L[ℝ] E)) (y - y') = Kh h b y (y - x₁) - Kh h b y (y' - x₁) - (y - y') := by
          rw [_root_.sub_apply, ← map_sub]; simp
        rw [eF, eF, q1, _root_.sub_apply]; module
      have nx : ‖y' - x₁‖ ≤ ρ' + X₁ := (norm_sub_le _ _).trans (add_le_add hy' bx)
      rw [e]
      calc _ ≤ 2 * R * h * ‖y - y'‖ + R * h * ‖y - y'‖ * (ρ' + X₁) + h ^ 2 / 2 * (l * ‖y - y'‖) := by
            refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
            · exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; exact K1 y)
            · exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; exact Li.K h h0 hh0 b y y')
            · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]; gcongr; exact Li.sn b y y'
        _ ≤ 2 * R * h * ‖y - y'‖ + R * h * ‖y - y'‖ * (ρ' + X₁) + h * (l * ‖y - y'‖) := by
            gcongr; linarith [sq_nonneg h]
        _ ≤ h * Λ * ‖y - y'‖ := by
            have := mul_nonneg h0.le (norm_nonneg (y - y'))
            simp only [Λ]; nlinarith
        _ ≤ _ := by gcongr
    have F0 : ‖F 0‖ + 1 ≤ ρ' := by
      rw [eF, zero_add, zero_sub]
      have a : ‖Kh h b 0 (-x₁)‖ ≤ (1 + 2 * R) * X₁ := (K2 0 (-x₁)).trans (by rw [norm_neg]; gcongr)
      have c : ‖(h ^ 2 / 2) • (s 0 + n b 0)‖ ≤ D₀ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
        exact mul_le_of_le_one_left D0 (by nlinarith)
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
      rw [e, ← lintegral_const_mul _ (show Measurable fun u => G (y u) from mG.comp my), ← lintegral_indicator Metric.isClosed_closedBall.measurableSet]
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

end RTS.ChainStep
