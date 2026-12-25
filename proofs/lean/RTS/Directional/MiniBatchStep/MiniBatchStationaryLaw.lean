import RTS.Directional.MiniBatchStep.MiniBatchEnergyBound
import RTS.Directional.Harris.HarrisExistence
import RTS.Concentration.FixedStep.StationaryExponentialMoments
import RTS.Basics.Gaussian.ReferenceSamplerLaws

/-!
# The stationary law of the mini-batch chain (paper: `thm:minibatch`)

For every small step the chain has a stationary law, unique up to the translations that leave the force
unchanged. Its exponential moments are bounded uniformly in the step, and the palindromic form of the
chain has a stationary law with the same positions.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.StationaryLaw

open StepLyap ChainLyap ChainStep StepSplitting SplitStep RefreshExpansion KineticRefresh RandomStep StepExpansion StepBias
  HarrisKernel HarrisLaw ChainDecay

/-- The drift of the energy as a drift of its exponential. -/
theorem exp_drift {κ K θ : ℝ} (κ0 : 0 < κ) (K0 : 0 ≤ K) (θ0 : 0 < θ) : ∃ c C : ℝ, 0 < c ∧ c < 1 ∧ 0 < C ∧
    ∀ h, 0 < h → h ≤ 1 → ∀ V, 0 ≤ V → exp (θ * ((1 - κ * h) * V + K * h)) ≤ (1 - c * h) * exp (θ * V) + C * h := by
  obtain ⟨M, hM⟩ : ∃ M, M = (K + 1) / κ := ⟨_, rfl⟩
  have c0 : 0 < θ / (1 + θ) := by positivity
  have c1 : θ / (1 + θ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  refine ⟨θ / (1 + θ), exp (θ * M) * (θ * K * exp (θ * K) + 1), c0, c1, by positivity, fun h h0 h1 V V0 => ?_⟩
  rcases le_or_gt M V with hV | hV
  · have x : K + 1 ≤ κ * V := by rw [hM, div_le_iff₀ κ0] at hV; linarith
    have y : exp (θ * ((1 - κ * h) * V + K * h)) ≤ exp (-(θ * h)) * exp (θ * V) := by
      rw [← exp_add]; refine exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_left x (by positivity : 0 ≤ θ * h)
      linarith
    have w : exp (-(θ * h)) ≤ 1 - θ / (1 + θ) * h := by
      have u : 0 < θ * h := by positivity
      rw [exp_neg]
      calc (exp (θ * h))⁻¹ ≤ (θ * h + 1)⁻¹ := by gcongr; exact add_one_le_exp _
        _ = 1 - θ * h / (1 + θ * h) := by field_simp; ring
        _ ≤ 1 - θ * h / (1 + θ) := by gcongr; exact mul_le_of_le_one_right θ0.le h1
        _ = _ := by ring
    have z := mul_le_mul_of_nonneg_right w (exp_pos (θ * V)).le
    have : 0 ≤ exp (θ * M) * (θ * K * exp (θ * K) + 1) * h := by positivity
    linarith
  · have k0 : 0 ≤ θ * K * h := by positivity
    have x : exp (θ * K * h) ≤ 1 + θ * K * h * exp (θ * K) := by
      have a := add_one_le_exp (-(θ * K * h))
      have b := mul_le_mul_of_nonneg_right a (exp_pos (θ * K * h)).le
      rw [← exp_add, neg_add_cancel, exp_zero] at b
      have d : exp (θ * K * h) ≤ exp (θ * K) := exp_le_exp.mpr (mul_le_of_le_one_right (by positivity) h1)
      have := mul_le_mul_of_nonneg_left d k0
      linarith
    have y : exp (θ * ((1 - κ * h) * V + K * h)) ≤ exp (θ * V) * exp (θ * K * h) := by
      rw [← exp_add]; refine exp_le_exp.mpr ?_
      have : 0 ≤ θ * (κ * h * V) := by positivity
      linarith
    have z : exp (θ * V) ≤ exp (θ * M) := exp_le_exp.mpr (by gcongr)
    have e0 := exp_pos (θ * V)
    have p : 0 ≤ (θ * K * exp (θ * K) + 1) * h := by positivity
    have q := mul_le_mul_of_nonneg_right z p
    have r := mul_le_mul_of_nonneg_left x e0.le
    have t : θ / (1 + θ) * h * exp (θ * V) ≤ 1 * h * exp (θ * V) := by gcongr
    linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {s g : E → E} {W : E → ℝ} {γ a κ K L C : ℝ} {Γ : Set E}

/-- A measurable choice of representatives for the translations. -/
structure Red (Γ : Set E) (r : E → E) : Prop where
  meas : Measurable r
  mem : ∀ x, r x - x ∈ Γ
  can : ∀ g ∈ Γ, ∀ x, r (x + g) = r x

/-- Extended functions unchanged by the translations. -/
def InvE (Γ : Set E) (f : E × E → ℝ≥0∞) : Prop := ∀ g ∈ Γ, ∀ z : E × E, f (z + (g, 0)) = f z

/-- Representatives in phase space. -/
def rr (r : E → E) (z : E × E) : E × E := (r z.1, z.2)

variable {r : E → E}

omit [FiniteDimensional ℝ E] [BorelSpace E] [InnerProductSpace ℝ E] in
theorem rr_meas (hr : Red Γ r) : Measurable (rr r) := (hr.meas.comp measurable_fst).prodMk measurable_snd

omit [FiniteDimensional ℝ E] [BorelSpace E] [InnerProductSpace ℝ E] in
theorem rr_inv (hr : Red Γ r) {f : E × E → ℝ≥0∞} (hf : InvE Γ f) (z : E × E) : f (rr r z) = f z := by
  have := hf _ (hr.mem z.1) z
  rw [← this]; congr 1
  exact Prod.ext (by simp [rr]) (by simp [rr])

omit [FiniteDimensional ℝ E] [BorelSpace E] [InnerProductSpace ℝ E] in
theorem inv_rr (hr : Red Γ r) (f : E × E → ℝ≥0∞) : InvE Γ fun z => f (rr r z) := fun g hg z => by
  simp only [rr, Prod.fst_add, Prod.snd_add, add_zero, hr.can g hg]

variable {β : Type*} [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] {n : β → E → E}
  {S : β → E → E →L[ℝ] E} {ν : Measure β} [IsProbabilityMeasure ν] {Kh : ℝ → β → E → E →L[ℝ] E} {h₀ R : ℝ}

/-- Half a drift, the kick, half a drift. -/
noncomputable def Mk (s : E → E) (n : β → E → E) (ν : Measure β) (Kh : ℝ → β → E → E →L[ℝ] E) (h : ℝ) :
    Kernel (E × E) (E × E) := drK E h ∘ₖ (kK s n ν Kh h ∘ₖ drK E h)

section maps
variable {V : E × E → ℝ}

theorem Mk_markov (H : Noise V Γ s n S ν Kh h₀ R) (h : ℝ) : IsMarkovKernel (Mk s n ν Kh h) := by
  have : IsMarkovKernel (drK E h) := rk_markov (drF_meas h)
  have : IsMarkovKernel (kK s n ν Kh h) := rk_markov (kF_meas H h)
  unfold Mk; infer_instance

theorem lint_O (γ h : ℝ) {f : E × E → ℝ≥0∞} (mf : Measurable f) (z : E × E) :
    ∫⁻ y, f y ∂refresh E γ h z = ∫⁻ ξ, f (mv z (ca γ h) (cs γ h) ξ) ∂stdGaussian E := by
  rw [refresh, lint_rk (mv_meas2 _ _) mf]

omit [IsProbabilityMeasure ν] in
theorem lint_M [IsProbabilityMeasure ν] (H : Noise V Γ s n S ν Kh h₀ R) (h : ℝ) {f : E × E → ℝ≥0∞} (mf : Measurable f)
    (z : E × E) : ∫⁻ y, f y ∂Mk s n ν Kh h z = ∑ b, f (GG s n Kh h b z) * ν {b} := by
  have m2 : Measurable fun z => ∫⁻ y, f y ∂drK E h z := mf.lintegral_kernel
  have m3 : Measurable fun z => ∫⁻ y, (∫⁻ y, f y ∂drK E h y) ∂kK s n ν Kh h z := m2.lintegral_kernel
  rw [Mk, Kernel.lintegral_comp _ _ _ mf, Kernel.lintegral_comp _ _ _ m2,
    lint_drK h m3, kK, lint_rk (kF_meas H h) m2, lintegral_fintype]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [lint_drK h mf]; rfl

theorem inv_O (γ h : ℝ) {f : E × E → ℝ≥0∞} (mf : Measurable f) (hf : InvE Γ f) :
    InvE Γ fun z => ∫⁻ y, f y ∂refresh E γ h z := fun g hg z => by
  beta_reduce
  rw [lint_O γ h mf, lint_O γ h mf]
  refine lintegral_congr fun ξ => ?_
  rw [← hf g hg (mv z (ca γ h) (cs γ h) ξ)]; congr 1
  exact Prod.ext (by simp [mv]) (by simp [mv])

theorem inv_M (H : Noise V Γ s n S ν Kh h₀ R) (pK : ∀ h b, ∀ g ∈ Γ, ∀ x, Kh h b (x + g) = Kh h b x) (h : ℝ)
    {f : E × E → ℝ≥0∞} (mf : Measurable f) (hf : InvE Γ f) :
    InvE Γ fun z => ∫⁻ y, f y ∂Mk s n ν Kh h z := fun g hg z => by
  beta_reduce
  rw [lint_M H h mf, lint_M H h mf]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← hf g hg (GG s n Kh h b z)]; congr 2
  have m : mid h (z + (g, 0)) = mid h z + g := by simp only [mid, Prod.fst_add, Prod.snd_add, add_zero]; abel
  have v : nv s n Kh h b (z + (g, 0)) = nv s n Kh h b z := by
    simp only [nv, m, pK h b g hg, H.ps g hg, H.pn b g hg, Prod.snd_add, add_zero]
  refine Prod.ext ?_ ?_
  · simp only [GG, m, v, Prod.fst_add]; abel
  · simp only [GG, v, Prod.snd_add, add_zero]

theorem lint_P (H : Noise V Γ s n S ν Kh h₀ R) (γ h : ℝ) {f : E × E → ℝ≥0∞} (mf : Measurable f) (z : E × E) :
    ∫⁻ y, f y ∂Pk s n ν Kh γ h z = ∫⁻ y, ∫⁻ x, f x ∂refresh E γ h y ∂Mk s n ν Kh h z := by
  have := Mk_markov H h
  exact Kernel.lintegral_comp (refresh E γ h) (Mk s n ν Kh h) z mf

theorem inv_P (H : Noise V Γ s n S ν Kh h₀ R) (pK : ∀ h b, ∀ g ∈ Γ, ∀ x, Kh h b (x + g) = Kh h b x) (γ h : ℝ)
    {f : E × E → ℝ≥0∞} (mf : Measurable f) (hf : InvE Γ f) :
    InvE Γ fun z => ∫⁻ y, f y ∂Pk s n ν Kh γ h z := by
  simp only [lint_P H γ h mf]
  exact inv_M H pK h mf.lintegral_kernel (inv_O γ h mf hf)

/-- Two half refreshes make one refresh. -/
theorem half_half (hγ : 0 < γ) {h : ℝ} (hh : 0 < h) {f : E × E → ℝ≥0∞} (mf : Measurable f) (z : E × E) :
    ∫⁻ y, ∫⁻ x, f x ∂refresh E (γ / 2) h y ∂refresh E (γ / 2) h z = ∫⁻ y, f y ∂refresh E γ h z := by
  have mO : Measurable fun y => ∫⁻ x, f x ∂refresh E (γ / 2) h y := mf.lintegral_kernel
  rw [lint_O _ _ mO, lint_O _ _ mf]
  simp only [lint_O _ _ mf]
  obtain ⟨c, hc⟩ : ∃ c, c = ca (γ / 2) h := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = cs (γ / 2) h := ⟨_, rfl⟩
  have e1 : ca γ h = c * c := by rw [hc, ca, ca, ← exp_add]; congr 1; ring
  have e2 := cs_sq (half_pos hγ) hh.le
  have e3 := cs_sq hγ hh.le
  rw [← hc, ← hσ] at e2
  rw [e1] at e3
  have e4 : cs γ h ^ 2 = (c * σ) ^ 2 + σ ^ 2 := by linear_combination e3 - (c ^ 2 + 1) * e2
  have G := Reference.gauss_shift (E := E) e4 ((c * c) • z.2)
  rw [← hc, ← hσ, e1]
  have mp : Measurable fun v : E => f (z.1, v) := mf.comp (by fun_prop)
  calc _ = ∫⁻ p : E × E, f (z.1, (c * c) • z.2 + ((c * σ) • p.1 + σ • p.2))
        ∂(stdGaussian E).prod (stdGaussian E) := by
        have mm : Measurable fun p : E × E => f (z.1, (c * c) • z.2 + ((c * σ) • p.1 + σ • p.2)) :=
          mf.comp (by fun_prop)
        rw [lintegral_prod _ mm.aemeasurable]
        refine lintegral_congr fun ξ => lintegral_congr fun ζ => ?_
        congr 1
        refine Prod.ext rfl ?_
        simp only [mv]; module
    _ = ∫⁻ v, f (z.1, v) ∂((stdGaussian E).prod (stdGaussian E)).map
          fun p => (c * c) • z.2 + ((c * σ) • p.1 + σ • p.2) := (lintegral_map mp (by fun_prop)).symm
    _ = _ := by rw [G, lintegral_map mp (by fun_prop)]; rfl

end maps

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem quad (H : Conf s g W γ a κ K L C) [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] :
    ∃ Cv, Quad (Vq a W : E × E → ℝ) Cv := by
  obtain ⟨Cv, Cv0, slow⟩ := Vq_slow H
  have C0 := H.C0
  refine ⟨Cv + C, Vq_cont H, Vq_nonneg H, by positivity, fun z w => (slow z w).trans ?_, fun z => (H.bv z).trans ?_⟩
  · have : 0 ≤ C * (1 + ‖w‖ ^ 2) := by positivity
    linarith
  · have := mul_nonneg Cv0 (by linarith [Vq_nonneg H z] : 0 ≤ 1 + Vq a W z)
    linarith

set_option maxHeartbeats 1000000 in
/-- **Existence, uniqueness, moments, and the palindromic form.** -/
theorem law (H : Conf s g W γ a κ K L C) (N : Noise (Vq a W) Γ s n S ν Kh h₀ R) (h00 : 0 < h₀) (h01 : h₀ ≤ 1) {l : ℝ}
    (Li : Lip s n Kh h₀ R l) (hl : ∀ x y, ‖s x - s y‖ ≤ l * ‖x - y‖)
    (pK : ∀ h b, ∀ g ∈ Γ, ∀ x, Kh h b (x + g) = Kh h b x) (pV : Inv Γ (Vq a W)) (rec : Rec Γ (Vq a W))
    (hr : Red Γ r) :
    ∃ h₁ θ B : ℝ, 0 < h₁ ∧ h₁ ≤ h₀ ∧ 0 < θ ∧ 0 ≤ B ∧ ∀ h, 0 < h → h ≤ h₁ →
      (∃ μ : Measure (E × E), IsProbabilityMeasure μ ∧ Stat Γ (Pk s n ν Kh γ h) μ) ∧
      (∀ μ μ' : Measure (E × E), IsProbabilityMeasure μ → IsProbabilityMeasure μ' → Stat Γ (Pk s n ν Kh γ h) μ →
        Stat Γ (Pk s n ν Kh γ h) μ' → ∀ f : E × E → ℝ≥0∞, Measurable f → InvE Γ f → ∫⁻ z, f z ∂μ = ∫⁻ z, f z ∂μ') ∧
      ∀ μ : Measure (E × E), IsProbabilityMeasure μ → Stat Γ (Pk s n ν Kh γ h) μ →
        ∫⁻ z, ENNReal.ofReal (exp (θ * Vq a W z)) ∂μ ≤ ENNReal.ofReal B ∧
        ∃ μ' : Measure (E × E), IsProbabilityMeasure μ' ∧ Stat Γ (Qk s n ν Kh γ h) μ' ∧
          ∫⁻ z, ENNReal.ofReal (exp (θ * Vq a W z)) ∂μ' ≤ ENNReal.ofReal B ∧
          ∀ f : E → ℝ≥0∞, Measurable f → (∀ g ∈ Γ, ∀ x, f (x + g) = f x) →
            ∫⁻ z, f z.1 ∂μ' = ∫⁻ z, f z.1 ∂μ := by
  have hγ := H.γ0
  have V0 := Vq_nonneg H
  have mV := (Vq_cont H).measurable
  obtain ⟨Cv, Q⟩ := quad H
  obtain ⟨κ', K', θ₀, h₁, κ0, κ1, K0, θ0, h10, h11, h12, F⟩ := lyap_Pk H N h00 Li.l0 hl
  obtain ⟨c, D, c0, c1, D0, ed⟩ := exp_drift κ0 (by positivity : 0 ≤ 2 * K') θ0
  -- a smaller exponent for the palindromic form
  have eO := refresh_expands Q (half_pos hγ) Γ (h₀ := h₀)
  have eA := dr_expands (Γ := Γ) Q h01
  have eK := kk_expands Q h01 N
  have i1 : ∀ h, IsMarkovKernel (drK E h) := fun h => rk_markov (drF_meas h)
  have i2 : ∀ h, IsMarkovKernel (kK s n ν Kh h) := fun h => rk_markov (kF_meas N h)
  have T := (((eA.comp h01 mV eK).comp h01 mV eA).comp h01 mV eO).tame θ₀ θ0
  obtain ⟨θ', A, θ'0, A0, hA⟩ := T
  -- the small set
  obtain ⟨Rw, hRw⟩ : ∃ Rw, Rw = 4 * D / c + 1 := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ := rec (max (log Rw / θ₀) (Vq a W (0 : E × E)))
  obtain ⟨h₂, h20, h21, mi⟩ := minor N Li h00 hγ (max ρ 0) (le_max_right _ _)
  refine ⟨min h₁ h₂, min θ₀ θ', max (D / c) (A * (D / c)), by positivity, (min_le_right _ _).trans h21,
    by positivity, by positivity, fun h hp hh => ?_⟩
  have hh1 := hh.trans (min_le_left _ _)
  have hh2 := hh.trans (min_le_right _ _)
  have h1 := hh1.trans h11
  have hh0 := hh1.trans h12
  let P := Pk s n ν Kh γ h
  have mk : IsMarkovKernel P := Pk_markov N γ h
  have mkM := Mk_markov N h
  have G : ∀ z : E × E, 0 ≤ Vq a W z := V0
  have kh : 0 ≤ 1 - κ' * h := by nlinarith
  have kh1 : 1 - κ' * h ≤ 1 := by nlinarith [mul_pos κ0 hp]
  let w : E × E → ℝ := fun z => exp (θ₀ * Vq a W z)
  have mw : Measurable w := by fun_prop
  have iw : InvE Γ fun z => ENNReal.ofReal (w z) := fun g hg z => by simp only [w, pV g hg z]
  -- one and two steps
  have d1 : ∀ z, ∫⁻ y, ENNReal.ofReal (w y) ∂P z ≤ ENNReal.ofReal ((1 - c * h) * w z + D * h) := fun z => by
    refine (F h hp hh1 θ₀ θ0.le le_rfl z).trans (ENNReal.ofReal_le_ofReal (le_trans ?_ (ed h hp h1 _ (V0 z))))
    refine exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ θ0.le)
    nlinarith [mul_nonneg K0 hp.le]
  have d2 : ∀ z, ∫⁻ x, ∫⁻ y, ENNReal.ofReal (w y) ∂P x ∂P z ≤ ENNReal.ofReal ((1 - c * h) * w z + D * h) := fun z => by
    have x1 : ∀ x, ∫⁻ y, ENNReal.ofReal (w y) ∂P x ≤
        ENNReal.ofReal (exp (θ₀ * (K' * h))) * ENNReal.ofReal (exp (θ₀ * (1 - κ' * h) * Vq a W x)) := fun x => by
      rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
      exact (F h hp hh1 θ₀ θ0.le le_rfl x).trans (le_of_eq (by congr 2; ring))
    refine (lintegral_mono x1).trans ?_
    rw [lintegral_const_mul _ (by fun_prop)]
    refine (mul_le_mul_right (F h hp hh1 (θ₀ * (1 - κ' * h)) (by positivity)
      (mul_le_of_le_one_right θ0.le kh1) z) _).trans ?_
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
    refine (ENNReal.ofReal_le_ofReal (le_trans ?_ (ed h hp h1 _ (V0 z))))
    refine exp_le_exp.mpr ?_
    have y1 : (1 - κ' * h) * ((1 - κ' * h) * Vq a W z + K' * h) ≤ (1 - κ' * h) * Vq a W z + K' * h :=
      mul_le_of_le_one_left (add_nonneg (mul_nonneg kh (V0 z)) (by positivity)) kh1
    have := mul_le_mul_of_nonneg_left y1 θ0.le
    linarith
  -- the reduced kernel
  have mr := rr_meas hr
  let P' : Kernel (E × E) (E × E) := P.map (rr r)
  have mk' : IsMarkovKernel P' := Kernel.IsMarkovKernel.map _ mr
  have L1 : ∀ {f : E × E → ℝ≥0∞}, Measurable f → ∀ z, ∫⁻ y, f y ∂P' z = ∫⁻ y, f (rr r y) ∂P z := fun {f} mf z => by
    simp only [P']; rw [Kernel.map_apply _ mr, lintegral_map mf mr]
  have L2 : ∀ {f : E × E → ℝ≥0∞}, Measurable f → ∀ z, ∫⁻ y, f y ∂(P' ∘ₖ P') z =
      ∫⁻ x, ∫⁻ y, f (rr r y) ∂P x ∂P z := fun {f} mf z => by
    rw [Kernel.lintegral_comp _ _ _ mf, L1 mf.lintegral_kernel]
    refine lintegral_congr fun x => ?_
    rw [L1 mf]
    exact rr_inv hr (inv_P N pK γ h (mf.comp mr) (inv_rr hr f)) x
  have har : ∃ η, Har (P' ∘ₖ P') w (1 - c * h) (D * h) Rw η := by
    obtain ⟨η, η0, hη⟩ := mi h hp hh2
    have ch : 0 < c * h := by positivity
    refine ⟨η.map (rr r), mw, fun z => one_le_exp (mul_nonneg θ0.le (V0 z)), by nlinarith, by linarith,
      by positivity, fun z => ?_, ?_, fun z hz => ?_, ?_⟩
    · rw [L2 (by fun_prop)]
      simp only [fun y => rr_inv hr iw y]
      exact d2 z
    · rw [hRw]; refine le_of_eq ?_
      have : 1 - (1 - c * h) = c * h := by ring
      rw [this]; field_simp
    · have Vz : Vq a W z ≤ log Rw / θ₀ := by
        rw [le_div_iff₀ θ0, mul_comm]
        exact (le_log_iff_exp_le (by rw [hRw]; positivity)).mpr hz
      obtain ⟨g, hg, hn⟩ := hρ 0 z (le_max_right _ _) (Vz.trans (le_max_left _ _))
      rw [sub_zero] at hn
      refine Measure.le_iff.mpr fun B hB => ?_
      rw [Measure.map_apply mr hB]
      refine (hη _ (hn.trans (le_max_left _ _)) _).trans (le_of_eq ?_)
      let f : E × E → ℝ≥0∞ := B.indicator fun _ => 1
      have mf : Measurable f := measurable_const.indicator hB
      have e1 : ((P' ∘ₖ P') z) B = ∫⁻ y, f y ∂(P' ∘ₖ P') z := by
        simp only [f]; rw [lintegral_indicator_const hB, one_mul]
      have e2 : ((P ∘ₖ P) (z + (g, 0))) (rr r ⁻¹' B) = ∫⁻ x, ∫⁻ y, f (rr r y) ∂P x ∂P (z + (g, 0)) := by
        rw [← Kernel.lintegral_comp P P _ (show Measurable fun y => f (rr r y) from mf.comp mr)]
        have : (fun y => f (rr r y)) = (rr r ⁻¹' B).indicator fun _ => 1 := rfl
        rw [this, lintegral_indicator_const (mr hB), one_mul]
      rw [e1, L2 mf]
      refine e2.trans ?_
      have mm : Measurable fun x => ∫⁻ y, f (rr r y) ∂P x := (mf.comp mr).lintegral_kernel
      exact inv_P N pK γ h mm (inv_P N pK γ h (mf.comp mr) (inv_rr hr f)) g hg z
    · intro h
      have := (Measure.map_eq_zero_iff mr.aemeasurable).mp h
      exact η0 this
  obtain ⟨η, har⟩ := har
  obtain ⟨μ₀, p0, s0, u0⟩ := stationary_two har
  -- every stationary law reduces to the same law
  have red : ∀ μ : Measure (E × E), IsProbabilityMeasure μ → Stat Γ P μ → μ.map (rr r) = μ₀ := fun μ _ hμ => by
    refine u0 _ ⟨by rw [Measure.map_apply mr .univ]; simp⟩ (Measure.ext_of_lintegral _ fun f mf => ?_)
    rw [Measure.lintegral_bind P'.aemeasurable mf.aemeasurable, lintegral_map mf.lintegral_kernel mr, lintegral_map mf mr]
    rw [← hμ (fun y => f (rr r y)) (mf.comp mr) (inv_rr hr f)]
    refine lintegral_congr fun x => ?_
    rw [L1 mf]
    exact rr_inv hr (inv_P N pK γ h (mf.comp mr) (inv_rr hr f)) x
  refine ⟨⟨μ₀, p0, fun f mf hf => ?_⟩, fun μ μ' hμ hμ' sμ sμ' f mf hf => ?_, fun μ hμ sμ => ?_⟩
  · conv_rhs => rw [← s0, Measure.lintegral_bind P'.aemeasurable mf.aemeasurable]
    refine lintegral_congr fun z => ?_
    rw [L1 mf]; exact lintegral_congr fun y => (rr_inv hr hf y).symm
  · have : ∀ μ : Measure (E × E), ∫⁻ z, f z ∂μ = ∫⁻ z, f z ∂μ.map (rr r) := fun μ => by
      rw [lintegral_map mf mr]; exact lintegral_congr fun y => (rr_inv hr hf y).symm
    rw [this μ, this μ', red μ hμ sμ, red μ' hμ' sμ']
  · -- the moment
    have ch : 0 < c * h := by positivity
    have q0 : 0 ≤ 1 - c * h := by nlinarith
    have mom : ∫⁻ z, ENNReal.ofReal (w z) ∂μ ≤ ENNReal.ofReal (D / c) := by
      have := StepDrift.drift_stationary (μ := μ) (G := fun z => ENNReal.ofReal (w z)) (by fun_prop)
        (fun _ => ENNReal.ofReal_ne_top) (q := ENNReal.ofReal (1 - c * h)) (b := ENNReal.ofReal (D * h))
        (by rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr (by linarith))
        ENNReal.ofReal_ne_top fun M => ?_
      · refine this.trans (le_of_eq ?_)
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ q0, ← ENNReal.ofReal_div_of_pos (by linarith)]
        congr 1; field_simp; ring
      · rw [← sμ (fun z => min (ENNReal.ofReal (w z)) M) (by fun_prop) fun g hg z => by simp only [iw g hg z]]
        refine lintegral_mono fun z => le_min ?_ ?_
        · refine (lintegral_mono fun y => min_le_left _ _).trans ((d1 z).trans (le_of_eq ?_))
          rw [ENNReal.ofReal_add (mul_nonneg q0 (exp_pos _).le) (by positivity), ENNReal.ofReal_mul q0]
        · refine (lintegral_mono fun y => min_le_right _ _).trans ?_
          rw [lintegral_const, measure_univ, mul_one]
    refine ⟨?_, ?_⟩
    · refine (lintegral_mono fun z => ENNReal.ofReal_le_ofReal (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (V0 z)))).trans (mom.trans ?_)
      exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
    · -- the palindromic form
      let O := refresh E (γ / 2) h
      let M := Mk s n ν Kh h
      have I : ∀ {f : E × E → ℝ≥0∞}, Measurable f → ∫⁻ z, f z ∂((O ∘ₖ M) ∘ₘ μ) =
          ∫⁻ z, ∫⁻ y, ∫⁻ x, f x ∂O y ∂M z ∂μ := fun {f} mf => by
        rw [Measure.lintegral_bind (O ∘ₖ M).aemeasurable mf.aemeasurable]
        exact lintegral_congr fun z => Kernel.lintegral_comp _ _ _ mf
      refine ⟨(O ∘ₖ M) ∘ₘ μ, inferInstance, fun f mf hf => ?_, ?_, fun f mf hf => ?_⟩
      · let u : E × E → ℝ≥0∞ := fun z => ∫⁻ y, ∫⁻ x, f x ∂O y ∂M z
        have mu : Measurable u := mf.lintegral_kernel.lintegral_kernel
        have iu : InvE Γ u := inv_M N pK h mf.lintegral_kernel (inv_O (γ / 2) h mf hf)
        have eQ : ∀ z, ∫⁻ y, f y ∂Qk s n ν Kh γ h z = ∫⁻ y, u y ∂O z := fun z => by
          have m1 : Measurable fun z => ∫⁻ y, f y ∂O z := mf.lintegral_kernel
          have m2 : Measurable fun z => ∫⁻ y, ∫⁻ y, f y ∂O y ∂drK E h z := m1.lintegral_kernel
          have m3 : Measurable fun z => ∫⁻ y, ∫⁻ y, ∫⁻ y, f y ∂O y ∂drK E h y ∂kK s n ν Kh h z := m2.lintegral_kernel
          rw [Qk, Kernel.lintegral_comp _ _ _ mf, Kernel.lintegral_comp _ _ _ m1, Kernel.lintegral_comp _ _ _ m2,
            Kernel.lintegral_comp _ _ _ m3]
          refine lintegral_congr fun y => ?_
          simp only [u, M, Mk]
          rw [Kernel.lintegral_comp _ _ _ m1, Kernel.lintegral_comp _ _ _ m2]
        rw [I mf.lintegral_kernel, I mf]
        simp only [eQ]
        calc _ = ∫⁻ z, ∫⁻ y, u y ∂P z ∂μ := by
              refine lintegral_congr fun z => ?_
              rw [show P z = Pk s n ν Kh γ h z from rfl, lint_P N γ h mu]
              exact lintegral_congr fun y => half_half hγ hp mu y
          _ = _ := sμ u mu iu
      · rw [I (by fun_prop)]
        have t : ∀ z, ∫⁻ y, ∫⁻ x, ENNReal.ofReal (exp (min θ₀ θ' * Vq a W x)) ∂O y ∂M z ≤
            ENNReal.ofReal A * ENNReal.ofReal (w z) := fun z => by
          rw [← ENNReal.ofReal_mul A0]
          refine le_trans ?_ (hA h hp hh0 z)
          rw [Kernel.lintegral_comp _ _ _ (by fun_prop)]
          simp only [M, Mk]
          refine lintegral_mono fun y => lintegral_mono fun x => ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)
          exact mul_le_mul_of_nonneg_right (min_le_right _ _) (V0 x)
        refine (lintegral_mono t).trans ?_
        rw [lintegral_const_mul _ (by fun_prop)]
        refine (mul_le_mul_right mom _).trans ?_
        rw [← ENNReal.ofReal_mul A0]
        exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
      · have mf1 : Measurable fun z : E × E => f z.1 := mf.comp measurable_fst
        have fr : ∀ γ' y, ∫⁻ x, f x.1 ∂refresh E γ' h y = f y.1 := fun γ' y => by
          rw [lint_O γ' h mf1]; simp [mv]
        rw [I mf1, ← sμ _ mf1 fun g hg z => by simp only [Prod.fst_add]; exact hf g hg _]
        refine lintegral_congr fun z => ?_
        rw [lint_P N γ h mf1]
        simp only [O, M, fr]

end RTS.StationaryLaw
