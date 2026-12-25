import RTS.Accuracy.GrowingNoise.GrowthOneStepDrift
import RTS.Directional.MiniBatchStep.MiniBatchStationaryLaw

/-!
# The kernels of the chain for score noise that is only measurable and of linear growth (paper: `thm:minibatch`)
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal

namespace RTS.GrowKernel

open GrowDrift GrowWeight GrowEnergy GrowStep RandomStep KineticRefresh RefreshExpansion StepSplitting SplitStep ChainStep
  StationaryLaw

universe u

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {β : Type*} [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
  {s : E → E} {n : β → E → E} {Kh : ℝ → β → E → E →L[ℝ] E} {ν : Measure β} {γ h : ℝ}

/-- Measurability of the force, the noise and the damping at one step size. -/
structure Msr (s : E → E) (n : β → E → E) (K : β → E → E →L[ℝ] E) : Prop where
  s : Measurable s
  n : ∀ b, Measurable (n b)
  K : ∀ b, Measurable fun z : E × E => K b z.1 z.2

theorem kF_meas (H : Msr s n (Kh h)) : Measurable (kF s n Kh h) := by
  have : Measurable fun q : β × (E × E) => kF s n Kh h (q.2, q.1) := by
    refine measurable_from_prod_countable_right fun b => ?_
    have c1 : Measurable fun z : E × E => s z.1 := H.s.comp measurable_fst
    have c2 : Measurable fun z : E × E => n b z.1 := (H.n b).comp measurable_fst
    have : Measurable fun z : E × E => ((z.1, Kh h b z.1 z.2 + h • (s z.1 + n b z.1)) : E × E) :=
      measurable_fst.prodMk ((H.K b).add ((c1.add c2).const_smul h))
    exact this
  exact this.comp measurable_swap

theorem mid_meas (h : ℝ) : Measurable fun z : E × E => mid h z := by unfold mid; fun_prop

theorem GG_meas (H : Msr s n (Kh h)) (b : β) : Measurable (GG s n Kh h b) := by
  have c0 := mid_meas (E := E) h
  have c3 : Measurable (nv s n Kh h b) :=
    ((H.K b).comp (c0.prodMk measurable_snd)).add (((H.s.comp c0).add ((H.n b).comp c0)).const_smul h)
  exact (c0.add (c3.const_smul (h / 2))).prodMk c3

variable [IsProbabilityMeasure ν]

theorem Mk_markov (H : Msr s n (Kh h)) : IsMarkovKernel (Mk s n ν Kh h) := by
  have : IsMarkovKernel (drK E h) := rk_markov (drF_meas h)
  have : IsMarkovKernel (kK s n ν Kh h) := rk_markov (kF_meas H)
  unfold Mk; infer_instance

theorem Pk_markov (H : Msr s n (Kh h)) (γ : ℝ) : IsMarkovKernel (Pk s n ν Kh γ h) := by
  have := Mk_markov (ν := ν) H
  change IsMarkovKernel (refresh E γ h ∘ₖ Mk s n ν Kh h)
  infer_instance

theorem Qk_markov (H : Msr s n (Kh h)) (γ : ℝ) : IsMarkovKernel (Qk s n ν Kh γ h) := by
  have : IsMarkovKernel (drK E h) := rk_markov (drF_meas h)
  have : IsMarkovKernel (kK s n ν Kh h) := rk_markov (kF_meas H)
  unfold Qk; infer_instance

theorem lint_M (H : Msr s n (Kh h)) {f : E × E → ℝ≥0∞} (mf : Measurable f)
    (z : E × E) : ∫⁻ y, f y ∂Mk s n ν Kh h z = ∑ b, f (GG s n Kh h b z) * ν {b} := by
  have m2 : Measurable fun z => ∫⁻ y, f y ∂drK E h z := mf.lintegral_kernel
  have m3 : Measurable fun z => ∫⁻ y, (∫⁻ y, f y ∂drK E h y) ∂kK s n ν Kh h z := m2.lintegral_kernel
  rw [Mk, Kernel.lintegral_comp _ _ _ mf, Kernel.lintegral_comp _ _ _ m2,
    lint_drK h m3, kK, lint_rk (kF_meas H) m2, lintegral_fintype]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [lint_drK h mf]; rfl

theorem lint_P (H : Msr s n (Kh h)) (γ : ℝ) {f : E × E → ℝ≥0∞} (mf : Measurable f) (z : E × E) :
    ∫⁻ y, f y ∂Pk s n ν Kh γ h z = ∫⁻ y, ∫⁻ x, f x ∂refresh E γ h y ∂Mk s n ν Kh h z := by
  have := Mk_markov (ν := ν) H
  exact Kernel.lintegral_comp (refresh E γ h) (Mk s n ν Kh h) z mf

/-- The step, then a refresh of any strength, on functions. -/
theorem lint_MO (H : Msr s n (Kh h)) (γ : ℝ) {f : E × E → ℝ≥0∞} (mf : Measurable f) (z : E × E) :
    ∫⁻ y, ∫⁻ x, f x ∂refresh E γ h y ∂Mk s n ν Kh h z =
      ∑ b, (∫⁻ ξ, f (mv (GG s n Kh h b z) (ca γ h) (cs γ h) ξ) ∂stdGaussian E) * ν {b} := by
  rw [lint_M H mf.lintegral_kernel]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [lint_O γ h mf]

theorem lint_Pk (H : Msr s n (Kh h)) (γ : ℝ) {f : E × E → ℝ≥0∞} (mf : Measurable f) (z : E × E) :
    ∫⁻ y, f y ∂Pk s n ν Kh γ h z =
      ∑ b, (∫⁻ ξ, f (mv (GG s n Kh h b z) (ca γ h) (cs γ h) ξ) ∂stdGaussian E) * ν {b} := by
  rw [lint_P H γ mf, lint_MO H γ mf]

/-- The palindromic kernel is half a refresh, the step, half a refresh. -/
theorem lint_Q (H : Msr s n (Kh h)) (γ : ℝ) {f : E × E → ℝ≥0∞} (mf : Measurable f) (z : E × E) :
    ∫⁻ y, f y ∂Qk s n ν Kh γ h z =
      ∫⁻ x, ∫⁻ y, ∫⁻ w, f w ∂refresh E (γ / 2) h y ∂Mk s n ν Kh h x ∂refresh E (γ / 2) h z := by
  have m1 : Measurable fun z => ∫⁻ y, f y ∂refresh E (γ / 2) h z := mf.lintegral_kernel
  have m2 : Measurable fun z => ∫⁻ y, ∫⁻ y, f y ∂refresh E (γ / 2) h y ∂drK E h z := m1.lintegral_kernel
  have m3 : Measurable fun z => ∫⁻ y, ∫⁻ y, ∫⁻ y, f y ∂refresh E (γ / 2) h y ∂drK E h y ∂kK s n ν Kh h z :=
    m2.lintegral_kernel
  rw [Qk, Kernel.lintegral_comp _ _ _ mf, Kernel.lintegral_comp _ _ _ m1, Kernel.lintegral_comp _ _ _ m2,
    Kernel.lintegral_comp _ _ _ m3]
  refine lintegral_congr fun y => ?_
  simp only [Mk]
  rw [Kernel.lintegral_comp _ _ _ m1, Kernel.lintegral_comp _ _ _ m2]

/-! ### The drift in the phase space -/

/-- The energy of a state. -/
noncomputable def Vz (U : E → ℝ) (ε h : ℝ) (z : E × E) : ℝ := En U ε h (mid h z) z.2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype β] [MeasurableSpace β]
  [MeasurableSingletonClass β] in
theorem nx_eq (γ : ℝ) (b : β) (z : E × E) (ξ : E) :
    (mid h (mv (GG s n Kh h b z) (ca γ h) (cs γ h) ξ), (mv (GG s n Kh h b z) (ca γ h) (cs γ h) ξ).2) =
      nx s n (Kh h) h (ca γ h) (cs γ h) b (mid h z) z.2 ξ := by
  have e : nv s n Kh h b z = vk h z.2 (z.2 - Kh h b (mid h z) z.2) (s (mid h z)) (n b (mid h z)) := by
    simp only [nv, vk, sub_sub_cancel]
  refine Prod.ext ?_ ?_
  · simp only [mid, mv, GG, nx, vr]
    rw [e]; simp only [mid]; module
  · simp only [mv, GG, nx, vr]
    rw [e]

/-- The coefficients of a refresh of strength `γ` or `γ / 2` for small steps. -/
theorem coef {γ γ' : ℝ} (hγ : 0 < γ) (l : γ / 2 ≤ γ') (u : γ' ≤ γ) (h0 : 0 < h) (h1 : 2 * γ * h ≤ 1) :
    1 / 2 ≤ ca γ' h ∧ ca γ' h ≤ 1 ∧ 0 ≤ cs γ' h ∧ ca γ' h ^ 2 + cs γ' h ^ 2 = 1 ∧ γ / 2 * h ≤ cs γ' h ^ 2 ∧
      cs γ' h ^ 2 ≤ 2 * γ * h := by
  have g' : 0 < γ' := by linarith
  have e := cs_sq g' h0.le
  have x0 : 0 ≤ 2 * γ' * h := by positivity
  have x1 : 2 * γ' * h ≤ 1 := by nlinarith
  have s : cs γ' h ^ 2 = 1 - exp (-(2 * γ' * h)) := by
    rw [cs, sq_sqrt (by linarith [exp_le_one_iff.mpr (by linarith : -2 * γ' * h ≤ 0)])]
    congr 2; ring
  refine ⟨?_, (ca_mem g' h0.le).2, (cs_mem γ' h).1, by linarith, ?_, ?_⟩
  · have := add_one_le_exp (-γ' * h)
    unfold ca; nlinarith
  · have := exp_neg_le x0 x1
    rw [s]; nlinarith
  · have := add_one_le_exp (-(2 * γ' * h))
    rw [s]; nlinarith

theorem Vz_meas {U : E → ℝ} (hU : Continuous U) {ε : ℝ} (h0 : 0 ≤ h) : Measurable (Vz U ε h) := by
  have c : Continuous fun z : E × E => ((mid h z, z.2) : E × E) := by unfold mid; fun_prop
  exact ((En_cont (ε := ε) hU h0).comp c).measurable

/-- **The drift of the weight** for the step followed by a refresh of strength `γ` or `γ / 2`. -/
theorem drift_z {δ α Λ cU CY γ : ℝ} (δ0 : 0 < δ) (δ1 : δ < 1) (α0 : 0 < α) (Λ0 : 0 ≤ Λ) (cU0 : 0 < cU) (CY0 : 0 ≤ CY)
    (hγ : 0 < γ) :
    ∃ ε, 0 < ε ∧ ε ≤ 1 ∧ 2 * ε ^ 2 ≤ cU ∧ ∃ ρ₀, 0 < ρ₀ ∧ ∀ ζ CU Cn : ℝ, 0 ≤ ζ → 0 ≤ CU → 0 ≤ Cn →
      ∃ θ, 0 < θ ∧ ∃ h₁, 0 < h₁ ∧ h₁ ≤ 1 ∧ ∃ c₁, 0 < c₁ ∧ ∃ D, 0 ≤ D ∧
        ∀ {β : Type u} [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] (ν : Measure β)
          [IsProbabilityMeasure ν] (h : ℝ), 0 < h → h ≤ h₁ →
          ∀ (U : E → ℝ) (s : E → E) (n : β → E → E) (Kh : ℝ → β → E → E →L[ℝ] E), Continuous U → Msr s n (Kh h) →
            Model U s n (Kh h) ν h δ α ζ Λ cU CU CY Cn ρ₀ → ∀ γ', γ / 2 ≤ γ' → γ' ≤ γ → ∀ z : E × E,
              ∫⁻ y, ∫⁻ x, ENNReal.ofReal (wt θ h (Vz U ε h x)) ∂refresh E γ' h y ∂Mk s n ν Kh h z ≤
                ENNReal.ofReal ((1 - c₁ * h) * wt θ h (Vz U ε h z) + D * h) := by
  obtain ⟨ε, ε0, ε1, εc, ρ₀, ρ0, F⟩ := drift.{u} (E := E) δ0 δ1 α0 Λ0 cU0 CY0 (half_pos hγ)
    (by positivity : 0 < 2 * γ)
  refine ⟨ε, ε0, ε1, εc, ρ₀, ρ0, fun ζ CU Cn z0 CU0 Cn0 => ?_⟩
  obtain ⟨θ, θ0, h₁, h10, h11, c₁, c10, D, D0, G⟩ := F ζ CU Cn z0 CU0 Cn0
  refine ⟨θ, θ0, min h₁ (1 / (2 * γ)), by positivity, (min_le_left _ _).trans h11, c₁, c10, D, D0,
    fun {β} _ _ _ ν hν h h0 hh U s n Kh hU M H γ' l u z => ?_⟩
  have h2 : 2 * γ * h ≤ 1 := by
    have := (le_div_iff₀ (by positivity)).mp (hh.trans (min_le_right _ _)); linarith
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := coef hγ l u h0 h2
  rw [lint_MO M γ' (f := fun x => ENNReal.ofReal (wt θ h (Vz U ε h x)))
    ((wt_meas θ h).comp (Vz_meas hU h0.le)).ennreal_ofReal]
  refine le_trans (le_of_eq ?_) (G ν h h0 (hh.trans (min_le_left _ _)) U s n (Kh h) H _ _ a1 a2 a3 a4 a5 a6 (mid h z) z.2)
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  refine lintegral_congr fun ξ => ?_
  rw [← nx_eq]; rfl

end RTS.GrowKernel
