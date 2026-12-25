import RTS.Directional.OtherKicks.NearDynamics
import RTS.Directional.OtherKicks.PosteriorMeans

/-!
# The posterior means of mCCAdL and NOGIN at small steps (paper on the thermostat: `sec:relation`, online appendix: `sec:s-skewed`)

The target is `N(m, H⁻¹)` with a symmetric positive definite matrix `H`, the friction is `γ > 0`, and the errors have any law with mean zero and
finite third moments that does not depend on the position.

* `mccadl_one_law`, `nogin_one_law`: for all small steps each sampler has exactly one stationary law, and its second moments are finite.
* `mccadl_posterior`, `nogin_posterior`: **the mean position of this law** is `m - (h² / (2 B²)) H⁻¹ k + o(h²)` for mCCAdL and
  `m - (h² / (4 B²)) H⁻¹ k + o(h²)` for NOGIN, with `k = E[ε |ε|²]`.
* `errorLaw_twoPoint`: an error law with `k ≠ 0`.
-/

open MeasureTheory Measure ProbabilityTheory Filter Topology Asymptotics
open scoped RealInnerProductSpace ENNReal

set_option linter.unusedSectionVars false

namespace RTS.OtherKicks

open CoordPath (Stat)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {J : Type*} [Fintype J] {H : E →L[ℝ] E} {m : E} {γ h a : ℝ}

/-! ### The noise of a step -/

section laws

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ν : Measure E}

theorem cap_integrable [IsProbabilityMeasure ν] (h : ℝ) : Integrable (cap h) (batch J ν) := by
  refine Integrable.of_bound (C := 1) (continuous_const.min (continuous_const.mul (Zhat_continuous h).norm)).aestronglyMeasurable
    (.of_forall fun ε => ?_)
  rw [Real.norm_of_nonneg (cap_range h ε).1]; exact (cap_range h ε).2

theorem cap_mean (hν : ErrorLaw ν) (h : ℝ) :
    ∫ ε : J → E, cap h ε ∂batch J ν ≤ (1 / 2 * ∫ ε : J → E, ‖Zhat 1 ε‖ ∂batch J ν) * h ^ 2 := by
  have := hν.prob
  have e : ∀ ε : J → E, 1 / 2 * ‖Zhat h ε‖ = 1 / 2 * h ^ 2 * ‖Zhat 1 ε‖ := fun ε => by
    rw [Zhat_scale, norm_smul, Real.norm_of_nonneg (sq_nonneg h), mul_assoc]
  refine (integral_mono (cap_integrable h) ((Zhat_norm_integrable hν h).const_mul (1 / 2)) fun ε => min_le_right _ _).trans_eq ?_
  simp only [e]
  rw [integral_const_mul]; ring

theorem pair_memLp {Ω : Type*} [MeasurableSpace Ω] {N : Measure Ω} {f g : Ω → E} (hf : MemLp f 2 N) (hg : MemLp g 2 N) :
    MemLp (fun ω => (f ω, g ω)) 2 N :=
  (((ContinuousLinearMap.inl ℝ E E).comp_memLp' hf).add ((ContinuousLinearMap.inr ℝ E E).comp_memLp' hg)).ae_eq (.of_forall fun ω => by simp)

theorem mean_memLp (hν : ErrorLaw ν) : MemLp (mean : (J → E) → E) 2 (batch J ν) := by
  have := hν.prob
  have i : Integrable (fun e : E => ‖e‖ ^ 2) ν := ((integrable_const (1 : ℝ)).add hν.third).mono' (by fun_prop) (.of_forall fun e => by
    change ‖‖e‖ ^ 2‖ ≤ 1 + ‖e‖ ^ 3
    have := norm_nonneg e
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (‖e‖ - 1), mul_nonneg this (sq_nonneg (‖e‖ - 1))])
  have j : ∀ j : J, MemLp (fun ε : J → E => ε j) 2 (batch J ν) := fun j =>
    (memLp_two_iff_integrable_sq_norm (continuous_apply j).aestronglyMeasurable).mpr (batch_integrable (f := fun e : E => ‖e‖ ^ 2) i j)
  exact (memLp_finsetSum Finset.univ fun k _ => j k).const_smul (Fintype.card J : ℝ)⁻¹

theorem normal_memLp : MemLp (fun ξ : E => ξ) 2 (stdGaussian E) := IsGaussian.memLp_id (stdGaussian E) 2 (by norm_num)

theorem mccadl_noise (hν : ErrorLaw ν) (h0 : 0 < h) : MemLp (fun ω => mccadl (J := J) H m γ h ((m, 0), ω)) 2 (mccadlDraws J ν) := by
  have := hν.prob
  obtain ⟨F, hF⟩ : ∃ F : (J → E) → E →L[ℝ] E, F = fun ε => NormedSpace.exp ((-(1 / 2) : ℝ) • Zhat h ε) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = Real.exp (-(γ * h / 2)) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = √(1 - Real.exp (-(γ * h))) := ⟨_, rfl⟩
  have cF : Continuous F := by rw [hF]; exact exp_damping.cont h h0
  have cm : Continuous (mean : (J → E) → E) := mean_continuous
  have n1 : MemLp (fun ω : (J → E) × E × E => h • mean ω.1) 2 (mccadlDraws J ν) := ((mean_memLp hν).comp_fst _).const_smul h
  have g1 : MemLp (fun ω : (J → E) × E × E => ω.2.1) 2 (mccadlDraws J ν) := (normal_memLp.comp_fst (stdGaussian E)).comp_snd (batch J ν)
  have g2 : MemLp (fun ω : (J → E) × E × E => ω.2.2) 2 (mccadlDraws J ν) := (normal_memLp.comp_snd (stdGaussian E)).comp_snd (batch J ν)
  have u : MemLp (fun ω : (J → E) × E × E => c • (h • mean ω.1) + r • ω.2.1) 2 (mccadlDraws J ν) := (n1.const_smul c).add (g1.const_smul r)
  have Fu : MemLp (fun ω : (J → E) × E × E => F ω.1 (c • (h • mean ω.1) + r • ω.2.1)) 2 (mccadlDraws J ν) :=
    u.of_le (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun ω => by rw [hF]; exact (exp_facts h ω.1 _).1)
  have v2 : MemLp (fun ω : (J → E) × E × E => c • F ω.1 (c • (h • mean ω.1) + r • ω.2.1) + r • ω.2.2) 2 (mccadlDraws J ν) :=
    (Fu.const_smul c).add (g2.const_smul r)
  have p : IsProbabilityMeasure (mccadlDraws J ν) := by unfold mccadlDraws; infer_instance
  refine (pair_memLp (((memLp_const m).add (n1.const_smul (h / 2))).add (v2.const_smul (h / 2))) v2).ae_eq (.of_forall fun ω => ?_)
  simp only [mccadl, hF, hc, hr, sub_self, map_zero, zero_add]
  rfl

theorem nogin_noise_memLp (hγ : 0 ≤ γ) (hν : ErrorLaw ν) (h0 : 0 < h) : MemLp (fun ω => nogin (J := J) H m γ h ((m, 0), ω)) 2 (noginDraws J ν) := by
  have := hν.prob
  obtain ⟨F, hF⟩ : ∃ F : (J → E) → E →L[ℝ] E, F = fun ε => balanced (Real.tanh (γ * h / 2)) (Zhat h ε) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = √(Real.tanh (γ * h / 2)) := ⟨_, rfl⟩
  have cF : Continuous F := by rw [hF]; exact (nogin_damping hγ).cont h h0
  have cm : Continuous (mean : (J → E) → E) := mean_continuous
  have n1 : MemLp (fun ω : (J → E) × E => (h / 2) • mean ω.1) 2 (noginDraws J ν) := ((mean_memLp hν).comp_fst _).const_smul (h / 2)
  have g1 : MemLp (fun ω : (J → E) × E => ω.2) 2 (noginDraws J ν) := normal_memLp.comp_snd (batch J ν)
  have u : MemLp (fun ω : (J → E) × E => (h / 2) • mean ω.1 + r • ω.2) 2 (noginDraws J ν) := n1.add (g1.const_smul r)
  have Fu : MemLp (fun ω : (J → E) × E => F ω.1 ((h / 2) • mean ω.1 + r • ω.2)) 2 (noginDraws J ν) :=
    u.of_le (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun ω => by rw [hF]; exact (balanced_facts hγ h0 ω.1 _).1)
  have v2 := Fu.add u
  have p : IsProbabilityMeasure (noginDraws J ν) := by unfold noginDraws; infer_instance
  refine (pair_memLp ((memLp_const m).add (v2.const_smul (h / 2))) v2).ae_eq (.of_forall fun ω => ?_)
  simp only [nogin, hF, hr, smul_zero, add_zero, sub_self, map_zero, zero_add]
  rfl

/-! ### One stationary law and its mean -/

/-- The conclusion of `one_law` for a family of steps: at the step size `h` the law `μ` is stationary, has finite second moments, and is the only
stationary law. -/
def IsLaw {Ω : Type*} [MeasurableSpace Ω] (Φ : ℝ → (E × E) × Ω → E × E) (N : Measure Ω) (h : ℝ) (μ : Measure (E × E)) : Prop :=
  IsProbabilityMeasure μ ∧ Stat (Φ h) N μ ∧ MemLp (fun z => z) 2 μ ∧
    ∀ μ' : Measure (E × E), IsProbabilityMeasure μ' → Stat (Φ h) N μ' → μ' = μ

/-- `one_law` for a sampler whose steps have the length `h ≤ 1`, with separate constants for the distance from the linear dynamics and for the mean of
`φ`. -/
theorem isLaw_of_near {Ω : Type*} [MeasurableSpace Ω] {N : Measure Ω} [IsProbabilityMeasure N] (sym : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (a0 : 0 < a)
    (coer : ∀ x, a * ‖x‖ ^ 2 ≤ ⟪H x, x⟫) (hγ : 0 < γ) {φ : ℝ → Ω → ℝ} {K M : ℝ} (K0 : 0 ≤ K) (M0 : 0 ≤ M) (φ01 : ∀ h ω, 0 ≤ φ h ω ∧ φ h ω ≤ 1)
    (iφ : ∀ h, Integrable (φ h) N) (mφ : ∀ h, ∫ ω, φ h ω ∂N ≤ M * h ^ 2) {Φ : ℝ → (E × E) × Ω → E × E} (mΦ : ∀ h, 0 < h → Measurable (Φ h))
    (near : ∀ h, 0 < h → h ≤ 1 → ∀ z z' ω, ‖Φ h (z, ω) - Φ h (z', ω) - ((z - z') + h • flow H γ (z - z'))‖ ≤ K * (h ^ 2 + φ h ω) * ‖z - z'‖)
    (z₀ : E × E) (noise : ∀ h, 0 < h → MemLp (fun ω => Φ h (z₀, ω)) 2 N) :
    ∃ h₁ : ℝ, 0 < h₁ ∧ ∀ h, 0 < h → h ≤ h₁ → ∃ μ, IsLaw Φ N h μ := by
  refine one_law sym a0 coer hγ (K := K + M) one_pos (by positivity) φ01 iφ (fun h _ _ => (mφ h).trans ?_) (fun h h0 _ => mΦ h h0)
    (fun h h0 h1 z z' ω => (near h h0 h1 z z' ω).trans ?_) z₀ (fun h h0 _ => noise h h0)
  · exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg h)
  · have := (φ01 h ω).1
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (norm_nonneg _)

/-- **mCCAdL has exactly one stationary law at small steps**, and its second moments are finite. -/
theorem mccadl_one_law (sym : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (a0 : 0 < a) (coer : ∀ x, a * ‖x‖ ^ 2 ≤ ⟪H x, x⟫) (m : E) (hγ : 0 < γ)
    (hν : ErrorLaw ν) : ∃ h₁ : ℝ, 0 < h₁ ∧ ∀ h, 0 < h → h ≤ h₁ → ∃ μ, IsLaw (mccadl (J := J) H m γ) (mccadlDraws J ν) h μ := by
  have := hν.prob
  have p : IsProbabilityMeasure (mccadlDraws J ν) := by unfold mccadlDraws; infer_instance
  have R0 := rate_nonneg (H := H) hγ.le
  have K0 : 0 ≤ rate H γ + γ + ‖H‖ := by positivity
  have M0 : 0 ≤ 1 / 2 * ∫ ε : J → E, ‖Zhat 1 ε‖ ∂batch J ν := mul_nonneg (by norm_num) (integral_nonneg fun _ => norm_nonneg _)
  have r : ∀ (h : ℝ) (ω : (J → E) × E × E), 0 ≤ cap h ω.1 ∧ cap h ω.1 ≤ 1 := fun h ω => cap_range h ω.1
  have i : ∀ h, Integrable (fun ω : (J → E) × E × E => cap h ω.1) (mccadlDraws J ν) := fun h => (cap_integrable h).comp_fst _
  have e : ∀ h, ∫ ω : (J → E) × E × E, cap h ω.1 ∂mccadlDraws J ν ≤ (1 / 2 * ∫ ε : J → E, ‖Zhat 1 ε‖ ∂batch J ν) * h ^ 2 := fun h => by
    rw [mccadlDraws, integral_fun_fst (fun ε : J → E => cap h ε)]
    simp only [probReal_univ, one_smul]
    exact cap_mean hν h
  have n : ∀ h, 0 < h → h ≤ 1 → ∀ (z z' : E × E) (ω : (J → E) × E × E),
      ‖mccadl H m γ h (z, ω) - mccadl H m γ h (z', ω) - ((z - z') + h • flow H γ (z - z'))‖ ≤
        (rate H γ + γ + ‖H‖) * (h ^ 2 + cap h ω.1) * ‖z - z'‖ := fun h h0 h1 z z' ω => mccadl_near hγ.le h0 h1 z z' ω
  exact isLaw_of_near (φ := fun h (ω : (J → E) × E × E) => cap h ω.1) (Φ := mccadl (J := J) H m γ) sym a0 coer hγ K0 M0 r i e
    (fun h h0 => mccadl_measurable h0) n (m, 0) (fun h h0 => mccadl_noise hν h0)

/-- **NOGIN has exactly one stationary law at small steps**, and its second moments are finite. -/
theorem nogin_one_law (sym : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (a0 : 0 < a) (coer : ∀ x, a * ‖x‖ ^ 2 ≤ ⟪H x, x⟫) (m : E) (hγ : 0 < γ)
    (hν : ErrorLaw ν) : ∃ h₁ : ℝ, 0 < h₁ ∧ ∀ h, 0 < h → h ≤ h₁ → ∃ μ, IsLaw (nogin (J := J) H m γ) (noginDraws J ν) h μ := by
  have := hν.prob
  have p : IsProbabilityMeasure (noginDraws J ν) := by unfold noginDraws; infer_instance
  have R0 := rate_nonneg (H := H) hγ.le
  have K0 : 0 ≤ rate H γ + γ + ‖H‖ := by positivity
  have M0 : 0 ≤ 1 / 2 * ∫ ε : J → E, ‖Zhat 1 ε‖ ∂batch J ν := mul_nonneg (by norm_num) (integral_nonneg fun _ => norm_nonneg _)
  have r : ∀ (h : ℝ) (ω : (J → E) × E), 0 ≤ cap h ω.1 ∧ cap h ω.1 ≤ 1 := fun h ω => cap_range h ω.1
  have i : ∀ h, Integrable (fun ω : (J → E) × E => cap h ω.1) (noginDraws J ν) := fun h => (cap_integrable h).comp_fst _
  have e : ∀ h, ∫ ω : (J → E) × E, cap h ω.1 ∂noginDraws J ν ≤ (1 / 2 * ∫ ε : J → E, ‖Zhat 1 ε‖ ∂batch J ν) * h ^ 2 := fun h => by
    rw [noginDraws, integral_fun_fst (fun ε : J → E => cap h ε)]
    simp only [probReal_univ, one_smul]
    exact cap_mean hν h
  have n : ∀ h, 0 < h → h ≤ 1 → ∀ (z z' : E × E) (ω : (J → E) × E),
      ‖nogin H m γ h (z, ω) - nogin H m γ h (z', ω) - ((z - z') + h • flow H γ (z - z'))‖ ≤
        (rate H γ + γ + ‖H‖) * (h ^ 2 + cap h ω.1) * ‖z - z'‖ := fun h h0 h1 z z' ω => nogin_near hγ.le h0 h1 z z' ω
  exact isLaw_of_near (φ := fun h (ω : (J → E) × E) => cap h ω.1) (Φ := nogin (J := J) H m γ) sym a0 coer hγ K0 M0 r i e
    (fun h h0 => nogin_measurable hγ.le h0) n (m, 0) (fun h h0 => nogin_noise_memLp hγ.le hν h0)

/-- One choice of an object for every small step. -/
theorem family {X : Type*} [Inhabited X] {P : ℝ → X → Prop} (h : ∃ h₁ : ℝ, 0 < h₁ ∧ ∀ h, 0 < h → h ≤ h₁ → ∃ μ, P h μ) :
    ∃ μ : ℝ → X, ∀ᶠ h in 𝓝[>] 0, P h (μ h) := by
  obtain ⟨h₁, p, law⟩ := h
  have : ∀ h, ∃ μ, 0 < h → h ≤ h₁ → P h μ := fun h => by
    by_cases c : 0 < h ∧ h ≤ h₁
    · obtain ⟨μ, hμ⟩ := law h c.1 c.2; exact ⟨μ, fun _ _ => hμ⟩
    · exact ⟨default, fun a b => absurd ⟨a, b⟩ c⟩
  choose μ hμ using this
  exact ⟨μ, by filter_upwards [Ioc_mem_nhdsGT p] with h hh; exact hμ h hh.1 hh.2⟩

/-- **Skewed errors move the posterior mean of mCCAdL.** The target is `N(m, H⁻¹)`, the scalar friction `γ > 0` is fixed, and the errors have any law
with mean zero and finite third moments. For all small steps `h` the sampler has exactly one stationary law, and its mean position is
`m - (h² / (2 B²)) H⁻¹ k + o(h²)` with `k = E[ε |ε|²]`. -/
theorem mccadl_posterior (H : E ≃L[ℝ] E) (sym : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (a0 : 0 < a) (coer : ∀ x, a * ‖x‖ ^ 2 ≤ ⟪H x, x⟫) (m : E)
    (hγ : 0 < γ) (hν : ErrorLaw ν) (hB : 2 ≤ Fintype.card J) : ∃ μ : ℝ → Measure (E × E),
    (∀ᶠ h in 𝓝[>] 0, IsLaw (mccadl (J := J) (H : E →L[ℝ] E) m γ) (mccadlDraws J ν) h (μ h)) ∧
    (fun h => ∫ z, z.1 ∂μ h - m + (h ^ 2 / (2 * Fintype.card J ^ 2)) • H.symm (skew ν)) =o[𝓝[>] 0] fun h : ℝ => h ^ 2 := by
  obtain ⟨μ, hμ⟩ := family (mccadl_one_law (J := J) (H := (H : E →L[ℝ] E)) sym a0 coer m hγ hν)
  refine ⟨μ, hμ, mccadl_mean H m γ hν hB (hμ.mono fun h k => ?_)⟩
  have := k.1
  exact ⟨k.1, k.2.1, k.2.2.1.integrable one_le_two⟩

/-- **Skewed errors move the posterior mean of NOGIN**, by half as much: `m - (h² / (4 B²)) H⁻¹ k + o(h²)`. -/
theorem nogin_posterior (H : E ≃L[ℝ] E) (sym : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (a0 : 0 < a) (coer : ∀ x, a * ‖x‖ ^ 2 ≤ ⟪H x, x⟫) (m : E)
    (hγ : 0 < γ) (hν : ErrorLaw ν) (hB : 2 ≤ Fintype.card J) : ∃ μ : ℝ → Measure (E × E),
    (∀ᶠ h in 𝓝[>] 0, IsLaw (nogin (J := J) (H : E →L[ℝ] E) m γ) (noginDraws J ν) h (μ h)) ∧
    (fun h => ∫ z, z.1 ∂μ h - m + (h ^ 2 / (4 * Fintype.card J ^ 2)) • H.symm (skew ν)) =o[𝓝[>] 0] fun h : ℝ => h ^ 2 := by
  obtain ⟨μ, hμ⟩ := family (nogin_one_law (J := J) (H := (H : E →L[ℝ] E)) sym a0 coer m hγ hν)
  refine ⟨μ, hμ, nogin_mean H m hγ.le hν hB (hμ.mono fun h k => ?_)⟩
  have := k.1
  exact ⟨k.1, k.2.1, k.2.2.1.integrable one_le_two⟩

/-! ### An error law with a third moment that is not zero -/

/-- The error is `2 e` with probability `1/3` and `-e` with probability `2/3`. -/
noncomputable def twoPoint (e : E) : Measure E := (3 : ℝ≥0∞)⁻¹ • (dirac ((2 : ℝ) • e) + (dirac (-e) + dirac (-e)))

theorem twoPoint_integral (e : E) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] (f : E → V) :
    Integrable f (twoPoint e) ∧ ∫ x, f x ∂twoPoint e = (1 / 3 : ℝ) • (f ((2 : ℝ) • e) + (f (-e) + f (-e))) := by
  have d : ∀ y : E, Integrable f (dirac y) := fun y => integrable_dirac (by finiteness)
  have i := (d ((2 : ℝ) • e)).add_measure ((d (-e)).add_measure (d (-e)))
  refine ⟨i.smul_measure (by simp), ?_⟩
  rw [twoPoint, integral_smul_measure, integral_add_measure (d _) ((d (-e)).add_measure (d (-e))), integral_add_measure (d _) (d _),
    integral_dirac, integral_dirac]
  simp

/-- **Example**: this law has mean zero and the third moment `k = 2 |e|² e`, so that the shifts of the posterior means are not zero. -/
theorem errorLaw_twoPoint (e : E) : ErrorLaw (twoPoint e) ∧ skew (twoPoint e) = (2 * ‖e‖ ^ 2) • e := by
  refine ⟨⟨⟨?_⟩, (twoPoint_integral e _).1, ?_⟩, ?_⟩
  · simp only [twoPoint, _root_.smul_apply, _root_.add_apply, measure_univ, smul_eq_mul]
    rw [show (1 : ℝ≥0∞) + (1 + 1) = 3 by norm_num]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  · rw [(twoPoint_integral e fun x => x).2]; module
  · rw [skew, (twoPoint_integral e _).2, norm_smul, norm_neg, Real.norm_of_nonneg zero_le_two]; module

end laws

end RTS.OtherKicks
