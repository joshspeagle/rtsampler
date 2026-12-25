import RTS.Directional.OtherKicks.SkewedNoise
import RTS.Basics.LinearChains.StationaryChainLimits

/-!
# The means of a stationary law of mCCAdL and of NOGIN (paper on the thermostat: `sec:relation`, online appendix: `sec:s-skewed`)

The target is `N(m, H⁻¹)`, and the errors of the scores do not depend on the position. `mccadl` and `nogin` are the steps of the two samplers,
as functions of the state `(x, v)` and of the draws of the step. A stationary law with finite first moments gives equations between the mean
position, the mean velocity and the mean of the damped noise. The equations are exact at every step size.

* `HasMean`: rules for the means of random vectors, among them `HasMean.apply` for a random matrix and an independent random vector.
* `mccadl_equation`: with the mean score `s = H (m - x̄)` and `c = exp (-γh/2)`, the mean velocity is `-(h/2) s`, and
  `s + c² E[exp (-Ẑ/2)] s = -2 c² E[exp (-Ẑ/2) n]`.
* `nogin_equation`: the mean velocity is zero, and `s + E[f(Ẑ)] s = -E[f(Ẑ) n]`.
-/

open MeasureTheory Measure ProbabilityTheory Filter Topology Asymptotics
open scoped RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace RTS.OtherKicks

open CoordPath (law Stat)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Means of vectors -/

section calculus

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {N : Measure Ω'} {f g : Ω → E} {a b : E}

/-- The random vector `f` is integrable and has the mean `a`. -/
def HasMean (P : Measure Ω) (f : Ω → E) (a : E) : Prop := Integrable f P ∧ ∫ ω, f ω ∂P = a

theorem HasMean.add (hf : HasMean P f a) (hg : HasMean P g b) : HasMean P (fun ω => f ω + g ω) (a + b) :=
  ⟨hf.1.add hg.1, by rw [integral_add hf.1 hg.1, hf.2, hg.2]⟩

theorem HasMean.smul (hf : HasMean P f a) (c : ℝ) : HasMean P (fun ω => c • f ω) (c • a) := ⟨hf.1.smul c, by rw [integral_smul, hf.2]⟩

theorem HasMean.of_eq (hf : HasMean P f a) (e : ∀ ω, g ω = f ω) (e' : a = b) : HasMean P g b := by
  obtain rfl : g = f := funext e
  exact e' ▸ hf

theorem HasMean.fst [IsProbabilityMeasure N] [SFinite P] (hf : HasMean P f a) : HasMean (P.prod N) (fun p => f p.1) a :=
  ⟨hf.1.comp_fst N, by rw [integral_fun_fst, hf.2]; simp⟩

theorem HasMean.snd [IsProbabilityMeasure N] [SFinite P] (hf : HasMean P f a) : HasMean (N.prod P) (fun p => f p.2) a :=
  ⟨hf.1.comp_snd N, by rw [integral_fun_snd, hf.2]; simp⟩

variable [FiniteDimensional ℝ E]

theorem HasMean.const [IsProbabilityMeasure P] (a : E) : HasMean P (fun _ => a) a := ⟨integrable_const a, by simp⟩

theorem HasMean.map (hf : HasMean P f a) (L : E →L[ℝ] E) : HasMean P (fun ω => L (f ω)) (L a) :=
  ⟨L.integrable_comp hf.1, by rw [L.integral_comp_comm hf.1, hf.2]⟩

/-- **A random matrix and an independent random vector**: the mean of the product is the product of the means. -/
theorem HasMean.apply [IsProbabilityMeasure P] [IsProbabilityMeasure N] (hf : HasMean P f a) {A : Ω' → E →L[ℝ] E} (hA : Integrable A N) :
    HasMean (P.prod N) (fun p => A p.2 (f p.1)) ((∫ ω, A ω ∂N) a) := by
  have m : AEStronglyMeasurable (fun p : Ω × Ω' => A p.2 (f p.1)) (P.prod N) :=
    (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := E)).continuous.comp_aestronglyMeasurable
      ((hA.comp_snd P).aestronglyMeasurable.prodMk (hf.1.comp_fst N).aestronglyMeasurable)
  have i : Integrable (fun p : Ω × Ω' => A p.2 (f p.1)) (P.prod N) :=
    (hf.1.norm.mul_prod hA.norm).mono' m (.of_forall fun p => by rw [mul_comm]; exact (A p.2).le_opNorm _)
  refine ⟨i, ?_⟩
  rw [integral_prod _ i]
  have e : ∀ x, ∫ y, A y (f x) ∂N = (∫ y, A y ∂N) (f x) := fun x => (ContinuousLinearMap.integral_apply hA (f x)).symm
  simp only [e]
  rw [ContinuousLinearMap.integral_comp_comm _ hf.1, hf.2]

theorem HasMean.apply' [IsProbabilityMeasure P] [IsProbabilityMeasure N] (hf : HasMean P f a) {A : Ω' → E →L[ℝ] E} (hA : Integrable A N) :
    HasMean (N.prod P) (fun p => A p.1 (f p.2)) ((∫ ω, A ω ∂N) a) := by
  have m : AEStronglyMeasurable (fun p : Ω' × Ω => A p.1 (f p.2)) (N.prod P) :=
    (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := E)).continuous.comp_aestronglyMeasurable
      ((hA.comp_fst P).aestronglyMeasurable.prodMk (hf.1.comp_snd N).aestronglyMeasurable)
  have i : Integrable (fun p : Ω' × Ω => A p.1 (f p.2)) (N.prod P) :=
    (hA.norm.mul_prod hf.1.norm).mono' m (.of_forall fun p => (A p.1).le_opNorm _)
  refine ⟨i, ?_⟩
  rw [integral_prod _ i]
  have e : ∀ y, ∫ x, A y (f x) ∂P = A y a := fun y => by rw [ContinuousLinearMap.integral_comp_comm _ hf.1, hf.2]
  simp only [e]
  exact (ContinuousLinearMap.integral_apply hA a).symm

/-- In a stationary law the mean of a component is the same after a step. -/
theorem mean_next {S : Type*} [MeasurableSpace S] [MeasurableSpace E] [BorelSpace E] {Φ : S × Ω → S} (mΦ : Measurable Φ) {μ : Measure S}
    (st : Stat Φ P μ) {u : S → E} (mu : Measurable u) (h : HasMean (μ.prod P) (fun p => u (Φ p)) b) : ∫ z, u z ∂μ = b := by
  have e : (μ.prod P).map Φ = μ := st
  conv_lhs => rw [← e]
  rw [integral_map mΦ.aemeasurable mu.aestronglyMeasurable]
  exact h.2

end calculus

variable {J : Type*} [Fintype J]

/-! ### The two samplers -/

/-- **One step of mCCAdL** with the fixed scalar friction `γ`, for the target `N(m, H⁻¹)`. The state is the position `x` and the velocity `v`.
The draws are the errors `ε` of the batch and two standard normal vectors `ξ₁` and `ξ₂`. The kick uses the gradients at `x`. After half a drift
the velocity is damped by one half of the scalar friction with its refresh, by `exp (-Ẑ/2)`, and by the other half of the scalar friction with
its refresh. The other half of the drift ends the step. -/
noncomputable def mccadl (H : E →L[ℝ] E) (m : E) (γ h : ℝ) (q : (E × E) × (J → E) × E × E) : E × E :=
  let c := Real.exp (-(γ * h / 2))
  let r := √(1 - Real.exp (-(γ * h)))
  let v₁ := q.1.2 + h • (H (m - q.1.1) + mean q.2.1)
  let x₁ := q.1.1 + (h / 2) • v₁
  let v₂ := c • NormedSpace.exp ((-(1 / 2) : ℝ) • Zhat h q.2.1) (c • v₁ + r • q.2.2.1) + r • q.2.2.2
  (x₁ + (h / 2) • v₂, v₂)

/-- **One step of NOGIN** with the friction `γ`, for the target `N(m, H⁻¹)`. The draws are the errors `ε` of the batch and a standard normal
vector `ξ`. The gradients are taken at the midpoint `y`. The vector `a`, one half of the kick with its share of the refresh, is added before and
after the damping by `f(Ẑ)`, where `f(z) = (1 - t - z/4) / (1 + t + z/4)` and `t = tanh (γ h / 2)`. -/
noncomputable def nogin (H : E →L[ℝ] E) (m : E) (γ h : ℝ) (q : (E × E) × (J → E) × E) : E × E :=
  let t := Real.tanh (γ * h / 2)
  let y := q.1.1 + (h / 2) • q.1.2
  let a := (h / 2) • (H (m - y) + mean q.2.1) + √t • q.2.2
  let v' := balanced t (Zhat h q.2.1) (q.1.2 + a) + a
  (y + (h / 2) • v', v')

section chains

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ν : Measure E} {H : E →L[ℝ] E} {m : E} {γ h : ℝ}

variable (J) in
/-- The law of the draws of a step of mCCAdL. -/
noncomputable def mccadlDraws (ν : Measure E) : Measure ((J → E) × E × E) := (batch J ν).prod ((stdGaussian E).prod (stdGaussian E))

variable (J) in
/-- The law of the draws of a step of NOGIN. -/
noncomputable def noginDraws (ν : Measure E) : Measure ((J → E) × E) := (batch J ν).prod (stdGaussian E)

theorem mccadl_measurable (h0 : 0 < h) : Measurable (mccadl (J := J) H m γ h) := by
  obtain ⟨F, hF⟩ : ∃ F : (J → E) → E →L[ℝ] E, F = fun ε => NormedSpace.exp ((-(1 / 2) : ℝ) • Zhat h ε) := ⟨_, rfl⟩
  have c : Continuous F := by rw [hF]; exact exp_damping.cont h h0
  have n : Continuous (mean : (J → E) → E) := mean_continuous
  have e : ∀ ε : J → E, NormedSpace.exp ((-(1 / 2) : ℝ) • Zhat h ε) = F ε := fun ε => by rw [hF]
  refine Continuous.measurable ?_
  unfold mccadl
  simp only [e]
  fun_prop

theorem nogin_measurable (hγ : 0 ≤ γ) (h0 : 0 < h) : Measurable (nogin (J := J) H m γ h) := by
  obtain ⟨F, hF⟩ : ∃ F : (J → E) → E →L[ℝ] E, F = fun ε => balanced (Real.tanh (γ * h / 2)) (Zhat h ε) := ⟨_, rfl⟩
  have c : Continuous F := by rw [hF]; exact (nogin_damping hγ).cont h h0
  have n : Continuous (mean : (J → E) → E) := mean_continuous
  have e : ∀ ε : J → E, balanced (Real.tanh (γ * h / 2)) (Zhat h ε) = F ε := fun ε => by rw [hF]
  refine Continuous.measurable ?_
  unfold nogin
  simp only [e]
  fun_prop

theorem normal_mean : HasMean (stdGaussian E) (fun ξ => ξ) (0 : E) := ⟨IsGaussian.integrable_id, integral_id_stdGaussian⟩

/-- The damped noise is integrable. -/
theorem HalfDamping.noise_integrable {F : ℝ → (J → E) → E →L[ℝ] E} {a q : ℝ → ℝ} (D : HalfDamping F a q) (hν : ErrorLaw ν)
    (hB : 2 ≤ Fintype.card J) (h0 : 0 < h) : Integrable (fun ε => F h ε (mean ε)) (batch J ν) := by
  refine ((D.integrable hν hB h0).add ((mean_integral hν).1.smul (a h))).congr (.of_forall fun ε => ?_)
  change F h ε (mean ε) - a h • mean ε + a h • mean ε = _
  module

/-- **The mean of a stationary law of mCCAdL.** The mean velocity is `-(h/2) s` for the mean score `s = H (m - x̄)`, and the damping relates `s` to the
mean of the damped noise. With `c = exp (-γh/2)`: `s + c² E[exp (-Ẑ/2)] s = -2 c² E[exp (-Ẑ/2) n]`. -/
theorem mccadl_equation (hν : ErrorLaw ν) (hB : 2 ≤ Fintype.card J) (h0 : 0 < h) {μ : Measure (E × E)} [IsProbabilityMeasure μ]
    (st : Stat (mccadl (J := J) H m γ h) (mccadlDraws J ν) μ) (first : Integrable (fun z => z) μ) :
    ∫ z, z.2 ∂μ = -((h / 2) • H (m - ∫ z, z.1 ∂μ)) ∧
    H (m - ∫ z, z.1 ∂μ) + Real.exp (-(γ * h)) • (∫ ε : J → E, NormedSpace.exp ((-(1 / 2) : ℝ) • Zhat h ε) ∂batch J ν) (H (m - ∫ z, z.1 ∂μ)) =
      -((2 * Real.exp (-(γ * h))) • ∫ ε : J → E, NormedSpace.exp ((-(1 / 2) : ℝ) • Zhat h ε) (mean ε) ∂batch J ν) := by
  have := hν.prob
  let F : (J → E) → E →L[ℝ] E := fun ε => NormedSpace.exp ((-(1 / 2) : ℝ) • Zhat h ε)
  have iF : Integrable F (batch J ν) := exp_damping.matrix_integrable hν h0
  have iW : Integrable (fun ε => F ε (mean ε)) (batch J ν) := exp_damping.noise_integrable hν hB h0
  obtain ⟨X, hX⟩ : ∃ X, X = ∫ z, z.1 ∂μ := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = ∫ z, z.2 ∂μ := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = Real.exp (-(γ * h / 2)) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = √(1 - Real.exp (-(γ * h))) := ⟨_, rfl⟩
  have cc : Real.exp (-(γ * h)) = c * c := by rw [hc, ← Real.exp_add]; congr 1; ring
  let G := (stdGaussian E).prod (stdGaussian E)
  let D := (batch J ν).prod G
  have x1 : HasMean μ (fun z => z.1) X := ⟨first.fst, hX.symm⟩
  have v1 : HasMean μ (fun z => z.2) V := ⟨first.snd, hV.symm⟩
  -- the mean of the velocity after the kick, without the noise
  have u1 : HasMean μ (fun z : E × E => z.2 + h • H (m - z.1)) (V + h • H (m - X)) :=
    v1.add ((((HasMean.const m).add (x1.smul (-1))).map H).smul h |>.of_eq (fun z => by congr 2; module) (by congr 2; module))
  have n1 : HasMean (μ.prod D) (fun p => mean p.2.1) 0 := (HasMean.fst (N := G) (mean_integral (J := J) hν)).snd
  -- the four parts of the new velocity
  have iF' : Integrable (fun ω : (J → E) × E × E => F ω.1) D := iF.comp_fst G
  have eF : ∫ ω : (J → E) × E × E, F ω.1 ∂D = ∫ ε, F ε ∂batch J ν := by rw [integral_fun_fst]; simp
  have t1 := u1.apply iF'
  rw [eF] at t1
  have t2 : HasMean (μ.prod D) (fun p => F p.2.1 (mean p.2.1)) (∫ ε, F ε (mean ε) ∂batch J ν) :=
    (HasMean.fst (N := G) (P := batch J ν) (f := fun ε => F ε (mean ε)) ⟨iW, rfl⟩).snd
  have t3 : HasMean (μ.prod D) (fun p => F p.2.1 p.2.2.1) 0 :=
    ((HasMean.apply' (HasMean.fst (N := stdGaussian E) (normal_mean (E := E))) iF).snd).of_eq (fun _ => rfl) (map_zero _)
  have t4 : HasMean (μ.prod D) (fun p => p.2.2.2) (0 : E) :=
    ((HasMean.snd (N := stdGaussian E) (normal_mean (E := E))).snd (N := batch J ν)).snd
  have v2 : HasMean (μ.prod D) (fun p => (mccadl (J := J) H m γ h p).2)
      ((c * c) • (∫ ε, F ε ∂batch J ν) (V + h • H (m - X)) + (c * c * h) • ∫ ε, F ε (mean ε) ∂batch J ν) :=
    ((((t1.smul (c * c)).add (t2.smul (c * c * h))).add (t3.smul (c * r))).add (t4.smul r)).of_eq (fun p => by
      simp only [mccadl, ← hc, ← hr, map_add, map_smul, smul_add]
      simp only [F]
      module) (by module)
  have x2 : HasMean (μ.prod D) (fun p => (mccadl (J := J) H m γ h p).1) (X + (h / 2) • (V + h • H (m - X)) + (h / 2) • V) := by
    have v2' : HasMean (μ.prod D) (fun p => (mccadl (J := J) H m γ h p).2) V :=
      ⟨v2.1, by rw [hV]; exact (mean_next (mccadl_measurable h0) st measurable_snd ⟨v2.1, rfl⟩).symm⟩
    exact (((x1.fst (N := D)).add (((u1.fst (N := D)).add (n1.smul h)).smul (h / 2))).add (v2'.smul (h / 2))).of_eq (fun p => by
      simp only [mccadl]; module) (by module)
  have e2 := mean_next (mccadl_measurable h0) st measurable_snd v2
  have e1 := mean_next (mccadl_measurable h0) st measurable_fst x2
  rw [← hV] at e2
  rw [← hX] at e1
  have h2 : (h / 2) ≠ 0 := by positivity
  have k1 : V = -((h / 2) • H (m - X)) := by
    have z : (h / 2) • ((2 : ℝ) • V + h • H (m - X)) = 0 := by
      linear_combination (norm := module) -e1
    have z' := (smul_eq_zero.mp z).resolve_left h2
    linear_combination (norm := module) (1 / 2 : ℝ) • z'
  rw [← hX, ← hV]
  refine ⟨k1, ?_⟩
  have k2 : V + h • H (m - X) = (h / 2) • H (m - X) := by rw [k1]; module
  rw [k2, k1, map_smul] at e2
  have z : (h / 2) • (H (m - X) + Real.exp (-(γ * h)) • (∫ ε, F ε ∂batch J ν) (H (m - X)) +
      (2 * Real.exp (-(γ * h))) • ∫ ε, F ε (mean ε) ∂batch J ν) = 0 := by
    rw [cc]; linear_combination (norm := module) -e2
  exact eq_neg_of_add_eq_zero_left ((smul_eq_zero.mp z).resolve_left h2)

/-- **The mean of a stationary law of NOGIN.** The mean velocity is zero, and the mean score `s = H (m - x̄)` satisfies
`s + E[f(Ẑ)] s = -E[f(Ẑ) n]`. -/
theorem nogin_equation (hγ : 0 ≤ γ) (hν : ErrorLaw ν) (hB : 2 ≤ Fintype.card J) (h0 : 0 < h) {μ : Measure (E × E)} [IsProbabilityMeasure μ]
    (st : Stat (nogin (J := J) H m γ h) (noginDraws J ν) μ) (first : Integrable (fun z => z) μ) :
    ∫ z, z.2 ∂μ = 0 ∧ H (m - ∫ z, z.1 ∂μ) + (∫ ε : J → E, balanced (Real.tanh (γ * h / 2)) (Zhat h ε) ∂batch J ν) (H (m - ∫ z, z.1 ∂μ)) =
      -∫ ε : J → E, balanced (Real.tanh (γ * h / 2)) (Zhat h ε) (mean ε) ∂batch J ν := by
  have := hν.prob
  let F : (J → E) → E →L[ℝ] E := fun ε => balanced (Real.tanh (γ * h / 2)) (Zhat h ε)
  have iF : Integrable F (batch J ν) := (nogin_damping hγ).matrix_integrable hν h0
  have iW : Integrable (fun ε => F ε (mean ε)) (batch J ν) := (nogin_damping hγ).noise_integrable hν hB h0
  obtain ⟨X, hX⟩ : ∃ X, X = ∫ z, z.1 ∂μ := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = ∫ z, z.2 ∂μ := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = √(Real.tanh (γ * h / 2)) := ⟨_, rfl⟩
  let D := (batch J ν).prod (stdGaussian E)
  have x1 : HasMean μ (fun z => z.1) X := ⟨first.fst, hX.symm⟩
  have v1 : HasMean μ (fun z => z.2) V := ⟨first.snd, hV.symm⟩
  -- the mean of the push of the score at the midpoint
  have s1 : HasMean μ (fun z : E × E => (h / 2) • H (m - (z.1 + (h / 2) • z.2))) ((h / 2) • H (m - (X + (h / 2) • V))) :=
    ((((HasMean.const m).add ((x1.add (v1.smul (h / 2))).smul (-1))).map H).smul (h / 2)).of_eq
      (fun z => by congr 2; module) (by congr 2; module)
  have n1 : HasMean (μ.prod D) (fun p => mean p.2.1) 0 := (HasMean.fst (N := stdGaussian E) (mean_integral (J := J) hν)).snd
  have g1 : HasMean (μ.prod D) (fun p => p.2.2) (0 : E) := (HasMean.snd (N := batch J ν) (normal_mean (E := E))).snd
  have iF' : Integrable (fun ω : (J → E) × E => F ω.1) D := iF.comp_fst (stdGaussian E)
  have eF : ∫ ω : (J → E) × E, F ω.1 ∂D = ∫ ε, F ε ∂batch J ν := by rw [integral_fun_fst]; simp
  have t1 := (v1.add s1).apply iF'
  rw [eF] at t1
  have t2 : HasMean (μ.prod D) (fun p => F p.2.1 (mean p.2.1)) (∫ ε, F ε (mean ε) ∂batch J ν) :=
    (HasMean.fst (N := stdGaussian E) (P := batch J ν) (f := fun ε => F ε (mean ε)) ⟨iW, rfl⟩).snd
  have t3 : HasMean (μ.prod D) (fun p => F p.2.1 p.2.2) 0 :=
    ((HasMean.apply' (normal_mean (E := E)) iF).snd).of_eq (fun _ => rfl) (map_zero _)
  have v2 : HasMean (μ.prod D) (fun p => (nogin (J := J) H m γ h p).2)
      ((∫ ε, F ε ∂batch J ν) (V + (h / 2) • H (m - (X + (h / 2) • V))) + (h / 2) • ∫ ε, F ε (mean ε) ∂batch J ν +
        (h / 2) • H (m - (X + (h / 2) • V))) :=
    ((((t1.add (t2.smul (h / 2))).add (t3.smul r)).add (s1.fst (N := D))).add ((n1.smul (h / 2)).add (g1.smul r))).of_eq (fun p => by
      simp only [nogin, ← hr, map_add, map_smul, smul_add]
      simp only [F]
      module) (by module)
  have x2 : HasMean (μ.prod D) (fun p => (nogin (J := J) H m γ h p).1) (X + (h / 2) • V + (h / 2) • V) := by
    have v2' : HasMean (μ.prod D) (fun p => (nogin (J := J) H m γ h p).2) V :=
      ⟨v2.1, by rw [hV]; exact (mean_next (nogin_measurable hγ h0) st measurable_snd ⟨v2.1, rfl⟩).symm⟩
    exact (((x1.fst (N := D)).add ((v1.fst (N := D)).smul (h / 2))).add (v2'.smul (h / 2))).of_eq (fun p => by simp only [nogin]) rfl
  have e2 := mean_next (nogin_measurable hγ h0) st measurable_snd v2
  have e1 := mean_next (nogin_measurable hγ h0) st measurable_fst x2
  rw [← hV] at e2
  rw [← hX] at e1
  have h2 : (h / 2) ≠ 0 := by positivity
  have k1 : V = 0 := by
    have z : h • V = 0 := by linear_combination (norm := module) -e1
    exact (smul_eq_zero.mp z).resolve_left h0.ne'
  rw [← hX, ← hV]
  refine ⟨k1, ?_⟩
  rw [k1] at e2
  simp only [smul_zero, add_zero, zero_add, map_smul] at e2
  have z : (h / 2) • (H (m - X) + (∫ ε, F ε ∂batch J ν) (H (m - X)) + ∫ ε, F ε (mean ε) ∂batch J ν) = 0 := by
    linear_combination (norm := module) -e2
  exact eq_neg_of_add_eq_zero_left ((smul_eq_zero.mp z).resolve_left h2)

end chains

end RTS.OtherKicks
