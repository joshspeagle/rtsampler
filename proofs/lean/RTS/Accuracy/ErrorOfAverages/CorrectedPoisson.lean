import RTS.Directional.MiniBatchBias.MiniBatchOnePoisson
import RTS.Accuracy.BiasSize.PoissonVelocityGradient
import RTS.Accuracy.ErrorOfAverages.MarkovChainAverages

/-!
# The corrected solution of the Poisson equation (paper: `thm:averages`)

`k h` is a family of kernels with the expansion `P φ = φ + h L φ + h² A₂ φ + h³ A₃ φ + O(h⁴)`. For a solution `φ` of
`L φ = F` two correctors give `Φ = φ + h w₁ + h² w₂` with `P Φ - Φ = h (F - h² b) + O(h⁴)`, where `h² b` is the leading
term of the stationary mean of `F` (`corrector`). The conditional variance of `Φ` after a step is
`h (L φ² - 2 φ L φ) + O(h²)` (`vc_expand`). `Pk_expands` is the expansion of the chain of the algorithm.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.TavgExpand

open StepExpansion StepBias ChainDecay KineticRefresh StepSplitting SplitStep ChainStep RefreshExpansion ChainGenerator
  BiasFormula MinibatchBias ExplGrad TavgChain RandomStep

section order

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {V : E × E → ℝ} {h₀ : ℝ} {i j : ℕ}
  {f g : ℝ → E × E → ℝ}

/-- `f h` is `O(h^j)` with slow growth. -/
def BO (V : E × E → ℝ) (h₀ : ℝ) (j : ℕ) (f : ℝ → E × E → ℝ) : Prop :=
  ∀ θ : ℝ, 0 < θ → ∃ A, 0 ≤ A ∧ ∀ h, 0 < h → h ≤ h₀ → ∀ z, |f h z| ≤ A * h ^ j * exp (θ * V z)

theorem BO.add (hf : BO V h₀ j f) (hg : BO V h₀ j g) : BO V h₀ j fun h z => f h z + g h z := fun θ hθ => by
  obtain ⟨A, A0, hA⟩ := hf θ hθ
  obtain ⟨B, B0, hB⟩ := hg θ hθ
  refine ⟨A + B, by positivity, fun h h0 h1 z => (abs_add_le _ _).trans ?_⟩
  exact (add_le_add (hA h h0 h1 z) (hB h h0 h1 z)).trans (le_of_eq (by ring))

theorem BO.mul (hf : BO V h₀ i f) (hg : BO V h₀ j g) : BO V h₀ (i + j) fun h z => f h z * g h z := fun θ hθ => by
  obtain ⟨A, A0, hA⟩ := hf (θ / 2) (by positivity)
  obtain ⟨B, B0, hB⟩ := hg (θ / 2) (by positivity)
  refine ⟨A * B, by positivity, fun h h0 h1 z => ?_⟩
  rw [abs_mul]
  refine (mul_le_mul (hA h h0 h1 z) (hB h h0 h1 z) (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
  rw [show θ * V z = θ / 2 * V z + θ / 2 * V z by ring, exp_add, pow_add]; ring

theorem BO.le (hf : BO V h₀ i f) (hij : j ≤ i) (hh : h₀ ≤ 1) : BO V h₀ j f := fun θ hθ => by
  obtain ⟨A, A0, hA⟩ := hf θ hθ
  refine ⟨A, A0, fun h h0 h1 z => (hA h h0 h1 z).trans ?_⟩
  have := pow_le_pow_of_le_one h0.le (h1.trans hh) hij
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this A0) (exp_pos _).le

theorem BO.congr (hf : BO V h₀ j f) (e : ∀ h, 0 < h → h ≤ h₀ → ∀ z, g h z = f h z) : BO V h₀ j g := fun θ hθ => by
  obtain ⟨A, A0, hA⟩ := hf θ hθ
  exact ⟨A, A0, fun h h0 h1 z => by rw [e h h0 h1 z]; exact hA h h0 h1 z⟩

theorem BO.pow (hf : BO V h₀ i f) (j : ℕ) : BO V h₀ (j + i) fun h z => h ^ j * f h z := fun θ hθ => by
  obtain ⟨A, A0, hA⟩ := hf θ hθ
  refine ⟨A, A0, fun h h0 h1 z => ?_⟩
  rw [abs_mul, abs_of_pos (pow_pos h0 j)]
  exact (mul_le_mul_of_nonneg_left (hA h h0 h1 z) (pow_pos h0 j).le).trans (le_of_eq (by rw [pow_add]; ring))

theorem BO.const_mul (hf : BO V h₀ j f) (c : ℝ) : BO V h₀ j fun h z => c * f h z := fun θ hθ => by
  obtain ⟨A, A0, hA⟩ := hf θ hθ
  refine ⟨|c| * A, by positivity, fun h h0 h1 z => ?_⟩
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left (hA h h0 h1 z) (abs_nonneg c)).trans (le_of_eq (by ring))

theorem BO.slow {a : E × E → ℝ} (ha : Slow V a) : BO V h₀ 0 fun _ z => a z := fun θ hθ => by
  obtain ⟨A, A0, hA⟩ := ha θ hθ
  exact ⟨A, A0, fun h _ _ z => by rw [pow_zero, mul_one]; exact hA z⟩

/-- A number that is smaller than every multiple of `h` is zero. -/
theorem zero_of_small {c K : ℝ} (h0 : 0 < h₀) (H : ∀ h, 0 < h → h ≤ h₀ → |c| ≤ K * h) : c = 0 := by
  by_contra hc
  have c0 : 0 < |c| := abs_pos.mpr hc
  have q0 : 0 < min h₀ (|c| / (2 * (|K| + 1))) := lt_min h0 (by positivity)
  have q1 := H _ q0 (min_le_left _ _)
  have q2 : K * min h₀ (|c| / (2 * (|K| + 1))) ≤ |K| * (|c| / (2 * (|K| + 1))) :=
    (mul_le_mul_of_nonneg_right (le_abs_self K) q0.le).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg K))
  have q3 : |K| * (|c| / (2 * (|K| + 1))) ≤ |c| / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [abs_nonneg K]
  linarith

end order

/-- A bound for the mean of a nonnegative function. -/
theorem mean_bd {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {W : Ω → ℝ} (mW : Measurable W) (W0 : ∀ o, 0 ≤ W o) {B : ℝ}
    (B0 : 0 ≤ B) (h : ∫⁻ o, ENNReal.ofReal (W o) ∂Q ≤ ENNReal.ofReal B) : Integrable W Q ∧ ∫ o, W o ∂Q ≤ B := by
  have i : Integrable W Q := by
    refine ⟨mW.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall W0)]
    exact h.trans_lt ENNReal.ofReal_lt_top
  refine ⟨i, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall W0) mW.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal B0 h

/-- A bound for the mean of a function below a multiple of `W`. -/
theorem mean_le {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {W f : Ω → ℝ} {A B : ℝ} (A0 : 0 ≤ A) (i : Integrable W Q)
    (h : ∫ o, W o ∂Q ≤ B) (hf : ∀ o, |f o| ≤ A * W o) : |∫ o, f o ∂Q| ≤ A * B := by
  have := norm_integral_le_of_norm_le (i.const_mul A) (.of_forall fun o => (norm_eq_abs _).le.trans (hf o))
  rw [integral_const_mul, norm_eq_abs] at this
  exact this.trans (mul_le_mul_of_nonneg_left h A0)

section kernels

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {V : E × E → ℝ} {Γ : Set E} {h₀ : ℝ} {k : ℝ → Kernel (E × E) (E × E)} {L A₂ A₃ : (E × E → ℝ) → E × E → ℝ}

theorem act3 (X : Expands V Γ h₀ k L A₂ A₃) (mV : Measurable V) {a b c : E × E → ℝ} (ha : Test V Γ a) (hb : Test V Γ b)
    (hc : Test V Γ c) {h : ℝ} (h0 : 0 < h) (h1 : h ≤ h₀) (s t : ℝ) (z : E × E) :
    act (k h) (fun z => a z + s * b z + t * c z) z = act (k h) a z + s * act (k h) b z + t * act (k h) c z := by
  have ia := slow_integrable X.tame ha.1.1.continuous.measurable mV ha.1.slow' h0 h1 z
  have ib := slow_integrable X.tame hb.1.1.continuous.measurable mV hb.1.slow' h0 h1 z
  have ic := slow_integrable X.tame hc.1.1.continuous.measurable mV hc.1.slow' h0 h1 z
  have i1 : Integrable (fun y => a y + s * b y) (k h z) := ia.add (ib.const_mul s)
  unfold act
  rw [integral_add i1 (ic.const_mul t), integral_add ia (ib.const_mul s), integral_const_mul, integral_const_mul]

theorem ex2 (X : Expands V Γ h₀ k L A₂ A₃) (hh : h₀ ≤ 1) {a : E × E → ℝ} (ha : Test V Γ a) :
    BO V h₀ 2 fun h z => act (k h) a z - a z - h * L a z := by
  have r : BO V h₀ 4 _ := X.rem a ha
  have r2 : BO V h₀ (2 + 0) _ := (BO.slow (h₀ := h₀) (X.test₂ a ha).1.slow').pow 2
  have r3 : BO V h₀ (3 + 0) _ := (BO.slow (h₀ := h₀) (X.test₃ a ha).1.slow').pow 3
  exact ((r.le (by norm_num) hh).add (r2.add (r3.le (by norm_num) hh))).congr fun h h0 h1 z => by ring

theorem ex1 (X : Expands V Γ h₀ k L A₂ A₃) (hh : h₀ ≤ 1) {a : E × E → ℝ} (ha : Test V Γ a) :
    BO V h₀ 1 fun h z => act (k h) a z - a z := by
  have r1 : BO V h₀ (1 + 0) _ := (BO.slow (h₀ := h₀) (X.test₁ a ha).1.slow').pow 1
  exact (((ex2 X hh ha).le (by norm_num) hh).add r1).congr fun h h0 h1 z => by ring

theorem ex0 (X : Expands V Γ h₀ k L A₂ A₃) (hh : h₀ ≤ 1) {a : E × E → ℝ} (ha : Test V Γ a) :
    BO V h₀ 0 fun h z => act (k h) a z :=
  (((ex1 X hh ha).le (by norm_num) hh).add (BO.slow ha.1.slow')).congr fun h h0 h1 z => by ring

/-- The corrected function. -/
def Phi (φ w₁ w₂ : E × E → ℝ) (h : ℝ) (z : E × E) : ℝ := φ z + h * w₁ z + h ^ 2 * w₂ z

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Phi_test {φ w₁ w₂ : E × E → ℝ} (h1 : Test V Γ φ) (h2 : Test V Γ w₁) (h3 : Test V Γ w₂) (h : ℝ) :
    Test V Γ (Phi φ w₁ w₂ h) :=
  ⟨(h1.1.add (h2.1.smul h)).add (h3.1.smul (h ^ 2)), fun g hg z => by simp only [Phi, h1.2 g hg z, h2.2 g hg z, h3.2 g hg z]⟩

theorem drift_expand (X : Expands V Γ h₀ k L A₂ A₃) (hh : h₀ ≤ 1) (mV : Measurable V) {φ w₁ w₂ : E × E → ℝ}
    (h1 : Test V Γ φ) (h2 : Test V Γ w₁) (h3 : Test V Γ w₂) :
    BO V h₀ 4 fun h z => act (k h) (Phi φ w₁ w₂ h) z - Phi φ w₁ w₂ h z -
      (h * L φ z + h ^ 2 * (A₂ φ z + L w₁ z) + h ^ 3 * (A₃ φ z + A₂ w₁ z + L w₂ z)) := by
  have r1 : BO V h₀ 4 _ := X.rem φ h1
  have r2 : BO V h₀ (1 + 4) _ := BO.pow (X.rem w₁ h2) 1
  have r3 : BO V h₀ (2 + 4) _ := BO.pow (X.rem w₂ h3) 2
  have r4 : BO V h₀ (4 + 0) _ := (BO.slow (h₀ := h₀) (X.test₃ w₁ h2).1.slow').pow 4
  have r5 : BO V h₀ (4 + 0) _ := (BO.slow (h₀ := h₀) (X.test₂ w₂ h3).1.slow').pow 4
  have r6 : BO V h₀ (5 + 0) _ := (BO.slow (h₀ := h₀) (X.test₃ w₂ h3).1.slow').pow 5
  refine ((r1.add ((r2.le (by norm_num) hh).add (r3.le (by norm_num) hh))).add
    (r4.add (r5.add (r6.le (by norm_num) hh)))).congr fun h k0 k1 z => ?_
  have := act3 X mV h1 h2 h3 k0 k1 h (h ^ 2) z
  rw [show Phi φ w₁ w₂ h = fun z => φ z + h * w₁ z + h ^ 2 * w₂ z from rfl, this]
  ring

/-- **The correctors.** `h² b` is the leading term of the mean of `L φ` under the stationary laws. -/
theorem corrector [∀ h, IsMarkovKernel (k h)] (X : Expands V Γ h₀ k L A₂ A₃) (hh : h₀ ≤ 1) (h00 : 0 < h₀)
    (mV : Measurable V) (solv : ∀ g, Test V Γ g → ∃ ψ, Test V Γ ψ ∧ ∃ c, ∀ z, L ψ z = g z + c) {φ : E × E → ℝ}
    (hφ : Test V Γ φ) {b θ B D : ℝ} (θ0 : 0 < θ) (B0 : 0 ≤ B)
    (st : ∀ h, 0 < h → h ≤ h₀ → ∃ μ : Measure (E × E), IsProbabilityMeasure μ ∧ Stat Γ (k h) μ ∧
      ∫⁻ z, ENNReal.ofReal (exp (θ * V z)) ∂μ ≤ ENNReal.ofReal B ∧ |∫ z, L φ z ∂μ - h ^ 2 * b| ≤ D * h ^ 3) :
    ∃ w₁ w₂, Test V Γ w₁ ∧ Test V Γ w₂ ∧
      BO V h₀ 4 fun h z => act (k h) (Phi φ w₁ w₂ h) z - Phi φ w₁ w₂ h z - h * (L φ z - h ^ 2 * b) := by
  have neg : ∀ {a : E × E → ℝ}, Test V Γ a → Test V Γ fun z => -a z := fun {a} ha =>
    ⟨by simpa using ha.1.smul (-1), fun g hg z => by simp only [ha.2 g hg z]⟩
  obtain ⟨w₁, t1, c₁, e1⟩ := solv _ (neg (X.test₂ φ hφ))
  have t3 : Test V Γ fun z => A₃ φ z + A₂ w₁ z := ⟨(X.test₃ φ hφ).1.add (X.test₂ w₁ t1).1, fun g hg z => by
    simp only [(X.test₃ φ hφ).2 g hg z, (X.test₂ w₁ t1).2 g hg z]⟩
  obtain ⟨w₂, t2, c₂, e2⟩ := solv _ (neg t3)
  have main := (drift_expand X hh mV hφ t1 t2).congr (g := fun h z => act (k h) (Phi φ w₁ w₂ h) z - Phi φ w₁ w₂ h z -
    (h * L φ z + h ^ 2 * c₁ + h ^ 3 * c₂)) fun h _ _ z => by rw [e1, e2]; ring
  obtain ⟨A, A0, hA⟩ := main θ θ0
  have tL := X.test₁ φ hφ
  -- the mean under the stationary law
  have key : ∀ h, 0 < h → h ≤ h₀ → |h * c₁ + h ^ 2 * (c₂ + b)| ≤ (A * B + D) * h ^ 3 := fun h h0 h1 => by
    obtain ⟨μ, hμ, sμ, bμ, mμ⟩ := st h h0 h1
    obtain ⟨iW, lW⟩ := mean_bd (by fun_prop) (fun z => (exp_pos (θ * V z)).le) B0 bμ
    have tP := Phi_test hφ t1 t2 h
    have iP : Integrable (Phi φ w₁ w₂ h) μ := slow_int tP.1.1.continuous.measurable mV tP.1.slow' θ0 ENNReal.ofReal_ne_top bμ
    have iL : Integrable (L φ) μ := slow_int tL.1.1.continuous.measurable mV tL.1.slow' θ0 ENNReal.ofReal_ne_top bμ
    obtain ⟨i1, i2⟩ := stat_integral sμ tP.1.1.continuous.measurable tP.2 iP
    have m1 := mean_le (f := fun z => act (k h) (Phi φ w₁ w₂ h) z - Phi φ w₁ w₂ h z - (h * L φ z + h ^ 2 * c₁ + h ^ 3 * c₂))
      (by positivity : 0 ≤ A * h ^ 4) iW lW (hA h h0 h1)
    have j1 : Integrable (fun z => act (k h) (Phi φ w₁ w₂ h) z - Phi φ w₁ w₂ h z) μ := i1.sub iP
    have j2 : Integrable (fun z => h * L φ z + (h ^ 2 * c₁ + h ^ 3 * c₂)) μ := (iL.const_mul h).add (integrable_const _)
    have m2 : ∫ z, (act (k h) (Phi φ w₁ w₂ h) z - Phi φ w₁ w₂ h z - (h * L φ z + h ^ 2 * c₁ + h ^ 3 * c₂)) ∂μ =
        -(h * ∫ z, L φ z ∂μ + (h ^ 2 * c₁ + h ^ 3 * c₂)) := by
      simp only [add_assoc]
      rw [integral_sub j1 j2, integral_sub i1 iP, i2, sub_self, zero_sub, integral_add (iL.const_mul h) (integrable_const _),
        integral_const_mul, integral_const, probReal_univ, one_smul]
    rw [m2, abs_neg] at m1
    have m3 : |h * (h * c₁ + h ^ 2 * (c₂ + b))| ≤ h * ((A * B + D) * h ^ 3) := by
      have e : h * (h * c₁ + h ^ 2 * (c₂ + b)) = (h * ∫ z, L φ z ∂μ + (h ^ 2 * c₁ + h ^ 3 * c₂)) -
          h * (∫ z, L φ z ∂μ - h ^ 2 * b) := by ring
      rw [e]
      refine (abs_sub _ _).trans ((add_le_add m1 ?_).trans (le_of_eq (by ring : A * h ^ 4 * B + h * (D * h ^ 3) = _)))
      rw [abs_mul, abs_of_pos h0]
      exact mul_le_mul_of_nonneg_left mμ h0.le
    rw [abs_mul, abs_of_pos h0] at m3
    exact le_of_mul_le_mul_left m3 h0
  have z1 : c₁ = 0 := by
    refine zero_of_small (K := |c₂ + b| + |A * B + D|) h00 fun h h0 h1 => ?_
    have h11 := h1.trans hh
    have a1 := key h h0 h1
    have a2 : |h * c₁| ≤ |h * c₁ + h ^ 2 * (c₂ + b)| + |h ^ 2 * (c₂ + b)| := by
      have := abs_sub (h * c₁ + h ^ 2 * (c₂ + b)) (h ^ 2 * (c₂ + b))
      rwa [add_sub_cancel_right] at this
    rw [abs_mul, abs_mul, abs_of_pos h0, abs_of_pos (pow_pos h0 2)] at a2
    have a3 : (A * B + D) * h ^ 3 ≤ |A * B + D| * h ^ 2 := by
      have : h ^ 3 ≤ h ^ 2 := pow_le_pow_of_le_one h0.le h11 (by norm_num)
      exact (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans (mul_le_mul_of_nonneg_left this (abs_nonneg _))
    refine le_of_mul_le_mul_left (a := h) ?_ h0
    nlinarith
  have z2 : c₂ + b = 0 := by
    refine zero_of_small (K := A * B + D) h00 fun h h0 h1 => ?_
    have a1 := key h h0 h1
    rw [z1, mul_zero, zero_add, abs_mul, abs_of_pos (pow_pos h0 2)] at a1
    refine le_of_mul_le_mul_left (a := h ^ 2) (a1.trans (le_of_eq (by ring))) (by positivity)
  refine ⟨w₁, w₂, t1, t2, main.congr fun h _ _ z => ?_⟩
  rw [z1, show c₂ = -b by linarith]; ring

omit [MeasurableSpace E] [BorelSpace E] in
theorem test_mul (V0 : ∀ z, 0 ≤ V z) {a b : E × E → ℝ} (ha : Test V Γ a) (hb : Test V Γ b) : Test V Γ fun z => a z * b z :=
  ⟨SC_mul V0 ha.1 hb.1, fun g hg z => by simp only [ha.2 g hg z, hb.2 g hg z]⟩

/-- **The conditional variance** of the corrected function after a step. -/
theorem vc_expand (X : Expands V Γ h₀ k L A₂ A₃) (hh : h₀ ≤ 1) (V0 : ∀ z, 0 ≤ V z) (mV : Measurable V) {φ w₁ w₂ : E × E → ℝ}
    (h1 : Test V Γ φ) (h2 : Test V Γ w₁) (h3 : Test V Γ w₂) :
    BO V h₀ 2 fun h z => vc (k h) (Phi φ w₁ w₂ h) z - h * (L (fun y => φ y ^ 2) z - 2 * φ z * L φ z) := by
  have q0 : Test V Γ fun z => φ z ^ 2 := by simpa only [sq] using test_mul V0 h1 h1
  have q1 := test_mul V0 h1 h2
  have q2 : Test V Γ fun z => w₁ z * w₁ z + 2 * (φ z * w₂ z) :=
    ⟨(test_mul V0 h2 h2).1.add ((test_mul V0 h1 h3).1.smul 2), fun g hg z => by
      simp only [h1.2 g hg z, h2.2 g hg z, h3.2 g hg z]⟩
  have q3 := test_mul V0 h2 h3
  have q4 := test_mul V0 h3 h3
  have q5 : ∀ h : ℝ, Test V Γ fun z => (w₁ z * w₁ z + 2 * (φ z * w₂ z)) + (2 * h) * (w₁ z * w₂ z) + h ^ 2 * (w₂ z * w₂ z) :=
    fun h => ⟨(q2.1.add (q3.1.smul (2 * h))).add (q4.1.smul (h ^ 2)), fun g hg z => by
      simp only [h1.2 g hg z, h2.2 g hg z, h3.2 g hg z]⟩
  -- the terms of second order
  have b0 := ex2 X hh q0
  have b1 : BO V h₀ (1 + 1) _ := ((ex1 X hh q1).pow 1).const_mul 2
  have b2 : BO V h₀ (2 + 0) _ := (ex0 X hh q2).pow 2
  have b3 : BO V h₀ (3 + 0) _ := ((ex0 X hh q3).pow 3).const_mul 2
  have b4 : BO V h₀ (4 + 0) _ := (ex0 X hh q4).pow 4
  -- the mean of the corrected function
  have r1 := ex2 X hh h1
  have r2 : BO V h₀ (1 + 1) _ := (ex1 X hh h2).pow 1
  have r3 : BO V h₀ (2 + 0) _ := (ex0 X hh h3).pow 2
  have r : BO V h₀ 2 _ := (r1.add r2).add r3
  have sF : Slow V fun z => L φ z + w₁ z := (X.test₁ φ h1).1.slow'.add h2.1.slow'
  have s1 : BO V h₀ (2 + 0) _ := (BO.slow (h₀ := h₀) (sF.mul sF)).pow 2
  have s2 : BO V h₀ (0 + 2) _ := ((BO.slow (h₀ := h₀) h1.1.slow').mul r).const_mul 2
  have s3 : BO V h₀ (1 + (0 + 2)) _ := (((BO.slow (h₀ := h₀) sF).mul r).pow 1).const_mul 2
  have s4 : BO V h₀ (2 + 2) _ := r.mul r
  refine (((b0.add b1).add ((b2.add (b3.le (by norm_num) hh)).add (b4.le (by norm_num) hh))).add
    (((s1.add s2).add ((s3.le (by norm_num) hh).add (s4.le (by norm_num) hh))).const_mul (-1))).congr fun h k0 k1 z => ?_
  have e1 : act (k h) (Phi φ w₁ w₂ h) z = act (k h) φ z + h * act (k h) w₁ z + h ^ 2 * act (k h) w₂ z :=
    act3 X mV h1 h2 h3 k0 k1 h (h ^ 2) z
  have e2 : act (k h) (fun y => Phi φ w₁ w₂ h y ^ 2) z = act (k h) (fun y => φ y ^ 2) z +
      (2 * h) * act (k h) (fun y => φ y * w₁ y) z + h ^ 2 * (act (k h) (fun y => w₁ y * w₁ y + 2 * (φ y * w₂ y)) z +
        (2 * h) * act (k h) (fun y => w₁ y * w₂ y) z + h ^ 2 * act (k h) (fun y => w₂ y * w₂ y) z) := by
    rw [← act3 X mV q2 q3 q4 k0 k1 (2 * h) (h ^ 2) z, ← act3 X mV q0 q1 (q5 h) k0 k1 (2 * h) (h ^ 2) z]
    congr 1
    funext y
    simp only [Phi]; ring
  have e3 : vc (k h) (Phi φ w₁ w₂ h) z = act (k h) (fun y => Phi φ w₁ w₂ h y ^ 2) z - act (k h) (Phi φ w₁ w₂ h) z ^ 2 := rfl
  rw [e3, e2, e1]
  ring

/-- **The expansion of the chain of the algorithm**, with the generator as the first coefficient. -/
theorem Pk_expands {β : Type*} [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] {n : β → E → E}
    {S : β → E → E →L[ℝ] E} {ν : Measure β} [IsProbabilityMeasure ν] {Kh : ℝ → β → E → E →L[ℝ] E} {s : E → E} {Cv R γ : ℝ}
    (Q : Quad V Cv) (g : 0 < γ) (hh : h₀ ≤ 1) (H : Noise V Γ s n S ν Kh h₀ R) :
    (∀ h, IsMarkovKernel (Pk s n ν Kh γ h)) ∧ ∃ A₂ A₃, Expands V Γ h₀ (Pk s n ν Kh γ) (gen s γ) A₂ A₃ := by
  have mV := Q.cont.measurable
  have i1 : ∀ h, IsMarkovKernel (drK E h) := fun h => rk_markov (drF_meas h)
  have i2 : ∀ h, IsMarkovKernel (kK s n ν Kh h) := fun h => rk_markov (kF_meas H h)
  have eO := refresh_expands Q g Γ (h₀ := h₀)
  have eA := dr_expands (Γ := Γ) Q hh
  have eK := kk_expands Q hh H
  refine ⟨fun h => Pk_markov H γ h, _, _, expands_congr (((eA.comp hh mV eK).comp hh mV eA).comp hh mV eO) fun φ hφ => ?_⟩
  rw [← (step_coeffs Q H ⟨φ, hφ⟩).1]
  funext z
  simp only [palF, trF, tO, gO, smul_eq_mul]
  ring

end kernels

end RTS.TavgExpand
