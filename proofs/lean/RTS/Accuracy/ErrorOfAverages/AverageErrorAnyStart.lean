import RTS.Accuracy.ErrorOfAverages.AverageSetting

/-!
# The error of an average for a stationary start and for every start (paper: `thm:averages`)

`Kit` collects what the proof uses about a family of kernels `k h`: an expansion with first coefficient `L`, solutions of
`L ψ = g - ∫ g ∂ρ`, stationary laws with a bounded exponential moment, and a drift of the exponential of the energy.
Let `L φ` have the stationary mean `h² b + O(h³)`, and let `L φ² - 2 φ L φ = 2 γ G`. With `T = n h`, the average of `L φ` over
`x_1, …, x_n` has an `L²` norm of at most

* `(2 γ ∫ G ∂ρ / T)^(1/2) + (2 / T) (∫ φ² ∂ρ)^(1/2) + h² |b| + C (h / √T + h / T + h³)` for a stationary start
  (`Kit.stationary`),
* `(2 γ ∫ G ∂ρ / T)^(1/2) + h² |b| + C B₀ (1 / T + h / √T + h³)` for a start with `∫ exp (θ V) ≤ B₀` (`Kit.anystart`).
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.TavgMain

open StepExpansion StepBias ChainDecay StationaryLaw TavgChain TavgExpand TavgCore TavgPack
open ReversibleChain (Chain)

universe w

section reals

theorem sqrt_shift {a c : ℝ} (a0 : 0 < a) (c0 : 0 ≤ c) : √(a + c) ≤ √a + c / (2 * √a) := by
  have s := sqrt_pos.mpr a0
  refine sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have : (√a + c / (2 * √a)) ^ 2 = √a ^ 2 + c + (c / (2 * √a)) ^ 2 := by field_simp; ring
  rw [this, sq_sqrt a0.le]
  linarith [sq_nonneg (c / (2 * √a))]

theorem sqrt_split {a c : ℝ} (a0 : 0 ≤ a) (c0 : 0 ≤ c) : √(a + c) ≤ √a + √c := by
  refine sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have : (√a + √c) ^ 2 = √a ^ 2 + √c ^ 2 + 2 * (√a * √c) := by ring
  rw [this, sq_sqrt a0, sq_sqrt c0]
  have : 0 ≤ √a * √c := by positivity
  linarith

/-- The martingale term with a small correction. -/
theorem sqrt_time {a c T : ℝ} (a0 : 0 < a) (c0 : 0 ≤ c) (T0 : 0 < T) : √((a + c) / T) ≤ √(a / T) + c / (2 * √a) / √T := by
  rw [sqrt_div' _ T0.le, sqrt_div' _ T0.le, ← add_div]
  exact div_le_div_of_nonneg_right (sqrt_shift a0 c0) (sqrt_nonneg T)

theorem three {a b c x y z : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (c0 : 0 ≤ c) (x0 : 0 ≤ x) (y0 : 0 ≤ y) (z0 : 0 ≤ z) :
    a * x + b * y + c * z ≤ (a + b + c) * (x + y + z) := by
  nlinarith [mul_nonneg a0 y0, mul_nonneg a0 z0, mul_nonneg b0 x0, mul_nonneg b0 z0, mul_nonneg c0 x0, mul_nonneg c0 y0]

end reals

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- What the proof uses about the family of kernels. -/
structure Kit (V : E × E → ℝ) (Γ : Set E) (ρ : Measure (E × E)) (k : ℝ → Kernel (E × E) (E × E))
    (L : (E × E → ℝ) → E × E → ℝ) (h₂ : ℝ) : Prop where
  h0 : 0 < h₂
  h1 : h₂ ≤ 1
  V0 : ∀ z, 0 ≤ V z
  cV : Continuous V
  pV : ChainDecay.Inv Γ V
  markov : ∀ h, IsMarkovKernel (k h)
  sym : ∀ h, ∀ f : E × E → ℝ≥0∞, Measurable f → InvE Γ f → InvE Γ fun z => ∫⁻ y, f y ∂k h z
  expands : ∃ A₂ A₃, Expands V Γ h₂ k L A₂ A₃
  solv : ∀ g, Test V Γ g → ∃ ψ, Test V Γ ψ ∧ ∀ z, L ψ z = g z - ∫ y, g y ∂ρ
  stat : ∃ θ B, 0 < θ ∧ 0 ≤ B ∧ ∀ h, 0 < h → h ≤ h₂ → (∃ μ : Measure (E × E), IsProbabilityMeasure μ ∧ Stat Γ (k h) μ) ∧
    ∀ μ : Measure (E × E), IsProbabilityMeasure μ → Stat Γ (k h) μ →
      ∫⁻ z, ENNReal.ofReal (exp (θ * V z)) ∂μ ≤ ENNReal.ofReal B
  drift : ∃ θ₀, 0 < θ₀ ∧ ∀ θ, 0 < θ → θ ≤ θ₀ → ∃ c D, 0 < c ∧ c < 1 ∧ 0 ≤ D ∧ ∀ h, 0 < h → h ≤ h₂ → ∀ z,
    ∫⁻ y, ENNReal.ofReal (exp (θ * V y)) ∂k h z ≤ ENNReal.ofReal ((1 - c * h) * exp (θ * V z) + D * h)

variable {V : E × E → ℝ} {Γ : Set E} {ρ : Measure (E × E)} {k : ℝ → Kernel (E × E) (E × E)}
  {L : (E × E → ℝ) → E × E → ℝ} {h₂ : ℝ}

/-- Stationary means differ from the means under `ρ` by `O(h)`. -/
theorem Kit.weak (K : Kit V Γ ρ k L h₂) {q : E × E → ℝ} (hq : Test V Γ q) : ∃ A, 0 ≤ A ∧ ∀ h, 0 < h → h ≤ h₂ →
    ∀ μ : Measure (E × E), IsProbabilityMeasure μ → Stat Γ (k h) μ →
      Integrable q μ ∧ |∫ z, q z ∂μ - ∫ z, q z ∂ρ| ≤ A * h := by
  have mk := K.markov
  have mV := K.cV.measurable
  obtain ⟨A₂, A₃, X⟩ := K.expands
  obtain ⟨θ, B, θ0, B0, H⟩ := K.stat
  obtain ⟨ψ, tψ, eψ⟩ := K.solv q hq
  obtain ⟨A, A0, hA⟩ := ex2 X K.h1 tψ θ θ0
  refine ⟨A * B, by positivity, fun h h0 h1 μ hμ sμ => ?_⟩
  have bμ := (H h h0 h1).2 μ hμ sμ
  obtain ⟨iW, lW⟩ := mean_bd (by fun_prop) (fun z => (exp_pos (θ * V z)).le) B0 bμ
  have iq : Integrable q μ := slow_int hq.1.1.continuous.measurable mV hq.1.slow' θ0 ENNReal.ofReal_ne_top bμ
  have iψ : Integrable ψ μ := slow_int tψ.1.1.continuous.measurable mV tψ.1.slow' θ0 ENNReal.ofReal_ne_top bμ
  obtain ⟨i1, i2⟩ := stat_integral sμ tψ.1.1.continuous.measurable tψ.2 iψ
  refine ⟨iq, ?_⟩
  have m1 := mean_le (f := fun z => act (k h) ψ z - ψ z - h * L ψ z) (by positivity : 0 ≤ A * h ^ 2) iW lW (hA h h0 h1)
  have j1 : Integrable (fun z => act (k h) ψ z - ψ z) μ := i1.sub iψ
  have j2 : Integrable (fun z => q z - ∫ y, q y ∂ρ) μ := iq.sub (integrable_const _)
  simp only [eψ] at m1
  rw [integral_sub j1 (j2.const_mul h), integral_sub i1 iψ, i2, sub_self, zero_sub, integral_const_mul,
    integral_sub iq (integrable_const _), integral_const, probReal_univ, one_smul, abs_neg, abs_mul, abs_of_pos h0] at m1
  refine le_of_mul_le_mul_left (a := h) (m1.trans (le_of_eq (by ring))) h0

/-- The bound of `TavgCore.core` for a solution `φ` whose image `L φ` has the stationary mean `h² b + O(h³)`. -/
theorem Kit.bound (K : Kit V Γ ρ k L h₂) {φ G : E × E → ℝ} {b γ D : ℝ} (γ0 : 0 ≤ γ) (hφ : Test V Γ φ) (tG : Test V Γ G)
    (eG : ∀ z, L (fun y => φ y ^ 2) z - 2 * φ z * L φ z = 2 * γ * G z)
    (hb : ∀ h, 0 < h → h ≤ h₂ → ∀ μ : Measure (E × E), IsProbabilityMeasure μ → Stat Γ (k h) μ →
      |∫ z, L φ z ∂μ - h ^ 2 * b| ≤ D * h ^ 3) :
    ∃ ψ, Test V Γ ψ ∧ ∀ θ, 0 < θ → ∃ A, 0 ≤ A ∧ ∀ h, 0 < h → h ≤ h₂ → ∀ {Ω : Type w} {m0 : MeasurableSpace Ω} (Q : Measure Ω)
      [IsProbabilityMeasure Q] (ℱ : Filtration ℕ m0) (x : ℕ → Ω → E × E) (p₀ : Measure (E × E)), Chain Q ℱ (k h) p₀ x →
      ∀ B : ℝ, 0 ≤ B → (∀ j, ∫⁻ o, ENNReal.ofReal (exp (θ * V (x j o))) ∂Q ≤ ENNReal.ofReal B) → ∀ n : ℕ, 0 < n →
      (∀ j, MemLp (fun o => φ (x j o)) 2 Q ∧ Integrable (fun o => ψ (x j o)) Q) ∧
      MemLp (fun o => (∑ i ∈ range n, L φ (x (i + 1) o)) / n) 2 Q ∧
      nm Q (fun o => (∑ i ∈ range n, L φ (x (i + 1) o)) / n) ≤ h ^ 2 * |b| + A * √B * h ^ 3 +
        (nm Q (fun o => φ (x (n + 1) o)) + nm Q (fun o => φ (x 1 o)) + A * √B * h) / (n * h) +
        √((2 * γ * ∫ z, G z ∂ρ + A * B * h) / (n * h) +
          2 * γ * (∫ o, ψ (x (n + 1) o) ∂Q - ∫ o, ψ (x 1 o) ∂Q) / (n * h) ^ 2) := by
  have mk := K.markov
  have mV := K.cV.measurable
  obtain ⟨A₂, A₃, X⟩ := K.expands
  obtain ⟨θs, Bs, θs0, Bs0, H⟩ := K.stat
  obtain ⟨w₁, w₂, t1, t2, c1⟩ := corrector (b := b) (D := D) X K.h1 K.h0 mV (fun g hg => by
    obtain ⟨ψ, tψ, eψ⟩ := K.solv g hg
    exact ⟨ψ, tψ, _, fun z => (eψ z).trans (sub_eq_add_neg _ _)⟩) hφ θs0 Bs0 fun h h0 h1 => by
      obtain ⟨⟨μ, hμ, sμ⟩, m⟩ := H h h0 h1
      exact ⟨μ, hμ, sμ, m μ hμ sμ, hb h h0 h1 μ hμ sμ⟩
  obtain ⟨ψ, tψ, eψ⟩ := K.solv G tG
  have c2 := (vc_expand X K.h1 K.V0 mV hφ t1 t2).congr (g := fun h z => vc (k h) (Phi φ w₁ w₂ h) z - h * (2 * γ * G z))
    fun h _ _ z => by rw [eG]
  have c3 := (ex2 X K.h1 tψ).congr (g := fun h z => act (k h) ψ z - ψ z - h * (G z - ∫ y, G y ∂ρ)) fun h _ _ z => by rw [eψ]
  have tL := X.test₁ φ hφ
  refine ⟨ψ, tψ, fun θ θ0 => ?_⟩
  exact core mV K.h1 γ0 hφ.1.1.continuous.measurable hφ.1.slow' t1.1.1.continuous.measurable t1.1.slow'
    t2.1.1.continuous.measurable t2.1.slow' tψ.1.1.continuous.measurable tψ.1.slow' tG.1.1.continuous.measurable tG.1.slow'
    tL.1.1.continuous.measurable c1 c2 c3 θ0

/-- An average of zeros. -/
theorem zero_case {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q] {F : E × E → ℝ} (h : ∀ z, F z = 0)
    (x : ℕ → Ω → E × E) (n : ℕ) : MemLp (fun o => (∑ i ∈ range n, F (x (i + 1) o)) / n) 2 Q ∧
      nm Q (fun o => (∑ i ∈ range n, F (x (i + 1) o)) / n) = 0 := by
  simp only [h, sum_const_zero, zero_div]
  exact ⟨memLp_const 0, by simp [nm]⟩

/-- **A stationary start.** -/
theorem Kit.stationary (K : Kit V Γ ρ k L h₂) {φ G : E × E → ℝ} {b γ D : ℝ} (γ0 : 0 < γ) (hφ : Test V Γ φ) (tG : Test V Γ G)
    (G0 : ∀ z, 0 ≤ G z) (eG : ∀ z, L (fun y => φ y ^ 2) z - 2 * φ z * L φ z = 2 * γ * G z)
    (hb : ∀ h, 0 < h → h ≤ h₂ → ∀ μ : Measure (E × E), IsProbabilityMeasure μ → Stat Γ (k h) μ →
      |∫ z, L φ z ∂μ - h ^ 2 * b| ≤ D * h ^ 3)
    (d1 : ∫ z, G z ∂ρ = 0 → ∀ z, L φ z = 0) (d2 : ∫ z, φ z ^ 2 ∂ρ = 0 → ∫ z, G z ∂ρ = 0) :
    ∃ C, 0 ≤ C ∧ ∀ h, 0 < h → h ≤ h₂ → ∀ {Ω : Type w} {m0 : MeasurableSpace Ω} (Q : Measure Ω)
      [IsProbabilityMeasure Q] (ℱ : Filtration ℕ m0) (x : ℕ → Ω → E × E) (μ : Measure (E × E)), IsProbabilityMeasure μ →
      Stat Γ (k h) μ → Chain Q ℱ (k h) μ x → ∀ n : ℕ, 0 < n →
      MemLp (fun o => (∑ i ∈ range n, L φ (x (i + 1) o)) / n) 2 Q ∧
      nm Q (fun o => (∑ i ∈ range n, L φ (x (i + 1) o)) / n) ≤ √(2 * γ * (∫ z, G z ∂ρ) / (n * h)) +
        2 / (n * h) * √(∫ z, φ z ^ 2 ∂ρ) + h ^ 2 * |b| + C * (h / √(n * h) + h / (n * h) + h ^ 3) := by
  have mk := K.markov
  have mV := K.cV.measurable
  have g0 : 0 ≤ ∫ z, G z ∂ρ := integral_nonneg G0
  have q0 : 0 ≤ ∫ z, φ z ^ 2 ∂ρ := integral_nonneg fun z => sq_nonneg _
  rcases g0.eq_or_lt with g0 | g1
  · refine ⟨0, le_rfl, fun h h0 h1 {Ω m0} Q _ ℱ x μ _ _ _ n hn => ?_⟩
    obtain ⟨z1, z2⟩ := zero_case (Q := Q) (d1 g0.symm) x n
    refine ⟨z1, z2.le.trans (by positivity)⟩
  have q1 : 0 < ∫ z, φ z ^ 2 ∂ρ := q0.lt_of_ne fun h => g1.ne' (d2 h.symm)
  obtain ⟨ψ, tψ, H⟩ := K.bound γ0.le hφ tG eG hb
  obtain ⟨θ, B, θ0, B0, S⟩ := K.stat
  obtain ⟨A, A0, hA⟩ := H θ θ0
  have tq : Test V Γ fun z => φ z ^ 2 := by simpa only [sq] using test_mul K.V0 hφ hφ
  obtain ⟨Aq, Aq0, hq⟩ := K.weak tq
  obtain ⟨c, hc⟩ : ∃ c, c = 2 * γ * ∫ z, G z ∂ρ := ⟨_, rfl⟩
  obtain ⟨q, hqq⟩ : ∃ q, q = ∫ z, φ z ^ 2 ∂ρ := ⟨_, rfl⟩
  rw [← hqq] at q1 hq ⊢
  have c0 : 0 < c := by rw [hc]; positivity
  refine ⟨A * B / (2 * √c) + (Aq / √q + A * √B) + A * √B, by positivity,
    fun h h0 h1 {Ω m0} Q _ ℱ x μ hμ sμ C n hn => ?_⟩
  have bμ := (S h h0 h1).2 μ hμ sμ
  have mom : ∀ j, ∫⁻ o, ENNReal.ofReal (exp (θ * V (x j o))) ∂Q ≤ ENNReal.ofReal B := fun j => by
    rw [stat_chain (K.sym h) sμ C j (f := fun z => ENNReal.ofReal (exp (θ * V z))) (by fun_prop) fun g hg z => by
      simp only [K.pV g hg z]]
    exact bμ
  obtain ⟨M0, M1, M2⟩ := hA h h0 h1 Q ℱ x μ C B B0 mom n hn
  refine ⟨M1, M2.trans ?_⟩
  -- the solution for the squared gradient does not contribute
  have iψ : Integrable ψ μ := slow_int tψ.1.1.continuous.measurable mV tψ.1.slow' θ0 ENNReal.ofReal_ne_top bμ
  have e1 : ∀ j, ∫ o, ψ (x j o) ∂Q = ∫ z, ψ z ∂μ := fun j =>
    stat_int_chain (K.sym h) sμ C j tψ.1.1.continuous.measurable tψ.2 iψ (M0 j).2
  -- the end terms
  obtain ⟨iq, lq⟩ := hq h h0 h1 μ hμ sμ
  have e2 : ∀ j, nm Q (fun o => φ (x j o)) ≤ √q + Aq * h / (2 * √q) := fun j => by
    rw [nm, stat_int_chain (K.sym h) sμ C j (tq.1.1.continuous.measurable) tq.2 iq (M0 j).1.integrable_sq]
    refine (sqrt_le_sqrt ?_).trans (sqrt_shift q1 (by positivity : 0 ≤ Aq * h))
    linarith [(abs_le.mp lq).2]
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = n * h := ⟨_, rfl⟩
  have T0 : 0 < T := by rw [hT]; positivity
  rw [e1, e1, sub_self, mul_zero, zero_div, add_zero, ← hT, ← hc]
  have r1 := sqrt_time c0 (by positivity : 0 ≤ A * B * h) T0
  have r2 := div_le_div_of_nonneg_right (add_le_add (add_le_add (e2 (n + 1)) (e2 1)) (le_refl (A * √B * h))) T0.le
  have r3 : (√q + Aq * h / (2 * √q) + (√q + Aq * h / (2 * √q)) + A * √B * h) / T =
      2 / T * √q + (Aq / √q + A * √B) * (h / T) := by
    have := sqrt_pos.mpr q1
    field_simp
    ring
  have r4 : A * B * h / (2 * √c) / √T = A * B / (2 * √c) * (h / √T) := by ring
  have r5 := three (a := A * B / (2 * √c)) (b := Aq / √q + A * √B) (c := A * √B) (x := h / √T) (y := h / T) (z := h ^ 3)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
  rw [r3] at r2
  rw [r4] at r1
  linarith

/-- **Every start.** `B₀` bounds the exponential moment of the energy at the start. -/
theorem Kit.anystart (K : Kit V Γ ρ k L h₂) {φ G : E × E → ℝ} {b γ D : ℝ} (γ0 : 0 < γ) (hφ : Test V Γ φ) (tG : Test V Γ G)
    (G0 : ∀ z, 0 ≤ G z) (eG : ∀ z, L (fun y => φ y ^ 2) z - 2 * φ z * L φ z = 2 * γ * G z)
    (hb : ∀ h, 0 < h → h ≤ h₂ → ∀ μ : Measure (E × E), IsProbabilityMeasure μ → Stat Γ (k h) μ →
      |∫ z, L φ z ∂μ - h ^ 2 * b| ≤ D * h ^ 3)
    (d1 : ∫ z, G z ∂ρ = 0 → ∀ z, L φ z = 0) {θ : ℝ} (θ0 : 0 < θ) :
    ∃ C, 0 ≤ C ∧ ∀ h, 0 < h → h ≤ h₂ → ∀ {Ω : Type w} {m0 : MeasurableSpace Ω} (Q : Measure Ω)
      [IsProbabilityMeasure Q] (ℱ : Filtration ℕ m0) (x : ℕ → Ω → E × E) (p₀ : Measure (E × E)), Chain Q ℱ (k h) p₀ x →
      ∀ B₀ : ℝ, 1 ≤ B₀ → ∫⁻ z, ENNReal.ofReal (exp (θ * V z)) ∂p₀ ≤ ENNReal.ofReal B₀ → ∀ n : ℕ, 0 < n →
      MemLp (fun o => (∑ i ∈ range n, L φ (x (i + 1) o)) / n) 2 Q ∧
      nm Q (fun o => (∑ i ∈ range n, L φ (x (i + 1) o)) / n) ≤ √(2 * γ * (∫ z, G z ∂ρ) / (n * h)) +
        h ^ 2 * |b| + C * B₀ * (1 / (n * h) + h / √(n * h) + h ^ 3) := by
  have mk := K.markov
  have mV := K.cV.measurable
  have g0 : 0 ≤ ∫ z, G z ∂ρ := integral_nonneg G0
  rcases g0.eq_or_lt with g0 | g1
  · refine ⟨0, le_rfl, fun h h0 h1 {Ω m0} Q _ ℱ x μ _ B₀ _ _ n hn => ?_⟩
    obtain ⟨z1, z2⟩ := zero_case (Q := Q) (d1 g0.symm) x n
    refine ⟨z1, z2.le.trans (by positivity)⟩
  obtain ⟨ψ, tψ, H⟩ := K.bound γ0.le hφ tG eG hb
  obtain ⟨θ₀, θ₀0, dr⟩ := K.drift
  obtain ⟨t, ht⟩ : ∃ t, t = min θ θ₀ := ⟨_, rfl⟩
  have t0 : 0 < t := by rw [ht]; positivity
  obtain ⟨c', D', c'0, c'1, D'0, hd⟩ := dr t t0 (by rw [ht]; exact min_le_right _ _)
  obtain ⟨A, A0, hA⟩ := H t t0
  obtain ⟨Aφ, Aφ0, hAφ⟩ := hφ.1.slow' (t / 2) (by positivity)
  obtain ⟨Aψ, Aψ0, hAψ⟩ := tψ.1.slow' t t0
  obtain ⟨c, hc⟩ : ∃ c, c = 2 * γ * ∫ z, G z ∂ρ := ⟨_, rfl⟩
  have c0 : 0 < c := by rw [hc]; positivity
  refine ⟨(1 + D' / c') * (2 * Aφ + A + √(4 * γ * Aψ) + A / (2 * √c) + A), by positivity,
    fun h h0 h1 {Ω m0} Q _ ℱ x p₀ C B₀ B₀1 hB₀ n hn => ?_⟩
  have h11 := h1.trans K.h1
  obtain ⟨B, hB⟩ : ∃ B, B = B₀ + D' / c' := ⟨_, rfl⟩
  have q0 : 0 ≤ D' / c' := by positivity
  have B1 : 1 ≤ B := by rw [hB]; linarith
  have B0 : 0 ≤ B := by linarith
  have BB : B ≤ (1 + D' / c') * B₀ := by
    rw [hB]; nlinarith
  have st : ∫⁻ z, ENNReal.ofReal (exp (t * V z)) ∂p₀ ≤ ENNReal.ofReal B₀ := by
    refine (lintegral_mono fun z => ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)).trans hB₀
    exact mul_le_mul_of_nonneg_right (by rw [ht]; exact min_le_left _ _) (K.V0 z)
  have mom : ∀ j, ∫⁻ o, ENNReal.ofReal (exp (t * V (x j o))) ∂Q ≤ ENNReal.ofReal B := fun j => by
    rw [hB]
    exact drift_chain (W := fun z => exp (t * V z)) (by fun_prop) (fun z => (exp_pos _).le) c'0 D'0 h0
      (by nlinarith) (hd h h0 h1) C (by linarith) st j
  obtain ⟨M0, M1, M2⟩ := hA h h0 h1 Q ℱ x p₀ C B B0 mom n hn
  refine ⟨M1, M2.trans ?_⟩
  have W : ∀ j, Integrable (fun o => exp (t * V (x j o))) Q ∧ ∫ o, exp (t * V (x j o)) ∂Q ≤ B := fun j =>
    mean_bd (((mV.comp (meas C j)).const_mul t).exp) (fun o => (exp_pos _).le) B0 (mom j)
  have e1 : ∀ j, |∫ o, ψ (x j o) ∂Q| ≤ Aψ * B := fun j =>
    mean_le (f := fun o => ψ (x j o)) Aψ0 (W j).1 (W j).2 fun o => hAψ _
  have e2 : ∀ j, nm Q (fun o => φ (x j o)) ≤ Aφ * √B := fun j =>
    (nm_bd (meas C j) hφ.1.1.continuous.measurable Aφ0 (W j).1 (W j).2 hAφ).2
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = n * h := ⟨_, rfl⟩
  have T0 : 0 < T := by rw [hT]; positivity
  rw [← hT, ← hc]
  have sB : √B ≤ B := sqrt_le_iff.mpr ⟨B0, by nlinarith⟩
  have s0 := sqrt_nonneg B
  -- the martingale
  have r1 : √((c + A * B * h) / T + 2 * γ * (∫ o, ψ (x (n + 1) o) ∂Q - ∫ o, ψ (x 1 o) ∂Q) / T ^ 2) ≤
      √(c / T) + A * B * h / (2 * √c) / √T + √(4 * γ * Aψ) * √B / T := by
    have u1 : 2 * γ * (∫ o, ψ (x (n + 1) o) ∂Q - ∫ o, ψ (x 1 o) ∂Q) ≤ 4 * γ * Aψ * B := by
      have a1 := (abs_le.mp (e1 (n + 1))).2
      have a2 := (abs_le.mp (e1 1)).1
      have := mul_le_mul_of_nonneg_left (by linarith : ∫ o, ψ (x (n + 1) o) ∂Q - ∫ o, ψ (x 1 o) ∂Q ≤ 2 * (Aψ * B))
        (by positivity : 0 ≤ 2 * γ)
      linarith
    refine (sqrt_le_sqrt (add_le_add le_rfl (div_le_div_of_nonneg_right u1 (sq_nonneg T)))).trans ?_
    refine (sqrt_split (by positivity) (by positivity)).trans (add_le_add (sqrt_time c0 (by positivity) T0) (le_of_eq ?_))
    rw [sqrt_div' _ (sq_nonneg T), sqrt_sq T0.le, sqrt_mul (by positivity)]
  have r2 := div_le_div_of_nonneg_right (add_le_add (add_le_add (e2 (n + 1)) (e2 1)) (le_refl (A * √B * h))) T0.le
  have r3 : (Aφ * √B + Aφ * √B + A * √B * h) / T ≤ (2 * Aφ + A) * B * (1 / T) := by
    rw [mul_one_div]
    refine div_le_div_of_nonneg_right ?_ T0.le
    have x1 : Aφ * √B ≤ Aφ * B := mul_le_mul_of_nonneg_left sB Aφ0
    have x2 : A * √B * h ≤ A * B := (mul_le_of_le_one_right (by positivity) h11).trans (mul_le_mul_of_nonneg_left sB A0)
    linarith
  have r4 : √(4 * γ * Aψ) * √B / T ≤ √(4 * γ * Aψ) * B * (1 / T) := by
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left sB (sqrt_nonneg _)) T0.le
  have r5 : A * B * h / (2 * √c) / √T = A / (2 * √c) * B * (h / √T) := by ring
  have r6 : A * √B * h ^ 3 ≤ A * B * h ^ 3 := by gcongr
  have r7 := three (a := 2 * Aφ + A + √(4 * γ * Aψ)) (b := A / (2 * √c)) (c := A) (x := 1 / T) (y := h / √T) (z := h ^ 3)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
  have r8 := mul_le_mul_of_nonneg_left r7 B0
  have P0 : 0 ≤ (2 * Aφ + A + √(4 * γ * Aψ) + A / (2 * √c) + A) * (1 / T + h / √T + h ^ 3) := by positivity
  have r9 := mul_le_mul_of_nonneg_right BB P0
  rw [r5] at r1
  have r10 : (1 + D' / c') * (2 * Aφ + A + √(4 * γ * Aψ) + A / (2 * √c) + A) * B₀ * (1 / T + h / √T + h ^ 3) =
      (1 + D' / c') * B₀ * ((2 * Aφ + A + √(4 * γ * Aψ) + A / (2 * √c) + A) * (1 / T + h / √T + h ^ 3)) := by ring
  rw [r10]
  linarith

end RTS.TavgMain
