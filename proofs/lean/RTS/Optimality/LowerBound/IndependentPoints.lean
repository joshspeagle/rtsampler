import RTS.Optimality.LowerBound.BoundEveryTarget
import RTS.Bias.ReferenceSamplers.HmcResonance
import RTS.HighDim.ExactGradients.UnadjustedHmc

/-!
# Methods with independent points (paper: `thm:info`, the text after it)

`design ν F m₀ N` draws `N` independent points `x_k` from a law `ν`, asks for the score `y_k` of one datum at each point, and returns
`m₀ - (1 / N) ∑ ⟨F(x_k), y_k - s(x_k)⟩`. `design_mse` is its exact mean squared error, and `design_spent` its cost. The module `InfoSharp` uses
these methods to show that the hypotheses of the information bound can hold, that the bound is attained, and that other points can give a
smaller error.
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology Finset
open scoped RealInnerProductSpace ENNReal NNReal

namespace RTS.InfoDesign

open CostSequential InfoOracle

section sums
variable {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} [IsProbabilityMeasure ν]

/-- One step of the second moment of a sum. -/
theorem step_sq {h : Z → ℝ} (h2 : MemLp h 2 ν) (h0 : ∫ z, h z ∂ν = 0) (a : ℝ) :
    ∫⁻ z, ENNReal.ofReal ((a + h z) ^ 2) ∂ν = ENNReal.ofReal (a ^ 2 + ∫ z, h z ^ 2 ∂ν) := by
  have i1 := h2.integrable one_le_two
  have i2 := h2.integrable_sq
  have m : MemLp (fun z => a + h z) 2 ν := (memLp_const a).add h2
  rw [← ofReal_integral_eq_lintegral_ofReal m.integrable_sq (.of_forall fun z => sq_nonneg _)]
  congr 1
  have e : ∀ z, (a + h z) ^ 2 = (a ^ 2 + 2 * a * h z) + h z ^ 2 := fun z => by ring
  have i3 : Integrable (fun z => a ^ 2 + 2 * a * h z) ν := (integrable_const _).add (i1.const_mul _)
  simp only [e]
  rw [integral_add i3 i2, integral_add (integrable_const _) (i1.const_mul _), integral_const_mul, h0]
  simp

/-- **The second moment of a sum of independent centered terms.** -/
theorem sum_sq {h : ℕ → Z → ℝ} (mh : ∀ k, Measurable (h k)) (h2 : ∀ k, MemLp (h k) 2 ν) (h0 : ∀ k, ∫ z, h k z ∂ν = 0) (c : ℝ) (n : ℕ) :
    ∫⁻ ζ, ENNReal.ofReal ((c + ∑ k ∈ range n, h k (ζ k)) ^ 2) ∂draws ν = ENNReal.ofReal (c ^ 2 + ∑ k ∈ range n, ∫ z, h k z ^ 2 ∂ν) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have mX : Measurable[past Z n] fun ζ : ℕ → Z => ∑ k ∈ range n, h k (ζ k) :=
      Finset.measurable_fun_sum _ fun k hk => (mh k).comp (measurable_draw (mem_range.mp hk))
    have k := next (ν := ν) mX (f := fun p : ℝ × Z => ENNReal.ofReal (((c + p.1) + h n p.2) ^ 2)) (by have := mh n; fun_prop)
    have mY : Measurable fun ζ : ℕ → Z => ∑ k ∈ range n, h k (ζ k) := mX.mono (past_le n) le_rfl
    calc _ = ∫⁻ ζ, ENNReal.ofReal (((c + ∑ k ∈ range n, h k (ζ k)) + h n (ζ n)) ^ 2) ∂draws ν :=
          lintegral_congr fun ζ => by rw [sum_range_succ, add_assoc]
      _ = ∫⁻ ζ, (ENNReal.ofReal ((c + ∑ k ∈ range n, h k (ζ k)) ^ 2) + ENNReal.ofReal (∫ z, h n z ^ 2 ∂ν)) ∂draws ν := by
          refine k.trans (lintegral_congr fun ζ => ?_)
          change ∫⁻ z, ENNReal.ofReal (((c + ∑ k ∈ range n, h k (ζ k)) + h n z) ^ 2) ∂ν = _
          rw [step_sq (h2 n) (h0 n), ENNReal.ofReal_add (sq_nonneg _) (integral_nonneg fun z => sq_nonneg _)]
      _ = _ := by
          rw [lintegral_add_right _ measurable_const, ih, lintegral_const, measure_univ, mul_one, sum_range_succ, ← add_assoc,
            ENNReal.ofReal_add (add_nonneg (sq_nonneg _) (sum_nonneg fun k _ => integral_nonneg fun z => sq_nonneg _))
              (integral_nonneg fun z => sq_nonneg _)]

/-- The law of one draw. -/
theorem one_draw {f : Z → ℝ≥0∞} (hf : Measurable f) (k : ℕ) : ∫⁻ ζ, f (ζ k) ∂draws ν = ∫⁻ z, f z ∂ν := by
  have h := next (ν := ν) (n := k) (X := fun _ => ()) measurable_const (f := fun p : Unit × Z => f p.2) (by fun_prop)
  simpa using h

end sums

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **A method with independent points.** It draws `N` points from `ν`, sees one score `y_k` at each point `x_k`, and returns
`m₀ - (1 / N) ∑ ⟨F(x_k), y_k - s(x_k)⟩`. -/
noncomputable def design (ν : Measure E) [IsProbabilityMeasure ν] (O : Family E) {F : E → E} (mF : Measurable F) (m₀ : ℝ) (N : ℕ) :
    Method E where
  W := ℕ → E
  start := draws ν
  rule k x := (x.1 k, if k < N then 1 else 0)
  mr k := by fun_prop
  est x := m₀ - (∑ k ∈ range N, ⟪F (x.1 k), x.2 k - O.s (x.1 k)⟫) / N
  me := by
    have := O.ms
    have h : Measurable fun x : (ℕ → E) × (ℕ → E) => ∑ k ∈ range N, ⟪F (x.1 k), x.2 k - O.s (x.1 k)⟫ :=
      Finset.measurable_fun_sum _ fun k _ => by fun_prop
    exact measurable_const.sub (h.div_const _)

variable {ν : Measure E} [IsProbabilityMeasure ν] {O : Family E} {F : E → E} {σ₁ : ℝ}

theorem design_answer (hA : ∀ x z, O.A x z = σ₁ • z) (mF : Measurable F) (m₀ : ℝ) (N : ℕ) (ε : ℝ) (ω : (ℕ → E) × (ℕ → E)) {k : ℕ}
    (hk : k < N) : (design ν O mF m₀ N).answers O ε ω k = O.s (ω.1 k) - ε • O.v (ω.1 k) + σ₁ • ω.2 k := by
  have e : (design ν O mF m₀ N).answers O ε ω k = O.ans ε (ω.1 k, if k < N then 1 else 0) (ω.2 k) := rfl
  rw [e, if_pos hk, Family.ans, if_neg one_ne_zero, hA]
  simp

/-- **The mean squared error of a method with independent points.** With `d = E_ν ⟨F, v⟩` it is
`(m₀ + ε d - y)² + (ε² Var_ν ⟨F, v⟩ + σ₁² E_ν |F|²) / N` as an estimate of the number `y`. -/
theorem design_mse (hA : ∀ x z, O.A x z = σ₁ • z) (mF : Measurable F) (F2 : MemLp F 2 ν) (h2 : MemLp (fun x => ⟪F x, O.v x⟫) 2 ν)
    (m₀ : ℝ) {N : ℕ} (hN : 0 < N) (ε y : ℝ) : (design ν O mF m₀ N).mse O ε y =
      ENNReal.ofReal ((m₀ + ε * ∫ x, ⟪F x, O.v x⟫ ∂ν - y) ^ 2 +
        (ε ^ 2 * ∫ x, (⟪F x, O.v x⟫ - ∫ x, ⟪F x, O.v x⟫ ∂ν) ^ 2 ∂ν + σ₁ ^ 2 * ∫ x, ‖F x‖ ^ 2 ∂ν) / N) := by
  have ms := O.ms
  have mv := O.mv
  have N0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  obtain ⟨d, hd⟩ : ∃ d, d = ∫ x, ⟪F x, O.v x⟫ ∂ν := ⟨_, rfl⟩
  rw [← hd]
  have i1 := h2.integrable one_le_two
  have iF : Integrable (fun x => ‖F x‖ ^ 2) ν := (memLp_two_iff_integrable_sq_norm mF.aestronglyMeasurable).mp F2
  -- the error for a fixed start
  have err : ∀ ω : (ℕ → E) × (ℕ → E), (design ν O mF m₀ N).est ((design ν O mF m₀ N).record O ε ω) - y =
      (m₀ + ε * d - y + ∑ k ∈ range N, ε / N * (⟪F (ω.1 k), O.v (ω.1 k)⟫ - d)) + ∑ k ∈ range N, ⟪-(σ₁ / N) • F (ω.1 k), ω.2 k⟫ := fun ω => by
    have e1 : (design ν O mF m₀ N).est ((design ν O mF m₀ N).record O ε ω) =
        m₀ - (∑ k ∈ range N, ⟪F (ω.1 k), (design ν O mF m₀ N).answers O ε ω k - O.s (ω.1 k)⟫) / N := rfl
    have e2 : ∑ k ∈ range N, ⟪F (ω.1 k), (design ν O mF m₀ N).answers O ε ω k - O.s (ω.1 k)⟫ =
        ∑ k ∈ range N, (-ε * ⟪F (ω.1 k), O.v (ω.1 k)⟫ + σ₁ * ⟪F (ω.1 k), ω.2 k⟫) := sum_congr rfl fun k hk => by
      rw [design_answer hA mF m₀ N ε ω (mem_range.mp hk),
        show O.s (ω.1 k) - ε • O.v (ω.1 k) + σ₁ • ω.2 k - O.s (ω.1 k) = (-ε) • O.v (ω.1 k) + σ₁ • ω.2 k by module, inner_add_right,
        real_inner_smul_right, real_inner_smul_right]
    rw [e1, e2, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, sum_sub_distrib]
    simp only [real_inner_smul_left, sum_const, card_range, nsmul_eq_mul]
    rw [← mul_sum]
    field_simp; ring
  have gz : ∀ g : E, MemLp (fun z : E => ⟪g, z⟫) 2 (stdGaussian E) ∧ ∫ z, ⟪g, z⟫ ∂stdGaussian E = 0 ∧
      ∫ z, ⟪g, z⟫ ^ 2 ∂stdGaussian E = ‖g‖ ^ 2 := fun g =>
    ⟨Resonance.memLp_std g, (RadiusHmc.inner_moments g).1, (RadiusHmc.inner_moments g).2.1⟩
  have mest : Measurable fun ω : (ℕ → E) × (ℕ → E) =>
      (m₀ + ε * d - y + ∑ k ∈ range N, ε / N * (⟪F (ω.1 k), O.v (ω.1 k)⟫ - d)) + ∑ k ∈ range N, ⟪-(σ₁ / N) • F (ω.1 k), ω.2 k⟫ := by
    have a : Measurable fun ω : (ℕ → E) × (ℕ → E) => ∑ k ∈ range N, ε / N * (⟪F (ω.1 k), O.v (ω.1 k)⟫ - d) :=
      Finset.measurable_fun_sum _ fun k _ => by fun_prop
    have b : Measurable fun ω : (ℕ → E) × (ℕ → E) => ∑ k ∈ range N, ⟪-(σ₁ / N) • F (ω.1 k), ω.2 k⟫ :=
      Finset.measurable_fun_sum _ fun k _ => by fun_prop
    exact (a.const_add _).add b
  have hh : MemLp (fun x => ε / N * (⟪F x, O.v x⟫ - d)) 2 ν := (h2.sub (memLp_const d)).const_mul _
  have h0 : ∫ x, ε / N * (⟪F x, O.v x⟫ - d) ∂ν = 0 := by
    rw [integral_const_mul, integral_sub i1 (integrable_const _), ← hd]; simp
  have start : (design ν O mF m₀ N).mse O ε y = ∫⁻ ω : (ℕ → E) × (ℕ → E), ENNReal.ofReal
      (((m₀ + ε * d - y + ∑ k ∈ range N, ε / N * (⟪F (ω.1 k), O.v (ω.1 k)⟫ - d)) + ∑ k ∈ range N, ⟪-(σ₁ / N) • F (ω.1 k), ω.2 k⟫) ^ 2)
      ∂(draws ν).prod (draws (stdGaussian E)) := lintegral_congr fun ω => by rw [err ω]
  rw [start]
  rw [lintegral_prod _ (mest.pow_const 2).ennreal_ofReal.aemeasurable]
  have inner : ∀ w : ℕ → E, ∫⁻ ζ, ENNReal.ofReal (((m₀ + ε * d - y + ∑ k ∈ range N, ε / N * (⟪F (w k), O.v (w k)⟫ - d)) +
      ∑ k ∈ range N, ⟪-(σ₁ / N) • F (w k), ζ k⟫) ^ 2) ∂draws (stdGaussian E) =
      ENNReal.ofReal ((m₀ + ε * d - y + ∑ k ∈ range N, ε / N * (⟪F (w k), O.v (w k)⟫ - d)) ^ 2) +
        ∑ k ∈ range N, ENNReal.ofReal ((σ₁ / N) ^ 2 * ‖F (w k)‖ ^ 2) := fun w => by
    rw [sum_sq (h := fun k z => ⟪-(σ₁ / N) • F (w k), z⟫) (fun k => by fun_prop) (fun k => (gz _).1) (fun k => (gz _).2.1)]
    simp only [(gz _).2.2]
    rw [ENNReal.ofReal_add (sq_nonneg _) (sum_nonneg fun k _ => sq_nonneg _), ENNReal.ofReal_sum_of_nonneg fun k _ => sq_nonneg _]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [norm_smul, mul_pow, norm_neg, norm_eq_abs, sq_abs]
  simp only [inner]
  have m3 : ∀ k ∈ range N, Measurable fun w : ℕ → E => ENNReal.ofReal ((σ₁ / N) ^ 2 * ‖F (w k)‖ ^ 2) := fun k _ => by fun_prop
  rw [lintegral_add_right _ (Finset.measurable_fun_sum _ m3), lintegral_finsetSum _ m3,
    sum_sq (h := fun _ x => ε / N * (⟪F x, O.v x⟫ - d)) (fun k => by fun_prop) (fun _ => hh) fun _ => h0]
  have one : ∀ k, ∫⁻ w, ENNReal.ofReal ((σ₁ / N) ^ 2 * ‖F (w k)‖ ^ 2) ∂draws ν = ENNReal.ofReal ((σ₁ / N) ^ 2 * ∫ x, ‖F x‖ ^ 2 ∂ν) := fun k => by
    rw [one_draw (f := fun x => ENNReal.ofReal ((σ₁ / N) ^ 2 * ‖F x‖ ^ 2)) (by fun_prop) k,
      ← ofReal_integral_eq_lintegral_ofReal (iF.const_mul _) (.of_forall fun x => by positivity), integral_const_mul]
  simp only [one, sum_const, card_range, nsmul_eq_mul, mul_pow, integral_const_mul]
  have p1 : 0 ≤ ∫ x, (⟪F x, O.v x⟫ - d) ^ 2 ∂ν := integral_nonneg fun x => sq_nonneg _
  have p2 : 0 ≤ ∫ x, ‖F x‖ ^ 2 ∂ν := integral_nonneg fun x => sq_nonneg _
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  field_simp; ring

/-- The method spends one datum-gradient at each of its `N` points. -/
theorem design_spent (mF : Measurable F) (m₀ : ℝ) (N : ℕ) {g : E → ℝ} (mg : Measurable g) (g0 : ∀ x, 0 ≤ g x) (ig : Integrable g ν) (ε : ℝ) :
    (design ν O mF m₀ N).spent O g ε = ENNReal.ofReal (N * ∫ x, g x ∂ν) := by
  have a : ∀ k (ω : (ℕ → E) × (ℕ → E)), (design ν O mF m₀ N).ask O ε k ω = (ω.1 k, if k < N then 1 else 0) := fun _ _ => rfl
  have t : ∀ ω : (ℕ → E) × (ℕ → E), ∑' k, (((design ν O mF m₀ N).ask O ε k ω).2 : ℝ≥0∞) *
      ENNReal.ofReal (g ((design ν O mF m₀ N).ask O ε k ω).1) = ∑ k ∈ range N, ENNReal.ofReal (g (ω.1 k)) := fun ω => by
    rw [tsum_eq_sum (s := range N) fun k hk => by rw [a, if_neg (by simpa using hk)]; simp]
    refine sum_congr rfl fun k hk => ?_
    rw [a, if_pos (mem_range.mp hk)]; simp
  have start : (design ν O mF m₀ N).spent O g ε = ∫⁻ ω : (ℕ → E) × (ℕ → E),
      ∑ k ∈ range N, ENNReal.ofReal (g (ω.1 k)) ∂(draws ν).prod (draws (stdGaussian E)) := lintegral_congr fun ω => t ω
  rw [start]
  have m : ∀ k ∈ range N, Measurable fun ω : (ℕ → E) × (ℕ → E) => ENNReal.ofReal (g (ω.1 k)) := fun k _ => by fun_prop
  rw [lintegral_finsetSum _ m]
  have one : ∀ k, ∫⁻ ω : (ℕ → E) × (ℕ → E), ENNReal.ofReal (g (ω.1 k)) ∂(draws ν).prod (draws (stdGaussian E)) =
      ENNReal.ofReal (∫ x, g x ∂ν) := fun k => by
    rw [lintegral_prod _ (by fun_prop)]
    simp only [lintegral_const, measure_univ, mul_one]
    rw [one_draw (f := fun x => ENNReal.ofReal (g x)) (by fun_prop) k, ← ofReal_integral_eq_lintegral_ofReal ig (.of_forall g0)]
  simp only [one, sum_const, card_range, nsmul_eq_mul]
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast]

end RTS.InfoDesign
