import RTS.Optimality.BoundAttained.AlgorithmAsMethod
import RTS.Optimality.LowerBound.BoundSmallestNoise

/-!
# The questions of the algorithm follow the target (paper: `thm:optimal`)

The information bound concerns the methods whose sum `∑ b_k J(x_k)` is with high probability not much larger than the value `(∑ b_k) E_π J` that belongs to
questions distributed as the target `π`. Here `J = ∇ψ · Σ⁻¹ ∇ψ` for a smooth function `ψ` with compact support.
* `Follows`: this condition for a method.
* `pos_next`: with `γr = 0` the new position is the midpoint of the step plus `h / 2` times the new velocity.
* `follow`: Chebyshev's inequality for a chain whose averages of `J` have a small mean squared error and whose velocities have a bounded mean.
* `follows_alg`: Algorithm 2 as a method satisfies the condition, if its run has these two properties.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff ENNReal NNReal

namespace RTS.LamMainUsed

open LamDefs LamMeth InfoOracle InfoValue OptField AlgoTwo
open CutSharp (BD)
open ChainStep (mid)

universe u v w

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The questions of a method follow the target**: in the run at the target itself the sum `∑ b_k g(x_k)` exceeds `a` with probability at most `p`. -/
def Follows [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (M : Method.{u, w} E) (O : Family E) (g : E → ℝ) (a p : ℝ) : Prop :=
  M.P {o | ENNReal.ofReal a < M.used O g 0 o} ≤ ENNReal.ofReal p

section step
variable [FiniteDimensional ℝ E] {J : Type v} [Fintype J] {s p : E → E} {A : E → E →L[ℝ] E}

/-- Without friction from outside, the new position is the midpoint plus `h / 2` times the new velocity. -/
theorem pos_next (h κ σ t : ℝ) (z : E × E) (w : ((J → E) × (J → E)) × E) :
    (gmove h 0 κ σ s p A t z w).1 = mid h z + (h / 2) • (gmove h 0 κ σ s p A t z w).2 := by
  simp [gmove, CutSharp.algo2, mid]

end step

variable [MeasurableSpace E]

/-- **Chebyshev's inequality for the sum over the midpoints.** Let the averages `a` of `g` over the positions `x_1, …, x_n` have the mean squared error
`D / m` around `F`, let the mean of `|v_i|` be at most `C₁`, and let `g` have the Lipschitz constant `L`. Then the sum of `g` over the midpoints exceeds
`(1 + η) n F` with probability at most `4 D / (m (η F)²) + L h C₁ / (η F)`. -/
theorem follow {Ω : Type*} {m0 : MeasurableSpace Ω} {Q : Measure Ω} [IsProbabilityMeasure Q] {z : ℕ → Ω → E × E} {g : E → ℝ}
    {L F D C₁ m η h : ℝ} {n : ℕ} (n0 : 0 < n) (L0 : 0 ≤ L) (hL : ∀ x y, |g x - g y| ≤ L * ‖x - y‖) (h0 : 0 ≤ h) (F0 : 0 < F) (η0 : 0 < η) (m1 : 0 < m)
    (hz : ∀ i o, (z (i + 1) o).1 = mid h (z i o) + (h / 2) • (z (i + 1) o).2)
    (a2 : MemLp (fun o => (∑ i ∈ range n, g (z (i + 1) o).1) / n) 2 Q)
    (hD : m * ∫ o, ((∑ i ∈ range n, g (z (i + 1) o).1) / n - F) ^ 2 ∂Q ≤ D)
    (hv : ∀ i, Integrable (fun o => ‖(z i o).2‖) Q ∧ ∫ o, ‖(z i o).2‖ ∂Q ≤ C₁) :
    Q {o | (1 + η) * (n * F) < ∑ i ∈ range n, g (mid h (z i o))} ≤ ENNReal.ofReal (4 * D / (m * (η * F) ^ 2) + L * h * C₁ / (η * F)) := by
  have n1 : (0 : ℝ) < n := by exact_mod_cast n0
  have e0 : 0 < η * F := by positivity
  obtain ⟨a, ha⟩ : ∃ a : Ω → ℝ, a = fun o => (∑ i ∈ range n, g (z (i + 1) o).1) / n := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Ω → ℝ, b = fun o => (∑ i ∈ range n, ‖(z (i + 1) o).2‖) / n := ⟨_, rfl⟩
  have a2' : MemLp a 2 Q := by rw [ha]; exact a2
  have hD' : m * ∫ o, (a o - F) ^ 2 ∂Q ≤ D := by rw [ha]; exact hD
  have ib : Integrable b Q := by rw [hb]; exact (integrable_finsetSum _ fun i _ => (hv (i + 1)).1).div_const _
  have eb : ∫ o, b o ∂Q ≤ C₁ := by
    rw [hb]
    simp only
    rw [integral_div, integral_finsetSum _ fun i _ => (hv (i + 1)).1, div_le_iff₀ n1]
    calc ∑ i ∈ range n, ∫ o, ‖(z (i + 1) o).2‖ ∂Q ≤ ∑ _i ∈ range n, C₁ := sum_le_sum fun i _ => (hv (i + 1)).2
      _ = C₁ * n := by rw [sum_const, card_range, nsmul_eq_mul, mul_comm]
  have ia : Integrable (fun o => (a o - F) ^ 2) Q := (a2'.sub (memLp_const F)).integrable_sq
  obtain ⟨X, hX⟩ : ∃ X : Ω → ℝ, X = fun o => 4 / (η * F) ^ 2 * (a o - F) ^ 2 + L * h / (η * F) * b o := ⟨_, rfl⟩
  have b0 : ∀ o, 0 ≤ b o := fun o => by rw [hb]; positivity
  have X0 : ∀ o, 0 ≤ X o := fun o => by have := b0 o; rw [hX]; positivity
  have iX : Integrable X Q := by rw [hX]; exact (ia.const_mul _).add (ib.const_mul _)
  have sub : {o | (1 + η) * (n * F) < ∑ i ∈ range n, g (mid h (z i o))} ⊆ {o | 1 ≤ X o} := fun o ho => by
    have ho : (1 + η) * (n * F) < ∑ i ∈ range n, g (mid h (z i o)) := ho
    have k : ∑ i ∈ range n, g (mid h (z i o)) ≤ n * a o + L * (h / 2) * (n * b o) := by
      have e1 : (n : ℝ) * a o = ∑ i ∈ range n, g (z (i + 1) o).1 := by rw [ha]; field_simp
      have e2 : (n : ℝ) * b o = ∑ i ∈ range n, ‖(z (i + 1) o).2‖ := by rw [hb]; field_simp
      rw [e1, e2, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      have l := (abs_le.mp (hL (z (i + 1) o).1 (mid h (z i o)))).1
      rw [hz i o, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by linarith), ← hz i o] at l
      linarith
    have q : η * F < (a o - F) + L * (h / 2) * b o := by
      have : (n : ℝ) * (η * F) < n * ((a o - F) + L * (h / 2) * b o) := by nlinarith
      exact lt_of_mul_lt_mul_left this n1.le
    have w0 : 0 ≤ L * (h / 2) * b o := by have := b0 o; positivity
    change 1 ≤ X o
    have eX : X o = (4 * (a o - F) ^ 2 + 2 * (η * F) * (L * (h / 2) * b o)) / (η * F) ^ 2 := by rw [hX]; field_simp
    rw [eX, le_div_iff₀ (by positivity), one_mul]
    rcases le_or_gt (η * F / 2) (L * (h / 2) * b o) with c | c
    · nlinarith [sq_nonneg (a o - F)]
    · nlinarith
  have mk := mul_meas_ge_le_integral_of_nonneg (μ := Q) (ae_of_all _ X0) iX 1
  rw [one_mul] at mk
  refine (measure_mono sub).trans ?_
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal (mk.trans ?_)
  have eI : ∫ o, X o ∂Q = 4 / (η * F) ^ 2 * ∫ o, (a o - F) ^ 2 ∂Q + L * h / (η * F) * ∫ o, b o ∂Q := by
    rw [hX, integral_add (ia.const_mul _) (ib.const_mul _), integral_const_mul, integral_const_mul]
  rw [eI]
  refine add_le_add ?_ ?_
  · have : ∫ o, (a o - F) ^ 2 ∂Q ≤ D / m := by rw [le_div_iff₀ m1, mul_comm]; exact hD'
    calc 4 / (η * F) ^ 2 * ∫ o, (a o - F) ^ 2 ∂Q ≤ 4 / (η * F) ^ 2 * (D / m) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by field_simp
  · calc L * h / (η * F) * ∫ o, b o ∂Q ≤ L * h / (η * F) * C₁ := mul_le_mul_of_nonneg_left eb (by positivity)
      _ = _ := by ring

variable [FiniteDimensional ℝ E] [BorelSpace E] {J : Type v} [Fintype J] {s p : E → E} {A : E → E →L[ℝ] E}

/-- **Algorithm 2 follows the target.** The sum of `g ≥ 0` over the questions is `B` times its sum over the midpoints, and `B` is twice the size of a half. -/
theorem follows_alg {h κ σ : ℝ} {n : ℕ} {p₀ : Measure (E × E)} [IsProbabilityMeasure p₀] {f : E → ℝ} {mf : Measurable f} {O : Family E}
    (es : O.s = s) (ep : O.v = p) (eA : ∀ x, O.A x = σ • A x) {g : E → ℝ} (g0 : ∀ x, 0 ≤ g x)
    {L F D C₁ m η q : ℝ} (n0 : 0 < n) (L0 : 0 ≤ L) (hL : ∀ x y, |g x - g y| ≤ L * ‖x - y‖) (h0 : 0 ≤ h) (F0 : 0 < F) (η0 : 0 < η) (m1 : 0 < m)
    (hN : 0 < Fintype.card J) (hσ : m * σ ^ 2 = n * (2 * Fintype.card J))
    (a2 : MemLp (fun o => (∑ i ∈ range n, g (states J h 0 κ σ s p A 0 (i + 1) o).1) / n) 2 (alg J h 0 κ n p₀ mf).P)
    (hD : m * ∫ o, ((∑ i ∈ range n, g (states J h 0 κ σ s p A 0 (i + 1) o).1) / n - F) ^ 2 ∂(alg J h 0 κ n p₀ mf).P ≤ D)
    (hv : ∀ i, Integrable (fun o => ‖(states J h 0 κ σ s p A 0 i o).2‖) (alg J h 0 κ n p₀ mf).P ∧
      ∫ o, ‖(states J h 0 κ σ s p A 0 i o).2‖ ∂(alg J h 0 κ n p₀ mf).P ≤ C₁)
    (hq : 4 * D / (m * (η * F) ^ 2) + L * h * C₁ / (η * F) ≤ q) :
    Follows (alg J h 0 κ n p₀ mf) O g ((1 + η) * (m * σ ^ 2 * F)) q := by
  have N1 : (0 : ℝ) < Fintype.card J := by exact_mod_cast hN
  refine (measure_mono fun o ho => ?_).trans ((follow (Ω := (alg J h 0 κ n p₀ mf).W × (ℕ → E)) n0 L0 hL h0 F0 η0 m1
    (fun i o => pos_next h κ σ 0 _ _) a2 hD hv).trans (ENNReal.ofReal_le_ofReal hq))
  have ho : ENNReal.ofReal ((1 + η) * (m * σ ^ 2 * F)) < (alg J h 0 κ n p₀ mf).used O g 0 o := ho
  have u := used_eq (J := J) (h := h) (γ := 0) (κ := κ) (n := n) (p₀ := p₀) (mf := mf) (t := 0) (o := o) es ep eA g
  rw [u, ← ENNReal.ofReal_sum_of_nonneg fun i _ => g0 _, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), hσ] at ho
  have k := (ENNReal.ofReal_lt_ofReal_iff'.mp ho).1
  have c : ((Fintype.card (J ⊕ J) : ℕ) : ℝ) = 2 * Fintype.card J := by rw [Fintype.card_sum]; push_cast; ring
  rw [c] at k
  change (1 + η) * (n * F) < _
  have : 2 * (Fintype.card J : ℝ) * ((1 + η) * (n * F)) < 2 * Fintype.card J * ∑ i ∈ range n, g (mid h (states J h 0 κ σ s p A 0 i o)) := by linarith
  exact lt_of_mul_lt_mul_left this (by positivity)

end RTS.LamMainUsed
