import RTS.Accuracy.Contraction.AutocorrelationBoundInstance

/-!
# Gaussian observations are an example for both parts (paper: the location model in the text after `thm:contraction`)

The draws are uniform on the data and the batch consists of two independent halves. `RateClean.location_any` treats the same chain, but its
statement does not say which law the batch has.

* `est_eq`: the score from one datum is the full score plus an error that does not depend on the position.
* `location`: the conclusions of the parts (i) and (ii) of `thm:contraction` for this chain, with the constants of the theorem.
* `plane`: the hypotheses hold together.
-/

open Finset Real MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.RevELocation

open AlgoTwo BatchVar RateForm RateTarget RatePair RateEnergy RateKernel RateCut RateBatch RandomStep RefreshExpansion RateAlgo RateTime RateEss
  RateClean RateExample RateTransport RateMixing RateLaw

section score

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {κ : Type*} [Fintype κ]

/-- The score of the target: the prior has the score `s₀`, and the observations `y j` of `x` have the covariance `I`. -/
def lscr (s₀ : E → E) (y : κ → E) (x : E) : E := s₀ x + ∑ j, (y j - x)

/-- The error of the score from the datum `j`. -/
def lerr (y : κ → E) (j : κ) : E := (Fintype.card κ : ℝ) • y j - ∑ i, y i

/-- **The errors do not depend on the position.** The score from the datum `j` under uniform draws is `s₀ x + n (y j - x)`. -/
theorem est_eq (s₀ : E → E) (y : κ → E) (j : κ) (x : E) : s₀ x + (Fintype.card κ : ℝ) • (y j - x) = lscr s₀ y x + lerr y j := by
  simp only [lscr, lerr, sum_sub_distrib, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ]
  module

theorem lscr_tgt {s₀ : E → E} {p q : ℝ} (T₀ : Tgt s₀ p q) (y : κ → E) : Tgt (lscr s₀ y) (p + Fintype.card κ) (q + Fintype.card κ) := by
  have e : lscr s₀ y = fun x => s₀ x + (∑ j, y j - (Fintype.card κ : ℝ) • x) := funext fun x => by
    rw [lscr, sum_sub_distrib, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ]
  rw [e]; exact tgt_shift T₀ (Nat.cast_nonneg _) _

theorem lerr_mean [Nonempty κ] (y : κ → E) : ∑ j : κ, (Fintype.card κ : ℝ)⁻¹ • lerr y j = 0 := by
  simp only [lerr]
  rw [← smul_sum, sum_sub_distrib, sum_const, card_univ, ← smul_sum, ← Nat.cast_smul_eq_nsmul ℝ, sub_self, smul_zero]

end score

section chain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  {J : Type*} [Fintype J] [DecidableEq J] {κ : Type*} [Fintype κ] [Nonempty κ] [MeasurableSpace (J → κ)]
  [MeasurableSingletonClass ((J → κ) × (J → κ))]

/-- **Gaussian observations** `y j` of `x` with any prior whose negative log-density has a Hessian between `p > 0` and `q`. The batch consists of
two independent halves of `J ≥ 2` uniform draws, and `S2` is a bound for the covariance of the errors, which can have any size. There is exactly
one stationary law, the positions from every start approach it as in part (i), and for every unit vector `e` the function `⟪e, x⟫` has a positive
variance `v` and satisfies the bound of part (ii). -/
theorem location {s₀ : E → E} {p q γ h : ℝ} (T₀ : Tgt s₀ p q) (y : κ → E) (hN : 2 ≤ Fintype.card J) (h0 : 0 < h) (γ0 : 0 < γ)
    (geo : 5 * √(q + Fintype.card κ) * h ≤ 1 - exp (-γ * h)) {S2 z V : ℝ}
    (hS : ∀ e, ⟪Cv (fun _ : κ => (Fintype.card κ : ℝ)⁻¹) (lerr y) e, e⟫ ≤ S2 * ‖e‖ ^ 2) (S0 : 0 ≤ S2)
    (hz : z = min (h ^ 2 * S2 / (2 * Fintype.card J)) (3 / 2)) (hV : V = (∑ j, (Fintype.card κ : ℝ)⁻¹ * ‖lerr y j‖ ^ 2) / (2 * Fintype.card J)) :
    ∃ ν : Measure ((J → κ) × (J → κ)), IsProbabilityMeasure ν ∧ (∀ a, ν.real {a} = CutSharp.pp (pr fun _ => (Fintype.card κ : ℝ)⁻¹) a) ∧
      ∃ x₀, lscr s₀ y x₀ = 0 ∧ ∃ μs : Measure (E × E), IsProbabilityMeasure μs ∧ Pa ν (lscr s₀ y) (fun j _ => lerr y j) h γ ∘ₘ μs = μs ∧
        (∀ μ' : Measure (E × E), IsProbabilityMeasure μ' → Pa ν (lscr s₀ y) (fun j _ => lerr y j) h γ ∘ₘ μ' = μ' → μ' = μs) ∧
        (∀ (x v : E) (k : ℕ), ∃ Q ∈ Cpl μs ((Pa ν (lscr s₀ y) (fun j _ => lerr y j) h γ ^ k) (x, v)),
          ∫⁻ r, ENNReal.ofReal (‖r.1.1 - r.2.1‖ ^ 2) ∂Q ≤ ENNReal.ofReal ((1 - rho h γ (p + Fintype.card κ) z) ^ k *
            (20 / (3 * (1 - exp (-γ * h))) * Cs h γ (p + Fintype.card κ) z V (Module.finrank ℝ E) x₀ x v))) ∧
        ∀ e : E, ‖e‖ = 1 → ∃ v, v = ∫ r, (⟪e, r.1⟫ - ∫ r', ⟪e, r'.1⟫ ∂μs) ^ 2 ∂μs ∧ 0 < v ∧ ∀ k : ℕ,
          1 + 2 * ∑ j ∈ range k, |acov (Pa ν (lscr s₀ y) (fun j _ => lerr y j) h γ) μs (fun r => ⟪e, r.1⟫) (j + 1)| / v ≤
            3 + 4 / rho h γ (p + Fintype.card κ) z + 2 / rho h γ (p + Fintype.card κ) z * max 0 (log (100 * (γ * h + 19 / 32 * z) /
              (3 * (1 - exp (-γ * h)) * (p + Fintype.card κ) * v) * (11 * Module.finrank ℝ E + 72 * h ^ 2 * V / (1 - exp (-γ * h))))) := by
  have T := lscr_tgt T₀ y
  have w0 : ∀ _ : κ, 0 ≤ (Fintype.card κ : ℝ)⁻¹ := fun _ => by positivity
  have w1 : ∑ _j : κ, (Fintype.card κ : ℝ)⁻¹ = 1 := unif_sum
  have m0 := lerr_mean y
  obtain ⟨ν, pν, hν⟩ := CutSharp.law_batch (Ω := (J → κ) × (J → κ)) (fun a => mul_nonneg (pr_nonneg w0 a.1) (pr_nonneg w0 a.2))
    (halves (J := J) (ξ := fun j (_ : E) => lerr y j) w0 w1 (fun _ => m0) hN 0 |>.pair (ω := 3 / 2) (by norm_num)).p1
  obtain ⟨x₀, hx⟩ := zero_exists T
  have g2 := sq_geo h0 T.M0 geo
  obtain ⟨μs, a1, a2, a3, -, a5⟩ := mixing_additive (ν := ν) T hx w0 w1 m0 hN hν h0 γ0 g2 hS hz S0 hV
  exact ⟨ν, pν, hν, x₀, hx, μs, a1, a2, a3, a5, fun e he => RevETime.time_linear (ν := ν) T hx w0 w1 m0 hN hν h0 γ0 g2 hS hz S0 hV a2 he⟩

end chain

/-- **The hypotheses hold together**: the prior `N(0, I)` on the plane, two observations, batches of four draws, `h = 1/20` and `γ = 20`. -/
theorem plane (y : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    ∃ ν : Measure ((Fin 2 → Fin 2) × (Fin 2 → Fin 2)), IsProbabilityMeasure ν ∧ (∀ a, ν.real {a} = CutSharp.pp (pr fun _ => (2 : ℝ)⁻¹) a) ∧
      ∃ μs : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)), IsProbabilityMeasure μs ∧
        Pa ν (lscr (fun x => -x) y) (fun j _ => lerr y j) (1 / 20) 20 ∘ₘ μs = μs ∧
        ∀ e : EuclideanSpace ℝ (Fin 2), ‖e‖ = 1 → ∃ v C : ℝ, v = ∫ r, (⟪e, r.1⟫ - ∫ r', ⟪e, r'.1⟫ ∂μs) ^ 2 ∂μs ∧ 0 < v ∧ ∀ k : ℕ,
          1 + 2 * ∑ j ∈ range k, |acov (Pa ν (lscr (fun x => -x) y) (fun j _ => lerr y j) (1 / 20) 20) μs (fun r => ⟪e, r.1⟫) (j + 1)| / v ≤ C := by
  have T₀ : Tgt (fun x : EuclideanSpace ℝ (Fin 2) => -x) 1 1 := ⟨one_pos, le_rfl, fun x y => by
    have : -y - -x - (1 : ℝ) • (x - y) = 0 := by module
    rw [this, inner_zero_left]⟩
  have geo : 5 * √(1 + (Fintype.card (Fin 2) : ℝ)) * (1 / 20) ≤ 1 - exp (-20 * (1 / 20)) := by
    have a : √(1 + (Fintype.card (Fin 2) : ℝ)) ≤ 7 / 4 := by
      rw [Fintype.card_fin]; exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have b : exp (-20 * (1 / 20)) ≤ 1 / 2 := by
      rw [show (-20 * (1 / 20) : ℝ) = -1 by norm_num, Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le two_pos (by linarith [add_one_le_exp (1 : ℝ)])
    linarith
  have hB : ∀ j, ‖lerr y j‖ ≤ ∑ i, ‖lerr y i‖ := fun j => single_le_sum (f := fun i => ‖lerr y i‖) (fun i _ => norm_nonneg _) (mem_univ j)
  obtain ⟨ν, pν, hν, x₀, -, μs, a1, a2, -, -, a4⟩ := location (J := Fin 2) T₀ y (by simp) (by norm_num : (0 : ℝ) < 1 / 20) (by norm_num) geo
    (cov_le (fun _ => by positivity) unif_sum hB) (sq_nonneg _) rfl rfl
  refine ⟨ν, pν, fun a => by simpa using hν a, μs, a1, a2, fun e he => ?_⟩
  obtain ⟨v, v1, v0, hv⟩ := a4 e he
  exact ⟨v, _, v1, v0, hv⟩

end RTS.RevELocation
