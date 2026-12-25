import RTS.Accuracy.LowFriction.LowFrictionAlgorithmGeneral
import RTS.Accuracy.LowFriction.LowFrictionSharp
import RTS.Accuracy.Contraction.LogisticContraction

/-!
# Examples at low friction (paper: `prop:low-friction`)

* `logistic_low`: logistic regression with mini-batches for every friction above `√M - √m` and every small step. `logistic_default` is the case
  `m = 1`, `M < 1.7²` with the friction `0.7`.
* `location_low`: errors that do not depend on the position.
* `gauss_exact`: a Gaussian target with exact gradients and explicit constants.
* `form_works`: for a positive gap there is a positive definite form that does not grow for any curvature in `[m, M]`. The conditions of
  `ExplSharp.sharp` can therefore hold.
-/

open Finset Real MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.ExplLowEx

open AlgoTwo BatchVar RateTarget RateKernel RateTransport RateCut RateAlgo RateGeneral RateExample RandomStep RefreshExpansion
  ExplCircle ExplStep ExplLow ExplNum ExplClean ExplLowAlgo ExplLowFull
open ChainStep (mid)

section main

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] [Nonempty ι]
  [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))]

/-- **Logistic regression with mini-batches at low friction.** The curvature lies between `p` and `M = p + Λ / 4`. The friction is above
`√M - √p` and the step is small. There is one stationary law, and every start approaches it at the rate `3 ρ / 16` with `ρ = rat γ h p M`. -/
theorem logistic_low {p Λ γ β : ℝ} (p0 : 0 < p) (μ₀ : E) (b : ι → E) (hβ : ∀ i, ‖b i‖ ≤ β) (hΛ : ∀ v, ∑ i, ⟪b i, v⟫ ^ 2 ≤ Λ * ‖v‖ ^ 2)
    (Λ0 : 0 ≤ Λ) (hN : 2 ≤ Fintype.card J) (γ0 : 0 < γ) (hγ : √(p + Λ / 4) - √p < γ) :
    ∃ ν : Measure ((J → ι) × (J → ι)), IsProbabilityMeasure ν ∧ (∀ a, ν.real {a} = CutSharp.pp (pr fun _ => (Fintype.card ι : ℝ)⁻¹) a) ∧
      ∃ h₀ > 0, ∀ h, 0 < h → h ≤ h₀ → 0 < rat γ h p (p + Λ / 4) ∧ ∃ μs : Measure (E × E), IsProbabilityMeasure μs ∧
        Pa ν (scr p μ₀ b) (err b) h γ ∘ₘ μs = μs ∧
        (∀ μ' : Measure (E × E), IsProbabilityMeasure μ' → Pa ν (scr p μ₀ b) (err b) h γ ∘ₘ μ' = μ' → μ' = μs) ∧
        ∀ x v : E, ∃ C : ℝ, ∀ k : ℕ, ∃ Q ∈ Cpl μs ((Pa ν (scr p μ₀ b) (err b) h γ ^ k) (x, v)),
          ∫⁻ q, ENNReal.ofReal ‖q.1.1 - q.2.1‖ ∂Q ≤ ENNReal.ofReal (exp (-(3 / 16 * rat γ h p (p + Λ / 4))) ^ k * C) := by
  have T := tgt p0 μ₀ b hΛ Λ0
  have H := err_ok hβ
  obtain ⟨ν, pν, hν⟩ := CutSharp.law_batch (fun a => mul_nonneg (pr_nonneg H.w0 a.1) (pr_nonneg H.w0 a.2))
    (halves (J := J) H.w0 H.w1 H.mean hN 0 |>.pair (ω := 3 / 2) (by norm_num)).p1
  obtain ⟨x₀, hx⟩ := zero_exists T
  obtain ⟨h₀, h00, sm⟩ := smallL_all p0 T.mM γ0 hγ (2 * Fintype.card ι * β) (Fintype.card ι * β ^ 2 / 2) (S2 := (2 * Fintype.card ι * β) ^ 2)
    (N := Fintype.card J) (D := Module.finrank ℝ E) (sq_nonneg _) (Nat.cast_nonneg _) (by exact_mod_cast hN)
  refine ⟨ν, pν, hν, h₀, h00, fun h h0 hh => ?_⟩
  have C := sm h h0 hh
  obtain ⟨μs, a1, a2, a3, -, a5⟩ := low_gen (ν := ν) T hx (pot_grad p μ₀ b) (pot_nonneg p0 μ₀ b) H hN hν h0 γ0 C
  exact ⟨(cir_rate γ0 h0 p0 T.mM C.gap0).1, μs, a1, a2, a3, fun x v => ⟨_, a5 x v⟩⟩

/-- **The default friction.** After whitening the prior precision is one. The friction `0.7` is allowed if the largest curvature is below `1.7²`. -/
theorem logistic_default {Λ β : ℝ} (μ₀ : E) (b : ι → E) (hβ : ∀ i, ‖b i‖ ≤ β) (hΛ : ∀ v, ∑ i, ⟪b i, v⟫ ^ 2 ≤ Λ * ‖v‖ ^ 2)
    (Λ0 : 0 ≤ Λ) (Λ1 : 1 + Λ / 4 < (17 / 10) ^ 2) (hN : 2 ≤ Fintype.card J) :
    ∃ ν : Measure ((J → ι) × (J → ι)), IsProbabilityMeasure ν ∧ (∀ a, ν.real {a} = CutSharp.pp (pr fun _ => (Fintype.card ι : ℝ)⁻¹) a) ∧
      ∃ h₀ > 0, ∀ h, 0 < h → h ≤ h₀ → 0 < rat (7 / 10) h 1 (1 + Λ / 4) ∧ ∃ μs : Measure (E × E), IsProbabilityMeasure μs ∧
        Pa ν (scr 1 μ₀ b) (err b) h (7 / 10) ∘ₘ μs = μs ∧
        (∀ μ' : Measure (E × E), IsProbabilityMeasure μ' → Pa ν (scr 1 μ₀ b) (err b) h (7 / 10) ∘ₘ μ' = μ' → μ' = μs) ∧
        ∀ x v : E, ∃ C : ℝ, ∀ k : ℕ, ∃ Q ∈ Cpl μs ((Pa ν (scr 1 μ₀ b) (err b) h (7 / 10) ^ k) (x, v)),
          ∫⁻ q, ENNReal.ofReal ‖q.1.1 - q.2.1‖ ∂Q ≤ ENNReal.ofReal (exp (-(3 / 16 * rat (7 / 10) h 1 (1 + Λ / 4))) ^ k * C) := by
  refine logistic_low one_pos μ₀ b hβ hΛ Λ0 hN (by norm_num) ?_
  have : √(1 + Λ / 4) < 17 / 10 := (Real.sqrt_lt' (by norm_num)).mpr Λ1
  rw [Real.sqrt_one]; linarith

/-- **Errors that do not depend on the position**: a log-concave target with curvature in `[m, M]` and errors of the scores with a finite
number of values `ζ i`. Every small step satisfies the conditions of `ExplLowAlgo.low_add`. -/
theorem location_low {s : E → E} {m M γ : ℝ} (T : Tgt s m M) (γ0 : 0 < γ) (hγ : √M - √m < γ) (ζ : ι → E)
    (m0 : ∑ i, (Fintype.card ι : ℝ)⁻¹ • ζ i = 0) (hN : 2 ≤ Fintype.card J) :
    ∃ ν : Measure ((J → ι) × (J → ι)), IsProbabilityMeasure ν ∧ ∃ h₀ > 0, ∀ h, 0 < h → h ≤ h₀ →
      0 < rat γ h m M ∧ ∃ μs : Measure (E × E), IsProbabilityMeasure μs ∧ Pa ν s (fun i _ => ζ i) h γ ∘ₘ μs = μs ∧
        ∀ x v : E, ∃ C : ℝ, ∀ k : ℕ, ∃ Q ∈ Cpl μs ((Pa ν s (fun i _ => ζ i) h γ ^ k) (x, v)),
          ∫⁻ q, ENNReal.ofReal (‖q.1.1 - q.2.1‖ ^ 2) ∂Q ≤ ENNReal.ofReal ((1 - rat γ h m M) ^ k * C) := by
  have w0 : ∀ _ : ι, 0 ≤ (Fintype.card ι : ℝ)⁻¹ := fun _ => by positivity
  have w1 : ∑ _j : ι, (Fintype.card ι : ℝ)⁻¹ = 1 := unif_sum
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ i, ‖ζ i‖ ≤ B := ⟨∑ i, ‖ζ i‖, fun i => single_le_sum (f := fun i => ‖ζ i‖) (fun i _ => norm_nonneg _) (mem_univ i)⟩
  obtain ⟨ν, pν, hν⟩ := CutSharp.law_batch (Ω := (J → ι) × (J → ι)) (fun a => mul_nonneg (pr_nonneg w0 a.1) (pr_nonneg w0 a.2))
    (halves (J := J) (ξ := fun j (_ : E) => ζ j) w0 w1 (fun _ => m0) hN 0 |>.pair (ω := 3 / 2) (by norm_num)).p1
  obtain ⟨x₀, hx⟩ := zero_exists T
  obtain ⟨h₀, h00, sm⟩ := smallL_all T.m0 T.mM γ0 hγ 0 0 (S2 := B ^ 2) (N := Fintype.card J) (D := Module.finrank ℝ E) (sq_nonneg _)
    (Nat.cast_nonneg _) (by exact_mod_cast hN)
  refine ⟨ν, pν, h₀, h00, fun h h0 hh => ?_⟩
  have C := sm h h0 hh
  obtain ⟨μs, a1, a2, -, -, a5, -⟩ := low_add (ν := ν) T hx w0 w1 m0 hN hν h0 γ0 C.gap0 C.g1 C.g2 (S2 := B ^ 2) (cov_le w0 w1 hB) (sq_nonneg _) C.cov
  exact ⟨(cir_rate γ0 h0 T.m0 T.mM C.gap0).1, μs, a1, a2, fun x v => ⟨_, a5 x v⟩⟩

omit [Nontrivial E] in
/-- **A Gaussian target with exact gradients.** `A` is the precision matrix with eigenvalues in `[1, 2]`, the friction is `1` and the step `1 / 5`. -/
theorem gauss_exact {A : E →L[ℝ] E} (sym : ∀ u v, ⟪A u, v⟫ = ⟪u, A v⟫) (lo : ∀ v, 1 * ‖v‖ ^ 2 ≤ ⟪A v, v⟫) (hi : ∀ v, ⟪A v, v⟫ ≤ 2 * ‖v‖ ^ 2)
    (z z' : E × E) (k : ℕ) :
    0 < rat 1 (1 / 5) 1 2 ∧ ∃ Q ∈ Cpl ((Pe (fun x => -(A x)) (1 / 5) 1 ^ k) z) ((Pe (fun x => -(A x)) (1 / 5) 1 ^ k) z'),
      ∫⁻ p, ENNReal.ofReal (‖p.1.1 - p.2.1‖ ^ 2) ∂Q ≤ ENNReal.ofReal (144 * (1 - rat 1 (1 / 5) 1 2) ^ (2 * k) *
        (‖mid (1 / 5) z - mid (1 / 5) z'‖ ^ 2 + 1 / (3 * Wt 1 1 2) * ‖z.2 - z'.2‖ ^ 2)) := by
  have T := tgt_linear (A := A) one_pos (by norm_num : (1 : ℝ) ≤ 2) sym lo hi
  have s2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have s0 : 0 ≤ √(2 : ℝ) := Real.sqrt_nonneg _
  have u : √(2 : ℝ) < 3 / 2 := by nlinarith
  have l : (7 : ℝ) / 5 < √2 := by nlinarith
  have G := gap_small (γ := 1) (h := 1 / 5) (m := 1) (M := 2) one_pos (by norm_num) (by
    rw [one_mul, Real.sqrt_one]; nlinarith)
  have G0 : 0 < gap 1 (1 / 5) 1 2 := by
    refine lt_of_lt_of_le ?_ G
    rw [Real.sqrt_one]; nlinarith
  exact ⟨(cir_rate one_pos (by norm_num) one_pos (by norm_num) G0).1, clean_small T one_pos (by norm_num) G0 (by norm_num) (by norm_num) z z' k⟩

end main

/-- **For a positive gap a form exists.** `P d² + 2 Q d f + R f²` is positive definite, and one step with exact gradients does not increase
it for any curvature `l` in `[m, M]`. -/
theorem form_works {γ h m M : ℝ} (γ0 : 0 < γ) (h0 : 0 < h) (m0 : 0 < m) (mM : m ≤ M) (G0 : 0 < gap γ h m M) :
    ∃ P Q R : ℝ, (∀ d f : ℝ, d ≠ 0 ∨ f ≠ 0 → 0 < P * d ^ 2 + 2 * Q * d * f + R * f ^ 2) ∧ ∀ l, m ≤ l → l ≤ M → ∀ d f : ℝ,
      P * (d + h * (1 + exp (-γ * h)) / 2 * (f - h * l * d)) ^ 2 +
          2 * Q * (d + h * (1 + exp (-γ * h)) / 2 * (f - h * l * d)) * (exp (-γ * h) * (f - h * l * d)) +
          R * (exp (-γ * h) * (f - h * l * d)) ^ 2 ≤ P * d ^ 2 + 2 * Q * d * f + R * f ^ 2 := by
  obtain ⟨ρ0, ρ1, z₁, s₁, s0, z0, H, -, -, -⟩ := cir_rate γ0 h0 m0 mM G0
  have ec : exp (-γ * h) = exp (-(γ * h / 2)) ^ 2 := by rw [← exp_nat_mul]; congr 1; push_cast; ring
  obtain ⟨c0, c1⟩ := ca_lt γ0 h0
  have ea : ca γ h = exp (-γ * h) := rfl
  have rc := rat_c γ0 h0 m0 mM G0
  rw [ea] at c0 c1 rc
  obtain ⟨b, hb⟩ : ∃ b, b = bf (exp (-(γ * h / 2))) (1 - rat γ h m M) ((1 - rat γ h m M) * z₁) := ⟨_, rfl⟩
  have bc := bf_lt H
  have con := fun (d a p : ℝ) (T : 0 ≤ ⟪a - m • d, M • d - a⟫) => circle H T p
  rw [← hb, ← ec] at bc con
  obtain ⟨c, hc⟩ : ∃ c, c = exp (-γ * h) := ⟨_, rfl⟩
  rw [← hc] at bc con c0 c1 rc ⊢
  obtain ⟨t, ht⟩ : ∃ t, t = h * (1 + c) / 2 / c := ⟨_, rfl⟩
  have t0 : 0 < t := by rw [ht]; positivity
  have ex : ∀ d f : ℝ, (1 - 2 * b + c) * d ^ 2 + 2 * ((b - c) * t) * d * f + c * t ^ 2 * f ^ 2 = Wf b c d (d - t * f) := fun d f => by
    unfold Wf
    simp only [real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real, Real.norm_eq_abs, sq_abs]; ring
  refine ⟨1 - 2 * b + c, (b - c) * t, c * t ^ 2, fun d f hd => ?_, fun l l0 l1 d f => ?_⟩
  · rw [ex, Wf_sq]
    simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs]
    have k0 : 0 < c - b ^ 2 := by linarith
    by_cases e : d - t * f = 0
    · have d0 : d ≠ 0 := by
        rintro rfl
        rcases hd with a | a
        · exact a rfl
        · have : t * f = 0 := by linarith
          rcases mul_eq_zero.mp this with q | q
          · exact t0.ne' q
          · exact a q
      rw [e]; have : 0 < d ^ 2 := by positivity
      nlinarith
    · have : 0 < (d - t * f) ^ 2 := by positivity
      have := sq_nonneg (d - b * (d - t * f))
      have := mul_pos k0 ‹0 < (d - t * f) ^ 2›
      linarith
  · rw [ex, ex]
    have T : 0 ≤ ⟪l * d - m • d, M • d - l * d⟫ := by
      simp only [real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real, smul_eq_mul]
      have : (M * d - l * d) * (l * d - m * d) = (M - l) * (l - m) * d ^ 2 := by ring
      rw [this]; exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg d)
    have k := con d (l * d) (d - t * f) T
    have e1 : (1 + c) • d - c • (d - t * f) - (h ^ 2 * (1 + c) / 2) • (l * d) = d + h * (1 + c) / 2 * (f - h * l * d) := by
      simp only [smul_eq_mul]; rw [ht]; field_simp; ring
    have e2 : d + h * (1 + c) / 2 * (f - h * l * d) - t * (c * (f - h * l * d)) = d := by rw [ht]; field_simp; ring
    rw [e1] at k
    rw [e2]
    refine k.trans (mul_le_of_le_one_left (Wf_nonneg bc.le _ _) ?_)
    have : rat γ h m M ≤ 1 := by nlinarith
    nlinarith

/-- **The order of the rate** for frictions of at least `√M`: `ρ ≥ h m / (12 γ)` for small steps. -/
theorem rat_order {γ h m M : ℝ} (γ0 : 0 < γ) (h0 : 0 < h) (m0 : 0 < m) (mM : m ≤ M) (γM : M ≤ γ ^ 2)
    (hh : γ ^ 2 * (γ ^ 2 + √(m * M)) * h ^ 2 ≤ 2 * (γ ^ 2 - (√M - √m) ^ 2)) : h * m / (12 * γ) ≤ rat γ h m M := by
  have M0 : 0 < M := m0.trans_le mM
  refine le_trans ?_ (rat_small γ0 h0 m0 mM hh)
  obtain ⟨g, hg⟩ : ∃ g, g = √(m * M) := ⟨_, rfl⟩
  have g0 : 0 < g := by rw [hg]; positivity
  have g2 : g ^ 2 = m * M := by rw [hg, Real.sq_sqrt (by positivity)]
  have gm : m ≤ g := le_of_sq_le_sq (by nlinarith) g0.le
  have δ : (√M - √m) ^ 2 = m + M - 2 * g := by
    rw [hg, Real.sqrt_mul m0.le]
    linear_combination Real.sq_sqrt m0.le + Real.sq_sqrt M0.le
  rw [← hg, δ]
  have mn : g ≤ min (γ ^ 2 - (m + M - 2 * g)) (4 * g) := le_min (by linarith) (by linarith)
  calc h * m / (12 * γ) ≤ g * g / (6 * (m + M) * γ) * h := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have : g * g = m * M := by rw [← g2]; ring
        rw [this]
        have k : 0 ≤ 6 * h * m * γ * (M - m) := mul_nonneg (by positivity) (by linarith)
        linarith
    _ ≤ _ := by gcongr

end RTS.ExplLowEx
