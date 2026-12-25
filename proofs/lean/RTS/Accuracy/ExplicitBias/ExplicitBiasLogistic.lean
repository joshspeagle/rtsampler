import RTS.Accuracy.ExplicitBias.ExplicitBiasLowFriction
import RTS.Accuracy.Contraction.LogisticContraction
import RTS.Accuracy.LowFriction.LowFrictionExamples
import RTS.Directional.MiniBatchBias.MiniBatchTorusSpace

/-!
# The bias for logistic regression (paper: `thm:explicit-bias`)

The target of `RateExample` is the posterior of logistic regression with a Gaussian prior of precision `p`. The second derivative of its
potential has the Lipschitz constant `Λ β / 10`. `logistic` and `logistic_low` apply the bounds of the bias to uniform draws of data with
replacement, and they show that the hypotheses of the general theorems can hold. `order` and `order_high` say that the factor `h³ / (γ ρ)` in
the bounds at lower frictions is of order `h²`.
-/

open Finset Real MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.NearEx

open AlgoTwo BatchVar RateTarget RateCut RateBatch RateAlgo RateGeneral RandomStep RefreshExpansion ExplCircle RateExample ExplLowFull ExplLowEx NearAvg

section target

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι]

/-- The slope of `σ (1 - σ)` is at most `1 / 10`. -/
theorem quarter_lip (s t : ℝ) : |sigmoid s * (1 - sigmoid s) - sigmoid t * (1 - sigmoid t)| ≤ 1 / 10 * |s - t| := by
  have d : ∀ x, HasDerivAt (fun x => sigmoid x * (1 - sigmoid x)) (sigmoid x * (1 - sigmoid x) * (1 - 2 * sigmoid x)) x := fun x => by
    have h := hasDerivAt_sigmoid x
    refine (h.fun_mul (h.const_sub 1)).congr_deriv ?_
    ring
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.univ) (C := 1 / 10) (f := fun x => sigmoid x * (1 - sigmoid x))
    (fun x _ => (d x).hasDerivWithinAt)
    (fun x _ => by
      rw [Real.norm_eq_abs]
      refine abs_le_of_sq_le_sq ?_ (by norm_num)
      obtain ⟨a0, a1⟩ := quarter x
      obtain ⟨a, ha⟩ : ∃ a, a = sigmoid x * (1 - sigmoid x) := ⟨_, rfl⟩
      have e : (sigmoid x * (1 - sigmoid x) * (1 - 2 * sigmoid x)) ^ 2 = a ^ 2 * (1 - 4 * a) := by rw [ha]; ring
      rw [e]
      rw [← ha] at a0
      have : 0 ≤ (a - 1 / 6) ^ 2 * (a + 1 / 12) := by positivity
      nlinarith) convex_univ (Set.mem_univ t) (Set.mem_univ s)
  simpa using this

/-- **The Hessian is Lipschitz.** -/
theorem hes_lip {p Λ β : ℝ} (b : ι → E) (hβ : ∀ i, ‖b i‖ ≤ β) (β0 : 0 ≤ β) (hΛ : ∀ v, ∑ i, ⟪b i, v⟫ ^ 2 ≤ Λ * ‖v‖ ^ 2) (Λ0 : 0 ≤ Λ) (x y : E) :
    ‖hes p b x - hes p b y‖ ≤ Λ * β / 10 * ‖x - y‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  obtain ⟨d, hd⟩ : ∃ d : ι → ℝ, d = fun i => sigmoid (-⟪b i, x⟫) * (1 - sigmoid (-⟪b i, x⟫)) - sigmoid (-⟪b i, y⟫) * (1 - sigmoid (-⟪b i, y⟫)) :=
    ⟨_, rfl⟩
  have d1 : ∀ i, |d i| ≤ β / 10 * ‖x - y‖ := fun i => by
    rw [hd]
    refine (quarter_lip _ _).trans ?_
    have e : -⟪b i, x⟫ - -⟪b i, y⟫ = -⟪b i, x - y⟫ := by rw [inner_sub_right]; ring
    rw [e, abs_neg]
    calc _ ≤ 1 / 10 * (β * ‖x - y‖) := by
          have := abs_real_inner_le_norm (b i) (x - y)
          have := mul_le_mul_of_nonneg_right (hβ i) (norm_nonneg (x - y))
          linarith
      _ = _ := by ring
  obtain ⟨u, hu⟩ : ∃ u, u = (hes p b x - hes p b y) v := ⟨_, rfl⟩
  have eu : u = ∑ i, (d i * ⟪b i, v⟫) • b i := by
    rw [hu, _root_.sub_apply, hes_apply, hes_apply, add_sub_add_left_eq_sub, ← sum_sub_distrib, hd]
    exact sum_congr rfl fun i _ => by rw [smul_smul, smul_smul, ← sub_smul, ← sub_mul]
  -- the square of the norm
  have k : ‖u‖ ^ 2 ≤ β / 10 * ‖x - y‖ * (Λ * (‖v‖ * ‖u‖)) := by
    have c := Finset.sum_mul_sq_le_sq_mul_sq univ (fun i => |⟪b i, v⟫|) fun i => |⟪b i, u⟫|
    simp only [sq_abs] at c
    have c2 : ∑ i, |⟪b i, v⟫| * |⟪b i, u⟫| ≤ Λ * (‖v‖ * ‖u‖) := by
      refine (abs_le_of_sq_le_sq' (c.trans ?_) (by positivity)).2
      calc _ ≤ Λ * ‖v‖ ^ 2 * (Λ * ‖u‖ ^ 2) := mul_le_mul (hΛ v) (hΛ u) (sum_nonneg fun i _ => sq_nonneg _) (by positivity)
        _ = _ := by ring
    calc ‖u‖ ^ 2 = ∑ i, d i * ⟪b i, v⟫ * ⟪b i, u⟫ := by
          rw [← real_inner_self_eq_norm_sq]
          nth_rewrite 1 [eu]
          rw [sum_inner]
          exact sum_congr rfl fun i _ => by rw [real_inner_smul_left]
      _ ≤ ∑ i, β / 10 * ‖x - y‖ * (|⟪b i, v⟫| * |⟪b i, u⟫|) := sum_le_sum fun i _ => by
          calc _ ≤ |d i * ⟪b i, v⟫ * ⟪b i, u⟫| := le_abs_self _
            _ = |d i| * (|⟪b i, v⟫| * |⟪b i, u⟫|) := by rw [abs_mul, abs_mul]; ring
            _ ≤ _ := mul_le_mul_of_nonneg_right (d1 i) (by positivity)
      _ = β / 10 * ‖x - y‖ * ∑ i, |⟪b i, v⟫| * |⟪b i, u⟫| := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left c2 (by positivity)
  rw [← hu]
  rcases (norm_nonneg u).eq_or_lt with e | e
  · rw [← e]; positivity
  · refine le_of_mul_le_mul_right ?_ e
    calc _ = ‖u‖ ^ 2 := by ring
      _ ≤ _ := k
      _ = _ := by ring

/-- **The posterior satisfies the hypotheses on the target.** -/
theorem pot_ok [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {p Λ β : ℝ} (p0 : 0 < p) (μ₀ : E) (b : ι → E) (hβ : ∀ i, ‖b i‖ ≤ β)
    (β0 : 0 ≤ β) (hΛ : ∀ v, ∑ i, ⟪b i, v⟫ ^ 2 ≤ Λ * ‖v‖ ^ 2) (Λ0 : 0 ≤ Λ) {x₀ : E} (hx : scr p μ₀ b x₀ = 0) :
    Pot (fun x => pot p μ₀ b x + -pot p μ₀ b x₀) (scr p μ₀ b) (fun x => -(hes p b x)) p (p + Λ / 4) (Λ * β / 10) x₀ where
  T := tgt p0 μ₀ b hΛ Λ0
  zero := hx
  U0 := by ring
  gr := fun x => by
    have := pot_grad p μ₀ b x
    rw [hasGradientAt_iff_hasFDerivAt] at this ⊢
    exact this.add_const _
  hs := scr_deriv p μ₀ b
  M30 := by positivity
  h3 := fun x y => by
    rw [neg_sub_neg, norm_sub_rev]
    exact hes_lip b hβ β0 hΛ Λ0 x y

end target

/-- **The order `h²` at lower frictions**, for every friction above `√M - √m` and small steps. -/
theorem order {γ h m M : ℝ} (γ0 : 0 < γ) (h0 : 0 < h) (m0 : 0 < m) (mM : m ≤ M) (hγ : √M - √m < γ)
    (hh : γ ^ 2 * (γ ^ 2 + √(m * M)) * h ^ 2 ≤ 2 * (γ ^ 2 - (√M - √m) ^ 2)) : h ^ 3 / (γ * rat γ h m M) ≤
      6 * (m + M) / (√(m * M) * min (γ ^ 2 - (√M - √m) ^ 2) (4 * √(m * M))) * h ^ 2 := by
  have M0 := m0.trans_le mM
  have r := ExplClean.rat_small γ0 h0 m0 mM hh
  have d0 : 0 ≤ √M - √m := sub_nonneg.mpr (Real.sqrt_le_sqrt mM)
  have g0 : 0 < √(m * M) := by positivity
  have δ0 : 0 < min (γ ^ 2 - (√M - √m) ^ 2) (4 * √(m * M)) :=
    lt_min (by have := pow_lt_pow_left₀ hγ d0 two_ne_zero; linarith) (by positivity)
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min (γ ^ 2 - (√M - √m) ^ 2) (4 * √(m * M)) := ⟨_, rfl⟩
  rw [← hδ] at r δ0 ⊢
  have r0 : 0 < rat γ h m M := lt_of_lt_of_le (by positivity) r
  rw [div_le_iff₀ (by positivity)]
  calc h ^ 3 = 6 * (m + M) / (√(m * M) * δ) * h ^ 2 * (γ * (√(m * M) * δ / (6 * (m + M) * γ) * h)) := by field_simp
    _ ≤ _ := by gcongr

/-- For frictions of at least `√M` the factor is at most `12 h² / m`. -/
theorem order_high {γ h m M : ℝ} (γ0 : 0 < γ) (h0 : 0 < h) (m0 : 0 < m) (mM : m ≤ M) (γM : M ≤ γ ^ 2)
    (hh : γ ^ 2 * (γ ^ 2 + √(m * M)) * h ^ 2 ≤ 2 * (γ ^ 2 - (√M - √m) ^ 2)) : h ^ 3 / (γ * rat γ h m M) ≤ 12 * (h ^ 2 / m) := by
  have r := rat_order γ0 h0 m0 mM γM hh
  have r0 : 0 < rat γ h m M := lt_of_lt_of_le (by positivity) r
  rw [div_le_iff₀ (by positivity)]
  calc h ^ 3 = 12 * (h ^ 2 / m) * (γ * (h * m / (12 * γ))) := by field_simp
    _ ≤ _ := by gcongr

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] [Nonempty ι]
  [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] [DecidableEq J] [MeasurableSpace (J → ι)]
  [MeasurableSingletonClass ((J → ι) × (J → ι))] in
/-- The size of the noise for uniform draws. -/
theorem size_ok {b : ι → E} {β η : ℝ} (hβ : ∀ i, ‖b i‖ ≤ β) (hN : 2 ≤ Fintype.card J)
    (hη : η ^ 2 = 2 * (Fintype.card ι * β) ^ 2 / (Fintype.card J - 1)) (x : E) :
    ∑ i, (Fintype.card ι : ℝ)⁻¹ * ‖err b i x‖ ^ 4 ≤ (2 * (Fintype.card J - 1) * η ^ 2) ^ 2 := by
  have N2 : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hN
  have n1 : (Fintype.card J : ℝ) - 1 ≠ 0 := by linarith
  have e : (2 * ((Fintype.card J : ℝ) - 1) * η ^ 2) ^ 2 = (2 * Fintype.card ι * β) ^ 4 := by rw [hη]; field_simp
  rw [e]
  calc _ ≤ ∑ _i : ι, (Fintype.card ι : ℝ)⁻¹ * (2 * Fintype.card ι * β) ^ 4 :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (err_bd hβ i x) 4) (by positivity)
    _ = _ := by rw [← sum_mul, unif_sum, one_mul]

/-- **The bias of the algorithm for logistic regression** with uniform draws of data. `n = card ι` is the number of data, the batch has two
halves of `N = card J` draws, and `M = p + Λ / 4`. -/
theorem logistic {p Λ γ β : ℝ} (p0 : 0 < p) (μ₀ : E) (b : ι → E) (hβ : ∀ i, ‖b i‖ ≤ β) (hΛ : ∀ v, ∑ i, ⟪b i, v⟫ ^ 2 ≤ Λ * ‖v‖ ^ 2) (Λ0 : 0 ≤ Λ)
    (hN : 2 ≤ Fintype.card J) (hγ : 5 * √(p + Λ / 4) < γ) {η : ℝ} (η0 : 0 ≤ η) (hη : η ^ 2 = 2 * (Fintype.card ι * β) ^ 2 / (Fintype.card J - 1)) :
    ∃ ν : Measure ((J → ι) × (J → ι)), IsProbabilityMeasure ν ∧ (∀ a, ν.real {a} = CutSharp.pp (pr fun _ => (Fintype.card ι : ℝ)⁻¹) a) ∧
      ∃ h₀ > 0, ∀ h, 0 < h → h ≤ h₀ → ∃ μs : Measure (E × E), IsProbabilityMeasure μs ∧ Pa ν (scr p μ₀ b) (err b) h γ ∘ₘ μs = μs ∧
        (∀ μ' : Measure (E × E), IsProbabilityMeasure μ' → Pa ν (scr p μ₀ b) (err b) h γ ∘ₘ μ' = μ' → μ' = μs) ∧
        ∀ f : E → ℝ, (∀ x y, |f x - f y| ≤ ‖x - y‖) → |∫ q, f q.1 ∂μs - ∫ x, f x ∂volume.tilted fun x => -pot p μ₀ b x| ≤
          h ^ 2 / p * (8 * (γ * (p + Λ / 4) * √(Module.finrank ℝ E)) + 29 * (Λ * β / 10 * Module.finrank ℝ E) +
            43 * (η ^ 2 * √((p + Λ / 4) * Module.finrank ℝ E)) +
            15 * (Fintype.card ι * β ^ 2 / 2 / √(2 * Fintype.card J) * √((p + Λ / 4) * Module.finrank ℝ E)) + 1000 * η ^ 3) := by
  have T := tgt p0 μ₀ b hΛ Λ0
  have H := err_ok hβ
  have β0 : 0 ≤ β := by obtain ⟨i⟩ := ‹Nonempty ι›; exact (norm_nonneg _).trans (hβ i)
  obtain ⟨ν, pν, hν⟩ := CutSharp.law_batch (fun a => mul_nonneg (pr_nonneg H.w0 a.1) (pr_nonneg H.w0 a.2))
    (halves (J := J) H.w0 H.w1 H.mean hN 0 |>.pair (ω := 3 / 2) (by norm_num)).p1
  have γ0 : 0 < γ := lt_of_le_of_lt (by positivity) hγ
  obtain ⟨x₀, hx⟩ := RTS.RateKernel.zero_exists T
  have Q := pot_ok p0 μ₀ b hβ β0 hΛ Λ0 hx
  obtain ⟨h₀, h00, sm⟩ := small_all p0 T.M0 hγ (2 * Fintype.card ι * β) (Fintype.card ι * β ^ 2 / 2) ((2 * Fintype.card ι * β) ^ 2)
    (N := Fintype.card J) (D := Module.finrank ℝ E) (Nat.cast_nonneg _) (by exact_mod_cast hN)
  refine ⟨ν, pν, hν, min h₀ (1 / (η + 1)), by positivity, fun h h0 hh => ?_⟩
  have C := sm h h0 (hh.trans (min_le_left _ _))
  have n2 : h * η ≤ 1 := by
    have := hh.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  obtain ⟨μs, a1, a2, a3, -, -⟩ := mixing_general (ν := ν) T hx (pot_grad p μ₀ b) (pot_nonneg p0 μ₀ b) H hN hν h0 γ0 C rfl
  refine ⟨μs, a1, a2, a3, fun f hf => ?_⟩
  have r := NearWtd.general (ν := ν) Q H hN hν h0 γ0 C η0 (size_ok hβ hN hη) n2 a2 hf
  rwa [MinibatchInstances.tilt_const] at r

/-- **The bias at lower frictions for logistic regression.** The friction may be any number above `√M - √p`, `M = p + Λ / 4`. -/
theorem logistic_low {p Λ γ β : ℝ} (p0 : 0 < p) (μ₀ : E) (b : ι → E) (hβ : ∀ i, ‖b i‖ ≤ β) (hΛ : ∀ v, ∑ i, ⟪b i, v⟫ ^ 2 ≤ Λ * ‖v‖ ^ 2)
    (Λ0 : 0 ≤ Λ) (hN : 2 ≤ Fintype.card J) (γ0 : 0 < γ) (hγ : √(p + Λ / 4) - √p < γ) {η : ℝ} (η0 : 0 ≤ η)
    (hη : η ^ 2 = 2 * (Fintype.card ι * β) ^ 2 / (Fintype.card J - 1)) :
    ∃ ν : Measure ((J → ι) × (J → ι)), IsProbabilityMeasure ν ∧ (∀ a, ν.real {a} = CutSharp.pp (pr fun _ => (Fintype.card ι : ℝ)⁻¹) a) ∧
      ∃ h₀ > 0, ∀ h, 0 < h → h ≤ h₀ → 0 < rat γ h p (p + Λ / 4) ∧ ∃ μs : Measure (E × E), IsProbabilityMeasure μs ∧
        Pa ν (scr p μ₀ b) (err b) h γ ∘ₘ μs = μs ∧
        (∀ μ' : Measure (E × E), IsProbabilityMeasure μ' → Pa ν (scr p μ₀ b) (err b) h γ ∘ₘ μ' = μ' → μ' = μs) ∧
        ∀ f : E → ℝ, (∀ x y, |f x - f y| ≤ ‖x - y‖) → |∫ q, f q.1 ∂μs - ∫ x, f x ∂volume.tilted fun x => -pot p μ₀ b x| ≤
          h ^ 3 / (γ * rat γ h p (p + Λ / 4)) * (14 * (γ * (p + Λ / 4) * √(Module.finrank ℝ E)) +
            59 * ((p + Λ / 4) * √((p + Λ / 4) * Module.finrank ℝ E)) + 70 * (Λ * β / 10 * Module.finrank ℝ E) +
            105 * (η ^ 2 * √((p + Λ / 4) * Module.finrank ℝ E)) +
            35 * (Fintype.card ι * β ^ 2 / 2 / √(2 * Fintype.card J) * √((p + Λ / 4) * Module.finrank ℝ E)) + 2450 * η ^ 3) := by
  have T := tgt p0 μ₀ b hΛ Λ0
  have H := err_ok hβ
  have β0 : 0 ≤ β := by obtain ⟨i⟩ := ‹Nonempty ι›; exact (norm_nonneg _).trans (hβ i)
  obtain ⟨ν, pν, hν⟩ := CutSharp.law_batch (fun a => mul_nonneg (pr_nonneg H.w0 a.1) (pr_nonneg H.w0 a.2))
    (halves (J := J) H.w0 H.w1 H.mean hN 0 |>.pair (ω := 3 / 2) (by norm_num)).p1
  obtain ⟨x₀, hx⟩ := RTS.RateKernel.zero_exists T
  have Q := pot_ok p0 μ₀ b hβ β0 hΛ Λ0 hx
  obtain ⟨h₀, h00, sm⟩ := smallL_all p0 T.mM γ0 hγ (2 * Fintype.card ι * β) (Fintype.card ι * β ^ 2 / 2) (S2 := (2 * Fintype.card ι * β) ^ 2)
    (N := Fintype.card J) (D := Module.finrank ℝ E) (sq_nonneg _) (Nat.cast_nonneg _) (by exact_mod_cast hN)
  refine ⟨ν, pν, hν, min h₀ (1 / (η + 1)), by positivity, fun h h0 hh => ?_⟩
  have C := sm h h0 (hh.trans (min_le_left _ _))
  have n2 : h * η ≤ 1 := by
    have := hh.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  obtain ⟨μs, a1, a2, a3, -, -⟩ := ExplLowFull.low_gen (ν := ν) T hx (pot_grad p μ₀ b) (pot_nonneg p0 μ₀ b) H hN hν h0 γ0 C
  refine ⟨(cir_rate γ0 h0 p0 T.mM C.gap0).1, μs, a1, a2, a3, fun f hf => ?_⟩
  have r := NearLow.low_gen (ν := ν) Q H hN hν h0 γ0 C η0 (size_ok hβ hN hη) n2 a2 hf
  rwa [MinibatchInstances.tilt_const] at r

end RTS.NearEx
