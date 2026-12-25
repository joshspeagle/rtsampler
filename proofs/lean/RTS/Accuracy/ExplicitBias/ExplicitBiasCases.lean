import RTS.Accuracy.ExplicitBias.ExplicitBiasLogistic
import RTS.Accuracy.ExplicitBias.ExplicitBiasSharp
import RTS.Accuracy.ExplicitBias.StepsForAccuracy

/-!
# The bias at a given step in concrete cases (paper: `thm:explicit-bias`, parts (i) and (ii))

`NearEx.logistic` and `NearEx.logistic_low` apply part (i) in the third and in the last setting. Here are the second and the fourth setting, and
part (ii) in all of them. `additive_run` and `low_run` hold for every target of the theorem and for all errors with mean zero that do not depend on the
position. `logistic_run` and `logistic_low_run` are for logistic regression. In `plane` the target is a normal law and the errors are `u` and `-u`.
-/

open Finset Real MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.RvCInst

open AlgoTwo BatchVar RateTarget RateCut RateBatch RateAlgo RateGeneral RandomStep RefreshExpansion ExplCircle ExplNum RateExample ExplLowAlgo ExplLowFull
  ExplLowEx NearAvg

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] [Nonempty ι]
  [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))]
variable {U : E → ℝ} {s : E → E} {Ds : E → E →L[ℝ] E} {m M M₃ γ : ℝ} {x₀ : E}

theorem from_nat {P : ℕ → Prop} {X : ℝ} (h : ∀ k : ℕ, X ≤ k → P k) : ∃ k₀ : ℕ, ∀ k ≥ k₀, P k := by
  obtain ⟨k₀, hk⟩ := exists_nat_ge X
  exact ⟨k₀, fun k hk' => h k (hk.trans (by exact_mod_cast hk'))⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] [DecidableEq J]
  [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))] in
/-- The size of bounded errors for uniform draws. -/
theorem size_add {ζ : ι → E} {B η : ℝ} (hB : ∀ i, ‖ζ i‖ ≤ B) (hN : 2 ≤ Fintype.card J)
    (hη : η ^ 2 = B ^ 2 / (2 * (Fintype.card J - 1))) :
    ∑ i, (Fintype.card ι : ℝ)⁻¹ * ‖ζ i‖ ^ 4 ≤ (2 * (Fintype.card J - 1) * η ^ 2) ^ 2 := by
  have N2 : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hN
  have n1 : (Fintype.card J : ℝ) - 1 ≠ 0 := by linarith
  have e : (2 * ((Fintype.card J : ℝ) - 1) * η ^ 2) ^ 2 = B ^ 4 := by rw [hη]; field_simp
  rw [e]
  calc _ ≤ ∑ _i : ι, (Fintype.card ι : ℝ)⁻¹ * B ^ 4 :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hB i) 4) (by positivity)
    _ = _ := by rw [← sum_mul, unif_sum, one_mul]

/-- **The second setting, parts (i) and (ii).** -/
theorem additive_run (Q : Pot U s Ds m M M₃ x₀) (hγ : 5 * √M < γ) (ζ : ι → E) (m0 : ∑ i, (Fintype.card ι : ℝ)⁻¹ • ζ i = 0)
    (hN : 2 ≤ Fintype.card J) : ∃ ν : Measure ((J → ι) × (J → ι)), IsProbabilityMeasure ν ∧ ∃ C : ℝ, ∃ h₀ > 0, ∀ h, 0 < h → h ≤ h₀ →
      ∃ μs : Measure (E × E), IsProbabilityMeasure μs ∧ Pa ν s (fun i _ => ζ i) h γ ∘ₘ μs = μs ∧
        (∀ f : E → ℝ, (∀ x y, |f x - f y| ≤ ‖x - y‖) → |∫ q, f q.1 ∂μs - ∫ x, f x ∂volume.tilted fun x => -U x| ≤ h ^ 2 / m * C) ∧
        ∀ ε : ℝ, 0 < ε → h ^ 2 / m * C ≤ ε / 2 → ∀ x v : E, ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ f : E → ℝ, (∀ x y, |f x - f y| ≤ ‖x - y‖) →
          |∫ q, f q.1 ∂(Pa ν s (fun i _ => ζ i) h γ ^ k) (x, v) - ∫ x, f x ∂volume.tilted fun x => -U x| ≤ ε := by
  have T := Q.T
  have γ0 : 0 < γ := lt_of_le_of_lt (by positivity) hγ
  have w0 : ∀ _ : ι, 0 ≤ (Fintype.card ι : ℝ)⁻¹ := fun _ => by positivity
  have w1 : ∑ _j : ι, (Fintype.card ι : ℝ)⁻¹ = 1 := unif_sum
  have N2 : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hN
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ i, ‖ζ i‖ ≤ B := ⟨∑ i, ‖ζ i‖, fun i => single_le_sum (f := fun i => ‖ζ i‖) (fun i _ => norm_nonneg _) (mem_univ i)⟩
  obtain ⟨η, hη⟩ : ∃ η, η = √(B ^ 2 / (2 * ((Fintype.card J : ℝ) - 1))) := ⟨_, rfl⟩
  have η0 : 0 ≤ η := by rw [hη]; exact sqrt_nonneg _
  have η2 : η ^ 2 = B ^ 2 / (2 * ((Fintype.card J : ℝ) - 1)) := by
    rw [hη, sq_sqrt (div_nonneg (sq_nonneg _) (by linarith))]
  obtain ⟨ν, pν, hν⟩ := CutSharp.law_batch (Ω := (J → ι) × (J → ι)) (fun a => mul_nonneg (pr_nonneg w0 a.1) (pr_nonneg w0 a.2))
    (halves (J := J) (ξ := fun j (_ : E) => ζ j) w0 w1 (fun _ => m0) hN 0 |>.pair (ω := 3 / 2) (by norm_num)).p1
  obtain ⟨h₁, h10, sm⟩ := small_all T.m0 T.M0 hγ 0 0 (B ^ 2) (N := Fintype.card J) (D := Module.finrank ℝ E) (Nat.cast_nonneg _) N2
  refine ⟨ν, pν, 10 * (γ * M * √(Module.finrank ℝ E)) + 36 * (M₃ * Module.finrank ℝ E) + 54 * (η ^ 2 * √(M * Module.finrank ℝ E)) + 1260 * η ^ 3,
    min h₁ (min (γ / (B ^ 2 + 1)) (1 / (η + 1))), by positivity, fun h h0 hh => ?_⟩
  have geo := (sm h h0 (hh.trans (min_le_left _ _))).geo
  have n1 : h * B ^ 2 / (2 * Fintype.card J) ≤ γ := by
    have := hh.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at this
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have n2 : h * η ≤ 1 := by
    have := hh.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hS := cov_le w0 w1 hB
  obtain ⟨μs, a1, a2, -, -, -⟩ := mixing_additive (ν := ν) T Q.zero w0 w1 m0 hN hν h0 γ0 geo hS rfl (sq_nonneg B) rfl
  have b := fun (f : E → ℝ) (hf : ∀ x y, |f x - f y| ≤ ‖x - y‖) =>
    NearAdd.additive (ν := ν) Q w0 w1 m0 hN hν h0 γ0 geo hS (sq_nonneg B) n1 η0 (size_add hB hN η2) n2 a2 hf
  refine ⟨μs, a1, a2, b, fun ε ε0 hε x v => ?_⟩
  have r := fun (k : ℕ) hk (f : E → ℝ) (hf : ∀ x y, |f x - f y| ≤ ‖x - y‖) => NearSteps.steps (ν := ν) Q w0 w1 m0 hN hν h0 γ0 geo hS (sq_nonneg B)
    rfl rfl n1 a2 ε0 (fun f hf => (b f hf).trans hε) x v (k := k) hk hf
  exact from_nat r

/-- **The fourth setting, parts (i) and (ii).** -/
theorem low_run (Q : Pot U s Ds m M M₃ x₀) (γ0 : 0 < γ) (hγ : √M - √m < γ) (ζ : ι → E) (m0 : ∑ i, (Fintype.card ι : ℝ)⁻¹ • ζ i = 0)
    (hN : 2 ≤ Fintype.card J) : ∃ ν : Measure ((J → ι) × (J → ι)), IsProbabilityMeasure ν ∧ ∃ C : ℝ, ∃ h₀ > 0, ∀ h, 0 < h → h ≤ h₀ →
      0 < rat γ h m M ∧ ∃ μs : Measure (E × E), IsProbabilityMeasure μs ∧ Pa ν s (fun i _ => ζ i) h γ ∘ₘ μs = μs ∧
        (∀ f : E → ℝ, (∀ x y, |f x - f y| ≤ ‖x - y‖) →
          |∫ q, f q.1 ∂μs - ∫ x, f x ∂volume.tilted fun x => -U x| ≤ h ^ 3 / (γ * rat γ h m M) * C) ∧
        ∀ ε : ℝ, 0 < ε → h ^ 3 / (γ * rat γ h m M) * C ≤ ε / 2 → ∀ x v : E, ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ f : E → ℝ, (∀ x y, |f x - f y| ≤ ‖x - y‖) →
          |∫ q, f q.1 ∂(Pa ν s (fun i _ => ζ i) h γ ^ k) (x, v) - ∫ x, f x ∂volume.tilted fun x => -U x| ≤ ε := by
  have T := Q.T
  have w0 : ∀ _ : ι, 0 ≤ (Fintype.card ι : ℝ)⁻¹ := fun _ => by positivity
  have w1 : ∑ _j : ι, (Fintype.card ι : ℝ)⁻¹ = 1 := unif_sum
  have N2 : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hN
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ i, ‖ζ i‖ ≤ B := ⟨∑ i, ‖ζ i‖, fun i => single_le_sum (f := fun i => ‖ζ i‖) (fun i _ => norm_nonneg _) (mem_univ i)⟩
  obtain ⟨η, hη⟩ : ∃ η, η = √(B ^ 2 / (2 * ((Fintype.card J : ℝ) - 1))) := ⟨_, rfl⟩
  have η0 : 0 ≤ η := by rw [hη]; exact sqrt_nonneg _
  have η2 : η ^ 2 = B ^ 2 / (2 * ((Fintype.card J : ℝ) - 1)) := by
    rw [hη, sq_sqrt (div_nonneg (sq_nonneg _) (by linarith))]
  obtain ⟨ν, pν, hν⟩ := CutSharp.law_batch (Ω := (J → ι) × (J → ι)) (fun a => mul_nonneg (pr_nonneg w0 a.1) (pr_nonneg w0 a.2))
    (halves (J := J) (ξ := fun j (_ : E) => ζ j) w0 w1 (fun _ => m0) hN 0 |>.pair (ω := 3 / 2) (by norm_num)).p1
  obtain ⟨h₁, h10, sm⟩ := smallL_all T.m0 T.mM γ0 hγ 0 0 (S2 := B ^ 2) (N := Fintype.card J) (D := Module.finrank ℝ E) (sq_nonneg _)
    (Nat.cast_nonneg _) N2
  refine ⟨ν, pν, 4 * (γ * M * √(Module.finrank ℝ E)) + 18 * (M * √(M * Module.finrank ℝ E)) + 21 * (M₃ * Module.finrank ℝ E) +
    31 * (η ^ 2 * √(M * Module.finrank ℝ E)) + 720 * η ^ 3, min h₁ (1 / (η + 1)), by positivity, fun h h0 hh => ?_⟩
  have C := sm h h0 (hh.trans (min_le_left _ _))
  have n2 : h * η ≤ 1 := by
    have := hh.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hS := cov_le w0 w1 hB
  obtain ⟨μs, a1, a2, -, -, -, -⟩ := low_add (ν := ν) T Q.zero w0 w1 m0 hN hν h0 γ0 C.gap0 C.g1 C.g2 hS (sq_nonneg B) C.cov
  have b := fun (f : E → ℝ) (hf : ∀ x y, |f x - f y| ≤ ‖x - y‖) =>
    NearLow.low (ν := ν) Q w0 w1 m0 hN hν h0 γ0 C.gap0 C.g1 C.g2 hS (sq_nonneg B) C.cov η0 (size_add hB hN η2) n2 a2 hf
  refine ⟨(cir_rate γ0 h0 T.m0 T.mM C.gap0).1, μs, a1, a2, b, fun ε ε0 hε x v => ?_⟩
  have r := fun (k : ℕ) hk (f : E → ℝ) (hf : ∀ x y, |f x - f y| ≤ ‖x - y‖) => NearSteps.steps_low (ν := ν) Q w0 w1 m0 hN hν h0 γ0 C.gap0 C.g1 C.g2 hS
    (sq_nonneg B) C.cov a2 ε0 (fun f hf => (b f hf).trans hε) x v (k := k) hk hf
  exact from_nat r

/-- **Logistic regression, third setting, parts (i) and (ii).** -/
theorem logistic_run {p Λ β : ℝ} (p0 : 0 < p) (μ₀ : E) (b : ι → E) (hβ : ∀ i, ‖b i‖ ≤ β) (hΛ : ∀ v, ∑ i, ⟪b i, v⟫ ^ 2 ≤ Λ * ‖v‖ ^ 2) (Λ0 : 0 ≤ Λ)
    (hN : 2 ≤ Fintype.card J) (hγ : 5 * √(p + Λ / 4) < γ) : ∃ ν : Measure ((J → ι) × (J → ι)), IsProbabilityMeasure ν ∧ ∃ C : ℝ, ∃ h₀ > 0,
      ∀ h, 0 < h → h ≤ h₀ → ∃ μs : Measure (E × E), IsProbabilityMeasure μs ∧ Pa ν (scr p μ₀ b) (err b) h γ ∘ₘ μs = μs ∧
        (∀ f : E → ℝ, (∀ x y, |f x - f y| ≤ ‖x - y‖) → |∫ q, f q.1 ∂μs - ∫ x, f x ∂volume.tilted fun x => -pot p μ₀ b x| ≤ h ^ 2 / p * C) ∧
        ∀ ε : ℝ, 0 < ε → h ^ 2 / p * C ≤ ε / 2 → ∀ x v : E, ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ f : E → ℝ, (∀ x y, |f x - f y| ≤ ‖x - y‖) →
          |∫ q, f q.1 ∂(Pa ν (scr p μ₀ b) (err b) h γ ^ k) (x, v) - ∫ x, f x ∂volume.tilted fun x => -pot p μ₀ b x| ≤ ε := by
  have T := tgt p0 μ₀ b hΛ Λ0
  have H := err_ok hβ
  have β0 : 0 ≤ β := by obtain ⟨i⟩ := ‹Nonempty ι›; exact (norm_nonneg _).trans (hβ i)
  have N2 : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hN
  obtain ⟨η, hη⟩ : ∃ η, η = √(2 * (Fintype.card ι * β) ^ 2 / ((Fintype.card J : ℝ) - 1)) := ⟨_, rfl⟩
  have η0 : 0 ≤ η := by rw [hη]; exact sqrt_nonneg _
  have η2 : η ^ 2 = 2 * (Fintype.card ι * β) ^ 2 / ((Fintype.card J : ℝ) - 1) := by
    rw [hη, sq_sqrt (div_nonneg (by positivity) (by linarith))]
  obtain ⟨ν, pν, hν⟩ := CutSharp.law_batch (fun a => mul_nonneg (pr_nonneg H.w0 a.1) (pr_nonneg H.w0 a.2))
    (halves (J := J) H.w0 H.w1 H.mean hN 0 |>.pair (ω := 3 / 2) (by norm_num)).p1
  have γ0 : 0 < γ := lt_of_le_of_lt (by positivity) hγ
  obtain ⟨x₀, hx⟩ := RTS.RateKernel.zero_exists T
  have Q := NearEx.pot_ok p0 μ₀ b hβ β0 hΛ Λ0 hx
  obtain ⟨h₁, h10, sm⟩ := small_all p0 T.M0 hγ (2 * Fintype.card ι * β) (Fintype.card ι * β ^ 2 / 2) ((2 * Fintype.card ι * β) ^ 2)
    (N := Fintype.card J) (D := Module.finrank ℝ E) (Nat.cast_nonneg _) N2
  refine ⟨ν, pν, 8 * (γ * (p + Λ / 4) * √(Module.finrank ℝ E)) + 29 * (Λ * β / 10 * Module.finrank ℝ E) +
    43 * (η ^ 2 * √((p + Λ / 4) * Module.finrank ℝ E)) +
    15 * (Fintype.card ι * β ^ 2 / 2 / √(2 * Fintype.card J) * √((p + Λ / 4) * Module.finrank ℝ E)) + 1000 * η ^ 3,
    min h₁ (1 / (η + 1)), by positivity, fun h h0 hh => ?_⟩
  have C := sm h h0 (hh.trans (min_le_left _ _))
  have n2 : h * η ≤ 1 := by
    have := hh.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  obtain ⟨μs, a1, a2, -, -, -⟩ := mixing_general (ν := ν) T hx (pot_grad p μ₀ b) (pot_nonneg p0 μ₀ b) H hN hν h0 γ0 C rfl
  have g := fun (f : E → ℝ) (hf : ∀ x y, |f x - f y| ≤ ‖x - y‖) =>
    NearWtd.general (ν := ν) Q H hN hν h0 γ0 C η0 (NearEx.size_ok hβ hN η2) n2 a2 hf
  refine ⟨μs, a1, a2, fun f hf => by have r := g f hf; rwa [MinibatchInstances.tilt_const] at r, fun ε ε0 hε x v => ?_⟩
  have r := fun (k : ℕ) hk (f : E → ℝ) (hf : ∀ x y, |f x - f y| ≤ ‖x - y‖) => NearSteps.steps_gen (ν := ν) Q H hN hν h0 γ0 C rfl a2 ε0
    (fun f hf => (g f hf).trans hε) x v rfl (k := k) hk hf
  rw [MinibatchInstances.tilt_const] at r
  exact from_nat r

/-- **Logistic regression, last setting, parts (i) and (ii).** -/
theorem logistic_low_run {p Λ β : ℝ} (p0 : 0 < p) (μ₀ : E) (b : ι → E) (hβ : ∀ i, ‖b i‖ ≤ β) (hΛ : ∀ v, ∑ i, ⟪b i, v⟫ ^ 2 ≤ Λ * ‖v‖ ^ 2)
    (Λ0 : 0 ≤ Λ) (hN : 2 ≤ Fintype.card J) (γ0 : 0 < γ) (hγ : √(p + Λ / 4) - √p < γ) : ∃ ν : Measure ((J → ι) × (J → ι)), IsProbabilityMeasure ν ∧
      ∃ C : ℝ, ∃ h₀ > 0, ∀ h, 0 < h → h ≤ h₀ → 0 < rat γ h p (p + Λ / 4) ∧ ∃ μs : Measure (E × E), IsProbabilityMeasure μs ∧
        Pa ν (scr p μ₀ b) (err b) h γ ∘ₘ μs = μs ∧
        (∀ f : E → ℝ, (∀ x y, |f x - f y| ≤ ‖x - y‖) →
          |∫ q, f q.1 ∂μs - ∫ x, f x ∂volume.tilted fun x => -pot p μ₀ b x| ≤ h ^ 3 / (γ * rat γ h p (p + Λ / 4)) * C) ∧
        ∀ ε : ℝ, 0 < ε → h ^ 3 / (γ * rat γ h p (p + Λ / 4)) * C ≤ ε / 2 → ∀ x v : E, ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ f : E → ℝ,
          (∀ x y, |f x - f y| ≤ ‖x - y‖) →
          |∫ q, f q.1 ∂(Pa ν (scr p μ₀ b) (err b) h γ ^ k) (x, v) - ∫ x, f x ∂volume.tilted fun x => -pot p μ₀ b x| ≤ ε := by
  have T := tgt p0 μ₀ b hΛ Λ0
  have H := err_ok hβ
  have β0 : 0 ≤ β := by obtain ⟨i⟩ := ‹Nonempty ι›; exact (norm_nonneg _).trans (hβ i)
  have N2 : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hN
  obtain ⟨η, hη⟩ : ∃ η, η = √(2 * (Fintype.card ι * β) ^ 2 / ((Fintype.card J : ℝ) - 1)) := ⟨_, rfl⟩
  have η0 : 0 ≤ η := by rw [hη]; exact sqrt_nonneg _
  have η2 : η ^ 2 = 2 * (Fintype.card ι * β) ^ 2 / ((Fintype.card J : ℝ) - 1) := by
    rw [hη, sq_sqrt (div_nonneg (by positivity) (by linarith))]
  obtain ⟨ν, pν, hν⟩ := CutSharp.law_batch (fun a => mul_nonneg (pr_nonneg H.w0 a.1) (pr_nonneg H.w0 a.2))
    (halves (J := J) H.w0 H.w1 H.mean hN 0 |>.pair (ω := 3 / 2) (by norm_num)).p1
  obtain ⟨x₀, hx⟩ := RTS.RateKernel.zero_exists T
  have Q := NearEx.pot_ok p0 μ₀ b hβ β0 hΛ Λ0 hx
  obtain ⟨h₁, h10, sm⟩ := smallL_all p0 T.mM γ0 hγ (2 * Fintype.card ι * β) (Fintype.card ι * β ^ 2 / 2) (S2 := (2 * Fintype.card ι * β) ^ 2)
    (N := Fintype.card J) (D := Module.finrank ℝ E) (sq_nonneg _) (Nat.cast_nonneg _) N2
  refine ⟨ν, pν, 14 * (γ * (p + Λ / 4) * √(Module.finrank ℝ E)) + 59 * ((p + Λ / 4) * √((p + Λ / 4) * Module.finrank ℝ E)) +
    70 * (Λ * β / 10 * Module.finrank ℝ E) + 105 * (η ^ 2 * √((p + Λ / 4) * Module.finrank ℝ E)) +
    35 * (Fintype.card ι * β ^ 2 / 2 / √(2 * Fintype.card J) * √((p + Λ / 4) * Module.finrank ℝ E)) + 2450 * η ^ 3,
    min h₁ (1 / (η + 1)), by positivity, fun h h0 hh => ?_⟩
  have C := sm h h0 (hh.trans (min_le_left _ _))
  have n2 : h * η ≤ 1 := by
    have := hh.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  obtain ⟨μs, a1, a2, -, -, -⟩ := ExplLowFull.low_gen (ν := ν) T hx (pot_grad p μ₀ b) (pot_nonneg p0 μ₀ b) H hN hν h0 γ0 C
  have g := fun (f : E → ℝ) (hf : ∀ x y, |f x - f y| ≤ ‖x - y‖) =>
    NearLow.low_gen (ν := ν) Q H hN hν h0 γ0 C η0 (NearEx.size_ok hβ hN η2) n2 a2 hf
  refine ⟨(cir_rate γ0 h0 p0 T.mM C.gap0).1, μs, a1, a2, fun f hf => by have r := g f hf; rwa [MinibatchInstances.tilt_const] at r,
    fun ε ε0 hε x v => ?_⟩
  have r := fun (k : ℕ) hk (f : E → ℝ) (hf : ∀ x y, |f x - f y| ≤ ‖x - y‖) => NearSteps.steps_low_gen (ν := ν) Q H hN hν h0 γ0 C a2 ε0
    (fun f hf => (g f hf).trans hε) x v rfl (k := k) hk hf
  rw [MinibatchInstances.tilt_const] at r
  exact from_nat r

/-- **One concrete case of the second and of the fourth setting.** The target is the standard normal law on a space of any dimension, the errors of
the scores are `u` and `-u` with probability one half each, a batch has four draws, and the friction is `6` or `1 / 10`. -/
theorem plane (u : E) : (∑ b : Bool, (Fintype.card Bool : ℝ)⁻¹ • (if b then u else -u) = 0) ∧
    (∃ ν : Measure ((Fin 2 → Bool) × (Fin 2 → Bool)), IsProbabilityMeasure ν ∧ ∃ C : ℝ, ∃ h₀ > 0, ∀ h, 0 < h → h ≤ h₀ →
      ∃ μs : Measure (E × E), IsProbabilityMeasure μs ∧ Pa ν (fun x => -x) (fun (b : Bool) _ => if b then u else -u) h 6 ∘ₘ μs = μs ∧
        ∀ f : E → ℝ, (∀ x y, |f x - f y| ≤ ‖x - y‖) → |∫ q, f q.1 ∂μs - ∫ x, f x ∂stdGaussian E| ≤ h ^ 2 * C) ∧
    ∃ ν : Measure ((Fin 2 → Bool) × (Fin 2 → Bool)), IsProbabilityMeasure ν ∧ ∃ C : ℝ, ∃ h₀ > 0, ∀ h, 0 < h → h ≤ h₀ →
      0 < rat (1 / 10) h 1 1 ∧ ∃ μs : Measure (E × E), IsProbabilityMeasure μs ∧
        Pa ν (fun x => -x) (fun (b : Bool) _ => if b then u else -u) h (1 / 10) ∘ₘ μs = μs ∧
        ∀ f : E → ℝ, (∀ x y, |f x - f y| ≤ ‖x - y‖) →
          |∫ q, f q.1 ∂μs - ∫ x, f x ∂stdGaussian E| ≤ h ^ 3 / (1 / 10 * rat (1 / 10) h 1 1) * C := by
  have z : ∑ b : Bool, (Fintype.card Bool : ℝ)⁻¹ • (if b then u else -u) = 0 := by simp
  have Q := NearSharp.quad (E := E) one_pos
  have e1 : (fun x : E => -((1 : ℝ) • x)) = fun x => -x := by simp
  have e2 : (volume.tilted fun x : E => -(1 * ‖x‖ ^ 2 / 2)) = stdGaussian E := by
    rw [← HypoGrad.gauss_law]; simp only [one_mul]
  have J2 : 2 ≤ Fintype.card (Fin 2) := by simp
  obtain ⟨ν, p1, C, h₀, h1, a⟩ := additive_run (J := Fin 2) (γ := 6) Q (by rw [Real.sqrt_one]; norm_num) (fun b : Bool => if b then u else -u) z J2
  obtain ⟨ν', p1', C', h₀', h1', a'⟩ := low_run (J := Fin 2) (γ := 1 / 10) Q (by norm_num) (by rw [Real.sqrt_one]; norm_num)
    (fun b : Bool => if b then u else -u) z J2
  rw [e1, e2] at a a'
  refine ⟨z, ⟨ν, p1, C, h₀, h1, fun h h0 hh => ?_⟩, ⟨ν', p1', C', h₀', h1', fun h h0 hh => ?_⟩⟩
  · obtain ⟨μs, b1, b2, b3, -⟩ := a h h0 hh
    exact ⟨μs, b1, b2, fun f hf => by simpa using b3 f hf⟩
  · obtain ⟨r, μs, b1, b2, b3, -⟩ := a' h h0 hh
    exact ⟨r, μs, b1, b2, b3⟩

end RTS.RvCInst
