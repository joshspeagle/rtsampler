import RTS.Adjusted.OffShell.BlockKdkDkdKdk

/-!
# Constants of the block and of random splittings (paper: `cor:block`, `tab:integrators`)

* `const_btraj`: a trajectory of `m + 1` blocks KDK, DKD, KDK of steps of size one, with one evaluation at every position. Each
  further block adds `(9/4, 5/2, 4)` to `(κ, κ_γ, n_ev)`, which is `(3/4, 5/6, 4/3)` per step.
* `mean_kap`, `mean_kgam`, `mean_nev`: steps that are DKD with probability `p` and KDK otherwise, independently, with one
  evaluation at every position. Each further step adds `(1 - 3p(1-p)/4, 1 - p/2 + p²/2, 1 + p(1-p))` in the mean.
* `kb_coin`: the constant of the noisy scheme is the increment of `κ`.
* `gauss_noisy_coin`: the bias on the Gaussian with noisy scores. For `p = 1/3` the clean part is `o(h²)` and the noise constant
  is `5/6` (`third`).
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace RTS.ShelConst

open Sampler FlowSteps AvgStep AvgSchemes
open AvgSource (kap sub)

/-! ### Blocks -/

/-- The sub-moves of a block with steps of size one, without its two end kicks. -/
noncomputable def bin : List (Sub × ℝ) :=
  [(.drift 1, 1), (.kick (1 / 2), 1), (.drift (1 / 2), 1), (.kick 1, 1), (.drift (1 / 2), 1), (.kick (1 / 2), 1), (.drift 1, 1)]

/-- `m + 1` blocks. The end kicks of neighbouring blocks are merged. -/
noncomputable def btraj (m : ℕ) : List (Sub × ℝ) :=
  (.kick (1 / 2), 1) :: (reps (bin ++ [(.kick 1, 1)]) m ++ (bin ++ [(.kick (1 / 2), 1)]))

/-- Without the merging this is KDK, DKD, KDK. -/
theorem btraj_zero : sub (btraj 0) = KDK 1 ++ DKD 1 ++ KDK 1 := by
  simp [btraj, reps, bin, sub, KDK, DKD]

theorem const_regrouped (m : ℕ) : kap (-(1 / 2)) (reps (bin ++ [(.kick 1, 1)]) m) = 9 / 4 * m ∧
    kgam (reps (bin ++ [(.kick 1, 1)]) m) = 5 / 2 * m ∧ nev (reps (bin ++ [(.kick 1, 1)]) m) = 4 * m ∧
    dsum (sub (reps (bin ++ [(.kick 1, 1)]) m)) = 3 * m ∧ ksum (sub (reps (bin ++ [(.kick 1, 1)]) m)) = 3 * m := by
  induction m with
  | zero => simp [reps, kap, kgam, nev, sub, dsum, ksum]
  | succ m ih =>
    obtain ⟨a, b, c, d, e⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [reps, kap_append, a, d, e]; simp [bin, kap]; ring
    · rw [reps, kgam_append, b]; simp [bin, kgam]; ring
    · rw [reps, nev_append, c]; simp [bin, nev]; ring
    · rw [reps, sub_append, dsum_append, d]; simp [bin, sub, dsum]; ring
    · rw [reps, sub_append, ksum_append, e]; simp [bin, sub, ksum]; ring

/-- **The constants of a trajectory of `m + 1` blocks**, which has `K = 3 (m + 1)` steps: `κ = 3 (K - 1)/4`,
`κ_γ = (5 K - 3)/6` and `(4 K + 3)/3` evaluations. -/
theorem const_btraj (m : ℕ) : kap 0 (btraj m) = 9 / 4 * (m + 1) - 3 / 4 ∧ kgam (btraj m) = 5 / 2 * (m + 1) - 1 / 2 ∧
    nev (btraj m) = 4 * (m + 1) + 1 ∧ dsum (sub (btraj m)) = 3 * (m + 1) ∧ ksum (sub (btraj m)) = 3 * (m + 1) := by
  obtain ⟨a, b, c, d, e⟩ := const_regrouped m
  have s : sub (btraj m) = .kick (1 / 2) :: (sub (reps (bin ++ [(.kick 1, 1)]) m) ++ sub (bin ++ [(.kick (1 / 2), 1)])) := by
    simp [btraj, sub]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [btraj, kap, kap_append, zero_sub, a, d, e]; simp [bin, kap]; ring
  · rw [btraj, kgam, kgam_append, b]; simp [bin, kgam]; ring
  · rw [btraj, nev, nev_append, c]; simp [bin, nev]; ring
  · rw [s, dsum, dsum_append, d]; simp [bin, sub, dsum]; ring
  · rw [s, ksum, ksum_append, e]; simp [bin, sub, ksum]; ring

/-! ### Independent choices -/

/-- The mean of a function of `m` independent coins that show `true` with probability `p`. -/
noncomputable def mean (p : ℝ) (f : List Bool → ℝ) : ℕ → ℝ
  | 0 => f []
  | m + 1 => p * mean p (fun l => f (true :: l)) m + (1 - p) * mean p (fun l => f (false :: l)) m

theorem mean_eq (p : ℝ) (f : List Bool → ℝ) (m : ℕ) :
    mean p f m = ∑ c : Fin m → Bool, (∏ i, if c i then p else 1 - p) * f (List.ofFn c) := by
  induction m generalizing f with
  | zero => simp [mean]
  | succ m ih =>
    rw [mean, ih, ih, ← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type]
    simp [Fin.consEquiv, List.ofFn_succ, Fin.prod_univ_succ, Finset.mul_sum, mul_assoc]

theorem mean_add (p : ℝ) (f : List Bool → ℝ) (a : ℝ) (m : ℕ) : mean p (fun l => a + f l) m = a + mean p f m := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih => rw [mean, mean, ih, ih]; ring

/-- The mean of `κ` over `m + 1` steps, and the same with an open half-kick before them. -/
theorem mean_kap (p : ℝ) (m : ℕ) :
    mean p (fun l => kap 0 (rword false l)) (m + 1) = (1 + 3 * p) / 4 + (1 - 3 / 4 * (p * (1 - p))) * m ∧
    mean p (fun l => kap (1 / 2) (rword true l)) (m + 1) = 3 / 4 + (1 - 3 / 4 * (p * (1 - p))) * m := by
  induction m with
  | zero =>
    simp only [mean, kap_step]
    simp only [rword, kap]
    constructor <;> norm_num <;> ring
  | succ m ih =>
    constructor
    · rw [mean]
      simp only [kap_step, mean_add]
      rw [ih.1, ih.2]; push_cast; ring
    · rw [mean]
      simp only [kap_step, mean_add]
      rw [ih.1, ih.2]; push_cast; ring

theorem mean_kgam (p : ℝ) (m : ℕ) :
    mean p (fun l => kgam (rword false l)) (m + 1) = (1 + p) / 2 + (1 - p / 2 + p ^ 2 / 2) * m ∧
    mean p (fun l => kgam (rword true l)) (m + 1) = 5 / 4 + (1 - p / 2 + p ^ 2 / 2) * m := by
  induction m with
  | zero =>
    simp only [mean, kgam_step]
    simp only [rword, kgam]
    constructor <;> norm_num <;> ring
  | succ m ih =>
    constructor
    · rw [mean]
      simp only [kgam_step, mean_add]
      rw [ih.1, ih.2]; push_cast; ring
    · rw [mean]
      simp only [kgam_step, mean_add]
      rw [ih.1, ih.2]; push_cast; ring

theorem mean_nev (p : ℝ) (m : ℕ) :
    mean p (fun l => (nev (rword false l) : ℝ)) (m + 1) = 2 - p + (1 + p * (1 - p)) * m ∧
    mean p (fun l => (nev (rword true l) : ℝ)) (m + 1) = 2 + (1 + p * (1 - p)) * m := by
  induction m with
  | zero =>
    simp only [mean, nev_step]
    simp only [rword, nev]
    constructor <;> norm_num <;> ring
  | succ m ih =>
    constructor
    · rw [mean]
      simp only [nev_step, mean_add]
      rw [ih.1, ih.2]; push_cast; ring
    · rw [mean]
      simp only [nev_step, mean_add]
      rw [ih.1, ih.2]; push_cast; ring

/-! ### The stationary law on the Gaussian -/

open Existence FlowMap ShadowThm ShadowDensity ShadowMain ShadowGauss BiasKernel BiasMain BiasTame
  BiasSource BiasRun BiasDrift BiasGauss MixtWord BiasPot BiasErgodic BiasHarris BiasAbstract MixtBias MixtLimit
open NmixWord NmixMerge NmixLocal NmixSum NmixChain NmixScheme NmixConst NmixCases
open ShadowWord (const_KDK)
open BiasNoise (Pot covL)
open GaussianStart (L0)

/-- The noise constant is `1 - 3p(1-p)/4`. -/
theorem kb_coin {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) : haveI := MixtBias.coin_prob p0 p1
    kb ra rT (MixtBias.coin p) = 1 - 3 / 4 * (p * (1 - p)) := by
  haveI := MixtBias.coin_prob p0 p1
  have h1 := (coin_true p0).1
  have h2 := (coin_true p0).2 p1
  rw [kb_eq _ stp_rdkd]
  simp only [Fintype.sum_bool, h1, h2, ra, rT, if_true, Bool.false_eq_true, if_false, cub_dkd, cub]
  ring

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [Nontrivial E]

/-- **DKD with probability `p` and KDK otherwise, with noisy scores.** On the Gaussian the clean part of the bias is
`(3 p - 1)/2` times that of DKD, and the noise constant is `1 - 3p(1-p)/4`. -/
theorem gauss_noisy_coin {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (hD : 3 ≤ Module.finrank ℝ E) {S Sg lam : ℝ} (S0 : 0 < S)
    (Sg0 : 0 ≤ Sg) (l0 : 0 < lam) :
    haveI := MixtBias.coin_prob p0 p1
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → ℝ → Measure E, ∃ a : E → ℝ,
      (∀ K ≥ K₀, ∀ σ, 0 ≤ σ → σ ≤ Sg → Erg (Xk (L0 : E → ℝ) ra rT S K σ (MixtBias.coin p)) (wt lam) C ρ M' (μ K σ) ∧
        ∀ g : E ≃ₗᵢ[ℝ] E, (μ K σ).map g = μ K σ) ∧ Pot (L0 : E → ℝ) S lam (src L0 (DKD 1) S) a ∧
      ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ σ, 0 ≤ σ → σ ≤ Sg → ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ y, f y ∂μ K σ - ∫ y, f y ∂stdGaussian E - (S / K) ^ 2 * ((3 * p - 1) / 2 * ∫ x, a x * f x ∂stdGaussian E +
          (cod E : ℝ)⁻¹ * σ ^ 2 / 12 * (1 - 3 / 4 * (p * (1 - p))) * covL L0 f)| ≤ ε * (S / K) ^ 2 := by
  haveI := MixtBias.coin_prob p0 p1
  obtain ⟨C, ρ, M', K₀, μ, a, h1, h2, h3, -⟩ := noisy_scheme (L := (L0 : E → ℝ)) (MixtBias.coin p) rot_L0 tame_L0 hD stp_rdkd S0 Sg0 l0
  have q1 := (coin_true p0).1
  have q2 := (coin_true p0).2 p1
  have e1 : src (L0 : E → ℝ) (fw (ra true) (rT true)) S = src L0 (DKD 1) S := funext fun x => src_rdkd L0 true S x
  have e2 : src (L0 : E → ℝ) (fw (ra false) (rT false)) S = src L0 (KDK 1) S := funext fun x => src_rdkd L0 false S x
  have b1 := h2 true
  have b2 := h2 false
  rw [e1] at b1
  rw [e2] at b2
  rw [kb_coin p0 p1] at h3
  have ek : a false = fun x => -(1 / 2) * a true x := by
    refine same rot_L0 tame_L0 hD S0 l0 b2 ⟨continuous_const.mul b1.cont, ?_, fun x => ?_, ?_⟩
    · obtain ⟨A, hA⟩ := b1.bd
      refine ⟨1 / 2 * A, fun x => ?_⟩
      rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mul_assoc]
      exact mul_le_mul_of_nonneg_left (hA x) (by norm_num)
    · rw [integral_const_mul, src_gauss (KDK 1), const_KDK.2, ← b1.eq x]; ring
    · rw [integral_const_mul, b1.mean, mul_zero]
  refine ⟨C, ρ, M', K₀, μ, a true, h1, b1, fun ε ε0 => ?_⟩
  obtain ⟨K₁, H⟩ := h3 ε ε0
  refine ⟨K₁, fun K hK σ σ0 σ1 f mf hf => ?_⟩
  have r := H K hK σ σ0 σ1 f mf hf
  rw [Fintype.sum_bool, q1, q2, pos_L0] at r
  have e : p * ∫ x, a true x * f x ∂stdGaussian E + (1 - p) * ∫ x, a false x * f x ∂stdGaussian E =
      (3 * p - 1) / 2 * ∫ x, a true x * f x ∂stdGaussian E := by
    rw [ek]
    simp only [mul_assoc]
    rw [integral_const_mul]; ring
  rwa [e] at r

/-- **DKD with probability `1/3` and KDK with probability `2/3`.** The clean part of the bias is `o(h²)`, and the noise
constant is `5/6`. -/
theorem third (hD : 3 ≤ Module.finrank ℝ E) {S Sg lam : ℝ} (S0 : 0 < S) (Sg0 : 0 ≤ Sg) (l0 : 0 < lam) :
    haveI := MixtBias.coin_prob (p := 1 / 3) (by norm_num) (by norm_num)
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → ℝ → Measure E,
      (∀ K ≥ K₀, ∀ σ, 0 ≤ σ → σ ≤ Sg → Erg (Xk (L0 : E → ℝ) ra rT S K σ (MixtBias.coin (1 / 3))) (wt lam) C ρ M' (μ K σ) ∧
        ∀ g : E ≃ₗᵢ[ℝ] E, (μ K σ).map g = μ K σ) ∧
      ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ σ, 0 ≤ σ → σ ≤ Sg → ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ y, f y ∂μ K σ - ∫ y, f y ∂stdGaussian E -
          (S / K) ^ 2 * ((cod E : ℝ)⁻¹ * σ ^ 2 / 12 * (5 / 6) * covL L0 f)| ≤ ε * (S / K) ^ 2 := by
  haveI := MixtBias.coin_prob (p := 1 / 3) (by norm_num) (by norm_num)
  obtain ⟨C, ρ, M', K₀, μ, a, h1, -, h3⟩ := gauss_noisy_coin (E := E) (p := 1 / 3) (by norm_num) (by norm_num) hD S0 Sg0 l0
  refine ⟨C, ρ, M', K₀, μ, h1, fun ε ε0 => ?_⟩
  obtain ⟨K₁, H⟩ := h3 ε ε0
  refine ⟨K₁, fun K hK σ σ0 σ1 f mf hf => ?_⟩
  have r := H K hK σ σ0 σ1 f mf hf
  rwa [show (3 * (1 / 3 : ℝ) - 1) / 2 = 0 by norm_num, zero_mul, zero_add,
    show (1 : ℝ) - 3 / 4 * (1 / 3 * (1 - 1 / 3)) = 5 / 6 by norm_num] at r

/-- The increments per step at `p = 1/3`: `κ`, `κ_γ` and the number of evaluations. -/
theorem third_const : (1 : ℝ) - 3 / 4 * (1 / 3 * (1 - 1 / 3)) = 5 / 6 ∧ (1 : ℝ) - 1 / 3 / 2 + (1 / 3) ^ 2 / 2 = 8 / 9 ∧
    (1 : ℝ) + 1 / 3 * (1 - 1 / 3) = 11 / 9 := by norm_num

end RTS.ShelConst
