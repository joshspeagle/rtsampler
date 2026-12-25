import RTS.Bias.RandomLength.MixedSchemeEnergy
import RTS.Bias.NoisyChain.NoiseTempers
import RTS.Bias.SmallArcs.SmallArcBias

/-!
# The bias of a chain that draws a scheme for every step (paper: `prop:random-scheme`)

* `radial_mix`: for a radial target in dimension `D ≥ 3` let every step use the scheme `l j` with probability `P {j}`,
  independently of everything else, with a full refresh after every trajectory. For all large `K` the chain has exactly one
  stationary law `μ_K`, the convergence is geometric with constants that do not depend on `K`, and `μ_K f = π f + h² ∑ P {j}
  ∫ a_j f dπ + o(h²)` uniformly over the measurable `f` with `|f| ≤ e^{λ|x|}`, where `a_j` is the function of
  `thm:gauss-clean` for the scheme `l j`.
* `radial_coin`, `gauss_coin`: DKD with probability `p` and KDK with probability `1 - p`. On the Gaussian the coefficient is
  `(3p - 1)/2` times that of DKD at every `S > 0`, which is `1/4` for a fair coin (`rdkd`).
* `rdkd_second`: the biases of `E|x|²/D` of the two chains, divided by `h²`, converge to `β` and `β/4`.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal

namespace RTS.MixtBias

open FlowSteps hiding Pot
open Sampler FlowMap ShadowThm ShadowDensity ShadowWord ShadowGauss BiasHarris BiasAbstract BiasKernel BiasLimit BiasMain
  BiasTame BiasSource BiasErgodic BiasPot BiasClean BiasDrift BiasGauss BiasExp GaussianStart MixtWord MixtErg MixtLimit
open BiasNoise (Pot)

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {J : Type} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J] {L : E → ℝ} {l : J → List Sub} {m b M Γ γ : ℝ}

section general

variable [Nontrivial E] (P : Measure J) [IsProbabilityMeasure P]

/-- A solution is integrable against every test function. -/
theorem pot_int (h : Tame L m b M Γ γ) {S lam : ℝ} {q a : E → ℝ} (ha : Pot L S lam q a) {f : E → ℝ} (mf : Measurable f)
    (hf : ∀ x, |f x| ≤ wt lam x) :
    Integrable a (pos L) ∧ Integrable (fun x => a x * f x) (pos L) := by
  obtain ⟨A, hA⟩ := ha.bd
  have A0 : 0 ≤ A := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hA 0)) (wt_pos _ _)
  refine ⟨((wt_int h lam).const_mul A).mono' ha.cont.aestronglyMeasurable (.of_forall hA), ?_⟩
  refine ((h.expint (2 * lam)).const_mul A).mono' (ha.cont.measurable.mul mf).aestronglyMeasurable (.of_forall fun x => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  calc |a x| * |f x| ≤ (A * wt lam x) * wt lam x := mul_le_mul (hA x) (hf x) (abs_nonneg _) (mul_nonneg A0 (wt_pos _ _).le)
    _ = A * exp (2 * lam * ‖x‖) := by rw [mul_assoc]; simp only [wt]; rw [← exp_add]; congr 2; ring

/-- The mean of the solutions solves the equation with the mean of the sources. -/
theorem pot_mean (h : Tame L m b M Γ γ) {S lam : ℝ} (l0 : 0 < lam) {q a : J → E → ℝ} (ha : ∀ j, Pot L S lam (q j) (a j)) :
    Pot L S lam (fun x => ∑ j, P.real {j} * q j x) fun x => ∑ j, P.real {j} * a j x := by
  choose A hA using fun j => (ha j).bd
  refine ⟨continuous_finsetSum _ fun j _ => continuous_const.mul (ha j).cont, ⟨∑ j, P.real {j} * A j, fun x => ?_⟩,
      fun x => ?_, ?_⟩
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [abs_mul, abs_of_nonneg measureReal_nonneg, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hA j x) measureReal_nonneg
  · have mm : Measurable fun x => ∑ j, P.real {j} * a j x :=
        (continuous_finsetSum _ fun j _ => continuous_const.mul (ha j).cont).measurable
    have c : ∀ j, Continuous fun u : Dir E => a j (fl L S (x, u)).1 := fun j =>
      (ha j).cont.comp (continuous_fst.comp ((cont_fl h S).comp (Continuous.prodMk_right x)))
    have i : ∀ j, Integrable (fun u : Dir E => a j (fl L S (x, u)).1) (unif E) := fun j => by
      obtain ⟨N, hN⟩ := (isCompact_univ (X := Dir E)).exists_bound_of_continuousOn (c j).continuousOn
      exact Integrable.of_bound (c j).aestronglyMeasurable N (.of_forall fun u => hN u (mem_univ u))
    rw [int_Pk h S mm x, integral_finsetSum _ fun j _ => (i j).const_mul _, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, ← mul_sub, ← int_Pk h S (ha j).cont.measurable x, (ha j).eq x]
  · have i : ∀ j, Integrable (a j) (pos L) :=
        fun j => (pot_int h (ha j) measurable_const (f := fun _ => 0) (fun x => by simpa using (wt_pos lam x).le)).1
    rw [integral_finsetSum _ fun j _ => (i j).const_mul _]
    exact Finset.sum_eq_zero fun j _ => by rw [integral_const_mul, (ha j).mean, mul_zero]

/-- The leading bias of the stationary law, uniformly over all test functions with the weight. -/
theorem bias_mix (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (hl : ∀ j, Scheme L (l j)) {S lam : ℝ} (S0 : 0 < S)
    (l0 : 0 < lam)
    {q₁ K₂ C₁ ρ₁ M₁ : ℝ} {μ : ℕ → Measure E} (hdr : ∀ᶠ K : ℕ in atTop, Drift (Mk L l P S K) (wt lam) q₁ K₂)
    (herg : ∀ᶠ K : ℕ in atTop, Erg (Mk L l P S K) (wt lam) C₁ ρ₁ M₁ (μ K)) {a : J → E → ℝ}
        (ha : ∀ j, Pot L S lam (src L (l j) S) (a j)) {ε : ℝ} (ε0 : 0 < ε) :
    ∀ᶠ K : ℕ in atTop, ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
      |∫ y, f y ∂μ K - ∫ y, f y ∂pos L - (S / K) ^ 2 * ∑ j, P.real {j} * ∫ x, a j x * f x ∂pos L| ≤ ε * (S / K) ^ 2 := by
  haveI := h.prob
  haveI := markov_Pk h S
  have hda : ∀ j, darc (l j) = 1 := fun j => by rw [(hl j).pos.dsum, (hl j).ds]
  obtain ⟨p, hp⟩ : ∃ p : E → ℝ, p = fun x => ∑ j, P.real {j} * a j x := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : E → ℝ, q = fun x => ∑ j, P.real {j} * src L (l j) S x := ⟨_, rfl⟩
  have pp : Pot L S lam q p := by rw [hp, hq]; exact pot_mean P h l0 ha
  obtain ⟨Ap, hAp⟩ := pp.bd
  have cq : Continuous q := by rw [hq]; exact continuous_finsetSum _ fun j _ => continuous_const.mul (src_cont h (l j) S)
  obtain ⟨Aq, hAq⟩ : ∃ A, ∀ x, |q x| ≤ A * wt lam x := by
    choose A A0 hA using fun j => src_growth h (l j) S0.le l0
    refine ⟨∑ j, P.real {j} * A j, fun x => ?_⟩
    rw [hq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [abs_mul, abs_of_nonneg measureReal_nonneg, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hA j x) measureReal_nonneg
  have Ap0 : 0 ≤ Ap := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hAp 0)) (wt_pos _ _)
  have Aq0 : 0 ≤ Aq := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hAq 0)) (wt_pos _ _)
  have F : Fam (pos L) (fun K : ℕ => (unif E).prod (Measure.pi fun _ : Fin K => P)) (fun K => mF L l S K) (fun K => mW L l S K)
      S :=
    ⟨fun _ => inferInstance, fun K => rev_mix P h (fun j => (hl j).pal) S K, fun K p => (path_mix hda S0.le K p).2⟩
  obtain ⟨A₁, B₁, A1, B1, h1⟩ := dens_mix_bound P h hD hl S0
  obtain ⟨A₂, B₂, A2, B2, h2⟩ := adj_mix_bound P h hD hl S0 (a := p) l0.le hAp
  have ePa : ∀ x, ∫ y, p y ∂Pk L S x = ∫ u, p (fl L S (x, u)).1 ∂unif E := int_Pk h S pp.cont.measurable
  have bPa : ∀ x, |∫ y, p y ∂Pk L S x| ≤ (Ap + Aq) * wt lam x := fun x => by
    have e1 : ∫ y, p y ∂Pk L S x = p x - q x := by have := pp.eq x; linarith
    rw [e1, add_mul]; exact (abs_sub _ _).trans (add_le_add (hAp x) (hAq x))
  have fin := main (fun C => h.expint C) l0.le F (P := Pk L S) hdr herg (κ := fun K => (S / K) ^ 2) (by
      filter_upwards [eventually_gt_atTop 0] with K hK
      have : (0 : ℝ) < K := by exact_mod_cast hK
      positivity) (a := fun _ => p) (q := fun _ => q)
    (fun _ => pp.cont.measurable) (fun _ => cq.measurable) (fun _ => hAp) (fun _ => pp.eq) (fun _ => pp.mean) (fun x => by
      have := (dens_mix P h hD hl S0 x).sub_const (∑ j, P.real {j} * src L (l j) S x)
      rw [sub_self] at this
      rw [hq]; exact this) (A₁ := A₁ + Aq)
    (B₁ := B₁ + lam) (by
      filter_upwards [h1] with K hK x
      have e1 : exp (B₁ * ‖x‖) ≤ exp ((B₁ + lam) * ‖x‖) := exp_le_exp.mpr (by nlinarith [norm_nonneg x])
      have e2 : wt lam x ≤ exp ((B₁ + lam) * ‖x‖) := exp_le_exp.mpr
          (by nlinarith [norm_nonneg x, mul_nonneg B1 (norm_nonneg x)])
      refine (abs_sub _ _).trans ?_
      rw [add_mul]
      exact add_le_add ((hK x).trans (mul_le_mul_of_nonneg_left e1 A1)) ((hAq x).trans (mul_le_mul_of_nonneg_left e2 Aq0)))
          (fun x => by
      have := (adj_mix P h hD hl S0 pp.cont l0.le hAp x).sub_const (∫ y, p y ∂Pk L S x)
      rw [ePa x, sub_self] at this
      simpa only [ePa x] using this) (A₂ := A₂ + (Ap + Aq)) (B₂ := B₂ + lam) (by
      filter_upwards [h2] with K hK x
      have e1 : exp (B₂ * ‖x‖) ≤ exp ((B₂ + lam) * ‖x‖) := exp_le_exp.mpr (by nlinarith [norm_nonneg x])
      have e2 : wt lam x ≤ exp ((B₂ + lam) * ‖x‖) := exp_le_exp.mpr
          (by nlinarith [norm_nonneg x, mul_nonneg B2 (norm_nonneg x)])
      refine (abs_sub _ _).trans ?_
      rw [add_mul]
      exact add_le_add ((hK x).trans (mul_le_mul_of_nonneg_left e1 A2))
          ((bPa x).trans (mul_le_mul_of_nonneg_left e2 (by positivity)))) ε0
  filter_upwards [fin] with K hK f mf hf
  have := hK f mf hf
  have e : ∫ x, p x * f x ∂pos L = ∑ j, P.real {j} * ∫ x, a j x * f x ∂pos L := by
    rw [hp]
    simp only [Finset.sum_mul, mul_assoc]
    rw [integral_finsetSum _ fun j _ => ((pot_int h (ha j) mf hf).2).const_mul _]
    exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
  rwa [e] at this

/-- **`prop:random-scheme` for radial targets.** Every step draws its scheme `l j` with probability `P {j}`, independently of
everything else. -/
theorem radial_mix (hrot : ∀ (g : E ≃ₗᵢ[ℝ] E) x, L (g x) = L x) (h : Tame L m b M Γ γ) (hD : 3 ≤ Module.finrank ℝ E)
    (hl : ∀ j, Scheme L (l j))
    {S lam : ℝ} (S0 : 0 < S) (l0 : 0 < lam) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → Measure E, ∃ a : J → E → ℝ,
      (∀ K ≥ K₀, Erg (Mk L l P S K) (wt lam) C ρ M' (μ K) ∧ ∀ g : E ≃ₗᵢ[ℝ] E, (μ K).map g = μ K) ∧
      (∀ j, Pot L S lam (src L (l j) S) (a j)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ K : ℕ in atTop, ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ y, f y ∂μ K - ∫ y, f y ∂pos L - (S / K) ^ 2 * ∑ j, P.real {j} * ∫ x, a j x * f x ∂pos L| ≤ ε * (S / K) ^ 2 := by
  have hD2 : 2 ≤ Module.finrank ℝ E := by omega
  obtain ⟨q, K₁, C, ρ, M₁, K₀, H⟩ := erg_mix P hrot h hD (fun j => (hl j).pos) (fun j => (hl j).ds) (fun j => (hl j).ks) S0 l0
  choose! μ hμ using fun K hK => (H K hK).2
  have pt : ∀ j, ∃ a, Pot L S lam (src L (l j) S) a := fun j => by
    obtain ⟨-, -, -, -, -, a, -, -, a1, a2, a3, a4, -⟩ := radial_clean hrot h hD (hl j) S0 l0
    exact ⟨a, a1, a2, a3, a4⟩
  choose a ha using pt
  exact ⟨C, ρ, M₁, K₀, μ, a, hμ, ha, fun ε ε0 => bias_mix P h hD2 hl S0 l0 (eventually_atTop.mpr ⟨K₀, fun K hK => (H K hK).1⟩)
    (eventually_atTop.mpr ⟨K₀, fun K hK => (hμ K hK).1⟩) ha ε0⟩

/-- The functions `a_j` are determined by the equation, the growth bound and the mean. So they are those of
`thm:gauss-clean`. -/
theorem same (hrot : ∀ (g : E ≃ₗᵢ[ℝ] E) x, L (g x) = L x) (h : Tame L m b M Γ γ) (hD : 3 ≤ Module.finrank ℝ E) {S lam : ℝ}
    (S0 : 0 < S) (l0 : 0 < lam)
    {q a a' : E → ℝ} (ha : Pot L S lam q a) (ha' : Pot L S lam q a') : a = a' := by
  obtain ⟨_, _, _, _, _, D, Er⟩ := erg_flow hrot h hD S0 l0
  exact ha.unique h D Er ha'

end general

/-! ### DKD or KDK -/

/-- DKD for `true` and KDK for `false`. -/
noncomputable def dk (c : Bool) : List Sub := if c then DKD 1 else KDK 1

/-- The law of a coin that shows `true` with probability `p`. -/
noncomputable def coin (p : ℝ) : Measure Bool := ENNReal.ofReal p • dirac true + ENNReal.ofReal (1 - p) • dirac false

theorem coin_prob {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) : IsProbabilityMeasure (coin p) := by
  constructor
  simp only [coin, Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add p0 (by linarith)]; simp

theorem coin_true {p : ℝ} (p0 : 0 ≤ p) : (coin p).real {true} = p ∧ (p ≤ 1 → (coin p).real {false} = 1 - p) := by
  constructor
  · simp [coin, Measure.real, ENNReal.toReal_ofReal p0]
  · intro p1
    simp [coin, Measure.real, ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - p)]

theorem scheme_dk [Nontrivial E] (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (c : Bool) : Scheme L (dk c) := by
  cases c
  · simpa [dk] using scheme_KDK h hD
  · simpa [dk] using scheme_DKD h hD

/-- **`prop:random-scheme`(i), (ii)**: DKD with probability `p` and KDK with probability `1 - p`, for a radial target. -/
theorem radial_coin [Nontrivial E] {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (hrot : ∀ (g : E ≃ₗᵢ[ℝ] E) x, L (g x) = L x)
    (h : Tame L m b M Γ γ)
    (hD : 3 ≤ Module.finrank ℝ E) {S lam : ℝ} (S0 : 0 < S) (l0 : 0 < lam) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → Measure E, ∃ a a' : E → ℝ,
      (∀ K ≥ K₀, Erg (Mk L dk (coin p) S K) (wt lam) C ρ M' (μ K) ∧ ∀ g : E ≃ₗᵢ[ℝ] E, (μ K).map g = μ K) ∧
      Pot L S lam (src L (DKD 1) S) a ∧ Pot L S lam (src L (KDK 1) S) a' ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ K : ℕ in atTop, ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ y, f y ∂μ K - ∫ y, f y ∂pos L -
          (S / K) ^ 2 * (p * ∫ x, a x * f x ∂pos L + (1 - p) * ∫ x, a' x * f x ∂pos L)| ≤ ε * (S / K) ^ 2 := by
  haveI := coin_prob p0 p1
  obtain ⟨C, ρ, M', K₀, μ, a, e1, e2, e3⟩ := radial_mix (coin p) hrot h hD (scheme_dk h (by omega)) S0 l0
  refine ⟨C, ρ, M', K₀, μ, a true, a false, e1, by simpa [dk] using e2 true, by simpa [dk] using e2 false, fun ε ε0 => ?_⟩
  filter_upwards [e3 ε ε0] with K hK f mf hf
  have := hK f mf hf
  rwa [Fintype.sum_bool, (coin_true p0).1, (coin_true p0).2 p1] at this

/-- On the Gaussian the source of a scheme is `12 β₂` times that of DKD. -/
theorem src_gauss (l : List Sub) (S : ℝ) (x : E) : src (L0 : E → ℝ) l S x = 12 * beta l * src L0 (DKD 1) S x := by
  have e : ∀ z : Phase E, ph (L0 : E → ℝ) l z = 12 * beta l * ph L0 (DKD 1) z + (alpha l + beta l / 2) := fun z => by
    rw [ph, ph, CleanSeries.phiW_eq, CleanSeries.phiW_eq, const_DKD.1, const_DKD.2]; ring
  rw [src, src, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun u => ?_)
  simp only [e]; ring

/-- **`prop:random-scheme`(iii)**: on the Gaussian the coefficient of `h²` is `(3p - 1)/2` times that of DKD, at every `S >
0`. -/
theorem gauss_coin [Nontrivial E] {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (hD : 3 ≤ Module.finrank ℝ E) {S lam : ℝ} (S0 : 0 < S)
    (l0 : 0 < lam) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ ν : ℕ → Measure E, ∃ a : E → ℝ,
      (∀ K ≥ K₀, Erg (Tk L0 (DKD 1) S K) (wt lam) C ρ M' (μ K) ∧ Erg (Mk L0 dk (coin p) S K) (wt lam) C ρ M' (ν K) ∧
        ∀ g : E ≃ₗᵢ[ℝ] E, (ν K).map g = ν K) ∧ Pot (L0 : E → ℝ) S lam (src L0 (DKD 1) S) a ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ K : ℕ in atTop, ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ y, f y ∂μ K - ∫ y, f y ∂stdGaussian E - (S / K) ^ 2 * ∫ x, a x * f x ∂stdGaussian E| ≤ ε * (S / K) ^ 2 ∧
        |∫ y, f y ∂ν K - ∫ y, f y ∂stdGaussian E -
          (S / K) ^ 2 * ((3 * p - 1) / 2 * ∫ x, a x * f x ∂stdGaussian E)| ≤ ε * (S / K) ^ 2 := by
  have hD2 : 2 ≤ Module.finrank ℝ E := by omega
  obtain ⟨C, ρ, M', K₀, ν, a, a', e1, e2, e3, e4⟩ := radial_coin (L := (L0 : E → ℝ)) p0 p1 rot_L0 tame_L0 hD S0 l0
  obtain ⟨C₁, ρ₁, M₁, K₁, μ, a₁, d1, -, d3, d4, d5, d6, -, d7⟩ :=
      radial_clean (L := (L0 : E → ℝ)) rot_L0 tame_L0 hD (scheme_DKD tame_L0 hD2) S0 l0
  have ea : a₁ = a := same rot_L0 tame_L0 hD S0 l0 ⟨d3, d4, d5, d6⟩ e2
  -- the function of KDK is `-1/2` times that of DKD
  have ek : a' = fun x => -(1 / 2) * a x := by
    refine same rot_L0 tame_L0 hD S0 l0 e3 ⟨continuous_const.mul e2.cont, ?_, fun x => ?_, ?_⟩
    · obtain ⟨A, hA⟩ := e2.bd
      refine ⟨1 / 2 * A, fun x => ?_⟩
      rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mul_assoc]
      exact mul_le_mul_of_nonneg_left (hA x) (by norm_num)
    · rw [integral_const_mul, src_gauss (KDK 1), const_KDK.2, ← e2.eq x]; ring
    · rw [integral_const_mul, e2.mean, mul_zero]
  subst ea
  refine ⟨max C₁ C, max ρ₁ ρ, max M₁ M', max K₁ K₀, μ, ν, a₁, fun K hK => ?_, e2, fun ε ε0 => ?_⟩
  · have h1 := (d1 K ((le_max_left _ _).trans hK)).1
    have h2 := e1 K ((le_max_right _ _).trans hK)
    have r : max ρ₁ ρ < 1 := max_lt h1.r1 h2.1.r1
    exact ⟨weaken (one_le_wt l0.le) h1 (le_max_left _ _) (le_max_left _ _) r (le_max_left _ _),
      weaken (one_le_wt l0.le) h2.1 (le_max_right _ _) (le_max_right _ _) r (le_max_right _ _), h2.2⟩
  · filter_upwards [d7 ε ε0, e4 ε ε0] with K h1 h2 f mf hf
    have g1 := h1 f mf hf
    have g2 := h2 f mf hf
    rw [pos_L0] at g1 g2
    refine ⟨g1, ?_⟩
    have e : p * ∫ x, a₁ x * f x ∂stdGaussian E + (1 - p) * ∫ x, a' x * f x ∂stdGaussian E =
        (3 * p - 1) / 2 * ∫ x, a₁ x * f x ∂stdGaussian E := by
      rw [ek]
      simp only [mul_assoc]
      rw [integral_const_mul]; ring
    rwa [e] at g2

/-- **RDKD**: with a fair coin the coefficient of `h²` is `1/4` of that of DKD. -/
theorem rdkd [Nontrivial E] (hD : 3 ≤ Module.finrank ℝ E) {S lam : ℝ} (S0 : 0 < S) (l0 : 0 < lam) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ ν : ℕ → Measure E, ∃ a : E → ℝ,
      (∀ K ≥ K₀, Erg (Tk L0 (DKD 1) S K) (wt lam) C ρ M' (μ K) ∧ Erg (Mk L0 dk (coin (1 / 2)) S K) (wt lam) C ρ M' (ν K) ∧
        ∀ g : E ≃ₗᵢ[ℝ] E, (ν K).map g = ν K) ∧ Pot (L0 : E → ℝ) S lam (src L0 (DKD 1) S) a ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ K : ℕ in atTop, ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ y, f y ∂μ K - ∫ y, f y ∂stdGaussian E - (S / K) ^ 2 * ∫ x, a x * f x ∂stdGaussian E| ≤ ε * (S / K) ^ 2 ∧
        |∫ y, f y ∂ν K - ∫ y, f y ∂stdGaussian E -
          (S / K) ^ 2 * (1 / 4 * ∫ x, a x * f x ∂stdGaussian E)| ≤ ε * (S / K) ^ 2 := by
  have := gauss_coin (E := E) (p := 1 / 2) (by norm_num) (by norm_num) hD S0 l0
  rwa [show (3 * (1 / 2 : ℝ) - 1) / 2 = 1 / 4 by norm_num] at this

/-- From the uniform statement to one test function that is bounded by a multiple of the weight. -/
theorem lim_of {μ : ℕ → Measure E} {S lam r : ℝ} {a : E → ℝ} (S0 : 0 < S)
    (H : ∀ ε : ℝ, 0 < ε → ∀ᶠ K : ℕ in atTop, ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
      |∫ y, f y ∂μ K - ∫ y, f y ∂stdGaussian E - (S / K) ^ 2 * (r * ∫ x, a x * f x ∂stdGaussian E)| ≤ ε * (S / K) ^ 2)
    {f : E → ℝ} (mf : Measurable f) {A : ℝ} (A0 : 0 < A) (hf : ∀ x, |f x| ≤ A * wt lam x) :
    Tendsto (fun K : ℕ => (∫ y, f y ∂μ K - ∫ y, f y ∂stdGaussian E) / (S / K) ^ 2) atTop
        (𝓝 (r * ∫ x, a x * f x ∂stdGaussian E)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine to_zero fun ε ε0 => ?_
  filter_upwards [H (ε / A) (by positivity), ev_small S0 one_pos] with K hK hK2
  have t0 : 0 < (S / K : ℝ) ^ 2 := by have := hK2.2.1; positivity
  have g := hK (fun x => A⁻¹ * f x) (mf.const_mul _) fun x => by
    rw [abs_mul, abs_of_pos (inv_pos.mpr A0), inv_mul_le_iff₀ A0]; exact hf x
  have e : ∀ x, a x * (A⁻¹ * f x) = A⁻¹ * (a x * f x) := fun x => by ring
  simp only [e, integral_const_mul] at g
  rw [abs_of_nonneg dist_nonneg, Real.dist_eq]
  obtain ⟨X, hX⟩ : ∃ X, X = ∫ y, f y ∂μ K - ∫ y, f y ∂stdGaussian E := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = r * ∫ x, a x * f x ∂stdGaussian E := ⟨_, rfl⟩
  have e2 : A⁻¹ * ∫ y, f y ∂μ K - A⁻¹ * ∫ y, f y ∂stdGaussian E -
      (S / K) ^ 2 * (r * (A⁻¹ * ∫ x, a x * f x ∂stdGaussian E)) = A⁻¹ * (X - (S / K) ^ 2 * Y) := by
    rw [hX, hY]; ring
  rw [e2, abs_mul, abs_of_pos (inv_pos.mpr A0), inv_mul_le_iff₀ A0] at g
  rw [← hX, ← hY]
  have e3 : X / (S / K) ^ 2 - Y = (X - (S / K) ^ 2 * Y) / (S / K) ^ 2 := by rw [sub_div, mul_div_cancel_left₀ _ t0.ne']
  rw [e3, abs_div, abs_of_pos t0, div_le_iff₀ t0]
  refine g.trans (le_of_eq ?_)
  field_simp

/-- **The entry of the table**: the biases of `E|x|²/D` of DKD and of RDKD, divided by `h²`, converge to `β` and to `β/4`,
where `β` is the coefficient of `res:clean-series`. -/
theorem rdkd_second [Nontrivial E] (hD : 3 ≤ Module.finrank ℝ E) {S : ℝ} (S0 : 0 < S) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ ν : ℕ → Measure E, ∃ a : E → ℝ,
      (∀ K ≥ K₀, Erg (Tk L0 (DKD 1) S K) (wt 1) C ρ M' (μ K) ∧ Erg (Mk L0 dk (coin (1 / 2)) S K) (wt 1) C ρ M' (ν K)) ∧
      Pot (L0 : E → ℝ) S 1 (src L0 (DKD 1) S) a ∧
      Tendsto (fun K : ℕ => (∫ y, ‖y‖ ^ 2 / Module.finrank ℝ E ∂μ K - 1) / (S / K) ^ 2) atTop (𝓝 (CleanSeries.bias a)) ∧
      Tendsto (fun K : ℕ => (∫ y, ‖y‖ ^ 2 / Module.finrank ℝ E ∂ν K - 1) / (S / K) ^ 2) atTop
          (𝓝 (1 / 4 * CleanSeries.bias a)) := by
  obtain ⟨C, ρ, M', K₀, μ, ν, a, e1, e2, e3⟩ := rdkd (E := E) hD S0 one_pos
  have D0 : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast (by omega : 0 < Module.finrank ℝ E)
  have D1 : (1 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast (by omega : 1 ≤ Module.finrank ℝ E)
  obtain ⟨A, A0, hA⟩ := quad_wt (E := E) one_pos
  have mf : Measurable fun y : E => ‖y‖ ^ 2 / (Module.finrank ℝ E : ℝ) := by fun_prop
  have hf : ∀ y : E, |‖y‖ ^ 2 / (Module.finrank ℝ E : ℝ)| ≤ A * wt 1 y := fun y => by
    rw [abs_of_nonneg (by positivity)]
    refine le_trans ?_ (hA y)
    have := norm_nonneg y
    calc ‖y‖ ^ 2 / (Module.finrank ℝ E : ℝ) ≤ ‖y‖ ^ 2 := div_le_self (sq_nonneg _) D1
      _ ≤ _ := by nlinarith
  have mean : ∫ y, ‖y‖ ^ 2 / (Module.finrank ℝ E : ℝ) ∂stdGaussian E = 1 := by
    rw [integral_div, SphereMoments.norm_moments.1, div_self D0.ne']
  have hb : ∫ x, a x * (‖x‖ ^ 2 / (Module.finrank ℝ E : ℝ)) ∂stdGaussian E = CleanSeries.bias a := by
    have g : ∀ x : E, |A⁻¹ * (‖x‖ ^ 2 / (Module.finrank ℝ E : ℝ))| ≤ wt 1 x := fun x => by
      rw [abs_mul, abs_of_pos (inv_pos.mpr A0), inv_mul_le_iff₀ A0]; exact hf x
    obtain ⟨i1, i2⟩ := pot_int tame_L0 e2 (mf.const_mul A⁻¹) g
    have i3 : Integrable (fun x : E => a x * ‖x‖ ^ 2) (pos L0) := by
      refine (i2.const_mul (A * Module.finrank ℝ E)).congr (.of_forall fun x => ?_)
      simp only; field_simp
    have m0 := e2.mean
    rw [pos_L0] at i1 i3 m0
    have e : ∀ x : E, a x * (‖x‖ ^ 2 - Module.finrank ℝ E) = a x * ‖x‖ ^ 2 - a x * Module.finrank ℝ E := fun x => by ring
    rw [CleanSeries.bias]
    simp only [e, ← mul_div_assoc]
    rw [integral_div, integral_sub i3 (i1.mul_const _), integral_mul_const, m0, zero_mul, sub_zero]
  refine ⟨C, ρ, M', K₀, μ, ν, a, fun K hK => ⟨(e1 K hK).1, (e1 K hK).2.1⟩, e2, ?_, ?_⟩
  · have := lim_of (r := 1) (a := a) S0 (fun ε ε0 => (e3 ε ε0).mono fun K h f mf hf => by have := (h f mf hf).1; rwa [one_mul])
        mf A0 hf
    rwa [mean, hb, one_mul] at this
  · have := lim_of (r := 1 / 4) (a := a) S0 (fun ε ε0 => (e3 ε ε0).mono fun K h f mf hf => (h f mf hf).2) mf A0 hf
    rwa [mean, hb] at this

end RTS.MixtBias
