import RTS.Bias.RandomLength.LengthMeans
import RTS.Bias.ShortTrajectories.ShortNoisyChains

/-!
# The chain with a random number of steps as a family for the first-order theorem (paper: `prop:random-length`(ii))

`Nv` is the chain with a random number of steps of size `h = S/K`. `Fr` and `Wr` are the ends and the energy errors of its trajectories, in the form of the
first-order theorem `BiasMain.main` (`rev_r`, `path_r`, `ker_r`). The density and its adjoint are the means over the law of `k` of those of `k` steps
(`dn_r`, `adj_r`). The correction of the density solves the Poisson equation of the averaged kernel (`anv_solve`).
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal

namespace RTS.VaryBias

open Sampler FlowMap FlowSteps ShadowThm ShadowDensity BiasHarris BiasAbstract BiasKernel BiasLimit BiasMain BiasTame BiasOne BiasSource BiasPath BiasRun BiasDrift
  BiasErgodic BiasGauss BiasPot BiasExp VaryMix VaryErg VaryAvg

universe u

/-! ### Weighted means -/

theorem wavg {p : ℕ → ℝ} {K : ℕ} (hp : Wts p K) {F G : ℕ → ℝ} {ε : ℝ} (H : ∀ k ≤ K, |F k - G k| ≤ ε) :
    |∑ k ∈ Finset.range (K + 1), p k * F k - ∑ k ∈ Finset.range (K + 1), p k * G k| ≤ ε := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ k ∈ Finset.range (K + 1), |p k * F k - p k * G k| ≤ ∑ k ∈ Finset.range (K + 1), p k * ε := Finset.sum_le_sum fun k hk => by
        rw [← mul_sub, abs_mul, abs_of_nonneg (hp.nn k)]
        exact mul_le_mul_of_nonneg_left (H k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) (hp.nn k)
    _ = ε := by rw [← Finset.sum_mul, hp.one, one_mul]

theorem wavg_bd {p : ℕ → ℝ} {K : ℕ} (hp : Wts p K) {F : ℕ → ℝ} {A : ℝ} (H : ∀ k ≤ K, |F k| ≤ A) : |∑ k ∈ Finset.range (K + 1), p k * F k| ≤ A := by
  simpa using wavg hp (G := fun _ => 0) fun k hk => by rw [sub_zero]; exact H k hk

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

local notation "nn" => (cod E : ℝ)

variable {L g : E → ℝ} {m b M Γ γ sb Ls S Sg X lam : ℝ} {p : ℕ → ℕ → ℝ} {ν : Measure ℝ}

/-- The refreshed chain with a random number of DKD steps of size `h = S/K`: `k ≤ K` steps with the probability `p K k`, and in each step the score
`(1 + χ h²) (s(x) + σ g(x) ζ)` with an independent standard Gaussian vector `ζ`. -/
noncomputable def Nv (L g : E → ℝ) (S : ℝ) (p : ℕ → ℕ → ℝ) (K : ℕ) (σ χ : ℝ) : Kernel E E :=
  Vk L (fun x => σ * g x) (1 + χ * (S / K) ^ 2) (S / K) (p K) K

/-! ### The family of the first-order theorem -/

/-- The end of `k ≤ K` steps. For `k > K`, which has probability zero, it is the start. -/
noncomputable def Fr (L g : E → ℝ) (S : ℝ) (K : ℕ) (σ χ : ℝ) (k : ℕ) (q : E × (Dir E × (Fin k → E))) : E := if k ≤ K then Fk L g S K σ χ k q else q.1

/-- The energy error of `k ≤ K` steps. -/
noncomputable def Wr (L g : E → ℝ) (S : ℝ) (K : ℕ) (σ χ : ℝ) (k : ℕ) (q : E × (Dir E × (Fin k → E))) : ℝ := if k ≤ K then Wk L g S K σ χ k q else 0

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
theorem Fr_le {K k : ℕ} (hk : k ≤ K) (σ χ : ℝ) : Fr L g S K σ χ k = Fk L g S K σ χ k := by funext q; rw [Fr, if_pos hk]

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
theorem Wr_le {K k : ℕ} (hk : k ≤ K) (σ χ : ℝ) : Wr L g S K σ χ k = Wk L g S K σ χ k := by funext q; rw [Wr, if_pos hk]

theorem rev_r (h : Tame L m b M Γ γ) (mg : Measurable g) (S : ℝ) (K : ℕ) (σ χ : ℝ) (k : ℕ) :
    Rev (pos L) ((unif E).prod (noise E k)) (Fr L g S K σ χ k) (Wr L g S K σ χ k) := by
  haveI := h.prob
  by_cases hk : k ≤ K
  · rw [Fr_le hk, Wr_le hk]; exact BiasNoise.rev_k h mg S K σ χ k
  · have e1 : Fr L g S K σ χ k = Prod.fst := by funext q; rw [Fr, if_neg hk]
    have e2 : Wr L g S K σ χ k = fun _ => 0 := by funext q; rw [Wr, if_neg hk]
    rw [e1, e2]
    exact ⟨measurable_fst, measurable_const, fun G _ => by simp only [neg_zero, exp_zero, ENNReal.ofReal_one, mul_one]⟩

theorem path_r (S0 : 0 ≤ S) (K : ℕ) (σ χ : ℝ) (q : E × (Dir E × Trj E)) : ‖mix (Fr L g S K σ χ) q‖ ≤ ‖q.1‖ + S := by
  simp only [mix, Fr]
  split_ifs with hk
  · exact BiasNoise.path_k S0 K σ χ hk _
  · linarith

theorem ker_r (h : Tame L m b M Γ γ) (mg : Measurable g) {p : ℕ → ℝ} {K : ℕ} (hp : Wts p K) (S σ χ : ℝ) :
    ker ((unif E).prod (tl p K)) (mix (Fr L g S K σ χ)) = Vk L (fun x => σ * g x) (1 + χ * (S / K) ^ 2) (S / K) p K := by
  haveI := prob_tl (E := E) hp
  have ms := h.contScr.continuous.measurable
  have mF := meas_mix fun k => (rev_r h mg S K σ χ k).mF
  ext1 x
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lint_Vk ms (mg.const_mul σ) _ _ hp hf, lintegral_ker mF hf]
  have m1 : Measurable fun θ : Dir E × Trj E => f (mix (Fr L g S K σ χ) (x, θ)) := hf.comp (mF.comp (f := fun θ : Dir E × Trj E => (x, θ)) measurable_prodMk_left)
  refine (lint_prod p K m1).trans (Finset.sum_congr rfl fun k hk => ?_)
  have hk' : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Sk, lintegral_ker (meas_endp ms (mg.const_mul σ) _ _ k) hf]
  refine congrArg _ (lintegral_congr fun θ => ?_)
  simp only [mix]
  rw [Fr_le hk']; rfl

theorem dn_r (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {K : ℕ} {σ χ sb' Ls' : ℝ} (mg : Measurable g)
    (par : Par (E := E) (fun x => σ * g x) (1 + χ * (S / K) ^ 2) (S / K) sb' Ls') (sb0 : 0 ≤ sb') {p : ℕ → ℝ} (p0 : ∀ k, 0 ≤ p k) (x : E) :
    dn ((unif E).prod (tl p K)) (mix (Wr L g S K σ χ)) x = ∑ k ∈ Finset.range (K + 1), p k * dn ((unif E).prod (noise E k)) (Wk L g S K σ χ k) x := by
  refine (dn_mix p0 K (fun k => (rev_r h mg S K σ χ k).mW) x fun k hk => ?_).trans (Finset.sum_congr rfl fun k hk => ?_)
  · rw [Wr_le hk]
    have g1 : Gr fun _ : Phase E => (1 : ℝ) := BiasNoise.gr_fst (f := fun _ => (1 : ℝ)) measurable_const (lam := 0) le_rfl (A := 1) fun x => by simp [wt]
    exact (int_prod h hD par sb0 k g1 x).congr (.of_forall fun θ => mul_one _)
  · rw [Wr_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]

theorem adj_r (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {K : ℕ} {σ χ sb' Ls' : ℝ} (mg : Measurable g)
    (par : Par (E := E) (fun x => σ * g x) (1 + χ * (S / K) ^ 2) (S / K) sb' Ls') (sb0 : 0 ≤ sb') {p : ℕ → ℝ} (p0 : ∀ k, 0 ≤ p k) {f : E → ℝ}
    (mf : Measurable f) (gf : Gr fun z : Phase E => f z.1) (x : E) :
    adj ((unif E).prod (tl p K)) (mix (Fr L g S K σ χ)) (mix (Wr L g S K σ χ)) f x =
      ∑ k ∈ Finset.range (K + 1), p k * adj ((unif E).prod (noise E k)) (Fk L g S K σ χ k) (Wk L g S K σ χ k) f x := by
  refine (adj_mix p0 K (fun k => (rev_r h mg S K σ χ k).mF) (fun k => (rev_r h mg S K σ χ k).mW) mf x fun k hk => ?_).trans (Finset.sum_congr rfl fun k hk => ?_)
  · rw [Wr_le hk, Fr_le hk]
    exact (int_prod h hD par sb0 k gf x).congr (.of_forall fun θ => mul_comm _ _)
  · have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Wr_le hk', Fr_le hk']

/-! ### The correction of the density -/

theorem Pv_lin (h : Tame L m b M Γ γ) [IsProbabilityMeasure ν] (supp : ∀ᵐ T ∂ν, T ∈ Icc 0 S) {f₁ f₂ f₃ : E → ℝ} (c₁ : Continuous f₁) (c₂ : Continuous f₂)
    (c₃ : Continuous f₃) (r₂ r₃ : ℝ) (x : E) : ∫ y, (f₁ y + r₂ * f₂ y - r₃ * f₃ y) ∂Pv L ν x =
      ∫ T, ∫ y, f₁ y ∂Pk L T x ∂ν + r₂ * ∫ T, ∫ y, f₂ y ∂Pk L T x ∂ν - r₃ * ∫ T, ∫ y, f₃ y ∂Pk L T x ∂ν := by
  have c : Continuous fun y => f₁ y + r₂ * f₂ y - r₃ * f₃ y := (c₁.add (c₂.const_mul _)).sub (c₃.const_mul _)
  have i1 : Integrable (fun T => ∫ y, f₁ y ∂Pk L T x) ν := avg_int supp (sec_cont (Pk_jc h c₁) x)
  have i2 : Integrable (fun T => r₂ * ∫ y, f₂ y ∂Pk L T x) ν := (avg_int supp (sec_cont (Pk_jc h c₂) x)).const_mul r₂
  have i3 : Integrable (fun T => r₃ * ∫ y, f₃ y ∂Pk L T x) ν := (avg_int supp (sec_cont (Pk_jc h c₃) x)).const_mul r₃
  have i12 : Integrable (fun T => ∫ y, f₁ y ∂Pk L T x + r₂ * ∫ y, f₂ y ∂Pk L T x) ν := i1.add i2
  rw [int_Pv h supp c]
  simp only [BiasNoise.P_lin h _ c₁ c₂ c₃ r₂ r₃ x]
  rw [integral_sub i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul]

/-- The equation for the correction of the density. -/
theorem anv_solve (h : Tame L m b M Γ γ) [IsProbabilityMeasure ν] (supp : ∀ᵐ T ∂ν, T ∈ Icc 0 S) {a aₙ : E → ℝ} (pa : Potv L ν lam (srv L ν) a)
    (pn : Potv L ν lam (nsv L ν fun x => g x ^ 2) aₙ) (θ χ : ℝ) (x : E) :
    BiasNoise.an L a aₙ θ χ x - ∫ y, BiasNoise.an L a aₙ θ χ y ∂Pv L ν x = qv L ν g θ χ x := by
  have cL0 := h.smooth.continuous
  have cL : Continuous fun x => L x - ∫ y, L y ∂pos L := cL0.sub continuous_const
  have e : ∫ y, BiasNoise.an L a aₙ θ χ y ∂Pv L ν x = _ := Pv_lin h supp pa.cont pn.cont cL θ χ x
  rw [e, ← int_Pv h supp pa.cont, ← int_Pv h supp pn.cont, ← int_Pv h supp cL, int_sub_const h supp cL0, qv, nsv_one h supp, ← pa.eq x, ← pn.eq x, BiasNoise.an]
  ring

/-- The pairing with the correction of the density. -/
theorem anv_pair (h : Tame L m b M Γ γ) (l0 : 0 < lam) {q q' a aₙ : E → ℝ} (ha : Potv L ν lam q a) (hn : Potv L ν lam q' aₙ) (θ χ : ℝ) {f : E → ℝ}
    (mf : Measurable f) (hf : ∀ x, |f x| ≤ wt lam x) :
    ∫ x, BiasNoise.an L a aₙ θ χ x * f x ∂pos L = ∫ x, a x * f x ∂pos L + θ * ∫ x, aₙ x * f x ∂pos L - χ * BiasNoise.covL L f := by
  have key : ∀ {q a : E → ℝ}, Potv L ν lam q a → Integrable (fun x => a x * f x) (pos L) := fun {q a} ha => by
    obtain ⟨A, hA⟩ := ha.bd
    have A0 : 0 ≤ A := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hA 0)) (wt_pos _ _)
    refine ((h.expint (lam + lam)).const_mul A).mono' (ha.cont.measurable.mul mf).aestronglyMeasurable (.of_forall fun x => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, add_mul, exp_add]
    calc |a x| * |f x| ≤ (A * wt lam x) * wt lam x := mul_le_mul (hA x) (hf x) (abs_nonneg _) (mul_nonneg A0 (wt_pos _ _).le)
      _ = _ := by unfold wt; ring
  obtain ⟨i3, e3⟩ := BiasNoise.covL_eq h l0 mf (A := 1) fun x => by rw [one_mul]; exact hf x
  have i1 := key ha
  have i2 := (key hn).const_mul θ
  have i12 : Integrable (fun x => a x * f x + θ * (aₙ x * f x)) (pos L) := i1.add i2
  rw [← e3, ← integral_const_mul, ← integral_const_mul, ← integral_add i1 i2, ← integral_sub i12 (i3.const_mul χ)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [BiasNoise.an]; ring

end RTS.VaryBias
