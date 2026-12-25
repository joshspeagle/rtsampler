import RTS.Bias.Overdamped.SmoothConfinedTargets
import RTS.Bias.ShortTrajectories.PoissonRefreshedChain

/-!
# The clean bias for short trajectories on smooth confined targets (paper: `thm:clean-general`(iv))

On a smooth confined target the equations for `ψ_f` and `a₀` in `thm:clean-general` have solutions, so the expansions hold for every smooth observable whose
derivatives grow at most exponentially.

* `gx_dir`: means over the direction of functions of the position and the direction.
* `x2_mean`: the second derivative along the flow of an even function has mean zero.
* `lim_exists`: the limit `a₀` of the solutions of the Poisson equation exists, `lim_unique`: it is unique.
* `clean_smooth`: the expansions of `thm:clean-general`(i), (ii) without hypotheses on the equations.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal ContDiff Laplacian

namespace RTS.OverClean

open Sampler FlowMap BiasTame BiasSource BiasKernel BiasMain BiasPot BiasErgodic BiasGauss GapGrow GapSmall GapExp GapFirst GapSecond GapBias GapClean ShadowWord OverTarget
open FlowOmega (lieN)
open ShadowDensity (fld)
open ShadowThm (scr Hess)

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {L : E → ℝ} {m b M Γ γ : ℝ} {l : List Sub}

variable [Nontrivial E]

/-- **Means over the direction.** If all derivatives of `G(x, u)` grow at most exponentially in `x`, the same holds for its mean over the direction `u`. -/
theorem gx_dir {G : E × E → ℝ} (hG : ∀ n, GapGrow.Gr n G) (n : ℕ) : Gx n fun x => ∫ u : Dir E, G (x, (u : E)) ∂unif E := by
  have cG : ContDiff ℝ ∞ G := contDiff_infty.mpr fun n => (hG n).1
  choose A B A0 B0 H using fun n => (hG n).2
  -- the derivatives in the position
  have bd : ∀ (k : ℕ) (u : Dir E) (w : E), ‖iteratedFDeriv ℝ k (fun x => G (x, (u : E))) w‖ ≤ A k * exp (B k * ‖w‖) := by
    intro k u w
    have e : (fun x : E => G (x, (u : E))) = (fun p : E × E => G (p + ((0 : E), (u : E)))) ∘ (ContinuousLinearMap.inl ℝ E E) := by
      funext x; simp
    have c : ContDiff ℝ ∞ fun p : E × E => G (p + ((0 : E), (u : E))) := cG.comp (contDiff_id.add contDiff_const)
    rw [e, ContinuousLinearMap.iteratedFDeriv_comp_right _ c _ (by exact_mod_cast le_top)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    have p : ∏ _i : Fin k, ‖ContinuousLinearMap.inl ℝ E E‖ ≤ 1 := by
      rw [Finset.prod_const]; exact pow_le_one₀ (by positivity) (ContinuousLinearMap.norm_inl_le_one ℝ E E)
    rw [iteratedFDeriv_comp_add_right]
    have q : ‖iteratedFDeriv ℝ k G ((ContinuousLinearMap.inl ℝ E E) w + ((0 : E), (u : E)))‖ ≤ A k * exp (B k * ‖w‖) := by
      have := H k k le_rfl ((ContinuousLinearMap.inl ℝ E E) w + ((0 : E), (u : E))) (by simp)
      simpa using this
    have a0 : 0 ≤ A k * exp (B k * ‖w‖) := mul_nonneg (A0 k) (exp_pos _).le
    calc _ ≤ (A k * exp (B k * ‖w‖)) * 1 := by gcongr
      _ = _ := mul_one _
  have main : ∀ x, ContDiffAt ℝ ∞ (fun x => ∫ u : Dir E, G (x, (u : E)) ∂unif E) x ∧
      ∀ k, iteratedFDeriv ℝ k (fun x => ∫ u : Dir E, G (x, (u : E)) ∂unif E) x = ∫ u : Dir E, iteratedFDeriv ℝ k (fun x => G (x, (u : E))) x ∂unif E := fun x =>
    SmoothTools.smooth_integral (μ := unif E) (F := fun (u : Dir E) x => G (x, (u : E))) (fun w => (cG.continuous.comp (by fun_prop)).measurable)
      (fun u => cG.comp (contDiff_id.prodMk contDiff_const)) (b := fun k _ => A k * exp (B k * (‖x‖ + 1))) (fun k => integrable_const _) (fun k u w hw => (bd k u w).trans (by
        have h1 : ‖w‖ ≤ ‖x‖ + 1 := by
          have := mem_ball_iff_norm.mp hw
          have := norm_sub_norm_le w x
          linarith
        have := A0 k
        have := B0 k
        gcongr))
  refine gx_of (contDiff_iff_contDiffAt.mpr fun x => (main x).1) (fun k => ⟨A k, B k, A0 k, B0 k, fun x => ?_⟩) n
  rw [(main x).2 k]
  exact (norm_integral_le_of_norm_le_const (.of_forall fun u => bd k u x)).trans (by simp)

/-- **The second derivative along the flow of an even function has mean zero.** -/
theorem x2_mean (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {g : E × E → ℝ} (hg : ContDiff ℝ (4 : ℕ) g) (eg : ∀ p : E × E, g (p.1, -p.2) = g p)
    (hk : ∀ k ≤ 4, GapGrow.Gr 0 (lieN (fld (scr L)) g k)) : ∫ z, Xk L g 2 z ∂rho L = 0 := by
  obtain ⟨C, C0, H⟩ := even_two h hg eg hk
  set I := ∫ z, Xk L g 2 z ∂rho L with hI
  set n := nr L (fun _ : Phase E => (1:ℝ))
  have n0 : 0 ≤ n := nr_nonneg _
  have b : ∀ S : ℝ, 0 < S → S ≤ 1 → |I| ≤ 2 * C * n * S ^ 2 := fun S S0 S1 => by
    have e := H S S0.le S1 (fun _ => 1) (ex_const 1) (fun _ => rfl)
    have i := int_fl h hD S (F := fun z => g (emb z)) (hg.continuous.comp isometry_emb.continuous).aestronglyMeasurable
    simp only [one_mul] at e
    rw [i, sub_self, zero_sub, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < S ^ 2 / 2)] at e
    have : S ^ 2 / 2 * |I| ≤ S ^ 2 / 2 * (2 * C * n * S ^ 2) := e.trans (le_of_eq (by ring))
    exact le_of_mul_le_mul_left this (by positivity)
  by_contra hne
  have p : 0 < |I| := abs_pos.mpr hne
  set q := 2 * C * n
  have q0 : 0 ≤ q := by positivity
  have s0 : 0 < min 1 (|I| / (2 * (q + 1))) := by positivity
  have s1 : min 1 (|I| / (2 * (q + 1))) ≤ 1 := min_le_left _ _
  have := b _ s0 s1
  set s := min 1 (|I| / (2 * (q + 1)))
  have s2 : s ^ 2 ≤ s := by nlinarith
  have s3 : s ≤ |I| / (2 * (q + 1)) := min_le_right _ _
  have : q * s ^ 2 ≤ |I| / 2 := by
    calc q * s ^ 2 ≤ (q + 1) * (|I| / (2 * (q + 1))) := by gcongr <;> linarith
      _ = _ := by field_simp
  linarith

omit [Nontrivial E] in
/-- The generator does not see constants. -/
theorem gen_add_const (ψ : E → ℝ) (c : ℝ) (x : E) : gen L (fun x => ψ x + c) x = gen L ψ x := by
  rw [gen_same, gen_same]
  unfold OverStep.gen OverStep.lap
  have e : fderiv ℝ (fun x => ψ x + c) = fderiv ℝ ψ := funext fun y => fderiv_add_const c
  rw [e]

/-- **The limit of the solutions exists.** `Λ a₀ = -D E_u X²φ` has a smooth solution with mean zero whose derivatives grow at most exponentially. -/
theorem lim_exists (h : Smo L m b) (hD : 2 ≤ Module.finrank ℝ E) (l : List Sub) : ∃ a₀ : E → ℝ, (∀ n, Gx n a₀) ∧ Lim L l a₀ := by
  obtain ⟨M, Γ, t⟩ := h.tame
  haveI := t.prob
  have G : ∀ n, GapGrow.Gr n (lieN (fld (scr L)) (phE L l) 2) := fun n =>
    (lie_growth (n := n + 1) (fieldL (h.gx (n + 2))) (phE_growth (n := n + 2) (h.gx (n + 4))) 2 (by omega)).mono (by omega)
  obtain ⟨g, hg⟩ : ∃ g : E → ℝ, g = fun x => -(Module.finrank ℝ E : ℝ) * ∫ u : Dir E, Xk L (phE L l) 2 (x, u) ∂unif E := ⟨_, rfl⟩
  have gg : ∀ n, Gx n g := fun n => by rw [hg]; exact (gx_dir G n).smul_const (-(Module.finrank ℝ E : ℝ))
  obtain ⟨ψ, gψ, e⟩ := langevin_poisson h hD gg
  have p := phi_lie (l := l) (h.gx 6)
  have z : ∫ x, g x ∂pos L = 0 := by
    have q := x2_mean t hD (phE_growth (l := l) (n := 4) (h.gx 6)).1 phE_even p
    rw [int_split t ((ex_Xk (p 2 (by norm_num))).int t)] at q
    rw [hg, integral_const_mul, q, mul_zero]
  have i : Integrable ψ (pos L) := ((eg_of (gψ 0)).mem t).integrable (by norm_num)
  refine ⟨fun x => ψ x + -(∫ y, ψ y ∂pos L), fun n => (gψ n).add (Gx.const n _), (gψ 4).add (Gx.const 4 _), fun x => ?_, ?_⟩
  · rw [gen_add_const, e, z, sub_zero, hg]
  · rw [integral_add i (integrable_const _)]; simp

/-- The limit is unique. -/
theorem lim_unique (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {a a' : E → ℝ} (ha : Lim L l a) (ha' : Lim L l a') : a' = a := by
  haveI := h.prob
  obtain ⟨c, hc⟩ := langevin_unique h hD ha.gr ha'.gr fun x => by rw [ha.eq, ha'.eq]
  have i : Integrable a (pos L) := ((eg_of ha.gr).mem h).integrable (by norm_num)
  have e := ha'.mean
  simp only [hc] at e
  rw [integral_add i (integrable_const _), ha.mean] at e
  have c0 : c = 0 := by simpa using e
  funext x; rw [hc, c0, add_zero]

/-- **`thm:clean-general`(iv).** On a smooth confined target both equations have solutions. The leading bias `⟨a_S, f⟩` at the length `S` is `⟨a₀, f⟩ + O(S²)` for
every continuous `f` that grows at most exponentially. For every smooth `f` whose derivatives grow at most exponentially, `⟨a₀, f⟩ = -D E [φ X²ψ_f]`, and with the
term `-(D/12) S² E [(a₀ + φ) X⁴ψ_f]` the error is `O(S⁴)`. -/
theorem clean_smooth (h : Smo L m b) (hD : 2 ≤ Module.finrank ℝ E) (hl : Scheme L l) : ∃ (S₀ : ℝ) (a : ℝ → E → ℝ) (a₀ : E → ℝ), 0 < S₀ ∧ S₀ ≤ 1 ∧
    (∀ S, 0 < S → S ≤ S₀ → Sol L l S (a S) ∧ (∀ a', Sol L l S a' → a' = a S) ∧ ∀ f, Eg f → HasBias L l S f (∫ x, a S x * f x ∂pos L)) ∧
    (∀ n, Gx n a₀) ∧ Lim L l a₀ ∧ (∀ a', Lim L l a' → a' = a₀) ∧
    (∃ C : ℝ, ∀ S, 0 < S → S ≤ S₀ → √(∫ x, (a S x - a₀ x) ^ 2 ∂pos L) ≤ C * S ^ 2) ∧
    (∀ f, Eg f → ∃ C : ℝ, ∀ S, 0 < S → S ≤ S₀ → |∫ x, a S x * f x ∂pos L - ∫ x, a₀ x * f x ∂pos L| ≤ C * S ^ 2) ∧
    ∀ f : E → ℝ, (∀ n, Gx n f) → ∃ ψ : E → ℝ, (∀ n, Gx n ψ) ∧ (∀ x, gen L ψ x = f x - ∫ y, f y ∂pos L) ∧
      ∫ x, a₀ x * f x ∂pos L = d0 L l ψ ∧
      ∃ C : ℝ, ∀ S, 0 < S → S ≤ S₀ → |∫ x, a S x * f x ∂pos L - (d0 L l ψ + S ^ 2 * d2 L l a₀ ψ)| ≤ C * S ^ 4 := by
  obtain ⟨M, Γ, t⟩ := h.tame
  obtain ⟨S₀, a, S00, S01, H, -, K⟩ := clean_general t hD (h.gx 6) hl
  obtain ⟨a₀, g0, h0⟩ := lim_exists h hD l
  obtain ⟨k1, k2, k3, k4⟩ := K a₀ h0
  refine ⟨S₀, a, a₀, S00, S01, H, g0, h0, fun a' h' => lim_unique t hD h0 h', k1, k2, fun f hf => ?_⟩
  obtain ⟨ψ, gψ, e⟩ := langevin_poisson h hD hf
  exact ⟨ψ, gψ, e, k3 f ψ (gψ 4) e, k4 f ψ (gψ 6) e⟩

/-- **The average over the records of a trajectory on a smooth confined target.** -/
theorem average_smooth (h : Smo L m b) (hD : 2 ≤ Module.finrank ℝ E) (hl : Scheme L l) : ∃ (S₀ : ℝ) (a₀ : E → ℝ), 0 < S₀ ∧ S₀ ≤ 1 ∧ Lim L l a₀ ∧
    ∀ f : E → ℝ, Gx 6 f → ∃ C : ℝ, ∀ S, 0 < S → S ≤ S₀ → ∀ a, Sol L l S a →
      ∀ μ : ℕ → Measure E, (∀ᶠ K : ℕ in atTop, IsProbabilityMeasure (μ K) ∧ Tk L l S K ∘ₘ μ K = μ K) → ∀ᶠ K : ℕ in atTop,
        |(∑ k ∈ Finset.range K, ∫ x, ∫ y, f y ∂Tk L l ((k + 1 : ℕ) * (S / K)) (k + 1) x ∂μ K) / K - ∫ y, f y ∂pos L -
          (S / K) ^ 2 * (∫ x, a x * f x ∂pos L - S ^ 4 / 180 * ∫ z, (a₀ z.1 + ph L l z) * Xk L (fun p => f p.1) 4 z ∂rho L)| ≤ C * S ^ 6 * (S / K) ^ 2 := by
  obtain ⟨M, Γ, t⟩ := h.tame
  obtain ⟨S₀, S00, S01, H⟩ := GapPoisson.average t hD (h.gx 6) hl
  obtain ⟨a₀, -, h0⟩ := lim_exists h hD l
  exact ⟨S₀, a₀, S00, S01, h0, H a₀ h0⟩

end RTS.OverClean
