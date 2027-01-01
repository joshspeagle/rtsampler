import RTS.Paper.RayTracer.Lemmas
import RTS.Bias.EveryLength.BiasEveryLength
import RTS.Bias.NoisyChain.NoiseStatements
import RTS.Bias.ShortTrajectories.MixturesLogisticRegular

/-!
# Weak-noise tempering (`thm:weak`, Theorem 2)

The paper:

> `η = (D/(D - 1)) σ² h²/12 = (D/(D - 1)) γ_n h/6`. (10)
>
> We call `π` regular if `L` has six continuous derivatives and satisfies the coercivity bound `x · ∇L(x) ≥ m |x|² - b` for constants `m > 0` and `b ∈ ℝ`. We
> also require `∇²L` to be bounded and locally Lipschitz with a local Lipschitz constant growing at most exponentially in `|x|`.
>
> **Theorem 2 (Weak-noise tempering).** Let `π` be regular, and let the gradient errors `ζ` in (7) be standard Gaussian. Run Algorithm 1 with full refreshment
> after trajectories of fixed duration `ϑ = K h`, and fix `σ̄ > 0` and `λ > 0`. For all sufficiently small `h` and all `σ ≤ σ̄`, the trajectory endpoints
> admit a unique stationary distribution `μ` and approach it from every start at a geometric rate per trajectory that does not depend on `h` and `σ`. There is
> a continuous function `a` with `E_π a = 0` such that `E_μ f = E_π f + h² E_π[a f] + η Cov_π(f, L) + o(h²)` (11) uniformly over `σ ≤ σ̄` and all measurable
> functions `f` with `|f(x)| ≤ e^{λ|x|}`. Positions at time `t ≤ ϑ` within a trajectory satisfy (11) uniformly in `t`, with a function `a_t` in place of `a`.
> Multiplying all scores by `1 + η` removes the `η` term.

**Where to look.** `Regular` is the class of targets, `positionLaw` is the distribution of the position after `k` steps of a trajectory,
`StationaryEnds` says what a stationary distribution of the ends is, `shift` is `η`, and `weak_noise` is the theorem. The examples of
regular targets that the paper names are `regular_logistic` and `regular_mixture` at the end.

**Notation.** `E` is `ℝ^D`, `dim E` is `D`, and the target is `π ∝ e^{-L}`. A trajectory is `trajectory true h 0 ŝ K`, that is Algorithm 1
with full refreshes, without partial refreshes and with `K` steps of size `h`. Here `ŝ` is the score with normal errors, multiplied by the
number `r = 1 + χ h²`. The covariance `Cov_π(f, L)` is `cov[f, L; target L]`.

**Differences from the paper.**
* The error `o(h²)` is written out: for every `ε > 0` it is at most `ε h²` for all `h ≤ h₁`, all `σ ≤ σ̄`, all `|χ| ≤ X` and all `f` with `|f(x)| ≤ e^{λ|x|}`,
  where `h₁` depends only on `L`, `D`, `ϑ`, `σ̄`, `X`, `λ` and `ε`. A function with `|f(x)| ≤ A e^{λ|x|}` is `A` times such a function.
* The function `a` for the time `t` after a refresh is written `a t`, and the ends are the case `t = ϑ`. The error is at most `ε h²` for all `k ≤ K`.
* The start of the chain is a point `x`, and the constants `C` and `ρ` do not depend on `x`.
* The scores may have any factor `1 + χ h²`. It replaces `η` by `η - χ h²`. The factor `1 + η` is the case `χ = (D/(D - 1)) σ²/12`.
* The number `σ` may be negative, which does not change the errors.
* The Lipschitz constant of the Hessian is meant for points at a distance of at most one.
* The velocity before the full refresh does not matter, and the definition sets it to zero.

**The conditions can hold**, for example for the standard normal target (`regular_normal`), for logistic regressions and for mixtures.
-/

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace

namespace RTS.Paper.RayTracer

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-! ### Definitions for the statement -/

section Definitions

omit [MeasurableSpace E] [BorelSpace E] in
/-- **Regular targets.** The function `L` has six continuous derivatives, `x · ∇L(x) ≥ m |x|² - b` with `m > 0`, the Hessian is bounded, and
it is locally Lipschitz continuous with a constant that grows at most exponentially. -/
structure Regular (L : E → ℝ) : Prop where
  smooth : ContDiff ℝ 6 L
  growth : ∃ m b : ℝ, 0 < m ∧ ∀ x, m * ‖x‖ ^ 2 - b ≤ ⟪x, gradient L x⟫
  hessian : ∃ M : ℝ, ∀ x, ‖fderiv ℝ (gradient L) x‖ ≤ M
  lipschitz : ∃ C a : ℝ, ∀ x y, ‖y - x‖ ≤ 1 → ‖fderiv ℝ (gradient L) y - fderiv ℝ (gradient L) x‖ ≤ C * exp (a * ‖x‖) * ‖y - x‖

/-- **The distribution of the position after `k` steps** of a trajectory with a full refresh at its start, if the position at the start has
the distribution `μ`. The scores with normal errors are multiplied by the number `r`. -/
noncomputable def positionLaw (L : E → ℝ) (h σ r : ℝ) (k : ℕ) (μ : Measure E) : Measure E :=
  (μ.prod (trajectoryDraws E)).map fun q => (trajectory true h 0 (fun ζ y => r • noisy (score L) σ ζ y) k (q.1, 0) q.2).1

/-- **A stationary distribution of the positions at the ends** of the trajectories: if a trajectory of `K` steps starts at a position with
the distribution `μ`, its end has the distribution `μ` as well. -/
def StationaryEnds (L : E → ℝ) (h σ r : ℝ) (K : ℕ) (μ : Measure E) : Prop := IsProbabilityMeasure μ ∧ positionLaw L h σ r K μ = μ

variable (E) in
/-- **The shift** `η = (D/(D - 1)) σ² h²/12`. -/
noncomputable def shift (σ h : ℝ) : ℝ := dim E / (dim E - 1) * (σ ^ 2 * h ^ 2 / 12)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The two forms of `η` in (10). -/
theorem shift_eq (σ h : ℝ) : shift E σ h = dim E / (dim E - 1) * (noiseFriction σ h * h / 6) := by
  rw [shift, noiseFriction]; ring

end Definitions

/-! ### Regular targets in the archive -/

section Bridge

open Sampler (Phase KK DKD Sub moves run unif cod)
open BiasMain (wt)

/-- A regular `L` grows at least like a square. -/
theorem Regular.lower {L : E → ℝ} (h : Regular L) : ∃ c C : ℝ, 0 < c ∧ ∀ x, c * ‖x‖ ^ 2 - C ≤ L x := by
  obtain ⟨m, b', m0, diss'⟩ := h.growth
  obtain ⟨b, b0, diss⟩ : ∃ b : ℝ, 0 ≤ b ∧ ∀ x, m * ‖x‖ ^ 2 - b ≤ ⟪x, gradient L x⟫ :=
    ⟨|b'|, abs_nonneg _, fun x => by linarith [diss' x, le_abs_self b']⟩
  have cL : Continuous L := h.smooth.continuous
  have dL : Differentiable ℝ L := h.smooth.differentiable (by norm_num)
  obtain ⟨A, hA⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn cL.continuousOn
  have A0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 (by simp))
  refine ⟨m / 4, A + m / 2 + b ^ 2 / m, by positivity, fun x => ?_⟩
  rcases le_or_gt ‖x‖ 1 with hx | hx
  · have h1 := (abs_le.mp (hA x (by simpa using hx))).1
    have h2 : ‖x‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hx
    have h3 : 0 ≤ b ^ 2 / m := by positivity
    nlinarith
  · obtain ⟨r, hr⟩ : ∃ r, r = ‖x‖ := ⟨_, rfl⟩
    rw [← hr] at hx ⊢
    have r0 : 0 < r := by linarith
    obtain ⟨v, hv⟩ : ∃ v : E, v = r⁻¹ • x := ⟨_, rfl⟩
    have nv : ‖v‖ = 1 := by rw [hv, norm_smul, norm_inv, Real.norm_of_nonneg r0.le, ← hr, inv_mul_cancel₀ r0.ne']
    have xv : x = r • v := by rw [hv, smul_smul, mul_inv_cancel₀ r0.ne', one_smul]
    let G : ℝ → ℝ := fun t => L (t • v) - m / 2 * t ^ 2 + b * t
    have dG : ∀ t, HasDerivAt G (⟪gradient L (t • v), v⟫ - m / 2 * (2 * t) + b) t := fun t => by
      have l1 : HasDerivAt (fun t : ℝ => t • v) v t := by simpa using (hasDerivAt_id t).smul_const v
      have l2 := (dL (t • v)).hasGradientAt.hasFDerivAt.comp_hasDerivAt t l1
      have h1 := (l2.sub ((hasDerivAt_pow 2 t).const_mul (m / 2))).add ((hasDerivAt_id t).const_mul b)
      refine h1.congr_deriv ?_
      simp only [InnerProductSpace.toDual_apply_apply]
      norm_num
    have mono : MonotoneOn G (Set.Icc 1 r) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 1 r) (fun t _ => (dG t).continuousAt.continuousWithinAt)
        (fun t _ => (dG t).differentiableAt.differentiableWithinAt) fun t ht => ?_
      rw [interior_Icc] at ht
      have t0 : 0 < t := by linarith [ht.1]
      rw [(dG t).deriv]
      have d := diss (t • v)
      rw [norm_smul, nv, mul_one, Real.norm_of_nonneg t0.le, real_inner_smul_left, real_inner_comm] at d
      have d2 : t * (m * t - b) ≤ t * ⟪gradient L (t • v), v⟫ := by nlinarith [ht.1]
      have := le_of_mul_le_mul_left d2 t0
      linarith
    have g1 := mono (Set.left_mem_Icc.mpr hx.le) (Set.right_mem_Icc.mpr hx.le) hx.le
    simp only [G, one_smul] at g1
    rw [← xv] at g1
    have h1 := (abs_le.mp (hA v (by simp [nv]))).1
    have h2 : b * r ≤ m / 4 * r ^ 2 + b ^ 2 / m := by
      have : 0 ≤ (m / 2 * r - b) ^ 2 / m := by positivity
      have e : (m / 2 * r - b) ^ 2 / m = m / 4 * r ^ 2 - b * r + b ^ 2 / m := by field_simp; ring
      linarith
    nlinarith

theorem Regular.integrable {L : E → ℝ} (h : Regular L) : Integrable fun x => exp (-L x) := by
  obtain ⟨c, C, c0, H⟩ := h.lower
  refine ((BiasTame.expint_aux (E := E) c0 0).const_mul (exp C)).mono' h.smooth.continuous.neg.rexp.aestronglyMeasurable
    (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (exp_pos _).le, ← exp_add]
  exact exp_le_exp.mpr (by linarith [H x])

theorem Regular.mass_pos {L : E → ℝ} (h : Regular L) : 0 < ∫ x, exp (-L x) := integral_exp_pos h.integrable

theorem pos_normalized {L : E → ℝ} (h : Regular L) : BiasKernel.pos (normalized L) = target L := density_normalized h.integrable

/-- A regular target belongs to the class of the archive. -/
theorem Regular.tame {L : E → ℝ} (h : Regular L) : ∃ m b M Γ γ : ℝ, BiasTame.Tame (normalized L) m b M Γ γ := by
  obtain ⟨m, b, m0, diss⟩ := h.growth
  obtain ⟨M, hM⟩ := h.hessian
  obtain ⟨C, a, lip⟩ := h.lipschitz
  have eH : ∀ x, ShadowThm.Hess (normalized L) x = fderiv ℝ (gradient L) x := fun x => by rw [ShadowThm.Hess, gradient_normalized]
  refine ⟨m, |b|, |M| + 1, |C|, |a|, ?_⟩
  exact {
    smooth := h.smooth.add contDiff_const
    m0 := m0
    b0 := abs_nonneg _
    M0 := by positivity
    G0 := abs_nonneg _
    g0 := abs_nonneg _
    diss := fun x => by rw [gradient_normalized]; linarith [diss x, le_abs_self b]
    hess := fun x => by rw [eH]; linarith [hM x, le_abs_self M]
    third := fun x y hxy => by
      rw [eH, eH]
      refine (lip x y hxy).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      exact mul_le_mul (le_abs_self _) (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))) (exp_pos _).le
        (abs_nonneg _)
    mass := by
      simp only [exp_normalized h.integrable]
      rw [← ofReal_integral_eq_lintegral_ofReal (h.integrable.div_const _) (.of_forall fun x => by
        have := h.mass_pos; positivity), integral_div, div_self h.mass_pos.ne', ENNReal.ofReal_one] }

/-- The distribution of the position after `k` steps in the terms of the archive. -/
theorem positionLaw_eq (hD : 2 ≤ Module.finrank ℝ E) {L : E → ℝ} (cs : Continuous (score L)) {h S : ℝ} (h0 : 0 < h) {K : ℕ}
    (hS : S / K = h * √(dim E)) (σ r : ℝ) (k : ℕ) (μ : Measure E) [SFinite μ] :
    positionLaw L h σ r k μ = BiasNoise.Nr (normalized L) S K σ r k ∘ₘ μ := by
  have ms : Measurable fun p : E × E => r • noisy (score L) σ p.1 p.2 := (noisy_meas cs.measurable σ).const_smul r
  have mF : Measurable fun q : E × (E × (ℕ → E × E)) =>
      (trajectory true h 0 (fun ζ y => r • noisy (score L) σ ζ y) k (q.1, 0) q.2).1 := by
    have := (trajectory_meas true h 0 (s := fun ζ y => r • noisy (score L) σ ζ y) ms k).comp
      ((measurable_fst.prodMk measurable_const).prodMk measurable_snd : Measurable fun q : E × (E × (ℕ → E × E)) => ((q.1, (0 : E)), q.2))
    exact this.fst
  have mg : Measurable fun p : E × E => (cod E : ℝ)⁻¹ • r • (ShadowThm.scr (normalized L) p.1 + σ • p.2) := by
    have : ShadowThm.scr (normalized L) = score L := funext fun x => by rw [ShadowThm.scr, gradient_normalized]; rfl
    rw [this]
    exact ((((cs.measurable.comp measurable_fst).add (measurable_snd.const_smul σ))).const_smul r).const_smul _
  have mG : Measurable (BiasKernel.endp (fun (ζ : E) x => (cod E : ℝ)⁻¹ • r • (ShadowThm.scr (normalized L) x + σ • ζ)) (DKD (S / K)) k) :=
    ((Sampler.measurable_moves mg (DKD (S / K)) k).1.comp ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd))).fst
  rw [positionLaw, map_prod_ker μ (trajectoryDraws E) mF]
  refine congrArg (fun κ : Kernel E E => κ ∘ₘ μ) (Kernel.ext fun x => ?_)
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  rw [BiasKernel.ker_apply mF, BiasNoise.Nr, BiasKernel.ker_apply mG]
  have mt : Measurable fun ω : E × (ℕ → E × E) => trajectory true h 0 (fun ζ y => r • noisy (score L) σ ζ y) k (x, 0) ω :=
    (trajectory_meas true h 0 (s := fun ζ y => r • noisy (score L) σ ζ y) ms k).comp measurable_prodMk_left
  have law := congrArg (Measure.map Prod.fst) (trajectory_law hD h0 (s := fun ζ y => r • noisy (score L) σ ζ y) ms (stdGaussian E) x 0 k)
  rw [Measure.map_map measurable_fst mt] at law
  refine law.trans ?_
  have eg : (fun (b : E) y => (dim E - 1)⁻¹ • r • noisy (score L) σ b y) =
      fun (ζ : E) x => (cod E : ℝ)⁻¹ • r • (ShadowThm.scr (normalized L) x + σ • ζ) := by
    funext b y
    rw [cod_eq hD, noisy, ShadowThm.scr, gradient_normalized, score]
  rw [eg, ← hS, Measure.map_map measurable_fst]
  · rfl
  · exact ofUnit_meas.comp ((Sampler.measurable_moves mg (DKD (S / K)) k).1.comp ((measurable_const.prodMk measurable_fst).prodMk
      measurable_snd))

/-- Expectations after `k` steps are iterated integrals. -/
theorem nr_integral {L : E → ℝ} {m b M Γ γ : ℝ} (hD : 2 ≤ Module.finrank ℝ E) (T : BiasTame.Tame L m b M Γ γ) {S : ℝ} (S0 : 0 < S) {K : ℕ}
    (K0 : 0 < K) (σ r : ℝ) {k : ℕ} (hk : k ≤ K) {μ : Measure E} [IsProbabilityMeasure μ] {lam A : ℝ} (l0 : 0 ≤ lam) (A0 : 0 ≤ A)
    (iμ : Integrable (wt lam) μ) {f : E → ℝ} (mf : Measurable f) (hf : ∀ x, |f x| ≤ A * wt lam x) :
    Integrable f (BiasNoise.Nr L S K σ r k ∘ₘ μ) ∧
      ∫ y, f y ∂(BiasNoise.Nr L S K σ r k ∘ₘ μ) = ∫ x, ∫ y, f y ∂BiasNoise.Nr L S K σ r k x ∂μ := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have K1 : (0 : ℝ) < K := by exact_mod_cast K0
  have q0 : (S / K) ^ 2 ≠ 0 := by positivity
  obtain ⟨χ, hχ⟩ : ∃ χ : ℝ, 1 + χ * (S / K) ^ 2 = r := ⟨(r - 1) / (S / K) ^ 2, by field_simp; ring⟩
  have mF : Measurable (BiasExp.Fk L (fun _ => 1) S K σ χ k) := (BiasNoise.rev_k T measurable_const S K σ χ k).mF
  have e : BiasNoise.Nr L S K σ r k = BiasKernel.ker ((unif E).prod (BiasRun.noise E k)) (BiasExp.Fk L (fun _ => 1) S K σ χ k) := by
    rw [← hχ, ← BiasNoise.Nk_Nr]; rfl
  have : IsProbabilityMeasure (BiasRun.noise E k) := by unfold BiasRun.noise; infer_instance
  have i1 : Integrable (fun p => f (BiasExp.Fk L (fun _ => 1) S K σ χ k p)) (μ.prod ((unif E).prod (BiasRun.noise E k))) := by
    refine ((iμ.comp_fst ((unif E).prod (BiasRun.noise E k))).const_mul (A * exp (lam * S))).mono' (mf.comp mF).aestronglyMeasurable
      (.of_forall fun p => ?_)
    have h1 := BiasNoise.path_k (L := L) (g := fun _ => 1) S0.le K σ χ hk p
    rw [Real.norm_eq_abs, mul_assoc, wt, ← exp_add]
    refine (hf _).trans (mul_le_mul_of_nonneg_left ?_ A0)
    exact exp_le_exp.mpr (by nlinarith)
  rw [e]
  constructor
  · rw [← map_prod_ker μ _ mF, integrable_map_measure mf.aestronglyMeasurable mF.aemeasurable]
    exact i1
  · rw [← map_prod_ker μ _ mF, integral_map mF.aemeasurable mf.aestronglyMeasurable, integral_prod _ i1]
    exact integral_congr_ae (.of_forall fun x => (BiasKernel.integral_ker mF mf x).symm)

theorem memLp_of_growth {L : E → ℝ} {m b M Γ γ : ℝ} (T : BiasTame.Tame L m b M Γ γ) {f : E → ℝ} (mf : Measurable f) {A lam : ℝ}
    (hf : ∀ x, |f x| ≤ A * wt lam x) : MemLp f 2 (BiasKernel.pos L) := by
  refine (memLp_two_iff_integrable_sq mf.aestronglyMeasurable).mpr ?_
  refine ((T.expint (lam + lam)).const_mul (A ^ 2)).mono' (mf.pow_const 2).aestronglyMeasurable (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  calc |f x| ^ 2 ≤ (A * wt lam x) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hf x) 2
    _ = A ^ 2 * exp ((lam + lam) * ‖x‖) := by rw [mul_pow, wt, sq (exp _), ← exp_add, add_mul]

/-- The covariance of the archive is the covariance under the target. -/
theorem covL_eq {L : E → ℝ} (h : Regular L) {f : E → ℝ} (mf : Measurable f) {A lam : ℝ} (l0 : 0 < lam)
    (hf : ∀ x, |f x| ≤ A * wt lam x) : BiasNoise.covL (normalized L) f = cov[f, L; target L] := by
  obtain ⟨m, b, M, Γ, γ, T⟩ := h.tame
  have : IsProbabilityMeasure (target L) := by rw [← pos_normalized h]; exact T.prob
  obtain ⟨A', -, hL'⟩ := BiasNoise.L_growth T l0
  have mL : Measurable (normalized L) := T.smooth.continuous.measurable
  have m1 := memLp_of_growth T mf hf
  have m2 := memLp_of_growth T mL hL'
  rw [pos_normalized h] at m1 m2
  have iL : Integrable L (target L) := by
    have := (m2.integrable (by norm_num)).sub (integrable_const (log (∫ y, exp (-L y))))
    refine this.congr (.of_forall fun x => ?_)
    simp [normalized]
  have e := covariance_eq_sub m1 m2
  rw [BiasNoise.covL, pos_normalized h]
  have c : cov[f, normalized L; target L] = cov[f, L; target L] := covariance_add_const_right iL _
  rw [← c, e]
  rfl

/-- The stationary distributions of the ends in the terms of the archive. -/
theorem ends_iff (hD : 2 ≤ Module.finrank ℝ E) {L : E → ℝ} (cs : Continuous (score L)) {h S : ℝ} (h0 : 0 < h) {K : ℕ}
    (hS : S / K = h * √(dim E)) {σ r C ρ M' : ℝ} {V : E → ℝ} {μ₀ : Measure E}
    (e : BiasAbstract.Erg (BiasNoise.Nr (normalized L) S K σ r K) V C ρ M' μ₀) (μ : Measure E) :
    StationaryEnds L h σ r K μ ↔ μ = μ₀ := by
  constructor
  · rintro ⟨p, st⟩
    rw [positionLaw_eq hD cs h0 hS] at st
    exact e.uniq μ p st
  · rintro rfl
    have := e.prob
    exact ⟨e.prob, by rw [positionLaw_eq hD cs h0 hS]; exact e.stat⟩

/-- The distributions after `n` trajectories in the terms of the archive. -/
theorem trajectories_eq (hD : 2 ≤ Module.finrank ℝ E) {L : E → ℝ} (cs : Continuous (score L)) {h S : ℝ} (h0 : 0 < h) {K : ℕ}
    (hS : S / K = h * √(dim E)) (σ r : ℝ) [IsMarkovKernel (BiasNoise.Nr (normalized L) S K σ r K)] (n : ℕ) (x : E) :
    (positionLaw L h σ r K)^[n] (Measure.dirac x) = (BiasNoise.Nr (normalized L) S K σ r K ^ n) x := by
  induction n with
  | zero => rw [Function.iterate_zero, id, pow_zero]; exact (Kernel.id_apply x).symm
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, positionLaw_eq hD cs h0 hS, pow_succ']
    exact (Kernel.comp_apply _ _ x).symm

end Bridge

/-! ### The theorem -/

section Theorem

open Sampler (cod)
open BiasMain (wt)

/-- **Theorem 2 (Weak-noise tempering).** The scores are multiplied by the factor `1 + χ h²`, and the scores themselves are the case `χ = 0`. The class of the
functions `f` is given by `|f(x)| ≤ e^{λ|x|}` for a number `λ > 0`. -/
theorem weak_noise (hD : 2 ≤ Module.finrank ℝ E) {L : E → ℝ} (hL : Regular L) {ϑ σmax X lam : ℝ} (hϑ : 0 < ϑ) (hσ : 0 ≤ σmax) (hX : 0 ≤ X)
    (hlam : 0 < lam) :
    ∃ (h₀ C ρ A : ℝ) (a : ℝ → E → ℝ), 0 < h₀ ∧ 0 < ρ ∧ ρ < 1 ∧
      -- The function `a ϑ` is continuous with the mean zero under the target, and the integrals of `a t f` under the target exist.
      (Continuous (a ϑ) ∧ (∀ x, |a ϑ x| ≤ A * exp (lam * ‖x‖)) ∧ ∫ x, a ϑ x ∂target L = 0) ∧
      (∀ t, 0 ≤ t → ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ exp (lam * ‖x‖)) → Integrable (fun x => a t x * f x) (target L)) ∧
      -- If `h` is small enough, there is exactly one stationary distribution `μ`. From every start `x` the means of all these `f` after `n` trajectories converge
      -- to those under `μ` like `ρⁿ`, where `C` and `ρ` do not depend on `h`, `σ` and `χ`.
      (∀ (K : ℕ) (h σ χ : ℝ), 0 < h → h ≤ h₀ → K * h = ϑ → |σ| ≤ σmax → |χ| ≤ X →
        ∃ μ, (∀ μ', StationaryEnds L h σ (1 + χ * h ^ 2) K μ' ↔ μ' = μ) ∧ ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ exp (lam * ‖x‖)) →
          Integrable f μ ∧ ∀ (n : ℕ) (x : E),
            |∫ y, f y ∂(positionLaw L h σ (1 + χ * h ^ 2) K)^[n] (Measure.dirac x) - ∫ y, f y ∂μ| ≤ C * ρ ^ n * exp (lam * ‖x‖)) ∧
      -- The formula (11) holds uniformly in `σ`, `χ`, and `f`, for the ends with the function `a ϑ`,
      ∀ ε : ℝ, 0 < ε → ∃ h₁ : ℝ, 0 < h₁ ∧ ∀ (K : ℕ) (h σ χ : ℝ) (μ : Measure E), 0 < h → h ≤ h₁ → K * h = ϑ → |σ| ≤ σmax → |χ| ≤ X →
        StationaryEnds L h σ (1 + χ * h ^ 2) K μ → ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ exp (lam * ‖x‖)) →
          |∫ x, f x ∂μ - (∫ x, f x ∂target L + h ^ 2 * ∫ x, a ϑ x * f x ∂target L + (shift E σ h - χ * h ^ 2) * cov[f, L; target L])| ≤ ε * h ^ 2 ∧
          -- and for the positions at the time `k h` after the last refresh with `a (k h)` in place of `a ϑ`.
          ∀ k ≤ K, Integrable f (positionLaw L h σ (1 + χ * h ^ 2) k μ) ∧
            |∫ x, f x ∂positionLaw L h σ (1 + χ * h ^ 2) k μ - (∫ x, f x ∂target L + h ^ 2 * ∫ x, a (k * h) x * f x ∂target L +
              (shift E σ h - χ * h ^ 2) * cov[f, L; target L])| ≤ ε * h ^ 2 := by
  have D0 := dim_pos hD
  have D1 : 0 < dim E - 1 := by linarith [one_lt_dim hD]
  have r0 := root_pos hD
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨m, b, M, Γ, γ, T⟩ := hL.tame
  have cs : Continuous (score L) := by
    have := T.score.lip.continuous
    have e : ShadowThm.scr (normalized L) = score L := funext fun x => by rw [ShadowThm.scr, gradient_normalized]; rfl
    rwa [e] at this
  obtain ⟨S, hS⟩ : ∃ S, S = √(dim E) * ϑ := ⟨_, rfl⟩
  have S0 : 0 < S := by rw [hS]; positivity
  -- The step of the archive.
  have arc : ∀ (K : ℕ) (h : ℝ), 0 < h → K * h = ϑ → 0 < K ∧ S / K = h * √(dim E) ∧ (S / K) ^ 2 = dim E * h ^ 2 := by
    intro K h h0 hK
    have K0 : 0 < K := by
      rcases Nat.eq_zero_or_pos K with rfl | h
      · simp at hK; linarith
      · exact h
    have K1 : (0 : ℝ) < K := by exact_mod_cast K0
    have e : S / K = h * √(dim E) := by rw [hS, ← hK]; field_simp
    exact ⟨K0, e, by rw [e, mul_pow, sq_sqrt D0.le, mul_comm]⟩
  have big : ∀ (N K : ℕ) (h : ℝ), 0 < h → h ≤ ϑ / (N + 1) → K * h = ϑ → N ≤ K := by
    intro N K h h0 h1 hK
    have n0 : (0 : ℝ) < N + 1 := by positivity
    have a : h * (N + 1) ≤ ϑ := (le_div_iff₀ n0).mp h1
    rw [← hK, mul_comm] at a
    have : (N : ℝ) + 1 ≤ K := le_of_mul_le_mul_right a h0
    exact_mod_cast (by linarith : (N : ℝ) ≤ K)
  have factor : ∀ (K : ℕ) (h χ : ℝ), 0 < h → K * h = ϑ → 1 + χ / dim E * (S / K) ^ 2 = 1 + χ * h ^ 2 := by
    intro K h χ h0 hK
    rw [(arc K h h0 hK).2.2]; field_simp
  have small : ∀ χ : ℝ, |χ| ≤ X → |χ / dim E| ≤ X / dim E := fun χ hχ => by
    rw [abs_div, abs_of_pos D0]; exact div_le_div_of_nonneg_right hχ D0.le
  obtain ⟨C, ρ, M', K₀, μ₀, a, erg, pot, est⟩ := ClasMain.const_every T hD S0 hlam hσ (div_nonneg hX D0.le)
  obtain ⟨A, hA⟩ := pot.bd
  have er₀ := erg K₀ le_rfl 0 0 (by simpa using hσ) (by simpa using div_nonneg hX D0.le)
  have rend : (√(dim E) * ϑ) = S := hS.symm
  refine ⟨ϑ / (K₀ + 1), C, ρ, dim E * A, fun t x => dim E * BiasNoise.rcd (normalized L) a (√(dim E) * t) x, by positivity, er₀.r0, er₀.r1,
    ⟨?_, fun x => ?_, ?_⟩, fun t t0 f mf hf => ?_, fun K h σ χ h0 h1 hK s1 x1 => ?_, fun ε ε0 => ?_⟩
  · simp only [rend, BiasNoise.rcd_end pot]; exact pot.cont.const_mul _
  · simp only [rend, BiasNoise.rcd_end pot]
    rw [abs_mul, abs_of_pos D0, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hA x) D0.le
  · simp only [rend, BiasNoise.rcd_end pot]
    rw [integral_const_mul, ← pos_normalized hL, pot.mean, mul_zero]
  · have i := (BiasNoise.rcd_int T hlam pot (mul_nonneg r0.le t0) mf hf).const_mul (dim E)
    rw [pos_normalized hL] at i
    simpa only [mul_assoc] using i
  · have hN := big _ K h h0 h1 hK
    obtain ⟨-, e, -⟩ := arc K h h0 hK
    have E1 := erg K hN σ _ s1 (small χ x1)
    rw [factor K h χ h0 hK] at E1
    refine ⟨_, ends_iff hD cs h0 e E1, fun f mf hf => ⟨E1.int.mono' mf.aestronglyMeasurable (.of_forall hf), fun n x => ?_⟩⟩
    have := BiasNoise.markov_Nr T S K σ (1 + χ * h ^ 2)
    rw [trajectories_eq hD cs h0 e]
    exact E1.dec f mf hf n x
  · obtain ⟨K₁, H⟩ := est (ε / dim E) (by positivity)
    refine ⟨ϑ / ((K₀ + K₁ : ℕ) + 1), by positivity, fun K h σ χ μ h0 h1 hK s1 x1 st f mf hf => ?_⟩
    have hN := big _ K h h0 h1 hK
    obtain ⟨K0, e, q⟩ := arc K h h0 hK
    have E1 := erg K (by omega) σ _ s1 (small χ x1)
    have H := H K (by omega) σ _ s1 (small χ x1)
    rw [factor K h χ h0 hK] at E1 H
    obtain rfl := (ends_iff hD cs h0 e E1 μ).mp st
    have := E1.prob
    have hf' : ∀ x, |f x| ≤ 1 * wt lam x := fun x => by rw [one_mul]; exact hf x
    have main : ∀ k ≤ K, Integrable f (positionLaw L h σ (1 + χ * h ^ 2) k (μ₀ K σ (χ / dim E))) ∧
        |∫ x, f x ∂positionLaw L h σ (1 + χ * h ^ 2) k (μ₀ K σ (χ / dim E)) - (∫ x, f x ∂target L +
          h ^ 2 * ∫ x, dim E * BiasNoise.rcd (normalized L) a (√(dim E) * (k * h)) x * f x ∂target L +
            (shift E σ h - χ * h ^ 2) * cov[f, L; target L])| ≤ ε * h ^ 2 := fun k hk => by
      obtain ⟨i, j⟩ := nr_integral hD T S0 K0 σ (1 + χ * h ^ 2) hk hlam.le zero_le_one E1.int mf hf'
      rw [positionLaw_eq hD cs h0 e]
      refine ⟨i, ?_⟩
      have h3 := H k hk f mf hf
      rw [covL_eq hL mf hlam hf', q, pos_normalized hL, show (k : ℝ) * (S / K) = √(dim E) * (k * h) by rw [e]; ring] at h3
      rw [j]
      simp only [mul_assoc (dim E) _ (f _), integral_const_mul]
      refine le_trans (le_of_eq (congrArg abs ?_)) (h3.trans (le_of_eq (by field_simp)))
      rw [shift, cod_eq hD]
      field_simp
      ring
    refine ⟨?_, main⟩
    have k := (main K le_rfl).2
    rwa [st.2, hK] at k

end Theorem

/-! ### Examples of regular targets -/

section Examples

theorem Regular.of_tame {L : E → ℝ} {C m b M Γ γ : ℝ} (T : BiasTame.Tame (fun x => L x + C) m b M Γ γ) : Regular L := by
  have eg : gradient (fun x => L x + C) = gradient L := by
    funext x
    have : fderiv ℝ (fun x => L x + C) x = fderiv ℝ L x := fderiv_add_const (f := L) _
    rw [gradient, gradient, this]
  have sm := T.smooth.sub (contDiff_const (c := C))
  have d := T.diss
  have hs := T.hess
  have th := T.third
  simp only [ShadowThm.Hess, eg] at d hs th
  exact ⟨by simpa using sm, ⟨m, b, T.m0, d⟩, ⟨M, hs⟩, ⟨Γ, γ, th⟩⟩

/-- **Logistic regressions with a normal prior are regular.** The matrix `A` is the inverse of the covariance matrix of the prior, and
`a i` is the predictor of the observation `i` times the sign `-1` for a success and `1` for a failure. -/
theorem regular_logistic {A : E →L[ℝ] E} (sA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) {m : ℝ} (m0 : 0 < m) (hA : ∀ x, m * ‖x‖ ^ 2 ≤ ⟪x, A x⟫)
    {ι : Type*} [Fintype ι] (a : ι → E) : Regular fun x => ⟪x, A x⟫ / 2 + ∑ i, log (1 + exp ⟪a i, x⟫) := by
  obtain ⟨C, m, b, M, Γ, γ, T⟩ := GapMix.logistic sA m0 hA a
  simp only [add_zero] at T
  exact Regular.of_tame T

/-- **Mixtures of normal distributions with equal covariance matrices are regular.** The matrix `A` is the inverse of the covariance matrix, and the
components have the weights `w i > 0` and the means `μ i`. -/
theorem regular_mixture {A : E →L[ℝ] E} (sA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) {m : ℝ} (m0 : 0 < m) (hA : ∀ x, m * ‖x‖ ^ 2 ≤ ⟪x, A x⟫)
    {ι : Type*} [Fintype ι] [Nonempty ι] {w : ι → ℝ} (hw : ∀ i, 0 < w i) (μ : ι → E) :
    Regular fun x => -log (∑ i, w i * exp (-(⟪x - μ i, A (x - μ i)⟫ / 2))) := by
  obtain ⟨C, m, b, M, Γ, γ, T⟩ := GapMix.mixture sA m0 hA hw μ
  exact Regular.of_tame T

/-- **The standard normal distribution is regular.** -/
theorem regular_normal : Regular fun x : E => ‖x‖ ^ 2 / 2 := by
  have h := regular_logistic (E := E) (A := 1) (fun _ _ => rfl) one_pos (fun x => by simp) (ι := Empty) fun i => i.elim
  simpa using h

end Examples

end RTS.Paper.RayTracer
