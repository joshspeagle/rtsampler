import RTS.Dynamics.Flow.FlowMap
import RTS.Dynamics.GaussianPlane.SturmReducedFlow
import RTS.Dynamics.GaussianPlane.RefreshedCosineLaw
import RTS.Dynamics.Flow.BouguerInvariant
import RTS.Basics.MarkovChains.ReversibleChains

/-!
# The reduction of the Gaussian dynamics to `(R, q)` (paper: `prop:reduction`(iii))

`R = |x|²` and `q = x·u`. On the standard Gaussian the bending field is `-c x`. The flip, every drift, every kick, hence
every splitting step and every trajectory (`red_run`), and the exact flow over any arc (`red_flow`) act on `(R, q)`. With the
law of the refreshed cosine this makes the squared radii at the trajectory ends of the refreshed chain a Markov chain with an
explicit kernel (`radial_chain`), which stays in `(0, ∞)` (`radK_pos`, `chain_pos`).
-/

open Real MeasureTheory Measure Set Metric ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace RTS.RadialChain

open Sampler FlowMap RadialLaw ReversibleChain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The reduced state `(R, q) = (|x|², x·u)`. -/
noncomputable def red (z : Phase E) : ℝ × ℝ := (‖z.1‖ ^ 2, ⟪z.1, (z.2 : E)⟫)

theorem red_mem (z : Phase E) : (red z).2 ^ 2 ≤ (red z).1 := by
  have h := abs_real_inner_le_norm z.1 (z.2 : E)
  rw [norm_dir, mul_one] at h
  exact sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2

/-- The flip on the reduced state. -/
def flipR (p : ℝ × ℝ) : ℝ × ℝ := (p.1, -p.2)

/-- **The flip acts on `(R, q)`.** -/
theorem red_flip (z : Phase E) : red (Sampler.flip z) = flipR (red z) := by simp [red, Sampler.flip, flipR]

/-- A drift and a kick of arc `a` on the reduced state. A drift moves `(R, q)` along the parabola `R - q² = const`, and a kick
changes `q` at fixed `R`. -/
noncomputable def subR (c : ℝ) : Sub → ℝ × ℝ → ℝ × ℝ
  | .drift a, p => (p.1 + 2 * a * p.2 + a ^ 2, p.2 + a)
  | .kick a, p => (p.1, (p.2 * cosh (a * c * √p.1) - √p.1 * sinh (a * c * √p.1)) /
      (cosh (a * c * √p.1) - p.2 / √p.1 * sinh (a * c * √p.1)))

/-- A list of drifts and kicks on the reduced state. -/
noncomputable def runR (c : ℝ) : List Sub → ℝ × ℝ → ℝ × ℝ
  | [], p => p
  | m :: l, p => runR c l (subR c m p)

variable {B : Type*} {c : ℝ}

theorem red_drift (a : ℝ) (z : Phase E) : red (z.1 + a • (z.2 : E), z.2) = subR c (.drift a) (red z) := by
  have hu : ⟪(z.2 : E), z.2⟫ = 1 := by rw [real_inner_self_eq_norm_sq, norm_dir]; norm_num
  simp only [red, subR, Prod.mk.injEq]
  constructor
  · rw [norm_add_sq_real, norm_smul, norm_dir, mul_one, real_inner_smul_right, Real.norm_eq_abs, sq_abs]; ring
  · rw [inner_add_left, real_inner_smul_left, hu, mul_one]

theorem red_kick (a : ℝ) (z : Phase E) : red (z.1, KK (a • (-c) • z.1) z.2) = subR c (.kick a) (red z) := by
  simp only [red, subR, Prod.mk.injEq, true_and, Real.sqrt_sq (norm_nonneg z.1)]
  rcases eq_or_ne z.1 0 with h | h
  · simp [h]
  have r0 : ‖z.1‖ ≠ 0 := norm_ne_zero_iff.mpr h
  set e := ‖z.1‖⁻¹ • z.1 with he
  have e1 : ‖e‖ = 1 := by rw [he, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ r0]
  have xe : z.1 = ‖z.1‖ • e := by rw [he, smul_smul, mul_inv_cancel₀ r0, one_smul]
  have w : a • (-c) • z.1 = (-(a * c * ‖z.1‖)) • e := by
    nth_rewrite 1 [xe]
    rw [smul_smul, smul_smul]; congr 1; ring
  have i1 : ∀ v : E, ⟪z.1, v⟫ = ‖z.1‖ * ⟪v, e⟫ := fun v => by
    nth_rewrite 1 [xe]
    rw [real_inner_smul_left, real_inner_comm]
  rw [w, i1, inner_KK_axis e1, cosh_neg, sinh_neg, i1]
  field_simp
  ring_nf

/-- **Trajectories act on `(R, q)`.** Every list of drifts and exact kicks, with the Gaussian bending field `-c x`, moves the
reduced state by the explicit map `runR`. One DKD step is `runR c (DKD h)` and one KDK step is `runR c (KDK h)`. -/
theorem red_run (l : List (Sub × B)) (z : Phase E) :
    red (run (fun (_ : B) (x : E) => (-c) • x) l z) = runR c (l.map Prod.fst) (red z) := by
  induction l generalizing z with
  | nil => rfl
  | cons m l ih =>
    obtain ⟨m, b⟩ := m
    change red (run _ l (act _ (m, b) z)) = runR c (l.map Prod.fst) (subR c m (red z))
    rw [ih]
    congr 1
    cases m with
    | drift a => exact red_drift a z
    | kick a => exact red_kick a z

theorem measurable_subR (c : ℝ) (m : Sub) : Measurable (subR c m) := by
  cases m with
  | drift a =>
    change Measurable fun p : ℝ × ℝ => (p.1 + 2 * a * p.2 + a ^ 2, p.2 + a)
    fun_prop
  | kick a =>
    change Measurable fun p : ℝ × ℝ => (p.1, (p.2 * cosh (a * c * √p.1) - √p.1 * sinh (a * c * √p.1)) /
      (cosh (a * c * √p.1) - p.2 / √p.1 * sinh (a * c * √p.1)))
    fun_prop

theorem measurable_runR (c : ℝ) (l : List Sub) : Measurable (runR c l) := by
  induction l with
  | nil => exact measurable_id
  | cons m l ih => exact ih.comp (measurable_subR c m)

/-- Drifts and kicks keep `q² < R`. -/
theorem subR_mem (c : ℝ) (m : Sub) {p : ℝ × ℝ} (h : p.2 ^ 2 < p.1) : (subR c m p).2 ^ 2 < (subR c m p).1 := by
  cases m with
  | drift a => simp only [subR]; nlinarith
  | kick a =>
    simp only [subR]
    have R0 : 0 < p.1 := lt_of_le_of_lt (sq_nonneg _) h
    set r := √p.1 with hr
    have r0 : 0 < r := Real.sqrt_pos.mpr R0
    have r2 : p.1 = r ^ 2 := (Real.sq_sqrt R0.le).symm
    set t := a * c * r
    have w : p.2 = r * (p.2 / r) := by field_simp
    set ω := p.2 / r
    have w1 : ω ^ 2 < 1 := by
      rw [w, r2, mul_pow] at h
      nlinarith [sq_pos_of_pos r0]
    have cs := cosh_sq t
    have c0 := cosh_pos t
    have d0 : cosh t - ω * sinh t ≠ 0 := fun h0 => by
      have : cosh t ^ 2 = ω ^ 2 * sinh t ^ 2 := by rw [← mul_pow, ← sub_eq_zero.mp h0]
      nlinarith [sq_nonneg (sinh t)]
    rw [w, r2, div_pow, div_lt_iff₀ (by positivity)]
    have : r ^ 2 * (cosh t - ω * sinh t) ^ 2 - (r * ω * cosh t - r * sinh t) ^ 2 = r ^ 2 * (1 - ω ^ 2) := by
      linear_combination r ^ 2 * (1 - ω ^ 2) * cs
    nlinarith [mul_pos (sq_pos_of_pos r0) (sub_pos.mpr w1)]

theorem runR_mem (c : ℝ) (l : List Sub) {p : ℝ × ℝ} (h : p.2 ^ 2 < p.1) : (runR c l p).2 ^ 2 < (runR c l p).1 := by
  induction l generalizing p with
  | nil => exact h
  | cons m l ih => exact ih (subR_mem c m h)

/-! ### The exact flow -/

/-- The solution of `eq:Rq` at time `t` from `p = (R₀, q₀)` with `q₀² ≤ R₀`. -/
noncomputable def flowR (c t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  open Classical in if h : p.2 ^ 2 ≤ p.1 then (SturmFlow.exists_flow c (R₀ := p.1) (q₀ := p.2) h).choose t else p

theorem flowR_spec (c : ℝ) {p : ℝ × ℝ} (h : p.2 ^ 2 ≤ p.1) :
    flowR c 0 p = p ∧ ∀ t, HasDerivAt (fun t => flowR c t p) (SturmFlow.field c (flowR c t p)) t := by
  have s := (SturmFlow.exists_flow c (R₀ := p.1) (q₀ := p.2) h).choose_spec
  have e : (fun t => flowR c t p) = (SturmFlow.exists_flow c (R₀ := p.1) (q₀ := p.2) h).choose := by
    funext t; simp only [flowR, dif_pos h]
  exact ⟨(congrFun e 0).trans s.1, fun t => by rw [e, congrFun e t]; exact s.2 t⟩

theorem flowR_unique {z : ℝ → ℝ × ℝ} (hz : ∀ t, HasDerivAt z (SturmFlow.field c (z t)) t) (h : (z 0).2 ^ 2 ≤ (z 0).1)
    (t : ℝ) : z t = flowR c t (z 0) :=
  congrFun (SturmFlow.flow_unique hz (flowR_spec c h).2 (flowR_spec c h).1.symm) t

/-- The Gaussian bending field. -/
def pull (c : ℝ) (x : E) : E := (-c) • x

theorem pull_lip (c : ℝ) : LocallyLipschitz (pull c : E → E) :=
  (lipschitzWith_smul (-c)).locallyLipschitz

/-- A ray of the Gaussian field is a ray of `GaussianReduction`. -/
theorem radialRay {γ : ℝ → Phase E} (h : IsRay (pull c) γ) :
    RadialRay c (fun r => r / 2) (fun _ => 1 / 2) (fun t => (γ t).1) fun t => ((γ t).2 : E) where
  dg r := (hasDerivAt_id r).div_const 2
  dx t := (h t).1
  du t := by
    refine (h t).2.congr_deriv ?_
    simp only [tang, pull, real_inner_smul_right, real_inner_comm]
    module
  unit t := norm_dir _

theorem red_deriv {γ : ℝ → Phase E} (h : IsRay (pull c) γ) (t : ℝ) :
    HasDerivAt (fun t => red (γ t)) (SturmFlow.field c (red (γ t))) t := by
  refine ((radialRay h).hasDerivAt_R t).prodMk (((radialRay h).hasDerivAt_q t).congr_deriv ?_)
  simp only [red]; ring

/-- **The exact flow acts on `(R, q)`** through the solution of `eq:Rq`. -/
theorem red_flow [FiniteDimensional ℝ E] (c t : ℝ) (z : Phase E) : red (flow (pull c) t z) = flowR c t (red z) := by
  have r := isRay_flow (pull_lip (E := E) c) z
  have h0 : red (flow (pull c) 0 z) = red z := by rw [flow_zero (pull_lip c)]
  have := flowR_unique (red_deriv r) (by rw [h0]; exact red_mem z) t
  rwa [h0] at this

/-- The flow keeps `q² < R`. -/
theorem flowR_mem (c t : ℝ) {p : ℝ × ℝ} (h : p.2 ^ 2 < p.1) : (flowR c t p).2 ^ 2 < (flowR c t p).1 := by
  obtain ⟨z0, hz⟩ := flowR_spec c h.le
  have hd : ∀ t, HasDerivAt (fun t => ((flowR c t p).1 - (flowR c t p).2 ^ 2) * exp (-(c * (flowR c t p).1))) 0 t := fun t => by
    have h1 := SturmFlow.fst_deriv hz t
    have h2 := SturmFlow.snd_deriv hz t
    refine ((h1.fun_sub (h2.fun_pow 2)).fun_mul (h1.const_mul c).fun_neg.exp).congr_deriv ?_
    norm_num; ring
  have k := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t 0
  simp only [z0] at k
  have : 0 < ((flowR c t p).1 - (flowR c t p).2 ^ 2) * exp (-(c * (flowR c t p).1)) := by
    rw [k]; exact mul_pos (sub_pos.mpr h) (exp_pos _)
  linarith [pos_of_mul_pos_left this (exp_pos _).le]

/-- A plane state with given `(R, q)`. -/
noncomputable def sec (p : ℝ × ℝ) : Phase (EuclideanSpace ℝ (Fin 2)) :=
  (!₂[√p.1, 0], ProductStart.dir ⟨!₂[1, 0], by simp [EuclideanSpace.norm_eq]⟩ !₂[p.2 / √p.1, √(1 - p.2 ^ 2 / p.1)])

theorem measurable_sec : Measurable sec := by
  have h1 : Measurable fun p : ℝ × ℝ => (!₂[√p.1, 0] : EuclideanSpace ℝ (Fin 2)) := by
    refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun i => ?_)
    fin_cases i
    · simp; fun_prop
    · simp
  have h2 : Measurable fun p : ℝ × ℝ => (!₂[p.2 / √p.1, √(1 - p.2 ^ 2 / p.1)] : EuclideanSpace ℝ (Fin 2)) := by
    refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun i => ?_)
    fin_cases i
    · simp; fun_prop
    · simp; fun_prop
  exact h1.prodMk ((ProductStart.dir_meas _).comp h2)

theorem red_sec {p : ℝ × ℝ} (h : p.2 ^ 2 ≤ p.1) : red (sec p) = p := by
  have R0 : 0 ≤ p.1 := (sq_nonneg _).trans h
  rcases R0.eq_or_lt with h0 | h0
  · have q0 : p.2 = 0 := by nlinarith [sq_nonneg p.2]
    ext
    · simp [red, sec, ← h0]
    · simp [red, sec, ← h0, q0, PiLp.inner_apply]
  have r0 : 0 < √p.1 := Real.sqrt_pos.mpr h0
  have r2 : √p.1 ^ 2 = p.1 := Real.sq_sqrt R0
  have w1 : p.2 ^ 2 / p.1 ≤ 1 := (div_le_one h0).mpr h
  have n1 : ‖(!₂[p.2 / √p.1, √(1 - p.2 ^ 2 / p.1)] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    simp [div_pow, r2, Real.sq_sqrt (sub_nonneg.mpr w1)]
  have v0 : (!₂[p.2 / √p.1, √(1 - p.2 ^ 2 / p.1)] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun h => by simp [h] at n1
  ext
  · simp only [red, sec]
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
    simp [r2]
  · simp only [red, sec]
    rw [ProductStart.dir_of _ v0, n1, inv_one, one_smul]
    simp [PiLp.inner_apply]
    field_simp

theorem measurable_flowR (c t : ℝ) : Measurable (flowR c t) := by
  have e : flowR c t = fun p => open Classical in
      if p.2 ^ 2 ≤ p.1 then red (flow (pull c) t (sec p)) else p := by
    funext p
    by_cases h : p.2 ^ 2 ≤ p.1
    · rw [if_pos h, red_flow, red_sec h]
    · rw [if_neg h, flowR, dif_neg h]
  have m : Measurable (red : Phase (EuclideanSpace ℝ (Fin 2)) → ℝ × ℝ) := by unfold red; fun_prop
  rw [e]
  exact Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop))
    (m.comp ((measurable_flow_right (pull_lip c) t).comp measurable_sec)) measurable_id

/-! ### The chain of the squared radii -/

section chain

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem measurable_red : Measurable (red : Phase E → ℝ × ℝ) := by unfold red; fun_prop

/-- The refreshed chain at the trajectory ends: draw a uniform direction and apply the trajectory map `Ψ`. -/
noncomputable def ends (Ψ : Phase E → Phase E) : Kernel E E :=
  (Kernel.id ×ₖ Kernel.const E (unif E)).map fun z => (Ψ z).1

theorem ends_apply {Ψ : Phase E → Phase E} (hΨ : Measurable Ψ) (x : E) :
    ends Ψ x = (unif E).map fun u : Dir E => (Ψ (x, u)).1 := by
  have m1 : Measurable fun z : Phase E => (Ψ z).1 := measurable_fst.comp hΨ
  rw [ends, Kernel.map_apply _ m1, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, dirac_prod,
    Measure.map_map m1 measurable_prodMk_left]
  rfl

theorem ends_markov [Nontrivial E] {Ψ : Phase E → Phase E} (hΨ : Measurable Ψ) : IsMarkovKernel (ends Ψ) := by
  unfold ends
  exact Kernel.IsMarkovKernel.map _ (measurable_fst.comp hΨ)

/-- The kernel of the squared radii: from `R`, draw `ω` with the density proportional to `(1 - ω²)^{(D-3)/2}`, set
`q = √R ω`, and apply the reduced trajectory map `Φ`. -/
noncomputable def radK (D : ℕ) (Φ : ℝ × ℝ → ℝ × ℝ) : Kernel ℝ ℝ :=
  (Kernel.id ×ₖ Kernel.const ℝ (cosLaw D)).map fun p => (Φ (p.1, √p.1 * p.2)).1

theorem measurable_start {Φ : ℝ × ℝ → ℝ × ℝ} (hΦ : Measurable Φ) : Measurable fun p : ℝ × ℝ => (Φ (p.1, √p.1 * p.2)).1 :=
  measurable_fst.comp (hΦ.comp (by fun_prop))

theorem measurable_from {Φ : ℝ × ℝ → ℝ × ℝ} (hΦ : Measurable Φ) (R : ℝ) : Measurable fun w : ℝ => (Φ (R, √R * w)).1 :=
  measurable_fst.comp (hΦ.comp (by fun_prop))

theorem radK_apply {D : ℕ} (hD : 2 ≤ D) {Φ : ℝ × ℝ → ℝ × ℝ} (hΦ : Measurable Φ) (R : ℝ) :
    radK D Φ R = (cosLaw D).map fun w => (Φ (R, √R * w)).1 := by
  have := cosLaw_prob hD
  rw [radK, Kernel.map_apply _ (measurable_start hΦ), Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, dirac_prod,
    Measure.map_map (measurable_start hΦ) measurable_prodMk_left]
  rfl

theorem radK_markov {D : ℕ} (hD : 2 ≤ D) {Φ : ℝ × ℝ → ℝ × ℝ} (hΦ : Measurable Φ) : IsMarkovKernel (radK D Φ) := by
  have := cosLaw_prob hD
  unfold radK
  exact Kernel.IsMarkovKernel.map _ (measurable_start hΦ)

/-- The squared radius after one trajectory depends on the start `x` through `|x|²` only, with the kernel `radK`. -/
theorem ends_radius (hD : 2 ≤ Module.finrank ℝ E) {Ψ : Phase E → Phase E} (hΨ : Measurable Ψ) {Φ : ℝ × ℝ → ℝ × ℝ}
    (hΦ : Measurable Φ) (h : ∀ z, red (Ψ z) = Φ (red z)) (x : E) :
    (ends Ψ x).map (fun y => ‖y‖ ^ 2) = radK (Module.finrank ℝ E) Φ (‖x‖ ^ 2) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have := cosLaw_prob hD
  have m1 : Measurable fun u : Dir E => (Ψ (x, u)).1 := measurable_fst.comp (hΨ.comp measurable_prodMk_left)
  rw [ends_apply hΨ, radK_apply hD hΦ, Measure.map_map (by fun_prop) m1]
  have e : (fun y : E => ‖y‖ ^ 2) ∘ (fun u : Dir E => (Ψ (x, u)).1) = fun u : Dir E => (Φ (‖x‖ ^ 2, ⟪x, (u : E)⟫)).1 := by
    funext u; exact congrArg Prod.fst (h (x, u))
  rw [e]
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have m2 : Measurable fun u : Dir E => ⟪x, (u : E)⟫ / ‖x‖ := by fun_prop
    rw [← law_cosine_of hD hx, Measure.map_map (measurable_from hΦ _) m2]
    congr 1
    funext u
    simp only [Function.comp_apply, Real.sqrt_sq (norm_nonneg x)]
    rw [mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hx)]

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {Q : Measure Ω} [IsProbabilityMeasure Q] {ℱ : Filtration ℕ m0} {μ : Measure E}
  [IsProbabilityMeasure μ] {x : ℕ → Ω → E}

/-- **`prop:reduction`(iii), the Markov chain.** Let `x₀, x₁, …` be the refreshed chain at the ends of the trajectories `Ψ`,
where `Ψ` acts on `(R, q)` through `Φ`. Given the whole past, `|x_{k+1}|²` has the law `radK (|x_k|²)`. -/
theorem radial_chain (hD : 2 ≤ Module.finrank ℝ E) {Ψ : Phase E → Phase E} (hΨ : Measurable Ψ) {Φ : ℝ × ℝ → ℝ × ℝ}
    (hΦ : Measurable Φ) (h : ∀ z, red (Ψ z) = Φ (red z)) (C : Chain Q ℱ (ends Ψ) μ x) :
    Chain Q ℱ (radK (Module.finrank ℝ E) Φ) (μ.map fun y => ‖y‖ ^ 2) fun k ω => ‖x k ω‖ ^ 2 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have := ends_markov hΨ
  have mn : Measurable fun y : E => ‖y‖ ^ 2 := by fun_prop
  refine ⟨fun k => mn.comp (C.adapted k), ?_, fun k A hA F hF => ?_⟩
  · rw [← C.start, Measure.map_map mn (C.meas 0)]; rfl
  · have := C.next k _ (mn hA) F hF
    refine (Eq.trans ?_ this).trans (lintegral_congr fun ω => ?_)
    · rfl
    · rw [← ends_radius hD hΨ hΦ h, Measure.map_apply mn hA]

/-- The kernel of the squared radii maps `(0, ∞)` into itself, when the reduced trajectory keeps `q² < R`. -/
theorem radK_pos {D : ℕ} (hD : 2 ≤ D) {Φ : ℝ × ℝ → ℝ × ℝ} (hΦ : Measurable Φ)
    (hp : ∀ p : ℝ × ℝ, p.2 ^ 2 < p.1 → (Φ p).2 ^ 2 < (Φ p).1) {R : ℝ} (hR : 0 < R) : radK D Φ R (Ioi 0) = 1 := by
  have := cosLaw_prob hD
  have := radK_markov hD hΦ
  rw [← prob_compl_eq_zero_iff measurableSet_Ioi, radK_apply hD hΦ,
    Measure.map_apply (measurable_from hΦ R) measurableSet_Ioi.compl]
  have h0 : cosLaw D (Ioo (-1) 1)ᶜ = 0 := by
    rw [cosLaw, Measure.smul_apply, weight]
    have : (volume.restrict (Ioo (-1 : ℝ) 1)) (Ioo (-1) 1)ᶜ = 0 := by
      rw [Measure.restrict_apply measurableSet_Ioo.compl, compl_inter_self, measure_empty]
    rw [withDensity_absolutelyContinuous _ _ this, smul_zero]
  refine measure_mono_null (fun w hw => ?_) h0
  intro hw'
  refine hw ?_
  have : (√R * w) ^ 2 < R := by
    rw [mul_pow, Real.sq_sqrt hR.le]
    have : w ^ 2 < 1 := by nlinarith [hw'.1, hw'.2]
    nlinarith
  exact lt_of_le_of_lt (sq_nonneg _) (hp (R, √R * w) this)

/-- The refreshed chain never visits the origin, so the squared radii stay in `(0, ∞)`. -/
theorem chain_pos (hD : 2 ≤ Module.finrank ℝ E) {Ψ : Phase E → Phase E} (hΨ : Measurable Ψ) {Φ : ℝ × ℝ → ℝ × ℝ}
    (hΦ : Measurable Φ) (h : ∀ z, red (Ψ z) = Φ (red z)) (hp : ∀ p : ℝ × ℝ, p.2 ^ 2 < p.1 → (Φ p).2 ^ 2 < (Φ p).1)
    (C : Chain Q ℱ (ends Ψ) μ x) (h0 : μ {0} = 0) (k : ℕ) : ∀ᵐ ω ∂Q, 0 < ‖x k ω‖ ^ 2 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have := ends_markov hΨ
  have C' := radial_chain hD hΨ hΦ h C
  have mn : Measurable fun y : E => ‖y‖ ^ 2 := by fun_prop
  induction k with
  | zero =>
    have : ∀ᵐ y ∂μ, y ≠ 0 := by rw [ae_iff]; simpa using h0
    rw [← C.start] at this
    filter_upwards [ae_of_ae_map (C.meas 0).aemeasurable this] with ω hω
    positivity
  | succ k ih =>
    have := C'.next k (Ioi 0)ᶜ measurableSet_Ioi.compl Set.univ MeasurableSet.univ
    rw [Set.univ_inter, Measure.restrict_univ] at this
    rw [ae_iff]
    refine Eq.trans ?_ (this.trans ?_)
    · rfl
    · refine lintegral_eq_zero_of_ae_eq_zero ?_
      filter_upwards [ih] with ω hω
      have := radK_markov hD hΦ
      exact (prob_compl_eq_zero_iff measurableSet_Ioi).mpr (radK_pos hD hΦ hp hω)

/-- **`prop:reduction`(iii).** On the Gaussian in dimension `D ≥ 2`, with bending field `-c x`, `c = 1/(D-1)`. The flip acts on
`(R, q)` by `(R, -q)`. The DKD step, the KDK step, every trajectory of drifts and exact kicks, and the exact flow over any arc
act on `(R, q)`. For the refreshed chain at the ends of any of these trajectories, the squared radii form a Markov chain with
the kernel `radK`, and they stay in `(0, ∞)` when the start is a.s. not the origin. -/
theorem reduction (hD : 2 ≤ Module.finrank ℝ E) {c : ℝ} (_ : c = 1 / ((Module.finrank ℝ E : ℝ) - 1)) :
    (∀ z : Phase E, red (Sampler.flip z) = flipR (red z)) ∧
    (∀ (h : ℝ) (z : Phase E), red (run (fun (_ : Unit) => pull c) ((DKD h).map fun m => (m, ())) z) = runR c (DKD h) (red z) ∧
      red (run (fun (_ : Unit) => pull c) ((KDK h).map fun m => (m, ())) z) = runR c (KDK h) (red z)) ∧
    (∀ (t : ℝ) (z : Phase E), red (flow (pull c) t z) = flowR c t (red z)) ∧
    (∀ (l : List Sub) (C : Chain Q ℱ (ends (run (fun (_ : Unit) => pull c) (l.map fun m => (m, ())))) μ x),
      Chain Q ℱ (radK (Module.finrank ℝ E) (runR c l)) (μ.map fun y => ‖y‖ ^ 2) (fun k ω => ‖x k ω‖ ^ 2) ∧
        (μ {0} = 0 → ∀ k, ∀ᵐ ω ∂Q, 0 < ‖x k ω‖ ^ 2)) ∧
    ∀ (S : ℝ) (C : Chain Q ℱ (ends (flow (pull c) S)) μ x),
      Chain Q ℱ (radK (Module.finrank ℝ E) (flowR c S)) (μ.map fun y => ‖y‖ ^ 2) (fun k ω => ‖x k ω‖ ^ 2) ∧
        (μ {0} = 0 → ∀ k, ∀ᵐ ω ∂Q, 0 < ‖x k ω‖ ^ 2) := by
  have key : ∀ (l : List Sub) (z : Phase E), red (run (fun (_ : Unit) => pull c) (l.map fun m => (m, ())) z) =
      runR c l (red z) := fun l z => by
    have := red_run (c := c) (l.map fun m => (m, ())) z
    rw [List.map_map] at this
    simp only [Function.comp_def, List.map_id'] at this
    exact this
  have mg : Measurable fun p : E × Unit => pull c p.1 := by unfold pull; fun_prop
  refine ⟨red_flip, fun h z => ⟨key _ z, key _ z⟩, red_flow c, fun l C => ?_, fun S C => ?_⟩
  · have m := (measurable_run' (g := fun (_ : Unit) => pull c) mg (l.map fun m => (m, ()))).1
    exact ⟨radial_chain hD m (measurable_runR c l) (key l) C,
      chain_pos hD m (measurable_runR c l) (key l) (fun p => runR_mem c l) C⟩
  · have m := measurable_flow_right (pull_lip (E := E) c) S
    exact ⟨radial_chain hD m (measurable_flowR c S) (red_flow c S) C,
      chain_pos hD m (measurable_flowR c S) (red_flow c S) (fun p => flowR_mem c S) C⟩

end chain

end RTS.RadialChain
