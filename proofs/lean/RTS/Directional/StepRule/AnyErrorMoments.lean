import RTS.Directional.NoiseLimit.NoiseLimitMatrix
import RTS.Directional.StepRule.TwoHalvesDamping
import RTS.Directional.StepRule.FiniteWeights

/-!
# One half of a batch whose errors have any law (paper: `thm:rule`, `thm:automatic`)

The files on the damping from two halves of a batch use errors with finitely many values. One step of the algorithm uses the law of a half
only through means of products of a few functions of the half. This file lists these functions (`Qc`) and replaces the half by one with
finitely many values that has the same means.

* `aff`: the affine functions of a random vector. `Qc`: the functions of one half that enter one step.
* `HalfLaw`: a half with any law and finite second moments. It has the fields of `CutSharp.Half`, with a probability measure in place of
  weights.
* `HalfLaw.finite`: **finitely many values with the same means**, by `FiniteWeights.exists_weights`.
* `HalfLaw.pair_sum`: the same for functions of two independent halves.
-/

open MeasureTheory ProbabilityTheory Finset Real
open RTS.CutSharp RTS.NoiseLimit RTS.DampCov
open scoped RealInnerProductSpace

namespace RTS.AnyError

/-! ### Affine functions of a random vector -/

section affine

variable {Ω V : Type*} [AddCommGroup V] [Module ℝ V] {X : Ω → V}

/-- The space of the affine functions `f (X ω) + t` of `X`. -/
def aff (X : Ω → V) : Submodule ℝ (Ω → ℝ) :=
  LinearMap.range (LinearMap.pi fun ω => (Module.Dual.eval ℝ V (X ω)).comp (LinearMap.fst ℝ (Module.Dual ℝ V) ℝ) + LinearMap.snd ℝ _ ℝ)

theorem mem_aff (f : V →ₗ[ℝ] ℝ) (t : ℝ) : (fun ω => f (X ω) + t) ∈ aff X := ⟨(f, t), rfl⟩

theorem one_mem_aff : (1 : Ω → ℝ) ∈ aff X := by
  have := mem_aff (X := X) 0 1
  convert this using 1
  funext ω; simp

theorem aff_fg [FiniteDimensional ℝ V] : (aff X).FG := by
  rw [aff, LinearMap.range_eq_map]; exact Module.Finite.fg_top.map _

end affine

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The damping matrix `1 - X/2` from the capped estimates of the two halves. -/
noncomputable def Kd (P Q : E →L[ℝ] E) : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - (1 / 2 : ℝ) • Xm P Q

theorem Kd_apply (P Q : E →L[ℝ] E) (u : E) :
    Kd P Q u = u - (1 / 4 : ℝ) • (P u + Q u) - (1 / 32 : ℝ) • (P (P u) - P (Q u) - (Q (P u) - Q (Q u))) := by
  change u - (1 / 2 : ℝ) • Xm P Q u = _
  rw [Xm_apply, map_sub, map_sub]; module

/-- The entry `x · D y` as a linear function of the matrix `D`. -/
noncomputable def entry (x y : E) : (E →L[ℝ] E) →ₗ[ℝ] ℝ := ((innerSL ℝ x).comp (ContinuousLinearMap.apply ℝ E y)).toLinearMap

theorem entry_self (e : E) (D : E →L[ℝ] E) : entry e e D = ⟪D e, e⟫ := real_inner_comm _ _

theorem Kd_comm (P Q : E →L[ℝ] E) : Kd P Q = Kd Q P := by
  ext u; rw [Kd_apply, Kd_apply]; module

section pairs

variable [FiniteDimensional ℝ E] {Ω : Type*} {C : Ω → E →L[ℝ] E} {v : Ω → E}

/-- The functions of one half that enter one step: the products of two affine functions of the capped estimate, and the affine functions of
the error `v`. -/
def Qc (C : Ω → E →L[ℝ] E) (v : Ω → E) : Submodule ℝ (Ω → ℝ) := aff C * aff C ⊔ aff v

omit [FiniteDimensional ℝ E] in
theorem aff_le : aff C ≤ aff C * aff C := fun f hf => by
  have := Submodule.mul_mem_mul hf (one_mem_aff (X := C)); rwa [mul_one] at this

/-- A linear function of the kick is a function of this kind of each half. -/
theorem kick_mem (P : E →L[ℝ] E) (n e u : E) (h t : ℝ) :
    (fun a => ⟪e, Kd (C a) P u⟫ + h * ⟪e, (1 / 2 : ℝ) • (v a + n)⟫ + t) ∈ Qc C v := by
  let b := stdOrthonormalBasis ℝ E
  let φ : (E →L[ℝ] E) →ₗ[ℝ] ℝ := -(1 / 4 : ℝ) • entry e u + (1 / 32 : ℝ) • entry e (P u) +
    (1 / 32 : ℝ) • (((innerSL ℝ e).comp P).comp (ContinuousLinearMap.apply ℝ E u)).toLinearMap
  have k1 : (fun a => -(1 / 32 : ℝ) * ∑ i, ⟪e, C a (b i)⟫ * ⟪b i, C a u⟫) ∈ aff C * aff C := by
    have : ∑ i, (fun a => entry e (b i) (C a) + 0) * (fun a => entry (b i) u (C a) + 0) ∈ aff C * aff C :=
      Submodule.sum_mem _ fun i _ => Submodule.mul_mem_mul (mem_aff _ _) (mem_aff _ _)
    convert Submodule.smul_mem _ (-(1 / 32 : ℝ)) this using 1
    funext a
    simp only [Pi.smul_apply, Finset.sum_apply, Pi.mul_apply, smul_eq_mul, add_zero]; rfl
  have k2 := aff_le (mem_aff (X := C) φ (⟪e, u⟫ - 1 / 4 * ⟪e, P u⟫ - 1 / 32 * ⟪e, P (P u)⟫ + h / 2 * ⟪e, n⟫ + t))
  have k3 := mem_aff (X := v) ((h / 2) • (innerSL ℝ e).toLinearMap) 0
  unfold Qc
  convert Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.add_mem _ k1 k2)) (Submodule.mem_sup_right k3) using 1
  funext a
  have ex : ∑ i, ⟪e, C a (b i)⟫ * ⟪b i, C a u⟫ = ⟪e, C a (C a u)⟫ := by
    conv_rhs => rw [← b.sum_repr' (C a u), map_sum, inner_sum]
    exact sum_congr rfl fun i _ => by rw [map_smul, real_inner_smul_right, mul_comm]
  simp only [Pi.add_apply]
  rw [ex, Kd_apply]
  change _ = -(1 / 32) * ⟪e, C a (C a u)⟫ + (-(1 / 4) * ⟪e, C a u⟫ + 1 / 32 * ⟪e, C a (P u)⟫ + 1 / 32 * ⟪e, P (C a u)⟫ +
    (⟪e, u⟫ - 1 / 4 * ⟪e, P u⟫ - 1 / 32 * ⟪e, P (P u)⟫ + h / 2 * ⟪e, n⟫ + t)) + (h / 2 * ⟪e, v a⟫ + 0)
  simp only [inner_sub_right, inner_add_right, real_inner_smul_right]; ring

theorem Qc_fg : (Qc C v * Qc C v).FG := by
  have : (Qc C v).FG := (aff_fg.mul aff_fg).sup aff_fg
  exact this.mul this

omit [FiniteDimensional ℝ E] in
/-- The affine functions of the capped estimate and of the error are products of two functions of `Qc`. -/
theorem aff_le_mul : aff C ≤ Qc C v * Qc C v ∧ aff v ≤ Qc C v * Qc C v := by
  have k : Qc C v ≤ Qc C v * Qc C v := fun f hf => by
    have := Submodule.mul_mem_mul hf (show (1 : Ω → ℝ) ∈ Qc C v from Submodule.mem_sup_right one_mem_aff); rwa [mul_one] at this
  exact ⟨fun f hf => k (Submodule.mem_sup_left (aff_le hf)), fun f hf => k (Submodule.mem_sup_right hf)⟩

end pairs

/-! ### One half of a batch -/

section halves

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {R : Ω → E →L[ℝ] E}
  {v : Ω → E} {h : ℝ}

/-- One half of a batch whose errors have any law with finite second moments. `R` is the estimate of the covariance of the kick noise from
this half, and `v` is the error of its mean. This is `CutSharp.Half` with a probability measure in place of finitely many weights. -/
structure HalfLaw (P : Measure Ω) (R : Ω → E →L[ℝ] E) (v : Ω → E) (h : ℝ) : Prop where
  prob : IsProbabilityMeasure P
  /-- The estimate has a mean, -/
  iR : Integrable R P
  /-- the capped estimate is measurable, -/
  mC : Measurable fun a => cutm (3 / 2) (R a)
  mv : Measurable v
  /-- and the error has finite second moments. -/
  lv : MemLp v 2 P
  sym : ∀ a x y, ⟪R a x, y⟫ = ⟪x, R a y⟫
  nn : ∀ a x, 0 ≤ ⟪R a x, x⟫
  /-- The error has mean zero, -/
  hv : ∫ a, v a ∂P = 0
  /-- and the mean of the estimate is half the covariance of `h v`. -/
  unb : ∀ e, ∫ a, ⟪R a e, e⟫ ∂P = 1 / 2 * ∫ a, (h * ⟪e, v a⟫) ^ 2 ∂P

omit [MeasurableSpace E] [BorelSpace E] in
theorem cap_norm {B : E →L[ℝ] E} (sB : ∀ x y, ⟪B x, y⟫ = ⟪x, B y⟫) (nB : ∀ x, 0 ≤ ⟪B x, x⟫) : ‖cutm (3 / 2) B‖ ≤ 3 / 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x => ?_
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [cutm, CutRule.diag_norm, mul_pow, ← (AlgoTwo.eb B).sum_sq_norm_inner_right x, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [norm_eq_abs, sq_abs]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (le_min (AlgoTwo.ev_nonneg sB nB i) (by norm_num)) (min_le_right _ _) 2) (sq_nonneg _)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Kd_norm {A B : E →L[ℝ] E} (hA : ‖A‖ ≤ 3 / 2) (hB : ‖B‖ ≤ 3 / 2) : ‖Kd A B‖ ≤ 3 := by
  have d : ‖A - B‖ ≤ 3 := (norm_sub_le _ _).trans (by linarith)
  have s : ‖(1 / 2 : ℝ) • (A + B)‖ ≤ 3 / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith [norm_add_le A B]
  have q : ‖(1 / 16 : ℝ) • (A - B).comp (A - B)‖ ≤ 9 / 16 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    have := ((A - B).opNorm_comp_le (A - B)).trans (mul_le_mul d d (norm_nonneg _) (by norm_num))
    linarith
  have x : ‖Xm A B‖ ≤ 33 / 16 := (norm_add_le _ _).trans (by linarith)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  linarith [ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := E)]

namespace HalfLaw

variable (T : HalfLaw P R v h)
include T

omit [BorelSpace E] in
theorem cap (a : Ω) : ‖cutm (3 / 2) (R a)‖ ≤ 3 / 2 := cap_norm (T.sym a) (T.nn a)

/-- The functions that enter one step have finite second moments. -/
theorem memLp_Qc {f : Ω → ℝ} (hf : f ∈ Qc (fun a => cutm (3 / 2) (R a)) v) : MemLp f 2 P := by
  have := T.prob
  -- affine functions of the capped estimate are bounded
  have b : ∀ f ∈ aff fun a => cutm (3 / 2) (R a), AEStronglyMeasurable f P ∧ ∃ K, ∀ a, |f a| ≤ K := by
    rintro _ ⟨⟨φ, t⟩, rfl⟩
    have c : Continuous φ := φ.continuous_of_finiteDimensional
    refine ⟨((c.measurable.comp T.mC).add_const t).aestronglyMeasurable, ‖LinearMap.toContinuousLinearMap φ‖ * (3 / 2) + |t|, fun a => ?_⟩
    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    exact ((LinearMap.toContinuousLinearMap φ).le_opNorm _).trans (mul_le_mul_of_nonneg_left (T.cap a) (norm_nonneg _))
  obtain ⟨g, hg, k, hk, rfl⟩ := Submodule.mem_sup.mp hf
  refine MemLp.add ?_ ?_
  · refine Submodule.mul_induction_on hg (fun x hx y hy => ?_) fun x y hx hy => hx.add hy
    obtain ⟨mx, K, hK⟩ := b x hx
    obtain ⟨my, L, hL⟩ := b y hy
    refine MemLp.of_bound (mx.mul my) (K * L) (.of_forall fun a => ?_)
    rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul]
    exact mul_le_mul (hK a) (hL a) (abs_nonneg _) ((abs_nonneg _).trans (hK a))
  · obtain ⟨⟨φ, t⟩, rfl⟩ := hk
    exact ((LinearMap.toContinuousLinearMap φ).comp_memLp' T.lv).add (memLp_const t)

theorem integrable_sq {f : Ω → ℝ} (hf : f ∈ Qc (fun a => cutm (3 / 2) (R a)) v * Qc (fun a => cutm (3 / 2) (R a)) v) : Integrable f P := by
  have := T.prob
  exact Submodule.mul_induction_on hf (fun x hx y hy => (T.memLp_Qc hx).integrable_mul (T.memLp_Qc hy)) fun x y hx hy => hx.add hy

omit [BorelSpace E] in
/-- The affine functions of the estimate `R` are integrable. -/
theorem integrable_aff {f : Ω → ℝ} (hf : f ∈ aff R) : Integrable f P := by
  have := T.prob
  obtain ⟨⟨φ, t⟩, rfl⟩ := hf
  exact ((LinearMap.toContinuousLinearMap φ).integrable_comp T.iR).add (integrable_const t)

/-- **A half with finitely many values that has the same means.** The means of the functions in any space `M` of finite dimension of
integrable functions are the same too, if `M` contains the affine functions of `R`. -/
theorem finite {M : Submodule ℝ (Ω → ℝ)} (fM : M.FG) (iM : ∀ f ∈ M, Integrable f P) (hM : aff R ≤ M) : ∃ (n : ℕ) (μ : Fin n → ℝ)
    (a : Fin n → Ω),
    Half μ (fun i => R (a i)) (fun i => v (a i)) h ∧ (∀ f ∈ M, ∑ i, μ i * f (a i) = ∫ ω, f ω ∂P) ∧
    ∀ f ∈ Qc (fun a => cutm (3 / 2) (R a)) v * Qc (fun a => cutm (3 / 2) (R a)) v, ∑ i, μ i * f (a i) = ∫ ω, f ω ∂P := by
  have := T.prob
  obtain ⟨n, μ, a, p0, p1, hW⟩ := FiniteWeights.exists_weights (P := P) (fM.sup (Qc_fg (C := fun a => cutm (3 / 2) (R a)) (v := v)))
    (W := M ⊔ Qc (fun a => cutm (3 / 2) (R a)) v * Qc (fun a => cutm (3 / 2) (R a)) v) fun f hf => by
      obtain ⟨g, hg, k, hk, rfl⟩ := Submodule.mem_sup.mp hf
      exact (iM g hg).add (T.integrable_sq hk)
  have hQ := fun f hf => hW f (Submodule.mem_sup_right hf)
  have lin : ∀ e, (fun ω => ⟪e, v ω⟫) ∈ Qc (fun a => cutm (3 / 2) (R a)) v := fun e => by
    have := mem_aff (X := v) (innerSL ℝ e).toLinearMap 0
    simp only [add_zero] at this
    exact Submodule.mem_sup_right this
  refine ⟨n, μ, a, ⟨p0, p1, fun i => T.sym _, fun i => T.nn _, ?_, fun e => ?_⟩, fun f hf => hW f (Submodule.mem_sup_left hf), hQ⟩
  · refine ext_inner_left ℝ fun e => ?_
    have k := hQ _ (aff_le_mul.2 (mem_aff (X := v) (innerSL ℝ e).toLinearMap 0))
    simp only [add_zero] at k
    change ∑ i, μ i * ⟪e, v (a i)⟫ = ∫ ω, ⟪e, v ω⟫ ∂P at k
    have i : ∫ ω, ⟪e, v ω⟫ ∂P = 0 := by rw [integral_inner (T.lv.integrable one_le_two), T.hv, inner_zero_right]
    rw [inner_zero_right, ← i, ← k, inner_sum]
    exact sum_congr rfl fun j _ => real_inner_smul_right _ _ _
  · have k1 := hW _ (Submodule.mem_sup_left (hM (mem_aff (X := R) (entry e e) 0)))
    simp only [add_zero, entry_self] at k1
    have k2 := hQ _ (Submodule.mul_mem_mul (Submodule.smul_mem _ h (lin e)) (Submodule.smul_mem _ h (lin e)))
    simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, ← sq] at k2
    rw [k2, ← T.unb]; exact k1

omit T in
/-- The mean over two independent halves. -/
theorem pair_sum [IsProbabilityMeasure P] {W : Submodule ℝ (Ω → ℝ)} (iW : ∀ f ∈ W, Integrable f P) {n : ℕ} {μ : Fin n → ℝ} {a : Fin n → Ω}
    (hW : ∀ f ∈ W, ∑ i, μ i * f (a i) = ∫ ω, f ω ∂P) {G : Ω × Ω → ℝ} (iG : Integrable G (P.prod P)) (h1 : ∀ y, (fun x => G (x, y)) ∈ W)
    (h2 : ∀ x, (fun y => G (x, y)) ∈ W) : ∫ b, G b ∂P.prod P = ∑ b : Fin n × Fin n, pp μ b * G (a b.1, a b.2) := by
  rw [integral_prod _ iG]
  simp only [← hW _ (h2 _)]
  rw [integral_finsetSum _ fun j _ => (iW _ (h1 (a j))).const_mul _, Fintype.sum_prod_type_right]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, ← hW _ (h1 _), mul_sum]
  exact sum_congr rfl fun i _ => by rw [pp]; ring

end HalfLaw

end halves

end RTS.AnyError
