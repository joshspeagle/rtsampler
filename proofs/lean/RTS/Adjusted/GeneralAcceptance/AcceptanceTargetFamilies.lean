import RTS.Adjusted.GeneralAcceptance.AcceptanceRidge
import RTS.Directional.MiniBatchBias.LogisticRegressionBias

/-!
# Three families of targets in the class of the acceptance theorem (paper: `cor:acceptance-examples`)

Each family is a case of `AccExRidge.Ridge`, and the constants `M` and `N` are explicit.
* `normal`: normal laws with the precision `P`, `M = ‖P‖` and `N = 0`.
* `product`: laws with independent coordinates and the densities `e^{-φᵢ}`, `M = sup |φᵢ''|` and `N = sup |φᵢ'''|`.
* `logistic`: the posterior of logistic regression with a normal prior, `M = λ + Λ/4` and `N = β Λ/10`, where `Λ` is the largest eigenvalue of
  `∑ᵢ aᵢ aᵢᵀ` and `β` the largest length of a row. `logistic_ratio` gives `N ≤ (4/5) M^{3/2}` for every data set.

The module `AccExMix` has a fourth family, mixtures of two normal laws. `AccEx` applies the theorem to all of them.
-/

open MeasureTheory Real
open scoped RealInnerProductSpace

namespace RTS.AccExClass

open AccDefs AccExRidge LogisticBias

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A continuous potential that grows at least quadratically has an integrable density. -/
theorem int_of_growth {U : E → ℝ} (cU : Continuous U) {c B : ℝ} (c0 : 0 < c) (h : ∀ x, c * ‖x‖ ^ 2 - B ≤ U x) : Integrable fun x => exp (-U x) := by
  refine ((MinibatchInstances.gauss_int (E := E) c0).const_mul (exp B)).mono' (by fun_prop) (.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), ← exp_add]
  exact exp_le_exp.mpr (by linarith [h x])

omit [MeasurableSpace E] [BorelSpace E] in
theorem cont_pot {ι : Type*} [Fintype ι] {P : E →L[ℝ] E} {a : ι → E} {ψ : ι → ℝ → ℝ} (c : ∀ n, Continuous (ψ n)) : Continuous (pot P a ψ) := by
  unfold pot
  exact ((P.continuous.inner continuous_id).div_const 2).add (continuous_finsetSum _ fun n _ => (c n).comp (continuous_const.inner continuous_id))

/-! ### Normal laws -/

/-- **Normal laws** with the precision `P`, `0 < P ≤ M`: here `N = 0`. -/
theorem normal {P : E →L[ℝ] E} (sym : ∀ x y, ⟪P x, y⟫ = ⟪x, P y⟫) {m M : ℝ} (m0 : 0 < m) (low : ∀ x, m * ‖x‖ ^ 2 ≤ ⟪P x, x⟫) (M0 : 0 < M) (hP : ‖P‖ ≤ M) :
    Smo (fun x => ⟪P x, x⟫ / 2) (fun x => -P x) M 0 := by
  have R : Ridge P (fun _ : Empty => (0 : E)) (fun _ _ => 0) M 0 0 0 0 :=
    { sym := sym, quad := hP, C3 := fun n => n.elim, snd := fun n => n.elim, thd := fun n => n.elim, len := fun n => n.elim, frame := by simp,
      m₂0 := le_rfl, m₃0 := le_rfl, A0 := le_rfl, Λ0 := le_rfl, pos := by simpa using M0
      int := int_of_growth (cont_pot fun n => n.elim) (c := m / 2) (B := 0) (by positivity) fun x => by simp [pot]; linarith [low x] }
  have eU : pot P (fun _ : Empty => (0 : E)) (fun _ _ => 0) = fun x => ⟪P x, x⟫ / 2 := by ext x; simp [pot]
  have es : sco P (fun _ : Empty => (0 : E)) (fun _ _ => 0) = fun x => -P x := by ext1 x; simp [sco]
  have h := R.smo
  rw [eU, es] at h
  simpa using h

/-! ### Independent coordinates -/

/-- **Laws with independent coordinates.** Coordinate `i` has a density proportional to `e^{-φᵢ}` with `|φᵢ''| ≤ M` and `|φᵢ'''| ≤ N`. -/
theorem product {k : ℕ} {φ : Fin k → ℝ → ℝ} (C3 : ∀ i, ContDiff ℝ 3 (φ i)) {M N : ℝ} (M0 : 0 < M) (N0 : 0 ≤ N) (snd : ∀ i t, |iteratedDeriv 2 (φ i) t| ≤ M)
    (thd : ∀ i t, |iteratedDeriv 3 (φ i) t| ≤ N) (int : ∀ i, Integrable fun t => exp (-φ i t)) :
    Smo (fun x : EuclideanSpace ℝ (Fin k) => ∑ i, φ i (x i)) (fun x => WithLp.toLp 2 fun i => -deriv (φ i) (x i)) M N := by
  have b : ∀ (i : Fin k) (x : EuclideanSpace ℝ (Fin k)), ⟪EuclideanSpace.single i (1 : ℝ), x⟫ = x i := fun i x => by
    simp [EuclideanSpace.inner_single_left]
  have eU : pot (0 : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)) (fun i => EuclideanSpace.single i (1 : ℝ)) φ = fun x => ∑ i, φ i (x i) := by
    ext x; simp [pot, b]
  have es : sco (0 : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)) (fun i => EuclideanSpace.single i (1 : ℝ)) φ =
      fun x => WithLp.toLp 2 fun i => -deriv (φ i) (x i) := by
    ext x j; simp [sco, b, Finset.sum_apply, Pi.single_apply]
  have iE : Integrable fun x : EuclideanSpace ℝ (Fin k) => exp (-∑ i, φ i (x i)) := by
    have h : Integrable fun x : Fin k → ℝ => ∏ i, exp (-φ i (x i)) := Integrable.fintype_prod (f := fun i t => exp (-φ i t)) int
    have h2 := (PiLp.volume_preserving_ofLp (Fin k)).integrable_comp h.aestronglyMeasurable |>.mpr h
    refine h2.congr (.of_forall fun x => ?_)
    simp [← exp_sum, Finset.sum_neg_distrib]
  have R : Ridge (0 : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)) (fun i => EuclideanSpace.single i (1 : ℝ)) φ 0 M N 1 1 :=
    { sym := by simp, quad := by simp, C3 := C3, snd := snd, thd := thd, len := fun n => by simp
      frame := fun x => by simp [b, EuclideanSpace.real_norm_sq_eq]
      m₂0 := M0.le, m₃0 := N0, A0 := zero_le_one, Λ0 := zero_le_one, pos := by simpa using M0
      int := by rw [eU]; exact iE }
  have h := R.smo
  rw [eU, es] at h
  simpa using h

/-! ### Logistic regression -/

theorem logit1 (y t : ℝ) : HasDerivAt (fun t => log (1 + exp (-(y * t)))) (-(sigmoid (-(y * t)) * y)) t := by
  have h1 : HasDerivAt (fun t => 1 + exp (-(y * t))) (exp (-(y * t)) * -y) t :=
    ((((hasDerivAt_id t).const_mul y).neg.congr_deriv (by simp)).exp).const_add 1
  refine (h1.log (by positivity)).congr_deriv ?_
  rw [sigmoid_def, neg_neg]
  have h2 : exp (y * t) * exp (-(y * t)) = 1 := by rw [← exp_add]; simp
  field_simp
  linear_combination (-y) * h2

theorem logit2 {y : ℝ} (hy : y = 1 ∨ y = -1) (t : ℝ) : HasDerivAt (fun t => -(sigmoid (-(y * t)) * y)) (sigmoid t * (1 - sigmoid t)) t := by
  rcases hy with rfl | rfl
  · have e : (fun t => -(sigmoid (-(1 * t)) * 1)) = fun t => sigmoid t - 1 := funext fun t => by rw [one_mul, sigmoid_neg]; ring
    rw [e]; exact (hasDerivAt_sigmoid t).sub_const 1
  · have e : (fun t => -(sigmoid (-(-1 * t)) * -1)) = fun t => sigmoid t := funext fun t => by ring_nf
    rw [e]; exact hasDerivAt_sigmoid t

theorem logit3 (t : ℝ) : HasDerivAt (fun t => sigmoid t * (1 - sigmoid t)) (sigmoid t * (1 - sigmoid t) * (1 - 2 * sigmoid t)) t := by
  refine ((hasDerivAt_sigmoid t).mul ((hasDerivAt_sigmoid t).const_sub 1)).congr_deriv ?_
  ring

/-- The second and the third derivative of the logistic loss are at most `1/4` and `1/10`. -/
theorem logit_bound (t : ℝ) : |sigmoid t * (1 - sigmoid t)| ≤ 1 / 4 ∧ |sigmoid t * (1 - sigmoid t) * (1 - 2 * sigmoid t)| ≤ 1 / 10 := by
  have h0 := sigmoid_pos t
  have h1 := sigmoid_lt_one t
  obtain ⟨p, hp⟩ : ∃ p, p = sigmoid t := ⟨_, rfl⟩
  rw [← hp] at h0 h1 ⊢
  have q0 : 0 < p * (1 - p) := mul_pos h0 (by linarith)
  refine ⟨by rw [abs_of_pos q0]; nlinarith [sq_nonneg (p - 1 / 2)], ?_⟩
  refine abs_le_of_sq_le_sq ?_ (by norm_num)
  have e : (p * (1 - p) * (1 - 2 * p)) ^ 2 = (p * (1 - p)) ^ 2 * (1 - 4 * (p * (1 - p))) := by ring
  rw [e]
  nlinarith [mul_nonneg (sq_nonneg (p * (1 - p) - 1 / 6)) (by linarith : (0 : ℝ) ≤ p * (1 - p) + 1 / 12)]

/-- The negative log posterior of logistic regression with the features `a i`, the labels `y i = ±1` and the prior `N(0, 1/lam)`. -/
noncomputable def nlp {ι : Type*} [Fintype ι] (a : ι → E) (y : ι → ℝ) (lam : ℝ) (x : E) : ℝ :=
  ∑ i, log (1 + exp (-(y i * ⟪a i, x⟫))) + lam / 2 * ‖x‖ ^ 2

section

variable {ι : Type*} [Fintype ι] {a : ι → E} {y : ι → ℝ} {lam β Λ : ℝ}

/-- **Logistic regression with a normal prior** is in the class with `M = λ + Λ/4` and `N = β Λ/10`. -/
theorem logistic (hy : ∀ i, y i = 1 ∨ y i = -1) (l0 : 0 < lam) (β0 : 0 ≤ β) (hβ : ∀ i, ‖a i‖ ≤ β) (Λ0 : 0 ≤ Λ)
    (hΛ : ∀ x, ∑ i, ⟪a i, x⟫ ^ 2 ≤ Λ * ‖x‖ ^ 2) : Smo (nlp a y lam) (full (fun i => score (a i) (y i)) lam) (lam + 1 / 4 * Λ) (1 / 10 * Λ * β) := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ι → ℝ → ℝ, ψ = fun i t => log (1 + exp (-(y i * t))) := ⟨_, rfl⟩
  have h1 : ∀ i t, HasDerivAt (ψ i) (-(sigmoid (-(y i * t)) * y i)) t := fun i t => by rw [hψ]; exact logit1 (y i) t
  have it := fun i => iter (h1 i) (logit2 (hy i)) logit3
  have eU : pot (lam • ContinuousLinearMap.id ℝ E) a ψ = nlp a y lam := by
    ext x; simp only [pot, nlp, hψ, smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left, real_inner_self_eq_norm_sq]; ring
  have es : sco (lam • ContinuousLinearMap.id ℝ E) a ψ = full (fun i => score (a i) (y i)) lam := by
    ext1 x
    simp only [sco, full, score, (it _).1, smul_apply, ContinuousLinearMap.id_apply, neg_smul, Finset.sum_neg_distrib]
    abel
  have R : Ridge (lam • ContinuousLinearMap.id ℝ E) a ψ lam (1 / 4) (1 / 10) β Λ :=
    { sym := fun x z => by simp [real_inner_smul_left, real_inner_smul_right]
      quad := by
        refine ContinuousLinearMap.opNorm_le_bound _ l0.le fun x => ?_
        simp [norm_smul, abs_of_pos l0]
      C3 := fun i => smooth_of (h1 i) (logit2 (hy i)) logit3 (by have := continuous_sigmoid; fun_prop)
      snd := fun i t => by rw [(it i).2.1]; exact (logit_bound t).1
      thd := fun i t => by rw [(it i).2.2]; exact (logit_bound t).2
      len := hβ, frame := hΛ, m₂0 := by norm_num, m₃0 := by norm_num, A0 := β0, Λ0 := Λ0, pos := by positivity
      int := by
        refine int_of_growth (cont_pot fun i => (continuous_iff_continuousAt.mpr fun t => (h1 i t).continuousAt)) (c := lam / 2) (B := 0) (by positivity) fun x => ?_
        rw [eU, nlp]
        have : 0 ≤ ∑ i, log (1 + exp (-(y i * ⟪a i, x⟫))) := Finset.sum_nonneg fun i _ => log_nonneg (by linarith [exp_pos (-(y i * ⟪a i, x⟫))])
        linarith }
  have h := R.smo
  rwa [eU, es] at h

/-- **For every data set the ratio of the two constants is at most `4/5`**, if `β` is at most `√Λ`, which is possible by `AccExRidge.len_le`. -/
theorem logistic_ratio (l0 : 0 < lam) (Λ0 : 0 ≤ Λ) (hβ : β ≤ √Λ) : 1 / 10 * Λ * β ≤ 4 / 5 * (lam + 1 / 4 * Λ) ^ (3 / 2 : ℝ) := by
  have h := ratio l0.le (m₂ := 1 / 4) (m₃ := 1 / 10) (by norm_num) (by norm_num) Λ0 hβ
  have e : (1 / 4 : ℝ) ^ (3 / 2 : ℝ) = 1 / 8 := by
    rw [pow_eq (by norm_num), show √(1 / 4 : ℝ) = 1 / 2 by rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num]; exact sqrt_sq (by norm_num)]; norm_num
  rw [e] at h
  exact h.trans (le_of_eq (by norm_num))

end

end RTS.AccExClass
