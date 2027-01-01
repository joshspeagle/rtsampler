import RTS.Accuracy.BiasSize.NoiseTermGradient

/-!
# The field of the noise term for independent draws (paper: `prop:bias-size`)

A batch of `B = 2 N` independent draws with errors `ξ` is split into two halves. The third moment of its mean error and the
covariance of its estimate with its mean error are both `T₃ / B²`, where `T₃` is the third moment of the error of one draw.
Hence `X = Σ₁ s / (4 B) - (1 / (3 B²)) E[(⟨ξ, v⟩² - |ξ|²) ξ]`, and its second moment has a closed form.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff

namespace RTS.ExplThird

open BatchVar ExplNoise ExplGrad KineticRefresh StepExpansion GaussIBP
open CutSharp (nv Rb pp)
open StepSplitting (SC_snd)

section draws
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι J : Type*} [Fintype ι] [Fintype J] [DecidableEq J] {w : ι → ℝ} {ξ : ι → E}

/-- A factor of mean zero whose draw appears nowhere else. -/
theorem Ex_zero (w1 : ∑ i, w i = 1) (l : J) {h : ι → ℝ} (mh : ∑ x, w x * h x = 0) (F : (J → ι) → ℝ)
    (hF : ∀ β x, F (Function.update β l x) = F β) : Ex w (fun β => F β * h (β l)) = 0 := by
  rw [← Ex_one w1 l]
  have : ∀ β : J → ι, ∑ x, w x * (F (Function.update β l x) * h (Function.update β l x l)) = 0 := fun β => by
    simp only [hF, Function.update_self]
    have : ∀ x, w x * (F β * h x) = F β * (w x * h x) := fun x => by ring
    simp only [this, ← mul_sum, mh, mul_zero]
  simp only [this]; exact Ex_const w1 0

theorem Ex_two (w1 : ∑ i, w i = 1) (f : ι → ℝ) {h : ι → ℝ} (mh : ∑ x, w x * h x = 0) :
    Ex w (fun β : J → ι => (∑ j, f (β j)) * ∑ l, h (β l)) = Fintype.card J * ∑ x, w x * (f x * h x) := by
  have e : ∀ β : J → ι, (∑ j, f (β j)) * ∑ l, h (β l) = ∑ j, ∑ l, f (β j) * h (β l) := fun β => sum_mul_sum _ _ _ _
  simp only [e]
  rw [Ex_sum]
  have : ∀ j : J, Ex w (fun β : J → ι => ∑ l, f (β j) * h (β l)) = ∑ x, w x * (f x * h x) := fun j => by
    rw [Ex_sum, sum_eq_single j (fun l _ lj => Ex_zero w1 l mh (fun β => f (β j)) fun β x => by
      rw [Function.update_of_ne (Ne.symm lj)]) (by simp)]
    exact Ex_single w1 j fun x => f x * h x
  simp [this]

theorem Ex_three (w1 : ∑ i, w i = 1) {f g h : ι → ℝ} (mf : ∑ x, w x * f x = 0) (mg : ∑ x, w x * g x = 0)
    (mh : ∑ x, w x * h x = 0) :
    Ex w (fun β : J → ι => (∑ j, f (β j)) * (∑ k, g (β k)) * ∑ l, h (β l)) =
      Fintype.card J * ∑ x, w x * (f x * g x * h x) := by
  have e : ∀ β : J → ι, (∑ j, f (β j)) * (∑ k, g (β k)) * ∑ l, h (β l) =
      ∑ j, ∑ k, ∑ l, f (β j) * g (β k) * h (β l) := fun β => by
    rw [sum_mul_sum, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_mul]; exact sum_congr rfl fun k _ => by rw [mul_sum]
  simp only [e]
  rw [Ex_sum]
  have : ∀ j : J, Ex w (fun β : J → ι => ∑ k, ∑ l, f (β j) * g (β k) * h (β l)) = ∑ x, w x * (f x * g x * h x) := fun j => by
    rw [Ex_sum, sum_eq_single j (fun k _ kj => ?_) (by simp), Ex_sum, sum_eq_single j (fun l _ lj => ?_) (by simp)]
    · exact Ex_single w1 j fun x => f x * g x * h x
    · exact Ex_zero w1 l mh (fun β => f (β j) * g (β j)) fun β x => by rw [Function.update_of_ne (Ne.symm lj)]
    · rw [Ex_sum]
      refine sum_eq_zero fun l _ => ?_
      by_cases lj : l = j
      · subst lj
        have := Ex_zero w1 k mg (fun β : J → ι => f (β l) * h (β l)) fun β x => by rw [Function.update_of_ne (Ne.symm kj)]
        simpa only [mul_right_comm] using this
      · by_cases lk : l = k
        · subst lk
          have := Ex_zero w1 j mf (fun β : J → ι => g (β l) * h (β l)) fun β x => by rw [Function.update_of_ne kj]
          refine Eq.trans ?_ this
          congr 1; funext β; ring
        · exact Ex_zero w1 l mh (fun β => f (β j) * g (β k)) fun β x => by
            rw [Function.update_of_ne (Ne.symm lj), Function.update_of_ne (Ne.symm lk)]
  simp [this]

/-- The third moment `E ⟨ξ, e⟩² ⟨ξ, u⟩`. -/
noncomputable def tri (w : ι → ℝ) (ξ : ι → E) (e u : E) : ℝ := ∑ i, w i * (⟪ξ i, e⟫ ^ 2 * ⟪ξ i, u⟫)

variable (w1 : ∑ i, w i = 1) (hξ : ∑ x, w x • ξ x = 0)
include w1 hξ

omit w1 in
omit [Fintype J] [DecidableEq J] in
theorem mean_in (u : E) : ∑ x, w x * ⟪ξ x, u⟫ = 0 := by
  have := congrArg (fun y => ⟪y, u⟫) hξ
  simpa only [sum_inner, inner_smul_left, conj_trivial, inner_zero_left] using this

omit w1 hξ [DecidableEq J] in
theorem av_in (β : J → ι) (u : E) : ⟪av ξ β, u⟫ = (Fintype.card J : ℝ)⁻¹ * ∑ j, ⟪ξ (β j), u⟫ := by
  rw [av, inner_smul_left, sum_inner, conj_trivial]

/-- The third moment of the mean error of `N` draws. -/
theorem av_three (hN : 1 ≤ Fintype.card J) (e u : E) :
    Ex w (fun β : J → ι => ⟪av ξ β, e⟫ ^ 2 * ⟪av ξ β, u⟫) = tri w ξ e u / Fintype.card J ^ 2 := by
  have n0 : (Fintype.card J : ℝ) ≠ 0 := by have : 0 < Fintype.card J := by omega
                                           exact_mod_cast this.ne'
  have a : ∀ β : J → ι, ⟪av ξ β, e⟫ ^ 2 * ⟪av ξ β, u⟫ = ((Fintype.card J : ℝ)⁻¹ ^ 3) *
      ((∑ j, ⟪ξ (β j), e⟫) * (∑ j, ⟪ξ (β j), e⟫) * ∑ j, ⟪ξ (β j), u⟫) := fun β => by
    rw [av_in, av_in]; ring
  simp only [a]
  rw [Ex_mul, Ex_three w1 (mean_in hξ e) (mean_in hξ e) (mean_in hξ u), tri]
  have : ∀ x, w x * (⟪ξ x, e⟫ * ⟪ξ x, e⟫ * ⟪ξ x, u⟫) = w x * (⟪ξ x, e⟫ ^ 2 * ⟪ξ x, u⟫) := fun x => by ring
  simp only [this]; field_simp

/-- The covariance of the estimate and the mean error of `N` draws. -/
theorem Zh_three (hN : 2 ≤ Fintype.card J) (e u : E) :
    Ex w (fun β : J → ι => ⟪Zh ξ 1 β e, e⟫ * ⟪av ξ β, u⟫) = tri w ξ e u / Fintype.card J ^ 2 := by
  obtain ⟨N, hNN⟩ : ∃ N : ℝ, N = Fintype.card J := ⟨_, rfl⟩
  have N2 : (2 : ℝ) ≤ N := by rw [hNN]; exact_mod_cast hN
  have n0 : N ≠ 0 := by linarith
  have n1 : N - 1 ≠ 0 := by linarith
  have a : ∀ β : J → ι, ⟪Zh ξ 1 β e, e⟫ * ⟪av ξ β, u⟫ =
      (1 / (N ^ 2 * (N - 1))) * ((∑ j, ⟪ξ (β j), e⟫ ^ 2) * ∑ j, ⟪ξ (β j), u⟫) -
      (1 / (N ^ 3 * (N - 1))) * ((∑ j, ⟪ξ (β j), e⟫) * (∑ j, ⟪ξ (β j), e⟫) * ∑ j, ⟪ξ (β j), u⟫) := fun β => by
    have s2 : ∑ j, ⟪ξ (β j) - av ξ β, e⟫ ^ 2 = ∑ j, ⟪ξ (β j), e⟫ ^ 2 - N⁻¹ * (∑ j, ⟪ξ (β j), e⟫) ^ 2 := by
      have : ∀ j, ⟪ξ (β j) - av ξ β, e⟫ ^ 2 = ⟪ξ (β j), e⟫ ^ 2 - 2 * ⟪av ξ β, e⟫ * ⟪ξ (β j), e⟫ + ⟪av ξ β, e⟫ ^ 2 := fun j => by
        rw [inner_sub_left]; ring
      simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, av_in, ← hNN]
      field_simp; ring
    rw [Zh_form, s2, av_in, ← hNN]; field_simp
  simp only [a]
  have t : ∀ x, w x * (⟪ξ x, e⟫ * ⟪ξ x, e⟫ * ⟪ξ x, u⟫) = w x * (⟪ξ x, e⟫ ^ 2 * ⟪ξ x, u⟫) := fun x => by ring
  rw [Ex_sub, Ex_mul, Ex_mul, Ex_two w1 (fun x => ⟪ξ x, e⟫ ^ 2) (mean_in hξ u),
    Ex_three w1 (mean_in hξ e) (mean_in hξ e) (mean_in hξ u)]
  simp only [t]
  change _ * (_ * tri w ξ e u) - _ * (_ * tri w ξ e u) = _
  rw [← hNN]; field_simp

omit hξ w1 in
theorem pair (F G : (J → ι) → ℝ) : ∑ b : (J → ι) × (J → ι), pp (pr w) b * (F b.1 * G b.2) = Ex w F * Ex w G := by
  rw [Fintype.sum_prod_type, Ex, Ex, sum_mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [pp]; ring

theorem av_zero (u : E) : Ex w (fun β : J → ι => ⟪av ξ β, u⟫) = 0 := by
  have := congrArg (fun y => ⟪y, u⟫) (av_mean (J := J) w1 hξ)
  simp only [sum_inner, inner_smul_left, conj_trivial, inner_zero_left] at this
  exact this

/-- **The third moment of the mean error of the batch.** -/
theorem batch_three (hN : 1 ≤ Fintype.card J) (e u : E) :
    ∑ b : (J → ι) × (J → ι), pp (pr w) b * (⟪nv (av ξ) b, e⟫ ^ 2 * ⟪nv (av ξ) b, u⟫) =
      tri w ξ e u / (2 * Fintype.card J) ^ 2 := by
  have one : Ex w (fun _ : J → ι => (1 : ℝ)) = 1 := Ex_const w1 1
  let A : (J → ι) → ℝ := fun β => ⟪av ξ β, e⟫
  let U : (J → ι) → ℝ := fun β => ⟪av ξ β, u⟫
  let I : (J → ι) → ℝ := fun _ => 1
  let A2 : (J → ι) → ℝ := fun β => ⟪av ξ β, e⟫ ^ 2
  let AU : (J → ι) → ℝ := fun β => ⟪av ξ β, e⟫ * ⟪av ξ β, u⟫
  let A2U : (J → ι) → ℝ := fun β => ⟪av ξ β, e⟫ ^ 2 * ⟪av ξ β, u⟫
  have a : ∀ b : (J → ι) × (J → ι), pp (pr w) b * (⟪nv (av ξ) b, e⟫ ^ 2 * ⟪nv (av ξ) b, u⟫) =
      1 / 8 * (pp (pr w) b * (A2U b.1 * I b.2)) + 1 / 8 * (pp (pr w) b * (A2 b.1 * U b.2)) +
      1 / 4 * (pp (pr w) b * (AU b.1 * A b.2)) + 1 / 4 * (pp (pr w) b * (A b.1 * AU b.2)) +
      1 / 8 * (pp (pr w) b * (U b.1 * A2 b.2)) + 1 / 8 * (pp (pr w) b * (I b.1 * A2U b.2)) := fun b => by
    simp only [nv, inner_smul_left, inner_add_left, conj_trivial, A, U, I, A2, AU, A2U]; ring
  simp only [a, sum_add_distrib, ← mul_sum]
  rw [pair A2U I, pair A2 U, pair AU A, pair A AU, pair U A2, pair I A2U, show Ex w I = 1 from one,
    show Ex w A = 0 from av_zero w1 hξ e, show Ex w U = 0 from av_zero w1 hξ u,
    show Ex w A2U = _ from av_three w1 hξ hN e u]
  have n0 : (Fintype.card J : ℝ) ≠ 0 := by have : 0 < Fintype.card J := by omega
                                           exact_mod_cast this.ne'
  field_simp; ring

/-- **The covariance of the estimate and the mean error of the batch.** -/
theorem halves_three (hN : 2 ≤ Fintype.card J) (e u : E) :
    ∑ b : (J → ι) × (J → ι), pp (pr w) b * (⟪e, ((1 / 2 : ℝ) • (Rb ξ 1 b.1 + Rb ξ 1 b.2)) e⟫ * ⟪nv (av ξ) b, u⟫) =
      tri w ξ e u / (2 * Fintype.card J) ^ 2 := by
  have one : Ex w (fun _ : J → ι => (1 : ℝ)) = 1 := Ex_const w1 1
  let Z : (J → ι) → ℝ := fun β => ⟪Zh ξ 1 β e, e⟫
  let U : (J → ι) → ℝ := fun β => ⟪av ξ β, u⟫
  let I : (J → ι) → ℝ := fun _ => 1
  let ZU : (J → ι) → ℝ := fun β => ⟪Zh ξ 1 β e, e⟫ * ⟪av ξ β, u⟫
  have a : ∀ b : (J → ι) × (J → ι), pp (pr w) b * (⟪e, ((1 / 2 : ℝ) • (Rb ξ 1 b.1 + Rb ξ 1 b.2)) e⟫ * ⟪nv (av ξ) b, u⟫) =
      1 / 8 * (pp (pr w) b * (ZU b.1 * I b.2)) + 1 / 8 * (pp (pr w) b * (Z b.1 * U b.2)) +
      1 / 8 * (pp (pr w) b * (U b.1 * Z b.2)) + 1 / 8 * (pp (pr w) b * (I b.1 * ZU b.2)) := fun b => by
    have r : ∀ β : J → ι, Rb ξ 1 β e = (1 / 2 : ℝ) • Zh ξ 1 β e := fun β => rfl
    simp only [nv, _root_.smul_apply, _root_.add_apply, r, inner_smul_right, inner_smul_left, inner_add_right,
      inner_add_left, conj_trivial, Z, U, I, ZU, real_inner_comm e]; ring
  simp only [a, sum_add_distrib, ← mul_sum]
  rw [pair ZU I, pair Z U, pair U Z, pair I ZU, show Ex w I = 1 from one, show Ex w U = 0 from av_zero w1 hξ u,
    show Ex w ZU = _ from Zh_three w1 hξ hN e u]
  have n0 : (Fintype.card J : ℝ) ≠ 0 := by have : 0 < Fintype.card J := by omega
                                           exact_mod_cast this.ne'
  field_simp; ring

/-- The mean of the estimate. -/
theorem halves_mean (hN : 2 ≤ Fintype.card J) (e u : E) :
    ∑ b : (J → ι) × (J → ι), pp (pr w) b * ⟪((1 / 2 : ℝ) • (Rb ξ 1 b.1 + Rb ξ 1 b.2)) e, u⟫ =
      ⟪Cv w ξ e, u⟫ / (2 * Fintype.card J) := by
  have one : Ex w (fun _ : J → ι => (1 : ℝ)) = 1 := Ex_const w1 1
  let Z : (J → ι) → ℝ := fun β => ⟪Zh ξ 1 β e, u⟫
  let I : (J → ι) → ℝ := fun _ => 1
  have a : ∀ b : (J → ι) × (J → ι), pp (pr w) b * ⟪((1 / 2 : ℝ) • (Rb ξ 1 b.1 + Rb ξ 1 b.2)) e, u⟫ =
      1 / 4 * (pp (pr w) b * (Z b.1 * I b.2)) + 1 / 4 * (pp (pr w) b * (I b.1 * Z b.2)) := fun b => by
    have r : ∀ β : J → ι, Rb ξ 1 β e = (1 / 2 : ℝ) • Zh ξ 1 β e := fun β => rfl
    simp only [_root_.smul_apply, _root_.add_apply, r, inner_smul_left, inner_add_left, conj_trivial, Z, I]; ring
  have z : Ex w Z = ⟪Cv w ξ e, u⟫ / Fintype.card J := by
    have := congrArg (fun y => ⟪y, u⟫) (BatchVar.mean (J := J) w1 hξ hN 1 e)
    simp only [sum_inner, inner_smul_left, conj_trivial] at this
    change ∑ β, pr w β * ⟪Zh ξ 1 β e, u⟫ = _
    rw [this]; ring
  simp only [a, sum_add_distrib, ← mul_sum]
  rw [pair Z I, pair I Z, show Ex w I = 1 from one, z]
  have n0 : (Fintype.card J : ℝ) ≠ 0 := by have : 0 < Fintype.card J := by omega
                                           exact_mod_cast this.ne'
  field_simp; ring

end draws

section moment
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {V : E × E → ℝ} {Cv' : ℝ}

/-- The centered quadratic form of a symmetric matrix. -/
noncomputable def qf (A : E →L[ℝ] E) (v : E) : ℝ := ⟪v, A v⟫ - trc A

/-- The mean and the second moment of a centered quadratic form. -/
theorem qf_moment (Q : Quad V Cv') {A : E →L[ℝ] E} (sym : ∀ u v, ⟪A u, v⟫ = ⟪u, A v⟫) :
    Integrable (qf A) (stdGaussian E) ∧ ∫ v, qf A v ∂stdGaussian E = 0 ∧
    Integrable (fun v => qf A v ^ 2) (stdGaussian E) ∧
      ∫ v, qf A v ^ 2 ∂stdGaussian E = 2 * ∑ i, ‖A (stdOrthonormalBasis ℝ E i)‖ ^ 2 := by
  let b := stdOrthonormalBasis ℝ E
  have V0 := Q.nonneg
  obtain ⟨i1, -, i3⟩ := lin_ibp (.of_quad Q) (SC.const V0 (1 : ℝ)) 0 A
  simp only [mul_one, fderiv_fun_const, Pi.zero_apply, _root_.zero_apply, integral_zero] at i1 i3
  -- the form as a function of the state
  let ψ : E × E → ℝ := fun z => qf A z.2
  have sψ : SC V ψ := by
    have := (SC_inner V0 (SC_snd Q) (StepSplitting.SC.clm V0 A (SC_snd Q))).add ((SC.const V0 (trc A)).smul (-1))
    refine cast (congrArg (SC V) (funext fun z => ?_)) this
    simp [ψ, qf, sub_eq_add_neg]
  obtain ⟨j1, j2, j3⟩ := lin_ibp (.of_quad Q) sψ 0 A
  have dψ : ∀ v, fderiv ℝ ψ (0, v) (0, A v) = 2 * ‖A v‖ ^ 2 := fun v => by
    have h1 : HasFDerivAt (fun z : E × E => z.2) (ContinuousLinearMap.snd ℝ E E) ((0 : E), v) := hasFDerivAt_snd
    have h2 : HasFDerivAt (fun z : E × E => A z.2) (A.comp (ContinuousLinearMap.snd ℝ E E)) ((0 : E), v) :=
      (A.comp (ContinuousLinearMap.snd ℝ E E)).hasFDerivAt
    have h3 : HasFDerivAt ψ _ ((0 : E), v) := (h1.inner ℝ h2).sub_const (trc A)
    rw [h3.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply,
      ContinuousLinearMap.coe_snd']
    rw [← sym, real_inner_self_eq_norm_sq]; ring
  have e2 : ∀ v, (⟪v, A v⟫ - trc A) * ψ (0, v) = qf A v ^ 2 := fun v => by simp only [ψ, qf]; ring
  simp only [dψ, e2] at j1 j2 j3
  refine ⟨i1, i3.symm, j1, ?_⟩
  rw [← j3, integral_const_mul]
  have g := (ChainGenerator.gauss_second (((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).comp A).flip.comp A)).2
  congr 1
  refine Eq.trans ?_ (g.trans ?_)
  · refine integral_congr_ae (.of_forall fun v => ?_)
    simp
  · refine sum_congr rfl fun i _ => ?_
    simp

/-- **The second moment of a field** whose components are quadratic in the velocity. -/
theorem quad_moment (Q : Quad V Cv') {F : E → E} (d : E) (G : Fin (Module.finrank ℝ E) → E →L[ℝ] E)
    (h : ∀ v k, ⟪F v, stdOrthonormalBasis ℝ E k⟫ = ⟪d, stdOrthonormalBasis ℝ E k⟫ + qf (G k) v)
    (sym : ∀ k u v, ⟪G k u, v⟫ = ⟪u, G k v⟫) :
    ∫ v, ‖F v‖ ^ 2 ∂stdGaussian E = ‖d‖ ^ 2 + 2 * ∑ k, ∑ i, ‖G k (stdOrthonormalBasis ℝ E i)‖ ^ 2 := by
  let b := stdOrthonormalBasis ℝ E
  have m := fun k => qf_moment Q (sym k)
  have n : ∀ y : E, ‖y‖ ^ 2 = ∑ k, ⟪y, b k⟫ ^ 2 := fun y => by
    rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner]
    exact sum_congr rfl fun k _ => by rw [real_inner_comm y (b k), pow_two]
  have e : ∀ v, ‖F v‖ ^ 2 = ∑ k, (⟪d, b k⟫ ^ 2 + (2 * ⟪d, b k⟫) * qf (G k) v + qf (G k) v ^ 2) := fun v => by
    rw [n]; exact sum_congr rfl fun k _ => by rw [h]; ring
  have i0 : ∀ k, Integrable (fun v => ⟪d, b k⟫ ^ 2 + (2 * ⟪d, b k⟫) * qf (G k) v) (stdGaussian E) := fun k =>
    (integrable_const _).add ((m k).1.const_mul _)
  have i1 : ∀ k, Integrable (fun v => ⟪d, b k⟫ ^ 2 + (2 * ⟪d, b k⟫) * qf (G k) v + qf (G k) v ^ 2) (stdGaussian E) :=
    fun k => (i0 k).add (m k).2.2.1
  simp only [e]
  rw [integral_finsetSum _ fun k _ => i1 k, n d, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [integral_add (i0 k) (m k).2.2.1, integral_add (integrable_const _) ((m k).1.const_mul _), integral_const_mul,
    (m k).2.1, (m k).2.2.2]
  simp

end moment

end RTS.ExplThird
