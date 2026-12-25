import RTS.Optimality.BoundAttained.NearTargetsMoments
import RTS.Optimality.PositionCovariance.PositionCovExpansion

/-!
# One step with random kicks: the Taylor formula (paper: `thm:optimal`)

`taylor` expands `φ (next e z r₁ r₂)` in the kicks up to the third order, with a remainder of order `e ^ 4`. The terms are written with the derivatives of
`φ` at `z` in the position and in the velocity:
* `lx φ z u`, `lv φ z u`: first derivatives in the position and in the velocity;
* `hv φ z u w`, `mx φ z u w`: second derivatives in the velocity, and one in the position and one in the velocity;
* `cv φ z u`: the third derivative in the velocity in the direction `u`.
By `bil_sum`, `tr_sum` and `cv_sum` the second and third derivatives are sums over an orthonormal basis, so that their means follow from the moments of the
coordinates.

`gat t φ y z` is the generator at the target with the score `s - t p`, with the coefficients at the point `y`. At `y = z.1` it is `genM s G φ + t Hp p φ` (`gat_self`),
and `gat_lip` bounds its change with `y`. The step evaluates the coefficients at the midpoint.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.LamStepForm

open LamDefs LamTame DerivNorm StepExpansion CurveTaylor DuoMatrix ExplGrad
open CovaStep (hv lv hv_apply lv_apply refM_eq)
open ChainStep (mid)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The first derivative in the position. -/
noncomputable def lx (φ : E × E → ℝ) (z : E × E) : E →L[ℝ] ℝ := (fderiv ℝ φ z).comp (ContinuousLinearMap.inl ℝ E E)

/-- The second derivative, once in the position and once in the velocity. -/
noncomputable def mx (φ : E × E → ℝ) (z : E × E) : E →L[ℝ] E →L[ℝ] ℝ :=
  (fderiv ℝ (fderiv ℝ φ) z).bilinearComp (ContinuousLinearMap.inl ℝ E E) (ContinuousLinearMap.inr ℝ E E)

/-- The third derivative in the velocity in one direction. -/
noncomputable def cv (φ : E × E → ℝ) (z : E × E) (u : E) : ℝ := dir ((0 : E), u) (dir (0, u) (dir (0, u) φ)) z

theorem lx_apply (φ : E × E → ℝ) (z : E × E) (u : E) : lx φ z u = fderiv ℝ φ z (u, 0) := rfl

theorem mx_apply (φ : E × E → ℝ) (z : E × E) (u w : E) : mx φ z u w = fderiv ℝ (fderiv ℝ φ) z (u, 0) (0, w) := rfl

/-- Two directional derivatives are the second derivative. -/
theorem dir_two {φ : E × E → ℝ} (h : ContDiff ℝ ∞ φ) (a b z : E × E) : dir a (dir b φ) z = fderiv ℝ (fderiv ℝ φ) z a b := by
  have hf : Differentiable ℝ (fderiv ℝ φ) := (h.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have := ((ContinuousLinearMap.apply ℝ ℝ b).hasFDerivAt.comp z (hf z).hasFDerivAt).fderiv
  exact congrArg (fun L : E × E →L[ℝ] ℝ => L a) this

theorem dir_smul (c : ℝ) (a : E × E) (φ : E × E → ℝ) : dir (c • a) φ = fun y => c * dir a φ y := funext fun y => by
  simp only [dir, map_smul, smul_eq_mul]

theorem dir_mul (c : ℝ) (a : E × E) {φ : E × E → ℝ} (h : ContDiff ℝ ∞ φ) : dir a (fun y => c * φ y) = fun y => c * dir a φ y :=
  funext fun y => by
    rw [dir, fderiv_const_mul (h.differentiable (by simp)).differentiableAt]; rfl

theorem cv_smul {φ : E × E → ℝ} (h : ContDiff ℝ ∞ φ) (z : E × E) (c : ℝ) (u : E) : cv φ z (c • u) = c ^ 3 * cv φ z u := by
  have e : ((0 : E), c • u) = c • ((0 : E), u) := by simp
  have h1 := contDiff_dir ((0 : E), u) h
  have h2 := contDiff_dir ((0 : E), u) h1
  simp only [cv, e, dir_smul, dir_mul c _ h1, dir_mul c _ h2, dir_mul c _ (contDiff_const.mul h2)]
  ring

/-! ### Bounds by the derivatives -/

theorem lin_le {φ : E × E → ℝ} (z a : E × E) : |fderiv ℝ φ z a| ≤ dn 4 φ z * ‖a‖ := by
  refine ((fderiv ℝ φ z).le_opNorm a).trans ?_
  gcongr
  rw [ChainGenerator.norm_fderiv1]; exact le_dn (by norm_num) φ z

theorem bil_le {φ : E × E → ℝ} (z a b : E × E) : |fderiv ℝ (fderiv ℝ φ) z a b| ≤ dn 4 φ z * ‖a‖ * ‖b‖ := by
  refine (ChainGenerator.second_le φ z a b).trans ?_
  gcongr
  exact le_dn (by norm_num) φ z

theorem norm_inl (u : E) : ‖((u, (0 : E)) : E × E)‖ = ‖u‖ := by simp [Prod.norm_def]

theorem lx_le (φ : E × E → ℝ) (z : E × E) (u : E) : |lx φ z u| ≤ dn 4 φ z * ‖u‖ := by
  have := lin_le (φ := φ) z (u, 0); rwa [norm_inl] at this

theorem lv_le (φ : E × E → ℝ) (z : E × E) (u : E) : |lv φ z u| ≤ dn 4 φ z * ‖u‖ := by
  have := lin_le (φ := φ) z (0, u); rwa [StepSplitting.norm_up] at this

theorem hv_le (φ : E × E → ℝ) (z : E × E) (u w : E) : |hv φ z u w| ≤ dn 4 φ z * ‖u‖ * ‖w‖ := by
  have := bil_le (φ := φ) z (0, u) (0, w); rwa [StepSplitting.norm_up, StepSplitting.norm_up] at this

theorem mx_le (φ : E × E → ℝ) (z : E × E) (u w : E) : |mx φ z u w| ≤ dn 4 φ z * ‖u‖ * ‖w‖ := by
  have := bil_le (φ := φ) z (u, 0) (0, w); rwa [norm_inl, StepSplitting.norm_up] at this

/-- Three directional derivatives in the velocity. -/
theorem tri_le {φ : E × E → ℝ} (h : ContDiff ℝ ∞ φ) (z : E × E) {a b c : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) :
    |dir ((0 : E), a) (dir (0, b) (dir (0, c) φ)) z| ≤ dn 4 φ z := by
  have h1 := contDiff_dir ((0 : E), c) h
  have h2 := contDiff_dir ((0 : E), b) h1
  have k0 := norm_le_dn 0 (dir ((0 : E), a) (dir (0, b) (dir (0, c) φ))) z
  have k1 := dn_dir ((0 : E), a) h2 0 z
  have k2 := dn_dir ((0 : E), b) h1 1 z
  have k3 := dn_dir ((0 : E), c) h 2 z
  rw [StepSplitting.norm_up, ha, one_mul] at k1
  rw [StepSplitting.norm_up, hb, one_mul] at k2
  rw [StepSplitting.norm_up, hc, one_mul] at k3
  exact (((k0.trans k1).trans k2).trans k3).trans (dn_mono (by norm_num) φ z)

/-! ### The Taylor formula -/

/-- The terms of the Taylor formula up to the third order. -/
noncomputable def tay (φ : E × E → ℝ) (e : ℝ) (z : E × E) (x₁ x₂ : E) : ℝ :=
  φ z + (lv φ z x₂ + 1 / 2 * hv φ z x₂ x₂ + e ^ 2 * lx φ z (z.2 + (1 / 2 : ℝ) • x₁) + 1 / 6 * cv φ z x₂ +
    e ^ 2 * mx φ z (z.2 + (1 / 2 : ℝ) • x₁) x₂)

/-- **The Taylor formula for one step.** The kick `x₂` of the velocity has the size `e m`, and `B` bounds the derivatives of `φ` along the step. -/
theorem taylor {φ : E × E → ℝ} (h : ContDiff ℝ ∞ φ) {e m B : ℝ} (e0 : 0 < e) (e1 : e ≤ 1) (m1 : 1 ≤ m) {z : E × E} {x₁ x₂ : E}
    (h1 : ‖z.2‖ + ‖x₁‖ ≤ m) (h2 : ‖x₂‖ ≤ e * m) (hB : ∀ d, ‖d‖ ≤ ‖z.2‖ + ‖x₁‖ + ‖x₂‖ → dn 4 φ (z + d) ≤ B) :
    |φ (next e z x₁ x₂) - tay φ e z x₁ x₂| ≤ 21 * (m ^ 4 * B) * e ^ 4 := by
  obtain ⟨b, hb⟩ : ∃ b, b = z.2 + (1 / 2 : ℝ) • x₁ := ⟨_, rfl⟩
  have na : ‖((0 : E), e⁻¹ • x₂)‖ ≤ m := by
    rw [StepSplitting.norm_up, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_le_iff₀ e0]; exact h2
  have nb : ‖((b, (0 : E)) : E × E)‖ ≤ m := by
    rw [norm_inl, hb]
    refine (norm_add_le _ _).trans (le_trans (add_le_add le_rfl ?_) h1)
    rw [norm_smul]; norm_num; linarith [norm_nonneg x₁]
  have c := curve4 h (z := z) (a := ((0 : E), e⁻¹ • x₂)) (b := (b, (0 : E))) e0.le e1 na nb m1 (N := m ^ 4 * B) fun u hu => by
    refine mul_le_mul_of_nonneg_left (hB _ ?_) (by positivity)
    rw [hb]; exact seg_le e0 e1 hu z x₁ x₂
  have n := next_eq e0.ne' z x₁ x₂
  rw [← hb] at n
  rw [← n] at c
  have hx : e • e⁻¹ • x₂ = x₂ := by rw [smul_smul, mul_inv_cancel₀ e0.ne', one_smul]
  have t1 : e * dir ((0 : E), e⁻¹ • x₂) φ z = lv φ z x₂ := by
    conv_rhs => rw [← hx, map_smul, smul_eq_mul]
    rfl
  have t2 : e ^ 2 * dir ((0 : E), e⁻¹ • x₂) (dir (0, e⁻¹ • x₂) φ) z = hv φ z x₂ x₂ := by
    have k : ∀ y : E, hv φ z (e • y) (e • y) = e ^ 2 * hv φ z y y := fun y => by
      simp only [map_smul, _root_.smul_apply, smul_eq_mul]; ring
    have := k (e⁻¹ • x₂)
    rw [hx] at this
    rw [this, dir_two h, hv_apply]
  have t3 : e ^ 3 * dir ((0 : E), e⁻¹ • x₂) (dir (0, e⁻¹ • x₂) (dir (0, e⁻¹ • x₂) φ)) z = cv φ z x₂ := by
    conv_rhs => rw [← hx, cv_smul h]
    rfl
  have t4 : e * dir ((b, (0 : E)) : E × E) (dir (0, e⁻¹ • x₂) φ) z = mx φ z b x₂ := by
    conv_rhs => rw [← hx, map_smul, smul_eq_mul]
    rw [dir_two h, mx_apply]
  have t5 : dir ((b, (0 : E)) : E × E) φ z = lx φ z b := rfl
  have e' : tay φ e z x₁ x₂ = φ z + e * dir ((0 : E), e⁻¹ • x₂) φ z +
      e ^ 2 * (1 / 2 * dir ((0 : E), e⁻¹ • x₂) (dir (0, e⁻¹ • x₂) φ) z + dir ((b, (0 : E)) : E × E) φ z) +
      e ^ 3 * (1 / 6 * dir ((0 : E), e⁻¹ • x₂) (dir (0, e⁻¹ • x₂) (dir (0, e⁻¹ • x₂) φ)) z + dir ((b, (0 : E)) : E × E) (dir (0, e⁻¹ • x₂) φ) z) := by
    rw [tay, ← hb, ← t1, ← t2, ← t3, ← t4, ← t5]; ring
  rw [e']; exact c

/-! ### Orthonormal coordinates -/

variable [FiniteDimensional ℝ E]

/-- The orthonormal basis that `genM` uses. -/
noncomputable abbrev bs (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E := stdOrthonormalBasis ℝ E

theorem up_sum (u : E) : ((0 : E), u) = ∑ i, ⟪u, bs E i⟫ • ((0 : E), bs E i) := by
  have e := congrArg (ContinuousLinearMap.inr ℝ E E) ((bs E).sum_repr' u)
  rw [_root_.map_sum] at e
  simp only [map_smul, real_inner_comm] at e
  exact e.symm

/-- A bilinear form in coordinates. -/
theorem bil_sum (B : E →L[ℝ] E →L[ℝ] ℝ) (u : E) : B u u = ∑ i, ∑ j, ⟪u, bs E j⟫ * ⟪u, bs E i⟫ * B (bs E i) (bs E j) := by
  have e := (bs E).sum_repr' u
  have a : B u u = ∑ i, ⟪bs E i, u⟫ * B (bs E i) u := by
    conv_lhs => rw [show B u = B (∑ i, ⟪bs E i, u⟫ • bs E i) by rw [e]]
    rw [_root_.map_sum, _root_.sum_apply]
    exact sum_congr rfl fun i _ => by rw [map_smul, _root_.smul_apply, smul_eq_mul]
  rw [a]
  refine sum_congr rfl fun i _ => ?_
  conv_lhs => rw [show B (bs E i) u = B (bs E i) (∑ j, ⟪bs E j, u⟫ • bs E j) by rw [e]]
  rw [_root_.map_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul, real_inner_comm u, real_inner_comm u]; ring

/-- The trace of a bilinear form against a matrix, in coordinates. -/
theorem tr_sum (B : E →L[ℝ] E →L[ℝ] ℝ) (M : E →L[ℝ] E) :
    ∑ i, B (bs E i) (M (bs E i)) = ∑ i, ∑ j, ⟪bs E j, M (bs E i)⟫ * B (bs E i) (bs E j) := by
  refine sum_congr rfl fun i _ => ?_
  conv_lhs => rw [show B (bs E i) (M (bs E i)) = B (bs E i) (∑ j, ⟪bs E j, M (bs E i)⟫ • bs E j) by rw [(bs E).sum_repr']]
  rw [_root_.map_sum]
  exact sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]

theorem dir_up (φ : E × E → ℝ) (u : E) : dir ((0 : E), u) φ = fun y => ∑ i, ⟪u, bs E i⟫ * dir (0, bs E i) φ y := funext fun y => by
  rw [dir, up_sum u, _root_.map_sum]
  exact sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]; rfl

theorem dir_fun {ι : Type*} (S : Finset ι) (c : ι → ℝ) {f : ι → E × E → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i)) (a : E × E) :
    dir a (fun y => ∑ i ∈ S, c i * f i y) = fun y => ∑ i ∈ S, c i * dir a (f i) y := funext fun y => by
  have d : ∀ i, DifferentiableAt ℝ (f i) y := fun i => ((hf i).differentiable (by simp)).differentiableAt
  rw [dir, fderiv_fun_sum fun i _ => (d i).const_mul (c i), _root_.sum_apply]
  exact sum_congr rfl fun i _ => by rw [fderiv_const_mul (d i)]; rfl

/-- The third derivative in coordinates. -/
theorem cv_sum {φ : E × E → ℝ} (h : ContDiff ℝ ∞ φ) (z : E × E) (u : E) : cv φ z u =
    ∑ i, ∑ j, ∑ k, ⟪u, bs E i⟫ * ⟪u, bs E j⟫ * ⟪u, bs E k⟫ * dir ((0 : E), bs E k) (dir (0, bs E j) (dir (0, bs E i) φ)) z := by
  have h1 : ∀ i, ContDiff ℝ ∞ (dir ((0 : E), bs E i) φ) := fun i => contDiff_dir _ h
  have h2 : ∀ i, ContDiff ℝ ∞ (dir ((0 : E), u) (dir (0, bs E i) φ)) := fun i => contDiff_dir _ (h1 i)
  have h3 : ∀ i j, ContDiff ℝ ∞ (dir ((0 : E), bs E j) (dir (0, bs E i) φ)) := fun i j => contDiff_dir _ (h1 i)
  rw [cv, dir_up φ u, dir_fun _ _ h1, dir_fun _ _ h2]
  refine sum_congr rfl fun i _ => ?_
  rw [dir_up (dir (0, bs E i) φ) u, dir_fun _ _ (h3 i), mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [dir_up (dir (0, bs E j) (dir (0, bs E i) φ)) u, mul_sum, mul_sum]
  exact sum_congr rfl fun k _ => by ring

/-! ### The generator with the coefficients at a point -/

variable {s p : E → E} {G : E → E →L[ℝ] E}

/-- The generator at the target with the score `s - t p`, with the coefficients at the point `y`. -/
noncomputable def gat (s p : E → E) (G : E → E →L[ℝ] E) (t : ℝ) (φ : E × E → ℝ) (y : E) (z : E × E) : ℝ :=
  lx φ z z.2 + lv φ z (s y - t • p y - G y z.2) + ∑ i, hv φ z (bs E i) (G y (bs E i))

/-- With the coefficients at the position it is the generator of the limit, `genM s G φ + t Hp p φ`. -/
theorem gat_self {V : E × E → ℝ} (hV : ∀ z, 0 ≤ V z) {φ : E × E → ℝ} (h : SC V φ) (t : ℝ) (z : E × E) :
    gat s p G t φ z.1 z = genM s G φ z + t * Hp p φ z := by
  have a : fderiv ℝ φ z (z.2, s z.1) = lx φ z z.2 + lv φ z (s z.1) := by rw [lx_apply, lv_apply, ← map_add]; simp
  have b : Hp p φ z = -lv φ z (p z.1) := by rw [Hp, real_inner_comm, gv_inner, lv_apply]
  rw [genM, refM_eq hV h, a, b, gat]
  simp only [map_sub, map_smul, smul_eq_mul]
  ring

/-- The change of the generator with the point where the coefficients are evaluated. -/
theorem gat_lip {L : ℝ} (L0 : 0 ≤ L) (Ls : ∀ x y, ‖s x - s y‖ ≤ L * ‖x - y‖) (Lp : ∀ x y, ‖p x - p y‖ ≤ L * ‖x - y‖)
    (LG : ∀ x y, ‖G x - G y‖ ≤ L * ‖x - y‖) {t : ℝ} (ht : |t| ≤ 1) (φ : E × E → ℝ) (y x : E) (z : E × E) :
    |gat s p G t φ y z - gat s p G t φ x z| ≤ dn 4 φ z * (L * ‖y - x‖ * (2 + ‖z.2‖ + Module.finrank ℝ E)) := by
  have k0 := dn_nonneg 4 φ z
  have d : ∀ u, ‖G y u - G x u‖ ≤ L * ‖y - x‖ * ‖u‖ := fun u => by
    rw [← _root_.sub_apply]; exact ((G y - G x).le_opNorm u).trans (by gcongr; exact LG y x)
  have e : gat s p G t φ y z - gat s p G t φ x z = lv φ z ((s y - s x) - t • (p y - p x) - (G y z.2 - G x z.2)) +
      ∑ i, hv φ z (bs E i) (G y (bs E i) - G x (bs E i)) := by
    simp only [gat, map_sub, map_smul, smul_eq_mul, sum_sub_distrib]; ring
  have n : ‖(s y - s x) - t • (p y - p x) - (G y z.2 - G x z.2)‖ ≤ L * ‖y - x‖ * (2 + ‖z.2‖) := by
    have a := Ls y x
    have b : ‖t • (p y - p x)‖ ≤ L * ‖y - x‖ := by
      rw [norm_smul, Real.norm_eq_abs]; exact (mul_le_of_le_one_left (norm_nonneg _) ht).trans (Lp y x)
    have c := d z.2
    calc _ ≤ ‖s y - s x‖ + ‖t • (p y - p x)‖ + ‖G y z.2 - G x z.2‖ := (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ _ := by linarith
  have m : ∀ i, |hv φ z (bs E i) (G y (bs E i) - G x (bs E i))| ≤ dn 4 φ z * (L * ‖y - x‖) := fun i => by
    have b1 : ‖bs E i‖ = 1 := (bs E).norm_eq_one i
    have := hv_le φ z (bs E i) (G y (bs E i) - G x (bs E i))
    rw [b1, mul_one] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ k0)
    have := d (bs E i); rwa [b1, mul_one] at this
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have a1 := (lv_le φ z _).trans (mul_le_mul_of_nonneg_left n k0)
  have a2 : |∑ i, hv φ z (bs E i) (G y (bs E i) - G x (bs E i))| ≤ Module.finrank ℝ E * (dn 4 φ z * (L * ‖y - x‖)) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => m i).trans ?_)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc _ ≤ _ := add_le_add a1 a2
    _ = _ := by ring

end RTS.LamStepForm
