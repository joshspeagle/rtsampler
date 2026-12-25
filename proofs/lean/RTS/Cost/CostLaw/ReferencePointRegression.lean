import RTS.Cost.CostLaw.ControlVariateCost
import RTS.Cost.CostLaw.LeverageRegression
import RTS.Directional.StepRule.BatchCovarianceSpread

/-!
# Linear regression with reference points, from end to end (paper: `prop:reference-points`)

A batch has `card J₀` independent draws of data with the probabilities `p j`. The score estimate at `x` is the stored score at
the reference points plus the weighted differences of the drawn scores between `x` and the reference points (`table`). The
thermostat of `thm:control` compensates the noise of this estimate. `reference` bounds the cost of one effective sample along
`w` by `c` times the share of the data in the information along `w`, plus the part `ε` of the refresh, from every start. With
`p j` proportional to the leverage the number `c` is a multiple of the effective dimension (`leverage`). -/

open MeasureTheory ProbabilityTheory Real Finset
open scoped RealInnerProductSpace

namespace RTS.CostReference

open BatchVar CostRegression
open CostChain (Chain mid add)
open CostLinear (Fin3)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {J₀ : Type*} [Fintype J₀] {ι : Type*} [Fintype ι] {a : ι → E} {p t : ι → ℝ} {Λ H : E →L[ℝ] E}

/-- The error of the curvature of a batch. -/
noncomputable def Eb (a : ι → E) (p : ι → ℝ) (β : J₀ → ι) : E →L[ℝ] E := (Fintype.card J₀ : ℝ)⁻¹ • ∑ j, Er a p (β j)

/-- The error of the score of a batch at the center. -/
noncomputable def nb (a : ι → E) (p t : ι → ℝ) (β : J₀ → ι) : E := -av (off a p t) β

theorem Eb_apply (β : J₀ → ι) (e : E) : Eb a p β e = av (fun j => Er a p j e) β := by
  change (Fintype.card J₀ : ℝ)⁻¹ • (∑ j, Er a p (β j)) e = _
  rw [_root_.sum_apply]; rfl

/-- **The score estimate of the algorithm.** `y` are the responses, `r i` is the reference point of the datum `i`, `μ₀` is the
prior mean and `m` the posterior mean. A batch evaluates `card J₀` datum-gradients at `x`. The error at `x` is the error of the
curvature times `x - m`, plus `nb`. -/
theorem table (hH : ∀ x, H x = Λ x + Hd a x) (y : ι → ℝ) (r : ι → E) {μ₀ m : E}
    (hm : Λ (m - μ₀) + ∑ i, (⟪a i, m⟫ - y i) • a i = 0)
    (hB : 0 < Fintype.card J₀) (β : J₀ → ι) (x : E) :
    -Λ (x - μ₀) - ∑ i, (⟪a i, r i⟫ - y i) • a i -
        (Fintype.card J₀ : ℝ)⁻¹ • ∑ j, (p (β j))⁻¹ • ((⟪a (β j), x⟫ - y (β j)) • a (β j) -
            (⟪a (β j), r (β j)⟫ - y (β j)) • a (β j)) =
      -(H + Eb a p β) (x - m) + nb a p (fun i => ⟪a i, m - r i⟫) β := by
  have B0 : (Fintype.card J₀ : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  obtain ⟨G, hG⟩ : ∃ G, G = ∑ i, (⟪a i, x⟫ - y i) • a i := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = ∑ i, (⟪a i, r i⟫ - y i) • a i := ⟨_, rfl⟩
  have one : ∀ j, (p j)⁻¹ • ((⟪a j, x⟫ - y j) • a j - (⟪a j, r j⟫ - y j) • a j) = Er a p j (x - m) +
      off a p (fun i => ⟪a i, m - r i⟫) j + (G - R) := fun j => by
    have := cv_error (a := a) (p := p) y r m x j
    rw [← hG, ← hR] at this
    have k : (p j)⁻¹ • ((⟪a j, x⟫ - y j) • a j - (⟪a j, r j⟫ - y j) • a j) =
        -(-R - (p j)⁻¹ • ((⟪a j, x⟫ - y j) • a j - (⟪a j, r j⟫ - y j) • a j) - -G) + (G - R) := by abel
    rw [k, this]; abel
  have sum : (Fintype.card J₀ : ℝ)⁻¹ • ∑ j, (p (β j))⁻¹ • ((⟪a (β j), x⟫ - y (β j)) • a (β j) -
      (⟪a (β j), r (β j)⟫ - y (β j)) • a (β j)) =
      Eb a p β (x - m) - nb a p (fun i => ⟪a i, m - r i⟫) β + (G - R) := by
    simp only [one, sum_add_distrib, smul_add, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ B0,
        one_smul]
    rw [Eb_apply, nb, sub_neg_eq_add]; rfl
  have full : -Λ (x - μ₀) - G = -H (x - m) := by
    have k : G = Hd a (x - m) + ∑ i, (⟪a i, m⟫ - y i) • a i := by
      rw [hG, Hd_apply, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by rw [← add_smul, inner_sub_right]; congr 1; ring
    have k2 : ∑ i, (⟪a i, m⟫ - y i) • a i = -Λ (m - μ₀) := eq_neg_of_add_eq_zero_right hm
    have k3 : Λ (x - μ₀) = Λ (x - m) + Λ (m - μ₀) := by rw [← map_add]; congr 1; abel
    rw [k, k2, k3, hH]; abel
  rw [sum, ← hR]
  change _ = -(H (x - m) + Eb a p β (x - m)) + _
  calc _ = (-Λ (x - μ₀) - G) - Eb a p β (x - m) + nb a p (fun i => ⟪a i, m - r i⟫) β := by abel
    _ = _ := by rw [full]; abel

/-! ### Second moments of a batch -/

/-- The second moment of a batch average is the second moment of one draw over the batch size. -/
theorem batch_sq [DecidableEq J₀] (p1 : ∑ i, p i = 1) {u : ι → E} (hu : ∑ i, p i • u i = 0) (K : E →L[ℝ] E)
    (hB : 0 < Fintype.card J₀) :
    ∑ β : J₀ → ι, pr p β * ⟪K (av u β), av u β⟫ = (Fintype.card J₀ : ℝ)⁻¹ * ∑ i, p i * ⟪K (u i), u i⟫ := by
  have B0 : (Fintype.card J₀ : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  have e : ∀ β : J₀ → ι, ⟪K (av u β), av u β⟫ = (Fintype.card J₀ : ℝ)⁻¹ ^ 2 * ∑ i, ∑ j, ⟪K (u (β i)), u (β j)⟫ := fun β => by
    rw [av, map_smul, map_sum, real_inner_smul_left, real_inner_smul_right, sum_inner]
    simp only [inner_sum]; ring
  change Ex p (fun β : J₀ → ι => ⟪K (av u β), av u β⟫) = _
  simp only [e]
  rw [Ex_mul, Ex_sum]
  simp only [Ex_sum]
  have k : ∀ i j : J₀, Ex p (fun β : J₀ → ι => ⟪K (u (β i)), u (β j)⟫) = if i = j then ∑ x, p x * ⟪K (u x), u x⟫ else 0 :=
      fun i j => by
    split_ifs with hij
    · subst hij; exact Ex_single p1 i fun x => ⟪K (u x), u x⟫
    · rw [Ex_pair p1 hij fun x y => ⟪K (u x), u y⟫]
      refine sum_eq_zero fun x _ => ?_
      have : ∑ y, p y * ⟪K (u x), u y⟫ = ⟪K (u x), ∑ y, p y • u y⟫ := by
        rw [inner_sum]; exact sum_congr rfl fun y _ => by rw [real_inner_smul_right]
      rw [this, hu, inner_zero_right, mul_zero]
  simp only [k, sum_ite_eq, mem_univ, if_true, sum_const, card_univ, nsmul_eq_mul]
  field_simp

theorem Eb_mean [DecidableEq J₀] (p0 : ∀ j, 0 < p j) (p1 : ∑ j, p j = 1) (e : E) : ∑ β : J₀ → ι, pr p β • Eb a p β e = 0 := by
  simp only [Eb_apply]
  exact av_mean p1 (Er_mean p0 p1 e)

theorem nb_mean [DecidableEq J₀] (p0 : ∀ j, 0 < p j) (p1 : ∑ j, p j = 1) : ∑ β : J₀ → ι, pr p β • nb a p t β = 0 := by
  simp only [nb, smul_neg, sum_neg_distrib]
  rw [av_mean p1 (off_mean p0 p1 t), neg_zero]

theorem Eb_sym (β : J₀ → ι) (x y : E) : ⟪Eb a p β x, y⟫ = ⟪x, Eb a p β y⟫ := by
  rw [Eb_apply, Eb_apply, av, av, real_inner_smul_left, real_inner_smul_right, sum_inner, inner_sum]
  simp only [Er_sym]

variable {J W Z P C C' : E →L[ℝ] E} {h g c ε : ℝ}

/-- **The covariance of the kick noise** of a batch, for the thermostat with these errors: `h² / B` times the second moment of
the score error of one datum, and the refresh. -/
theorem noise [DecidableEq J₀] (p0 : ∀ j, 0 < p j) (p1 : ∑ j, p j = 1) (hB : 0 < Fintype.card J₀)
    (S : Chain (pr p) (Eb (J₀ := J₀) a p) (nb a p t) H J W Z P C C' h) (e : E) :
    ⟪Z e, e⟫ = h ^ 2 * ((Fintype.card J₀ : ℝ)⁻¹ * cvForm a p (mid J W h) t e) + ‖C' e‖ ^ 2 := by
  have k1 := batch_sq (J₀ := J₀) p1 (Er_mean (a := a) p0 p1 e) (mid J W h) hB
  have k2 := batch_sq (J₀ := J₀) p1 (off_mean (a := a) p0 p1 t) ((innerSL ℝ e).smulRight e) hB
  have r : ∀ x : E, ⟪((innerSL ℝ e).smulRight e) x, x⟫ = ⟪x, e⟫ ^ 2 := fun x => by
    change ⟪⟪e, x⟫ • e, x⟫ = _; rw [real_inner_smul_left, real_inner_comm]; ring
  simp only [r] at k2
  have k3 : ∀ β : J₀ → ι, ⟪e, nb a p t β⟫ ^ 2 = ⟪av (off a p t) β, e⟫ ^ 2 := fun β =>
      by rw [nb, inner_neg_right, real_inner_comm]; ring
  rw [S.cov, add]
  simp only [Eb_apply, k3]
  rw [k1, k2, cvForm]
  simp only [mul_add, sum_add_distrib]; ring

section main

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [DecidableEq J₀] {m : E}

omit [MeasurableSpace E] [BorelSpace E] [DecidableEq J₀] in
theorem refresh_sq {r : ℝ} {R : E →L[ℝ] E} (sR : ∀ x y, ⟪R x, y⟫ = ⟪x, R y⟫) (hR : ∀ x, R (R x) = H x)
    (adj : ∀ x y, ⟪(r • R) x, y⟫ = ⟪x, C' y⟫) (y : E) :
    ‖C' y‖ ^ 2 = r ^ 2 * ⟪H y, y⟫ := by
  have : C' y = r • R y := ext_inner_left ℝ fun x => by
    rw [← adj]; change ⟪r • R x, y⟫ = _
    rw [real_inner_smul_left, real_inner_smul_right, sR]
  rw [this, norm_smul, mul_pow, norm_eq_abs, sq_abs, ← real_inner_self_eq_norm_sq, ← sR, hR]

/-- From every start, the bias of the average of `k` points along `w` is at most `C₀ / k`, and the number `k B` of
datum-gradients times the mean square error, in units of the variance `⟪w, J w⟫` of the target, tends to `κ w`. The points are
the recorded positions for `pos = true` and the midpoints for `pos = false`. -/
def Reaches (J₀ : Type*) [Fintype J₀] [DecidableEq J₀] (a : ι → E) (p t : ι → ℝ) (H J P C : E →L[ℝ] E) (h : ℝ)
    (κ : E → ℝ) : Prop :=
  ∀ pos m X, Fin3 m X → ∀ w, w ≠ 0 → ∃ C₀, 0 ≤ C₀ ∧ ∀ k : ℕ, 0 < k →
    |∫ x, ⟪w, (k : ℝ)⁻¹ • x.2⟫ ∂CostControl.lawB pos (pr p) (fun b => H + Eb (J₀ := J₀) a p b) P C m h (nb a p t) X k| ≤ C₀ / k ∧
    |(k * Fintype.card J₀) * (∫ x, ⟪w, (k : ℝ)⁻¹ • x.2⟫ ^ 2 ∂CostControl.lawB pos (pr p) (fun b => H +
        Eb (J₀ := J₀) a p b) P C m h (nb a p t) X k) /
      ⟪w, J w⟫ - κ w| ≤ C₀ / √k

/-- **`prop:reference-points`(i).** Regression with the precision `H = Λ + ∑ a_j a_j'`, a batch of `B` draws with the
probabilities `p j`, a table of reference points, the thermostat of `thm:control` and a refresh with the covariance
`(ε h² / B) H`. If `ℓ_j / (1 - g/4) + t_j² ≤ c p_j` for the leverages `ℓ_j`, then from every start the cost of one effective
sample along `w` tends to a number that is at most `c` times the share of the data in the information along `w`, plus `ε`. -/
theorem reference (hH : ∀ x, H x = Λ x + Hd a x) (sΛ : ∀ x y, ⟪Λ x, y⟫ = ⟪x, Λ y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫)
    (h0 : 0 < h) (g0 : 0 < g) (g4 : g < 4) (hg : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ g * ‖x‖ ^ 2) (p0 : ∀ j, 0 < p j) (p1 : ∑ j, p j = 1)
    (hB : 0 < Fintype.card J₀) (ε0 : 0 < ε) (t : ι → ℝ) :
    ∃ J W Z P C C', Chain (pr p) (Eb (J₀ := J₀) a p) (nb a p t) H J W Z P C C' h ∧
        (∀ x, ‖C' x‖ ^ 2 = ε * h ^ 2 / Fintype.card J₀ * ⟪H x, x⟫) ∧
      ∀ c, (∀ j, (1 - g / 4)⁻¹ * lev J a j + t j ^ 2 ≤ c * p j) → ∃ κ : E → ℝ,
        (∀ w, w ≠ 0 → κ w ≤ c * (⟪Hd a (J w), J w⟫ / ⟪w, J w⟫) + ε) ∧ Reaches J₀ a p t H J P C h κ := by
  have B0 : (0:ℝ) < Fintype.card J₀ := by exact_mod_cast hB
  have sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫ := fun x y => by rw [hH, hH, inner_add_left, inner_add_right, sΛ, Hd_sym]
  have H0 : ∀ x, 0 ≤ ⟪H x, x⟫ := fun x => by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · exact (posH x hx).le
  obtain ⟨R, sR, hR⟩ := GaussOp.exists_sqrt H sH H0
  obtain ⟨r, hr⟩ : ∃ r, r = √(ε * h ^ 2 / Fintype.card J₀) := ⟨_, rfl⟩
  have r2 : r ^ 2 = ε * h ^ 2 / Fintype.card J₀ := by rw [hr, sq_sqrt (by positivity)]
  have w0 : ∀ j, 0 ≤ p j := fun j => (p0 j).le
  obtain ⟨J, W, Z, P, C', S⟩ := CostControl.exists_chain (p := pr p) (Eb := Eb (J₀ := J₀) a p) (n := nb a p t) (pr_nonneg w0)
      (pr_sum p1)
    (Eb_mean p0 p1) Eb_sym (nb_mean p0 p1) sH posH h0 g0 g4 hg (r • R)
  have cs := fun y => refresh_sq sR hR S.adj y
  refine ⟨J, W, Z, P, r • R, C', S, fun x => by rw [cs, r2], fun c hc => ?_⟩
  have q0 : 0 < 1 - g / 4 := by linarith
  have pd : ∀ f, f ≠ 0 → 0 < add (pr p) (nb a p t) C' h f := fun f hf => by
    have : 0 ≤ h ^ 2 * ∑ b : J₀ → ι, pr p b * ⟪f, nb a p t b⟫ ^ 2 :=
      mul_nonneg (sq_nonneg _) (sum_nonneg fun b _ => mul_nonneg (pr_nonneg w0 b) (sq_nonneg _))
    have k := posH f hf
    have : 0 < ‖C' f‖ ^ 2 := by rw [cs, r2]; positivity
    unfold add; linarith
  have Jp : ∀ w, w ≠ 0 → 0 < ⟪w, J w⟫ := fun w hw => S.posJ hw
  have J0 : ∀ w, 0 ≤ ⟪w, J w⟫ := fun w => by
    rcases eq_or_ne w 0 with rfl | hw
    · simp
    · exact (Jp w hw).le
  have W0 : ∀ x, 0 ≤ ⟪W x, x⟫ := fun x => by rw [real_inner_comm]; exact (sq_nonneg _).trans (S.W0 x)
  have M0 : ∀ x, 0 ≤ ⟪mid J W h x, x⟫ := fun x => by
    rw [CostChain.mid_form]
    have := J0 x
    rw [real_inner_comm] at this
    have := W0 x
    positivity
  have sM : ∀ x y, ⟪mid J W h x, y⟫ = ⟪x, mid J W h y⟫ := fun x y => by
    change ⟪J x + (h ^ 2 / 4) • W x, y⟫ = ⟪x, J y + (h ^ 2 / 4) • W y⟫
    rw [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, S.sJ, S.sW]
  have lv : ∀ j, lev (mid J W h) a j + t j ^ 2 ≤ c * p j := fun j => by
    have := lev_mono (a := a) (κ := (1 - g / 4)⁻¹) (fun x => by
      rw [inv_mul_eq_div, le_div_iff₀ q0, mul_comm]; exact CostControl.mid_le S g0 g4 hg x) j
    linarith [hc j]
  refine ⟨fun w => Fintype.card J₀ * (⟪Z (J w), J w⟫ / h ^ 2) / ⟪w, J w⟫, fun w hw => ?_, fun pos m X hX w hw => ?_⟩
  · have V := Jp w hw
    have k1 := noise p0 p1 hB S (J w)
    have k2 := cv_le (a := a) p0 p1 sM M0 lv (J w)
    have k3 : ⟪H (J w), J w⟫ = ⟪w, J w⟫ := by rw [S.HJ]
    have h2 : h ^ 2 ≠ 0 := by positivity
    have e : Fintype.card J₀ * (⟪Z (J w), J w⟫ / h ^ 2) = cvForm a p (mid J W h) t (J w) + ε * ⟪w, J w⟫ := by
      rw [k1, cs, r2, k3]; field_simp
    dsimp only
    rw [e, add_div, mul_div_assoc ε, div_self V.ne', mul_one, ← mul_div_assoc]
    gcongr
  · obtain ⟨C₀, c0, hC⟩ := CostControl.cost_both S pd pos hX w
    have V := Jp w hw
    refine ⟨C₀ + 2 * Fintype.card J₀ * C₀ / ⟪w, J w⟫, by positivity, fun k hk => ?_⟩
    have k0 : (0:ℝ) < k := by exact_mod_cast hk
    obtain ⟨h1, h2⟩ := hC k
    have x1 : 0 ≤ 2 * Fintype.card J₀ * C₀ / ⟪w, J w⟫ := by positivity
    constructor
    · have e1 : ∫ x, ⟪w, (k : ℝ)⁻¹ • x.2⟫ ∂CostControl.lawB pos (pr p) (fun b => H +
          Eb (J₀ := J₀) a p b) P (r • R) m h (nb a p t) X k =
          (k:ℝ)⁻¹ * ∫ x, ⟪w, x.2⟫ ∂CostControl.lawB pos (pr p) (fun b => H +
              Eb (J₀ := J₀) a p b) P (r • R) m h (nb a p t) X k := by
        rw [← integral_const_mul]
        exact integral_congr_ae (.of_forall fun x => by dsimp only; rw [real_inner_smul_right])
      rw [e1, abs_mul, abs_of_pos (inv_pos.mpr k0), ← div_eq_inv_mul]
      gcongr; linarith
    · have e1 : ∫ x, ⟪w, (k : ℝ)⁻¹ • x.2⟫ ^ 2 ∂CostControl.lawB pos (pr p)
          (fun b => H + Eb (J₀ := J₀) a p b) P (r • R) m h (nb a p t) X k =
          (k:ℝ)⁻¹ ^ 2 * ∫ x, ⟪w, x.2⟫ ^ 2 ∂CostControl.lawB pos (pr p) (fun b => H +
              Eb (J₀ := J₀) a p b) P (r • R) m h (nb a p t) X k := by
        rw [← integral_const_mul]
        exact integral_congr_ae (.of_forall fun x => by dsimp only; rw [real_inner_smul_right]; ring)
      rw [e1]
      refine (CostLinear.to_average V B0.le c0 hk h2).trans ?_
      gcongr; linarith

/-- **`prop:reference-points`(ii).** With the probabilities `ℓ_j / d_eff` and reference points with `t_j² ≤ τ ℓ_j`, the cost is
at most `((1 - g/4)⁻¹ + τ) d_eff` times the share of the data in the information along `w`, plus `ε`. -/
theorem leverage [Nonempty ι] (hH : ∀ x, H x = Λ x + Hd a x) (sΛ : ∀ x y, ⟪Λ x, y⟫ = ⟪x, Λ y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫)
    (h0 : 0 < h) (g0 : 0 < g) (g4 : g < 4) (hg : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ g * ‖x‖ ^ 2) (HJ : ∀ x, H (J x) = x)
        (l0 : ∀ j, 0 < lev J a j)
    (hB : 0 < Fintype.card J₀) (ε0 : 0 < ε) {τ : ℝ} (ht : ∀ j, t j ^ 2 ≤ τ * lev J a j) :
    ∃ W Z P C C', Chain (pr fun j => lev J a j / deff J a) (Eb (J₀ := J₀) a fun j => lev J a j / deff J a)
        (nb a (fun j => lev J a j / deff J a) t)
        H J W Z P C C' h ∧ ∃ κ : E → ℝ,
      (∀ w, w ≠ 0 → κ w ≤ ((1 - g / 4)⁻¹ + τ) * deff J a * (⟪Hd a (J w), J w⟫ / ⟪w, J w⟫) + ε) ∧
        Reaches J₀ a (fun j => lev J a j / deff J a) t H J P C h κ := by
  obtain ⟨p0, p1, p2⟩ := choose_sum l0
  obtain ⟨J', W, Z, P, C, C', S, -, main⟩ := reference (J₀ := J₀) hH sΛ posH h0 g0 g4 hg p0 p1 hB ε0 t
  have e : J' = J := by
    ext x
    by_contra k
    have := posH _ (sub_ne_zero.mpr k)
    rw [map_sub, S.HJ, HJ, sub_self, inner_zero_left] at this
    exact lt_irrefl _ this
  rw [e] at S main
  refine ⟨W, Z, P, C, C', S, main _ fun j => ?_⟩
  have q0 : 0 < 1 - g / 4 := by linarith
  have d0 : 0 < deff J a := sum_pos (fun j _ => l0 j) univ_nonempty
  have : ((1 - g / 4)⁻¹ + τ) * deff J a * (lev J a j / deff J a) = (1 - g / 4)⁻¹ * lev J a j + τ * lev J a j := by field_simp
  change _ ≤ ((1 - g / 4)⁻¹ + τ) * deff J a * (lev J a j / deff J a)
  rw [this]; linarith [ht j]

omit [MeasurableSpace E] [BorelSpace E] in
/-- **`prop:reference-points`(iii).** Over `D` uncorrelated coordinates with unit variances the shares of the data add up to
`d_eff`, so the costs add up to at most `c d_eff + ε D`. -/
theorem coordinates {κ : E → ℝ} (hκ : ∀ w, w ≠ 0 → κ w ≤ c * (⟪Hd a (J w), J w⟫ / ⟪w, J w⟫) + ε)
    (sJ : ∀ x y, ⟪J x, y⟫ = ⟪x, J y⟫)
    {u : Fin (Module.finrank ℝ E) → E} (hu : ∀ i j, ⟪u i, J (u j)⟫ = if i = j then 1 else 0) :
    ∑ i, κ (u i) ≤ c * deff J a + ε * Module.finrank ℝ E := by
  have u0 : ∀ i, u i ≠ 0 := fun i h => by have := hu i i; rw [h, inner_zero_left, if_pos rfl] at this; exact zero_ne_one this
  have k := CostLaw.total (C := Hd a) sJ hu (Fintype.card_fin _)
  rw [trace_data] at k
  refine (sum_le_sum fun i _ => hκ _ (u0 i)).trans (le_of_eq ?_)
  rw [sum_add_distrib, ← mul_sum, ← k]
  simp only [CostLaw.unit, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end main

/-! ### An example -/

omit [Fintype J₀] in
/-- **Balanced groups** (paper: after `prop:reference-points`). There are orthogonal rows `b u` with squared length `α`, and `n`
data have the row `b u` for each `u`. The prior has the precision `lam` in every direction. Every leverage is `α / (lam + n α)`.
The effective dimension is the number of groups times the share `n α / (lam + n α)` of the data in the information along each
row. One datum per row (`n = 1`) is a model with at least as many parameters as data. -/
theorem groups {G : Type*} [Fintype G] [DecidableEq G] {b : G → E} {γ : ι → G} {α lam n : ℝ} {J : E →L[ℝ] E} (α0 : 0 < α)
    (l0 : 0 < lam) (n0 : 0 ≤ n)
    (hb : ∀ u v, ⟪b u, b v⟫ = if u = v then α else 0) (hn : ∀ u, ∑ j, (if γ j = u then (1:ℝ) else 0) = n)
    (hH : ∀ x, H x = lam • x + Hd (fun j => b (γ j)) x) (JH : ∀ x, J (H x) = x) :
    (∀ j, lev J (fun j => b (γ j)) j = α / (lam + n * α)) ∧ deff J (fun j => b (γ j)) = Fintype.card G *
        (n * α / (lam + n * α)) ∧
      ∀ u, ⟪Hd (fun j => b (γ j)) (J (b u)), J (b u)⟫ = n * α / (lam + n * α) * ⟪b u, J (b u)⟫ := by
  have d0 : 0 < lam + n * α := by positivity
  have hd : ∀ u, Hd (fun j => b (γ j)) (b u) = (n * α) • b u := fun u => by
    rw [Hd_apply]
    have k : ∀ j, ⟪b (γ j), b u⟫ • b (γ j) = ((if γ j = u then (1:ℝ) else 0) * α) • b u := fun j => by
      rw [hb]; split_ifs with h
      · rw [h, one_mul]
      · rw [zero_mul, zero_smul, zero_smul]
    simp only [k]
    rw [← sum_smul, ← sum_mul, hn]
  have jb : ∀ u, J (b u) = (lam + n * α)⁻¹ • b u := fun u => by
    have k : H (b u) = (lam + n * α) • b u := by rw [hH, hd, ← add_smul]
    have := JH (b u)
    rw [k, map_smul] at this
    rw [← this, smul_smul, inv_mul_cancel₀ d0.ne', one_smul, this]
  have lv : ∀ j, lev J (fun j => b (γ j)) j = α / (lam + n * α) := fun j => by
    rw [lev, jb, real_inner_smul_right, hb, if_pos rfl]; ring
  refine ⟨lv, ?_, fun u => ?_⟩
  · have c : (Fintype.card ι : ℝ) = Fintype.card G * n := by
      have : ∑ u : G, ∑ j, (if γ j = u then (1:ℝ) else 0) = Fintype.card G * n := by simp only [hn]; simp
      rw [← this, sum_comm]; simp
    rw [deff, sum_congr rfl fun j _ => lv j, sum_const, card_univ, nsmul_eq_mul, c]; ring
  · rw [jb, map_smul, hd]
    simp only [real_inner_smul_left, real_inner_smul_right, hb, if_true]
    field_simp

end RTS.CostReference
