import RTS.Cost.CostLaw.UnbiasedSquaredCovariance
import RTS.Bias.ReferenceSamplers.ConstantFrictionBias

/-!
# The unbiased estimate for Gaussian scores (paper: `eq:factors`)

`FactorUnbiased` treats scores with finitely many values and the fourth moments of a Gaussian. Here the scores are Gaussian.
`five` says that the values `0` and `± √3` with the probabilities `2/3`, `1/6`, `1/6` have the first five moments of `N(0, 1)`. By
`quad` a polynomial of degree at most five in independent standard normal numbers keeps its mean when each number is replaced by
such a value. `transfer` applies this to a batch of independent Gaussian draws. `unbiased` and `squared` are the statements of
`FactorUnbiased` with the same names for Gaussian scores with any covariance.
-/

open Real Finset MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace RTS.FactorGauss

open BatchVar AlgoTwo FactorUnbiased

/-! ### Polynomials of independent standard normal numbers -/

section quad

variable {J K : Type*} [Fintype J] [Fintype K]

/-- The first five moments of the three-point law are those of `N(0, 1)`. -/
theorem five {d : ℕ} (hd : d ≤ 5) : ∫ x, x ^ d ∂gaussianReal 0 1 = ∑ i, prb i * val i ^ d := by
  rw [(ConstFriction.real_mom d).2]
  have s2 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have s4 : √3 ^ 4 = 9 := by
    calc √3 ^ 4 = (√3 ^ 2) ^ 2 := by ring
      _ = 9 := by rw [s2]; norm_num
  interval_cases d
  · simp [ConstFrictionMoments.mom, prb_sum]
  · simp [ConstFrictionMoments.mom, val_one]
  · rw [val_two]; simp [ConstFrictionMoments.mom]
  · simp only [prb, FactorUnbiased.val, Fin.sum_univ_three]; simp [ConstFrictionMoments.mom]; ring
  · rw [val_four]; simp [ConstFrictionMoments.mom]; norm_num
  · simp only [prb, FactorUnbiased.val, Fin.sum_univ_three]; simp [ConstFrictionMoments.mom]; ring

variable [DecidableEq J] [DecidableEq K]

omit [Fintype K] [DecidableEq K] in
/-- The mean of a product of functions of independent draws. -/
theorem Ex_prod {ι : Type*} [Fintype ι] (w : ι → ℝ) (f : J → ι → ℝ) :
    ∑ β : J → ι, pr w β * ∏ j, f j (β j) = ∏ j, ∑ i, w i * f j i := by
  have := (Finset.prod_univ_sum (fun _ : J => (univ : Finset ι)) (fun j i => w i * f j i)).symm
  simp only [Fintype.piFinset_univ] at this
  rw [← this]; exact sum_congr rfl fun β _ => by rw [pr, prod_mul_distrib]

/-- The law of the coordinates of a batch of `J` draws with `K` coordinates each. -/
noncomputable def nu (J K : Type*) [Fintype J] [Fintype K] : Measure (J → K → ℝ) :=
  Measure.pi fun _ : J => Measure.pi fun _ : K => gaussianReal 0 1

omit [DecidableEq J] [DecidableEq K] in
theorem mono_int (d : J × K →₀ ℕ) : Integrable (fun t : J → K → ℝ => ∏ j, ∏ k, t j k ^ d (j, k)) (nu J K) := by
  have i1 : ∀ j : J, Integrable (fun x : K → ℝ => ∏ k, x k ^ d (j, k)) (Measure.pi fun _ : K => gaussianReal 0 1) := fun j =>
    Integrable.fintype_prod (μ := fun _ : K => gaussianReal 0 1) (f := fun (k : K) (x : ℝ) => x ^ d (j, k)) fun k =>
      (ConstFriction.real_mom (d (j, k))).1
  have := Integrable.fintype_prod (μ := fun _ : J => Measure.pi fun _ : K => gaussianReal 0 1)
    (f := fun (j : J) (x : K → ℝ) => ∏ k, x k ^ d (j, k)) i1
  exact this

/-- The statement of `quad` for a monomial. -/
theorem mono (d : J × K →₀ ℕ) (hd : ∀ p, d p ≤ 5) : ∫ t : J → K → ℝ, ∏ j, ∏ k, t j k ^ d (j, k) ∂nu J K =
    ∑ β : J → K → Fin 3, pr (pr prb) β * ∏ j, ∏ k, val (β j k) ^ d (j, k) := by
  have a := integral_fintype_prod_eq_prod (μ := fun _ : J => Measure.pi fun _ : K => gaussianReal 0 1)
    (fun (j : J) (x : K → ℝ) => ∏ k, x k ^ d (j, k))
  have b := Ex_prod (J := J) (pr prb) fun j (b : K → Fin 3) => ∏ k, val (b k) ^ d (j, k)
  refine a.trans (Eq.trans ?_ b.symm)
  refine prod_congr rfl fun j _ => ?_
  have a' := integral_fintype_prod_eq_prod (μ := fun _ : K => gaussianReal 0 1) (fun (k : K) (x : ℝ) => x ^ d (j, k))
  have b' := Ex_prod (J := K) prb fun k x => val x ^ d (j, k)
  exact a'.trans (Eq.trans (prod_congr rfl fun k _ => five (hd _)) b'.symm)

/-- **Polynomials of degree at most five keep their mean** when independent standard normal numbers are replaced by independent
draws from the three-point law. -/
theorem quad (P : MvPolynomial (J × K) ℝ) (hP : P.totalDegree ≤ 5) :
    ∫ t : J → K → ℝ, MvPolynomial.eval (fun p => t p.1 p.2) P ∂nu J K =
      ∑ β : J → K → Fin 3, pr (pr prb) β * MvPolynomial.eval (fun p => val (β p.1 p.2)) P := by
  have deg : ∀ d ∈ P.support, ∀ p, d p ≤ 5 := fun d hd p =>
    (MvPolynomial.monomial_le_degreeOf p hd).trans ((MvPolynomial.degreeOf_le_totalDegree P p).trans hP)
  have l : ∀ t : J → K → ℝ, MvPolynomial.eval (fun p => t p.1 p.2) P = ∑ d ∈ P.support, P.coeff d * ∏ j, ∏ k, t j k ^ d (j, k) :=
    fun t => by rw [MvPolynomial.eval_eq']; exact sum_congr rfl fun d _ => by rw [Fintype.prod_prod_type]
  calc ∫ t : J → K → ℝ, MvPolynomial.eval (fun p => t p.1 p.2) P ∂nu J K
      = ∫ t : J → K → ℝ, ∑ d ∈ P.support, P.coeff d * ∏ j, ∏ k, t j k ^ d (j, k) ∂nu J K := by simp only [l]
    _ = ∑ d ∈ P.support, ∫ t : J → K → ℝ, P.coeff d * ∏ j, ∏ k, t j k ^ d (j, k) ∂nu J K :=
        integral_finsetSum _ fun d _ => (mono_int d).const_mul _
    _ = ∑ d ∈ P.support, ∑ β : J → K → Fin 3, pr (pr prb) β * (P.coeff d * ∏ j, ∏ k, val (β j k) ^ d (j, k)) :=
        sum_congr rfl fun d hd => by
          rw [integral_const_mul, mono d (deg d hd), mul_sum]
          exact sum_congr rfl fun β _ => mul_left_comm _ _ _
    _ = ∑ β : J → K → Fin 3, ∑ d ∈ P.support, pr (pr prb) β * (P.coeff d * ∏ j, ∏ k, val (β j k) ^ d (j, k)) := sum_comm
    _ = ∑ β : J → K → Fin 3, pr (pr prb) β * MvPolynomial.eval (fun p => val (β p.1 p.2)) P := sum_congr rfl fun β _ => by
        rw [l fun j k => val (β j k), mul_sum]

end quad

/-! ### Batches of Gaussian draws -/

section batch

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {J K : Type*} [Fintype J] [Fintype K]

/-- The point with the coordinates `√(l i) t i` in the basis `b`. -/
noncomputable def gp (b : OrthonormalBasis K ℝ E) (l t : K → ℝ) : E := ∑ i, (√(l i) * t i) • b i

/-- `G` is a continuous function of the draws, and a polynomial of degree at most `d` in their coordinates. -/
def Po (b : OrthonormalBasis K ℝ E) (l : K → ℝ) (d : ℕ) (G : (J → E) → ℝ) : Prop :=
  Continuous G ∧ ∃ P : MvPolynomial (J × K) ℝ, P.totalDegree ≤ d ∧
    ∀ t : J → K → ℝ, G (fun j => gp b l (t j)) = MvPolynomial.eval (fun p => t p.1 p.2) P

variable {b : OrthonormalBasis K ℝ E} {l : K → ℝ} {c d : ℕ} {F G : (J → E) → ℝ}

theorem Po.mono (h : c ≤ d) (hF : Po b l c F) : Po b l d F := by
  obtain ⟨cF, P, p1, p2⟩ := hF; exact ⟨cF, P, p1.trans h, p2⟩

theorem Po.mul (hF : Po b l c F) (hG : Po b l d G) : Po b l (c + d) fun ε => F ε * G ε := by
  obtain ⟨cF, P, p1, p2⟩ := hF
  obtain ⟨cG, Q, q1, q2⟩ := hG
  exact ⟨cF.mul cG, P * Q, (MvPolynomial.totalDegree_mul P Q).trans (add_le_add p1 q1), fun t => by rw [map_mul, ← p2, ← q2]⟩

theorem Po.const (a : ℝ) : Po b l d fun _ : J → E => a :=
  ⟨continuous_const, MvPolynomial.C a, by rw [MvPolynomial.totalDegree_C]; exact zero_le, fun t => by rw [MvPolynomial.eval_C]⟩

theorem Po.const_mul (a : ℝ) (hF : Po b l d F) : Po b l d fun ε => a * F ε := by
  have := (Po.const (b := b) (l := l) (J := J) (d := 0) a).mul hF
  rwa [zero_add] at this

theorem Po.sum {α : Type*} [Fintype α] {F : α → (J → E) → ℝ} (h : ∀ a, Po b l d (F a)) : Po b l d fun ε => ∑ a, F a ε := by
  choose cF P p1 p2 using h
  exact ⟨continuous_finsetSum _ fun a _ => cF a, ∑ a, P a, MvPolynomial.totalDegree_finsetSum_le fun a _ => p1 a, fun t => by
    rw [map_sum]; exact sum_congr rfl fun a _ => p2 a t⟩

theorem Po.add (hF : Po b l d F) (hG : Po b l d G) : Po b l d fun ε => F ε + G ε := by
  obtain ⟨cF, P, p1, p2⟩ := hF
  obtain ⟨cG, Q, q1, q2⟩ := hG
  exact ⟨cF.add cG, P + Q, (MvPolynomial.totalDegree_add P Q).trans (max_le p1 q1), fun t => by rw [map_add, ← p2, ← q2]⟩

theorem Po.sub (hF : Po b l d F) (hG : Po b l d G) : Po b l d fun ε => F ε - G ε := by
  have := hF.add (hG.const_mul (-1))
  simpa only [neg_mul, one_mul, ← sub_eq_add_neg] using this

/-- A linear function of one draw. -/
theorem Po.coord (j : J) (a : E) : Po b l 1 fun ε : J → E => ⟪ε j, a⟫ := by
  refine ⟨by fun_prop, ∑ i, MvPolynomial.C (√(l i) * ⟪b i, a⟫) * MvPolynomial.X (j, i),
    MvPolynomial.totalDegree_finsetSum_le fun i _ => (MvPolynomial.totalDegree_mul _ _).trans ?_, fun t => ?_⟩
  · rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
  · simp only [gp, sum_inner, real_inner_smul_left, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    exact sum_congr rfl fun i _ => by ring

variable [FiniteDimensional ℝ E]

/-- A linear function of a deviation from the batch mean. -/
theorem Po.dev (j : J) (a : E) : Po b l 1 fun ε : J → E => ⟪ε j - av id ε, a⟫ := by
  have := (Po.coord (b := b) (l := l) j a).sub ((Po.sum fun i => Po.coord (b := b) (l := l) i a).const_mul (Fintype.card J : ℝ)⁻¹)
  refine Eq.mp (congrArg _ (funext fun ε => ?_)) this
  simp only [av, id, inner_sub_left, real_inner_smul_left, sum_inner]

omit [FiniteDimensional ℝ E] in
theorem est_inner (h : ℝ) (ε : J → E) (x y : E) : ⟪Zh id h ε x, y⟫ =
    h ^ 2 / (Fintype.card J * (Fintype.card J - 1)) * ∑ j, ⟪ε j - av id ε, x⟫ * ⟪ε j - av id ε, y⟫ := by
  have : Zh id h ε x = (h ^ 2 / (Fintype.card J * (Fintype.card J - 1))) • ∑ j, ⟪ε j - av id ε, x⟫ • (ε j - av id ε) := by
    simp [Zh, sum_apply, inner_sub_left]
  rw [this, real_inner_smul_left, sum_inner]
  exact congrArg _ (sum_congr rfl fun j _ => real_inner_smul_left _ _ _)

/-- The entries of the estimate. -/
theorem Po.est (h : ℝ) (x y : E) : Po b l 2 fun ε : J → E => ⟪Zh id h ε x, y⟫ := by
  simp only [est_inner]
  exact (Po.sum fun j => (Po.dev j x).mul (Po.dev j y)).const_mul _

theorem Po.trace (h : ℝ) : Po b l 2 fun ε : J → E => LinearMap.trace ℝ E (Zh id h ε).toLinearMap := by
  have := Po.sum (b := b) (l := l) (J := J) fun i => Po.est h (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E i)
  refine Eq.mp (congrArg _ (funext fun ε => ?_)) this
  rw [LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ E)]
  exact sum_congr rfl fun i _ => real_inner_comm _ _

theorem Po.norm (h : ℝ) (e : E) : Po b l 4 fun ε : J → E => ‖Zh id h ε e‖ ^ 2 := by
  have := Po.sum (b := b) (l := l) (J := J) fun i => (Po.est h e (stdOrthonormalBasis ℝ E i)).mul
    (Po.est h e (stdOrthonormalBasis ℝ E i))
  refine Eq.mp (congrArg _ (funext fun ε => ?_)) this
  rw [← (stdOrthonormalBasis ℝ E).sum_sq_inner_left (Zh id h ε e)]
  exact sum_congr rfl fun i _ => (sq _).symm

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {C : E →L[ℝ] E} [DecidableEq J]

/-- A Gaussian law with mean zero in the eigenbasis of its covariance. -/
theorem law (hμ : GaussOp.IsN μ 0 (fun t => ⟪C t, t⟫)) (sC : ∀ x y, ⟪C x, y⟫ = ⟪x, C y⟫) (C0 : ∀ x, 0 ≤ ⟪C x, x⟫) :
    μ = (Measure.pi fun _ : Fin (Module.finrank ℝ E) => gaussianReal 0 1).map (gp (eb C) (ev C)) := by
  have l0 := ev_nonneg sC C0
  have k := (GaussOp.isN_std (E := E)).affine (CutRule.diag (eb C) fun i => √(ev C i)) (CutRule.diag (eb C) fun i => √(ev C i))
    (CutRule.diag_sym _ _) 0
  have e : μ = (stdGaussian E).map fun x => CutRule.diag (eb C) (fun i => √(ev C i)) x + 0 :=
    hμ.ext (k.congr (by simp) fun t => by
    rw [CutRule.diag_norm]
    conv_rhs => rw [← spec sC t]
    rw [CutRule.diag_form]
    exact sum_congr rfl fun i _ => by rw [sq_sqrt (l0 i)])
  rw [e, stdGaussian_eq_map_pi_orthonormalBasis (eb C), Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext t
  simp only [Function.comp_apply, add_zero, CutRule.diag_apply, gp]
  refine sum_congr rfl fun i _ => ?_
  congr 2
  rw [inner_sum, sum_eq_single i (fun j _ hj => by rw [real_inner_smul_right, (eb C).inner_eq_zero hj.symm, mul_zero]) (by simp),
    real_inner_smul_right, real_inner_self_eq_norm_sq, (eb C).orthonormal.1 i, one_pow, mul_one]

/-- **From finitely many values to Gaussian draws.** A polynomial of degree at most five in the coordinates of a batch of Gaussian
draws has the same mean under the law `pt` of `FactorUnbiased`. -/
theorem transfer (hμ : GaussOp.IsN μ 0 (fun t => ⟪C t, t⟫)) (sC : ∀ x y, ⟪C x, y⟫ = ⟪x, C y⟫) (C0 : ∀ x, 0 ≤ ⟪C x, x⟫)
    (hd : d ≤ 5) {G : (J → E) → ℝ} (hG : Po (eb C) (ev C) d G) : ∫ ε, G ε ∂Measure.pi (fun _ : J => μ) =
      ∑ β : J → Fin (Module.finrank ℝ E) → Fin 3, pr (pr prb) β * G fun j => pt (eb C) (ev C) (β j) := by
  obtain ⟨cG, P, p1, p2⟩ := hG
  have mg : Measurable (gp (eb C) (ev C)) := by unfold gp; fun_prop
  have := hμ.prob
  have e := law hμ sC C0
  have : ∀ _ : J, SigmaFinite ((Measure.pi fun _ : Fin (Module.finrank ℝ E) => gaussianReal 0 1).map (gp (eb C) (ev C))) :=
    fun _ => by rw [← e]; infer_instance
  have mp : Measurable fun (t : J → Fin (Module.finrank ℝ E) → ℝ) (j : J) => gp (eb C) (ev C) (t j) :=
    measurable_pi_iff.mpr fun j => mg.comp (measurable_pi_apply j)
  rw [e, ← Measure.pi_map_pi fun _ => mg.aemeasurable, integral_map mp.aemeasurable cG.aestronglyMeasurable]
  refine Eq.trans ?_ ((quad P (p1.trans hd)).trans (sum_congr rfl fun β _ => congrArg _ (p2 fun j i => val (β j i)).symm))
  exact integral_congr_ae (.of_forall p2)

omit [Fintype J] [DecidableEq J] [MeasurableSpace E] [BorelSpace E] in
theorem cov (sC : ∀ x y, ⟪C x, y⟫ = ⟪x, C y⟫) (C0 : ∀ x, 0 ≤ ⟪C x, x⟫) (e : E) : Cv (pr prb) (pt (eb C) (ev C)) e = C e := by
  rw [pt_cov _ (ev_nonneg sC C0), ← spec sC e, CutRule.diag_apply]

/-- **The unbiased estimate of `|Z e|²` for Gaussian scores.** The batch has `B = m + 1` independent draws from the Gaussian law
with mean zero and covariance `C`, and `Z = h² C / B`. -/
theorem unbiased (hμ : GaussOp.IsN μ 0 (fun t => ⟪C t, t⟫)) (sC : ∀ x y, ⟪C x, y⟫ = ⟪x, C y⟫) (C0 : ∀ x, 0 ≤ ⟪C x, x⟫)
    (hN : 2 ≤ Fintype.card J) (h : ℝ) (e : E) {m : ℝ} (hm : m = Fintype.card J - 1) :
    ∫ ε : J → E, (‖Zh id h ε e‖ ^ 2 - LinearMap.trace ℝ E (Zh id h ε).toLinearMap * ⟪Zh id h ε e, e⟫ / m)
      ∂Measure.pi (fun _ : J => μ) = (1 + 1 / m - 2 / m ^ 2) * ‖(h ^ 2 / Fintype.card J : ℝ) • C e‖ ^ 2 := by
  have g : Po (eb C) (ev C) 4 fun ε : J → E => ‖Zh id h ε e‖ ^ 2 -
      LinearMap.trace ℝ E (Zh id h ε).toLinearMap * ⟪Zh id h ε e, e⟫ / m := by
    have := (Po.norm (b := eb C) (l := ev C) (J := J) h e).sub (((Po.trace h).mul (Po.est h e e)).const_mul m⁻¹)
    refine Eq.mp (congrArg _ (funext fun ε => ?_)) this
    ring
  rw [transfer hμ sC C0 (by norm_num) g, ← cov sC C0]
  exact FactorUnbiased.unbiased (pr_sum prb_sum) (pt_mean _ _) (pt_matched _ (ev_nonneg sC C0)) hN h e hm

/-- **The squares of the factors average to the square of the exact factor for Gaussian scores.** -/
theorem squared (hμ : GaussOp.IsN μ 0 (fun t => ⟪C t, t⟫)) (sC : ∀ x y, ⟪C x, y⟫ = ⟪x, C y⟫) (C0 : ∀ x, 0 ≤ ⟪C x, x⟫)
    (hN : 3 ≤ Fintype.card J) (h : ℝ) (e : E) {m : ℝ} (hm : m = Fintype.card J - 1) :
    ∫ ε : J → E, ⟪e - Zh id h ε e + (1 / (4 * (1 + 1 / m - 2 / m ^ 2))) • (Zh id h ε (Zh id h ε e) -
        (LinearMap.trace ℝ E (Zh id h ε).toLinearMap / m) • Zh id h ε e), e⟫ ∂Measure.pi (fun _ : J => μ) =
      ‖e - (1 / 2 : ℝ) • (h ^ 2 / Fintype.card J : ℝ) • C e‖ ^ 2 := by
  have g : Po (eb C) (ev C) 4 fun ε : J → E => ⟪e - Zh id h ε e + (1 / (4 * (1 + 1 / m - 2 / m ^ 2))) • (Zh id h ε (Zh id h ε e) -
      (LinearMap.trace ℝ E (Zh id h ε).toLinearMap / m) • Zh id h ε e), e⟫ := by
    have a := (Po.norm (b := eb C) (l := ev C) (J := J) h e).sub (((Po.trace h).mul (Po.est h e e)).const_mul m⁻¹)
    have := ((Po.const (b := eb C) (l := ev C) (J := J) (d := 4) (‖e‖ ^ 2)).sub ((Po.est h e e).mono (by norm_num))).add
      (a.const_mul (1 / (4 * (1 + 1 / m - 2 / m ^ 2))))
    refine Eq.mp (congrArg _ (funext fun ε => ?_)) this
    have s : ⟪Zh id h ε (Zh id h ε e), e⟫ = ‖Zh id h ε e‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, est_inner, est_inner]
      exact congrArg _ (sum_congr rfl fun j _ => mul_comm _ _)
    rw [inner_add_left, inner_sub_left, real_inner_smul_left, inner_sub_left, real_inner_smul_left, s, real_inner_self_eq_norm_sq]
    ring
  rw [transfer hμ sC C0 (by norm_num) g, ← cov sC C0]
  exact FactorUnbiased.squared (pr_sum prb_sum) (pt_mean _ _) (pt_matched _ (ev_nonneg sC C0)) hN h e hm

end batch

end RTS.FactorGauss
