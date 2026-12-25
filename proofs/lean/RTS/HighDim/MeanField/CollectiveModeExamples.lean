import RTS.HighDim.MeanField.CollectiveMode
import RTS.Dynamics.GaussianEnergy.EnergyErrorLaw

/-!
# The collective mode: the Gaussian target and the quartic target (paper: `res:mean-field`)

`gauss`: for `L₁ = x²/2` the limiting correlation of the potential at the orbital angle `θ` is `cos(√2 θ)`.
`quartic_po`: the assumptions of `MeanField.mean_field` hold for `L₁ = x²/2 + x⁴/4`.
-/

open Real MeasureTheory Measure ProbabilityTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace RTS.MeanGauss

open Sampler MartsLimit ProductStart MeanStart MeanResponse MeanDuhamel MeanCorrelation MeanField
open PairLaw (mu En)
open MeanFree (Po X phi phi_zero phi_deriv phi_en unique_sol lip_ball)

theorem gauss_po : Po (fun x => x ^ 2 / 2) (fun x => x) fun _ => 1 where
  d0 x := by have := (hasDerivAt_pow 2 x).div_const 2; exact this.congr_deriv (by push_cast; ring)
  d1 x := hasDerivAt_id x
  c1 := contDiff_const
  gr ε hε := ⟨1 + 1 / (2 * ε), fun x => by
    rw [abs_one]
    have : 1 / (2 * ε) + ε * (x ^ 2 / 2) - |x| = (ε * |x| - 1) ^ 2 / (2 * ε) := by rw [← sq_abs x]; field_simp; ring
    have p : 0 ≤ (ε * |x| - 1) ^ 2 / (2 * ε) := by positivity
    linarith⟩
  int := ⟨1 / 2, by norm_num, (integrable_exp_neg_mul_sq (b := 1 / 4) (by norm_num)).congr
    (.of_forall fun x => by beta_reduce; congr 1; ring)⟩

/-- The quartic target of the paper. -/
theorem quartic_po : Po (fun x => x ^ 2 / 2 + x ^ 4 / 4) (fun x => x + x ^ 3) fun x => 1 + 3 * x ^ 2 where
  d0 x := by
    have := ((hasDerivAt_pow 2 x).div_const 2).fun_add ((hasDerivAt_pow 4 x).div_const 4)
    exact this.congr_deriv (by push_cast; ring)
  d1 x := by
    have := (hasDerivAt_id' x).fun_add (hasDerivAt_pow 3 x)
    exact this.congr_deriv (by push_cast; ring)
  c1 := by fun_prop
  gr ε hε := by
    obtain ⟨δ, hδ⟩ : ∃ δ, δ = ε / 8 := ⟨_, rfl⟩
    have δ0 : 0 < δ := by rw [hδ]; positivity
    obtain ⟨K, hK⟩ : ∃ K, K = 7 / 2 + 1 / (4 * δ) := ⟨_, rfl⟩
    refine ⟨3 / 2 + K ^ 2 / (4 * δ), fun x => ?_⟩
    have a1 : |x + x ^ 3| ≤ |x| + |x| ^ 3 := (abs_add_le _ _).trans (by rw [abs_pow])
    have a2 : |1 + 3 * x ^ 2| = 1 + 3 * |x| ^ 2 := by rw [sq_abs, abs_of_pos (by positivity)]
    have a3 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
    have a4 : x ^ 4 = |x| ^ 4 := (Even.pow_abs (by decide) x).symm
    rw [a2, a3, a4]
    generalize |x| = t at a1 ⊢
    have b1 : δ * t ^ 4 + 1 / (4 * δ) * t ^ 2 - t ^ 3 = t ^ 2 * (2 * δ * t - 1) ^ 2 / (4 * δ) := by field_simp; ring
    have b2 : δ * t ^ 4 + K ^ 2 / (4 * δ) - K * t ^ 2 = (2 * δ * t ^ 2 - K) ^ 2 / (4 * δ) := by field_simp; ring
    have c1 : 0 ≤ t ^ 2 * (2 * δ * t - 1) ^ 2 / (4 * δ) := by positivity
    have c2 : 0 ≤ (2 * δ * t ^ 2 - K) ^ 2 / (4 * δ) := by positivity
    have c3 : 0 ≤ ε * t ^ 2 := by positivity
    have c4 : K * t ^ 2 = 7 / 2 * t ^ 2 + 1 / (4 * δ) * t ^ 2 := by rw [hK]; ring
    have c5 : ε * (t ^ 2 / 2 + t ^ 4 / 4) = ε * t ^ 2 / 2 + 2 * (δ * t ^ 4) := by rw [hδ]; ring
    rw [c5]
    nlinarith [sq_nonneg (t - 1)]
  int := ⟨1 / 2, by norm_num, by
    refine (integrable_exp_neg_mul_sq (b := 1 / 4) (by norm_num)).mono' (by fun_prop) (.of_forall fun x => ?_)
    rw [norm_eq_abs, abs_of_pos (exp_pos _)]
    refine exp_le_exp.mpr ?_
    nlinarith [sq_nonneg (x ^ 2)]⟩

theorem pr_gauss : pr (fun x => x ^ 2 / 2) = gaussianReal 0 1 := by
  rw [pr, Measure.tilted, gaussianReal_of_var_ne_zero 0 one_ne_zero]
  congr 1
  funext x
  have e : ∀ x : ℝ, exp (-(x ^ 2 / 2)) = exp (-(1 / 2) * x ^ 2) := fun x => by congr 1; ring
  rw [gaussianPDF, gaussianPDFReal]
  congr 1
  simp only [e, integral_gaussian]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  rw [show π / (1 / 2) = 2 * π by ring, div_eq_inv_mul]
  congr 2; ring

theorem phi_gauss (t : ℝ) (z : LeapMap.Z) : phi (fun x => x) t z = (z.1 * cos t + z.2 * sin t, z.2 * cos t - z.1 * sin t) := by
  have P := gauss_po
  refine unique_sol (lip_ball P.cX) (y₂ := fun t => ((z.1 * cos t + z.2 * sin t, z.2 * cos t - z.1 * sin t) : MeanFree.Z))
    (phi_deriv P z) (fun t => ?_)
    (by rw [phi_zero P]; simp) t
  have a := ((hasDerivAt_cos t).const_mul z.1).fun_add ((hasDerivAt_sin t).const_mul z.2)
  have b := ((hasDerivAt_cos t).const_mul z.2).fun_sub ((hasDerivAt_sin t).const_mul z.1)
  refine (a.prodMk b).congr_deriv ?_
  simp only [X]; ext <;> ring

theorem prod_mom (f g : ℝ → ℝ) : ∫ y, f y.1 * g y.2 ∂mu (fun x => x ^ 2 / 2) = (∫ x, f x ∂gaussianReal 0 1) * ∫ v,
    g v ∂gaussianReal 0 1 := by
  have e : mu (fun x => x ^ 2 / 2) = (pr fun x => x ^ 2 / 2).prod (gaussianReal 0 1) := rfl
  rw [e, pr_gauss]; exact integral_prod_mul f g

theorem lin3 {α : Type*} [MeasurableSpace α] {ν : Measure α} {A B C : α → ℝ} (a b c : ℝ) (iA : Integrable A ν)
    (iB : Integrable B ν)
    (iC : Integrable C ν) : ∫ y, (a * A y + b * B y + c * C y) ∂ν = a * ∫ y, A y ∂ν + b * ∫ y, B y ∂ν + c * ∫ y, C y ∂ν := by
  have s1 := integral_add ((iA.const_mul a).add (iB.const_mul b)) (iC.const_mul c)
  have s2 := integral_add (iA.const_mul a) (iB.const_mul b)
  simp only [Pi.add_apply] at s1 s2
  rw [s1, s2, integral_const_mul, integral_const_mul, integral_const_mul]

theorem mom_two : ∫ x : ℝ, (x ^ 4 - x ^ 2) ∂gaussianReal 0 1 = 2 ∧ ∫ x : ℝ, (x ^ 2 - 1) ∂gaussianReal 0 1 = 0 := by
  have I2 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) := (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
  have I4 : Integrable (fun x : ℝ => x ^ 4) (gaussianReal 0 1) := by
    have := (memLp_id_gaussianReal (μ := 0) (v := 1) 4).integrable_norm_pow (by norm_num)
    refine this.congr (.of_forall fun x => ?_)
    simp only [id, norm_eq_abs]; exact Even.pow_abs (by decide) x
  constructor
  · rw [integral_sub I4 I2, EnergyLaw.gaussian_fourth, PairMeans.gauss_two.1]; norm_num
  · rw [integral_sub I2 (integrable_const _), PairMeans.gauss_two.1]; simp

theorem mom_c : ∫ v : ℝ, (v * v - 1) ∂gaussianReal 0 1 = 0 ∧ ∫ v : ℝ, (v * v * (v * v) - v * v) ∂gaussianReal 0 1 = 2 :=
  ⟨(integral_congr_ae (.of_forall fun v => by ring)).trans mom_two.2,
  (integral_congr_ae (.of_forall fun v => by ring)).trans mom_two.1⟩

/-- The observables `x` and `v`. -/
theorem fams : Fam (fun x => x ^ 2 / 2) (fun _ y => y.1) ∧ Fam (fun x => x ^ 2 / 2) (fun _ y => y.2) ∧
    Fam (fun x => x ^ 2 / 2) fun _ _ => 1 :=
  ⟨(Fam.force gauss_po).1, Fam.vel gauss_po, Fam.one gauss_po⟩

theorem CvL_int : (Integrable (fun y : LeapMap.Z => y.1 * y.1 * (y.2 * y.2 - 1)) (mu fun x => x ^ 2 / 2) ∧
    Integrable (fun y : LeapMap.Z => y.1 * (y.2 * (y.2 * y.2) - y.2)) (mu fun x => x ^ 2 / 2) ∧
    Integrable (fun y : LeapMap.Z => 1 * (y.2 * y.2 * (y.2 * y.2) - y.2 * y.2)) (mu fun x => x ^ 2 / 2)) ∧
    ∫ y, y.1 * y.1 * (y.2 * y.2 - 1) ∂mu (fun x => x ^ 2 / 2) = 0 ∧
    ∫ y, y.1 * (y.2 * (y.2 * y.2) - y.2) ∂mu (fun x => x ^ 2 / 2) = 0 ∧
    ∫ y, 1 * (y.2 * y.2 * (y.2 * y.2) - y.2 * y.2) ∂mu (fun x => x ^ 2 / 2) = 2 := by
  obtain ⟨hx, hv, o⟩ := fams
  have P := gauss_po
  refine ⟨⟨fam_int P ((hx.mul hx).mul ((hv.mul hv).sub o)) 0, fam_int P (hx.mul ((hv.mul (hv.mul hv)).sub hv)) 0,
    fam_int P (o.mul (((hv.mul hv).mul (hv.mul hv)).sub (hv.mul hv))) 0⟩, ?_, ?_, ?_⟩
  · rw [prod_mom (fun x => x * x) (fun v => v * v - 1), mom_c.1, mul_zero]
  · rw [prod_mom (fun x => x) (fun v => v * (v * v) - v), PairMeans.gauss_two.2, zero_mul]
  · rw [prod_mom (fun _ => 1) (fun v => v * v * (v * v) - v * v), mom_c.2]; simp

theorem CvL_gauss (θ : ℝ) : CvL (fun x => x ^ 2 / 2) (fun x => x) θ = sin θ ^ 2 := by
  obtain ⟨⟨i1, i2, i3⟩, m1, m2, m3⟩ := CvL_int
  rw [CvL_eq gauss_po]
  have e : ∀ y : LeapMap.Z, (y.2 ^ 2 - 1) * ((phi (fun x => x) θ y).1 ^ 2 / 2) = cos θ ^ 2 / 2 * (y.1 * y.1 * (y.2 * y.2 - 1)) +
      cos θ * sin θ * (y.1 * (y.2 * (y.2 * y.2) - y.2)) + sin θ ^ 2 / 2 * (1 * (y.2 * y.2 * (y.2 * y.2) - y.2 * y.2)) :=
      fun y => by
    rw [phi_gauss]; ring
  rw [integral_congr_ae (.of_forall e), lin3 _ _ _ i1 i2 i3, m1, m2, m3]; ring

theorem CLL_int : (Integrable (fun y : LeapMap.Z => (y.1 * y.1 * (y.1 * y.1) - y.1 * y.1) * 1) (mu fun x => x ^ 2 / 2) ∧
    Integrable (fun y : LeapMap.Z => (y.1 * (y.1 * y.1) - y.1) * y.2) (mu fun x => x ^ 2 / 2) ∧
    Integrable (fun y : LeapMap.Z => (y.1 * y.1 - 1) * (y.2 * y.2)) (mu fun x => x ^ 2 / 2)) ∧
    ∫ y, (y.1 * y.1 * (y.1 * y.1) - y.1 * y.1) * 1 ∂mu (fun x => x ^ 2 / 2) = 2 ∧
    ∫ y, (y.1 * (y.1 * y.1) - y.1) * y.2 ∂mu (fun x => x ^ 2 / 2) = 0 ∧
    ∫ y, (y.1 * y.1 - 1) * (y.2 * y.2) ∂mu (fun x => x ^ 2 / 2) = 0 := by
  obtain ⟨hx, hv, o⟩ := fams
  have P := gauss_po
  refine ⟨⟨fam_int P ((((hx.mul hx).mul (hx.mul hx)).sub (hx.mul hx)).mul o) 0, fam_int P (((hx.mul (hx.mul hx)).sub hx).mul hv)
    0,
    fam_int P (((hx.mul hx).sub o).mul (hv.mul hv)) 0⟩, ?_, ?_, ?_⟩
  · rw [prod_mom (fun v => v * v * (v * v) - v * v) (fun _ => 1), mom_c.2]; simp
  · rw [prod_mom (fun v => v * (v * v) - v) (fun x => x), PairMeans.gauss_two.2, mul_zero]
  · rw [prod_mom (fun v => v * v - 1) (fun x => x * x), mom_c.1, zero_mul]

theorem CLL_gauss (θ : ℝ) : CLL (fun x => x ^ 2 / 2) (fun x => x) θ = cos θ ^ 2 / 2 := by
  obtain ⟨⟨i1, i2, i3⟩, m1, m2, m3⟩ := CLL_int
  have m : ∫ x : ℝ, x ^ 2 / 2 ∂pr (fun x => x ^ 2 / 2) = 1 / 2 := by rw [pr_gauss, integral_div, PairMeans.gauss_two.1]
  rw [CLL_eq gauss_po, fr, m]
  have e : ∀ y : LeapMap.Z, (y.1 ^ 2 / 2 - 1 / 2) * ((phi (fun x => x) θ y).1 ^ 2 / 2) =
    cos θ ^ 2 / 4 * ((y.1 * y.1 * (y.1 * y.1) - y.1 * y.1) * 1) +
      cos θ * sin θ / 2 * ((y.1 * (y.1 * y.1) - y.1) * y.2) + sin θ ^ 2 / 4 * ((y.1 * y.1 - 1) * (y.2 * y.2)) := fun y => by
    rw [phi_gauss]; ring
  rw [integral_congr_ae (.of_forall e), lin3 _ _ _ i1 i2 i3, m1, m2, m3]; ring

theorem anti (θ s : ℝ) : HasDerivAt (fun s => cos (√2 * s) * cos (2 * (θ - s)) - √2 / 2 * (sin (√2 * s) * sin (2 * (θ - s))))
    (cos (√2 * s) * sin (2 * (θ - s))) s := by
  have q : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
  have a : HasDerivAt (fun s => √2 * s) (√2) s := by simpa using (hasDerivAt_id s).const_mul (√2)
  have b : HasDerivAt (fun s => 2 * (θ - s)) (-2) s := by simpa using ((hasDerivAt_id s).const_sub θ).const_mul 2
  refine ((a.cos.fun_mul b.cos).fun_sub ((a.sin.fun_mul b.sin).const_mul (√2 / 2))).congr_deriv ?_
  linear_combination (-(1 / 2) * cos (√2 * s) * sin (2 * (θ - s))) * q

theorem anti2 (θ s : ℝ) : HasDerivAt (fun s => 1 / 2 * cos (2 * (θ - s))) (sin (2 * (θ - s))) s := by
  have b : HasDerivAt (fun s => 2 * (θ - s)) (-2) s := by simpa using ((hasDerivAt_id s).const_sub θ).const_mul 2
  exact (b.cos.const_mul (1 / 2)).congr_deriv (by ring)

theorem conv_int (θ : ℝ) : ∫ s in (0 : ℝ)..θ, (1 - cos (√2 * s)) * sin (2 * (θ - s)) = 1 / 2 + 1 / 2 * cos (2 * θ) -
    cos (√2 * θ) := by
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := θ) (fun s _ => (anti2 θ s).fun_sub (anti θ s))
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  have e : ∀ s, (1 - cos (√2 * s)) * sin (2 * (θ - s)) = sin (2 * (θ - s)) - cos (√2 * s) * sin (2 * (θ - s)) := fun s => by ring
  simp only [e]
  rw [this]; simp; ring

/-- **The collective mode of the standard normal target**: the correlation of the potential at the orbital angle `θ` tends to
`cos(√2 θ)`. -/
theorem gauss {θ : ℝ} (hθ : 0 ≤ θ) :
    Tendsto (fun n => corr (fun z : Phase (Sp n) => ∑ i, z.1 i ^ 2 / 2) (fun z => ∑ i, (fl (fun x => x) n θ z).1 i ^ 2 / 2)
      (rh (fun x => x ^ 2 / 2) n)) atTop (𝓝 (cos (√2 * θ))) := by
  have P := gauss_po
  have d1 : ∀ θ, deriv (CvL (fun x => x ^ 2 / 2) fun x => x) θ = sin (2 * θ) := fun θ => by
    rw [show CvL (fun x => x ^ 2 / 2) (fun x => x) = fun θ => sin θ ^ 2 from funext CvL_gauss,
      ((hasDerivAt_sin θ).fun_pow 2).deriv, sin_two_mul]
    push_cast; ring
  have d2 : ∀ θ, deriv (CLL (fun x => x ^ 2 / 2) fun x => x) θ = -(1 / 2) * sin (2 * θ) := fun θ => by
    rw [show CLL (fun x => x ^ 2 / 2) (fun x => x) = fun θ => cos θ ^ 2 / 2 from funext CLL_gauss,
      (((hasDerivAt_cos θ).fun_pow 2).div_const 2).deriv,
      sin_two_mul]
    push_cast; ring
  have key := mean_field_of P (X := fun θ => 1 - cos (√2 * θ)) (by fun_prop) (fun r hr => by
    simp only [d1]
    have : ∀ s, sin (2 * (r - s)) * (1 - cos (√2 * s)) = (1 - cos (√2 * s)) * sin (2 * (r - s)) := fun s => mul_comm _ _
    simp only [this]
    have t := cos_sq_add_sin_sq r
    rw [conv_int, CvL_gauss, cos_two_mul]
    linarith) hθ
  have v : Var[fun x : ℝ => x ^ 2 / 2; pr fun x => x ^ 2 / 2] = 1 / 2 := by rw [← CLL_zero P, CLL_gauss]; simp
  have e : (CLL (fun x => x ^ 2 / 2) (fun x => x) θ + ∫ s in (0 : ℝ)..θ,
    (1 - cos (√2 * s)) * deriv (CLL (fun x => x ^ 2 / 2) fun x => x) (θ - s)) /
      Var[fun x : ℝ => x ^ 2 / 2; pr fun x => x ^ 2 / 2] = cos (√2 * θ) := by
    simp only [d2]
    have : ∀ s, (1 - cos (√2 * s)) * (-(1 / 2) * sin (2 * (θ - s))) = -(1 / 2) * ((1 - cos (√2 * s)) * sin (2 * (θ - s))) :=
      fun s => by ring
    simp only [this]
    rw [intervalIntegral.integral_const_mul, conv_int, v, CLL_gauss, cos_two_mul]; ring
  rw [e] at key
  exact key

/-- **The quartic target** satisfies the assumptions, so the limit exists and is given by the Volterra equation. -/
theorem quartic : ∃ X : ℝ → ℝ, Continuous X ∧ ∀ θ, 0 ≤ θ →
    X θ = CvL (fun x => x ^ 2 / 2 + x ^ 4 / 4) (fun x => x + x ^ 3) θ +
      (∫ s in (0 : ℝ)..θ, deriv (CvL (fun x => x ^ 2 / 2 + x ^ 4 / 4) fun x => x + x ^ 3) (θ - s) * X s) ∧
    Tendsto (fun n => corr (fun z : Phase (Sp n) => ∑ i, (z.1 i ^ 2 / 2 + z.1 i ^ 4 / 4))
      (fun z => ∑ i, ((fl (fun x => x + x ^ 3) n θ z).1 i ^ 2 / 2 + (fl (fun x => x + x ^ 3) n θ z).1 i ^ 4 / 4))
      (rh (fun x => x ^ 2 / 2 + x ^ 4 / 4) n)) atTop
      (𝓝 ((CLL (fun x => x ^ 2 / 2 + x ^ 4 / 4) (fun x => x + x ^ 3) θ +
        ∫ s in (0 : ℝ)..θ, X s * deriv (CLL (fun x => x ^ 2 / 2 + x ^ 4 / 4) fun x => x + x ^ 3) (θ - s)) /
        Var[fun x => x ^ 2 / 2 + x ^ 4 / 4; pr fun x => x ^ 2 / 2 + x ^ 4 / 4])) := by
  obtain ⟨X, c, h, -, l⟩ := mean_field quartic_po
  exact ⟨X, c, fun θ hθ => ⟨h θ hθ, l θ hθ⟩⟩

end RTS.MeanGauss
