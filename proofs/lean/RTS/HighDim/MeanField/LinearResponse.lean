import RTS.HighDim.MeanField.CoordinateAverages
import RTS.Basics.Analysis.VolterraEquation

/-!
# The linear response of one coordinate (paper: `res:mean-field`)

`Fam L F`: a jointly continuous family `F σ z` that grows more slowly than `exp (ε E)` for every `ε > 0`, uniformly for
bounded `σ`. For an observable `h` on `(x, v)`, `Q h σ z` is the derivative of `h ∘ phi σ` in the velocity and
`Re h σ = ∫ v Q h σ`. `response`: `Re h σ = ∫ (v² - 1) h (phi σ)`.
-/

open Real MeasureTheory Measure ProbabilityTheory Metric Set Filter Topology
open scoped ENNReal

namespace RTS.MeanResponse

open MeanStart MeanLln
open PairLaw (mu En)
open MeanFree (Po X phi J phi_en phi_cont phi_deriv J_cont J_bound phi_zero phi_curve)

variable {L l l1 : ℝ → ℝ}

/-- A jointly continuous family of subexponential growth in the energy. -/
structure Fam (L : ℝ → ℝ) (F : ℝ → LeapMap.Z → ℝ) : Prop where
  c : Continuous fun p : ℝ × LeapMap.Z => F p.1 p.2
  g : ∀ Θ ε : ℝ, 0 < ε → ∃ C, 0 ≤ C ∧ ∀ σ, |σ| ≤ Θ → ∀ z, |F σ z| ≤ C * exp (ε * En L z)

namespace Fam

variable {F G : ℝ → LeapMap.Z → ℝ}

theorem c1 (hF : Fam L F) (σ : ℝ) : Continuous (F σ) := hF.c.comp (Continuous.prodMk_right σ)

theorem mul (hF : Fam L F) (hG : Fam L G) : Fam L fun σ z => F σ z * G σ z := by
  refine ⟨hF.c.mul hG.c, fun Θ ε hε => ?_⟩
  obtain ⟨C, C0, hC⟩ := hF.g Θ (ε / 2) (by positivity)
  obtain ⟨D, D0, hD⟩ := hG.g Θ (ε / 2) (by positivity)
  refine ⟨C * D, by positivity, fun σ hσ z => ?_⟩
  rw [abs_mul]
  calc _ ≤ (C * exp (ε / 2 * En L z)) * (D * exp (ε / 2 * En L z)) := by
        gcongr; exacts [hC σ hσ z, hD σ hσ z]
    _ = _ := by rw [show ε * En L z = ε / 2 * En L z + ε / 2 * En L z by ring, exp_add]; ring

theorem add (hF : Fam L F) (hG : Fam L G) : Fam L fun σ z => F σ z + G σ z := by
  refine ⟨hF.c.add hG.c, fun Θ ε hε => ?_⟩
  obtain ⟨C, C0, hC⟩ := hF.g Θ ε hε
  obtain ⟨D, D0, hD⟩ := hG.g Θ ε hε
  refine ⟨C + D, by positivity, fun σ hσ z => (abs_add_le _ _).trans ?_⟩
  rw [add_mul]; exact add_le_add (hC σ hσ z) (hD σ hσ z)

theorem const_mul (hF : Fam L F) (a : ℝ) : Fam L fun σ z => a * F σ z := by
  refine ⟨continuous_const.mul hF.c, fun Θ ε hε => ?_⟩
  obtain ⟨C, C0, hC⟩ := hF.g Θ ε hε
  refine ⟨|a| * C, by positivity, fun σ hσ z => ?_⟩
  rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (hC σ hσ z) (abs_nonneg _)

theorem sub (hF : Fam L F) (hG : Fam L G) : Fam L fun σ z => F σ z - G σ z := by
  have := hF.add (hG.const_mul (-1)); simpa [sub_eq_add_neg] using this

theorem at_time (hF : Fam L F) (σ₀ : ℝ) : Fam L fun _ => F σ₀ := by
  refine ⟨(hF.c1 σ₀).comp continuous_snd, fun Θ ε hε => ?_⟩
  obtain ⟨C, C0, hC⟩ := hF.g |σ₀| ε hε
  exact ⟨C, C0, fun _ _ z => hC σ₀ le_rfl z⟩

theorem one (P : Po L l l1) : Fam L fun _ _ => 1 := by
  refine ⟨continuous_const, fun Θ ε hε => ?_⟩
  obtain ⟨c, c0, hc⟩ := one_le P hε
  exact ⟨c, c0, fun _ _ z => by rw [abs_one]; exact hc z⟩

theorem npow (P : Po L l l1) (hF : Fam L F) (k : ℕ) : Fam L fun σ z => F σ z ^ k := by
  induction k with
  | zero => simpa using one P
  | succ k ih => simpa only [pow_succ] using ih.mul hF

/-- Powers under the weight of the exponential moment. -/
theorem pow (P : Po L l l1) (hF : Fam L F) (Θ : ℝ) {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ σ, |σ| ≤ Θ → ∀ z, F σ z ^ (2 * k) ≤ C * exp (ε * En L z) := by
  obtain ⟨C, C0, hC⟩ := (npow P hF (2 * k)).g Θ ε hε
  exact ⟨C, C0, fun σ hσ z => (le_abs_self _).trans (hC σ hσ z)⟩

/-- Functions bounded by a linear function of the energy. -/
theorem lin (P : Po L l l1) {f : LeapMap.Z → ℝ} (cf : Continuous f) {A B : ℝ} (B0 : 0 ≤ B) (h : ∀ z, |f z| ≤ A + B * En L z) :
    Fam L fun _ => f := by
  refine ⟨cf.comp continuous_snd, fun Θ ε hε => ?_⟩
  obtain ⟨c, c0, hc⟩ := one_le P hε
  refine ⟨|A| * c + B / ε, by positivity, fun _ _ z => (h z).trans ?_⟩
  have a : En L z ≤ exp (ε * En L z) / ε := by
    rw [le_div_iff₀ hε]; linarith [add_one_le_exp (ε * En L z)]
  have b := hc z
  calc A + B * En L z ≤ |A| * (c * exp (ε * En L z)) + B * (exp (ε * En L z) / ε) := by
        gcongr
        exact (le_abs_self A).trans (le_mul_of_one_le_right (abs_nonneg _) b)
    _ = _ := by ring

theorem const (P : Po L l l1) (a : ℝ) : Fam L fun _ _ => a := by simpa using (one P).const_mul a

theorem vel (P : Po L l l1) : Fam L fun _ z => z.2 := by
  obtain ⟨b, hb⟩ := P.low
  refine lin P continuous_snd (A := 1 / 2 - b) (B := 1) zero_le_one fun z => ?_
  have := hb z.1
  rw [En, abs_le]; constructor <;> nlinarith [sq_nonneg (z.2 - 1), sq_nonneg (z.2 + 1)]

theorem pot (P : Po L l l1) : Fam L fun _ z => L z.1 := by
  obtain ⟨b, hb⟩ := P.low
  refine lin P (P.cL.comp continuous_fst) (A := |b| - b) (B := 1) zero_le_one fun z => ?_
  have := hb z.1
  rw [En, abs_le]; constructor <;> nlinarith [sq_nonneg z.2, neg_abs_le b, le_abs_self b, abs_nonneg b]

theorem force (P : Po L l l1) : (Fam L fun _ z => l z.1) ∧ Fam L fun _ z => l1 z.1 := by
  obtain ⟨C, hC⟩ := P.gr 1 one_pos
  have a : ∀ z : LeapMap.Z, |l z.1| + |l1 z.1| ≤ C + 1 * En L z := fun z => by
    have := hC z.1
    rw [En]; nlinarith [sq_nonneg z.2]
  exact ⟨lin P (P.cl.comp continuous_fst) zero_le_one fun z => by linarith [a z, abs_nonneg (l1 z.1)],
    lin P (P.cl1.comp continuous_fst) zero_le_one fun z => by linarith [a z, abs_nonneg (l z.1)]⟩

/-- Composition with the free flow. -/
theorem flow (P : Po L l l1) {f : LeapMap.Z → ℝ} (hf : Fam L fun _ => f) : Fam L fun σ z => f (phi l σ z) := by
  refine ⟨(hf.c1 0).comp (phi_cont P), fun Θ ε hε => ?_⟩
  obtain ⟨C, C0, hC⟩ := hf.g 0 ε hε
  exact ⟨C, C0, fun σ _ z => by rw [← phi_en P σ z]; exact hC 0 (by simp) _⟩

/-- The derivative of the free flow in the velocity. -/
theorem jac (P : Po L l l1) : (Fam L fun σ z => (J l l1 σ z (0, 1)).1) ∧ Fam L fun σ z => (J l l1 σ z (0, 1)).2 := by
  have c : Continuous fun p : ℝ × LeapMap.Z => J l l1 p.1 p.2 (0, 1) :=
    (continuous_snd.comp (J_cont P)).comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
  obtain ⟨b, hb⟩ := P.low
  have g : ∀ Θ ε : ℝ, 0 < ε → ∃ C, 0 ≤ C ∧ ∀ σ, |σ| ≤ Θ → ∀ z, ‖J l l1 σ z (0, 1)‖ ≤ C * exp (ε * En L z) := fun Θ ε hε => by
    obtain ⟨C, hC⟩ := P.gr (ε / (|Θ| + 1)) (by positivity)
    refine ⟨exp ((1 + |C|) * |Θ| + ε * |b|), (exp_pos _).le, fun σ hσ z => (J_bound P (by positivity) hC σ z (0, 1)).trans ?_⟩
    have n : ‖((0, 1) : LeapMap.Z)‖ = 1 := by simp [Prod.norm_def]
    rw [n, one_mul, ← exp_add]
    refine exp_le_exp.mpr ?_
    have s1 : |σ| ≤ |Θ| := hσ.trans (le_abs_self _)
    have e0 : -|b| ≤ En L z := by
      have := hb z.1
      rw [En]; nlinarith [sq_nonneg z.2, neg_abs_le b]
    have h1 : (1 + C) * |σ| ≤ (1 + |C|) * |Θ| := by
      calc _ ≤ (1 + |C|) * |σ| := by gcongr; exact le_abs_self _
        _ ≤ _ := by gcongr
    have h2 : ε / (|Θ| + 1) * En L z * |σ| ≤ ε * |b| + ε * En L z := by
      have f1 : ε / (|Θ| + 1) * |σ| ≤ ε := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith [abs_nonneg σ]
      have f0 : 0 ≤ ε / (|Θ| + 1) * |σ| := by positivity
      nlinarith [mul_nonneg f0 (by linarith : (0 : ℝ) ≤ En L z + |b|), mul_nonneg (sub_nonneg.mpr f1)
        (by linarith : (0 : ℝ) ≤ En L z + |b|),
        mul_nonneg f0 (abs_nonneg b)]
    linarith
  refine ⟨⟨continuous_fst.comp c, fun Θ ε hε => ?_⟩, ⟨continuous_snd.comp c, fun Θ ε hε => ?_⟩⟩
  · obtain ⟨C, C0, hC⟩ := g Θ ε hε
    exact ⟨C, C0, fun σ hσ z => (norm_fst_le (J l l1 σ z (0, 1))).trans (hC σ hσ z)⟩
  · obtain ⟨C, C0, hC⟩ := g Θ ε hε
    exact ⟨C, C0, fun σ hσ z => (norm_snd_le (J l l1 σ z (0, 1))).trans (hC σ hσ z)⟩

end Fam

/-! ### Integrals -/

variable {F F' : ℝ → LeapMap.Z → ℝ}

theorem fam_dom (P : Po L l l1) (hF : Fam L F) (Θ : ℝ) :
    ∃ G : LeapMap.Z → ℝ, Integrable G (mu L) ∧ ∀ σ, |σ| ≤ Θ → ∀ z, ‖F σ z‖ ≤ G z := by
  obtain ⟨ε, H⟩ := exists_ex P
  obtain ⟨C, C0, hC⟩ := hF.g Θ ε H.pos
  exact ⟨_, H.i2.const_mul C, hC⟩

theorem fam_int (P : Po L l l1) (hF : Fam L F) (σ : ℝ) : Integrable (F σ) (mu L) := by
  obtain ⟨G, IG, hG⟩ := fam_dom P hF |σ|
  exact IG.mono' (hF.c1 σ).aestronglyMeasurable (.of_forall (hG σ le_rfl))

theorem fam_cont (P : Po L l l1) (hF : Fam L F) : Continuous fun σ => ∫ z, F σ z ∂mu L := by
  refine continuous_iff_continuousAt.mpr fun σ₀ => ?_
  obtain ⟨G, IG, hG⟩ := fam_dom P hF (|σ₀| + 1)
  refine tendsto_integral_filter_of_dominated_convergence G (.of_forall fun σ => (hF.c1 σ).aestronglyMeasurable) ?_ IG
    (.of_forall fun z => ((hF.c.comp (Continuous.prodMk_left z)).tendsto σ₀))
  filter_upwards [(continuous_abs.tendsto σ₀).eventually_lt_const (show |σ₀| < |σ₀| + 1 by linarith)] with σ hσ
  exact .of_forall (hG σ hσ.le)

theorem fam_deriv (P : Po L l l1) (hF : Fam L F) (hF' : Fam L F') (h : ∀ σ z, HasDerivAt (fun σ => F σ z) (F' σ z) σ) (σ₀ : ℝ) :
    HasDerivAt (fun σ => ∫ z, F σ z ∂mu L) (∫ z, F' σ₀ z ∂mu L) σ₀ := by
  obtain ⟨G, IG, hG⟩ := fam_dom P hF' (|σ₀| + 1)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := {σ | |σ| < |σ₀| + 1})
    ((continuous_abs.tendsto σ₀).eventually_lt_const (show |σ₀| < |σ₀| + 1 by linarith))
    (.of_forall fun σ => (hF.c1 σ).aestronglyMeasurable) (fam_int P hF σ₀) (hF'.c1 σ₀).aestronglyMeasurable
    (.of_forall fun z σ hσ => hG σ (le_of_lt hσ) z) IG (.of_forall fun z σ _ => h σ z)).2

/-! ### Observables -/

/-- Continuously differentiable observables of subexponential growth. -/
structure Obs (L : ℝ → ℝ) (h : LeapMap.Z → ℝ) : Prop where
  d : ContDiff ℝ 1 h
  g0 : Fam L fun _ => h
  g1 : Fam L fun _ z => fderiv ℝ h z (1, 0)
  g2 : Fam L fun _ z => fderiv ℝ h z (0, 1)

/-- The derivative along the free flow. -/
noncomputable def dot (l : ℝ → ℝ) (h : LeapMap.Z → ℝ) (z : LeapMap.Z) : ℝ := fderiv ℝ h z (X l z)

/-- The derivative of `h ∘ phi σ` in the velocity. -/
noncomputable def Q (l l1 : ℝ → ℝ) (h : LeapMap.Z → ℝ) (σ : ℝ) (z : LeapMap.Z) : ℝ := fderiv ℝ h (phi l σ z) (J l l1 σ z (0, 1))

/-- The response of the mean of `h` to a unit impulse along the velocity. -/
noncomputable def Re (L l l1 : ℝ → ℝ) (h : LeapMap.Z → ℝ) (σ : ℝ) : ℝ := ∫ z, z.2 * Q l l1 h σ z ∂mu L

variable {h : LeapMap.Z → ℝ}

theorem split (f : LeapMap.Z →L[ℝ] ℝ) (w : LeapMap.Z) : f w = w.1 * f (1, 0) + w.2 * f (0, 1) := by
  have : w = w.1 • ((1, 0) : LeapMap.Z) + w.2 • ((0, 1) : LeapMap.Z) := by ext <;> simp
  conv_lhs => rw [this]
  rw [map_add, map_smul, map_smul]; rfl

theorem Q_fam (P : Po L l l1) (O : Obs L h) : Fam L (Q l l1 h) := by
  have a := ((Fam.jac P).1.mul (Fam.flow P O.g1)).add ((Fam.jac P).2.mul (Fam.flow P O.g2))
  have e : (fun σ z => (J l l1 σ z (0, 1)).1 * fderiv ℝ h (phi l σ z) (1, 0) + (J l l1 σ z (0, 1)).2 * fderiv ℝ h (phi l σ z)
    (0, 1)) =
      Q l l1 h := by funext σ z; exact (split _ _).symm
  rwa [e] at a

theorem dot_fam (P : Po L l l1) (O : Obs L h) : Fam L fun _ => dot l h := by
  have a := ((Fam.vel P).mul O.g1).sub ((Fam.force P).1.mul O.g2)
  have e : (fun (_ : ℝ) (z : LeapMap.Z) => z.2 * fderiv ℝ h z (1, 0) - l z.1 * fderiv ℝ h z (0, 1)) = fun _ => dot l h := by
    funext σ z; rw [dot, split _ (X l z)]; simp only [X]; ring
  rwa [e] at a

theorem flow_deriv (P : Po L l l1) (O : Obs L h) (z : LeapMap.Z) (σ : ℝ) :
    HasDerivAt (fun σ => h (phi l σ z)) (dot l h (phi l σ z)) σ :=
  ((O.d.differentiable one_ne_zero (phi l σ z)).hasFDerivAt).comp_hasDerivAt σ (phi_deriv P z σ)

/-- The derivative in the velocity of the start. -/
theorem vel_deriv (P : Po L l l1) (O : Obs L h) {σ : ℝ} (hσ : 0 ≤ σ) (x v : ℝ) :
    HasDerivAt (fun v => h (phi l σ (x, v))) (Q l l1 h σ (x, v)) v := by
  have a := phi_curve P (c := fun v => ((x, v) : LeapMap.Z)) (s₀ := v) (q := 1)
    ((hasDerivAt_const v x).prodMk (hasDerivAt_id v)) hσ
  have b := ((O.d.differentiable one_ne_zero (phi l σ (x, v))).hasFDerivAt).comp_hasDerivAt v a
  rw [one_smul] at b; exact b

theorem pdf_deriv (v : ℝ) : HasDerivAt (gaussianPDFReal 0 1) (-v * gaussianPDFReal 0 1 v) v := by
  have g : gaussianPDFReal 0 1 = fun v => (√(2 * π))⁻¹ * exp (-v ^ 2 / 2) := by funext v; simp [gaussianPDFReal]
  have a : HasDerivAt (fun v : ℝ => -v ^ 2 / 2) (-v) v := by
    have := ((hasDerivAt_pow 2 v).fun_neg).div_const 2
    refine this.congr_deriv ?_; push_cast; ring
  have b := (a.exp).const_mul (√(2 * π))⁻¹
  rw [g]
  exact b.congr_deriv (by ring)

theorem pdf_int {F : ℝ → ℝ} (hF : Integrable F (gaussianReal 0 1)) : Integrable fun v => gaussianPDFReal 0 1 v * F v := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
    (.of_forall fun _ => ENNReal.ofReal_lt_top)] at hF
  refine hF.congr (.of_forall fun v => ?_)
  beta_reduce
  rw [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 v), smul_eq_mul]

/-- Integration by parts against the Gaussian law. -/
theorem gauss_ibp {f f' : ℝ → ℝ} (hf : ∀ v, HasDerivAt f (f' v) v) (I1 : Integrable (fun v => v * f' v) (gaussianReal 0 1))
    (I2 : Integrable (fun v => (v ^ 2 - 1) * f v) (gaussianReal 0 1)) (I3 : Integrable (fun v => v * f v) (gaussianReal 0 1)) :
    ∫ v, v * f' v ∂gaussianReal 0 1 = ∫ v, (v ^ 2 - 1) * f v ∂gaussianReal 0 1 := by
  have d : ∀ v, HasDerivAt (fun v => gaussianPDFReal 0 1 v * (v * f v))
      (gaussianPDFReal 0 1 v * (v * f' v) - gaussianPDFReal 0 1 v * ((v ^ 2 - 1) * f v)) v := fun v => by
    have a := (pdf_deriv v).fun_mul ((hasDerivAt_id' v).fun_mul (hf v))
    refine a.congr_deriv ?_
    generalize gaussianPDFReal 0 1 v = p
    ring
  have key := integral_eq_zero_of_hasDerivAt_of_integrable d ((pdf_int I1).sub (pdf_int I2)) (pdf_int I3)
  rw [integral_sub (pdf_int I1) (pdf_int I2), sub_eq_zero] at key
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero, integral_gaussianReal_eq_integral_smul one_ne_zero]
  exact key

/-- For a fixed position the family is integrable in the velocity. -/
theorem fam_vel (hF : Fam L F) (σ x : ℝ) : Integrable (fun v => F σ (x, v)) (gaussianReal 0 1) := by
  obtain ⟨C, C0, hC⟩ := hF.g |σ| (1 / 2) (by norm_num)
  refine (((CoordNoise.int_one (t := 1 / 4) (by norm_num)).1.const_mul (C * exp (1 / 2 * L x)))).mono'
    ((hF.c1 σ).comp (Continuous.prodMk_right x)).aestronglyMeasurable (.of_forall fun v =>
    (hC σ le_rfl (x, v)).trans (le_of_eq ?_))
  rw [mul_assoc, ← exp_add, En]; congr 2; ring

theorem response (P : Po L l l1) (O : Obs L h) {σ : ℝ} (hσ : 0 ≤ σ) :
    Re L l l1 h σ = ∫ z, (z.2 ^ 2 - 1) * h (phi l σ z) ∂mu L := by
  have pr := prob_pr P
  have f1 : Fam L fun σ z => z.2 * Q l l1 h σ z := (Fam.vel P).mul (Q_fam P O)
  have fv : Fam L fun _ z => z.2 ^ 2 - 1 := (Fam.npow P (Fam.vel P) 2).sub (Fam.one P)
  have f2 : Fam L fun σ z => (z.2 ^ 2 - 1) * h (phi l σ z) := fv.mul (Fam.flow P O.g0)
  have f3 : Fam L fun σ z => z.2 * h (phi l σ z) := (Fam.vel P).mul (Fam.flow P O.g0)
  rw [Re, mu, integral_prod _ (fam_int P f1 σ), integral_prod _ (fam_int P f2 σ)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  exact gauss_ibp (vel_deriv P O hσ x) (fam_vel f1 σ x) (fam_vel f2 σ x) (fam_vel f3 σ x)

theorem Re_cont (P : Po L l l1) (O : Obs L h) : Continuous (Re L l l1 h) := fam_cont P ((Fam.vel P).mul (Q_fam P O))

end RTS.MeanResponse
