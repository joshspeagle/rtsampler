import RTS.HighDim.MeanField.CollectiveModeExamples

/-!
# The energy error of a product target at large dimension (paper: `res:product-quartic`)

`shadow_limit`: the variance of the change of the average of the one-coordinate modifier `φ₁ = -L₁'' v²/24 + (L₁')²/12` along
the exact
flow, multiplied by the dimension, tends to `2 (Γ(0) - Γ(θ))`, where `Γ` is the limit of the covariances (`Gam`).
`full_limit`: the same limit
for the modifier of the whole target.
-/

open Real MeasureTheory Measure ProbabilityTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace RTS.MeanShadow

open Sampler MartsLimit ProductStart MeanStart MeanResponse MeanDuhamel MeanCorrelation MeanField
open KickStep (avg)
open PairLaw (mu En)
open MeanFree (Po X phi phi_zero)

variable {L l l1 l2 : ℝ → ℝ} {n : ℕ} {ε : ℝ}

/-- The assumptions on the potential of one coordinate, with a third derivative. -/
structure Pt (L l l1 l2 : ℝ → ℝ) : Prop where
  po : Po L l l1
  d2 : ∀ x, HasDerivAt l1 (l2 x) x
  g2 : ∀ ε > 0, ∃ C, ∀ x, |l2 x| ≤ C * exp (ε * L x)

/-- The modifier of one coordinate. -/
noncomputable def p1 (l l1 : ℝ → ℝ) (y : LeapMap.Z) : ℝ := -(l1 y.1 * y.2 ^ 2) / 24 + l y.1 ^ 2 / 12

/-- The centred modifier. -/
noncomputable def gc (L l l1 : ℝ → ℝ) (y : LeapMap.Z) : ℝ :=
  p1 l l1 y - (-(∫ x, l1 x ∂pr L) / 24 * y.2 ^ 2 + (∫ x, l x ^ 2 ∂pr L) / 12)

theorem l2_fam (P : Pt L l l1 l2) : Fam L fun _ y => l2 y.1 := by
  have c : Continuous l2 := by
    have := P.po.c1.continuous_deriv le_rfl
    rwa [show deriv l1 = l2 from funext fun x => (P.d2 x).deriv] at this
  refine ⟨c.comp (continuous_fst.comp continuous_snd), fun Θ ε hε => ?_⟩
  obtain ⟨C, hC⟩ := P.g2 ε hε
  refine ⟨|C|, abs_nonneg _, fun _ _ z => (hC z.1).trans ?_⟩
  have : ε * L z.1 ≤ ε * En L z := by rw [En]; nlinarith [mul_nonneg hε.le (sq_nonneg z.2)]
  calc C * exp (ε * L z.1) ≤ |C| * exp (ε * L z.1) := by gcongr; exact le_abs_self _
    _ ≤ _ := by gcongr

theorem p1_fam (P : Po L l l1) : Fam L fun _ => p1 l l1 := by
  have a := (((Fam.force P).2.mul (Fam.npow P (Fam.vel P) 2)).const_mul (-1 / 24)).add
    ((Fam.npow P (Fam.force P).1 2).const_mul (1 / 12))
  have e : (fun (_ : ℝ) (y : LeapMap.Z) => -1 / 24 * (l1 y.1 * y.2 ^ 2) + 1 / 12 * l y.1 ^ 2) = fun _ => p1 l l1 := by
    funext _ y; rw [p1]; ring
  rwa [e] at a

theorem p1_obs (P : Pt L l l1 l2) : Obs L (p1 l l1) := by
  have hf := Fam.force P.po
  have hv := Fam.vel P.po
  have d : ∀ z : LeapMap.Z, HasFDerivAt (p1 l l1) ((-(1 / 24) : ℝ) • (l1 z.1 • ((2 * z.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) +
      z.2 ^ 2 • (l2 z.1 • ContinuousLinearMap.fst ℝ ℝ ℝ)) +
      (1 / 12 : ℝ) • ((2 * l z.1) • (l1 z.1 • ContinuousLinearMap.fst ℝ ℝ ℝ))) z := fun z => by
    have a : HasFDerivAt (fun y : LeapMap.Z => l1 y.1) (l2 z.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
      (P.d2 z.1).comp_hasFDerivAt z hasFDerivAt_fst
    have b : HasFDerivAt (fun y : LeapMap.Z => l y.1) (l1 z.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
      (P.po.d1 z.1).comp_hasFDerivAt z hasFDerivAt_fst
    have c : HasFDerivAt (fun y : LeapMap.Z => y.2 ^ 2) ((2 * z.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
      have := (hasFDerivAt_snd (𝕜 := ℝ) (p := z)).pow 2
      simpa using this
    have b2 : HasFDerivAt (fun y : LeapMap.Z => l y.1 ^ 2) ((2 * l z.1) • (l1 z.1 • ContinuousLinearMap.fst ℝ ℝ ℝ)) z := by
      have := b.pow 2
      simpa using this
    refine (((a.mul c).const_mul (-(1 / 24))).add (b2.const_mul (1 / 12))).congr_of_eventuallyEq (.of_forall fun y => ?_)
    simp only [p1, Pi.add_apply, Pi.mul_apply]; ring
  have cl : ContDiff ℝ 1 l := P.po.Cl.of_le (by norm_num)
  refine ⟨?_, p1_fam P.po, ?_, ?_⟩
  · have a : ContDiff ℝ 1 fun y : LeapMap.Z => l1 y.1 := P.po.c1.comp contDiff_fst
    have b : ContDiff ℝ 1 fun y : LeapMap.Z => l y.1 := cl.comp contDiff_fst
    exact ((a.mul (contDiff_snd.pow 2)).neg.div_const 24).add ((b.pow 2).div_const 12)
  · have a := (((Fam.npow P.po hv 2).mul (l2_fam P)).const_mul (-(1 / 24))).add ((hf.1.mul hf.2).const_mul (1 / 6))
    have e : (fun (_ : ℝ) (z : LeapMap.Z) => -(1 / 24) * (z.2 ^ 2 * l2 z.1) + 1 / 6 * (l z.1 * l1 z.1)) = fun _ z =>
      fderiv ℝ (p1 l l1) z (1, 0) := by
      funext _ z; rw [(d z).fderiv]; simp; ring
    rwa [e] at a
  · have a := (hf.2.mul hv).const_mul (-(1 / 12))
    have e : (fun (_ : ℝ) (z : LeapMap.Z) => -(1 / 12) * (l1 z.1 * z.2)) = fun _ z => fderiv ℝ (p1 l l1) z (0, 1) := by
      funext _ z; rw [(d z).fderiv]; simp; ring
    rwa [e] at a

theorem gc_fam (P : Po L l l1) : Fam L fun _ => gc L l l1 := by
  have a := (p1_fam P).sub (((Fam.npow P (Fam.vel P) 2).const_mul (-(∫ x, l1 x ∂pr L) / 24)).add
    (Fam.const P ((∫ x, l x ^ 2 ∂pr L) / 12)))
  exact a

theorem pr_int (P : Po L l l1) {f : ℝ → ℝ} (hf : Fam L fun _ y => f y.1) : Integrable f (pr L) := by
  have := prob_pr P
  have h : MeasurePreserving Prod.fst (mu L) (pr L) := measurePreserving_fst
  have c : Continuous f := (hf.c1 0).comp (Continuous.prodMk_left (0 : ℝ))
  rw [← h.map_eq, integrable_map_measure c.aestronglyMeasurable h.measurable.aemeasurable]
  exact fam_int P hf 0

theorem gc_zero (P : Po L l l1) (v : ℝ) : ∫ x, gc L l l1 (x, v) ∂pr L = 0 := by
  have := prob_pr P
  have i1 := pr_int P (Fam.force P).2
  have i2 := pr_int P (f := fun x => l x ^ 2) (Fam.npow P (Fam.force P).1 2)
  obtain ⟨a, ha⟩ : ∃ a, a = ∫ x, l1 x ∂pr L := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = ∫ x, l x ^ 2 ∂pr L := ⟨_, rfl⟩
  have e : ∀ x, gc L l l1 (x, v) = -(v ^ 2 / 24) * (l1 x - a) + 1 / 12 * (l x ^ 2 - b) := fun x => by
    simp only [gc, p1, ← ha, ← hb]; ring
  simp only [e]
  have s1 := integral_add ((i1.sub (integrable_const a)).const_mul (-(v ^ 2 / 24)))
    ((i2.sub (integrable_const b)).const_mul (1 / 12))
  have s2 := integral_sub i1 (integrable_const a)
  have s3 := integral_sub i2 (integrable_const b)
  simp only [Pi.sub_apply] at s1
  rw [s1, integral_const_mul, integral_const_mul, s2, s3, integral_const, integral_const, probReal_univ, one_smul, one_smul,
    ← ha, ← hb]
  ring

/-- On the sphere the average of `v²` is one. -/
theorem av_sq (z : Phase (Sp n)) : Av (fun y => y.2 ^ 2) z = 1 := by
  have D0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h : ∑ i, (z.2 : Sp n) i ^ 2 = 1 := by
    rw [← SamplerRun.norm_sum]; simp
  rw [Av_eq]
  simp only [SamplerRun.co, mul_pow, sq_sqrt D0.le]
  rw [← Finset.mul_sum, h, mul_one, div_self D0.ne']

theorem av_lin (f g : LeapMap.Z → ℝ) (a b : ℝ) (z : Phase (Sp n)) : Av (fun y => a * f y + b * g y) z = a * Av f z +
    b * Av g z := by
  rw [Av_eq, Av_eq, Av_eq, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring

theorem av_const (c : ℝ) (z : Phase (Sp n)) : Av (fun _ => c) z = c := by
  have : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [Av_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; field_simp

/-- The average of the modifier and of the centred modifier differ by a constant. -/
theorem av_p1 (z : Phase (Sp n)) :
    Av (p1 l l1) z = Av (gc L l l1) z + (-(∫ x, l1 x ∂pr L) / 24 + (∫ x, l x ^ 2 ∂pr L) / 12) := by
  generalize ha : ∫ x, l1 x ∂pr L = a
  generalize hb : ∫ x, l x ^ 2 ∂pr L = b
  have e : gc L l l1 = fun y => 1 * p1 l l1 y + (-1) * (-a / 24 * y.2 ^ 2 + b / 12 * 1) := by
    funext y; rw [gc, ha, hb]; ring
  have e2 := av_lin (n := n) (fun y => y.2 ^ 2) (fun _ => 1) (-a / 24) (b / 12) z
  rw [e, av_lin (p1 l l1) (fun y => -a / 24 * y.2 ^ 2 + b / 12 * 1) 1 (-1) z, e2, av_sq, av_const]; ring

/-- The mean-field autocovariance of the modifier, with `X` the solution of `X = Re φ₁ + X * Re p`. -/
noncomputable def Gam (L l l1 : ℝ → ℝ) (X : ℝ → ℝ) (θ : ℝ) : ℝ :=
  fr L l (gc L l l1) (p1 l l1) θ + ∫ s in (0 : ℝ)..θ, X (θ - s) * fr L l (gc L l l1) (pw l) s

/-- The Volterra equation of the modifier. -/
def Vol (L l l1 : ℝ → ℝ) (h : LeapMap.Z → ℝ) (X : ℝ → ℝ) : Prop :=
  Continuous X ∧ ∀ r, 0 ≤ r → X r = Re L l l1 h r + ∫ s in (0 : ℝ)..r, Re L l l1 (pw l) (r - s) * X s

theorem vol_exists (P : Po L l l1) {h : LeapMap.Z → ℝ} (O : Obs L h) : ∃ X, Vol L l l1 h X ∧
    ∀ Y, Vol L l l1 h Y → ∀ r, 0 ≤ r → Y r = X r := by
  obtain ⟨X, cX, hX⟩ := MeanVolterra.exists_sol (Re_cont P (pw_obs P)) (Re_cont P O)
  exact ⟨X, ⟨cX, hX⟩, fun Y ⟨cY, hY⟩ r hr => MeanVolterra.unique_sol (T := r) (Re_cont P (pw_obs P)) cY cX (fun r h _ => hY r h)
    (fun r h _ => hX r h) hr le_rfl⟩

/-- **The mean-field autocovariance of the modifier.** -/
theorem gam_limit (P : Pt L l l1 l2) {X : ℝ → ℝ} (V : Vol L l l1 (p1 l l1) X) {θ : ℝ} (hθ : 0 ≤ θ) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) * cov[fun z : Phase (Sp n) => Av (p1 l l1) z, fun z =>
    Av (p1 l l1) (fl l n θ z); rh L n]) atTop
      (𝓝 (Gam L l l1 X θ)) := by
  refine (cov_limit P.po (p1_obs P) (gc_fam P.po) (gc_zero P.po) V.1 hθ fun r hr _ => V.2 r hr).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (cov_Cv P.po (gc_fam P.po) (gc_zero P.po) (p1_fam P.po) hn av_p1 θ).symm

/-- **The variance of the change of the modifier along the flow.** -/
theorem shadow_limit (P : Pt L l l1 l2) {X : ℝ → ℝ} (V : Vol L l l1 (p1 l l1) X) {θ : ℝ} (hθ : 0 ≤ θ) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) * Var[fun z : Phase (Sp n) => Av (p1 l l1) (fl l n θ z) - Av (p1 l l1) z; rh L n]) atTop
      (𝓝 (2 * (Gam L l l1 X 0 - Gam L l l1 X θ))) := by
  have a := ((gam_limit P V le_rfl).sub (gam_limit P V hθ)).const_mul 2
  refine a.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have pr := prob_rh P.po (n := n)
  have m0 := av_mem (n := n) P.po (p1_fam P.po) 0
  have m1 := fl_mem P.po hn (p1_fam P.po) θ
  have ca : Continuous fun z : Phase (Sp n) => Av (p1 l l1) z := Av_cont ((p1_fam P.po).c1 0)
  have v1 : Var[fun z : Phase (Sp n) => Av (p1 l l1) (fl l n θ z); rh L n] =
    Var[fun z : Phase (Sp n) => Av (p1 l l1) z; rh L n] :=
    (fl_mp P.po hn θ).variance_fun_comp ca.aemeasurable
  have z0 : (fun z : Phase (Sp n) => Av (p1 l l1) (fl l n 0 z)) = fun z => Av (p1 l l1) z := by funext z; rw [fl_zero P.po]
  have s := variance_fun_sub m1 m0
  rw [s, v1, z0, covariance_self ca.aemeasurable, covariance_comm]; ring

end RTS.MeanShadow
