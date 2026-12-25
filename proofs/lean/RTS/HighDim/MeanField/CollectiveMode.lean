import RTS.HighDim.MeanField.RayCovariances

/-!
# The collective mode of a product target (paper: `res:mean-field`)

`mean_field`: for the exact flow of the ray tracer on `L(x) = Σ L₁(x_i)` started from the stationary law, the correlation of
`L(x₀)` and
`L(x_θ)` at the orbital angle `θ = S/√D` converges to `(C_LL(θ) + ∫₀^θ X(s) C_LL'(θ - s) ds) / Var L₁`, where `X` is the only
continuous
solution of `X(θ) = C_vL(θ) + ∫₀^θ C_vL'(θ - s) X(s) ds`. `gauss`: the limit is `cos(√2 θ)` for `L₁ = x²/2`. `quartic_po`: the
assumptions hold for `L₁ = x²/2 + x⁴/4`.
-/

open Real MeasureTheory Measure ProbabilityTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace RTS.MeanField

open Sampler MartsLimit ProductStart MeanStart MeanResponse MeanDuhamel MeanCorrelation
open KickStep (avg)
open PairLaw (mu En)
open MeanFree (Po X phi phi_zero phi_deriv phi_en unique_sol lip_ball)

variable {L l l1 : ℝ → ℝ} {n : ℕ} {ε : ℝ} {g g₀ h : LeapMap.Z → ℝ}

theorem mean_zero (P : Po L l l1) (hg : Fam L fun _ => g) (h0 : ∀ v, ∫ x, g (x, v) ∂pr L = 0) (hn : 1 ≤ n) :
    ∫ z : Phase (Sp n), Av g z ∂rh L n = 0 := by
  obtain ⟨ε, H⟩ := exists_ex P
  obtain ⟨c, c0, hc⟩ := Fam.pow P hg 0 H.pos 1
  obtain ⟨d, d0, hd⟩ := Fam.pow P (Fam.one P) 0 H.pos 1
  have w0 : ∀ z, 0 ≤ exp (ε * En L z) := fun z => (exp_pos _).le
  have o := orth P H (n := n) (hg.c1 0) continuous_const (f := fun _ => 1) (C := c + d)
    (fun z => (hc 0 (by simp) z).trans (mul_le_mul_of_nonneg_right (by linarith) (w0 z)))
    (fun z => (hd 0 (by simp) z).trans (mul_le_mul_of_nonneg_right (by linarith) (w0 z))) h0
  have e : ∀ z : Phase (Sp n), Av (fun _ => (1 : ℝ)) z = 1 := fun z => by
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [Av_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast; exact div_self this
  simp only [e, mul_one] at o
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

theorem av_mem (P : Po L l l1) {F : ℝ → LeapMap.Z → ℝ} (hF : Fam L F) (σ : ℝ) : MemLp (fun z : Phase (Sp n) => Av (F σ) z)
    2 (rh L n) := by
  obtain ⟨ε, H⟩ := exists_ex P
  obtain ⟨C, -, hC⟩ := fam_av P H hF |σ| 1
  exact (memLp_two_iff_integrable_sq (Av_cont (hF.c1 σ)).aestronglyMeasurable).mpr (hC n σ le_rfl).1

theorem fl_mem (P : Po L l l1) (hn : 1 ≤ n) (hh : Fam L fun _ => h) (θ : ℝ) :
    MemLp (fun z : Phase (Sp n) => Av h (fl l n θ z)) 2 (rh L n) :=
  (av_mem P hh 0).comp_measurePreserving (fl_mp P hn θ)

/-- Covariances of averages in terms of centred observables. -/
theorem cov_Cv (P : Po L l l1) (hg : Fam L fun _ => g) (h0 : ∀ v, ∫ x, g (x, v) ∂pr L = 0) (hh : Fam L fun _ => h) (hn : 1 ≤ n)
    {c : ℝ}
    (e : ∀ z : Phase (Sp n), Av g₀ z = Av g z + c) (θ : ℝ) :
    ((n : ℝ) + 1) * cov[fun z : Phase (Sp n) => Av g₀ z, fun z => Av h (fl l n θ z); rh L n] = Cv L l g h n θ := by
  have pr := prob_rh P (n := n)
  have a := av_mem (n := n) P hg 0
  have b := fl_mem P hn hh θ
  simp only [e]
  rw [covariance_add_const_left (a.integrable (by norm_num)) c, covariance_eq_sub a b, mean_zero P hg h0 hn, zero_mul, sub_zero]
  rfl

theorem fr_cont (P : Po L l l1) (hg : Fam L fun _ => g) (hh : Fam L fun _ => h) : Continuous (fr L l g h) :=
  fam_cont P (hg.mul (Fam.flow P hh))

theorem fr_deriv (P : Po L l l1) (hg : Fam L fun _ => g) (O : Obs L h) (r : ℝ) : HasDerivAt (fr L l g h) (fr L l g (dot l h) r)
    r :=
  fam_deriv P (hg.mul (Fam.flow P O.g0)) (hg.mul (Fam.flow P (dot_fam P O))) (fun σ z => (flow_deriv P O z σ).const_mul _) r

/-! ### The potential as an observable -/

theorem CL1 (P : Po L l l1) : ContDiff ℝ 1 L :=
  contDiff_one_iff_deriv.mpr ⟨fun x => (P.d0 x).differentiableAt, by
  rw [show deriv L = l from funext fun x => (P.d0 x).deriv]; exact P.cl⟩

theorem pot_obs (P : Po L l l1) : Obs L fun y => L y.1 := by
  have d : ∀ z : LeapMap.Z, HasFDerivAt (fun y : LeapMap.Z => L y.1) (l z.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) z := fun z =>
    (P.d0 z.1).comp_hasFDerivAt z hasFDerivAt_fst
  refine ⟨(CL1 P).comp contDiff_fst, Fam.pot P, ?_, ?_⟩
  · have e : (fun (_ : ℝ) z => fderiv ℝ (fun y : LeapMap.Z => L y.1) z (1, 0)) = fun _ z => l z.1 := by
      funext _ z; rw [(d z).fderiv]; simp
    rw [e]; exact (Fam.force P).1
  · have e : (fun (_ : ℝ) z => fderiv ℝ (fun y : LeapMap.Z => L y.1) z (0, 1)) = fun _ _ => 0 := by
      funext _ z; rw [(d z).fderiv]; simp
    rw [e]; exact Fam.const P 0

theorem dot_pot (P : Po L l l1) : dot l (fun y => L y.1) = pw l := by
  funext z
  have d : HasFDerivAt (fun y : LeapMap.Z => L y.1) (l z.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    (P.d0 z.1).comp_hasFDerivAt z hasFDerivAt_fst
  rw [dot, d.fderiv, pw]; simp [X]; ring

/-- `Cov(L₁(x₀), L₁(x_θ))` along the free motion from `π₁ ⊗ N(0, 1)`. -/
noncomputable def CLL (L l : ℝ → ℝ) (θ : ℝ) : ℝ := cov[fun y => L y.1, fun y => L (phi l θ y).1; mu L]

/-- `Cov(v₀², L₁(x_θ))` along the free motion from `π₁ ⊗ N(0, 1)`. -/
noncomputable def CvL (L l : ℝ → ℝ) (θ : ℝ) : ℝ := cov[fun y => y.2 ^ 2, fun y => L (phi l θ y).1; mu L]

/-- The correlation of two observables. -/
noncomputable def corr {Ω : Type*} [MeasurableSpace Ω] (A B : Ω → ℝ) (ν : Measure Ω) : ℝ :=
    cov[A, B; ν] / √(Var[A; ν] * Var[B; ν])

theorem fam_mem (P : Po L l l1) {F : ℝ → LeapMap.Z → ℝ} (hF : Fam L F) (σ : ℝ) : MemLp (F σ) 2 (mu L) :=
  (memLp_two_iff_integrable_sq (hF.c1 σ).aestronglyMeasurable).mpr (fam_int P (Fam.npow P hF 2) σ)

theorem gfam (P : Po L l l1) (m : ℝ) : Fam L fun _ y => L y.1 - m := (Fam.pot P).sub (Fam.const P m)

theorem mu_x (P : Po L l l1) {f : ℝ → ℝ} (cf : Continuous f) : ∫ y, f y.1 ∂mu L = ∫ x, f x ∂pr L := by
  have := prob_pr P
  have h : MeasurePreserving Prod.fst (mu L) (pr L) := measurePreserving_fst
  rw [← h.map_eq, integral_map h.measurable.aemeasurable cf.aestronglyMeasurable]

theorem g_zero (P : Po L l l1) (v : ℝ) : ∫ x, ((fun y : LeapMap.Z => L y.1 - ∫ x, L x ∂pr L) (x, v)) ∂pr L = 0 := by
  have := prob_pr P
  have h : MeasurePreserving Prod.fst (mu L) (pr L) := measurePreserving_fst
  have I : Integrable L (pr L) := by
    have := fam_int P (Fam.pot P) 0
    rw [← h.map_eq, integrable_map_measure P.cL.aestronglyMeasurable h.measurable.aemeasurable]; exact this
  beta_reduce
  rw [integral_sub I (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]

theorem CLL_eq (P : Po L l l1) (θ : ℝ) : CLL L l θ = fr L l (fun y => L y.1 - ∫ x, L x ∂pr L) (fun y => L y.1) θ := by
  have := prob_mu P
  have a := fam_mem P (Fam.pot P) 0
  have b := fam_mem P (Fam.flow P (Fam.pot P)) θ
  rw [CLL, covariance_eq_sub a b, fr, mu_x P P.cL, ← integral_const_mul, ← integral_sub (a.integrable_mul b)
    ((b.integrable (by norm_num)).const_mul _)]
  exact integral_congr_ae (.of_forall fun y => by simp only [Pi.mul_apply]; ring)

theorem CvL_eq (P : Po L l l1) (θ : ℝ) : CvL L l θ = ∫ y, (y.2 ^ 2 - 1) * L (phi l θ y).1 ∂mu L := by
  have := prob_mu P
  have := prob_pr P
  have a := fam_mem P (Fam.npow P (Fam.vel P) 2) 0
  have b := fam_mem P (Fam.flow P (Fam.pot P)) θ
  have h : MeasurePreserving Prod.snd (mu L) (gaussianReal 0 1) := measurePreserving_snd
  have o : ∫ y : LeapMap.Z, y.2 ^ 2 ∂mu L = 1 := by
    rw [← PairMeans.gauss_two.1, ← h.map_eq, integral_map h.measurable.aemeasurable (by fun_prop)]
  rw [CvL, covariance_eq_sub a b, o, one_mul, ← integral_sub (a.integrable_mul b) (b.integrable (by norm_num))]
  exact integral_congr_ae (.of_forall fun y => by simp only [Pi.mul_apply]; ring)

/-- The potential is not constant, so its variance is positive. -/
theorem var_pos (P : Po L l l1) : 0 < Var[L; pr L] := by
  have := prob_pr P
  have h : MeasurePreserving Prod.fst (mu L) (pr L) := measurePreserving_fst
  have m : MemLp L 2 (pr L) := by
    have := fam_mem P (Fam.pot P) 0
    rw [← h.map_eq, memLp_map_measure_iff P.cL.aestronglyMeasurable h.measurable.aemeasurable]; exact this
  refine (variance_nonneg _ _).lt_of_ne' fun h0 => ?_
  have a := ae_eq_integral_of_variance_eq_zero m h0
  have ac : (volume : Measure ℝ) ≪ pr L := absolutelyContinuous_tilted (int_L P)
  have c := (P.cL.ae_eq_iff_eq volume continuous_const).mp (ac.ae_eq a)
  obtain ⟨θ, -, I⟩ := P.int
  have c' : ∀ x, L x = ∫ x, L x ∂pr L := fun x => congrFun c x
  generalize ∫ x, L x ∂pr L = q at c'
  simp only [c'] at I
  rw [integrable_const_iff] at I
  rcases I with I | I
  · exact (exp_pos _).ne' I
  · exact absurd (I.measure_univ_lt_top) (by simp)

/-- The derivative of `C_vL` and the response of the forcing. -/
theorem CvL_deriv (P : Po L l l1) {θ : ℝ} (hθ : 0 ≤ θ) : CvL L l θ = Re L l l1 (fun y => L y.1) θ ∧ deriv (CvL L l) θ =
    Re L l l1 (pw l) θ := by
  have f : Fam L fun _ y => y.2 ^ 2 - 1 := (Fam.npow P (Fam.vel P) 2).sub (Fam.one P)
  have e : CvL L l = fr L l (fun y => y.2 ^ 2 - 1) (fun y => L y.1) := by funext θ; exact CvL_eq P θ
  have d := fr_deriv P f (pot_obs P) θ
  rw [← e, dot_pot P] at d
  exact ⟨(CvL_eq P θ).trans (response P (pot_obs P) hθ).symm, d.deriv.trans (response P (pw_obs P) hθ).symm⟩

theorem CLL_deriv (P : Po L l l1) (θ : ℝ) :
    HasDerivAt (CLL L l) (fr L l (fun y => L y.1 - ∫ x, L x ∂pr L) (pw l) θ) θ := by
  have e : CLL L l = fr L l (fun y => L y.1 - ∫ x, L x ∂pr L) (fun y => L y.1) := by funext θ; exact CLL_eq P θ
  have d := fr_deriv P (gfam P (∫ x, L x ∂pr L)) (pot_obs P) θ
  rwa [← e, dot_pot P] at d

theorem CLL_zero (P : Po L l l1) : CLL L l 0 = Var[L; pr L] := by
  have := prob_pr P
  have h : MeasurePreserving Prod.fst (mu L) (pr L) := measurePreserving_fst
  have e : (fun y : LeapMap.Z => L (phi l 0 y).1) = fun y => L y.1 := by funext y; rw [phi_zero P]
  rw [CLL, e, covariance_self (X := fun y : LeapMap.Z => L y.1) (P.cL.comp continuous_fst).aemeasurable]
  exact h.variance_fun_comp P.cL.aemeasurable

/-- The correlation of the potential in terms of the covariances of averages. -/
theorem corr_eq (P : Po L l l1) (hn : 1 ≤ n) (θ : ℝ) :
    corr (fun z : Phase (Sp n) => ∑ i, L (z.1 i)) (fun z => ∑ i, L ((fl l n θ z).1 i)) (rh L n) =
      Cv L l (fun y => L y.1 - ∫ x, L x ∂pr L) (fun y => L y.1) n θ / Cv L l (fun y => L y.1 - ∫ x, L x ∂pr L) (fun y => L y.1)
      n 0 := by
  have D0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have pt : ∀ z : Phase (Sp n), ∑ i, L (z.1 i) = ((n : ℝ) + 1) * Av (fun y => L y.1) z := fun z => by
    rw [Av_eq, mul_div_cancel₀ _ D0.ne']; rfl
  have c : ∀ z : Phase (Sp n), Av (fun y => L y.1) z = Av (fun y => L y.1 - ∫ x, L x ∂pr L) z + ∫ x, L x ∂pr L := fun z => by
    rw [Av_eq, Av_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; field_simp; ring
  have k := fun θ => cov_Cv P (gfam P _) (g_zero P) (Fam.pot P) hn c θ
  have ca : Continuous fun z : Phase (Sp n) => Av (fun y : LeapMap.Z => L y.1) z := Av_cont (P.cL.comp continuous_fst)
  have v0 := k 0
  have z0 : (fun z : Phase (Sp n) => Av (fun y : LeapMap.Z => L y.1) (fl l n 0 z)) = fun z =>
    Av (fun y : LeapMap.Z => L y.1) z := by
    funext z; rw [fl_zero P]
  rw [z0, covariance_self ca.aemeasurable] at v0
  have v1 : Var[fun z : Phase (Sp n) => Av (fun y : LeapMap.Z => L y.1) (fl l n θ z); rh L n] =
      Var[fun z : Phase (Sp n) => Av (fun y : LeapMap.Z => L y.1) z; rh L n] := (fl_mp P hn θ).variance_fun_comp ca.aemeasurable
  rw [corr]
  simp only [pt]
  rw [covariance_const_mul_left, covariance_const_mul_right, variance_const_mul, variance_const_mul, v1, ← k θ, ← v0]
  generalize cov[fun z : Phase (Sp n) => Av (fun y : LeapMap.Z => L y.1) z, fun z => Av (fun y : LeapMap.Z => L y.1)
    (fl l n θ z); rh L n] = C
  have V0 := variance_nonneg (fun z : Phase (Sp n) => Av (fun y : LeapMap.Z => L y.1) z) (rh L n)
  generalize Var[fun z : Phase (Sp n) => Av (fun y : LeapMap.Z => L y.1) z; rh L n] = V at V0
  rw [show ((n : ℝ) + 1) ^ 2 * V * (((n : ℝ) + 1) ^ 2 * V) = (((n : ℝ) + 1) ^ 2 * V) ^ 2 by ring, sqrt_sq (by positivity)]
  rcases eq_or_lt_of_le V0 with h | h
  · rw [← h]; simp
  · field_simp

/-- The limit for a given solution of the Volterra equation. -/
theorem mean_field_of (P : Po L l l1) {X : ℝ → ℝ} (cX : Continuous X)
    (hX : ∀ θ, 0 ≤ θ → X θ = CvL L l θ + ∫ s in (0 : ℝ)..θ, deriv (CvL L l) (θ - s) * X s) {θ : ℝ} (hθ : 0 ≤ θ) :
    Tendsto (fun n => corr (fun z : Phase (Sp n) => ∑ i, L (z.1 i)) (fun z => ∑ i, L ((fl l n θ z).1 i)) (rh L n)) atTop
      (𝓝 ((CLL L l θ + ∫ s in (0 : ℝ)..θ, X s * deriv (CLL L l) (θ - s)) / Var[L; pr L])) := by
  have V : ∀ r, 0 ≤ r → X r = Re L l l1 (fun y => L y.1) r + ∫ s in (0 : ℝ)..r, Re L l l1 (pw l) (r - s) * X s := fun r hr => by
    rw [hX r hr, (CvL_deriv P hr).1]
    congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hr] at hs
    beta_reduce
    rw [(CvL_deriv P (by linarith [hs.2] : 0 ≤ r - s)).2]
  have a := fun T (hT : (0 : ℝ) ≤ T) => cov_limit P (pot_obs P) (gfam P _) (g_zero P) cX hT fun r hr _ => V r hr
  have a0 := a 0 le_rfl
  rw [intervalIntegral.integral_same, add_zero, ← CLL_eq P, CLL_zero P] at a0
  have a1 := a θ hθ
  have e : ∫ s in (0 : ℝ)..θ, X (θ - s) * fr L l (fun y => L y.1 - ∫ x, L x ∂pr L) (pw l) s =
    ∫ s in (0 : ℝ)..θ, X s * deriv (CLL L l) (θ - s) := by
    have := intervalIntegral.integral_comp_sub_left (a := 0) (b := θ) (fun s => X s * deriv (CLL L l) (θ - s)) θ
    rw [sub_self, sub_zero] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun s _ => ?_
    beta_reduce
    rw [sub_sub_cancel, (CLL_deriv P s).deriv]
  rw [e, ← CLL_eq P] at a1
  refine (a1.div a0 (var_pos P).ne').congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (corr_eq P hn θ).symm

/-- **The collective mode of a product target.** -/
theorem mean_field (P : Po L l l1) : ∃ X : ℝ → ℝ, Continuous X ∧
    (∀ θ, 0 ≤ θ → X θ = CvL L l θ + ∫ s in (0 : ℝ)..θ, deriv (CvL L l) (θ - s) * X s) ∧
    (∀ Y : ℝ → ℝ, Continuous Y → (∀ θ, 0 ≤ θ → Y θ = CvL L l θ + ∫ s in (0 : ℝ)..θ, deriv (CvL L l) (θ - s) * Y s) → ∀ θ, 0 ≤
    θ → Y θ = X θ) ∧
    ∀ θ, 0 ≤ θ → Tendsto (fun n => corr (fun z : Phase (Sp n) => ∑ i, L (z.1 i)) (fun z => ∑ i, L ((fl l n θ z).1 i)) (rh L n))
    atTop
      (𝓝 ((CLL L l θ + ∫ s in (0 : ℝ)..θ, X s * deriv (CLL L l) (θ - s)) / Var[L; pr L])) := by
  have f : Fam L fun _ y => y.2 ^ 2 - 1 := (Fam.npow P (Fam.vel P) 2).sub (Fam.one P)
  have e : CvL L l = fr L l (fun y => y.2 ^ 2 - 1) (fun y => L y.1) := by funext θ; exact CvL_eq P θ
  have c1 : Continuous (CvL L l) := by rw [e]; exact fr_cont P f (Fam.pot P)
  have c2 : Continuous (deriv (CvL L l)) := by
    have : deriv (CvL L l) = fr L l (fun y => y.2 ^ 2 - 1) (pw l) := by
      funext θ
      have d := fr_deriv P f (pot_obs P) θ
      rw [← e, dot_pot P] at d
      exact d.deriv
    rw [this]; exact fr_cont P f (pw_fam P)
  obtain ⟨X, cX, hX⟩ := MeanVolterra.exists_sol c2 c1
  refine ⟨X, cX, hX, fun Y cY hY θ hθ => ?_, fun θ hθ => mean_field_of P cX hX hθ⟩
  exact MeanVolterra.unique_sol (T := θ) c2 cY cX (fun r h _ => hY r h) (fun r h _ => hX r h) hθ le_rfl

end RTS.MeanField
