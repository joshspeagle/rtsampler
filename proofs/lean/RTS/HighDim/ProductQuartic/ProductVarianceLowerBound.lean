import RTS.HighDim.ProductQuartic.ProductEnergyVariance

/-!
# Lower bound of the limiting variance (paper: `res:product-quartic`(i))

`Psi` is the change of the one-coordinate modifier along the free motion of length `θ`, with the response to the common forcing.
`lower`: the limit `2 (Γ(0) - Γ(θ))` is at least the mean of the conditional variance of `Psi` given the velocity. `pos_of`:
it is
positive if `Psi` is not a function of the velocity alone.
-/

open Real MeasureTheory Measure ProbabilityTheory Metric Set Filter Topology
open scoped ENNReal

namespace RTS.MeanPositive

open Sampler MartsLimit MeanStart MeanResponse MeanDuhamel MeanCorrelation MeanField MeanShadow
open PairLaw (mu En)
open MeanFree (Po X phi phi_zero phi_en phi_deriv phi_cont)

variable {L l l1 l2 : ℝ → ℝ} {n : ℕ} {ε : ℝ} {f g : LeapMap.Z → ℝ} {F : ℝ → LeapMap.Z → ℝ}

/-! ### Conditional means given the velocity -/

/-- The mean over the position at a fixed velocity. -/
noncomputable def bt (L : ℝ → ℝ) (f : LeapMap.Z → ℝ) (v : ℝ) : ℝ := ∫ x, f (x, v) ∂pr L

theorem small_exp (P : Po L l l1) (H : Ex L ε) {κ : ℝ} (hκ : κ ≤ ε) : Integrable (fun x => exp (κ * L x)) (pr L) := by
  obtain ⟨b, hb⟩ := P.low
  have cL := P.cL
  refine (H.i1.const_mul (exp ((κ - ε) * b))).mono' (by fun_prop) (.of_forall fun x => ?_)
  rw [norm_eq_abs, abs_of_pos (exp_pos _), ← exp_add]
  exact exp_le_exp.mpr (by nlinarith [hb x])

theorem sec_int (P : Po L l l1) (hf : Fam L fun _ => f) (v : ℝ) : Integrable (fun x => f (x, v)) (pr L) := by
  obtain ⟨ε, H⟩ := exists_ex P
  obtain ⟨C, C0, hC⟩ := hf.g 0 ε H.pos
  refine (H.i1.const_mul (C * exp (ε * (v ^ 2 / 2)))).mono' ((hf.c1 0).comp (Continuous.prodMk_left v)).aestronglyMeasurable
    (.of_forall fun x => (hC 0 (by simp) (x, v)).trans (le_of_eq ?_))
  rw [mul_assoc, ← exp_add, En]; congr 2; ring

theorem bt_fam (P : Po L l l1) (hf : Fam L fun _ => f) : Fam L fun _ y => bt L f y.2 := by
  obtain ⟨ε₀, H⟩ := exists_ex P
  obtain ⟨b, hb⟩ := P.low
  refine ⟨?_, fun Θ ε hε => ?_⟩
  · have c : Continuous (bt L f) := by
      refine continuous_iff_continuousAt.mpr fun v₀ => ?_
      obtain ⟨C, C0, hC⟩ := hf.g 0 ε₀ H.pos
      refine tendsto_integral_filter_of_dominated_convergence (fun x => C * exp (ε₀ * ((|v₀| + 1) ^ 2 / 2)) * exp (ε₀ * L x))
        (.of_forall fun v => (sec_int P hf v).aestronglyMeasurable) ?_ (H.i1.const_mul _)
        (.of_forall fun x => ((hf.c1 0).comp (Continuous.prodMk_right x)).tendsto v₀)
      filter_upwards [(continuous_abs.tendsto v₀).eventually_lt_const (show |v₀| < |v₀| + 1 by linarith)] with v hv
      refine .of_forall fun x => (hC 0 (by simp) (x, v)).trans ?_
      rw [mul_assoc, ← exp_add, En]
      refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) C0
      have : v ^ 2 ≤ (|v₀| + 1) ^ 2 := by rw [← sq_abs v]; gcongr
      have := H.pos
      simp only; nlinarith
    exact c.comp (continuous_snd.comp continuous_snd)
  · obtain ⟨κ, hκ⟩ : ∃ κ, κ = min ε ε₀ := ⟨_, rfl⟩
    have k0 : 0 < κ := by rw [hκ]; exact lt_min hε H.pos
    have k1 : κ ≤ ε := by rw [hκ]; exact min_le_left _ _
    have k2 : κ ≤ ε₀ := by rw [hκ]; exact min_le_right _ _
    obtain ⟨C, C0, hC⟩ := hf.g 0 κ k0
    have I := small_exp P H k2
    have M0 : 0 ≤ ∫ x, exp (κ * L x) ∂pr L := integral_nonneg fun _ => (exp_pos _).le
    refine ⟨C * (∫ x, exp (κ * L x) ∂pr L) * exp (ε * |b|), by positivity, fun _ _ y => ?_⟩
    have p : ∀ x, ‖f (x, y.2)‖ ≤ C * exp (κ * (y.2 ^ 2 / 2)) * exp (κ * L x) := fun x =>
      (hC 0 (by simp) (x, y.2)).trans (le_of_eq (by rw [mul_assoc, ← exp_add, En]; congr 2; ring))
    have m := norm_integral_le_of_norm_le (I.const_mul (C * exp (κ * (y.2 ^ 2 / 2)))) (.of_forall p)
    rw [integral_const_mul, norm_eq_abs] at m
    refine m.trans ?_
    have e : exp (κ * (y.2 ^ 2 / 2)) ≤ exp (ε * |b|) * exp (ε * En L y) := by
      rw [← exp_add]
      refine exp_le_exp.mpr ?_
      have h1 : κ * (y.2 ^ 2 / 2) ≤ ε * (y.2 ^ 2 / 2) := by gcongr
      have h2 : ε * -|b| ≤ ε * L y.1 := mul_le_mul_of_nonneg_left ((neg_abs_le b).trans (hb _)) hε.le
      rw [En]; nlinarith
    calc _ = C * (∫ x, exp (κ * L x) ∂pr L) * exp (κ * (y.2 ^ 2 / 2)) := by ring
      _ ≤ C * (∫ x, exp (κ * L x) ∂pr L) * (exp (ε * |b|) * exp (ε * En L y)) := by gcongr
      _ = _ := by ring

/-- The part of `f` that is centred at every velocity. -/
noncomputable def ce (L : ℝ → ℝ) (f : LeapMap.Z → ℝ) (y : LeapMap.Z) : ℝ := f y - bt L f y.2

theorem ce_fam (P : Po L l l1) (hf : Fam L fun _ => f) : Fam L fun _ => ce L f := hf.sub (bt_fam P hf)

theorem ce_zero (P : Po L l l1) (hf : Fam L fun _ => f) (v : ℝ) : ∫ x, ce L f (x, v) ∂pr L = 0 := by
  have := prob_pr P
  simp only [ce]
  rw [integral_sub (sec_int P hf v) (integrable_const _), integral_const, probReal_univ, one_smul, bt, sub_self]

theorem ce_mul (P : Po L l l1) (hf : Fam L fun _ => f) : ∫ y, ce L f y * f y ∂mu L = ∫ y, ce L f y ^ 2 ∂mu L := by
  have := prob_pr P
  have a := ce_fam P hf
  have I1 := fam_int P (a.mul a) 0
  have I2 := fam_int P (a.mul (bt_fam P hf)) 0
  have z : ∫ y, ce L f y * bt L f y.2 ∂mu L = 0 := by
    rw [mu, integral_prod_symm (f := fun y : LeapMap.Z => ce L f y * bt L f y.2) I2]
    have : ∀ v, ∫ x, ce L f (x, v) * bt L f v ∂pr L = 0 := fun v => by rw [integral_mul_const, ce_zero P hf, zero_mul]
    simp only [this, integral_zero]
  have e : ∀ y, ce L f y * f y = ce L f y * ce L f y + ce L f y * bt L f y.2 := fun y => by simp only [ce]; ring
  have s := integral_add I1 I2
  simp only [e, sq]
  rw [s, z, add_zero]

/-! ### Convolutions in time -/

variable {X : ℝ → ℝ}

theorem conv_fam (hF : Fam L F) (cX : Continuous X) (θ : ℝ) : Fam L fun _ y => ∫ s in (0 : ℝ)..θ, X (θ - s) * F s y := by
  obtain ⟨M, hM⟩ := isCompact_uIcc.exists_bound_of_continuousOn (f := fun s => X (θ - s)) (s := uIcc 0 θ) (by fun_prop)
  refine ⟨?_, fun Θ ε hε => ?_⟩
  · have c : Continuous fun y : LeapMap.Z => ∫ s in (0 : ℝ)..θ, X (θ - s) * F s y := by
      refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun y s => X (θ - s) * F s y) ?_ 0 θ
      exact (cX.comp (by fun_prop)).mul (hF.c.comp (continuous_snd.prodMk continuous_fst))
    exact c.comp continuous_snd
  · obtain ⟨C, C0, hC⟩ := hF.g |θ| ε hε
    refine ⟨|M| * C * |θ|, by positivity, fun _ _ y => ?_⟩
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := θ) (f := fun s => X (θ - s) * F s y)
      (C := |M| * (C * exp (ε * En L y))) fun s hs => by
        have hs' := uIoc_subset_uIcc hs
        have s1 : |s| ≤ |θ| := by
          rcases le_total 0 θ with h | h
          · rw [uIcc_of_le h] at hs'; rw [abs_of_nonneg hs'.1, abs_of_nonneg h]; exact hs'.2
          · rw [uIcc_of_ge h] at hs'; rw [abs_of_nonpos hs'.2, abs_of_nonpos h]; linarith [hs'.1]
        rw [norm_mul]
        exact mul_le_mul ((hM s hs').trans (le_abs_self M)) (hC s s1 y) (abs_nonneg _) (abs_nonneg _)
    rw [sub_zero, norm_eq_abs] at this
    exact this.trans_eq (by ring)

theorem conv_swap (P : Po L l l1) (hg : Fam L fun _ => g) (hF : Fam L F) (cX : Continuous X) {θ : ℝ} (hθ : 0 ≤ θ) :
    ∫ y, g y * (∫ s in (0 : ℝ)..θ, X (θ - s) * F s y) ∂mu L = ∫ s in (0 : ℝ)..θ, X (θ - s) * ∫ y, g y * F s y ∂mu L := by
  have pr := prob_mu P
  have fin : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc 0 θ)) := ⟨by simp⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := fun s => X (θ - s)) (s := Icc 0 θ) (by fun_prop)
  obtain ⟨G, IG, hG⟩ := fam_dom P (hg.mul hF) θ
  have c : Continuous fun p : LeapMap.Z × ℝ => g p.1 * (X (θ - p.2) * F p.2 p.1) :=
    ((hg.c1 0).comp continuous_fst).mul ((cX.comp (by fun_prop)).mul (hF.c.comp (continuous_snd.prodMk continuous_fst)))
  have I : Integrable (fun p : LeapMap.Z × ℝ => g p.1 * (X (θ - p.2) * F p.2 p.1)) ((mu L).prod (volume.restrict (Ioc 0 θ))) :=
    by
    refine ((IG.const_mul |M|).mul_prod (integrable_const (1 : ℝ))).mono' c.aestronglyMeasurable ?_
    have h : ∀ᵐ p : LeapMap.Z × ℝ ∂(mu L).prod (volume.restrict (Ioc 0 θ)), p.2 ∈ Ioc 0 θ :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [h] with p hp
    have h1 := hM p.2 ⟨hp.1.le, hp.2⟩
    have h2 := hG p.2 (by rw [abs_of_pos hp.1]; exact hp.2) p.1
    rw [mul_one]
    calc ‖g p.1 * (X (θ - p.2) * F p.2 p.1)‖ = ‖X (θ - p.2)‖ * ‖g p.1 * F p.2 p.1‖ := by rw [← norm_mul]; congr 1; ring
      _ ≤ |M| * G p.1 := mul_le_mul (h1.trans (le_abs_self M)) h2 (norm_nonneg _) (abs_nonneg _)
  have s := integral_integral_swap (f := fun (y : LeapMap.Z) (s : ℝ) => g y * (X (θ - s) * F s y)) I
  rw [intervalIntegral.integral_of_le hθ]
  calc _ = ∫ y, (∫ s in Ioc 0 θ, g y * (X (θ - s) * F s y)) ∂mu L := by
        refine integral_congr_ae (.of_forall fun y => ?_)
        beta_reduce
        rw [intervalIntegral.integral_of_le hθ, integral_const_mul]
    _ = _ := s
    _ = _ := by
        refine integral_congr_ae (.of_forall fun s => ?_)
        beta_reduce
        rw [← integral_const_mul]
        exact integral_congr_ae (.of_forall fun y => by ring)

/-! ### The lower bound -/

/-- The change of the modifier along the free motion, with the response to the common forcing. -/
noncomputable def Psi (l l1 X : ℝ → ℝ) (θ : ℝ) (y : LeapMap.Z) : ℝ :=
  p1 l l1 (phi l θ y) - p1 l l1 y + ∫ s in (0 : ℝ)..θ, X (θ - s) * pw l (phi l s y)

theorem Psi_fam (P : Po L l l1) (cX : Continuous X) (θ : ℝ) : Fam L fun _ => Psi l l1 X θ :=
  (((Fam.flow P (p1_fam P)).at_time θ).sub (p1_fam P)).add (conv_fam (Fam.flow P (pw_fam P)) cX θ)

/-- The limit of the covariances of the change of the modifier with a centred average at the start. -/
theorem test_limit (P : Pt L l l1 l2) {X : ℝ → ℝ} (V : Vol L l l1 (p1 l l1) X) {θ : ℝ} (hθ : 0 ≤ θ) (hg : Fam L fun _ => g)
    (h0 : ∀ v, ∫ x, g (x, v) ∂pr L = 0) :
    Tendsto (fun n : ℕ => Cv L l g (p1 l l1) n θ - Cv L l g (p1 l l1) n 0) atTop (𝓝 (∫ y, g y * Psi l l1 X θ y ∂mu L)) := by
  have P0 := P.po
  have a := cov_limit P0 (p1_obs P) hg h0 V.1 hθ fun r hr _ => V.2 r hr
  have b := cov_limit P0 (p1_obs P) hg h0 V.1 (le_refl 0) fun r hr _ => V.2 r hr
  have c := a.sub b
  rw [intervalIntegral.integral_same, add_zero] at c
  convert c using 2
  have F1 := Fam.flow P0 (p1_fam P0)
  have F2 := Fam.flow P0 (pw_fam P0)
  have I1 := fam_int P0 (hg.mul F1) θ
  have I2 := fam_int P0 (hg.mul (p1_fam P0)) 0
  have I3 := fam_int P0 (hg.mul (conv_fam F2 V.1 θ)) 0
  have e : ∀ y, g y * Psi l l1 X θ y = g y * p1 l l1 (phi l θ y) - g y * p1 l l1 y + g y * ∫ s in (0 : ℝ)..θ,
    X (θ - s) * pw l (phi l s y) :=
    fun y => by rw [Psi]; ring
  have s1 := integral_add (I1.sub I2) I3
  have s2 := integral_sub I1 I2
  simp only [Pi.sub_apply] at s1
  simp only [e]
  rw [s1, s2, conv_swap P0 hg F2 V.1 hθ]
  have z : fr L l g (p1 l l1) 0 = ∫ y, g y * p1 l l1 y ∂mu L := by
    rw [fr]; exact integral_congr_ae (.of_forall fun y => by simp only [phi_zero P0])
  rw [z]; simp only [fr]; ring

/-- **A lower bound of the limiting variance.** -/
theorem lower (P : Pt L l l1 l2) {X : ℝ → ℝ} (V : Vol L l l1 (p1 l l1) X) {θ : ℝ} (hθ : 0 ≤ θ) :
    ∫ y, ce L (Psi l l1 X θ) y ^ 2 ∂mu L ≤ 2 * (Gam L l l1 X 0 - Gam L l l1 X θ) := by
  have P0 := P.po
  obtain ⟨ε, H⟩ := exists_ex P0
  have hf := Psi_fam P0 V.1 θ
  have hg := ce_fam P0 hf
  have h0 := ce_zero P0 hf
  obtain ⟨g, eg⟩ : ∃ g, g = ce L (Psi l l1 X θ) := ⟨_, rfl⟩
  have q := ce_mul P0 hf
  rw [← eg] at hg h0 q ⊢
  -- the three limits
  have a := shadow_limit P V hθ
  have b := test_limit P V hθ hg h0
  rw [q] at b
  have c : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * ∫ z : Phase (Sp n), Av g z * Av g z ∂rh L n) atTop (𝓝 (∫ y, g y ^ 2 ∂mu L)) :=
    by
    obtain ⟨c, c0, hc⟩ := Fam.pow P0 hg 0 H.pos 1
    have o := fun n : ℕ => orth P0 H (n := n) (hg.c1 0) (hg.c1 0) (hc 0 (by simp)) (hc 0 (by simp)) h0
    have m := fam_mean P0 H (hg.mul hg) 0
    simp only [← sq] at m o ⊢
    exact m.congr fun n => (o n).symm
  have d := (a.sub (b.const_mul 2)).add c
  have key : 0 ≤ 2 * (Gam L l l1 X 0 - Gam L l l1 X θ) - 2 * ∫ y, g y ^ 2 ∂mu L + ∫ y, g y ^ 2 ∂mu L := by
    refine ge_of_tendsto d ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have pr := prob_rh P0 (n := n)
    have mg := av_mem (n := n) P0 hg 0
    have m0 := av_mem (n := n) P0 (p1_fam P0) 0
    have m1 := fl_mem P0 hn (p1_fam P0) θ
    have D0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have e1 := cov_Cv P0 hg h0 (p1_fam P0) hn (g₀ := g) (c := 0) (fun z => by rw [add_zero]) θ
    have e0 := cov_Cv P0 hg h0 (p1_fam P0) hn (g₀ := g) (c := 0) (fun z => by rw [add_zero]) 0
    simp only [fl_zero P0] at e0
    have vg : Var[fun z : Phase (Sp n) => Av g z; rh L n] = ∫ z : Phase (Sp n), Av g z * Av g z ∂rh L n := by
      rw [← covariance_self mg.aemeasurable, covariance_eq_sub mg mg, mean_zero P0 hg h0 hn, zero_mul, sub_zero]; rfl
    have v := variance_nonneg ((fun z : Phase (Sp n) => Av (p1 l l1) (fl l n θ z) - Av (p1 l l1) z) - fun z => Av g z) (rh L n)
    have mΔ : MemLp (fun z : Phase (Sp n) => Av (p1 l l1) (fl l n θ z) - Av (p1 l l1) z) 2 (rh L n) := m1.sub m0
    rw [variance_sub mΔ mg] at v
    have cs : cov[fun z : Phase (Sp n) => Av (p1 l l1) (fl l n θ z) - Av (p1 l l1) z, fun z => Av g z; rh L n] =
        cov[fun z : Phase (Sp n) => Av g z, fun z => Av (p1 l l1) (fl l n θ z); rh L n] -
        cov[fun z : Phase (Sp n) => Av g z, fun z => Av (p1 l l1) z; rh L n] := by
      rw [covariance_comm]; exact covariance_sub_right mg m1 m0
    rw [cs, vg] at v
    rw [← e1, ← e0]
    have := mul_nonneg D0.le v
    linarith
  linarith

/-- The law of one coordinate charges every open set. -/
theorem mu_open (P : Po L l l1) {f : LeapMap.Z → ℝ} (cf : Continuous f) (h : f =ᵐ[mu L] 0) : ∀ y, f y = 0 := by
  have a : (volume : Measure ℝ) ≪ pr L := absolutelyContinuous_tilted (int_L P)
  have b : (volume : Measure ℝ) ≪ gaussianReal 0 1 := gaussianReal_absolutelyContinuous' 0 one_ne_zero
  have c : (volume : Measure (ℝ × ℝ)) ≪ mu L := by
    have := a.prod b
    rwa [← Measure.volume_eq_prod] at this
  have d := (Continuous.ae_eq_iff_eq (μ := (volume : Measure (ℝ × ℝ))) cf continuous_const).mp (c.ae_eq h)
  exact fun y => congrFun d y

/-- **Positivity** if the change of the modifier is not a function of the velocity alone. -/
theorem pos_of (P : Pt L l l1 l2) {X : ℝ → ℝ} (V : Vol L l l1 (p1 l l1) X) {θ : ℝ} (hθ : 0 ≤ θ) {x x' v : ℝ}
    (h : Psi l l1 X θ (x, v) ≠ Psi l l1 X θ (x', v)) : 0 < 2 * (Gam L l l1 X 0 - Gam L l l1 X θ) := by
  have P0 := P.po
  have hf := Psi_fam P0 V.1 θ
  have hg := ce_fam P0 hf
  refine lt_of_lt_of_le ?_ (lower P V hθ)
  refine lt_of_le_of_ne (integral_nonneg fun _ => sq_nonneg _) fun e => h ?_
  have I := fam_int P0 (Fam.npow P0 hg 2) 0
  have z := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) I).mp e.symm
  have z2 := mu_open P0 ((hg.c1 0).pow 2) z
  have a := pow_eq_zero_iff (two_ne_zero) |>.mp (z2 (x, v))
  have b := pow_eq_zero_iff (two_ne_zero) |>.mp (z2 (x', v))
  simp only [ce] at a b
  linarith

end RTS.MeanPositive
