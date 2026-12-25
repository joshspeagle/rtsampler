import RTS.HighDim.ProductQuartic.QuarticStatements

/-!
# The best angle of the adjusted sampler for the product quartic (paper: `res:product-quartic`(iii))

`small_low`: the limiting variance is at least `c θ²` for small angles `θ`.
`best_adjusted`: with the best step at each angle the squared jump per gradient is proportional to `J(θ) / (θ G(θ)^{1/4})`,
and this
function has a maximum over every bounded interval of angles.
-/

open Real MeasureTheory Measure ProbabilityTheory Metric Set Filter Topology
open scoped ENNReal

namespace RTS.MeanTune

open Sampler MartsLimit MeanStart MeanResponse MeanDuhamel MeanCorrelation MeanField MeanShadow MeanPositive MeanAmplitude
  MeanJump
open MeanQuartic
open PairLaw (mu En)
open MeanFree (Po phi phi_zero phi_deriv)

variable {L l l1 l2 X : ℝ → ℝ} {g f : LeapMap.Z → ℝ}

/-- The limit of `Var W / (D h_⊥⁴)`. -/
noncomputable def Gv (L l l1 X : ℝ → ℝ) (θ : ℝ) : ℝ := 2 * (Gam L l l1 X 0 - Gam L l l1 X θ)

theorem Gv_cont (P : Pt L l l1 l2) (cX : Continuous X) : Continuous (Gv L l l1 X) := by
  have a := fr_cont P.po (gc_fam P.po) (p1_fam P.po)
  have b := MeanVolterra.cv_cont cX (fr_cont P.po (gc_fam P.po) (pw_fam P.po))
  have c : Continuous (Gam L l l1 X) := a.add b
  exact (continuous_const.sub c).const_mul 2

/-- Against a function that is centred at every velocity only the centred part counts. -/
theorem cross (P : Po L l l1) (hf : Fam L fun _ => f) (hg : Fam L fun _ => g) (h0 : ∀ v, ∫ x, g (x, v) ∂pr L = 0) :
    ∫ y, g y * f y ∂mu L = ∫ y, g y * ce L f y ∂mu L := by
  have := prob_pr P
  have I1 := fam_int P (hg.mul (ce_fam P hf)) 0
  have I2 := fam_int P (hg.mul (bt_fam P hf)) 0
  have z : ∫ y, g y * bt L f y.2 ∂mu L = 0 := by
    rw [mu, integral_prod_symm (f := fun y : LeapMap.Z => g y * bt L f y.2) I2]
    have : ∀ v, ∫ x, g (x, v) * bt L f v ∂pr L = 0 := fun v => by rw [integral_mul_const, h0, zero_mul]
    simp only [this, integral_zero]
  have e : ∀ y, g y * f y = g y * ce L f y + g y * bt L f y.2 := fun y => by simp only [ce]; ring
  have s := integral_add I1 I2
  simp only [e]
  rw [s, z, add_zero]

/-- The first order of the change of the modifier at small angles. -/
noncomputable def psi0 (l l1 X : ℝ → ℝ) (y : LeapMap.Z) : ℝ := dot l (p1 l l1) y + X 0 * pw l y

theorem psi0_fam (P : Pt L l l1 l2) : Fam L fun _ => psi0 l l1 X := (dot_fam P.po (p1_obs P)).add ((pw_fam P.po).const_mul _)

theorem test_small (P : Pt L l l1 l2) (cX : Continuous X) (hg : Fam L fun _ => g) :
    Tendsto (fun θ => θ⁻¹ * ∫ y, g y * Psi l l1 X θ y ∂mu L) (𝓝[>] 0) (𝓝 (∫ y, g y * psi0 l l1 X y ∂mu L)) := by
  have P0 := P.po
  have F1 := Fam.flow P0 (p1_fam P0)
  have F2 := Fam.flow P0 (pw_fam P0)
  have cF : Continuous (fr L l g (pw l)) := fr_cont P0 hg (pw_fam P0)
  have e : ∀ θ, 0 < θ → θ⁻¹ • (fr L l g (p1 l l1) (0 + θ) - fr L l g (p1 l l1) 0) +
      ∫ t in (0 : ℝ)..1, X (θ - θ * t) * fr L l g (pw l) (θ * t) = θ⁻¹ * ∫ y, g y * Psi l l1 X θ y ∂mu L := fun θ hθ => by
    have I1 := fam_int P0 (hg.mul F1) θ
    have I2 := fam_int P0 (hg.mul (p1_fam P0)) 0
    have I3 := fam_int P0 (hg.mul (conv_fam F2 cX θ)) 0
    have e : ∀ y, g y * Psi l l1 X θ y = g y * p1 l l1 (phi l θ y) - g y * p1 l l1 y + g y * ∫ s in (0 : ℝ)..θ,
      X (θ - s) * pw l (phi l s y) := fun y => by rw [Psi]; ring
    have s1 := integral_add (I1.sub I2) I3
    have s2 := integral_sub I1 I2
    simp only [Pi.sub_apply] at s1
    have z : fr L l g (p1 l l1) 0 = ∫ y, g y * p1 l l1 y ∂mu L := by
      rw [fr]; exact integral_congr_ae (.of_forall fun y => by simp only [phi_zero P0])
    have c := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1) (fun s => X (θ - s) * fr L l g (pw l) s) hθ.ne'
    rw [mul_zero, mul_one] at c
    simp only [e]
    rw [c, s1, s2, conv_swap P0 hg F2 cX hθ.le, zero_add, z]
    simp only [fr, smul_eq_mul]; ring
  have a := (fr_deriv P0 hg (p1_obs P) 0).tendsto_slope_zero_right
  have b : Tendsto (fun θ => ∫ t in (0 : ℝ)..1, X (θ - θ * t) * fr L l g (pw l) (θ * t)) (𝓝[>] 0)
      (𝓝 (X 0 * fr L l g (pw l) 0)) := by
    have c : Continuous fun θ : ℝ => ∫ t in (0 : ℝ)..1, X (θ - θ * t) * fr L l g (pw l) (θ * t) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun θ t => X (θ - θ * t) * fr L l g (pw l) (θ * t)) ((cX.comp (by fun_prop)).mul (cF.comp (by fun_prop))) 0 1
    have := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this
  have v : fr L l g (dot l (p1 l l1)) 0 + X 0 * fr L l g (pw l) 0 = ∫ y, g y * psi0 l l1 X y ∂mu L := by
    have I1 := fam_int P0 (hg.mul (dot_fam P0 (p1_obs P))) 0
    have I2 := fam_int P0 ((hg.mul (pw_fam P0)).const_mul (X 0)) 0
    have s := integral_add I1 I2
    have e : ∀ y, g y * psi0 l l1 X y = g y * dot l (p1 l l1) y + X 0 * (g y * pw l y) := fun y => by rw [psi0]; ring
    simp only [e]
    rw [s, integral_const_mul]
    simp only [fr, phi_zero P0]
  rw [← v]
  exact (a.add b).congr' (by filter_upwards [self_mem_nhdsWithin] with θ hθ using e θ hθ)

/-- **The limiting variance is at least of order `θ²` at small angles**, if the first-order change of the modifier is not a
function of
the velocity alone. -/
theorem small_low (P : Pt L l l1 l2) (V : Vol L l l1 (p1 l l1) X) {x x' v : ℝ} (h : psi0 l l1 X (x, v) ≠ psi0 l l1 X (x', v)) :
    ∃ c, 0 < c ∧ ∀ᶠ θ in 𝓝[>] (0 : ℝ), c * θ ^ 2 ≤ Gv L l l1 X θ := by
  have P0 := P.po
  have f0 := psi0_fam (X := X) P
  have hg := ce_fam P0 f0
  have h0 := ce_zero P0 f0
  have q := ce_mul P0 f0
  obtain ⟨g, eg⟩ : ∃ g, g = ce L (psi0 l l1 X) := ⟨_, rfl⟩
  rw [← eg] at hg h0 q
  obtain ⟨R, hR⟩ : ∃ R, R = ∫ y, g y ^ 2 ∂mu L := ⟨_, rfl⟩
  have Ig := fam_int P0 (Fam.npow P0 hg 2) 0
  have R0 : 0 < R := by
    rw [hR]
    refine lt_of_le_of_ne (integral_nonneg fun _ => sq_nonneg _) fun e => h ?_
    have z := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) Ig).mp e.symm
    have z2 := mu_open P0 ((hg.c1 0).pow 2) z
    have a := pow_eq_zero_iff (two_ne_zero) |>.mp (z2 (x, v))
    have b := pow_eq_zero_iff (two_ne_zero) |>.mp (z2 (x', v))
    rw [eg] at a b
    simp only [ce] at a b
    linarith
  have t := test_small P V.1 hg
  rw [q, ← hR] at t
  refine ⟨R / 16, by positivity, ?_⟩
  filter_upwards [t.eventually_const_lt (show R / 2 < R by linarith), self_mem_nhdsWithin] with θ h1 hθ
  have hθ' : 0 < θ := hθ
  have hP := Psi_fam P0 V.1 θ
  have hc := ce_fam P0 hP
  rw [cross P0 hP hg h0] at h1
  have lo : ∫ y, ce L (Psi l l1 X θ) y ^ 2 ∂mu L ≤ Gv L l l1 X θ := lower P V hθ'.le
  have cs := (wcs (hg.c1 0).aestronglyMeasurable (hc.c1 0).aestronglyMeasurable Ig (fam_int P0 (Fam.npow P0 hc 2) 0)).2 (θ / 4)
    (by positivity)
  rw [← hR] at cs
  have cs2 := (le_abs_self _).trans cs
  rw [inv_mul_eq_div, lt_div_iff₀ hθ'] at h1
  have k : (θ / 4)⁻¹ * ∫ y, ce L (Psi l l1 X θ) y ^ 2 ∂mu L ≤ (θ / 4)⁻¹ * Gv L l l1 X θ := by gcongr
  have k2 : R / 4 * θ ≤ (θ / 4)⁻¹ * Gv L l l1 X θ := by linarith
  rw [inv_mul_eq_div, le_div_iff₀ (by positivity)] at k2
  linarith

/-! ### The product quartic -/

theorem psi0_val (X : ℝ → ℝ) (x : ℝ) : psi0 l4 m4 X (x, 1) = x * (x ^ 2 + 3 / 4 * x ^ 4 + X 0 * (1 + x ^ 2)) := by
  have d := flow_deriv po4 (p1_obs quartic_pt) (x, 1) 0
  have y := (phi_deriv po4 (x, 1) 0).hasDerivWithinAt (s := univ)
  have a := MeanFree.fst_deriv y
  have b := MeanFree.snd_deriv y
  rw [hasDerivWithinAt_univ] at a b
  have u := ((((a.pow 2).const_mul 3).const_add 1).mul (b.pow 2)).neg.div_const 24 |>.add
    (((a.add (a.pow 3)).pow 2).div_const 12)
  have w := (d.congr_of_eventuallyEq (f := fun σ => p1 l4 m4 (phi l4 σ (x, 1))) .rfl).unique
    (u.congr_of_eventuallyEq (.of_forall fun σ => rfl))
  simp only [Pi.pow_apply, Pi.add_apply, phi_zero po4, MeanFree.X] at w
  rw [psi0, w]
  simp only [pw, l4]
  norm_num
  ring

theorem quartic_low {X : ℝ → ℝ} (V : Vol L4 l4 m4 (p1 l4 m4) X) :
    ∃ c, 0 < c ∧ ∀ᶠ θ in 𝓝[>] (0 : ℝ), c * θ ^ 2 ≤ Gv L4 l4 m4 X θ := by
  refine small_low quartic_pt V (x := 1 + 2 * |X 0|) (x' := 0) (v := 1) ?_
  rw [psi0_val, psi0_val, zero_mul]
  have a0 := abs_nonneg (X 0)
  obtain ⟨x, hx⟩ : ∃ x, x = 1 + 2 * |X 0| := ⟨_, rfl⟩
  rw [← hx]
  have x1 : 1 ≤ x := by linarith
  have h1 : |X 0| ≤ x ^ 2 := by nlinarith
  have h2 : 4 * |X 0| ≤ x ^ 2 - 1 := by nlinarith
  have h3 : -|X 0| * (1 + x ^ 2) ≤ X 0 * (1 + x ^ 2) := mul_le_mul_of_nonneg_right (neg_abs_le _) (by positivity)
  have h4 : |X 0| * (1 + x ^ 2) ≤ (x ^ 2 - 1) / 4 * (1 + x ^ 2) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h5 : 0 < x ^ 2 := by positivity
  have h6 : 0 ≤ x ^ 4 := by positivity
  refine (mul_pos (by linarith) ?_).ne'
  nlinarith

/-- **`res:product-quartic`(iii), the best angle of the adjusted sampler**: with the best step at each angle (`MeanJump.tune`)
the
squared jump per gradient is proportional to `J(θ) / (θ G(θ)^{1/4})`, which has a maximum over every interval `(0, Θ]`. -/
theorem best_adjusted {X : ℝ → ℝ} (V : Vol L4 l4 m4 (p1 l4 m4) X) {Θ : ℝ} (hΘ : 0 < Θ) :
    ∃ m, 0 < m ∧ m ≤ Θ ∧ 0 < Jp L4 l4 m / (m * √(√(Gv L4 l4 m4 X m))) ∧
      ∀ θ, 0 < θ → θ ≤ Θ → Jp L4 l4 θ / (θ * √(√(Gv L4 l4 m4 X θ))) ≤ Jp L4 l4 m / (m * √(√(Gv L4 l4 m4 X m))) := by
  have G0 : ∀ θ, 0 < θ → 0 < Gv L4 l4 m4 X θ := fun θ hθ => quartic_pos V hθ
  have cG := Gv_cont quartic_pt V.1
  have cJ : Continuous (Jp L4 l4) := fam_cont po4 disp_fam
  obtain ⟨C, C0, hC⟩ := jp_bound
  obtain ⟨c, c0, hc⟩ := quartic_low V
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun θ => Jp L4 l4 θ / (θ * √(√(Gv L4 l4 m4 X θ))) := ⟨_, rfl⟩
  have F0 : ∀ θ, 0 < θ → 0 < F θ := fun θ hθ => by
    have := G0 θ hθ
    have := jp_pos hθ
    rw [hF]; positivity
  have FT := F0 Θ hΘ
  -- small angles
  have sm : ∀ᶠ θ in 𝓝[>] (0 : ℝ), F θ ≤ F Θ := by
    have t : Tendsto (fun θ : ℝ => C ^ 4 * θ ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have := ((show Continuous fun θ : ℝ => C ^ 4 * θ ^ 2 by fun_prop).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this
    filter_upwards [hc, t.eventually_lt_const (show 0 < F Θ ^ 4 * c by positivity), self_mem_nhdsWithin] with θ h1 h2 hθ
    have hθ' : 0 < θ := hθ
    have g0 := G0 θ hθ'
    have k : C * θ ≤ F Θ * √(√(Gv L4 l4 m4 X θ)) := by
      have e : √(√(Gv L4 l4 m4 X θ)) ^ 4 = Gv L4 l4 m4 X θ := by
        rw [show 4 = 2 * 2 from rfl, pow_mul, sq_sqrt (sqrt_nonneg _), sq_sqrt g0.le]
      rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (show 4 ≠ 0 by norm_num), mul_pow (F Θ), e]
      calc (C * θ) ^ 4 = C ^ 4 * θ ^ 2 * θ ^ 2 := by ring
        _ ≤ F Θ ^ 4 * c * θ ^ 2 := by gcongr
        _ = F Θ ^ 4 * (c * θ ^ 2) := by ring
        _ ≤ _ := by gcongr
    rw [show F θ = Jp L4 l4 θ / (θ * √(√(Gv L4 l4 m4 X θ))) by rw [hF], div_le_iff₀ (by positivity)]
    calc Jp L4 l4 θ ≤ C * θ ^ 2 := (hC θ hθ').1
      _ = θ * (C * θ) := by ring
      _ ≤ θ * (F Θ * √(√(Gv L4 l4 m4 X θ))) := by gcongr
      _ = _ := by ring
  obtain ⟨u, u0, hu⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).mp sm
  have u0' : 0 < u := u0
  obtain ⟨a, ha⟩ : ∃ a, a = min (u / 2) Θ := ⟨_, rfl⟩
  have a0 : 0 < a := by rw [ha]; exact lt_min (by linarith) hΘ
  have aΘ : a ≤ Θ := by rw [ha]; exact min_le_right _ _
  have au : a < u := by rw [ha]; exact (min_le_left _ _).trans_lt (by linarith)
  have cF : ContinuousOn F (Icc a Θ) := by
    rw [hF]
    refine cJ.continuousOn.div (continuous_id.mul (cG.sqrt.sqrt)).continuousOn fun x hx => ?_
    have x0 := a0.trans_le hx.1
    have := G0 x x0
    have : 0 < x * √(√(Gv L4 l4 m4 X x)) := by positivity
    exact this.ne'
  obtain ⟨m, hm, M⟩ := isCompact_Icc.exists_isMaxOn (s := Icc a Θ) ⟨Θ, aΘ, le_rfl⟩ cF
  have m0 := a0.trans_le hm.1
  have MT : F Θ ≤ F m := M ⟨aΘ, le_rfl⟩
  have key : ∀ θ, 0 < θ → θ ≤ Θ → F θ ≤ F m := fun θ h0 h1 => by
    rcases lt_or_ge θ a with h | h
    · exact (hu ⟨h0, h.trans au⟩ : F θ ≤ F Θ).trans MT
    · exact M ⟨h, h1⟩
  have p := F0 m m0
  rw [hF] at key p
  exact ⟨m, m0, hm.2, p, key⟩

end RTS.MeanTune
