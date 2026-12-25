import RTS.LargeData.GaussianRates.EnergyMeanStep
import RTS.LargeData.GaussianRates.NearGaussianSizes
import RTS.Directional.StepRule.ThermostatFactors

/-!
# The fourth moment of the velocity (paper: `prop:near-gauss`)

`four`: every stationary law with finite second moments has a finite fourth moment of the velocity, with an explicit bound. The mean of the cut square
`ph R` of the energy does not change under the stationary law, so its decrease (`GsrMean.work`) is at most its increase, and `R → ∞`. `en_mean` bounds the mean
energy by the second moments, and `four_mom` combines them.
-/

open Finset Real MeasureTheory Measure ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.GsrFour

open RateEnergy RateKernel RatePair ChainStep RandomStep NoiseLimit DampCov GsrForm GsrStat GsrDef GsrSize GsrPhi GsrWork GsrMean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {B : Type*} [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
variable {ν : Measure B} [IsProbabilityMeasure ν] {μ : Measure (E × E)} [IsProbabilityMeasure μ]
variable {U : E → ℝ} {s : E → E} {H : E →L[ℝ] E} {m : E} {M h c σ : ℝ} {n : B → E → E} {K : B → E → E →L[ℝ] E} {p : B → ℝ}

theorem en_cont (P : Pot U s H m M h c) (k : ℝ) : Continuous (En U k h) := by
  have := P.cU
  unfold En mid; fun_prop

omit [IsProbabilityMeasure ν] in
/-- The energy is integrable. -/
theorem en_int (P : Pot U s H m M h c) (k0 : 0 ≤ kc c) (f2 : Fin2 m μ) : Integrable (En U (kc c) h) μ ∧
    Integrable (fun z : E × E => ‖z.2‖ ^ 2) μ ∧ Integrable (fun z : E × E => ⟪H (mid h z - m), mid h z - m⟫) μ := by
  have lv : ∀ u : E, MemLp (fun w : E × E => ⟪u, w.2⟫) 2 μ := fun u => by
    have := f2.2 (0, u)
    have e : (fun w : E × E => ⟪u, w.2⟫) = lin m (0, u) := by funext w; simp [lin]
    rw [e]; exact this
  have ly : ∀ u : E, MemLp (fun w : E × E => ⟪u, mid h w - m⟫) 2 μ := fun u => by
    simp only [lin_mid]; exact f2.2 _
  have i1 := (nrm (by unfold mid; fun_prop) ly).1.integrable_sq
  have i2 := (nrm (by fun_prop) lv).1.integrable_sq
  have pos : ∀ w : E × E, 0 ≤ ⟪H (mid h w - m), mid h w - m⟫ := fun w => (P.U0 _).trans (P.U1 _)
  have i3 : Integrable (fun z : E × E => ⟪H (mid h z - m), mid h z - m⟫) μ := by
    refine (i1.const_mul ‖H‖).mono' (by unfold mid; fun_prop) (.of_forall fun w => ?_)
    rw [norm_eq_abs, abs_of_nonneg (pos w)]
    have a := (real_inner_le_norm (H (mid h w - m)) (mid h w - m)).trans (mul_le_mul_of_nonneg_right (H.le_opNorm _) (norm_nonneg _))
    nlinarith
  refine ⟨(i3.add (i2.const_mul (kc c))).mono' (en_cont P _).aestronglyMeasurable (.of_forall fun w => ?_), i2, i3⟩
  rw [norm_eq_abs, En, abs_of_nonneg (add_nonneg (P.U0 _) (by positivity))]
  simp only [Pi.add_apply]
  linarith [P.U1 (mid h w)]

/-- **The fourth moment of the velocity** of a stationary law with finite second moments. `W` bounds the mean energy. -/
theorem four (P : Pot U s H m M h c) (c2 : 1 / 2 ≤ c) (c1 : c < 1) (hσ : σ ^ 2 = 1 - c ^ 2) (cs : Continuous s) (cn : ∀ b, Continuous (n b))
    (cK : ∀ b, Continuous (K b)) (hν : ∀ b, ν.real {b} = p b) (p0 : ∀ b, 0 ≤ p b) (p1 : ∑ b, p b = 1)
    (mean : ∀ y, ∑ b, p b • n b y = 0) (firm : ∀ b y v, ‖K b y v‖ ^ 2 ≤ ⟪K b y v, v⟫) {Z n₁ a : ℝ} (hZ : ∀ y, ∑ b, p b * ‖h • n b y‖ ^ 2 ≤ Z)
    (hn : ∀ b y, ‖h • n b y‖ ≤ n₁) (ha : ∀ y v, 0.6 * a * ‖v‖ ^ 2 ≤ ∑ b, p b * ⟪v - K b y v, v⟫) (a0 : 0 ≤ a)
    (d1 : (1 : ℝ) ≤ Module.finrank ℝ E) {Υ : ℝ} (hΥ : Υ = 49 * Z + 11.4 * σ ^ 2 * Module.finrank ℝ E)
    (f2 : Fin2 m μ) (inv : rk (ν.prod (stdGaussian E)) (Fs s n K h c σ) ∘ₘ μ = μ) {W : ℝ} (hW : ∫ z, En U (kc c) h z ∂μ ≤ W) :
    ∫⁻ z, ENNReal.ofReal (‖z.2‖ ^ 4) ∂μ ≤ ENNReal.ofReal (29 / (σ ^ 2 + a) * (Υ * W + 1.5 * n₁ ^ 2 * Z + Υ ^ 2 / 45)) := by
  obtain ⟨k1, k2, k3, k4, k5⟩ := kc_num c2 c1.le hσ
  have k0 : 0 ≤ kc c := by linarith
  have s0 : 0 < σ ^ 2 + a := by rw [hσ]; nlinarith
  have Z0 : 0 ≤ Z := (sum_nonneg fun b _ => mul_nonneg (p0 b) (sq_nonneg _)).trans (hZ m)
  have Υ0 : 0 ≤ Υ := by rw [hΥ]; positivity
  obtain ⟨iE, iv, -⟩ := en_int P k0 f2
  have E0 : ∀ z, 0 ≤ En U (kc c) h z := fun z => add_nonneg (P.U0 _) (by positivity)
  have cE := en_cont P (kc c) (h := h)
  have mF : Measurable (Fs s n K h c σ) := Fs_meas cs cn cK
  have hF := mp mF inv
  have W0 : 0 ≤ W := (integral_nonneg E0).trans hW
  obtain ⟨R₀, hR₀⟩ : ∃ R₀, R₀ = 1.5 * n₁ ^ 2 * Z + Υ ^ 2 / 45 := ⟨_, rfl⟩
  have R00 : 0 ≤ R₀ := by rw [hR₀]; positivity
  -- the balance at the level `R`
  have lev : ∀ R : ℝ, 0 ≤ R → Integrable (fun z : E × E => min (En U (kc c) h z) R * ‖z.2‖ ^ 2) μ ∧
      ∫ z, min (En U (kc c) h z) R * ‖z.2‖ ^ 2 ∂μ ≤ 32 / 3 / (σ ^ 2 + a) * (Υ * W + R₀) := fun R R0 => by
    have iph : Integrable (fun z => ph R (En U (kc c) h z)) μ := by
      refine (iE.const_mul (2 * R)).mono' ((ph_cont R).comp cE).aestronglyMeasurable (.of_forall fun z => ?_)
      obtain ⟨a1, a2⟩ := ph_size R0 (E0 z)
      rw [norm_eq_abs, abs_of_nonneg a1]; exact a2
    have imv : Integrable (fun z : E × E => min (En U (kc c) h z) R * ‖z.2‖ ^ 2) μ := by
      refine (iv.const_mul R).mono' (by fun_prop) (.of_forall fun z => ?_)
      have : 0 ≤ min (En U (kc c) h z) R := le_min (E0 z) R0
      rw [norm_eq_abs, abs_of_nonneg (by positivity)]
      gcongr; exact min_le_right _ _
    have e1 : ∫ z, ph R (En U (kc c) h z) ∂μ = ∫ z, ∑ b, p b * ∫ ζ, ph R (En U (kc c) h (Fs s n K h c σ (z, (b, ζ)))) ∂stdGaussian E ∂μ := by
      rw [← ch hF (g := fun z => ph R (En U (kc c) h z)) ((ph_cont R).comp cE).measurable]
      exact fub hν (hF.integrable_comp_of_integrable iph)
    have i1 : Integrable (fun z : E × E => ph R (En U (kc c) h z) - 3 / 32 * (σ ^ 2 + a) * (min (En U (kc c) h z) R * ‖z.2‖ ^ 2)) μ :=
      iph.sub (imv.const_mul _)
    have i2 : Integrable (fun z : E × E => ph R (En U (kc c) h z) - 3 / 32 * (σ ^ 2 + a) * (min (En U (kc c) h z) R * ‖z.2‖ ^ 2) + Υ * En U (kc c) h z) μ :=
      i1.add (iE.const_mul _)
    have i3 : Integrable (fun z : E × E => ph R (En U (kc c) h z) - 3 / 32 * (σ ^ 2 + a) * (min (En U (kc c) h z) R * ‖z.2‖ ^ 2) + Υ * En U (kc c) h z + R₀) μ :=
      i2.add (integrable_const _)
    have e2 := integral_mono_of_nonneg (μ := μ) (.of_forall fun z => sum_nonneg fun b _ => mul_nonneg (p0 b)
      (integral_nonneg fun ζ => (ph_size R0 (E0 _)).1)) i3 (.of_forall fun z => by
        have := work P c2 c1.le hσ p0 p1 mean firm hZ hn ha a0 d1 hΥ R0 z
        rw [← hR₀] at this; exact this)
    rw [← e1] at e2
    rw [integral_add i2 (integrable_const _), integral_add i1 (iE.const_mul Υ), integral_sub iph (imv.const_mul _), integral_const_mul,
      integral_const_mul, integral_const, probReal_univ, one_smul] at e2
    refine ⟨imv, ?_⟩
    have e3 : Υ * ∫ z, En U (kc c) h z ∂μ ≤ Υ * W := by gcongr
    rw [div_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  -- the level goes to infinity
  have lim : ∫⁻ z, ENNReal.ofReal (En U (kc c) h z * ‖z.2‖ ^ 2) ∂μ ≤ ENNReal.ofReal (32 / 3 / (σ ^ 2 + a) * (Υ * W + R₀)) := by
    refine le_of_tendsto' (lintegral_tendsto_of_tendsto_of_monotone (f := fun (k : ℕ) (z : E × E) => ENNReal.ofReal (min (En U (kc c) h z) k * ‖z.2‖ ^ 2))
      (fun k => (by fun_prop : Measurable _).aemeasurable) (.of_forall fun z i j ij => ?_) (.of_forall fun z => ?_)) fun k => ?_
    · have : (i : ℝ) ≤ j := by exact_mod_cast ij
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_min_left _ this) (sq_nonneg _))
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ⌈En U (kc c) h z⌉₊] with k hk
      rw [min_eq_left ((Nat.le_ceil _).trans (by exact_mod_cast hk))]
    · obtain ⟨j1, j2⟩ := lev k (Nat.cast_nonneg k)
      rw [← ofReal_integral_eq_lintegral_ofReal j1 (.of_forall fun z => mul_nonneg (le_min (E0 z) (Nat.cast_nonneg k)) (sq_nonneg _))]
      exact ENNReal.ofReal_le_ofReal j2
  calc ∫⁻ z, ENNReal.ofReal (‖z.2‖ ^ 4) ∂μ ≤ ∫⁻ z, ENNReal.ofReal (8 / 3) * ENNReal.ofReal (En U (kc c) h z * ‖z.2‖ ^ 2) ∂μ := by
        refine lintegral_mono fun z => ?_
        rw [← ENNReal.ofReal_mul (by norm_num)]
        refine ENNReal.ofReal_le_ofReal ?_
        have a1 : 3 / 8 * ‖z.2‖ ^ 2 ≤ En U (kc c) h z := by
          have := P.U0 (mid h z)
          have b1 : 3 / 8 * ‖z.2‖ ^ 2 ≤ kc c * ‖z.2‖ ^ 2 := by gcongr; linarith
          unfold En; linarith
        have a2 := mul_le_mul_of_nonneg_right a1 (sq_nonneg ‖z.2‖)
        nlinarith
    _ = ENNReal.ofReal (8 / 3) * ∫⁻ z, ENNReal.ofReal (En U (kc c) h z * ‖z.2‖ ^ 2) ∂μ := lintegral_const_mul _ (by fun_prop)
    _ ≤ ENNReal.ofReal (8 / 3) * ENNReal.ofReal (32 / 3 / (σ ^ 2 + a) * (Υ * W + R₀)) := by gcongr
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (by norm_num)]
        refine ENNReal.ofReal_le_ofReal ?_
        have x0 : 0 ≤ (Υ * W + R₀) / (σ ^ 2 + a) := by positivity
        calc 8 / 3 * (32 / 3 / (σ ^ 2 + a) * (Υ * W + R₀)) = 256 / 9 * ((Υ * W + R₀) / (σ ^ 2 + a)) := by ring
          _ ≤ 29 * ((Υ * W + R₀) / (σ ^ 2 + a)) := by gcongr; norm_num
          _ = _ := by rw [hR₀]; ring

omit [IsProbabilityMeasure ν] in
/-- **The mean energy** is bounded by the second moments. -/
theorem en_mean {A J V : E →L[ℝ] E} {σ' q α l t : ℝ} (D : Dat p (fun b => K b m) A H J V h c σ' q α l) (q2 : q ≤ 2) (P : Pot U s H m M h c)
    (c2 : 1 / 2 ≤ c) (f2 : Fin2 m μ) (hk : ∀ z, ∫ w, lin m z w ^ 2 ∂μ ≤ t ^ 2 * Gs J V z) :
    ∫ z, En U (kc c) h z ∂μ ≤ 2.1 * t ^ 2 * Module.finrank ℝ E := by
  have c1 := D.c1.le
  obtain ⟨k1, k2, k3, k4, k5⟩ := kc_num (σ := √(1 - c ^ 2)) c2 c1 (Real.sq_sqrt (by nlinarith))
  have k0 : 0 ≤ kc c := by linarith
  obtain ⟨iE, iv, iH⟩ := en_int P k0 f2
  have sH := D.st.sH
  have ly : ∀ u : E, MemLp (fun w : E × E => ⟪u, mid h w - m⟫) 2 μ := fun u => by
    simp only [lin_mid]; exact f2.2 _
  have v := vel D q2 f2 hk
  have d0 : (0 : ℝ) ≤ Module.finrank ℝ E := Nat.cast_nonneg _
  rw [mul_pow, mul_pow, Real.sq_sqrt d0] at v
  -- the quadratic form in the eigenbasis
  have fm : ∀ x : E, ⟪H x, x⟫ = ∑ i, AlgoTwo.ev H i * ⟪AlgoTwo.eb H i, x⟫ ^ 2 := fun x => by
    conv_lhs => rw [← AlgoTwo.spec sH x, CutRule.diag_apply, sum_inner]
    exact sum_congr rfl fun i _ => by rw [real_inner_smul_left]; ring
  have e1 : ∫ w : E × E, ⟪H (mid h w - m), mid h w - m⟫ ∂μ ≤ 1.08 * t ^ 2 * Module.finrank ℝ E := by
    simp only [fm]
    rw [integral_finsetSum _ fun i _ => (ly _).integrable_sq.const_mul _]
    calc _ ≤ ∑ _i : Fin (Module.finrank ℝ E), 1.08 * t ^ 2 := sum_le_sum fun i _ => by
          rw [integral_const_mul]
          have pos : 0 ≤ AlgoTwo.ev H i := AlgoTwo.ev_nonneg sH (fun x => (mul_nonneg D.m0.le (sq_nonneg _)).trans (D.hm x)) i
          have b := mul_le_mul_of_nonneg_left (pos1 D q2 hk (AlgoTwo.eb H i)) pos
          have one : AlgoTwo.ev H i * ⟪AlgoTwo.eb H i, J (AlgoTwo.eb H i)⟫ = 1 := by
            rw [← real_inner_smul_left, ← AlgoTwo.eig sH, sH, D.st.HJ, real_inner_self_eq_norm_sq, (AlgoTwo.eb H).orthonormal.1 i]; ring
          calc _ ≤ _ := b
            _ = 1.08 * t ^ 2 * (AlgoTwo.ev H i * ⟪AlgoTwo.eb H i, J (AlgoTwo.eb H i)⟫) := by ring
            _ = _ := by rw [one, mul_one]
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  calc _ ≤ ∫ z : E × E, (⟪H (mid h z - m), mid h z - m⟫ + kc c * ‖z.2‖ ^ 2) ∂μ :=
        integral_mono iE (iH.add (iv.const_mul _)) fun z => by unfold En; linarith [P.U1 (mid h z)]
    _ = _ + kc c * ∫ z : E × E, ‖z.2‖ ^ 2 ∂μ := by rw [integral_add iH (iv.const_mul _), integral_const_mul]
    _ ≤ 1.08 * t ^ 2 * Module.finrank ℝ E + 1 / 2 * (1.42 ^ 2 * (t ^ 2 * Module.finrank ℝ E)) := by gcongr
    _ ≤ _ := by have : 0 ≤ t ^ 2 * (Module.finrank ℝ E : ℝ) := by positivity
                linarith

end RTS.GsrFour
