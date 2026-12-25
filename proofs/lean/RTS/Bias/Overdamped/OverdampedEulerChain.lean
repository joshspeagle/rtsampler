import RTS.Dynamics.PolarGaussian.ShiftedGaussianNoise

/-!
# The Euler chain of the overdamped Langevin equation and its shift formula (paper: `prop:langevin-poisson`)

One step of size `h` is `x⁺ = x + h s(x) + √(2h) ζ`. A start moved by `w` is followed with the shift `a j • w` after `j` steps, where `a 0 = 1`.
The noise absorbs the difference, at the price of the explicit density `exp (Lam …)`.
-/

open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.OverChain

open ShiftedNoise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- One step. -/
noncomputable def stp (s : E → E) (h : ℝ) (x ζ : E) : E := x + h • s x + √(2 * h) • ζ

/-- The state after `n` steps from `x`. -/
noncomputable def pth (s : E → E) (h : ℝ) (x : E) : ℕ → (ℕ → E) → E
  | 0, _ => x
  | n + 1, ω => stp s h (pth s h x n ω) (ω n)

/-- The shift of the noise in step `j` at the position `x`. -/
noncomputable def eta (s : E → E) (h : ℝ) (a : ℕ → ℝ) (j : ℕ) (x w : E) : E :=
  (√(2 * h))⁻¹ • ((a (j + 1) - a j) • w - h • (s (x + a j • w) - s x))

/-- The exponent of the density. -/
noncomputable def Lam (s : E → E) (h : ℝ) (a : ℕ → ℝ) (x w : E) (n : ℕ) (ω : ℕ → E) : ℝ :=
  ∑ j ∈ Finset.range n, (-⟪ω j, eta s h a j (pth s h x j ω) w⟫ - ‖eta s h a j (pth s h x j ω) w‖ ^ 2 / 2)

variable {s : E → E} {h : ℝ} {a : ℕ → ℝ}

theorem stp_shift (h0 : 0 < h) (j : ℕ) (x w ζ : E) :
    stp s h (x + a j • w) (ζ + eta s h a j x w) = stp s h x ζ + a (j + 1) • w := by
  have b0 : √(2 * h) ≠ 0 := (sqrt_pos.mpr (by positivity)).ne'
  simp only [stp, eta, smul_add, smul_smul, mul_inv_cancel₀ b0, one_smul]
  module

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem continuous_stp (hs : Continuous s) : Continuous fun p : E × E => stp s h p.1 p.2 := by
  unfold stp; fun_prop

theorem measurable_pth (hs : Continuous s) (x : E) (n : ℕ) : Measurable[past E n] (pth s h x n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have i1 := ih.mono (past_mono n.le_succ) le_rfl
    exact (continuous_stp hs).measurable.comp (i1.prodMk (measurable_noise n.lt_succ_self))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem continuous_eta (hs : Continuous s) (j : ℕ) (w : E) : Continuous fun x => eta s h a j x w := by
  unfold eta; fun_prop

theorem measurable_eta (hs : Continuous s) (x w : E) (j : ℕ) :
    Measurable[past E j] fun ω => eta s h a j (pth s h x j ω) w :=
  (continuous_eta hs j w).measurable.comp (measurable_pth hs x j)

theorem measurable_Lam (hs : Continuous s) (x w : E) (n : ℕ) : Measurable[past E n] (Lam s h a x w n) := by
  unfold Lam
  refine Finset.measurable_fun_sum _ fun j hj => ?_
  have hj := Finset.mem_range.mp hj
  have m := (measurable_eta (h := h) (a := a) hs x w j).mono (past_mono hj.le) le_rfl
  have mf : Measurable fun p : E × E => -⟪p.1, p.2⟫ - ‖p.2‖ ^ 2 / 2 := by fun_prop
  exact mf.comp ((measurable_noise hj).prodMk m)

/-- The law from the moved start `x + w` is the shifted law from `x` with density `exp Lam`. -/
theorem lintegral_moved (h0 : 0 < h) (hs : Continuous s) (ha : a 0 = 1) (x w : E) (n : ℕ) {f : E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f (pth s h (x + w) n ω) ∂PN E = ∫⁻ ω, ENNReal.ofReal (exp (Lam s h a x w n ω)) * f (pth s h x n ω + a n • w) ∂PN E := by
  induction n generalizing f with
  | zero => simp [Lam, pth, ha]
  | succ n ih =>
    have ms := (continuous_stp (h := h) hs).measurable
    have mg : Measurable fun z => ∫⁻ ζ, f (stp s h z ζ) ∂stdGaussian E := (hf.comp ms).lintegral_prod_right'
    have l := lintegral_next (measurable_pth (h := h) hs (x + w) n) (f := fun p => f (stp s h p.1 p.2)) (hf.comp ms)
    change ∫⁻ ω, f (stp s h (pth s h (x + w) n ω) (ω n)) ∂PN E = _
    rw [l, ih mg]
    have me : Measurable fun x => eta s h a n x w := (continuous_eta hs n w).measurable
    have r := lintegral_next ((measurable_Lam (h := h) (a := a) hs x w n).prodMk (measurable_pth (h := h) hs x n))
      (f := fun p : (ℝ × E) × E => ENNReal.ofReal (exp p.1.1) *
        (ENNReal.ofReal (dens (eta s h a n p.1.2 w) p.2) * f (stp s h p.1.2 p.2 + a (n + 1) • w))) (by
        have m1 : Measurable fun p : (ℝ × E) × E => eta s h a n p.1.2 w := me.comp (by fun_prop)
        have m2 : Measurable fun p : (ℝ × E) × E => stp s h p.1.2 p.2 :=
          ms.comp (f := fun p : (ℝ × E) × E => (p.1.2, p.2)) (by fun_prop)
        unfold dens
        exact (by fun_prop : Measurable fun p : (ℝ × E) × E => ENNReal.ofReal (exp p.1.1)).mul
          ((((measurable_snd.inner m1).neg.sub ((m1.norm.pow_const 2).div_const 2)).exp).ennreal_ofReal.mul (hf.comp (m2.add_const _))))
    simp only at r
    calc _ = ∫⁻ ω, ∫⁻ ζ, ENNReal.ofReal (exp (Lam s h a x w n ω)) *
          (ENNReal.ofReal (dens (eta s h a n (pth s h x n ω) w) ζ) * f (stp s h (pth s h x n ω) ζ + a (n + 1) • w)) ∂stdGaussian E ∂PN E := by
          refine lintegral_congr fun ω => ?_
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1
          have mk : Measurable fun ζ => f (stp s h (pth s h x n ω + a n • w) ζ) := hf.comp (ms.comp measurable_prodMk_left)
          refine (lintegral_shift (eta s h a n (pth s h x n ω) w) mk).symm.trans ?_
          refine lintegral_congr fun ζ => ?_
          rw [stp_shift h0]
      _ = _ := r.symm
      _ = _ := by
          refine lintegral_congr fun ω => ?_
          rw [← mul_assoc, ← ENNReal.ofReal_mul (exp_pos _).le, dens, ← exp_add]
          congr 3
          rw [Lam, Lam, Finset.sum_range_succ]

theorem integral_moved (h0 : 0 < h) (hs : Continuous s) (ha : a 0 = 1) (x w : E) (n : ℕ) {f : E → ℝ} (hf : Measurable f) :
    ∫ ω, f (pth s h (x + w) n ω) ∂PN E = ∫ ω, exp (Lam s h a x w n ω) * f (pth s h x n ω + a n • w) ∂PN E := by
  have m1 := (measurable_pth (h := h) hs (x + w) n).mono (past_le n) le_rfl
  have m2 := (measurable_pth (h := h) hs x n).mono (past_le n) le_rfl
  have m3 := (measurable_Lam (h := h) (a := a) hs x w n).mono (past_le n) le_rfl
  have md : Measurable fun ω => ENNReal.ofReal (exp (Lam s h a x w n ω)) := m3.exp.ennreal_ofReal
  have m4 : Measurable fun ω => pth s h x n ω + a n • w := m2.add_const _
  have e : (PN E).map (pth s h (x + w) n) = ((PN E).withDensity fun ω => ENNReal.ofReal (exp (Lam s h a x w n ω))).map
      fun ω => pth s h x n ω + a n • w := by
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    rw [lintegral_map hf m1, lintegral_map hf m4, lintegral_moved h0 hs ha x w n hf]
    exact (lintegral_withDensity_eq_lintegral_mul _ md (hf.comp m4)).symm
  rw [← integral_map (μ := PN E) m1.aemeasurable hf.aestronglyMeasurable, e,
    integral_map m4.aemeasurable hf.aestronglyMeasurable, integral_withDensity_eq_integral_toReal_smul md
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  simp only [ENNReal.toReal_ofReal (exp_pos _).le, smul_eq_mul]

end RTS.OverChain
