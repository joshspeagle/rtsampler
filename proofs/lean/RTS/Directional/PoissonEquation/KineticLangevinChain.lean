import RTS.Dynamics.PolarGaussian.ShiftedGaussianNoise

/-!
# A discrete kinetic Langevin chain and its shift formula (paper: `lem:poisson`)

One step of size `h` is `v⁺ = (1 - γh) v + h s(x) + √(2γh) ζ`, `x⁺ = x + h v⁺`. A start moved by `w` is
followed with the shift `(a j w, c j w)` after `j` steps, where `a (j+1) = a j + h c (j+1)` and `c` is free.
The noise absorbs the difference, at the price of the explicit density `exp (Lam …)`.
-/

open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.KineticChain

open ShiftedNoise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The new velocity. -/
noncomputable def vel (s : E → E) (γ h : ℝ) (z : E × E) (ζ : E) : E :=
  (1 - γ * h) • z.2 + h • s z.1 + √(2 * γ * h) • ζ

/-- One step. -/
noncomputable def stp (s : E → E) (γ h : ℝ) (z : E × E) (ζ : E) : E × E :=
  (z.1 + h • vel s γ h z ζ, vel s γ h z ζ)

/-- The state after `n` steps from `z`. -/
noncomputable def pth (s : E → E) (γ h : ℝ) (z : E × E) : ℕ → (ℕ → E) → E × E
  | 0, _ => z
  | n + 1, ω => stp s γ h (pth s γ h z n ω) (ω n)

/-- Position and velocity shifts, linear in the shift `w` of the start. -/
structure Sched (h : ℝ) (a c : ℕ → (E × E) →L[ℝ] E) : Prop where
  a0 : ∀ w, a 0 w = w.1
  c0 : ∀ w, c 0 w = w.2
  step : ∀ j w, a (j + 1) w = a j w + h • c (j + 1) w

/-- The shift of the noise in step `j` at position `x`. -/
noncomputable def eta (s : E → E) (γ h : ℝ) (a c : ℕ → (E × E) →L[ℝ] E) (j : ℕ) (x : E) (w : E × E) : E :=
  (√(2 * γ * h))⁻¹ • (c (j + 1) w - (1 - γ * h) • c j w - h • (s (x + a j w) - s x))

/-- The exponent of the density. -/
noncomputable def Lam (s : E → E) (γ h : ℝ) (a c : ℕ → (E × E) →L[ℝ] E) (z w : E × E) (n : ℕ)
    (ω : ℕ → E) : ℝ :=
  ∑ j ∈ Finset.range n, (-⟪ω j, eta s γ h a c j (pth s γ h z j ω).1 w⟫ -
    ‖eta s γ h a c j (pth s γ h z j ω).1 w‖ ^ 2 / 2)

variable {s : E → E} {γ h : ℝ} {a c : ℕ → (E × E) →L[ℝ] E}

theorem stp_shift (h0 : 0 < h) (hγ : 0 < γ) (hS : Sched h a c) (j : ℕ) (z w : E × E) (ζ : E) :
    stp s γ h (z + (a j w, c j w)) (ζ + eta s γ h a c j z.1 w) =
      stp s γ h z ζ + (a (j + 1) w, c (j + 1) w) := by
  have b0 : √(2 * γ * h) ≠ 0 := (sqrt_pos.mpr (by positivity)).ne'
  have v : vel s γ h (z + (a j w, c j w)) (ζ + eta s γ h a c j z.1 w) =
      vel s γ h z ζ + c (j + 1) w := by
    simp only [vel, eta, Prod.snd_add, Prod.fst_add, smul_add, smul_smul, mul_inv_cancel₀ b0, one_smul]
    module
  refine Prod.ext ?_ v
  change (z + (a j w, c j w)).1 + h • vel s γ h _ _ = z.1 + h • vel s γ h z ζ + a (j + 1) w
  rw [v, hS.step, Prod.fst_add]; module

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem continuous_stp (hs : Continuous s) :
    Continuous fun p : (E × E) × E => stp s γ h p.1 p.2 := by
  unfold stp vel; fun_prop

theorem measurable_pth (hs : Continuous s) (z : E × E) (n : ℕ) :
    Measurable[past E n] (pth s γ h z n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have i1 := ih.mono (past_mono n.le_succ) le_rfl
    exact (continuous_stp hs).measurable.comp (i1.prodMk (measurable_noise n.lt_succ_self))

theorem continuous_eta (hs : Continuous s) (j : ℕ) (w : E × E) :
    Continuous fun x => eta s γ h a c j x w := by unfold eta; fun_prop

theorem measurable_eta (hs : Continuous s) (z w : E × E) (j : ℕ) :
    Measurable[past E j] fun ω => eta s γ h a c j (pth s γ h z j ω).1 w :=
  ((continuous_eta hs j w).comp continuous_fst).measurable.comp (measurable_pth hs z j)

theorem measurable_Lam (hs : Continuous s) (z w : E × E) (n : ℕ) :
    Measurable[past E n] (Lam s γ h a c z w n) := by
  unfold Lam
  refine Finset.measurable_fun_sum _ fun j hj => ?_
  have hj := Finset.mem_range.mp hj
  have m := (measurable_eta (γ := γ) (h := h) (a := a) (c := c) hs z w j).mono (past_mono hj.le) le_rfl
  have mf : Measurable fun p : E × E => -⟪p.1, p.2⟫ - ‖p.2‖ ^ 2 / 2 := by fun_prop
  exact mf.comp ((measurable_noise hj).prodMk m)

/-- The law from the moved start `z + w` is the shifted law from `z` with density `exp Lam`. -/
theorem lintegral_moved (h0 : 0 < h) (hγ : 0 < γ) (hs : Continuous s) (hS : Sched h a c)
    (z w : E × E) (n : ℕ) {f : E × E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f (pth s γ h (z + w) n ω) ∂PN E =
      ∫⁻ ω, ENNReal.ofReal (exp (Lam s γ h a c z w n ω)) *
        f (pth s γ h z n ω + (a n w, c n w)) ∂PN E := by
  induction n generalizing f with
  | zero => simp [Lam, pth, hS.a0, hS.c0]
  | succ n ih =>
    have ms := (continuous_stp (γ := γ) (h := h) hs).measurable
    have mg : Measurable fun z => ∫⁻ ζ, f (stp s γ h z ζ) ∂stdGaussian E :=
      (hf.comp ms).lintegral_prod_right'
    have l := lintegral_next (measurable_pth (γ := γ) (h := h) hs (z + w) n)
      (f := fun p => f (stp s γ h p.1 p.2)) (hf.comp ms)
    change ∫⁻ ω, f (stp s γ h (pth s γ h (z + w) n ω) (ω n)) ∂PN E = _
    rw [l, ih mg]
    have me : Measurable fun x => eta s γ h a c n x w := (continuous_eta hs n w).measurable
    have r := lintegral_next ((measurable_Lam (γ := γ) (h := h) (a := a) (c := c) hs z w n).prodMk
        (measurable_pth (γ := γ) (h := h) hs z n))
      (f := fun p : (ℝ × (E × E)) × E => ENNReal.ofReal (exp p.1.1) *
        (ENNReal.ofReal (dens (eta s γ h a c n p.1.2.1 w) p.2) *
          f (stp s γ h p.1.2 p.2 + (a (n + 1) w, c (n + 1) w)))) (by
        have m1 : Measurable fun p : (ℝ × (E × E)) × E => eta s γ h a c n p.1.2.1 w :=
          me.comp (by fun_prop)
        have m2 : Measurable fun p : (ℝ × (E × E)) × E => stp s γ h p.1.2 p.2 :=
          ms.comp (f := fun p : (ℝ × (E × E)) × E => (p.1.2, p.2)) (by fun_prop)
        unfold dens
        exact (by fun_prop : Measurable fun p : (ℝ × (E × E)) × E => ENNReal.ofReal (exp p.1.1)).mul
          ((((measurable_snd.inner m1).neg.sub ((m1.norm.pow_const 2).div_const 2)).exp).ennreal_ofReal.mul
            (hf.comp (m2.add_const _))))
    simp only at r
    calc _ = ∫⁻ ω, ∫⁻ ζ, ENNReal.ofReal (exp (Lam s γ h a c z w n ω)) *
          (ENNReal.ofReal (dens (eta s γ h a c n (pth s γ h z n ω).1 w) ζ) *
            f (stp s γ h (pth s γ h z n ω) ζ + (a (n + 1) w, c (n + 1) w))) ∂stdGaussian E ∂PN E := by
          refine lintegral_congr fun ω => ?_
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1
          have mk : Measurable fun ζ => f (stp s γ h (pth s γ h z n ω + (a n w, c n w)) ζ) :=
            hf.comp (ms.comp measurable_prodMk_left)
          refine (lintegral_shift (eta s γ h a c n (pth s γ h z n ω).1 w) mk).symm.trans ?_
          refine lintegral_congr fun ζ => ?_
          rw [stp_shift h0 hγ hS]
      _ = _ := r.symm
      _ = _ := by
          refine lintegral_congr fun ω => ?_
          rw [← mul_assoc, ← ENNReal.ofReal_mul (exp_pos _).le, dens, ← exp_add]
          congr 3
          rw [Lam, Lam, Finset.sum_range_succ]

theorem integral_moved (h0 : 0 < h) (hγ : 0 < γ) (hs : Continuous s) (hS : Sched h a c)
    (z w : E × E) (n : ℕ) {f : E × E → ℝ} (hf : Measurable f) :
    ∫ ω, f (pth s γ h (z + w) n ω) ∂PN E =
      ∫ ω, exp (Lam s γ h a c z w n ω) * f (pth s γ h z n ω + (a n w, c n w)) ∂PN E := by
  have m1 := (measurable_pth (γ := γ) (h := h) hs (z + w) n).mono (past_le n) le_rfl
  have m2 := (measurable_pth (γ := γ) (h := h) hs z n).mono (past_le n) le_rfl
  have m3 := (measurable_Lam (γ := γ) (h := h) (a := a) (c := c) hs z w n).mono (past_le n) le_rfl
  have md : Measurable fun ω => ENNReal.ofReal (exp (Lam s γ h a c z w n ω)) := m3.exp.ennreal_ofReal
  have m4 : Measurable fun ω => pth s γ h z n ω + (a n w, c n w) := m2.add_const _
  have e : (PN E).map (pth s γ h (z + w) n) = ((PN E).withDensity fun ω =>
      ENNReal.ofReal (exp (Lam s γ h a c z w n ω))).map fun ω => pth s γ h z n ω + (a n w, c n w) := by
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    rw [lintegral_map hf m1, lintegral_map hf m4, lintegral_moved h0 hγ hs hS z w n hf]
    exact (lintegral_withDensity_eq_lintegral_mul _ md (hf.comp m4)).symm
  rw [← integral_map (μ := PN E) m1.aemeasurable hf.aestronglyMeasurable, e,
    integral_map m4.aemeasurable hf.aestronglyMeasurable, integral_withDensity_eq_integral_toReal_smul md
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  simp only [ENNReal.toReal_ofReal (exp_pos _).le, smul_eq_mul]

end RTS.KineticChain
