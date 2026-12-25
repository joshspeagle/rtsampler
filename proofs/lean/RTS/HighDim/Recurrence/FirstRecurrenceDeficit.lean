import RTS.HighDim.Recurrence.RadialOrbitalUnits

/-!
# The deficit at the first recurrence in high dimension (paper: `res:recurrence`)

`L(x) = D γ(|x|²/D) + c` on a space of dimension `D`, `γ` convex on `[0, ∞)`, `2 ρ₀ γ'(ρ₀) = 1` and `γ'` three times
differentiable at `ρ₀`. `C_R(√D θ)` is `cos(wθ) + O(D^{-1/2})` uniformly on bounded intervals, and `1 - C_R(√D 2π/w) = O(D^{-2})`
(`rates`). The maximum of `C_R` over the window `[π/w, 3π/w]` of orbital angles, which defines the first recurrence, is attained
within `O(D^{-1/4})` of `2π/w`, and its deficit is `O(D^{-2})` (`first_recurrence`).
-/

open MeasureTheory Measure Real Set Filter ProbabilityTheory
open scoped RealInnerProductSpace Topology ENNReal

namespace RTS.LargeFirst

open Sampler FlowFrequency GaussianStart LargePeriod LargeShell LargeCenter LargeReturn LargeRecurrence LargeRadialLocal

variable {γ γ' : ℝ → ℝ} {ρ₀ : ℝ}

/-- An integral of a square from a bound on the lower integral. -/
theorem int_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∫⁻ z, ENNReal.ofReal (f z ^ 2) ∂μ ≤ ENNReal.ofReal B) : ∫ z, f z ^ 2 ∂μ ≤ B := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun z => sq_nonneg _) (hf.pow 2)]
  exact ENNReal.toReal_le_of_le_ofReal hB h

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable (E) in
/-- `C_R(√D θ)`, the autocorrelation of `R = |x|²` along the flow at the orbital angle `θ`. -/
noncomputable def CR (γ γ' : ℝ → ℝ) (c θ : ℝ) : ℝ :=
  corrR E (gD γ (Module.finrank ℝ E) c) (gD' γ' (Module.finrank ℝ E)) (√(Module.finrank ℝ E) * θ)

variable (h : Shell γ γ' ρ₀) (hD : 2 ≤ Module.finrank ℝ E) {c : ℝ} [IsProbabilityMeasure (rD E γ c)]
include h hD

omit [IsProbabilityMeasure (rD E γ c)] in
theorem int_norm (k : ℕ) : Integrable (fun z : Phase E => ‖z.1‖ ^ k) (rD E γ c) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have D0 : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast (by omega : 0 < Module.finrank ℝ E)
  exact LargeTilt.integrable_norm (sqrt_pos.mpr h.pos) (continuous_iff_continuousAt.mpr fun t => (h.deriv D0 c t).continuousAt)
    (fun r hr => h.tangent D0 c hr) k

omit [IsProbabilityMeasure (rD E γ c)] in
theorem mem_rr : MemLp (rr : Phase E → ℝ) 2 (rD E γ c) := by
  have m : Measurable (rr : Phase E → ℝ) := by unfold rr; fun_prop
  refine (memLp_two_iff_integrable_sq m.aestronglyMeasurable).mpr ((int_norm h hD 4).congr (.of_forall fun z => ?_))
  simp only [rr]; ring

omit [IsProbabilityMeasure (rD E γ c)] in
theorem mem_q : MemLp (fun z : Phase E => ⟪z.1, (z.2 : E)⟫) 2 (rD E γ c) := by
  have m : Measurable fun z : Phase E => ⟪z.1, (z.2 : E)⟫ := by fun_prop
  refine (memLp_two_iff_integrable_sq m.aestronglyMeasurable).mpr ((int_norm h hD 2).mono' (m.pow_const 2).aestronglyMeasurable
    (.of_forall fun z => ?_))
  have := abs_real_inner_le_norm z.1 (z.2 : E)
  rw [norm_dir, mul_one] at this
  rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) this 2

omit [IsProbabilityMeasure (rD E γ c)] in
theorem flowD : Flow (fE E (gD' γ' (Module.finrank ℝ E))) (rD E γ c) := by
  have D0 : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast (by omega : 0 < Module.finrank ℝ E)
  exact fl_Flow (h.deriv D0 c) (h.lipD _) hD

theorem varD : 0 < Var[rr; rD E γ c] := by
  have D0 : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast (by omega : 0 < Module.finrank ℝ E)
  exact var_pos (h.deriv D0 c) (h.lipD _) hD (mem_rr h hD)

theorem defect (θ : ℝ) : 1 - CR E γ γ' c θ = (∫ z, (rr (ft E γ' θ z) - rr z) ^ 2 ∂rD E γ c) / (2 * Var[rr; rD E γ c]) := by
  have D0 : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast (by omega : 0 < Module.finrank ℝ E)
  exact one_sub_corr (h.deriv D0 c) (h.lipD _) hD (mem_rr h hD) _

/-- `0 ≤ 1 - C_R ≤ 2`. -/
theorem defect_le (θ : ℝ) : 0 ≤ 1 - CR E γ γ' c θ ∧ 1 - CR E γ γ' c θ ≤ 2 := by
  have F := flowD h hD (c := c)
  have v0 := varD h hD (c := c)
  have hf := mem_rr h hD (c := c)
  have mS := F.mp (√(Module.finrank ℝ E) * θ)
  have mr : Measurable (rr : Phase E → ℝ) := by unfold rr; fun_prop
  obtain ⟨m, hm⟩ : ∃ m, m = ∫ z, rr z ∂rD E γ c := ⟨_, rfl⟩
  have e0 : Var[rr; rD E γ c] = ∫ z, (rr z - m) ^ 2 ∂rD E γ c := by rw [hm]; exact variance_eq_integral mr.aemeasurable
  have fm : MemLp (fun z : Phase E => rr z - m) 2 (rD E γ c) := hf.sub (memLp_const m)
  have hS : MemLp (fun z : Phase E => rr (ft E γ' θ z) - m) 2 (rD E γ c) := fm.comp_measurePreserving mS
  have e1 : ∫ z, (rr (ft E γ' θ z) - m) ^ 2 ∂rD E γ c = Var[rr; rD E γ c] := by
    rw [e0]
    have := integral_map mS.measurable.aemeasurable (f := fun z => (rr z - m) ^ 2) (μ := rD E γ c)
      ((mr.sub_const m).pow_const 2).aestronglyMeasurable
    rw [mS.map_eq] at this; exact this.symm
  rw [defect h hD]
  refine ⟨div_nonneg (integral_nonneg fun z => sq_nonneg _) (by positivity), ?_⟩
  rw [div_le_iff₀ (by positivity)]
  have i1 := hS.integrable_sq
  have i2 := fm.integrable_sq
  have i3 : Integrable (fun z => (rr (ft E γ' θ z) - rr z) ^ 2) (rD E γ c) := by
    refine (hS.sub fm).integrable_sq.congr (.of_forall fun z => ?_)
    simp only [Pi.sub_apply]; ring
  calc ∫ z, (rr (ft E γ' θ z) - rr z) ^ 2 ∂rD E γ c
      ≤ ∫ z, (2 * (rr (ft E γ' θ z) - m) ^ 2 + 2 * (rr z - m) ^ 2) ∂rD E γ c :=
        integral_mono i3 ((i1.const_mul 2).add (i2.const_mul 2)) fun z => by
          simp only; nlinarith [sq_nonneg ((rr (ft E γ' θ z) - m) + (rr z - m))]
    _ = 2 * (2 * Var[rr; rD E γ c]) := by
        rw [integral_add (i1.const_mul 2) (i2.const_mul 2), integral_const_mul, integral_const_mul, e1, ← e0]; ring

/-- `C_R` is continuous. -/
theorem continuous_CR : Continuous (CR E γ γ' c) := by
  have D0 : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast (by omega : 0 < Module.finrank ℝ E)
  have F := flowD h hD (c := c)
  have hf := mem_rr h hD (c := c)
  have mr : Measurable (rr : Phase E → ℝ) := by unfold rr; fun_prop
  have st : Step (fE E (gD' γ' (Module.finrank ℝ E))) (rD E γ c) rr fun z => 2 * ⟪z.1, (z.2 : E)⟫ :=
    ⟨fun z t => (fl_deriv (h.deriv D0 c) (h.lipD _) z t).1, fun z => by
      have c1 : Continuous fun t => fE E (gD' γ' (Module.finrank ℝ E)) t z :=
        (fl_cont (h.lipD _)).comp (by fun_prop : Continuous fun t : ℝ => (t, z))
      fun_prop, hf, (mem_q h hD).const_mul 2⟩
  have k := continuous_cor F st
  have e : CR E γ γ' c = fun θ => (cor (fE E (gD' γ' (Module.finrank ℝ E))) (rD E γ c) rr rr (√(Module.finrank ℝ E) * θ) -
      (∫ z, rr z ∂rD E γ c) * ∫ z, rr z ∂rD E γ c) / Var[rr; rD E γ c] := by
    funext θ
    have mS := F.mp (√(Module.finrank ℝ E) * θ)
    have e1 : ∫ z, rr (fE E (gD' γ' (Module.finrank ℝ E)) (√(Module.finrank ℝ E) * θ) z) ∂rD E γ c = ∫ z, rr z ∂rD E γ c := by
      have := integral_map mS.measurable.aemeasurable (f := rr) (μ := rD E γ c) mr.aestronglyMeasurable
      rw [mS.map_eq] at this; exact this.symm
    have hS : MemLp (fun z => rr (fE E (gD' γ' (Module.finrank ℝ E)) (√(Module.finrank ℝ E) * θ) z)) 2 (rD E γ c) :=
      hf.comp_measurePreserving mS
    rw [CR, corrR, covariance_eq_sub hf hS, e1]; rfl
  rw [e]
  exact ((k.comp (continuous_const.mul continuous_id)).sub continuous_const).div_const _

/-- The variance of `R` from the lower bound on the second moment about any point. -/
theorem var_ge {v : ℝ} (hv : 0 < v) (l : ∀ a, ENNReal.ofReal (v / Module.finrank ℝ E) ≤
    ∫⁻ z : Phase E, ENNReal.ofReal ((‖z.1‖ ^ 2 / Module.finrank ℝ E - a) ^ 2) ∂rD E γ c) :
    v * Module.finrank ℝ E ≤ Var[rr; rD E γ c] := by
  have D0 : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast (by omega : 0 < Module.finrank ℝ E)
  have hf := mem_rr h hD (c := c)
  have mr : Measurable (rr : Phase E → ℝ) := by unfold rr; fun_prop
  obtain ⟨m, hm⟩ : ∃ m, m = ∫ z, rr z ∂rD E γ c := ⟨_, rfl⟩
  have e0 : Var[rr; rD E γ c] = ∫ z, (rr z - m) ^ 2 ∂rD E γ c := by rw [hm]; exact variance_eq_integral mr.aemeasurable
  have i : Integrable (fun z : Phase E => (rr z - m) ^ 2) (rD E γ c) := (hf.sub (memLp_const m)).integrable_sq
  have k := l (m / Module.finrank ℝ E)
  have e1 : ∀ z : Phase E, ENNReal.ofReal ((rr z - m) ^ 2) = ENNReal.ofReal ((Module.finrank ℝ E : ℝ) ^ 2) *
      ENNReal.ofReal ((‖z.1‖ ^ 2 / Module.finrank ℝ E - m / Module.finrank ℝ E) ^ 2) := fun z => by
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; rw [rr]; field_simp
  have mF : Measurable fun z : Phase E => ENNReal.ofReal ((‖z.1‖ ^ 2 / Module.finrank ℝ E - m / Module.finrank ℝ E) ^ 2) :=
      by fun_prop
  have e2 := ofReal_integral_eq_lintegral_ofReal i (.of_forall fun z => sq_nonneg _)
  rw [← e0] at e2
  simp only [e1] at e2
  rw [lintegral_const_mul _ mF] at e2
  have k2 := mul_le_mul_right k (ENNReal.ofReal ((Module.finrank ℝ E : ℝ) ^ 2))
  rw [← e2, ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (variance_nonneg _ _)] at k2
  calc _ = (Module.finrank ℝ E : ℝ) ^ 2 * (v / Module.finrank ℝ E) := by field_simp
    _ ≤ _ := k2

/-- A bound on the second moment of a quantity that is at most `K (A^i + A^{i+1})`, for `2(i+1) ≤ 8`. -/
theorem second_le {C K : ℝ} (hC : 0 < C) (hK : 0 < K) (l : ∀ p ≤ 8, ∫⁻ z : Phase E, ENNReal.ofReal (amp ρ₀ z ^ p) ∂rD E γ c ≤
    ENNReal.ofReal (C / √(Module.finrank ℝ E) ^ p)) {i : ℕ} (hi : 2 * (i + 1) ≤ 8) {f : Phase E → ℝ}
    (mf : AEStronglyMeasurable f (rD E γ c)) (hf : ∀ z, |f z| ≤ K * (amp ρ₀ z ^ i + amp ρ₀ z ^ (i + 1))) :
    ∫ z, f z ^ 2 ∂rD E γ c ≤ 4 * K ^ 2 * C / (Module.finrank ℝ E : ℝ) ^ i := by
  have hD' : (1 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast (by omega : 1 ≤ Module.finrank ℝ E)
  have D0 : (0 : ℝ) < Module.finrank ℝ E := by linarith
  have s2 : ∀ j : ℕ, √(Module.finrank ℝ E : ℝ) ^ (2 * j) = (Module.finrank ℝ E : ℝ) ^ j :=
    fun j => by rw [pow_mul, sq_sqrt D0.le]
  have C0' : 0 ≤ C := hC.le
  refine int_le mf (by positivity) ?_
  have pt : ∀ z : Phase E, ENNReal.ofReal (f z ^ 2) ≤ ENNReal.ofReal (2 * K ^ 2) *
      (ENNReal.ofReal (amp ρ₀ z ^ (2 * i)) + ENNReal.ofReal (amp ρ₀ z ^ (2 * (i + 1)))) := fun z => by
    have a0 := amp_nonneg ρ₀ z
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : f z ^ 2 ≤ (K * (amp ρ₀ z ^ i + amp ρ₀ z ^ (i + 1))) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hf z) 2
    refine h1.trans ?_
    have e : ∀ x y : ℝ, (K * (x + y)) ^ 2 ≤ 2 * K ^ 2 * (x ^ 2 + y ^ 2) := fun x y => by
      have : (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by nlinarith [sq_nonneg (x - y)]
      calc (K * (x + y)) ^ 2 = K ^ 2 * (x + y) ^ 2 := by ring
        _ ≤ K ^ 2 * (2 * (x ^ 2 + y ^ 2)) := by gcongr
        _ = _ := by ring
    refine (e _ _).trans (le_of_eq ?_)
    ring
  have m1 : ∀ p : ℕ, Measurable fun z : Phase E => ENNReal.ofReal (amp ρ₀ z ^ p) := fun p =>
      ((measurable_amp ρ₀).pow_const p).ennreal_ofReal
  refine (lintegral_mono pt).trans ?_
  have m2 : Measurable fun z : Phase E => ENNReal.ofReal (amp ρ₀ z ^ (2 * i)) + ENNReal.ofReal (amp ρ₀ z ^ (2 * (i + 1))) :=
    (m1 _).add (m1 _)
  rw [lintegral_const_mul _ m2, lintegral_add_left (m1 _)]
  have b1 := l (2 * i) (by omega)
  have b2 := l (2 * (i + 1)) hi
  rw [s2] at b1 b2
  have b3 : C / (Module.finrank ℝ E : ℝ) ^ (i + 1) ≤ C / (Module.finrank ℝ E : ℝ) ^ i :=
    div_le_div_of_nonneg_left C0' (by positivity) (pow_le_pow_right₀ hD' (Nat.le_succ i))
  refine (mul_le_mul_right (add_le_add b1 (b2.trans (ENNReal.ofReal_le_ofReal b3))) _).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

/-- The correlation against the linear motion. -/
theorem cos_near {w B : ℝ} (hw : 0 < w) (θ : ℝ)
    (hB : ∫ z, (yy ρ₀ (ft E γ' θ z) - ly w (yy ρ₀ z) (qs z) θ) ^ 2 ∂rD E γ c ≤ B / (Module.finrank ℝ E : ℝ) ^ 2)
    {v : ℝ} (hv : 0 < v)
    (hV : v * Module.finrank ℝ E ≤ Var[rr; rD E γ c]) :
    |CR E γ γ' c θ - cos (w * θ)| ≤ (1 + B / v) / √(Module.finrank ℝ E) := by
  have D0 : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast (by omega : 0 < Module.finrank ℝ E)
  obtain ⟨D, hDD⟩ : ∃ D : ℝ, D = Module.finrank ℝ E := ⟨_, rfl⟩
  have s0 : 0 < √D := by rw [hDD]; exact sqrt_pos.mpr D0
  have s2 : √D ^ 2 = D := by rw [hDD]; exact sq_sqrt D0.le
  have F := flowD h hD (c := c)
  have v0 := varD h hD (c := c)
  have hf := mem_rr h hD (c := c)
  have mS := F.mp (√(Module.finrank ℝ E) * θ)
  have mr : Measurable (rr : Phase E → ℝ) := by unfold rr; fun_prop
  obtain ⟨m, hm⟩ : ∃ m, m = ∫ z, rr z ∂rD E γ c := ⟨_, rfl⟩
  obtain ⟨m', hm'⟩ : ∃ m', m' = ∫ z, rr (ft E γ' θ z) ∂rD E γ c := ⟨_, rfl⟩
  obtain ⟨V, hVV⟩ : ∃ V, V = Var[rr; rD E γ c] := ⟨_, rfl⟩
  have e0 : V = ∫ z, (rr z - m) ^ 2 ∂rD E γ c := by rw [hVV, hm]; exact variance_eq_integral mr.aemeasurable
  have fm : MemLp (fun z : Phase E => rr z - m) 2 (rD E γ c) := hf.sub (memLp_const m)
  have hS : MemLp (fun z : Phase E => rr (ft E γ' θ z)) 2 (rD E γ c) := hf.comp_measurePreserving mS
  have hq : MemLp (fun z : Phase E => ⟪z.1, (z.2 : E)⟫) 2 (rD E γ c) := mem_q h hD
  -- the remainder
  obtain ⟨e, he⟩ : ∃ e : Phase E → ℝ, e = fun z => yy ρ₀ (ft E γ' θ z) - ly w (yy ρ₀ z) (qs z) θ := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = cos (w * θ) * m - cos (w * θ) * (D * ρ₀) + D * ρ₀ - m' := ⟨_, rfl⟩
  have split : ∀ z : Phase E, rr (ft E γ' θ z) - m' =
      cos (w * θ) * (rr z - m) + 2 / w * sin (w * θ) * √D * ⟪z.1, (z.2 : E)⟫ + D * e z + κ := fun z => by
    simp only [he, hκ, yy, ly, qs, rr, ← hDD]
    have : D * (⟪z.1, (z.2 : E)⟫ / √D) = √D * ⟪z.1, (z.2 : E)⟫ := by nth_rw 1 [← s2]; field_simp
    have hD1 : D ≠ 0 := by rw [hDD]; exact D0.ne'
    have h1 : D * (‖(ft E γ' θ z).1‖ ^ 2 / D) = ‖(ft E γ' θ z).1‖ ^ 2 := by field_simp
    have h2 : D * (‖z.1‖ ^ 2 / D) = ‖z.1‖ ^ 2 := by field_simp
    linear_combination (-1 : ℝ) * h1 + cos (w * θ) * h2 + 2 / w * sin (w * θ) * this
  have De : MemLp (fun z => D * e z) 2 (rD E γ c) := by
    have := (((hS.sub (memLp_const m')).sub (fm.const_mul (cos (w * θ)))).sub
      (hq.const_mul (2 / w * sin (w * θ) * √D))).sub (memLp_const κ)
    refine this.ae_eq (.of_forall fun z => ?_)
    simp only [Pi.sub_apply]
    linear_combination split z
  -- the odd term
  have odd : ∫ z : Phase E, (rr z - m) * ⟪z.1, (z.2 : E)⟫ ∂rD E γ c = 0 := by
    have fl := flip_rho (E := E) (L := fun x : E => gD γ (Module.finrank ℝ E) c (‖x‖ ^ 2))
    have k := integral_map fl.measurable.aemeasurable (f := fun z : Phase E => (rr z - m) * ⟪z.1, (z.2 : E)⟫) (μ := rD E γ c)
      ((mr.sub_const m).mul (by fun_prop)).aestronglyMeasurable
    rw [fl.map_eq] at k
    have k2 : ∀ z : Phase E, (rr (Sampler.flip z) - m) * ⟪(Sampler.flip z).1, ((Sampler.flip z).2 : E)⟫ =
        -((rr z - m) * ⟪z.1, (z.2 : E)⟫) := fun z => by simp [Sampler.flip, rr]
    simp only [k2] at k
    rw [integral_neg] at k
    linarith
  have zero : ∫ z, (rr z - m) ∂rD E γ c = 0 := by
    rw [integral_sub (hf.integrable one_le_two) (integrable_const m), integral_const, probReal_univ, one_smul, ← hm, sub_self]
  have i1 : Integrable (fun z => (rr z - m) * (rr z - m)) (rD E γ c) := fm.integrable_mul fm
  have i2 : Integrable (fun z : Phase E => (rr z - m) * ⟪z.1, (z.2 : E)⟫) (rD E γ c) := fm.integrable_mul hq
  have i3 : Integrable (fun z => (rr z - m) * (D * e z)) (rD E γ c) := fm.integrable_mul De
  have i4 : Integrable (fun z => (rr z - m)) (rD E γ c) := fm.integrable one_le_two
  have cv : cov[rr, fun z => rr (ft E γ' θ z); rD E γ c] = cos (w * θ) * V + ∫ z, (rr z - m) * (D * e z) ∂rD E γ c := by
    have : cov[rr, fun z => rr (ft E γ' θ z); rD E γ c] = ∫ z, (rr z - m) * (rr (ft E γ' θ z) - m') ∂rD E γ c := by
      rw [covariance, hm, hm']
    rw [this]
    have s : ∀ z : Phase E, (rr z - m) * (rr (ft E γ' θ z) - m') = (cos (w * θ) * ((rr z - m) * (rr z - m)) +
        2 / w * sin (w * θ) * √D * ((rr z - m) * ⟪z.1, (z.2 : E)⟫) + (rr z - m) * (D * e z)) + κ * (rr z - m) := fun z => by
      rw [split z]; ring
    simp only [s]
    have j1 : Integrable (fun z : Phase E => cos (w * θ) * ((rr z - m) * (rr z - m)) +
        2 / w * sin (w * θ) * √D * ((rr z - m) * ⟪z.1, (z.2 : E)⟫)) (rD E γ c) := (i1.const_mul _).add (i2.const_mul _)
    have j2 : Integrable (fun z : Phase E => cos (w * θ) * ((rr z - m) * (rr z - m)) +
        2 / w * sin (w * θ) * √D * ((rr z - m) * ⟪z.1, (z.2 : E)⟫) + (rr z - m) * (D * e z)) (rD E γ c) := j1.add i3
    rw [integral_add j2 (i4.const_mul κ), integral_add j1 i3, integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul,
      integral_const_mul, integral_const_mul, odd, zero]
    have eV : ∫ z, (rr z - m) * (rr z - m) ∂rD E γ c = V := by rw [e0]; simp only [sq]
    rw [eV, mul_zero, mul_zero, add_zero, add_zero]
  have b : |∫ z, (rr z - m) * (D * e z) ∂rD E γ c| ≤ (V / √D + √D * B) := by
    have pt : ∀ z, |(rr z - m) * (D * e z)| ≤ 1 / √D * (rr z - m) ^ 2 + √D * (D * e z) ^ 2 := fun z => by
      have hs : √D * (1 / √D) = 1 := by field_simp
      have h1 : 0 < 1 / √D := by positivity
      rw [abs_mul]
      nlinarith [sq_nonneg (|rr z - m| - √D * |D * e z|), sq_abs (rr z - m), sq_abs (D * e z), abs_nonneg (rr z - m),
        abs_nonneg (D * e z), mul_nonneg h1.le (sq_nonneg (|rr z - m| - √D * |D * e z|)),
            mul_nonneg (abs_nonneg (rr z - m)) (abs_nonneg (D * e z)),
        mul_nonneg s0.le (sq_nonneg (D * e z))]
    have j := De.integrable_sq
    have eB : ∫ z, (D * e z) ^ 2 ∂rD E γ c ≤ B := by
      have : ∀ z, (D * e z) ^ 2 = D ^ 2 * e z ^ 2 := fun z => by ring
      simp only [this]
      rw [integral_const_mul]
      rw [← hDD] at hB
      have hB' : ∫ z, e z ^ 2 ∂rD E γ c ≤ B / D ^ 2 := by rw [he]; exact hB
      calc D ^ 2 * ∫ z, e z ^ 2 ∂rD E γ c ≤ D ^ 2 * (B / D ^ 2) := by gcongr
        _ = B := by have : D ≠ 0 := by rw [hDD]; exact D0.ne'
                    field_simp
    calc |∫ z, (rr z - m) * (D * e z) ∂rD E γ c| ≤ ∫ z, |(rr z - m) * (D * e z)| ∂rD E γ c := abs_integral_le_integral_abs
      _ ≤ ∫ z, (1 / √D * (rr z - m) ^ 2 + √D * (D * e z) ^ 2) ∂rD E γ c :=
          integral_mono i3.abs ((fm.integrable_sq.const_mul _).add (j.const_mul _)) pt
      _ = 1 / √D * V + √D * ∫ z, (D * e z) ^ 2 ∂rD E γ c := by
          rw [integral_add (fm.integrable_sq.const_mul _) (j.const_mul _), integral_const_mul, integral_const_mul, ← e0]
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_left eB s0.le
          linarith [show 1 / √D * V = V / √D by ring]
  have B0 : 0 ≤ B := by
    have h1 := (integral_nonneg (μ := rD E γ c) fun z => sq_nonneg (yy ρ₀ (ft E γ' θ z) - ly w (yy ρ₀ z) (qs z) θ)).trans hB
    rw [← hDD] at h1
    by_contra hn
    exact absurd h1 (not_le.mpr (div_neg_of_neg_of_pos (not_le.mp hn) (by rw [hDD]; positivity)))
  rw [← hVV] at v0 hV
  rw [← hDD] at hV ⊢
  have eC : CR E γ γ' c θ - cos (w * θ) = (∫ z, (rr z - m) * (D * e z) ∂rD E γ c) / V := by
    have : CR E γ γ' c θ = cov[rr, fun z => rr (ft E γ' θ z); rD E γ c] / V := by rw [hVV]; rfl
    rw [this, cv, add_div, mul_div_assoc, div_self v0.ne', mul_one, add_sub_cancel_left]
  rw [eC, abs_div, abs_of_pos v0, div_le_iff₀ v0]
  refine b.trans ?_
  have : √D * B ≤ B / v / √D * V := by
    calc √D * B = B / v / √D * (v * √D ^ 2) := by field_simp
      _ = B / v / √D * (v * D) := by rw [s2]
      _ ≤ _ := by gcongr
  calc V / √D + √D * B ≤ V / √D + B / v / √D * V := by linarith
    _ = _ := by ring

end

/-- **The rates.** For `θ ∈ [0, Θ]` the autocorrelation `C_R(√D θ)` is `cos(wθ)` up to `C D^{-1/2}`, and after the period of the
linear motion the deficit is at most `C D^{-2}`, in every dimension `D ≥ 2`. -/
theorem rates (h : Shell γ γ' ρ₀) (hc : ContDiffAt ℝ 3 γ' ρ₀) {Θ : ℝ} (hΘ : 2 * π / ww γ' ρ₀ ≤ Θ) : ∃ C > 0, ∀ (E : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
      2 ≤ Module.finrank ℝ E → ∀ c, IsProbabilityMeasure (rD E γ c) →
        (∀ θ ∈ Icc 0 Θ, |CR E γ γ' c θ - cos (ww γ' ρ₀ * θ)| ≤ C / √(Module.finrank ℝ E)) ∧
        1 - CR E γ γ' c (2 * π / ww γ' ρ₀) ≤ C / (Module.finrank ℝ E : ℝ) ^ 2 := by
  obtain ⟨w0, -⟩ := ww_pos h
  obtain ⟨K, K0, pw⟩ := pointwise h hc hΘ
  obtain ⟨C, C0, v, v0, D₀, sh⟩ := shell h
  obtain ⟨B, hB⟩ : ∃ B, B = 4 * K ^ 2 * C := ⟨_, rfl⟩
  have B0 : 0 < B := by rw [hB]; positivity
  refine ⟨1 + B / v + 4 * (D₀ + 1) ^ 2, by positivity, fun E _ _ _ _ _ hD c hP => ?_⟩
  have hD' : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hD
  have D0 : (0 : ℝ) < Module.finrank ℝ E := by linarith
  have s0 : 0 < √(Module.finrank ℝ E : ℝ) := sqrt_pos.mpr D0
  have s2 : √(Module.finrank ℝ E : ℝ) ^ 2 = Module.finrank ℝ E := sq_sqrt D0.le
  have Bv : 0 < B / v := by positivity
  rcases le_or_gt D₀ (Module.finrank ℝ E) with hDD | hDD
  · obtain ⟨mo, lo⟩ := sh E hD hDD c hP
    have hV := var_ge h hD v0 lo
    have F := flowD h hD (c := c)
    have mrr : Measurable (rr : Phase E → ℝ) := by unfold rr; fun_prop
    have mft : ∀ θ, Measurable (ft E γ' θ) := fun θ => (F.mp _).measurable
    have myy : Measurable (yy ρ₀ : Phase E → ℝ) := by unfold yy; fun_prop
    have mqs : Measurable (qs : Phase E → ℝ) := by unfold qs; fun_prop
    constructor
    · intro θ hθ
      have m1 : Measurable fun z : Phase E => yy ρ₀ (ft E γ' θ z) - ly (ww γ' ρ₀) (yy ρ₀ z) (qs z) θ := by
        have := myy.comp (mft θ)
        unfold ly
        exact this.sub (by fun_prop)
      have b := second_le h hD C0 K0 mo (i := 2) (by norm_num) m1.aestronglyMeasurable fun z => (pw E hD z).1 θ hθ
      rw [← hB] at b
      refine (cos_near h hD w0 θ b v0 hV).trans ?_
      have : (0 : ℝ) ≤ 4 * (D₀ + 1) ^ 2 := by positivity
      exact div_le_div_of_nonneg_right (by linarith) s0.le
    · have m1 : Measurable fun z : Phase E => yy ρ₀ (ft E γ' (2 * π / ww γ' ρ₀) z) - yy ρ₀ z := (myy.comp (mft _)).sub myy
      have b := second_le h hD C0 K0 mo (i := 3) (by norm_num) m1.aestronglyMeasurable fun z => (pw E hD z).2
      rw [← hB] at b
      have vp := varD h hD (c := c)
      rw [defect h hD, div_le_iff₀ (by positivity)]
      have e : ∀ z : Phase E, (rr (ft E γ' (2 * π / ww γ' ρ₀) z) - rr z) ^ 2 =
          (Module.finrank ℝ E : ℝ) ^ 2 * (yy ρ₀ (ft E γ' (2 * π / ww γ' ρ₀) z) - yy ρ₀ z) ^ 2 := fun z => by
        rw [yy, yy, rr, rr]; field_simp; ring
      simp only [e]
      rw [integral_const_mul]
      calc (Module.finrank ℝ E : ℝ) ^ 2 * ∫ z, (yy ρ₀ (ft E γ' (2 * π / ww γ' ρ₀) z) - yy ρ₀ z) ^ 2 ∂rD E γ c
          ≤ (Module.finrank ℝ E : ℝ) ^ 2 * (B / (Module.finrank ℝ E : ℝ) ^ 3) := by gcongr
        _ = B / v / (Module.finrank ℝ E : ℝ) ^ 2 * (v * Module.finrank ℝ E) := by field_simp
        _ ≤ (1 + B / v + 4 * (D₀ + 1) ^ 2) / (Module.finrank ℝ E : ℝ) ^ 2 * (2 * Var[rr; rD E γ c]) := by
            have h1 : v * Module.finrank ℝ E ≤ 2 * Var[rr; rD E γ c] := by linarith
            have h2 : B / v ≤ 1 + B / v + 4 * ((D₀ : ℝ) + 1) ^ 2 := by
              have : (0 : ℝ) ≤ 4 * (D₀ + 1) ^ 2 := by positivity
              linarith
            gcongr
  · -- the finitely many small dimensions
    have hDD' : (Module.finrank ℝ E : ℝ) ≤ D₀ + 1 := by exact_mod_cast (by omega : Module.finrank ℝ E ≤ D₀ + 1)
    have sD : √(Module.finrank ℝ E : ℝ) ≤ (D₀ + 1) ^ 2 := by
      have h1 : √(Module.finrank ℝ E : ℝ) ≤ Module.finrank ℝ E := by
        rw [sqrt_le_iff]; exact ⟨D0.le, by nlinarith⟩
      nlinarith
    have d := fun θ => defect_le h hD (c := c) θ
    constructor
    · intro θ _
      rw [le_div_iff₀ s0]
      have h1 : |CR E γ γ' c θ - cos (ww γ' ρ₀ * θ)| ≤ 4 := by
        have := neg_one_le_cos (ww γ' ρ₀ * θ)
        have := cos_le_one (ww γ' ρ₀ * θ)
        rw [abs_le]; constructor <;> linarith [(d θ).1, (d θ).2]
      calc |CR E γ γ' c θ - cos (ww γ' ρ₀ * θ)| * √(Module.finrank ℝ E) ≤ 4 * (D₀ + 1) ^ 2 := by gcongr
        _ ≤ _ := by linarith
    · rw [le_div_iff₀ (by positivity)]
      have h2 : (Module.finrank ℝ E : ℝ) ^ 2 ≤ (D₀ + 1) ^ 2 := by gcongr
      calc (1 - CR E γ γ' c (2 * π / ww γ' ρ₀)) * (Module.finrank ℝ E : ℝ) ^ 2 ≤ 2 * (D₀ + 1) ^ 2 := by
            have := (d (2 * π / ww γ' ρ₀)).2
            have h3 := (d (2 * π / ww γ' ρ₀)).1
            gcongr
        _ ≤ _ := by nlinarith [sq_nonneg ((D₀ : ℝ) + 1)]

/-- **`res:recurrence`, the first recurrence in high dimension.** Let `γ` be convex on `[0, ∞)` with a locally Lipschitz
derivative, `2 ρ₀ γ'(ρ₀) = 1`, `γ'` three times continuously differentiable at `ρ₀`, and `w² = 4 (γ'(ρ₀) + ρ₀ γ''(ρ₀))`. There is
`C` such that for every `D ≥ 2` and the target `e^{-D γ(|x|²/D) - c}` on a space of dimension `D`:

* `|C_R(√D θ) - cos wθ| ≤ C D^{-1/2}` for `0 ≤ θ ≤ 3π/w`;
* the largest value of `C_R(√D θ)` over the window `[π/w, 3π/w]` is attained, and every maximiser `θ` satisfies
  `(θ - 2π/w)² ≤ C D^{-1/2}` and `0 ≤ 1 - C_R(√D θ) ≤ C D^{-2}`. -/
theorem first_recurrence (h : Shell γ γ' ρ₀) (hc : ContDiffAt ℝ 3 γ' ρ₀) : ∃ C > 0, ∀ (E : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
      2 ≤ Module.finrank ℝ E → ∀ c, IsProbabilityMeasure (rD E γ c) →
        (∀ θ ∈ Icc 0 (3 * π / ww γ' ρ₀), |CR E γ γ' c θ - cos (ww γ' ρ₀ * θ)| ≤ C / √(Module.finrank ℝ E)) ∧
        (∃ θ ∈ Icc (π / ww γ' ρ₀) (3 * π / ww γ' ρ₀), IsMaxOn (CR E γ γ' c) (Icc (π / ww γ' ρ₀) (3 * π / ww γ' ρ₀)) θ) ∧
        ∀ θ ∈ Icc (π / ww γ' ρ₀) (3 * π / ww γ' ρ₀), IsMaxOn (CR E γ γ' c) (Icc (π / ww γ' ρ₀) (3 * π / ww γ' ρ₀)) θ →
          (θ - 2 * π / ww γ' ρ₀) ^ 2 ≤ C / √(Module.finrank ℝ E) ∧ 0 ≤ 1 - CR E γ γ' c θ ∧
          1 - CR E γ γ' c θ ≤ C / (Module.finrank ℝ E : ℝ) ^ 2 := by
  obtain ⟨w0, -⟩ := ww_pos h
  obtain ⟨w, hw⟩ : ∃ w, w = ww γ' ρ₀ := ⟨_, rfl⟩
  have πp := pi_pos
  have o1 : π / ww γ' ρ₀ ≤ 2 * π / ww γ' ρ₀ := by gcongr; linarith
  have o2 : 2 * π / ww γ' ρ₀ ≤ 3 * π / ww γ' ρ₀ := by gcongr; linarith
  obtain ⟨C, C0, R⟩ := rates h hc o2
  rw [← hw] at w0 o1 o2 R ⊢
  refine ⟨C * (1 + π ^ 2 / w ^ 2), by positivity, fun E _ _ _ _ _ hD c hP => ?_⟩
  obtain ⟨r1, r2⟩ := R E hD c hP
  have hD' : (1 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast (by omega : 1 ≤ Module.finrank ℝ E)
  have D0 : (0 : ℝ) < Module.finrank ℝ E := by linarith
  have s0 : 0 < √(Module.finrank ℝ E : ℝ) := sqrt_pos.mpr D0
  have q0 : 0 ≤ π ^ 2 / w ^ 2 := by positivity
  have CC : C ≤ C * (1 + π ^ 2 / w ^ 2) := le_mul_of_one_le_right C0.le (by linarith)
  have p0 : 0 < π / w := by positivity
  refine ⟨fun θ hθ => (r1 θ hθ).trans (by gcongr), ?_, fun θ hθ hm => ?_⟩
  · exact isCompact_Icc.exists_isMaxOn ⟨_, o1, o2⟩ (continuous_CR h hD).continuousOn
  · have top : CR E γ γ' c (2 * π / w) ≤ CR E γ γ' c θ := hm ⟨o1, o2⟩
    have d := (defect_le h hD (c := c) θ).1
    have d2 : 1 - CR E γ γ' c θ ≤ C / (Module.finrank ℝ E : ℝ) ^ 2 := by linarith
    refine ⟨?_, d, d2.trans (by gcongr)⟩
    have e1 := (abs_le.mp (r1 θ ⟨p0.le.trans hθ.1, hθ.2⟩)).2
    have near : 1 - cos (w * θ) ≤ 2 * C / √(Module.finrank ℝ E) := by
      have : C / (Module.finrank ℝ E : ℝ) ^ 2 ≤ C / √(Module.finrank ℝ E) := by
        have h1 : √(Module.finrank ℝ E : ℝ) ≤ (Module.finrank ℝ E : ℝ) ^ 2 := by
          rw [sqrt_le_iff]; refine ⟨by positivity, ?_⟩
          have := pow_le_pow_right₀ hD' (show 1 ≤ 4 by norm_num)
          calc (Module.finrank ℝ E : ℝ) = (Module.finrank ℝ E : ℝ) ^ 1 := (pow_one _).symm
            _ ≤ (Module.finrank ℝ E : ℝ) ^ 4 := this
            _ = _ := by ring
        gcongr
      have e2 : 2 * C / √(Module.finrank ℝ E : ℝ) = C / √(Module.finrank ℝ E) + C / √(Module.finrank ℝ E) := by ring
      linarith
    have e3 : w * (2 * π / w) = 2 * π := by field_simp
    have hφ : |w * θ - 2 * π| ≤ π := by
      have h1 := mul_le_mul_of_nonneg_left hθ.1 w0.le
      have h2 := mul_le_mul_of_nonneg_left hθ.2 w0.le
      have h3 : w * (π / w) = π := by field_simp
      have h4 : w * (3 * π / w) = 3 * π := by field_simp
      rw [abs_le]; constructor <;> linarith
    have q := cos_le_one_sub_mul_cos_sq hφ
    rw [cos_sub_two_pi] at q
    have e4 : w * θ - 2 * π = w * (θ - 2 * π / w) := by rw [mul_sub, e3]
    rw [e4, mul_pow] at q
    have fin : w ^ 2 * (θ - 2 * π / w) ^ 2 ≤ π ^ 2 * (C / √(Module.finrank ℝ E)) := by
      have h5 : 2 / π ^ 2 * (w ^ 2 * (θ - 2 * π / w) ^ 2) ≤ 2 * C / √(Module.finrank ℝ E) := by linarith
      have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ π ^ 2 / 2)
      calc w ^ 2 * (θ - 2 * π / w) ^ 2 = π ^ 2 / 2 * (2 / π ^ 2 * (w ^ 2 * (θ - 2 * π / w) ^ 2)) := by field_simp
        _ ≤ _ := h6
        _ = _ := by ring
    calc (θ - 2 * π / w) ^ 2 = 1 / w ^ 2 * (w ^ 2 * (θ - 2 * π / w) ^ 2) := by field_simp
      _ ≤ 1 / w ^ 2 * (π ^ 2 * (C / √(Module.finrank ℝ E))) := by gcongr
      _ = C * (π ^ 2 / w ^ 2) / √(Module.finrank ℝ E) := by ring
      _ ≤ _ := by gcongr; linarith

end RTS.LargeFirst
