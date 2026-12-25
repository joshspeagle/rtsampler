import RTS.Bias.AveragedStep.AveragedStepAdjoint
import RTS.Bias.AveragedStep.BackwardFlowEnergy

/-!
# The noise source of one averaged DKD step (paper: `thm:averaged`(ii)(iii), `lem:g4`)

`L1s c s h F` is `L₁* F`, the adjoint of the coefficient of `σ²` (`AvgAdjoint.adjoint`), and `pf L t F` is
`e^{t(𝒜+ℬ)*} F`, the image of the density `F` under the flow (`pf_dual`).

* `averaged_ii`: `L₁* ρ₀ = -(c h³ / 12) (u·s) π + O(h⁴)`.
* `averaged_iii`: `L₁* ρ₀ = (c h² / 12) (I - e^{h(𝒜+ℬ)*}) ((L - m) ρ₀) + O(h⁴)` for every constant `m`.
* `lem_g4`: the same with the term `h⁴ g₄ π` and the error `O(h⁵)`.
-/

open Real MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace ENNReal Nat ContDiff

namespace RTS.AvgG4

open Sampler AvgKickMean AvgStep AvgWord AvgSource AvgFourth AvgFriction AvgAdjoint AvgFlow ShadowThm FlowSteps FlowMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {L : E → ℝ}

local notation "nn" => (cod E : ℝ)

/-- The initial density `ρ₀ = π`, as a function on `E × E`. -/
noncomputable def r0 (L : E → ℝ) (p : E × E) : ℝ := exp (-L p.1)

/-- The flow with the field `c s`, `c = 1/(D-1)`. -/
noncomputable def Fl (L : E → ℝ) (t : ℝ) (z : Phase E) : Phase E := flow (fun x => nn⁻¹ • scr L x) t z

/-- `e^{t(𝒜+ℬ)*} F`: the density of the image of `F` under the flow, relative to `dx ⊗ Unif(S)`. -/
noncomputable def pf (L : E → ℝ) (t : ℝ) (F : Phase E → ℝ) (z : Phase E) : ℝ :=
  F (Fl L (-t) z) * exp (L (Fl L (-t) z).1) * rho0 L z

theorem pf_dual (hL : ContDiff ℝ 2 L) (hD : 2 ≤ Module.finrank ℝ E) (t : ℝ) (F f : Phase E → ℝ) :
    ∫ z : Phase E, F z * f (Fl L t z) ∂((volume : Measure E).prod (unif E)) =
      ∫ z : Phase E, pf L t F z * f z ∂((volume : Measure E).prod (unif E)) := by
  have k := flow_push hL hD t (fun z => F z * exp (L z.1)) f
  have e : ∀ z : Phase E, F z * exp (L z.1) * rho0 L z = F z := fun z => by
    rw [rho0, mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
  simp only [e] at k
  exact k

omit [MeasurableSpace E] [BorelSpace E] in
theorem pf_mul (t : ℝ) (G : Phase E → ℝ) (z : Phase E) :
    pf L t (fun z => G z * rho0 L z) z = G (Fl L (-t) z) * rho0 L z := by
  have : rho0 L (Fl L (-t) z) * exp (L (Fl L (-t) z).1) = 1 := by rw [rho0, ← exp_add, neg_add_cancel, exp_zero]
  rw [pf, mul_assoc (G _), this, mul_one]

/-- `L₁* ρ₀` up to `O(h⁵)`, before the transport term is split off. -/
theorem second (hL : ContDiff ℝ 5 L) (hD : 2 ≤ Module.finrank ℝ E) {R : ℝ} (R0 : 0 ≤ R) :
    ∃ C, 0 ≤ C ∧ ∀ (z : Phase E) (h : ℝ), ‖z.1‖ ≤ R → 0 ≤ h → h ≤ 1 →
      |L1s nn⁻¹ (scr L) h (r0 L) z -
        nn⁻¹ * h ^ 2 / 12 * (exp (-L z.1) * (-(h * ⟪scr L z.1, (z.2 : E)⟫) + h ^ 2 * Xc L z.1 z.2))| ≤ C * h ^ 5 := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have cr : ContDiff ℝ 4 (r0 L) := ((hL.of_le (by norm_num)).comp contDiff_fst).neg.exp
  obtain ⟨C₁, C10, h1⟩ := noise_L1 (c := nn⁻¹) (by positivity) (cd_scr hL).continuous cr R 1
  obtain ⟨C₂, C20, h2⟩ := noise_second hL hD R0 zero_le_one
  refine ⟨C₁ + C₂, by positivity, fun z h hz h0 hh => ?_⟩
  rcases h0.eq_or_lt with rfl | hp
  · simp [L1s]
  have s1 : √h ≤ 1 := Real.sqrt_le_one.mpr hh
  have sq := Real.sq_sqrt h0
  have k1 := h1 z h (√h) hz h0 hh (sqrt_nonneg _) (by nlinarith [sqrt_nonneg h])
  have k2 := h2 z h (√h) hz h0 hh (sqrt_nonneg _) s1
  have e : (fun z : Phase E => r0 L (emb z)) = rho0 L := rfl
  rw [e] at k1
  have e4 : (√h * h) ^ 4 = h ^ 6 := by
    calc (√h * h) ^ 4 = (√h ^ 2) ^ 2 * h ^ 4 := by ring
      _ = _ := by rw [sq]; ring
  rw [e4, sq] at k1
  rw [sq] at k2
  set a := dens nn⁻¹ (√h) (scr L) (dkd h) (rho0 L) z
  set b := dens nn⁻¹ 0 (scr L) (dkd h) (rho0 L) z
  set M := exp (-L z.1) * (-(h * ⟪scr L z.1, (z.2 : E)⟫) + h ^ 2 * Xc L z.1 z.2)
  refine le_of_mul_le_mul_left ?_ hp
  calc h * |L1s nn⁻¹ (scr L) h (r0 L) z - nn⁻¹ * h ^ 2 / 12 * M|
      = |(a - b - nn⁻¹ * h * h ^ 2 / 12 * M) - (a - b - h * L1s nn⁻¹ (scr L) h (r0 L) z)| := by
        rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp]; congr 1; ring
    _ ≤ C₂ * h * h ^ 5 + C₁ * h ^ 6 := (abs_sub _ _).trans (add_le_add k2 k1)
    _ = _ := by ring

/-- **`thm:averaged`(ii).** The leading term of `second`. -/
theorem averaged_ii (hL : ContDiff ℝ 5 L) (hD : 2 ≤ Module.finrank ℝ E) (R : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ (z : Phase E) (h : ℝ), ‖z.1‖ ≤ R → 0 ≤ h → h ≤ 1 →
      |L1s nn⁻¹ (scr L) h (r0 L) z + nn⁻¹ * h ^ 3 / 12 * (⟪scr L z.1, (z.2 : E)⟫ * exp (-L z.1))| ≤ C * h ^ 4 := by
  obtain ⟨C, C0, hC⟩ := second hL hD (abs_nonneg R)
  have L3 : ContDiff ℝ (1 + 2 : ℕ) L := hL.of_le (by norm_num)
  have cX : Continuous fun p : E × E => Xc L p.1 p.2 * exp (-L p.1) := by
    have cs := (cd_scr hL).continuous
    have c1 := (cd_hu L3).continuous
    have c2 := (cd_th L3).continuous
    have c3 := hL.continuous
    unfold Xc
    fun_prop
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : E × E) (max R 1)).exists_bound_of_continuousOn cX.continuousOn
  have cN : (0 : ℝ) ≤ nn⁻¹ := by positivity
  have cN1 : nn⁻¹ ≤ 1 := Nat.cast_inv_le_one _
  refine ⟨C + |B|, by positivity, fun z h hz h0 hh => ?_⟩
  have k := hC z h (hz.trans (le_abs_self R)) h0 hh
  have b : |Xc L z.1 z.2 * exp (-L z.1)| ≤ |B| := by
    refine (hB (z.1, (z.2 : E)) ?_).trans (le_abs_self B)
    rw [mem_closedBall_zero_iff, Prod.norm_def, norm_dir]
    exact max_le_max hz le_rfl
  have e : L1s nn⁻¹ (scr L) h (r0 L) z + nn⁻¹ * h ^ 3 / 12 * (⟪scr L z.1, (z.2 : E)⟫ * exp (-L z.1)) =
      (L1s nn⁻¹ (scr L) h (r0 L) z -
        nn⁻¹ * h ^ 2 / 12 * (exp (-L z.1) * (-(h * ⟪scr L z.1, (z.2 : E)⟫) + h ^ 2 * Xc L z.1 z.2))) +
      nn⁻¹ * h ^ 4 / 12 * (Xc L z.1 z.2 * exp (-L z.1)) := by ring
  rw [e]
  have k2 : |nn⁻¹ * h ^ 4 / 12 * (Xc L z.1 z.2 * exp (-L z.1))| ≤ h ^ 4 * |B| := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ nn⁻¹ * h ^ 4 / 12)]
    gcongr
    calc nn⁻¹ * h ^ 4 / 12 ≤ 1 * h ^ 4 / 1 := by gcongr; norm_num
      _ = h ^ 4 := by ring
  calc _ ≤ C * h ^ 5 + h ^ 4 * |B| := (abs_add_le _ _).trans (add_le_add k k2)
    _ ≤ C * h ^ 4 + h ^ 4 * |B| := by
        gcongr C * ?_ + _
        exact pow_le_pow_of_le_one h0 hh (by norm_num)
    _ = _ := by ring

/-- `g₄ = c³/12 (D (u·s)² - |s|²) + c²/8 (D uᵀHu - tr H)`. -/
noncomputable def g4 (L : E → ℝ) (x u : E) : ℝ :=
  nn⁻¹ ^ 3 / 12 * ((Module.finrank ℝ E : ℝ) * ⟪scr L x, u⟫ ^ 2 - ‖scr L x‖ ^ 2) +
    nn⁻¹ ^ 2 / 8 * ((Module.finrank ℝ E : ℝ) * hu L x u - th L x)

theorem g4_alg {n : ℝ} (hn : n ≠ 0) (β S H T : ℝ) :
    n⁻¹ / 12 * ((n⁻¹ * β ^ 2 + (n - 2) / (2 * n ^ 2) * (S - β ^ 2) + (2 * n + 3) / (2 * n) * H - 3 / (2 * n) * T) +
      1 / 2 * (H - n⁻¹ * (S - β ^ 2))) = n⁻¹ ^ 3 / 12 * ((n + 1) * β ^ 2 - S) + n⁻¹ ^ 2 / 8 * ((n + 1) * H - T) := by
  field_simp
  ring

/-- **`lem:g4`.** For `L ∈ C⁵`, `D ≥ 2` and every constant `m`, uniformly on compact sets,
`L₁* ρ₀ = (c h²/12) (I - e^{h(𝒜+ℬ)*}) ((L - m) ρ₀) + h⁴ g₄ π + O(h⁵)`. -/
theorem lem_g4 (hL : ContDiff ℝ 5 L) (hD : 2 ≤ Module.finrank ℝ E) (m R : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ (z : Phase E) (h : ℝ), ‖z.1‖ ≤ R → 0 ≤ h → h ≤ 1 →
      |L1s nn⁻¹ (scr L) h (r0 L) z - nn⁻¹ * h ^ 2 / 12 *
        ((L z.1 - m) * rho0 L z - pf L h (fun z => (L z.1 - m) * rho0 L z) z) - h ^ 4 * g4 L z.1 z.2 * exp (-L z.1)| ≤
          C * h ^ 5 := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨C₁, C10, h1⟩ := second hL hD (abs_nonneg R)
  obtain ⟨C₂, C20, h2⟩ := energy_flow (hL.of_le (by norm_num)) nn⁻¹ R
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn (f := fun x => exp (-L x))
    (by have := hL.continuous; fun_prop)
  have cN : (0 : ℝ) ≤ nn⁻¹ := by positivity
  have cN1 : nn⁻¹ ≤ 1 := Nat.cast_inv_le_one _
  refine ⟨C₁ + |B| * C₂, by positivity, fun z h hz h0 hh => ?_⟩
  have k1 := h1 z h (hz.trans (le_abs_self R)) h0 hh
  have k2 := h2 z h hz h0 hh
  have pb : |exp (-L z.1)| ≤ |B| := (hB z.1 (by simpa using hz)).trans (le_abs_self B)
  have fl : pf L h (fun z => (L z.1 - m) * rho0 L z) z = (L (Fl L (-h) z).1 - m) * rho0 L z :=
    pf_mul h (fun z => L z.1 - m) z
  rw [fl]
  change |L (Fl L (-h) z).1 - _ - _ - _| ≤ _ at k2
  set β := ⟪scr L z.1, (z.2 : E)⟫ with hβ
  set r := L (Fl L (-h) z).1 - L z.1 - h * β - h ^ 2 / 2 * (hu L z.1 z.2 - nn⁻¹ * (‖scr L z.1‖ ^ 2 - β ^ 2)) with hr
  have alg : g4 L z.1 z.2 = nn⁻¹ / 12 * (Xc L z.1 z.2 + 1 / 2 * (hu L z.1 z.2 - nn⁻¹ * (‖scr L z.1‖ ^ 2 - β ^ 2))) := by
    rw [g4, Xc, dim_eq, ← hβ]
    exact (g4_alg (cod_ne hD) β _ _ _).symm
  have e : L1s nn⁻¹ (scr L) h (r0 L) z - nn⁻¹ * h ^ 2 / 12 * ((L z.1 - m) * rho0 L z - (L (Fl L (-h) z).1 - m) * rho0 L z) -
      h ^ 4 * g4 L z.1 z.2 * exp (-L z.1) =
      (L1s nn⁻¹ (scr L) h (r0 L) z - nn⁻¹ * h ^ 2 / 12 * (exp (-L z.1) * (-(h * β) + h ^ 2 * Xc L z.1 z.2))) +
        nn⁻¹ * h ^ 2 / 12 * exp (-L z.1) * r := by
    rw [alg, hr, rho0]; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have k3 : |nn⁻¹ * h ^ 2 / 12 * exp (-L z.1) * r| ≤ |B| * C₂ * h ^ 5 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ nn⁻¹ * h ^ 2 / 12)]
    calc _ ≤ h ^ 2 * |B| * (C₂ * h ^ 3) := by
          gcongr
          calc nn⁻¹ * h ^ 2 / 12 ≤ 1 * h ^ 2 / 1 := by gcongr; norm_num
            _ = h ^ 2 := by ring
      _ = _ := by ring
  exact (add_le_add k1 k3).trans (le_of_eq (by ring))

/-- **`thm:averaged`(iii).** -/
theorem averaged_iii (hL : ContDiff ℝ 5 L) (hD : 2 ≤ Module.finrank ℝ E) (m R : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ (z : Phase E) (h : ℝ), ‖z.1‖ ≤ R → 0 ≤ h → h ≤ 1 →
      |L1s nn⁻¹ (scr L) h (r0 L) z - nn⁻¹ * h ^ 2 / 12 *
        ((L z.1 - m) * rho0 L z - pf L h (fun z => (L z.1 - m) * rho0 L z) z)| ≤ C * h ^ 4 := by
  obtain ⟨C, C0, hC⟩ := lem_g4 hL hD m R
  have L3 : ContDiff ℝ (1 + 2 : ℕ) L := hL.of_le (by norm_num)
  have cs := (cd_scr hL).continuous
  have cg : Continuous fun p : E × E => g4 L p.1 p.2 * exp (-L p.1) := by
    have c1 := (cd_hu L3).continuous
    have c2 := (cd_th L3).continuous
    have c3 := hL.continuous
    unfold g4
    fun_prop
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : E × E) (max R 1)).exists_bound_of_continuousOn cg.continuousOn
  refine ⟨C + |B|, by positivity, fun z h hz h0 hh => ?_⟩
  have k := hC z h hz h0 hh
  have b : |g4 L z.1 z.2 * exp (-L z.1)| ≤ |B| := by
    refine (hB (z.1, (z.2 : E)) ?_).trans (le_abs_self B)
    rw [mem_closedBall_zero_iff, Prod.norm_def, norm_dir]
    exact max_le_max hz le_rfl
  set q := L1s nn⁻¹ (scr L) h (r0 L) z - nn⁻¹ * h ^ 2 / 12 *
        ((L z.1 - m) * rho0 L z - pf L h (fun z => (L z.1 - m) * rho0 L z) z)
  calc |q| = |(q - h ^ 4 * g4 L z.1 z.2 * exp (-L z.1)) + h ^ 4 * (g4 L z.1 z.2 * exp (-L z.1))| := by congr 1; ring
    _ ≤ C * h ^ 5 + h ^ 4 * |B| := by
        refine (abs_add_le _ _).trans (add_le_add k ?_)
        rw [abs_mul, abs_of_nonneg (by positivity)]; gcongr
    _ ≤ C * h ^ 4 + h ^ 4 * |B| := by
        gcongr C * ?_ + _
        exact pow_le_pow_of_le_one h0 hh (by norm_num)
    _ = _ := by ring

end RTS.AvgG4
