import RTS.Dynamics.GaussianEnergy.EnergyErrorLaw

/-!
# The energy error of HMC as a sum over the coordinates (paper: `thm:energy`, for HMC)

Position-Verlet HMC with unit mass on `N(0, I_n)`. `verlet_iterate`, `energy_error`: a step is a rotation, so the energy error of `K` steps is a
quadratic form in each coordinate. `quad_mean`, `quad_sq`, `coord`: the mean and the variance of such a form. `integrable_pow`: the moments
of the standard normal law are finite.
-/

open MeasureTheory ProbabilityTheory Filter Topology Real

namespace RTS.HMCLimit

/-! ### The Verlet step is a rotation -/

/-- One position-Verlet step for the potential `x²/2`: drift, kick, drift. -/
noncomputable def verlet (h : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  let y := z.1 + h / 2 * z.2
  let p := z.2 - h * y
  (y + h / 2 * p, p)

/-- `χ = (1 - h²/4)^{1/2}`. -/
noncomputable def chi (h : ℝ) : ℝ := √(1 - h ^ 2 / 4)
/-- The angle per step; `cos ω = 1 - h²/2`. -/
noncomputable def om (h : ℝ) : ℝ := 2 * arcsin (h / 2)

noncomputable def energy (z : ℝ × ℝ) : ℝ := (z.1 ^ 2 + z.2 ^ 2) / 2

/-- The coefficients of `x²`, `p²` and `x p` in the energy error, times `8/h²`. -/
noncomputable def cx (h θ : ℝ) : ℝ := sin θ ^ 2 / chi h ^ 2
noncomputable def cp (θ : ℝ) : ℝ := -sin θ ^ 2
noncomputable def cxp (h θ : ℝ) : ℝ := -(2 * sin θ * cos θ) / chi h

section exact

variable {h : ℝ} (h0 : 0 < h) (h2 : h < 2)
include h0 h2

theorem chi_sq : chi h ^ 2 = 1 - h ^ 2 / 4 := sq_sqrt (by nlinarith)

theorem chi_pos : 0 < chi h := sqrt_pos.mpr (by nlinarith)

theorem om_eq : cos (om h) = 1 - h ^ 2 / 2 ∧ sin (om h) = h * chi h := by
  have s : sin (arcsin (h / 2)) = h / 2 := sin_arcsin (by linarith) (by linarith)
  have c : cos (arcsin (h / 2)) = chi h := by
    rw [cos_arcsin, chi]; congr 1; ring
  rw [om, cos_two_mul, sin_two_mul, s, c, chi_sq h0 h2]
  constructor <;> ring

theorem verlet_iterate (z : ℝ × ℝ) (k : ℕ) : (verlet h)^[k] z =
    (cos (k * om h) * z.1 + chi h * sin (k * om h) * z.2,
      cos (k * om h) * z.2 - sin (k * om h) / chi h * z.1) := by
  have c0 := chi_pos h0 h2
  have c2 := chi_sq h0 h2
  obtain ⟨ec, es⟩ := om_eq h0 h2
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    have a : ((k + 1 : ℕ) : ℝ) * om h = k * om h + om h := by push_cast; ring
    rw [a, cos_add, sin_add, ec, es]
    generalize cos (k * om h) = C
    generalize sin (k * om h) = S
    simp only [verlet]
    refine Prod.ext ?_ ?_
    · field_simp
      linear_combination (4 * S * h * z.1 - 4 * C * h * chi h * z.2) * c2
    · field_simp
      ring

/-- The energy error of one coordinate over `K` steps. -/
theorem energy_error (z : ℝ × ℝ) (K : ℕ) : energy ((verlet h)^[K] z) - energy z =
    h ^ 2 / 8 * (cx h (K * om h) * z.1 ^ 2 + cp (K * om h) * z.2 ^ 2 +
      cxp h (K * om h) * (z.1 * z.2)) := by
  have c0 := chi_pos h0 h2
  have c2 := chi_sq h0 h2
  have t := sin_sq_add_cos_sq (K * om h)
  have hh : h ^ 2 = 4 * (1 - chi h ^ 2) := by linarith
  rw [verlet_iterate h0 h2, cx, cp, cxp, energy, energy, hh]
  generalize cos (K * om h) = C at *
  generalize sin (K * om h) = S at *
  have hC : C ^ 2 = 1 - S ^ 2 := by linarith
  field_simp
  ring_nf
  rw [hC]; ring

end exact

/-! ### Moments of one coordinate -/

local notation "N" => gaussianReal 0 1

/-- `u (x² - 1) + v (p² - 1) + w x p`. -/
def quad (c : ℝ × ℝ × ℝ) (z : ℝ × ℝ) : ℝ :=
  c.1 * (z.1 ^ 2 - 1) + c.2.1 * (z.2 ^ 2 - 1) + c.2.2 * (z.1 * z.2)

theorem integrable_pow (i : ℕ) : Integrable (fun x : ℝ => x ^ i) N := by
  have := (memLp_id_gaussianReal' (μ := 0) (v := 1) (i : ENNReal) (by simp)).integrable_norm_pow'
  refine (integrable_norm_iff (by fun_prop)).mp (this.congr (.of_forall fun x => ?_))
  simp

theorem moments : ∫ x, x ∂N = 0 ∧ ∫ x, x ^ 2 ∂N = 1 ∧ ∫ x, x ^ 3 ∂N = 0 ∧ ∫ x, x ^ 4 ∂N = 3 := by
  refine ⟨by simp, EnergyLaw.mean_sq (HasLaw.id (μ := N)), ?_, EnergyLaw.gaussian_fourth⟩
  have a := gaussianReal_map_neg (μ := 0) (v := 1)
  rw [neg_zero] at a
  have b : ∫ x, x ^ 3 ∂N = ∫ x, (-x) ^ 3 ∂N := by
    conv_lhs => rw [← a]
    exact integral_map (by fun_prop) (by fun_prop)
  have e : (fun x : ℝ => (-x) ^ 3) = fun x => -(x ^ 3) := by funext x; ring
  rw [e, integral_neg] at b
  linarith

theorem integrable_mono (i j : ℕ) : Integrable (fun z : ℝ × ℝ => z.1 ^ i * z.2 ^ j) (Measure.prod N N) :=
  (integrable_pow i).mul_prod (integrable_pow j)

theorem integral_mono' (i j : ℕ) :
    ∫ z : ℝ × ℝ, z.1 ^ i * z.2 ^ j ∂(Measure.prod N N) = (∫ x, x ^ i ∂N) * ∫ x, x ^ j ∂N :=
  integral_prod_mul (fun x : ℝ => x ^ i) (fun x : ℝ => x ^ j)

/-- Integrals of finite combinations of monomials. -/
theorem integral_poly {ι : Type*} (s : Finset ι) (a : ι → ℝ) (i j : ι → ℕ) :
    Integrable (fun z : ℝ × ℝ => ∑ k ∈ s, a k * (z.1 ^ i k * z.2 ^ j k)) (Measure.prod N N) ∧
    ∫ z : ℝ × ℝ, ∑ k ∈ s, a k * (z.1 ^ i k * z.2 ^ j k) ∂(Measure.prod N N) =
      ∑ k ∈ s, a k * ((∫ x, x ^ i k ∂N) * ∫ x, x ^ j k ∂N) := by
  have h : ∀ k ∈ s, Integrable (fun z : ℝ × ℝ => a k * (z.1 ^ i k * z.2 ^ j k)) (Measure.prod N N) :=
    fun k _ => (integrable_mono _ _).const_mul _
  refine ⟨integrable_finsetSum _ h, ?_⟩
  rw [integral_finsetSum _ h]
  exact Finset.sum_congr rfl fun k _ => by rw [integral_const_mul, integral_mono']

theorem quad_mean (c : ℝ × ℝ × ℝ) : ∫ z, quad c z ∂(Measure.prod N N) = 0 := by
  obtain ⟨m1, m2, -, -⟩ := moments
  have h := (integral_poly (Finset.univ : Finset (Fin 4)) ![c.1, c.2.1, c.2.2, -(c.1 + c.2.1)]
    ![2, 0, 1, 0] ![0, 2, 1, 0]).2
  have e : quad c = fun z => ∑ k : Fin 4, (![c.1, c.2.1, c.2.2, -(c.1 + c.2.1)] : Fin 4 → ℝ) k *
      (z.1 ^ (![2, 0, 1, 0] : Fin 4 → ℕ) k * z.2 ^ (![0, 2, 1, 0] : Fin 4 → ℕ) k) := by
    funext z; simp [Fin.sum_univ_four, quad]; ring
  rw [e, h]
  simp [Fin.sum_univ_four, m2]

theorem quad_sq (c : ℝ × ℝ × ℝ) : Integrable (fun z => quad c z ^ 2) (Measure.prod N N) ∧
    ∫ z, quad c z ^ 2 ∂(Measure.prod N N) = 2 * c.1 ^ 2 + 2 * c.2.1 ^ 2 + c.2.2 ^ 2 := by
  obtain ⟨m1, m2, m3, m4⟩ := moments
  obtain ⟨u, v, w⟩ := c
  have h := integral_poly (Finset.univ : Finset (Fin 9))
    ![u ^ 2, v ^ 2, 2 * u * v + w ^ 2, 2 * u * w, 2 * v * w, -(2 * u * (u + v)), -(2 * v * (u + v)),
      -(2 * w * (u + v)), (u + v) ^ 2]
    ![4, 0, 2, 3, 1, 2, 0, 1, 0] ![0, 4, 2, 1, 3, 0, 2, 1, 0]
  have e : (fun z => quad (u, v, w) z ^ 2) = fun z => ∑ k : Fin 9, (![u ^ 2, v ^ 2,
      2 * u * v + w ^ 2, 2 * u * w, 2 * v * w, -(2 * u * (u + v)), -(2 * v * (u + v)),
      -(2 * w * (u + v)), (u + v) ^ 2] : Fin 9 → ℝ) k *
      (z.1 ^ (![4, 0, 2, 3, 1, 2, 0, 1, 0] : Fin 9 → ℕ) k *
        z.2 ^ (![0, 4, 2, 1, 3, 0, 2, 1, 0] : Fin 9 → ℕ) k) := by
    funext z; simp [Fin.sum_univ_succ, quad]; ring
  rw [e]
  refine ⟨h.1, h.2.trans ?_⟩
  simp [Fin.sum_univ_succ, m2, m3, m4]; ring

theorem measurable_quad (c : ℝ × ℝ × ℝ) : Measurable (quad c) := by unfold quad; fun_prop

/-! ### Sums over coordinates -/

section

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : ℕ → Ω → ℝ × ℝ}

variable (hZ : ∀ i, HasLaw (Z i) (Measure.prod N N) P) (hi : iIndepFun Z P)
include hZ

theorem coord (c : ℝ × ℝ × ℝ) (i : ℕ) : MemLp (fun ω => quad c (Z i ω)) 2 P ∧
    ∫ ω, quad c (Z i ω) ∂P = 0 ∧
    Var[fun ω => quad c (Z i ω); P] = 2 * c.1 ^ 2 + 2 * c.2.1 ^ 2 + c.2.2 ^ 2 := by
  have m := measurable_quad c
  have a : AEMeasurable (fun ω => quad c (Z i ω)) P := m.comp_aemeasurable (hZ i).aemeasurable
  obtain ⟨q1, q2⟩ := quad_sq c
  have e0 : ∫ ω, quad c (Z i ω) ∂P = 0 :=
    ((hZ i).integral_comp (f := quad c) m.aestronglyMeasurable).trans (quad_mean c)
  have e2 : ∫ ω, quad c (Z i ω) ^ 2 ∂P = 2 * c.1 ^ 2 + 2 * c.2.1 ^ 2 + c.2.2 ^ 2 :=
    ((hZ i).integral_comp (f := fun z => quad c z ^ 2) (m.pow_const 2).aestronglyMeasurable).trans q2
  refine ⟨?_, e0, ?_⟩
  · rw [memLp_two_iff_integrable_sq a.aestronglyMeasurable]
    rw [← (hZ i).map_eq] at q1
    exact q1.comp_aemeasurable (hZ i).aemeasurable
  · rw [variance_eq_integral a, e0]; simpa using e2

end

end RTS.HMCLimit
