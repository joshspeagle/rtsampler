import RTS.Dynamics.GaussianEnergy.EnergyErrorLaw

/-!
# The limit law of the HMC energy error (paper: `thm:energy`(iii), for HMC)

Position-Verlet HMC with unit mass on `N(0, I_n)`. The energy error is a sum over the coordinates of a quadratic
form whose coefficients converge. They are replaced by their limits first, with an error that vanishes in mean
square, so that the one-dimensional central limit theorem is enough.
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

theorem om_div_tendsto : Tendsto (fun h => om h / h) (𝓝[≠] 0) (𝓝 1) := by
  have d : HasDerivAt om 1 0 := by
    have a : HasDerivAt (fun h : ℝ => h / 2) (1 / 2) 0 := (hasDerivAt_id' (0 : ℝ)).div_const 2
    have b := hasDerivAt_arcsin (x := (0 : ℝ) / 2) (by norm_num) (by norm_num)
    have := (b.comp (0 : ℝ) a).const_mul 2
    refine this.congr_deriv ?_
    norm_num
  have := d.tendsto_slope
  refine this.congr fun h => ?_
  simp [slope, om, div_eq_inv_mul]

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

/-- `n^{-1/2} ∑_{i<n} quad c (Z_i)`. -/
noncomputable def T (Z : ℕ → Ω → ℝ × ℝ) (c : ℝ × ℝ × ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, quad c (Z i ω)

theorem T_sub (c d : ℝ × ℝ × ℝ) (n : ℕ) (ω : Ω) : T Z c n ω - T Z d n ω = T Z (c - d) n ω := by
  rw [T, T, T, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [quad, Prod.fst_sub, Prod.snd_sub]; ring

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

theorem aemeasurable_T (c : ℝ × ℝ × ℝ) (n : ℕ) : AEMeasurable (T Z c n) P :=
  (Finset.aemeasurable_fun_sum _ fun i _ => (coord hZ c i).1.aemeasurable).const_mul _

include hi

theorem T_second_moment (c : ℝ × ℝ × ℝ) (n : ℕ) : Integrable (fun ω => T Z c n ω ^ 2) P ∧
    ∫ ω, T Z c n ω ^ 2 ∂P ≤ 2 * c.1 ^ 2 + 2 * c.2.1 ^ 2 + c.2.2 ^ 2 := by
  have L : ∀ i ∈ Finset.range n, MemLp (fun ω => quad c (Z i ω)) 2 P := fun i _ => (coord hZ c i).1
  have LS : MemLp (fun ω => ∑ i ∈ Finset.range n, quad c (Z i ω)) 2 P := memLp_finsetSum _ L
  have hv := IndepFun.variance_sum (X := fun (i : ℕ) ω => quad c (Z i ω)) L fun i _ j _ hij =>
    (hi.indepFun hij).comp (measurable_quad c) (measurable_quad c)
  have e : (∑ i ∈ Finset.range n, fun ω => quad c (Z i ω)) =
      fun ω => ∑ i ∈ Finset.range n, quad c (Z i ω) := by ext ω; simp
  have hm : ∫ ω, ∑ i ∈ Finset.range n, quad c (Z i ω) ∂P = 0 := by
    rw [integral_finsetSum _ fun i hi => (L i hi).integrable (by norm_num)]
    exact Finset.sum_eq_zero fun i _ => (coord hZ c i).2.1
  rw [e, Finset.sum_congr rfl fun i _ => (coord hZ c i).2.2, variance_eq_integral LS.aemeasurable,
    hm] at hv
  simp only [sub_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hv
  have e2 : (fun ω => T Z c n ω ^ 2) =
      fun ω => (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, quad c (Z i ω)) ^ 2 := by
    funext ω; rw [T, mul_pow, inv_pow, sq_sqrt (by positivity)]
  rw [e2]
  refine ⟨LS.integrable_sq.const_mul _, ?_⟩
  rw [integral_const_mul, hv, ← mul_assoc]
  exact mul_le_of_le_one_left (by positivity) inv_mul_le_one

/-- Central limit theorem for `T` at fixed coefficients. -/
theorem T_tendsto (c : ℝ × ℝ × ℝ) {v : NNReal}
    (hv : (v : ℝ) = 2 * c.1 ^ 2 + 2 * c.2.1 ^ 2 + c.2.2 ^ 2) :
    TendstoInDistribution (T Z c) atTop (id : ℝ → ℝ) (fun _ => P) (gaussianReal 0 v) := by
  obtain ⟨L, m, V⟩ := coord hZ c 0
  have hY : HasLaw (id : ℝ → ℝ) (gaussianReal 0 Var[fun ω => quad c (Z 0 ω); P].toNNReal)
      (gaussianReal 0 v) := by
    rw [V, ← hv, Real.toNNReal_coe]; exact HasLaw.id
  have clt := tendstoInDistribution_inv_sqrt_mul_sum_sub (X := fun (i : ℕ) ω => quad c (Z i ω)) hY L
    (hi.comp (fun _ => quad c) fun _ => measurable_quad c) fun i =>
      IdentDistrib.comp (f := Z i) (g := Z 0) (u := quad c) ⟨(hZ i).aemeasurable, (hZ 0).aemeasurable,
        by rw [(hZ i).map_eq, (hZ 0).map_eq]⟩ (measurable_quad c)
  rw [m] at clt
  simp only [mul_zero, sub_zero] at clt
  exact clt

/-- `T` at convergent coefficients, with a convergent shift, against its value at the limits. -/
theorem T_error {c : ℕ → ℝ × ℝ × ℝ} {c' : ℝ × ℝ × ℝ} (hc : Tendsto c atTop (𝓝 c')) {b : ℕ → ℝ}
    {b' : ℝ} (hb : Tendsto b atTop (𝓝 b')) :
    TendstoInMeasure P ((fun n ω => T Z (c n) n ω + b n) - fun n ω => T Z c' n ω + b') atTop 0 := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  let r := fun n => 2 * (2 * (c n - c').1 ^ 2 + 2 * (c n - c').2.1 ^ 2 + (c n - c').2.2 ^ 2) +
    2 * (b n - b') ^ 2
  have hr : Tendsto (fun n => r n / ε ^ 2) atTop (𝓝 0) := by
    have d : Tendsto (fun n => c n - c') atTop (𝓝 0) := by simpa using hc.sub_const c'
    have d1 := (continuous_fst.tendsto _).comp d
    have d2 := ((continuous_fst.comp continuous_snd).tendsto _).comp d
    have d3 := ((continuous_snd.comp continuous_snd).tendsto _).comp d
    have d4 : Tendsto (fun n => b n - b') atTop (𝓝 0) := by simpa using hb.sub_const b'
    have := ((((((d1.pow 2).const_mul 2).add ((d2.pow 2).const_mul 2)).add (d3.pow 2)).const_mul
      2).add ((d4.pow 2).const_mul 2)).div_const (ε ^ 2)
    simpa [r] using this
  refine squeeze_zero (fun n => measureReal_nonneg) (fun n => ?_) hr
  obtain ⟨i1, h1⟩ := T_second_moment hZ hi (c n - c') n
  have iS : Integrable (fun ω => 2 * T Z (c n - c') n ω ^ 2 + 2 * (b n - b') ^ 2) P :=
    (i1.const_mul 2).add (integrable_const _)
  have m := mul_meas_ge_le_integral_of_nonneg (μ := P) (.of_forall fun ω => by positivity) iS (ε ^ 2)
  have eI := integral_add (i1.const_mul 2) (integrable_const (μ := P) (2 * (b n - b') ^ 2))
  rw [integral_const_mul, integral_const, probReal_univ, one_smul] at eI
  rw [le_div_iff₀ (by positivity), mul_comm]
  refine (mul_le_mul_of_nonneg_left (measureReal_mono fun ω hω => ?_) (by positivity)).trans
    (m.trans (eI.trans_le (by simp only [r]; linarith)))
  have hω : ε ≤ ‖T Z (c n) n ω + b n - (T Z c' n ω + b') - 0‖ := hω
  have e : T Z (c n) n ω + b n - (T Z c' n ω + b') - 0 = T Z (c n - c') n ω + (b n - b') := by
    rw [← T_sub]; ring
  rw [e, norm_eq_abs] at hω
  have a := pow_le_pow_left₀ hε.le hω 2
  rw [sq_abs] at a
  simp only [Set.mem_setOf_eq]
  nlinarith [sq_nonneg (T Z (c n - c') n ω - (b n - b'))]

end

/-! ### The limit -/

/-- `h = ℓ n^{-1/4}`. -/
noncomputable def hn (ℓ : ℝ) (n : ℕ) : ℝ := ℓ / √√(n : ℝ)
/-- `K = ⌊ϑ/h + 1/2⌋`. -/
noncomputable def Kn (ℓ ϑ : ℝ) (n : ℕ) : ℕ := ⌊ϑ / hn ℓ n + 1 / 2⌋₊
/-- The angle `ϑ' = K ω` of the trajectory. -/
noncomputable def ang (ℓ ϑ : ℝ) (n : ℕ) : ℝ := Kn ℓ ϑ n * om (hn ℓ n)

/-- The energy error of the HMC trajectory in dimension `n`. -/
noncomputable def W {Ω : Type*} (ℓ ϑ : ℝ) (Z : ℕ → Ω → ℝ × ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range n, (energy ((verlet (hn ℓ n))^[Kn ℓ ϑ n] (Z i ω)) - energy (Z i ω))

theorem hn_tendsto (ℓ : ℝ) : Tendsto (hn ℓ) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    (tendsto_sqrt_atTop.comp (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))

theorem hn_sq (ℓ : ℝ) (n : ℕ) : hn ℓ n ^ 2 = ℓ ^ 2 * (√(n : ℝ))⁻¹ := by
  rw [hn, div_pow, sq_sqrt (sqrt_nonneg _), div_eq_mul_inv]

theorem hn_pos {ℓ : ℝ} (hℓ : 0 < ℓ) {n : ℕ} (hn0 : 0 < n) : 0 < hn ℓ n := by
  have : (0 : ℝ) < n := by exact_mod_cast hn0
  unfold hn; positivity

theorem ang_tendsto {ℓ ϑ : ℝ} (hℓ : 0 < ℓ) (hϑ : 0 < ϑ) : Tendsto (ang ℓ ϑ) atTop (𝓝 ϑ) := by
  have p : ∀ᶠ n in atTop, 0 < hn ℓ n := (eventually_gt_atTop 0).mono fun n => hn_pos hℓ
  have a : Tendsto (fun n => om (hn ℓ n) / hn ℓ n) atTop (𝓝 1) :=
    om_div_tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hn_tendsto ℓ, p.mono fun n h => h.ne'⟩)
  have b : Tendsto (fun n => (Kn ℓ ϑ n : ℝ) * hn ℓ n) atTop (𝓝 ϑ) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have z : Tendsto (fun n => hn ℓ n / 2) atTop (𝓝 0) := by simpa using (hn_tendsto ℓ).div_const 2
    exact squeeze_zero' (.of_forall fun n => norm_nonneg _)
      (p.mono fun n h => Trajectory.floor_steps h hϑ) z
  have := b.mul a
  rw [mul_one] at this
  refine this.congr' (p.mono fun n h => ?_)
  rw [ang]; field_simp

/-- The energy error as a normalized sum plus a deterministic shift. -/
theorem W_eq {Ω : Type*} {ℓ : ℝ} (hℓ : 0 < ℓ) (ϑ : ℝ) (Z : ℕ → Ω → ℝ × ℝ) {n : ℕ} (n0 : 0 < n)
    (h2 : hn ℓ n < 2) (ω : Ω) : W ℓ ϑ Z n ω =
      T Z (ℓ ^ 2 / 8 * cx (hn ℓ n) (ang ℓ ϑ n), ℓ ^ 2 / 8 * cp (ang ℓ ϑ n),
        ℓ ^ 2 / 8 * cxp (hn ℓ n) (ang ℓ ϑ n)) n ω + ℓ ^ 4 / 32 * cx (hn ℓ n) (ang ℓ ϑ n) := by
  have h0 := hn_pos hℓ n0
  have c0 := chi_pos h0 h2
  have c2 := chi_sq h0 h2
  have s0 : 0 < √(n : ℝ) := sqrt_pos.mpr (by exact_mod_cast n0)
  have s2 : √(n : ℝ) ^ 2 = n := sq_sqrt (by positivity)
  have hs := hn_sq ℓ n
  have k : ∀ i, energy ((verlet (hn ℓ n))^[Kn ℓ ϑ n] (Z i ω)) - energy (Z i ω) =
      (√(n : ℝ))⁻¹ * quad (ℓ ^ 2 / 8 * cx (hn ℓ n) (ang ℓ ϑ n), ℓ ^ 2 / 8 * cp (ang ℓ ϑ n),
        ℓ ^ 2 / 8 * cxp (hn ℓ n) (ang ℓ ϑ n)) (Z i ω) +
      (√(n : ℝ))⁻¹ * (ℓ ^ 2 / 8 * (cx (hn ℓ n) (ang ℓ ϑ n) + cp (ang ℓ ϑ n))) := fun i => by
    rw [energy_error h0 h2, hs, ← ang, quad]; ring
  have m : cx (hn ℓ n) (ang ℓ ϑ n) + cp (ang ℓ ϑ n) =
      ℓ ^ 2 * (√(n : ℝ))⁻¹ / 4 * cx (hn ℓ n) (ang ℓ ϑ n) := by
    rw [← hs, show hn ℓ n ^ 2 = 4 * (1 - chi (hn ℓ n) ^ 2) by linarith, cx, cp]
    field_simp; ring
  rw [W, Finset.sum_congr rfl fun i _ => k i, Finset.sum_add_distrib, ← Finset.mul_sum, ← T,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, m]
  congr 1
  have s3 : (n : ℝ) * (√(n : ℝ))⁻¹ * (√(n : ℝ))⁻¹ = 1 := by
    rw [mul_assoc, ← mul_inv, ← sq, s2]; exact mul_inv_cancel₀ (by positivity)
  linear_combination (ℓ ^ 4 / 32 * cx (hn ℓ n) (ang ℓ ϑ n)) * s3

section

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : ℕ → Ω → ℝ × ℝ}

/-- `thm:energy`(iii) for HMC, with `σ_W² = ℓ⁴ sin²ϑ/16`. The start has independent standard normal
positions and momenta, `Z_i = (x_i, p_i)`. -/
theorem energy_limit (hZ : ∀ i, HasLaw (Z i) (Measure.prod N N) P) (hi : iIndepFun Z P) {ℓ ϑ : ℝ}
    (hℓ : 0 < ℓ) (hϑ : 0 < ϑ) {σ : NNReal}
    (hσ : (σ : ℝ) ^ 2 = ℓ ^ 4 * (1 / 16 * sin ϑ ^ 2)) :
    TendstoInDistribution (W ℓ ϑ Z) atTop (id : ℝ → ℝ) (fun _ => P)
        (gaussianReal ((σ : ℝ) ^ 2 / 2) (σ ^ 2)) ∧
      Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (min 1 (exp (-W ℓ ϑ Z n ω))) ∂P) atTop
        (𝓝 (2 * gaussianReal 0 1 (Set.Iic (-(σ : ℝ) / 2)))) := by
  have t1 := ang_tendsto hℓ hϑ
  have tχ : Tendsto (fun n => chi (hn ℓ n)) atTop (𝓝 1) := by
    have c : Continuous chi := by unfold chi; fun_prop
    have := (c.tendsto 0).comp (hn_tendsto ℓ)
    have e : chi 0 = 1 := by simp [chi]
    rw [e] at this; exact this
  have ts := (continuous_sin.tendsto ϑ).comp t1
  have tc := (continuous_cos.tendsto ϑ).comp t1
  have tx : Tendsto (fun n => cx (hn ℓ n) (ang ℓ ϑ n)) atTop (𝓝 (sin ϑ ^ 2)) := by
    have := (ts.pow 2).div (tχ.pow 2) (by norm_num)
    rw [one_pow, div_one] at this; exact this
  have tp : Tendsto (fun n => cp (ang ℓ ϑ n)) atTop (𝓝 (-sin ϑ ^ 2)) := (ts.pow 2).neg
  have txp : Tendsto (fun n => cxp (hn ℓ n) (ang ℓ ϑ n)) atTop (𝓝 (-(2 * sin ϑ * cos ϑ))) := by
    have := (((ts.const_mul 2).mul tc).neg).div tχ (by norm_num)
    rw [div_one] at this; exact this
  have E := T_error hZ hi ((tx.const_mul (ℓ ^ 2 / 8)).prodMk_nhds ((tp.const_mul (ℓ ^ 2 / 8)).prodMk_nhds
    (txp.const_mul (ℓ ^ 2 / 8)))) (tx.const_mul (ℓ ^ 4 / 32))
  have hv : ((σ ^ 2 : NNReal) : ℝ) = 2 * (ℓ ^ 2 / 8 * sin ϑ ^ 2) ^ 2 +
      2 * (ℓ ^ 2 / 8 * -sin ϑ ^ 2) ^ 2 + (ℓ ^ 2 / 8 * -(2 * sin ϑ * cos ϑ)) ^ 2 := by
    push_cast; rw [hσ]
    linear_combination -(ℓ ^ 4 / 16 * sin ϑ ^ 2) * sin_sq_add_cos_sq ϑ
  have L := (T_tendsto hZ hi (ℓ ^ 2 / 8 * sin ϑ ^ 2, ℓ ^ 2 / 8 * -sin ϑ ^ 2,
    ℓ ^ 2 / 8 * -(2 * sin ϑ * cos ϑ)) hv).continuous_comp
      (g := fun x => x + ℓ ^ 4 / 32 * sin ϑ ^ 2) (by fun_prop)
  have mT : ∀ n, AEMeasurable (fun ω => T Z (ℓ ^ 2 / 8 * cx (hn ℓ n) (ang ℓ ϑ n),
      ℓ ^ 2 / 8 * cp (ang ℓ ϑ n), ℓ ^ 2 / 8 * cxp (hn ℓ n) (ang ℓ ϑ n)) n ω +
        ℓ ^ 4 / 32 * cx (hn ℓ n) (ang ℓ ϑ n)) P := fun n => (aemeasurable_T hZ _ n).add_const _
  have D := tendstoInDistribution_of_tendstoInMeasure_sub _ _ L E mT
  have mW : ∀ n, AEMeasurable (W ℓ ϑ Z n) P := fun n => by
    have v : Measurable (verlet (hn ℓ n)) := by unfold verlet; fun_prop
    have e : Measurable energy := by unfold energy; fun_prop
    exact Finset.aemeasurable_fun_sum _ fun i _ =>
      ((e.comp (v.iterate _)).sub e).comp_aemeasurable (hZ i).aemeasurable
  have ev : ∀ᶠ n in atTop, (fun ω => T Z (ℓ ^ 2 / 8 * cx (hn ℓ n) (ang ℓ ϑ n),
      ℓ ^ 2 / 8 * cp (ang ℓ ϑ n), ℓ ^ 2 / 8 * cxp (hn ℓ n) (ang ℓ ϑ n)) n ω +
        ℓ ^ 4 / 32 * cx (hn ℓ n) (ang ℓ ϑ n)) = W ℓ ϑ Z n := by
    filter_upwards [eventually_gt_atTop 0, (hn_tendsto ℓ).eventually (gt_mem_nhds two_pos)]
      with n n0 h2
    funext ω; exact (W_eq hℓ ϑ Z n0 h2 ω).symm
  have F : TendstoInDistribution (W ℓ ϑ Z) atTop (id : ℝ → ℝ) (fun _ => P)
      (gaussianReal ((σ : ℝ) ^ 2 / 2) (σ ^ 2)) := by
    refine ⟨mW, aemeasurable_id, ?_⟩
    have lim : (gaussianReal 0 (σ ^ 2)).map
        ((fun x => x + ℓ ^ 4 / 32 * sin ϑ ^ 2) ∘ (id : ℝ → ℝ)) =
        (gaussianReal ((σ : ℝ) ^ 2 / 2) (σ ^ 2)).map id := by
      rw [Function.comp_id, gaussianReal_map_add_const, Measure.map_id, hσ]
      congr 1; ring
    have G := D.tendsto
    rw [show ((gaussianReal 0 (σ ^ 2)).map
        ((fun x => x + ℓ ^ 4 / 32 * sin ϑ ^ 2) ∘ (id : ℝ → ℝ))).toProbabilityMeasure =
        ((gaussianReal ((σ : ℝ) ^ 2 / 2) (σ ^ 2)).map id).toProbabilityMeasure from
        Subtype.ext lim] at G
    refine G.congr' (ev.mono fun n h => Subtype.ext ?_)
    exact congrArg (fun f => P.map f) h
  exact ⟨F, EnergyLaw.acceptance_tendsto F⟩

end

end RTS.HMCLimit
