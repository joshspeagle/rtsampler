import RTS.Dynamics.Flow.KickFieldDivergence

/-!
# Split-batch thermometer, spectral guard and score rescaling
(paper: `prop:thermometer`, `prop:guard`, `prop:temperatures`(i), (ii), `prop:detemper`(i))
-/

open MeasureTheory ProbabilityTheory Finset

local notation "⟪" x ", " y "⟫" => inner ℝ x y

namespace RTS.Thermometer

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Averages `(u·n)²` over a direction `n` with second moment `diag w`. -/
theorem second_moment {κ : Measure (ι → ℝ)} {w : ι → ℝ}
    (hi : ∀ i j, Integrable (fun n => n i * n j) κ)
    (hG : ∀ i j, ∫ n, n i * n j ∂κ = if i = j then w i else 0) (u : ι → ℝ) :
    ∫ n, (∑ i, u i * n i) ^ 2 ∂κ = ∑ i, w i * u i ^ 2 := by
  have e : ∀ n : ι → ℝ, (∑ i, u i * n i) ^ 2 = ∑ i, ∑ j, u i * u j * (n i * n j) := fun n => by
    rw [sq, sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  simp_rw [e]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hi i j).const_mul _]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (hi i j).const_mul _]
  simp_rw [integral_const_mul, hG]
  simp; ring

/-- `prop:thermometer`(i): given `x`, let `u ∼ κu x` and `n ∼ κn x` be independent, with
`E[n nᵀ | x] = diag w` the same for all `x`. Then `E T = ∑ wᵢ Tᵢ`, where `Tᵢ = D E uᵢ²`. -/
theorem reading_mean {X : Type*} [MeasurableSpace X] {π : Measure X}
    {κu κn : X → Measure (ι → ℝ)} {w : ι → ℝ} (D : ℝ)
    (hi : ∀ x i j, Integrable (fun n => n i * n j) (κn x))
    (hG : ∀ x i j, ∫ n, n i * n j ∂κn x = if i = j then w i else 0)
    (hu : ∀ x i, Integrable (fun u => u i ^ 2) (κu x))
    (hux : ∀ i, Integrable (fun x => ∫ u, u i ^ 2 ∂κu x) π) :
    ∫ x, ∫ u, ∫ n, D * (∑ i, u i * n i) ^ 2 ∂κn x ∂κu x ∂π =
      ∑ i, w i * (D * ∫ x, ∫ u, u i ^ 2 ∂κu x ∂π) := by
  simp_rw [integral_const_mul, second_moment (hi _) (hG _)]
  have e : ∀ x, ∫ u, ∑ i, w i * u i ^ 2 ∂κu x = ∑ i, w i * ∫ u, u i ^ 2 ∂κu x := fun x => by
    rw [integral_finsetSum _ fun i _ => (hu x i).const_mul _]
    simp_rw [integral_const_mul]
  simp_rw [e]
  rw [integral_finsetSum _ fun i _ => (hux i).const_mul _, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_const_mul]; ring

/-- The weights of a random unit vector sum to one. -/
theorem weights_sum {κ : Measure (ι → ℝ)} [IsProbabilityMeasure κ] {w : ι → ℝ}
    (hi : ∀ i j, Integrable (fun n => n i * n j) κ)
    (hG : ∀ i j, ∫ n, n i * n j ∂κ = if i = j then w i else 0)
    (h1 : ∀ᵐ n ∂κ, ∑ i, n i * n i = 1) : ∑ i, w i = 1 := by
  have := integral_congr_ae h1
  rw [integral_finsetSum _ fun i _ => hi i i] at this
  simpa [hG] using this

omit [DecidableEq ι] in
/-- Isotropic noise, `wᵢ = 1/D`, reads one for every unit `u`. -/
theorem isotropic {D : ℝ} (hD : D ≠ 0) {u : ι → ℝ} (hu : ∑ i, u i ^ 2 = 1) :
    D * ∑ i, D⁻¹ * u i ^ 2 = 1 := by
  rw [← mul_sum, hu]; field_simp

/-- `prop:thermometer`(ii): if `u` has second moment `I/k` on the `k` coordinates of `V` and `n` is
an independent unit vector of `V`, the reading is `D/k`. -/
theorem collapsed_reading {κu : Measure (ι → ℝ)} (D : ℝ)
    (hi : ∀ i j, Integrable (fun u => u i * u j) κu)
    (hG : ∀ i j, ∫ u, u i * u j ∂κu = if i = j then ((Fintype.card ι : ℝ))⁻¹ else 0)
    {n : ι → ℝ} (hn : ∑ i, n i ^ 2 = 1) :
    ∫ u, D * (∑ i, u i * n i) ^ 2 ∂κu = D / Fintype.card ι := by
  simp_rw [integral_const_mul, mul_comm (_ : ℝ) (n _)]
  rw [second_moment (w := fun _ => ((Fintype.card ι : ℝ))⁻¹) hi hG n, ← mul_sum, hn]
  ring

section Independence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The sum and the difference of two independent standard Gaussians are independent. -/
theorem indep_sum_diff : IndepFun (fun p : E × E => p.1 + p.2) (fun p : E × E => p.1 - p.2)
    ((stdGaussian E).prod (stdGaussian E)) := by
  have key : ∀ s t : E, ∫ p : E × E, Complex.exp (((⟪p.1, s⟫ + ⟪p.2, t⟫ : ℝ) : ℂ) * Complex.I)
      ∂(stdGaussian E).prod (stdGaussian E) = Complex.exp ((-(‖s‖ ^ 2 + ‖t‖ ^ 2) / 2 : ℝ)) := by
    intro s t
    have e : ∀ p : E × E, Complex.exp (((⟪p.1, s⟫ + ⟪p.2, t⟫ : ℝ) : ℂ) * Complex.I) =
        Complex.exp (⟪p.1, s⟫ * Complex.I) * Complex.exp (⟪p.2, t⟫ * Complex.I) := fun p => by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    simp_rw [e]
    rw [integral_prod_mul (fun x : E => Complex.exp (⟪x, s⟫ * Complex.I))
      (fun y : E => Complex.exp (⟪y, t⟫ * Complex.I)), ← charFun_apply, ← charFun_apply,
      charFun_stdGaussian, charFun_stdGaussian, ← Complex.exp_add]
    congr 1; push_cast; ring
  have par : ∀ s t : E, ‖s + t‖ ^ 2 + ‖s - t‖ ^ 2 = 2 * ‖s‖ ^ 2 + 2 * ‖t‖ ^ 2 := fun s t => by
    rw [norm_add_sq_real, norm_sub_sq_real]; ring
  rw [indepFun_iff_charFun_prod (by fun_prop) (by fun_prop)]
  intro t
  rw [charFun_apply, charFun_apply, charFun_apply, integral_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)]
  have a0 : ∀ p : E × E, ⟪WithLp.toLp 2 (p.1 + p.2, p.1 - p.2), t⟫ =
      ⟪p.1, t.fst + t.snd⟫ + ⟪p.2, t.fst - t.snd⟫ := fun p => by
    change ⟪p.1 + p.2, t.fst⟫ + ⟪p.1 - p.2, t.snd⟫ = _
    simp only [inner_add_left, inner_sub_left, inner_add_right, inner_sub_right]
    ring
  have a1 : ∀ p : E × E, ⟪p.1 + p.2, t.fst⟫ = ⟪p.1, t.fst⟫ + ⟪p.2, t.fst⟫ := fun p =>
    inner_add_left _ _ _
  have a2 : ∀ p : E × E, ⟪p.1 - p.2, t.snd⟫ = ⟪p.1, t.snd⟫ + ⟪p.2, -t.snd⟫ := fun p => by
    rw [inner_sub_left, inner_neg_right]; ring
  simp_rw [a0]
  change _ = (∫ p : E × E, Complex.exp ((⟪p.1 + p.2, t.fst⟫ : ℂ) * Complex.I) ∂_) *
    ∫ p : E × E, Complex.exp ((⟪p.1 - p.2, t.snd⟫ : ℂ) * Complex.I) ∂_
  simp_rw [a1, a2]
  rw [key, key, key, ← Complex.exp_add, par, norm_neg]
  congr 1; push_cast; ring

/-- `prop:thermometer`(iii): with half-batch noises `L ζ₁`, `L ζ₂` of any covariance `L Lᵀ`, the
full-batch noise `(L ζ₁ + L ζ₂)/2` is independent of every function of `L ζ₁ - L ζ₂`. -/
theorem half_batch_indep {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
    [BorelSpace F] (L : E →L[ℝ] F) {β : Type*} [MeasurableSpace β] {g : F → β} (hg : Measurable g) :
    IndepFun (fun p : E × E => (1 / 2 : ℝ) • (L p.1 + L p.2)) (fun p : E × E => g (L p.1 - L p.2))
      ((stdGaussian E).prod (stdGaussian E)) := by
  have := (indep_sum_diff (E := E)).comp (φ := fun x => L ((1 / 2 : ℝ) • x)) (ψ := fun x => g (L x))
    (by fun_prop) (hg.comp L.continuous.measurable)
  convert this using 1
  · funext p; simp [Function.comp]
  · funext p; simp [Function.comp]

end Independence

/-! ### Direction-wise temperatures and the guard -/

/-- `prop:temperatures`(i), (ii): the matrix `T I` solves the Lyapunov equation
`Γ Σ + Σ Γᵀ + Q = 0` of
`x' = v`, `v' = -x - (γₙ + γᵣ) v` with noise `2 (C γₙ + γᵣ)`, and `T = 1 + α Υ`. -/
theorem temperature {γn γr C : ℝ} (h : 0 < γn + γr) :
    let T := (C * γn + γr) / (γn + γr)
    let Γ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, -(γn + γr)]
    Γ * !![T, 0; 0, T] + !![T, 0; 0, T] * !![0, -1; 1, -(γn + γr)] + !![0, 0; 0, 2 * (C * γn + γr)] = 0 ∧
      T = 1 + (C - 1) * (γn / (γn + γr)) := by
  intro T Γ
  have hT : T * (γn + γr) = C * γn + γr := div_mul_cancel₀ _ h.ne'
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Γ, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith
  · simp only [T]; field_simp; ring

omit [DecidableEq ι] in
/-- `prop:guard`: the largest bias is `α_max Υ`, and all biases are at most `ε` exactly when
`α_max ≤ ε / Υ`. -/
theorem guard [Nonempty ι] (α T : ι → ℝ) {Υ ε : ℝ} (hΥ : 0 < Υ) (hT : ∀ i, T i = 1 + α i * Υ) :
    univ.sup' univ_nonempty (fun i => |T i - 1|) = univ.sup' univ_nonempty (fun i => |α i|) * Υ ∧
      ((∀ i, |T i - 1| ≤ ε) ↔ univ.sup' univ_nonempty (fun i => |α i|) ≤ ε / Υ) := by
  have e : ∀ i, |T i - 1| = |α i| * Υ := fun i => by
    rw [hT, add_sub_cancel_left, abs_mul, abs_of_pos hΥ]
  simp_rw [e]
  refine ⟨le_antisymm ?_ ?_, ?_⟩
  · exact sup'_le _ _ fun i hi =>
      mul_le_mul_of_nonneg_right (le_sup' (fun i => |α i|) hi) hΥ.le
  · obtain ⟨i, hi, h⟩ := exists_mem_eq_sup' univ_nonempty (fun i => |α i|)
    rw [h]; exact le_sup' (fun i => |α i| * Υ) hi
  · rw [sup'_le_iff]
    exact ⟨fun h i _ => (le_div_iff₀ hΥ).mpr (h i), fun h i => (le_div_iff₀ hΥ).mp (h i (mem_univ i))⟩

/-- `prop:detemper`(i): multiplying the kick of size `h` by `1 + η`, `η = σ² c h² / 12`, changes the
density by `-η h c div(P_u s)`, which cancels the averaged noise term `-σ² (c h³ / 12) (u·s)`. -/
theorem detemper {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (s : E) {u : E} (hu : ‖u‖ = 1) {c σ h η : ℝ} (hc : c * (Module.finrank ℝ E - 1) = 1)
    (hη : η = σ ^ 2 * c * h ^ 2 / 12) :
    -(η * h * c * LinearMap.trace ℝ E (dkickField s u)) + σ ^ 2 * (-(c * h ^ 3 / 12) * ⟪u, s⟫) = 0 := by
  rw [trace_dkickField s hu, hη]
  linear_combination (σ ^ 2 * c * h ^ 3 / 12 * ⟪u, s⟫) * hc

end RTS.Thermometer
