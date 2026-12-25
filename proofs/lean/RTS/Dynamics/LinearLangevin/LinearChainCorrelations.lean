import RTS.Dynamics.LinearLangevin.LinearChainSmallSteps
import RTS.Dynamics.LinearLangevin.LangevinAutocorrelation

/-!
# Correlations and autocorrelation times of a linear chain (paper: `thm:limit`(iii))

For a stationary normal chain whose first component is uncorrelated with the others, `corr (x₀, x_k) = (A^k)₀₀` and
`corr (x₀², x_k²) = ((A^k)₀₀)²`. For `A_h = 1 + h G_h` with `G_h → Γ_γ`, `h` times the two integrated autocorrelation times tend to
`2 γ` and `(1 + γ²) / γ`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Matrix Finset

set_option linter.unusedSectionVars false

namespace RTS.LinChainCorr

open LinChain Langevin LinChainLimit

/-! ### A normal pair from its characteristic function -/

theorem pair_law {Ξ : Type*} [MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q] {X Y : Ξ → ℝ} (mX : AEMeasurable X Q)
    (mY : AEMeasurable Y Q) {R r : ℝ} (hR : 0 ≤ R) (hr : r ^ 2 ≤ 1)
    (h : ∀ a b : ℝ, ∫ p, Complex.exp (((a * X p + b * Y p : ℝ) : ℂ) * Complex.I) ∂Q =
      Complex.exp ((-(R * (a * a + 2 * (a * b * r) + b * b)) / 2 : ℝ))) :
    Q.map (fun p => (X p, Y p)) = ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
      fun q => (√R * q.1, √R * (r * q.1 + √(1 - r ^ 2) * q.2)) := by
  have mp : AEMeasurable (fun p => (X p, Y p)) Q := mX.prodMk mY
  haveI := (Measure.isProbabilityMeasure_map_iff mp).mpr inferInstance
  haveI : IsProbabilityMeasure (((gaussianReal 0 1).prod (gaussianReal 0 1)).map
    fun q : ℝ × ℝ => (√R * q.1, √R * (r * q.1 + √(1 - r ^ 2) * q.2))) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  obtain ⟨a, b, hL⟩ : ∃ a b, ∀ z : ℝ × ℝ, L z = a * z.1 + b * z.2 := by
    refine ⟨L (1, 0), L (0, 1), fun z => ?_⟩
    have : z = z.1 • ((1, 0) : ℝ × ℝ) + z.2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
    conv_lhs => rw [this, map_add, map_smul, map_smul]
    simp [mul_comm]
  rw [charFunDual_apply, charFunDual_apply, integral_map mp (by fun_prop), integral_map (by fun_prop) (by fun_prop)]
  simp only [hL]
  rw [h]
  have r1 : ∀ q : ℝ × ℝ, a * (√R * q.1) + b * (√R * (r * q.1 + √(1 - r ^ 2) * q.2)) =
      q.1 * (√R * (a + b * r)) + q.2 * (√R * (b * √(1 - r ^ 2))) := fun q => by ring
  have e : ∀ q : ℝ × ℝ, Complex.exp (((a * (√R * q.1) + b * (√R * (r * q.1 + √(1 - r ^ 2) * q.2)) : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((inner ℝ q.1 (√R * (a + b * r)) : ℝ) * Complex.I) *
        Complex.exp ((inner ℝ q.2 (√R * (b * √(1 - r ^ 2))) : ℝ) * Complex.I) := fun q => by
    rw [← Complex.exp_add, r1]; simp only [RCLike.inner_apply, conj_trivial]; push_cast; ring_nf
  simp only [e]
  rw [integral_prod_mul (fun x : ℝ => Complex.exp ((inner ℝ x (√R * (a + b * r)) : ℝ) * Complex.I))
    (fun y : ℝ => Complex.exp ((inner ℝ y (√R * (b * √(1 - r ^ 2))) : ℝ) * Complex.I)),
    ← charFun_apply, ← charFun_apply, charFun_gaussianReal, charFun_gaussianReal, ← Complex.exp_add]
  congr 1
  have h1 := Real.mul_self_sqrt hR
  have h2 := Real.mul_self_sqrt (sub_nonneg.mpr hr)
  have : -(R * (a * a + 2 * (a * b * r) + b * b)) / 2 =
      -((√R * (a + b * r)) ^ 2) / 2 - (√R * (b * √(1 - r ^ 2))) ^ 2 / 2 := by
    have : (√R * (a + b * r)) ^ 2 + (√R * (b * √(1 - r ^ 2))) ^ 2 =
        √R * √R * ((a + b * r) ^ 2 + b ^ 2 * (√(1 - r ^ 2) * √(1 - r ^ 2))) := by ring
    rw [h1, h2] at this
    linear_combination (1 / 2 : ℝ) * this
  rw [this]; push_cast; simp; ring

theorem corr_of_cf {Ξ : Type*} [MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q] {X Y : Ξ → ℝ} (mX : AEMeasurable X Q)
    (mY : AEMeasurable Y Q) {R r : ℝ} (hR : 0 < R) (hr : r ^ 2 ≤ 1)
    (h : ∀ a b : ℝ, ∫ p, Complex.exp (((a * X p + b * Y p : ℝ) : ℂ) * Complex.I) ∂Q =
      Complex.exp ((-(R * (a * a + 2 * (a * b * r) + b * b)) / 2 : ℝ))) :
    corr Q X Y = r ∧ corr Q (fun p => X p ^ 2) (fun p => Y p ^ 2) = r ^ 2 := by
  have mp : AEMeasurable (fun p => (X p, Y p)) Q := mX.prodMk mY
  have hp := pair_law mX mY hR.le hr h
  obtain ⟨h1, h2⟩ := corr_mix hr
  have sT : 0 < √R := Real.sqrt_pos.mpr hR
  have a1 := corr_map (X := X) (Y := Y) mp
    (X' := fun q : ℝ × ℝ => √R * q.1) (Y' := fun q : ℝ × ℝ => √R * (r * q.1 + √(1 - r ^ 2) * q.2)) (by fun_prop) hp (f := fun x => x) measurable_id
  have a2 := corr_map (X := X) (Y := Y) mp
    (X' := fun q : ℝ × ℝ => √R * q.1) (Y' := fun q : ℝ × ℝ => √R * (r * q.1 + √(1 - r ^ 2) * q.2)) (by fun_prop) hp (f := fun x => x ^ 2)
    (by fun_prop)
  have sc : ∀ {a : ℝ}, 0 < a → ∀ {X Y : ℝ × ℝ → ℝ} {Q : Measure (ℝ × ℝ)}, corr Q (fun q => a * X q) (fun q => a * Y q) = corr Q X Y :=
    fun {a} ha {X Y Q} => by
      rw [corr, corr, covariance_const_mul_left, covariance_const_mul_right, variance_const_mul, variance_const_mul,
        show a ^ 2 * Var[X; Q] * (a ^ 2 * Var[Y; Q]) = (a * a) ^ 2 * (Var[X; Q] * Var[Y; Q]) by ring, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (by positivity), ← mul_assoc, mul_div_mul_left _ _ (by positivity)]
  constructor
  · rw [a1, sc sT, h1]
  · rw [a2]
    simp only [mul_pow]
    rw [sc (by positivity : 0 < √R ^ 2), h2]

/-! ### Correlations of the chain -/

variable {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {w : ℕ × Fin m → Ω → ℝ}

/-- Correlations at lag `k` in the stationary chain with covariance `diag (R, V)`. -/
theorem corr_chain (hw : Noise w P) {A : Matrix (Fin 2) (Fin 2) ℝ} {b : Matrix (Fin 2) (Fin m) ℝ} {r : ℕ} {c : Matrix (Fin 2) (Fin r) ℝ}
    {R V : ℝ} (hR : 0 < R) (hV : 0 ≤ V) (hc : c * cᵀ = !![R, 0; 0, V]) (hS : A * (c * cᵀ) * Aᵀ + b * bᵀ = c * cᵀ) (k : ℕ) :
    corr ((LinearLaw.block ℝ c).prod P) (fun p => run A b w p.1 p.2 0 0) (fun p => run A b w p.1 p.2 k 0) = (A ^ k) 0 0 ∧
      corr ((LinearLaw.block ℝ c).prod P) (fun p => run A b w p.1 p.2 0 0 ^ 2) (fun p => run A b w p.1 p.2 k 0 ^ 2) = ((A ^ k) 0 0) ^ 2 := by
  have mm : ∀ k, AEMeasurable (fun p : (Fin 2 → ℝ) × Ω => run A b w p.1 p.2 k 0) ((LinearLaw.block ℝ c).prod P) := fun k =>
    (measurable_pi_apply (0 : Fin 2)).comp_aemeasurable (measurable_run A b hw _ k)
  have k00 : K A (c * cᵀ) 0 0 0 0 = R := by simp [K, hc]
  have kkk : K A (c * cᵀ) k k 0 0 = R := by simp [K, hc]
  have k0k : K A (c * cᵀ) 0 k 0 0 = R * (A ^ k) 0 0 := by
    simp [K, hc, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, -Matrix.transpose_pow]
  have kk0 : K A (c * cᵀ) k 0 0 0 = R * (A ^ k) 0 0 := by
    simp [K, hc, Matrix.mul_apply, Fin.sum_univ_two]; ring
  have hr : ((A ^ k) 0 0) ^ 2 ≤ 1 := by
    have h1 := congrFun (congrFun (telescope A b hS k k) 0) 0
    rw [Matrix.sub_apply, kkk, hc, min_self, Matrix.sum_apply] at h1
    have h2 : 0 ≤ ∑ j ∈ range k, ((A ^ (k - 1 - j) * b) * (A ^ (k - 1 - j) * b)ᵀ) 0 0 := sum_nonneg fun j _ => by
      rw [Matrix.mul_apply]; exact sum_nonneg fun a _ => by rw [Matrix.transpose_apply]; exact mul_self_nonneg _
    rw [h1] at h2
    have h3 : (A ^ k * !![R, 0; 0, V] * (A ^ k)ᵀ) 0 0 = R * (A ^ k) 0 0 ^ 2 + V * (A ^ k) 0 1 ^ 2 := by
      simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, -Matrix.transpose_pow]; ring
    rw [h3] at h2
    have h4 : 0 ≤ V * (A ^ k) 0 1 ^ 2 := by positivity
    by_contra hc
    push Not at hc
    nlinarith [mul_pos hR (sub_pos.mpr hc)]
  refine corr_of_cf (mm 0) (mm k) hR hr fun u v => ?_
  have h := stationary_fdd A b hw c hS (ι := Fin 2) ![0, k] ![![u, 0], ![v, 0]]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, mul_zero, add_zero] at h
  rw [h, k00, kkk, k0k, kk0]
  congr 3
  ring

/-! ### Sums over lags -/

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra in
/-- Powers of a stable matrix are bounded by a geometric sequence, entry by entry. -/
theorem entry_bound {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : ∀ z ∈ spectrum ℂ (A.map ((↑) : ℝ → ℂ)), ‖z‖ < 1) :
    ∃ r < 1, 0 < r ∧ ∃ C, ∀ k i j, |(A ^ k) i j| ≤ C * r ^ k := by
  obtain ⟨r, r1, r0, C, hC⟩ := StableFlow.pow_decay _ hA
  refine ⟨r, r1, r0, C, fun k i j => le_trans ?_ (hC k)⟩
  have e : ((A.map ((↑) : ℝ → ℂ)) ^ k) i j = ((A ^ k) i j : ℂ) := by
    have := congrFun (congrFun (map_pow (Complex.ofRealHom.mapMatrix (m := Fin d)) A k) i) j
    exact this.symm
  have h1 : ‖((A.map ((↑) : ℝ → ℂ)) ^ k) i j‖₊ ≤ ‖(A.map ((↑) : ℝ → ℂ)) ^ k‖₊ := by
    rw [Matrix.linfty_opNNNorm_def]
    exact (single_le_sum (f := fun j => ‖((A.map ((↑) : ℝ → ℂ)) ^ k) i j‖₊) (fun _ _ => zero_le) (mem_univ j)).trans
      (Finset.le_sup (f := fun i => ∑ j, ‖((A.map ((↑) : ℝ → ℂ)) ^ k) i j‖₊) (mem_univ i))
  have h2 : |(A ^ k) i j| = ‖((A.map ((↑) : ℝ → ℂ)) ^ k) i j‖ := by rw [e, Complex.norm_real, Real.norm_eq_abs]
  rw [h2]; exact_mod_cast h1

theorem summable_entry {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : ∀ z ∈ spectrum ℂ (A.map ((↑) : ℝ → ℂ)), ‖z‖ < 1) (i j : Fin d) :
    Summable fun k => (A ^ k) i j := by
  obtain ⟨r, h1, h0, C, hC⟩ := entry_bound hA
  exact Summable.of_norm_bounded ((summable_geometric_of_lt_one h0.le h1).mul_left C) fun k => hC k i j

theorem summable_mul {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : ∀ z ∈ spectrum ℂ (A.map ((↑) : ℝ → ℂ)), ‖z‖ < 1) (i j p q : Fin d) :
    Summable fun k => (A ^ k) i j * (A ^ k) p q := by
  obtain ⟨r, h1, h0, C, hC⟩ := entry_bound hA
  have hr : r * r < 1 := by nlinarith
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (by positivity) hr).mul_left (C * C)) fun k => ?_
  rw [Real.norm_eq_abs, abs_mul, mul_pow, show C * C * (r ^ k * r ^ k) = (C * r ^ k) * (C * r ^ k) by ring]
  exact mul_le_mul (hC k i j) (hC k p q) (abs_nonneg _) ((abs_nonneg _).trans (hC k i j))

/-- `S = 1 + A S` for the sum `S` of the powers. -/
theorem tsum_pow {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : ∀ z ∈ spectrum ℂ (A.map ((↑) : ℝ → ℂ)), ‖z‖ < 1) :
    (Matrix.of fun i j => ∑' k, (A ^ k) i j) = 1 + A * Matrix.of fun i j => ∑' k, (A ^ k) i j := by
  ext i j
  rw [Matrix.of_apply, (summable_entry hA i j).tsum_eq_zero_add, pow_zero, Matrix.add_apply, Matrix.mul_apply]
  congr 1
  simp only [Matrix.of_apply, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum fun p _ => (summable_entry hA p j).mul_left _]
  exact tsum_congr fun k => by rw [pow_succ', Matrix.mul_apply]

/-- `P = E + A P Aᵀ` for `P = ∑ A^k e₀ e₀ᵀ (A^k)ᵀ`. -/
theorem tsum_sq {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : ∀ z ∈ spectrum ℂ (A.map ((↑) : ℝ → ℂ)), ‖z‖ < 1) :
    (Matrix.of fun i j => ∑' k, (A ^ k) i 0 * (A ^ k) j 0) = !![1, 0; 0, 0] + A * (Matrix.of fun i j => ∑' k, (A ^ k) i 0 * (A ^ k) j 0) * Aᵀ := by
  ext i j
  rw [Matrix.of_apply, (summable_mul hA i 0 j 0).tsum_eq_zero_add, pow_zero, Matrix.add_apply]
  congr 1
  · rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl <;> rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl <;> simp
  · have e : ∀ k, (A ^ (k + 1)) i 0 * (A ^ (k + 1)) j 0 = ∑ q, ∑ p, A i p * A j q * ((A ^ k) p 0 * (A ^ k) q 0) := fun k => by
      rw [pow_succ', Matrix.mul_apply, Matrix.mul_apply, sum_mul_sum, sum_comm]
      exact sum_congr rfl fun q _ => sum_congr rfl fun p _ => by ring
    simp only [e, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, sum_mul]
    rw [Summable.tsum_finsetSum fun q _ => summable_sum fun p _ => (summable_mul hA p 0 q 0).mul_left _]
    refine sum_congr rfl fun q _ => ?_
    rw [Summable.tsum_finsetSum fun p _ => (summable_mul hA p 0 q 0).mul_left _]
    refine sum_congr rfl fun p _ => ?_
    rw [tsum_mul_left]; ring

/-- **Limits of `h` times the two integrated autocorrelation times** `2 ∑_k ρ_k - 1`. -/
theorem times_limit {γ : ℝ} (hγ : 0 < γ) {A : ℕ → Matrix (Fin 2) (Fin 2) ℝ} {h : ℕ → ℝ} (hpos : ∀ j, 0 < h j) (h0 : Tendsto h atTop (𝓝 0))
    (hA : Tendsto (fun j => (h j)⁻¹ • (A j - 1)) atTop (𝓝 (drift γ))) :
    Tendsto (fun j => h j * (2 * ∑' k, (A j ^ k) 0 0 - 1)) atTop (𝓝 (2 * γ)) ∧
      Tendsto (fun j => h j * (2 * ∑' k, ((A j ^ k) 0 0) ^ 2 - 1)) atTop (𝓝 ((1 + γ ^ 2) / γ)) := by
  have eA : ∀ j, A j = 1 + h j • ((h j)⁻¹ • (A j - 1)) := fun j => by
    rw [smul_smul, mul_inv_cancel₀ (hpos j).ne', one_smul]; abel
  have tr : (drift γ).trace = -γ := by simp [drift, Matrix.trace_fin_two]
  have dt : (drift γ).det = 1 := by simp [drift, Matrix.det_fin_two]
  have st := LinChainLimit.stable hpos h0 hA (by rw [tr]; linarith) (by rw [dt]; norm_num)
  simp only [← eA] at st
  constructor
  · have l : Tendsto (fun j => fun i => h j * ∑' k, (A j ^ k) i 0) atTop (𝓝 ![γ, -1]) := by
      refine solve_limit hA (by rw [dt]; norm_num) (y := fun _ => ![-1, 0]) (y₀ := ![-1, 0]) tendsto_const_nhds ?_ ?_
      · filter_upwards [st] with j hj
        have h1 := tsum_pow hj
        have h2 : (A j - 1) * (Matrix.of fun i l => ∑' k, (A j ^ k) i l) = -1 := by
          rw [sub_mul, one_mul]; nth_rewrite 2 [h1]; abel
        funext i
        have h3 := congrFun (congrFun h2 i) 0
        rw [Matrix.mul_apply] at h3
        simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply] at h3 ⊢
        have h4 : ∑ x, (h j)⁻¹ * (A j - 1) i x * (h j * ∑' k, (A j ^ k) x 0) = ∑ x, (A j - 1) i x * ∑' k, (A j ^ k) x 0 :=
          sum_congr rfl fun x _ => by have := (hpos j).ne'; field_simp
        rw [h4, h3]
        fin_cases i <;> simp
      · funext i; fin_cases i <;> simp [drift, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have l0 := tendsto_pi_nhds.mp l 0
    have := (l0.const_mul 2).sub h0
    simp only [Matrix.cons_val_zero, sub_zero] at this
    exact this.congr fun j => by ring
  · have l : Tendsto (fun j => h j • Matrix.of fun i l => ∑' k, (A j ^ k) i 0 * (A j ^ k) l 0) atTop
        (𝓝 !![(1 + γ ^ 2) / (2 * γ), -1 / 2; -1 / 2, 1 / (2 * γ)]) := by
      refine lyapunov_limit hpos h0 hA (Q := fun _ => !![1, 0; 0, 0]) (Q₀ := !![1, 0; 0, 0]) tendsto_const_nhds
        (by rw [tr, dt]; linarith) (.of_forall fun j => ?_) ?_ ?_ ?_
      · ext i l; simp [mul_comm]
      · filter_upwards [st] with j hj
        rw [← eA]
        have h1 := tsum_sq hj
        rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]
        congr 1
        nth_rewrite 1 [h1]; abel
      · ext i l; fin_cases i <;> fin_cases l <;> simp
      · have := hγ.ne'
        have dT : (drift γ)ᵀ = !![0, -1; 1, -γ] := by ext i l; fin_cases i <;> fin_cases l <;> rfl
        rw [dT, drift, Matrix.mul_fin_two, Matrix.mul_fin_two]
        ext i l; fin_cases i <;> fin_cases l <;> simp <;> field_simp <;> ring
    have l0 := entry l 0 0
    have := (l0.const_mul 2).sub h0
    have e : 2 * (!![(1 + γ ^ 2) / (2 * γ), -1 / 2; -1 / 2, 1 / (2 * γ)] : Matrix (Fin 2) (Fin 2) ℝ) 0 0 - 0 = (1 + γ ^ 2) / γ := by
      simp; field_simp
    rw [e] at this
    refine this.congr fun j => ?_
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, sq]
    ring

end RTS.LinChainCorr
