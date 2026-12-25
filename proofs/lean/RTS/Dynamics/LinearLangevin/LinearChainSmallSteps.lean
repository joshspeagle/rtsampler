import RTS.Basics.LinearChains.GaussianLinearChain
import RTS.Dynamics.LinearLangevin.LangevinEquation
import RTS.Basics.LinearChains.StableMatrices

/-!
# Small steps of a linear chain (paper: `thm:limit`(ii))

For chains with `A_h = 1 + h G_h` and `G_h → G`: `A_h^n → exp (r G)` when `n h → r`, the solutions of the discrete Lyapunov
equation converge to the solution of `G P + P Gᵀ = -Q`, and the chain is stable for small `h` when `tr G < 0 < det G`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Matrix Finset

set_option linter.unusedSectionVars false

namespace RTS.LinChainLimit

/-! ### Powers -/

theorem pow_sub_le {R : Type*} [NormedRing R] [NormOneClass R] {a b : R} {M : ℝ} (hM : 1 ≤ M) (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) (n : ℕ) :
    ‖a ^ n - b ^ n‖ ≤ n * M ^ n * ‖a - b‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : a ^ (n + 1) - b ^ (n + 1) = a ^ n * (a - b) + (a ^ n - b ^ n) * b := by rw [pow_succ, pow_succ]; noncomm_ring
    have h1 : ‖a ^ n‖ ≤ M ^ n := (norm_pow_le a n).trans (pow_le_pow_left₀ (norm_nonneg _) ha n)
    have hM0 : 0 ≤ M := zero_le_one.trans hM
    calc ‖a ^ (n + 1) - b ^ (n + 1)‖ ≤ ‖a ^ n‖ * ‖a - b‖ + ‖a ^ n - b ^ n‖ * ‖b‖ := by
          rw [e]; exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ M ^ n * ‖a - b‖ + (n * M ^ n * ‖a - b‖) * M := by gcongr
      _ ≤ M ^ (n + 1) * ‖a - b‖ + (n * M ^ n * ‖a - b‖) * M :=
          add_le_add_left (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM (Nat.le_succ n)) (norm_nonneg _)) _
      _ = _ := by push_cast; ring

/-- `A_h^n → exp (r G)` when `(A_h - 1) / h → G` and `n h → r`. -/
theorem pow_limit {R : Type*} [NormedRing R] [NormOneClass R] [NormedAlgebra ℝ R] [CompleteSpace R] {A : ℕ → R} {G : R} {h : ℕ → ℝ} {n : ℕ → ℕ}
    {r : ℝ} (hpos : ∀ j, 0 < h j) (h0 : Tendsto h atTop (𝓝 0)) (hA : Tendsto (fun j => (h j)⁻¹ • (A j - 1)) atTop (𝓝 G))
    (hn : Tendsto (fun j => (n j : ℝ) * h j) atTop (𝓝 r)) : Tendsto (fun j => A j ^ n j) atTop (𝓝 (NormedSpace.exp (r • G))) := by
  letI : NormedAlgebra ℚ R := NormedAlgebra.restrictScalars ℚ ℝ R
  let B : ℕ → R := fun j => NormedSpace.exp (h j • G)
  have hB : Tendsto (fun j => (h j)⁻¹ • (B j - 1)) atTop (𝓝 G) := by
    have d := hasDerivAt_exp_smul_const (𝕂 := ℝ) G (0 : ℝ)
    rw [zero_smul, NormedSpace.exp_zero, one_mul, hasDerivAt_iff_tendsto_slope_zero] at d
    have hh : Tendsto h atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr ⟨h0, .of_forall fun j => (hpos j).ne'⟩
    refine (d.comp hh).congr fun j => ?_
    simp [B, Function.comp]
  have pB : ∀ j, B j ^ n j = NormedSpace.exp (((n j : ℝ) * h j) • G) := fun j => by
    simp only [B]
    rw [← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  have lB : Tendsto (fun j => B j ^ n j) atTop (𝓝 (NormedSpace.exp (r • G))) := by
    simp only [pB]
    exact (NormedSpace.exp_continuous.tendsto _).comp (hn.smul_const G)
  -- both norms are at most `exp (h K)`
  let K : ℝ := ‖G‖ + 1
  have bd : ∀ {X : ℕ → R}, Tendsto (fun j => (h j)⁻¹ • (X j - 1)) atTop (𝓝 G) → ∀ᶠ j in atTop, ‖X j‖ ≤ Real.exp (h j * K) := fun {X} hX => by
    filter_upwards [hX.norm.eventually_lt_const (show ‖G‖ < K by simp [K])] with j hj
    have hp := hpos j
    have e : X j = 1 + h j • ((h j)⁻¹ • (X j - 1)) := by rw [smul_smul, mul_inv_cancel₀ hp.ne', one_smul]; abel
    calc ‖X j‖ ≤ ‖(1 : R)‖ + ‖h j • ((h j)⁻¹ • (X j - 1))‖ := by conv_lhs => rw [e]
                                                                 exact norm_add_le _ _
      _ ≤ 1 + h j * K := by rw [norm_one, norm_smul, Real.norm_of_nonneg hp.le]; gcongr
      _ ≤ Real.exp (h j * K) := by linarith [Real.add_one_le_exp (h j * K)]
  have diff : Tendsto (fun j => A j ^ n j - B j ^ n j) atTop (𝓝 0) := by
    have l1 : Tendsto (fun j => ‖(h j)⁻¹ • (A j - 1) - (h j)⁻¹ • (B j - 1)‖) atTop (𝓝 0) := by simpa using (hA.sub hB).norm
    have l2 : Tendsto (fun j => ((n j : ℝ) * h j) * Real.exp (((n j : ℝ) * h j) * K) * ‖(h j)⁻¹ • (A j - 1) - (h j)⁻¹ • (B j - 1)‖) atTop
        (𝓝 (r * Real.exp (r * K) * 0)) := (hn.mul (Real.continuous_exp.tendsto _ |>.comp (hn.mul_const K))).mul l1
    rw [mul_zero] at l2
    refine squeeze_zero_norm' ?_ l2
    filter_upwards [bd hA, bd hB] with j a1 a2
    have hp := hpos j
    have K0 : 0 ≤ K := by positivity
    have e : A j - B j = h j • ((h j)⁻¹ • (A j - 1) - (h j)⁻¹ • (B j - 1)) := by
      rw [← smul_sub, smul_smul, mul_inv_cancel₀ hp.ne', one_smul]; abel
    refine (pow_sub_le (Real.one_le_exp (by positivity)) a1 a2 (n j)).trans (le_of_eq ?_)
    conv_lhs => rw [e, norm_smul, Real.norm_of_nonneg hp.le, ← Real.exp_nat_mul]
    ring_nf
  simpa using diff.add lB

/-! ### Linear systems and the Lyapunov equation -/

theorem solve_limit {n : Type*} [Fintype n] [DecidableEq n] {M : ℕ → Matrix n n ℝ} {M₀ : Matrix n n ℝ} (hM : Tendsto M atTop (𝓝 M₀))
    (h0 : M₀.det ≠ 0) {x y : ℕ → n → ℝ} {x₀ y₀ : n → ℝ} (hy : Tendsto y atTop (𝓝 y₀)) (he : ∀ᶠ j in atTop, M j *ᵥ x j = y j)
    (hx : M₀ *ᵥ x₀ = y₀) : Tendsto x atTop (𝓝 x₀) := by
  have inv : ∀ {N : Matrix n n ℝ} {u v : n → ℝ}, N.det ≠ 0 → N *ᵥ u = v → (N.det)⁻¹ • (N.adjugate *ᵥ v) = u := fun {N u v} hN h => by
    rw [← h, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ hN, one_smul]
  have dt : Tendsto (fun j => (M j).det) atTop (𝓝 M₀.det) := ((continuous_id.matrix_det).tendsto M₀).comp hM
  have ad : Tendsto (fun j => (M j).adjugate) atTop (𝓝 M₀.adjugate) := ((continuous_id.matrix_adjugate).tendsto M₀).comp hM
  have l : Tendsto (fun j => ((M j).det)⁻¹ • ((M j).adjugate *ᵥ y j)) atTop (𝓝 ((M₀.det)⁻¹ • (M₀.adjugate *ᵥ y₀))) := by
    refine (dt.inv₀ h0).smul (tendsto_pi_nhds.mpr fun i => ?_)
    have en : ∀ k, Tendsto (fun j => (M j).adjugate i k) atTop (𝓝 (M₀.adjugate i k)) := fun k =>
      tendsto_pi_nhds.mp (tendsto_pi_nhds.mp ad i) k
    exact tendsto_finsetSum _ fun k _ => (en k).mul (tendsto_pi_nhds.mp hy k)
  rw [inv h0 hx] at l
  refine l.congr' ?_
  filter_upwards [he, dt.eventually_ne h0] with j h1 h2 using inv h2 h1

/-- A symmetric matrix from its three entries. -/
def sym (a b c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![a, b; b, c]

/-- Matrix of `P ↦ G P + P Gᵀ + h G P Gᵀ` on the entries of a symmetric `P`, for `G = !![p, q; r, s]`. -/
def opE (h p q r s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![2 * p + h * p ^ 2, 2 * q + h * (2 * p * q), h * q ^ 2;
     r + h * (p * r), p + s + h * (p * s + q * r), q + h * (q * s);
     h * r ^ 2, 2 * r + h * (2 * r * s), 2 * s + h * s ^ 2]

def op (h : ℝ) (G : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 3) (Fin 3) ℝ := opE h (G 0 0) (G 0 1) (G 1 0) (G 1 1)

theorem op_det (G : Matrix (Fin 2) (Fin 2) ℝ) : (op 0 G).det = 4 * G.trace * G.det := by
  rw [Matrix.det_fin_three, Matrix.trace_fin_two, Matrix.det_fin_two]; simp [op, opE]; ring

theorem op_apply (h : ℝ) (G : Matrix (Fin 2) (Fin 2) ℝ) (a b c : ℝ) :
    op h G *ᵥ ![a, b, c] = ![(G * sym a b c + sym a b c * Gᵀ + h • (G * sym a b c * Gᵀ)) 0 0,
      (G * sym a b c + sym a b c * Gᵀ + h • (G * sym a b c * Gᵀ)) 0 1, (G * sym a b c + sym a b c * Gᵀ + h • (G * sym a b c * Gᵀ)) 1 1] := by
  funext i
  fin_cases i <;> simp [op, opE, sym, Matrix.mulVec, Matrix.vecMul, dotProduct, Fin.sum_univ_three, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem opE_continuous : Continuous fun v : ℝ × ℝ × ℝ × ℝ × ℝ => opE v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2 := by
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [opE] <;> fun_prop

attribute [local irreducible] opE

theorem entry {G : ℕ → Matrix (Fin 2) (Fin 2) ℝ} {G₀ : Matrix (Fin 2) (Fin 2) ℝ} (hG : Tendsto G atTop (𝓝 G₀)) (a b : Fin 2) :
    Tendsto (fun j => G j a b) atTop (𝓝 (G₀ a b)) := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hG a) b

theorem op_tendsto {G : ℕ → Matrix (Fin 2) (Fin 2) ℝ} {G₀ : Matrix (Fin 2) (Fin 2) ℝ} {h : ℕ → ℝ} (h0 : Tendsto h atTop (𝓝 0))
    (hG : Tendsto G atTop (𝓝 G₀)) : Tendsto (fun j => op (h j) (G j)) atTop (𝓝 (op 0 G₀)) :=
  (opE_continuous.tendsto (0, G₀ 0 0, G₀ 0 1, G₀ 1 0, G₀ 1 1)).comp
    (h0.prodMk_nhds ((entry hG 0 0).prodMk_nhds ((entry hG 0 1).prodMk_nhds ((entry hG 1 0).prodMk_nhds (entry hG 1 1)))))

theorem sym_eq {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : Pᵀ = P) : P = sym (P 0 0) (P 0 1) (P 1 1) := by
  have h : P 1 0 = P 0 1 := congrFun (congrFun hP 0) 1
  ext i j; fin_cases i <;> fin_cases j <;> simp [sym, h]

/-- **Limit of the discrete Lyapunov equation** `P_h - A_h P_h A_hᵀ = h Q_h` with `A_h = 1 + h G_h`. -/
theorem lyapunov_limit {G P Q : ℕ → Matrix (Fin 2) (Fin 2) ℝ} {G₀ P₀ Q₀ : Matrix (Fin 2) (Fin 2) ℝ} {h : ℕ → ℝ} (hpos : ∀ j, 0 < h j)
    (h0 : Tendsto h atTop (𝓝 0)) (hG : Tendsto G atTop (𝓝 G₀)) (hQ : Tendsto Q atTop (𝓝 Q₀)) (hd : G₀.trace * G₀.det ≠ 0)
    (hs : ∀ᶠ j in atTop, (P j)ᵀ = P j) (he : ∀ᶠ j in atTop, P j - (1 + h j • G j) * P j * (1 + h j • G j)ᵀ = h j • Q j)
    (hs0 : P₀ᵀ = P₀) (he0 : G₀ * P₀ + P₀ * G₀ᵀ = -Q₀) : Tendsto P atTop (𝓝 P₀) := by
  have hdet : (op 0 G₀).det ≠ 0 := by
    rw [op_det, mul_assoc]; exact mul_ne_zero four_ne_zero hd
  have key : Tendsto (fun j => ![P j 0 0, P j 0 1, P j 1 1]) atTop (𝓝 ![P₀ 0 0, P₀ 0 1, P₀ 1 1]) := by
    refine solve_limit (op_tendsto h0 hG) hdet (y := fun j => ![-(Q j) 0 0, -(Q j) 0 1, -(Q j) 1 1]) (y₀ := ![-Q₀ 0 0, -Q₀ 0 1, -Q₀ 1 1]) ?_ ?_ ?_
    · refine tendsto_pi_nhds.mpr fun i => ?_
      fin_cases i
      · exact (entry hQ 0 0).neg
      · exact (entry hQ 0 1).neg
      · exact (entry hQ 1 1).neg
    · filter_upwards [hs, he] with j h1 h2
      rw [op_apply, ← sym_eq h1]
      have h3 : G j * P j + P j * (G j)ᵀ + h j • (G j * P j * (G j)ᵀ) = -(Q j) := by
        have hp := (hpos j).ne'
        have e : (1 + h j • G j) * P j * (1 + h j • G j)ᵀ = P j + h j • (G j * P j + P j * (G j)ᵀ + h j • (G j * P j * (G j)ᵀ)) := by
          rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul]
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_add]
          abel
        rw [e, sub_add_cancel_left, ← smul_neg] at h2
        have := smul_right_injective _ hp h2
        rw [← this, neg_neg]
      rw [h3]; simp
    · rw [op_apply, ← sym_eq hs0, zero_smul, add_zero, he0]; simp
  have e1 : Tendsto (fun j => P j 0 0) atTop (𝓝 (P₀ 0 0)) := by simpa using tendsto_pi_nhds.mp key 0
  have e2 : Tendsto (fun j => P j 0 1) atTop (𝓝 (P₀ 0 1)) := by simpa using tendsto_pi_nhds.mp key 1
  have e3 : Tendsto (fun j => P j 1 1) atTop (𝓝 (P₀ 1 1)) := by simpa using tendsto_pi_nhds.mp key 2
  have t0 : P₀ 1 0 = P₀ 0 1 := congrFun (congrFun hs0 0) 1
  refine tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => ?_
  fin_cases a <;> fin_cases b
  · exact e1
  · exact e2
  · change Tendsto (fun j => P j 1 0) atTop (𝓝 (P₀ 1 0))
    rw [t0]; refine e2.congr' ?_
    filter_upwards [hs] with j hj
    exact (congrFun (congrFun hj 0) 1).symm
  · exact e3

/-! ### Stability -/

/-- Both roots of `z² - t z + d` lie in the open unit disk when `|t| < 1 + d` and `d < 1`. -/
theorem jury {t d : ℝ} (h1 : |t| < 1 + d) (h2 : d < 1) {z : ℂ} (hz : z ^ 2 - (t : ℂ) * z + (d : ℂ) = 0) : ‖z‖ < 1 := by
  obtain ⟨a, b⟩ := abs_lt.mp h1
  have e1 := congrArg Complex.re hz
  have e2 := congrArg Complex.im hz
  simp [sq] at e1 e2
  rw [← sq_lt_one_iff₀ (norm_nonneg z), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have h3 : z.im * (2 * z.re - t) = 0 := by linarith
  rcases mul_eq_zero.mp h3 with h | h
  · rw [h] at e1 ⊢
    by_contra hc
    push Not at hc
    have hx : 1 ≤ z.re ^ 2 := by nlinarith
    rcases le_total 0 z.re with hr | hr
    · have : 1 ≤ z.re := by nlinarith
      nlinarith [mul_nonneg (sub_nonneg.mpr this) hr]
    · have : z.re ≤ -1 := by nlinarith
      nlinarith [mul_nonneg (neg_nonneg.mpr hr) (sub_nonneg.mpr this)]
  · have : t = 2 * z.re := by linarith
    rw [this] at e1
    linarith

/-- For small steps `1 + h G_h` is stable when `tr G < 0 < det G`. -/
theorem stable {G : ℕ → Matrix (Fin 2) (Fin 2) ℝ} {G₀ : Matrix (Fin 2) (Fin 2) ℝ} {h : ℕ → ℝ} (hpos : ∀ j, 0 < h j)
    (h0 : Tendsto h atTop (𝓝 0)) (hG : Tendsto G atTop (𝓝 G₀)) (ht : G₀.trace < 0) (hd : 0 < G₀.det) :
    ∀ᶠ j in atTop, ∀ z ∈ spectrum ℂ ((1 + h j • G j).map ((↑) : ℝ → ℂ)), ‖z‖ < 1 := by
  have lt : Tendsto (fun j => (G j).trace) atTop (𝓝 G₀.trace) := by
    simp only [Matrix.trace_fin_two]; exact (entry hG 0 0).add (entry hG 1 1)
  have ld : Tendsto (fun j => (G j).det) atTop (𝓝 G₀.det) := by
    simp only [Matrix.det_fin_two]; exact ((entry hG 0 0).mul (entry hG 1 1)).sub ((entry hG 0 1).mul (entry hG 1 0))
  have l1 : Tendsto (fun j => (G j).trace + h j * (G j).det) atTop (𝓝 (G₀.trace + 0 * G₀.det)) := lt.add (h0.mul ld)
  have l2 : Tendsto (fun j => 4 + 2 * h j * (G j).trace + h j ^ 2 * (G j).det) atTop (𝓝 (4 + 2 * 0 * G₀.trace + 0 ^ 2 * G₀.det)) :=
    ((h0.const_mul 2).mul lt |>.const_add 4).add ((h0.pow 2).mul ld)
  filter_upwards [l1.eventually_lt_const (show G₀.trace + 0 * G₀.det < 0 by simpa using ht), ld.eventually_const_lt hd,
    l2.eventually_const_lt (show (0 : ℝ) < 4 + 2 * 0 * G₀.trace + 0 ^ 2 * G₀.det by norm_num)] with j a1 a2 a3 z hz
  have hp := hpos j
  have et : (1 + h j • G j).trace = 2 + h j * (G j).trace := by
    simp [Matrix.trace_fin_two]; try ring
  have ed : (1 + h j • G j).det = 1 + h j * (G j).trace + h j ^ 2 * (G j).det := by
    simp [Matrix.det_fin_two, Matrix.trace_fin_two]; ring
  rw [LinearLaw.spectrum_two, et, ed] at hz
  refine jury (abs_lt.mpr ⟨by linarith, ?_⟩) ?_ hz
  · have : 0 < h j ^ 2 * (G j).det := by positivity
    linarith
  · have := mul_neg_of_pos_of_neg hp a1
    nlinarith

/-! ### The stationary covariance -/

variable {d m : ℕ}

theorem pow_entry {A : Matrix (Fin d) (Fin d) ℝ} (hA : ∀ z ∈ spectrum ℂ (A.map ((↑) : ℝ → ℂ)), ‖z‖ < 1) (i j : Fin d) :
    Tendsto (fun k => (A ^ k) i j) atTop (𝓝 0) := by
  have h := tendsto_pi_nhds.mp (LinearLaw.act_tendsto (E := ℝ) hA (Pi.single j 1)) i
  refine h.congr fun k => ?_
  rw [LinearLaw.act_pow, LinearLaw.act_apply]
  simp [Pi.single_apply]

theorem conj_tendsto {A : Matrix (Fin d) (Fin d) ℝ} (hA : ∀ z ∈ spectrum ℂ (A.map ((↑) : ℝ → ℂ)), ‖z‖ < 1) (S : Matrix (Fin d) (Fin d) ℝ)
    (i j : Fin d) : Tendsto (fun k : ℕ => (A ^ k * S * (A ^ k)ᵀ) i j) atTop (𝓝 0) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  have h := tendsto_finsetSum univ fun q (_ : q ∈ univ) =>
    (tendsto_finsetSum univ fun p (_ : p ∈ univ) => (pow_entry hA i p).mul_const (S p q)).mul (pow_entry hA j q)
  simpa using h

/-- A stable chain has a stationary normal law. -/
theorem exists_stationary {A : Matrix (Fin d) (Fin d) ℝ} (hA : ∀ z ∈ spectrum ℂ (A.map ((↑) : ℝ → ℂ)), ‖z‖ < 1)
    (b : Matrix (Fin d) (Fin m) ℝ) : ∃ (r : ℕ) (c : Matrix (Fin d) (Fin r) ℝ), A * (c * cᵀ) * Aᵀ + b * bᵀ = c * cᵀ := by
  let Φ : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    { toFun := fun S => S - A * S * Aᵀ
      map_add' := fun S T => by simp only [Matrix.mul_add, Matrix.add_mul]; abel
      map_smul' := fun a S => by simp [smul_sub] }
  have inj0 : ∀ S, Φ S = 0 → S = 0 := fun S h => by
    have h1 : S = A * S * Aᵀ := sub_eq_zero.mp h
    have h2 : ∀ k : ℕ, S = A ^ k * S * (A ^ k)ᵀ := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        conv_lhs => rw [ih, h1]
        rw [pow_succ, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    ext i j
    have h3 : Tendsto (fun _ : ℕ => S i j) atTop (𝓝 0) := (conj_tendsto hA S i j).congr fun k => (congrFun (congrFun (h2 k) i) j).symm
    exact tendsto_nhds_unique tendsto_const_nhds h3
  have inj : Function.Injective Φ := (injective_iff_map_eq_zero Φ).mpr inj0
  obtain ⟨S, hS⟩ := LinearMap.injective_iff_surjective.mp inj (b * bᵀ)
  have hS' : A * S * Aᵀ + b * bᵀ = S := by rw [← hS]; simp [Φ]
  have sy : Sᵀ = S := by
    refine inj ?_
    rw [hS]
    have : Φ Sᵀ = (Φ S)ᵀ := by simp [Φ, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [this, hS, Matrix.transpose_mul, Matrix.transpose_transpose]
  have psd : S.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, sy]
    · have e : ∀ M : Matrix (Fin d) (Fin d) ℝ, star x ⬝ᵥ M *ᵥ x = ∑ i, ∑ j, x i * x j * M i j := fun M => by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, mul_sum]
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
      have l : Tendsto (fun k : ℕ => ∑ i, ∑ j, x i * x j * (A ^ k * S * (A ^ k)ᵀ) i j) atTop (𝓝 0) := by
        have h := tendsto_finsetSum univ fun i (_ : i ∈ univ) => tendsto_finsetSum univ fun j (_ : j ∈ univ) =>
          (conj_tendsto hA S i j).const_mul (x i * x j)
        simpa using h
      refine le_of_tendsto' l fun k => ?_
      have h1 := LinChain.telescope A b hS' k k
      have h2 : LinChain.K A S k k = S := by simp [LinChain.K]
      rw [h2, min_self] at h1
      have h3 : ∑ i, ∑ j, x i * x j * (S - A ^ k * S * (A ^ k)ᵀ) i j = ∑ j ∈ range k, ∑ a, (∑ i, x i * (A ^ (k - 1 - j) * b) i a) ^ 2 := by
        rw [← h1, LinChain.bil_sum]
        refine sum_congr rfl fun j _ => ?_
        rw [← LinChain.bil]
        exact sum_congr rfl fun a _ => (sq _).symm
      have h4 : 0 ≤ ∑ i, ∑ j, x i * x j * (S - A ^ k * S * (A ^ k)ᵀ) i j := by rw [h3]; positivity
      rw [e]
      have h5 : ∑ i, ∑ j, x i * x j * (S - A ^ k * S * (A ^ k)ᵀ) i j =
          ∑ i, ∑ j, x i * x j * S i j - ∑ i, ∑ j, x i * x j * (A ^ k * S * (A ^ k)ᵀ) i j := by
        simp only [Matrix.sub_apply, mul_sub, sum_sub_distrib]
      linarith
  obtain ⟨r, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp psd
  refine ⟨r, Matrix.of fun i k => v k i, ?_⟩
  have : (Matrix.of fun i k => v k i) * (Matrix.of fun i k => v k i)ᵀ = S := by
    rw [hv]; ext i j; simp [Matrix.mul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]
  rw [this, hS']

end RTS.LinChainLimit
