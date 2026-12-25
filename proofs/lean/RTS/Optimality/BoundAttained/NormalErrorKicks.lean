import RTS.Optimality.BoundAttained.NormalErrorDamping
import RTS.Directional.MiniBatchBias.MiniBatchTheorem
import RTS.Directional.MiniBatchBias.LogisticRegressionBias

/-!
# The kicks of the algorithm with normal errors (paper: `thm:optimal`)

The errors of single data have the size `c / e` with `c² = 4 |J| γn`, for the step `h = e ^ 2` and a batch of two halves of the size `|J|`. With the midpoint `y` of the
step, the even part of the kick is the score at `y` and the damping, and the odd part is the mean error of the batch and the refresh.
* `ev_le`, `od_le`, `ev_mean`, `od_cov`: the size of both parts, the mean of the even part, and the covariance of the odd part.
* `split`: the even and the odd part of the kick have the size, the mean and the covariance that `LamNormMom` asks for. The covariance of the errors is
  `2 e² γn S(y)`, and that of the refresh is `2 e² γr`.
* `kicks`: the kicks satisfy all conditions of `KickM` with the friction matrix `γr + γn S`.
* `kicks_example`: the hypotheses hold for a standard Gaussian target with errors of constant covariance.

The modules in their order: `LamNormCut` (the kick as a function of the errors, bounds for the damping), `LamNormLaw` (the law of the errors: symmetry, covariances,
exponential moments), `LamNormMom` (moments of a kick from its even and its odd part), `LamNormMean` (the mean of the damping), and this one. `LamRun` shows that a run
of the algorithm is a Markov chain with these kicks. `LamGo` derives the conditions of the averages theorem from `KickM`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal ContDiff

namespace RTS.LamNorm

open LamDefs LamNormCut LamNormLaw LamNormMom LamNormMean CutSharp
open ChainStep (mid)
open AlgoTwo (avg)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {J : Type*} [Fintype J]

/-! ### The split -/

theorem split_mono {u n : ((J → E) × (J → E)) × E → E} {e N R R' : ℝ} {m : E} {M : E →L[ℝ] E} (H : Split u n e N R m M) (h : R ≤ R')
    (e0 : 0 < e) (N1 : 1 ≤ N) : Split u n e N R' m M :=
  ⟨H.mu, H.mn, H.even, H.odd, fun w => (H.u1 w).trans (mul_le_mul_of_nonneg_right h (by positivity)),
    fun w => (H.u2 w).trans (mul_le_mul_of_nonneg_right h (by positivity)), fun w => (H.n1 w).trans (mul_le_mul_of_nonneg_right h (by positivity)),
    H.mean.trans (by gcongr), fun a b => (H.cov a b).trans (by gcongr)⟩

/-- **The even part of the kick**: the score `m₀` at the midpoint and the damping of the velocity `v`, both after the refresh. -/
noncomputable def ev (γ κ c e : ℝ) (m₀ v : E) (B : E →L[ℝ] E) (w : ((J → E) × (J → E)) × E) : E :=
  exp (-γ * e ^ 2) • (e ^ 2 • m₀ - dmp κ ((e * c) ^ 2) B w.1 v) + (exp (-γ * e ^ 2) - 1) • v

/-- **The odd part of the kick**: the mean error of the batch and the refresh. -/
noncomputable def od (γ c e : ℝ) (B : E →L[ℝ] E) (w : ((J → E) × (J → E)) × E) : E :=
  ((exp (-γ * e ^ 2) * (e * c / 2)) • B) (avg w.1.1 + avg w.1.2) + √(1 - exp (-2 * γ * e ^ 2)) • w.2

/-- The constant of all bounds. -/
noncomputable def RR (J E : Type*) [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (γ γn κ c Cs Ca : ℝ) : ℝ :=
  (Cs + (1 + κ) * Ca ^ 2 * c ^ 2 + γ) + (Cs + (κ + κ ^ 2 / 16) / 2 + γ) + (c * Ca + 1 + 2 * γ) +
    (γ * Cs + (1 / κ + 1) * (8 * Ca ^ 4) * c ^ 4 * Q3 J E + γ * γn * Ca ^ 2 + γ ^ 2) + (4 * γ * γn * Ca ^ 2 + 4 * γ ^ 2)

section at_state

variable {γ γn κ c e N Cs Ca : ℝ} {m₀ v : E} {B M : E →L[ℝ] E}

theorem ref_one (γ0 : 0 ≤ γ) : exp (-γ * e ^ 2) ≤ 1 := by
  rw [neg_mul]; exact exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

theorem ref_le (γ0 : 0 ≤ γ) (e0 : 0 < e) : √(1 - exp (-2 * γ * e ^ 2)) ≤ (1 + 2 * γ) * e := by
  refine sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have h := add_one_le_exp (-2 * γ * e ^ 2)
  have h1 : 0 ≤ (1 + 2 * γ + 4 * γ ^ 2) * e ^ 2 := by positivity
  linarith

/-- The size of the even part. -/
theorem ev_le (γ0 : 0 ≤ γ) (Cs0 : 0 ≤ Cs) (e0 : 0 < e) (N1 : 1 ≤ N) (hm : ‖m₀‖ ≤ Cs * N) (hv : ‖v‖ ≤ N) (w : ((J → E) × (J → E)) × E) :
    ‖ev γ κ c e m₀ v B w‖ ≤ e ^ 2 * (Cs * N) + ‖dmp κ ((e * c) ^ 2) B w.1‖ * N + γ * e ^ 2 * N := by
  have a0 := exp_pos (-γ * e ^ 2)
  have a1 : exp (-γ * e ^ 2) ≤ 1 := ref_one γ0
  have a2 : |exp (-γ * e ^ 2) - 1| ≤ γ * e ^ 2 := by rw [neg_mul]; exact exp_one (by positivity)
  have h1 : ‖e ^ 2 • m₀ - dmp κ ((e * c) ^ 2) B w.1 v‖ ≤ e ^ 2 * (Cs * N) + ‖dmp κ ((e * c) ^ 2) B w.1‖ * N := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ (((dmp κ ((e * c) ^ 2) B w.1).le_opNorm v).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _))))
    rw [norm_smul, norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hm (by positivity)
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, norm_of_nonneg a0.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) a1).trans h1
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul a2 hv (norm_nonneg _) (by positivity)

/-- The size of the odd part. -/
theorem od_le [Nonempty J] (γ0 : 0 ≤ γ) (c0 : 0 ≤ c) (e0 : 0 < e) (hB : ‖B‖ ≤ Ca) (w : ((J → E) × (J → E)) × E) :
    ‖od γ c e B w‖ ≤ (c * Ca + 1 + 2 * γ) * (e * ‖w‖) := by
  have a0 := exp_pos (-γ * e ^ 2)
  have a1 : exp (-γ * e ^ 2) ≤ 1 := ref_one γ0
  have h1 : ‖avg w.1.1 + avg w.1.2‖ ≤ 2 * ‖w‖ := by
    have := (avg_le w.1.1).trans ((norm_fst_le w.1).trans (norm_fst_le w))
    have := (avg_le w.1.2).trans ((norm_snd_le w.1).trans (norm_fst_le w))
    linarith [norm_add_le (avg w.1.1) (avg w.1.2)]
  have h2 : ‖B (avg w.1.1 + avg w.1.2)‖ ≤ Ca * (2 * ‖w‖) :=
    (B.le_opNorm _).trans (mul_le_mul hB h1 (norm_nonneg _) ((norm_nonneg _).trans hB))
  have h3 : exp (-γ * e ^ 2) * (e * c / 2) ≤ e * c / 2 := mul_le_of_le_one_left (by positivity) a1
  refine (norm_add_le _ _).trans ?_
  rw [_root_.smul_apply, norm_smul, norm_smul, norm_of_nonneg (by positivity), norm_of_nonneg (sqrt_nonneg _)]
  have h4 := mul_le_mul h3 h2 (norm_nonneg _) (by positivity)
  have h5 := mul_le_mul (ref_le γ0 e0) (norm_snd_le w) (norm_nonneg _) (by positivity)
  linarith

/-- **The mean of the even part** is `e² (m₀ - γ v - γn M v)` up to `O(e⁴)`. -/
theorem ev_mean (hN : 2 ≤ Fintype.card J) (κ0 : 0 < κ) (γ0 : 0 ≤ γ) (γn0 : 0 ≤ γn) (hc : c ^ 2 = 4 * Fintype.card J * γn) (Cs0 : 0 ≤ Cs)
    (e0 : 0 < e) (N1 : 1 ≤ N) (hm : ‖m₀‖ ≤ Cs * N) (hv : ‖v‖ ≤ N) (hB : ‖B‖ ≤ Ca)
    (hM : ∀ a, B (ContinuousLinearMap.adjoint B a) = M a) (Mn : ‖M‖ ≤ Ca ^ 2) :
    ‖∫ w, ev γ κ c e m₀ v B w ∂noise J E - e ^ 2 • (m₀ - (γ • ContinuousLinearMap.id ℝ E + γn • M) v)‖ ≤
      (γ * Cs + (1 / κ + 1) * (8 * Ca ^ 4) * c ^ 4 * Q3 J E + γ * γn * Ca ^ 2 + γ ^ 2) * e ^ 4 * N := by
  have h2 : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hN
  have a0 := exp_pos (-γ * e ^ 2)
  have a1 : exp (-γ * e ^ 2) ≤ 1 := ref_one γ0
  have a2 : |exp (-γ * e ^ 2) - 1| ≤ γ * e ^ 2 := by rw [neg_mul]; exact exp_one (by positivity)
  have a3 : |exp (-γ * e ^ 2) - 1 + γ * e ^ 2| ≤ (γ * e ^ 2) ^ 2 := by rw [neg_mul]; exact exp_two (by positivity)
  have Q0 : 0 ≤ Q3 J E := Q3_nonneg
  have i := dmp_int (B := B) hN κ0 (sq_nonneg (e * c)) v
  have k := dmp_mean (B := B) hN κ0 (sq_nonneg (e * c)) v
  have r : (e * c) ^ 2 / (4 * Fintype.card J) = e ^ 2 * γn := by rw [mul_pow, hc]; field_simp
  rw [r, hM] at k
  obtain ⟨a, ha⟩ : ∃ a, a = exp (-γ * e ^ 2) := ⟨_, rfl⟩
  obtain ⟨I, hI⟩ : ∃ I, I = ∫ w, dmp κ ((e * c) ^ 2) B w.1 v ∂noise J E := ⟨_, rfl⟩
  have m : ∫ w, ev γ κ c e m₀ v B w ∂noise J E = a • (e ^ 2 • m₀ - I) + (a - 1) • v := by
    have i1 : Integrable (fun w : ((J → E) × (J → E)) × E => exp (-γ * e ^ 2) • (e ^ 2 • m₀ - dmp κ ((e * c) ^ 2) B w.1 v)) (noise J E) :=
      ((integrable_const _).sub i).smul _
    unfold ev
    rw [integral_add i1 (integrable_const _), integral_smul, integral_sub (integrable_const _) i,
      integral_const, integral_const, probReal_univ, one_smul, one_smul, hI, ha]
  have g : ∫ w, ev γ κ c e m₀ v B w ∂noise J E - e ^ 2 • (m₀ - (γ • ContinuousLinearMap.id ℝ E + γn • M) v) =
      ((a - 1) * e ^ 2) • m₀ - a • (I - (e ^ 2 * γn) • M v) - ((a - 1) * (e ^ 2 * γn)) • M v + (a - 1 + γ * e ^ 2) • v := by
    rw [m, _root_.add_apply, _root_.smul_apply, _root_.smul_apply, ContinuousLinearMap.id_apply]
    module
  rw [← hI] at k
  rw [← ha] at a0 a1 a2 a3
  have b1 : ‖((a - 1) * e ^ 2) • m₀‖ ≤ γ * e ^ 2 * e ^ 2 * (Cs * N) := by
    rw [norm_smul, norm_mul, Real.norm_eq_abs, norm_of_nonneg (sq_nonneg e)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right a2 (by positivity)) hm (norm_nonneg _) (by positivity)
  have b2 : ‖a • (I - (e ^ 2 * γn) • M v)‖ ≤ (1 / κ + 1) * (8 * Ca ^ 4) * ((e * c) ^ 2) ^ 2 * N * Q3 J E := by
    rw [norm_smul, norm_of_nonneg a0.le]
    refine (mul_le_of_le_one_left (norm_nonneg _) a1).trans (k.trans ?_)
    gcongr
  have b3 : ‖((a - 1) * (e ^ 2 * γn)) • M v‖ ≤ γ * e ^ 2 * (e ^ 2 * γn) * (Ca ^ 2 * N) := by
    rw [norm_smul, norm_mul, Real.norm_eq_abs, norm_of_nonneg (by positivity : 0 ≤ e ^ 2 * γn)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right a2 (by positivity)) ((M.le_opNorm v).trans (mul_le_mul Mn hv (norm_nonneg _) (by positivity)))
      (norm_nonneg _) (by positivity)
  have b4 : ‖(a - 1 + γ * e ^ 2) • v‖ ≤ (γ * e ^ 2) ^ 2 * N := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul a3 hv (norm_nonneg _) (by positivity)
  rw [g]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add b1 b2)) b3)) b4).trans
    (le_of_eq (by ring)))

/-- **The covariance of the odd part** is `2 e² (γ + γn M)` up to `O(e⁴)`. -/
theorem od_cov (hN : 2 ≤ Fintype.card J) (γ0 : 0 ≤ γ) (γn0 : 0 ≤ γn) (hc : c ^ 2 = 4 * Fintype.card J * γn)
    (hM : ∀ a, B (ContinuousLinearMap.adjoint B a) = M a) (Mn : ‖M‖ ≤ Ca ^ 2) (a b : E) :
    |∫ w, ⟪od γ c e B w, a⟫ * ⟪od γ c e B w, b⟫ ∂noise J E - 2 * e ^ 2 * ⟪a, (γ • ContinuousLinearMap.id ℝ E + γn • M) b⟫| ≤
      (4 * γ * γn * Ca ^ 2 + 4 * γ ^ 2) * e ^ 4 * (‖a‖ * ‖b‖) := by
  haveI : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  have h2 : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hN
  obtain ⟨k, hk⟩ : ∃ k, k = exp (-γ * e ^ 2) * (e * c / 2) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = exp (-(2 * γ * e ^ 2)) := ⟨_, rfl⟩
  have x0 : 0 ≤ 2 * γ * e ^ 2 := by positivity
  have g1 : |g - 1| ≤ 2 * γ * e ^ 2 := by rw [hg]; exact exp_one x0
  have g2 : |g - 1 + 2 * γ * e ^ 2| ≤ (2 * γ * e ^ 2) ^ 2 := by rw [hg]; exact exp_two x0
  have g3 : g ≤ 1 := by rw [hg]; exact exp_le_one_iff.mpr (by linarith)
  have g4 : exp (-2 * γ * e ^ 2) = g := by rw [hg]; congr 1; ring
  have k2 : 2 / Fintype.card J * k ^ 2 = 2 * γn * e ^ 2 * g := by
    have h : exp (-γ * e ^ 2) ^ 2 = g := by rw [hg, sq, ← exp_add]; congr 1; ring
    rw [hk, mul_pow, h, div_pow, mul_pow, hc]
    field_simp
    ring
  have ad : ∀ x, ContinuousLinearMap.adjoint (k • B) x = k • ContinuousLinearMap.adjoint B x := fun x => ext_inner_right ℝ fun y => by
    rw [ContinuousLinearMap.adjoint_inner_left, real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left, _root_.smul_apply,
      real_inner_smul_right]
  have e1 : ∫ w, ⟪od γ c e B w, a⟫ * ⟪od γ c e B w, b⟫ ∂noise J E = 2 * γn * e ^ 2 * g * ⟪a, M b⟫ + (1 - g) * ⟪a, b⟫ := by
    unfold od
    rw [← hk, noise_pair, ad, ad, real_inner_smul_left, real_inner_smul_right, ContinuousLinearMap.adjoint_inner_left, hM, g4,
      sq_sqrt (by linarith), ← k2]
    ring
  have e2 : ⟪a, (γ • ContinuousLinearMap.id ℝ E + γn • M) b⟫ = γ * ⟪a, b⟫ + γn * ⟪a, M b⟫ := by
    rw [_root_.add_apply, _root_.smul_apply, _root_.smul_apply, ContinuousLinearMap.id_apply, inner_add_right, real_inner_smul_right,
      real_inner_smul_right]
  have e3 : 2 * γn * e ^ 2 * g * ⟪a, M b⟫ + (1 - g) * ⟪a, b⟫ - 2 * e ^ 2 * (γ * ⟪a, b⟫ + γn * ⟪a, M b⟫) =
      2 * γn * e ^ 2 * (g - 1) * ⟪a, M b⟫ - (g - 1 + 2 * γ * e ^ 2) * ⟪a, b⟫ := by ring
  have n1 : |⟪a, M b⟫| ≤ Ca ^ 2 * (‖a‖ * ‖b‖) := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    have := mul_le_mul_of_nonneg_left ((M.le_opNorm b).trans (mul_le_mul_of_nonneg_right Mn (norm_nonneg _))) (norm_nonneg a)
    linarith
  rw [e1, e2, e3]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul (2 * γn * e ^ 2 * (g - 1)), abs_mul (2 * γn * e ^ 2), abs_mul (g - 1 + 2 * γ * e ^ 2),
    abs_of_nonneg (by positivity : 0 ≤ 2 * γn * e ^ 2)]
  have p1 := mul_le_mul (mul_le_mul_of_nonneg_left g1 (by positivity : 0 ≤ 2 * γn * e ^ 2)) n1 (abs_nonneg _) (by positivity)
  have p2 := mul_le_mul g2 (abs_real_inner_le_norm a b) (abs_nonneg _) (by positivity)
  refine (add_le_add p1 p2).trans (le_of_eq (by ring))

/-- **The split of the kick at one state** with a constant that does not depend on the state, the step, or the target. -/
theorem split_at (hN : 2 ≤ Fintype.card J) (κ0 : 0 < κ) (γ0 : 0 ≤ γ) (γn0 : 0 ≤ γn) (c0 : 0 ≤ c) (hc : c ^ 2 = 4 * Fintype.card J * γn)
    (Cs0 : 0 ≤ Cs) (e0 : 0 < e) (e1 : e ≤ 1) (N1 : 1 ≤ N) (hm : ‖m₀‖ ≤ Cs * N) (hv : ‖v‖ ≤ N) (hB : ‖B‖ ≤ Ca)
    (hM : ∀ a, B (ContinuousLinearMap.adjoint B a) = M a) (Mn : ‖M‖ ≤ Ca ^ 2) :
    Split (J := J) (ev γ κ c e m₀ v B) (od γ c e B) e N (RR J E γ γn κ c Cs Ca) (m₀ - (γ • ContinuousLinearMap.id ℝ E + γn • M) v)
      (γ • ContinuousLinearMap.id ℝ E + γn • M) := by
  haveI : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  have Ca0 : 0 ≤ Ca := (norm_nonneg _).trans hB
  have Q0 : 0 ≤ Q3 J E := Q3_nonneg
  have N0 : 0 ≤ N := by linarith
  have e2 : e ^ 2 ≤ 1 := pow_le_one₀ e0.le e1
  have r1 : 0 ≤ Cs + (1 + κ) * Ca ^ 2 * c ^ 2 + γ := by positivity
  have r2 : 0 ≤ Cs + (κ + κ ^ 2 / 16) / 2 + γ := by positivity
  have r3 : 0 ≤ c * Ca + 1 + 2 * γ := by positivity
  have r4 : 0 ≤ γ * Cs + (1 / κ + 1) * (8 * Ca ^ 4) * c ^ 4 * Q3 J E + γ * γn * Ca ^ 2 + γ ^ 2 := by positivity
  have r5 : 0 ≤ 4 * γ * γn * Ca ^ 2 + 4 * γ ^ 2 := by positivity
  have R0 : ∀ x, x ≤ RR J E γ γn κ c Cs Ca ↔ x ≤ (Cs + (1 + κ) * Ca ^ 2 * c ^ 2 + γ) + (Cs + (κ + κ ^ 2 / 16) / 2 + γ) + (c * Ca + 1 + 2 * γ) +
    (γ * Cs + (1 / κ + 1) * (8 * Ca ^ 4) * c ^ 4 * Q3 J E + γ * γn * Ca ^ 2 + γ ^ 2) + (4 * γ * γn * Ca ^ 2 + 4 * γ ^ 2) := fun x => Iff.rfl
  refine ⟨?_, ?_, fun w => ?_, fun w => ?_, fun w => ?_, fun w => ?_, fun w => ?_, ?_, fun a b => ?_⟩
  · have := dmp_meas (J := J) (κ := κ) (r := (e * c) ^ 2) (B := B) v
    unfold ev; fun_prop
  · unfold od avg; fun_prop
  · simp only [ev, Prod.fst_neg, dmp_neg]
  · simp only [od, Prod.fst_neg, Prod.snd_neg, avg_neg, map_add, map_neg, smul_neg]; abel
  · refine (ev_le γ0 Cs0 e0 N1 hm hv w).trans (le_trans ?_ (mul_le_mul_of_nonneg_right ((R0 _).mpr (by linarith) :
      Cs + (1 + κ) * Ca ^ 2 * c ^ 2 + γ ≤ _) (by positivity)))
    have h1 : ‖dmp κ ((e * c) ^ 2) B w.1‖ ≤ (1 + κ) * Ca ^ 2 * (e * c) ^ 2 * ‖w‖ ^ 2 :=
      (dmp_small (B := B) hN κ0 (sq_nonneg (e * c)) w.1).trans (by have := norm_fst_le w; gcongr)
    have h2 := mul_le_mul_of_nonneg_right h1 N0
    have h3 : 0 ≤ (Cs + γ) * (e ^ 2 * ‖w‖ ^ 2 * N) + (1 + κ) * Ca ^ 2 * c ^ 2 * (e ^ 2 * N) := by positivity
    linarith
  · refine (ev_le γ0 Cs0 e0 N1 hm hv w).trans (le_trans ?_ (mul_le_mul_of_nonneg_right ((R0 _).mpr (by linarith) :
      Cs + (κ + κ ^ 2 / 16) / 2 + γ ≤ _) N0))
    have h1 := mul_le_mul_of_nonneg_right (dmp_cap (B := B) κ0 (sq_nonneg (e * c)) w.1) N0
    have h2 := mul_le_mul_of_nonneg_right e2 (by positivity : 0 ≤ Cs * N)
    have h3 := mul_le_mul_of_nonneg_right e2 (by positivity : 0 ≤ γ * N)
    linarith
  · exact (od_le γ0 c0 e0 hB w).trans (mul_le_mul_of_nonneg_right ((R0 _).mpr (by linarith)) (by positivity))
  · refine (ev_mean hN κ0 γ0 γn0 hc Cs0 e0 N1 hm hv hB hM Mn).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ((R0 _).mpr (by linarith)) (by positivity)) N0
  · refine (od_cov hN γ0 γn0 hc hM Mn a b).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ((R0 _).mpr (by linarith)) (by positivity)) (by positivity)

end at_state

/-! ### The theorem -/

section main

variable {γr γ γn κ : ℝ} {s p : E → E} {S' : ℕ → ℝ} {A S : E → E →L[ℝ] E}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem le_N (z : E × E) : ‖z‖ ≤ √(1 + ‖z‖ ^ 2) := le_sqrt_of_sq_le (by linarith)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem mid_le {e : ℝ} (e0 : 0 < e) (e1 : e ≤ 1) (z : E × E) : ‖mid (e ^ 2) z‖ ≤ 3 / 2 * √(1 + ‖z‖ ^ 2) := by
  have h := le_N z
  have h3 : e ^ 2 ≤ 1 := pow_le_one₀ e0.le e1
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_of_nonneg (by positivity)]
  have h4 : e ^ 2 / 2 * ‖z.2‖ ≤ 1 / 2 * ‖z‖ := mul_le_mul (by linarith) (norm_snd_le z) (norm_nonneg _) (by norm_num)
  linarith [norm_fst_le z]

/-- The score at the midpoint of a step grows at most linearly with the state, uniformly in the target. -/
theorem force_le (hs : ChainBounds.Force s S') (bp : BD p) : ∃ C, 0 ≤ C ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ e : ℝ, 0 < e → e ≤ 1 → ∀ z : E × E,
    ‖s (mid (e ^ 2) z) - t • p (mid (e ^ 2) z)‖ ≤ C * √(1 + ‖z‖ ^ 2) := by
  obtain ⟨Cp, Cp0, hp⟩ := bp.bound
  have L0 : 0 ≤ S' 1 := (norm_nonneg _).trans (hs.bound 1 le_rfl 0)
  refine ⟨‖s 0‖ + 3 / 2 * S' 1 + Cp, by positivity, fun t ht e e0 e1 z => ?_⟩
  have N1 : 1 ≤ √(1 + ‖z‖ ^ 2) := one_le_sqrt.mpr (by nlinarith [norm_nonneg z])
  have h1 := MinibatchTheorem.lip_of hs.smooth (hs.bound 1 le_rfl) (mid (e ^ 2) z) 0
  rw [sub_zero] at h1
  have h2 := mul_le_mul_of_nonneg_left (mid_le e0 e1 z) L0
  have h3 : ‖s (mid (e ^ 2) z)‖ ≤ ‖s 0‖ + ‖s (mid (e ^ 2) z) - s 0‖ := by
    have := norm_add_le (s 0) (s (mid (e ^ 2) z) - s 0)
    rwa [add_sub_cancel] at this
  have h4 : ‖t • p (mid (e ^ 2) z)‖ ≤ Cp := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht).trans (hp _)
  have h5 := mul_le_mul_of_nonneg_left N1 (norm_nonneg (s 0))
  have h6 := mul_le_mul_of_nonneg_left N1 Cp0
  refine (norm_sub_le _ _).trans ?_
  linarith

/-- **The split of the kick with the refresh rate `γ`**, uniformly in `|t| ≤ 1`, in the step and in the state. -/
theorem split {c : ℝ} (γ0 : 0 ≤ γ) (γn0 : 0 ≤ γn) (κ0 : 0 < κ) (c0 : 0 ≤ c) (hc : c ^ 2 = 4 * Fintype.card J * γn) (hN : 2 ≤ Fintype.card J)
    (hs : ChainBounds.Force s S') (bp : BD p) (bA : BD A) (hA : ∀ x a, A x (ContinuousLinearMap.adjoint (A x) a) = S x a) :
    ∃ R, 0 ≤ R ∧ ∀ t, |t| ≤ 1 → ∀ e, 0 < e → e ≤ 1 → ∀ z, ∃ u n, (∀ w, gk₂ γ κ c s p A t e z w = u w + n w) ∧
      Split (J := J) u n e (√(1 + ‖z‖ ^ 2)) R
        (s (mid (e ^ 2) z) - t • p (mid (e ^ 2) z) - (γ • ContinuousLinearMap.id ℝ E + γn • S (mid (e ^ 2) z)) z.2)
        (γ • ContinuousLinearMap.id ℝ E + γn • S (mid (e ^ 2) z)) := by
  obtain ⟨Cs, Cs0, hCs⟩ := force_le hs bp
  obtain ⟨Ca, Ca0, hCa⟩ := bA.bound
  have Q0 : 0 ≤ Q3 J E := Q3_nonneg
  refine ⟨RR J E γ γn κ c Cs Ca, by unfold RR; positivity, fun t ht e e0 e1 z => ⟨_, _, fun w => ?_, split_at hN κ0 γ0 γn0 c0 hc Cs0 e0 e1
    (one_le_sqrt.mpr (by nlinarith [norm_nonneg z])) (hCs t ht e e0 e1 z) ((norm_snd_le z).trans (le_N z)) (hCa (mid (e ^ 2) z))
    (hA (mid (e ^ 2) z)) ?_⟩⟩
  · rw [gk₂_eq, gk₁_eq hN, ev, od, _root_.smul_apply]
    module
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a => ?_
    rw [← hA]
    refine ((A _).le_opNorm _).trans ?_
    have h1 := (ContinuousLinearMap.adjoint (A (mid (e ^ 2) z))).le_opNorm a
    rw [LinearIsometryEquiv.norm_map] at h1
    have h2 := hCa (mid (e ^ 2) z)
    calc _ ≤ Ca * (Ca * ‖a‖) := mul_le_mul h2 (h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))) (norm_nonneg _) Ca0
      _ = Ca ^ 2 * ‖a‖ := by ring

/-- **The kicks of the algorithm with normal errors satisfy all conditions of `KickM`.** The friction matrix of the limit is `γr + γn S`: the refresh gives `γr`, and
the errors of the gradients together with the damping give `γn S`. -/
theorem kicks (γr0 : 0 ≤ γr) (γn0 : 0 < γn) (κ0 : 0 < κ) (hN : 2 ≤ Fintype.card J) (hs : ChainBounds.Force s S') (bp : BD p) (bA : BD A)
    (hA : ∀ x a, A x (ContinuousLinearMap.adjoint (A x) a) = S x a) : ∃ q e₀ R l, KickM (noise J E) q
      (gk₁ κ (√(2 * (2 * Fintype.card J) * γn)) s p A) (gk₂ γr κ (√(2 * (2 * Fintype.card J) * γn)) s p A) s p
      (fun x => γr • ContinuousLinearMap.id ℝ E + γn • S x) e₀ R l := by
  obtain ⟨c, hc'⟩ : ∃ c, c = √(2 * (2 * Fintype.card J) * γn) := ⟨_, rfl⟩
  rw [← hc']
  have c0 : 0 ≤ c := hc' ▸ sqrt_nonneg _
  have hc : c ^ 2 = 4 * Fintype.card J * γn := by rw [hc', sq_sqrt (by positivity)]; ring
  obtain ⟨R₁, r₁, h₁⟩ := split (J := J) (κ := κ) le_rfl γn0.le κ0 c0 hc hN hs bp bA hA
  obtain ⟨R₂, r₂, h₂⟩ := split (J := J) (κ := κ) γr0 γn0.le κ0 c0 hc hN hs bp bA hA
  have N1 : ∀ z : E × E, 1 ≤ √(1 + ‖z‖ ^ 2) := fun z => one_le_sqrt.mpr (by nlinarith [norm_nonneg z])
  have cs := hs.smooth.continuous
  refine kickM_of (R := R₁ + R₂) (by linarith) (fun t e => (gk₁_cont cs bp.1.continuous bA.1.continuous).measurable)
    (fun t e => (gk₂_cont cs bp.1.continuous bA.1.continuous).measurable) (fun t ht e e0 e1 z => ?_) fun t ht e e0 e1 z => ?_
  · obtain ⟨u, n, k, H⟩ := h₁ t ht e e0 e1 z
    exact ⟨u, n, _, _, fun w => (gk₂_zero z w).symm.trans (k w), split_mono H (by linarith) e0 (N1 z)⟩
  · obtain ⟨u, n, k, H⟩ := h₂ t ht e e0 e1 z
    exact ⟨u, n, k, split_mono H (by linarith) e0 (N1 z)⟩

/-- **The hypotheses can hold**: the target is a standard Gaussian law in the plane, `p` is constant, the errors of single data have the covariance `4 |J| γn / h` in all
directions, and each half of the batch has two data. -/
theorem kicks_example (v : EuclideanSpace ℝ (Fin 2)) : ∃ q e₀ R l, KickM (noise (Fin 2) (EuclideanSpace ℝ (Fin 2))) q
    (gk₁ 1 (√(2 * (2 * Fintype.card (Fin 2)) * 1)) (fun x => -x) (fun _ => v) fun _ => ContinuousLinearMap.id ℝ _)
    (gk₂ 1 1 (√(2 * (2 * Fintype.card (Fin 2)) * 1)) (fun x => -x) (fun _ => v) fun _ => ContinuousLinearMap.id ℝ _) (fun x => -x) (fun _ => v)
    (fun _ => (1 : ℝ) • ContinuousLinearMap.id ℝ _ + (1 : ℝ) • ContinuousLinearMap.id ℝ _) e₀ R l := by
  obtain ⟨S₀, h₀⟩ := LogisticBias.force (CutSharp.BD.const (0 : EuclideanSpace ℝ (Fin 2)) (E := EuclideanSpace ℝ (Fin 2))) 1
  have f : ChainBounds.Force (fun x : EuclideanSpace ℝ (Fin 2) => -x) S₀ := by simpa using h₀
  exact kicks (S := fun _ => ContinuousLinearMap.id ℝ _) zero_le_one one_pos one_pos (by simp) f (BD.const v) (BD.const _) fun x a => by
    rw [ContinuousLinearMap.adjoint_id]; rfl

end main

end RTS.LamNorm
