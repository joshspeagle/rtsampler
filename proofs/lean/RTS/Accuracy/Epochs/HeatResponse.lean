import RTS.Dynamics.LinearLangevin.LinearChainCorrelations
import RTS.Directional.MiniBatchStep.RefreshThirdOrder

/-!
# Heat of shuffled epochs, part 1: the response of the position to one error (paper: `prop:epoch-heat`)

One step of the plain chain for the target `N(0, I)` is `y = x + (h/2) v`, `v₁ = v + h (-y + n)`, `x' = y + (h/2) v₁`,
`v' = c v₁ + (1 - c²)^(1/2) ξ` with `c = e^{-γ h}`. Along a direction `u` it multiplies the pair `(u.x, u.v)` by the matrix `stepM`, and
an error `a = u.n` of the gradient adds `a • errV`. This file has the linear algebra.

* `stable_iff`: without noise the chain is stable exactly for `h < 2`.
* `resp γ h j` is `R(j)`, the response of the position to a unit error `j` steps later, `autoc` its normalized autocorrelation `r(d)`, and
  `overlap γ h m` the mean `A` of `r(|i - j|)` over pairs of different steps of an epoch.
* `solve` and `hasSum_gain` solve the recursion for the second moments, which part 4 (`HeatLaws`) derives for the chain.
* `share γ h m B` is the share of the heat of independent batches that epochs of `m` shuffled batches of the size `B` leave.

The parts are 1 `HeatResponse` (matrices), 2 `HeatMoments` (one step, one word), 3 `HeatWindows` (errors of an epoch), 4 `HeatLaws` (the chain
for any random order), 5 `HeatShuffled` (errors of shuffled data and of independent draws), 6 `HeatStationary` (the stationary law), 7 `HeatLeft`
(main theorem `epoch_heat`), 8 `HeatSmallSteps`, 9 `HeatLimit` (limit `share_limit`), 10 `HeatShortLong` (`left_short`, `left_long`),
11 `HeatMeaning` (`r` as an autocorrelation function, `corr_limit`) and 12 `HeatOtherTargets` (other Gaussian targets along an eigenvector of the
covariance, `epoch_heat_direction`). Of these parts, 8 to 11 need only part 1.
-/

open Filter Topology Matrix Finset

namespace RTS.EpoHeat

open RefreshExpansion

/-! ### One step -/

/-- Without noise, one step multiplies the pair `(u.x, u.v)` by this matrix. -/
noncomputable def stepM (γ h : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 - h ^ 2 / 2, h * (1 - h ^ 2 / 4); -(ca γ h * h), ca γ h * (1 - h ^ 2 / 2)]

/-- An error `a` of the gradient along `u` adds `a • errV γ h` to the pair in the same step. -/
noncomputable def errV (γ h : ℝ) : Fin 2 → ℝ := ![h ^ 2 / 2, ca γ h * h]

/-- The chain without noise is stable: both eigenvalues of `stepM` lie inside the unit circle. -/
def Stable (γ h : ℝ) : Prop := ∀ z ∈ spectrum ℂ ((stepM γ h).map ((↑) : ℝ → ℂ)), ‖z‖ < 1

variable {γ h : ℝ} {L : Fin 2 → ℝ}

theorem ca_pos (γ h : ℝ) : 0 < ca γ h := Real.exp_pos _

theorem ca_lt (hγ : 0 < γ) (h0 : 0 < h) : ca γ h < 1 := by
  rw [ca, Real.exp_lt_one_iff]; nlinarith [mul_pos hγ h0]

theorem stepM_det : (stepM γ h).det = ca γ h := by rw [stepM, Matrix.det_fin_two_of]; ring

theorem stepM_trace : (stepM γ h).trace = (1 - h ^ 2 / 2) * (1 + ca γ h) := by rw [stepM, Matrix.trace_fin_two_of]; ring

/-- With friction, the chain without noise is stable exactly for step sizes below `2`. -/
theorem stable_iff (hγ : 0 < γ) (h0 : 0 < h) : Stable γ h ↔ h < 2 := by
  have c0 := ca_pos γ h
  have c1 := ca_lt hγ h0
  constructor
  · intro hs
    by_contra h2
    push Not at h2
    obtain ⟨c, hc⟩ : ∃ c, c = ca γ h := ⟨_, rfl⟩
    obtain ⟨t, ht⟩ : ∃ t, t = (1 - h ^ 2 / 2) * (1 + c) := ⟨_, rfl⟩
    rw [← hc] at c0 c1
    have t1 : t ≤ -(1 + c) := by rw [ht]; nlinarith [mul_nonneg (show 0 ≤ h ^ 2 / 2 - 2 by nlinarith) (show 0 ≤ 1 + c by linarith)]
    have q : (t + 2) ^ 2 ≤ t ^ 2 - 4 * c := by nlinarith
    have s0 : t + 2 ≤ √(t ^ 2 - 4 * c) := (le_abs_self _).trans (Real.abs_le_sqrt q)
    have s2 : √(t ^ 2 - 4 * c) ^ 2 = t ^ 2 - 4 * c := Real.sq_sqrt ((sq_nonneg _).trans q)
    obtain ⟨s, hs'⟩ : ∃ s, s = √(t ^ 2 - 4 * c) := ⟨_, rfl⟩
    rw [← hs'] at s0 s2
    have root : ((t - s) / 2) ^ 2 - t * ((t - s) / 2) + c = 0 := by linear_combination s2 / 4
    have mem : (((t - s) / 2 : ℝ) : ℂ) ∈ spectrum ℂ ((stepM γ h).map ((↑) : ℝ → ℂ)) := by
      rw [LinearLaw.spectrum_two, stepM_trace, stepM_det, ← hc, ← ht]; exact_mod_cast root
    have := hs _ mem
    rw [Complex.norm_real, Real.norm_eq_abs, abs_lt] at this
    linarith [this.1]
  · intro h2 z hz
    rw [LinearLaw.spectrum_two, stepM_trace, stepM_det] at hz
    refine LinChainLimit.jury ?_ c1 hz
    rw [abs_mul, abs_of_pos (by linarith : 0 < 1 + ca γ h)]
    refine mul_lt_of_lt_one_left (by linarith) (abs_lt.mpr ⟨by nlinarith, by nlinarith [pow_pos h0 2]⟩)

/-! ### Responses -/

/-- The response of the functional `L` of the pair to a unit error, `j` steps after the step of the error. -/
noncomputable def respL (γ h : ℝ) (L : Fin 2 → ℝ) (j : ℕ) : ℝ := L ⬝ᵥ (stepM γ h ^ j *ᵥ errV γ h)

/-- `R(j)`: the response of the position to a unit error, `j` steps after the step of the error. -/
noncomputable def resp (γ h : ℝ) (j : ℕ) : ℝ := (stepM γ h ^ j *ᵥ errV γ h) 0

theorem respL_pos (j : ℕ) : respL γ h ![1, 0] j = resp γ h j := by simp [respL, resp, dotProduct, Fin.sum_univ_two]

theorem respL_pow (i j : ℕ) : respL γ h (L ᵥ* stepM γ h ^ i) j = respL γ h L (i + j) := by
  rw [respL, respL, pow_add, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec L]

theorem respL_mul (j : ℕ) : respL γ h (L ᵥ* stepM γ h) j = respL γ h L (j + 1) := by
  have := respL_pow (γ := γ) (h := h) (L := L) 1 j
  rwa [pow_one, add_comm] at this

theorem respL_zero : respL γ h L 0 = L 0 * (h ^ 2 / 2) + L 1 * (ca γ h * h) := by
  simp [respL, errV, dotProduct, Fin.sum_univ_two]

theorem resp_zero : resp γ h 0 = h ^ 2 / 2 := by simp [resp, errV]

/-- Responses decay geometrically. -/
theorem respL_bound (hs : Stable γ h) (L : Fin 2 → ℝ) : ∃ r < 1, 0 < r ∧ ∃ C, 0 ≤ C ∧ ∀ k, |respL γ h L k| ≤ C * r ^ k := by
  obtain ⟨r, r1, r0, C, hC⟩ := LinChainCorr.entry_bound hs
  have C0 : 0 ≤ C := by simpa using (abs_nonneg _).trans (hC 0 0 0)
  refine ⟨r, r1, r0, ∑ i, |L i| * ∑ j, C * |errV γ h j|, by positivity, fun k => ?_⟩
  rw [respL, dotProduct, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [mulVec, dotProduct, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul, mul_right_comm]
  exact mul_le_mul_of_nonneg_right (hC k i j) (abs_nonneg _)

theorem row_tendsto (hs : Stable γ h) (L : Fin 2 → ℝ) (i : Fin 2) : Tendsto (fun k => (L ᵥ* stepM γ h ^ k) i) atTop (𝓝 0) := by
  have := tendsto_finsetSum univ fun j (_ : j ∈ univ) => (LinChainLimit.pow_entry hs j i).const_mul (L j)
  simpa [vecMul, dotProduct] using this

theorem summable_lag (hs : Stable γ h) (d : ℕ) : Summable fun l => resp γ h l * resp γ h (l + d) := by
  obtain ⟨r, r1, r0, C, C0, hC⟩ := respL_bound hs ![1, 0]
  simp only [respL_pos] at hC
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one r0.le r1).mul_left (C * C)) fun l => ?_
  rw [Real.norm_eq_abs, abs_mul]
  calc _ ≤ (C * r ^ l) * (C * r ^ (l + d)) := mul_le_mul (hC l) (hC _) (abs_nonneg _) (by positivity)
    _ ≤ (C * r ^ l) * (C * 1) := by gcongr; exact pow_le_one₀ r0.le r1.le
    _ = _ := by ring

/-! ### The autocorrelation of the response -/

/-- `∑ R(l) R(l + d)` over all `l`. -/
noncomputable def lag (γ h : ℝ) (d : ℕ) : ℝ := ∑' l, resp γ h l * resp γ h (l + d)

/-- `r(d) = ∑ R(l) R(l + d) / ∑ R(l)²`: the autocorrelation function of the position when the chain is driven by uncorrelated errors alone
(`corr_limit` in `HeatMeaning`). -/
noncomputable def autoc (γ h : ℝ) (d : ℕ) : ℝ := (∑' l, resp γ h l * resp γ h (l + d)) / ∑' l, resp γ h l ^ 2

/-- `A`: the mean of `r(|i - j|)` over the ordered pairs `i ≠ j` of steps of an epoch of `m` steps. -/
noncomputable def overlap (γ h : ℝ) (m : ℕ) : ℝ :=
  (∑ i ∈ range m, ∑ j ∈ range m, if i = j then 0 else autoc γ h (Nat.dist i j)) / (m * (m - 1))

/-- The share of the heat of independent batches that is left when the data are shuffled in every epoch of `m` batches of the size `B`:
`(N - B)/(N - 1) (1 - A)` with `N = m B`. -/
noncomputable def share (γ h : ℝ) (m B : ℕ) : ℝ := ((m * B : ℝ) - B) / (m * B - 1) * (1 - overlap γ h m)

theorem lag_zero : lag γ h 0 = ∑' l, resp γ h l ^ 2 := tsum_congr fun l => by rw [add_zero, sq]

theorem lag_pos (hs : Stable γ h) (h0 : 0 < h) : 0 < ∑' l, resp γ h l ^ 2 := by
  have sm : Summable fun l => resp γ h l ^ 2 := by simpa [sq] using summable_lag hs 0
  refine sm.tsum_pos (fun l => sq_nonneg _) 0 ?_
  rw [resp_zero]; positivity

theorem autoc_mul (hs : Stable γ h) (h0 : 0 < h) (d : ℕ) : (∑' l, resp γ h l ^ 2) * autoc γ h d = lag γ h d := by
  rw [autoc, mul_div_cancel₀ _ (lag_pos hs h0).ne', lag]

/-- A sum over pairs of different steps, written with the later step first. -/
theorem pairs (f : ℕ → ℝ) (m : ℕ) :
    ∑ i ∈ range m, ∑ j ∈ range m, (if i = j then 0 else f (Nat.dist i j)) = 2 * ∑ j ∈ range m, ∑ i ∈ range j, f (j - i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have a : ∀ i ∈ range m, (if i = m then 0 else f (Nat.dist i m)) = f (m - i) := fun i hi => by
      have := mem_range.mp hi
      rw [ite_eq_right this.ne, Nat.dist_eq_sub_of_le this.le]
    have b : ∀ j ∈ range m, (if m = j then 0 else f (Nat.dist m j)) = f (m - j) := fun j hj => by
      have := mem_range.mp hj
      rw [ite_eq_right this.ne', Nat.dist_eq_sub_of_le_right this.le]
    rw [sum_range_succ, sum_range_succ (fun j => ∑ i ∈ range j, f (j - i)), sum_range_succ, ite_eq_left rfl, sum_congr rfl b]
    simp only [sum_range_succ (fun j => if _ = j then (0 : ℝ) else f (Nat.dist _ j))]
    rw [sum_add_distrib, sum_congr rfl a, ih]; ring

/-- The same sum by lags. -/
theorem lags (f : ℕ → ℝ) (m : ℕ) : ∑ j ∈ range m, ∑ i ∈ range j, f (j - i) = ∑ d ∈ range m, ((m : ℝ) - d) * f d - m * f 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : ∑ i ∈ range m, f (m - i) = ∑ d ∈ range m, f d + f m - f 0 := by
      have h1 := sum_range_reflect f (m + 1)
      rw [sum_range_succ, sum_range_succ f] at h1
      simp only [Nat.add_sub_cancel, Nat.sub_self] at h1
      linarith
    rw [sum_range_succ, ih, e, sum_range_succ]
    have : ∑ d ∈ range m, (((m + 1 : ℕ) : ℝ) - d) * f d = ∑ d ∈ range m, ((m : ℝ) - d) * f d + ∑ d ∈ range m, f d := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun d _ => by push_cast; ring
    rw [this]; push_cast; ring

/-! ### The recursion for second moments -/

/-- The solution of `G (t + 1) L = G t (L M) + k L`. -/
theorem solve {G : ℕ → (Fin 2 → ℝ) → ℝ} {k : (Fin 2 → ℝ) → ℝ} {W : ℝ} (step : ∀ t L, G (t + 1) L = G t (L ᵥ* stepM γ h) + k L)
    (dec : Tendsto (fun t => G 0 (L ᵥ* stepM γ h ^ t)) atTop (𝓝 0)) (hk : HasSum (fun t => k (L ᵥ* stepM γ h ^ t)) W) :
    Tendsto (fun t => G t L) atTop (𝓝 W) := by
  have e : ∀ t L, G t L = G 0 (L ᵥ* stepM γ h ^ t) + ∑ i ∈ range t, k (L ᵥ* stepM γ h ^ i) := fun t => by
    induction t with
    | zero => intro L; simp
    | succ t ih =>
      intro L
      have q : ∀ i, L ᵥ* stepM γ h ᵥ* stepM γ h ^ i = L ᵥ* stepM γ h ^ (i + 1) := fun i => by rw [Matrix.vecMul_vecMul, ← pow_succ']
      rw [step, ih, sum_range_succ']; simp only [q, pow_zero, Matrix.vecMul_one]; ring
  have l := dec.add hk.tendsto_sum_nat
  rw [zero_add] at l
  exact l.congr fun t => (e t L).symm

theorem row_zero : (L ᵥ* stepM γ h) 0 = L 0 * (1 - h ^ 2 / 2) - L 1 * (ca γ h * h) := by
  have e : (L ᵥ* stepM γ h) 0 = ∑ i, L i * stepM γ h i 0 := rfl
  have a : stepM γ h 0 0 = 1 - h ^ 2 / 2 := rfl
  have b : stepM γ h 1 0 = -(ca γ h * h) := rfl
  rw [e, Fin.sum_univ_two, a, b]; ring

theorem row_one : (L ᵥ* stepM γ h) 1 = L 0 * (h * (1 - h ^ 2 / 4)) + L 1 * (ca γ h * (1 - h ^ 2 / 2)) := by
  have e : (L ᵥ* stepM γ h) 1 = ∑ i, L i * stepM γ h i 1 := rfl
  rw [e, Fin.sum_univ_two]; rfl

/-- `(1 - h²/4) (L₀)² + (L₁)²` loses exactly the part that one refresh puts back. -/
theorem thermal (hγ : 0 < γ) (h0 : 0 < h) (L : Fin 2 → ℝ) : (1 - h ^ 2 / 4) * L 0 ^ 2 + L 1 ^ 2 =
    (1 - h ^ 2 / 4) * (L ᵥ* stepM γ h) 0 ^ 2 + (L ᵥ* stepM γ h) 1 ^ 2 + cs γ h ^ 2 * L 1 ^ 2 := by
  rw [cs_sq hγ h0.le, row_zero, row_one]; ring

/-- The part of the refreshes: without batch noise the variance of `u.x` is `‖u‖² (1 - h²/4)`. -/
theorem hasSum_thermal (hγ : 0 < γ) (h0 : 0 < h) (hs : Stable γ h) (L : Fin 2 → ℝ) :
    HasSum (fun t => cs γ h ^ 2 * (L ᵥ* stepM γ h ^ t) 1 ^ 2) ((1 - h ^ 2 / 4) * L 0 ^ 2 + L 1 ^ 2) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg fun t => by positivity]
  have e : ∀ t, ∑ i ∈ range t, cs γ h ^ 2 * (L ᵥ* stepM γ h ^ i) 1 ^ 2 =
      (1 - h ^ 2 / 4) * L 0 ^ 2 + L 1 ^ 2 - ((1 - h ^ 2 / 4) * (L ᵥ* stepM γ h ^ t) 0 ^ 2 + (L ᵥ* stepM γ h ^ t) 1 ^ 2) := fun t => by
    induction t with
    | zero => simp
    | succ t ih =>
      have := thermal hγ h0 (L ᵥ* stepM γ h ^ t)
      rw [Matrix.vecMul_vecMul, ← pow_succ] at this
      rw [sum_range_succ, ih]; linarith
  simp only [e]
  have := (((row_tendsto hs L 0).pow 2).const_mul (1 - h ^ 2 / 4)).add ((row_tendsto hs L 1).pow 2)
  simpa using this.const_sub ((1 - h ^ 2 / 4) * L 0 ^ 2 + L 1 ^ 2)

/-- What one step adds to the mean of `E (L.(u.x, u.v))²` over a window of `m` steps: `s` is the variance of an error along `u`, `-q` the
covariance of two errors of the same epoch, and `N = ‖u‖²`. -/
noncomputable def gain (γ h N s q : ℝ) (m : ℕ) (L : Fin 2 → ℝ) : ℝ := cs γ h ^ 2 * N * L 1 ^ 2 + s * respL γ h L 0 ^ 2 -
  2 * q / m * ∑ j ∈ range m, ∑ i ∈ range j, respL γ h L 0 * respL γ h L (j - i)

/-- The sum of all gains for the position. -/
theorem hasSum_gain (hγ : 0 < γ) (h0 : 0 < h) (hs : Stable γ h) (N s q : ℝ) (m : ℕ) :
    HasSum (fun t => gain γ h N s q m (![1, 0] ᵥ* stepM γ h ^ t)) (N * (1 - h ^ 2 / 4) + s * ∑' l, resp γ h l ^ 2 -
      2 * q / m * ∑ j ∈ range m, ∑ i ∈ range j, lag γ h (j - i)) := by
  have h1 := (hasSum_thermal hγ h0 hs ![1, 0]).mul_left N
  have h2 : HasSum (fun t => s * resp γ h t ^ 2) (s * ∑' l, resp γ h l ^ 2) := by
    have : Summable fun l => resp γ h l ^ 2 := by simpa [sq] using summable_lag hs 0
    exact this.hasSum.mul_left s
  have h3 : HasSum (fun t => 2 * q / m * ∑ j ∈ range m, ∑ i ∈ range j, resp γ h t * resp γ h (t + (j - i)))
      (2 * q / m * ∑ j ∈ range m, ∑ i ∈ range j, lag γ h (j - i)) :=
    (hasSum_sum fun j _ => hasSum_sum fun i _ => (summable_lag hs (j - i)).hasSum).mul_left _
  have h4 := (h1.add h2).sub h3
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero] at h4
  refine h4.congr_fun ?_
  intro t
  simp only [gain, respL_pow, respL_pos, add_zero]
  ring

/-- The sum of all gains when two errors of an epoch have the covariance `-q` and the variance `(m - 1) q`. -/
theorem gains_eq (hs : Stable γ h) (h0 : 0 < h) {m : ℕ} (hm : 2 ≤ m) (N q : ℝ) :
    N * (1 - h ^ 2 / 4) + ((m : ℝ) - 1) * q * ∑' l, resp γ h l ^ 2 - 2 * q / m * ∑ j ∈ range m, ∑ i ∈ range j, lag γ h (j - i) =
      N * (1 - h ^ 2 / 4) + ((m : ℝ) - 1) * q * (1 - overlap γ h m) * ∑' l, resp γ h l ^ 2 := by
  have m2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have m0 : (m : ℝ) ≠ 0 := by linarith
  have m1 : (m : ℝ) - 1 ≠ 0 := by linarith
  rw [overlap, pairs]
  simp only [← autoc_mul hs h0, ← mul_sum]
  field_simp
  ring

end RTS.EpoHeat
