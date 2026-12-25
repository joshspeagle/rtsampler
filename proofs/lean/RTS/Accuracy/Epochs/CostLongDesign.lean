import RTS.Accuracy.Epochs.CostSymmetricPrice
import RTS.Accuracy.Epochs.CostLongLargeFriction
import RTS.Accuracy.Epochs.CostLongSmallFriction

/-!
# The price of symmetric epochs, part 11: designs with a very large friction (online appendix: `prop:f-symmetric`)

`sym_design` uses the friction `1/√κ` and short epochs. If `κ` is close to one, then a very large friction `γ` with epochs of the duration `a γ` is
cheaper. For a small number `a` the excess is then close to `a⁵ / 45`, and a draw costs about `2 κ / a` passes through the data.

* `slow_upper`: an upper bound for the excess with the friction `r + 1/r`, for all durations. The slow exponential of the flow has the second
  derivative `r² exp (-r t)`, and the fast one matters only for a time of the order `r`.
* `slow_design`: for every small tolerance `ε` there is such a design whose price is at most `(1 + η) 2 κ / (45 ε)^(1/5)`.
-/

open Filter Topology Set MeasureTheory

namespace RTS.EpochCost

open EpoHeat Langevin

variable {r T θ κ ε η : ℝ}

/-! ### The spread of a difference -/

theorem spread_comb {a b : ℝ} {g G : ℝ → ℝ} (cg : Continuous g) (cG : Continuous G) (α β : ℝ) : spread a b (fun s => α * g s + β * G s) =
    α ^ 2 * spread a b g + β ^ 2 * spread a b G + 2 * (α * β) * ((b - a) * (∫ s in a..b, g s * G s) - (∫ s in a..b, g s) * ∫ s in a..b, G s) := by
  have e : ∀ s, (α * g s + β * G s) ^ 2 = α ^ 2 * g s ^ 2 + β ^ 2 * G s ^ 2 + 2 * (α * β) * (g s * G s) := fun s => by ring
  have i1 : IntervalIntegrable (fun s => α * g s) volume a b := (by fun_prop : Continuous _).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun s => β * G s) volume a b := (by fun_prop : Continuous _).intervalIntegrable _ _
  have j1 : IntervalIntegrable (fun s => α ^ 2 * g s ^ 2) volume a b := (by fun_prop : Continuous _).intervalIntegrable _ _
  have j2 : IntervalIntegrable (fun s => β ^ 2 * G s ^ 2) volume a b := (by fun_prop : Continuous _).intervalIntegrable _ _
  have j3 : IntervalIntegrable (fun s => 2 * (α * β) * (g s * G s)) volume a b := (by fun_prop : Continuous _).intervalIntegrable _ _
  have j4 : IntervalIntegrable (fun s => α ^ 2 * g s ^ 2 + β ^ 2 * G s ^ 2) volume a b := (by fun_prop : Continuous _).intervalIntegrable _ _
  simp only [spread, e]
  rw [intervalIntegral.integral_add j4 j3, intervalIntegral.integral_add j1 j2, intervalIntegral.integral_add i1 i2]
  simp only [intervalIntegral.integral_const_mul]
  ring

/-- The spread of a difference, for every `θ > 0`. -/
theorem spread_diff_le {a b : ℝ} (hab : a ≤ b) {g G : ℝ → ℝ} (cg : Continuous g) (cG : Continuous G) (θ0 : 0 < θ) :
    spread a b (fun s => g s - G s) ≤ (1 + θ) * spread a b g + (1 + 1 / θ) * spread a b G := by
  have h1 := spread_nonneg (g := fun s => θ * g s + 1 * G s) hab (by fun_prop)
  have e : (fun s => g s - G s) = fun s => 1 * g s + -1 * G s := by funext s; ring
  rw [spread_comb cg cG] at h1
  rw [e, spread_comb cg cG]
  obtain ⟨x, hx⟩ : ∃ x, x = spread a b g := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = spread a b G := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = (b - a) * (∫ s in a..b, g s * G s) - (∫ s in a..b, g s) * ∫ s in a..b, G s := ⟨_, rfl⟩
  rw [← hx, ← hy, ← hc] at h1 ⊢
  have h2 : (θ ^ 2 * x + 1 ^ 2 * y + 2 * (θ * 1) * c) / θ = θ * x + 1 / θ * y + 2 * c := by field_simp
  have h3 := div_nonneg h1 θ0.le
  rw [h2] at h3
  linarith

/-! ### The excess -/

/-- **An upper bound for the excess** with the friction `r + 1/r`, for every duration `T` and every `θ > 0`. -/
theorem slow_upper (r0 : 0 < r) (r1 : r < 1) (T0 : 0 < T) (θ0 : 0 < θ) :
    unitSym (r + 1 / r) T ≤ (1 + 4 * (r * T)) / (1 - r ^ 2) ^ 2 * ((1 + θ) * ((r * T) ^ 5 / 45) + (1 + 1 / θ) * (r ^ 2 / 2)) := by
  have g0 : 0 < r + 1 / r := by positivity
  have a0 : 0 < r * T := mul_pos r0 T0
  have u0 : 0 < 1 - r ^ 2 := by nlinarith
  obtain ⟨d, hd⟩ : ∃ d, d = r / (1 - r ^ 2) := ⟨_, rfl⟩
  have d0 : 0 < d := by rw [hd]; positivity
  obtain ⟨x, hx⟩ : ∃ x, x = 1 / r := ⟨_, rfl⟩
  have x0 : 0 < x := by rw [hx]; positivity
  have rx1 : r * x = 1 := by rw [hx]; field_simp
  have rx : r ≤ x := r1.le.trans (by rw [hx]; exact ((one_lt_div r0).mpr r1).le)
  -- the two exponentials
  let A : ℝ → ℝ := fun t => d * Real.exp (-(r * t))
  let B : ℝ → ℝ := fun t => d * Real.exp (-(x * t))
  have cA : Continuous A := by simp only [A]; fun_prop
  have cB : Continuous B := by simp only [B]; fun_prop
  have flow : ∀ t, S (r + 1 / r) t = A t - B t := fun t => by
    obtain ⟨h1, h2⟩ := slow_eigen r0 t
    simp only [A, B, hx]
    rw [← h1, ← h2, hd]; field_simp; ring
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = Real.exp (-(4 * (r * T))) := ⟨_, rfl⟩
  have Q0 : 0 < Q := by rw [hQ]; exact Real.exp_pos _
  have Q2 : 4 * (r * T) / (1 + 4 * (r * T)) ≤ 1 - Q := by rw [hQ]; exact exp_gap (by positivity) le_rfl
  have Q1 : Q < 1 := by linarith [show 0 < 4 * (r * T) / (1 + 4 * (r * T)) by positivity]
  have pw : ∀ (y : ℝ) (k : ℕ), r ≤ y → Real.exp (-(4 * k * (y * T))) ≤ Q ^ k := fun y k hy => by
    rw [hQ, ← Real.exp_natCast_mul]
    refine Real.exp_le_exp.mpr ?_
    have : (k : ℝ) * (r * T) ≤ k * (y * T) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hy T0.le) (Nat.cast_nonneg k)
    linarith
  -- the slow exponential
  have slow : ∀ k : ℕ, spread 0 T (pairAt A ((2 * k + 1) * T)) ≤ d ^ 2 * (r ^ 4 * (4 * T ^ 6 / 45)) * Q ^ k := fun k => by
    have e1 : ∀ t, HasDerivAt A (d * (Real.exp (-(r * t)) * -r)) t := fun t => by
      simpa using ((((hasDerivAt_id t).const_mul r).neg).exp).const_mul d
    have e2 : ∀ t, HasDerivAt (fun t => d * (Real.exp (-(r * t)) * -r)) (d * (Real.exp (-(r * t)) * -r * -r)) t := fun t => by
      simpa using ((((((hasDerivAt_id t).const_mul r).neg).exp).mul_const (-r))).const_mul d
    have h := pair_spread_le (b := d * r ^ 2 * Real.exp (-(2 * k * (r * T)))) (t := (2 * (k : ℝ) + 1) * T) e1 e2 cA (by fun_prop) (by fun_prop) T0.le
      fun y hy => by
        have hy1 : 2 * (k : ℝ) * T ≤ y := by have := hy.1; linarith
        have h1 : Real.exp (-(r * y)) ≤ Real.exp (-(2 * k * (r * T))) := Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hy1 r0.le])
        rw [abs_of_nonneg (by nlinarith [mul_nonneg d0.le (Real.exp_pos (-(r * y))).le, sq_nonneg r] : 0 ≤ d * (Real.exp (-(r * y)) * -r * -r))]
        calc d * (Real.exp (-(r * y)) * -r * -r) = d * r ^ 2 * Real.exp (-(r * y)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
    refine h.trans ?_
    have e3 : Real.exp (-(2 * k * (r * T))) ^ 2 = Real.exp (-(4 * k * (r * T))) := by rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    calc (d * r ^ 2 * Real.exp (-(2 * k * (r * T)))) ^ 2 * (4 * T ^ 6 / 45) =
          d ^ 2 * (r ^ 4 * (4 * T ^ 6 / 45)) * Real.exp (-(2 * k * (r * T))) ^ 2 := by ring
      _ ≤ _ := by rw [e3]; exact mul_le_mul_of_nonneg_left (pw r k le_rfl) (by positivity)
  -- the fast exponential
  have fast : ∀ k : ℕ, spread 0 T (pairAt B ((2 * k + 1) * T)) ≤ d ^ 2 * (2 * (r * T)) * Q ^ k := fun k => by
    obtain ⟨t, ht⟩ : ∃ t, t = (2 * (k : ℝ) + 1) * T := ⟨_, rfl⟩
    rw [← ht]
    have dF : ∀ s, HasDerivAt (fun s => r / 2 * Real.exp (-(2 * x * (t - s)))) (Real.exp (-(2 * x * (t - s)))) s := fun s => by
      have h := (((((hasDerivAt_id s).const_sub t).const_mul (2 * x)).neg).exp).const_mul (r / 2)
      refine h.congr_deriv ?_
      simp only [Pi.neg_apply, id]
      linear_combination (Real.exp (-(2 * x * (t - s)))) * rx1
    have I : ∫ s in (0 : ℝ)..T, Real.exp (-(2 * x * (t - s))) ≤ r / 2 * Q ^ k := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => dF s) ((by fun_prop : Continuous _).intervalIntegrable _ _)]
      have h1 : Real.exp (-(2 * x * (t - T))) ≤ Q ^ k := by
        rw [show 2 * x * (t - T) = 4 * k * (x * T) by rw [ht]; ring]; exact pw x k rx
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ r / 2)
      have h3 : 0 ≤ r / 2 * Real.exp (-(2 * x * (t - 0))) := by positivity
      linarith
    have J : ∫ s in (0 : ℝ)..T, pairAt B t s ^ 2 ≤ 4 * d ^ 2 * ∫ s in (0 : ℝ)..T, Real.exp (-(2 * x * (t - s))) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on T0.le (((pairAt_continuous cB t).pow 2).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _) fun s hs => ?_
      have h1 : Real.exp (-(x * (t + s))) ≤ Real.exp (-(x * (t - s))) := Real.exp_le_exp.mpr (by nlinarith [mul_nonneg x0.le hs.1])
      have h2 : pairAt B t s ≤ 2 * d * Real.exp (-(x * (t - s))) := by
        simp only [pairAt, B]; nlinarith [mul_le_mul_of_nonneg_left h1 d0.le]
      have h3 : 0 ≤ pairAt B t s := by simp only [pairAt, B]; positivity
      have h4 : Real.exp (-(2 * x * (t - s))) = Real.exp (-(x * (t - s))) ^ 2 := by rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
      calc pairAt B t s ^ 2 ≤ (2 * d * Real.exp (-(x * (t - s)))) ^ 2 := pow_le_pow_left₀ h3 h2 2
        _ = _ := by rw [h4]; ring
    have K : spread 0 T (pairAt B t) ≤ T * ∫ s in (0 : ℝ)..T, pairAt B t s ^ 2 := by
      rw [spread, sub_zero]; linarith [sq_nonneg (∫ s in (0 : ℝ)..T, pairAt B t s)]
    calc spread 0 T (pairAt B t) ≤ T * (4 * d ^ 2 * (r / 2 * Q ^ k)) :=
          K.trans (mul_le_mul_of_nonneg_left (J.trans (mul_le_mul_of_nonneg_left I (by positivity))) T0.le)
      _ = _ := by ring
  -- all double epochs
  obtain ⟨M, hM⟩ : ∃ M, M = (1 + θ) * (d ^ 2 * (r ^ 4 * (4 * T ^ 6 / 45))) + (1 + 1 / θ) * (d ^ 2 * (2 * (r * T))) := ⟨_, rfl⟩
  have M0 : 0 ≤ M := by rw [hM]; positivity
  have term : ∀ k : ℕ, spread 0 T (pairAt (S (r + 1 / r)) ((2 * k + 1) * T)) ≤ M * Q ^ k := fun k => by
    have e : pairAt (S (r + 1 / r)) ((2 * k + 1) * T) = fun s => pairAt A ((2 * k + 1) * T) s - pairAt B ((2 * k + 1) * T) s := by
      funext s; simp only [pairAt, flow]; ring
    rw [e]
    refine (spread_diff_le T0.le (pairAt_continuous cA _) (pairAt_continuous cB _) θ0).trans ?_
    have h1 := mul_le_mul_of_nonneg_left (slow k) (by positivity : 0 ≤ 1 + θ)
    have h2 := mul_le_mul_of_nonneg_left (fast k) (by positivity : 0 ≤ 1 + 1 / θ)
    calc _ ≤ (1 + θ) * (d ^ 2 * (r ^ 4 * (4 * T ^ 6 / 45)) * Q ^ k) + (1 + 1 / θ) * (d ^ 2 * (2 * (r * T)) * Q ^ k) := add_le_add h1 h2
      _ = _ := by rw [hM]; ring
  have up := hasSum_le term (unitSym_bounds g0 T0).1.hasSum ((hasSum_geometric_of_lt_one Q0.le Q1).mul_left M)
  refine up.trans ?_
  have inv : (1 - Q)⁻¹ ≤ (1 + 4 * (r * T)) / (4 * (r * T)) := by
    rw [← inv_div]; exact inv_anti₀ (by positivity) Q2
  refine (mul_le_mul_of_nonneg_left inv M0).trans (le_of_eq ?_)
  rw [hM, hd]
  field_simp
  ring

/-- The friction decides about `r`: a larger friction `r + 1/r` has a smaller `r`. -/
theorem root_anti {r r' : ℝ} (r0 : 0 < r) (r0' : 0 < r') (r1' : r' < 1) (h : r + 1 / r ≤ r' + 1 / r') : r' ≤ r := by
  by_contra hc
  have h1 : 0 < r' - r := by linarith [not_le.mp hc]
  have h2 : r * r' < 1 := by nlinarith
  have h3 : r' + 1 / r' - (r + 1 / r) = -((r' - r) * (1 - r * r') / (r * r')) := by field_simp; ring
  have h4 : 0 < (r' - r) * (1 - r * r') / (r * r') := div_pos (mul_pos h1 (by linarith)) (by positivity)
  linarith

/-- The same bound holds in every direction with a precision `lam ≤ 1`. -/
theorem slow_upper_all (r0 : 0 < r) (r1 : r < 1) (T0 : 0 < T) (θ0 : 0 < θ) {lam : ℝ} (l0 : 0 < lam) (l1 : lam ≤ 1) :
    symExcess (r + 1 / r) T lam ≤ (1 + 4 * (r * T)) / (1 - r ^ 2) ^ 2 * ((1 + θ) * ((r * T) ^ 5 / 45) + (1 + 1 / θ) * (r ^ 2 / 2)) := by
  have s0 : 0 < √lam := Real.sqrt_pos.mpr l0
  have s1 : √lam ≤ 1 := Real.sqrt_le_one.mpr l1
  have g2 : 2 < r + 1 / r := by
    have : r + 1 / r - 2 = (1 - r) ^ 2 / r := by field_simp; ring
    linarith [show 0 < (1 - r) ^ 2 / r from div_pos (pow_pos (by linarith) 2) r0]
  have g3 : r + 1 / r ≤ (r + 1 / r) / √lam := by rw [le_div_iff₀ s0]; nlinarith
  obtain ⟨r', r0', r1', e, -, -⟩ := friction_root (g2.trans_le g3)
  have rr := root_anti r0 r0' r1' (by rw [e]; exact g3)
  have a1 : r' * (T * √lam) ≤ r * T := by
    calc r' * (T * √lam) ≤ r * (T * 1) := by gcongr
      _ = _ := by ring
  have h := slow_upper r0' r1' (mul_pos T0 s0) θ0
  rw [e] at h
  refine h.trans ?_
  have u0 : 0 < 1 - r ^ 2 := by nlinarith
  have u1 : r' ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ r0'.le rr 2
  have b0 : 0 < r' * (T * √lam) := by positivity
  refine mul_le_mul (div_le_div₀ (by positivity) (by linarith) (pow_pos u0 2) (pow_le_pow_left₀ u0.le (by linarith) 2)) ?_ (by positivity) (by positivity)
  gcongr

/-! ### The design -/

/-- **A design with a very large friction.** Its excess is at most `ε` in every direction, and a draw costs at most about `2 κ / (45 ε)^(1/5)`
passes through the data. -/
theorem slow_design (hκ : 1 ≤ κ) (η0 : 0 < η) (η1 : η ≤ 1) (hε : 0 < ε) (ε1 : ε ≤ (η / 32) ^ 5 / 45) : ∃ γ T, 0 < γ ∧ 0 < T ∧
    (∀ lam, 0 < lam → lam ≤ 1 → symExcess γ T lam ≤ ε) ∧ 45 * ε * (drawTime γ κ / T) ^ 5 ≤ (1 + η) * (32 * κ ^ 5) := by
  have k0 : 0 < κ := one_pos.trans_le hκ
  obtain ⟨a, ha⟩ : ∃ a, a = (45 * ε / (1 + η / 2)) ^ (1 / 5 : ℝ) := ⟨_, rfl⟩
  have a0 : 0 < a := by rw [ha]; positivity
  have a5 : a ^ 5 * (1 + η / 2) = 45 * ε := by rw [ha, fifth_root (by positivity)]; field_simp
  have a1 : a ≤ η / 32 := by
    refine (pow_le_pow_iff_left₀ a0.le (by positivity) (by norm_num : (5 : ℕ) ≠ 0)).mp ?_
    have : 0 < a ^ 5 := by positivity
    nlinarith
  -- the limit of a very small `r`
  have l1 : Tendsto (fun r : ℝ => (1 + 4 * a) / (1 - r ^ 2) ^ 2 * ((1 + η / 8) * (a ^ 5 / 45) + (1 + 1 / (η / 8)) * (r ^ 2 / 2))) (𝓝 0)
      (𝓝 ((1 + 4 * a) / (1 - 0 ^ 2) ^ 2 * ((1 + η / 8) * (a ^ 5 / 45) + (1 + 1 / (η / 8)) * (0 ^ 2 / 2)))) := by
    have c1 : ContinuousAt (fun r : ℝ => (1 - r ^ 2) ^ 2) 0 := by fun_prop
    have n : (1 - (0 : ℝ) ^ 2) ^ 2 ≠ 0 := by norm_num
    have c2 : ContinuousAt (fun r : ℝ => (1 + 4 * a) / (1 - r ^ 2) ^ 2) 0 := continuousAt_const.div c1 n
    have c3 : ContinuousAt (fun r : ℝ => (1 + η / 8) * (a ^ 5 / 45) + (1 + 1 / (η / 8)) * (r ^ 2 / 2)) 0 := by fun_prop
    exact (c2.mul c3).tendsto
  have l2 : Tendsto (fun r : ℝ => (1 + r ^ 2) ^ 5 * (1 + η / 2)) (𝓝 0) (𝓝 ((1 + 0 ^ 2) ^ 5 * (1 + η / 2))) :=
    (by fun_prop : Continuous fun r : ℝ => (1 + r ^ 2) ^ 5 * (1 + η / 2)).tendsto 0
  have v1 : (1 + 4 * a) / (1 - 0 ^ 2) ^ 2 * ((1 + η / 8) * (a ^ 5 / 45) + (1 + 1 / (η / 8)) * (0 ^ 2 / 2)) < ε := by
    have h1 : (1 + 4 * a) / (1 - 0 ^ 2) ^ 2 * ((1 + η / 8) * (a ^ 5 / 45) + (1 + 1 / (η / 8)) * (0 ^ 2 / 2)) =
        (1 + 4 * a) * (1 + η / 8) * (a ^ 5 / 45) := by ring
    have h2 : (1 + 4 * a) * (1 + η / 8) < 1 + η / 2 := by nlinarith
    have h3 : 0 < a ^ 5 / 45 := by positivity
    rw [h1]
    calc (1 + 4 * a) * (1 + η / 8) * (a ^ 5 / 45) < (1 + η / 2) * (a ^ 5 / 45) := mul_lt_mul_of_pos_right h2 h3
      _ = ε := by linarith
  have v2 : (1 + 0 ^ 2) ^ 5 * (1 + η / 2) < 1 + η := by norm_num; linarith
  obtain ⟨r, ⟨h1, h2⟩, r0, r1⟩ := ((((l1.eventually_lt_const v1).and (l2.eventually_lt_const v2)).filter_mono nhdsWithin_le_nhds).and
    (Ioo_mem_nhdsGT (zero_lt_one (α := ℝ)))).exists
  have T0 : 0 < a / r := div_pos a0 r0
  have rT : r * (a / r) = a := by field_simp
  have g0 : 0 < r + 1 / r := by positivity
  refine ⟨r + 1 / r, a / r, g0, T0, fun lam p0 p1 => ?_, ?_⟩
  · have h := slow_upper_all r0 r1 T0 (by positivity : 0 < η / 8) p0 p1
    rw [rT] at h
    exact h.trans h1.le
  · have g1 : 1 ≤ r + 1 / r := by linarith [(one_lt_div r0).mpr r1]
    have d : drawTime (r + 1 / r) κ = 2 * (r + 1 / r) * κ := by
      refine max_eq_left ?_
      have b1 : 1 / (r + 1 / r) ≤ 1 := (div_le_one g0).mpr g1
      nlinarith
    have e : drawTime (r + 1 / r) κ / (a / r) = 2 * κ * (1 + r ^ 2) / a := by rw [d]; field_simp; ring
    rw [e, ← a5]
    calc a ^ 5 * (1 + η / 2) * (2 * κ * (1 + r ^ 2) / a) ^ 5 = (1 + r ^ 2) ^ 5 * (1 + η / 2) * (32 * κ ^ 5) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h2.le (by positivity)

end RTS.EpochCost
