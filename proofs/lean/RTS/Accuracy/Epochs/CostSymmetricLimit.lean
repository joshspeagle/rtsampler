import RTS.Accuracy.Epochs.CostDoubleEpoch
import RTS.Accuracy.Epochs.CostResponses
import RTS.Accuracy.Epochs.CostSymmetric

/-!
# The price of symmetric epochs, part 6: small steps (paper: `app:epochs`, online appendix: `prop:f-symmetric`)

`symStepExcess γ h m B` in `CostDoubleEpoch.lean` is the relative excess of the variance at the ends of symmetric epochs for steps of the size
`h`. If `h → 0` and the time `m h` of an epoch converges to `T`, then it converges to `symExcess γ T lam` (`symmetric_excess_limit`), for batches of
any sizes.

The excess is a series over the later double epochs. Each term converges by Riemann sums (`pairSpread_limit`), and the terms have a common
geometric bound by `response_bound` in `CostResponses.lean`.
-/

open Filter Topology Finset Matrix

namespace RTS.EpochCost

open EpoHeat Langevin RefreshExpansion

variable {γ T : ℝ} {h : ℕ → ℝ} {m : ℕ → ℕ}

/-! ### Riemann sums -/

/-- A Riemann sum with perturbed values. -/
theorem riemann_error {F : ℝ → ℝ} (cF : Continuous F) {f : ℕ → ℝ} {K e h : ℝ} (K0 : 0 ≤ K) (h0 : 0 < h) {n : ℕ}
    (hK : ∀ x y, 0 ≤ x → x ≤ y → y ≤ n * h → |F y - F x| ≤ K * (y - x)) (hf : ∀ i < n, |f i - F (i * h)| ≤ e) :
    |h * ∑ i ∈ range n, f i - ∫ s in (0 : ℝ)..n * h, F s| ≤ n * h * (e + K * h) := by
  have h1 := riemann_lip cF K0 h0 n hK
  have h2 : |∑ i ∈ range n, f i - ∑ i ∈ range n, F (i * h)| ≤ n * e := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ e fun i hi => hf i (mem_range.mp hi)).trans_eq ?_)
    rw [card_range, nsmul_eq_mul]
  have e1 : h * ∑ i ∈ range n, f i - ∫ s in (0 : ℝ)..n * h, F s =
      h * (∑ i ∈ range n, f i - ∑ i ∈ range n, F (i * h)) - ((∫ s in (0 : ℝ)..n * h, F s) - h * ∑ i ∈ range n, F (i * h)) := by ring
  rw [e1]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_pos h0]
  calc h * |∑ i ∈ range n, f i - ∑ i ∈ range n, F (i * h)| + |(∫ s in (0 : ℝ)..n * h, F s) - h * ∑ i ∈ range n, F (i * h)| ≤
        h * (n * e) + K * h ^ 2 * n := add_le_add (mul_le_mul_of_nonneg_left h2 h0.le) h1
    _ = _ := by ring

/-- On a bounded interval `S γ` is bounded and has a Lipschitz constant. -/
theorem S_lipschitz (γ R : ℝ) : ∃ K, 0 ≤ K ∧ (∀ x, -1 ≤ x → x ≤ R → |S γ x| ≤ K) ∧
    ∀ x y, -1 ≤ x → x ≤ y → y ≤ R → |S γ y - S γ x| ≤ K * (y - x) := by
  have cC := continuous_C γ
  have cS := continuous_S γ
  obtain ⟨K1, h1⟩ := isCompact_Icc.exists_bound_of_continuousOn (cS.continuousOn (s := Set.Icc (-1) R))
  obtain ⟨K2, h2⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((by fun_prop : Continuous fun t => C γ t - γ * S γ t).continuousOn (s := Set.Icc (-1) R))
  refine ⟨max 0 (max K1 K2), le_max_left _ _, fun x hx xR => (h1 x ⟨hx, xR⟩).trans ((le_max_left _ _).trans (le_max_right _ _)), fun x y hx xy yR => ?_⟩
  have b : ∀ t ∈ Set.Icc x y, |C γ t - γ * S γ t| ≤ max 0 (max K1 K2) := fun t ht =>
    (h2 t ⟨hx.trans ht.1, ht.2.trans yR⟩).trans ((le_max_right _ _).trans (le_max_right _ _))
  have u := mono_upto (f := fun t => max 0 (max K1 K2) * t - S γ t) (f' := fun t => max 0 (max K1 K2) * 1 - (C γ t - γ * S γ t))
    (fun t => ((hasDerivAt_id t).const_mul _).sub (hasDerivAt_S γ t)) (by fun_prop) xy fun t ht => by linarith [(abs_le.mp (b t ht)).2]
  have d := mono_upto (f := fun t => max 0 (max K1 K2) * t + S γ t) (f' := fun t => max 0 (max K1 K2) * 1 + (C γ t - γ * S γ t))
    (fun t => ((hasDerivAt_id t).const_mul _).add (hasDerivAt_S γ t)) (by fun_prop) xy fun t ht => by linarith [(abs_le.mp (b t ht)).1]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **The spread of the responses of one double epoch** converges to the spread of `S (t + s) + S (t - s)` with `t = (2 k + 1) T`. -/
theorem pairSpread_limit (hγ : 0 < γ) (hpos : ∀ j, 0 < h j) (h0 : Tendsto h atTop (𝓝 0)) (T0 : 0 < T)
    (hm : Tendsto (fun j => (m j : ℝ) * h j) atTop (𝓝 T)) (k : ℕ) :
    Tendsto (fun j => pairSpread γ (h j) (m j) k) atTop (𝓝 (spread 0 T (pairAt (S γ) ((2 * k + 1) * T)))) := by
  have cS := continuous_S γ
  obtain ⟨e, le, he⟩ := response_limit hγ hpos h0 hm (k + 1)
  obtain ⟨K, K0, hK, hL⟩ := S_lipschitz γ ((2 * k + 2) * (T + 1))
  -- the function that the responses follow, with its turning point at `t j`
  let F : ℝ × ℝ → ℝ → ℝ := fun x s => S γ (x.1 + s) + S γ (x.1 - x.2 - s)
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℝ, t = fun j => (2 * (k : ℝ) + 1) * (m j * h j) := ⟨_, rfl⟩
  have lt : Tendsto t atTop (𝓝 ((2 * k + 1) * T)) := by rw [ht]; exact hm.const_mul _
  have cF : ∀ x, Continuous (F x) := fun x => by simp only [F]; fun_prop
  have lim : ∀ G : (ℝ × ℝ) × ℝ → ℝ → ℝ, Continuous G.uncurry →
      Tendsto (fun j => ∫ s in (0 : ℝ)..m j * h j, G ((t j, h j), m j * h j) s) atTop (𝓝 (∫ s in (0 : ℝ)..T, G (((2 * k + 1) * T, 0), T) s)) := fun G cG => by
    have c := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ := MeasureTheory.volume) (a₀ := 0) cG
      (continuous_snd (X := ℝ × ℝ) (Y := ℝ))
    exact (c.tendsto (((2 * k + 1) * T, 0), T)).comp ((lt.prodMk_nhds h0).prodMk_nhds hm)
  have l1 := lim (fun x s => F x.1 s) (by simp only [F]; unfold Function.uncurry; fun_prop)
  have l2 := lim (fun x s => F x.1 s ^ 2) (by simp only [F]; unfold Function.uncurry; fun_prop)
  have lh : Tendsto (fun j => (m j : ℝ) * h j * (2 * e j + 2 * K * h j)) atTop (𝓝 0) := by
    simpa using hm.mul ((le.const_mul 2).add (h0.const_mul (2 * K)))
  have lh2 : Tendsto (fun j => (m j : ℝ) * h j * (2 * e j * (2 * e j + 4 * K) + 8 * K ^ 2 * h j)) atTop (𝓝 0) := by
    simpa using hm.mul (((le.const_mul 2).mul ((le.const_mul 2).add_const (4 * K))).add (h0.const_mul (8 * K ^ 2)))
  have all : ∀ᶠ j in atTop, |h j * ∑ i ∈ range (m j), pairResp γ (h j) (m j) k i / h j - ∫ s in (0 : ℝ)..m j * h j, F (t j, h j) s| ≤
        m j * h j * (2 * e j + 2 * K * h j) ∧
      |h j * ∑ i ∈ range (m j), (pairResp γ (h j) (m j) k i / h j) ^ 2 - ∫ s in (0 : ℝ)..m j * h j, F (t j, h j) s ^ 2| ≤
        m j * h j * (2 * e j * (2 * e j + 4 * K) + 8 * K ^ 2 * h j) := by
    filter_upwards [he, hm.eventually_lt_const (show T < T + 1 by linarith), h0.eventually_lt_const one_pos] with j h1 h2 h3
    have hp := hpos j
    have M0 : 0 ≤ (m j : ℝ) * h j := by positivity
    have k0 : (0 : ℝ) ≤ k := by positivity
    have tj : t j = (2 * (k : ℝ) + 1) * (m j * h j) := by rw [ht]
    -- both arguments stay in the interval of `S_lipschitz`
    have in1 : ∀ s, 0 ≤ s → s ≤ m j * h j → -1 ≤ t j + s ∧ t j + s ≤ (2 * k + 2) * (T + 1) := fun s s0 s1 => by
      rw [tj]; constructor
      · have : 0 ≤ (2 * (k : ℝ) + 1) * (m j * h j) := by positivity
        linarith
      · nlinarith
    have in2 : ∀ s, 0 ≤ s → s ≤ m j * h j → -1 ≤ t j - h j - s ∧ t j - h j - s ≤ (2 * k + 2) * (T + 1) := fun s s0 s1 => by
      rw [tj]; constructor
      · nlinarith [mul_nonneg k0 M0]
      · nlinarith
    have bF : ∀ s, 0 ≤ s → s ≤ m j * h j → |F (t j, h j) s| ≤ 2 * K := fun s s0 s1 => by
      have a := in1 s s0 s1; have b := in2 s s0 s1
      exact (abs_add_le _ _).trans ((add_le_add (hK _ a.1 a.2) (hK _ b.1 b.2)).trans_eq (by ring))
    have lF : ∀ x y, 0 ≤ x → x ≤ y → y ≤ m j * h j → |F (t j, h j) y - F (t j, h j) x| ≤ 2 * K * (y - x) := fun x y x0 xy y1 => by
      have a := hL (t j + x) (t j + y) (in1 x x0 (xy.trans y1)).1 (by linarith) (in1 y (x0.trans xy) y1).2
      have b := hL (t j - h j - y) (t j - h j - x) (in2 y (x0.trans xy) y1).1 (by linarith) (in2 x x0 (xy.trans y1)).2
      rw [abs_sub_comm] at b
      calc _ = |(S γ (t j + y) - S γ (t j + x)) + (S γ (t j - h j - y) - S γ (t j - h j - x))| := by simp only [F]; congr 1; ring
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add a b)
        _ = _ := by ring
    have near : ∀ i < m j, |pairResp γ (h j) (m j) k i / h j - F (t j, h j) (i * h j)| ≤ 2 * e j := fun i hi => by
      have g1 := h1 ((m j + m j) * k + (m j + i)) (by rw [mul_add_one]; omega)
      have g2 := h1 ((m j + m j) * k + (m j - 1 - i)) (by rw [mul_add_one]; omega)
      have e1 : (((m j + m j) * k + (m j + i) : ℕ) : ℝ) * h j = t j + i * h j := by rw [tj]; push_cast; ring
      have e2 : (((m j + m j) * k + (m j - 1 - i) : ℕ) : ℝ) * h j = t j - h j - i * h j := by
        rw [tj, Nat.cast_add, Nat.cast_sub (by omega : i ≤ m j - 1), Nat.cast_sub (by omega : 1 ≤ m j)]; push_cast; ring
      rw [e1] at g1
      rw [e2] at g2
      calc _ = |(resp γ (h j) ((m j + m j) * k + (m j + i)) / h j - S γ (t j + i * h j)) +
            (resp γ (h j) ((m j + m j) * k + (m j - 1 - i)) / h j - S γ (t j - h j - i * h j))| := by
              simp only [F, pairResp]; congr 1; ring
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add g1 g2)
        _ = _ := by ring
    have im : ∀ i < m j, (i : ℝ) * h j ≤ m j * h j := fun i hi => mul_le_mul_of_nonneg_right (by exact_mod_cast hi.le) hp.le
    refine ⟨riemann_error (cF _) (by positivity) hp lF near, riemann_error ((cF _).pow 2) (by positivity) hp (fun x y x0 xy y1 => ?_) fun i hi => ?_⟩
    · have a := bF x x0 (xy.trans y1); have b := bF y (x0.trans xy) y1
      simp only [Pi.pow_apply]
      rw [sq_sub_sq, abs_mul]
      calc _ ≤ (2 * K + 2 * K) * (2 * K * (y - x)) := mul_le_mul ((abs_add_le _ _).trans (add_le_add b a)) (lF x y x0 xy y1) (abs_nonneg _) (by positivity)
        _ = _ := by ring
    · have a := bF (i * h j) (by positivity) (im i hi)
      have g := near i hi
      simp only [Pi.pow_apply]
      obtain ⟨X, hX⟩ : ∃ X, X = pairResp γ (h j) (m j) k i / h j := ⟨_, rfl⟩
      obtain ⟨Y, hY⟩ : ∃ Y, Y = F (t j, h j) (i * h j) := ⟨_, rfl⟩
      rw [← hX, ← hY] at g ⊢
      rw [← hY] at a
      have s1 : |X + Y| ≤ 2 * e j + 4 * K := by
        calc |X + Y| = |(X - Y) + 2 * Y| := by congr 1; ring
          _ ≤ |X - Y| + |2 * Y| := abs_add_le _ _
          _ ≤ _ := by rw [abs_mul, abs_two]; linarith
      rw [sq_sub_sq, abs_mul, mul_comm (2 * e j)]
      exact mul_le_mul s1 g (abs_nonneg _) ((abs_nonneg _).trans s1)
  have y1 : Tendsto (fun j => h j * ∑ i ∈ range (m j), pairResp γ (h j) (m j) k i / h j) atTop (𝓝 (∫ s in (0 : ℝ)..T, F ((2 * k + 1) * T, 0) s)) := by
    have := (squeeze_zero_norm' (by filter_upwards [all] with j hj using hj.1) lh).add l1
    rw [zero_add] at this
    exact this.congr fun j => by simp
  have y2 : Tendsto (fun j => h j * ∑ i ∈ range (m j), (pairResp γ (h j) (m j) k i / h j) ^ 2) atTop
      (𝓝 (∫ s in (0 : ℝ)..T, F ((2 * k + 1) * T, 0) s ^ 2)) := by
    have := (squeeze_zero_norm' (by filter_upwards [all] with j hj using hj.2) lh2).add l2
    rw [zero_add] at this
    exact this.congr fun j => by simp
  have fin := (hm.mul y2).sub (y1.pow 2)
  have e1 : T * (∫ s in (0 : ℝ)..T, F ((2 * k + 1) * T, 0) s ^ 2) - (∫ s in (0 : ℝ)..T, F ((2 * k + 1) * T, 0) s) ^ 2 =
      spread 0 T (pairAt (S γ) ((2 * k + 1) * T)) := by simp [spread, F, pairAt]
  rw [e1] at fin
  refine fin.congr fun j => ?_
  have := (hpos j).ne'
  rw [pairSpread, ← sum_div, mul_div_cancel₀ _ this]
  simp only [div_pow]
  rw [← sum_div]
  field_simp

/-! ### The excess -/

/-- The sum over all later double epochs converges to `unitSym γ T`. -/
theorem pair_sum_limit (hγ : 0 < γ) (hpos : ∀ j, 0 < h j) (h0 : Tendsto h atTop (𝓝 0)) (T0 : 0 < T)
    (hm : Tendsto (fun j => (m j : ℝ) * h j) atTop (𝓝 T)) :
    Tendsto (fun j => ∑' k, pairSpread γ (h j) (m j) k) atTop (𝓝 (unitSym γ T)) := by
  obtain ⟨r, r0, r1, C, C0, hC⟩ := response_bound hγ hpos h0 T0 hm
  refine tendsto_tsum_of_dominated_convergence (bound := fun k => (T + 1) ^ 2 * (4 * C ^ 2) * r ^ k)
    ((summable_geometric_of_lt_one r0.le r1).mul_left _) (fun k => pairSpread_limit hγ hpos h0 T0 hm k) ?_
  filter_upwards [hC, hm.eventually_lt_const (show T < T + 1 by linarith)] with j h1 h2 k
  have hp := hpos j
  have rk : 0 < r ^ k := by positivity
  have rk1 : r ^ k ≤ 1 := pow_le_one₀ r0.le r1.le
  have M0 : 0 ≤ (m j : ℝ) * h j := by positivity
  have c : ∀ i ∈ range (m j), pairResp γ (h j) (m j) k i ^ 2 ≤ (2 * (C * r ^ k * h j)) ^ 2 := fun i hi => by
    have hi' := mem_range.mp hi
    refine sq_le_sq' ?_ ?_ <;> (rw [pairResp]) <;>
      linarith [abs_le.mp (h1 k (m j + i) (by omega)), abs_le.mp (h1 k (m j - 1 - i) (by omega)),
        (abs_le.mp (h1 k (m j + i) (by omega))).1, (abs_le.mp (h1 k (m j - 1 - i) (by omega))).1,
        (abs_le.mp (h1 k (m j + i) (by omega))).2, (abs_le.mp (h1 k (m j - 1 - i) (by omega))).2]
  rw [Real.norm_of_nonneg (pairSpread_nonneg k), pairSpread]
  calc _ ≤ (m j : ℝ) * ∑ i ∈ range (m j), pairResp γ (h j) (m j) k i ^ 2 := sub_le_self _ (sq_nonneg _)
    _ ≤ m j * (m j * (2 * (C * r ^ k * h j)) ^ 2) := by
      refine mul_le_mul_of_nonneg_left ((sum_le_card_nsmul _ _ _ c).trans_eq ?_) (Nat.cast_nonneg _)
      rw [card_range, nsmul_eq_mul]
    _ = (m j * h j) ^ 2 * (4 * C ^ 2) * (r ^ k * r ^ k) := by ring
    _ ≤ (T + 1) ^ 2 * (4 * C ^ 2) * (r ^ k * 1) := by gcongr
    _ = _ := by ring

/-- **Symmetric epochs for small steps**: when `h → 0` and `m h → T`, the relative excess of the variance at the ends of the double epochs converges to
`symExcess γ T lam` in a direction with the precision `lam`, for batches of any sizes. -/
theorem symmetric_excess_limit {B : ℕ → ℕ} {lam : ℝ} (hγ : 0 < γ) (l0 : 0 < lam) (hpos : ∀ j, 0 < h j) (h0 : Tendsto h atTop (𝓝 0)) (T0 : 0 < T)
    (hm : Tendsto (fun j => (m j : ℝ) * h j) atTop (𝓝 T)) (hB : ∀ j, 1 ≤ B j) :
    Tendsto (fun j => symStepExcess (γ / √lam) (h j * √lam) (m j) (B j)) atTop (𝓝 (symExcess γ T lam)) := by
  have s0 : 0 < √lam := Real.sqrt_pos.mpr l0
  have p := pair_sum_limit (T := T * √lam) (h := fun j => h j * √lam) (m := m) (div_pos hγ s0) (fun j => mul_pos (hpos j) s0)
    (by simpa using h0.mul_const √lam) (mul_pos T0 s0) ((hm.mul_const √lam).congr fun j => by ring)
  -- the number of data grows without bound
  have small : Tendsto (fun j => ((m j : ℝ) * B j)⁻¹) atTop (𝓝 0) := by
    have l : Tendsto (fun j => h j / (m j * h j)) atTop (𝓝 0)  := by
      have := h0.div hm T0.ne'
      rw [zero_div] at this
      exact this
    refine squeeze_zero' (.of_forall fun j => by positivity) ?_ l
    filter_upwards [hm.eventually_const_lt T0] with j hj
    have hp := hpos j
    have m0 : 0 < (m j : ℝ) := lt_of_mul_lt_mul_right (by rw [zero_mul]; exact hj) hp.le
    have b1 : (1 : ℝ) ≤ B j := by exact_mod_cast hB j
    rw [show h j / (m j * h j) = (m j : ℝ)⁻¹ by field_simp]
    exact inv_anti₀ m0 (le_mul_of_one_le_right m0.le b1)
  have f : Tendsto (fun j => (m j * B j : ℝ) / (m j * B j - 1)) atTop (𝓝 1) := by
    have l := (small.const_sub 1).inv₀ (by norm_num)
    rw [sub_zero, inv_one] at l
    refine l.congr' ?_
    filter_upwards [hm.eventually_const_lt T0] with j hj
    have m0 : 0 < (m j : ℝ) := lt_of_mul_lt_mul_right (by rw [zero_mul]; exact hj) (hpos j).le
    have b0 : (0 : ℝ) < B j := by exact_mod_cast (hB j)
    have n0 : (m j : ℝ) * B j ≠ 0 := (mul_pos m0 b0).ne'
    rw [show 1 - ((m j : ℝ) * B j)⁻¹ = (m j * B j - 1) / (m j * B j) by field_simp, inv_div]
  have := f.mul p
  rw [one_mul] at this
  exact this

end RTS.EpochCost
