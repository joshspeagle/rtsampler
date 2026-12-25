import RTS.Accuracy.Epochs.CostSymmetric

/-!
# The price of symmetric epochs, part 8: long epochs with a large friction (online appendix: `prop:f-symmetric`)

The bounds in `CostSymmetric.lean` are sharp only for short epochs. This file treats epochs of a duration `T ≥ 1/2` with a large friction. We write
the friction as `γ = r + 1/r` with `0 < r < 1`. The flow then consists of the exponentials `exp (-r t)` and `exp (-t/r)` (`eigen`), and the second
one is negligible after the time one.

* `slow_short`: if `r` is small, then the excess is at least `(r T)⁵ exp (-8 r T) / 45` up to a factor close to one. The proof sums over all double
  epochs except the first one.
* `slow_long`: if `r T` is not small, then the first double epoch alone gives a lower bound that does not depend on `r`.
* `large_friction`: for a large friction and a small excess the excess is therefore at least `(1 - η) (T/γ)⁵ / 45`.
-/

open Filter Topology Set

namespace RTS.EpochCost

open EpoHeat Langevin

/-! ### The flow for a large friction -/

/-- If `μ² - γ μ + 1 = 0`, then `C - μ S` decays like `exp (-μ t)`. -/
theorem eigen {γ μ : ℝ} (h : μ ^ 2 - γ * μ + 1 = 0) (t : ℝ) : C γ t - μ * S γ t = Real.exp (-(μ * t)) := by
  have d : ∀ t, HasDerivAt (fun t => Real.exp (μ * t) * (C γ t - μ * S γ t)) 0 t := fun t => by
    have h1 := (((hasDerivAt_id t).const_mul μ).exp).mul ((hasDerivAt_C γ t).sub ((hasDerivAt_S γ t).const_mul μ))
    refine h1.congr_deriv ?_
    simp only [id, Pi.sub_apply]
    linear_combination (-(Real.exp (μ * t)) * S γ t) * h
  have c := is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) t 0
  simp only [mul_zero, Real.exp_zero, C_zero, S_zero, sub_zero, mul_one] at c
  calc C γ t - μ * S γ t = Real.exp (-(μ * t)) * (Real.exp (μ * t) * (C γ t - μ * S γ t)) := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ = _ := by rw [c, mul_one]

section slow

variable {r t T η a : ℝ}

theorem slow_eigen (r0 : 0 < r) (t : ℝ) :
    C (r + 1 / r) t - r * S (r + 1 / r) t = Real.exp (-(r * t)) ∧ C (r + 1 / r) t - 1 / r * S (r + 1 / r) t = Real.exp (-(1 / r * t)) :=
  ⟨eigen (by field_simp; ring) t, eigen (by field_simp; ring) t⟩

/-- The slope of the response. -/
theorem slow_slope (r0 : 0 < r) (t : ℝ) : (1 / r - r) * (C (r + 1 / r) t - (r + 1 / r) * S (r + 1 / r) t) =
    1 / r * Real.exp (-(1 / r * t)) - r * Real.exp (-(r * t)) := by
  obtain ⟨h1, h2⟩ := slow_eigen r0 t
  rw [← h1, ← h2]; ring

/-- The second derivative of the response. -/
theorem slow_acc (r0 : 0 < r) (t : ℝ) : (1 / r - r) * acc (r + 1 / r) t =
    r ^ 2 * Real.exp (-(r * t)) - (1 / r) ^ 2 * Real.exp (-(1 / r * t)) := by
  obtain ⟨h1, h2⟩ := slow_eigen r0 t
  have : r * (1 / r) = 1 := by field_simp
  rw [← h1, ← h2, acc]
  obtain ⟨x, hx⟩ : ∃ x, x = 1 / r := ⟨_, rfl⟩
  rw [← hx] at this ⊢
  linear_combination ((x - r) * S (r + x) t) * this

/-- After the time one the second derivative is at least `(1 - η) r³ exp (-r t)`. -/
theorem slow_acc_ge (r0 : 0 < r) (r1 : r < 1) (η1 : η ≤ 1) (hr : (1 / r) ^ 4 * Real.exp (r - 1 / r) ≤ η) (ht : 1 ≤ t) :
    (1 - η) * r ^ 3 * Real.exp (-(r * t)) ≤ acc (r + 1 / r) t := by
  obtain ⟨x, hx⟩ : ∃ x, x = 1 / r := ⟨_, rfl⟩
  have rx : r * x = 1 := by rw [hx]; field_simp
  have x1 : 1 < x := by rw [hx]; exact (one_lt_div r0).mpr r1
  have e := slow_acc r0 t
  rw [← hx] at hr e ⊢
  obtain ⟨A, hA⟩ : ∃ A, A = Real.exp (-(r * t)) := ⟨_, rfl⟩
  have A0 : 0 < A := by rw [hA]; exact Real.exp_pos _
  -- the fast exponential is negligible
  have fast : Real.exp (-(x * t)) ≤ A * Real.exp (r - x) := by
    rw [hA, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have b : x ^ 2 * Real.exp (-(x * t)) ≤ η * r ^ 2 * A := by
    calc x ^ 2 * Real.exp (-(x * t)) ≤ x ^ 2 * (A * Real.exp (r - x)) := mul_le_mul_of_nonneg_left fast (by positivity)
      _ = (r * x) ^ 2 * x ^ 2 * (A * Real.exp (r - x)) := by rw [rx]; ring
      _ = r ^ 2 * A * (x ^ 4 * Real.exp (r - x)) := by ring
      _ ≤ r ^ 2 * A * η := mul_le_mul_of_nonneg_left hr (by positivity)
      _ = _ := by ring
  rw [← hA] at e ⊢
  have p : (1 - η) * r ^ 2 * A ≤ (x - r) * acc (r + x) t := by rw [e]; linarith
  have q : (1 - η) * r ^ 3 * A * (x - r) ≤ (1 - η) * r ^ 2 * A := by
    have : 0 ≤ (1 - η) * r ^ 2 * A := mul_nonneg (mul_nonneg (by linarith) (by positivity)) A0.le
    calc (1 - η) * r ^ 3 * A * (x - r) = (1 - η) * r ^ 2 * A * (r * x - r ^ 2) := by ring
      _ ≤ (1 - η) * r ^ 2 * A * 1 := mul_le_mul_of_nonneg_left (by rw [rx]; nlinarith) this
      _ = _ := mul_one _
  exact le_of_mul_le_mul_left (by linarith : (x - r) * ((1 - η) * r ^ 3 * A) ≤ (x - r) * acc (r + x) t) (by linarith)

/-- **Epochs that are short compared with the friction**: the sum over all double epochs except the first one. -/
theorem slow_short (r0 : 0 < r) (r1 : r < 1) (η1 : η ≤ 1) (hr : (1 / r) ^ 4 * Real.exp (r - 1 / r) ≤ η) (hT : 1 / 2 ≤ T) :
    (1 - η) ^ 2 * (r * T) ^ 5 * Real.exp (-(8 * (r * T))) / 45 ≤ unitSym (r + 1 / r) T := by
  have T0 : 0 < T := by linarith
  have g0 : 0 < r + 1 / r := by positivity
  have cC := continuous_C (r + 1 / r)
  have cS := continuous_S (r + 1 / r)
  have s := (unitSym_bounds g0 T0).1
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = Real.exp (-(4 * (r * T))) := ⟨_, rfl⟩
  have Q0 : 0 < Q := by rw [hQ]; exact Real.exp_pos _
  have Q1 : Q < 1 := by rw [hQ]; exact Real.exp_lt_one_iff.mpr (by nlinarith [mul_pos r0 T0])
  have Q2 : 1 - Q ≤ 4 * (r * T) := by rw [hQ]; linarith [Real.add_one_le_exp (-(4 * (r * T)))]
  have term : ∀ k : ℕ, (1 - η) ^ 2 * r ^ 6 * Q ^ 2 * (4 * T ^ 6 / 45) * Q ^ k ≤
      spread 0 T (pairAt (S (r + 1 / r)) ((2 * ((k + 1 : ℕ) : ℝ) + 1) * T)) := fun k => by
    obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (-(r * (2 * ((k : ℝ) + 2) * T))) := ⟨_, rfl⟩
    have E0 : 0 < E := by rw [hE]; exact Real.exp_pos _
    have EQ : E ^ 2 = Q ^ 2 * Q ^ k := by
      rw [hE, hQ, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add]
      congr 1; push_cast; ring
    have key := pair_spread_ge (a := (1 - η) * r ^ 3 * E) (t := (2 * ((k + 1 : ℕ) : ℝ) + 1) * T) (hasDerivAt_S (r + 1 / r)) (slope_deriv (r + 1 / r))
      cS (by fun_prop) (acc_continuous _) T0.le (mul_nonneg (mul_nonneg (by linarith) (by positivity)) E0.le) (.inl fun x hx => by
        have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        have x1 : 2 * ((k : ℝ) + 1) * T ≤ x := by have := hx.1; push_cast at this; linarith
        have x2 : x ≤ 2 * ((k : ℝ) + 2) * T := by have := hx.2; push_cast at this; linarith
        have x3 : 1 ≤ x := le_trans (by nlinarith) x1
        refine le_trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by linarith) (by positivity))) (slow_acc_ge r0 r1 η1 hr x3)
        rw [hE]; exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left x2 r0.le)))
    refine le_trans (le_of_eq ?_) key
    calc _ = (1 - η) ^ 2 * r ^ 6 * (Q ^ 2 * Q ^ k) * (4 * T ^ 6 / 45) := by ring
      _ = _ := by rw [← EQ]; ring
  have low := hasSum_le term ((hasSum_geometric_of_lt_one Q0.le Q1).mul_left _) ((summable_nat_add_iff 1).mpr s).hasSum
  have first := spread_nonneg (g := pairAt (S (r + 1 / r)) ((2 * ((0 : ℕ) : ℝ) + 1) * T)) T0.le (pairAt_continuous cS _)
  rw [unitSym, s.tsum_eq_zero_add]
  refine le_trans ?_ (le_trans low (le_add_of_nonneg_left first))
  have e : Real.exp (-(8 * (r * T))) = Q ^ 2 := by rw [hQ, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have rT : 0 < r * T := mul_pos r0 T0
  rw [e]
  calc (1 - η) ^ 2 * (r * T) ^ 5 * Q ^ 2 / 45 = (1 - η) ^ 2 * r ^ 6 * Q ^ 2 * (4 * T ^ 6 / 45) * (4 * (r * T))⁻¹ := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (inv_anti₀ (by linarith) Q2) (by positivity)

/-- If the derivative of `g` is at least `c` on an interval, then the spread is at least that of a linear function with the slope `c`. -/
theorem spread_slope {g g' : ℝ → ℝ} (hg : ∀ s, HasDerivAt g (g' s) s) (cg' : Continuous g') {a b c : ℝ} (hab : a ≤ b) (c0 : 0 ≤ c)
    (h : ∀ s ∈ Icc a b, c ≤ g' s) : c ^ 2 * (b - a) ^ 4 / 12 ≤ spread a b g := by
  have cg : Continuous g := continuous_iff_continuousAt.mpr fun s => (hg s).continuousAt
  have key : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → |c * y - c * x| ≤ |g y - g x| := fun x hx y hy xy => by
    have m := mono_upto (f := fun s => g s - c * s) (f' := fun s => g' s - c)
      (fun s => ((hg s).sub ((hasDerivAt_id s).const_mul c)).congr_deriv (by ring)) (by fun_prop) xy
      fun s hs => sub_nonneg.mpr (h s ⟨hx.1.trans hs.1, hs.2.trans hy.2⟩)
    have p : 0 ≤ c * y - c * x := by nlinarith
    rw [abs_of_nonneg p]
    exact le_trans (by linarith) (le_abs_self _)
  rw [← spread_linear]
  refine spread_mono hab (by fun_prop) cg fun s hs x hx => ?_
  rcases le_total x s with h | h
  · exact key x hx s hs h
  · rw [abs_sub_comm, abs_sub_comm (g s)]; exact key s hs x hx h

/-- **Epochs that are not short compared with the friction**: the response of the first double epoch has a slope of at least a multiple of `r²` on an
interval of the length `a / (4 r)`. -/
theorem slow_long (r0 : 0 < r) (r1 : r < 1) (a0 : 0 < a) (haT : a ≤ r * T)
    (hr : (1 / r) ^ 2 * Real.exp (-(a / (4 * r ^ 2))) ≤ Real.exp (-(a / 2)) * (1 - Real.exp (-a)) / 2) :
    (Real.exp (-(a / 2)) * (1 - Real.exp (-a)) / 2) ^ 2 * a ^ 4 / 3072 ≤ unitSym (r + 1 / r) T := by
  obtain ⟨c, hc⟩ : ∃ c, c = Real.exp (-(a / 2)) * (1 - Real.exp (-a)) / 2 := ⟨_, rfl⟩
  have ea : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have c0 : 0 < c := by rw [hc]; have := Real.exp_pos (-(a / 2)); have : 0 < 1 - Real.exp (-a) := by linarith
                        positivity
  have T0 : 0 < T := lt_of_mul_lt_mul_left (by rw [mul_zero]; linarith) r0.le
  have g0 : 0 < r + 1 / r := by positivity
  have cC := continuous_C (r + 1 / r)
  have cS := continuous_S (r + 1 / r)
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = a / (4 * r) := ⟨_, rfl⟩
  have δ0 : 0 < δ := by rw [hδ]; positivity
  have rδ : r * δ = a / 4 := by rw [hδ]; field_simp
  have δT : 4 * δ ≤ T := by
    refine le_of_mul_le_mul_left ?_ r0
    linarith
  obtain ⟨x, hx⟩ : ∃ x, x = 1 / r := ⟨_, rfl⟩
  have rx : r * x = 1 := by rw [hx]; field_simp
  have x1 : 1 < x := by rw [hx]; exact (one_lt_div r0).mpr r1
  have ex : a / (4 * r ^ 2) = x * δ := by rw [hx, hδ]; field_simp
  rw [← hc, ex, ← hx] at hr
  rw [← hc]
  have slope : ∀ s ∈ Icc (T - 2 * δ) (T - δ), c * r ^ 2 ≤
      (C (r + 1 / r) (T + s) - (r + 1 / r) * S (r + 1 / r) (T + s)) - (C (r + 1 / r) (T - s) - (r + 1 / r) * S (r + 1 / r) (T - s)) := fun s hs => by
    have e1 := slow_slope r0 (T + s)
    have e2 := slow_slope r0 (T - s)
    rw [← hx] at e1 e2 ⊢
    -- the slow exponentials
    have h1 : Real.exp (-(a / 2)) ≤ Real.exp (-(r * (T - s))) := Real.exp_le_exp.mpr (by nlinarith [hs.1])
    have h2 : Real.exp (-(r * (T + s))) ≤ Real.exp (-(r * (T - s))) * Real.exp (-a) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [hs.1])
    have h3 : 2 * c ≤ Real.exp (-(r * (T - s))) - Real.exp (-(r * (T + s))) := by
      calc 2 * c = Real.exp (-(a / 2)) * (1 - Real.exp (-a)) := by rw [hc]; ring
        _ ≤ Real.exp (-(r * (T - s))) * (1 - Real.exp (-a)) := mul_le_mul_of_nonneg_right h1 (by linarith)
        _ ≤ _ := by linarith
    -- the fast exponentials
    have h4 : x * Real.exp (-(x * (T - s))) ≤ r * c := by
      calc x * Real.exp (-(x * (T - s))) ≤ x * Real.exp (-(x * δ)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hs.2])) (by linarith)
        _ = r * (x ^ 2 * Real.exp (-(x * δ))) := by linear_combination (-(x * Real.exp (-(x * δ)))) * rx
        _ ≤ _ := mul_le_mul_of_nonneg_left hr r0.le
    have h5 : 0 ≤ x * Real.exp (-(x * (T + s))) := by positivity
    have h6 : r * (2 * c) ≤ r * (Real.exp (-(r * (T - s))) - Real.exp (-(r * (T + s)))) := mul_le_mul_of_nonneg_left h3 r0.le
    refine le_of_mul_le_mul_left (?_ : (x - r) * (c * r ^ 2) ≤ (x - r) * _) (by linarith)
    calc (x - r) * (c * r ^ 2) = r * c * (r * x - r ^ 2) := by ring
      _ ≤ r * c * 1 := mul_le_mul_of_nonneg_left (by rw [rx]; nlinarith) (by positivity)
      _ ≤ _ := by rw [mul_sub, e1, e2]; linarith
  have key := spread_slope (pair_deriv (hasDerivAt_S (r + 1 / r)) T) (by fun_prop) (by linarith : T - 2 * δ ≤ T - δ) (by positivity) slope
  have cP := pairAt_continuous cS T
  have first : spread 0 T (pairAt (S (r + 1 / r)) T) ≤ unitSym (r + 1 / r) T := by
    have h := (unitSym_bounds g0 T0).1.le_tsum 0 fun k _ => spread_nonneg T0.le (pairAt_continuous cS _)
    simpa [unitSym] using h
  refine le_trans (le_of_eq ?_) (key.trans ((spread_sub (by linarith) (by linarith) (by linarith) cP).trans first))
  calc c ^ 2 * a ^ 4 / 3072 = c ^ 2 * (a / 4) ^ 4 / 12 := by ring
    _ = c ^ 2 * (r * δ) ^ 4 / 12 := by rw [rδ]
    _ = _ := by ring

end slow

/-! ### Large frictions -/

/-- Every friction `γ ≥ 2` has the form `r + 1/r` with `r ≤ 1`, and `1/γ ≤ r ≤ 2/γ`. -/
theorem friction_root {γ : ℝ} (hγ : 2 < γ) : ∃ r, 0 < r ∧ r < 1 ∧ r + 1 / r = γ ∧ 1 / γ ≤ r ∧ r ≤ 2 / γ := by
  have g0 : 0 < γ := by linarith
  have q := Real.sq_sqrt (show 0 ≤ γ ^ 2 / 4 - 1 by nlinarith)
  have w0 : 0 < √(γ ^ 2 / 4 - 1) := Real.sqrt_pos.mpr (by nlinarith)
  obtain ⟨w, hw⟩ : ∃ w, w = √(γ ^ 2 / 4 - 1) := ⟨_, rfl⟩
  rw [← hw] at q w0
  obtain ⟨x, hx⟩ : ∃ x, x = γ / 2 + w := ⟨_, rfl⟩
  have x1 : 1 < x := by linarith
  have x0 : 0 < x := by linarith
  have e : x * (γ - x) = 1 := by rw [hx]; linear_combination -q
  have r1 : 1 / x = γ - x := by rw [div_eq_iff x0.ne']; linarith
  refine ⟨1 / x, by positivity, (div_lt_one x0).mpr x1, ?_, one_div_le_one_div_of_le x0 ?_, ?_⟩
  · rw [one_div_one_div, r1]; ring
  · have : 0 < 1 / x := by positivity
    linarith
  · rw [div_le_div_iff₀ x0 g0]; linarith

/-- **Long epochs with a large friction**: a small excess is at least `(1 - η) (T/γ)⁵ / 45`. -/
theorem large_friction {η : ℝ} (η0 : 0 < η) (η1 : η ≤ 1) : ∃ Γ, 0 < Γ ∧ ∃ ε₀, 0 < ε₀ ∧ ∀ γ T, Γ ≤ γ → 1 / 2 ≤ T → unitSym γ T ≤ ε₀ →
    (1 - η) * ((T / γ) ^ 5 / 45) ≤ unitSym γ T := by
  obtain ⟨a, ha⟩ : ∃ a, a = η / 16 := ⟨_, rfl⟩
  have a0 : 0 < a := by rw [ha]; positivity
  obtain ⟨c, hc⟩ : ∃ c, c = Real.exp (-(a / 2)) * (1 - Real.exp (-a)) / 2 := ⟨_, rfl⟩
  have c0 : 0 < c := by
    have h1 := Real.exp_pos (-(a / 2))
    have h2 : 0 < 1 - Real.exp (-a) := by linarith [Real.exp_lt_one_iff.mpr (show -a < 0 by linarith)]
    rw [hc]; positivity
  obtain ⟨X, hX⟩ := eventually_atTop.mp ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).eventually_le_const (show 0 < min (η / 12) c by positivity))
  obtain ⟨Y, hY⟩ : ∃ Y, Y = max (max X 1) (4 / a) := ⟨_, rfl⟩
  have Y1 : 1 ≤ Y := by rw [hY]; exact (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨2 * Y + 1, by linarith, c ^ 2 * a ^ 4 / 6144, by positivity, fun γ T hγ hT hE => ?_⟩
  have g0 : 0 < γ := by linarith
  have T0 : 0 < T := by linarith
  obtain ⟨r, r0, r1, rγ, r2, r3⟩ := friction_root (γ := γ) (by linarith)
  obtain ⟨x, hx⟩ : ∃ x, x = 1 / r := ⟨_, rfl⟩
  have xY : Y ≤ x := by
    rw [hx, le_div_iff₀ r0]
    calc Y * r ≤ Y * (2 / γ) := mul_le_mul_of_nonneg_left r3 (by linarith)
      _ ≤ 1 := by rw [mul_div_assoc', div_le_one g0]; linarith
  have x1 : 1 ≤ x := Y1.trans xY
  have small := hX x ((by rw [hY]; exact (le_max_left _ _).trans (le_max_left _ _) : X ≤ Y).trans xY)
  have cond1 : (1 / r) ^ 4 * Real.exp (r - 1 / r) ≤ η / 4 := by
    rw [← hx, sub_eq_add_neg, Real.exp_add]
    have e3 : Real.exp r ≤ 3 := (Real.exp_le_exp.mpr r1.le).trans (by linarith [Real.exp_one_lt_d9])
    calc x ^ 4 * (Real.exp r * Real.exp (-x)) = Real.exp r * (x ^ 4 * Real.exp (-x)) := by ring
      _ ≤ 3 * (η / 12) := mul_le_mul e3 (small.trans (min_le_left _ _)) (by positivity) (by norm_num)
      _ = _ := by ring
  have cond2 : (1 / r) ^ 2 * Real.exp (-(a / (4 * r ^ 2))) ≤ Real.exp (-(a / 2)) * (1 - Real.exp (-a)) / 2 := by
    rw [← hc, ← hx]
    have h1 : 4 / a ≤ x := (by rw [hY]; exact le_max_right _ _ : 4 / a ≤ Y).trans xY
    have h2 : x ≤ a / (4 * r ^ 2) := by
      have : a / (4 * r ^ 2) = x * (a * x / 4) := by rw [hx]; field_simp
      rw [this]
      have h3 : 4 ≤ a * x := by rw [div_le_iff₀ a0] at h1; linarith
      exact le_mul_of_one_le_right (by linarith) (by linarith)
    calc x ^ 2 * Real.exp (-(a / (4 * r ^ 2))) ≤ x ^ 4 * Real.exp (-x) :=
          mul_le_mul (pow_le_pow_right₀ x1 (by norm_num)) (Real.exp_le_exp.mpr (neg_le_neg h2)) (Real.exp_pos _).le (by positivity)
      _ ≤ c := small.trans (min_le_right _ _)
  rcases le_or_gt (r * T) a with h | h
  · have low := slow_short r0 r1 (by linarith : η / 4 ≤ 1) cond1 hT
    rw [rγ] at low
    refine le_trans ?_ low
    have h1 : (T / γ) ^ 5 ≤ (r * T) ^ 5 := by
      refine pow_le_pow_left₀ (by positivity) ?_ 5
      calc T / γ = 1 / γ * T := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right r2 T0.le
    have h2 : 1 - η / 2 ≤ Real.exp (-(8 * (r * T))) := by linarith [Real.add_one_le_exp (-(8 * (r * T)))]
    have h3 : 1 - η ≤ (1 - η / 4) ^ 2 * Real.exp (-(8 * (r * T))) := by
      calc 1 - η ≤ (1 - η / 2) * (1 - η / 2) := by nlinarith
        _ ≤ (1 - η / 4) ^ 2 * Real.exp (-(8 * (r * T))) := mul_le_mul (by nlinarith) h2 (by linarith) (by positivity)
    calc (1 - η) * ((T / γ) ^ 5 / 45) ≤ (1 - η / 4) ^ 2 * Real.exp (-(8 * (r * T))) * ((r * T) ^ 5 / 45) :=
          mul_le_mul h3 (by linarith) (by positivity) (by positivity)
      _ = _ := by ring
  · exfalso
    have low := slow_long r0 r1 a0 h.le cond2
    rw [← hc, rγ] at low
    have : 0 < c ^ 2 * a ^ 4 := by positivity
    linarith

end RTS.EpochCost
