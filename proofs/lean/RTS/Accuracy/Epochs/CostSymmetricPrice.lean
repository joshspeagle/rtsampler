import RTS.Accuracy.Epochs.CostPrice
import RTS.Accuracy.Epochs.CostSymmetric

/-!
# The price of symmetric epochs, part 3: designs with short epochs (paper: `app:epochs`, online appendix: `prop:f-symmetric`)

The setting of `CostPrice.lean` with symmetric epochs: the largest precision of a direction is one, the smallest one is `1/κ`, a double epoch takes the
time `2 T` and uses every datum twice, so an effective draw costs `drawTime γ κ / T` passes through the data. A design is a pair of a friction `γ` and
a duration `T`. The fifth power of the leading term of the price is `32 (κ³ + κ²) / (45 ε)`.

* `sym_design`: the friction `1/√κ` and a suitable duration have almost this price, and their excess is at most `ε` in every direction.
* `sym_design_ge`: among the designs with `T ≤ 1/2` and an excess of at most `ε` none has a much smaller price. This holds uniformly in `κ ≥ 1`.

The best friction is `1/√κ`, as for shuffled epochs (`drawTime_fifth`). With a large friction the bounds of `CostSymmetric.lean` say little, and
`unitSym_ge` replaces them. `CostSymmetricBest.lean` treats the designs with `T > 1/2` and defines the price as an infimum.
-/

open Filter Topology Set

namespace RTS.EpochCost

open EpoHeat Langevin

variable {γ T κ ε η : ℝ}

/-! ### A lower bound for every friction -/

/-- **A lower bound for the excess** for all frictions if the double epoch takes at most the time one. It uses the first double epoch only: near the
turning point the response has a slope of at least `δ` in absolute value on a layer of the width `δ / (1 + γ)`. -/
theorem unitSym_ge (hγ : 0 < γ) (T0 : 0 < T) (T1 : T ≤ 1 / 2) :
    (T * (2 * γ + T) / (8 * (1 + 2 * γ * T))) ^ 6 / (12 * (1 + γ) ^ 4) ≤ unitSym γ T := by
  have cC := continuous_C γ
  have cS := continuous_S γ
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = T * (2 * γ + T) / (8 * (1 + 2 * γ * T)) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = 1 / (2 * (1 + 2 * γ * T)) := ⟨_, rfl⟩
  have q0 : 0 < 1 + 2 * γ * T := by positivity
  have c0 : 0 < c := by rw [hc]; positivity
  have δ0 : 0 < δ := by rw [hδ]; positivity
  have cq : c * (1 + γ * (2 * T)) = 1 / 2 := by rw [hc]; field_simp
  have δc : 2 * δ = c / 2 * T ^ 2 + γ * (c * T) := by rw [hδ, hc]; field_simp; ring
  -- `1 - S'` at the times after `T`
  have after : ∀ t, T ≤ t → t ≤ 2 * T → 2 * δ ≤ 1 - (C γ t - γ * S γ t) := fun t h1 h2 => by
    obtain ⟨a, b⟩ := S_C_of_ge (T := 2 * T) hγ c0.le (fun t ht tT => by
      have h3 : t ^ 2 ≤ 1 := pow_le_one₀ ht (by linarith)
      rw [cq]; linarith [C_ge hγ.le ht]) (T0.le.trans h1) h2
    have k1 : c * T ≤ c * t := mul_le_mul_of_nonneg_left h1 c0.le
    have k2 : c / 2 * T ^ 2 ≤ c / 2 * t ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ T0.le h1 2) (by positivity)
    have k3 : γ * (c * T) ≤ γ * S γ t := mul_le_mul_of_nonneg_left (k1.trans a) hγ.le
    rw [δc]; linarith
  -- `1 - S'` at small times
  have before : ∀ r, 0 ≤ r → r ≤ 1 → 1 - (C γ r - γ * S γ r) ≤ (1 + γ) * r := fun r r0 r1 => by
    have k1 := C_ge hγ.le r0
    have k2 := mul_le_mul_of_nonneg_left (S_le_self hγ.le r0) hγ.le
    nlinarith
  obtain ⟨u, hu⟩ : ∃ u, u = δ / (1 + γ) := ⟨_, rfl⟩
  have g1 : 0 < 1 + γ := by positivity
  have u0 : 0 < u := by rw [hu]; positivity
  have ug : (1 + γ) * u = δ := by rw [hu]; field_simp
  have uT : u ≤ T := by
    rw [hu, div_le_iff₀ g1, hδ, div_le_iff₀ (by positivity)]
    have : 2 * γ + T ≤ (1 + γ) * (8 * (1 + 2 * γ * T)) := by nlinarith [mul_pos hγ T0, mul_pos hγ (mul_pos hγ T0)]
    calc T * (2 * γ + T) ≤ T * ((1 + γ) * (8 * (1 + 2 * γ * T))) := mul_le_mul_of_nonneg_left this T0.le
      _ = _ := by ring
  have mono : ∀ r s, T - u ≤ r → r ≤ s → s ≤ T → δ * (s - r) ≤ pairAt (S γ) T r - pairAt (S γ) T s := fun r s h1 rs h2 => by
    have h := mono_upto (f := fun x => -pairAt (S γ) T x - δ * x)
      (f' := fun x => -((C γ (T + x) - γ * S γ (T + x)) - (C γ (T - x) - γ * S γ (T - x))) - δ)
      (fun x => ((pair_deriv (hasDerivAt_S γ) T x).fun_neg.sub ((hasDerivAt_id x).const_mul δ)).congr_deriv (by ring)) (by fun_prop) rs fun x hx => by
        have k1 := after (T + x) (by linarith [hx.1]) (by linarith [hx.2])
        have k2 := before (T - x) (by linarith [hx.2]) (by linarith [hx.1])
        have k3 : (1 + γ) * (T - x) ≤ (1 + γ) * u := mul_le_mul_of_nonneg_left (by linarith [hx.1]) g1.le
        rw [ug] at k3
        linarith
    linarith
  have cP := pairAt_continuous cS T
  have layer : spread (T - u) T (fun s => δ * s) ≤ spread (T - u) T (pairAt (S γ) T) := by
    refine spread_mono (by linarith) (by fun_prop) cP fun s hs r hr => ?_
    have key : ∀ r s, T - u ≤ r → r ≤ s → s ≤ T → |δ * s - δ * r| ≤ |pairAt (S γ) T s - pairAt (S γ) T r| := fun r s h1 rs h2 => by
      rw [← mul_sub, abs_of_nonneg (mul_nonneg δ0.le (sub_nonneg.mpr rs)), abs_sub_comm]
      exact (mono r s h1 rs h2).trans (le_abs_self _)
    rcases le_total r s with h | h
    · exact key r s hr.1 h hs.2
    · rw [abs_sub_comm, abs_sub_comm (pairAt (S γ) T s)]; exact key s r hs.1 h hr.2
  have first : spread 0 T (pairAt (S γ) T) ≤ unitSym γ T := by
    have h := (unitSym_bounds hγ T0).1.le_tsum 0 fun k _ => spread_nonneg T0.le (pairAt_continuous cS _)
    simpa [unitSym] using h
  rw [← hδ]
  calc δ ^ 6 / (12 * (1 + γ) ^ 4) = spread (T - u) T (fun s => δ * s) := by rw [spread_linear, sub_sub_cancel, hu]; field_simp
    _ ≤ _ := layer.trans ((spread_sub (by linarith) (by linarith) le_rfl cP).trans first)

/-- If the bounds of `unitSym_bounds` are not sharp, then the excess is large, unless the friction is large. -/
theorem large_excess (η0 : 0 < η) (η1 : η ≤ 1) (hγ : 0 < γ) (T0 : 0 < T) (T1 : T ≤ 1 / 2) (h : η < 4 * T * √(1 + γ ^ 2)) :
    (η ^ 2 / 1024) ^ 6 / 192 ≤ unitSym γ T * max 1 γ ^ 4 := by
  obtain ⟨M, hM⟩ : ∃ M, M = max 1 γ := ⟨_, rfl⟩
  have M1 : 1 ≤ M := by rw [hM]; exact le_max_left _ _
  have Mγ : γ ≤ M := by rw [hM]; exact le_max_right _ _
  have r : √(1 + γ ^ 2) ≤ 3 / 2 * M := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have h1 : η < 6 * (T * M) := by nlinarith [mul_le_mul_of_nonneg_left r T0.le]
  have η2 : η ^ 2 ≤ η := by nlinarith
  have q : 0 < T * γ := mul_pos T0 hγ
  have d : η ^ 2 / 1024 ≤ T * (2 * γ + T) / (8 * (1 + 2 * γ * T)) := by
    rw [le_div_iff₀ (by positivity)]
    rcases le_total γ 1 with g | g
    · rw [show M = 1 by rw [hM, max_eq_left g], mul_one] at h1
      have h2 : η ^ 2 ≤ (6 * T) ^ 2 := pow_le_pow_left₀ η0.le h1.le 2
      have h3 : 2 * γ * T ≤ 1 := by nlinarith
      have h4 : η ^ 2 / 1024 * (8 * (1 + 2 * γ * T)) ≤ η ^ 2 / 1024 * 16 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      nlinarith [sq_nonneg T]
    · rw [show M = γ by rw [hM, max_eq_right g]] at h1
      have h2 : η ^ 2 / 1024 * (8 * (1 + 2 * γ * T)) ≤ η ^ 2 / 128 + T * γ / 64 := by nlinarith
      nlinarith [sq_nonneg T]
  have M4 : (1 + γ) ^ 4 ≤ (2 * M) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
  have low := unitSym_ge hγ T0 T1
  rw [div_le_iff₀ (by positivity)] at low
  have u0 : 0 ≤ unitSym γ T := tsum_nonneg fun k => spread_nonneg T0.le (pairAt_continuous (continuous_S γ) _)
  rw [← hM, div_le_iff₀ (by norm_num)]
  calc (η ^ 2 / 1024) ^ 6 ≤ (T * (2 * γ + T) / (8 * (1 + 2 * γ * T))) ^ 6 := pow_le_pow_left₀ (by positivity) d 6
    _ ≤ unitSym γ T * (12 * (1 + γ) ^ 4) := low
    _ ≤ unitSym γ T * (12 * (2 * M) ^ 4) := mul_le_mul_of_nonneg_left (by linarith) u0
    _ = _ := by ring

/-! ### The time for a draw -/

/-- For every friction `32 (κ³ + κ²) γ ≤ drawTime⁵ (1 + γ²)`. Equality holds for `γ = 1/√κ`. -/
theorem drawTime_fifth (hκ : 1 ≤ κ) (hγ : 0 < γ) : 32 * (κ ^ 3 + κ ^ 2) * γ ≤ drawTime γ κ ^ 5 * (1 + γ ^ 2) := by
  have k0 : 0 < κ := one_pos.trans_le hκ
  rcases le_total 1 (γ ^ 2 * κ) with h | h
  · have h1 : κ + 1 ≤ (γ ^ 2 * κ) ^ 2 * (κ + γ ^ 2 * κ) :=
      (by linarith : κ + 1 ≤ κ + γ ^ 2 * κ).trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ h))
    calc 32 * (κ ^ 3 + κ ^ 2) * γ = 32 * γ * κ ^ 2 * (κ + 1) := by ring
      _ ≤ 32 * γ * κ ^ 2 * ((γ ^ 2 * κ) ^ 2 * (κ + γ ^ 2 * κ)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (2 * γ * κ) ^ 5 * (1 + γ ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (le_max_left _ _) 5) (by positivity)
  · obtain ⟨r, hr⟩ : ∃ r, r = √κ := ⟨_, rfl⟩
    have r0 : 0 < r := by rw [hr]; exact Real.sqrt_pos.mpr k0
    have r2 : κ = r ^ 2 := by rw [hr, Real.sq_sqrt k0.le]
    have r1 : 1 ≤ r := by rw [hr]; exact Real.one_le_sqrt.mpr hκ
    have rγ : r * γ ≤ 1 := by
      refine (pow_le_pow_iff_left₀ (by positivity) zero_le_one two_ne_zero).mp ?_
      rw [r2] at h; linarith [show (r * γ) ^ 2 = γ ^ 2 * r ^ 2 by ring]
    have γ1 : γ ≤ r := by nlinarith
    have d : 2 * r ≤ drawTime γ κ := by
      refine le_trans ?_ (le_max_right _ _)
      have : γ * κ + 1 / γ - 2 * r = (r * γ - 1) ^ 2 / γ := by rw [r2]; field_simp; ring
      linarith [show 0 ≤ (r * γ - 1) ^ 2 / γ by positivity]
    have p : 0 ≤ (r - γ) * (1 - r * γ) := mul_nonneg (sub_nonneg.mpr γ1) (sub_nonneg.mpr rγ)
    calc 32 * (κ ^ 3 + κ ^ 2) * γ = 32 * r ^ 4 * ((r ^ 2 + 1) * γ) := by rw [r2]; ring
      _ ≤ 32 * r ^ 4 * (r * (1 + γ ^ 2)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (2 * r) ^ 5 * (1 + γ ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) d 5) (by positivity)

theorem fifth_root {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 5 : ℝ)) ^ 5 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

/-! ### The upper bound -/

/-- **A design with almost the price of the leading term**: the friction `1/√κ`, and the duration for which the bound of `symExcess_bounds` is `ε`. -/
theorem sym_design (hκ : 1 ≤ κ) (η0 : 0 < η) (η1 : η ≤ 1) (hε : 0 < ε) (ε1 : ε ≤ η ^ 5 / 349920) (hγ : γ = 1 / √κ)
    (hT : T = (45 * γ * ε / ((1 + γ ^ 2) * (1 + η))) ^ (1 / 5 : ℝ)) :
    0 < γ ∧ 0 < T ∧ T ≤ 1 / 2 ∧ (∀ lam, 0 < lam → lam ≤ 1 → symExcess γ T lam ≤ ε) ∧
      45 * ε * (drawTime γ κ / T) ^ 5 = (1 + η) * (32 * (κ ^ 3 + κ ^ 2)) := by
  have k0 : 0 < κ := one_pos.trans_le hκ
  have s0 : 0 < √κ := Real.sqrt_pos.mpr k0
  have s1 : 1 ≤ √κ := Real.one_le_sqrt.mpr hκ
  have g0 : 0 < γ := by rw [hγ]; positivity
  have g1 : γ ≤ 1 := by rw [hγ]; exact (div_le_one s0).mpr s1
  have T0 : 0 < T := by rw [hT]; positivity
  have T5 : T ^ 5 = 45 * γ * ε / ((1 + γ ^ 2) * (1 + η)) := by rw [hT]; exact fifth_root (by positivity)
  have T6 : T ≤ η / 6 := by
    refine (pow_le_pow_iff_left₀ T0.le (by positivity) (by norm_num : (5 : ℕ) ≠ 0)).mp ?_
    have h1 : T ^ 5 ≤ 45 * ε := by
      rw [T5, div_le_iff₀ (by positivity)]
      have h2 : 1 ≤ (1 + γ ^ 2) * (1 + η) := by nlinarith [sq_nonneg γ, mul_nonneg (sq_nonneg γ) η0.le]
      calc 45 * γ * ε ≤ 45 * 1 * ε := by gcongr
        _ = 45 * ε * 1 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
    calc T ^ 5 ≤ 45 * ε := h1
      _ ≤ 45 * (η ^ 5 / 349920) := by linarith
      _ = _ := by ring
  refine ⟨g0, T0, by linarith, fun lam p0 l1 => ?_, ?_⟩
  · have b := (abs_le.mp (symExcess_bounds g0 T0 p0)).2
    have r : √(lam + γ ^ 2) ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
    have r' : 4 * T * √(lam + γ ^ 2) ≤ η := by nlinarith [mul_le_mul_of_nonneg_left r T0.le]
    have L0 : 0 ≤ T ^ 5 * lam ^ 2 * (lam + γ ^ 2) / (45 * γ) := by positivity
    have L1 : T ^ 5 * lam ^ 2 * (lam + γ ^ 2) / (45 * γ) ≤ T ^ 5 * (1 + γ ^ 2) / (45 * γ) := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have h1 : lam ^ 2 ≤ 1 := pow_le_one₀ p0.le l1
      calc T ^ 5 * lam ^ 2 * (lam + γ ^ 2) ≤ T ^ 5 * 1 * (1 + γ ^ 2) := by gcongr
        _ = _ := by ring
    calc symExcess γ T lam ≤ (1 + 4 * T * √(lam + γ ^ 2)) * (T ^ 5 * lam ^ 2 * (lam + γ ^ 2) / (45 * γ)) := by linarith
      _ ≤ (1 + η) * (T ^ 5 * (1 + γ ^ 2) / (45 * γ)) := mul_le_mul (by linarith) L1 L0 (by linarith)
      _ = ε := by rw [T5]; field_simp
  · have e : √κ ^ 2 = κ := Real.sq_sqrt k0.le
    have gs : γ * √κ = 1 := by rw [hγ]; field_simp
    have d : drawTime γ κ = 2 * √κ := by rw [hγ]; exact drawTime_best κ
    have g2 : γ ^ 2 * κ = 1 := by rw [← e]; linear_combination (γ * √κ + 1) * gs
    rw [div_pow, T5, d, mul_div_assoc', div_eq_iff (by positivity)]
    have e2 : (2 * √κ) ^ 5 = 32 * κ ^ 2 * √κ := by linear_combination (32 * √κ * (√κ ^ 2 + κ)) * e
    have e3 : √κ = γ * κ := by
      calc √κ = (γ * √κ) * √κ := by rw [gs, one_mul]
        _ = γ * √κ ^ 2 := by ring
        _ = _ := by rw [e]
    rw [e2, e3]
    have e4 : (1 + η) * (32 * (κ ^ 3 + κ ^ 2)) * (45 * γ * ε / ((1 + γ ^ 2) * (1 + η))) = 32 * (κ ^ 3 + κ ^ 2) * (45 * γ * ε) / (1 + γ ^ 2) := by
      field_simp
    rw [e4, eq_div_iff (by positivity)]
    linear_combination 1440 * ε * γ * κ ^ 2 * g2

/-! ### The lower bound -/

/-- **Every design** with double epochs that take at most the time one and an excess of at most `ε` has almost the price of the leading term. -/
theorem sym_design_ge (hκ : 1 ≤ κ) (η0 : 0 < η) (η1 : η ≤ 1) (hγ : 0 < γ) (T0 : 0 < T) (T1 : T ≤ 1 / 2) (hE : unitSym γ T ≤ ε)
    (ε1 : ε ≤ ((η ^ 2 / 1024) ^ 6 / 192) ^ 5) : (1 - η) * (32 * (κ ^ 3 + κ ^ 2)) ≤ 45 * ε * (drawTime γ κ / T) ^ 5 := by
  have k0 : 0 < κ := one_pos.trans_le hκ
  have M0 := drawTime_pos hγ k0
  rcases le_or_gt (4 * T * √(1 + γ ^ 2)) η with h | h
  · -- the bounds are sharp
    obtain ⟨L, hL⟩ : ∃ L, L = T ^ 5 * (1 + γ ^ 2) / (45 * γ) := ⟨_, rfl⟩
    have L0 : 0 < L := by rw [hL]; positivity
    have b := (abs_le.mp (unitSym_bounds hγ T0).2).1
    rw [← hL] at b
    have h1 : (1 - η) * L ≤ ε := by nlinarith [mul_le_mul_of_nonneg_right h L0.le]
    have h2 : 32 * (κ ^ 3 + κ ^ 2) ≤ 45 * L * (drawTime γ κ / T) ^ 5 := by
      have e : 45 * L * (drawTime γ κ / T) ^ 5 = drawTime γ κ ^ 5 * (1 + γ ^ 2) / γ := by rw [hL]; field_simp
      rw [e, le_div_iff₀ hγ]
      exact drawTime_fifth hκ hγ
    calc (1 - η) * (32 * (κ ^ 3 + κ ^ 2)) ≤ (1 - η) * (45 * L * (drawTime γ κ / T) ^ 5) := mul_le_mul_of_nonneg_left h2 (by linarith)
      _ = (1 - η) * L * (45 * (drawTime γ κ / T) ^ 5) := by ring
      _ ≤ ε * (45 * (drawTime γ κ / T) ^ 5) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := by ring
  · -- the friction is large, and a draw takes a long time
    obtain ⟨c, hc⟩ : ∃ c, c = (η ^ 2 / 1024) ^ 6 / 192 := ⟨_, rfl⟩
    have c0 : 0 < c := by rw [hc]; positivity
    have c1 : c < 1 := by
      have h1 : η ^ 2 / 1024 ≤ 1 := by nlinarith
      have h2 : (η ^ 2 / 1024) ^ 6 ≤ 1 := pow_le_one₀ (by positivity) h1
      rw [hc]; linarith
    have u0 : 0 ≤ unitSym γ T := tsum_nonneg fun k => spread_nonneg T0.le (pairAt_continuous (continuous_S γ) _)
    have low := large_excess η0 η1 hγ T0 T1 h
    rw [← hc] at low ε1
    obtain ⟨M, hM⟩ : ∃ M, M = max 1 γ := ⟨_, rfl⟩
    rw [← hM] at low
    have M1 : 0 < M := by rw [hM]; positivity
    have h1 : c ≤ ε * M ^ 4 := low.trans (mul_le_mul_of_nonneg_right hE (by positivity))
    have h2 : 1 ≤ c * M := by
      have h3 : c * 1 ≤ c * (c * M) ^ 4 := by
        calc c * 1 ≤ ε * M ^ 4 := by rw [mul_one]; exact h1
          _ ≤ c ^ 5 * M ^ 4 := mul_le_mul_of_nonneg_right ε1 (by positivity)
          _ = _ := by ring
      have h4 : (1 : ℝ) ^ 4 ≤ (c * M) ^ 4 := by rw [one_pow]; exact le_of_mul_le_mul_left h3 c0
      exact (pow_le_pow_iff_left₀ zero_le_one (by positivity) (by norm_num)).mp h4
    have Mγ : M = γ := by
      rcases le_total γ 1 with g | g
      · rw [hM, max_eq_left g] at h2; linarith
      · rw [hM, max_eq_right g]
    rw [Mγ] at h1 h2
    have ε0 : 0 ≤ ε := u0.trans hE
    have p1 : 4 * γ * κ ≤ drawTime γ κ / T := by
      rw [le_div_iff₀ T0]
      refine le_trans ?_ (le_max_left _ _)
      nlinarith [mul_pos hγ k0]
    have k2 : κ ^ 2 ≤ κ ^ 5 := pow_le_pow_right₀ hκ (by norm_num)
    have k3 : κ ^ 3 ≤ κ ^ 5 := pow_le_pow_right₀ hκ (by norm_num)
    have k5 : 0 < κ ^ 5 := by positivity
    calc (1 - η) * (32 * (κ ^ 3 + κ ^ 2)) ≤ 1 * (32 * (κ ^ 3 + κ ^ 2)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ 46080 * κ ^ 5 * 1 := by linarith
      _ ≤ 46080 * κ ^ 5 * (c * γ) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ 46080 * κ ^ 5 * (ε * γ ^ 4 * γ) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hγ.le) (by positivity)
      _ = 45 * ε * (4 * γ * κ) ^ 5 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) p1 5) (by positivity)

end RTS.EpochCost
