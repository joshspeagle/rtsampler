import RTS.Accuracy.Epochs.CostSpread

/-!
# The price of symmetric epochs, part 2: the excess of the variance (paper: `app:epochs`, online appendix: `prop:f-symmetric`)

A symmetric epoch uses the `m` batches in a random order and then in the reverse order. In the limit of small steps with `m h → T`, a batch acts
at the times `(2 k + 1) T + s` and `(2 k + 1) T - s` before the end of a later double epoch, so its response is
`S ((2 k + 1) T + s) + S ((2 k + 1) T - s)`. The variance of this response over `s ∈ [0, T]` gives the series `unitSym γ T` for the relative
excess of the variance at the ends of the double epochs, in a direction with the precision one. `symExcess γ T lam` is the excess in a direction
with the precision `lam`. `CostDoubleEpoch.lean` and `CostSymmetricLimit.lean` derive this series from the steps of the sampler.

* `symExcess_bounds`: for all frictions and durations the excess differs from `T⁵ lam² (lam + γ²) / (45 γ)` by at most the fraction
  `4 T √(lam + γ²)`.
* `symExcess_short`: so the ratio of the two converges to one for short epochs.

The proof: on the interval of the double epoch `k` the spread is `4 T⁶ / 45` times a value of `S''²`, up to the change of `S''²` on this interval.
The values times `2 T` add up to the integral of `S''²` by the mean value theorem, and this integral is `(1 + γ²) / (2 γ)`. The changes are at most
the decrease of the function `osc`, and they telescope.
-/

open Filter Topology Set

namespace RTS.EpochCost

open EpoHeat Langevin

variable {γ T : ℝ}

/-! ### Integrals of squares of the flow -/

/-- The remaining integral of `(α C + β S)²` from `t` to infinity. -/
noncomputable def rest (γ α β t : ℝ) : ℝ := ((α ^ 2 + β ^ 2) / (2 * γ) + γ * α ^ 2 / 2 + α * β) * C γ t ^ 2 - α ^ 2 * (C γ t * S γ t) +
  (α ^ 2 + β ^ 2) / (2 * γ) * S γ t ^ 2

theorem rest_deriv (hγ : 0 < γ) (α β t : ℝ) : HasDerivAt (rest γ α β) (-(α * C γ t + β * S γ t) ^ 2) t := by
  have c := hasDerivAt_C γ t
  have s := hasDerivAt_S γ t
  refine ((((c.pow 2).const_mul ((α ^ 2 + β ^ 2) / (2 * γ) + γ * α ^ 2 / 2 + α * β)).sub ((c.mul s).const_mul (α ^ 2))).add
    ((s.pow 2).const_mul ((α ^ 2 + β ^ 2) / (2 * γ)))).congr_deriv ?_
  field_simp
  ring

theorem rest_zero (γ α β : ℝ) : rest γ α β 0 = (α ^ 2 + β ^ 2) / (2 * γ) + γ * α ^ 2 / 2 + α * β := by simp [rest, C_zero, S_zero]

theorem rest_tendsto (hγ : 0 < γ) (α β : ℝ) : Tendsto (rest γ α β) atTop (𝓝 0) := by
  have c : Tendsto (C γ) atTop (𝓝 0) := flow_tendsto hγ 0 0
  have s : Tendsto (S γ) atTop (𝓝 0) := flow_tendsto hγ 0 1
  have h := (((c.pow 2).const_mul ((α ^ 2 + β ^ 2) / (2 * γ) + γ * α ^ 2 / 2 + α * β)).sub ((c.mul s).const_mul (α ^ 2))).add
    ((s.pow 2).const_mul ((α ^ 2 + β ^ 2) / (2 * γ)))
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero, add_zero] at h
  exact h

/-! ### The second derivative of the response -/

/-- `S''`, as a combination of `C` and `S`. -/
noncomputable def acc (γ t : ℝ) : ℝ := -γ * C γ t + (γ ^ 2 - 1) * S γ t

theorem acc_continuous (γ : ℝ) : Continuous (acc γ) := by
  have := continuous_C γ; have := continuous_S γ
  unfold acc; fun_prop

theorem slope_deriv (γ t : ℝ) : HasDerivAt (fun t => C γ t - γ * S γ t) (acc γ t) t :=
  ((hasDerivAt_C γ t).sub ((hasDerivAt_S γ t).const_mul γ)).congr_deriv (by unfold acc; ring)

theorem acc_deriv (γ t : ℝ) : HasDerivAt (acc γ) ((γ ^ 2 - 1) * C γ t + (2 * γ - γ ^ 3) * S γ t) t :=
  (((hasDerivAt_C γ t).const_mul (-γ)).add ((hasDerivAt_S γ t).const_mul (γ ^ 2 - 1))).congr_deriv (by ring)

/-- The remaining integral of `S''²`. -/
noncomputable def accRest (γ : ℝ) : ℝ → ℝ := rest γ (-γ) (γ ^ 2 - 1)

theorem accRest_deriv (hγ : 0 < γ) (t : ℝ) : HasDerivAt (accRest γ) (-acc γ t ^ 2) t := rest_deriv hγ _ _ t

theorem accRest_zero (hγ : 0 < γ) : accRest γ 0 = (1 + γ ^ 2) / (2 * γ) := by
  rw [accRest, rest_zero]; field_simp; ring

/-- An energy whose decrease bounds the change of `S''²`: the remaining integral of `θ S''² + S'''² / θ`, where `θ = √(1 + γ²)`. -/
noncomputable def osc (γ t : ℝ) : ℝ := √(1 + γ ^ 2) * accRest γ t + (√(1 + γ ^ 2))⁻¹ * rest γ (γ ^ 2 - 1) (2 * γ - γ ^ 3) t

theorem root_pos (γ : ℝ) : 0 < √(1 + γ ^ 2) := Real.sqrt_pos.mpr (by positivity)

theorem accRest_tendsto (hγ : 0 < γ) : Tendsto (accRest γ) atTop (𝓝 0) := rest_tendsto hγ _ _

theorem osc_tendsto (hγ : 0 < γ) : Tendsto (osc γ) atTop (𝓝 0) := by
  have h := ((accRest_tendsto hγ).const_mul (√(1 + γ ^ 2))).add ((rest_tendsto hγ (γ ^ 2 - 1) (2 * γ - γ ^ 3)).const_mul (√(1 + γ ^ 2))⁻¹)
  simp only [mul_zero, add_zero] at h
  exact h

theorem osc_zero (hγ : 0 < γ) : osc γ 0 ≤ √(1 + γ ^ 2) * ((1 + γ ^ 2) / γ) := by
  have q := Real.sq_sqrt (show 0 ≤ 1 + γ ^ 2 by positivity)
  have p := root_pos γ
  set θ := √(1 + γ ^ 2)
  have e : rest γ (γ ^ 2 - 1) (2 * γ - γ ^ 3) 0 = (γ ^ 4 - γ ^ 2 + 1) / (2 * γ) := by rw [rest_zero]; field_simp; ring
  have h : θ⁻¹ * ((γ ^ 4 - γ ^ 2 + 1) / (2 * γ)) ≤ θ * ((1 + γ ^ 2) / (2 * γ)) := by
    rw [inv_mul_le_iff₀ p, ← mul_assoc, ← sq, q, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg γ]) (by positivity)
  rw [osc, accRest_zero hγ, e]
  calc _ ≤ θ * ((1 + γ ^ 2) / (2 * γ)) + θ * ((1 + γ ^ 2) / (2 * γ)) := by linarith
    _ = _ := by field_simp; ring

/-- **The change of `S''²` between two times** is at most the decrease of `osc` over an interval that contains them. -/
theorem change_le (hγ : 0 < γ) {a b x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) : acc γ x ^ 2 - acc γ y ^ 2 ≤ osc γ a - osc γ b := by
  have q := Real.sq_sqrt (show 0 ≤ 1 + γ ^ 2 by positivity)
  have p := root_pos γ
  have cC := continuous_C γ
  have cS := continuous_S γ
  have cA := acc_continuous γ
  have dO : ∀ t, HasDerivAt (osc γ) (-(√(1 + γ ^ 2) * acc γ t ^ 2 + (√(1 + γ ^ 2))⁻¹ * ((γ ^ 2 - 1) * C γ t + (2 * γ - γ ^ 3) * S γ t) ^ 2)) t := fun t =>
    (((accRest_deriv hγ t).const_mul (√(1 + γ ^ 2))).add
      ((rest_deriv hγ (γ ^ 2 - 1) (2 * γ - γ ^ 3) t).const_mul (√(1 + γ ^ 2))⁻¹)).congr_deriv (by ring)
  have dA : ∀ t, HasDerivAt (fun t => acc γ t ^ 2) (2 * acc γ t * ((γ ^ 2 - 1) * C γ t + (2 * γ - γ ^ 3) * S γ t)) t := fun t =>
    ((acc_deriv γ t).pow 2).congr_deriv (by ring)
  -- `2 |u v| ≤ θ u² + v² / θ`
  have young : ∀ u v : ℝ, |2 * u * v| ≤ √(1 + γ ^ 2) * u ^ 2 + (√(1 + γ ^ 2))⁻¹ * v ^ 2 := fun u v => by
    set θ := √(1 + γ ^ 2)
    have e1 : θ * u ^ 2 + θ⁻¹ * v ^ 2 - 2 * u * v = θ⁻¹ * (θ * u - v) ^ 2 := by field_simp; ring
    have e2 : θ * u ^ 2 + θ⁻¹ * v ^ 2 + 2 * u * v = θ⁻¹ * (θ * u + v) ^ 2 := by field_simp; ring
    have i := (inv_pos.mpr p).le
    exact abs_le.mpr ⟨by nlinarith [mul_nonneg i (sq_nonneg (θ * u + v))], by nlinarith [mul_nonneg i (sq_nonneg (θ * u - v))]⟩
  have m1 : ∀ {r s : ℝ}, r ≤ s → acc γ s ^ 2 + osc γ s ≤ acc γ r ^ 2 + osc γ r := fun {r s} rs => by
    have h := mono_upto (f := fun t => -(acc γ t ^ 2 + osc γ t)) (fun t => ((dA t).add (dO t)).fun_neg) (by fun_prop) rs fun t _ => by
      linarith [(abs_le.mp (young (acc γ t) ((γ ^ 2 - 1) * C γ t + (2 * γ - γ ^ 3) * S γ t))).2]
    linarith
  have m2 : ∀ {r s : ℝ}, r ≤ s → acc γ r ^ 2 - osc γ r ≤ acc γ s ^ 2 - osc γ s := fun {r s} rs =>
    mono_upto (f := fun t => acc γ t ^ 2 - osc γ t) (fun t => (dA t).sub (dO t)) (by fun_prop) rs fun t _ => by
      linarith [(abs_le.mp (young (acc γ t) ((γ ^ 2 - 1) * C γ t + (2 * γ - γ ^ 3) * S γ t))).1]
  have m3 : ∀ {r s : ℝ}, r ≤ s → osc γ s ≤ osc γ r := fun {r s} rs => by
    have h := mono_upto (f := fun t => -osc γ t) (fun t => (dO t).fun_neg) (by fun_prop) rs fun t _ => by
      have := inv_pos.mpr p
      rw [neg_neg]; positivity
    linarith
  rcases le_total y x with h | h
  · linarith [m1 h, m3 hy.1, m3 hx.2]
  · linarith [m2 h, m3 hx.1, m3 hy.2]

/-! ### The excess -/

/-- **The relative excess of the variance at the ends of symmetric epochs** in a direction with the precision one. -/
noncomputable def unitSym (γ T : ℝ) : ℝ := ∑' k : ℕ, spread 0 T (pairAt (S γ) ((2 * k + 1) * T))

theorem telescope {f : ℝ → ℝ} (h : Tendsto f atTop (𝓝 0)) (d : ∀ r s, r ≤ s → f s ≤ f r) {a : ℝ} (a0 : 0 < a) :
    HasSum (fun k : ℕ => f (a * k) - f (a * (k + 1 : ℕ))) (f 0) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg fun k => sub_nonneg.mpr (d _ _ (mul_le_mul_of_nonneg_left (by push_cast; linarith) a0.le))]
  have e : ∀ n : ℕ, ∑ k ∈ Finset.range n, (f (a * k) - f (a * (k + 1 : ℕ))) = f 0 - f (a * n) := fun n => by
    rw [Finset.sum_range_sub' fun k : ℕ => f (a * k)]; simp
  simp only [e]
  simpa using (h.comp (tendsto_natCast_atTop_atTop.const_mul_atTop a0)).const_sub (f 0)

theorem accRest_anti (hγ : 0 < γ) : ∀ r s, r ≤ s → accRest γ s ≤ accRest γ r := fun r s rs => by
  have cA := acc_continuous γ
  have h := mono_upto (f := fun t => -accRest γ t) (fun t => (accRest_deriv hγ t).fun_neg) (by fun_prop) rs fun t _ => by
    rw [neg_neg]; positivity
  linarith

theorem osc_anti (hγ : 0 < γ) : ∀ r s, r ≤ s → osc γ s ≤ osc γ r := fun r s rs => by
  have := change_le hγ (left_mem_Icc.mpr rs) (left_mem_Icc.mpr rs)
  linarith

/-- The spread of one double epoch, compared with the integral of `S''²` over it. -/
theorem spread_epoch (hγ : 0 < γ) (T0 : 0 < T) (k : ℕ) :
    |spread 0 T (pairAt (S γ) ((2 * k + 1) * T)) - 2 * T ^ 5 / 45 * (accRest γ (2 * T * k) - accRest γ (2 * T * (k + 1 : ℕ)))| ≤
      4 * T ^ 6 / 45 * (osc γ (2 * T * k) - osc γ (2 * T * (k + 1 : ℕ))) := by
  have cC := continuous_C γ
  have cS := continuous_S γ
  have cA := acc_continuous γ
  obtain ⟨a, ha⟩ : ∃ a, a = 2 * T * (k : ℝ) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = 2 * T * ((k + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = (2 * (k : ℝ) + 1) * T := ⟨_, rfl⟩
  have ea : t - T = a := by rw [ht, ha]; ring
  have eb : t + T = b := by rw [ht, hb]; push_cast; ring
  rw [← ha, ← hb, ← ht]
  have ab : a < b := by linarith
  -- the mean value theorem
  obtain ⟨ξ, hξ, e⟩ := exists_hasDerivAt_eq_slope (accRest γ) (fun t => -acc γ t ^ 2) ab
    (continuous_iff_continuousAt.mpr fun t => (accRest_deriv hγ t).continuousAt).continuousOn fun t _ => accRest_deriv hγ t
  have m : accRest γ a - accRest γ b = 2 * T * acc γ ξ ^ 2 := by
    rw [eq_div_iff (by linarith)] at e
    have : b - a = 2 * T := by linarith
    rw [this] at e
    linarith
  have hξ' : ξ ∈ Icc a b := Ioo_subset_Icc_self hξ
  obtain ⟨O, hO⟩ : ∃ O, O = osc γ a - osc γ b := ⟨_, rfl⟩
  have O0 : 0 ≤ O := by rw [hO]; exact sub_nonneg.mpr (osc_anti hγ _ _ ab.le)
  have up : ∀ x ∈ Icc a b, acc γ x ^ 2 ≤ acc γ ξ ^ 2 + O := fun x hx => by linarith [change_le hγ hx hξ']
  have lo : ∀ x ∈ Icc a b, acc γ ξ ^ 2 - O ≤ acc γ x ^ 2 := fun x hx => by linarith [change_le hγ hξ' hx]
  have T6 : 0 ≤ 4 * T ^ 6 / 45 := by positivity
  have cs1 : Continuous fun t => C γ t - γ * S γ t := by fun_prop
  rw [m, ← hO, abs_le]
  constructor
  · -- below
    rcases le_or_gt (acc γ ξ ^ 2 - O) 0 with h | h
    · have := spread_nonneg (g := pairAt (S γ) t) T0.le (pairAt_continuous cS t)
      nlinarith [mul_le_mul_of_nonneg_left h T6]
    · have r0 := Real.sqrt_pos.mpr h
      have sgn := sign_const cA r0 fun x hx => Real.sqrt_le_sqrt (lo x hx) |>.trans_eq (Real.sqrt_sq_eq_abs _)
      rw [← ea, ← eb] at sgn
      have key := pair_spread_ge (hasDerivAt_S γ) (slope_deriv γ) cS cs1 cA T0.le r0.le sgn
      rw [Real.sq_sqrt h.le] at key
      nlinarith
  · -- above
    have key := pair_spread_le (b := √(acc γ ξ ^ 2 + O)) (t := t) (hasDerivAt_S γ) (slope_deriv γ) cS cs1 cA T0.le fun x hx => by
      rw [ea, eb] at hx
      exact (Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt (up x hx))
    rw [Real.sq_sqrt (by positivity)] at key
    nlinarith

/-- **The excess for all frictions and durations**, in a direction with the precision one. -/
theorem unitSym_bounds (hγ : 0 < γ) (T0 : 0 < T) :
    (Summable fun k : ℕ => spread 0 T (pairAt (S γ) ((2 * k + 1) * T))) ∧
      |unitSym γ T - T ^ 5 * (1 + γ ^ 2) / (45 * γ)| ≤ 4 * T * √(1 + γ ^ 2) * (T ^ 5 * (1 + γ ^ 2) / (45 * γ)) := by
  have a0 : 0 < 2 * T := by positivity
  have h1 := (telescope (accRest_tendsto hγ) (accRest_anti hγ) a0).mul_left (2 * T ^ 5 / 45)
  have h2 := (telescope (osc_tendsto hγ) (osc_anti hγ) a0).mul_left (4 * T ^ 6 / 45)
  have b := spread_epoch hγ T0
  have sd : Summable fun k : ℕ => spread 0 T (pairAt (S γ) ((2 * k + 1) * T)) -
      2 * T ^ 5 / 45 * (accRest γ (2 * T * k) - accRest γ (2 * T * (k + 1 : ℕ))) := Summable.of_abs (h2.summable.of_nonneg_of_le (fun _ => abs_nonneg _) b)
  have s : Summable fun k : ℕ => spread 0 T (pairAt (S γ) ((2 * k + 1) * T)) := (sd.add h1.summable).congr fun k => by ring
  refine ⟨s, ?_⟩
  have e1 : 2 * T ^ 5 / 45 * accRest γ 0 = T ^ 5 * (1 + γ ^ 2) / (45 * γ) := by rw [accRest_zero hγ]; field_simp
  have e2 : 4 * T ^ 6 / 45 * osc γ 0 ≤ 4 * T * √(1 + γ ^ 2) * (T ^ 5 * (1 + γ ^ 2) / (45 * γ)) := by
    calc _ ≤ 4 * T ^ 6 / 45 * (√(1 + γ ^ 2) * ((1 + γ ^ 2) / γ)) := mul_le_mul_of_nonneg_left (osc_zero hγ) (by positivity)
      _ = _ := by field_simp
  have d := s.hasSum.sub h1
  have key : |unitSym γ T - 2 * T ^ 5 / 45 * accRest γ 0| ≤ 4 * T ^ 6 / 45 * osc γ 0 := by
    rw [abs_le]
    exact ⟨neg_le_of_neg_le (hasSum_le (fun k => by linarith [(abs_le.mp (b k)).1]) d.neg h2 |>.trans_eq rfl),
      hasSum_le (fun k => (abs_le.mp (b k)).2) d h2⟩
  rw [e1] at key
  exact key.trans e2

/-- The relative excess of the variance at the ends of symmetric epochs in a direction with the precision `lam`. -/
noncomputable def symExcess (γ T lam : ℝ) : ℝ := unitSym (γ / √lam) (T * √lam)

/-- **The excess for all frictions, durations and precisions.** -/
theorem symExcess_bounds (hγ : 0 < γ) (T0 : 0 < T) {lam : ℝ} (l0 : 0 < lam) :
    |symExcess γ T lam - T ^ 5 * lam ^ 2 * (lam + γ ^ 2) / (45 * γ)| ≤
      4 * T * √(lam + γ ^ 2) * (T ^ 5 * lam ^ 2 * (lam + γ ^ 2) / (45 * γ)) := by
  have s0 : 0 < √lam := Real.sqrt_pos.mpr l0
  have q : √lam ^ 2 = lam := Real.sq_sqrt l0.le
  have h := (unitSym_bounds (div_pos hγ s0) (mul_pos T0 s0)).2
  have e1 : (T * √lam) ^ 5 * (1 + (γ / √lam) ^ 2) / (45 * (γ / √lam)) = T ^ 5 * lam ^ 2 * (lam + γ ^ 2) / (45 * γ) := by
    have : (T * √lam) ^ 5 * (1 + (γ / √lam) ^ 2) / (45 * (γ / √lam)) = T ^ 5 * (√lam ^ 2) ^ 2 * (√lam ^ 2 + γ ^ 2) / (45 * γ) := by field_simp
    rw [this, q]
  have e2 : 4 * (T * √lam) * √(1 + (γ / √lam) ^ 2) = 4 * T * √(lam + γ ^ 2) := by
    have : lam + γ ^ 2 = lam * (1 + (γ / √lam) ^ 2) := by
      rw [div_pow, q]; field_simp
    rw [this, Real.sqrt_mul l0.le]; ring
  rwa [e1, e2] at h

/-- **Short epochs**: the ratio of the excess to `T⁵ lam² (lam + γ²) / (45 γ)` converges to one. -/
theorem symExcess_short (hγ : 0 < γ) {lam : ℝ} (l0 : 0 < lam) :
    Tendsto (fun T => symExcess γ T lam / (T ^ 5 * lam ^ 2 * (lam + γ ^ 2) / (45 * γ))) (𝓝[>] 0) (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have lim : Tendsto (fun T : ℝ => 4 * T * √(lam + γ ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun T : ℝ => 4 * T * √(lam + γ ^ 2) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ lim
  filter_upwards [self_mem_nhdsWithin] with T (T0 : 0 < T)
  have p : 0 < T ^ 5 * lam ^ 2 * (lam + γ ^ 2) / (45 * γ) := by positivity
  rw [Real.norm_eq_abs, div_sub_one p.ne', abs_div, abs_of_pos p, div_le_iff₀ p]
  exact symExcess_bounds hγ T0 l0

end RTS.EpochCost
