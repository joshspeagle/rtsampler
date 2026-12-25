import RTS.Adjusted.NoisyTests.CostBoundExamples

/-!
# Numbers behind the bound for whitened targets (paper: `prop:penalty-white`)

* `tail_le`: `Φ(-t) (2 + 4t²) ≤ 1` for `t ≥ 0`. In the form `s² a ≤ 2 (1 - a)` with `a = 2Φ(-s/2)` (`penalty_cap`) it says that a
  penalty test with little noise needs a large batch for every rejection that it avoids.
* `rule_cap`: `v a / 4 ≤ 2 (1 - a)` with `a = e^{-v/8}`, the bound for every rule.
* `pair_sq`: a pair and its swap with the proposal weights `1` and `m` and the accepted weight `f`.
* `quad`, `solve`: the choice of the free parameter `l` after averaging (Cauchy-Schwarz).
-/

open Real Filter Topology ProbabilityTheory

namespace RTS.WhiteScalar

open Tuning OracleExamples

/-! ### The normal tail -/

theorem nonneg_of_deriv {f f' : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f' x) x) (h0 : 0 ≤ f 0) (h : ∀ x, 0 ≤ x → 0 ≤ f' x) {x : ℝ}
    (hx : 0 ≤ x) : 0 ≤ f x := by
  have m : MonotoneOn f (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun y _ => (hd y).continuousAt.continuousWithinAt) (fun y _ => (hd y).differentiableAt.differentiableWithinAt) fun y hy => by
      rw [interior_Ici] at hy; rw [(hd y).deriv]; exact h y (le_of_lt hy)
  exact h0.trans (m (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx)

theorem hasDerivAt_exp_neg (y : ℝ) : HasDerivAt (fun y : ℝ => exp (-y)) (-exp (-y)) y :=
  ((hasDerivAt_neg y).exp).congr_deriv (by ring)

/-- `e^{-y} ≤ 1 - y + y²/2` for `y ≥ 0`. -/
theorem exp_neg_le {y : ℝ} (hy : 0 ≤ y) : exp (-y) ≤ 1 - y + y ^ 2 / 2 := by
  have d : ∀ y : ℝ, HasDerivAt (fun y : ℝ => 1 - y + y ^ 2 / 2 - exp (-y)) (-1 + y + exp (-y)) y := fun y =>
    ((((hasDerivAt_id' y).const_sub 1).add ((hasDerivAt_pow 2 y).div_const 2)).sub (hasDerivAt_exp_neg y)).congr_deriv
      (by push_cast; ring)
  linarith [nonneg_of_deriv d (by simp) (fun x _ => by linarith [add_one_le_exp (-x)]) hy]

/-- `e^{-y} ≥ 1 - y + y²/2 - y³/6` for `y ≥ 0`. -/
theorem exp_neg_ge {y : ℝ} (hy : 0 ≤ y) : 1 - y + y ^ 2 / 2 - y ^ 3 / 6 ≤ exp (-y) := by
  have d : ∀ y : ℝ, HasDerivAt (fun y : ℝ => exp (-y) - (1 - y + y ^ 2 / 2 - y ^ 3 / 6)) (1 - y + y ^ 2 / 2 - exp (-y)) y :=
    fun y => ((hasDerivAt_exp_neg y).sub ((((hasDerivAt_id' y).const_sub 1).add ((hasDerivAt_pow 2 y).div_const 2)).sub
      ((hasDerivAt_pow 3 y).div_const 6))).congr_deriv (by push_cast; ring)
  linarith [nonneg_of_deriv d (by simp) (fun x hx => by linarith [exp_neg_le hx]) hy]

/-- `Φ(-t) ≤ 1/2 - φ(0) (t - t³/6 + t⁵/40 - t⁷/336)` for `t ≥ 0`. -/
theorem tail_series {t : ℝ} (ht : 0 ≤ t) : Phi (-t) ≤ 1 / 2 - kk * (t - t ^ 3 / 6 + t ^ 5 / 40 - t ^ 7 / 336) := by
  have k0 : 0 < kk := by linarith [kk_bounds.1]
  have d : ∀ t : ℝ, HasDerivAt (fun t : ℝ => 1 / 2 - kk * (t - t ^ 3 / 6 + t ^ 5 / 40 - t ^ 7 / 336) - Phi (-t))
      (kk * (exp (-(t ^ 2 / 2)) - (1 - t ^ 2 / 2 + (t ^ 2 / 2) ^ 2 / 2 - (t ^ 2 / 2) ^ 3 / 6))) t := fun t => by
    refine (((((((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6)).add ((hasDerivAt_pow 5 t).div_const 40)).sub
      ((hasDerivAt_pow 7 t).div_const 336)).const_mul kk).const_sub (1 / 2)).sub (hasDerivAt_tail t)).congr_deriv ?_
    rw [phi_kk]; push_cast; ring
  have h := nonneg_of_deriv d (by simp [Phi_zero]) (fun x _ => mul_nonneg k0.le
    (sub_nonneg.mpr (exp_neg_ge (by positivity)))) ht
  linarith

/-- `Φ(-t) ≤ φ(t)/t` for `t > 0`. -/
theorem tail_div {t : ℝ} (ht : 0 < t) : Phi (-t) ≤ phi t / t := by
  have d : ∀ x : ℝ, 0 < x → HasDerivAt (fun x => phi x / x - Phi (-x)) (-(phi x / x ^ 2)) x := fun x hx =>
    (((hasDerivAt_phi x).div (hasDerivAt_id' x) hx.ne').sub (hasDerivAt_tail x)).congr_deriv (by field_simp; ring)
  have m : AntitoneOn (fun x => phi x / x - Phi (-x)) (Set.Ici t) :=
    antitoneOn_of_deriv_nonpos (convex_Ici _) (fun x hx => (d x (ht.trans_le hx)).continuousAt.continuousWithinAt)
      (fun x hx => (d x (ht.trans_le (interior_subset hx))).differentiableAt.differentiableWithinAt) fun x hx => by
        rw [(d x (ht.trans_le (interior_subset hx))).deriv]
        have := phi_pos x
        exact neg_nonpos.mpr (by positivity)
  have l : Tendsto (fun x => phi x / x - Phi (-x)) atTop (𝓝 0) := by
    have l2 : Tendsto phi atTop (𝓝 0) := by
      have := gauss_tendsto.const_mul kk
      rw [mul_zero] at this
      exact this.congr fun x => (phi_kk x).symm
    simpa using (l2.div_atTop tendsto_id).sub tail_tendsto
  have := le_of_tendsto l (by
    filter_upwards [eventually_ge_atTop t] with y hy
    exact m (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy) hy)
  linarith

/-- `t ≤ φ(0) (1 + 2t²) (1 - t²/6 + t⁴/40 - t⁶/336)` on `[0, 3/2]`, with room. -/
theorem poly {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 3 / 2) :
    t ≤ 0.3989 * ((1 + 2 * t ^ 2) * (1 - t ^ 2 / 6 + (t ^ 2) ^ 2 / 40 - (t ^ 2) ^ 3 / 336)) := by
  have u0 : 0 ≤ t ^ 2 := sq_nonneg t
  have u1 : t ^ 2 ≤ 9 / 4 := by nlinarith
  have a : ∀ τ : ℝ, 0 < τ → t ≤ (t ^ 2 + τ ^ 2) / (2 * τ) := fun τ hτ => by
    rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (t - τ)]
  have b1 := a 0.5 (by norm_num)
  have b2 := a 0.8 (by norm_num)
  have b3 := a 1 (by norm_num)
  have b4 := a 1.35 (by norm_num)
  generalize t ^ 2 = u at *
  have key : ∀ lo hi : ℝ, lo ≤ u → u ≤ hi → 0 ≤ (u - lo) * (hi - u) ∧ 0 ≤ (u - lo) * (hi - u) * (hi - u) ∧
      0 ≤ (u - lo) * (hi - u) * u ^ 2 := fun lo hi h1 h2 => by
    have p := mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)
    exact ⟨p, mul_nonneg p (sub_nonneg.mpr h2), mul_nonneg p (sq_nonneg u)⟩
  rcases le_total u 0.4 with c1 | c1
  · obtain ⟨p1, p2, p3⟩ := key 0 0.4 u0 c1
    refine b1.trans ?_
    norm_num at p1 p2 p3 c1 ⊢
    nlinarith
  rcases le_total u 0.9 with c2 | c2
  · obtain ⟨p1, p2, p3⟩ := key 0.4 0.9 c1 c2
    refine b2.trans ?_
    norm_num at p1 p2 p3 c1 c2 ⊢
    nlinarith
  rcases le_total u 1.6 with c3 | c3
  · obtain ⟨p1, p2, p3⟩ := key 0.9 1.6 c2 c3
    refine b3.trans ?_
    norm_num at p1 p2 p3 c2 c3 ⊢
    nlinarith
  · obtain ⟨p1, p2, p3⟩ := key 1.6 (9 / 4) c3 u1
    refine b4.trans ?_
    norm_num at p1 p2 p3 c3 ⊢
    nlinarith

/-- **The normal tail.** `Φ(-t) ≤ 1/(2 + 4t²)` for `t ≥ 0`. -/
theorem tail_le {t : ℝ} (ht : 0 ≤ t) : Phi (-t) * (2 + 4 * t ^ 2) ≤ 1 := by
  obtain ⟨k1, k2⟩ := kk_bounds
  rcases le_total t (3 / 2) with h | h
  · have s := tail_series ht
    have p := poly ht h
    have r0 : 0 ≤ 1 - t ^ 2 / 6 + (t ^ 2) ^ 2 / 40 - (t ^ 2) ^ 3 / 336 := by
      have u0 : 0 ≤ t ^ 2 := sq_nonneg t
      have u1 : t ^ 2 ≤ 9 / 4 := by nlinarith
      generalize t ^ 2 = u at *
      nlinarith [mul_nonneg (mul_nonneg u0 u0) (sub_nonneg.mpr u1)]
    have q : t ≤ kk * ((1 + 2 * t ^ 2) * (1 - t ^ 2 / 6 + (t ^ 2) ^ 2 / 40 - (t ^ 2) ^ 3 / 336)) :=
      p.trans (mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (by positivity) r0))
    have m := mul_le_mul_of_nonneg_left q ht
    calc Phi (-t) * (2 + 4 * t ^ 2) ≤ (1 / 2 - kk * (t - t ^ 3 / 6 + t ^ 5 / 40 - t ^ 7 / 336)) * (2 + 4 * t ^ 2) :=
          mul_le_mul_of_nonneg_right s (by positivity)
      _ = 1 + 2 * (t * t) - 2 * (t * (kk * ((1 + 2 * t ^ 2) * (1 - t ^ 2 / 6 + (t ^ 2) ^ 2 / 40 - (t ^ 2) ^ 3 / 336)))) := by
        ring
      _ ≤ 1 := by linarith
  · have t0 : 0 < t := by linarith
    have s := tail_div t0
    have e1 : 3.05 ≤ exp (9 / 8) := by
      have h1 := Real.exp_one_gt_d9
      have h2 := add_one_le_exp (1 / 8 : ℝ)
      rw [show (9 / 8 : ℝ) = 1 + 1 / 8 by norm_num, exp_add]
      nlinarith [exp_pos (1 / 8 : ℝ)]
    have e2 : 3.05 * (t ^ 2 / 2 - 1 / 8) ≤ exp (t ^ 2 / 2) := by
      have h2 := add_one_le_exp (t ^ 2 / 2 - 9 / 8)
      have h3 : 0 ≤ t ^ 2 / 2 - 1 / 8 := by nlinarith
      rw [show t ^ 2 / 2 = 9 / 8 + (t ^ 2 / 2 - 9 / 8) by ring, exp_add]
      calc 3.05 * (9 / 8 + (t ^ 2 / 2 - 9 / 8) - 1 / 8) ≤ exp (9 / 8) * (9 / 8 + (t ^ 2 / 2 - 9 / 8) - 1 / 8) :=
            mul_le_mul_of_nonneg_right e1 (by linarith)
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
    have e3 : kk * (2 + 4 * t ^ 2) ≤ t * exp (t ^ 2 / 2) := by
      have h3 : 0 ≤ t ^ 2 / 2 - 1 / 8 := by nlinarith
      calc kk * (2 + 4 * t ^ 2) ≤ 0.39895 * (2 + 4 * t ^ 2) := mul_le_mul_of_nonneg_right k2.le (by positivity)
        _ ≤ 3 / 2 * (3.05 * (t ^ 2 / 2 - 1 / 8)) := by nlinarith
        _ ≤ _ := mul_le_mul h e2 (by positivity) t0.le
    have e4 : phi t * (2 + 4 * t ^ 2) ≤ t := by
      rw [phi_kk, exp_neg]
      calc kk * (exp (t ^ 2 / 2))⁻¹ * (2 + 4 * t ^ 2) = kk * (2 + 4 * t ^ 2) / exp (t ^ 2 / 2) := by ring
        _ ≤ t := by rw [div_le_iff₀ (exp_pos _)]; exact e3
    calc Phi (-t) * (2 + 4 * t ^ 2) ≤ phi t / t * (2 + 4 * t ^ 2) := mul_le_mul_of_nonneg_right s (by positivity)
      _ = phi t * (2 + 4 * t ^ 2) / t := by ring
      _ ≤ 1 := by rw [div_le_one t0]; exact e4

/-- The penalty test: `s² a ≤ 2 (1 - a)` with `a = 2Φ(-s/2)`. -/
theorem penalty_cap {s : ℝ} (hs : 0 ≤ s) : 1 * s ^ 2 * (2 * Phi (-s / 2)) ≤ 2 * (1 - 2 * Phi (-s / 2)) := by
  have := tail_le (t := s / 2) (by positivity)
  rw [show -s / 2 = -(s / 2) by ring]
  nlinarith

/-- Every rule: `v a / 4 ≤ 2 (1 - a)` with `a = e^{-v/8}`. -/
theorem rule_cap (v : ℝ) : 1 / 4 * v * exp (-v / 8) ≤ 2 * (1 - exp (-v / 8)) := by
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (v / 8)) (exp_pos (-v / 8)).le
  rw [← exp_add, show v / 8 + -v / 8 = 0 by ring, exp_zero] at h
  linarith

/-! ### One pair and its swap -/

/-- A pair and its swap with the weights `1` and `m` and the accepted weight `f`. The mean acceptance probability of the two is
`a = 2f/(1 + m)`. For a coordinate `y` at `x` and `y'` at `x'`, `2f (y' - y)² (2 - a) ≤ 4y² + 4m y'²`. -/
theorem pair_sq {f m y y' : ℝ} (f0 : 0 ≤ f) (f1 : f ≤ 1) (fm : f ≤ m) :
    2 * f * (y' - y) ^ 2 * (2 - 2 * f / (1 + m)) ≤ 4 * y ^ 2 + 4 * m * y' ^ 2 := by
  have p : 0 < 1 + m := by linarith
  have e : 2 * f * (y' - y) ^ 2 * (2 - 2 * f / (1 + m)) = 4 * (f * (1 + m - f)) * (y' - y) ^ 2 / (1 + m) := by field_simp; ring
  rw [e, div_le_iff₀ p]
  have h : f * (1 + m - f) ≤ m := by nlinarith [mul_nonneg (sub_nonneg.mpr f1) (sub_nonneg.mpr fm)]
  nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg (y' - y)), sq_nonneg (y + m * y')]

/-- The cost of a pair for a rule whose mean acceptance probability is at most `a`, with `k v a ≤ 2 (1 - a)`. The batch sizes
of the pair and of its swap are `b` and `b'`, and `S` is the squared length of the move, `σ2 S ≤ v b` and `σ2 S ≤ v b'`. -/
theorem pair_cost {k v a f m σ2 S b b' : ℝ} (k0 : 0 ≤ k) (v0 : 0 ≤ v) (f0 : 0 ≤ f) (m0 : 0 ≤ m) (h : 2 * f ≤ a * (1 + m))
    (ha : k * v * a ≤ 2 * (1 - a)) (hb : σ2 * S ≤ v * b) (hb' : σ2 * S ≤ v * b') (b0 : 0 ≤ b) (b0' : 0 ≤ b') :
    k * σ2 * S * f * (1 + m) ≤ (b + b' * m) * (1 + m - 2 * f) := by
  have h1 : σ2 * S * (1 + m) ≤ v * (b + b' * m) := by nlinarith [mul_le_mul_of_nonneg_right hb' m0]
  have h2 : k * v * f ≤ 1 + m - 2 * f := by
    have := mul_le_mul_of_nonneg_left h (mul_nonneg k0 v0)
    have := mul_le_mul_of_nonneg_right ha (by linarith : 0 ≤ 1 + m)
    nlinarith
  have M0 : 0 ≤ b + b' * m := by positivity
  calc k * σ2 * S * f * (1 + m) = k * f * (σ2 * S * (1 + m)) := by ring
    _ ≤ k * f * (v * (b + b' * m)) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (b + b' * m) * (k * v * f) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 M0

/-! ### The free parameter -/

/-- `2l A ≤ M + l² A u` whenever `A ≤ M u`. -/
theorem quad {A M u l : ℝ} (A0 : 0 ≤ A) (M0 : 0 ≤ M) (u0 : 0 ≤ u) (h : A ≤ M * u) : 2 * l * A ≤ M + l ^ 2 * (A * u) := by
  rcases u0.eq_or_lt with h0 | h0
  · rw [← h0, mul_zero] at h
    rw [le_antisymm h A0]; simpa using M0
  · have : 0 ≤ u * (M + l ^ 2 * (A * u) - 2 * l * A) := by nlinarith [mul_nonneg A0 (sq_nonneg (1 - l * u))]
    linarith [nonneg_of_mul_nonneg_right this h0]

/-- The averages. `X` is the weighted sum of the squared jumps, `Y` its part from rejections, `X + Y ≤ M` the bound of the first
step, and the last hypothesis the bound of the cost `E` for every value of the free parameter. -/
theorem solve {k X Y M E : ℝ} (k0 : 0 < k) (X0 : 0 ≤ X) (Y0 : 0 ≤ Y) (E0 : 0 ≤ E) (YX : Y ≤ X) (h : X + Y ≤ M)
    (hl : ∀ l, 0 ≤ l → 2 * l * (k * X) ≤ E + l ^ 2 * (k * Y)) : k * M * X ≤ 2 * (M - X) * E := by
  rcases X0.eq_or_lt with hX | hX
  · rw [← hX, mul_zero]; have : 0 ≤ M := by linarith
    positivity
  have cs : k * X ^ 2 ≤ E * Y := by
    rcases Y0.eq_or_lt with hY | hY
    · exfalso
      have := hl ((E + 1) / (k * X)) (by positivity)
      rw [← hY, show 2 * ((E + 1) / (k * X)) * (k * X) = 2 * (E + 1) by field_simp] at this
      linarith
    · have := hl (X / Y) (by positivity)
      have e : 2 * (X / Y) * (k * X) - (X / Y) ^ 2 * (k * Y) = k * X ^ 2 / Y := by field_simp; ring
      rw [← div_le_iff₀ hY]; linarith
  have MY : M * Y ≤ 2 * X * (M - X) := by
    have h1 := mul_nonneg X0 (by linarith : 0 ≤ M - X - Y)
    have h2 := mul_nonneg (by linarith : 0 ≤ M - X) (by linarith : 0 ≤ X - Y)
    nlinarith
  have M0 : 0 ≤ M := by linarith
  have : X * (k * M * X) ≤ X * (2 * (M - X) * E) := by
    nlinarith [mul_le_mul_of_nonneg_left cs M0, mul_le_mul_of_nonneg_left MY E0]
  exact le_of_mul_le_mul_left this hX

end RTS.WhiteScalar
