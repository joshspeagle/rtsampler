import RTS.HighDim.Recurrence.HalfWaves
import RTS.HighDim.Recurrence.ReturnAfterPeriod

/-!
# Zeros of a perturbed oscillator (paper: `res:recurrence`)

`Q' = V`, `V' = -Ω Q` with `|Ω - w²| ≤ κ`. In the frame that rotates with the frequency `w` the vector `(wQ, V)` changes at the
relative rate `κ/w`. For small `κ` there is a zero of `Q` in `[0, 2π/w]`, and the next one follows after `π/w + O(κ)` (`hill`).
-/

open Real Set

namespace RTS.LargeHill

open LargeReturn LargeWave

variable {Q V Ω : ℝ → ℝ} {w κ : ℝ}

/-- `r² = w² Q² + V²`. -/
def r2 (w : ℝ) (Q V : ℝ → ℝ) (θ : ℝ) : ℝ := w ^ 2 * Q θ ^ 2 + V θ ^ 2

theorem r2_nonneg (θ : ℝ) : 0 ≤ r2 w Q V θ := by unfold r2; positivity

/-- `r²` changes by a factor of at most `4` on `[0, 4π/w]`. -/
theorem r2_bounds (hw : 0 < w) (hκ : 0 ≤ κ) (hκ' : κ * (4 * π) ≤ w ^ 2) (dQ : ∀ θ, HasDerivAt Q (V θ) θ)
    (dV : ∀ θ ∈ Icc 0 (4 * π / w), HasDerivAt V (-(Ω θ * Q θ)) θ) (hΩ : ∀ θ ∈ Icc 0 (4 * π / w), |Ω θ - w ^ 2| ≤ κ)
    {θ : ℝ} (hθ : θ ∈ Icc 0 (4 * π / w)) :
    r2 w Q V θ ≤ 4 * r2 w Q V 0 ∧ r2 w Q V 0 ≤ 4 * r2 w Q V θ := by
  have πp := pi_pos
  have dr : ∀ θ ∈ Icc 0 (4 * π / w), HasDerivAt (r2 w Q V) (2 * (w ^ 2 - Ω θ) * Q θ * V θ) θ := fun θ hθ => by
    have := (((dQ θ).pow 2).const_mul (w ^ 2)).add ((dV θ hθ).pow 2)
    refine this.congr_deriv ?_
    push_cast; ring
  have rate : ∀ θ ∈ Icc 0 (4 * π / w), |2 * (w ^ 2 - Ω θ) * Q θ * V θ| ≤ κ / w * r2 w Q V θ := fun θ hθ => by
    have h1 := hΩ θ hθ
    rw [abs_sub_comm] at h1
    have h2 : 2 * w * |Q θ * V θ| ≤ r2 w Q V θ := by
      unfold r2; rw [abs_mul]; nlinarith [sq_nonneg (w * |Q θ| - |V θ|), sq_abs (Q θ), sq_abs (V θ)]
    have e : |2 * (w ^ 2 - Ω θ) * Q θ * V θ| = |w ^ 2 - Ω θ| / w * (2 * w * |Q θ * V θ|) := by
      rw [show 2 * (w ^ 2 - Ω θ) * Q θ * V θ = 2 * (w ^ 2 - Ω θ) * (Q θ * V θ) by ring, abs_mul, abs_mul, abs_two]; field_simp
    rw [e]; gcongr
  have de : ∀ (s : ℝ), ∀ θ ∈ Icc 0 (4 * π / w), HasDerivAt (fun θ => r2 w Q V θ * exp (s * θ))
      ((2 * (w ^ 2 - Ω θ) * Q θ * V θ + s * r2 w Q V θ) * exp (s * θ)) θ := fun s θ hθ => by
    have h1 : HasDerivAt (fun θ => s * θ) s θ := by simpa using (hasDerivAt_id' θ).const_mul s
    exact ((dr θ hθ).mul h1.exp).congr_deriv (by ring)
  have small : exp (κ / w * θ) ≤ 4 := by
    have h1 : κ / w * θ ≤ 1 := by
      calc κ / w * θ ≤ κ / w * (4 * π / w) := by have := hθ.2; gcongr
        _ = κ * (4 * π) / w ^ 2 := by field_simp
        _ ≤ 1 := by rw [div_le_one (by positivity)]; exact hκ'
    have := exp_le_exp.mpr h1
    linarith [exp_one_lt_d9]
  have T0 : 0 ≤ 4 * π / w := by positivity
  have conv : Convex ℝ (Icc 0 (4 * π / w)) := convex_Icc _ _
  have m0 : (0 : ℝ) ∈ Icc 0 (4 * π / w) := left_mem_Icc.mpr T0
  have ct : ∀ s, ContinuousOn (fun θ => r2 w Q V θ * exp (s * θ)) (Icc 0 (4 * π / w)) := fun s θ hθ =>
    (de s θ hθ).continuousAt.continuousWithinAt
  constructor
  · have m : AntitoneOn (fun θ => r2 w Q V θ * exp (-(κ / w) * θ)) (Icc 0 (4 * π / w)) :=
      antitoneOn_of_deriv_nonpos conv (ct _) (fun θ hθ =>
          (de _ θ (interior_subset hθ)).differentiableAt.differentiableWithinAt) fun θ hθ => by
        rw [(de _ θ (interior_subset hθ)).deriv]
        have := (le_abs_self _).trans (rate θ (interior_subset hθ))
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (exp_pos _).le
    have := m m0 hθ hθ.1
    simp only [mul_zero, exp_zero, mul_one] at this
    have e : r2 w Q V θ = r2 w Q V θ * exp (-(κ / w) * θ) * exp (κ / w * θ) := by
      rw [mul_assoc, ← exp_add]; simp
    rw [e]
    calc _ ≤ r2 w Q V 0 * 4 := mul_le_mul this small (exp_pos _).le (r2_nonneg 0)
      _ = _ := by ring
  · have m : MonotoneOn (fun θ => r2 w Q V θ * exp (κ / w * θ)) (Icc 0 (4 * π / w)) :=
      monotoneOn_of_deriv_nonneg conv (ct _) (fun θ hθ =>
          (de _ θ (interior_subset hθ)).differentiableAt.differentiableWithinAt) fun θ hθ => by
        rw [(de _ θ (interior_subset hθ)).deriv]
        have := (abs_le.mp (rate θ (interior_subset hθ))).1
        exact mul_nonneg (by linarith) (exp_pos _).le
    have := m m0 hθ hθ.1
    simp only [mul_zero, exp_zero, mul_one] at this
    calc _ ≤ r2 w Q V θ * exp (κ / w * θ) := this
      _ ≤ r2 w Q V θ * 4 := mul_le_mul_of_nonneg_left small (r2_nonneg θ)
      _ = _ := by ring

theorem move_on {f f' : ℝ → ℝ} {s M : ℝ} (hf : ∀ t ∈ Icc 0 s, HasDerivAt f (f' t) t) (hb : ∀ t ∈ Icc 0 s, |f' t| ≤ M) {t : ℝ}
    (ht : t ∈ Icc 0 s) : |f t - f 0| ≤ M * t := by
  have := norm_image_sub_le_of_norm_deriv_le_segment' (f := f) (f' := f') (C := M) (a := 0) (b := s)
    (fun x hx => (hf x hx).hasDerivWithinAt) (fun x hx => by rw [Real.norm_eq_abs]; exact hb x ⟨hx.1, hx.2.le⟩) t ht
  rwa [Real.norm_eq_abs, sub_zero] at this

/-- The solution against the free oscillator from the time `b`. -/
theorem near (hw : 0 < w) (hκ : 0 ≤ κ) (hκ' : κ * (4 * π) ≤ w ^ 2) (dQ : ∀ θ, HasDerivAt Q (V θ) θ)
    (dV : ∀ θ ∈ Icc 0 (4 * π / w), HasDerivAt V (-(Ω θ * Q θ)) θ) (hΩ : ∀ θ ∈ Icc 0 (4 * π / w), |Ω θ - w ^ 2| ≤ κ)
    {b s : ℝ} (hb : 0 ≤ b) (hs : 0 ≤ s)
    (hbs : b + s ≤ 4 * π / w) {ρ : ℝ} (hρ : 0 ≤ ρ) (hr : r2 w Q V b ≤ ρ ^ 2) :
    |w * Q (b + s) - (w * Q b * cos (w * s) + V b * sin (w * s))| ≤ 8 * κ / w * ρ * s := by
  have size : ∀ t ∈ Icc 0 s, |Q (b + t)| ≤ 4 * ρ / w := fun t ht => by
    have h1 := (r2_bounds hw hκ hκ' dQ dV hΩ (θ := b + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩).1
    have h2 := (r2_bounds hw hκ hκ' dQ dV hΩ (θ := b) ⟨hb, by linarith⟩).2
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    have h3 : w ^ 2 * Q (b + t) ^ 2 ≤ 16 * ρ ^ 2 := by unfold r2 at *; nlinarith [sq_nonneg (V (b + t))]
    rw [div_pow, le_div_iff₀ (by positivity)]; linarith
  have dQ' : ∀ t, HasDerivAt (fun t => Q (b + t)) (V (b + t)) t := fun t => (dQ (b + t)).comp_const_add b t
  have dV' : ∀ t ∈ Icc 0 s, HasDerivAt (fun t => V (b + t)) (-(Ω (b + t) * Q (b + t))) t := fun t ht =>
    (dV (b + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩).comp_const_add b t
  have d1 : ∀ t ∈ Icc 0 s, HasDerivAt (fun t => w * Q (b + t) * cos (w * t) - V (b + t) * sin (w * t))
      ((Ω (b + t) - w ^ 2) * Q (b + t) * sin (w * t)) t := fun t ht => by
    obtain ⟨c, s⟩ := trig_deriv w t
    exact ((((dQ' t).const_mul w).mul c).sub ((dV' t ht).mul s)).congr_deriv (by ring)
  have d2 : ∀ t ∈ Icc 0 s, HasDerivAt (fun t => w * Q (b + t) * sin (w * t) + V (b + t) * cos (w * t))
      (-((Ω (b + t) - w ^ 2) * Q (b + t) * cos (w * t))) t := fun t ht => by
    obtain ⟨c, s⟩ := trig_deriv w t
    exact ((((dQ' t).const_mul w).mul s).add ((dV' t ht).mul c)).congr_deriv (by ring)
  have bd : ∀ t ∈ Icc 0 s, ∀ x : ℝ, |x| ≤ 1 → |(Ω (b + t) - w ^ 2) * Q (b + t) * x| ≤ κ * (4 * ρ / w) := fun t ht x hx => by
    rw [abs_mul, abs_mul]
    have h1 := hΩ (b + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    calc _ ≤ κ * (4 * ρ / w) * 1 := mul_le_mul (mul_le_mul h1 (size t ht) (abs_nonneg _) hκ) hx (abs_nonneg _) (by positivity)
      _ = _ := mul_one _
  have ms : s ∈ Icc 0 s := ⟨hs, le_rfl⟩
  have e1 := move_on d1 (fun t ht => bd t ht _ (abs_sin_le_one _)) ms
  have e2 := move_on d2 (fun t ht => by rw [abs_neg]; exact bd t ht _ (abs_cos_le_one _)) ms
  simp only [add_zero, mul_zero, cos_zero, sin_zero, mul_one, sub_zero, zero_add] at e1 e2
  obtain ⟨X, hX⟩ : ∃ X, X = w * Q (b + s) * cos (w * s) - V (b + s) * sin (w * s) - w * Q b := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = w * Q (b + s) * sin (w * s) + V (b + s) * cos (w * s) - V b := ⟨_, rfl⟩
  rw [← hX] at e1
  rw [← hY] at e2
  have cs := sin_sq_add_cos_sq (w * s)
  have e : w * Q (b + s) - (w * Q b * cos (w * s) + V b * sin (w * s)) = X * cos (w * s) + Y * sin (w * s) := by
    rw [hX, hY]; linear_combination (-(w * Q (b + s))) * cs
  rw [e]
  have pr : ∀ {p q B : ℝ}, |p| ≤ B → |q| ≤ 1 → |p * q| ≤ B := fun {p q B} hp hq => by
    rw [abs_mul]; exact (mul_le_mul hp hq (abs_nonneg _) ((abs_nonneg _).trans hp)).trans (by rw [mul_one])
  refine (abs_add_le _ _).trans ((add_le_add (pr e1 (abs_cos_le_one _)) (pr e2 (abs_sin_le_one _))).trans (le_of_eq ?_))
  ring

/-- `(2/π) x ≤ sin x` on `[0, π/2]`. -/
theorem jordan {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ π / 2) : 2 / π * x ≤ sin x := mul_le_sin h0 h1

/-- **The zeros.** -/
theorem hill (hw : 0 < w) (hκ : 0 ≤ κ) (hκ' : κ * (96 * π) ≤ w ^ 2) (dQ : ∀ θ, HasDerivAt Q (V θ) θ)
    (dV : ∀ θ ∈ Icc 0 (4 * π / w), HasDerivAt V (-(Ω θ * Q θ)) θ) (hΩ : ∀ θ ∈ Icc 0 (4 * π / w), |Ω θ - w ^ 2| ≤ κ)
        (ne : 0 < r2 w Q V 0) :
    ∃ t₀ ∈ Icc 0 (2 * π / w), ∃ L > 0, |L - π / w| ≤ 8 * π ^ 2 / w ^ 3 * κ ∧ Q t₀ = 0 ∧ Q (t₀ + L) = 0 ∧
      ∀ t ∈ Ioo t₀ (t₀ + L), Q t ≠ 0 := by
  have πp := pi_pos
  have w2 : 0 < w ^ 2 := by positivity
  have κ4 : κ * (4 * π) ≤ w ^ 2 := by nlinarith [mul_nonneg hκ πp.le]
  have cQ : Continuous Q := continuous_iff_continuousAt.mpr fun θ => (dQ θ).continuousAt
  have eq1 : w * (π / w) = π := by field_simp
  have p1 : 0 < π / w := by positivity
  have T4 : 4 * π / w = 4 * (π / w) := by ring
  have T2 : 2 * π / w = 2 * (π / w) := by ring
  have nr := fun {b s ρ : ℝ} => near (b := b) (s := s) (ρ := ρ) hw hκ κ4 dQ dV hΩ
  -- a zero in `[0, 2π/w]`
  obtain ⟨t₀, m0, z0⟩ : ∃ t₀ ∈ Icc 0 (2 * π / w), Q t₀ = 0 := by
    by_contra hn
    push Not at hn
    obtain ⟨ρ, ρ0, hρ⟩ : ∃ ρ, 0 < ρ ∧ r2 w Q V 0 = ρ ^ 2 := ⟨√(r2 w Q V 0), sqrt_pos.mpr ne, (sq_sqrt ne.le).symm⟩
    -- constant sign
    have sgn : ∀ s ∈ Icc 0 (2 * π / w), ∀ t ∈ Icc 0 (2 * π / w), 0 < Q s * Q t := fun s hs t ht => by
      by_contra hc
      push Not at hc
      have m : uIcc s t ⊆ Icc 0 (2 * π / w) := ordConnected_Icc.uIcc_subset hs ht
      have : (0 : ℝ) ∈ uIcc (Q s) (Q t) := by
        rcases mul_nonpos_iff.mp hc with ⟨a, b⟩ | ⟨a, b⟩
        · rw [uIcc_of_ge (b.trans a)]; exact ⟨b, a⟩
        · rw [uIcc_of_le (a.trans b)]; exact ⟨a, b⟩
      obtain ⟨x, hx, e⟩ := intermediate_value_uIcc cQ.continuousOn this
      exact hn x (m hx) e
    have err : ∀ s, 0 ≤ s → s ≤ 2 * (π / w) → 8 * κ / w * ρ * s ≤ ρ / 6 := fun s h0 h1 => by
      calc 8 * κ / w * ρ * s ≤ 8 * κ / w * ρ * (2 * (π / w)) := by gcongr
        _ = κ * (96 * π) / w ^ 2 * (ρ / 6) := by field_simp; ring
        _ ≤ 1 * (ρ / 6) := by gcongr; rw [div_le_one w2]; exact hκ'
        _ = _ := one_mul _
    have opp : ∀ s, 0 ≤ s → s ≤ π / w → |w * Q s| ≤ ρ / 3 := fun s h0 h1 => by
      have a1 := (nr le_rfl h0 (by rw [T4]; linarith) ρ0.le hρ.le).trans (err s h0 (by linarith))
      have a2 := (nr le_rfl (s := s + π / w) (by linarith) (by rw [T4]; linarith) ρ0.le hρ.le).trans
        (err (s + π / w) (by linarith) (by linarith))
      rw [mul_add, eq1, cos_add_pi, sin_add_pi] at a2
      simp only [zero_add] at a1 a2
      have pq := sgn s ⟨h0, by rw [T2]; linarith⟩ (s + π / w) ⟨by linarith, by rw [T2]; linarith⟩
      rw [abs_le] at a1 a2 ⊢
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos pq with ⟨x, y⟩ | ⟨x, y⟩
      · have := mul_pos hw x; have := mul_pos hw y; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
      · have := mul_neg_of_pos_of_neg hw x; have := mul_neg_of_pos_of_neg hw y; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
    have b1 := opp 0 le_rfl p1.le
    have b2 := opp (π / w / 2) (by positivity) (by linarith)
    have b3 := (nr le_rfl (s := π / w / 2) (by positivity) (by rw [T4]; linarith) ρ0.le hρ.le).trans
      (err _ (by positivity) (by linarith))
    rw [show w * (π / w / 2) = π / 2 by rw [mul_div_assoc', eq1], cos_pi_div_two, sin_pi_div_two] at b3
    simp only [zero_add, mul_zero, mul_one] at b3
    have b4 : |V 0| ≤ ρ / 2 := by rw [abs_le] at *; constructor <;> linarith [b2.1, b2.2, b3.1, b3.2]
    have s1 : (w * Q 0) ^ 2 ≤ (ρ / 3) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) b1 2
    have s2 : V 0 ^ 2 ≤ (ρ / 2) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) b4 2
    have s3 : (w * Q 0) ^ 2 + V 0 ^ 2 = ρ ^ 2 := by rw [← hρ, r2]; ring
    nlinarith [sq_pos_of_pos ρ0]
  rw [T2] at m0
  have r0 := (r2_bounds hw hκ κ4 dQ dV hΩ (θ := t₀) ⟨m0.1, by rw [T4]; linarith [m0.2]⟩).2
  have v2 : r2 w Q V t₀ = V t₀ ^ 2 := by rw [r2, z0]; ring
  have v0 : V t₀ ≠ 0 := fun e => by rw [v2, e] at r0; norm_num at r0; linarith
  have va : 0 < |V t₀| := abs_pos.mpr v0
  -- the next zero
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 8 * π ^ 2 / w ^ 3 * κ := ⟨_, rfl⟩
  have δ0 : 0 ≤ δ := by rw [hδ]; positivity
  have wδ : w * δ ≤ π / 12 := by
    calc w * δ = κ * (96 * π) / w ^ 2 * (π / 12) := by rw [hδ]; field_simp; ring
      _ ≤ 1 * (π / 12) := by gcongr; rw [div_le_one w2]; exact hκ'
      _ = _ := one_mul _
  have δ1 : δ ≤ π / w / 12 := by
    rw [div_div, mul_comm w 12, ← div_div, le_div_iff₀ hw]; linarith
  have sg : ∀ s, 0 ≤ s → s ≤ 2 * (π / w) →
      V t₀ ^ 2 * (sin (w * s) - 8 * κ / w * s) ≤ w * (V t₀ * Q (t₀ + s)) ∧
      w * (V t₀ * Q (t₀ + s)) ≤ V t₀ ^ 2 * (sin (w * s) + 8 * κ / w * s) := fun s h0 h1 => by
    have a := nr m0.1 h0 (by rw [T4]; linarith [m0.2]) va.le (by rw [v2, sq_abs])
    rw [z0, mul_zero, zero_mul, zero_add] at a
    have a2 := mul_le_mul_of_nonneg_left a va.le
    rw [← abs_mul, abs_le] at a2
    have e1 : |V t₀| * (8 * κ / w * |V t₀| * s) = V t₀ ^ 2 * (8 * κ / w * s) := by rw [← sq_abs (V t₀)]; ring
    rw [e1] at a2
    have e2 : V t₀ * (w * Q (t₀ + s) - V t₀ * sin (w * s)) = w * (V t₀ * Q (t₀ + s)) - V t₀ ^ 2 * sin (w * s) := by ring
    rw [e2] at a2
    constructor <;> linarith [a2.1, a2.2]
  have vv : 0 < V t₀ ^ 2 := by positivity
  have κw : 8 * κ / w * (π / w) ≤ 1 / 12 := by
    calc 8 * κ / w * (π / w) = κ * (96 * π) / w ^ 2 * (1 / 12) := by field_simp; ring
      _ ≤ 1 * (1 / 12) := by gcongr; rw [div_le_one w2]; exact hκ'
      _ = _ := one_mul _
  have posi : ∀ s, 0 < s → s < π / w - δ → 0 < V t₀ * Q (t₀ + s) := fun s h0 h1 => by
    have a := (sg s h0.le (by linarith)).1
    have ws : w * s < π - w * δ := by have := mul_lt_mul_of_pos_left h1 hw; rwa [mul_sub, eq1] at this
    have key : 0 < sin (w * s) - 8 * κ / w * s := by
      rcases le_total (w * s) (π / 2) with h | h
      · have j := jordan (by positivity) h
        have : 8 * κ / w * s ≤ 1 / π * (w * s) := by
          have : 8 * κ / w ≤ 1 / π * w := by
            rw [div_le_iff₀ hw, one_div, ← div_eq_inv_mul, div_mul_eq_mul_div, le_div_iff₀ πp]; nlinarith [mul_nonneg hκ πp.le]
          calc 8 * κ / w * s ≤ 1 / π * w * s := by gcongr
            _ = _ := by ring
        have p2 : 0 < 1 / π * (w * s) := by positivity
        have : 2 / π * (w * s) = 2 * (1 / π * (w * s)) := by ring
        linarith
      · have j := jordan (x := π - w * s) (by nlinarith [mul_nonneg hw.le δ0]) (by linarith)
        rw [sin_pi_sub] at j
        have j2 : 2 / π * (w * δ) < 2 / π * (π - w * s) := by gcongr; linarith
        have e : 2 / π * (w * δ) = 2 * (8 * κ / w * (π / w)) := by rw [hδ]; field_simp
        have h3 : 8 * κ / w * s ≤ 8 * κ / w * (π / w) := by gcongr; linarith
        have h4 : 0 ≤ 8 * κ / w * (π / w) := by positivity
        linarith
    have : 0 < w * (V t₀ * Q (t₀ + s)) := lt_of_lt_of_le (mul_pos vv key) a
    exact (mul_pos_iff_of_pos_left hw).mp this
  have e0 : 2 / π * (w * δ) = 2 * (8 * κ / w * (π / w)) := by rw [hδ]; field_simp
  have nega : V t₀ * Q (t₀ + (π / w + δ)) ≤ 0 := by
    have a := (sg (π / w + δ) (by linarith) (by linarith)).2
    have j := jordan (x := w * δ) (by positivity) (by linarith)
    have es : sin (w * (π / w + δ)) = -sin (w * δ) := by rw [mul_add, eq1, add_comm, sin_add_pi]
    rw [es] at a
    have h3 : 8 * κ / w * (π / w + δ) ≤ 2 * (8 * κ / w * (π / w)) := by
      calc 8 * κ / w * (π / w + δ) ≤ 8 * κ / w * (2 * (π / w)) := by gcongr; linarith
        _ = _ := by ring
    have : w * (V t₀ * Q (t₀ + (π / w + δ))) ≤ 0 := a.trans (mul_nonpos_of_nonneg_of_nonpos vv.le (by linarith))
    by_contra hn
    push Not at hn
    exact absurd (mul_pos hw hn) (not_lt.mpr this)
  have half : 0 < V t₀ * Q (t₀ + π / w / 2) := posi _ (by positivity) (by linarith)
  have cf : Continuous fun s => V t₀ * Q (t₀ + s) := continuous_const.mul (cQ.comp (continuous_const.add continuous_id))
  obtain ⟨s, ms, hs⟩ := intermediate_value_Icc' (show π / w / 2 ≤ π / w + δ by linarith) cf.continuousOn ⟨nega, half.le⟩
  have hs' : Q (t₀ + s) = 0 := (mul_eq_zero.mp hs).resolve_left v0
  have cl : IsClosed {s | Q (t₀ + s) = 0} := isClosed_eq (cQ.comp (continuous_const.add continuous_id)) continuous_const
  obtain ⟨L, ⟨mL, zL⟩, lL⟩ := (isCompact_Icc.inter_right cl).exists_isLeast ⟨s, ms, hs'⟩
  have zL' : Q (t₀ + L) = 0 := zL
  have L0 : 0 < L := lt_of_lt_of_le (by positivity) mL.1
  refine ⟨t₀, by rw [T2]; exact m0, L, L0, ?_, z0, zL', fun t ht => ?_⟩
  · rw [← hδ, abs_le]
    refine ⟨?_, by linarith [mL.2]⟩
    by_contra hn
    push Not at hn
    have := posi L L0 (by linarith)
    rw [zL', mul_zero] at this
    exact lt_irrefl _ this
  · have e : t = t₀ + (t - t₀) := by ring
    intro z
    rw [e] at z
    rcases lt_or_ge (t - t₀) (π / w / 2) with h | h
    · have := posi (t - t₀) (by linarith [ht.1]) (by linarith)
      rw [z, mul_zero] at this
      exact lt_irrefl _ this
    · exact absurd (lL ⟨⟨h, by linarith [ht.2, mL.2]⟩, z⟩) (not_le.mpr (by linarith [ht.2]))

/-- The least period is twice the distance of consecutive zeros. -/
theorem two {R q a : ℝ → ℝ} {T : ℝ} (h : Wave R q a T) {t₀ L : ℝ} (hL : 0 < L) (z0 : q t₀ = 0) (z1 : q (t₀ + L) = 0)
    (ne : ∀ t ∈ Ioo t₀ (t₀ + L), q t ≠ 0) : T = 2 * L := by
  obtain ⟨l1, l2⟩ := h.length (by linarith) z0 z1 ne
  rw [add_sub_cancel_left] at l1 l2
  refine le_antisymm l2 ?_
  by_contra hn
  push Not at hn
  have p := (h.per t₀).2
  rcases eq_or_lt_of_le l1 with e | e
  · -- `T = L` contradicts the sign change at the second zero
    have s1 := (h.symm _ z1 (L / 2)).2
    have s2 := (h.per (t₀ + L / 2)).2
    rw [← e, show t₀ + L / 2 + L = t₀ + L + L / 2 by ring, s1, show t₀ + L - L / 2 = t₀ + L / 2 by ring] at s2
    exact ne (t₀ + L / 2) ⟨by linarith, by linarith⟩ (by linarith)
  · have s1 := (h.symm _ z1 (T - L)).2
    rw [show t₀ + L + (T - L) = t₀ + T by ring, p, z0] at s1
    exact ne (t₀ + L - (T - L)) ⟨by linarith, by linarith⟩ (by linarith)

end RTS.LargeHill
