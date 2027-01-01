import RTS.Concentration.LimitMap.LargeRadiusKick
import RTS.Concentration.LimitMap.CircularOrbitContraction

/-!
# Global attraction of the noisy circular orbit (paper: `prop:apx-attract`)

Every orbit of the limit map that starts in `R > Q²` converges to `(R_σ, 0)`. The results hold for every refresh factor `1 - γ' h` with a rate `γ'` that may
change with `h`, where `0 ≤ γ' ≤ γᵣ` and `γᵣ - γ' ≤ K h`.
-/

open Real Filter Topology

namespace RTS.Attraction

open RTS.LyapunovStep RTS.LargeRadius RTS.LocalContraction

/-- The limit map under friction scaling. -/
noncomputable def F (γn γr h : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (F1 h (2 * γn * h) z.1 z.2, F2 h (2 * γn * h) (1 - γr * h) z.1 z.2)

def mz (z : ℝ × ℝ) : ℝ := z.1 - z.2 ^ 2

/-- `X₊` is mapped into itself, and `|e| ≤ √r`. -/
theorem step_pos {γn γr h : ℝ} (hγ : 0 < γn) (hr : 0 ≤ γr) (h0 : 0 < h) (h3 : γr * h ≤ 1)
    {z : ℝ × ℝ} (hz : 0 < mz z) :
    0 < mz (F γn γr h z) ∧ ee h (2 * γn * h) z.1 z.2 ^ 2 ≤ rr h z.1 z.2 := by
  have s0 : 0 ≤ 2 * γn * h := by positivity
  have hz' : 0 < z.1 - z.2 ^ 2 := hz
  have e := m1_eq h0 s0 hz'
  have r0 := rr_pos (h := h) hz'
  have b0 : 0 ≤ bb h (2 * γn * h) z.1 z.2 := by unfold bb GG; positivity
  have m0 : 0 < rr h z.1 z.2 - ee h (2 * γn * h) z.1 z.2 ^ 2 := by
    have : 0 < (z.1 - z.2 ^ 2) * (1 + bb h (2 * γn * h) z.1 z.2) := by positivity
    rw [← e] at this
    exact pos_of_mul_pos_left this (by positivity)
  refine ⟨?_, by linarith⟩
  have r' : 0 ≤ γr * h := by positivity
  have : mz (F γn γr h z) = (rr h z.1 z.2 - ee h (2 * γn * h) z.1 z.2 ^ 2) +
      (1 - (1 - γr * h) ^ 2) * (ee h (2 * γn * h) z.1 z.2 + h / 2) ^ 2 := by
    simp only [mz, F, F1, F2]; ring
  rw [this]
  have : 0 ≤ (1 - (1 - γr * h) ^ 2) * (ee h (2 * γn * h) z.1 z.2 + h / 2) ^ 2 :=
    mul_nonneg (by nlinarith) (sq_nonneg _)
  linarith

/-- Radius and cosine at the midpoint. -/
noncomputable def rad (h : ℝ) (z : ℝ × ℝ) : ℝ := √(rr h z.1 z.2)
noncomputable def cs (h : ℝ) (z : ℝ × ℝ) : ℝ := pp h z.2 / rad h z

theorem rad_spec {h : ℝ} {z : ℝ × ℝ} (hz : 0 < mz z) : 0 < rad h z ∧ rr h z.1 z.2 = rad h z ^ 2 ∧
    pp h z.2 = rad h z * cs h z ∧ -1 ≤ cs h z ∧ cs h z < 1 := by
  have r0 := rr_pos (h := h) (show 0 < z.1 - z.2 ^ 2 from hz)
  have p0 : 0 < rad h z := sqrt_pos.mpr r0
  have e : rr h z.1 z.2 = rad h z ^ 2 := (sq_sqrt r0.le).symm
  have hp : pp h z.2 = rad h z * cs h z := by unfold cs; field_simp
  have := rr_sub h z.1 z.2
  have hz' : 0 < z.1 - z.2 ^ 2 := hz
  have b := abs_lt_of_sq_lt_sq (show pp h z.2 ^ 2 < rad h z ^ 2 by linarith) p0.le
  rw [abs_lt] at b
  refine ⟨p0, e, hp, ?_, ?_⟩
  · unfold cs; rw [le_div_iff₀ p0]; linarith [b.1]
  · unfold cs; rw [div_lt_one p0]; exact b.2

theorem next_mid {γn γr h : ℝ} (z : ℝ × ℝ) :
    rr h (F γn γr h z).1 (F γn γr h z).2 = rr h z.1 z.2 + (1 + (1 - γr * h)) *
      (h * ee h (2 * γn * h) z.1 z.2) + (1 + (1 - γr * h)) * h ^ 2 / 2 ∧
    pp h (F γn γr h z).2 = (1 - γr * h) * ee h (2 * γn * h) z.1 z.2 +
      (1 + (1 - γr * h)) * h / 2 := by
  constructor
  · simp only [F, F1, F2, rr]; ring
  · simp only [F, F2, pp]; ring

theorem rad_le {γn γr h : ℝ} (hγ : 0 < γn) (hr : 0 ≤ γr) (h0 : 0 < h) (h3 : γr * h ≤ 1)
    {z : ℝ × ℝ} (hz : 0 < mz z) : rad h (F γn γr h z) ≤ rad h z + h := by
  obtain ⟨p0, e, -, -, -⟩ := rad_spec (h := h) hz
  have hb := abs_le_of_sq_le_sq ((step_pos hγ hr h0 h3 hz).2.trans_eq e) p0.le
  have r' : 0 ≤ γr * h := by positivity
  unfold rad at p0 e hb ⊢
  rw [sqrt_le_left (by positivity), (next_mid z).1]
  rw [abs_le] at hb
  nlinarith [mul_nonneg (mul_nonneg h0.le (by linarith : 0 ≤ 2 - γr * h)) (sub_nonneg.mpr hb.2),
    mul_nonneg (mul_nonneg h0.le r') p0.le, mul_nonneg r' (mul_pos h0 h0).le]

theorem arith_out {h s b μ η T : ℝ} (h0 : 0 < h) (h1 : h ≤ 1 / 384) (s0 : 0 < s) (b0 : 0 < b)
    (hη : η ≤ h / 64) (hμ : 8 * h * s + b ≤ μ) (hT : (1 - η) * (s + μ) ≤ T) :
    s + h * s + b / 2 ≤ T := by
  have p := mul_pos h0 s0
  have q1 : (1 - h / 64) * (s + 8 * h * s + b) ≤ (1 - η) * (s + μ) :=
    mul_le_mul (by linarith) (by linarith) (by nlinarith) (by linarith)
  have q2 := mul_nonneg (by linarith : 0 ≤ 1 - h) p.le
  have q3 := mul_nonneg (by linarith : 0 ≤ 1 - h) b0.le
  have q4 : (1 - h / 64) * (s + 8 * h * s + b) =
      s + 8 * (h * s) + b - (h * s) / 64 - h * (h * s) / 8 - h * b / 64 := by ring
  linarith

theorem arith_in {h g s a b μ G : ℝ} (h0 : 0 < h) (g0 : 0 ≤ g) (hg : h + g ≤ 1 / 384) (s0 : 0 < s)
    (b0 : 0 < b) (ha : 8 * (h + g) ≤ a) (hμ : a * s + b ≤ μ) (hG : G ≤ h / 32 + 2 * g)
    (h1 : 1 < s + μ) : h * s + b / 2 ≤ μ - G := by
  have p := mul_pos h0 s0
  have A := mul_le_mul_of_nonneg_right ha s0.le
  have q := mul_nonneg g0 s0.le
  rcases le_or_gt (1 / 2) s with c | c
  · have := mul_nonneg (by linarith : 0 ≤ h + g) (by linarith : 0 ≤ s - 1 / 2)
    linarith
  · have := mul_nonneg h0.le (by linarith : 0 ≤ 1 / 2 - s)
    linarith

set_option maxHeartbeats 1600000 in
/-- One step at large radius. -/
theorem large_step {γn γr h : ℝ} (hγ : 0 < γn) (hr : 0 ≤ γr) (h0 : 0 < h)
    (h2 : 2 * γn * h ≤ 1) (h3 : (1 + γr) * h ≤ 1 / 384) {z : ℝ × ℝ} (hz : 0 < mz z)
    (hρ1 : 256 * (1 + γr) ≤ rad h z) (hρ2 : 8 * γn ≤ rad h z) :
    (cs h z ≤ -(1 / 2) → cs h (F γn γr h z) ≤ -(1 / 2) ∧
      rad h (F γn γr h z) ≤ rad h z - h / 4) ∧
    (-(1 / 2) < cs h z → cs h (F γn γr h z) ≤ cs h z - h * (1 - cs h z) ∧
      (h ^ 2 * rad h z ^ 2 + 2 * γn * h ≤ 1 →
        cs h (F γn γr h z) ≤ cs h z - γn * h / 20)) := by
  have r' : 0 ≤ γr * h := by positivity
  have hh1 : h ≤ 1 / 384 := by linarith
  have hr3 : γr * h ≤ 1 / 384 := by linarith
  obtain ⟨p0, e, ep, c1, c2⟩ := rad_spec (h := h) hz
  obtain ⟨hz', eb⟩ := step_pos hγ hr h0 (by linarith) hz
  obtain ⟨p0', e', ep', c1', c2'⟩ := rad_spec (h := h) hz'
  have up := rad_le hγ hr h0 (by linarith) hz
  have hb := abs_le.mp (abs_le_of_sq_le_sq (eb.trans_eq e) p0.le)
  have nm := next_mid (γn := γn) (γr := γr) (h := h) z
  have E := kick_eq (s := 2 * γn * h) p0 e ep
  have hρ : 256 ≤ rad h z := by linarith
  generalize rad h z = ρ at *
  generalize cs h z = t at *
  constructor
  · intro ht
    obtain ⟨g1, g2⟩ := inward_step hγ hr h0 (by linarith) h2 (by linarith) hρ (by linarith) hρ2
      e ep c1 ht
    have g1' : rad h (F γn γr h z) ≤ ρ - h / 4 := by
      rw [rad, sqrt_le_left (by linarith)]; exact g1
    refine ⟨?_, g1'⟩
    have g2' : pp h (F γn γr h z).2 ≤ -(ρ / 2) := g2
    rw [ep'] at g2'
    nlinarith
  · intro ht
    obtain ⟨b, b0, b1, K⟩ := turn_kick hγ hr h0 (by linarith) h2 (by linarith) hρ (by linarith) hρ2
      ht.le c2.le
    obtain ⟨μ, hμ⟩ : ∃ μ, μ = (h * ρ * a1 (h ^ 2 * ρ ^ 2 + 2 * γn * h) * (1 - t ^ 2) +
      2 * γn * h * a2 (h ^ 2 * ρ ^ 2 + 2 * γn * h) * t) /
        (cosh √(h ^ 2 * ρ ^ 2 + 2 * γn * h) - h * ρ * a1 (h ^ 2 * ρ ^ 2 + 2 * γn * h) * t) :=
      ⟨_, rfl⟩
    rw [← hμ] at K E
    rw [E, e', e] at nm
    rw [ep'] at nm
    rw [E] at hb
    have w1 : -1 ≤ t - μ := by nlinarith [hb.1]
    have w2 : t - μ ≤ 1 := by nlinarith [hb.2]
    obtain ⟨-, B1, B2⟩ := between h0 (by linarith) hr rfl (by linarith) hρ w1 w2 p0' nm.1 nm.2
    have hs : 0 < 1 - t := by linarith
    obtain ⟨a, ha⟩ : ∃ a, a = h * ρ / (8 * (2 + 3 * (h * ρ))) := ⟨_, rfl⟩
    have a8 : 8 * ((1 + γr) * h) ≤ a := by
      rw [ha, le_div_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_right h3 (mul_pos h0 p0).le
      nlinarith [mul_le_mul_of_nonneg_left hρ1 h0.le]
    rw [← ha] at K
    have ε0 : 4 * h / ρ ≤ h / 64 := by rw [div_le_div_iff₀ p0 (by norm_num)]; nlinarith
    have ε1 : 6 / ρ ≤ 1 / 32 := by rw [div_le_div_iff₀ p0 (by norm_num)]; linarith
    have main : cs h (F γn γr h z) ≤ t - h * (1 - t) - b / 2 := by
      rcases le_or_gt 0 (t - μ) with hw | hw
      · have q := B2 hw
        have A := mul_le_mul_of_nonneg_right a8 hs.le
        have q0 : 0 ≤ γr * h * (1 - t) := by positivity
        have := arith_out (T := 1 - cs h (F γn γr h z)) h0 hh1 hs b0 ε0
          (by linarith : 8 * h * (1 - t) + b ≤ μ) (by rw [show 1 - t + μ = 1 - (t - μ) by ring]; exact q)
        linarith
      · have G : (6 / ρ + 2 * γr) * h ≤ h / 32 + 2 * (γr * h) := by
          have := mul_le_mul_of_nonneg_right ε1 h0.le
          linarith
        have := arith_in h0 r' (by linarith) hs b0 (by linarith) K G (by linarith)
        linarith
    refine ⟨by linarith, fun hd => ?_⟩
    have := b1 (sqrt_le_one.mpr hd)
    nlinarith [mul_pos h0 hs]

/-- Sequences with the step properties of `large_step` end below `ρ₃ + 1 + 2/c`. -/
theorem eventually_below {ρ t : ℕ → ℝ} {h c ρ3 : ℝ} (h0 : 0 < h) (h1 : h ≤ 1) (c0 : 0 < c)
    (hρ3 : 0 < ρ3) (H1 : ∀ n, ρ (n + 1) ≤ ρ n + h)
    (H2 : ∀ n, ρ3 ≤ ρ n → t n ≤ -(1 / 2) → t (n + 1) ≤ -(1 / 2) ∧ ρ (n + 1) ≤ ρ n - h / 4)
    (H3 : ∀ n, ρ3 ≤ ρ n → -(1 / 2) < t n → t (n + 1) ≤ t n - h * (1 - t n))
    (H4 : ∀ n, ρ3 ≤ ρ n → ρ n ≤ ρ3 + 1 + 2 / c → -(1 / 2) < t n → t (n + 1) ≤ t n - c * h)
    (H5 : ∀ n, -1 ≤ t n ∧ t n < 1) : ∃ N, ∀ n, N ≤ n → ρ n ≤ ρ3 + 1 + 2 / c := by
  obtain ⟨N, hN⟩ : ∃ N, ρ N < ρ3 := by
    by_contra hc
    push Not at hc
    by_cases hi : ∃ n0, t n0 ≤ -(1 / 2)
    · obtain ⟨n0, hn⟩ := hi
      have ind : ∀ k : ℕ, t (n0 + k) ≤ -(1 / 2) ∧ ρ (n0 + k) ≤ ρ n0 - k * (h / 4) := by
        intro k
        induction k with
        | zero => simpa using hn
        | succ k ih =>
          have := H2 (n0 + k) (hc _) ih.1
          refine ⟨this.1, this.2.trans ?_⟩
          push_cast; linarith [ih.2]
      obtain ⟨k, hk⟩ := exists_nat_gt (ρ n0 / (h / 4))
      rw [div_lt_iff₀ (by positivity)] at hk
      linarith [(ind k).2, hc (n0 + k)]
    · push Not at hi
      have s0 : 0 < 1 - t 0 := by linarith [(H5 0).2]
      have ind : ∀ k : ℕ, t k ≤ t 0 - k * (h * (1 - t 0)) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          have a := H3 k (hc k) (hi k)
          have : 0 ≤ (k : ℝ) * (h * (1 - t 0)) := by positivity
          have := mul_le_mul_of_nonneg_left (by linarith : 1 - t 0 ≤ 1 - t k) h0.le
          push_cast; linarith
      obtain ⟨k, hk⟩ := exists_nat_gt (2 / (h * (1 - t 0)))
      rw [div_lt_iff₀ (by positivity)] at hk
      linarith [ind k, hi k, (H5 0).2]
  have hc2 : 2 / c = 2 * (1 / c) := by ring
  have C0 : 0 < 1 / c := by positivity
  have inv : ∀ k : ℕ, ρ (N + k) < ρ3 ∨ (t (N + k) ≤ -(1 / 2) ∧ ρ (N + k) ≤ ρ3 + 1 + 2 / c) ∨
      ρ (N + k) + 1 / c * t (N + k) ≤ ρ3 + 1 + 1 / c := by
    intro k
    induction k with
    | zero => exact Or.inl hN
    | succ k ih =>
      rw [← add_assoc]
      rcases lt_or_ge (ρ (N + k)) ρ3 with a | a
      · right; right
        have := mul_le_mul_of_nonneg_left (H5 (N + k + 1)).2.le C0.le
        linarith [H1 (N + k)]
      have b : ρ (N + k) ≤ ρ3 + 1 + 2 / c ∧ (-(1 / 2) < t (N + k) →
          ρ (N + k) + 1 / c * t (N + k) ≤ ρ3 + 1 + 1 / c) := by
        rcases ih with q | q | q
        · linarith
        · exact ⟨q.2, fun w => by linarith [q.1]⟩
        · have := mul_le_mul_of_nonneg_left (H5 (N + k)).1 C0.le
          exact ⟨by linarith, fun _ => q⟩
      rcases le_or_gt (t (N + k)) (-(1 / 2)) with q | q
      · have := H2 _ a q
        exact Or.inr (Or.inl ⟨this.1, by linarith [b.1]⟩)
      · right; right
        have w := mul_le_mul_of_nonneg_left (H4 _ a b.1 q) C0.le
        have : 1 / c * (c * h) = h := by field_simp
        linarith [H1 (N + k), b.2 q]
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have p : 0 < 2 / c := by positivity
  rcases inv k with q | q | q
  · linarith
  · exact q.2
  · have := mul_le_mul_of_nonneg_left (H5 (N + k)).1 C0.le
    linarith

theorem lam_pos {γ : ℝ} (hγ : 0 < γ) : 0 < lam γ := by unfold lam; positivity

theorem qE_ge {γ : ℝ} (hγ : 0 < γ) (a b : ℝ) : 1 / (8 * lam γ) * (a ^ 2 + b ^ 2) ≤ qE γ a b := by
  have l0 := lam_pos hγ
  have a1 : 0 < γ / 4 + 3 / (4 * γ) := by positivity
  have a2 : 0 < 3 / (2 * γ) := by positivity
  have pr : 3 / 8 ≤ (γ / 4 + 3 / (4 * γ)) * (3 / (2 * γ)) := by
    have : (γ / 4 + 3 / (4 * γ)) * (3 / (2 * γ)) = 3 / 8 + 9 / 8 * (1 / γ) ^ 2 := by
      field_simp; ring
    rw [this]; nlinarith [sq_nonneg (1 / γ)]
  have L : lam γ = (γ / 4 + 3 / (4 * γ)) + 3 / (2 * γ) + 1 := rfl
  obtain ⟨ν, hν⟩ : ∃ ν, ν = 1 / (8 * lam γ) := ⟨_, rfl⟩
  have νl : ν * lam γ = 1 / 8 := by rw [hν]; field_simp
  have ν0 : 0 < ν := by rw [hν]; positivity
  rw [← hν, qE]
  generalize γ / 4 + 3 / (4 * γ) = α at *
  generalize 3 / (2 * γ) = β at *
  rw [L] at νl
  have k1 : 0 < α - ν := by
    by_contra hc
    nlinarith [mul_le_mul_of_nonneg_right (not_lt.mp hc) a2.le, mul_pos ν0 a1]
  have k2 : 1 / 4 ≤ (α - ν) * (β - ν) := by nlinarith [sq_nonneg ν]
  have : 0 ≤ (α - ν) * ((α - ν) * a ^ 2 + a * b + (β - ν) * b ^ 2) := by
    nlinarith [sq_nonneg ((α - ν) * a + b / 2), mul_nonneg (sub_nonneg.mpr k2) (sq_nonneg b)]
  have := nonneg_of_mul_nonneg_right this k1
  linarith

theorem VV_ge {ε R Q : ℝ} (hε : 0 ≤ ε) (hm : 0 < R - Q ^ 2) : -(ε ^ 2) ≤ VV ε R Q := by
  have R0 : 0 < R := by nlinarith [sq_nonneg Q]
  have h1 := log_le_sub_one_of_pos hm
  have h2 : |(R - 1) / (R + 1)| ≤ 1 := by
    rw [abs_div, abs_of_pos (by linarith : 0 < R + 1), div_le_one (by linarith), abs_le]
    constructor <;> linarith
  have h3 : |Ph R Q| ≤ |Q| := by
    rw [Ph, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) h2
  have h4 := mul_le_mul_of_nonneg_left (neg_le_of_abs_le h3) hε
  rw [VV, HH]
  nlinarith [sq_nonneg (|Q| - ε), sq_abs Q]

theorem mz_iter {γn γr h : ℝ} (hγ : 0 < γn) (hr : 0 ≤ γr) (h0 : 0 < h) (h3 : γr * h ≤ 1)
    {z : ℝ × ℝ} (hz : 0 < mz z) (n : ℕ) : 0 < mz ((F γn γr h)^[n] z) := by
  induction n with
  | zero => exact hz
  | succ n ih => rw [Function.iterate_succ_apply']; exact (step_pos hγ hr h0 h3 ih).1

/-- **The map contracts near its fixed point** (`local_contraction`), for every such rate. -/
theorem contraction {γn γr K : ℝ} (hγ : 0 < γn) (hr : 0 ≤ γr) (hK : 0 ≤ K) :
    ∃ r, 0 < r ∧ ∃ h6, 0 < h6 ∧ ∃ c, 0 < c ∧ ∃ C, 0 ≤ C ∧ ∀ h γ', 0 < h → h ≤ h6 → 0 ≤ γ' → γ' ≤ γr → γr - γ' ≤ K * h →
      (∃ Rs, |Rs - 1| ≤ C * h ∧ F1 h (2 * γn * h) Rs 0 = Rs ∧ F2 h (2 * γn * h) (1 - γ' * h) Rs 0 = 0) ∧
      ∀ R Q R' Q' : ℝ, |R - 1| ≤ r → |Q| ≤ r → |R' - 1| ≤ r → |Q'| ≤ r →
        qE (γn + γr) (F1 h (2 * γn * h) R Q - F1 h (2 * γn * h) R' Q')
          (F2 h (2 * γn * h) (1 - γ' * h) R Q - F2 h (2 * γn * h) (1 - γ' * h) R' Q') ≤
          (1 - c * h) * qE (γn + γr) (R - R') (Q - Q') := by
  have hg : 0 < γn + γr := by linarith
  have l0 := lam_pos hg
  obtain ⟨r, r0, h6, h60, c, c0, C, C0, loc⟩ := local_contraction hγ hr
  obtain ⟨A, hA⟩ : ∃ A, A = 2 * K * (1 / 2 + 9 / (2 * (γn + γr))) * (8 * lam (γn + γr)) := ⟨_, rfl⟩
  have A0 : 0 ≤ A := by rw [hA]; positivity
  refine ⟨r, r0, min h6 (min (1 / (2 * (γr + K + 1))) (c / (2 * (A + 1)))), by positivity, c / 2, by positivity, C, C0, fun h γ' h0 hh hr' hrr hd => ?_⟩
  have hh6 : h ≤ h6 := hh.trans (min_le_left _ _)
  have hh1 := hh.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hh2 := hh.trans ((min_le_right _ _).trans (min_le_right _ _))
  rw [le_div_iff₀ (by positivity)] at hh1 hh2
  have k0 : 0 ≤ K * h := by positivity
  have g0 : 0 ≤ γr * h := by positivity
  have ρ0 : 1 / 2 ≤ 1 - γr * h := by linarith
  have K1 : K * h ≤ 1 / 2 := by linarith
  have h1 : h ≤ 1 / 2 := by linarith
  have Ah : A * h ≤ c / 2 := by linarith
  obtain ⟨⟨Rs, a1, a2, a3⟩, con⟩ := loc h h0 hh6
  refine ⟨⟨Rs, a1, a2, ?_⟩, fun R Q R' Q' b1 b2 b3 b4 => ?_⟩
  · have : ee h (2 * γn * h) Rs 0 + h / 2 = 0 := by
      rcases mul_eq_zero.mp (show (1 - γr * h) * (ee h (2 * γn * h) Rs 0 + h / 2) = 0 from a3) with e | e
      · linarith
      · exact e
    rw [F2, this, mul_zero]
  · have H := con R Q R' Q' b1 b2 b3 b4
    obtain ⟨a, ha⟩ : ∃ a, a = F1 h (2 * γn * h) R Q - F1 h (2 * γn * h) R' Q' := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, b = F2 h (2 * γn * h) (1 - γr * h) R Q - F2 h (2 * γn * h) (1 - γr * h) R' Q' := ⟨_, rfl⟩
    -- The ratio of the two factors is `1 + δ`.
    obtain ⟨δ, hδ⟩ : ∃ δ, δ = (γr - γ') * h / (1 - γr * h) := ⟨_, rfl⟩
    have δ0 : 0 ≤ δ := by rw [hδ]; exact div_nonneg (mul_nonneg (by linarith) h0.le) (by linarith)
    have δ1 : δ ≤ 2 * K * h * h := by
      rw [hδ, div_le_iff₀ (by linarith)]
      calc (γr - γ') * h ≤ K * h * h := by gcongr
        _ = 2 * K * h * h * (1 / 2) := by ring
        _ ≤ 2 * K * h * h * (1 - γr * h) := by gcongr
    have δ2 : δ ≤ 1 := by linarith only [δ1, mul_le_mul_of_nonneg_right K1 h0.le, h1]
    have eb : F2 h (2 * γn * h) (1 - γ' * h) R Q - F2 h (2 * γn * h) (1 - γ' * h) R' Q' = (1 + δ) * b := by
      have : (1 + δ) * (1 - γr * h) = 1 - γ' * h := by rw [hδ]; field_simp; ring
      rw [hb]; simp only [F2]; linear_combination (-(ee h (2 * γn * h) R Q - ee h (2 * γn * h) R' Q')) * this
    rw [← ha, ← hb] at H
    rw [← ha, eb]
    have lo := qE_ge hg a b
    rw [one_div, inv_mul_le_iff₀ (by positivity)] at lo
    have q0 : 0 ≤ qE (γn + γr) a b := by
      have : 0 ≤ a ^ 2 + b ^ 2 := by positivity
      exact nonneg_of_mul_nonneg_right (this.trans lo) (by positivity)
    have q1 : 0 ≤ qE (γn + γr) (R - R') (Q - Q') := by
      have := qE_ge hg (R - R') (Q - Q')
      exact le_trans (by positivity) this
    have st : qE (γn + γr) a ((1 + δ) * b) ≤ qE (γn + γr) a b + δ * ((1 / 2 + 9 / (2 * (γn + γr))) * (a ^ 2 + b ^ 2)) := by
      have e : qE (γn + γr) a ((1 + δ) * b) = qE (γn + γr) a b + δ * (a * b + 3 / (2 * (γn + γr)) * ((2 + δ) * b ^ 2)) := by
        simp only [qE]; ring
      have p : 0 < 3 / (2 * (γn + γr)) := by positivity
      have m1 : a * b ≤ 1 / 2 * (a ^ 2 + b ^ 2) := by linarith only [sq_nonneg (a - b)]
      have m2 : (2 + δ) * b ^ 2 ≤ 3 * (a ^ 2 + b ^ 2) := by linarith only [sq_nonneg a, mul_le_mul_of_nonneg_right δ2 (sq_nonneg b)]
      have m3 := mul_le_mul_of_nonneg_left m2 p.le
      rw [e]
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ δ0)
      calc _ ≤ 1 / 2 * (a ^ 2 + b ^ 2) + 3 / (2 * (γn + γr)) * (3 * (a ^ 2 + b ^ 2)) := add_le_add m1 m3
        _ = _ := by ring
    have s1 : δ * ((1 / 2 + 9 / (2 * (γn + γr))) * (a ^ 2 + b ^ 2)) ≤ A * h * h * qE (γn + γr) a b := by
      calc _ ≤ 2 * K * h * h * ((1 / 2 + 9 / (2 * (γn + γr))) * (8 * lam (γn + γr) * qE (γn + γr) a b)) := by gcongr
        _ = _ := by rw [hA]; ring
    have s2 : A * h * h * qE (γn + γr) a b ≤ c / 2 * h * qE (γn + γr) (R - R') (Q - Q') := by
      have ch : 0 ≤ c * h := by positivity
      have u1 : qE (γn + γr) a b ≤ qE (γn + γr) (R - R') (Q - Q') := H.trans (by linarith only [mul_nonneg ch q1])
      have : A * h * h ≤ c / 2 * h := by gcongr
      calc _ ≤ c / 2 * h * qE (γn + γr) a b := by gcongr
        _ ≤ _ := by gcongr
    linarith

set_option maxHeartbeats 1600000 in
/-- `prop:apx-attract`, in the form used for the rate: every orbit reaches the ellipse
`‖z - (R_σ, 0)‖_E² < q₀`, whose size does not depend on `h`, and the map contracts there. -/
theorem attraction {γn γr K : ℝ} (hγ : 0 < γn) (hr : 0 ≤ γr) (hK : 0 ≤ K) :
    ∃ h0, 0 < h0 ∧ ∃ C, 0 ≤ C ∧ ∃ q0, 0 < q0 ∧ ∃ c, 0 < c ∧ ∀ h γ', 0 < h → h ≤ h0 → 0 ≤ γ' → γ' ≤ γr → γr - γ' ≤ K * h →
      ∃ Rs, |Rs - 1| ≤ C * h ∧ F γn γ' h (Rs, 0) = (Rs, 0) ∧ c * h < 1 ∧
        (∀ z : ℝ × ℝ, qE (γn + γr) (z.1 - Rs) z.2 < q0 → 0 < mz z ∧
          qE (γn + γr) ((F γn γ' h z).1 - Rs) (F γn γ' h z).2 ≤
            (1 - c * h) * qE (γn + γr) (z.1 - Rs) z.2) ∧
        ∀ z : ℝ × ℝ, 0 < mz z →
          ∃ n, qE (γn + γr) (((F γn γ' h)^[n] z).1 - Rs) ((F γn γ' h)^[n] z).2 < q0 := by
  have hg : 0 < γn + γr := by linarith
  have l0 := lam_pos hg
  obtain ⟨r, r0, h6, h60, c, c0, C, C0, loc⟩ := contraction hγ hr hK
  obtain ⟨s, s0, s1, s2⟩ : ∃ s, 0 < s ∧ s ≤ r ∧ s ≤ 1 / 4 :=
    ⟨min r (1 / 4), by positivity, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨q0, hq0⟩ : ∃ q0, q0 = 1 / (8 * lam (γn + γr)) * (s / 2) ^ 2 := ⟨_, rfl⟩
  have q00 : 0 < q0 := by rw [hq0]; positivity
  obtain ⟨τ, τ0, τ1, τ2⟩ : ∃ τ, 0 < τ ∧ τ ≤ 1 ∧ 8 * lam (γn + γr) * τ ≤ q0 := by
    refine ⟨min 1 (q0 / (8 * lam (γn + γr))), by positivity, min_le_left _ _, ?_⟩
    calc _ ≤ 8 * lam (γn + γr) * (q0 / (8 * lam (γn + γr))) := by gcongr; exact min_le_right _ _
      _ = q0 := by field_simp
  obtain ⟨ρ3, hρ3⟩ : ∃ ρ3, ρ3 = 256 * (1 + γr) + 8 * γn := ⟨_, rfl⟩
  have ρ30 : 0 < ρ3 := by rw [hρ3]; positivity
  obtain ⟨ρ5, hρ5⟩ : ∃ ρ5, ρ5 = ρ3 + 1 + 2 / (γn / 20) := ⟨_, rfl⟩
  have ρ50 : 0 < ρ5 := by rw [hρ5]; positivity
  obtain ⟨h5, h50, C5, C50, ly⟩ := lyapunov_decrease hγ hr hK ((ρ5 + 1) ^ 2)
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min (γn / 8) (γn / (4 * (γn + γr) ^ 2)) := ⟨_, rfl⟩
  have ε0 : 0 < ε := by rw [hε]; positivity
  rw [← hε] at ly
  have small : ∀ K a : ℝ, 0 < a → ∀ᶠ h in 𝓝[>] (0 : ℝ), K * h ≤ a := fun K a ha => by
    have : Tendsto (fun h : ℝ => K * h) (𝓝[>] 0) (𝓝 (K * 0)) :=
      ((continuous_const_mul K).tendsto 0).mono_left nhdsWithin_le_nhds
    rw [mul_zero] at this
    exact (this.eventually (gt_mem_nhds ha)).mono fun _ h => h.le
  have ev := (small 1 h6 h60).and ((small 1 h5 h50).and ((small c (1 / 2) (by norm_num)).and
    ((small C (s / 2) (by positivity)).and ((small C τ τ0).and ((small ρ5 (1 / 2) (by norm_num)).and
    ((small (2 * γn) (1 / 2) (by norm_num)).and ((small (1 + γr) (1 / 384) (by norm_num)).and
    (small C5 (ε * τ / 24) (by positivity)))))))))
  obtain ⟨u, hu, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).mp ev
  have hu : 0 < u := hu
  refine ⟨u / 2, by linarith, C, C0, q0, q00, c, c0, fun h γ' h0 hh hr' hrr hd => ?_⟩
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := hsub ⟨h0, by linarith⟩
  rw [one_mul] at e1 e2
  have r' : 0 ≤ γr * h := by positivity
  have h384 : h ≤ 1 / 384 := by linarith
  have g' : γ' * h ≤ γr * h := mul_le_mul_of_nonneg_right hrr h0.le
  have e8' : (1 + γ') * h ≤ 1 / 384 := by linarith
  obtain ⟨⟨Rs, a1, a2, a3⟩, con⟩ := loc h γ' h0 e1 hr' hrr hd
  have fix : F γn γ' h (Rs, 0) = (Rs, 0) := Prod.ext a2 a3
  refine ⟨Rs, a1, fix, by linarith, fun z hz => ?_, fun z hz => ?_⟩
  · have lo := qE_ge hg (z.1 - Rs) z.2
    have k : (z.1 - Rs) ^ 2 + z.2 ^ 2 < (s / 2) ^ 2 := by
      have := lo.trans_lt hz
      rw [hq0] at this
      exact lt_of_mul_lt_mul_left this (by positivity)
    have b1 := abs_lt.mp (abs_lt_of_sq_lt_sq (by linarith only [k, sq_nonneg z.2] :
      (z.1 - Rs) ^ 2 < (s / 2) ^ 2) (by positivity))
    have b2 := abs_lt.mp (abs_lt_of_sq_lt_sq (by linarith only [k, sq_nonneg (z.1 - Rs)] :
      z.2 ^ 2 < (s / 2) ^ 2) (by positivity))
    have b3 := abs_le.mp (a1.trans e4)
    refine ⟨?_, ?_⟩
    · simp only [mz]
      linarith only [b1.1, b3.1, k, sq_nonneg (z.1 - Rs), s2, mul_nonneg s0.le (sub_nonneg.mpr s2)]
    · have := con z.1 z.2 Rs 0 (abs_le.mpr ⟨by linarith, by linarith⟩)
        (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
        (by simpa using r0.le)
      rw [a2, a3, sub_zero, sub_zero] at this
      exact this
  · have pos := mz_iter hγ hr' h0 (by linarith) hz
    have suc : ∀ n, (F γn γ' h)^[n + 1] z = F γn γ' h ((F γn γ' h)^[n] z) := fun n =>
      Function.iterate_succ_apply' _ _ _
    have c5 : 2 * (1 / (γn / 20)) = 2 / (γn / 20) := by ring
    obtain ⟨N, hN⟩ := eventually_below (ρ := fun n => rad h ((F γn γ' h)^[n] z))
      (t := fun n => cs h ((F γn γ' h)^[n] z)) (c := γn / 20) (ρ3 := ρ3) h0 (by linarith)
      (by positivity) ρ30
      (fun n => by simp only [suc]; exact rad_le hγ hr' h0 (by linarith) (pos n))
      (fun n a b => by
        simp only [suc]
        exact (large_step hγ hr' h0 (by linarith) e8' (pos n) (by linarith) (by linarith)).1 b)
      (fun n a b => by
        simp only [suc]
        exact ((large_step hγ hr' h0 (by linarith) e8' (pos n) (by linarith) (by linarith)).2 b).1)
      (fun n a d b => by
        simp only [suc]
        have p0 := (rad_spec (h := h) (pos n)).1
        refine (((large_step hγ hr' h0 (by linarith) e8' (pos n) (by linarith)
          (by linarith)).2 b).2 ?_).trans_eq (by ring)
        rw [← hρ5] at d
        have q : h * rad h ((F γn γ' h)^[n] z) ≤ 1 / 2 := by linarith only [mul_le_mul_of_nonneg_left d h0.le, e6]
        have := pow_le_pow_left₀ (by positivity) q 2
        linarith only [this, e7])
      (fun n => ⟨(rad_spec (h := h) (pos n)).2.2.2.1, (rad_spec (h := h) (pos n)).2.2.2.2⟩)
    rw [← hρ5] at hN
    have hR : ∀ n, N ≤ n → ((F γn γ' h)^[n] z).1 ≤ (ρ5 + 1) ^ 2 := fun n hn => by
      obtain ⟨p0, p1, p2, p3, -⟩ := rad_spec (h := h) (pos n)
      have := hN n hn
      simp only [rr, pp] at p1 p2
      have p4 : ((F γn γ' h)^[n] z).1 ≤ (rad h ((F γn γ' h)^[n] z) + h) ^ 2 := by
        nlinarith only [mul_nonneg (mul_pos h0 p0).le (by linarith only [p3] : 0 ≤ cs h ((F γn γ' h)^[n] z) + 1), p1, p2, p0, h0]
      exact p4.trans (pow_le_pow_left₀ (by positivity) (by linarith) 2)
    by_contra hc
    push Not at hc
    have far : ∀ n, τ < (((F γn γ' h)^[n] z).1 - 1) ^ 2 + ((F γn γ' h)^[n] z).2 ^ 2 := fun n => by
      by_contra hf
      push Not at hf
      have k1 := (hc n).trans (qE_le hg _ _)
      have k2 : (Rs - 1) ^ 2 ≤ τ := by
        rw [← sq_abs]
        have := pow_le_pow_left₀ (abs_nonneg _) (a1.trans e5) 2
        linarith only [this, mul_nonneg τ0.le (sub_nonneg.mpr τ1)]
      have k3 : (((F γn γ' h)^[n] z).1 - Rs) ^ 2 + ((F γn γ' h)^[n] z).2 ^ 2 ≤ 4 * τ := by
        linarith only [sq_nonneg ((((F γn γ' h)^[n] z).1 - 1) + (Rs - 1)), sq_nonneg ((F γn γ' h)^[n] z).2, hf, k2]
      have := mul_le_mul_of_nonneg_left k3 l0.le
      linarith
    obtain ⟨κ, κ0, κ1, κ2⟩ : ∃ κ, 0 < κ ∧ κ ≤ 1 / 20 ∧ κ ≤ ε * τ / 24 * h :=
      ⟨min (1 / 20) (ε * τ / 24 * h), by positivity, min_le_left _ _, min_le_right _ _⟩
    have dec : ∀ k : ℕ, VV ε ((F γn γ' h)^[N + k] z).1 ((F γn γ' h)^[N + k] z).2 ≤
        VV ε ((F γn γ' h)^[N] z).1 ((F γn γ' h)^[N] z).2 - k * κ := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [← add_assoc, suc]
        have L := ly h γ' _ _ h0 e2 hr' hrr hd (pos (N + k)) (hR (N + k) (by omega))
        have m1 : τ ≤ min 1 ((((F γn γ' h)^[N + k] z).1 - 1) ^ 2 +
            ((F γn γ' h)^[N + k] z).2 ^ 2) := le_min τ1 (far _).le
        have m2 := mul_le_mul_of_nonneg_left m1 (by positivity : 0 ≤ ε * h / 12)
        have m3 := mul_le_mul_of_nonneg_right e9 h0.le
        simp only [F] at ih ⊢
        push_cast
        rcases L with L | L
        · linarith only [L, ih, κ1]
        · linarith only [L, ih, m2, m3, κ2]
    obtain ⟨k, hk⟩ := exists_nat_gt ((VV ε ((F γn γ' h)^[N] z).1 ((F γn γ' h)^[N] z).2 + ε ^ 2) / κ)
    rw [div_lt_iff₀ κ0] at hk
    linarith [dec k, VV_ge (ε := ε) ε0.le (pos (N + k))]

end RTS.Attraction
