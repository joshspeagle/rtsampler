import RTS.Concentration.UniformStep.KickInvariantVariables

/-!
# How the exact noisy kick turns the direction when `|x|` is large (`lem:unif-turn`, used for `thm:uniform`)

`t = cos` of the angle between position and direction, `tau` its value after a kick whose component against the position
is `ϱ`, whose orthogonal part has square norm `n`, and whose component along the orthogonal part of the direction is `G`.
The estimates hold for all `ϱ`, so they cover steps for which one kick turns the direction completely. -/

open Real
open scoped RealInnerProductSpace

namespace RTS.DstarTurn

open Sampler NoisyStep DstarSmooth DstarMoments

theorem sinh_sub_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : sinh b - sinh a ≤ (b - a) * cosh b := by
  have h := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le (f := sinh) (f' := cosh) (C := cosh b)
    (fun x _ => (hasDerivAt_sinh x).hasDerivWithinAt) (fun x hx => by
      rw [Real.norm_of_nonneg (cosh_pos x).le]
      exact cosh_le_cosh.mpr (by rw [abs_of_nonneg (ha.trans hx.1), abs_of_nonneg (ha.trans hab)]; exact hx.2))
    (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at h
  linarith [le_abs_self (sinh b - sinh a)]

theorem S_facts {x : ℝ} (hx : 0 ≤ x) : 1 ≤ S 1 x ∧ 1 / 2 ≤ S 2 x ∧ S 2 x ≤ S 1 x ∧ √x * S 2 x ≤ S 1 x ∧
    S 1 x ≤ S 2 x * (√x + 2) := by
  rcases hx.eq_or_lt with h | h
  · rw [← h, S_at_zero, S_at_zero]; norm_num [Nat.factorial]
  obtain ⟨s, hs⟩ : ∃ s, s = √x := ⟨_, rfl⟩
  have s0 : 0 < s := by rw [hs]; exact sqrt_pos.mpr h
  have s2 : s ^ 2 = x := by rw [hs]; exact sq_sqrt hx
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = sinh (s / 2) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = cosh (s / 2) := ⟨_, rfl⟩
  have k1 : s / 2 ≤ σ := by rw [hσ]; exact self_le_sinh_iff.mpr (by positivity)
  have k2 : 1 ≤ c := by rw [hc]; exact one_le_cosh _
  have k3 : c - σ ≤ 1 := by
    rw [hc, hσ, cosh_sub_sinh]; exact exp_le_one_iff.mpr (by linarith)
  have k4 : σ < c := by rw [hc, hσ]; exact sinh_lt_cosh _
  have k5 : σ ≤ s / 2 * c := by
    have := sinh_sub_le le_rfl (half_pos s0).le
    rw [sinh_zero, sub_zero, sub_zero] at this; rw [hσ, hc]; exact this
  have e1 : S 1 x = 2 * σ * c / s := by
    rw [S_one h, LyapunovStep.a1, ← hs, hσ, hc, ← sinh_two_mul, mul_div_cancel₀ _ two_ne_zero]
  have e2 : S 2 x = 2 * σ ^ 2 / s ^ 2 := by
    rw [S_two h, LyapunovStep.a2, ← hs, s2]
    congr 1
    have := cosh_two_mul (s / 2)
    rw [mul_div_cancel₀ _ two_ne_zero, cosh_sq] at this
    rw [this, hσ]; ring
  have σ0 : 0 < σ := by linarith
  rw [e1, e2, ← hs]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ s0]; nlinarith
  · rw [le_div_iff₀ (by positivity)]; nlinarith
  · rw [div_le_div_iff₀ (by positivity) s0]
    have : σ * (σ * s) ≤ σ * (s / 2 * c * s) := by gcongr
    have : 0 ≤ σ * c * s ^ 2 := by positivity
    nlinarith
  · rw [show s * (2 * σ ^ 2 / s ^ 2) = 2 * σ ^ 2 / s by field_simp]
    exact div_le_div_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_left k4.le σ0.le]) s0.le
  · rw [div_mul_eq_mul_div, div_le_div_iff₀ s0 (by positivity)]
    have : s * (c - σ) ≤ 2 * σ := by nlinarith
    have h1 : 0 ≤ 2 * σ * s := by positivity
    nlinarith

/-- The cosine after the kick. -/
noncomputable def tau (t ϱ n G : ℝ) : ℝ :=
  t * At (-(t * ϱ) + G) (ϱ ^ 2 + n) - ϱ * Bt (-(t * ϱ) + G) (ϱ ^ 2 + n)

section scalar

variable {t ϱ n G g : ℝ}

theorem tau_mul (h : 0 < Zt (-(t * ϱ) + G) (ϱ ^ 2 + n)) : tau t ϱ n G * Zt (-(t * ϱ) + G) (ϱ ^ 2 + n) =
    t - ϱ * (S 1 (ϱ ^ 2 + n) + S 2 (ϱ ^ 2 + n) * (-(t * ϱ) + G)) := by
  rw [tau, At, Bt]; field_simp

theorem sqrt_facts (h0 : 0 ≤ ϱ) (hn : 0 ≤ n) (hn1 : n ≤ 1 / 1024) : ϱ ≤ √(ϱ ^ 2 + n) ∧ √(ϱ ^ 2 + n) ≤ ϱ + 1 / 32 := by
  constructor
  · exact le_sqrt_of_sq_le (by linarith)
  · rw [sqrt_le_left (by positivity)]; nlinarith

/-- Small kicks, direction pointing away from the origin: the noise turns it by at least `n/8`. -/
theorem small_up (hw : (-(t * ϱ) + 0) ^ 2 ≤ ϱ ^ 2 + n) (t1 : 1 / 2 ≤ t) (t2 : t ≤ 1) (h0 : 0 ≤ ϱ) (h1 : ϱ ≤ 1) (hn : 0 ≤ n)
    (hn1 : n ≤ 1) : tau t ϱ n 0 ≤ t - n / 8 := by
  have z0 := Zt_pos hw
  have e := tau_mul z0
  obtain ⟨a1, a2, -, -, -⟩ := S_facts (by positivity : 0 ≤ ϱ ^ 2 + n)
  have eZ : Zt (-(t * ϱ) + 0) (ϱ ^ 2 + n) = 1 + (ϱ ^ 2 + n) * S 2 (ϱ ^ 2 + n) + (-(t * ϱ) + 0) * S 1 (ϱ ^ 2 + n) := rfl
  generalize S 1 (ϱ ^ 2 + n) = A at *
  generalize S 2 (ϱ ^ 2 + n) = B at *
  generalize tau t ϱ n 0 = τ at *
  generalize Zt (-(t * ϱ) + 0) (ϱ ^ 2 + n) = Z at *
  have A0 : 0 ≤ ϱ * A := by positivity
  have hZ : Z ≤ 1 + 2 * B := by
    have : (ϱ ^ 2 + n) * B ≤ 2 * B := by gcongr; nlinarith
    have : 0 ≤ t * (ϱ * A) := by positivity
    rw [eZ]; linarith
  have key : (t - τ) * Z = (1 - t ^ 2) * (ϱ * A) + t * (B * n) := by rw [sub_mul, e, eZ]; ring
  have k1 : 0 ≤ (1 - t ^ 2) * (ϱ * A) := mul_nonneg (by nlinarith) A0
  have k2 : 1 / 2 * (B * n) ≤ t * (B * n) := by gcongr
  have k3 : n / 8 * Z ≤ n / 8 * (4 * B) := by gcongr; linarith
  have : n / 8 * Z ≤ (t - τ) * Z := by rw [key]; linarith
  linarith [le_of_mul_le_mul_right this z0]

/-- Small kicks in the middle range. -/
theorem small_mid (hw : (-(t * ϱ) + 0) ^ 2 ≤ ϱ ^ 2 + n) (t1 : -(1 / 2) ≤ t) (t2 : t ≤ 1 / 2) (h0 : 0 ≤ ϱ) (h1 : ϱ ≤ 1)
    (hn : 0 ≤ n) (hn1 : n ≤ ϱ / 16) : tau t ϱ n 0 ≤ t - ϱ / 5 := by
  have z0 := Zt_pos hw
  have e := tau_mul z0
  have hϱs : ϱ ≤ √(ϱ ^ 2 + n) := le_sqrt_of_sq_le (by linarith)
  obtain ⟨a1, a2, a3, a4, -⟩ := S_facts (by positivity : 0 ≤ ϱ ^ 2 + n)
  have eZ : Zt (-(t * ϱ) + 0) (ϱ ^ 2 + n) = 1 + (ϱ ^ 2 + n) * S 2 (ϱ ^ 2 + n) + (-(t * ϱ) + 0) * S 1 (ϱ ^ 2 + n) := rfl
  have a5 : ϱ * S 2 (ϱ ^ 2 + n) ≤ S 1 (ϱ ^ 2 + n) := le_trans (by gcongr) a4
  generalize S 1 (ϱ ^ 2 + n) = A at *
  generalize S 2 (ϱ ^ 2 + n) = B at *
  generalize tau t ϱ n 0 = τ at *
  generalize Zt (-(t * ϱ) + 0) (ϱ ^ 2 + n) = Z at *
  have key : (t - τ) * Z = (1 - t ^ 2) * (ϱ * A) + t * (B * n) := by rw [sub_mul, e, eZ]; ring
  have A0 : 0 ≤ ϱ * A := by positivity
  have b1 : B * n ≤ ϱ * A / 16 := by
    calc B * n ≤ A * (ϱ / 16) := by gcongr
      _ = _ := by ring
  have b0 : 0 ≤ B * n := by positivity
  have k1 : 3 / 4 * (ϱ * A) ≤ (1 - t ^ 2) * (ϱ * A) := by gcongr; nlinarith
  have k2 : -(1 / 2) * (B * n) ≤ t * (B * n) := by gcongr
  have b2 : ϱ * A ≤ A := mul_le_of_le_one_left (by linarith) h1
  have hZ : Z ≤ 3 * A := by
    have h2 : ϱ ^ 2 * B ≤ ϱ * A := by
      calc ϱ ^ 2 * B = ϱ * (ϱ * B) := by ring
        _ ≤ _ := by gcongr
    have h3 : -(1 / 2) * (ϱ * A) ≤ t * (ϱ * A) := by gcongr
    rw [eZ]; linarith
  have k3 : ϱ / 5 * Z ≤ ϱ / 5 * (3 * A) := by gcongr
  have : ϱ / 5 * Z ≤ (t - τ) * Z := by rw [key]; linarith
  linarith [le_of_mul_le_mul_right this z0]

/-- Small kicks, direction pointing towards the origin. -/
theorem small_down (hw : (-(t * ϱ) + 0) ^ 2 ≤ ϱ ^ 2 + n) (t1 : -1 ≤ t) (t2 : t ≤ -(1 / 2)) (h0 : 0 ≤ ϱ)
    (hn : 0 ≤ n) (hn1 : n ≤ ϱ / 16) : tau t ϱ n 0 ≤ -(1 / 2) := by
  have z0 := Zt_pos hw
  have e := tau_mul z0
  obtain ⟨a1, a2, a3, -, -⟩ := S_facts (by positivity : 0 ≤ ϱ ^ 2 + n)
  have eZ : Zt (-(t * ϱ) + 0) (ϱ ^ 2 + n) = 1 + (ϱ ^ 2 + n) * S 2 (ϱ ^ 2 + n) + (-(t * ϱ) + 0) * S 1 (ϱ ^ 2 + n) := rfl
  generalize S 1 (ϱ ^ 2 + n) = A at *
  generalize S 2 (ϱ ^ 2 + n) = B at *
  generalize tau t ϱ n 0 = τ at *
  generalize Zt (-(t * ϱ) + 0) (ϱ ^ 2 + n) = Z at *
  have key : (2 * τ + 1) * Z = (2 * t + 1) * (1 + B * ϱ ^ 2) - (2 + t) * (ϱ * A) + B * n := by
    rw [add_mul, mul_assoc, e, one_mul, eZ]; ring
  have A0 : 0 ≤ ϱ * A := by positivity
  have b1 : B * n ≤ ϱ * A / 16 := by
    calc B * n ≤ A * (ϱ / 16) := by gcongr
      _ = _ := by ring
  have k1 : (2 * t + 1) * (1 + B * ϱ ^ 2) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have k2 : 1 * (ϱ * A) ≤ (2 + t) * (ϱ * A) := by gcongr; linarith
  have : (2 * τ + 1) * Z ≤ 0 * Z := by rw [key]; linarith
  linarith [le_of_mul_le_mul_right this z0]

/-- Relations used for large kicks. -/
theorem big_facts (h0 : 1 / 2 ≤ ϱ) (hn : 0 ≤ n) (hn1 : n ≤ 1 / 1024) : 1 ≤ S 1 (ϱ ^ 2 + n) ∧ 1 / 2 ≤ S 2 (ϱ ^ 2 + n) ∧
    ϱ * S 2 (ϱ ^ 2 + n) ≤ S 1 (ϱ ^ 2 + n) ∧ S 1 (ϱ ^ 2 + n) ≤ 6 * (ϱ * S 2 (ϱ ^ 2 + n)) := by
  obtain ⟨b1, b2⟩ := sqrt_facts (by linarith : 0 ≤ ϱ) hn hn1
  obtain ⟨a1, a2, -, a4, a5⟩ := S_facts (by positivity : 0 ≤ ϱ ^ 2 + n)
  refine ⟨a1, a2, le_trans (by gcongr) a4, a5.trans ?_⟩
  calc S 2 (ϱ ^ 2 + n) * (√(ϱ ^ 2 + n) + 2) ≤ S 2 (ϱ ^ 2 + n) * (6 * ϱ) := by gcongr; linarith
    _ = _ := by ring

/-- Large kicks, direction pointing away from the origin. -/
theorem big_up (hw : (-(t * ϱ) + G) ^ 2 ≤ ϱ ^ 2 + n) (t1 : 1 / 2 ≤ t) (t2 : t ≤ 1) (h0 : 1 / 2 ≤ ϱ)
    (hn1 : n ≤ 1 / 1024) (hG : G ^ 2 ≤ (1 - t ^ 2) * g) (g0 : 0 ≤ g) (gn : g ≤ n) (hτ : tau t ϱ n G ≤ 1) :
    tau t ϱ n G ≤ t - n / 16 + 5000 * g := by
  have hn := g0.trans gn
  have z0 := Zt_pos hw
  have e := tau_mul z0
  obtain ⟨a1, a2, a3, a4⟩ := big_facts h0 hn hn1
  have eZ : Zt (-(t * ϱ) + G) (ϱ ^ 2 + n) = 1 + (ϱ ^ 2 + n) * S 2 (ϱ ^ 2 + n) + (-(t * ϱ) + G) * S 1 (ϱ ^ 2 + n) := rfl
  generalize S 1 (ϱ ^ 2 + n) = A at *
  generalize S 2 (ϱ ^ 2 + n) = B at *
  generalize tau t ϱ n G = τ at *
  generalize Zt (-(t * ϱ) + G) (ϱ ^ 2 + n) = Z at *
  have key : (t - τ) * Z = (1 - t ^ 2) * (ϱ * A) + t * (B * n) + G * (t * A + ϱ * B) := by rw [sub_mul, e, eZ]; ring
  have T0 : 0 ≤ 1 - t ^ 2 := by nlinarith
  obtain ⟨P, hP⟩ : ∃ P, P = (1 - t ^ 2) * (ϱ * A) := ⟨_, rfl⟩
  have P0 : 0 ≤ P := by rw [hP]; positivity
  have Bg : 0 ≤ B * g := by positivity
  have amgm : A * |G| ≤ P / 4 + 6 * (B * g) := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, sq_abs]
    calc A ^ 2 * G ^ 2 ≤ A ^ 2 * ((1 - t ^ 2) * g) := by gcongr
      _ = (1 - t ^ 2) * g * (A * A) := by ring
      _ ≤ (1 - t ^ 2) * g * (A * (6 * (ϱ * B))) := by gcongr
      _ = 4 * (P / 4) * (6 * (B * g)) := by rw [hP]; ring
      _ ≤ _ := by nlinarith [sq_nonneg (P / 4 - 6 * (B * g))]
  have up : -(2 * (A * |G|)) ≤ G * (t * A + ϱ * B) := by
    have h1 : |G * (t * A + ϱ * B)| ≤ |G| * (2 * A) := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ t * A + ϱ * B)]
      gcongr
      have : t * A ≤ 1 * A := by gcongr
      linarith
    linarith [(abs_le.mp h1).1]
  have num : P / 2 + B * n / 2 - 12 * (B * g) ≤ (t - τ) * Z := by
    have : 1 / 2 * (B * n) ≤ t * (B * n) := by gcongr
    rw [key, ← hP]; linarith
  have Bn : B * g ≤ B * n := by gcongr
  have hZ : Z ≤ 1 + 7 * (B * n) + 5 / 4 * P := by
    have h2 : ϱ ^ 2 * B ≤ ϱ * A := by
      calc ϱ ^ 2 * B = ϱ * (ϱ * B) := by ring
        _ ≤ _ := by gcongr
    have h3 : (1 - t) * (ϱ * A) ≤ P := by rw [hP]; gcongr; nlinarith
    have h4 : G * A ≤ A * |G| := by rw [mul_comm]; gcongr; exact le_abs_self _
    rw [eZ]; linarith
  have n2 : n ≤ 2 * (B * n) := by nlinarith
  rcases le_or_gt (48 * g) n with hc | hc
  · have h1 : B * (48 * g) ≤ B * n := by gcongr
    have h2 : n / 16 * Z ≤ (t - τ) * Z := by
      refine le_trans ?_ num
      have h3 : n / 16 * Z ≤ n / 16 * (1 + 7 * (B * n) + 5 / 4 * P) := by gcongr
      have h4 : n * (B * n) ≤ 1 / 1024 * (B * n) := by gcongr
      have h5 : n * P ≤ 1 / 1024 * P := by gcongr
      linarith
    linarith [le_of_mul_le_mul_right h2 z0]
  · rcases le_or_gt (1 - t) (96 * n) with h1 | h1
    · linarith
    · have h2 : 24 * (B * n) ≤ P := by
        have h3 : 1 / 4 * B ≤ ϱ * A := by
          calc 1 / 4 * B ≤ ϱ * (ϱ * B) := by nlinarith
            _ ≤ ϱ * A := by gcongr
        have h4 : 96 * n ≤ 1 - t ^ 2 := by nlinarith
        calc 24 * (B * n) = 96 * n * (1 / 4 * B) := by ring
          _ ≤ (1 - t ^ 2) * (ϱ * A) := by gcongr
          _ = P := hP.symm
      have h5 : 0 * Z ≤ (t - τ) * Z := by
        have : 0 ≤ B * n := by positivity
        linarith
      linarith [le_of_mul_le_mul_right h5 z0]

/-- Large kicks in the middle range. -/
theorem big_mid (hw : (-(t * ϱ) + G) ^ 2 ≤ ϱ ^ 2 + n) (t1 : -(1 / 2) ≤ t) (t2 : t ≤ 1 / 2) (h0 : 1 / 2 ≤ ϱ)
    (hn : 0 ≤ n) (hn1 : n ≤ 1 / 1024) (hG : |G| ≤ 1 / 32) : tau t ϱ n G ≤ t - 1 / 9 := by
  have z0 := Zt_pos hw
  have e := tau_mul z0
  obtain ⟨a1, a2, a3, -⟩ := big_facts h0 hn hn1
  have eZ : Zt (-(t * ϱ) + G) (ϱ ^ 2 + n) = 1 + (ϱ ^ 2 + n) * S 2 (ϱ ^ 2 + n) + (-(t * ϱ) + G) * S 1 (ϱ ^ 2 + n) := rfl
  generalize S 1 (ϱ ^ 2 + n) = A at *
  generalize S 2 (ϱ ^ 2 + n) = B at *
  generalize tau t ϱ n G = τ at *
  generalize Zt (-(t * ϱ) + G) (ϱ ^ 2 + n) = Z at *
  have key : (t - τ) * Z = (1 - t ^ 2) * (ϱ * A) + t * (B * n) + G * (t * A + ϱ * B) := by rw [sub_mul, e, eZ]; ring
  have A0 : 0 ≤ ϱ * A := by positivity
  have yh : 1 / 2 ≤ ϱ * A := by nlinarith
  have Ay : A ≤ 2 * (ϱ * A) := by nlinarith
  have BA : B ≤ 2 * A := by nlinarith
  have b0 : 0 ≤ B * n := by positivity
  have b1 : B * n ≤ ϱ * A / 256 := by
    calc B * n ≤ 2 * A * (1 / 1024) := by gcongr
      _ ≤ _ := by linarith
  have b2 : A * |G| ≤ ϱ * A / 16 := by
    calc A * |G| ≤ A * (1 / 32) := by gcongr
      _ ≤ _ := by linarith
  have k1 : 3 / 4 * (ϱ * A) ≤ (1 - t ^ 2) * (ϱ * A) := by gcongr; nlinarith
  have k2 : -(1 / 2) * (B * n) ≤ t * (B * n) := by gcongr
  have k3 : -(3 / 2 * (A * |G|)) ≤ G * (t * A + ϱ * B) := by
    have h1 : |G * (t * A + ϱ * B)| ≤ |G| * (3 / 2 * A) := by
      rw [abs_mul]; gcongr
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ϱ * B), abs_of_nonneg (by linarith : 0 ≤ A)]
      have : |t| * A ≤ 1 / 2 * A := by gcongr; exact abs_le.mpr ⟨by linarith, t2⟩
      linarith
    linarith [(abs_le.mp h1).1]
  have hZ : Z ≤ 1 + 8 / 5 * (ϱ * A) := by
    have h2 : ϱ ^ 2 * B ≤ ϱ * A := by
      calc ϱ ^ 2 * B = ϱ * (ϱ * B) := by ring
        _ ≤ _ := by gcongr
    have h3 : -(1 / 2) * (ϱ * A) ≤ t * (ϱ * A) := by gcongr
    have h4 : G * A ≤ A * |G| := by rw [mul_comm]; gcongr; exact le_abs_self _
    rw [eZ]; linarith
  have : 1 / 9 * Z ≤ (t - τ) * Z := by rw [key]; linarith
  linarith [le_of_mul_le_mul_right this z0]

/-- Large kicks, direction pointing towards the origin. -/
theorem big_down (hw : (-(t * ϱ) + G) ^ 2 ≤ ϱ ^ 2 + n) (t1 : -1 ≤ t) (t2 : t ≤ -(1 / 2)) (h0 : 1 / 2 ≤ ϱ)
    (hn : 0 ≤ n) (hn1 : n ≤ 1 / 1024) (hG : |G| ≤ 1 / 32) : tau t ϱ n G ≤ -(1 / 2) := by
  have z0 := Zt_pos hw
  have e := tau_mul z0
  obtain ⟨a1, a2, a3, -⟩ := big_facts h0 hn hn1
  have eZ : Zt (-(t * ϱ) + G) (ϱ ^ 2 + n) = 1 + (ϱ ^ 2 + n) * S 2 (ϱ ^ 2 + n) + (-(t * ϱ) + G) * S 1 (ϱ ^ 2 + n) := rfl
  generalize S 1 (ϱ ^ 2 + n) = A at *
  generalize S 2 (ϱ ^ 2 + n) = B at *
  generalize tau t ϱ n G = τ at *
  generalize Zt (-(t * ϱ) + G) (ϱ ^ 2 + n) = Z at *
  have key : (2 * τ + 1) * Z = (2 * t + 1) * (1 + B * ϱ ^ 2) - (2 + t) * (ϱ * A) + B * n + G * (A - 2 * (ϱ * B)) := by
    rw [add_mul, mul_assoc, e, one_mul, eZ]; ring
  have A0 : 0 ≤ ϱ * A := by positivity
  have Ay : A ≤ 2 * (ϱ * A) := by nlinarith
  have BA : B ≤ 2 * A := by nlinarith
  have b1 : B * n ≤ ϱ * A / 256 := by
    calc B * n ≤ 2 * A * (1 / 1024) := by gcongr
      _ ≤ _ := by linarith
  have b2 : G * (A - 2 * (ϱ * B)) ≤ ϱ * A / 16 := by
    have h1 : |G * (A - 2 * (ϱ * B))| ≤ 1 / 32 * A := by
      rw [abs_mul]; gcongr
      have : 0 ≤ ϱ * B := by positivity
      rw [abs_le]; constructor <;> linarith
    linarith [(abs_le.mp h1).2]
  have k1 : (2 * t + 1) * (1 + B * ϱ ^ 2) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have k2 : 1 * (ϱ * A) ≤ (2 + t) * (ϱ * A) := by gcongr; linarith
  have : (2 * τ + 1) * Z ≤ 0 * Z := by rw [key]; linarith
  linarith [le_of_mul_le_mul_right this z0]

end scalar

/-! ### The kick in these variables -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `m` is the unit vector orthogonal to `a` in the plane of `a` and `u`. -/
theorem kick_split {a : E} (ha : ‖a‖ = 1) (u : Dir E) : ∃ m : E, ‖m‖ ≤ 1 ∧ ⟪a, m⟫ = 0 ∧ ∀ (L : ℝ) (N : E),
    ⟪m, N⟫ ^ 2 ≤ ‖N‖ ^ 2 - ⟪a, N⟫ ^ 2 ∧
    (√(1 - ⟪a, (u : E)⟫ ^ 2) * ⟪m, N⟫) ^ 2 = (1 - ⟪a, (u : E)⟫ ^ 2) * ⟪m, N⟫ ^ 2 ∧
    (-(⟪a, (u : E)⟫ * (L - ⟪a, N⟫)) + √(1 - ⟪a, (u : E)⟫ ^ 2) * ⟪m, N⟫) ^ 2 ≤ (L - ⟪a, N⟫) ^ 2 + (‖N‖ ^ 2 - ⟪a, N⟫ ^ 2) ∧
    ⟪a, (KK (-(L • a) + N) u : E)⟫ = tau ⟪a, (u : E)⟫ (L - ⟪a, N⟫) (‖N‖ ^ 2 - ⟪a, N⟫ ^ 2) (√(1 - ⟪a, (u : E)⟫ ^ 2) * ⟪m, N⟫) := by
  have hu := unit_dir u
  obtain ⟨t, ht⟩ : ∃ t, t = ⟪a, (u : E)⟫ := ⟨_, rfl⟩
  have t2 : t ^ 2 ≤ 1 := by
    have := abs_real_inner_le_norm a (u : E)
    rw [ha, hu, ← ht, one_mul] at this
    rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) this
  have aa : ⟪a, a⟫ = 1 := by rw [real_inner_self_eq_norm_sq, ha, one_pow]
  obtain ⟨v, hv⟩ : ∃ v, v = (u : E) - t • a := ⟨_, rfl⟩
  have av : ⟪a, v⟫ = 0 := by rw [hv, inner_sub_right, inner_smul_right, aa, ← ht]; ring
  have nv : ‖v‖ ^ 2 = 1 - t ^ 2 := by
    rw [hv, norm_sub_sq_real, inner_smul_right, norm_smul, ha, hu, mul_one, norm_eq_abs, sq_abs, real_inner_comm, ← ht]; ring
  have hs : √(1 - t ^ 2) = ‖v‖ := by rw [← nv]; exact sqrt_sq (norm_nonneg _)
  rw [← ht]
  obtain ⟨m, hm1, hm2, hm3⟩ : ∃ m : E, ‖m‖ ≤ 1 ∧ ⟪a, m⟫ = 0 ∧ v = √(1 - t ^ 2) • m := by
    rcases eq_or_ne v 0 with h | h
    · exact ⟨0, by simp, by simp, by rw [h, smul_zero]⟩
    · have n0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr h
      refine ⟨‖v‖⁻¹ • v, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n0], by
        rw [inner_smul_right, av, mul_zero], by rw [hs, smul_smul, mul_inv_cancel₀ n0, one_smul]⟩
  refine ⟨m, hm1, hm2, fun L N => ?_⟩
  have nn : ‖N - ⟪a, N⟫ • a‖ ^ 2 = ‖N‖ ^ 2 - ⟪a, N⟫ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, ha, mul_one, norm_eq_abs, sq_abs, real_inner_comm]; ring
  have g1 : ⟪m, N⟫ ^ 2 ≤ ‖N‖ ^ 2 - ⟪a, N⟫ ^ 2 := by
    have h1 : ⟪m, N⟫ = ⟪m, N - ⟪a, N⟫ • a⟫ := by rw [inner_sub_right, inner_smul_right, real_inner_comm a m, hm2]; ring
    rw [h1, ← nn, ← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm _ _).trans ?_) 2
    exact mul_le_of_le_one_left (norm_nonneg _) hm1
  have hG : √(1 - t ^ 2) * ⟪m, N⟫ = ⟪(u : E), N⟫ - t * ⟪a, N⟫ := by
    rw [← real_inner_smul_left, ← hm3, hv, inner_sub_left, real_inner_smul_left]
  have e1 : ⟪(u : E), -(L • a) + N⟫ = -(t * (L - ⟪a, N⟫)) + √(1 - t ^ 2) * ⟪m, N⟫ := by
    rw [hG, inner_add_right, inner_neg_right, inner_smul_right, real_inner_comm a, ← ht]; ring
  have e2 : ‖-(L • a) + N‖ ^ 2 = (L - ⟪a, N⟫) ^ 2 + (‖N‖ ^ 2 - ⟪a, N⟫ ^ 2) := by
    rw [norm_add_sq_real, norm_neg, norm_smul, ha, mul_one, norm_eq_abs, sq_abs, inner_neg_left, real_inner_smul_left]; ring
  have e3 : ⟪a, -(L • a) + N⟫ = -(L - ⟪a, N⟫) := by
    rw [inner_add_right, inner_neg_right, inner_smul_right, aa]; ring
  refine ⟨g1, by rw [mul_pow, sq_sqrt (by linarith)], ?_, ?_⟩
  · rw [← e1, ← e2, ← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm _ _).trans ?_) 2
    rw [hu, one_mul]
  · rw [inner_KK, e1, e2, e3, tau, ← ht]; ring

end RTS.DstarTurn
