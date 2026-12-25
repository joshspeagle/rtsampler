import RTS.Langevin.GaussianLangevin.OptimalDamping

/-!
# The step rule and its three regimes (paper: `e:tuner` and Section 8.2, running text)

`s = σ₁²` is the noise level of one datum. At the step `h` the noise friction is `γₙ = s h/(2B)`, the leading temperature
shift `η = γₙ h/6` and the leading clean bias `-h²/6`.

`step_rule`: `e:tuner` is the largest step that satisfies the four conditions.
`friction_regime`, `noise_regime`, `cap_regime`: the active entry, the friction, the shift and the cost in each regime.
`ordered`: `B_* < B₀` exactly for `6 ε² < ε₀`, and the entry `2` is never active for `ε₀ < 2/3`.
-/

open Real Set

namespace RTS.TextDirTuner

open RTS.DampingChoice

/-- The step of `e:tuner`. -/
noncomputable def tuner (g B s ε ε₀ : ℝ) : ℝ := min (min (2 * g * B / s) √(12 * ε * B / s)) (min √(6 * ε₀) 2)

noncomputable def fric (B s h : ℝ) : ℝ := s * h / (2 * B)
noncomputable def shift (B s h : ℝ) : ℝ := fric B s h * h / 6

variable {g B s ε ε₀ h : ℝ}

theorem shift_eq (hB : 0 < B) : shift B s h = s * h ^ 2 / (12 * B) := by
  rw [shift, fric]; field_simp; ring

/-- A step is at most `e:tuner` exactly when friction, temperature shift, clean bias and linear stability are within their
limits. -/
theorem step_rule (hB : 0 < B) (hs : 0 < s) (h0 : 0 < h) :
    h ≤ tuner g B s ε ε₀ ↔ fric B s h ≤ g ∧ shift B s h ≤ ε ∧ |-(h ^ 2 / 6)| ≤ ε₀ ∧ h ≤ 2 := by
  have a : h ≤ 2 * g * B / s ↔ fric B s h ≤ g := by
    rw [fric, le_div_iff₀ hs, div_le_iff₀ (by positivity)]
    constructor <;> intro H <;> linarith
  have b : h ≤ √(12 * ε * B / s) ↔ shift B s h ≤ ε := by
    rw [le_sqrt' h0, shift_eq hB, le_div_iff₀ hs, div_le_iff₀ (by positivity)]
    constructor <;> intro H <;> linarith
  have c : h ≤ √(6 * ε₀) ↔ |-(h ^ 2 / 6)| ≤ ε₀ := by
    rw [le_sqrt' h0, abs_neg, abs_of_nonneg (by positivity)]
    constructor <;> intro H <;> linarith
  rw [tuner, le_min_iff, le_min_iff, le_min_iff, a, b, c, and_assoc]

/-- The two crossing points of the entries, and the entry `2`. -/
theorem ordered (hs : 0 < s) (hε : 0 < ε) (h₀ : 0 < ε₀) :
    (3 * ε * s < ε₀ * s / (2 * ε) ↔ 6 * ε ^ 2 < ε₀) ∧ (√(6 * ε₀) < 2 ↔ ε₀ < 2 / 3) := by
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    constructor
    · intro h; by_contra H; nlinarith
    · intro h; nlinarith
  · rw [sqrt_lt' (by norm_num)]
    constructor <;> intro h <;> linarith

section regimes

variable (hB : 0 < B) (hs : 0 < s) (hε : 0 < ε) (h6 : 6 * ε ^ 2 < ε₀) (h23 : ε₀ < 2 / 3)
include hB hs hε h6 h23

/-- `B ≤ B_* = 3 ε s`: the step is `2B/s`, the friction is one, the shift `B/(3s)` is within its budget, and without refreshes
the worst observable costs `s = σ₁²`. -/
theorem friction_regime (h : B ≤ 3 * ε * s) :
    tuner 1 B s ε ε₀ = 2 * B / s ∧ fric B s (2 * B / s) = 1 ∧ shift B s (2 * B / s) = B / (3 * s) ∧
      B / (3 * s) ≤ ε ∧ worst s 1 1 = s := by
  have p : 0 < 2 * B / s := by positivity
  have f1 : fric B s (2 * B / s) = 1 := by rw [fric]; field_simp
  have s1 : shift B s (2 * B / s) = B / (3 * s) := by rw [shift, f1]; field_simp; norm_num
  have s2 : B / (3 * s) ≤ ε := by rw [div_le_iff₀ (by positivity)]; linarith
  refine ⟨le_antisymm ?_ ?_, f1, s1, s2, by rw [worst_of_one_le hs one_pos le_rfl]; ring⟩
  · exact (min_le_left _ _).trans ((min_le_left _ _).trans (by rw [mul_one]))
  · refine (step_rule hB hs p).mpr ⟨f1.le, s1.trans_le s2, ?_, ?_⟩
    · have hx : 2 * B / s ≤ 6 * ε := by rw [div_le_iff₀ hs]; linarith
      rw [abs_neg, abs_of_nonneg (by positivity)]
      nlinarith
    · have hx : 2 * B / s ≤ 6 * ε := by rw [div_le_iff₀ hs]; linarith
      nlinarith

/-- `B_* ≤ B ≤ B₀ = ε₀ s/(2ε)`: the step is `(12 ε B/s)^{1/2}`, the shift is `ε` and the friction is `(B_*/B)^{1/2} ≤ 1`.
Refreshing to total friction one costs `s (B/B_*)^{1/2}`. -/
theorem noise_regime (h : 3 * ε * s ≤ B) (h' : B ≤ ε₀ * s / (2 * ε)) :
    tuner 1 B s ε ε₀ = √(12 * ε * B / s) ∧ shift B s √(12 * ε * B / s) = ε ∧
      fric B s √(12 * ε * B / s) = √(3 * ε * s / B) ∧ √(3 * ε * s / B) ≤ 1 ∧
      worst s √(3 * ε * s / B) 1 = s * √(B / (3 * ε * s)) := by
  have p : 0 < 12 * ε * B / s := by positivity
  have sq1 := sq_sqrt p.le
  have p1 := sqrt_pos.mpr p
  have s1 : shift B s √(12 * ε * B / s) = ε := by rw [shift_eq hB, sq1]; field_simp
  have f1 : fric B s √(12 * ε * B / s) = √(3 * ε * s / B) := by
    rw [eq_comm, sqrt_eq_iff_mul_self_eq (by positivity) (by rw [fric]; positivity), fric]
    rw [show s * √(12 * ε * B / s) / (2 * B) * (s * √(12 * ε * B / s) / (2 * B)) =
      s ^ 2 * √(12 * ε * B / s) ^ 2 / (4 * B ^ 2) by ring, sq1]
    field_simp; ring
  have l1 : √(3 * ε * s / B) ≤ 1 := sqrt_le_one.mpr ((div_le_one hB).mpr h)
  refine ⟨le_antisymm ?_ ?_, s1, f1, l1, ?_⟩
  · exact (min_le_left _ _).trans (min_le_right _ _)
  · refine (step_rule hB hs p1).mpr ⟨f1.trans_le l1, s1.le, ?_, ?_⟩
    · rw [abs_neg, abs_of_nonneg (by positivity), sq1]
      rw [le_div_iff₀ (by positivity)] at h'
      rw [div_div, div_le_iff₀ (by positivity)]; nlinarith
    · rw [sqrt_le_left (by norm_num), div_le_iff₀ hs]
      rw [le_div_iff₀ (by positivity)] at h'
      nlinarith
  · have q : 0 < √(3 * ε * s / B) := sqrt_pos.mpr (by positivity)
    rw [(partial_refresh hs q).1, ← inv_div (3 * ε * s) B, sqrt_inv]; rfl

/-- `B ≥ B₀`: the step is `(6 ε₀)^{1/2}` and the friction is `s (6 ε₀)^{1/2}/(2B)`, proportional to `1/B`. A full refresh at the
first zero costs `½ θ₀(γₙ) · 2B/(6 ε₀)^{1/2}`. -/
theorem cap_regime (h : ε₀ * s / (2 * ε) ≤ B) :
    tuner 1 B s ε ε₀ = √(6 * ε₀) ∧ fric B s √(6 * ε₀) = s * √(6 * ε₀) / (2 * B) ∧
      1 / 2 * theta0 (fric B s √(6 * ε₀)) * s / fric B s √(6 * ε₀) =
        1 / 2 * theta0 (fric B s √(6 * ε₀)) * (2 * B / √(6 * ε₀)) := by
  have e0 : 0 < ε₀ := by nlinarith [sq_nonneg ε]
  have p : 0 < 6 * ε₀ := by positivity
  have p1 := sqrt_pos.mpr p
  have sq1 := sq_sqrt p.le
  rw [div_le_iff₀ (by positivity)] at h
  refine ⟨le_antisymm ((min_le_right _ _).trans (min_le_left _ _)) ?_, rfl, ?_⟩
  · refine (step_rule hB hs p1).mpr ⟨?_, ?_, ?_, ?_⟩
    · rw [fric, div_le_one (by positivity)]
      have : (s * √(6 * ε₀)) ^ 2 ≤ (2 * B) ^ 2 := by
        rw [mul_pow, sq1]
        have h3 : (ε₀ * s) ^ 2 ≤ (B * (2 * ε)) ^ 2 := by gcongr
        have h4 : s ^ 2 * (6 * ε ^ 2) * ε₀ ≤ s ^ 2 * ε₀ * ε₀ := by gcongr
        have : ε ^ 2 * (s ^ 2 * (6 * ε₀)) ≤ ε ^ 2 * (2 * B) ^ 2 := by nlinarith
        exact le_of_mul_le_mul_left this (by positivity)
      exact abs_le_of_sq_le_sq' this (by positivity) |>.2
    · rw [shift_eq hB, sq1, div_le_iff₀ (by positivity)]; nlinarith
    · rw [abs_neg, abs_of_nonneg (by positivity), sq1]; linarith
    · rw [sqrt_le_left (by norm_num)]; linarith
  · have : fric B s √(6 * ε₀) ≠ 0 := by rw [fric]; positivity
    rw [mul_div_assoc]; congr 1
    rw [fric]; field_simp

end regimes

/-- With full refreshes the cost lies between `π/4` and one times that of the partial refresh. In the regime `B ≥ B₀` it is
`B/(6 ε₀)^{1/2}` times a factor between `π/2` and `2`. -/
theorem full_cost {c γn : ℝ} (hc : c < 2) (hz : theta0 c = 2) (h0 : 0 ≤ γn) (h1 : γn ≤ c) {a : ℝ} (ha : 0 ≤ a) :
    π / 4 * a ≤ 1 / 2 * theta0 γn * a ∧ 1 / 2 * theta0 γn * a ≤ a := by
  obtain ⟨l, u⟩ := factor_range hc hz h0 h1
  exact ⟨mul_le_mul_of_nonneg_right l ha, by simpa using mul_le_mul_of_nonneg_right u ha⟩

/-- At the default budgets `ε = ε₀ = 0.01` the conditions hold and the friction at `B₀` is below the crossover. -/
theorem defaults : 6 * (0.01 : ℝ) ^ 2 < 0.01 ∧ (0.01 : ℝ) < 2 / 3 ∧ √(3 * 0.01 * 1 / (0.01 * 1 / (2 * 0.01))) < (0.2450 : ℝ) :=
    by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [sqrt_lt' (by norm_num)]; norm_num

end RTS.TextDirTuner
