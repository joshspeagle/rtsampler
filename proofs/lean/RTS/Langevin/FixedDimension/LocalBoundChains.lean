import RTS.Langevin.FixedDimension.PairLocalLowerBound
import RTS.Langevin.FixedDimension.SmallStepFamilyBias
/-!
# Chains of local lower bounds (part of `res:finiteD`(i))

`Go P φ δ κ c c' M`: from every point of the ball of radius `δ` around `c` the law after `M` steps dominates `κ` times Lebesgue
measure on the ball of radius `δ` around `c'`, in the coordinates `φ`. Such bounds compose (`Go.trans`).
-/
open MeasureTheory Measure Real ProbabilityTheory Metric
open scoped ENNReal

namespace RTS.FinDChain
open BiasHarris FinDErg FinDLocal

variable {X : Type*} [MeasurableSpace X] {P : Kernel X X} {φ : ℝ × ℝ → X} {δ : ℝ} {κ κ' : ℝ≥0∞} {c c' c'' : ℝ × ℝ} {M M' : ℕ}

/-- A lower bound from a ball to a ball. -/
def Go (P : Kernel X X) (φ : ℝ × ℝ → X) (δ : ℝ) (κ : ℝ≥0∞) (c c' : ℝ × ℝ) (M : ℕ) : Prop :=
  ∀ q ∈ closedBall c δ, κ • ((volume.restrict (closedBall c' δ)).map φ) ≤ (P ^ M) (φ q)

/-- **Lower bounds compose.** -/
theorem Go.trans [IsMarkovKernel P] (hφ : Measurable φ) (h1 : Go P φ δ κ c c' M) (h2 : Go P φ δ κ' c' c'' M') :
    Go P φ δ (κ * volume (closedBall c' δ) * κ') c c'' (M' + M) := by
  intro q hq
  rw [pow_add_apply]
  refine Measure.le_iff.mpr fun A hA => ?_
  have mk : Measurable fun z => (P ^ M') z A := Kernel.measurable_coe _ hA
  rw [Measure.bind_apply hA (Kernel.aemeasurable _)]
  obtain ⟨V, hV⟩ : ∃ V, V = ((volume.restrict (closedBall c'' δ)).map φ) A := ⟨_, rfl⟩
  calc _ = κ * (κ' * V * volume (closedBall c' δ)) := by rw [Measure.smul_apply, ← hV, smul_eq_mul]; ring
    _ = κ * ∫⁻ _z in closedBall c' δ, κ' * V := by rw [setLIntegral_const]
    _ ≤ κ * ∫⁻ z in closedBall c' δ, (P ^ M') (φ z) A := by
      gcongr κ * ?_
      refine setLIntegral_mono' measurableSet_closedBall fun z hz => ?_
      have := h2 z hz A
      rwa [Measure.smul_apply, ← hV, smul_eq_mul] at this
    _ = ∫⁻ y, (P ^ M') y A ∂(κ • ((volume.restrict (closedBall c' δ)).map φ)) := by
      rw [lintegral_smul_measure, lintegral_map mk hφ, smul_eq_mul]
    _ ≤ _ := lintegral_mono' (h1 q hq) le_rfl

/-- The constant after `M` pieces with constant `e` and balls of volume `v`. -/
noncomputable def kp (e v : ℝ≥0∞) (M : ℕ) : ℝ≥0∞ := e * (v * e) ^ (M - 1)

theorem kp_one (e v : ℝ≥0∞) : kp e v 1 = e := by simp [kp]

theorem kp_succ (e v : ℝ≥0∞) {M : ℕ} (hM : 1 ≤ M) : e * v * kp e v M = kp e v (M + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  simp only [kp, Nat.add_sub_cancel]
  rw [pow_succ]; ring

theorem kp_add (e v : ℝ≥0∞) {M M' : ℕ} (hM : 1 ≤ M) (hM' : 1 ≤ M') : kp e v M * v * kp e v M' * v = (e * v) ^ (M + M') := by
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  obtain ⟨m', rfl⟩ : ∃ m', M' = m' + 1 := ⟨M' - 1, by omega⟩
  simp only [kp, Nat.add_sub_cancel]
  rw [show m + 1 + (m' + 1) = m + m' + 2 by ring, pow_add, pow_add, mul_comm v e]; ring

/-- Pieces that go straight on the line `ψ = 0`. -/
theorem line [IsMarkovKernel P] (hφ : Measurable φ) {e : ℝ≥0∞} {a b d : ℝ} (hδ : 0 ≤ δ)
    (one : ∀ y y', a ≤ y → y ≤ b → |y' - y| ≤ d → Go P φ δ e (0, y) (0, y') 1) :
    ∀ M : ℕ, 1 ≤ M → ∀ y y', a ≤ y → y ≤ b → a ≤ y' → y' ≤ b → |y' - y| ≤ M * d →
      Go P φ δ (kp e (ENNReal.ofReal (4 * δ ^ 2)) M) (0, y) (0, y') M := by
  intro M hM
  induction M, hM using Nat.le_induction with
  | base => intro y y' h1 h2 _ _ h5; rw [kp_one]; exact one y y' h1 h2 (by simpa using h5)
  | succ M hM ih =>
    intro y y' h1 h2 h3 h4 h5
    have M0 : (0 : ℝ) < M + 1 := by positivity
    push_cast at h5
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 1 / (M + 1) := ⟨_, rfl⟩
    have t0 : 0 < t := by rw [ht]; positivity
    have t1 : t ≤ 1 := by rw [ht, div_le_one M0]; linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
    have t2 : t * (M + 1) = 1 := by rw [ht]; field_simp
    obtain ⟨w, hw⟩ : ∃ w, w = y + t * (y' - y) := ⟨_, rfl⟩
    have w1 : a ≤ w := by rw [hw]; nlinarith
    have w2 : w ≤ b := by rw [hw]; nlinarith
    have s1 : |w - y| ≤ d := by
      rw [hw, add_sub_cancel_left, abs_mul, abs_of_pos t0]
      calc _ ≤ t * ((M + 1) * d) := by gcongr
        _ = t * (M + 1) * d := by ring
        _ = d := by rw [t2, one_mul]
    have s2 : |y' - w| ≤ M * d := by
      have e : y' - w = t * M * (y' - y) := by
        have : t * M = 1 - t := by linarith
        rw [hw, this]; ring
      rw [e, abs_mul, abs_of_nonneg (by positivity)]
      calc _ ≤ t * M * ((M + 1) * d) := by gcongr
        _ = t * (M + 1) * (M * d) := by ring
        _ = _ := by rw [t2, one_mul]
    have g := (one y w h1 h2 s1).trans hφ (ih w y' w1 w2 h3 h4 s2)
    rw [vol_ball _ hδ, kp_succ _ _ hM] at g
    exact g

end RTS.FinDChain
