import RTS.Bias.GaussianRemainder.BiasDensityRegularity
import RTS.Bias.NoisyChain.NoisyStepUniform

/-!
# First and second differences of the kick and of the Gaussian flow (paper: `thm:gauss`)

* `kick1`, `kick2`: the direction after the kick as a function of the rapidity vector. The first differences are `O(|v|)` and the second differences
  `O(|v|²)`, with constants that grow like `e^{7|w|}`.
* `lk1`, `lk2`: the same for the logarithm of the normalizer.
* `e1_L0`: the energy error of one DKD step on the Gaussian, as an affine function of these two quantities.
* `flow_sd`: second differences of the Gaussian flow on the phase space.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped RealInnerProductSpace

namespace RTS.CausticKick
open Sampler FlowMap RadialChain AvgKick CausticOde CausticMean GaussianStart BiasOne

theorem one_add_exp {a : ℝ} (k : ℝ) : (1 + a) * exp (k * a) ≤ exp ((k + 1) * a) := by
  rw [show (k + 1) * a = a + k * a by ring, exp_add]
  exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp a]) (exp_pos _).le

section kick
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem inner_dir_le (u : Dir E) (v : E) : |⟪(u : E), v⟫| ≤ ‖v‖ := by
  have := abs_real_inner_le_norm (u : E) v
  rwa [norm_dir, one_mul] at this

theorem smul_dir_le (a b : E) (u : Dir E) : ‖⟪a, b⟫ • (u : E)‖ ≤ ‖a‖ * ‖b‖ := by
  rw [norm_smul, norm_dir, mul_one]; exact abs_real_inner_le_norm a b

theorem dir_smul_le (u : Dir E) (b d : E) : ‖⟪(u : E), b⟫ • d‖ ≤ ‖b‖ * ‖d‖ := by
  rw [norm_smul]; exact mul_le_mul_of_nonneg_right (inner_dir_le u b) (norm_nonneg _)

variable [FiniteDimensional ℝ E]

/-- First differences of the kick. -/
theorem kick1 (w v : E) (u : Dir E) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖(KK (t • (w + v)) u : E) - KK (t • w) u‖ ≤ 2 * ‖v‖ * exp (2 * ‖w‖) := by
  have h := gw (f := fun t : ℝ => (KK (t • (w + v)) u : E) - KK (t • w) u) (K := 2 * ‖w‖) (a := 0) (e := 2 * ‖v‖) (T := 1)
    (by positivity) le_rfl (by positivity) (fun t => (hasDerivAt_KK (w + v) u t).sub (hasDerivAt_KK w u t)) (by simp) (fun t _ => by
      generalize KK (t • (w + v)) u = n₁
      generalize KK (t • w) u = n₀
      have e : w + v - ⟪(n₁ : E), w + v⟫ • (n₁ : E) - (w - ⟪(n₀ : E), w⟫ • (n₀ : E)) =
          v - ⟪(n₁ : E), v⟫ • (n₁ : E) - (⟪(n₁ : E) - n₀, w⟫ • (n₁ : E) + ⟪(n₀ : E), w⟫ • ((n₁ : E) - n₀)) := by
        simp only [inner_add_right, inner_sub_left]; module
      rw [e]
      have a1 := norm_sub_le (v - ⟪(n₁ : E), v⟫ • (n₁ : E)) (⟪(n₁ : E) - n₀, w⟫ • (n₁ : E) + ⟪(n₀ : E), w⟫ • ((n₁ : E) - n₀))
      have a2 := norm_sub_le v (⟪(n₁ : E), v⟫ • (n₁ : E))
      have a3 := norm_add_le (⟪(n₁ : E) - n₀, w⟫ • (n₁ : E)) (⟪(n₀ : E), w⟫ • ((n₁ : E) - n₀))
      have a4 := dir_smul_le n₁ v (n₁ : E)
      have a5 := smul_dir_le ((n₁ : E) - n₀) w n₁
      have a6 := dir_smul_le n₀ w ((n₁ : E) - n₀)
      rw [norm_dir, mul_one] at a4
      linarith) ht
  simpa using h

/-- Second differences of the kick. -/
theorem kick2 (w v : E) (u : Dir E) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖(KK (t • (w + v)) u : E) + KK (t • (w - v)) u - (2 : ℝ) • (KK (t • w) u : E)‖ ≤ 8 * ‖v‖ ^ 2 * exp (7 * ‖w‖) := by
  have h := gw (f := fun t : ℝ => (KK (t • (w + v)) u : E) + KK (t • (w - v)) u - (2 : ℝ) • (KK (t • w) u : E)) (K := 2 * ‖w‖) (a := 0)
    (e := 8 * ‖v‖ ^ 2 * exp (5 * ‖w‖)) (T := 1) (by positivity) le_rfl (by positivity)
    (fun t => ((hasDerivAt_KK (w + v) u t).add (hasDerivAt_KK (w - v) u t)).sub ((hasDerivAt_KK w u t).const_smul (2 : ℝ))) (by simp [two_smul])
    (fun t ht => by
      have p1 := kick1 w v u ⟨ht.1, ht.2.le⟩
      have p2 := kick1 w (-v) u ⟨ht.1, ht.2.le⟩
      rw [← sub_eq_add_neg, norm_neg] at p2
      generalize KK (t • (w + v)) u = n₁ at p1 ⊢
      generalize KK (t • (w - v)) u = n₂ at p2 ⊢
      generalize KK (t • w) u = n₀ at p1 p2 ⊢
      have e : w + v - ⟪(n₁ : E), w + v⟫ • (n₁ : E) + (w - v - ⟪(n₂ : E), w - v⟫ • (n₂ : E)) - (2 : ℝ) • (w - ⟪(n₀ : E), w⟫ • (n₀ : E)) =
          -(⟪(n₁ : E) + n₂ - (2 : ℝ) • (n₀ : E), w⟫ • (n₀ : E) + ⟪(n₀ : E), w⟫ • ((n₁ : E) + n₂ - (2 : ℝ) • (n₀ : E)) +
            (⟪(n₁ : E) - n₀, w⟫ • ((n₁ : E) - n₀) + ⟪(n₂ : E) - n₀, w⟫ • ((n₂ : E) - n₀))) -
          (⟪(n₁ : E), v⟫ • ((n₁ : E) - n₂) + ⟪(n₁ : E) - n₂, v⟫ • (n₂ : E)) := by
        simp only [inner_add_right, inner_sub_right, inner_sub_left, inner_add_left, real_inner_smul_left]; module
      rw [e]
      obtain ⟨P, hP⟩ : ∃ P, P = 2 * ‖v‖ * exp (2 * ‖w‖) := ⟨_, rfl⟩
      rw [← hP] at p1 p2
      have d : ‖(n₁ : E) - n₂‖ ≤ 2 * P := by
        have : (n₁ : E) - n₂ = ((n₁ : E) - n₀) - ((n₂ : E) - n₀) := by abel
        rw [this]; exact (norm_sub_le _ _).trans (by linarith)
      have w0 := norm_nonneg w
      have v0 := norm_nonneg v
      have P0 : 0 ≤ P := (norm_nonneg _).trans p1
      generalize (n₁ : E) + n₂ - (2 : ℝ) • (n₀ : E) = s
      have b1 := smul_dir_le s w n₀
      have b2 := dir_smul_le n₀ w s
      have b3 : ‖⟪(n₁ : E) - n₀, w⟫ • ((n₁ : E) - n₀)‖ ≤ P * ‖w‖ * P := by
        rw [norm_smul]
        exact mul_le_mul ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right p1 w0)) p1 (norm_nonneg _) (by positivity)
      have b4 : ‖⟪(n₂ : E) - n₀, w⟫ • ((n₂ : E) - n₀)‖ ≤ P * ‖w‖ * P := by
        rw [norm_smul]
        exact mul_le_mul ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right p2 w0)) p2 (norm_nonneg _) (by positivity)
      have b5 := (dir_smul_le n₁ v ((n₁ : E) - n₂)).trans (mul_le_mul_of_nonneg_left d v0)
      have b6 := (smul_dir_le ((n₁ : E) - n₂) v n₂).trans (mul_le_mul_of_nonneg_right d v0)
      refine (norm_sub_le _ _).trans ?_
      rw [norm_neg]
      refine (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add b1 b2)) ((norm_add_le _ _).trans (add_le_add b3 b4))))
        ((norm_add_le _ _).trans (add_le_add b5 b6))).trans ?_
      have x1 : 2 * (P * ‖w‖ * P) + 4 * (‖v‖ * P) ≤ 8 * ‖v‖ ^ 2 * exp (5 * ‖w‖) := by
        have y1 : exp (2 * ‖w‖) ≤ exp (4 * ‖w‖) := exp_le_exp.mpr (by linarith)
        have y2 : exp (2 * ‖w‖) * exp (2 * ‖w‖) = exp (4 * ‖w‖) := by rw [← exp_add]; ring_nf
        have y3 := one_add_exp (a := ‖w‖) 4
        rw [show (4 : ℝ) + 1 = 5 by norm_num] at y3
        calc _ = 8 * ‖v‖ ^ 2 * (‖w‖ * (exp (2 * ‖w‖) * exp (2 * ‖w‖)) + exp (2 * ‖w‖)) := by rw [hP]; ring
          _ ≤ 8 * ‖v‖ ^ 2 * (‖w‖ * exp (4 * ‖w‖) + exp (4 * ‖w‖)) := by rw [y2]; gcongr
          _ ≤ 8 * ‖v‖ ^ 2 * exp (5 * ‖w‖) := by gcongr; linarith
      linarith) ht
  refine h.trans (le_of_eq ?_)
  rw [zero_add, mul_one, mul_one, mul_assoc, ← exp_add]; ring_nf

/-- First differences of the logarithm of the normalizer. -/
theorem lk1 (w v : E) (u : Dir E) : |log (ZK (w + v) u) - log (ZK w u)| ≤ 2 * ‖v‖ * exp (3 * ‖w‖) := by
  have h := gw (f := fun t : ℝ => log (ZK (t • (w + v)) u) - log (ZK (t • w) u)) (K := 0) (a := 0) (e := 2 * ‖v‖ * exp (3 * ‖w‖)) (T := 1)
    le_rfl le_rfl (by positivity) (fun t => (hasDerivAt_log_ZK (w + v) u t).sub (hasDerivAt_log_ZK w u t)) (by simp) (fun t ht => by
      have p1 := kick1 w v u ⟨ht.1, ht.2.le⟩
      generalize KK (t • (w + v)) u = n₁ at p1 ⊢
      generalize KK (t • w) u = n₀ at p1 ⊢
      have e : ⟪(n₁ : E), w + v⟫ - ⟪(n₀ : E), w⟫ = ⟪(n₁ : E) - n₀, w⟫ + ⟪(n₁ : E), v⟫ := by
        simp only [inner_add_right, inner_sub_left]; ring
      rw [e, Real.norm_eq_abs, zero_mul, zero_add]
      have w0 := norm_nonneg w
      have v0 := norm_nonneg v
      have y3 := one_add_exp (a := ‖w‖) 2
      rw [show (2 : ℝ) + 1 = 3 by norm_num] at y3
      have y4 : 1 ≤ exp (2 * ‖w‖) := one_le_exp (by positivity)
      calc _ ≤ 2 * ‖v‖ * exp (2 * ‖w‖) * ‖w‖ + ‖v‖ := (abs_add_le _ _).trans (add_le_add
            ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right p1 w0)) (inner_dir_le n₁ v))
        _ ≤ 2 * ‖v‖ * exp (2 * ‖w‖) * ‖w‖ + 2 * ‖v‖ * exp (2 * ‖w‖) := by
          have := mul_le_mul_of_nonneg_left y4 v0
          have : 0 ≤ ‖v‖ * exp (2 * ‖w‖) := by positivity
          linarith
        _ = 2 * ‖v‖ * ((1 + ‖w‖) * exp (2 * ‖w‖)) := by ring
        _ ≤ _ := by gcongr) (t := 1) ⟨zero_le_one, le_rfl⟩
  simpa using h

/-- Second differences of the logarithm of the normalizer. -/
theorem lk2 (w v : E) (u : Dir E) : |log (ZK (w + v) u) + log (ZK (w - v) u) - 2 * log (ZK w u)| ≤ 8 * ‖v‖ ^ 2 * exp (8 * ‖w‖) := by
  have h := gw (f := fun t : ℝ => log (ZK (t • (w + v)) u) + log (ZK (t • (w - v)) u) - 2 * log (ZK (t • w) u)) (K := 0) (a := 0)
    (e := 8 * ‖v‖ ^ 2 * exp (8 * ‖w‖)) (T := 1) le_rfl le_rfl (by positivity)
    (fun t => ((hasDerivAt_log_ZK (w + v) u t).add (hasDerivAt_log_ZK (w - v) u t)).sub ((hasDerivAt_log_ZK w u t).const_mul 2))
    (by simp [two_mul]) (fun t ht => by
      have p1 := kick1 w v u ⟨ht.1, ht.2.le⟩
      have p2 := kick1 w (-v) u ⟨ht.1, ht.2.le⟩
      have p3 := kick2 w v u ⟨ht.1, ht.2.le⟩
      rw [← sub_eq_add_neg, norm_neg] at p2
      generalize KK (t • (w + v)) u = n₁ at p1 p3 ⊢
      generalize KK (t • (w - v)) u = n₂ at p2 p3 ⊢
      generalize KK (t • w) u = n₀ at p1 p2 p3 ⊢
      have e : ⟪(n₁ : E), w + v⟫ + ⟪(n₂ : E), w - v⟫ - 2 * ⟪(n₀ : E), w⟫ =
          ⟪(n₁ : E) + n₂ - (2 : ℝ) • (n₀ : E), w⟫ + (⟪(n₁ : E) - n₀, v⟫ - ⟪(n₂ : E) - n₀, v⟫) := by
        simp only [inner_add_right, inner_sub_right, inner_sub_left, inner_add_left, real_inner_smul_left]; ring
      rw [e, Real.norm_eq_abs, zero_mul, zero_add]
      have w0 := norm_nonneg w
      have v0 := norm_nonneg v
      have y3 := one_add_exp (a := ‖w‖) 7
      rw [show (7 : ℝ) + 1 = 8 by norm_num] at y3
      have y4 : exp (2 * ‖w‖) ≤ exp (7 * ‖w‖) := exp_le_exp.mpr (by linarith)
      calc _ ≤ 8 * ‖v‖ ^ 2 * exp (7 * ‖w‖) * ‖w‖ + (2 * ‖v‖ * exp (2 * ‖w‖) * ‖v‖ + 2 * ‖v‖ * exp (2 * ‖w‖) * ‖v‖) :=
            (abs_add_le _ _).trans (add_le_add ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right p3 w0)) ((abs_sub _ _).trans
              (add_le_add ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right p1 v0))
                ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right p2 v0)))))
        _ = 8 * ‖v‖ ^ 2 * exp (7 * ‖w‖) * ‖w‖ + 4 * ‖v‖ ^ 2 * exp (2 * ‖w‖) := by ring
        _ ≤ 8 * ‖v‖ ^ 2 * exp (7 * ‖w‖) * ‖w‖ + 8 * ‖v‖ ^ 2 * exp (7 * ‖w‖) := by gcongr; norm_num
        _ = 8 * ‖v‖ ^ 2 * ((1 + ‖w‖) * exp (7 * ‖w‖)) := by ring
        _ ≤ _ := by gcongr) (t := 1) ⟨zero_le_one, le_rfl⟩
  simpa using h

/-- The energy error of one DKD step on the Gaussian. -/
theorem e1_L0 (t : ℝ) (z : Phase E) (b : E) : e1 (L0 : E → ℝ) t z b =
    t / 2 * (⟪z.1 + (t / 2) • (z.2 : E), (KK (t • b) z.2 : E)⟫ + ⟪z.1 + (t / 2) • (z.2 : E), (z.2 : E)⟫) + (cod E : ℝ) * log (ZK (t • b) z.2) := by
  obtain ⟨y, hy⟩ : ∃ y, y = z.1 + (t / 2) • (z.2 : E) := ⟨_, rfl⟩
  have hx : z.1 = y - (t / 2) • (z.2 : E) := by rw [hy]; abel
  have h1 : ‖y + (t / 2) • (KK (t • b) z.2 : E)‖ ^ 2 = ‖y‖ ^ 2 + t * ⟪y, (KK (t • b) z.2 : E)⟫ + t ^ 2 / 4 := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, norm_dir, mul_one, Real.norm_eq_abs, sq_abs]; ring
  have h2 : ‖z.1‖ ^ 2 = ‖y‖ ^ 2 - t * ⟪y, (z.2 : E)⟫ + t ^ 2 / 4 := by
    rw [hx, norm_sub_sq_real, real_inner_smul_right, norm_smul, norm_dir, mul_one, Real.norm_eq_abs, sq_abs]; ring
  rw [e1, L0, L0, ← hy, h1, h2]; ring

/-- First differences of the energy error in the kick field. -/
theorem e1_one {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (z : Phase E) {b b₁ w v : E} (hw : t • b = w) (h₁ : t • b₁ = w + v) :
    |e1 (L0 : E → ℝ) t z b₁ - e1 L0 t z b| ≤ (‖z.1‖ + 1 + 2 * (cod E : ℝ)) * ‖v‖ * exp (3 * ‖w‖) := by
  rw [e1_L0, e1_L0, hw, h₁]
  have k := kick1 w v z.2 (t := 1) ⟨zero_le_one, le_rfl⟩
  rw [one_smul, one_smul] at k
  have l := lk1 w v z.2
  have ny : ‖z.1 + (t / 2) • (z.2 : E)‖ ≤ ‖z.1‖ + 1 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_dir, mul_one, Real.norm_of_nonneg (by linarith)]; linarith
  generalize z.1 + (t / 2) • (z.2 : E) = y at ny ⊢
  have e : t / 2 * (⟪y, (KK (w + v) z.2 : E)⟫ + ⟪y, (z.2 : E)⟫) + (cod E : ℝ) * log (ZK (w + v) z.2) -
      (t / 2 * (⟪y, (KK w z.2 : E)⟫ + ⟪y, (z.2 : E)⟫) + (cod E : ℝ) * log (ZK w z.2)) =
      t / 2 * ⟪y, (KK (w + v) z.2 : E) - KK w z.2⟫ + (cod E : ℝ) * (log (ZK (w + v) z.2) - log (ZK w z.2)) := by rw [inner_sub_right]; ring
  rw [e]
  have w0 := norm_nonneg w
  have v0 := norm_nonneg v
  have y4 : exp (2 * ‖w‖) ≤ exp (3 * ‖w‖) := exp_le_exp.mpr (by linarith)
  have p1 : |t / 2 * ⟪y, (KK (w + v) z.2 : E) - KK w z.2⟫| ≤ 1 / 2 * ((‖z.1‖ + 1) * (2 * ‖v‖ * exp (3 * ‖w‖))) := by
    rw [abs_mul, abs_of_nonneg (by linarith)]
    exact mul_le_mul (by linarith) ((abs_real_inner_le_norm _ _).trans (mul_le_mul ny (k.trans (by gcongr)) (norm_nonneg _) (by positivity)))
      (abs_nonneg _) (by norm_num)
  have p2 : |(cod E : ℝ) * (log (ZK (w + v) z.2) - log (ZK w z.2))| ≤ (cod E : ℝ) * (2 * ‖v‖ * exp (3 * ‖w‖)) := by
    rw [abs_mul, Nat.abs_cast]; exact mul_le_mul_of_nonneg_left l (Nat.cast_nonneg _)
  refine (abs_add_le _ _).trans ((add_le_add p1 p2).trans (le_of_eq (by ring)))

/-- Second differences of the energy error in the kick field. -/
theorem e1_two {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (z : Phase E) {b b₁ b₂ w v : E} (hw : t • b = w) (h₁ : t • b₁ = w + v) (h₂ : t • b₂ = w - v) :
    |e1 (L0 : E → ℝ) t z b₁ + e1 L0 t z b₂ - 2 * e1 L0 t z b| ≤ 8 * (‖z.1‖ + 1 + (cod E : ℝ)) * ‖v‖ ^ 2 * exp (8 * ‖w‖) := by
  rw [e1_L0, e1_L0, e1_L0, hw, h₁, h₂]
  have k := kick2 w v z.2 (t := 1) ⟨zero_le_one, le_rfl⟩
  rw [one_smul, one_smul, one_smul] at k
  have l := lk2 w v z.2
  have ny : ‖z.1 + (t / 2) • (z.2 : E)‖ ≤ ‖z.1‖ + 1 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_dir, mul_one, Real.norm_of_nonneg (by linarith)]; linarith
  generalize z.1 + (t / 2) • (z.2 : E) = y at ny ⊢
  have e : t / 2 * (⟪y, (KK (w + v) z.2 : E)⟫ + ⟪y, (z.2 : E)⟫) + (cod E : ℝ) * log (ZK (w + v) z.2) +
      (t / 2 * (⟪y, (KK (w - v) z.2 : E)⟫ + ⟪y, (z.2 : E)⟫) + (cod E : ℝ) * log (ZK (w - v) z.2)) -
      2 * (t / 2 * (⟪y, (KK w z.2 : E)⟫ + ⟪y, (z.2 : E)⟫) + (cod E : ℝ) * log (ZK w z.2)) =
      t / 2 * ⟪y, (KK (w + v) z.2 : E) + KK (w - v) z.2 - (2 : ℝ) • (KK w z.2 : E)⟫ +
        (cod E : ℝ) * (log (ZK (w + v) z.2) + log (ZK (w - v) z.2) - 2 * log (ZK w z.2)) := by
    rw [inner_sub_right, inner_add_right, real_inner_smul_right]; ring
  rw [e]
  have w0 := norm_nonneg w
  have y4 : exp (7 * ‖w‖) ≤ exp (8 * ‖w‖) := exp_le_exp.mpr (by linarith)
  have p1 : |t / 2 * ⟪y, (KK (w + v) z.2 : E) + KK (w - v) z.2 - (2 : ℝ) • (KK w z.2 : E)⟫| ≤
      1 * ((‖z.1‖ + 1) * (8 * ‖v‖ ^ 2 * exp (8 * ‖w‖))) := by
    rw [abs_mul, abs_of_nonneg (by linarith)]
    exact mul_le_mul (by linarith) ((abs_real_inner_le_norm _ _).trans (mul_le_mul ny (k.trans (by gcongr)) (norm_nonneg _) (by positivity)))
      (abs_nonneg _) (by norm_num)
  have p2 : |(cod E : ℝ) * (log (ZK (w + v) z.2) + log (ZK (w - v) z.2) - 2 * log (ZK w z.2))| ≤ (cod E : ℝ) * (8 * ‖v‖ ^ 2 * exp (8 * ‖w‖)) := by
    rw [abs_mul, Nat.abs_cast]; exact mul_le_mul_of_nonneg_left l (Nat.cast_nonneg _)
  refine (abs_add_le _ _).trans ((add_le_add p1 p2).trans (le_of_eq (by ring)))

end kick

/-! ### Second differences of the flow -/

section flow
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem field_sd {c ϱ : ℝ} (c0 : 0 ≤ c) (c1 : c ≤ 1) {x x₁ x₂ u u₁ u₂ : E} (hu : ‖u‖ = 1) (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (hx : ‖x‖ ≤ ϱ) :
    ‖FlowMap.field (pull c) (x₁, u₁) + FlowMap.field (pull c) (x₂, u₂) - (2 : ℝ) • FlowMap.field (pull c) (x, u)‖ ≤
      (2 + 2 * ϱ) * ‖((x₁, u₁) : E × E) + (x₂, u₂) - (2 : ℝ) • (x, u)‖ +
        (2 + ϱ) * (‖((x₁, u₁) : E × E) - (x, u)‖ ^ 2 + ‖((x₂, u₂) : E × E) - (x, u)‖ ^ 2) := by
  have ϱ0 : 0 ≤ ϱ := (norm_nonneg _).trans hx
  have n1 : ‖x₁ + x₂ - (2 : ℝ) • x‖ ≤ ‖((x₁, u₁) : E × E) + (x₂, u₂) - (2 : ℝ) • (x, u)‖ :=
    norm_fst_le (((x₁, u₁) : E × E) + (x₂, u₂) - (2 : ℝ) • (x, u))
  have n2 : ‖u₁ + u₂ - (2 : ℝ) • u‖ ≤ ‖((x₁, u₁) : E × E) + (x₂, u₂) - (2 : ℝ) • (x, u)‖ :=
    norm_snd_le (((x₁, u₁) : E × E) + (x₂, u₂) - (2 : ℝ) • (x, u))
  have a1 : ‖x₁ - x‖ ≤ ‖((x₁, u₁) : E × E) - (x, u)‖ := norm_fst_le (((x₁, u₁) : E × E) - (x, u))
  have a2 : ‖u₁ - u‖ ≤ ‖((x₁, u₁) : E × E) - (x, u)‖ := norm_snd_le (((x₁, u₁) : E × E) - (x, u))
  have b1 : ‖x₂ - x‖ ≤ ‖((x₂, u₂) : E × E) - (x, u)‖ := norm_fst_le (((x₂, u₂) : E × E) - (x, u))
  have b2 : ‖u₂ - u‖ ≤ ‖((x₂, u₂) : E × E) - (x, u)‖ := norm_snd_le (((x₂, u₂) : E × E) - (x, u))
  set N := ‖((x₁, u₁) : E × E) + (x₂, u₂) - (2 : ℝ) • (x, u)‖
  set A := ‖((x₁, u₁) : E × E) - (x, u)‖
  set B := ‖((x₂, u₂) : E × E) - (x, u)‖
  have N0 : 0 ≤ N := norm_nonneg _
  have A0 : 0 ≤ A := norm_nonneg _
  have B0 : 0 ≤ B := norm_nonneg _
  refine norm_prod_le_iff.mpr ⟨?_, ?_⟩
  · change ‖u₁ + u₂ - (2 : ℝ) • u‖ ≤ _
    have : 0 ≤ (1 + 2 * ϱ) * N + (2 + ϱ) * (A ^ 2 + B ^ 2) := by positivity
    linarith
  · change ‖tang (pull c x₁) u₁ + tang (pull c x₂) u₂ - (2 : ℝ) • tang (pull c x) u‖ ≤ _
    have quad : ∀ {x' u' : E} {Q : ℝ}, ‖u'‖ = 1 → ‖x' - x‖ ≤ Q → ‖u' - u‖ ≤ Q →
        ‖⟪u' - u, x' - x⟫ • u' + (⟪u, x' - x⟫ + ⟪u' - u, x⟫) • (u' - u)‖ ≤ (2 + ϱ) * Q ^ 2 := fun {x' u' Q} h h1 h2 => by
      have Q0 : 0 ≤ Q := (norm_nonneg _).trans h1
      have p1 : ‖⟪u' - u, x' - x⟫ • u'‖ ≤ Q * Q := by
        rw [norm_smul, h, mul_one]; exact (abs_real_inner_le_norm _ _).trans (mul_le_mul h2 h1 (norm_nonneg _) Q0)
      have p2 : |⟪u, x' - x⟫| ≤ Q := by
        have := abs_real_inner_le_norm u (x' - x); rw [hu, one_mul] at this; exact this.trans h1
      have p3 : |⟪u' - u, x⟫| ≤ Q * ϱ := (abs_real_inner_le_norm _ _).trans (mul_le_mul h2 hx (norm_nonneg _) Q0)
      have p4 : ‖(⟪u, x' - x⟫ + ⟪u' - u, x⟫) • (u' - u)‖ ≤ (Q + Q * ϱ) * Q := by
        rw [norm_smul]; exact mul_le_mul ((abs_add_le _ _).trans (add_le_add p2 p3)) h2 (norm_nonneg _) (by positivity)
      calc _ ≤ Q * Q + (Q + Q * ϱ) * Q := (norm_add_le _ _).trans (add_le_add p1 p4)
        _ = _ := by ring
    have e : tang (pull c x₁) u₁ + tang (pull c x₂) u₂ - (2 : ℝ) • tang (pull c x) u =
        c • (-(x₁ + x₂ - (2 : ℝ) • x) + ((⟪u, x₁ + x₂ - (2 : ℝ) • x⟫ • u + ⟪u₁ + u₂ - (2 : ℝ) • u, x⟫ • u) + ⟪u, x⟫ • (u₁ + u₂ - (2 : ℝ) • u)) +
          ((⟪u₁ - u, x₁ - x⟫ • u₁ + (⟪u, x₁ - x⟫ + ⟪u₁ - u, x⟫) • (u₁ - u)) +
            (⟪u₂ - u, x₂ - x⟫ • u₂ + (⟪u, x₂ - x⟫ + ⟪u₂ - u, x⟫) • (u₂ - u)))) := by
      simp only [tang, pull, real_inner_smul_right, real_inner_smul_left, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right]
      module
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_nonneg c0]
    have q1 := quad hu₁ a1 a2
    have q2 := quad hu₂ b1 b2
    have l1 : ‖⟪u, x₁ + x₂ - (2 : ℝ) • x⟫ • u‖ ≤ N := by
      rw [norm_smul, hu, mul_one]
      have := abs_real_inner_le_norm u (x₁ + x₂ - (2 : ℝ) • x); rw [hu, one_mul] at this; exact this.trans n1
    have l2 : ‖⟪u₁ + u₂ - (2 : ℝ) • u, x⟫ • u‖ ≤ N * ϱ := by
      rw [norm_smul, hu, mul_one]; exact (abs_real_inner_le_norm _ _).trans (mul_le_mul n2 hx (norm_nonneg _) N0)
    have l3 : ‖⟪u, x⟫ • (u₁ + u₂ - (2 : ℝ) • u)‖ ≤ ϱ * N := by
      rw [norm_smul]
      have := abs_real_inner_le_norm u x; rw [hu, one_mul] at this
      exact mul_le_mul (this.trans hx) n2 (norm_nonneg _) ϱ0
    have l4 : ‖-(x₁ + x₂ - (2 : ℝ) • x)‖ ≤ N := by rw [norm_neg]; exact n1
    refine (mul_le_of_le_one_left (norm_nonneg _) c1).trans ?_
    refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add l4 ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add l1 l2)) l3)))) ((norm_add_le _ _).trans (add_le_add q1 q2))).trans (le_of_eq (by ring)))

variable [FiniteDimensional ℝ E]

/-- **Second differences of the Gaussian flow.** -/
theorem flow_sd {c ϱ S : ℝ} (c0 : 0 ≤ c) (c1 : c ≤ 1) {z z₁ z₂ : Phase E} (hz : ‖z.1‖ + S ≤ ϱ) {t : ℝ} (ht : t ∈ Icc 0 S) :
    ‖emb (flow (pull c) t z₁) + emb (flow (pull c) t z₂) - (2 : ℝ) • emb (flow (pull c) t z)‖ ≤
      (‖emb z₁ + emb z₂ - (2 : ℝ) • emb z‖ + (2 + ϱ) * exp ((2 + 2 * ϱ) * S) ^ 2 * (‖emb z₁ - emb z‖ ^ 2 + ‖emb z₂ - emb z‖ ^ 2) * S) *
        exp ((2 + 2 * ϱ) * S) := by
  have S0 : 0 ≤ S := ht.1.trans ht.2
  have ϱ0 : 0 ≤ ϱ := (add_nonneg (norm_nonneg _) S0).trans hz
  have r := isRay_flow (pull_lip (E := E) c)
  refine gw (f := fun t => emb (flow (pull c) t z₁) + emb (flow (pull c) t z₂) - (2 : ℝ) • emb (flow (pull c) t z)) (K := 2 + 2 * ϱ)
    (by positivity) (norm_nonneg _) (by positivity) (fun t => (((r z₁).emb t).add ((r z₂).emb t)).sub (((r z).emb t).const_smul (2 : ℝ)))
    (by simp only [flow_zero (pull_lip c)]; exact le_rfl) (fun t ht => ?_) ht
  have h1 := norm_flow_le (pull_lip c) t z
  rw [abs_of_nonneg ht.1] at h1
  refine (field_sd c0 c1 (norm_dir _) (norm_dir _) (norm_dir _) (x := (flow (pull c) t z).1) (ϱ := ϱ) (by linarith [ht.2])).trans ?_
  have d1 := pow_le_pow_left₀ (norm_nonneg _) (flow_lip c0 c1 (z := z₁) hz ⟨ht.1, ht.2.le⟩) 2
  have d2 := pow_le_pow_left₀ (norm_nonneg _) (flow_lip c0 c1 (z := z₂) hz ⟨ht.1, ht.2.le⟩) 2
  rw [mul_pow] at d1 d2
  refine add_le_add le_rfl ?_
  calc _ ≤ (2 + ϱ) * (‖emb z₁ - emb z‖ ^ 2 * exp ((2 + 2 * ϱ) * S) ^ 2 + ‖emb z₂ - emb z‖ ^ 2 * exp ((2 + 2 * ϱ) * S) ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add d1 d2) (by positivity)
    _ = _ := by ring

end flow

end RTS.CausticKick
