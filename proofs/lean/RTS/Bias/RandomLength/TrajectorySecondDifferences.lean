import RTS.Bias.RadialTargets.NoisyTrajectoryBounds
import RTS.Bias.RandomLength.RefreshAsReversal

/-!
# Second differences of trajectories (paper: `prop:random-length`)

For three points `z₀, z₁, z₂` of phase space and `λ ≥ 0` the second difference is `z₂ - z₀ - λ (z₁ - z₀)`. The number `Ph` is the size of the second difference of the points
plus `|z₂ - z₀|² + λ |z₁ - z₀|²`.

* `kick_dd`: the second difference of a kick, by Grönwall's inequality along the rotation of the velocity.
* `run_dd`: a trajectory increases `Ph` at most by the factor `exp(12 X)`, where `X` is the exponent of its Lipschitz constant. The bound contains the number of steps only through `X`, and it
  passes to limits of trajectories.
* `tw_dd`: the perturbed reversal `u ↦ nrm(-u + δ v)` increases `Ph` at most by a fixed factor.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace RTS.ZigSec

open Sampler FlowMap FlowSteps AvgKick BiasPath NoisyStep ZigRev

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The second difference of three points with the weight `λ`. -/
def dd (lm : ℝ) (a b c : V) : V := (c - a) - lm • (b - a)

theorem dd_smul (lm s : ℝ) (a b c : V) : dd lm (s • a) (s • b) (s • c) = s • dd lm a b c := by simp only [dd]; module

theorem dd_add (lm : ℝ) (a b c a' b' c' : V) : dd lm (a + a') (b + b') (c + c') = dd lm a b c + dd lm a' b' c' := by simp only [dd]; module

theorem dd_le {lm : ℝ} (l0 : 0 ≤ lm) (a b c : V) : ‖dd lm a b c‖ ≤ ‖c - a‖ + lm * ‖b - a‖ := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg l0]

/-- Second differences of a function with a bounded Lipschitz derivative on a convex set. -/
theorem fun_dd {F : V → W} {F' : V → V →L[ℝ] W} {s : Set V} (cs : Convex ℝ s) {C : ℝ} (hF : ∀ y ∈ s, HasFDerivAt F (F' y) y) (b1 : ∀ y ∈ s, ‖F' y‖ ≤ C)
    (b2 : ∀ y ∈ s, ∀ y' ∈ s, ‖F' y - F' y'‖ ≤ C * ‖y - y'‖) {lm : ℝ} (l0 : 0 ≤ lm) {y₀ y₁ y₂ : V} (h0 : y₀ ∈ s) (h1 : y₁ ∈ s) (h2 : y₂ ∈ s) :
    ‖dd lm (F y₀) (F y₁) (F y₂)‖ ≤ C * (‖dd lm y₀ y₁ y₂‖ + (‖y₂ - y₀‖ ^ 2 + lm * ‖y₁ - y₀‖ ^ 2)) := by
  have C0 : 0 ≤ C := (norm_nonneg _).trans (b1 y₀ h0)
  have tay : ∀ y ∈ s, ‖F y - F y₀ - F' y₀ (y - y₀)‖ ≤ C * ‖y - y₀‖ ^ 2 := fun y hy => by
    have ss : segment ℝ y₀ y ⊆ s := cs.segment_subset h0 hy
    have r := (convex_segment (𝕜 := ℝ) y₀ y).norm_image_sub_le_of_norm_hasFDerivWithin_le' (f := F) (f' := F') (φ := F' y₀) (C := C * ‖y - y₀‖)
      (fun z hz => (hF z (ss hz)).hasFDerivWithinAt) (fun z hz => (b2 z (ss hz) y₀ h0).trans (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hz) C0))
      (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
    calc _ ≤ C * ‖y - y₀‖ * ‖y - y₀‖ := r
      _ = _ := by ring
  have e : dd lm (F y₀) (F y₁) (F y₂) = F' y₀ (dd lm y₀ y₁ y₂) + (F y₂ - F y₀ - F' y₀ (y₂ - y₀)) - lm • (F y₁ - F y₀ - F' y₀ (y₁ - y₀)) := by
    simp only [dd, map_sub, map_smul]; module
  rw [e]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  rw [norm_smul, Real.norm_of_nonneg l0]
  have t1 := (F' y₀).le_of_opNorm_le (b1 y₀ h0) (dd lm y₀ y₁ y₂)
  have t2 := mul_le_mul_of_nonneg_left (tay y₁ h1) l0
  linarith [tay y₂ h2]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### One kick -/

/-- Second differences of the field of the velocity. -/
theorem tang_dd {lm : ℝ} (l0 : 0 ≤ lm) (w₀ w₁ w₂ : E) (k₀ k₁ k₂ : Dir E) :
    ‖dd lm (tang w₀ (k₀ : E)) (tang w₁ k₁) (tang w₂ k₂)‖ ≤ 2 * ‖w₀‖ * ‖dd lm (k₀ : E) k₁ k₂‖ + (‖dd lm w₀ w₁ w₂‖ +
      ((2 * (‖(k₂ : E) - k₀‖ * ‖w₂ - w₀‖) + ‖w₀‖ * ‖(k₂ : E) - k₀‖ ^ 2) + lm * (2 * (‖(k₁ : E) - k₀‖ * ‖w₁ - w₀‖) + ‖w₀‖ * ‖(k₁ : E) - k₀‖ ^ 2))) := by
  obtain ⟨Rm, hR⟩ : ∃ Rm : E → Dir E → E, Rm = fun (w : E) (k : Dir E) => ⟪(k : E) - k₀, w - w₀⟫ • (k : E) + ⟪(k : E) - k₀, w₀⟫ • ((k : E) - k₀) + ⟪(k₀ : E), w - w₀⟫ • ((k : E) - k₀) := ⟨_, rfl⟩
  have rb : ∀ w k, ‖Rm w k‖ ≤ 2 * (‖(k : E) - k₀‖ * ‖w - w₀‖) + ‖w₀‖ * ‖(k : E) - k₀‖ ^ 2 := fun w k => by
    rw [hR]
    refine norm_add₃_le.trans ?_
    rw [norm_smul, norm_smul, norm_smul, norm_dir, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, mul_one]
    have h1 := abs_real_inner_le_norm ((k : E) - k₀) (w - w₀)
    have h2 := mul_le_mul_of_nonneg_right (abs_real_inner_le_norm ((k : E) - k₀) w₀) (norm_nonneg ((k : E) - k₀))
    have h3 := mul_le_mul_of_nonneg_right (abs_real_inner_le_norm (k₀ : E) (w - w₀)) (norm_nonneg ((k : E) - k₀))
    rw [norm_dir, one_mul] at h3
    linarith
  have e : dd lm (tang w₀ (k₀ : E)) (tang w₁ k₁) (tang w₂ k₂) = tang (dd lm w₀ w₁ w₂) (k₀ : E) - (⟪dd lm (k₀ : E) k₁ k₂, w₀⟫ • (k₀ : E) + ⟪(k₀ : E), w₀⟫ • dd lm (k₀ : E) k₁ k₂)
      - Rm w₂ k₂ + lm • Rm w₁ k₁ := by
    rw [hR]
    simp only [dd, tang, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    module
  rw [e]
  have n1 := norm_tang_le (dd lm w₀ w₁ w₂) (norm_dir k₀)
  have n2 : ‖⟪dd lm (k₀ : E) k₁ k₂, w₀⟫ • (k₀ : E) + ⟪(k₀ : E), w₀⟫ • dd lm (k₀ : E) k₁ k₂‖ ≤ 2 * ‖w₀‖ * ‖dd lm (k₀ : E) k₁ k₂‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, norm_dir, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 := abs_real_inner_le_norm (dd lm (k₀ : E) k₁ k₂) w₀
    have h2 := mul_le_mul_of_nonneg_right (abs_real_inner_le_norm (k₀ : E) w₀) (norm_nonneg (dd lm (k₀ : E) k₁ k₂))
    rw [norm_dir, one_mul] at h2
    linarith
  refine (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl).trans ?_)
  rw [norm_smul lm, Real.norm_of_nonneg l0]
  have := mul_le_mul_of_nonneg_left (rb w₁ k₁) l0
  linarith [rb w₂ k₂]

/-- Grönwall's bound at time one. -/
theorem gb_le {δ K ε : ℝ} (K0 : 0 ≤ K) (ε0 : 0 ≤ ε) : gronwallBound δ K ε 1 ≤ exp K * (δ + ε) := by
  rcases K0.eq_or_lt with rfl | hK
  · simp [gronwallBound_K0]
  rw [gronwallBound_of_K_ne_0 hK.ne']
  simp only [mul_one]
  have h2 : (exp K - 1) / K ≤ exp K := by
    rw [div_le_iff₀ hK]
    have h3 := add_one_le_exp (-K)
    have h4 : exp K * exp (-K) = 1 := by rw [← exp_add]; simp
    have := mul_le_mul_of_nonneg_left h3 (exp_pos K).le
    linarith
  have h5 := mul_le_mul_of_nonneg_left h2 ε0
  have e : ε / K * (exp K - 1) = ε * ((exp K - 1) / K) := by ring
  rw [e]; linarith

/-- **Second differences of a kick.** -/
theorem kick_dd [FiniteDimensional ℝ E] {lm : ℝ} (l0 : 0 ≤ lm) {G : ℝ} (G0 : 0 ≤ G) (w₀ w₁ w₂ : E) (u₀ u₁ u₂ : Dir E) {D d₁ d₂ : ℝ} (D0 : 0 ≤ D)
    (h0 : ‖w₀‖ ≤ G) {x₁ x₂ : ℝ} (x10 : 0 ≤ x₁) (x20 : 0 ≤ x₂) (h1 : ‖w₁ - w₀‖ ≤ G * x₁) (h2 : ‖w₂ - w₀‖ ≤ G * x₂) (hd1 : x₁ + ‖(u₁ : E) - u₀‖ ≤ d₁)
    (hd2 : x₂ + ‖(u₂ : E) - u₀‖ ≤ d₂) (h3 : ‖dd lm w₀ w₁ w₂‖ ≤ G * (D + (x₂ ^ 2 + lm * x₁ ^ 2))) :
    ‖dd lm (KK w₀ u₀ : E) (KK w₁ u₁) (KK w₂ u₂)‖ ≤ exp (2 * G) * ‖dd lm (u₀ : E) u₁ u₂‖ + 4 * G * exp (8 * G) * (D + (d₂ ^ 2 + lm * d₁ ^ 2)) := by
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = d₂ ^ 2 + lm * d₁ ^ 2 := ⟨_, rfl⟩
  have d10 : 0 ≤ d₁ := by linarith [norm_nonneg ((u₁ : E) - u₀)]
  have d20 : 0 ≤ d₂ := by linarith [norm_nonneg ((u₂ : E) - u₀)]
  have Q0 : 0 ≤ Q := by rw [hQ]; positivity
  have xd1 : x₁ ≤ d₁ := by linarith [norm_nonneg ((u₁ : E) - u₀)]
  have xd2 : x₂ ≤ d₂ := by linarith [norm_nonneg ((u₂ : E) - u₀)]
  have e3 : 1 ≤ exp (3 * G) := one_le_exp (by linarith)
  have e36 : exp (3 * G) ^ 2 = exp (6 * G) := by rw [← exp_nat_mul]; congr 1; push_cast; ring
  have e6 : 1 ≤ exp (6 * G) := one_le_exp (by linarith)
  have e36' : exp (3 * G) ≤ exp (6 * G) := exp_le_exp.mpr (by linarith)
  let f : ℝ → E := fun t => dd lm (KK (t • w₀) u₀ : E) (KK (t • w₁) u₁) (KK (t • w₂) u₂)
  have df : ∀ t, HasDerivAt f (dd lm (tang w₀ (KK (t • w₀) u₀ : E)) (tang w₁ (KK (t • w₁) u₁)) (tang w₂ (KK (t • w₂) u₂))) t := fun t =>
    ((hasDerivAt_KK w₂ u₂ t).sub (hasDerivAt_KK w₀ u₀ t)).sub (((hasDerivAt_KK w₁ u₁ t).sub (hasDerivAt_KK w₀ u₀ t)).const_smul lm)
  have f0 : f 0 = dd lm (u₀ : E) u₁ u₂ := by simp [f, KK_zero]
  have f1 : f 1 = dd lm (KK w₀ u₀ : E) (KK w₁ u₁) (KK w₂ u₂) := by simp [f]
  -- first differences along the kick
  have fd : ∀ (w : E) (u : Dir E) (x d t : ℝ), 0 ≤ x → ‖w - w₀‖ ≤ G * x → x + ‖(u : E) - u₀‖ ≤ d → t ∈ Ico (0 : ℝ) 1 → ‖(KK (t • w) u : E) - KK (t • w₀) u₀‖ ≤ exp (3 * G) * d :=
    fun w u x d t x0 hw hd ht => by
    have k := KK_dev (t • w₀) (t • w) u₀ u
    have n0 : ‖t • w₀‖ ≤ G := by
      rw [norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2.le).trans h0
    have n1 : ‖t • w₀ - t • w‖ ≤ G * x := by
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg ht.1, norm_sub_rev]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2.le).trans hw
    have n2 : ‖(KK (t • w₀) u₀ : E) - KK (t • w) u‖ ≤ exp (2 * ‖t • w₀‖) * (‖(u₀ : E) - u‖ + ‖t • w₀ - t • w‖) := by
      have := norm_add_le (((KK (t • w₀) u₀ : E) - KK (t • w) u) - ((u₀ : E) - u)) ((u₀ : E) - u)
      rw [sub_add_cancel] at this
      linarith
    rw [norm_sub_rev]
    refine n2.trans ?_
    have e2 : exp (2 * ‖t • w₀‖) ≤ exp (2 * G) := exp_le_exp.mpr (by linarith)
    have e1 : exp (3 * G) = exp (2 * G) * exp G := by rw [← exp_add]; congr 1; ring
    have g1 : 1 ≤ exp G := one_le_exp G0
    have g2 : G ≤ exp G := by linarith [add_one_le_exp G]
    have s1 : ‖(u₀ : E) - u‖ + ‖t • w₀ - t • w‖ ≤ exp G * d := by
      rw [norm_sub_rev (u₀ : E)]
      have a1 : ‖(u : E) - u₀‖ ≤ exp G * ‖(u : E) - u₀‖ := le_mul_of_one_le_left (norm_nonneg _) g1
      have a2 : G * x ≤ exp G * x := mul_le_mul_of_nonneg_right g2 x0
      have a3 := mul_le_mul_of_nonneg_left hd (exp_pos G).le
      linarith
    rw [e1, mul_assoc]
    exact mul_le_mul e2 s1 (by positivity) (exp_pos _).le
  have one : ∀ (w : E) (k : Dir E) (k₀ : Dir E) (x d : ℝ), 0 ≤ x → x ≤ d → ‖w - w₀‖ ≤ G * x → ‖(k : E) - k₀‖ ≤ exp (3 * G) * d →
      2 * (‖(k : E) - k₀‖ * ‖w - w₀‖) + ‖w₀‖ * ‖(k : E) - k₀‖ ^ 2 ≤ 3 * G * exp (6 * G) * d ^ 2 := fun w k k₀ x d x0 xd hw hk => by
    have d0 : 0 ≤ d := x0.trans xd
    have a1 : ‖(k : E) - k₀‖ * ‖w - w₀‖ ≤ exp (6 * G) * d * (G * d) :=
      mul_le_mul (hk.trans (mul_le_mul_of_nonneg_right e36' d0)) (hw.trans (mul_le_mul_of_nonneg_left xd G0)) (norm_nonneg _) (by positivity)
    have a2 : ‖w₀‖ * ‖(k : E) - k₀‖ ^ 2 ≤ G * (exp (6 * G) * d ^ 2) := by
      refine mul_le_mul h0 ?_ (by positivity) G0
      have := pow_le_pow_left₀ (norm_nonneg _) hk 2
      rwa [mul_pow, e36] at this
    calc _ ≤ 2 * (exp (6 * G) * d * (G * d)) + G * (exp (6 * G) * d ^ 2) := by linarith
      _ = _ := by ring
  have bd : ∀ t ∈ Ico (0 : ℝ) 1, ‖dd lm (tang w₀ (KK (t • w₀) u₀ : E)) (tang w₁ (KK (t • w₁) u₁)) (tang w₂ (KK (t • w₂) u₂))‖ ≤ 2 * G * ‖f t‖ + 4 * G * exp (6 * G) * (D + Q) :=
    fun t ht => by
    refine (tang_dd l0 w₀ w₁ w₂ _ _ _).trans ?_
    have a1 := one w₁ (KK (t • w₁) u₁) (KK (t • w₀) u₀) x₁ d₁ x10 xd1 h1 (fd w₁ u₁ x₁ d₁ t x10 h1 hd1 ht)
    have a2 := one w₂ (KK (t • w₂) u₂) (KK (t • w₀) u₀) x₂ d₂ x20 xd2 h2 (fd w₂ u₂ x₂ d₂ t x20 h2 hd2 ht)
    have a3 := mul_le_mul_of_nonneg_left a1 l0
    have a4 : 2 * ‖w₀‖ * ‖f t‖ ≤ 2 * G * ‖f t‖ := by gcongr
    have a5 : ‖dd lm w₀ w₁ w₂‖ ≤ G * exp (6 * G) * (D + Q) := by
      refine h3.trans ?_
      have b1 : x₂ ^ 2 + lm * x₁ ^ 2 ≤ Q := by rw [hQ]; gcongr
      calc G * (D + (x₂ ^ 2 + lm * x₁ ^ 2)) ≤ G * (D + Q) := by gcongr
        _ ≤ G * (exp (6 * G) * (D + Q)) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) e6) G0
        _ = _ := by ring
    have a6 : 3 * G * exp (6 * G) * Q ≤ 3 * G * exp (6 * G) * (D + Q) := by gcongr; linarith
    have a7 : 3 * G * exp (6 * G) * d₂ ^ 2 + lm * (3 * G * exp (6 * G) * d₁ ^ 2) = 3 * G * exp (6 * G) * Q := by rw [hQ]; ring
    change 2 * ‖w₀‖ * ‖f t‖ + _ ≤ _
    linarith
  have g := norm_le_gronwallBound_of_norm_deriv_right_le (f := f) (δ := ‖dd lm (u₀ : E) u₁ u₂‖) (K := 2 * G) (ε := 4 * G * exp (6 * G) * (D + Q)) (a := 0) (b := 1)
    (fun t _ => (df t).continuousAt.continuousWithinAt) (fun t _ => (df t).hasDerivWithinAt) (by rw [f0]) (fun t ht => bd t ht) 1 (right_mem_Icc.mpr zero_le_one)
  rw [f1, sub_zero] at g
  refine g.trans ((gb_le (by positivity) (by positivity)).trans (le_of_eq ?_))
  have e8 : exp (8 * G) = exp (2 * G) * exp (6 * G) := by rw [← exp_add]; congr 1; ring
  rw [e8, ← hQ]; ring

/-! ### Trajectories -/

/-- The size of the second difference of three points of phase space, plus the squares of the first differences. -/
noncomputable def Ph (lm : ℝ) (z₀ z₁ z₂ : Phase E) : ℝ :=
  ‖dd lm z₀.1 z₁.1 z₂.1‖ + ‖dd lm (z₀.2 : E) z₁.2 z₂.2‖ + ((‖z₂.1 - z₀.1‖ + ‖(z₂.2 : E) - z₀.2‖) ^ 2 + lm * (‖z₁.1 - z₀.1‖ + ‖(z₁.2 : E) - z₀.2‖) ^ 2)

theorem Ph_nonneg {lm : ℝ} (l0 : 0 ≤ lm) (z₀ z₁ z₂ : Phase E) : 0 ≤ Ph lm z₀ z₁ z₂ := by unfold Ph; positivity

/-- A drift. -/
theorem drift_Ph {lm : ℝ} (l0 : 0 ≤ lm) (a : ℝ) (z₀ z₁ z₂ : Phase E) :
    Ph lm (z₀.1 + a • (z₀.2 : E), z₀.2) (z₁.1 + a • (z₁.2 : E), z₁.2) (z₂.1 + a • (z₂.2 : E), z₂.2) ≤ exp (2 * |a|) * Ph lm z₀ z₁ z₂ := by
  have a0 := abs_nonneg a
  have e1 : 1 + |a| ≤ exp |a| := by linarith [add_one_le_exp |a|]
  have e2 : exp (2 * |a|) = exp |a| ^ 2 := by rw [← exp_nat_mul]; norm_num
  have e3 : (1 + |a|) ^ 2 ≤ exp (2 * |a|) := by rw [e2]; exact pow_le_pow_left₀ (by positivity) e1 2
  have n1 : ∀ z z' : Phase E, ‖z.1 + a • (z.2 : E) - (z'.1 + a • (z'.2 : E))‖ + ‖(z.2 : E) - z'.2‖ ≤ (1 + |a|) * (‖z.1 - z'.1‖ + ‖(z.2 : E) - z'.2‖) := fun z z' => by
    have : z.1 + a • (z.2 : E) - (z'.1 + a • (z'.2 : E)) = (z.1 - z'.1) + a • ((z.2 : E) - z'.2) := by module
    rw [this]
    have h := norm_add_le (z.1 - z'.1) (a • ((z.2 : E) - z'.2))
    rw [norm_smul, Real.norm_eq_abs] at h
    have := mul_nonneg a0 (norm_nonneg (z.1 - z'.1))
    linarith
  have n2 : ∀ z z' : Phase E, (‖z.1 + a • (z.2 : E) - (z'.1 + a • (z'.2 : E))‖ + ‖(z.2 : E) - z'.2‖) ^ 2 ≤ exp (2 * |a|) * (‖z.1 - z'.1‖ + ‖(z.2 : E) - z'.2‖) ^ 2 := fun z z' => by
    refine (pow_le_pow_left₀ (by positivity) (n1 z z') 2).trans ?_
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right e3 (by positivity)
  have n3 : ‖dd lm (z₀.1 + a • (z₀.2 : E)) (z₁.1 + a • (z₁.2 : E)) (z₂.1 + a • (z₂.2 : E))‖ ≤ ‖dd lm z₀.1 z₁.1 z₂.1‖ + |a| * ‖dd lm (z₀.2 : E) z₁.2 z₂.2‖ := by
    rw [dd_add, dd_smul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
  have e4 : 1 + |a| ≤ exp (2 * |a|) := by linarith [add_one_le_exp (2 * |a|)]
  have m1 := mul_le_mul_of_nonneg_right e4 (norm_nonneg (dd lm (z₀.2 : E) z₁.2 z₂.2))
  have m2 := mul_le_mul_of_nonneg_right (show 1 ≤ exp (2 * |a|) by linarith) (norm_nonneg (dd lm z₀.1 z₁.1 z₂.1))
  have m3 := mul_le_mul_of_nonneg_left (n2 z₁ z₀) l0
  have m4 := n2 z₂ z₀
  simp only [Ph]
  linarith

/-- A kick. -/
theorem kick_Ph [FiniteDimensional ℝ E] {lm : ℝ} (l0 : 0 ≤ lm) {G : ℝ} (G0 : 0 ≤ G) (w₀ w₁ w₂ : E) (z₀ z₁ z₂ : Phase E) (h0 : ‖w₀‖ ≤ G)
    (h1 : ‖w₁ - w₀‖ ≤ G * ‖z₁.1 - z₀.1‖) (h2 : ‖w₂ - w₀‖ ≤ G * ‖z₂.1 - z₀.1‖)
    (h3 : ‖dd lm w₀ w₁ w₂‖ ≤ G * (‖dd lm z₀.1 z₁.1 z₂.1‖ + (‖z₂.1 - z₀.1‖ ^ 2 + lm * ‖z₁.1 - z₀.1‖ ^ 2))) :
    Ph lm (z₀.1, KK w₀ z₀.2) (z₁.1, KK w₁ z₁.2) (z₂.1, KK w₂ z₂.2) ≤ exp (12 * G) * Ph lm z₀ z₁ z₂ := by
  obtain ⟨D, hD⟩ : ∃ D, D = ‖dd lm z₀.1 z₁.1 z₂.1‖ := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = ‖dd lm (z₀.2 : E) z₁.2 z₂.2‖ := ⟨_, rfl⟩
  have D0 : 0 ≤ D := by rw [hD]; positivity
  have U0 : 0 ≤ U := by rw [hU]; positivity
  have k := kick_dd l0 G0 w₀ w₁ w₂ z₀.2 z₁.2 z₂.2 (D := D) D0 h0 (norm_nonneg _) (norm_nonneg _) h1 h2 le_rfl le_rfl (by rw [hD]; exact h3)
  -- first differences
  have fd : ∀ (w : E) (z : Phase E), ‖w - w₀‖ ≤ G * ‖z.1 - z₀.1‖ → (‖z.1 - z₀.1‖ + ‖(KK w z.2 : E) - KK w₀ z₀.2‖) ^ 2 ≤ exp (6 * G) * (‖z.1 - z₀.1‖ + ‖(z.2 : E) - z₀.2‖) ^ 2 := fun w z hw => by
    have k := KK_dev w₀ w z₀.2 z.2
    have n2 := norm_add_le (((KK w₀ z₀.2 : E) - KK w z.2) - ((z₀.2 : E) - z.2)) ((z₀.2 : E) - z.2)
    rw [sub_add_cancel, norm_sub_rev] at n2
    rw [norm_sub_rev w₀ w, norm_sub_rev (z₀.2 : E) z.2] at k
    rw [norm_sub_rev (z₀.2 : E) z.2] at n2
    have x0 := norm_nonneg (z.1 - z₀.1)
    have v0 := norm_nonneg ((z.2 : E) - z₀.2)
    have e2 : exp (2 * ‖w₀‖) ≤ exp (2 * G) := exp_le_exp.mpr (by linarith)
    have a1 := mul_le_mul_of_nonneg_right e2 v0
    have a2 : exp (2 * ‖w₀‖) * ‖w - w₀‖ ≤ exp (2 * G) * (G * ‖z.1 - z₀.1‖) := mul_le_mul e2 hw (norm_nonneg _) (exp_pos _).le
    have e1 : exp (3 * G) = exp (2 * G) * exp G := by rw [← exp_add]; congr 1; ring
    have g1 := add_one_le_exp G
    have g2 : 1 ≤ exp (2 * G) := one_le_exp (by linarith)
    have a3 : 1 + exp (2 * G) * G ≤ exp (3 * G) := by rw [e1]; have := mul_le_mul_of_nonneg_left g1 (exp_pos (2 * G)).le; linarith
    have a4 : exp (2 * G) ≤ exp (3 * G) := exp_le_exp.mpr (by linarith)
    have s : ‖z.1 - z₀.1‖ + ‖(KK w z.2 : E) - KK w₀ z₀.2‖ ≤ exp (3 * G) * (‖z.1 - z₀.1‖ + ‖(z.2 : E) - z₀.2‖) := by
      have b1 := mul_le_mul_of_nonneg_right a3 x0
      have b2 := mul_le_mul_of_nonneg_right a4 v0
      linarith
    refine (pow_le_pow_left₀ (by positivity) s 2).trans (le_of_eq ?_)
    rw [mul_pow, ← exp_nat_mul]; congr 2; push_cast; ring
  have q1 := mul_le_mul_of_nonneg_left (fd w₁ z₁ h1) l0
  have q2 := fd w₂ z₂ h2
  simp only [Ph]
  rw [← hD, ← hU]
  rw [← hU] at k
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (‖z₂.1 - z₀.1‖ + ‖(z₂.2 : E) - z₀.2‖) ^ 2 + lm * (‖z₁.1 - z₀.1‖ + ‖(z₁.2 : E) - z₀.2‖) ^ 2 := ⟨_, rfl⟩
  have Q0 : 0 ≤ Q := by rw [hQ]; positivity
  rw [← hQ] at k ⊢
  have qq : (‖z₂.1 - z₀.1‖ + ‖(KK w₂ z₂.2 : E) - KK w₀ z₀.2‖) ^ 2 + lm * (‖z₁.1 - z₀.1‖ + ‖(KK w₁ z₁.2 : E) - KK w₀ z₀.2‖) ^ 2 ≤ exp (6 * G) * Q := by
    rw [hQ]; linarith
  have e4 : exp (12 * G) = exp (8 * G) * exp (4 * G) := by rw [← exp_add]; congr 1; ring
  have g4 := mul_le_mul_of_nonneg_left (add_one_le_exp (4 * G)) (exp_pos (8 * G)).le
  have g8 : 1 ≤ exp (8 * G) := one_le_exp (by linarith)
  have c1 : 1 + 4 * G * exp (8 * G) ≤ exp (12 * G) := by rw [e4]; linarith
  have c2 : exp (2 * G) ≤ exp (12 * G) := exp_le_exp.mpr (by linarith)
  have c3 : 4 * G * exp (8 * G) + exp (6 * G) ≤ exp (12 * G) := by
    have : exp (6 * G) ≤ exp (8 * G) := exp_le_exp.mpr (by linarith)
    rw [e4]; linarith
  have m1 := mul_le_mul_of_nonneg_right c1 D0
  have m2 := mul_le_mul_of_nonneg_right c2 U0
  have m3 := mul_le_mul_of_nonneg_right c3 Q0
  linarith

/-- **Second differences of a trajectory.** The bounds of the fields hold on a ball. The factor contains the number of sub-moves only through the exponent `ex`. -/
theorem run_dd [FiniteDimensional ℝ E] {B : Type*} {g : B → E → E} {G : B → ℝ} (G0 : ∀ b, 0 ≤ G b) {ρ : ℝ} (hG : ∀ b y, ‖y‖ ≤ ρ → ‖g b y‖ ≤ G b)
    (hL : ∀ b y y', ‖y‖ ≤ ρ → ‖y'‖ ≤ ρ → ‖g b y - g b y'‖ ≤ G b * ‖y - y'‖) {lm : ℝ} (l0 : 0 ≤ lm)
    (hS : ∀ b y₀ y₁ y₂, ‖y₀‖ ≤ ρ → ‖y₁‖ ≤ ρ → ‖y₂‖ ≤ ρ → ‖dd lm (g b y₀) (g b y₁) (g b y₂)‖ ≤ G b * (‖dd lm y₀ y₁ y₂‖ + (‖y₂ - y₀‖ ^ 2 + lm * ‖y₁ - y₀‖ ^ 2)))
    (T : List (Sub × B)) : ∀ z₀ z₁ z₂ : Phase E, ‖z₀.1‖ + arcs T ≤ ρ → ‖z₁.1‖ + arcs T ≤ ρ → ‖z₂.1‖ + arcs T ≤ ρ →
      Ph lm (run g T z₀) (run g T z₁) (run g T z₂) ≤ exp (12 * ex G G T) * Ph lm z₀ z₁ z₂ := by
  induction T with
  | nil => intro z₀ z₁ z₂ _ _ _; simp [run, ex]
  | cons m T ih =>
    intro z₀ z₁ z₂ h0 h1 h2
    have A0 := arcs_nonneg T
    have P0 := Ph_nonneg l0 z₀ z₁ z₂
    obtain ⟨⟨a⟩ | ⟨a⟩, b⟩ := m
    · simp only [arcs, ex] at h0 h1 h2 ⊢
      have n1 : ∀ y : Phase E, ‖y.1 + a • (y.2 : E)‖ ≤ ‖y.1‖ + |a| := fun y => by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_dir, mul_one, Real.norm_eq_abs]
      refine (ih (z₀.1 + a • (z₀.2 : E), z₀.2) (z₁.1 + a • (z₁.2 : E), z₁.2) (z₂.1 + a • (z₂.2 : E), z₂.2) (by have := n1 z₀; simp only; linarith)
        (by have := n1 z₁; simp only; linarith) (by have := n1 z₂; simp only; linarith)).trans ?_
      have d := (drift_Ph l0 a z₀ z₁ z₂).trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith [abs_nonneg a] : 2 * |a| ≤ 12 * |a|)) P0)
      calc _ ≤ exp (12 * ex G G T) * (exp (12 * |a|) * Ph lm z₀ z₁ z₂) := mul_le_mul_of_nonneg_left d (exp_pos _).le
        _ = _ := by rw [← mul_assoc, ← exp_add]; congr 2; ring
    · simp only [arcs, ex] at h0 h1 h2 ⊢
      have a0 := abs_nonneg a
      refine (ih (z₀.1, KK (a • g b z₀.1) z₀.2) (z₁.1, KK (a • g b z₁.1) z₁.2) (z₂.1, KK (a • g b z₂.1) z₂.2) h0 h1 h2).trans ?_
      have r0 : ‖z₀.1‖ ≤ ρ := by linarith
      have r1 : ‖z₁.1‖ ≤ ρ := by linarith
      have r2 : ‖z₂.1‖ ≤ ρ := by linarith
      have W0 : 0 ≤ |a| * G b := mul_nonneg a0 (G0 b)
      have sm : ∀ v : E, ∀ c : ℝ, ‖v‖ ≤ G b * c → ‖a • v‖ ≤ |a| * G b * c := fun v c hv => by
        rw [norm_smul, Real.norm_eq_abs, mul_assoc]; exact mul_le_mul_of_nonneg_left hv a0
      have d := kick_Ph l0 W0 (a • g b z₀.1) (a • g b z₁.1) (a • g b z₂.1) z₀ z₁ z₂ (by have := sm (g b z₀.1) 1 (by rw [mul_one]; exact hG b _ r0); rwa [mul_one] at this)
        (by rw [← smul_sub]; exact sm _ _ (hL b _ _ r1 r0)) (by rw [← smul_sub]; exact sm _ _ (hL b _ _ r2 r0)) (by rw [dd_smul]; exact sm _ _ (hS b _ _ _ r0 r1 r2))
      have d' := d.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith : 12 * (|a| * G b) ≤ 12 * (|a| * (2 * G b + G b)))) P0)
      calc _ ≤ exp (12 * ex G G T) * (exp (12 * (|a| * (2 * G b + G b))) * Ph lm z₀ z₁ z₂) := mul_le_mul_of_nonneg_left d' (exp_pos _).le
        _ = _ := by rw [← mul_assoc, ← exp_add]; congr 2; ring

/-! ### The perturbed reversal -/

/-- The inverse of a number of size at least `1/2`, up to second order in terms of its square. -/
theorem inv_two {a b : ℝ} (ha : 1 / 2 ≤ a) (hb : 1 / 2 ≤ b) : |b⁻¹ - a⁻¹ + (b ^ 2 - a ^ 2) / (2 * a ^ 3)| ≤ 12 * (b - a) ^ 2 := by
  have a0 : 0 < a := by linarith
  have b0 : 0 < b := by linarith
  have e : b⁻¹ - a⁻¹ + (b ^ 2 - a ^ 2) / (2 * a ^ 3) = (b - a) ^ 2 * (1 / (2 * a ^ 3) + 1 / (a ^ 2 * b)) := by field_simp; ring
  rw [e, abs_of_nonneg (by positivity), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have p2 : (1 / 2 : ℝ) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (by norm_num) ha 2
  have p3 : (1 / 2 : ℝ) ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ (by norm_num) ha 3
  have h1 : 1 / (2 * a ^ 3) ≤ 4 := by rw [div_le_iff₀ (by positivity)]; linarith
  have h2 : 1 / (a ^ 2 * b) ≤ 8 := by
    rw [div_le_iff₀ (by positivity)]
    have := mul_le_mul p2 hb (by norm_num) (by positivity)
    linarith
  linarith

section pert

variable {δ : ℝ} {v : E}

/-- The vector before the normalization. -/
theorem pert_norm (δ0 : 0 ≤ δ) (δ1 : δ ≤ 1 / 2) (hv : ‖v‖ ≤ 1) (u : Dir E) : 1 - δ ≤ ‖((-u : Dir E) : E) + δ • v‖ ∧ ‖((-u : Dir E) : E) + δ • v‖ ≤ 1 + δ := by
  have nv : ‖δ • v‖ ≤ δ := by rw [norm_smul, Real.norm_of_nonneg δ0]; exact mul_le_of_le_one_right δ0 hv
  have h1 := norm_add_le ((-u : Dir E) : E) (δ • v)
  have h2 := norm_sub_norm_le ((-u : Dir E) : E) (-(δ • v))
  rw [sub_neg_eq_add, norm_neg] at h2
  rw [norm_dir] at h1 h2
  exact ⟨by linarith, by linarith⟩

theorem tw_coe (δ0 : 0 ≤ δ) (δ1 : δ ≤ 1 / 2) (hv : ‖v‖ ≤ 1) (u : Dir E) :
    (tw δ v u : E) = ‖((-u : Dir E) : E) + δ • v‖⁻¹ • (((-u : Dir E) : E) + δ • v) :=
  nrm_coe (norm_pos_iff.mp (by have := (pert_norm δ0 δ1 hv u).1; linarith))

/-- The perturbed reversal is close to the reversal. -/
theorem tw_near (δ0 : 0 ≤ δ) (δ1 : δ ≤ 1 / 2) (hv : ‖v‖ ≤ 1) (u : Dir E) : ‖(tw δ v u : E) - ((-u : Dir E) : E)‖ ≤ 2 * δ := by
  obtain ⟨p1, p2⟩ := pert_norm δ0 δ1 hv u
  rw [tw_coe δ0 δ1 hv]
  obtain ⟨p, hp⟩ : ∃ p, p = ((-u : Dir E) : E) + δ • v := ⟨_, rfl⟩
  rw [← hp] at p1 p2 ⊢
  have p0 : 0 < ‖p‖ := by linarith
  have hu : ((-u : Dir E) : E) = p - δ • v := by rw [hp]; abel
  have e : ‖p‖⁻¹ • p - ((-u : Dir E) : E) = (‖p‖⁻¹ - 1) • p + δ • v := by rw [hu]; module
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg δ0, Real.norm_eq_abs]
  have h1 : |‖p‖⁻¹ - 1| * ‖p‖ = |1 - ‖p‖| := by
    rw [← abs_of_pos p0, ← abs_mul, abs_of_pos p0]; congr 1; field_simp
  rw [h1]
  have h2 : |1 - ‖p‖| ≤ δ := abs_le.mpr ⟨by linarith, by linarith⟩
  have h3 := mul_le_of_le_one_right δ0 hv
  linarith

/-- **Second differences of the perturbed reversal.** -/
theorem tw_Ph (δ0 : 0 ≤ δ) (δ1 : δ ≤ 1 / 2) (hv : ‖v‖ ≤ 1) {lm : ℝ} (l0 : 0 ≤ lm) (z₀ z₁ z₂ : Phase E) :
    Ph lm (z₀.1, tw δ v z₀.2) (z₁.1, tw δ v z₁.2) (z₂.1, tw δ v z₂.2) ≤ 86 * Ph lm z₀ z₁ z₂ := by
  obtain ⟨p, hp⟩ : ∃ p : Dir E → E, p = fun u => ((-u : Dir E) : E) + δ • v := ⟨_, rfl⟩
  have hp' : ∀ u, p u = ((-u : Dir E) : E) + δ • v := fun u => by rw [hp]
  have tc : ∀ u, (tw δ v u : E) = ‖p u‖⁻¹ • p u := fun u => by rw [hp', tw_coe δ0 δ1 hv]
  have lo : ∀ u, 1 / 2 ≤ ‖p u‖ := fun u => by rw [hp']; linarith [(pert_norm δ0 δ1 hv u).1]
  have hi : ∀ u, ‖p u‖ ≤ 3 / 2 := fun u => by rw [hp']; linarith [(pert_norm δ0 δ1 hv u).2]
  have dp : ∀ u u' : Dir E, p u - p u' = -((u : E) - u') := fun u u' => by
    rw [hp', hp']; change (-(u : E) + δ • v) - (-(u' : E) + δ • v) = _; abel
  have ndp : ∀ u u' : Dir E, ‖p u - p u'‖ = ‖(u : E) - u'‖ := fun u u' => by rw [dp, norm_neg]
  have inv2 : ∀ u, ‖p u‖⁻¹ ≤ 2 := fun u => by rw [inv_le_comm₀ (by linarith [lo u]) two_pos]; linarith [lo u]
  have inv0 : ∀ u, 0 ≤ ‖p u‖⁻¹ := fun u => by positivity
  have dn : ∀ u u' : Dir E, |‖p u‖ - ‖p u'‖| ≤ ‖(u : E) - u'‖ := fun u u' => (abs_norm_sub_norm_le _ _).trans (ndp u u').le
  have di : ∀ u u' : Dir E, |‖p u‖⁻¹ - ‖p u'‖⁻¹| ≤ 4 * ‖(u : E) - u'‖ := fun u u' => by
    have a0 : ‖p u‖ ≠ 0 := by linarith [lo u]
    have b0 : ‖p u'‖ ≠ 0 := by linarith [lo u']
    have e : ‖p u‖⁻¹ - ‖p u'‖⁻¹ = -(‖p u‖ - ‖p u'‖) * (‖p u‖⁻¹ * ‖p u'‖⁻¹) := by field_simp; ring
    rw [e, abs_mul, abs_neg, abs_of_nonneg (mul_nonneg (inv0 u) (inv0 u'))]
    have := mul_le_mul (dn u u') (mul_le_mul (inv2 u) (inv2 u') (inv0 _) (by norm_num)) (mul_nonneg (inv0 _) (inv0 _)) (norm_nonneg _)
    linarith
  -- first differences
  have fd : ∀ u u' : Dir E, ‖(tw δ v u : E) - tw δ v u'‖ ≤ 8 * ‖(u : E) - u'‖ := fun u u' => by
    rw [tc, tc]
    have e : ‖p u‖⁻¹ • p u - ‖p u'‖⁻¹ • p u' = ‖p u'‖⁻¹ • (p u - p u') + (‖p u‖⁻¹ - ‖p u'‖⁻¹) • p u := by module
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, ndp, Real.norm_of_nonneg (inv0 _), Real.norm_eq_abs]
    have h1 := mul_le_mul_of_nonneg_right (inv2 u') (norm_nonneg ((u : E) - u'))
    have h2 := mul_le_mul (di u u') (hi u) (norm_nonneg _) (by positivity)
    linarith
  obtain ⟨x₀, u₀⟩ := z₀
  obtain ⟨x₁, u₁⟩ := z₁
  obtain ⟨x₂, u₂⟩ := z₂
  simp only [Ph]
  obtain ⟨D, hD⟩ : ∃ D, D = ‖dd lm (u₀ : E) u₁ u₂‖ := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = ‖(u₂ : E) - u₀‖ ^ 2 + lm * ‖(u₁ : E) - u₀‖ ^ 2 := ⟨_, rfl⟩
  have D0 : 0 ≤ D := by rw [hD]; positivity
  have q0 : 0 ≤ q := by rw [hq]; positivity
  -- the squares of the norms are affine functions of the direction
  have sq : ∀ u : Dir E, ‖p u‖ ^ 2 = 1 + δ ^ 2 * ‖v‖ ^ 2 - 2 * δ * ⟪(u : E), v⟫ := fun u => by
    rw [hp']; change ‖-(u : E) + δ • v‖ ^ 2 = _
    rw [norm_add_sq_real, norm_neg, norm_dir, inner_neg_left, inner_smul_right, norm_smul, Real.norm_of_nonneg δ0]; ring
  have rem : ∀ u : Dir E, |‖p u‖⁻¹ - ‖p u₀‖⁻¹ + (‖p u‖ ^ 2 - ‖p u₀‖ ^ 2) / (2 * ‖p u₀‖ ^ 3)| ≤ 12 * ‖(u : E) - u₀‖ ^ 2 := fun u => by
    refine (inv_two (lo u₀) (lo u)).trans ?_
    have := pow_le_pow_left₀ (abs_nonneg _) (dn u u₀) 2
    rw [sq_abs] at this; linarith
  have ddr : |(‖p u₂‖⁻¹ - ‖p u₀‖⁻¹) - lm * (‖p u₁‖⁻¹ - ‖p u₀‖⁻¹)| ≤ 4 * D + 12 * q := by
    have e : (‖p u₂‖⁻¹ - ‖p u₀‖⁻¹) - lm * (‖p u₁‖⁻¹ - ‖p u₀‖⁻¹) =
        (‖p u₂‖⁻¹ - ‖p u₀‖⁻¹ + (‖p u₂‖ ^ 2 - ‖p u₀‖ ^ 2) / (2 * ‖p u₀‖ ^ 3)) - lm * (‖p u₁‖⁻¹ - ‖p u₀‖⁻¹ + (‖p u₁‖ ^ 2 - ‖p u₀‖ ^ 2) / (2 * ‖p u₀‖ ^ 3)) +
          2 * δ * ⟪dd lm (u₀ : E) u₁ u₂, v⟫ / (2 * ‖p u₀‖ ^ 3) := by
      have : 2 * δ * ⟪dd lm (u₀ : E) u₁ u₂, v⟫ = -((‖p u₂‖ ^ 2 - ‖p u₀‖ ^ 2) - lm * (‖p u₁‖ ^ 2 - ‖p u₀‖ ^ 2)) := by
        rw [sq, sq, sq, dd, inner_sub_left, inner_smul_left, inner_sub_left, inner_sub_left]
        simp only [RCLike.conj_to_real]; ring
      rw [this]; ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
    rw [abs_mul, abs_of_nonneg l0]
    have r1 := mul_le_mul_of_nonneg_left (rem u₁) l0
    have r2 := rem u₂
    have p3 : (1 / 2 : ℝ) ^ 3 ≤ ‖p u₀‖ ^ 3 := pow_le_pow_left₀ (by norm_num) (lo u₀) 3
    have r3 : |2 * δ * ⟪dd lm (u₀ : E) u₁ u₂, v⟫ / (2 * ‖p u₀‖ ^ 3)| ≤ 4 * D := by
      have c := abs_real_inner_le_norm (dd lm (u₀ : E) u₁ u₂) v
      rw [← hD] at c
      have c' : |⟪dd lm (u₀ : E) u₁ u₂, v⟫| ≤ D := c.trans (mul_le_of_le_one_right D0 hv)
      rw [abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * δ), abs_of_nonneg (by positivity : 0 ≤ 2 * ‖p u₀‖ ^ 3), div_le_iff₀ (by positivity)]
      have h1 : 2 * δ * |⟪dd lm (u₀ : E) u₁ u₂, v⟫| ≤ 1 * D := mul_le_mul (by linarith) c' (abs_nonneg _) (by norm_num)
      have h2 : D * 1 ≤ D * (8 * ‖p u₀‖ ^ 3) := mul_le_mul_of_nonneg_left (by linarith) D0
      linarith
    rw [hq]; linarith
  have ddn : ‖dd lm (tw δ v u₀ : E) (tw δ v u₁) (tw δ v u₂)‖ ≤ 8 * D + 22 * q := by
    have e : dd lm (tw δ v u₀ : E) (tw δ v u₁) (tw δ v u₂) = ‖p u₀‖⁻¹ • dd lm (p u₀) (p u₁) (p u₂) + ((‖p u₂‖⁻¹ - ‖p u₀‖⁻¹) - lm * (‖p u₁‖⁻¹ - ‖p u₀‖⁻¹)) • p u₀ +
        ((‖p u₂‖⁻¹ - ‖p u₀‖⁻¹) • (p u₂ - p u₀) - lm • ((‖p u₁‖⁻¹ - ‖p u₀‖⁻¹) • (p u₁ - p u₀))) := by
      rw [tc, tc, tc]; simp only [dd]; module
    have n1 : ‖dd lm (p u₀) (p u₁) (p u₂)‖ = D := by
      rw [dd, dp, dp, hD, dd, ← norm_neg]; congr 1; module
    rw [e]
    refine norm_add₃_le.trans ?_
    rw [norm_smul, norm_smul, n1, Real.norm_of_nonneg (inv0 _), Real.norm_eq_abs]
    have h1 := mul_le_mul_of_nonneg_right (inv2 u₀) D0
    have h2 := mul_le_mul ddr (hi u₀) (norm_nonneg _) (by positivity)
    have one : ∀ u : Dir E, ‖(‖p u‖⁻¹ - ‖p u₀‖⁻¹) • (p u - p u₀)‖ ≤ 4 * ‖(u : E) - u₀‖ ^ 2 := fun u => by
      rw [norm_smul, ndp, Real.norm_eq_abs]
      have := mul_le_mul_of_nonneg_right (di u u₀) (norm_nonneg ((u : E) - u₀))
      calc _ ≤ _ := this
        _ = _ := by ring
    have h3 : ‖(‖p u₂‖⁻¹ - ‖p u₀‖⁻¹) • (p u₂ - p u₀) - lm • ((‖p u₁‖⁻¹ - ‖p u₀‖⁻¹) • (p u₁ - p u₀))‖ ≤ 4 * q := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul lm, Real.norm_of_nonneg l0, hq]
      have := mul_le_mul_of_nonneg_left (one u₁) l0
      linarith [one u₂]
    linarith
  -- the squares
  have sqd : ∀ (x : E) (u : Dir E), (‖x - x₀‖ + ‖(tw δ v u : E) - tw δ v u₀‖) ^ 2 ≤ 64 * (‖x - x₀‖ + ‖(u : E) - u₀‖) ^ 2 := fun x u => by
    have h : ‖x - x₀‖ + ‖(tw δ v u : E) - tw δ v u₀‖ ≤ 8 * (‖x - x₀‖ + ‖(u : E) - u₀‖) := by linarith [fd u u₀, norm_nonneg (x - x₀)]
    refine (pow_le_pow_left₀ (by positivity) h 2).trans (le_of_eq (by ring))
  have s2 := sqd x₂ u₂
  have s1 := mul_le_mul_of_nonneg_left (sqd x₁ u₁) l0
  have qb : q ≤ (‖x₂ - x₀‖ + ‖(u₂ : E) - u₀‖) ^ 2 + lm * (‖x₁ - x₀‖ + ‖(u₁ : E) - u₀‖) ^ 2 := by
    rw [hq]
    refine add_le_add (pow_le_pow_left₀ (norm_nonneg _) (by linarith [norm_nonneg (x₂ - x₀)]) 2)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (by linarith [norm_nonneg (x₁ - x₀)]) 2) l0)
  rw [← hD]
  have x0 := norm_nonneg (dd lm x₀ x₁ x₂)
  linarith

end pert

end RTS.ZigSec
