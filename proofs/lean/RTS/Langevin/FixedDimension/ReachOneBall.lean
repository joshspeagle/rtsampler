import RTS.Langevin.FixedDimension.LocalBoundChains
import RTS.Langevin.FixedDimension.PairDrift
/-!
# From any start to one ball (part of `res:finiteD`(i))

A chain of boxes: the angle goes to `0` in steps of size at most `θ/2` while `R` moves by the drift only, then `R` goes to its
target in steps of size at most `θ³/2` at angle `0` (`go_all`). Together with `FinDPole.leave` this gives a lower bound for the
law of the pair after a number of steps of order `1/h` that is uniform over the starts with bounded `|x|` and over `h ≤ h₀`
(`minor`).
-/
open MeasureTheory Measure Real ProbabilityTheory Metric
open scoped RealInnerProductSpace ENNReal

namespace RTS.FinDReach
open Sampler AvgKick BiasHarris FinDBase FinDCoord FinDLoc FinDLocal FinDChain FinDPole FinDPair NoisyStep TextNoiseSym FinDDrift

/-- The centres at which the local bound is used. -/
def Adm (ψ₁ ra rb θ : ℝ) (c : ℝ × ℝ) : Prop := |c.1| ≤ ψ₁ ∧ ra / 2 ≤ θ ^ 2 * c.2 ∧ θ ^ 2 * c.2 ≤ 2 * rb
/-- The Lipschitz constant of the drift. -/
noncomputable def Lp (ra rb : ℝ) : ℝ := 1 + 2 * (1 / √(ra / 2) + √(2 * rb))

variable {ψ₁ ra rb θ δ : ℝ}

theorem sqrt_lip (a : ℝ) {b : ℝ} (hb : 0 < b) : |√a - √b| ≤ |a - b| / √b := by
  have sb := sqrt_pos.mpr hb
  rw [le_div_iff₀ sb]
  rcases le_or_gt 0 a with h | h
  · have e : a - b = (√a - √b) * (√a + √b) := by
      linear_combination mul_self_sqrt hb.le - mul_self_sqrt h
    rw [e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ √a + √b)]
    gcongr; linarith [sqrt_nonneg a]
  · rw [sqrt_eq_zero_of_nonpos h.le, zero_sub, abs_neg, abs_of_pos sb, mul_self_sqrt hb.le, abs_of_neg (by linarith)]; linarith

theorem sin_lip (a b : ℝ) : |sin a - sin b| ≤ |a - b| := by
  rw [sin_sub_sin, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h1 := abs_sin_le_abs (x := (a - b) / 2)
  have h2 := abs_cos_le_one ((a + b) / 2)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
  calc _ ≤ 2 * (|a - b| / 2) * 1 := by gcongr
    _ = _ := by ring

theorem tg_lip (θ0 : 0 < θ) (θ1 : θ ≤ 1) (ra0 : 0 < ra) {c q : ℝ × ℝ} (h1 : ra / 2 ≤ θ ^ 2 * c.2) (h2 : θ ^ 2 * c.2 ≤ 2 * rb) :
    ‖tg θ q - tg θ c‖ ≤ Lp ra rb * ‖q - c‖ := by
  obtain ⟨z1, z2⟩ := FinDCtrl.zc (q - c)
  rw [Prod.fst_sub] at z1
  rw [Prod.snd_sub] at z2
  obtain ⟨D, hD⟩ : ∃ D, D = ‖q - c‖ := ⟨_, rfl⟩
  rw [← hD] at z1 z2 ⊢
  have D0 : 0 ≤ D := (abs_nonneg _).trans z1
  have s0 : 0 < √(ra / 2) := sqrt_pos.mpr (by positivity)
  have s1 : √(ra / 2) ≤ √(θ ^ 2 * c.2) := sqrt_le_sqrt h1
  have s2 : √(θ ^ 2 * c.2) ≤ √(2 * rb) := sqrt_le_sqrt h2
  have sb := sqrt_nonneg (2 * rb)
  have a1 : |√(θ ^ 2 * q.2) - √(θ ^ 2 * c.2)| ≤ 1 / √(ra / 2) * D := by
    refine (sqrt_lip _ (by linarith)).trans ?_
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < θ ^ 2)]
    have : θ ^ 2 ≤ 1 := pow_le_one₀ θ0.le θ1
    calc _ ≤ 1 * D / √(ra / 2) := by gcongr
      _ = _ := by ring
  have a2 : |√(θ ^ 2 * c.2) * (sin q.1 - sin c.1)| ≤ √(2 * rb) * D := by
    rw [abs_mul, abs_of_nonneg (sqrt_nonneg _)]
    have := (sin_lip q.1 c.1).trans z1
    gcongr
  have a3 : |(√(θ ^ 2 * q.2) - √(θ ^ 2 * c.2)) * sin q.1| ≤ 1 / √(ra / 2) * D := by
    rw [abs_mul]
    calc _ ≤ 1 / √(ra / 2) * D * 1 := by gcongr; exact abs_sin_le_one _
      _ = _ := mul_one _
  refine FinDPath.pnorm ?_ ?_
  · refine z1.trans ?_
    unfold Lp
    have : 0 ≤ 2 * (1 / √(ra / 2) + √(2 * rb)) * D := by positivity
    linarith
  · have e : (tg θ q).2 - (tg θ c).2 = (q.2 - c.2) + 2 * ((√(θ ^ 2 * q.2) - √(θ ^ 2 * c.2)) * sin q.1) +
        2 * (√(θ ^ 2 * c.2) * (sin q.1 - sin c.1)) := by simp only [tg]; ring
    show |(tg θ q).2 - (tg θ c).2| ≤ _
    rw [e]
    obtain ⟨u1, u2⟩ := abs_le.mp z2
    obtain ⟨u3, u4⟩ := abs_le.mp a2
    obtain ⟨u5, u6⟩ := abs_le.mp a3
    unfold Lp
    rw [abs_le]; constructor <;> linarith

variable {P : Kernel (ℝ × ℝ) (ℝ × ℝ)} {e : ℝ≥0∞}

/-- One piece. -/
theorem one_go (θ0 : 0 < θ) (θ1 : θ ≤ 1) (ra0 : 0 < ra) (hab : ra ≤ rb) {ψ₂ μ : ℝ} (δ0 : 0 ≤ δ) (hδ : (Lp ra rb + 1) * δ ≤ θ / 2)
    (hμ : δ ≤ μ)
    (m1 : ψ₁ + 2 * μ ≤ ψ₂) (m2 : 2 * μ ≤ ra / 4)
    (LM : ∀ q : ℝ × ℝ, (∀ p, ‖p - (q.1, θ ^ 2 * q.2)‖ ≤ μ → p ∈ box ψ₂ (ra / 4) (4 * rb)) →
      e • ((volume.restrict (closedBall (tg θ q) θ)).map (chs θ)) ≤ P (chs θ q)) {c c' : ℝ × ℝ} (hc : Adm ψ₁ ra rb θ c)
    (hcc : ‖c' - tg θ c‖ ≤ θ / 2) : Go P (chs θ) δ e c c' 1 := by
  intro q hq
  rw [mem_closedBall, dist_eq_norm] at hq
  obtain ⟨z1, z2⟩ := FinDCtrl.zc (q - c)
  have z1 := z1.trans hq
  have z2 := z2.trans hq
  rw [Prod.fst_sub] at z1
  rw [Prod.snd_sub] at z2
  rw [pow_one]
  have sub : closedBall c' δ ⊆ closedBall (tg θ q) θ := by
    refine closedBall_subset_closedBall' ?_
    rw [dist_eq_norm]
    have l0 : 0 ≤ Lp ra rb := by unfold Lp; positivity
    have h1 := (tg_lip (q := q) θ0 θ1 ra0 hc.2.1 hc.2.2).trans (mul_le_mul_of_nonneg_left hq l0)
    have h2 : ‖c' - tg θ q‖ ≤ ‖c' - tg θ c‖ + ‖tg θ q - tg θ c‖ := by
      have := norm_sub_le (c' - tg θ c) (tg θ q - tg θ c)
      rwa [sub_sub_sub_cancel_right] at this
    linarith
  refine le_trans ?_ (LM q fun p hp => ?_)
  · refine Measure.le_iff.mpr fun A hA => ?_
    rw [Measure.smul_apply, Measure.smul_apply]
    exact mul_le_mul_right (Measure.map_mono (Measure.restrict_mono sub le_rfl) (measurable_chs θ) A) e
  · obtain ⟨w1, w2⟩ := FinDCtrl.zc (p - (q.1, θ ^ 2 * q.2))
    have w1 := w1.trans hp
    have w2 := w2.trans hp
    rw [Prod.fst_sub] at w1
    rw [Prod.snd_sub] at w2
    have t : |θ ^ 2 * q.2 - θ ^ 2 * c.2| ≤ δ := by
      rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < θ ^ 2)]
      calc _ ≤ 1 * δ := by gcongr; exact pow_le_one₀ θ0.le θ1
        _ = δ := one_mul δ
    obtain ⟨h1, h2, h3⟩ := hc
    obtain ⟨u1, u2⟩ := abs_le.mp w1
    obtain ⟨u3, u4⟩ := abs_le.mp w2
    obtain ⟨u5, u6⟩ := abs_le.mp t
    obtain ⟨u7, u8⟩ := abs_le.mp z1
    obtain ⟨u9, u10⟩ := abs_le.mp h1
    simp only at u1 u2 u3 u4
    refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- The angle goes to zero. -/
theorem turn [IsMarkovKernel P] (θ0 : 0 < θ) (ra0 : 0 < ra) (δ0 : 0 ≤ δ)
    (one : ∀ c c', Adm ψ₁ ra rb θ c → ‖c' - tg θ c‖ ≤ θ / 2 → Go P (chs θ) δ e c c' 1) :
    ∀ M : ℕ, 1 ≤ M → ∀ ψ y, |ψ| ≤ ψ₁ → |ψ| ≤ M * (θ / 2) → ra / 2 + M * (θ ^ 2 * (2 * √(2 * rb))) ≤ θ ^ 2 * y →
      θ ^ 2 * y ≤ 2 * rb - M * (θ ^ 2 * (2 * √(2 * rb))) →
      ∃ y₁, ra / 2 ≤ θ ^ 2 * y₁ ∧ θ ^ 2 * y₁ ≤ 2 * rb ∧ Go P (chs θ) δ (kp e (ENNReal.ofReal (4 * δ ^ 2)) M) (ψ, y)
          (0, y₁) M := by
  obtain ⟨B, hB⟩ : ∃ B, B = θ ^ 2 * (2 * √(2 * rb)) := ⟨_, rfl⟩
  have B0 : 0 ≤ B := by rw [hB]; positivity
  rw [← hB]
  -- one move of `R`
  have mv : ∀ ψ y, 0 ≤ θ ^ 2 * y → θ ^ 2 * y ≤ 2 * rb → |θ ^ 2 * (y + 2 * √(θ ^ 2 * y) * sin ψ) - θ ^ 2 * y| ≤ B :=
      fun ψ y h1 h2 => by
    have e : θ ^ 2 * (y + 2 * √(θ ^ 2 * y) * sin ψ) - θ ^ 2 * y = θ ^ 2 * (2 * √(θ ^ 2 * y)) * sin ψ := by ring
    rw [e, abs_mul, abs_of_nonneg (by positivity), hB]
    calc _ ≤ θ ^ 2 * (2 * √(2 * rb)) * 1 := by gcongr; exact abs_sin_le_one _
      _ = _ := mul_one _
  intro M hM
  induction M, hM using Nat.le_induction with
  | base =>
    intro ψ y h1 h2 h3 h4
    simp only [Nat.cast_one, one_mul] at h2 h3 h4
    obtain ⟨a1, a2⟩ := abs_le.mp (mv ψ y (by linarith) (by linarith))
    refine ⟨y + 2 * √(θ ^ 2 * y) * sin ψ, by linarith, by linarith, ?_⟩
    rw [kp_one]
    refine one _ _ ⟨h1, by simp only; linarith, by simp only; linarith⟩ ?_
    rw [tg]
    refine FinDPath.pnorm ?_ (by simp only [sub_self, abs_zero]; positivity)
    rw [zero_sub, abs_neg]; exact h2
  | succ M hM ih =>
    intro ψ y h1 h2 h3 h4
    have M0 : (0 : ℝ) < M + 1 := by positivity
    have Mc : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    push_cast at h2 h3 h4
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 1 / (M + 1) := ⟨_, rfl⟩
    have t0 : 0 < t := by rw [ht]; positivity
    have t2 : t * (M + 1) = 1 := by rw [ht]; field_simp
    have MB : 0 ≤ M * B := by positivity
    obtain ⟨a1, a2⟩ := abs_le.mp (mv ψ y (by linarith) (by linarith))
    obtain ⟨w, hw⟩ : ∃ w, w = y + 2 * √(θ ^ 2 * y) * sin ψ := ⟨_, rfl⟩
    rw [← hw] at a1 a2
    have e1 : |t * M * ψ| = t * M * |ψ| := by rw [abs_mul, abs_of_nonneg (by positivity)]
    have p0 := abs_nonneg ψ
    obtain ⟨y₁, c1, c2, g⟩ := ih (t * M * ψ) w (by
        rw [e1]
        have : t * M ≤ 1 := by linarith
        calc _ ≤ 1 * |ψ| := by gcongr
          _ ≤ _ := by rw [one_mul]; exact h1)
      (by
        rw [e1]
        calc _ ≤ t * M * ((M + 1) * (θ / 2)) := by gcongr
          _ = t * (M + 1) * (M * (θ / 2)) := by ring
          _ = _ := by rw [t2, one_mul]) (by linarith) (by linarith)
    refine ⟨y₁, c1, c2, ?_⟩
    have g1 : Go P (chs θ) δ e (ψ, y) (t * M * ψ, w) 1 := by
      refine one _ _ ⟨h1, by simp only; linarith, by simp only; linarith⟩ ?_
      rw [tg]
      refine FinDPath.pnorm ?_ (by simp only [← hw, sub_self, abs_zero]; positivity)
      have e2 : t * M * ψ - ψ = -(t * ψ) := by
        have : t * M = 1 - t := by linarith
        rw [this]; ring
      simp only
      rw [e2, abs_neg, abs_mul, abs_of_pos t0]
      calc _ ≤ t * ((M + 1) * (θ / 2)) := by gcongr
        _ = t * (M + 1) * (θ / 2) := by ring
        _ = _ := by rw [t2, one_mul]
    have g2 := g1.trans (measurable_chs θ) g
    rw [vol_ball _ δ0, kp_succ _ _ hM] at g2
    exact g2

/-- **From any admissible start to one ball.** -/
theorem go_all [IsMarkovKernel P] (θ0 : 0 < θ) (ra0 : 0 < ra) (hab : ra ≤ rb) (δ0 : 0 ≤ δ) (h1 : 0 ≤ ψ₁)
    (one : ∀ c c', Adm ψ₁ ra rb θ c → ‖c' - tg θ c‖ ≤ θ / 2 → Go P (chs θ) δ e c c' 1) {M₁ M₂ : ℕ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    (c1 : ψ₁ ≤ M₁ * (θ / 2)) (c2 : M₁ * (θ ^ 2 * (2 * √(2 * rb))) ≤ ra / 2) (c3 : 2 * rb ≤ θ ^ 2 * (M₂ * (θ / 2))) {ψ R : ℝ}
        (hψ : |ψ| ≤ ψ₁)
    (r1 : ra ≤ R) (r2 : R ≤ rb) :
    (kp e (ENNReal.ofReal (4 * δ ^ 2)) M₁ * ENNReal.ofReal (4 * δ ^ 2) * kp e (ENNReal.ofReal (4 * δ ^ 2)) M₂) •
      ((volume.restrict (closedBall (0, ra / θ ^ 2) δ)).map (chs θ)) ≤ (P ^ (M₂ + M₁)) (ch (ψ, R)) := by
  have t0 : 0 < θ ^ 2 := by positivity
  have eR : θ ^ 2 * (R / θ ^ 2) = R := by field_simp
  have ea : θ ^ 2 * (ra / θ ^ 2) = ra := by field_simp
  obtain ⟨y₁, d1, d2, g1⟩ := turn θ0 ra0 δ0 one M₁ hM₁ ψ (R / θ ^ 2) hψ (hψ.trans c1) (by rw [eR]; linarith)
      (by rw [eR]; linarith)
  have g2 := line (measurable_chs θ) (P := P) (e := e) (a := ra / 2 / θ ^ 2) (b := 2 * rb / θ ^ 2) (d := θ / 2) δ0
    (fun y y' a1 a2 a3 => one _ _
      ⟨by simpa using h1, by simp only; rwa [div_le_iff₀' t0] at a1, by simp only; rwa [le_div_iff₀' t0] at a2⟩ (by
      rw [tg]
      refine FinDPath.pnorm (by simp; positivity) ?_
      simpa using a3)) M₂ hM₂ y₁ (ra / θ ^ 2) (by rwa [div_le_iff₀' t0]) (by rwa [le_div_iff₀' t0])
          (by rw [div_le_div_iff_of_pos_right t0]; linarith)
      (by rw [div_le_div_iff_of_pos_right t0]; linarith) (by
        have : θ ^ 2 * |ra / θ ^ 2 - y₁| ≤ θ ^ 2 * (M₂ * (θ / 2)) := by
          rw [← abs_of_pos t0, ← abs_mul, abs_of_pos t0, mul_sub, ea, abs_le]
          constructor <;> linarith
        exact le_of_mul_le_mul_left this t0)
  have g := g1.trans (measurable_chs θ) g2
  rw [vol_ball _ δ0] at g
  have := g (ψ, R / θ ^ 2) (mem_closedBall_self δ0)
  rwa [chs, eR] at this

end RTS.FinDReach
