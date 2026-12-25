import RTS.Bias.RadialTargets.RegularTargets

/-!
# The one-step energy error of the splitting that starts with a kick (paper: `thm:shadow`, scheme KDK)

`kick_left`, `kick_right`: the normalizer of a kick to second order around the velocity before and after the kick.
`Tame.step_KDK`: one step of KDK changes the energy by `O(h³)` with at most exponential growth in the start.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace RTS.BiasTame

open Sampler FlowSteps ShadowThm ShadowDensity BiasKernel AvgKick

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The velocity after a kick in the direction of the kick. -/
theorem kick_end (w : E) (u : Dir E) : |⟪(KK w u : E), w⟫ - ⟪(u : E), w⟫ - (‖w‖ ^ 2 - ⟪(KK w u : E), w⟫ ^ 2)| ≤ 2 * ‖w‖ ^ 3 ∧
    |⟪(KK w u : E), w⟫ - ⟪(u : E), w⟫| ≤ ‖w‖ ^ 2 := by
  let p : ℝ → ℝ := fun t => ⟪(KK (t • w) u : E), w⟫
  have dp : ∀ t, HasDerivAt p (‖w‖ ^ 2 - p t ^ 2) t := fun t => by
    have h := (hasDerivAt_KK w u t).inner ℝ (hasDerivAt_const t w)
    have e : ⟪(KK (t • w) u : E), (0 : E)⟫ + ⟪w - ⟪(KK (t • w) u : E), w⟫ • (KK (t • w) u : E), w⟫ = ‖w‖ ^ 2 - p t ^ 2 := by
      rw [inner_zero_right, zero_add, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]; ring
    rw [← e]; exact h
  have w0 := norm_nonneg w
  have bp : ∀ t, |p t| ≤ ‖w‖ := fun t => by
    have := abs_real_inner_le_norm (KK (t • w) u : E) w
    rwa [norm_dir, one_mul] at this
  have sq : ∀ t, 0 ≤ ‖w‖ ^ 2 - p t ^ 2 ∧ ‖w‖ ^ 2 - p t ^ 2 ≤ ‖w‖ ^ 2 := fun t => by
    have := sq_le_sq' (abs_le.mp (bp t)).1 (abs_le.mp (bp t)).2
    exact ⟨by linarith, by linarith [sq_nonneg (p t)]⟩
  have p0 : p 0 = ⟪(u : E), w⟫ := by simp only [p]; rw [zero_smul, KK_zero]
  have p1 : p 1 = ⟪(KK w u : E), w⟫ := by simp only [p]; rw [one_smul]
  have dq : ∀ v, HasDerivAt (fun v => p v - v * (‖w‖ ^ 2 - p v ^ 2)) (v * (2 * p v * (‖w‖ ^ 2 - p v ^ 2))) v := fun v => by
    have h1 := (hasDerivAt_const v (‖w‖ ^ 2)).fun_sub ((dp v).fun_pow 2)
    have h2 := (dp v).fun_sub ((hasDerivAt_id' v).fun_mul h1)
    refine h2.congr_deriv ?_
    push_cast; ring
  have g := ShadowTaylor.gain_abs (f := fun v => p v - v * (‖w‖ ^ 2 - p v ^ 2)) (p := fun _ => p 0) (p' := fun _ => 0) (t := 1)
    (C := 2 * ‖w‖ ^ 3) 1 (by positivity) (fun v _ => dq v) (fun v => hasDerivAt_const v _) (by simp) fun v _ => by
      rw [sub_zero, abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq v).1, abs_two, pow_one]
      have := mul_le_mul (bp v) (sq v).2 (sq v).1 w0
      calc |v| * (2 * |p v| * (‖w‖ ^ 2 - p v ^ 2)) = |v| * (2 * (|p v| * (‖w‖ ^ 2 - p v ^ 2))) := by ring
        _ ≤ |v| * (2 * (‖w‖ * ‖w‖ ^ 2)) := by gcongr
        _ = _ := by ring
  have g' := ShadowTaylor.gain_abs (f := p) (p := fun _ => p 0) (p' := fun _ => 0) (t := 1)
    (C := ‖w‖ ^ 2) 0 (by positivity) (fun v _ => dp v) (fun v => hasDerivAt_const v _) (by simp) fun v _ => by
      rw [sub_zero, pow_zero, mul_one, abs_of_nonneg (sq v).1]; exact (sq v).2
  rw [← p0, ← p1]
  constructor
  · simp only [abs_one, one_pow, mul_one, one_mul] at g
    have e : p 1 - p 0 - (‖w‖ ^ 2 - p 1 ^ 2) = p 1 - (‖w‖ ^ 2 - p 1 ^ 2) - p 0 := by ring
    rw [e]; exact g
  · simpa only [abs_one, one_pow, mul_one, zero_add, pow_one] using g'

theorem kick_right (w : E) (u : Dir E) : |log (ZK w u) - (⟪(KK w u : E), w⟫ - 1 / 2 * (‖w‖ ^ 2 - ⟪(KK w u : E), w⟫ ^ 2))| ≤ 2 * ‖w‖ ^ 3 := by
  have a := abs_le.mp (kick_trap w u)
  have b := abs_le.mp (kick_end w u).1
  exact abs_le.mpr ⟨by linarith [a.1, b.2], by linarith [a.2, b.1]⟩

theorem kick_left (w : E) (u : Dir E) : |log (ZK w u) - (⟪(u : E), w⟫ + 1 / 2 * (‖w‖ ^ 2 - ⟪(u : E), w⟫ ^ 2))| ≤ 3 * ‖w‖ ^ 3 := by
  have a := abs_le.mp (kick_trap w u)
  have b := abs_le.mp (kick_end w u).1
  have w0 := norm_nonneg w
  have n1 := abs_real_inner_le_norm (KK w u : E) w
  have n2 := abs_real_inner_le_norm (u : E) w
  rw [norm_dir, one_mul] at n1 n2
  have c : |⟪(KK w u : E), w⟫ ^ 2 - ⟪(u : E), w⟫ ^ 2| ≤ 2 * ‖w‖ ^ 3 := by
    rw [sq_sub_sq, abs_mul]
    calc |⟪(KK w u : E), w⟫ + ⟪(u : E), w⟫| * |⟪(KK w u : E), w⟫ - ⟪(u : E), w⟫| ≤ (‖w‖ + ‖w‖) * ‖w‖ ^ 2 :=
          mul_le_mul ((abs_add_le _ _).trans (add_le_add n1 n2)) (kick_end w u).2 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have c' := abs_le.mp c
  exact abs_le.mpr ⟨by linarith [a.1, b.1, c'.2], by linarith [a.2, b.2, c'.1]⟩

/-- Two consecutive kicks by nearly equal amounts. -/
theorem two_kicks {w w' : E} {W d : ℝ} (hw : ‖w‖ ≤ W) (hw' : ‖w'‖ ≤ W) (hd : ‖w' - w‖ ≤ d) (u : Dir E) :
    |log (ZK w u) + log (ZK w' (KK w u)) - (⟪(KK w u : E), w⟫ + ⟪(KK w u : E), w'⟫)| ≤ 5 * W ^ 3 + 2 * (d * W) := by
  have w0 := norm_nonneg w
  have w0' := norm_nonneg w'
  have W0 : 0 ≤ W := w0.trans hw
  have d0 : 0 ≤ d := (norm_nonneg _).trans hd
  obtain ⟨v, hv⟩ : ∃ v, v = KK w u := ⟨_, rfl⟩
  have a := abs_le.mp (kick_right w u)
  have b := abs_le.mp (kick_left w' v)
  rw [← hv] at a ⊢
  have c1 : ‖w‖ ^ 3 ≤ W ^ 3 := pow_le_pow_left₀ w0 hw 3
  have c2 : ‖w'‖ ^ 3 ≤ W ^ 3 := pow_le_pow_left₀ w0' hw' 3
  have n1 := abs_real_inner_le_norm (v : E) w
  have n2 := abs_real_inner_le_norm (v : E) w'
  have n3 := abs_real_inner_le_norm (v : E) (w' - w)
  rw [norm_dir, one_mul] at n1 n2 n3
  have e1 : |‖w'‖ ^ 2 - ‖w‖ ^ 2| ≤ 2 * (d * W) := by
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity)]
    calc (‖w'‖ + ‖w‖) * |‖w'‖ - ‖w‖| ≤ (W + W) * d := mul_le_mul (add_le_add hw' hw) ((abs_norm_sub_norm_le _ _).trans hd) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have e2 : |⟪(v : E), w'⟫ ^ 2 - ⟪(v : E), w⟫ ^ 2| ≤ 2 * (d * W) := by
    rw [sq_sub_sq, abs_mul, ← inner_sub_right]
    calc |⟪(v : E), w'⟫ + ⟪(v : E), w⟫| * |⟪(v : E), w' - w⟫| ≤ (W + W) * d :=
          mul_le_mul ((abs_add_le _ _).trans (add_le_add (n2.trans hw') (n1.trans hw))) (n3.trans hd) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have e1' := abs_le.mp e1
  have e2' := abs_le.mp e2
  exact abs_le.mpr ⟨by linarith [a.1, b.1, e1'.1, e2'.2], by linarith [a.2, b.2, e1'.2, e2'.1]⟩

variable [MeasurableSpace E] [BorelSpace E]
variable {L : E → ℝ} {m b M Γ γ : ℝ}

/-- The trapezoidal rule for `L` along a line. -/
theorem Tame.trap (h : Tame L m b M Γ γ) (x : E) {v : E} (hv : ‖v‖ = 1) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    |L (x + t • v) - L x + t / 2 * (⟪scr L x, v⟫ + ⟪scr L (x + t • v), v⟫)| ≤ 2 * (Γ * exp (γ * ‖x‖)) * t ^ 3 := by
  have G' : 0 ≤ Γ * exp (γ * ‖x‖) := mul_nonneg h.G0 (exp_pos _).le
  have ta : |t| ≤ 1 := by rwa [abs_of_nonneg t0]
  have a := h.taylor x hv ta
  have b := h.taylor1 x hv ta
  rw [abs_of_nonneg t0] at a b
  have e : L (x + t • v) - L x + t / 2 * (⟪scr L x, v⟫ + ⟪scr L (x + t • v), v⟫) =
      (L (x + t • v) - (L x - t * ⟪scr L x, v⟫ + t ^ 2 / 2 * ⟪Hess L x v, v⟫)) -
        t / 2 * (-⟪scr L (x + t • v), v⟫ - (-⟪scr L x, v⟫ + t * ⟪Hess L x v, v⟫)) := by ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ t / 2)]
  have := mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ t / 2)
  have p : 0 ≤ Γ * exp (γ * ‖x‖) * t ^ 3 := by positivity
  nlinarith

theorem Tame.step_KDK (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) : StepBound L (KDK 1) := by
  have cn := cod_ne hD
  have c0 : (0 : ℝ) < cod E := by positivity
  have M0 := h.M0
  have G0 := h.G0
  have g0 := h.g0
  have s0 := norm_nonneg (scr L 0)
  obtain ⟨A₁, hA₁⟩ : ∃ A₁, A₁ = ‖scr L 0‖ + 2 * M := ⟨_, rfl⟩
  have A0 : 0 ≤ A₁ := by rw [hA₁]; positivity
  obtain ⟨c, hc⟩ : ∃ c, c = (cod E : ℝ)⁻¹ := ⟨_, rfl⟩
  have cp : 0 < c := by rw [hc]; positivity
  refine ⟨2 * Γ + cod E * (5 * (c * A₁) ^ 3 + 2 * (c * M * (c * A₁))), 3 + γ, by positivity, by positivity, fun t t0 t1 z => ?_⟩
  obtain ⟨x, u⟩ := z
  rw [← KDK_scale]
  obtain ⟨w, hw⟩ : ∃ w : E, w = (t / 2) • fld (scr L) x := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : Dir E, v = KK w u := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : E, y = x + t • (v : E) := ⟨_, rfl⟩
  obtain ⟨w', hw'⟩ : ∃ w' : E, w' = (t / 2) • fld (scr L) y := ⟨_, rfl⟩
  have e1 : (st (fld (scr L)) (KDK t) (x, u)).1 = y := by
    simp only [st, KDK, List.map, run, act]; rw [← hw, ← hv, ← hy]
  have e2 : lt (fld (scr L)) (KDK t) (x, u) = log (ZK w u) + log (ZK w' v) := by
    simp only [lt, KDK, List.map, tot, act, lz]; rw [← hw, ← hv, ← hy, ← hw']; ring
  rw [e1, e2]
  change |L y - L x + cod E * (log (ZK w u) + log (ZK w' v))| ≤ t ^ 3 * (_ * exp ((3 + γ) * ‖x‖))
  have dy : ‖y - x‖ = t := by rw [hy, add_sub_cancel_left, norm_smul, norm_dir, mul_one, Real.norm_of_nonneg t0]
  obtain ⟨b1, -⟩ := h.size x y (by rw [dy]; exact t1)
  obtain ⟨b0, -⟩ := h.size x x (by simp)
  rw [← hA₁] at b1 b0
  obtain ⟨e, he⟩ : ∃ e, e = exp ‖x‖ := ⟨_, rfl⟩
  have e1' : 1 ≤ e := by rw [he]; exact one_le_exp (norm_nonneg x)
  rw [← he] at b1 b0
  have nn : ∀ p : E, ‖scr L p‖ ≤ A₁ * e → ‖(t / 2) • fld (scr L) p‖ ≤ t * (c * A₁ * e) := fun p hp => by
    rw [fld, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ t / 2), ← hc, Real.norm_of_nonneg cp.le]
    have : c * ‖scr L p‖ ≤ c * A₁ * e := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hp cp.le
    have p0 : 0 ≤ c * ‖scr L p‖ := by positivity
    calc t / 2 * (c * ‖scr L p‖) ≤ t * (c * ‖scr L p‖) := mul_le_mul_of_nonneg_right (by linarith) p0
      _ ≤ _ := mul_le_mul_of_nonneg_left this t0
  have n1 : ‖w‖ ≤ t * (c * A₁ * e) := by rw [hw]; exact nn x b0
  have n2 : ‖w'‖ ≤ t * (c * A₁ * e) := by rw [hw']; exact nn y b1
  have n3 : ‖w' - w‖ ≤ t * (c * (M * t)) := by
    rw [hw, hw', ← smul_sub, fld, fld, ← smul_sub, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ t / 2), ← hc, Real.norm_of_nonneg cp.le]
    have := h.lip y x
    rw [dy] at this
    have p0 : 0 ≤ c * (M * t) := by positivity
    calc t / 2 * (c * ‖scr L y - scr L x‖) ≤ t / 2 * (c * (M * t)) := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) p0
  have k := two_kicks n1 n2 n3 u
  rw [← hv] at k
  have T := h.trap x (norm_dir v) t0 t1
  rw [← hy] at T
  have iw : ⟪(v : E), w⟫ + ⟪(v : E), w'⟫ = t / 2 * c * (⟪scr L x, (v : E)⟫ + ⟪scr L y, (v : E)⟫) := by
    rw [hw, hw', fld, fld, inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right, ← hc, real_inner_comm, real_inner_comm (scr L y)]; ring
  rw [iw] at k
  have cc : (cod E : ℝ) * c = 1 := by rw [hc]; exact mul_inv_cancel₀ cn
  have key : L y - L x + cod E * (log (ZK w u) + log (ZK w' v)) =
      (L y - L x + t / 2 * (⟪scr L x, (v : E)⟫ + ⟪scr L y, (v : E)⟫)) +
        cod E * (log (ZK w u) + log (ZK w' v) - t / 2 * c * (⟪scr L x, (v : E)⟫ + ⟪scr L y, (v : E)⟫)) := by
    linear_combination (t / 2 * (⟪scr L x, (v : E)⟫ + ⟪scr L y, (v : E)⟫)) * cc
  rw [key]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos c0]
  have k' := mul_le_mul_of_nonneg_left k c0.le
  have eg1 : 1 ≤ exp (γ * ‖x‖) := one_le_exp (by positivity)
  have ee : exp ((3 + γ) * ‖x‖) = e ^ 3 * exp (γ * ‖x‖) := by
    rw [he, ← exp_nat_mul, ← exp_add]; congr 1; push_cast; ring
  rw [ee]
  have t3 : 0 ≤ t ^ 3 := by positivity
  have e3 : e ≤ e ^ 3 := le_self_pow₀ e1' (by norm_num)
  have e30 : 1 ≤ e ^ 3 := one_le_pow₀ e1'
  have z1 : 2 * (Γ * exp (γ * ‖x‖)) * t ^ 3 ≤ t ^ 3 * (2 * Γ * (e ^ 3 * exp (γ * ‖x‖))) := by
    calc _ = t ^ 3 * (2 * Γ * (1 * exp (γ * ‖x‖))) := by ring
      _ ≤ _ := by gcongr
  have z2 : cod E * (5 * (t * (c * A₁ * e)) ^ 3 + 2 * (t * (c * (M * t)) * (t * (c * A₁ * e)))) ≤
      t ^ 3 * (cod E * (5 * (c * A₁) ^ 3 + 2 * (c * M * (c * A₁))) * (e ^ 3 * exp (γ * ‖x‖))) := by
    calc _ = t ^ 3 * (cod E * (5 * (c * A₁) ^ 3 * (e ^ 3 * 1) + 2 * (c * M * (c * A₁)) * (e * 1))) := by ring
      _ ≤ t ^ 3 * (cod E * (5 * (c * A₁) ^ 3 * (e ^ 3 * exp (γ * ‖x‖)) + 2 * (c * M * (c * A₁)) * (e ^ 3 * exp (γ * ‖x‖)))) := by gcongr
      _ = _ := by ring
  calc _ ≤ t ^ 3 * (2 * Γ * (e ^ 3 * exp (γ * ‖x‖))) +
        t ^ 3 * (cod E * (5 * (c * A₁) ^ 3 + 2 * (c * M * (c * A₁))) * (e ^ 3 * exp (γ * ‖x‖))) := add_le_add (T.trans z1) (k'.trans z2)
    _ = _ := by ring

end RTS.BiasTame
