import RTS.Concentration.FullRefreshes.CycleLimitSecondMoments
import RTS.Dynamics.LinearLangevin.LangevinSolutionLaw

/-!
# The limit chain along one path (paper: `ass:F`)

`pathwise`: the linear chain `e:limitchain` driven by the increments of a continuous path converges, as `h → 0`, to the solution
of the Langevin equation driven by the same path.
-/

open MeasureTheory Real Matrix Filter Topology

set_option linter.unusedSectionVars false

namespace RTS.CoordPathwise

open Langevin CoordPath CoordMoment LimitLinear CoordStable CoordRefreshTraj

/-- A discrete Gronwall inequality. -/
theorem gron {a : ℕ → ℝ} {q p : ℝ} (q0 : 0 ≤ q) (p0 : 0 ≤ p) {N : ℕ} (H : ∀ m < N, a (m + 1) ≤ (1 + q) * a m + p) :
    ∀ m ≤ N, a m ≤ (1 + q) ^ m * (a 0 + m * p) := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hm
    have h1 := mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith : 0 ≤ 1 + q)
    have h2 := H m (by omega)
    have h3 : p ≤ (1 + q) ^ (m + 1) * p := le_mul_of_one_le_left p0 (one_le_pow₀ (by linarith))
    have e1 : (1 + q) * ((1 + q) ^ m * (a 0 + m * p)) = (1 + q) ^ (m + 1) * (a 0 + m * p) := by rw [pow_succ]; ring
    have e2 : (1 + q) ^ (m + 1) * (a 0 + ((m + 1 : ℕ) : ℝ) * p) = (1 + q) ^ (m + 1) * (a 0 + m * p) + (1 + q) ^ (m + 1) * p := by
      push_cast; ring
    rw [e2]; linarith

section one

variable {γ c : ℝ} {b x v : ℝ → ℝ}

/-- The change of a solution over an interval. -/
theorem change (hY : Solves γ c b x v) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (![x t, v t] : Fin 2 → ℝ) - ![x s, v s] =
      ![∫ r in s..t, v r, -∫ r in s..t, (x r + γ * v r)] + (b t - b s) • ![0, c] := by
  have cw : Continuous fun r => x r + γ * v r := hY.cx.add (continuous_const.mul hY.cv)
  have i1 := intervalIntegral.integral_interval_sub_left (hY.cv.intervalIntegrable 0 t) (hY.cv.intervalIntegrable
    (μ := volume) 0 s)
  have i2 := intervalIntegral.integral_interval_sub_left (cw.intervalIntegrable 0 t) (cw.intervalIntegrable (μ := volume) 0 s)
  funext i
  fin_cases i
  · simp [← i1, hY.hx t ht, hY.hx s hs]
  · simp only [Fin.mk_one, Fin.isValue, Pi.sub_apply, cons_val_one, cons_val_fin_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [← i2, hY.hv t ht, hY.hv s hs]; ring

/-- **The distance between the chain and the solution.** -/
theorem close (b0 : b 0 = 0) (hY : Solves γ c b x v) {h L κ ρ Bb : ℝ} (hh : 0 < h) (hL0 : 0 ≤ L) (hρ : 0 ≤ ρ) (hBb : 0 ≤ Bb)
    {A : Matrix (Fin 2) (Fin 2) ℝ} {g : Fin 2 → ℝ} {z : ℕ → Fin 2 → ℝ}
    (rec : ∀ n : ℕ, z (n + 1) = A *ᵥ z n + (b (((n + 1 : ℕ) : ℝ) * h) - b (n * h)) • g) (hL : CoordStable.rate (A - 1) 1 ≤ L * h)
    (hg : ‖g - ![0, c]‖ ≤ κ) {N : ℕ} (hb : ∀ n ≤ N, |b (n * h)| ≤ Bb)
    (hr : ∀ n < N, ‖(A - 1) *ᵥ ![x (n * h), v (n * h)] - ![∫ r in (n * h : ℝ)..(((n + 1 : ℕ) : ℝ) * h), v r,
      -∫ r in (n * h : ℝ)..(((n + 1 : ℕ) : ℝ) * h), (x r + γ * v r)]‖ ≤ h * ρ) :
    ∀ n ≤ N, ‖z n - ![x (n * h), v (n * h)]‖ ≤ exp (L * (n * h)) * (‖z 0 - ![x 0, v 0]‖ + n * h * (ρ + L * (Bb * κ))) +
      Bb * κ := by
  have κ0 : 0 ≤ κ := (norm_nonneg _).trans hg
  let Y : ℕ → Fin 2 → ℝ := fun n => ![x (n * h), v (n * h)]
  let δ : Fin 2 → ℝ := g - ![0, c]
  let D : ℕ → Fin 2 → ℝ := fun n => z n - Y n - b (n * h) • δ
  have dz : ∀ n ≤ N, ‖z n - Y n‖ ≤ ‖D n‖ + Bb * κ := fun n hn => by
    have e : z n - Y n = D n + b (n * h) • δ := by simp only [D]; abel
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hb n hn) hg (norm_nonneg _) hBb
  have st : ∀ n < N, ‖D (n + 1)‖ ≤ (1 + L * h) * ‖D n‖ + h * (ρ + L * (Bb * κ)) := fun n hn => by
    have ch := change hY (s := n * h) (t := ((n + 1 : ℕ) : ℝ) * h) (by positivity) (by positivity)
    obtain ⟨I, hI⟩ : ∃ I : Fin 2 → ℝ, I = ![∫ r in (n * h : ℝ)..(((n + 1 : ℕ) : ℝ) * h), v r,
      -∫ r in (n * h : ℝ)..(((n + 1 : ℕ) : ℝ) * h), (x r + γ * v r)] := ⟨_, rfl⟩
    have r1 := hr n hn
    rw [← hI] at ch r1
    have ch' : Y (n + 1) = Y n + (I + (b (((n + 1 : ℕ) : ℝ) * h) - b (n * h)) • ![0, c]) := by rw [← ch]; simp only [Y]; abel
    have e : D (n + 1) = D n + ((A - 1) *ᵥ (z n - Y n) + ((A - 1) *ᵥ Y n - I)) := by
      simp only [D]
      rw [ch', rec, ← add_sub_assoc, ← Matrix.mulVec_add, sub_add_cancel, Matrix.sub_mulVec, Matrix.one_mulVec]
      simp only [δ]
      funext i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [e]
    have b1 : ‖(A - 1) *ᵥ (z n - Y n)‖ ≤ L * h * (‖D n‖ + Bb * κ) :=
      (mulVec_le' _ _).trans (mul_le_mul hL (dz n hn.le) (norm_nonneg _) (by positivity))
    have b2 := norm_add_le (D n) ((A - 1) *ᵥ (z n - Y n) + ((A - 1) *ᵥ Y n - I))
    have b3 := norm_add_le ((A - 1) *ᵥ (z n - Y n)) ((A - 1) *ᵥ Y n - I)
    have r1' : ‖(A - 1) *ᵥ Y n - I‖ ≤ h * ρ := r1
    linarith
  intro n hn
  have g1 := gron (a := fun n => ‖D n‖) (q := L * h) (p := h * (ρ + L * (Bb * κ))) (by positivity) (by positivity) st n hn
  have D0 : D 0 = z 0 - ![x 0, v 0] := by simp [D, Y, b0]
  beta_reduce at g1
  rw [D0] at g1
  have p1 : (1 + L * h) ^ n ≤ exp (L * (n * h)) := by
    have := pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp (L * h)] : 1 + L * h ≤ exp (L * h)) n
    refine this.trans (le_of_eq ?_)
    rw [← Real.exp_nat_mul]; congr 1; ring
  refine (dz n hn).trans (add_le_add_left (g1.trans ?_) _)
  rw [show (n : ℝ) * (h * (ρ + L * (Bb * κ))) = n * h * (ρ + L * (Bb * κ)) by ring]
  exact mul_le_mul_of_nonneg_right p1 (by positivity)

end one

theorem drift_mulVec (γ a b : ℝ) : drift γ *ᵥ ![a, b] = ![b, -a - γ * b] := by
  funext i
  fin_cases i
  · simp [drift, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp [drift, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

theorem rate_smul {a : ℝ} (ha : 0 ≤ a) (X : Matrix (Fin 2) (Fin 2) ℝ) : CoordStable.rate (a • X) 1 =
    a * CoordStable.rate X 1 := by
  simp only [CoordStable.rate, pow_one, Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ha, Finset.mul_sum]

theorem rate_tends {X : ℕ → Matrix (Fin 2) (Fin 2) ℝ} {Y : Matrix (Fin 2) (Fin 2) ℝ} (h : Tendsto X atTop (𝓝 Y)) :
    Tendsto (fun j => CoordStable.rate (X j) 1) atTop (𝓝 (CoordStable.rate Y 1)) := by
  simp only [CoordStable.rate, pow_one]
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun k _ => (((continuous_apply_apply i k).tendsto Y).comp h).abs

/-- **The limit `h → 0` along one path.** -/
theorem pathwise {γ c : ℝ} {b x v : ℝ → ℝ} (cb : Continuous b) (b0 : b 0 = 0) (hY : Solves γ c b x v) {h : ℕ → ℝ}
    (hp : ∀ j, 0 < h j)
    (h0 : Tendsto h atTop (𝓝 0)) {A : ℕ → Matrix (Fin 2) (Fin 2) ℝ} (hA : Tendsto (fun j => (h j)⁻¹ • (A j - 1)) atTop
      (𝓝 (drift γ)))
    {g : ℕ → Fin 2 → ℝ} (hg : Tendsto g atTop (𝓝 ![0, c])) {z : ℕ → ℕ → Fin 2 → ℝ} (hz : Tendsto (fun j => z j 0) atTop
      (𝓝 ![x 0, v 0]))
    (rec : ∀ j (n : ℕ), z j (n + 1) = A j *ᵥ z j n + (b (((n + 1 : ℕ) : ℝ) * h j) - b (n * h j)) • g j) {n : ℕ → ℕ} {τ : ℝ}
      (hτ : 0 ≤ τ)
    (hn : Tendsto (fun j => (n j : ℝ) * h j) atTop (𝓝 τ)) : Tendsto (fun j => z j (n j)) atTop (𝓝 ![x τ, v τ]) := by
  have cY : Continuous fun t => (![x t, v t] : Fin 2 → ℝ) := continuous_pi fun i => by fin_cases i; exacts [hY.cx, hY.cv]
  have l1 : Tendsto (fun j => (![x (n j * h j), v (n j * h j)] : Fin 2 → ℝ)) atTop (𝓝 ![x τ, v τ]) := (cY.tendsto τ).comp hn
  suffices l2 : Tendsto (fun j => z j (n j) - ![x (n j * h j), v (n j * h j)]) atTop (𝓝 0) by
    have := l2.add l1
    rw [zero_add] at this
    exact this.congr fun j => sub_add_cancel _ _
  have cpt : IsCompact (Set.Icc (0 : ℝ) (τ + 1)) := isCompact_Icc
  obtain ⟨Bb, hBb⟩ := cpt.exists_bound_of_continuousOn cb.continuousOn
  obtain ⟨By, hBy⟩ := cpt.exists_bound_of_continuousOn cY.continuousOn
  have m0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (τ + 1) := ⟨le_rfl, by linarith⟩
  have Bb0 : 0 ≤ Bb := (norm_nonneg _).trans (hBb 0 m0)
  have By0 : 0 ≤ By := (norm_nonneg _).trans (hBy 0 m0)
  obtain ⟨L, hL⟩ : ∃ L, L = CoordStable.rate (drift γ) 1 + 1 := ⟨_, rfl⟩
  have L0 : 0 ≤ L := by rw [hL]; linarith [rate_nonneg (drift γ) 1]
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = exp (L * (τ + 1)) * (1 + (τ + 1) * ((By + (1 + |γ|)) + L * Bb)) + Bb := ⟨_, rfl⟩
  have Q0 : 0 ≤ Q := by rw [hQ]; positivity
  rw [Metric.tendsto_nhds]
  simp only [dist_zero_right]
  intro ε₀ hε₀
  obtain ⟨ε, hε⟩ : ∃ ε, ε = ε₀ / (Q + 1) := ⟨_, rfl⟩
  have ε0 : 0 < ε := by rw [hε]; positivity
  have εQ : ε * Q < ε₀ := by
    rw [hε, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  obtain ⟨δ, δ0, hδ⟩ := Metric.uniformContinuousOn_iff.mp (cpt.uniformContinuousOn_of_continuous cY.continuousOn) ε ε0
  have rl := rate_tends hA
  have rE := rate_tends (hA.sub_const (drift γ))
  rw [sub_self, show CoordStable.rate (0 : Matrix (Fin 2) (Fin 2) ℝ) 1 = 0 by simp [CoordStable.rate]] at rE
  have gl := (tendsto_iff_norm_sub_tendsto_zero.mp hg)
  have zl := (tendsto_iff_norm_sub_tendsto_zero.mp hz)
  filter_upwards [(tendsto_order.mp rl).2 L (by rw [hL]; linarith), (tendsto_order.mp rE).2 ε ε0, (tendsto_order.mp gl).2 ε ε0,
    (tendsto_order.mp zl).2 ε ε0, (tendsto_order.mp h0).2 δ δ0, (tendsto_order.mp hn).2 (τ + 1)
      (by linarith)] with j j1 j2 j3 j4 j5 j6
  have hj := hp j
  obtain ⟨X, hX⟩ : ∃ X, X = (h j)⁻¹ • (A j - 1) := ⟨_, rfl⟩
  have eA : A j - 1 = h j • X := by rw [hX, smul_smul, mul_inv_cancel₀ hj.ne', one_smul]
  rw [← hX] at j1 j2
  have mem : ∀ m ≤ n j, (m : ℝ) * h j ∈ Set.Icc (0 : ℝ) (τ + 1) := fun m hm =>
    ⟨by positivity, (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hj.le).trans j6.le⟩
  have cl := close (N := n j) (ρ := ε * (By + (1 + |γ|))) (κ := ε) (L := L) (Bb := Bb) b0 hY hj L0 (by positivity) Bb0
    (rec j) ?_ j3.le
    (fun m hm => hBb _ (mem m hm)) (fun m hm => ?_) (n j) le_rfl
  · refine lt_of_le_of_lt (cl.trans ?_) εQ
    have e1 : exp (L * (n j * h j)) ≤ exp (L * (τ + 1)) := exp_le_exp.mpr (mul_le_mul_of_nonneg_left j6.le L0)
    have i1 : 0 ≤ ε * (By + (1 + |γ|)) + L * (Bb * ε) := by positivity
    have e2 : ‖z j 0 - ![x 0, v 0]‖ + n j * h j * (ε * (By + (1 + |γ|)) + L * (Bb * ε)) ≤
        ε + (τ + 1) * (ε * (By + (1 + |γ|)) + L * (Bb * ε)) := add_le_add j4.le (mul_le_mul_of_nonneg_right j6.le i1)
    have e3 := mul_le_mul e1 e2 (by positivity) (exp_pos _).le
    refine (add_le_add_left e3 _).trans (le_of_eq ?_)
    rw [hQ]; ring
  · rw [eA, rate_smul hj.le, mul_comm]
    exact mul_le_mul_of_nonneg_right j1.le hj.le
  · -- the consistency error of one step
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s = m * h j := ⟨_, rfl⟩
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = ((m + 1 : ℕ) : ℝ) * h j := ⟨_, rfl⟩
    have ts : t = s + h j := by rw [hs, ht]; push_cast; ring
    have ms : s ∈ Set.Icc (0 : ℝ) (τ + 1) := by rw [hs]; exact mem m hm.le
    have mt : t ∈ Set.Icc (0 : ℝ) (τ + 1) := by rw [ht]; exact mem (m + 1) hm
    rw [← hs, ← ht]
    have st : s ≤ t := by linarith
    have osc : ∀ r ∈ Set.uIoc s t, |x s - x r| ≤ ε ∧ |v s - v r| ≤ ε := fun r hr => by
      rw [Set.uIoc_of_le st] at hr
      have mr : r ∈ Set.Icc (0 : ℝ) (τ + 1) := ⟨ms.1.trans hr.1.le, hr.2.trans mt.2⟩
      have d := (hδ s ms r mr (by rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [hr.1])]; linarith [hr.2])).le
      rw [dist_eq_norm] at d
      exact ⟨(norm_le_pi_norm (![x s, v s] - ![x r, v r] : Fin 2 → ℝ) 0).trans d,
        (norm_le_pi_norm (![x s, v s] - ![x r, v r] : Fin 2 → ℝ) 1).trans d⟩
    have cw : Continuous fun r => x r + γ * v r := hY.cx.add (continuous_const.mul hY.cv)
    have k1 : |∫ r in s..t, (v s - v r)| ≤ ε * h j := by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := t) (f := fun r => v s - v r)
        (C := ε) fun r hr => (osc r hr).2
      rwa [ts, add_sub_cancel_left, abs_of_pos hj, ← ts] at this
    have k2 : |∫ r in s..t, ((x s + γ * v s) - (x r + γ * v r))| ≤ ε * (1 + |γ|) * h j := by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := t) (f := fun r => (x s + γ * v s) -
        (x r + γ * v r))
        (C := ε * (1 + |γ|)) fun r hr => by
          obtain ⟨o1, o2⟩ := osc r hr
          rw [Real.norm_eq_abs, show (x s + γ * v s) - (x r + γ * v r) = (x s - x r) + γ * (v s - v r) by ring]
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul]
          have := mul_le_mul_of_nonneg_left o2 (abs_nonneg γ)
          linarith
      rwa [ts, add_sub_cancel_left, abs_of_pos hj, ← ts] at this
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hY.cv.intervalIntegrable _ _), intervalIntegral.integral_const,
      smul_eq_mul, ts, add_sub_cancel_left, ← ts] at k1
    rw [intervalIntegral.integral_sub intervalIntegrable_const (cw.intervalIntegrable _ _), intervalIntegral.integral_const,
      smul_eq_mul, ts, add_sub_cancel_left, ← ts] at k2
    have e : (A j - 1) *ᵥ ![x s, v s] - ![∫ r in s..t, v r, -∫ r in s..t, (x r + γ * v r)] = h j •
      ((X - drift γ) *ᵥ ![x s, v s]) +
        ![h j * v s - ∫ r in s..t, v r, -(h j * (x s + γ * v s) - ∫ r in s..t, (x r + γ * v r))] := by
      rw [eA, Matrix.sub_mulVec, Matrix.smul_mulVec, drift_mulVec]
      generalize X *ᵥ ![x s, v s] = w
      funext i
      fin_cases i
      · simp [Matrix.vecHead]; ring
      · simp [Matrix.vecHead, Matrix.vecTail]; ring
    rw [e]
    have a1 : ‖h j • ((X - drift γ) *ᵥ ![x s, v s])‖ ≤ h j * (ε * By) := by
      rw [norm_smul, Real.norm_of_nonneg hj.le]
      exact mul_le_mul_of_nonneg_left ((mulVec_le' _ _).trans (mul_le_mul j2.le (hBy s ms) (norm_nonneg _) ε0.le)) hj.le
    have a2 : ‖(![h j * v s - ∫ r in s..t, v r, -(h j * (x s + γ * v s) - ∫ r in s..t, (x r + γ * v r))] : Fin 2 → ℝ)‖ ≤
        h j * (ε * (1 + |γ|)) := by
      rw [two_norm, abs_neg]
      refine max_le (k1.trans ?_) (k2.trans (le_of_eq (by ring)))
      have : 0 ≤ ε * |γ| * h j := by positivity
      linarith
    refine (norm_add_le _ _).trans ((add_le_add a1 a2).trans (le_of_eq (by ring)))

end RTS.CoordPathwise
