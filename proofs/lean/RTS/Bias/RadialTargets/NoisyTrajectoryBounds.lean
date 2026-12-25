import RTS.Bias.RadialTargets.UniformDrift

/-!
# Noisy trajectories (paper: `lem:gc-drift`, `prop:gc-ergodic`)

* `KK_dev`, `run_dev`: a trajectory is Lipschitz in its start, with a constant that contains the sum of the noise norms, and the displacement is
  the path length times the velocity plus a small Lipschitz term.
* `word_dev`: one step up to second order in the step size, with explicit dependence on the field.
* `near`: the distance of a noisy trajectory and the clean one is `O(h)` in mean square, uniformly on bounded sets.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace RTS.BiasPath

open Sampler FlowMap FlowSteps AvgKick BiasHarris BiasKernel BiasMain BiasRun BiasTame ShadowThm

section det

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The change of a kick under a change of the rapidity vector and of the velocity. -/
theorem KK_dev [FiniteDimensional ℝ E] (w w' : E) (u u' : Dir E) :
    ‖((KK w u : E) - KK w' u') - ((u : E) - u')‖ ≤ (exp (2 * ‖w‖) - 1) * ‖(u : E) - u'‖ + exp (2 * ‖w‖) * ‖w - w'‖ := by
  let f : ℝ → E := fun t => ((KK (t • w) u : E) - KK (t • w') u') - ((u : E) - u')
  have df : ∀ t, HasDerivAt f (tang w (KK (t • w) u) - tang w' (KK (t • w') u')) t := fun t =>
    ((hasDerivAt_KK w u t).sub (hasDerivAt_KK w' u' t)).sub_const _
  have f0 : f 0 = 0 := by simp [f, KK_zero]
  have f1 : f 1 = ((KK w u : E) - KK w' u') - ((u : E) - u') := by simp [f]
  have bd : ∀ t, ‖tang w (KK (t • w) u) - tang w' (KK (t • w') u')‖ ≤ 2 * ‖w‖ * ‖f t‖ + (2 * ‖w‖ * ‖(u : E) - u'‖ + ‖w - w'‖) := fun t => by
    have e : tang w (KK (t • w) u) - tang w' (KK (t • w') u') =
        (tang w (KK (t • w) u) - tang w (KK (t • w') u')) + tang (w - w') (KK (t • w') u') := by rw [← tang_sub_field]; abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have h1 := tang_sub_dir w (norm_dir (KK (t • w') u')) (norm_dir (KK (t • w) u))
    have h2 := norm_tang_le (w - w') (norm_dir (KK (t • w') u'))
    have h3 : ‖(KK (t • w) u : E) - KK (t • w') u'‖ ≤ ‖f t‖ + ‖(u : E) - u'‖ := by
      have : (KK (t • w) u : E) - KK (t • w') u' = f t + ((u : E) - u') := by simp [f]
      rw [this]; exact norm_add_le _ _
    have := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 * ‖w‖)
    linarith
  have g := norm_le_gronwallBound_of_norm_deriv_right_le (f := f) (δ := 0) (K := 2 * ‖w‖) (ε := 2 * ‖w‖ * ‖(u : E) - u'‖ + ‖w - w'‖) (a := 0) (b := 1)
    (fun t _ => (df t).continuousAt.continuousWithinAt) (fun t _ => (df t).hasDerivWithinAt) (by rw [f0, norm_zero]) (fun t _ => bd t) 1
    (right_mem_Icc.mpr zero_le_one)
  rw [f1, sub_zero] at g
  refine g.trans ?_
  rcases eq_or_ne w 0 with rfl | hw
  · simp [gronwallBound_K0]
  have k0 : 0 < 2 * ‖w‖ := by positivity
  rw [gronwallBound_of_K_ne_0 k0.ne']
  simp only [zero_mul, zero_add, mul_one]
  have h1 := add_one_le_exp (2 * ‖w‖)
  have h2 : (exp (2 * ‖w‖) - 1) / (2 * ‖w‖) ≤ exp (2 * ‖w‖) := by
    rw [div_le_iff₀ k0]
    have h3 := add_one_le_exp (-(2 * ‖w‖))
    have h4 : exp (2 * ‖w‖) * exp (-(2 * ‖w‖)) = 1 := by rw [← exp_add]; simp
    have := mul_le_mul_of_nonneg_left h3 (exp_pos (2 * ‖w‖)).le
    linarith
  have h5 := mul_le_mul_of_nonneg_right h2 (norm_nonneg (w - w'))
  calc (2 * ‖w‖ * ‖(u : E) - u'‖ + ‖w - w'‖) / (2 * ‖w‖) * (exp (2 * ‖w‖) - 1) =
        (exp (2 * ‖w‖) - 1) * ‖(u : E) - u'‖ + (exp (2 * ‖w‖) - 1) / (2 * ‖w‖) * ‖w - w'‖ := by field_simp
    _ ≤ _ := by linarith

variable {B : Type*}

/-- The exponent of the Lipschitz constant of a list of sub-moves. -/
noncomputable def ex (G Λ : B → ℝ) : List (Sub × B) → ℝ
  | [] => 0
  | (.drift a, _) :: T => |a| + ex G Λ T
  | (.kick a, b) :: T => |a| * (2 * G b + Λ b) + ex G Λ T

/-- The path length. -/
noncomputable def arcs : List (Sub × B) → ℝ
  | [] => 0
  | (.drift a, _) :: T => |a| + arcs T
  | (.kick _, _) :: T => arcs T

/-- The sum of the drifts. -/
noncomputable def net : List (Sub × B) → ℝ
  | [] => 0
  | (.drift a, _) :: T => a + net T
  | (.kick _, _) :: T => net T

theorem arcs_nonneg (T : List (Sub × B)) : 0 ≤ arcs T := by
  induction T with
  | nil => exact le_rfl
  | cons m T ih => obtain ⟨⟨a⟩ | ⟨a⟩, b⟩ := m <;> simp only [arcs] <;> [exact add_nonneg (abs_nonneg _) ih; exact ih]

theorem net_le (T : List (Sub × B)) : |net T| ≤ arcs T := by
  induction T with
  | nil => simp [net, arcs]
  | cons m T ih =>
    obtain ⟨⟨a⟩ | ⟨a⟩, b⟩ := m <;> simp only [arcs, net] <;> [exact (abs_add_le _ _).trans (by linarith); exact ih]

theorem ex_nonneg {G Λ : B → ℝ} (G0 : ∀ b, 0 ≤ G b) (L0 : ∀ b, 0 ≤ Λ b) (T : List (Sub × B)) : 0 ≤ ex G Λ T := by
  induction T with
  | nil => exact le_rfl
  | cons m T ih =>
    obtain ⟨⟨a⟩ | ⟨a⟩, b⟩ := m <;> simp only [ex] <;> [exact add_nonneg (abs_nonneg _) ih;
      exact add_nonneg (mul_nonneg (abs_nonneg _) (by have := G0 b; have := L0 b; linarith)) ih]

/-- Trajectories depend on the start in a Lipschitz way, and their displacements differ by the path length times the difference of the velocities, up
to a small Lipschitz term. -/
theorem run_dev [FiniteDimensional ℝ E] {g : B → E → E} {G Λ : B → ℝ} (G0 : ∀ b, 0 ≤ G b) (L0 : ∀ b, 0 ≤ Λ b) {x₀ : E} {ρ : ℝ}
    (hG : ∀ b y, ‖y - x₀‖ ≤ ρ → ‖g b y‖ ≤ G b) (hL : ∀ b y y', ‖y - x₀‖ ≤ ρ → ‖y' - x₀‖ ≤ ρ → ‖g b y - g b y'‖ ≤ Λ b * ‖y - y'‖)
    (T : List (Sub × B)) : ∀ z z' : Phase E, ‖z.1 - x₀‖ + arcs T ≤ ρ → ‖z'.1 - x₀‖ + arcs T ≤ ρ →
      ‖(run g T z).1 - (run g T z').1‖ + ‖((run g T z).2 : E) - (run g T z').2‖ ≤ exp (ex G Λ T) * (‖z.1 - z'.1‖ + ‖(z.2 : E) - z'.2‖) ∧
      ‖((run g T z).1 - (run g T z').1) - (z.1 - z'.1) - net T • ((z.2 : E) - z'.2)‖ ≤
        arcs T * ((exp (ex G Λ T) - 1) * (‖z.1 - z'.1‖ + ‖(z.2 : E) - z'.2‖)) ∧
      ‖(((run g T z).2 : E) - (run g T z').2) - ((z.2 : E) - z'.2)‖ ≤ (exp (ex G Λ T) - 1) * (‖z.1 - z'.1‖ + ‖(z.2 : E) - z'.2‖) := by
  induction T with
  | nil => intro z z' _ _; simp [run, ex, arcs, net]
  | cons m T ih =>
    intro z z' h1 h2
    have X0 := ex_nonneg G0 L0 T
    have A0 := arcs_nonneg T
    have e1 : 1 ≤ exp (ex G Λ T) := one_le_exp X0
    obtain ⟨⟨a⟩ | ⟨a⟩, b⟩ := m
    · simp only [arcs, ex, net] at h1 h2 ⊢
      have r1 : run g ((Sub.drift a, b) :: T) z = run g T (z.1 + a • (z.2 : E), z.2) := rfl
      have r2 : run g ((Sub.drift a, b) :: T) z' = run g T (z'.1 + a • (z'.2 : E), z'.2) := rfl
      rw [r1, r2]
      have n1 : ∀ y : Phase E, ‖y.1 + a • (y.2 : E) - x₀‖ ≤ ‖y.1 - x₀‖ + |a| := fun y => by
        have : y.1 + a • (y.2 : E) - x₀ = (y.1 - x₀) + a • (y.2 : E) := by abel
        rw [this]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_dir, mul_one, Real.norm_eq_abs]
      obtain ⟨i1, i2, i3⟩ := ih (z.1 + a • (z.2 : E), z.2) (z'.1 + a • (z'.2 : E), z'.2) (by have := n1 z; simp only; linarith)
        (by have := n1 z'; simp only; linarith)
      simp only at i1 i2 i3
      obtain ⟨d, hd⟩ : ∃ d, d = ‖z.1 - z'.1‖ + ‖(z.2 : E) - z'.2‖ := ⟨_, rfl⟩
      obtain ⟨d', hd'⟩ : ∃ d', d' = ‖z.1 + a • (z.2 : E) - (z'.1 + a • (z'.2 : E))‖ + ‖(z.2 : E) - z'.2‖ := ⟨_, rfl⟩
      rw [← hd'] at i1 i2 i3
      rw [← hd]
      have d0 : 0 ≤ d := by rw [hd]; positivity
      have ea : 1 + |a| ≤ exp |a| := by have := add_one_le_exp |a|; linarith
      have dd : d' ≤ exp |a| * d := by
        have e2 : z.1 + a • (z.2 : E) - (z'.1 + a • (z'.2 : E)) = (z.1 - z'.1) + a • ((z.2 : E) - z'.2) := by rw [smul_sub]; abel
        have n2 := norm_add_le (z.1 - z'.1) (a • ((z.2 : E) - z'.2))
        rw [← e2, norm_smul, Real.norm_eq_abs] at n2
        have n3 : |a| * ‖(z.2 : E) - z'.2‖ ≤ |a| * d := mul_le_mul_of_nonneg_left (by rw [hd]; linarith [norm_nonneg (z.1 - z'.1)]) (abs_nonneg _)
        have n4 := mul_le_mul_of_nonneg_right ea d0
        rw [hd']; rw [hd] at n3 n4 ⊢; linarith
      have ep : exp (|a| + ex G Λ T) = exp (ex G Λ T) * exp |a| := by rw [add_comm, exp_add]
      have p1 : exp (ex G Λ T) * d' ≤ exp (|a| + ex G Λ T) * d := by
        rw [ep, mul_assoc]; exact mul_le_mul_of_nonneg_left dd (by linarith)
      have p2 : (exp (ex G Λ T) - 1) * d' ≤ (exp (|a| + ex G Λ T) - 1) * d := by
        have h3 := mul_le_mul_of_nonneg_left dd (by linarith : 0 ≤ exp (ex G Λ T) - 1)
        have h4 : d ≤ exp |a| * d := le_mul_of_one_le_left d0 (one_le_exp (abs_nonneg _))
        rw [ep]; linarith
      have p3 : 0 ≤ (exp (|a| + ex G Λ T) - 1) * d := mul_nonneg (by have := one_le_exp (add_nonneg (abs_nonneg a) X0); linarith) d0
      refine ⟨i1.trans p1, ?_, i3.trans p2⟩
      have e3 : ∀ P Q : E, P - Q - (z.1 - z'.1) - (a + net T) • ((z.2 : E) - z'.2) =
          P - Q - (z.1 + a • (z.2 : E) - (z'.1 + a • (z'.2 : E))) - net T • ((z.2 : E) - z'.2) := fun P Q => by module
      rw [e3]
      refine i2.trans ?_
      have := mul_le_mul_of_nonneg_left p2 A0
      have := mul_nonneg (abs_nonneg a) p3
      linarith
    · simp only [arcs, ex, net] at h1 h2 ⊢
      have r1 : run g ((Sub.kick a, b) :: T) z = run g T (z.1, KK (a • g b z.1) z.2) := rfl
      have r2 : run g ((Sub.kick a, b) :: T) z' = run g T (z'.1, KK (a • g b z'.1) z'.2) := rfl
      rw [r1, r2]
      obtain ⟨i1, i2, i3⟩ := ih (z.1, KK (a • g b z.1) z.2) (z'.1, KK (a • g b z'.1) z'.2) h1 h2
      simp only at i1 i2 i3
      obtain ⟨dx, hdx⟩ : ∃ dx, dx = ‖z.1 - z'.1‖ := ⟨_, rfl⟩
      obtain ⟨dv, hdv⟩ : ∃ dv, dv = ‖(z.2 : E) - z'.2‖ := ⟨_, rfl⟩
      obtain ⟨V, hV⟩ : ∃ V : E, V = (KK (a • g b z.1) z.2 : E) - KK (a • g b z'.1) z'.2 := ⟨_, rfl⟩
      rw [← hdx, ← hV] at i1 i2 i3
      rw [← hdx, ← hdv]
      have x0 : 0 ≤ dx := by rw [hdx]; positivity
      have v0 : 0 ≤ dv := by rw [hdv]; positivity
      obtain ⟨k, hk⟩ : ∃ k, k = |a| * (2 * G b + Λ b) := ⟨_, rfl⟩
      rw [← hk]
      have nw : ‖a • g b z.1‖ ≤ |a| * G b := by
        rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hG b _ (by linarith)) (abs_nonneg _)
      have nd : ‖a • g b z.1 - a • g b z'.1‖ ≤ |a| * Λ b * dx := by
        rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_assoc, hdx]
        exact mul_le_mul_of_nonneg_left (hL b _ _ (by linarith) (by linarith)) (abs_nonneg _)
      have q0 : 0 ≤ |a| * Λ b := mul_nonneg (abs_nonneg _) (L0 b)
      have kd : ‖V - ((z.2 : E) - z'.2)‖ ≤ (exp k - 1) * (dx + dv) := by
        have h3 := KK_dev (a • g b z.1) (a • g b z'.1) z.2 z'.2
        rw [← hV, ← hdv] at h3
        refine h3.trans ?_
        have e2 : exp (2 * ‖a • g b z.1‖) ≤ exp (2 * (|a| * G b)) := exp_le_exp.mpr (by linarith)
        have e3 : exp k = exp (2 * (|a| * G b)) * exp (|a| * Λ b) := by rw [← exp_add, hk]; congr 1; ring
        have e4 := add_one_le_exp (|a| * Λ b)
        have e5 : 1 ≤ exp (2 * (|a| * G b)) := one_le_exp (by have := mul_nonneg (abs_nonneg a) (G0 b); linarith)
        have e6 : 1 ≤ exp (|a| * Λ b) := one_le_exp q0
        have t1 : (exp (2 * ‖a • g b z.1‖) - 1) * dv ≤ (exp k - 1) * dv := by
          refine mul_le_mul_of_nonneg_right ?_ v0
          rw [e3]; have := le_mul_of_one_le_right (exp_pos (2 * (|a| * G b))).le e6; linarith
        have t2 : exp (2 * ‖a • g b z.1‖) * ‖a • g b z.1 - a • g b z'.1‖ ≤ (exp k - 1) * dx := by
          calc _ ≤ exp (2 * (|a| * G b)) * (|a| * Λ b * dx) := mul_le_mul e2 nd (norm_nonneg _) (exp_pos _).le
            _ ≤ (exp k - 1) * dx := by
              rw [← mul_assoc]; refine mul_le_mul_of_nonneg_right ?_ x0
              rw [e3]; have := mul_le_mul_of_nonneg_left e4 (exp_pos (2 * (|a| * G b))).le; linarith
        linarith
      have k0 : 0 ≤ k := by rw [hk]; exact mul_nonneg (abs_nonneg _) (by have := G0 b; have := L0 b; linarith)
      have ek := one_le_exp k0
      have Vb : ‖V‖ ≤ dv + (exp k - 1) * (dx + dv) := by
        have h3 := norm_add_le (V - ((z.2 : E) - z'.2)) ((z.2 : E) - z'.2)
        rw [sub_add_cancel, ← hdv] at h3; linarith
      have dd : dx + ‖V‖ ≤ exp k * (dx + dv) := by linarith
      have ep : exp (k + ex G Λ T) = exp (ex G Λ T) * exp k := by rw [add_comm, exp_add]
      have p1 : exp (ex G Λ T) * (dx + ‖V‖) ≤ exp (k + ex G Λ T) * (dx + dv) := by
        rw [ep, mul_assoc]; exact mul_le_mul_of_nonneg_left dd (by linarith)
      have p2 : (exp (ex G Λ T) - 1) * (dx + ‖V‖) + (exp k - 1) * (dx + dv) ≤ (exp (k + ex G Λ T) - 1) * (dx + dv) := by
        have h3 := mul_le_mul_of_nonneg_left dd (by linarith : 0 ≤ exp (ex G Λ T) - 1)
        rw [ep]; linarith
      refine ⟨i1.trans p1, ?_, ?_⟩
      · have e3 : ∀ P Q : E, P - Q - (z.1 - z'.1) - net T • ((z.2 : E) - z'.2) =
            (P - Q - (z.1 - z'.1) - net T • V) + net T • (V - ((z.2 : E) - z'.2)) := fun P Q => by module
        rw [e3]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, Real.norm_eq_abs]
        have h3 := mul_le_mul (net_le T) kd (norm_nonneg _) A0
        have := mul_le_mul_of_nonneg_left p2 A0
        linarith
      · have e3 : ∀ P Q : E, P - Q - ((z.2 : E) - z'.2) = (P - Q - V) + (V - ((z.2 : E) - z'.2)) := fun P Q => by abel
        rw [e3]
        refine (norm_add_le _ _).trans ?_
        linarith

theorem ex_append (G Λ : B → ℝ) (T T' : List (Sub × B)) : ex G Λ (T ++ T') = ex G Λ T + ex G Λ T' := by
  induction T with
  | nil => simp [ex]
  | cons m T ih => obtain ⟨⟨a⟩ | ⟨a⟩, b⟩ := m <;> simp only [List.cons_append, ex, ih] <;> ring

theorem arcs_append (T T' : List (Sub × B)) : arcs (T ++ T') = arcs T + arcs T' := by
  induction T with
  | nil => simp [arcs]
  | cons m T ih => obtain ⟨⟨a⟩ | ⟨a⟩, b⟩ := m <;> simp only [List.cons_append, arcs, ih] <;> ring

theorem net_append (T T' : List (Sub × B)) : net (T ++ T') = net T + net T' := by
  induction T with
  | nil => simp [net]
  | cons m T ih => obtain ⟨⟨a⟩ | ⟨a⟩, b⟩ := m <;> simp only [List.cons_append, net, ih] <;> ring

theorem word_ex (G Λ : B → ℝ) (l : List Sub) {h : ℝ} (h0 : 0 ≤ h) (b : B) :
    ex G Λ ((l.map (scale h)).map fun m => (m, b)) = h * (darc l + karc l * (2 * G b + Λ b)) ∧
      arcs ((l.map (scale h)).map fun m => (m, b)) = h * darc l ∧ net ((l.map (scale h)).map fun m => (m, b)) = h * dsum l := by
  induction l with
  | nil => simp [ex, arcs, net, darc, karc, dsum]
  | cons m l ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    cases m <;> simp only [List.map_cons, scale, ex, arcs, net, darc, karc, dsum, i1, i2, i3, abs_mul, abs_of_nonneg h0]
    · exact ⟨by ring, by ring, by ring⟩
    · exact ⟨by ring, trivial, trivial⟩

theorem moves_ex (G Λ : B → ℝ) (l : List Sub) {h : ℝ} (h0 : 0 ≤ h) : ∀ (K : ℕ) (ω : Fin K → B),
    ex G Λ (moves (l.map (scale h)) ω) = ∑ k, h * (darc l + karc l * (2 * G (ω k) + Λ (ω k))) ∧
      arcs (moves (l.map (scale h)) ω) = K * (h * darc l) ∧ net (moves (l.map (scale h)) ω) = K * (h * dsum l) := by
  intro K
  induction K with
  | zero => intro ω; simp [moves_zero, ex, arcs, net]
  | succ K ih =>
    intro ω
    obtain ⟨i1, i2, i3⟩ := ih fun i => ω i.succ
    obtain ⟨j1, j2, j3⟩ := word_ex G Λ l h0 (ω 0)
    rw [moves_succ, ex_append, arcs_append, net_append, i1, i2, i3, j1, j2, j3, Fin.sum_univ_succ]
    push_cast
    exact ⟨rfl, by ring, by ring⟩

/-- One step up to second order in the step size. The bounds of the field hold near the base point `x₀`. -/
theorem word_dev [FiniteDimensional ℝ E] {F : E → E} {x₀ : E} {u₀ : Dir E} {G Λ h ρ : ℝ} (h0 : 0 ≤ h) (G0 : 0 ≤ G) (L0 : 0 ≤ Λ)
    (hG : ∀ y, ‖y - x₀‖ ≤ ρ → ‖F y‖ ≤ G) (hL : ∀ y, ‖y - x₀‖ ≤ ρ → ‖F y - F x₀‖ ≤ Λ * ‖y - x₀‖) (l : List Sub) :
    ∀ (p q : ℝ) (z : Phase E), 0 ≤ p → 0 ≤ q → ‖z.1 - x₀‖ ≤ h * p → ‖(z.2 : E) - u₀‖ ≤ h * q → h * (p + darc l) ≤ ρ →
      ‖(st F (l.map (scale h)) z).1 - z.1 - (h * dsum l) • (u₀ : E)‖ ≤ h ^ 2 * (darc l * (q + karc l * G)) ∧
      ‖((st F (l.map (scale h)) z).2 : E) - z.2 - (h * ksum l) • tang (F x₀) u₀‖ ≤
        h ^ 2 * (karc l * (Λ * (p + darc l) + 2 * G * (q + karc l * G) + 2 * G ^ 2 * karc l)) := by
  induction l with
  | nil => intro p q z _ _ _ _ _; simp [st, run, dsum, ksum, darc, karc]
  | cons m l ih =>
    intro p q z p0 q0 hp hq hr
    have D0 := darc_nonneg l
    have K0 := karc_nonneg l
    cases m with
    | drift a =>
      simp only [darc, karc, dsum, ksum] at hr ⊢
      have e1 : st F ((Sub.drift a :: l).map (scale h)) z = st F (l.map (scale h)) (z.1 + (h * a) • (z.2 : E), z.2) := rfl
      rw [e1]
      have n1 : ‖(h * a) • (z.2 : E)‖ = h * |a| := by rw [norm_smul, norm_dir, mul_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
      obtain ⟨i1, i2⟩ := ih (p + |a|) q (z.1 + (h * a) • (z.2 : E), z.2) (by positivity) q0 (by
        have e2 : z.1 + (h * a) • (z.2 : E) - x₀ = (z.1 - x₀) + (h * a) • (z.2 : E) := by abel
        simp only; rw [e2]; have := norm_add_le (z.1 - x₀) ((h * a) • (z.2 : E)); rw [n1] at this; linarith) hq (by linarith)
      simp only at i1 i2
      have a0 := abs_nonneg a
      refine ⟨?_, i2.trans (le_of_eq (by ring))⟩
      have e3 : ∀ P : E, P - z.1 - (h * (a + dsum l)) • (u₀ : E) =
          (P - (z.1 + (h * a) • (z.2 : E)) - (h * dsum l) • (u₀ : E)) + (h * a) • ((z.2 : E) - u₀) := fun P => by module
      rw [e3]
      refine (norm_add_le _ _).trans ?_
      have n2 : ‖(h * a) • ((z.2 : E) - u₀)‖ ≤ h * |a| * (h * q) := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]; exact mul_le_mul_of_nonneg_left hq (by positivity)
      have n3 : 0 ≤ h ^ 2 * (|a| * (karc l * G)) := by positivity
      linarith
    | kick b =>
      simp only [darc, karc, dsum, ksum] at hr ⊢
      have e1 : st F ((Sub.kick b :: l).map (scale h)) z = st F (l.map (scale h)) (z.1, KK ((h * b) • F z.1) z.2) := rfl
      rw [e1]
      have b0 := abs_nonneg b
      have hz : ‖z.1 - x₀‖ ≤ ρ := hp.trans (by have := mul_nonneg h0 D0; linarith)
      have Fz := hG z.1 hz
      have Fd := (hL z.1 hz).trans (mul_le_mul_of_nonneg_left hp L0)
      obtain ⟨w, hw⟩ : ∃ w, w = (h * b) • F z.1 := ⟨_, rfl⟩
      have nw : ‖w‖ ≤ h * |b| * G := by
        rw [hw, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]; exact mul_le_mul_of_nonneg_left Fz (by positivity)
      obtain ⟨k1, k2, _⟩ := kick_est w z.2
      rw [← hw]
      obtain ⟨i1, i2⟩ := ih p (q + |b| * G) (z.1, KK w z.2) p0 (by positivity) hp (by
        have e2 : (KK w z.2 : E) - u₀ = ((KK w z.2 : E) - z.2) + ((z.2 : E) - u₀) := by abel
        simp only; rw [e2]; have := norm_add_le ((KK w z.2 : E) - z.2) ((z.2 : E) - u₀); linarith) hr
      simp only at i1 i2
      refine ⟨i1.trans (le_of_eq (by ring)), ?_⟩
      have e3 : ∀ P : E, P - (z.2 : E) - (h * (b + ksum l)) • tang (F x₀) u₀ =
          (P - (KK w z.2 : E) - (h * ksum l) • tang (F x₀) u₀) + ((KK w z.2 : E) - z.2 - tang w z.2) +
            (h * b) • (tang (F z.1 - F x₀) z.2 + (tang (F x₀) z.2 - tang (F x₀) u₀)) := fun P => by
        have : tang w z.2 = (h * b) • tang (F z.1) z.2 := by rw [hw, tang_smul]
        rw [this, ← tang_sub_field]; module
      rw [e3]
      refine (norm_add₃_le).trans ?_
      have n2 : ‖(h * b) • (tang (F z.1 - F x₀) z.2 + (tang (F x₀) z.2 - tang (F x₀) u₀))‖ ≤ h * |b| * (Λ * (h * p) + 2 * G * (h * q)) := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
        refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ((norm_tang_le _ (norm_dir _)).trans Fd) ?_)) (by positivity)
        refine (tang_sub_dir (F x₀) (norm_dir u₀) (norm_dir z.2)).trans ?_
        have := hG x₀ (by rw [sub_self, norm_zero]; have := mul_nonneg h0 p0; have := mul_nonneg h0 D0; linarith)
        gcongr
      have n3 : 2 * ‖w‖ ^ 2 ≤ 2 * (h * |b| * G) ^ 2 := by have := pow_le_pow_left₀ (norm_nonneg w) nw 2; linarith
      have n4 : 0 ≤ h ^ 2 * (|b| * (Λ * darc l)) := by positivity
      have n5 : 0 ≤ h ^ 2 * (|b| * (2 * G * ((|b| + karc l) * G))) := by positivity
      have n6 : 0 ≤ h ^ 2 * (|b| * (2 * G ^ 2 * karc l)) := by positivity
      have n7 : 0 ≤ h ^ 2 * (karc l * (2 * G ^ 2 * |b|)) := by positivity
      linarith

end det

section mean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The noise of the first step and the noises of the other steps. -/
theorem noise_succ {K : ℕ} {f : (Fin (K + 1) → E) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f ω ∂noise E (K + 1) = ∫⁻ ζ, ∫⁻ ω, f (Fin.cons ζ ω) ∂noise E K ∂stdGaussian E := by
  have mp := measurePreserving_piFinSuccAbove (fun _ : Fin (K + 1) => stdGaussian E) 0
  have m1 : Measurable fun q : E × (Fin K → E) => f (Fin.cons q.1 q.2) := by
    refine hf.comp (measurable_pi_iff.mpr fun i => ?_)
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using measurable_fst
    · simp only [Fin.cons_succ]; exact (measurable_pi_apply j).comp measurable_snd
  have h2 := mp.lintegral_comp m1
  rw [lintegral_prod _ m1.aemeasurable] at h2
  refine Eq.trans (lintegral_congr fun ω => ?_) h2
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · rfl

/-- The squared distance. -/
noncomputable def N2 (z z' : Phase E) : ℝ := ‖z.1 - z'.1‖ ^ 2 + ‖(z.2 : E) - z'.2‖ ^ 2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem N2_nonneg (z z' : Phase E) : 0 ≤ N2 z z' := by unfold N2; positivity

theorem mean_tang (u : Dir E) (v : E) : ∫ ζ : E, ⟪v, tang ζ u⟫ ∂stdGaussian E = 0 := by
  have := AvgGauss.integral_neg (E := E) fun ζ => ⟪v, tang ζ u⟫
  have e : ∀ ζ : E, ⟪v, tang (-ζ) u⟫ = -⟪v, tang ζ u⟫ := fun ζ => by
    rw [← neg_one_smul ℝ ζ, tang_smul, inner_smul_right]; ring
  simp only [e, integral_neg] at this
  linarith

variable {L : E → ℝ} {m b M Γ γ : ℝ}

omit [MeasurableSpace E] [BorelSpace E] in
theorem cod_inv (hD : 2 ≤ Module.finrank ℝ E) : (cod E : ℝ)⁻¹ ≤ 1 := by
  have h1 : (cod E : ℝ) ≠ 0 := ShadowThm.cod_ne hD
  have h2 : cod E ≠ 0 := by exact_mod_cast h1
  exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h2)

/-- Bounds of the noisy field on a ball. -/
theorem field_bd (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {R sb Ls : ℝ} (R0 : 0 ≤ R) (sb0 : 0 ≤ sb) (Ls0 : 0 ≤ Ls) :
    ∃ C, 0 ≤ C ∧ ∀ sg : E → ℝ, (∀ x, |sg x| ≤ sb) → (∀ x y, |sg x - sg y| ≤ Ls * ‖x - y‖) → ∀ a : ℝ, 0 ≤ a → a ≤ 2 → ∀ ζ : E,
      (∀ y, ‖y‖ ≤ R → ‖gn (scr L) sg a ζ y‖ ≤ C * (1 + ‖ζ‖)) ∧
        ∀ y y', ‖gn (scr L) sg a ζ y - gn (scr L) sg a ζ y'‖ ≤ C * (1 + ‖ζ‖) * ‖y - y'‖ := by
  have M0 := h.M0
  have s0 := norm_nonneg (scr L 0)
  have c0 : 0 ≤ (cod E : ℝ)⁻¹ := by positivity
  have c1 := cod_inv hD
  refine ⟨2 * (‖scr L 0‖ + M * R + M + sb + Ls), by positivity, fun sg h1 h2 a a0 a1 ζ => ?_⟩
  have z0 := norm_nonneg ζ
  have ac : |a * (cod E : ℝ)⁻¹| ≤ 2 := by rw [abs_of_nonneg (by positivity)]; nlinarith
  refine ⟨fun y hy => ?_, fun y y' => ?_⟩
  · unfold gn
    rw [norm_smul, Real.norm_eq_abs]
    have n1 : ‖scr L y + sg y • ζ‖ ≤ (‖scr L 0‖ + M * R) + sb * ‖ζ‖ := by
      refine (norm_add_le _ _).trans (add_le_add ((h.growth y).trans (by gcongr)) ?_)
      rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (h1 y) z0
    refine (mul_le_mul ac n1 (norm_nonneg _) (by norm_num)).trans ?_
    have : 0 ≤ (‖scr L 0‖ + M * R + M + Ls) * ‖ζ‖ := by positivity
    nlinarith
  · unfold gn
    rw [← smul_sub, norm_smul, Real.norm_eq_abs]
    have n1 : ‖scr L y + sg y • ζ - (scr L y' + sg y' • ζ)‖ ≤ (M + Ls * ‖ζ‖) * ‖y - y'‖ := by
      have e : scr L y + sg y • ζ - (scr L y' + sg y' • ζ) = (scr L y - scr L y') + (sg y - sg y') • ζ := by module
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs]
      have := mul_le_mul_of_nonneg_right (h2 y y') z0
      have := h.lip y y'
      linarith
    refine (mul_le_mul ac n1 (norm_nonneg _) (by norm_num)).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have : 0 ≤ (‖scr L 0‖ + M * R + M + sb) * ‖ζ‖ := by positivity
    have : 0 ≤ ‖scr L 0‖ + M * R + sb + Ls := by positivity
    nlinarith

theorem int4 : Integrable (fun ζ : E => (1 + ‖ζ‖) ^ 4) (stdGaussian E) := by
  simpa using AvgGauss.integrable_weight (E := E) 4 0

omit [MeasurableSpace E] [BorelSpace E] in
/-- One step is Lipschitz with the constant `1 + O(t)` in the Euclidean norm. -/
theorem step_clean (l : List Sub) (R : ℝ) {Cg : ℝ} (Cg0 : 0 ≤ Cg) : ∃ C, 0 ≤ C ∧ ∀ t, 0 ≤ t → t ≤ 1 → ∀ F : E → E,
    (∀ y, ‖y‖ ≤ R + darc l → ‖F y‖ ≤ Cg) → (∀ y y', ‖F y - F y'‖ ≤ Cg * ‖y - y'‖) → ∀ z z' : Phase E, ‖z.1‖ ≤ R → ‖z'.1‖ ≤ R →
      N2 (st F (l.map (scale t)) z) (st F (l.map (scale t)) z') ≤ (1 + C * t) * N2 z z' := by
  have D0 := darc_nonneg l
  have K0 := karc_nonneg l
  obtain ⟨C₃, hC₃⟩ : ∃ C₃, C₃ = darc l + karc l * (2 * Cg + Cg) := ⟨_, rfl⟩
  have C₃0 : 0 ≤ C₃ := by rw [hC₃]; positivity
  obtain ⟨C₄, hC₄⟩ : ∃ C₄, C₄ = (1 + darc l) * (C₃ * exp C₃) + |dsum l| := ⟨_, rfl⟩
  have C₄0 : 0 ≤ C₄ := by rw [hC₄]; positivity
  refine ⟨4 * C₄ + 4 * C₄ ^ 2, by positivity, fun t t0 t1 F F1 F2 z z' hz hz' => ?_⟩
  have td : t * darc l ≤ darc l := mul_le_of_le_one_left D0 t1
  obtain ⟨P₁, hP₁⟩ : ∃ P₁ : E, P₁ = (st F (l.map (scale t)) z).1 - (st F (l.map (scale t)) z').1 := ⟨_, rfl⟩
  obtain ⟨P₂, hP₂⟩ : ∃ P₂ : E, P₂ = ((st F (l.map (scale t)) z).2 : E) - (st F (l.map (scale t)) z').2 := ⟨_, rfl⟩
  obtain ⟨j1, j2, j3⟩ := word_ex (fun _ : Unit => Cg) (fun _ : Unit => Cg) l t0 ()
  obtain ⟨-, r2, r3⟩ := run_dev (g := fun _ : Unit => F) (G := fun _ => Cg) (Λ := fun _ => Cg) (fun _ => Cg0) (fun _ => Cg0)
    (x₀ := 0) (ρ := R + darc l) (fun _ y hy => F1 y (by simpa using hy)) (fun _ y y' _ _ => F2 y y') ((l.map (scale t)).map fun m => (m, ())) z z'
    (by rw [j2, sub_zero]; linarith) (by rw [j2, sub_zero]; linarith)
  rw [j1, j2, j3, ← hC₃] at r2
  rw [j1, ← hC₃] at r3
  change ‖(st F (l.map (scale t)) z).1 - (st F (l.map (scale t)) z').1 - _ - _‖ ≤ _ at r2
  change ‖((st F (l.map (scale t)) z).2 : E) - (st F (l.map (scale t)) z').2 - _‖ ≤ _ at r3
  rw [← hP₁] at r2
  rw [← hP₂] at r3
  rw [N2, ← hP₁, ← hP₂]
  obtain ⟨dx, hdx⟩ : ∃ dx, dx = ‖z.1 - z'.1‖ := ⟨_, rfl⟩
  obtain ⟨dv, hdv⟩ : ∃ dv, dv = ‖(z.2 : E) - z'.2‖ := ⟨_, rfl⟩
  have x0 : 0 ≤ dx := by rw [hdx]; positivity
  have v0 : 0 ≤ dv := by rw [hdv]; positivity
  rw [← hdx, ← hdv] at r2 r3
  have ee : exp (t * C₃) - 1 ≤ t * (C₃ * exp C₃) := by
    have q := (le_abs_self _).trans (BiasSource.exp_sub_one (t * C₃))
    rw [abs_of_nonneg (mul_nonneg t0 C₃0)] at q
    refine q.trans ?_
    have : exp (t * C₃) ≤ exp C₃ := exp_le_exp.mpr (mul_le_of_le_one_left C₃0 t1)
    have := mul_le_mul_of_nonneg_left this (mul_nonneg t0 C₃0)
    linarith
  have ed : (exp (t * C₃) - 1) * (dx + dv) ≤ t * (C₃ * exp C₃) * (dx + dv) := mul_le_mul_of_nonneg_right ee (by positivity)
  have q0 : 0 ≤ t * (C₃ * exp C₃) * (dx + dv) := by positivity
  have n1 : ‖P₁‖ ≤ dx + t * C₄ * (dx + dv) := by
    have e : P₁ = (P₁ - (z.1 - z'.1) - (t * dsum l) • ((z.2 : E) - z'.2)) + (z.1 - z'.1) + (t * dsum l) • ((z.2 : E) - z'.2) := by abel
    rw [e]
    refine (norm_add₃_le).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg t0, ← hdx, ← hdv]
    have k1 := mul_le_mul_of_nonneg_left ed (mul_nonneg t0 D0)
    have k2 : t * darc l * (t * (C₃ * exp C₃) * (dx + dv)) ≤ darc l * (t * (C₃ * exp C₃) * (dx + dv)) := mul_le_mul_of_nonneg_right td q0
    have k3 : 0 ≤ t * |dsum l| * dx := by positivity
    rw [hC₄]; linarith
  have n2 : ‖P₂‖ ≤ dv + t * C₄ * (dx + dv) := by
    have e : P₂ = (P₂ - ((z.2 : E) - z'.2)) + ((z.2 : E) - z'.2) := by abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [← hdv]
    have k3 : 0 ≤ t * |dsum l| * (dx + dv) := by positivity
    have k4 : 0 ≤ darc l * (t * (C₃ * exp C₃) * (dx + dv)) := by positivity
    rw [hC₄]; linarith
  have s1 := pow_le_pow_left₀ (norm_nonneg _) n1 2
  have s2 := pow_le_pow_left₀ (norm_nonneg _) n2 2
  have eN : N2 z z' = dx ^ 2 + dv ^ 2 := by rw [N2, hdx, hdv]
  rw [eN]
  have k5 : (dx + dv) ^ 2 ≤ 2 * (dx ^ 2 + dv ^ 2) := by nlinarith [sq_nonneg (dx - dv)]
  have k6 : t ^ 2 ≤ t := by nlinarith
  have k7 := mul_le_mul_of_nonneg_left k5 (by positivity : 0 ≤ 2 * t * C₄)
  have k8 := mul_le_mul_of_nonneg_left k5 (by positivity : 0 ≤ 2 * t ^ 2 * C₄ ^ 2)
  have k9 := mul_le_mul_of_nonneg_right k6 (by positivity : 0 ≤ 4 * C₄ ^ 2 * (dx ^ 2 + dv ^ 2))
  linarith

omit [MeasurableSpace E] [BorelSpace E] in
/-- The effect of the noise on one step: a linear term with mean zero, and terms of second order. -/
theorem step_noise (l : List Sub) (R : ℝ) {Cg : ℝ} (Cg0 : 0 ≤ Cg) : ∃ C, 0 ≤ C ∧ ∀ t, 0 ≤ t → t ≤ 1 → ∀ (s : E → E) (sg : E → ℝ) (a : ℝ),
    (∀ ζ y, ‖y‖ ≤ R + darc l → ‖gn s sg a ζ y‖ ≤ Cg * (1 + ‖ζ‖)) → (∀ ζ y y', ‖gn s sg a ζ y - gn s sg a ζ y'‖ ≤ Cg * (1 + ‖ζ‖) * ‖y - y'‖) →
      ∀ z : Phase E, ‖z.1‖ ≤ R → ∀ ζ, ∃ B₁ E₂ : E,
        (st (gn s sg a ζ) (l.map (scale t)) z).1 = (st (gn s sg a 0) (l.map (scale t)) z).1 + B₁ ∧
        ((st (gn s sg a ζ) (l.map (scale t)) z).2 : E) = (st (gn s sg a 0) (l.map (scale t)) z).2 +
          ((t * ksum l * (a * (cod E : ℝ)⁻¹ * sg z.1)) • tang ζ z.2 + E₂) ∧
        ‖B₁‖ ≤ 2 * (t ^ 2 * (C * (1 + ‖ζ‖) ^ 2)) ∧ ‖E₂‖ ≤ 2 * (t ^ 2 * (C * (1 + ‖ζ‖) ^ 2)) := by
  have D0 := darc_nonneg l
  have K0 := karc_nonneg l
  obtain ⟨C₁, hC₁⟩ : ∃ C₁, C₁ = darc l * (karc l * Cg) + karc l * (Cg * darc l + 4 * Cg ^ 2 * karc l) := ⟨_, rfl⟩
  have C₁0 : 0 ≤ C₁ := by rw [hC₁]; positivity
  refine ⟨C₁, C₁0, fun t t0 t1 s sg a F1 F2 z hz ζ => ?_⟩
  have td : t * darc l ≤ darc l := mul_le_of_le_one_left D0 t1
  have W : ∀ ξ : E, ‖(st (gn s sg a ξ) (l.map (scale t)) z).1 - z.1 - (t * dsum l) • (z.2 : E)‖ ≤ t ^ 2 * (C₁ * (1 + ‖ξ‖) ^ 2) ∧
      ‖((st (gn s sg a ξ) (l.map (scale t)) z).2 : E) - z.2 - (t * ksum l) • tang (gn s sg a ξ z.1) z.2‖ ≤ t ^ 2 * (C₁ * (1 + ‖ξ‖) ^ 2) := fun ξ => by
    have x0 := norm_nonneg ξ
    have rg : ∀ y, ‖y - z.1‖ ≤ darc l → ‖y‖ ≤ R + darc l := fun y hy => by
      have := norm_le_norm_add_norm_sub' y z.1; linarith
    have := word_dev (F := gn s sg a ξ) (x₀ := z.1) (u₀ := z.2) (G := Cg * (1 + ‖ξ‖)) (Λ := Cg * (1 + ‖ξ‖)) (ρ := darc l) t0
      (by positivity) (by positivity) (fun y hy => F1 ξ y (rg y hy)) (fun y _ => F2 ξ y z.1) l 0 0 z le_rfl le_rfl (by simp) (by simp)
      (by rw [zero_add]; exact td)
    obtain ⟨w1, w2⟩ := this
    have y1 : 1 + ‖ξ‖ ≤ (1 + ‖ξ‖) ^ 2 := by nlinarith
    refine ⟨w1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)), w2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
    · rw [hC₁]
      have k1 := mul_le_mul_of_nonneg_left y1 (by positivity : 0 ≤ darc l * (karc l * Cg))
      have k2 : 0 ≤ karc l * (Cg * darc l + 4 * Cg ^ 2 * karc l) * (1 + ‖ξ‖) ^ 2 := by positivity
      linarith
    · rw [hC₁]
      have k1 := mul_le_mul_of_nonneg_left y1 (by positivity : 0 ≤ karc l * (Cg * darc l))
      have k2 : 0 ≤ darc l * (karc l * Cg) * (1 + ‖ξ‖) ^ 2 := by positivity
      linarith
  obtain ⟨a1', a2'⟩ := W ζ
  obtain ⟨b1', b2'⟩ := W 0
  have k0 : t ^ 2 * (C₁ * (1 + ‖(0 : E)‖) ^ 2) ≤ t ^ 2 * (C₁ * (1 + ‖ζ‖) ^ 2) := by
    rw [norm_zero]; gcongr; exact norm_nonneg _
  obtain ⟨X, hX⟩ : ∃ X, X = st (gn s sg a ζ) (l.map (scale t)) z := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = st (gn s sg a 0) (l.map (scale t)) z := ⟨_, rfl⟩
  rw [← hX] at a1' a2' ⊢
  rw [← hY] at b1' b2' ⊢
  refine ⟨X.1 - Y.1, ((X.2 : E) - z.2 - (t * ksum l) • tang (gn s sg a ζ z.1) z.2) -
    ((Y.2 : E) - z.2 - (t * ksum l) • tang (gn s sg a 0 z.1) z.2), by abel, ?_, ?_, ?_⟩
  · have e : tang (gn s sg a ζ z.1) z.2 - tang (gn s sg a 0 z.1) z.2 = (a * (cod E : ℝ)⁻¹ * sg z.1) • tang ζ z.2 := by
      rw [tang_sub_field, ← tang_smul]; congr 1; unfold gn; module
    rw [mul_smul (t * ksum l), ← e]; module
  · have e : X.1 - Y.1 = (X.1 - z.1 - (t * dsum l) • (z.2 : E)) - (Y.1 - z.1 - (t * dsum l) • (z.2 : E)) := by abel
    rw [e]; refine (norm_sub_le _ _).trans ?_; linarith
  · refine (norm_sub_le _ _).trans ?_; linarith

omit [MeasurableSpace E] [BorelSpace E] in
/-- The square of a sum of a fixed part, a linear noise term and small terms. -/
theorem sq_expand {P₁ P₂ B₁ E₂ v : E} {θ R' C₁ κ t y : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (y1 : 1 ≤ y) (R0 : 0 ≤ R') (C0 : 0 ≤ C₁) (κ0 : 0 ≤ κ)
    (P1b : ‖P₁‖ ≤ 2 * R') (P2b : ‖P₂‖ ≤ 2) (θb : |θ| ≤ t * κ) (hv : ‖v‖ ≤ y ^ 2) (n1 : ‖B₁‖ ≤ 2 * (t ^ 2 * (C₁ * y ^ 2)))
    (n2 : ‖E₂‖ ≤ 2 * (t ^ 2 * (C₁ * y ^ 2))) : ‖P₁ + B₁‖ ^ 2 + ‖P₂ + (θ • v + E₂)‖ ^ 2 ≤
      ‖P₁‖ ^ 2 + ‖P₂‖ ^ 2 + 2 * θ * ⟪P₂, v⟫ + (8 * R' * C₁ + (2 * C₁) ^ 2 + 8 * C₁ + (κ + 2 * C₁) ^ 2) * t ^ 2 * y ^ 4 := by
  rw [norm_add_sq_real, norm_add_sq_real, inner_add_right P₂, inner_smul_right]
  have q0 : 0 ≤ t ^ 2 * (C₁ * y ^ 2) := by positivity
  have i1 : ⟪P₁, B₁⟫ ≤ 2 * R' * (2 * (t ^ 2 * (C₁ * y ^ 2))) := (real_inner_le_norm _ _).trans (mul_le_mul P1b n1 (norm_nonneg _) (by positivity))
  have i2 : ⟪P₂, E₂⟫ ≤ 2 * (2 * (t ^ 2 * (C₁ * y ^ 2))) := (real_inner_le_norm _ _).trans (mul_le_mul P2b n2 (norm_nonneg _) (by positivity))
  have i3 : ‖B₁‖ ^ 2 ≤ (2 * (t ^ 2 * (C₁ * y ^ 2))) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) n1 2
  have i4 : ‖θ • v + E₂‖ ≤ t * ((κ + 2 * C₁) * y ^ 2) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    have k1 : |θ| * ‖v‖ ≤ t * κ * y ^ 2 := mul_le_mul θb hv (norm_nonneg _) (by positivity)
    have k2 : t ^ 2 * (C₁ * y ^ 2) ≤ t * (C₁ * y ^ 2) := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    linarith
  have i5 : ‖θ • v + E₂‖ ^ 2 ≤ (t * ((κ + 2 * C₁) * y ^ 2)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) i4 2
  have y24 : y ^ 2 ≤ y ^ 4 := pow_le_pow_right₀ y1 (by norm_num)
  have t42 : t ^ 4 ≤ t ^ 2 := pow_le_pow_of_le_one t0 t1 (by norm_num)
  have j1 : t ^ 2 * (C₁ * y ^ 2) ≤ t ^ 2 * (C₁ * y ^ 4) := by gcongr
  have j2 := mul_le_mul_of_nonneg_left j1 (by positivity : 0 ≤ 8 * R')
  have j3 : (2 * (t ^ 2 * (C₁ * y ^ 2))) ^ 2 ≤ (2 * C₁) ^ 2 * t ^ 2 * y ^ 4 := by
    have : (2 * (t ^ 2 * (C₁ * y ^ 2))) ^ 2 = t ^ 4 * ((2 * C₁) ^ 2 * y ^ 4) := by ring
    rw [this]; have := mul_le_mul_of_nonneg_right t42 (by positivity : 0 ≤ (2 * C₁) ^ 2 * y ^ 4); linarith
  have j4 : (t * ((κ + 2 * C₁) * y ^ 2)) ^ 2 = (κ + 2 * C₁) ^ 2 * t ^ 2 * y ^ 4 := by ring
  rw [j4] at i5
  linarith

/-- One noisy step and one clean step from different starts, in mean square. -/
theorem step_mean (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (l : List Sub) {R sb Ls : ℝ} (R0 : 0 ≤ R) (sb0 : 0 ≤ sb) (Ls0 : 0 ≤ Ls) :
    ∃ C, 0 ≤ C ∧ ∀ t, 0 ≤ t → t ≤ 1 → ∀ sg : E → ℝ, (∀ x, |sg x| ≤ sb) → (∀ x y, |sg x - sg y| ≤ Ls * ‖x - y‖) → ∀ a : ℝ, 0 ≤ a → a ≤ 2 →
      ∀ z z' : Phase E, ‖z.1‖ ≤ R → ‖z'.1‖ ≤ R →
        ∫⁻ ζ, ENNReal.ofReal (N2 (st (gn (scr L) sg a ζ) (l.map (scale t)) z) (st (gn (scr L) sg a 0) (l.map (scale t)) z')) ∂stdGaussian E ≤
          ENNReal.ofReal ((1 + C * t) * N2 z z' + C * t ^ 2) := by
  have D0 := darc_nonneg l
  obtain ⟨R', hR'⟩ : ∃ R', R' = R + darc l := ⟨_, rfl⟩
  have R'0 : 0 ≤ R' := by rw [hR']; positivity
  obtain ⟨Cg, Cg0, hC⟩ := field_bd h hD R'0 sb0 Ls0
  obtain ⟨m4, hm4⟩ : ∃ m4, m4 = ∫ ζ : E, (1 + ‖ζ‖) ^ 4 ∂stdGaussian E := ⟨_, rfl⟩
  have m40 : 0 ≤ m4 := by rw [hm4]; exact integral_nonneg fun ζ => by positivity
  obtain ⟨C₁, C₁0, H1⟩ := step_noise (E := E) l R Cg0
  obtain ⟨C₄, C₄0, H4⟩ := step_clean (E := E) l R Cg0
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = |ksum l| * (2 * sb) := ⟨_, rfl⟩
  have κ0 : 0 ≤ κ := by rw [hκ]; positivity
  obtain ⟨C₂, hC₂⟩ : ∃ C₂, C₂ = 8 * R' * C₁ + (2 * C₁) ^ 2 + 8 * C₁ + (κ + 2 * C₁) ^ 2 := ⟨_, rfl⟩
  have C₂0 : 0 ≤ C₂ := by rw [hC₂]; positivity
  refine ⟨C₄ + C₂ * m4, by positivity, fun t t0 t1 sg h1 h2 a a0 a1 z z' hz hz' => ?_⟩
  have F := hC sg h1 h2 a a0 a1
  rw [hR'] at F
  have td : t * darc l ≤ darc l := mul_le_of_le_one_left D0 t1
  have clean := H4 t t0 t1 (gn (scr L) sg a 0) (fun y hy => by have := (F 0).1 y hy; simpa using this)
    (fun y y' => by have := (F 0).2 y y'; simpa using this) z z' hz hz'
  have B := H1 t t0 t1 (scr L) sg a (fun ζ => (F ζ).1) (fun ζ => (F ζ).2) z hz
  obtain ⟨Y, hY⟩ : ∃ Y, Y = st (gn (scr L) sg a 0) (l.map (scale t)) z := ⟨_, rfl⟩
  obtain ⟨Y', hY'⟩ : ∃ Y', Y' = st (gn (scr L) sg a 0) (l.map (scale t)) z' := ⟨_, rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = t * ksum l * (a * (cod E : ℝ)⁻¹ * sg z.1) := ⟨_, rfl⟩
  rw [← hY, ← hθ] at B
  rw [← hY, ← hY'] at clean
  rw [← hY']
  have c0 : 0 ≤ (cod E : ℝ)⁻¹ := by positivity
  have c1 := cod_inv hD
  have θb : |θ| ≤ t * κ := by
    rw [hθ, hκ, abs_mul, abs_mul, abs_of_nonneg t0, mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) t0
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ a * (cod E : ℝ)⁻¹)]
    exact mul_le_mul (by nlinarith) (h1 _) (abs_nonneg _) (by norm_num)
  obtain ⟨P₁, hP₁⟩ : ∃ P₁ : E, P₁ = Y.1 - Y'.1 := ⟨_, rfl⟩
  obtain ⟨P₂, hP₂⟩ : ∃ P₂ : E, P₂ = (Y.2 : E) - Y'.2 := ⟨_, rfl⟩
  have P1b : ‖P₁‖ ≤ 2 * R' := by
    have d1 := st_disp (F := gn (scr L) sg a 0) l t0 z
    have d2 := st_disp (F := gn (scr L) sg a 0) l t0 z'
    rw [← hY] at d1
    rw [← hY'] at d2
    have n1 := norm_le_norm_add_norm_sub' Y.1 z.1
    have n2 := norm_le_norm_add_norm_sub' Y'.1 z'.1
    rw [hP₁]; refine (norm_sub_le _ _).trans ?_; linarith
  have P2b : ‖P₂‖ ≤ 2 := by
    rw [hP₂]; refine (norm_sub_le _ _).trans ?_; rw [norm_dir, norm_dir]; norm_num
  have pt : ∀ ζ, N2 (st (gn (scr L) sg a ζ) (l.map (scale t)) z) Y' ≤ ‖P₁‖ ^ 2 + ‖P₂‖ ^ 2 + 2 * θ * ⟪P₂, tang ζ z.2⟫ + C₂ * t ^ 2 * (1 + ‖ζ‖) ^ 4 := fun ζ => by
    obtain ⟨B₁, E₂, e1, e2, n1, n2⟩ := B ζ
    have z0 := norm_nonneg ζ
    have e3 : (st (gn (scr L) sg a ζ) (l.map (scale t)) z).1 - Y'.1 = P₁ + B₁ := by rw [e1, hP₁]; abel
    have e4 : ((st (gn (scr L) sg a ζ) (l.map (scale t)) z).2 : E) - Y'.2 = P₂ + (θ • tang ζ z.2 + E₂) := by rw [e2, hP₂]; abel
    rw [N2, e3, e4, hC₂]
    exact sq_expand t0 t1 (by linarith) R'0 C₁0 κ0 P1b P2b θb ((norm_tang_le ζ (norm_dir _)).trans (by nlinarith)) n1 n2
  -- the mean
  have iq : Integrable (fun ζ : E => (1 + ‖ζ‖) ^ 4) (stdGaussian E) := int4
  have it : Integrable (fun ζ : E => ⟪P₂, tang ζ z.2⟫) (stdGaussian E) := by
    refine (iq.const_mul ‖P₂‖).mono' (by unfold tang; fun_prop) (.of_forall fun ζ => ?_)
    refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ((norm_tang_le ζ (norm_dir _)).trans ?_) (norm_nonneg _))
    have := norm_nonneg ζ
    have : 1 ≤ 1 + ‖ζ‖ := by linarith
    exact (by linarith : ‖ζ‖ ≤ 1 + ‖ζ‖).trans (le_self_pow₀ this (by norm_num))
  have i1 : Integrable (fun ζ : E => 2 * θ * ⟪P₂, tang ζ z.2⟫) (stdGaussian E) := it.const_mul _
  have i2 : Integrable (fun ζ : E => C₂ * t ^ 2 * (1 + ‖ζ‖) ^ 4) (stdGaussian E) := iq.const_mul _
  have i0 : Integrable (fun ζ : E => ‖P₁‖ ^ 2 + ‖P₂‖ ^ 2 + 2 * θ * ⟪P₂, tang ζ z.2⟫) (stdGaussian E) := (integrable_const _).add i1
  refine (lintegral_mono fun ζ => ENNReal.ofReal_le_ofReal (pt ζ)).trans ?_
  have i3 : Integrable (fun ζ : E => ‖P₁‖ ^ 2 + ‖P₂‖ ^ 2 + 2 * θ * ⟪P₂, tang ζ z.2⟫ + C₂ * t ^ 2 * (1 + ‖ζ‖) ^ 4) (stdGaussian E) := i0.add i2
  rw [← ofReal_integral_eq_lintegral_ofReal i3 (.of_forall fun ζ => (N2_nonneg _ _).trans (pt ζ))]
  refine ENNReal.ofReal_le_ofReal ?_
  have s1 : ∫ ζ, (‖P₁‖ ^ 2 + ‖P₂‖ ^ 2 + 2 * θ * ⟪P₂, tang ζ z.2⟫ + C₂ * t ^ 2 * (1 + ‖ζ‖) ^ 4) ∂stdGaussian E =
      ‖P₁‖ ^ 2 + ‖P₂‖ ^ 2 + C₂ * t ^ 2 * m4 := by
    rw [integral_add i0 i2, integral_add (integrable_const _) i1, integral_const_mul, integral_const_mul, mean_tang, hm4]
    simp
  rw [s1]
  have cl : ‖P₁‖ ^ 2 + ‖P₂‖ ^ 2 ≤ (1 + C₄ * t) * N2 z z' := by rw [hP₁, hP₂]; exact clean
  have : 0 ≤ C₂ * m4 * t * N2 z z' := mul_nonneg (by positivity) (N2_nonneg _ _)
  have : 0 ≤ C₄ * t ^ 2 := by positivity
  linarith

/-- The admissible noise levels: measurable, bounded by `sb` and Lipschitz with constant `Ls`. -/
structure Lev (sg : E → ℝ) (sb Ls : ℝ) : Prop where
  meas : Measurable sg
  bd : ∀ x, |sg x| ≤ sb
  lip : ∀ x y, |sg x - sg y| ≤ Ls * ‖x - y‖

theorem meas_N2 {A : Type*} [MeasurableSpace A] {f g : A → Phase E} (hf : Measurable f) (hg : Measurable g) : Measurable fun a => N2 (f a) (g a) := by
  unfold N2
  have h1 : Measurable fun a => (f a).1 := measurable_fst.comp hf
  have h2 : Measurable fun a => (g a).1 := measurable_fst.comp hg
  have h3 : Measurable fun a => ((f a).2 : E) := measurable_subtype_coe.comp (measurable_snd.comp hf)
  have h4 : Measurable fun a => ((g a).2 : E) := measurable_subtype_coe.comp (measurable_snd.comp hg)
  exact ((h1.sub h2).norm.pow_const 2).add ((h3.sub h4).norm.pow_const 2)

/-- The noisy trajectory and the clean one (`ω = 0`) from different starts, in mean square. -/
theorem near (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (l : List Sub) {R sb Ls : ℝ} (R0 : 0 ≤ R) (sb0 : 0 ≤ sb) (Ls0 : 0 ≤ Ls) :
    ∃ C, 0 ≤ C ∧ ∀ t, 0 ≤ t → t ≤ 1 → ∀ sg : E → ℝ, Lev sg sb Ls → ∀ a : ℝ, 0 ≤ a → a ≤ 2 → ∀ (K : ℕ) (z z' : Phase E),
      ‖z.1‖ + K * (t * darc l) ≤ R → ‖z'.1‖ + K * (t * darc l) ≤ R →
        ∫⁻ ω, ENNReal.ofReal (N2 (run (gn (scr L) sg a) (moves (l.map (scale t)) ω) z)
            (run (gn (scr L) sg a) (moves (l.map (scale t)) fun _ : Fin K => 0) z')) ∂noise E K ≤
          ENNReal.ofReal (exp (C * t * K) * (N2 z z' + K * (C * t ^ 2))) := by
  obtain ⟨C, C0, H⟩ := step_mean h hD l R0 sb0 Ls0
  refine ⟨C, C0, fun t t0 t1 sg hs a a0 a1 K => ?_⟩
  have mg := meas_gn (s := scr L) h.contScr.continuous.measurable hs.meas a
  have D0 := mul_nonneg t0 (darc_nonneg l)
  induction K with
  | zero => intro z z' _ _; simp [moves_zero, run]
  | succ K ih =>
    intro z z' hz hz'
    push_cast at hz hz'
    have KD : 0 ≤ (K : ℝ) * (t * darc l) := by positivity
    have mR : Measurable fun ω : Fin (K + 1) → E => ENNReal.ofReal (N2 (run (gn (scr L) sg a) (moves (l.map (scale t)) ω) z)
        (run (gn (scr L) sg a) (moves (l.map (scale t)) fun _ : Fin (K + 1) => 0) z')) :=
      (meas_N2 ((measurable_moves mg _ _).1.comp (measurable_const.prodMk measurable_id)) measurable_const).ennreal_ofReal
    rw [noise_succ mR]
    have st1 : ∀ (ζ : E) (ω : Fin K → E), run (gn (scr L) sg a) (moves (l.map (scale t)) (Fin.cons ζ ω : Fin (K + 1) → E)) z =
        run (gn (scr L) sg a) (moves (l.map (scale t)) ω) (st (gn (scr L) sg a ζ) (l.map (scale t)) z) := fun ζ ω => by
      rw [(run_succ (g := gn (scr L) sg a) (l.map (scale t)) (Fin.cons ζ ω) z).1]; simp only [Fin.cons_zero, Fin.cons_succ]
    have st2 : run (gn (scr L) sg a) (moves (l.map (scale t)) fun _ : Fin (K + 1) => (0 : E)) z' =
        run (gn (scr L) sg a) (moves (l.map (scale t)) fun _ : Fin K => 0) (st (gn (scr L) sg a 0) (l.map (scale t)) z') :=
      (run_succ (g := gn (scr L) sg a) (l.map (scale t)) (fun _ => (0 : E)) z').1
    simp only [st1, st2]
    have disp : ∀ (F : E → E) (y : Phase E), ‖y.1‖ + (K + 1) * (t * darc l) ≤ R → ‖(st F (l.map (scale t)) y).1‖ + K * (t * darc l) ≤ R := fun F y hy => by
      have d1 := st_disp (F := F) l t0 y
      have := norm_le_norm_add_norm_sub' (st F (l.map (scale t)) y).1 y.1
      linarith
    obtain ⟨e, he⟩ : ∃ e, e = exp (C * t * K) := ⟨_, rfl⟩
    have e0 : 0 < e := by rw [he]; exact exp_pos _
    have n0 := N2_nonneg z z'
    have q0 : 0 ≤ (K : ℝ) * (C * t ^ 2) := by positivity
    calc _ ≤ ∫⁻ ζ, ENNReal.ofReal e * (ENNReal.ofReal (N2 (st (gn (scr L) sg a ζ) (l.map (scale t)) z) (st (gn (scr L) sg a 0) (l.map (scale t)) z')) +
          ENNReal.ofReal (K * (C * t ^ 2))) ∂stdGaussian E := by
          refine lintegral_mono fun ζ => (ih _ _ (disp _ _ hz) (disp _ _ hz')).trans (le_of_eq ?_)
          rw [← he, ENNReal.ofReal_mul e0.le, ENNReal.ofReal_add (N2_nonneg _ _) q0]
      _ = ENNReal.ofReal e * (∫⁻ ζ, ENNReal.ofReal (N2 (st (gn (scr L) sg a ζ) (l.map (scale t)) z) (st (gn (scr L) sg a 0) (l.map (scale t)) z')) ∂stdGaussian E +
          ENNReal.ofReal (K * (C * t ^ 2))) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
      _ ≤ ENNReal.ofReal e * (ENNReal.ofReal ((1 + C * t) * N2 z z' + C * t ^ 2) + ENNReal.ofReal (K * (C * t ^ 2))) := by
          gcongr
          exact H t t0 t1 sg hs.bd hs.lip a a0 a1 z z' (by linarith) (by linarith)
      _ ≤ _ := by
          rw [← ENNReal.ofReal_add (by positivity) q0, ← ENNReal.ofReal_mul e0.le]
          refine ENNReal.ofReal_le_ofReal ?_
          have e1 : exp (C * t * ((K + 1 : ℕ) : ℝ)) = e * exp (C * t) := by rw [he, ← exp_add]; push_cast; ring_nf
          have e2 := add_one_le_exp (C * t)
          have e3 : 1 ≤ exp (C * t) := one_le_exp (by positivity)
          rw [e1, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ e0.le
          push_cast
          have k1 := mul_le_mul_of_nonneg_right e2 n0
          have k2 := le_mul_of_one_le_left (by positivity : 0 ≤ ((K : ℝ) + 1) * (C * t ^ 2)) e3
          linarith

/-- The distance of the noisy and the clean end point is `O(h)` in mean square, uniformly on bounded sets. -/
theorem near_end (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (l : List Sub) {R S sb Ls : ℝ} (R0 : 0 ≤ R) (S0 : 0 ≤ S) (sb0 : 0 ≤ sb)
    (Ls0 : 0 ≤ Ls) : ∃ C, 0 ≤ C ∧ ∀ K : ℕ, 0 < K → S ≤ K → ∀ sg : E → ℝ, Lev sg sb Ls → ∀ a : ℝ, 0 ≤ a → a ≤ 2 → ∀ z : Phase E, ‖z.1‖ ≤ R →
      ∀ k ≤ K, ∫⁻ ω, ENNReal.ofReal (N2 (run (gn (scr L) sg a) (moves (l.map (scale (S / K))) ω) z)
        (run (gn (scr L) sg a) (moves (l.map (scale (S / K))) fun _ : Fin k => 0) z)) ∂noise E k ≤ ENNReal.ofReal (C * (S / K)) := by
  obtain ⟨C, C0, H⟩ := near h hD l (R := R + S * darc l) (by have := darc_nonneg l; positivity) sb0 Ls0
  refine ⟨exp (C * S) * (S * C), by positivity, fun K hK hS sg hs a a0 a1 z hz k hk => ?_⟩
  have K0 : (0 : ℝ) < K := by exact_mod_cast hK
  have kK : (k : ℝ) ≤ K := by exact_mod_cast hk
  have t0 : 0 ≤ S / K := by positivity
  have t1 : S / K ≤ 1 := by rw [div_le_one K0]; exact hS
  have kt : (k : ℝ) * (S / K) ≤ S := by
    calc (k : ℝ) * (S / K) ≤ K * (S / K) := by gcongr
      _ = S := by field_simp
  have rg : ‖z.1‖ + k * (S / K * darc l) ≤ R + S * darc l := by
    have := mul_le_mul_of_nonneg_right kt (darc_nonneg l); linarith
  refine (H (S / K) t0 t1 sg hs a a0 a1 k z z rg rg).trans (ENNReal.ofReal_le_ofReal ?_)
  have e : N2 z z = 0 := by simp [N2]
  rw [e, zero_add]
  have e1 : exp (C * (S / K) * k) ≤ exp (C * S) := exp_le_exp.mpr (by have := mul_le_mul_of_nonneg_left kt C0; linarith)
  calc exp (C * (S / K) * k) * (k * (C * (S / K) ^ 2)) = exp (C * (S / K) * k) * (k * (S / K) * C * (S / K)) := by ring
    _ ≤ exp (C * S) * (S * C * (S / K)) := by gcongr
    _ = _ := by ring

/-- The dependence of a noisy trajectory on the start, with the noise in the constant. -/
theorem run_lip (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (l : List Sub) {R S sb Ls : ℝ} (R0 : 0 ≤ R) (S0 : 0 ≤ S) (sb0 : 0 ≤ sb)
    (Ls0 : 0 ≤ Ls) : ∃ C, 0 ≤ C ∧ ∀ K : ℕ, 0 < K → ∀ sg : E → ℝ, Lev sg sb Ls → ∀ a : ℝ, 0 ≤ a → a ≤ 2 → ∀ (ω : Fin K → E) (z z' : Phase E),
      ‖z.1‖ ≤ R → ‖z'.1‖ ≤ R → ‖(run (gn (scr L) sg a) (moves (l.map (scale (S / K))) ω) z).1 - (run (gn (scr L) sg a) (moves (l.map (scale (S / K))) ω) z').1‖ +
        ‖((run (gn (scr L) sg a) (moves (l.map (scale (S / K))) ω) z).2 : E) - (run (gn (scr L) sg a) (moves (l.map (scale (S / K))) ω) z').2‖ ≤
          exp (C * (1 + S / K * ∑ k, ‖ω k‖)) * (‖z.1 - z'.1‖ + ‖(z.2 : E) - z'.2‖) := by
  have D0 := darc_nonneg l
  have K0' := karc_nonneg l
  obtain ⟨Cg, Cg0, hC⟩ := field_bd h hD (R := R + S * darc l) (by positivity) sb0 Ls0
  refine ⟨S * (darc l + karc l * (3 * Cg)) + karc l * (3 * Cg), by positivity, fun K hK sg hs a a0 a1 ω z z' hz hz' => ?_⟩
  have K0 : (0 : ℝ) < K := by exact_mod_cast hK
  have t0 : 0 ≤ S / K := by positivity
  have F := hC sg hs.bd hs.lip a a0 a1
  obtain ⟨j1, j2, -⟩ := moves_ex (fun ζ : E => Cg * (1 + ‖ζ‖)) (fun ζ : E => Cg * (1 + ‖ζ‖)) l t0 K ω
  have Kt : (K : ℝ) * (S / K * darc l) = S * darc l := by field_simp
  obtain ⟨r1, -, -⟩ := run_dev (g := gn (scr L) sg a) (G := fun ζ => Cg * (1 + ‖ζ‖)) (Λ := fun ζ => Cg * (1 + ‖ζ‖)) (fun _ => by positivity)
    (fun _ => by positivity) (x₀ := 0) (ρ := R + S * darc l) (fun ζ y hy => (F ζ).1 y (by simpa using hy)) (fun ζ y y' _ _ => (F ζ).2 y y')
    (moves (l.map (scale (S / K))) ω) z z' (by rw [j2, Kt, sub_zero]; linarith) (by rw [j2, Kt, sub_zero]; linarith)
  refine r1.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (by positivity))
  rw [j1]
  obtain ⟨Y, hY⟩ : ∃ Y, Y = S / K * ∑ k, ‖ω k‖ := ⟨_, rfl⟩
  have Y0 : 0 ≤ Y := by rw [hY]; exact mul_nonneg t0 (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have e : ∑ k, S / K * (darc l + karc l * (2 * (Cg * (1 + ‖ω k‖)) + Cg * (1 + ‖ω k‖))) = S * (darc l + karc l * (3 * Cg)) + karc l * (3 * Cg) * Y := by
    rw [hY, Finset.mul_sum, Finset.mul_sum]
    have e1 : ∀ k : Fin K, S / K * (darc l + karc l * (2 * (Cg * (1 + ‖ω k‖)) + Cg * (1 + ‖ω k‖))) =
        S / K * (darc l + karc l * (3 * Cg)) + karc l * (3 * Cg) * (S / K * ‖ω k‖) := fun k => by ring
    simp only [e1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    congr 1; field_simp
  rw [e, ← hY]
  have : 0 ≤ S * (darc l + karc l * (3 * Cg)) * Y := by positivity
  nlinarith [mul_nonneg K0' Cg0]

/-- A trajectory with the same noise in all steps. -/
theorem run_rep {B : Type*} (g : B → E → E) (T : List Sub) (c : B) (K : ℕ) (z : Phase E) :
    run g (moves T fun _ : Fin K => c) z = (st (g c) T)^[K] z := by
  induction K generalizing z with
  | zero => rfl
  | succ K ih => rw [(run_succ (g := g) T (fun _ => c) z).1, Function.iterate_succ_apply]; exact ih _

end mean

end RTS.BiasPath
