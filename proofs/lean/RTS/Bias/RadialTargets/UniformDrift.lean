import RTS.Bias.RadialTargets.FreshBatchTrajectories
import RTS.Dynamics.GaussianPlane.RefreshedCosineLaw

/-!
# A drift condition that is uniform in the step size and in the noise (paper: `lem:gc-drift`(i))

Far from the origin the score `s(x₀)` is large and points inwards. Along a trajectory of length `S` the velocity turns towards `e = s(x₀)/|s(x₀)|`
after a path length `O(1/|s(x₀)|)`, unless it starts close to `-e`. `kick_al` is the estimate for one kick, `pass` for one step, and `track` for
the trajectory: the position moves by at least `S - A(1 - u₀·e) - (A + h) Σ ε_k` along `e`, where `ε_k` contains the noise of step `k`. So `|x|`
decreases by a fixed amount with a probability close to one, which gives `Drift` for `e^{λ|x|}` with constants that do not depend on `K` and `σ`.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace RTS.BiasDrift

open Sampler FlowSteps AvgKick BiasHarris BiasKernel BiasMain BiasRun BiasTame ShadowThm

section det

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `1 - u·e`. -/
noncomputable def dv (e : E) (u : Dir E) : ℝ := 1 - ⟪(u : E), e⟫

theorem dv_nonneg {e : E} (he : ‖e‖ = 1) (u : Dir E) : 0 ≤ dv e u := by
  have := real_inner_le_norm (u : E) e
  rw [norm_dir, he, one_mul] at this
  unfold dv; linarith

theorem dv_le {e : E} (he : ‖e‖ = 1) (u : Dir E) : dv e u ≤ 2 := by
  have := (abs_le.mp (abs_real_inner_le_norm (u : E) e)).1
  rw [norm_dir, he, one_mul] at this
  unfold dv; linarith

/-- One kick with the field `σ₀ e + d`. -/
theorem kick_al {e : E} (he : ‖e‖ = 1) {θ σ₀ G κ : ℝ} (θ0 : 0 ≤ θ) (s0 : 0 < σ₀) {d : E} (hd : ‖d‖ ≤ G) (κ0 : 0 ≤ κ) (u : Dir E)
    (hz : dv e u + θ * G ^ 2 / (2 * σ₀) ≤ 2 - κ) :
    dv e (KK (θ • (σ₀ • e + d)) u) ≤ dv e u + θ * G ^ 2 / (2 * σ₀) ∧
      dv e (KK (θ • (σ₀ • e + d)) u) ≤ exp (-(θ * σ₀ * κ / 2)) * dv e u + θ * G ^ 2 / (2 * σ₀) := by
  obtain ⟨w, hw⟩ : ∃ w, w = θ • (σ₀ • e + d) := ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε, ε = θ * G ^ 2 / (2 * σ₀) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = θ * σ₀ * κ / 2 := ⟨_, rfl⟩
  have ε0 : 0 ≤ ε := by rw [hε]; positivity
  have β0 : 0 ≤ β := by rw [hβ]; positivity
  rw [← hw, ← hε, ← hβ]; rw [← hε] at hz
  let ζ : ℝ → ℝ := fun t => dv e (KK (t • w) u)
  have ζ0 : ζ 0 = dv e u := by simp only [ζ]; rw [zero_smul, KK_zero]
  have ζ1 : ζ 1 = dv e (KK w u) := by simp only [ζ]; rw [one_smul]
  have dζ : ∀ t, HasDerivAt ζ (-⟪w - ⟪(KK (t • w) u : E), w⟫ • (KK (t • w) u : E), e⟫) t := fun t => by
    have h1 := ((hasDerivAt_KK w u t).inner ℝ (hasDerivAt_const t e)).const_sub 1
    rw [inner_zero_right, zero_add] at h1
    exact h1
  have bound : ∀ t, -⟪w - ⟪(KK (t • w) u : E), w⟫ • (KK (t • w) u : E), e⟫ ≤ -(θ * σ₀ / 2) * (ζ t * (2 - ζ t)) + ε := fun t => by
    obtain ⟨U, hU⟩ : ∃ U : Dir E, U = KK (t • w) u := ⟨_, rfl⟩
    have z : ζ t = 1 - ⟪(U : E), e⟫ := by simp only [ζ, dv, hU]
    rw [← hU, z]
    obtain ⟨p, hp⟩ : ∃ p, p = ⟪(U : E), e⟫ := ⟨_, rfl⟩
    have n1 : ‖e - p • (U : E)‖ ^ 2 = 1 - p ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, norm_dir, mul_one, Real.norm_eq_abs, sq_abs, he, inner_smul_right, real_inner_comm, ← hp]; ring
    obtain ⟨y, hy⟩ : ∃ y, y = ‖e - p • (U : E)‖ := ⟨_, rfl⟩
    have y0 : 0 ≤ y := by rw [hy]; exact norm_nonneg _
    rw [← hy] at n1
    have i1 : -(G * y) ≤ ⟪d, e - p • (U : E)⟫ := by
      have h1 := (abs_le.mp (abs_real_inner_le_norm d (e - p • (U : E)))).1
      have h2 : ‖d‖ * ‖e - p • (U : E)‖ ≤ G * y := by rw [hy]; exact mul_le_mul_of_nonneg_right hd (norm_nonneg _)
      linarith
    have ex : ⟪w - ⟪(U : E), w⟫ • (U : E), e⟫ = θ * (σ₀ * (1 - p ^ 2) + ⟪d, e - p • (U : E)⟫) := by
      have ee : ⟪e, e⟫ = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, he]; norm_num
      rw [hw]
      simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, real_inner_smul_left, inner_smul_right, ee, ← hp]
      rw [real_inner_comm (U : E) d]; ring
    rw [ex, ← hp]
    have am : G * y ≤ σ₀ * y ^ 2 / 2 + G ^ 2 / (2 * σ₀) := by
      have : 0 ≤ (σ₀ * y - G) ^ 2 / (2 * σ₀) := by positivity
      have e2 : (σ₀ * y - G) ^ 2 / (2 * σ₀) = σ₀ * y ^ 2 / 2 - G * y + G ^ 2 / (2 * σ₀) := by field_simp; ring
      linarith
    have key : σ₀ / 2 * (1 - p ^ 2) - G ^ 2 / (2 * σ₀) ≤ σ₀ * (1 - p ^ 2) + ⟪d, e - p • (U : E)⟫ := by rw [← n1]; linarith
    have := mul_le_mul_of_nonneg_left key θ0
    have e3 : -(θ * σ₀ / 2) * ((1 - p) * (2 - (1 - p))) + ε = -(θ * (σ₀ / 2 * (1 - p ^ 2) - G ^ 2 / (2 * σ₀))) := by rw [hε]; ring
    rw [e3]; linarith
  have zn : ∀ t, 0 ≤ ζ t := fun t => dv_nonneg he _
  have z2 : ∀ t, ζ t ≤ 2 := fun t => dv_le he _
  have up : ∀ t, 0 ≤ t → ζ t ≤ ζ 0 + ε * t := fun t t0 => by
    have an : AntitoneOn (fun t => ζ t - ε * t) (Icc 0 t) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t) (fun r _ => ?_) (fun r _ => ?_) fun r _ => ?_
      · exact ((dζ r).fun_sub ((hasDerivAt_id' r).const_mul ε)).continuousAt.continuousWithinAt
      · exact ((dζ r).fun_sub ((hasDerivAt_id' r).const_mul ε)).differentiableAt.differentiableWithinAt
      · rw [((dζ r).fun_sub ((hasDerivAt_id' r).const_mul ε)).deriv]
        have := bound r
        have p1 : 0 ≤ θ * σ₀ / 2 * (ζ r * (2 - ζ r)) := mul_nonneg (by positivity) (mul_nonneg (zn r) (by linarith [z2 r]))
        linarith
    have := an (left_mem_Icc.mpr t0) (right_mem_Icc.mpr t0) t0
    simp only [mul_zero, sub_zero] at this
    linarith
  rw [← ζ0, ← ζ1]
  rw [← ζ0] at hz
  refine ⟨by simpa using up 1 zero_le_one, ?_⟩
  have dH : ∀ t, HasDerivAt (fun t => exp (β * t) * ζ t - ε * exp β * t)
      (exp (β * t) * (β * ζ t + -⟪w - ⟪(KK (t • w) u : E), w⟫ • (KK (t • w) u : E), e⟫) - ε * exp β) t := fun t => by
    have h1 := (((hasDerivAt_id' t).const_mul β).exp.fun_mul (dζ t)).fun_sub ((hasDerivAt_id' t).const_mul (ε * exp β))
    refine h1.congr_deriv ?_
    ring
  have an : AntitoneOn (fun t => exp (β * t) * ζ t - ε * exp β * t) (Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) (fun r _ => (dH r).continuousAt.continuousWithinAt)
      (fun r _ => (dH r).differentiableAt.differentiableWithinAt) fun r hr => ?_
    rw [interior_Icc] at hr
    rw [(dH r).deriv]
    have b := bound r
    have u1 : ζ r ≤ 2 - κ := (up r hr.1.le).trans (by nlinarith [hr.2])
    have p1 : κ * ζ r ≤ ζ r * (2 - ζ r) := by rw [mul_comm κ]; exact mul_le_mul_of_nonneg_left (by linarith) (zn r)
    have p2 : β * ζ r ≤ θ * σ₀ / 2 * (ζ r * (2 - ζ r)) := by
      rw [hβ]
      have := mul_le_mul_of_nonneg_left p1 (by positivity : 0 ≤ θ * σ₀ / 2)
      linarith
    have p3 : β * ζ r + -⟪w - ⟪(KK (r • w) u : E), w⟫ • (KK (r • w) u : E), e⟫ ≤ ε := by linarith
    have p4 : exp (β * r) ≤ exp β := exp_le_exp.mpr (by nlinarith [hr.2])
    have p5 := mul_le_mul_of_nonneg_left p3 (exp_pos (β * r)).le
    have p6 := mul_le_mul_of_nonneg_right p4 ε0
    linarith
  have f := an (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [mul_zero, exp_zero, one_mul, sub_zero, mul_one] at f
  have e4 : exp (-β) * exp β = 1 := by rw [← exp_add]; simp
  have := mul_le_mul_of_nonneg_left f (exp_pos (-β)).le
  have e5 : exp (-β) * (exp β * ζ 1 - ε * exp β) = ζ 1 - ε := by linear_combination (ζ 1 - ε) * e4
  linarith

/-- Drifts and kicks with nonnegative arcs. -/
def Pos : List Sub → Prop
  | [] => True
  | .drift a :: l => 0 ≤ a ∧ Pos l
  | .kick a :: l => 0 ≤ a ∧ Pos l

theorem Pos.dsum {l : List Sub} (h : Pos l) : darc l = dsum l := by
  induction l with
  | nil => rfl
  | cons m l ih => cases m <;> simp only [darc, FlowSteps.dsum] <;> [rw [ih h.2, abs_of_nonneg h.1]; exact ih h.2]

theorem Pos.ksum {l : List Sub} (h : Pos l) : 0 ≤ ksum l := by
  induction l with
  | nil => exact le_rfl
  | cons m l ih => cases m <;> simp only [FlowSteps.ksum] <;> [exact ih h.2; exact add_nonneg h.1 (ih h.2)]

theorem pos_DKD : Pos (DKD 1) := by simp only [DKD, Pos]; norm_num
theorem pos_KDK : Pos (KDK 1) := by simp only [KDK, Pos]; norm_num

/-- One step. -/
theorem pass {e x₀ : E} (he : ‖e‖ = 1) {c σ₀ G κ S h : ℝ} (c0 : 0 ≤ c) (s0 : 0 < σ₀) (κ0 : 0 ≤ κ) (h0 : 0 ≤ h) {F : E → E}
    (hF : ∀ y, ‖y - x₀‖ ≤ S → ∃ d, ‖d‖ ≤ G ∧ F y = c • (σ₀ • e + d)) (l : List Sub) (hl : Pos l) : ∀ z : Phase E,
    ‖z.1 - x₀‖ + h * darc l ≤ S → dv e z.2 + h * c * G ^ 2 / (2 * σ₀) * ksum l ≤ 2 - κ →
    dv e (st F (l.map (scale h)) z).2 ≤ exp (-(h * c * σ₀ * κ / 2) * ksum l) * dv e z.2 + h * c * G ^ 2 / (2 * σ₀) * ksum l ∧
      h * darc l - ⟪(st F (l.map (scale h)) z).1 - z.1, e⟫ ≤ h * darc l * (dv e z.2 + h * c * G ^ 2 / (2 * σ₀) * ksum l) := by
  obtain ⟨ε, hε⟩ : ∃ ε, ε = h * c * G ^ 2 / (2 * σ₀) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = h * c * σ₀ * κ / 2 := ⟨_, rfl⟩
  have ε0 : 0 ≤ ε := by rw [hε]; positivity
  have β0 : 0 ≤ β := by rw [hβ]; positivity
  rw [← hε, ← hβ]
  induction l with
  | nil => intro z _ _; simp [st, run, FlowSteps.ksum, darc]
  | cons m l ih =>
    intro z h1 h2
    cases m with
    | drift a =>
      obtain ⟨a0, hl'⟩ := hl
      simp only [darc, FlowSteps.ksum, abs_of_nonneg a0] at h1 h2 ⊢
      have e1 : st F ((Sub.drift a :: l).map (scale h)) z = st F (l.map (scale h)) (z.1 + (h * a) • (z.2 : E), z.2) := rfl
      have n1 : ‖(h * a) • (z.2 : E)‖ = h * a := by rw [norm_smul, norm_dir, mul_one, Real.norm_of_nonneg (by positivity)]
      obtain ⟨i1, i2⟩ := ih hl' (z.1 + (h * a) • (z.2 : E), z.2) (by
        have e2 : z.1 + (h * a) • (z.2 : E) - x₀ = (z.1 - x₀) + (h * a) • (z.2 : E) := by abel
        change ‖z.1 + (h * a) • (z.2 : E) - x₀‖ + h * darc l ≤ S
        rw [e2]
        have := norm_add_le (z.1 - x₀) ((h * a) • (z.2 : E))
        rw [n1] at this; linarith) h2
      rw [e1]
      refine ⟨i1, ?_⟩
      have e3 : (st F (l.map (scale h)) (z.1 + (h * a) • (z.2 : E), z.2)).1 - z.1 =
          ((st F (l.map (scale h)) (z.1 + (h * a) • (z.2 : E), z.2)).1 - (z.1 + (h * a) • (z.2 : E))) + (h * a) • (z.2 : E) := by abel
      rw [e3, inner_add_left, real_inner_smul_left]
      have e4 : ⟪(z.2 : E), e⟫ = 1 - dv e z.2 := by unfold dv; ring
      rw [e4]
      have p : 0 ≤ h * a * (ε * FlowSteps.ksum l) := by have := hl'.ksum; positivity
      simp only at i2
      linarith
    | kick b =>
      obtain ⟨b0, hl'⟩ := hl
      simp only [darc, FlowSteps.ksum] at h1 h2 ⊢
      have e1 : st F ((Sub.kick b :: l).map (scale h)) z = st F (l.map (scale h)) (z.1, KK ((h * b) • F z.1) z.2) := rfl
      have k0 := hl'.ksum
      obtain ⟨d, hd, eF⟩ := hF z.1 (by have := mul_nonneg h0 (darc_nonneg l); linarith)
      have ew : (h * b) • F z.1 = (h * b * c) • (σ₀ • e + d) := by rw [eF, smul_smul]
      have ee : h * b * c * G ^ 2 / (2 * σ₀) = ε * b := by rw [hε]; ring
      have eb : h * b * c * σ₀ * κ / 2 = β * b := by rw [hβ]; ring
      have hz' : dv e z.2 + h * b * c * G ^ 2 / (2 * σ₀) ≤ 2 - κ := by
        rw [ee]; have := mul_nonneg ε0 k0; linarith
      obtain ⟨j1, j2⟩ := kick_al he (by positivity : 0 ≤ h * b * c) s0 hd κ0 z.2 hz'
      rw [← ew, ee] at j1 j2
      rw [eb] at j2
      obtain ⟨i1, i2⟩ := ih hl' (z.1, KK ((h * b) • F z.1) z.2) h1 (by simp only; linarith)
      rw [e1]
      simp only at i1 i2
      refine ⟨i1.trans ?_, i2.trans ?_⟩
      · have x1 : exp (-β * FlowSteps.ksum l) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [mul_nonneg β0 k0])
        have x2 := mul_le_mul_of_nonneg_left j2 (exp_pos (-β * FlowSteps.ksum l)).le
        have x3 : exp (-β * FlowSteps.ksum l) * (exp (-(β * b)) * dv e z.2) = exp (-β * (b + FlowSteps.ksum l)) * dv e z.2 := by
          rw [← mul_assoc, ← exp_add]; congr 2; ring
        have x4 := mul_le_mul_of_nonneg_right x1 (mul_nonneg ε0 b0)
        linarith
      · have := mul_nonneg h0 (darc_nonneg l)
        refine mul_le_mul_of_nonneg_left ?_ this
        linarith

/-- A trajectory. -/
theorem track {B : Type*} {g : B → E → E} {e x₀ : E} (he : ‖e‖ = 1) {c σ₀ κ S h : ℝ} (c0 : 0 < c) (s0 : 0 < σ₀) (κ0 : 0 < κ) (h0 : 0 < h)
    {l : List Sub} (hl : Pos l) (hd : dsum l = 1) (hk : ksum l = 1) {A : ℝ} (hA : A = h / (1 - exp (-(h * c * σ₀ * κ / 2)))) :
    ∀ (K : ℕ) (ω : Fin K → B) (G : Fin K → ℝ), (∀ k y, ‖y - x₀‖ ≤ S → ∃ d, ‖d‖ ≤ G k ∧ g (ω k) y = c • (σ₀ • e + d)) →
      ∀ z : Phase E, ‖z.1 - x₀‖ + K * h ≤ S → dv e z.2 + ∑ k, h * c * G k ^ 2 / (2 * σ₀) ≤ 2 - κ →
        K * h - ⟪(run g (moves (l.map (scale h)) ω) z).1 - z.1, e⟫ ≤ A * dv e z.2 + (A + h) * ∑ k, h * c * G k ^ 2 / (2 * σ₀) := by
  obtain ⟨q, hq⟩ : ∃ q, q = exp (-(h * c * σ₀ * κ / 2)) := ⟨_, rfl⟩
  have q1 : q < 1 := by rw [hq, ← exp_zero]; exact exp_lt_exp.mpr (neg_lt_zero.mpr (by positivity))
  have q0 : 0 < q := by rw [hq]; exact exp_pos _
  rw [← hq] at hA
  have A0 : 0 < A := by rw [hA]; exact div_pos h0 (by linarith)
  have Aq : h + A * q = A := by rw [hA]; have : 1 - q ≠ 0 := by linarith
                                field_simp; ring
  have da : darc l = 1 := by rw [hl.dsum, hd]
  intro K
  induction K with
  | zero => intro ω G _ z _ _; simp only [moves_zero, run]; simp; exact mul_nonneg A0.le (dv_nonneg he _)
  | succ K ih =>
    intro ω G hG z h1 h2
    rw [Fin.sum_univ_succ] at h2 ⊢
    obtain ⟨ε, hε⟩ : ∃ ε, ε = h * c * G 0 ^ 2 / (2 * σ₀) := ⟨_, rfl⟩
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = ∑ k : Fin K, h * c * G k.succ ^ 2 / (2 * σ₀) := ⟨_, rfl⟩
    rw [← hε, ← hQ] at h2 ⊢
    have Q0 : 0 ≤ Q := by rw [hQ]; exact Finset.sum_nonneg fun k _ => by positivity
    have ε0 : 0 ≤ ε := by rw [hε]; positivity
    have z0 := dv_nonneg he z.2
    push_cast at h1 ⊢
    have K0 : 0 ≤ (K : ℝ) * h := by positivity
    obtain ⟨p1, p2⟩ := pass he c0.le s0 κ0.le h0.le (hG 0) l hl z (by rw [da]; linarith) (by rw [hk, ← hε]; linarith)
    rw [hk, ← hε, mul_one, mul_one, ← hq] at p1
    rw [hk, da, ← hε, mul_one, mul_one] at p2
    obtain ⟨z', hz'⟩ : ∃ z', z' = st (g (ω 0)) (l.map (scale h)) z := ⟨_, rfl⟩
    rw [← hz'] at p1 p2
    have dz : ‖z'.1 - z.1‖ ≤ h := by
      have := st_disp (F := g (ω 0)) l h0.le z
      rw [da, mul_one, ← hz'] at this; exact this
    have qz : q * dv e z.2 ≤ dv e z.2 := mul_le_of_le_one_left z0 q1.le
    have i := ih (fun k => ω k.succ) (fun k => G k.succ) (fun k => hG k.succ) z' (by
      have : z'.1 - x₀ = (z'.1 - z.1) + (z.1 - x₀) := by abel
      rw [this]; have := norm_add_le (z'.1 - z.1) (z.1 - x₀); linarith) (by rw [← hQ]; linarith)
    rw [← hQ] at i
    rw [(run_succ _ ω z).1, ← hz']
    have e3 : (run g (moves (l.map (scale h)) fun i : Fin K => ω i.succ) z').1 - z.1 =
        ((run g (moves (l.map (scale h)) fun i : Fin K => ω i.succ) z').1 - z'.1) + (z'.1 - z.1) := by abel
    rw [e3, inner_add_left]
    have x1 := mul_le_mul_of_nonneg_left p1 A0.le
    have x2 : A * (q * dv e z.2 + ε) + h * (dv e z.2 + ε) = A * dv e z.2 + (A + h) * ε := by linear_combination dv e z.2 * Aq
    linarith

/-- A displacement by almost `S` along a direction that points inwards shortens the vector. -/
theorem shorten {x Δ e : E} (he : ‖e‖ = 1) {S μ : ℝ} (S0 : 0 < S) (μ0 : 0 < μ) (μ1 : μ ≤ 1) (hx : S / μ ≤ ‖x‖) (hxe : ⟪x, e⟫ ≤ -(μ * ‖x‖))
    (hΔ : ‖Δ‖ ≤ S) (hD : S - ⟪Δ, e⟫ ≤ S * μ ^ 2 / 32) : ‖x + Δ‖ ≤ ‖x‖ - S * μ / 4 := by
  obtain ⟨r, hr⟩ : ∃ r, r = ‖x‖ := ⟨_, rfl⟩
  rw [← hr] at hx hxe ⊢
  have hx' : S ≤ μ * r := by rw [div_le_iff₀ μ0] at hx; linarith
  have r1 : S * μ / 2 ≤ r := by
    have : S ≤ S / μ := by rw [le_div_iff₀ μ0]; nlinarith
    nlinarith
  have n1 : ‖x + S • e‖ ≤ r - S * μ / 2 := by
    refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2
    rw [norm_add_sq_real, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs, inner_smul_right, ← hr]
    have := mul_le_mul_of_nonneg_left hxe S0.le
    nlinarith [mul_le_mul_of_nonneg_left hx' S0.le, sq_nonneg (S * μ)]
  have n2 : ‖Δ - S • e‖ ≤ S * μ / 4 := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [norm_sub_sq_real, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs, inner_smul_right]
    have h1 : ‖Δ‖ ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hΔ 2
    have h2 := mul_le_mul_of_nonneg_left hD S0.le
    nlinarith
  have e1 : x + Δ = (x + S • e) + (Δ - S • e) := by abel
  rw [e1]
  have := norm_add_le (x + S • e) (Δ - S • e)
  linarith

end det

section prob

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

omit [Nontrivial E] in
/-- Velocities close to `-e` are rare, uniformly in the axis `e`. -/
theorem cap_small [Nontrivial E] (hD : 2 ≤ Module.finrank ℝ E) {η : ℝ} (η0 : 0 < η) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ ∀ e : E, ‖e‖ = 1 → unif E {u | 2 - 2 * κ < dv e u} ≤ ENNReal.ofReal η := by
  haveI := RadialLaw.cosLaw_prob hD
  obtain ⟨P, hP⟩ : ∃ P, P = RadialLaw.cosLaw (Module.finrank ℝ E) := ⟨_, rfl⟩
  haveI : IsProbabilityMeasure P := by rw [hP]; infer_instance
  have z : P (Iic (-1)) = 0 := by
    rw [hP, RadialLaw.cosLaw, Measure.smul_apply, RadialLaw.weight, withDensity_apply _ measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic]
    have : Iic (-1 : ℝ) ∩ Ioo (-1) 1 = ∅ := by ext x; simp; intro h1 h2; linarith
    rw [this]; simp
  have t : Tendsto (fun n : ℕ => P (Iio (-1 + 2 * (1 / ((n : ℝ) + 1))))) atTop (𝓝 (P (⋂ n : ℕ, Iio (-1 + 2 * (1 / ((n : ℝ) + 1)))))) := by
    refine tendsto_measure_iInter_atTop (fun n => measurableSet_Iio.nullMeasurableSet) (fun a b hab => ?_) ⟨0, measure_ne_top _ _⟩
    refine Iio_subset_Iio ?_
    have := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < a + 1) (by exact_mod_cast Nat.succ_le_succ hab : (a : ℝ) + 1 ≤ b + 1)
    linarith
  have i : (⋂ n : ℕ, Iio (-1 + 2 * (1 / ((n : ℝ) + 1)))) ⊆ Iic (-1) := fun x hx => by
    rw [mem_iInter] at hx
    have l : Tendsto (fun n : ℕ => -1 + 2 * (1 / ((n : ℝ) + 1))) atTop (𝓝 (-1)) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2 |>.const_add (-1)
    exact ge_of_tendsto l (.of_forall fun n => (hx n).le)
  rw [measure_mono_null i z] at t
  obtain ⟨n, hn⟩ := (t.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr η0))).exists
  have n0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine ⟨1 / ((n : ℝ) + 1), by positivity, by rw [div_le_one n0]; linarith [n.cast_nonneg (α := ℝ)], fun e he => ?_⟩
  have e1 : {u : Dir E | 2 - 2 * (1 / ((n : ℝ) + 1)) < dv e u} = (fun u : Dir E => ⟪(u : E), e⟫) ⁻¹' Iio (-1 + 2 * (1 / ((n : ℝ) + 1))) := by
    ext u; simp only [mem_setOf_eq, mem_preimage, mem_Iio, dv]; constructor <;> intro h <;> linarith
  rw [e1, ← Measure.map_apply (RadialLaw.measurable_cosine e) measurableSet_Iio, RadialLaw.law_cosine hD he, ← hP]
  exact hn.le

/-- The sum of the squared noise bounds is rarely large. -/
theorem noise_small {u v S : ℝ} (S0 : 0 < S) {η : ℝ} (η0 : 0 < η) : ∃ Q : ℝ, 0 < Q ∧ ∀ K : ℕ, 0 < K →
    noise E K {ω | Q < S / K * ∑ k, (u + v * ‖ω k‖) ^ 2} ≤ ENNReal.ofReal η := by
  have i0 : Integrable (fun ζ : E => (u + v * ‖ζ‖) ^ 2) (stdGaussian E) := by
    have := (AvgGauss.integrable_weight (E := E) 2 0).const_mul ((|u| + |v|) ^ 2)
    refine this.mono' (by fun_prop) (.of_forall fun ζ => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), zero_mul, exp_zero, mul_one, ← mul_pow, ← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_norm]
    nlinarith [abs_nonneg u, abs_nonneg v, norm_nonneg ζ, mul_nonneg (abs_nonneg u) (norm_nonneg ζ)]
  obtain ⟨g, hg⟩ : ∃ g, g = ∫ ζ, (u + v * ‖ζ‖) ^ 2 ∂stdGaussian E := ⟨_, rfl⟩
  have g0 : 0 ≤ g := by rw [hg]; exact integral_nonneg fun ζ => sq_nonneg _
  refine ⟨(S * g + 1) / η, by positivity, fun K hK => ?_⟩
  have K0 : (0 : ℝ) < K := by exact_mod_cast hK
  have ii : ∀ k : Fin K, Integrable (fun ω : Fin K → E => (u + v * ‖ω k‖) ^ 2) (noise E K) := fun k =>
    (measurePreserving_eval (fun _ : Fin K => stdGaussian E) k).integrable_comp_of_integrable i0
  have ie : ∀ k : Fin K, ∫ ω, (u + v * ‖ω k‖) ^ 2 ∂noise E K = g := fun k => by
    rw [hg]
    have mp := measurePreserving_eval (fun _ : Fin K => stdGaussian E) k
    have : ∫ ζ, (u + v * ‖ζ‖) ^ 2 ∂stdGaussian E = ∫ ζ, (u + v * ‖ζ‖) ^ 2 ∂((Measure.pi fun _ : Fin K => stdGaussian E).map (Function.eval k)) := by
      rw [mp.map_eq]
    rw [this, integral_map mp.measurable.aemeasurable (by fun_prop)]
    rfl
  have m := mul_meas_ge_le_integral_of_nonneg (μ := noise E K) (f := fun ω => S / K * ∑ k, (u + v * ‖ω k‖) ^ 2)
    (.of_forall fun ω => mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => sq_nonneg _))
    ((integrable_finsetSum _ fun k _ => ii k).const_mul _) ((S * g + 1) / η)
  rw [integral_const_mul, integral_finsetSum _ fun k _ => ii k] at m
  simp only [ie, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at m
  have e : S / K * (K * g) = S * g := by field_simp
  rw [e] at m
  have m2 : (noise E K).real {ω | (S * g + 1) / η ≤ S / K * ∑ k, (u + v * ‖ω k‖) ^ 2} ≤ η := by
    have p : 0 < S * g + 1 := by positivity
    have m3 := (le_div_iff₀' (by positivity : 0 < (S * g + 1) / η)).mpr m
    refine m3.trans ?_
    rw [div_div_eq_mul_div, div_le_iff₀ p]; nlinarith
  have sub : {ω : Fin K → E | (S * g + 1) / η < S / K * ∑ k, (u + v * ‖ω k‖) ^ 2} ⊆ {ω | (S * g + 1) / η ≤ S / K * ∑ k, (u + v * ‖ω k‖) ^ 2} :=
    fun ω hω => by rw [mem_setOf_eq] at hω ⊢; exact hω.le
  refine (measure_mono sub).trans ?_
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal m2

theorem lint_split {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ} {a b v η : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b)
    (v0 : 0 ≤ v) (η0 : 0 ≤ η) {B : Set Ω} (mB : MeasurableSet B) (hB : P B ≤ ENNReal.ofReal η) (h1 : ∀ ω, ω ∉ B → f ω ≤ a * v)
    (h2 : ∀ ω, f ω ≤ b * v) : ∫⁻ ω, ENNReal.ofReal (f ω) ∂P ≤ ENNReal.ofReal ((a + b * η) * v) := by
  have pt : ∀ ω, ENNReal.ofReal (f ω) ≤ ENNReal.ofReal (a * v) + B.indicator (fun _ => ENNReal.ofReal (b * v)) ω := fun ω => by
    by_cases hω : ω ∈ B
    · rw [indicator_of_mem hω]; exact (ENNReal.ofReal_le_ofReal (h2 ω)).trans le_add_self
    · rw [indicator_of_notMem hω, add_zero]; exact ENNReal.ofReal_le_ofReal (h1 ω hω)
  refine (lintegral_mono pt).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, lintegral_indicator mB, setLIntegral_const]
  have : ENNReal.ofReal ((a + b * η) * v) = ENNReal.ofReal (a * v) + ENNReal.ofReal (b * v) * ENNReal.ofReal η := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  rw [this]
  gcongr

variable {L : E → ℝ} {m b M Γ γ : ℝ}

omit [Nontrivial E] in
/-- The score far from the origin. -/
theorem far (h : Tame L m b M Γ γ) {x : E} (r1 : 1 ≤ ‖x‖) (r2 : 4 * b ≤ ‖x‖ * m) (r3 : ‖scr L 0‖ ≤ ‖x‖ * M) {μ : ℝ} (μ0 : 0 < μ)
    (μ2 : μ ≤ m / (4 * M)) : 3 / 4 * m * ‖x‖ ≤ ‖scr L x‖ ∧ ⟪x, ‖scr L x‖⁻¹ • scr L x⟫ ≤ -(μ * ‖x‖) := by
  have m0 := h.m0
  have M0 := h.M0
  have di := h.diss x
  have g1 := h.growth x
  have cs := abs_real_inner_le_norm x (scr L x)
  have xs : ⟪x, scr L x⟫ = -⟪x, gradient L x⟫ := by rw [scr, inner_neg_right]
  rw [xs, abs_neg] at cs
  rw [inner_smul_right, xs]
  obtain ⟨I, hI⟩ : ∃ I, I = ⟪x, gradient L x⟫ := ⟨_, rfl⟩
  obtain ⟨σ₀, hσ₀⟩ : ∃ σ₀, σ₀ = ‖scr L x‖ := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = ‖x‖ := ⟨_, rfl⟩
  rw [← hI] at di cs ⊢
  rw [← hσ₀] at g1 cs ⊢
  rw [← hr] at r1 r2 r3 di cs g1 ⊢
  have r0 : 0 < r := by linarith
  have rm : r * m ≤ r * m * r := le_mul_of_one_le_right (by positivity) r1
  have di2 : 3 / 4 * m * r ^ 2 ≤ I := by linarith
  have g3 : 3 / 4 * m * r ≤ σ₀ := by
    have : r * (3 / 4 * m * r) ≤ r * σ₀ := by linarith [le_abs_self I]
    exact le_of_mul_le_mul_left this r0
  have σp : 0 < σ₀ := lt_of_lt_of_le (by positivity) g3
  refine ⟨g3, ?_⟩
  have : μ * r * σ₀ ≤ I := by
    calc μ * r * σ₀ ≤ m / (4 * M) * r * (2 * M * r) := by gcongr; linarith
      _ = m / 2 * r ^ 2 := by field_simp; ring
      _ ≤ 3 / 4 * m * r ^ 2 := by nlinarith [mul_nonneg m0.le (sq_nonneg r)]
      _ ≤ _ := di2
  rw [mul_neg, neg_le_neg_iff, ← div_eq_inv_mul, le_div_iff₀ σp]; exact this

theorem geom_bd {t β : ℝ} (t0 : 0 < t) (β0 : 0 < β) : 0 ≤ t / (1 - exp (-β)) ∧ t / (1 - exp (-β)) ≤ t + t / β := by
  have h1 := add_one_le_exp β
  have h2 : exp (-β) * exp β = 1 := by rw [← exp_add]; simp
  have h3 : exp (-β) ≤ 1 / (1 + β) := by
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left h1 (exp_pos (-β)).le
    linarith
  have h4 : β / (1 + β) = 1 - 1 / (1 + β) := by field_simp; ring
  have e1 : β / (1 + β) ≤ 1 - exp (-β) := by linarith
  have e2 : 0 < β / (1 + β) := by positivity
  refine ⟨div_nonneg t0.le (by linarith), ?_⟩
  calc t / (1 - exp (-β)) ≤ t / (β / (1 + β)) := div_le_div_of_nonneg_left t0.le e2 e1
    _ = t + t / β := by field_simp; ring

omit [Nontrivial E] in
/-- Far from the origin the trajectory ends closer to the origin, unless the velocity starts close to the outward direction or the noise is large. -/
theorem inward (h : Tame L m b M Γ γ) {l : List Sub} (hl : Pos l) (hd : dsum l = 1) (hk : ksum l = 1) (hD : 2 ≤ Module.finrank ℝ E) {S sb : ℝ}
    (S0 : 0 < S) (sb0 : 0 ≤ sb) : ∃ δ : ℝ, 0 < δ ∧ ∀ κ Q : ℝ, 0 < κ → κ ≤ 1 → 0 < Q → ∃ R₀ : ℝ, 0 < R₀ ∧ ∃ K₀ : ℕ, 0 < K₀ ∧
      ∀ K ≥ K₀, ∀ (sg : E → ℝ), (∀ x, |sg x| ≤ sb) → ∀ a : ℝ, 1 / 2 ≤ a → a ≤ 2 → ∀ (x : E), R₀ ≤ ‖x‖ → ‖(‖scr L x‖)⁻¹ • scr L x‖ = 1 ∧
        ∀ (u : Dir E) (ω : Fin K → E), dv ((‖scr L x‖)⁻¹ • scr L x) u ≤ 2 - 2 * κ → S / K * ∑ k, (M * S + sb * ‖ω k‖) ^ 2 ≤ Q →
          ‖nF (scr L) sg a l S K (x, (u, ω))‖ ≤ ‖x‖ - δ := by
  have m0 := h.m0
  have M0 := h.M0
  have b0 := h.b0
  have cn := ShadowThm.cod_ne hD
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ = (cod E : ℝ)⁻¹ := ⟨_, rfl⟩
  have c0 : 0 < c₀ := by rw [hc₀]; positivity
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = min 1 (m / (4 * M)) := ⟨_, rfl⟩
  have μ0 : 0 < μ := by rw [hμ]; exact lt_min one_pos (by positivity)
  have μ1 : μ ≤ 1 := by rw [hμ]; exact min_le_left _ _
  have μ2 : μ ≤ m / (4 * M) := by rw [hμ]; exact min_le_right _ _
  refine ⟨S * μ / 4, by positivity, fun κ Q κ0 κ1 Q0 => ?_⟩
  obtain ⟨X1, hX1⟩ : ∃ X1, X1 = c₀ * Q / κ := ⟨_, rfl⟩
  obtain ⟨X2, hX2⟩ : ∃ X2, X2 = 768 / (c₀ * κ * (S * μ ^ 2)) := ⟨_, rfl⟩
  have X10 : 0 < X1 := by rw [hX1]; positivity
  have X20 : 0 < X2 := by rw [hX2]; positivity
  have s0 := norm_nonneg (scr L 0)
  have y1 : 0 ≤ 4 * b / m := by positivity
  have y2 : 0 ≤ ‖scr L 0‖ / M := by positivity
  have y3 : 0 ≤ S / μ := by positivity
  have y4 : 0 ≤ 2 * (X1 + X2) / m := by positivity
  refine ⟨1 + 4 * b / m + ‖scr L 0‖ / M + S / μ + 2 * (X1 + X2) / m, by linarith, ⌈256 / μ ^ 2⌉₊ + 1, by omega, fun K hK sg hsg a a1 a2 x hx => ?_⟩
  have K0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have Kb : 256 / μ ^ 2 ≤ K := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈256 / μ ^ 2⌉₊ ≤ K))
  obtain ⟨t, ht⟩ : ∃ t, t = S / K := ⟨_, rfl⟩
  have t0 : 0 < t := by rw [ht]; positivity
  have tb : t ≤ S * μ ^ 2 / 256 := by
    rw [ht, div_le_iff₀ K0]
    rw [div_le_iff₀ (by positivity)] at Kb
    have := mul_le_mul_of_nonneg_left Kb S0.le
    linarith
  have r1 : 1 ≤ ‖x‖ := by linarith
  have r2 : 4 * b / m ≤ ‖x‖ := by linarith
  have r3 : ‖scr L 0‖ / M ≤ ‖x‖ := by linarith
  have r4 : S / μ ≤ ‖x‖ := by linarith
  have r5 : 2 * (X1 + X2) / m ≤ ‖x‖ := by linarith
  rw [div_le_iff₀ m0] at r2 r5
  rw [div_le_iff₀ M0] at r3
  obtain ⟨g3, xe⟩ := far h r1 r2 r3 μ0 μ2
  obtain ⟨σ₀, hσ₀⟩ : ∃ σ₀, σ₀ = ‖scr L x‖ := ⟨_, rfl⟩
  rw [← hσ₀] at g3 xe ⊢
  have mr : 0 ≤ m * ‖x‖ := by positivity
  have g4 : X1 + X2 ≤ σ₀ := by linarith
  have σp : 0 < σ₀ := by linarith
  obtain ⟨e, he⟩ : ∃ e, e = σ₀⁻¹ • scr L x := ⟨_, rfl⟩
  have ne : ‖e‖ = 1 := by rw [he, norm_smul, norm_inv, Real.norm_of_nonneg σp.le, ← hσ₀, inv_mul_cancel₀ σp.ne']
  have es : scr L x = σ₀ • e := by rw [he, smul_smul, mul_inv_cancel₀ σp.ne', one_smul]
  rw [← he] at xe ⊢
  refine ⟨ne, fun u ω hu hω => ?_⟩
  -- the field near `x`
  obtain ⟨c, hc⟩ : ∃ c, c = a * c₀ := ⟨_, rfl⟩
  have cp : 0 < c := by rw [hc]; exact mul_pos (by linarith) c0
  have cl : c₀ / 2 ≤ c := by rw [hc]; have := mul_le_mul_of_nonneg_right a1 c0.le; linarith
  have cu : c ≤ 2 * c₀ := by rw [hc]; exact mul_le_mul_of_nonneg_right a2 c0.le
  have hF : ∀ (k : Fin K) (y : E), ‖y - x‖ ≤ S → ∃ d, ‖d‖ ≤ M * S + sb * ‖ω k‖ ∧ gn (scr L) sg a (ω k) y = c • (σ₀ • e + d) := fun k y hy => by
    refine ⟨scr L y - scr L x + sg y • ω k, ?_, ?_⟩
    · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact (h.lip y x).trans (mul_le_mul_of_nonneg_left hy M0.le)
      · rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (hsg y) (norm_nonneg _)
    · rw [← es, gn, ← hc₀, ← hc]; congr 1; abel
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ∑ k, t * c * (M * S + sb * ‖ω k‖) ^ 2 / (2 * σ₀) := ⟨_, rfl⟩
  have Ye : Y = c / (2 * σ₀) * (t * ∑ k, (M * S + sb * ‖ω k‖) ^ 2) := by
    rw [hY, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have Y1 : Y ≤ κ := by
    rw [Ye]
    rw [← ht] at hω
    have h1 : c₀ * Q / κ ≤ σ₀ := by linarith
    rw [div_le_iff₀ κ0] at h1
    have p : 0 ≤ t * ∑ k, (M * S + sb * ‖ω k‖) ^ 2 := mul_nonneg t0.le (Finset.sum_nonneg fun k _ => sq_nonneg _)
    calc c / (2 * σ₀) * (t * ∑ k, (M * S + sb * ‖ω k‖) ^ 2) ≤ 2 * c₀ / (2 * σ₀) * Q := by gcongr
      _ = c₀ * Q / σ₀ := by field_simp
      _ ≤ κ := by rw [div_le_iff₀ σp]; linarith
  have Y0 : 0 ≤ Y := by rw [hY]; exact Finset.sum_nonneg fun k _ => by positivity
  obtain ⟨A, hA⟩ : ∃ A, A = t / (1 - exp (-(t * c * σ₀ * κ / 2))) := ⟨_, rfl⟩
  have tr := track (g := gn (scr L) sg a) ne (S := S) cp σp κ0 t0 hl hd hk hA K ω (fun k => M * S + sb * ‖ω k‖) hF (x, u)
    (by simp only [sub_self, norm_zero, zero_add]; rw [ht]; exact le_of_eq (by field_simp)) (by rw [← hY]; simp only; linarith)
  rw [← hY] at tr
  simp only at tr
  have KS : (K : ℝ) * t = S := by rw [ht]; field_simp
  rw [KS] at tr
  have β0 : 0 < t * c * σ₀ * κ / 2 := by positivity
  obtain ⟨A0, A1⟩ := geom_bd t0 β0
  rw [← hA] at A0 A1
  have A2 : t / (t * c * σ₀ * κ / 2) ≤ S * μ ^ 2 / 192 := by
    have h1 : 768 / (c₀ * κ * (S * μ ^ 2)) ≤ σ₀ := by linarith
    rw [div_le_iff₀ (by positivity)] at h1
    have e1 : t / (t * c * σ₀ * κ / 2) = 2 / (c * σ₀ * κ) := by field_simp
    rw [e1, div_le_iff₀ (by positivity)]
    have h2 : 0 ≤ S * μ ^ 2 * (σ₀ * κ) := by positivity
    have := mul_le_mul_of_nonneg_left cl h2
    linarith
  have def' : S - ⟪(run (gn (scr L) sg a) (moves (l.map (scale t)) ω) (x, u)).1 - x, e⟫ ≤ S * μ ^ 2 / 32 := by
    refine tr.trans ?_
    have h1 : A * dv e u ≤ A * 2 := mul_le_mul_of_nonneg_left (dv_le ne u) A0
    have h2 : (A + t) * Y ≤ (A + t) * 1 := mul_le_mul_of_nonneg_left (Y1.trans κ1) (by linarith)
    have : 0 ≤ S * μ ^ 2 := by positivity
    linarith
  have disp := nF_path (s := scr L) (sg := sg) (a := a) l S0.le K (x, (u, ω))
  rw [hl.dsum, hd, mul_one] at disp
  have eF : nF (scr L) sg a l S K (x, (u, ω)) = (run (gn (scr L) sg a) (moves (l.map (scale t)) ω) (x, u)).1 := by rw [ht]; rfl
  rw [eF] at disp ⊢
  have fin := shorten (x := x) ne S0 μ0 μ1 r4 xe disp def'
  rw [add_sub_cancel] at fin
  exact fin

/-- **`lem:gc-drift`(i), uniform drift.** The weight `e^{λ|x|}` decreases in the mean outside a ball, with constants that do not depend on the step
size `S/K`, on the noise level `σ(x) ≤ σ̄` and on the factor `a` of the kick. -/
theorem drift (h : Tame L m b M Γ γ) {l : List Sub} (hl : Pos l) (hd : dsum l = 1) (hk : ksum l = 1) (hD : 2 ≤ Module.finrank ℝ E) {S sb lam : ℝ}
    (S0 : 0 < S) (sb0 : 0 ≤ sb) (l0 : 0 < lam) : ∃ q K₁ : ℝ, 0 ≤ q ∧ q < 1 ∧ 0 < K₁ ∧ ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ (sg : E → ℝ), Measurable sg →
      (∀ x, |sg x| ≤ sb) → ∀ a : ℝ, 1 / 2 ≤ a → a ≤ 2 → Drift (ker ((unif E).prod (noise E K)) (nF (scr L) sg a l S K)) (wt lam) q K₁ := by
  obtain ⟨δ, δ0, H⟩ := inward h hl hd hk hD S0 sb0
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = exp (-(lam * δ)) := ⟨_, rfl⟩
  have θ0 : 0 < θ := by rw [hθ]; exact exp_pos _
  have θ1 : θ < 1 := by rw [hθ, ← exp_zero]; exact exp_lt_exp.mpr (neg_lt_zero.mpr (by positivity))
  obtain ⟨η, hη⟩ : ∃ η, η = (1 - θ) / (4 * exp (lam * S)) := ⟨_, rfl⟩
  have eS := exp_pos (lam * S)
  have η0 : 0 < η := by rw [hη]; exact div_pos (by linarith) (by positivity)
  obtain ⟨κ, κ0, κ1, hκ⟩ := cap_small (E := E) hD η0
  obtain ⟨Q, Q0, hQ⟩ := noise_small (E := E) (u := M * S) (v := sb) S0 η0
  obtain ⟨R₀, R0, K₀, hK₀, H⟩ := H κ Q κ0 κ1 Q0
  have q1 : θ + exp (lam * S) * (2 * η) = (1 + θ) / 2 := by rw [hη]; field_simp; ring
  refine ⟨(1 + θ) / 2, exp (lam * (R₀ + S)), by linarith, by linarith, exp_pos _, K₀, fun K hK sg msg hsg a a1 a2 => ?_⟩
  have mF : Measurable (nF (scr L) sg a l S K) :=
    (meas_run h.smooth.continuous.measurable (meas_gn h.contScr.continuous.measurable msg a) (l.map (scale (S / K))) K).1
  refine ⟨meas_wt lam, one_le_wt l0.le, by linarith, by linarith, exp_pos _, fun x => ?_⟩
  rw [lintegral_ker mF (meas_wt lam).ennreal_ofReal]
  have path : ∀ θ', ‖nF (scr L) sg a l S K (x, θ')‖ ≤ ‖x‖ + S := fun θ' => by
    have := nF_path (s := scr L) (sg := sg) (a := a) l S0.le K (x, θ')
    rw [hl.dsum, hd, mul_one] at this
    have := norm_le_norm_add_norm_sub' (nF (scr L) sg a l S K (x, θ')) x
    linarith
  have up : ∀ θ', wt lam (nF (scr L) sg a l S K (x, θ')) ≤ exp (lam * S) * wt lam x := fun θ' => by
    simp only [wt]; rw [← exp_add]
    exact exp_le_exp.mpr (by have := mul_le_mul_of_nonneg_left (path θ') l0.le; linarith)
  rcases lt_or_ge ‖x‖ R₀ with hx | hx
  · have : ∀ θ', ENNReal.ofReal (wt lam (nF (scr L) sg a l S K (x, θ'))) ≤ ENNReal.ofReal ((1 + θ) / 2 * wt lam x + exp (lam * (R₀ + S))) := fun θ' => by
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : wt lam (nF (scr L) sg a l S K (x, θ')) ≤ exp (lam * (R₀ + S)) :=
        exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((path θ').trans (by linarith)) l0.le)
      have h2 : 0 ≤ (1 + θ) / 2 * wt lam x := mul_nonneg (by linarith) (wt_pos _ _).le
      linarith
    refine (lintegral_mono this).trans ?_
    rw [lintegral_const, measure_univ, mul_one]
  · obtain ⟨ne, H⟩ := H K hK sg hsg a a1 a2 x hx
    obtain ⟨e, he⟩ : ∃ e, e = (‖scr L x‖)⁻¹ • scr L x := ⟨_, rfl⟩
    rw [← he] at ne H
    let B₁ : Set (Dir E) := {u | 2 - 2 * κ < dv e u}
    let B₂ : Set (Fin K → E) := {ω | Q < S / K * ∑ k, (M * S + sb * ‖ω k‖) ^ 2}
    have m1 : MeasurableSet B₁ := by
      refine measurableSet_lt measurable_const ?_
      exact measurable_const.sub (RadialLaw.measurable_cosine e)
    have m2 : MeasurableSet B₂ := by
      refine measurableSet_lt measurable_const ?_
      fun_prop
    have mB : MeasurableSet ((B₁ ×ˢ univ) ∪ (univ ×ˢ B₂)) := (m1.prod MeasurableSet.univ).union (MeasurableSet.univ.prod m2)
    have pB : ((unif E).prod (noise E K)) ((B₁ ×ˢ univ) ∪ (univ ×ˢ B₂)) ≤ ENNReal.ofReal (2 * η) := by
      refine (measure_union_le _ _).trans ?_
      rw [Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, mul_one, one_mul, two_mul, ENNReal.ofReal_add η0.le η0.le]
      exact add_le_add (hκ e ne) (hQ K (by omega))
    have := lint_split (P := (unif E).prod (noise E K)) (f := fun θ' => wt lam (nF (scr L) sg a l S K (x, θ'))) (a := θ) (b := exp (lam * S))
      (v := wt lam x) (η := 2 * η) θ0.le eS.le (wt_pos _ _).le (by linarith) mB pB (fun θ' hθ' => ?_) up
    · rw [q1] at this
      exact this.trans (ENNReal.ofReal_le_ofReal (by linarith [exp_pos (lam * (R₀ + S))]))
    · obtain ⟨u, ω⟩ := θ'
      simp only [mem_union, mem_prod, mem_univ, and_true, true_and, not_or, B₁, B₂, mem_setOf_eq, not_lt] at hθ'
      have := H u ω hθ'.1 hθ'.2
      simp only [wt]
      rw [hθ, ← exp_add]
      exact exp_le_exp.mpr (by have := mul_le_mul_of_nonneg_left this l0.le; linarith)

end prob

end RTS.BiasDrift
