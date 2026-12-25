import RTS.Concentration.GeneralCovariance.CovUniformConcentration
import RTS.Concentration.GeneralCovariance.CovLocalPowers

/-!
# The means of the two scalars along a trajectory: one step (`thm:uniform`(iii) for full refreshes)

`lin_ineq`: the inequalities of the limit map near its fixed point hold for its linearization, by scaling. `pointwise`: one step
of the chain applied to the cut-off coordinates `V1`, `V2` follows the linearization up to `h (1/D + |z - z*|²)`. `mean_rec`: the
quadratic form of the two means contracts by `1 - θ h/32` in every step, up to `C h X²` if `1/D + E|z - z*|² ≤ X`. -/

open MeasureTheory Measure Real ProbabilityTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace RTS.StepUCycleLin

open Sampler NoisyStep DstarNear StepMoments LyapunovStep LocalContraction DstarState DstarFlow DstarCore DstarSmooth DstarMean
  DstarMeanRate DstarQuad DstarJoint CoordDrift CoordPath
open StepUNoise StepUObs StepUMean StepUQuad

/-! ### The linearized limit map -/

/-- The linearization of the limit map at `(R₀, 0)` if `K - 1 ≈ l u + m v` there: the first coordinate. -/
noncomputable def Lx (h l m u v : ℝ) : ℝ := u + h * (2 * v - h * (l * u + m * v))
/-- The second coordinate of the linearization. -/
noncomputable def Ly (h l m u v : ℝ) : ℝ := v - h * (l * u + m * v)

/-- The two inequalities of the limit map near its fixed point hold for its linearization, everywhere in the plane. -/
theorem lin_ineq {γn θ h R₀ l m Ck r : ℝ} (r0 : 0 < r) (hR : |R₀ - 1| ≤ r / 2)
    (loc : ∀ R Q : ℝ, |R - 1| ≤ r → |Q| ≤ r →
      qf θ (F1 h (2 * γn * h) R Q - R₀) (F2 h (2 * γn * h) (1 - 0 * h) R Q) ≤
        qf θ (R - R₀) Q - h * (θ / 4) * ((R - R₀) ^ 2 + Q ^ 2) ∧
      (F1 h (2 * γn * h) R Q - R₀) ^ 2 ≤ (R - R₀) ^ 2 + 30 * h * ((R - R₀) ^ 2 + Q ^ 2))
    (ex : ∀ R Q : ℝ, |R - R₀| ≤ 1 / 4 → |Q| ≤ 1 / 4 →
      |LocalContraction.KK γn h R Q - 1 - (l * (R - R₀) + m * Q)| ≤ Ck * ((R - R₀) ^ 2 + Q ^ 2)) (u v : ℝ) :
    qf θ (Lx h l m u v) (Ly h l m u v) ≤ qf θ u v - h * (θ / 4) * (u ^ 2 + v ^ 2) ∧
      Lx h l m u v ^ 2 ≤ u ^ 2 + 30 * h * (u ^ 2 + v ^ 2) := by
  obtain ⟨t₁, ht1⟩ : ∃ t₁, t₁ = min (r / 2) (1 / 4) / (1 + |u| + |v|) := ⟨_, rfl⟩
  have n0 : 0 < 1 + |u| + |v| := by positivity
  have t10 : 0 < t₁ := by rw [ht1]; positivity
  -- the remainder of the expansion along the ray through `(u, v)`
  obtain ⟨s, hs⟩ : ∃ s : ℝ → ℝ, s = fun t => (LocalContraction.KK γn h (R₀ + t * u) (t * v) - 1 -
    (l * (t * u) + m * (t * v))) / t ^ 2 := ⟨_, rfl⟩
  have sm : ∀ t ∈ Ioc 0 t₁, |t * u| ≤ min (r / 2) (1 / 4) ∧ |t * v| ≤ min (r / 2) (1 / 4) := fun t ht => by
    have a : t * (1 + |u| + |v|) ≤ min (r / 2) (1 / 4) := by
      have := ht.2; rwa [ht1, le_div_iff₀ n0] at this
    have b := mul_nonneg ht.1.le (abs_nonneg u)
    have c := mul_nonneg ht.1.le (abs_nonneg v)
    have e := ht.1
    rw [abs_mul, abs_mul, abs_of_pos ht.1]
    constructor <;> linarith
  have sb : ∀ t ∈ Ioc 0 t₁, |s t| ≤ Ck * (u ^ 2 + v ^ 2) := fun t ht => by
    obtain ⟨a, b⟩ := sm t ht
    have := ex (R₀ + t * u) (t * v) (by rw [add_sub_cancel_left]; exact a.trans (min_le_right _ _)) (b.trans (min_le_right _ _))
    rw [add_sub_cancel_left] at this
    have t2 : 0 < t ^ 2 := pow_pos ht.1 2
    rw [hs]; simp only
    rw [abs_div, abs_of_pos t2, div_le_iff₀ t2]
    refine this.trans (le_of_eq ?_); ring
  have eq : ∀ t ∈ Ioc 0 t₁, LocalContraction.KK γn h (R₀ + t * u) (t * v) = 1 + t * (l * u + m * v) + t ^ 2 * s t :=
    fun t ht => by
      have t2 : t ^ 2 ≠ 0 := (pow_pos ht.1 2).ne'
      have : t ^ 2 * s t = LocalContraction.KK γn h (R₀ + t * u) (t * v) - 1 - (l * (t * u) + m * (t * v)) := by
        rw [hs]; simp only; rw [mul_div_cancel₀ _ t2]
      rw [this]; ring
  have key : ∀ t ∈ Ioc 0 t₁, qf θ (Lx h l m u v - h ^ 2 * (t * s t)) (Ly h l m u v - h * (t * s t)) ≤
      qf θ u v - h * (θ / 4) * (u ^ 2 + v ^ 2) ∧
      (Lx h l m u v - h ^ 2 * (t * s t)) ^ 2 ≤ u ^ 2 + 30 * h * (u ^ 2 + v ^ 2) := fun t ht => by
    obtain ⟨a, b⟩ := sm t ht
    have t2 : 0 < t ^ 2 := pow_pos ht.1 2
    obtain ⟨L1, L2⟩ := loc (R₀ + t * u) (t * v) (by
      have := abs_add_le (R₀ - 1) (t * u)
      rw [show R₀ - 1 + t * u = R₀ + t * u - 1 by ring] at this
      linarith [a.trans (min_le_left _ _)]) (by linarith [b.trans (min_le_left _ _)])
    rw [F1_eq, F2_eq, eq t ht] at L1
    rw [F1_eq, eq t ht] at L2
    constructor
    · refine le_of_mul_le_mul_left ?_ t2
      unfold qf at L1 ⊢
      unfold Lx Ly
      linear_combination L1
    · refine le_of_mul_le_mul_left ?_ t2
      unfold Lx
      linear_combination L2
  have lim : Tendsto (fun t => t * s t) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun t => t * (Ck * (u ^ 2 + v ^ 2))) ?_ ?_
    · filter_upwards [Ioc_mem_nhdsGT t10] with t ht
      rw [norm_mul, Real.norm_of_nonneg ht.1.le, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (sb t ht) ht.1.le
    · have : Tendsto (fun t : ℝ => t * (Ck * (u ^ 2 + v ^ 2))) (𝓝 0) (𝓝 0) := by
        have c : Continuous fun t : ℝ => t * (Ck * (u ^ 2 + v ^ 2)) := by fun_prop
        have := c.tendsto 0
        rwa [zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
  have c1 : Continuous fun x : ℝ => qf θ (Lx h l m u v - h ^ 2 * x) (Ly h l m u v - h * x) := by unfold qf; fun_prop
  have c2 : Continuous fun x : ℝ => (Lx h l m u v - h ^ 2 * x) ^ 2 := by fun_prop
  have l1 := (c1.tendsto 0).comp lim
  have l2 := (c2.tendsto 0).comp lim
  simp only [mul_zero, sub_zero] at l1 l2
  constructor
  · refine le_of_tendsto l1 ?_
    filter_upwards [Ioc_mem_nhdsGT t10] with t ht using (key t ht).1
  · refine le_of_tendsto l2 ?_
    filter_upwards [Ioc_mem_nhdsGT t10] with t ht using (key t ht).2

/-- The form of a sum. -/
theorem qp_add {p θ t : ℝ} (θ0 : 0 ≤ θ) (θ1 : θ ≤ 1 / 2) (p0 : 1 / 2 ≤ p) (t0 : 0 < t) (a b x y : ℝ) :
    qp p θ (a + x) (b + y) ≤ (1 + t) * qp p θ a b + (1 + 1 / t) * qp p θ x y := by
  have k := div_nonneg (qp_nonneg θ0 θ1 p0 (t * a - x) (t * b - y)) t0.le
  have e : (1 + t) * qp p θ a b + (1 + 1 / t) * qp p θ x y - qp p θ (a + x) (b + y) = qp p θ (t * a - x) (t * b - y) / t := by
    unfold qp; field_simp; ring
  linarith

/-- One step of a recursion that follows the linearization up to `h X`. -/
theorem quad_rec {θ a₀ h l m a b a' b' X τ τ' : ℝ} (θ0 : 0 < θ) (θ1 : θ ≤ 1 / 2) (θ3 : θ * (1 / a₀ + 30) ≤ 1 / 2) (h0 : 0 < h)
    (h1 : h ≤ 1) (t0 : 0 ≤ τ) (t1 : τ ≤ τ') (t2 : τ' ≤ 1) (t3 : τ' - τ ≤ h / a₀)
    (Lin : ∀ u v : ℝ, qf θ (Lx h l m u v) (Ly h l m u v) ≤ qf θ u v - h * (θ / 4) * (u ^ 2 + v ^ 2) ∧
      Lx h l m u v ^ 2 ≤ u ^ 2 + 30 * h * (u ^ 2 + v ^ 2))
    (ea : |a' - Lx h l m a b| ≤ h * X) (eb : |b' - Ly h l m a b| ≤ h * X) :
    qp (1 / 2 + τ' * (θ ^ 2 / 4)) θ a' b' ≤ (1 - θ / 32 * h) * qp (1 / 2 + τ * (θ ^ 2 / 4)) θ a b + h * (256 / θ * X ^ 2) := by
  have c := StepULocal.contract θ0 θ1 θ3 h0 t0 t1 t2 t3 (Lin a b).1 (Lin a b).2
  have s0 : 0 ≤ θ ^ 2 / 4 := by positivity
  have s1 : θ ^ 2 / 4 ≤ 1 / 2 := by nlinarith
  have tt : 0 ≤ τ' := t0.trans t1
  have p0 : 1 / 2 ≤ 1 / 2 + τ' * (θ ^ 2 / 4) := by linarith [mul_nonneg tt s0]
  have p1 : 1 / 2 + τ' * (θ ^ 2 / 4) ≤ 1 := by linarith [mul_le_mul_of_nonneg_right t2 s0]
  have q0 := qp_nonneg θ0.le θ1 (by linarith [mul_nonneg t0 s0] : 1 / 2 ≤ 1 / 2 + τ * (θ ^ 2 / 4)) a b
  generalize 1 / 2 + τ' * (θ ^ 2 / 4) = p at *
  generalize qp (1 / 2 + τ * (θ ^ 2 / 4)) θ a b = q at *
  obtain ⟨t, ht⟩ : ∃ t, t = θ / 32 * h := ⟨_, rfl⟩
  have tp : 0 < t := by rw [ht]; positivity
  have tl : t ≤ 1 := by rw [ht]; nlinarith
  have A := qp_add θ0.le θ1 p0 tp (Lx h l m a b) (Ly h l m a b) (a' - Lx h l m a b) (b' - Ly h l m a b)
  rw [add_sub_cancel, add_sub_cancel] at A
  have B := qp_le θ0.le θ1 p1 (a' - Lx h l m a b) (b' - Ly h l m a b)
  have hX : 0 ≤ h * X := (abs_nonneg _).trans ea
  have e1 : (a' - Lx h l m a b) ^ 2 ≤ (h * X) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ea 2
  have e2 : (b' - Ly h l m a b) ^ 2 ≤ (h * X) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) eb 2
  have u1 : 1 + 1 / t ≤ 2 / t := by rw [show (2 : ℝ) / t = 1 / t + 1 / t by ring]; linarith [one_le_one_div tp tl]
  have B1 : (1 + 1 / t) * qp p θ (a' - Lx h l m a b) (b' - Ly h l m a b) ≤ 2 / t * (4 * (h * X) ^ 2) :=
    mul_le_mul u1 (by linarith) (qp_nonneg θ0.le θ1 p0 _ _) (by positivity)
  have B2 : 2 / t * (4 * (h * X) ^ 2) = h * (256 / θ * X ^ 2) := by rw [ht]; field_simp; ring
  have c2 : (1 + t) * qp p θ (Lx h l m a b) (Ly h l m a b) ≤ (1 + t) * ((1 - 2 * t) * q) := by
    refine mul_le_mul_of_nonneg_left (c.trans (le_of_eq ?_)) (by linarith)
    rw [ht]; ring
  have c3 : (1 + t) * ((1 - 2 * t) * q) ≤ (1 - t) * q := by
    have : 0 ≤ t ^ 2 * q := by positivity
    linarith
  rw [← ht]; linarith

/-! ### One step of the chain -/

/-- `K - 1` near its zero `(R₀, 0)`, with a quadratic remainder. -/
structure Ex (γn Ck h R₀ l m : ℝ) : Prop where
  l0 : 1 / 2 ≤ l
  l1 : l ≤ Ck
  m1 : |m| ≤ Ck
  ex : ∀ R Q : ℝ, |R - R₀| ≤ 1 / 4 → |Q| ≤ 1 / 4 →
    |LocalContraction.KK γn h R Q - 1 - (l * (R - R₀) + m * Q)| ≤ Ck * ((R - R₀) ^ 2 + Q ^ 2)

set_option maxHeartbeats 1000000 in
/-- One step of the chain applied to the cut-off coordinates follows the linearized limit map. -/
theorem pointwise {γn C₀ : ℝ} (hγ : 0 < γn) (C00 : 0 ≤ C₀) : ∃ h₁ Ck : ℝ, 0 < h₁ ∧ h₁ ≤ 1 ∧ 0 ≤ Ck ∧ C₀ * h₁ ≤ 1 / 4 ∧
    (∀ h R₀ : ℝ, 0 < h → h ≤ h₁ → |R₀ - 1| ≤ C₀ * h → LocalContraction.KK γn h R₀ 0 = 1 → ∃ l m, Ex γn Ck h R₀ l m) ∧
    ∀ c' : ℝ, ∃ A, 0 ≤ A ∧ ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E] (N : E →L[ℝ] E) (h σ d κ : ℝ), Reg E γn 0 h σ d κ 0 → Ns N c' d → h ≤ h₁ →
      ∀ R₀ l m : ℝ, |R₀ - 1| ≤ C₀ * h → Ex γn Ck h R₀ l m → ∀ s : E × Dir E,
        |∫ ω, V1 (obs (stepK h σ d κ 0 N (s, ω))) ∂NL E - V1 (obs s) + h * (l * ((obs s).1 - R₀) + m * (obs s).2)| ≤
          A * h * (1 / d ^ 2 + (((obs s).1 - R₀) ^ 2 + (obs s).2 ^ 2)) ∧
        |∫ ω, V2 (obs (stepK h σ d κ 0 N (s, ω))) ∂NL E - V2 (obs s) - h * (2 * (obs s).2 - h * (l * ((obs s).1 - R₀) +
          m * (obs s).2))| ≤ A * h * (1 / d ^ 2 + (((obs s).1 - R₀) ^ 2 + (obs s).2 ^ 2)) := by
  obtain ⟨ha, ha0, ha1, HA⟩ := test_fnK hγ le_rfl (by norm_num : (0 : ℝ) ≤ 4) contDiff_V1 fun z hz => (cut_zero hz).1
  obtain ⟨hb, hb0, hb1, HB⟩ := test_fnK hγ le_rfl (by norm_num : (0 : ℝ) ≤ 4) contDiff_V2 fun z hz => (cut_zero hz).2
  obtain ⟨Ck, hk, Ck0, hk0, hk1, hk4, HK⟩ := KK_lin hγ C00
  obtain ⟨h₁, eh⟩ : ∃ h₁, h₁ = min (min ha hb) (min hk (1 / (2 * (Ck + 1)))) := ⟨_, rfl⟩
  have hha' : h₁ ≤ ha := by rw [eh]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hhb' : h₁ ≤ hb := by rw [eh]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hhk' : h₁ ≤ hk := by rw [eh]; exact (min_le_right _ _).trans (min_le_left _ _)
  refine ⟨h₁, Ck, by rw [eh]; positivity, hha'.trans ha1, Ck0, (mul_le_mul_of_nonneg_left hhk' C00).trans hk4,
    fun h R₀ h0 hh hR hK => ?_, fun c' => ?_⟩
  · obtain ⟨l, m, a, b, c, e⟩ := HK h R₀ h0 (hh.trans hhk') hR hK
    exact ⟨l, m, a, b, c, e⟩
  obtain ⟨Ca, Ca0, HA⟩ := HA c'
  obtain ⟨Cb, Cb0, HB⟩ := HB c'
  obtain ⟨Ct, hCt⟩ : ∃ Ct, Ct = Ca + Cb := ⟨_, rfl⟩
  have Ct0 : 0 ≤ Ct := by rw [hCt]; positivity
  obtain ⟨A, hA⟩ : ∃ A, A = 16 * Ct + 9 * Ck + 4 * 0 + 8 := ⟨_, rfl⟩
  refine ⟨A, by rw [hA]; positivity, ?_⟩
  intro E _ _ _ _ _ N h σ d κ P NK hh R₀ l m hR X s
  obtain ⟨hl, hl', hm, HL⟩ := X
  have h0 := P.par.h0
  have hha := hh.trans hha'
  have hhb := hh.trans hhb'
  have hhk := hh.trans hhk'
  have h1 : h ≤ 1 := hha.trans ha1
  have hCk : h * Ck ≤ 1 / 2 := by
    have : h ≤ 1 / (2 * (Ck + 1)) := hh.trans (by rw [eh]; exact (min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at this; linarith
  obtain ⟨g, g0, g1, hg⟩ := DstarLocal.Reg.refresh P
  obtain rfl : g = 0 := le_antisymm g1 g0
  have hR4 : |R₀ - 1| ≤ 1 / 4 := hR.trans ((mul_le_mul_of_nonneg_left hhk C00).trans hk4)
  obtain ⟨i, hi⟩ : ∃ i, i = 1 / d ^ 2 := ⟨_, rfl⟩
  have i0 : 0 ≤ i := by rw [hi]; positivity
  have hhi : h / d ^ 2 = h * i := by rw [hi]; ring
  -- near the fixed point the cut-off is inactive
  have near : |(obs s).1 - R₀| ≤ 1 / 4 → |(obs s).2| ≤ 1 / 4 → ‖s.1‖ < √4 + 1 ∧ (obs s).1 ≤ 3 ∧
      (Fl h σ (0 ^ 2 * d ^ 2) (obs s)).1 ≤ 3 ∧
      (Fl h σ (0 ^ 2 * d ^ 2) (obs s)).1 = (obs s).1 + 2 * h * (obs s).2 + h ^ 2 *
          (1 - LocalContraction.KK γn h (obs s).1 (obs s).2) ∧
      (Fl h σ (0 ^ 2 * d ^ 2) (obs s)).2 = (1 - 0 * h) * ((obs s).2 + h * (1 - LocalContraction.KK γn h (obs s).1 (obs s).2)) ∧
      |LocalContraction.KK γn h (obs s).1 (obs s).2 - 1 - (l * ((obs s).1 - R₀) + m * (obs s).2)| ≤
        Ck * (((obs s).1 - R₀) ^ 2 + (obs s).2 ^ 2) := fun h2 h3 => by
    have k := HL _ _ h2 h3
    have e1 : (Fl h σ (0 ^ 2 * d ^ 2) (obs s)).1 = (obs s).1 + 2 * h * (obs s).2 + h ^ 2 *
        (1 - LocalContraction.KK γn h (obs s).1 (obs s).2) := by
      simp only [Fl]; rw [P.s_eq, F1_eq]
    have e2 : (Fl h σ (0 ^ 2 * d ^ 2) (obs s)).2 = (1 - 0 * h) * ((obs s).2 + h *
        (1 - LocalContraction.KK γn h (obs s).1 (obs s).2)) := by
      simp only [Fl]; rw [P.s_eq, hg, F2_eq]
    have eR : (obs s).1 = ‖s.1‖ ^ 2 := rfl
    obtain ⟨a1, a2⟩ := abs_le.mp h2
    obtain ⟨b1, b2⟩ := abs_le.mp h3
    obtain ⟨r1, r2⟩ := abs_le.mp hR4
    have R3 : (obs s).1 ≤ 3 / 2 := by linarith
    refine ⟨?_, by linarith, ?_, e1, e2, k⟩
    · have : √(4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact sqrt_sq (by norm_num)
      rw [this]
      have : ‖s.1‖ ≤ 2 := by
        refine (abs_le_of_sq_le_sq' ?_ (by norm_num)).2
        rw [← eR]; linarith
      linarith
    · rw [e1]
      generalize (obs s).1 = R at *
      generalize (obs s).2 = Q at *
      generalize LocalContraction.KK γn h R Q = K at *
      have u2 : (R - R₀) ^ 2 + Q ^ 2 ≤ 1 / 8 := by
        have x1 := sq_le_sq' a1 a2
        have x2 := sq_le_sq' b1 b2
        linarith
      have k1 := (abs_le.mp k).1
      have k2 : |l * (R - R₀) + m * Q| ≤ Ck / 2 := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ l)]
        have y1 := mul_le_mul hl' h2 (abs_nonneg _) Ck0
        have y2 := mul_le_mul hm h3 (abs_nonneg _) Ck0
        linarith
      have k3 := (abs_le.mp k2).1
      have k4 := mul_le_mul_of_nonneg_left u2 Ck0
      have k5 : 1 - K ≤ Ck := by linarith
      have k6 : h ^ 2 * (1 - K) ≤ 1 / 2 := by
        have z1 := mul_le_mul_of_nonneg_left k5 (sq_nonneg h)
        have z2 : h ^ 2 * Ck ≤ h * Ck := by
          have : h ^ 2 ≤ h := by nlinarith
          exact mul_le_mul_of_nonneg_right this Ck0
        linarith
      have k7 : 2 * h * Q ≤ 1 / 2 := by nlinarith
      linarith
  rw [← hi]
  constructor
  · have k := point_Q (I := ∫ ω, V1 (obs (stepK h σ d κ 0 N (s, ω))) ∂NL E) (Vz := V1 (obs s)) (u := (obs s).1 - R₀)
      (v := (obs s).2) (F := (Fl h σ (0 ^ 2 * d ^ 2) (obs s)).2) (K := LocalContraction.KK γn h (obs s).1 (obs s).2)
      (g := 0) (Γ := 0) (h := h) (l := l) (m := m) (i := i) Ct0 le_rfl le_rfl h0.le (by rw [zero_mul]; exact zero_le_one)
      hl hl' hm i0
      ((HA E N h σ d κ 0 P NK hha s).1.trans (mul_le_mul_of_nonneg_right (by rw [hCt]; linarith) h0.le)) fun h2 h3 => by
        obtain ⟨n1, n2, n3, -, n5, n6⟩ := near h2 h3
        have x := (HA E N h σ d κ 0 P NK hha s).2 n1
        rw [(cut_one n3).1, hhi] at x
        exact ⟨x.trans (mul_le_mul_of_nonneg_right (by rw [hCt]; linarith) (by positivity)), (cut_one n2).1, n5, n6⟩
    rw [show 0 * (obs s).2 + (1 - 0 * h) * (l * ((obs s).1 - R₀) + m * (obs s).2) = l * ((obs s).1 - R₀) + m * (obs s).2 by
      ring] at k
    rw [hA]; exact k
  · have k := point_R (I := ∫ ω, V2 (obs (stepK h σ d κ 0 N (s, ω))) ∂NL E) (Vz := V2 (obs s)) (R := (obs s).1)
      (u := (obs s).1 - R₀) (v := (obs s).2) (F := (Fl h σ (0 ^ 2 * d ^ 2) (obs s)).1)
      (K := LocalContraction.KK γn h (obs s).1 (obs s).2) (Γ := 0) (h := h) (l := l) (m := m) (i := i) Ct0 le_rfl h0.le h1
      hl hl' hm i0
      ((HB E N h σ d κ 0 P NK hhb s).1.trans (mul_le_mul_of_nonneg_right (by rw [hCt]; linarith) h0.le)) fun h2 h3 => by
        obtain ⟨n1, n2, n3, n4, -, n6⟩ := near h2 h3
        have x := (HB E N h σ d κ 0 P NK hhb s).2 n1
        rw [(cut_one n3).2, hhi] at x
        exact ⟨x.trans (mul_le_mul_of_nonneg_right (by rw [hCt]; linarith) (by positivity)), (cut_one n2).2, n4, n6⟩
    rw [hA]; exact k

/-- The cut-off changes the coordinates only far from the fixed point. -/
theorem cut_diff {z : ℝ × ℝ} {R₀ : ℝ} (hR : |R₀ - 1| ≤ 1 / 4) : |z.1 - V2 z| ≤ 24 * ((z.1 - R₀) ^ 2 + z.2 ^ 2) ∧
    |z.2 - V1 z| ≤ 24 * ((z.1 - R₀) ^ 2 + z.2 ^ 2) := by
  have q0 : 0 ≤ 24 * ((z.1 - R₀) ^ 2 + z.2 ^ 2) := by positivity
  rcases le_total z.1 3 with h | h
  · obtain ⟨a, b⟩ := cut_one h
    rw [a, b, sub_self, sub_self, abs_zero]; exact ⟨q0, q0⟩
  · have a0 := smoothTransition.nonneg (4 - z.1)
    have a1 := smoothTransition.le_one (4 - z.1)
    obtain ⟨r1, r2⟩ := abs_le.mp hR
    have u1 : 1 ≤ z.1 - R₀ := by linarith
    have u2 : z.1 - R₀ ≤ (z.1 - R₀) ^ 2 := by nlinarith
    simp only [V1, V2]
    generalize smoothTransition (4 - z.1) = χ at *
    constructor
    · rw [show z.1 - χ * z.1 = (1 - χ) * z.1 by ring, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - χ),
        abs_of_nonneg (by linarith : 0 ≤ z.1)]
      have : (1 - χ) * z.1 ≤ 1 * z.1 := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      linarith [sq_nonneg z.2]
    · rw [show z.2 - χ * z.2 = (1 - χ) * z.2 by ring, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - χ)]
      have : (1 - χ) * |z.2| ≤ 1 * |z.2| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      have k : |z.2| ≤ 1 + z.2 ^ 2 := by nlinarith [sq_abs z.2, sq_nonneg (|z.2| - 1)]
      linarith [sq_nonneg z.2]

end RTS.StepUCycleLin
