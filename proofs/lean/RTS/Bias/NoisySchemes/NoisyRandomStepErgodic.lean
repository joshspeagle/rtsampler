import RTS.Bias.NoisySchemes.NoisyRandomStepChain
import RTS.Bias.RandomLength.MixedSchemeDrift

/-!
# Uniform ergodicity of the chain with noisy scores and random steps (paper: `prop:noisy-scheme`(i), compare `lem:gc-drift`,
`prop:gc-ergodic`)

`npass`: far from the origin every kick turns the velocity towards the score, also with noise. The total deficit of the
displacement in the direction of the score is the first deficit times a weight `lag`, plus the sum of the squared
perturbations of the kicks. For every sequence of steps the kicks stay behind the drifts by at most one step, which bounds
`lag` (`lag_bw`). This gives a drift condition (`drift_x`) with constants that do not depend on the number of steps and on
the noise level. The trajectories are close to the flow in mean square and Lipschitz with a probability close to one, so that
the minorization of `lem:gc-minor` applies (`erg_x`).
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal

namespace RTS.NmixErg

open Sampler Existence FlowMap FlowSteps AvgKick ShadowThm ShadowDensity BiasKernel BiasMain BiasTame BiasSource BiasRun
    BiasDrift MixtWord
open BiasHarris BiasAbstract BiasShoot BiasDoeblin BiasErgodic
open NmixWord NmixMerge NmixSum NmixChain BiasEqui BiasRadial
open CoordPath (seqL cons cons_law measurable_cons)
open BiasExp (em em_nonneg)

section lag

/-- The weight of the first deficit in the total deficit of a word. -/
noncomputable def lag (β : ℝ) : List Sub → ℝ
  | [] => 0
  | .drift a :: l => a + lag β l
  | .kick b :: l => exp (-(β * b)) * lag β l

theorem lag_nonneg (β : ℝ) {l : List Sub} (hl : Pos l) : 0 ≤ lag β l := by
  induction l with
  | nil => exact le_rfl
  | cons s l ih =>
    cases s with
    | drift a => exact add_nonneg hl.1 (ih hl.2)
    | kick b => exact mul_nonneg (exp_pos _).le (ih hl.2)

theorem lag_le {β : ℝ} (β0 : 0 ≤ β) {l : List Sub} (hl : Pos l) : lag β l ≤ darc l := by
  induction l with
  | nil => exact le_rfl
  | cons s l ih =>
    cases s with
    | drift a => simp only [lag, darc, abs_of_nonneg hl.1]; have := ih hl.2; linarith
    | kick b =>
      simp only [lag, darc]
      have h1 : exp (-(β * b)) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg β0 hl.1))
      exact (mul_le_of_le_one_left (lag_nonneg β hl.2) h1).trans (ih hl.2)

theorem lag_app {β : ℝ} (β0 : 0 ≤ β) {l l' : List Sub} (hl : Pos l) (hl' : Pos l') :
    lag β (l ++ l') ≤ darc l + exp (-(β * ksum l)) * lag β l' := by
  induction l with
  | nil => simp [darc, FlowSteps.ksum]
  | cons s l ih =>
    cases s with
    | drift a =>
      simp only [List.cons_append, lag, darc, FlowSteps.ksum, abs_of_nonneg hl.1]; have := ih hl.2; linarith
    | kick b =>
      simp only [List.cons_append, lag, darc, FlowSteps.ksum]
      have h1 : exp (-(β * b)) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg β0 hl.1))
      calc exp (-(β * b)) * lag β (l ++ l') ≤ exp (-(β * b)) * (darc l + exp (-(β * FlowSteps.ksum l)) * lag β l') :=
            mul_le_mul_of_nonneg_left (ih hl.2) (exp_pos _).le
        _ = exp (-(β * b)) * darc l + exp (-(β * (b + FlowSteps.ksum l))) * lag β l' := by
            rw [mul_add, ← mul_assoc, ← exp_add]; congr 3; ring
        _ ≤ _ := by have := mul_le_of_le_one_left (darc_nonneg l) h1; linarith

theorem lag_end (β b : ℝ) (l : List Sub) : lag β (l ++ [.kick b]) = lag β l := by
  induction l with
  | nil => simp [lag]
  | cons s l ih => cases s <;> simp only [List.cons_append, lag, ih]

theorem ksum_scale (t : ℝ) (l : List Sub) : ksum (l.map (scale t)) = t * ksum l := by
  induction l with
  | nil => simp [FlowSteps.ksum]
  | cons s l ih => cases s <;> simp only [List.map_cons, scale, FlowSteps.ksum, ih] <;> ring

variable {J : Type*} {α : J → ℝ} {T : J → List Sub}

/-- **The weight of the first deficit** is `O(h + 1/β)` for every sequence of steps. -/
theorem lag_bw (hT : ∀ j, Stp (α j) (T j)) {β t A : ℝ} (β0 : 0 < β) (t0 : 0 < t) (hA : A = t / (1 - exp (-(β * t / 2))))
    (c : List J) :
    ∀ o : Option J, lag β ((bw α T o c).map (scale t)) ≤ A := by
  obtain ⟨q, hq⟩ : ∃ q, q = exp (-(β * t / 2)) := ⟨_, rfl⟩
  have q1 : q < 1 := by rw [hq, ← exp_zero]; exact exp_lt_exp.mpr (neg_lt_zero.mpr (by positivity))
  rw [← hq] at hA
  have A0 : 0 < A := by rw [hA]; exact div_pos t0 (by linarith)
  have Aq : t + q * A = A := by
    rw [hA]; have : 1 - q ≠ 0 := by linarith
    field_simp; ring
  induction c with
  | nil => intro o; simp only [bw, List.map_nil, lag]; exact A0.le
  | cons j c ih =>
    intro o
    obtain ⟨o0, o1⟩ := av_bd hT o
    have s := hT j
    have e : bw α T o (j :: c) = (.kick (av α o + α j) :: T j) ++ bw α T (some j) c := rfl
    have p1 : Pos (.kick (av α o + α j) :: T j) := ⟨add_nonneg o0 s.a0, s.pos⟩
    have p2 : Pos (bw α T (some j) c) := by
      have := (wx_arc hT (some j) none c).1
      rw [wx_none] at this
      exact (pos_app.mp this).1
    rw [e, List.map_append]
    refine (lag_app β0.le (NmixNear.pos_scale t0.le p1) (NmixNear.pos_scale t0.le p2)).trans ?_
    have d1 : darc ((.kick (av α o + α j) :: T j).map (scale t)) = t := by
      rw [darc_scale t0.le]
      have : darc (.kick (av α o + α j) :: T j) = 1 := by
        change darc (T j) = 1
        rw [darc_pos s.pos, s.ds]
      rw [this, mul_one]
    have k1 : t / 2 ≤ ksum ((.kick (av α o + α j) :: T j).map (scale t)) := by
      rw [ksum_scale]
      have : (1 : ℝ) / 2 ≤ ksum (.kick (av α o + α j) :: T j) := by
        simp only [FlowSteps.ksum]
        have := s.ks
        have := s.a1
        linarith
      have := mul_le_mul_of_nonneg_left this t0.le
      linarith
    have q2 : exp (-(β * ksum ((.kick (av α o + α j) :: T j).map (scale t)))) ≤ q := by
      rw [hq]
      refine exp_le_exp.mpr (neg_le_neg ?_)
      have := mul_le_mul_of_nonneg_left k1 β0.le
      linarith
    rw [d1]
    calc t + exp (-(β * ksum ((.kick (av α o + α j) :: T j).map (scale t)))) * lag β
           ((bw α T (some j) c).map (scale t)) ≤ t + q * A :=
          add_le_add le_rfl
              (mul_le_mul q2 (ih _) (lag_nonneg _ (NmixNear.pos_scale t0.le p2)) (by rw [hq]; exact (exp_pos _).le))
      _ = A := Aq

end lag

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The weighted sum of the squared perturbations of the kicks. -/
noncomputable def qs {E : Type*} [NormedAddCommGroup E] (u v : ℝ) : List Sub → (ℕ → E) → ℝ
  | [], _ => 0
  | s :: l, ω => karc [s] * (u + v * ‖ω 0‖) ^ 2 + qs u v l (sh ω)

theorem qs_nonneg {E : Type*} [NormedAddCommGroup E] (u v : ℝ) (l : List Sub) : ∀ ω : ℕ → E, 0 ≤ qs u v l ω := by
  induction l with
  | nil => intro ω; exact le_rfl
  | cons s l ih => intro ω; exact add_nonneg (mul_nonneg (karc_nonneg _) (sq_nonneg _)) (ih _)

variable {L : E → ℝ} {σ : ℝ}

/-- **The displacement in the direction of a strong score**, with noise in every kick. -/
theorem npass {e x₀ : E} (he : ‖e‖ = 1) {c σ₀ u v κ S : ℝ} (c0 : 0 ≤ c) (s0 : 0 < σ₀) (κ0 : 0 ≤ κ)
    (hF : ∀ ζ y : E, ‖y - x₀‖ ≤ S → ∃ d, ‖d‖ ≤ u + v * ‖ζ‖ ∧ nf L σ ζ y = c • (σ₀ • e + d)) (l : List Sub) (hl : Pos l) :
    ∀ (ω : ℕ → E) (z : Phase E), ‖z.1 - x₀‖ + darc l ≤ S → dv e z.2 + c / (2 * σ₀) * qs u v l ω ≤ 2 - κ →
      darc l - ⟪(rn L σ l ω z).1 - z.1, e⟫ ≤ lag (c * σ₀ * κ / 2) l * dv e z.2 + darc l * (c / (2 * σ₀) * qs u v l ω) := by
  obtain ⟨β, hβ⟩ : ∃ β, β = c * σ₀ * κ / 2 := ⟨_, rfl⟩
  have β0 : 0 ≤ β := by rw [hβ]; positivity
  obtain ⟨w, hw⟩ : ∃ w, w = c / (2 * σ₀) := ⟨_, rfl⟩
  have w0 : 0 ≤ w := by rw [hw]; positivity
  rw [← hβ, ← hw]
  induction l with
  | nil => intro ω z _ _; simp [rn_nil, darc, lag]
  | cons s l ih =>
    intro ω z h1 h2
    have Y0 : 0 ≤ w * qs u v l (sh ω) := mul_nonneg w0 (qs_nonneg _ _ _ _)
    cases s with
    | drift a =>
      obtain ⟨a0, hl'⟩ := hl
      have k0 : karc [Sub.drift a] = 0 := by simp [karc]
      simp only [darc, abs_of_nonneg a0, qs, k0, zero_mul, zero_add, lag] at h1 h2 ⊢
      have e1 : rn L σ (.drift a :: l) ω z = rn L σ l (sh ω) (z.1 + a • (z.2 : E), z.2) := rfl
      have n1 : ‖a • (z.2 : E)‖ = a := by rw [norm_smul, norm_dir, mul_one, Real.norm_of_nonneg a0]
      have i := ih hl' (sh ω) (z.1 + a • (z.2 : E), z.2) (by
        have e2 : z.1 + a • (z.2 : E) - x₀ = (z.1 - x₀) + a • (z.2 : E) := by abel
        change ‖z.1 + a • (z.2 : E) - x₀‖ + darc l ≤ S
        rw [e2]
        have := norm_add_le (z.1 - x₀) (a • (z.2 : E))
        rw [n1] at this; linarith) h2
      rw [e1]
      have e3 : (rn L σ l (sh ω) (z.1 + a • (z.2 : E), z.2)).1 - z.1 =
          ((rn L σ l (sh ω) (z.1 + a • (z.2 : E), z.2)).1 - (z.1 + a • (z.2 : E))) + a • (z.2 : E) := by abel
      rw [e3, inner_add_left, real_inner_smul_left]
      have e4 : ⟪(z.2 : E), e⟫ = 1 - dv e z.2 := by unfold dv; ring
      rw [e4]
      have p := mul_nonneg a0 Y0
      simp only at i
      linarith
    | kick b =>
      obtain ⟨b0, hl'⟩ := hl
      have k0 : karc [Sub.kick b] = b := by simp [karc, abs_of_nonneg b0]
      simp only [darc, qs, k0, lag] at h1 h2 ⊢
      have e1 : rn L σ (.kick b :: l) ω z = rn L σ l (sh ω) (z.1, KK (b • nf L σ (ω 0) z.1) z.2) := rfl
      obtain ⟨d, hd, eF⟩ := hF (ω 0) z.1 (by have := darc_nonneg l; linarith)
      have ew : b • nf L σ (ω 0) z.1 = (b * c) • (σ₀ • e + d) := by rw [eF, smul_smul]
      obtain ⟨ε, hε⟩ : ∃ ε, ε = w * (b * (u + v * ‖ω 0‖) ^ 2) := ⟨_, rfl⟩
      have ε0 : 0 ≤ ε := by rw [hε]; positivity
      have ee : b * c * (u + v * ‖ω 0‖) ^ 2 / (2 * σ₀) = ε := by rw [hε, hw]; ring
      have eb : b * c * σ₀ * κ / 2 = β * b := by rw [hβ]; ring
      rw [mul_add, ← hε] at h2 ⊢
      obtain ⟨j1, j2⟩ := kick_al he (by positivity : 0 ≤ b * c) s0 hd κ0 z.2 (by rw [ee]; linarith)
      rw [← ew, ee] at j1 j2
      rw [eb] at j2
      have i := ih hl' (sh ω) (z.1, KK (b • nf L σ (ω 0) z.1) z.2) h1 (by simp only; linarith)
      rw [e1]
      simp only at i
      refine i.trans ?_
      have x1 := mul_le_mul_of_nonneg_left j2 (lag_nonneg β hl')
      have x2 := mul_le_mul_of_nonneg_right (lag_le β0 hl') ε0
      linarith

variable [MeasurableSpace E] [BorelSpace E]

theorem meas_qs (u v : ℝ) (l : List Sub) : Measurable (qs u v l : (ℕ → E) → ℝ) := by
  induction l with
  | nil => exact measurable_const
  | cons s l ih =>
    have h0 : Measurable fun ω : ℕ → E => ω 0 := measurable_pi_apply 0
    exact (((h0.norm.const_mul v).const_add u).pow_const 2 |>.const_mul (karc [s])).add (ih.comp meas_sh)

/-- The mean of the sum of the squared perturbations. -/
theorem qs_mom (u v : ℝ) : ∃ g : ℝ, 0 ≤ g ∧ ∀ l : List Sub,
    ∫⁻ ω, ENNReal.ofReal (qs u v l ω) ∂seqL (stdGaussian E) ≤ ENNReal.ofReal (karc l * g) := by
  have i0 : Integrable (fun ζ : E => (u + v * ‖ζ‖) ^ 2) (stdGaussian E) := by
    have := (AvgGauss.integrable_weight (E := E) 2 0).const_mul ((|u| + |v|) ^ 2)
    refine this.mono' (by fun_prop) (.of_forall fun ζ => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), zero_mul, exp_zero, mul_one, ← mul_pow, ← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_norm]
    nlinarith [abs_nonneg u, abs_nonneg v, norm_nonneg ζ, mul_nonneg (abs_nonneg u) (norm_nonneg ζ)]
  refine ⟨∫ ζ, (u + v * ‖ζ‖) ^ 2 ∂stdGaussian E, integral_nonneg fun ζ => sq_nonneg _, fun l => ?_⟩
  obtain ⟨g, hg⟩ : ∃ g, g = ∫ ζ : E, (u + v * ‖ζ‖) ^ 2 ∂stdGaussian E := ⟨_, rfl⟩
  have g0 : 0 ≤ g := by rw [hg]; exact integral_nonneg fun ζ => sq_nonneg _
  rw [← hg]
  induction l with
  | nil => simp [qs, karc]
  | cons s l ih =>
    rw [lint_cons (meas_qs u v (s :: l)).ennreal_ofReal]
    have e : ∀ (ζ : E) (ω : ℕ → E), qs u v (s :: l) (cons (ζ, ω)) = karc [s] * (u + v * ‖ζ‖) ^ 2 + qs u v l ω := fun _ _ => rfl
    have k0 := karc_nonneg [s]
    calc ∫⁻ ζ : E, ∫⁻ ω, ENNReal.ofReal (qs u v (s :: l) (cons (ζ, ω))) ∂seqL (stdGaussian E) ∂stdGaussian E
        ≤ ∫⁻ ζ : E, (ENNReal.ofReal (karc [s] * (u + v * ‖ζ‖) ^ 2) + ENNReal.ofReal (karc l * g)) ∂stdGaussian E := by
          refine lintegral_mono fun ζ => ?_
          simp only [e]
          simp only [ENNReal.ofReal_add (mul_nonneg k0 (sq_nonneg _)) (qs_nonneg _ _ _ _)]
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
          gcongr
      _ = ENNReal.ofReal (karc (s :: l) * g) := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
            ← ofReal_integral_eq_lintegral_ofReal (i0.const_mul _) (.of_forall fun ζ => mul_nonneg k0 (sq_nonneg _)),
                integral_const_mul, ← hg,
            ← ENNReal.ofReal_add (mul_nonneg k0 g0) (mul_nonneg (karc_nonneg l) g0), karc_cons s l, add_mul]

/-- Markov's inequality in the form used here. -/
theorem markov {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ} (mf : Measurable f) {C Q η : ℝ} (Q0 : 0 < Q)
    (hC : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ ENNReal.ofReal C) (h : C ≤ η * Q) : μ {x | Q < f x} ≤ ENNReal.ofReal η := by
  have q0 : ENNReal.ofReal Q ≠ 0 := (ENNReal.ofReal_pos.mpr Q0).ne'
  have m1 := meas_ge_le_lintegral_div (μ := μ) mf.ennreal_ofReal.aemeasurable q0 ENNReal.ofReal_ne_top
  have s : {x | Q < f x} ⊆ {x | ENNReal.ofReal Q ≤ ENNReal.ofReal (f x)} := fun x hx => ENNReal.ofReal_le_ofReal (le_of_lt hx)
  refine (measure_mono s).trans (m1.trans ?_)
  refine (ENNReal.div_le_div_right hC _).trans ?_
  rw [← ENNReal.ofReal_div_of_pos Q0]
  exact ENNReal.ofReal_le_ofReal (by rw [div_le_iff₀ Q0]; exact h)

section steps

variable {J : Type*} [MeasurableSpace J] [Finite J] [MeasurableSingletonClass J] {α : J → ℝ} {T : J → List Sub} (P : Measure J)
    [IsProbabilityMeasure P]

/-- A bound of the means over the noise that holds for every choice of the steps. -/
theorem pair_bd (α : J → ℝ) (T : J → List Sub) (S : ℝ) (K : ℕ) {g : List Sub → (ℕ → E) → ℝ} (mg : ∀ l, Measurable (g l))
    {C : ℝ}
    (H : ∀ c, ∫⁻ ω, ENNReal.ofReal (g (xw α T S K c) ω) ∂seqL (stdGaussian E) ≤ ENNReal.ofReal C) :
    Measurable (fun q : (ℕ → J) × (ℕ → E) => g (xw α T S K q.1) q.2) ∧
      ∫⁻ q : (ℕ → J) × (ℕ → E), ENNReal.ofReal (g (xw α T S K q.1) q.2)
          ∂((seqL P).prod (seqL (stdGaussian E))) ≤ ENNReal.ofReal C := by
  have m1 : Measurable (fun q : (ℕ → J) × (ℕ → E) => g (xw α T S K q.1) q.2) :=
    meas_ch K (g := fun l (ω : ℕ → E) => g ((wx α T none l none).map (scale (S / K))) ω) fun l => mg _
  refine ⟨m1, ?_⟩
  rw [lintegral_prod _ m1.ennreal_ofReal.aemeasurable]
  refine (lintegral_mono fun c => H c).trans ?_
  rw [lintegral_const, measure_univ, mul_one]

end steps

section drift

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {J : Type} {L : E → ℝ} {m b M Γ γ : ℝ} {α : J → ℝ} {T : J → List Sub}

/-- Far from the origin the trajectory ends closer to the origin, unless the velocity starts close to the outward direction
or the noise is large. -/
theorem inward_x (h : Tame L m b M Γ γ) (hT : ∀ j, Stp (α j) (T j)) (hD : 2 ≤ Module.finrank ℝ E) {S Sg : ℝ} (S0 : 0 < S) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ κ Q : ℝ, 0 < κ → κ ≤ 1 → 0 < Q → ∃ R₀ : ℝ, 0 < R₀ ∧ ∃ K₀ : ℕ, 0 < K₀ ∧
      ∀ K ≥ K₀, ∀ σ : ℝ, |σ| ≤ Sg → ∀ x : E, R₀ ≤ ‖x‖ → ‖(‖scr L x‖)⁻¹ • scr L x‖ = 1 ∧
        ∀ (u : Dir E) (c : ℕ → J) (ω : ℕ → E), dv ((‖scr L x‖)⁻¹ • scr L x) u ≤ 2 - 2 * κ →
            qs (M * S) Sg (xw α T S K c) ω ≤ Q →
          ‖xF L α T S K σ (x, (u, (c, ω)))‖ ≤ ‖x‖ - δ := by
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
  obtain ⟨X2, hX2⟩ : ∃ X2, X2 = 1024 / (c₀ * κ * (S * μ ^ 2)) := ⟨_, rfl⟩
  obtain ⟨X3, hX3⟩ : ∃ X3, X3 = 32 * c₀ * Q / μ ^ 2 := ⟨_, rfl⟩
  have X10 : 0 < X1 := by rw [hX1]; positivity
  have X20 : 0 < X2 := by rw [hX2]; positivity
  have X30 : 0 < X3 := by rw [hX3]; positivity
  have s0 := norm_nonneg (scr L 0)
  have y1 : 0 ≤ 4 * b / m := by positivity
  have y2 : 0 ≤ ‖scr L 0‖ / M := by positivity
  have y3 : 0 ≤ S / μ := by positivity
  have y4 : 0 ≤ 2 * (X1 + X2 + X3) / m := by positivity
  refine ⟨1 + 4 * b / m + ‖scr L 0‖ / M + S / μ + 2 * (X1 + X2 + X3) / m, by linarith, ⌈256 / μ ^ 2⌉₊ + 1, by
      omega, fun K hK σ hσ x hx => ?_⟩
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
  have r5 : 2 * (X1 + X2 + X3) / m ≤ ‖x‖ := by linarith
  rw [div_le_iff₀ m0] at r2 r5
  rw [div_le_iff₀ M0] at r3
  obtain ⟨g3, xe⟩ := far h r1 r2 r3 μ0 μ2
  obtain ⟨σ₀, hσ₀⟩ : ∃ σ₀, σ₀ = ‖scr L x‖ := ⟨_, rfl⟩
  rw [← hσ₀] at g3 xe ⊢
  have mr : 0 ≤ m * ‖x‖ := by positivity
  have g4 : X1 + X2 + X3 ≤ σ₀ := by linarith
  have σp : 0 < σ₀ := by linarith
  obtain ⟨e, he⟩ : ∃ e, e = σ₀⁻¹ • scr L x := ⟨_, rfl⟩
  have ne : ‖e‖ = 1 := by rw [he, norm_smul, norm_inv, Real.norm_of_nonneg σp.le, ← hσ₀, inv_mul_cancel₀ σp.ne']
  have es : scr L x = σ₀ • e := by rw [he, smul_smul, mul_inv_cancel₀ σp.ne', one_smul]
  rw [← he] at xe ⊢
  refine ⟨ne, fun u c ω hu hω => ?_⟩
  -- the field near `x`
  have hF : ∀ ζ y : E, ‖y - x‖ ≤ S → ∃ d, ‖d‖ ≤ M * S + Sg * ‖ζ‖ ∧ nf L σ ζ y = c₀ • (σ₀ • e + d) := fun ζ y hy => by
    refine ⟨scr L y - scr L x + σ • ζ, ?_, ?_⟩
    · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact (h.lip y x).trans (mul_le_mul_of_nonneg_left hy M0.le)
      · rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right hσ (norm_nonneg _)
    · rw [← es, nf, ← hc₀]; congr 1; abel
  obtain ⟨l, hl⟩ : ∃ l, l = xw α T S K c := ⟨_, rfl⟩
  rw [← hl] at hω
  obtain ⟨p, d, -, -⟩ := wx_arc hT none none (ch K c)
  have pl : Pos l := by rw [hl, xw]; exact NmixNear.pos_scale (by rw [← ht]; exact t0.le) p
  have dl : darc l = S := by
    have t0' : 0 ≤ S / (K : ℝ) := by rw [← ht]; exact t0.le
    rw [hl, xw, darc_scale t0', darc_pos p, d, ch_len, div_mul_cancel₀ _ K0.ne']
  obtain ⟨Y, hY⟩ : ∃ Y, Y = c₀ / (2 * σ₀) * qs (M * S) Sg l ω := ⟨_, rfl⟩
  have Y0 : 0 ≤ Y := by rw [hY]; exact mul_nonneg (by positivity) (qs_nonneg _ _ _ _)
  have Y2 : Y ≤ c₀ * Q / (2 * σ₀) := by
    rw [hY]
    calc c₀ / (2 * σ₀) * qs (M * S) Sg l ω ≤ c₀ / (2 * σ₀) * Q := by gcongr
      _ = _ := by ring
  have Y1 : Y ≤ κ := by
    refine Y2.trans ?_
    rw [div_le_iff₀ (by positivity)]
    have h1 : c₀ * Q / κ ≤ σ₀ := by linarith
    rw [div_le_iff₀ κ0] at h1
    have : 0 ≤ κ * σ₀ := by positivity
    linarith
  have Y3 : Y ≤ μ ^ 2 / 64 := by
    refine Y2.trans ?_
    rw [div_le_iff₀ (by positivity)]
    have h1 : 32 * c₀ * Q / μ ^ 2 ≤ σ₀ := by linarith
    rw [div_le_iff₀ (by positivity)] at h1
    linarith
  have tr := npass (S := S) ne c0.le σp κ0.le hF l pl ω (x, u) (by simp only [sub_self, norm_zero, zero_add]; exact dl.le)
    (by rw [← hY]; simp only; linarith)
  rw [← hY, dl] at tr
  simp only at tr
  obtain ⟨β, hβ⟩ : ∃ β, β = c₀ * σ₀ * κ / 2 := ⟨_, rfl⟩
  have β0 : 0 < β := by rw [hβ]; positivity
  obtain ⟨A, hA⟩ : ∃ A, A = t / (1 - exp (-(β * t / 2))) := ⟨_, rfl⟩
  have lb : lag β l ≤ A := by
    rw [hl, xw, wx_none, List.map_append, ← ht]
    have : ([Sub.kick (av α (pe none (ch K c)))]).map (scale t) = [Sub.kick (t * av α (pe none (ch K c)))] := rfl
    rw [this, lag_end]
    exact lag_bw hT β0 t0 hA _ _
  obtain ⟨A0, A1⟩ := geom_bd t0 (by positivity : 0 < β * t / 2)
  rw [← hA] at A0 A1
  have A2 : t / (β * t / 2) ≤ S * μ ^ 2 / 256 := by
    have h1 : 1024 / (c₀ * κ * (S * μ ^ 2)) ≤ σ₀ := by linarith
    rw [div_le_iff₀ (by positivity)] at h1
    have e1 : t / (β * t / 2) = 4 / (c₀ * σ₀ * κ) := by rw [hβ]; field_simp; ring
    rw [e1, div_le_iff₀ (by positivity)]
    linarith
  rw [← hβ] at tr
  have def' : S - ⟪(rn L σ l ω (x, u)).1 - x, e⟫ ≤ S * μ ^ 2 / 32 := by
    refine tr.trans ?_
    have h1 : lag β l * dv e u ≤ A * 2 := mul_le_mul lb (dv_le ne u) (dv_nonneg ne u) A0
    have h2 : S * Y ≤ S * (μ ^ 2 / 64) := mul_le_mul_of_nonneg_left Y3 S0.le
    linarith
  have disp := rn_move (L := L) (σ := σ) l ω (x, u)
  rw [dl] at disp
  have eF : xF L α T S K σ (x, (u, (c, ω))) = (rn L σ l ω (x, u)).1 := by rw [hl]; rfl
  rw [eF]
  simp only at disp
  have fin := shorten (x := x) ne S0 μ0 μ1 r4 xe disp def'
  rw [add_sub_cancel] at fin
  exact fin

variable [Nontrivial E] [Finite J] [MeasurableSpace J] [MeasurableSingletonClass J] (P : Measure J) [IsProbabilityMeasure P]

/-- **The drift condition**, uniformly in the number of steps and the noise level. -/
theorem drift_x (h : Tame L m b M Γ γ) (hT : ∀ j, Stp (α j) (T j)) (hD : 2 ≤ Module.finrank ℝ E) {S Sg lam : ℝ} (S0 : 0 < S)
    (l0 : 0 < lam) :
    ∃ q K₁ : ℝ, 0 ≤ q ∧ q < 1 ∧ 0 < K₁ ∧ ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ σ : ℝ, |σ| ≤ Sg → Drift (Xk L α T S K σ P) (wt lam) q K₁ := by
  obtain ⟨δ, δ0, H⟩ := inward_x (Sg := Sg) h hT hD S0
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = exp (-(lam * δ)) := ⟨_, rfl⟩
  have θ0 : 0 < θ := by rw [hθ]; exact exp_pos _
  have θ1 : θ < 1 := by rw [hθ, ← exp_zero]; exact exp_lt_exp.mpr (neg_lt_zero.mpr (by positivity))
  obtain ⟨η, hη⟩ : ∃ η, η = (1 - θ) / (4 * exp (lam * S)) := ⟨_, rfl⟩
  have eS := exp_pos (lam * S)
  have η0 : 0 < η := by rw [hη]; exact div_pos (by linarith) (by positivity)
  obtain ⟨κ, κ0, κ1, hκ⟩ := cap_small (E := E) hD η0
  obtain ⟨g, g0, hg⟩ := qs_mom (E := E) (M * S) Sg
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = ((S + 1) * g + 1) / η := ⟨_, rfl⟩
  have Q0 : 0 < Q := by rw [hQ]; positivity
  obtain ⟨R₀, R0, K₀, hK₀, H⟩ := H κ Q κ0 κ1 Q0
  obtain ⟨K₂, hK₂⟩ := exists_nat_ge S
  have q1 : θ + exp (lam * S) * (2 * η) = (1 + θ) / 2 := by rw [hη]; field_simp; ring
  refine ⟨(1 + θ) / 2, exp (lam * (R₀ + S)), by linarith, by linarith, exp_pos _, max K₀ K₂, fun K hK σ hσ => ?_⟩
  have hK0 : K₀ ≤ K := (le_max_left _ _).trans hK
  have K0 : 0 < K := by omega
  have KS : S ≤ K := hK₂.trans (by exact_mod_cast (le_max_right _ _).trans hK)
  have mF := (meas_x h α T S K σ).2.1
  refine ⟨meas_wt lam, one_le_wt l0.le, by linarith, by linarith, exp_pos _, fun x => ?_⟩
  rw [Xk, lintegral_ker mF (meas_wt lam).ennreal_ofReal]
  have path : ∀ θ', ‖xF L α T S K σ (x, θ')‖ ≤ ‖x‖ + S := fun θ' => path_x hT S0.le K σ (x, θ')
  have up : ∀ θ', wt lam (xF L α T S K σ (x, θ')) ≤ exp (lam * S) * wt lam x := fun θ' => by
    simp only [wt]; rw [← exp_add]
    exact exp_le_exp.mpr (by have := mul_le_mul_of_nonneg_left (path θ') l0.le; linarith)
  rcases lt_or_ge ‖x‖ R₀ with hx | hx
  · have : ∀ θ', ENNReal.ofReal (wt lam (xF L α T S K σ (x, θ'))) ≤ ENNReal.ofReal
        ((1 + θ) / 2 * wt lam x + exp (lam * (R₀ + S))) := fun θ' => by
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : wt lam (xF L α T S K σ (x, θ')) ≤ exp (lam * (R₀ + S)) :=
        exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((path θ').trans (by linarith)) l0.le)
      have h2 : 0 ≤ (1 + θ) / 2 * wt lam x := mul_nonneg (by linarith) (wt_pos _ _).le
      linarith
    refine (lintegral_mono this).trans ?_
    rw [lintegral_const, measure_univ, mul_one]
  · obtain ⟨ne, H⟩ := H K hK0 σ hσ x hx
    obtain ⟨e, he⟩ : ∃ e, e = (‖scr L x‖)⁻¹ • scr L x := ⟨_, rfl⟩
    rw [← he] at ne H
    obtain ⟨mq, bq⟩ := pair_bd P α T S K (fun l => meas_qs (E := E) (M * S) Sg l) (C := (S + 1) * g) fun c =>
      (hg _).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (xw_ad hT K0 S0.le KS c).k g0))
    let B₁ : Set (Dir E) := {u | 2 - 2 * κ < dv e u}
    let B₂ : Set ((ℕ → J) × (ℕ → E)) := {q | Q < qs (M * S) Sg (xw α T S K q.1) q.2}
    have m1 : MeasurableSet B₁ := by
      refine measurableSet_lt measurable_const ?_
      exact measurable_const.sub (RadialLaw.measurable_cosine e)
    have m2 : MeasurableSet B₂ := measurableSet_lt measurable_const mq
    have p2 : ((seqL P).prod (seqL (stdGaussian E))) B₂ ≤ ENNReal.ofReal η :=
      markov mq Q0 bq (by rw [hQ, mul_div_cancel₀ _ η0.ne']; linarith)
    have mB : MeasurableSet ((B₁ ×ˢ univ) ∪ (univ ×ˢ B₂)) := (m1.prod MeasurableSet.univ).union (MeasurableSet.univ.prod m2)
    have pB : (nu E P) ((B₁ ×ˢ univ) ∪ (univ ×ˢ B₂)) ≤ ENNReal.ofReal (2 * η) := by
      refine (measure_union_le _ _).trans ?_
      rw [nu, Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, mul_one, one_mul, two_mul,
          ENNReal.ofReal_add η0.le η0.le]
      exact add_le_add (hκ e ne) p2
    have := lint_split (P := nu E P) (f := fun θ' => wt lam (xF L α T S K σ (x, θ'))) (a := θ) (b := exp (lam * S))
      (v := wt lam x) (η := 2 * η) θ0.le eS.le (wt_pos _ _).le (by linarith) mB pB (fun θ' hθ' => ?_) up
    · rw [q1] at this
      exact this.trans (ENNReal.ofReal_le_ofReal (by linarith [exp_pos (lam * (R₀ + S))]))
    · obtain ⟨u, c, ω⟩ := θ'
      simp only [mem_union, mem_prod, mem_univ, and_true, true_and, not_or, B₁, B₂, mem_setOf_eq, not_lt] at hθ'
      have := H u c ω hθ'.1 hθ'.2
      simp only [wt]
      rw [hθ, ← exp_add]
      exact exp_le_exp.mpr (by have := mul_le_mul_of_nonneg_left this l0.le; linarith)

end drift

end RTS.NmixErg
