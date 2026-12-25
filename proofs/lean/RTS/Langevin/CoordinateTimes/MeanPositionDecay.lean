import RTS.Langevin.CoordinateTimes.MeanPositionFromState

/-!
# Decay of the mean of the position (paper: `thm:chain-times`)

`drift` iterates the drift inequality with `exp |X|`. `tail` bounds the probability that `(|X_j|², X_j·u_j)` is not close to the
fixed point `(R, 0)` of the limit map, and `memory` bounds a fixed coordinate of `X_m` and `u_m` from a bounded start, by the
recursion of `IatNear.near_step`. `block` halves every function `F` of the state with values in the plane of the state and
`|F(s)| ≤ A exp |X|` over a fixed number of steps, and `decay` is the consequence `|E[X_k | s]| ≤ C θ^k exp |X|`, with constants
that do not depend on the dimension.
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

set_option linter.unusedSectionVars false

namespace RTS.IatDecay

open Sampler LyapunovStep NoisyStep StepNoise StepMoments StepDrift CoordPath CoordExist AdaptedDistance LimitMap
  CoordStep CoordMoment IatPath IatNear IatSpan

variable {h σ T R : ℝ}

/-- The error `B (1/√D + |ν²D - T|)` is small when `D` is large and `ν²D` is close to its limit. -/
theorem small {B c : ℝ} (hB : 0 ≤ B) (hc : 0 < c) : ∃ D₀ δ : ℝ, 0 < D₀ ∧ 0 < δ ∧ ∀ d y : ℝ, D₀ ≤ d → |y| ≤ δ →
    B * (1 / d + |y|) ≤ c := by
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = c / (2 * (B + 1)) := ⟨_, rfl⟩
  have δ0 : 0 < δ := by rw [hδ]; positivity
  refine ⟨1 / δ, δ, by positivity, δ0, fun d y hd hy => ?_⟩
  have d1 : 1 / d ≤ δ := by
    have := one_div_le_one_div_of_le (by positivity : 0 < 1 / δ) hd
    rwa [one_div_one_div] at this
  calc B * (1 / d + |y|) ≤ (B + 1) * (δ + δ) := by
        have d0 : 0 < d := (by positivity : 0 < 1 / δ).trans_le hd
        gcongr; linarith
    _ = c := by rw [hδ]; field_simp; ring

theorem norm_int_le {X G : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : X → G} {c : ℝ}
    (hc : 0 ≤ c) (hf : ∫⁻ x, ENNReal.ofReal ‖f x‖ ∂μ ≤ ENNReal.ofReal c) : ‖∫ x, f x ∂μ‖ ≤ c :=
  (norm_integral_le_lintegral_norm f).trans (ENNReal.toReal_le_of_le_ofReal hc hf)

/-- **Drift.** The exponential moment of the radius along the chain. -/
theorem drift (h0 : 0 < h) (hσ : 0 < σ) (hT : 0 ≤ T) : ∃ q b D₀ : ℝ, 0 ≤ q ∧ q < 1 ∧ 0 ≤ b ∧ ∀ (E : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (d κ ν : ℝ),
    Par E h σ T d κ ν → D₀ ≤ d → ∀ (s : E × Dir E) (j : ℕ),
      ∫⁻ ω, ENNReal.ofReal (exp ‖(run (Φ h σ d κ ν) s ω (2 * j)).1‖) ∂seqL (NL E) ≤
        ENNReal.ofReal (q ^ j * exp ‖s.1‖ + b) := by
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = 1 / (20 * (T + 1)) := ⟨_, rfl⟩
  have θ0 : 0 < θ := by rw [hθ]; positivity
  have θT : (T + 1) * θ ≤ 1 / 20 := by rw [hθ]; field_simp; norm_num
  obtain ⟨rs, rs0, H⟩ := two_step_drift (T := T) h0 hσ θ
  obtain ⟨p, hp⟩ : ∃ p, p = exp (-(1 * h / 10)) := ⟨_, rfl⟩
  have p0 : 0 < p := by rw [hp]; exact exp_pos _
  have p1 : p < 1 := by rw [hp]; exact exp_lt_one_iff.mpr (by linarith)
  obtain ⟨K, hK⟩ : ∃ K, K = 24 * exp 4 * exp (2 * 1 * h) := ⟨_, rfl⟩
  have K0 : 0 < K := by rw [hK]; positivity
  obtain ⟨q, hq⟩ : ∃ q, q = (1 + p) / 2 := ⟨_, rfl⟩
  have q0 : 0 ≤ q := by rw [hq]; linarith
  have q1 : q < 1 := by rw [hq]; linarith
  obtain ⟨b1, hb1⟩ : ∃ b1, b1 = exp (rs + 2 * h) := ⟨_, rfl⟩
  have b10 : 0 < b1 := by rw [hb1]; exact exp_pos _
  have q2 : 0 < 1 - q := by linarith
  refine ⟨q, b1 / (1 - q), log (2 * K / (1 - p)) / θ, q0, q1, by positivity, ?_⟩
  intro E _ _ _ _ _ d κ ν P hd s j
  have mW : Measurable fun s : E × Dir E => ENNReal.ofReal (exp ‖s.1‖) :=
    (continuous_exp.comp (continuous_norm.comp continuous_fst)).measurable.ennreal_ofReal
  have small' : 24 * exp 4 * exp (2 * 1 * h - θ * d) ≤ (1 - p) / 2 := by
    have a : log (2 * K / (1 - p)) ≤ θ * d := by rw [div_le_iff₀ θ0] at hd; linarith
    have x0 : 0 < 2 * K / (1 - p) := div_pos (by positivity) (by linarith)
    have b : exp (-(θ * d)) ≤ (1 - p) / (2 * K) := by
      calc exp (-(θ * d)) ≤ exp (-log (2 * K / (1 - p))) := exp_le_exp.mpr (by linarith)
        _ = _ := by rw [exp_neg, exp_log x0, inv_div]
    calc _ = K * exp (-(θ * d)) := by rw [hK, sub_eq_add_neg, exp_add]; ring
      _ ≤ K * ((1 - p) / (2 * K)) := mul_le_mul_of_nonneg_left b K0.le
      _ = _ := by field_simp
  have one : ∀ s : E × Dir E, (Op (Φ h σ d κ ν) (NL E))^[2] (fun s => ENNReal.ofReal (exp ‖s.1‖)) s ≤
      ENNReal.ofReal b1 + ENNReal.ofReal q * ENNReal.ofReal (exp ‖s.1‖) := fun s => by
    rw [← ENNReal.ofReal_mul q0, ← ENNReal.ofReal_add b10.le (by positivity)]
    rcases le_total rs ‖s.1‖ with hs | hs
    · have D := H E d κ ν P θ0 θT 1 zero_le_one s hs
      simp only [one_mul] at D
      have e : (Op (Φ h σ d κ ν) (NL E))^[2] (fun s => ENNReal.ofReal (exp ‖s.1‖)) =
          PP h σ d κ ν (PP h σ d κ ν fun s => ENNReal.ofReal (exp ‖s.1‖)) := by
        change Op (Φ h σ d κ ν) (NL E) (Op (Φ h σ d κ ν) (NL E) _) = _
        rw [Op_PP (measurable_Op measurable_Φ mW), Op_PP mW]
      rw [e]
      refine D.trans (ENNReal.ofReal_le_ofReal ?_)
      have k : exp (-(h / 10)) + 24 * exp 4 * exp (2 * 1 * h - θ * d) ≤ q := by
        have : exp (-(h / 10)) = p := by rw [hp]; congr 1; ring
        rw [this, hq]; linarith
      simp only [mul_one] at k ⊢
      have := mul_le_mul_of_nonneg_right k (exp_pos ‖s.1‖).le
      linarith
    · rw [← lint_run measurable_Φ s mW]
      have k : ∀ ω, ENNReal.ofReal (exp ‖(run (Φ h σ d κ ν) s ω 2).1‖) ≤ ENNReal.ofReal b1 := fun ω => by
        refine ENNReal.ofReal_le_ofReal ?_
        have := run_radius (σ := σ) (d := d) (κ := κ) (ν := ν) h0 s ω 2
        push_cast at this
        rw [hb1]
        exact exp_le_exp.mpr (by linarith)
      have c : ∫⁻ _ : ℕ → E × E, ENNReal.ofReal b1 ∂seqL (NL E) = ENNReal.ofReal b1 := by simp
      refine ((lintegral_mono k).trans_eq c).trans (ENNReal.ofReal_le_ofReal ?_)
      have : 0 ≤ q * exp ‖s.1‖ := by positivity
      linarith
  induction j with
  | zero =>
    have : ∀ ω, run (Φ h σ d κ ν) s ω (2 * 0) = s := fun _ => rfl
    simp only [this, lintegral_const, measure_univ, mul_one, pow_zero, one_mul]
    refine ENNReal.ofReal_le_ofReal ?_
    have : 0 ≤ b1 / (1 - q) := by positivity
    linarith
  | succ j ih =>
    have m1 : Measurable fun ω : ℕ → E × E => ENNReal.ofReal (exp ‖(run (Φ h σ d κ ν) s ω (2 * j)).1‖) :=
      mW.comp (measurable_from measurable_Φ s (2 * j))
    rw [show 2 * (j + 1) = 2 * j + 2 by ring, lint_add measurable_Φ s mW (2 * j) 2]
    refine (lintegral_mono fun ω => one _).trans ?_
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, lintegral_const_mul _ m1]
    refine (add_le_add_right (mul_le_mul_right ih _) _).trans ?_
    rw [← ENNReal.ofReal_mul q0, ← ENNReal.ofReal_add b10.le (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    field_simp; ring

/-- **The chain from a bounded start is close to the fixed point** after a fixed number of steps, up to a small probability. -/
theorem tail (h0 : 0 < h) (hσ : 0 < σ) (hT : 0 ≤ T) (hR : 0 < R) (fix : Fl h σ T (R, 0) = (R, 0)) (H : Half h σ T R) {η : ℝ}
    (hη : 0 < η) {M : ℝ} (hM : 0 ≤ M) : ∃ J : ℕ, ∀ m : ℕ, ∃ A, 0 ≤ A ∧ ∀ (E : Type) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (d κ ν : ℝ), Par E h σ T d κ ν →
    ∀ s : E × Dir E, ‖s.1‖ ≤ M → ∀ j, J ≤ j → j ≤ m →
      seqL (NL E) {ω | η ≤ dist (obs (run (Φ h σ d κ ν) s ω j)) (R, 0)} ≤
        ENNReal.ofReal (A * (1 / d + |ν ^ 2 * d ^ 2 - T|)) := by
  obtain ⟨J, HJ⟩ := settle h0 hσ hT hR fix H (M ^ 2) (by positivity : 0 < η / 2)
  refine ⟨J, fun m => ?_⟩
  obtain ⟨A, A0, HA⟩ := follow (T := T) h0 hσ hT hM m
  refine ⟨2 / η * A, by positivity, fun E _ _ _ _ _ d κ ν P s hs j h1 h2 => ?_⟩
  have z : obs s ∈ XM (M ^ 2) := ⟨obs_le s, pow_le_pow_left₀ (norm_nonneg _) hs 2⟩
  have fo := HA E d κ ν P s hs j h2
  have sub : {ω | η ≤ dist (obs (run (Φ h σ d κ ν) s ω j)) (R, 0)} ⊆ {ω | ENNReal.ofReal (η / 2) ≤
      ENNReal.ofReal (dist (obs (run (Φ h σ d κ ν) s ω j)) ((Fl h σ T)^[j] (obs s)))} := fun ω hω => by
    refine ENNReal.ofReal_le_ofReal ?_
    have a := dist_triangle (obs (run (Φ h σ d κ ν) s ω j)) ((Fl h σ T)^[j] (obs s)) (R, 0)
    have b := HJ j h1 _ z
    have c : η ≤ dist (obs (run (Φ h σ d κ ν) s ω j)) (R, 0) := hω
    linarith
  have me : Measurable fun ω : ℕ → E × E =>
      ENNReal.ofReal (dist (obs (run (Φ h σ d κ ν) s ω j)) ((Fl h σ T)^[j] (obs s))) :=
    ((measurable_obs.comp (measurable_from measurable_Φ s j)).dist measurable_const).ennreal_ofReal
  refine (measure_mono sub).trans ((meas_ge_le_lintegral_div me.aemeasurable (by positivity) ENNReal.ofReal_ne_top).trans ?_)
  refine (ENNReal.div_le_div_right fo _).trans ?_
  rw [← ENNReal.ofReal_div_of_pos (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  field_simp

set_option maxHeartbeats 1000000 in
/-- **The chain from a bounded start forgets a fixed direction.** After `m ≥ J` steps the coordinates of `X_m` and `u_m` along
any unit vector have a mean modulus of at most `ε`, uniformly in the start and in the dimension. -/
theorem memory (h0 : 0 < h) (hσ : 0 < σ) (hT : 0 ≤ T) (hR : 0 < R) (fix : Fl h σ T (R, 0) = (R, 0)) (H : Half h σ T R) {ε η : ℝ}
    (hε : 0 < ε) (hη : 0 < η) {M : ℝ} (hM : 0 ≤ M) : ∃ J : ℕ, ∀ m : ℕ, J ≤ m → ∀ ε' : ℝ, 0 < ε' → ∃ D₀ δ : ℝ, 0 < δ ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (d κ ν : ℝ), Par E h σ T d κ ν → D₀ ≤ d → |ν ^ 2 * d ^ 2 - T| ≤ δ → ∀ s : E × Dir E, ‖s.1‖ ≤ M →
      (∀ w : E, ‖w‖ = 1 → ∫⁻ ω, ENNReal.ofReal (|⟪w, (run (Φ h σ d κ ν) s ω m).1⟫| +
        |⟪w, ((run (Φ h σ d κ ν) s ω m).2 : E)⟫|) ∂seqL (NL E) ≤ ENNReal.ofReal ε) ∧
      seqL (NL E) {ω | η ≤ dist (obs (run (Φ h σ d κ ν) s ω m)) (R, 0)} ≤ ENNReal.ofReal ε' := by
  obtain ⟨V, C, r, C', η₁, D1, Vc, V1, V2, C0, r0, r1, C'0, η10, NS⟩ := near_step h0 hσ hT hR fix
  obtain ⟨J1, H1⟩ := tail h0 hσ hT hR fix H η10 hM
  obtain ⟨J2, H2⟩ := tail h0 hσ hT hR fix H hη hM
  obtain ⟨c, hc⟩ : ∃ c, c = C * (1 + (M + J1 * h)) := ⟨_, rfl⟩
  have c0 : 0 < c := by rw [hc]; positivity
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < ε / (4 * c) by positivity) r1
  refine ⟨max (J1 + n) J2, fun m hm ε' hε' => ?_⟩
  have m1 : J1 + n ≤ m := (le_max_left _ _).trans hm
  have m2 : J2 ≤ m := (le_max_right _ _).trans hm
  obtain ⟨A1, A10, T1⟩ := H1 m
  obtain ⟨A2, A20, T2⟩ := H2 m
  obtain ⟨K, hK⟩ : ∃ K, K = C' * (1 + (M + m * h)) := ⟨_, rfl⟩
  have K0 : 0 ≤ K := by rw [hK]; positivity
  have r2 : 0 < 1 - r := by linarith
  obtain ⟨D2, δ2, D20, δ20, S2⟩ := small (B := K * (1 + A1)) (c := (1 - r) * (ε / 4)) (by positivity) (by positivity)
  obtain ⟨D3, δ3, D30, δ30, S3⟩ := small A20 hε'
  refine ⟨max D1 (max D2 D3), min η₁ (min δ2 δ3), lt_min η10 (lt_min δ20 δ30), fun E _ _ _ _ _ d κ ν P hd hν s hs => ?_⟩
  have hd1 := (le_max_left _ _).trans hd
  have hd2 := ((le_max_left _ _).trans (le_max_right _ _)).trans hd
  have hd3 := ((le_max_right _ _).trans (le_max_right _ _)).trans hd
  have hν1 := hν.trans (min_le_left _ _)
  have hν2 := hν.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hν3 := hν.trans ((min_le_right _ _).trans (min_le_right _ _))
  have d0 : 0 < d := by linarith [P.d4]
  refine ⟨fun w hw => ?_, (T2 E d κ ν P s hs m m2 le_rfl).trans (ENNReal.ofReal_le_ofReal (S3 d _ hd3 hν3))⟩
  obtain ⟨x, hx⟩ : ∃ x, x = 1 / d + |ν ^ 2 * d ^ 2 - T| := ⟨_, rfl⟩
  have x0 : 0 ≤ x := by rw [hx]; positivity
  have x1 : 1 / d ≤ x := by rw [hx]; linarith [abs_nonneg (ν ^ 2 * d ^ 2 - T)]
  have s2 := S2 d _ hd2 hν2
  have T1' := T1 E d κ ν P s hs
  rw [← hx] at s2 T1'
  have V0 : ∀ z, 0 ≤ V z := fun z => (norm_nonneg z).trans (V1 z)
  let f : E × Dir E → ℝ≥0∞ := fun s => ENNReal.ofReal (V (co d w s) / d)
  have mf : Measurable f := ((Vc.measurable.comp measurable_co).div_const d).ennreal_ofReal
  have rad : ∀ j ≤ m, ∀ ω, ‖(run (Φ h σ d κ ν) s ω j).1‖ ≤ M + m * h := fun j hj ω => by
    refine (run_radius h0 s ω j).trans ?_
    have : (j : ℝ) * h ≤ m * h := mul_le_mul_of_nonneg_right (by exact_mod_cast hj) h0.le
    linarith
  -- one step of the recursion
  have rec1 : ∀ j, J1 ≤ j → j < m → ∫⁻ ω, f (run (Φ h σ d κ ν) s ω (j + 1)) ∂seqL (NL E) ≤
      ENNReal.ofReal r * ∫⁻ ω, f (run (Φ h σ d κ ν) s ω j) ∂seqL (NL E) + ENNReal.ofReal ((1 - r) * (ε / 4)) := by
    intro j h1 h2
    have mj : Measurable fun ω : ℕ → E × E => f (run (Φ h σ d κ ν) s ω j) := mf.comp (measurable_from measurable_Φ s j)
    have mo : MeasurableSet {s : E × Dir E | η₁ ≤ dist (obs s) (R, 0)} :=
      measurableSet_le measurable_const (measurable_obs.dist measurable_const)
    have ms : MeasurableSet {ω : ℕ → E × E | η₁ ≤ dist (obs (run (Φ h σ d κ ν) s ω j)) (R, 0)} :=
      (measurable_from measurable_Φ s j) mo
    have pt : ∀ ω, Op (Φ h σ d κ ν) (NL E) f (run (Φ h σ d κ ν) s ω j) ≤ ENNReal.ofReal r * f (run (Φ h σ d κ ν) s ω j) +
        ENNReal.ofReal K * (ENNReal.ofReal (1 / d) +
          {ω | η₁ ≤ dist (obs (run (Φ h σ d κ ν) s ω j)) (R, 0)}.indicator 1 ω) := fun ω => by
      refine (NS E d κ ν P hd1 hν1 w hw _).trans (add_le_add_right ?_ _)
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
      rw [hK]
      exact mul_le_mul_of_nonneg_left (by linarith [rad j h2.le ω]) C'0
    have mi : Measurable fun ω : ℕ → E × E => ENNReal.ofReal (1 / d) +
        {ω | η₁ ≤ dist (obs (run (Φ h σ d κ ν) s ω j)) (R, 0)}.indicator (1 : (ℕ → E × E) → ℝ≥0∞) ω :=
      (measurable_one.indicator ms).const_add _
    rw [lint_step measurable_Φ s mf j]
    refine (lintegral_mono pt).trans ?_
    rw [lintegral_add_left (mj.const_mul _), lintegral_const_mul _ mj, lintegral_const_mul _ mi,
      lintegral_add_left measurable_const,
      lintegral_const, measure_univ, mul_one, lintegral_indicator_one ms]
    refine add_le_add_right ?_ _
    refine (mul_le_mul_right (add_le_add_right (T1' j h1 h2.le) _) _).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul K0]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ s2)
    calc K * (1 / d + A1 * x) ≤ K * (x + A1 * x) := by gcongr
      _ = _ := by ring
  have all : ∀ i, J1 + i ≤ m → ∫⁻ ω, f (run (Φ h σ d κ ν) s ω (J1 + i)) ∂seqL (NL E) ≤ ENNReal.ofReal (r ^ i * c + ε / 4) := by
    intro i
    induction i with
    | zero =>
      intro _
      have pt : ∀ ω, f (run (Φ h σ d κ ν) s ω (J1 + 0)) ≤ ENNReal.ofReal c := fun ω => by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [div_le_iff₀ d0]
        have a := co_norm d0.le hw (run (Φ h σ d κ ν) s ω (J1 + 0))
        have b : ‖(run (Φ h σ d κ ν) s ω (J1 + 0)).1‖ ≤ M + J1 * h := (run_radius h0 s ω J1).trans (by linarith)
        calc _ ≤ C * (d * (1 + ‖(run (Φ h σ d κ ν) s ω (J1 + 0)).1‖)) := (V2 _).trans (mul_le_mul_of_nonneg_left a C0.le)
          _ ≤ C * (d * (1 + (M + J1 * h))) := by gcongr
          _ = _ := by rw [hc]; ring
      have e : ∫⁻ _ : ℕ → E × E, ENNReal.ofReal c ∂seqL (NL E) = ENNReal.ofReal c := by simp
      refine ((lintegral_mono pt).trans_eq e).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [pow_zero, one_mul]; linarith
    | succ i ih =>
      intro hi
      refine (rec1 (J1 + i) (by omega) (by omega)).trans ?_
      refine (add_le_add_left (mul_le_mul_right (ih (by omega)) _) _).trans ?_
      rw [← ENNReal.ofReal_mul r0, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      ring
  -- the bound at time `m`
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le ((Nat.le_add_right J1 n).trans m1)
  have ni : n ≤ i := by omega
  have pt : ∀ ω, ENNReal.ofReal (|⟪w, (run (Φ h σ d κ ν) s ω (J1 + i)).1⟫| + |⟪w, ((run (Φ h σ d κ ν) s ω (J1 + i)).2 : E)⟫|) ≤
      ENNReal.ofReal 2 * f (run (Φ h σ d κ ν) s ω (J1 + i)) := fun ω => by
    obtain ⟨s', hs'⟩ : ∃ s', s' = run (Φ h σ d κ ν) s ω (J1 + i) := ⟨_, rfl⟩
    rw [← hs', ← ENNReal.ofReal_mul zero_le_two]
    refine ENNReal.ofReal_le_ofReal ?_
    have a : |d * ⟪w, s'.1⟫| ≤ ‖co d w s'‖ := norm_le_pi_norm (co d w s') 0
    have b : |d * ⟪w, (s'.2 : E)⟫| ≤ ‖co d w s'‖ := norm_le_pi_norm (co d w s') 1
    rw [abs_mul, abs_of_pos d0] at a b
    have := V1 (co d w s')
    rw [← mul_div_assoc, le_div_iff₀ d0]
    linarith
  have ml : Measurable fun ω : ℕ → E × E => f (run (Φ h σ d κ ν) s ω (J1 + i)) := mf.comp (measurable_from measurable_Φ s _)
  refine (lintegral_mono pt).trans ?_
  rw [lintegral_const_mul _ ml]
  refine (mul_le_mul_right (all i le_rfl) _).trans ?_
  rw [← ENNReal.ofReal_mul zero_le_two]
  refine ENNReal.ofReal_le_ofReal ?_
  have p : r ^ i * c ≤ ε / 4 := by
    calc r ^ i * c ≤ ε / (4 * c) * c := mul_le_mul_of_nonneg_right ((pow_le_pow_of_le_one r0 r1.le ni).trans hn.le) c0.le
      _ = _ := by field_simp
  linarith

set_option maxHeartbeats 1000000 in
/-- **Contraction over a block of steps.** Every function `F` of the state with values in the plane of the state and with
`|F(s)| ≤ A exp |X|` has after `m` steps a mean of at most `(A/2) exp |X|`. -/
theorem block (h0 : 0 < h) (hσ : 0 < σ) (hT : 0 ≤ T) (hR : 0 < R) (fix : Fl h σ T (R, 0) = (R, 0)) (H : Half h σ T R) :
    ∃ m : ℕ, m ≠ 0 ∧ ∃ D₀ δ : ℝ, 0 < δ ∧ ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (d κ ν : ℝ), Par E h σ T d κ ν → D₀ ≤ d → |ν ^ 2 * d ^ 2 - T| ≤ δ →
    ∀ (A : ℝ) (F : E × Dir E → E), 0 ≤ A → StronglyMeasurable F → (∀ s, ‖F s‖ ≤ A * exp ‖s.1‖) →
      (∀ s, F s ∈ Submodule.span ℝ {s.1, (s.2 : E)}) → ∀ s,
        ‖∫ ω, F (run (Φ h σ d κ ν) s ω m) ∂seqL (NL E)‖ ≤ A / 2 * exp ‖s.1‖ := by
  obtain ⟨q, b, D1, q0, q1, b0, dr⟩ := drift (T := T) h0 hσ hT
  obtain ⟨η, hη⟩ : ∃ η, η = min (R / 4) (1 / 2) := ⟨_, rfl⟩
  have η0 : 0 < η := by rw [hη]; exact lt_min (by positivity) (by norm_num)
  have η1 : η ≤ R / 4 := by rw [hη]; exact min_le_left _ _
  have η2 : η ≤ 1 / 2 := by rw [hη]; exact min_le_right _ _
  obtain ⟨g, hg⟩ : ∃ g, g = (2 + 4 / R) * exp √(2 * R) := ⟨_, rfl⟩
  have g0 : 0 < g := by rw [hg]; positivity
  obtain ⟨M, hM⟩ : ∃ M, M = log (4 * b + 1) := ⟨_, rfl⟩
  have M0 : 0 ≤ M := by rw [hM]; exact log_nonneg (by linarith)
  have eM : exp M = 4 * b + 1 := by rw [hM]; exact exp_log (by linarith)
  obtain ⟨J, HJ⟩ := memory h0 hσ hT hR fix H (ε := 1 / (4 * g)) (by positivity) η0 M0
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 4 by norm_num) q1
  obtain ⟨i, hi⟩ : ∃ i, i = n + J + 1 := ⟨_, rfl⟩
  have qi : q ^ i ≤ 1 / 4 := (pow_le_pow_of_le_one q0 q1.le (by omega)).trans hn.le
  obtain ⟨m, hm⟩ : ∃ m, m = 2 * i := ⟨_, rfl⟩
  obtain ⟨D2, δ, δ0, HH⟩ := HJ m (by omega) (1 / (4 * exp (M + m * h))) (by positivity)
  refine ⟨m, by omega, max D1 D2, δ, δ0, fun E _ _ _ _ _ d κ ν P hd hν A F A0 mF bF sF s => ?_⟩
  have hd1 := (le_max_left _ _).trans hd
  have hd2 := (le_max_right _ _).trans hd
  have rad : ∀ ω, ‖(run (Φ h σ d κ ν) s ω m).1‖ ≤ ‖s.1‖ + m * h := fun ω => run_radius h0 s ω m
  have ms : Measurable fun ω : ℕ → E × E => run (Φ h σ d κ ν) s ω m := measurable_from measurable_Φ s m
  rcases le_total M ‖s.1‖ with hs | hs
  · -- large radius
    refine norm_int_le (by positivity) ?_
    have mW : Measurable fun ω : ℕ → E × E => ENNReal.ofReal (exp ‖(run (Φ h σ d κ ν) s ω m).1‖) :=
      (measurable_exp.comp (measurable_norm.comp (measurable_fst.comp ms))).ennreal_ofReal
    have pt : ∀ ω, ENNReal.ofReal ‖F (run (Φ h σ d κ ν) s ω m)‖ ≤
        ENNReal.ofReal A * ENNReal.ofReal (exp ‖(run (Φ h σ d κ ν) s ω m).1‖) := fun ω => by
      rw [← ENNReal.ofReal_mul A0]; exact ENNReal.ofReal_le_ofReal (bF _)
    refine (lintegral_mono pt).trans ?_
    have D := dr E d κ ν P hd1 s i
    rw [← hm] at D
    rw [lintegral_const_mul _ mW]
    refine (mul_le_mul_right D _).trans ?_
    rw [← ENNReal.ofReal_mul A0]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : 4 * b + 1 ≤ exp ‖s.1‖ := by rw [← eM]; exact exp_le_exp.mpr hs
    have e2 : q ^ i * exp ‖s.1‖ ≤ 1 / 4 * exp ‖s.1‖ := mul_le_mul_of_nonneg_right qi (exp_pos _).le
    calc A * (q ^ i * exp ‖s.1‖ + b) ≤ A * (exp ‖s.1‖ / 2) := mul_le_mul_of_nonneg_left (by linarith) A0
      _ = _ := by ring
  · -- bounded radius
    obtain ⟨H1, H2⟩ := HH E d κ ν P hd2 hν s hs
    have iF : Integrable (fun ω => F (run (Φ h σ d κ ν) s ω m)) (seqL (NL E)) :=
      .of_bound (mF.comp_measurable ms).aestronglyMeasurable (A * exp (‖s.1‖ + m * h)) (.of_forall fun ω =>
        (bF _).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (rad ω)) A0))
    obtain ⟨v, hv⟩ : ∃ v, v = ∫ ω, F (run (Φ h σ d κ ν) s ω m) ∂seqL (NL E) := ⟨_, rfl⟩
    rw [← hv]
    have key : ∀ w : E, ‖w‖ = 1 → |⟪w, v⟫| ≤ A / 2 := fun w hw => by
      rw [hv, ← integral_inner iF w, ← Real.norm_eq_abs]
      refine norm_int_le (by positivity) ?_
      let bad : Set (ℕ → E × E) := {ω | η ≤ dist (obs (run (Φ h σ d κ ν) s ω m)) (R, 0)}
      have mb : MeasurableSet bad :=
        ms (measurableSet_le measurable_const (measurable_obs.dist measurable_const) :
          MeasurableSet {s : E × Dir E | η ≤ dist (obs s) (R, 0)})
      have pt : ∀ ω, ENNReal.ofReal ‖⟪w, F (run (Φ h σ d κ ν) s ω m)⟫‖ ≤ ENNReal.ofReal (A * g) *
          ENNReal.ofReal (|⟪w, (run (Φ h σ d κ ν) s ω m).1⟫| + |⟪w, ((run (Φ h σ d κ ν) s ω m).2 : E)⟫|) +
          bad.indicator (fun _ => ENNReal.ofReal (A * exp (M + m * h))) ω := fun ω => by
        by_cases B : ω ∈ bad
        · rw [Set.indicator_of_mem B]
          refine le_add_left (ENNReal.ofReal_le_ofReal ?_)
          rw [Real.norm_eq_abs]
          refine (abs_real_inner_le_norm _ _).trans ?_
          rw [hw, one_mul]
          exact (bF _).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ((rad ω).trans (by linarith))) A0)
        · rw [Set.indicator_of_notMem B, add_zero, ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have n1 : dist (obs (run (Φ h σ d κ ν) s ω m)) (R, 0) < η := not_le.mp B
          obtain ⟨s', hs'⟩ : ∃ s', s' = run (Φ h σ d κ ν) s ω m := ⟨_, rfl⟩
          rw [← hs'] at n1 ⊢
          have G := gram hR η1 η2 n1 (sF s') w
          rw [Real.norm_eq_abs]
          refine G.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
          have r2 : ‖s'.1‖ ≤ √(2 * R) := by
            refine le_sqrt_of_sq_le ?_
            rw [Prod.dist_eq, Real.dist_eq] at n1
            have := (abs_lt.mp ((le_max_left _ _).trans_lt n1)).2
            change ‖s'.1‖ ^ 2 - R < η at this
            linarith
          calc (2 + 4 / R) * ‖F s'‖ ≤ (2 + 4 / R) * (A * exp √(2 * R)) := by
                refine mul_le_mul_of_nonneg_left ((bF _).trans ?_) (by positivity)
                exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr r2) A0
            _ = A * g := by rw [hg]; ring
      have mc : Measurable fun ω : ℕ → E × E => ENNReal.ofReal (|⟪w, (run (Φ h σ d κ ν) s ω m).1⟫| +
          |⟪w, ((run (Φ h σ d κ ν) s ω m).2 : E)⟫|) := by
        have c1 : Continuous fun s : E × Dir E => |⟪w, s.1⟫| + |⟪w, (s.2 : E)⟫| := by fun_prop
        exact (c1.measurable.comp ms).ennreal_ofReal
      refine (lintegral_mono pt).trans ?_
      rw [lintegral_add_left (mc.const_mul _), lintegral_const_mul _ mc]
      refine (add_le_add (mul_le_mul_right (H1 w hw) _) ((lintegral_indicator_const_le _ _).trans
        (mul_le_mul_right H2 _))).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      obtain ⟨e, he⟩ : ∃ e, e = exp (M + m * h) := ⟨_, rfl⟩
      have e0 : 0 < e := by rw [he]; exact exp_pos _
      rw [← he]
      have a1 : A * g * (1 / (4 * g)) = A / 4 := by field_simp
      have a2 : A * e * (1 / (4 * e)) = A / 4 := by field_simp
      rw [a1, a2]; ring
    have one : A / 2 ≤ A / 2 * exp ‖s.1‖ := le_mul_of_one_le_right (by positivity) (one_le_exp (norm_nonneg _))
    rcases eq_or_ne v 0 with e | e
    · rw [e, norm_zero]; positivity
    · have n0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr e
      have k := key (‖v‖⁻¹ • v) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n0])
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, show ‖v‖⁻¹ * ‖v‖ ^ 2 = ‖v‖ by field_simp, abs_norm] at k
      exact k.trans one

/-- **Decay of the mean of the position**, uniformly in the dimension. -/
theorem decay (h0 : 0 < h) (hσ : 0 < σ) (hT : 0 ≤ T) (hR : 0 < R) (fix : Fl h σ T (R, 0) = (R, 0)) (H : Half h σ T R) :
    ∃ D₀ δ C θ : ℝ, 0 < δ ∧ 0 ≤ C ∧ 0 < θ ∧ θ < 1 ∧ ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (d κ ν : ℝ), Par E h σ T d κ ν → D₀ ≤ d →
    |ν ^ 2 * d ^ 2 - T| ≤ δ → ∀ (k : ℕ) (s : E × Dir E), ‖cm h σ d κ ν k s‖ ≤ C * θ ^ k * exp ‖s.1‖ := by
  obtain ⟨m, hm, D₀, δ, δ0, B⟩ := block h0 hσ hT hR fix H
  have m0 : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = (1 / 2) ^ (1 / m : ℝ) := ⟨_, rfl⟩
  have θ0 : 0 < θ := by rw [hθ]; positivity
  have θ1 : θ < 1 := by rw [hθ]; exact rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  have θm : θ ^ m = 1 / 2 := by
    rw [hθ, ← rpow_natCast, ← rpow_mul (by norm_num), one_div_mul_cancel m0.ne', rpow_one]
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 1 + m * h := ⟨_, rfl⟩
  have A0 : 0 ≤ A := by rw [hA]; positivity
  refine ⟨D₀, δ, 2 * A, θ, δ0, by positivity, θ0, θ1, fun E _ _ _ _ _ d κ ν P hd hν k s => ?_⟩
  have start : ∀ i < m, ∀ s : E × Dir E, ‖cm h σ d κ ν i s‖ ≤ A * exp ‖s.1‖ := fun i hi s => by
    refine (cm_norm h0 i s).trans ?_
    have a : (i : ℝ) * h ≤ m * h := mul_le_mul_of_nonneg_right (by exact_mod_cast hi.le) h0.le
    have e1 : 1 + ‖s.1‖ ≤ exp ‖s.1‖ := by linarith [add_one_le_exp ‖s.1‖]
    have e2 : 0 ≤ (m : ℝ) * h := by positivity
    have n1 := norm_nonneg s.1
    rw [hA]
    nlinarith
  have it : ∀ n : ℕ, ∀ i < m, ∀ s : E × Dir E, ‖cm h σ d κ ν (m * n + i) s‖ ≤ A * (1 / 2) ^ n * exp ‖s.1‖ := by
    intro n i hi
    induction n with
    | zero => intro s; simpa using start i hi s
    | succ n ih =>
      intro s
      have e : m * (n + 1) + i = m + (m * n + i) := by ring
      rw [e, cm_add h0 m (m * n + i) s]
      refine (B E d κ ν P hd hν (A * (1 / 2) ^ n) _ (by positivity) (measurable_cm _) ih (cm_mem h0 _) s).trans (le_of_eq ?_)
      rw [pow_succ]; ring
  have lt : k % m < m := Nat.mod_lt _ (Nat.pos_of_ne_zero hm)
  have K := it (k / m) (k % m) lt s
  rw [Nat.div_add_mod] at K
  refine K.trans (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)
  have e : θ ^ k = (1 / 2) ^ (k / m) * θ ^ (k % m) := by
    conv_lhs => rw [← Nat.div_add_mod k m, pow_add, pow_mul, θm]
  have l : 1 / 2 ≤ θ ^ (k % m) := by rw [← θm]; exact pow_le_pow_of_le_one θ0.le θ1.le lt.le
  rw [e]
  have p : 0 ≤ A * (1 / 2 : ℝ) ^ (k / m) := by positivity
  nlinarith

end RTS.IatDecay
