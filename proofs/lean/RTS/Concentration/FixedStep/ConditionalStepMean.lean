import RTS.Concentration.LimitMap.NoiseSecondOrder

/-!
# The conditional mean of one step (paper: `thm:concentration`(iv), mean)

`E[(|x'|²/D, x'·u'/√D) | x, u] = F(R, Q) + O(1/D + |ν²D - T|)` uniformly over bounded states.
-/

open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal Nat

namespace RTS.MeanStep

open Sampler LyapunovStep PlanarStep NoisyStep StepNoise StepMoments StepDrift LimitMap
  Concentration NoiseMoments SecondOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem mean_expansion {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X l R : Ω → ℝ} {x₀ m r : ℝ} (hX : Integrable X μ) (hl : Integrable l μ) (hR : Integrable R μ)
    (h : ∀ ω, |X ω - x₀ - l ω| ≤ R ω) (hm : |∫ ω, l ω ∂μ| ≤ m) (hr : ∫ ω, R ω ∂μ ≤ r) :
    |∫ ω, X ω ∂μ - x₀| ≤ m + r := by
  have i1 : Integrable (fun ω => X ω - x₀) μ := hX.sub (integrable_const _)
  have e : ∫ ω, X ω ∂μ - x₀ = ∫ ω, l ω ∂μ + ∫ ω, (X ω - x₀ - l ω) ∂μ := by
    rw [integral_sub i1 hl, integral_sub hX (integrable_const _)]; simp
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add hm (le_trans ?_ hr))
  exact (abs_integral_le_integral_abs).trans (integral_mono (i1.sub hl).abs hR h)

/-! ### Gaussian moments -/

theorem inner_moments {w : E} (hw : ‖w‖ = 1) : Integrable (fun ζ : E => ⟪ζ, w⟫) (stdGaussian E) ∧
    ∫ ζ, ⟪ζ, w⟫ ∂stdGaussian E = 0 ∧ Integrable (fun ζ : E => ⟪ζ, w⟫ ^ 2) (stdGaussian E) ∧
      ∫ ζ, ⟪ζ, w⟫ ^ 2 ∂stdGaussian E = 1 := by
  have L := law_inner hw
  have m : AEMeasurable (fun x : E => ⟪w, x⟫) (stdGaussian E) := by fun_prop
  have i1 : MemLp (fun x : ℝ => x) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  have v : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by
    have h := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_sub (memLp_id_gaussianReal 2)] at h
    simpa [integral_id_gaussianReal] using h
  simp only [fun ζ : E => real_inner_comm w ζ]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := (i1.integrable (by norm_num)); rw [← L] at this
    exact (integrable_map_measure (by fun_prop) m).mp this
  · have := integral_map (μ := stdGaussian E) m (f := fun x : ℝ => x) (by fun_prop)
    rw [← this, L]; exact integral_id_gaussianReal
  · have := i1.integrable_sq; rw [← L] at this
    exact (integrable_map_measure (by fun_prop) m).mp this
  · have := integral_map (μ := stdGaussian E) m (f := fun x : ℝ => x ^ 2) (by fun_prop)
    rw [← this, L]; exact v

theorem norm_moment : Integrable (fun ζ : E => ‖ζ‖ ^ 2) (stdGaussian E) ∧
    ∫ ζ, ‖ζ‖ ^ 2 ∂stdGaussian E = Module.finrank ℝ E := by
  let b := stdOrthonormalBasis ℝ E
  have e : (fun ζ : E => ‖ζ‖ ^ 2) = fun ζ => ∑ i, ⟪ζ, b i⟫ ^ 2 := by
    funext ζ; rw [← b.sum_sq_norm_inner_left ζ]; simp [sq_abs]
  have k := fun i => inner_moments (b.orthonormal.1 i)
  rw [e]
  refine ⟨integrable_finsetSum _ fun i _ => (k i).2.2.1, ?_⟩
  rw [integral_finsetSum _ fun i _ => (k i).2.2.1]
  simp [(k _).2.2.2]

theorem J3_moment {d : ℝ} (hd : 0 ≤ d) (hD : d ^ 2 = Module.finrank ℝ E)
    (h16 : 16 ≤ Module.finrank ℝ E) {u n : E} (hu : ‖u‖ = 1) (hn : ‖n‖ = 1) :
    Integrable (J3 d u n) (stdGaussian E) ∧ ∫ ζ, J3 d u n ζ ∂stdGaussian E ≤ 6 * exp 4 := by
  have h := lintegral_J3 hd hD h16 hu hn
  have p : ∀ ζ, 0 ≤ J3 d u n ζ := fun ζ => by unfold J3; positivity
  have m := measurable_J3 d u n
  have i : Integrable (J3 d u n) (stdGaussian E) := by
    refine ⟨m.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall p)]
    exact h.trans_lt ENNReal.ofReal_lt_top
  refine ⟨i, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall p) m.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h

/-- The mean of the linear part: `E[τ] = c²(D - 2)`. -/
theorem linear_mean {u n : E} (hu : ‖u‖ = 1) (hn : ‖n‖ = 1) (α β γ c τ₀ : ℝ) :
    let l := fun ζ : E => α * (c * ⟪ζ, u⟫) + β * (c * ⟪ζ, n⟫) +
      γ * (c ^ 2 * (‖ζ‖ ^ 2 - ⟪ζ, u⟫ ^ 2 - ⟪ζ, n⟫ ^ 2) - τ₀)
    Integrable l (stdGaussian E) ∧
      ∫ ζ, l ζ ∂stdGaussian E = γ * (c ^ 2 * (Module.finrank ℝ E - 2) - τ₀) := by
  intro l
  obtain ⟨a1, a2, a3, a4⟩ := inner_moments hu
  obtain ⟨b1, b2, b3, b4⟩ := inner_moments hn
  obtain ⟨c1, c2⟩ := norm_moment (E := E)
  have i1 := (a1.const_mul c).const_mul α
  have i2 := (b1.const_mul c).const_mul β
  have i4 := (c1.sub a3).sub b3
  have i5 := (i4.const_mul (c ^ 2)).sub (integrable_const τ₀)
  have i3 := i5.const_mul γ
  refine ⟨(i1.add i2).add i3, ?_⟩
  have s1 : ∫ ζ, l ζ ∂stdGaussian E = ∫ ζ : E, (α * (c * ⟪ζ, u⟫) + β * (c * ⟪ζ, n⟫)) ∂stdGaussian E +
      ∫ ζ : E, γ * (c ^ 2 * (‖ζ‖ ^ 2 - ⟪ζ, u⟫ ^ 2 - ⟪ζ, n⟫ ^ 2) - τ₀) ∂stdGaussian E :=
    integral_add (i1.add i2) i3
  have s2 : ∫ ζ : E, (α * (c * ⟪ζ, u⟫) + β * (c * ⟪ζ, n⟫)) ∂stdGaussian E = 0 := by
    have := integral_add i1 i2
    simp only [integral_const_mul, a2, b2] at this
    rw [this]; ring
  have s3 : ∫ ζ : E, (‖ζ‖ ^ 2 - ⟪ζ, u⟫ ^ 2 - ⟪ζ, n⟫ ^ 2) ∂stdGaussian E = Module.finrank ℝ E - 2 := by
    have h1 := integral_sub (c1.sub a3) b3
    have h2 := integral_sub c1 a3
    simp only [Pi.sub_apply] at h1
    rw [h1, h2, a4, b4, c2]; ring
  have s4 : ∫ ζ : E, (c ^ 2 * (‖ζ‖ ^ 2 - ⟪ζ, u⟫ ^ 2 - ⟪ζ, n⟫ ^ 2) - τ₀) ∂stdGaussian E =
      c ^ 2 * (Module.finrank ℝ E - 2) - τ₀ := by
    have := integral_sub (i4.const_mul (c ^ 2)) (integrable_const (μ := stdGaussian E) τ₀)
    simp only [Pi.sub_apply] at this
    rw [this, integral_const_mul, s3]; simp
  rw [s1, s2, integral_const_mul, s4, zero_add]

theorem W_sq (d : ℝ) (u n ζ : E) : WW1 d u n ζ ^ 2 ≤ 650 * J3 d u n ζ := by
  have := WW1_pow d u n ζ 2
  norm_num [Nat.factorial] at this; linarith

theorem integrable_bdd {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : Measurable X) {B : ℝ} (h : ∀ ω, |X ω| ≤ B) : Integrable X μ :=
  Integrable.of_bound hX.aestronglyMeasurable B (.of_forall h)

variable {h σ T M : ℝ}

theorem measurable_dirK_right {d κ : ℝ} (s : E × Dir E) :
    Measurable fun ζ : E => dirK h σ d κ s.1 s.2 ζ := by
  have c : ∀ f : (E × Dir E) × E → Dir E, Measurable f → Measurable fun ζ : E => f (s, ζ) :=
    fun f hf => hf.comp measurable_prodMk_left
  exact c (fun p => dirK h σ d κ p.1.1 p.1.2 p.2) measurable_dirK

theorem state_bounds (h0 : 0 < h) (hM : 0 ≤ M) {R Q : ℝ} (hQ : Q ^ 2 ≤ R) (hR : R ≤ M ^ 2) :
    |pp h Q| ≤ M + h ∧ |√(R - Q ^ 2)| ≤ M + h ∧ rr h R Q ≤ (M + h) ^ 2 := by
  have Qa := abs_le.mp (abs_le_of_sq_le_sq (hQ.trans hR) hM)
  refine ⟨?_, ?_, ?_⟩
  · rw [pp, abs_le]; constructor <;> linarith [Qa.1, Qa.2]
  · rw [abs_of_nonneg (sqrt_nonneg _), sqrt_le_left (by positivity)]
    nlinarith [sq_nonneg Q, mul_nonneg hM h0.le]
  · rw [rr]; nlinarith [mul_le_mul_of_nonneg_left Qa.2 h0.le, mul_nonneg hM h0.le, sq_nonneg h]

set_option maxHeartbeats 1000000 in
theorem kick_mean (h0 : 0 < h) (hσ : 0 < σ) (hM : 0 ≤ M) : ∃ C, 0 ≤ C ∧ ∀ (E : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (d κ ν : ℝ), Par E h σ T d κ ν → ∀ s : E × Dir E, ‖s.1‖ ≤ M →
      |∫ ζ, ⟪mid h s.1 s.2, (dirK h σ d κ s.1 s.2 ζ : E)⟫ ∂stdGaussian E -
        ee h (σ ^ 2 * h ^ 2) (obs s).1 (obs s).2| ≤ C / d ^ 2 := by
  obtain ⟨C, C0, HC⟩ := eD_second h0 hσ (by positivity : 0 ≤ M + h)
  obtain ⟨G, hG⟩ : ∃ G, G = 8 * (M + h) + 2 * C := ⟨_, rfl⟩
  have G0 : 0 ≤ G := by rw [hG]; positivity
  refine ⟨2 * C + (G * (1300 * (6 * exp 4) + 8) + 2 * C), by positivity, ?_⟩
  intro E _ _ _ _ _ d κ ν P s hs
  have d4 := P.d4
  have d0 : 0 < d := by linarith
  have hE : 2 ≤ Module.finrank ℝ E := le_trans (by norm_num) P.h16
  have hκ0 : 0 < κ := by linarith [P.k1.1]
  have hκ2 : |κ - 1| ≤ 2 / d ^ 2 := by
    have p : 0 < d ^ 2 - 1 := by nlinarith
    have e : κ - 1 = 1 / (d ^ 2 - 1) := by rw [P.hκ]; field_simp; ring
    rw [e, abs_of_pos (by positivity), div_le_div_iff₀ p (by positivity)]; nlinarith
  obtain ⟨n, hn, hun, H⟩ := step_planar (ν := ν) h0 hσ d0 hκ0 hE s
  have hR : (obs s).1 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hs 2
  obtain ⟨b1, b2, b3⟩ := state_bounds h0 hM (obs_le s) hR
  obtain ⟨α, β, γ, hγ, hα, hβ, HT⟩ := HC _ _ b1 b2
  have lim := eD_limit h0 hσ (sub_nonneg.mpr (obs_le s))
  rw [lim] at HT
  have e0 : |ee h (σ ^ 2 * h ^ 2) (obs s).1 (obs s).2| ≤ M + h :=
    abs_le_of_sq_le_sq ((ee_sq_le h0 (by positivity) (obs_le s)).trans b3) (by positivity)
  have hX : ∀ ζ : E, |⟪mid h s.1 s.2, (dirK h σ d κ s.1 s.2 ζ : E)⟫| ≤ M + h := fun ζ => by
    obtain ⟨n', -, -, H'⟩ := H ζ
    exact abs_le_of_sq_le_sq ((H' 0).1.trans b3) (by positivity)
  have mX : Measurable fun ζ : E => ⟪mid h s.1 s.2, (dirK h σ d κ s.1 s.2 ζ : E)⟫ := by
    have k : Measurable fun ζ : E => dirK h σ d κ s.1 s.2 ζ := measurable_dirK_right s
    exact measurable_const.inner (measurable_subtypeVal.comp k)
  obtain ⟨i1, i2⟩ := linear_mean (unit_dir s.2) hn α β γ (1 / d) 1
  obtain ⟨j1, j2⟩ := J3_moment P.hd P.hD P.h16 (unit_dir s.2) hn
  have key := mean_expansion (x₀ := ee h (σ ^ 2 * h ^ 2) (obs s).1 (obs s).2) (m := 2 * C / d ^ 2)
    (r := (G * (1300 * (6 * exp 4) + 8) + 2 * C) / d ^ 2)
    (R := fun ζ => (G * (1300 * J3 d (s.2 : E) n ζ + 8) + 2 * C) / d ^ 2)
    (integrable_bdd mX hX) i1
    ((((j1.const_mul 1300).add (integrable_const 8)).const_mul G).add
      (integrable_const (2 * C)) |>.div_const _)
    ?_ ?_ ?_
  · refine key.trans_eq ?_; rw [← add_div]
  · intro ζ
    obtain ⟨n', -, -, H'⟩ := H ζ
    obtain ⟨-, -, hee, -⟩ := H' 0
    have tb := tau_bound (by linarith : 1 ≤ d) (s.2 : E) n ζ
    have w0 := WW1_nonneg d (s.2 : E) n ζ
    have w2 := W_sq d (s.2 : E) n ζ
    have hXζ := abs_le.mp (hX ζ)
    have e1 : 1 / d * ⟪ζ, (s.2 : E)⟫ = ⟪ζ, (s.2 : E)⟫ / d := by ring
    have e2 : 1 / d * ⟪ζ, n⟫ = ⟪ζ, n⟫ / d := by ring
    have e3 : (1 / d) ^ 2 * (‖ζ‖ ^ 2 - ⟪ζ, (s.2 : E)⟫ ^ 2 - ⟪ζ, n⟫ ^ 2) =
      (‖ζ‖ ^ 2 - ⟪ζ, (s.2 : E)⟫ ^ 2 - ⟪ζ, n⟫ ^ 2) / d ^ 2 := by ring
    simp only [e1, e2, e3]
    generalize WW1 d (s.2 : E) n ζ = w at *
    generalize J3 d (s.2 : E) n ζ = J at *
    generalize ⟪mid h s.1 s.2, (dirK h σ d κ s.1 s.2 ζ : E)⟫ = X at *
    generalize ⟪ζ, (s.2 : E)⟫ / d = a at *
    generalize ⟪ζ, n⟫ / d = b at *
    generalize (‖ζ‖ ^ 2 - ⟪ζ, (s.2 : E)⟫ ^ 2 - ⟪ζ, n⟫ ^ 2) / d ^ 2 = τ at *
    generalize ee h (σ ^ 2 * h ^ 2) (obs s).1 (obs s).2 = x₀ at *
    have n1 := abs_nonneg a; have n2 := abs_nonneg b; have n3 := abs_nonneg (τ - 1)
    have n4 := abs_nonneg (κ - 1)
    obtain ⟨S, hS⟩ : ∃ S, S = |a| + |b| + |τ - 1| + |κ - 1| := ⟨_, rfl⟩
    have S0 : 0 ≤ S := by rw [hS]; positivity
    have hS1 : S ≤ (w + 2) / d := by rw [hS, add_div]; linarith [P.k1.2]
    have hS2 : S ^ 2 ≤ (1300 * J + 8) / d ^ 2 := by
      refine (pow_le_pow_left₀ S0 hS1 2).trans ?_
      rw [div_pow]; gcongr; nlinarith [sq_nonneg (w - 2)]
    have main : |X - x₀ - (α * a + β * b + γ * (τ - 1))| ≤ G * S ^ 2 + C * (2 / d ^ 2) := by
      by_cases hc : |a| ≤ 1 / 2 ∧ |b| ≤ 1 / 2 ∧ |τ - 1| ≤ 1 / 2 ∧ |κ - 1| ≤ 1 / 2
      · have := HT a b τ κ hc.1 hc.2.1 hc.2.2.1 hc.2.2.2
        rw [← hee (by linarith [(abs_le.mp hc.2.2.1).1]), ← hS] at this
        have := mul_le_mul_of_nonneg_left hκ2 C0
        nlinarith [mul_nonneg (by linarith : 0 ≤ G - C) (sq_nonneg S)]
      · have S1 : 1 / 2 ≤ S := by
          by_contra hh
          exact hc ⟨by linarith, by linarith, by linarith, by linarith⟩
        have l1 : |α * a + β * b + γ * (τ - 1)| ≤ C * S := by
          have q1 : |α * a| ≤ C * |a| := by rw [abs_mul]; gcongr
          have q2 : |β * b| ≤ C * |b| := by rw [abs_mul]; gcongr
          have q3 : |γ * (τ - 1)| ≤ C * |τ - 1| := by rw [abs_mul]; gcongr
          have := abs_add_le (α * a + β * b) (γ * (τ - 1))
          have := abs_add_le (α * a) (β * b)
          have : 0 ≤ C * |κ - 1| := by positivity
          rw [hS]; linarith
        have l2 : |X - x₀ - (α * a + β * b + γ * (τ - 1))| ≤ 2 * (M + h) + C * S := by
          refine (abs_sub _ _).trans (add_le_add ?_ l1)
          have := abs_le.mp e0
          rw [abs_le]; constructor <;> linarith
        have : 0 ≤ C * (2 / d ^ 2) := by positivity
        have s2 : S ≤ 2 * S ^ 2 := by nlinarith
        have s3 : 1 ≤ 4 * S ^ 2 := by nlinarith
        rw [hG]
        nlinarith [mul_le_mul_of_nonneg_left s2 C0, mul_le_mul_of_nonneg_left s3 (by positivity : 0 ≤ M + h)]
    refine main.trans ?_
    calc _ ≤ G * ((1300 * J + 8) / d ^ 2) + C * (2 / d ^ 2) := by gcongr
      _ = _ := by ring
  · rw [i2, ← P.hD, show (1 / d) ^ 2 * (d ^ 2 - 2) - 1 = -(2 / d ^ 2) by field_simp; ring, abs_mul,
      abs_neg, abs_of_pos (by positivity : 0 < 2 / d ^ 2)]
    calc _ ≤ C * (2 / d ^ 2) := by gcongr
      _ = _ := by ring
  · have e : (fun ζ => (G * (1300 * J3 d (s.2 : E) n ζ + 8) + 2 * C) / d ^ 2) =
        fun ζ => G * 1300 / d ^ 2 * J3 d (s.2 : E) n ζ + (G * 8 + 2 * C) / d ^ 2 := by
      funext ζ; ring
    rw [e, integral_add (j1.const_mul _) (integrable_const _), integral_const_mul]
    simp only [integral_const, probReal_univ, one_smul]
    calc _ ≤ G * 1300 / d ^ 2 * (6 * exp 4) + (G * 8 + 2 * C) / d ^ 2 := by gcongr
      _ = _ := by ring

set_option maxHeartbeats 1000000 in
theorem refresh_mean (hT : 0 ≤ T) (hM : 0 ≤ M) : ∃ C, 0 ≤ C ∧ ∀ (E : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (d κ ν : ℝ), Par E h σ T d κ ν → ∀ s : E × Dir E, ‖s.1‖ ≤ M →
      |∫ ζ, ⟪s.1, (nrm s.2 ((s.2 : E) + ν • ζ) : E)⟫ ∂stdGaussian E -
        ⟪s.1, (s.2 : E)⟫ / √(1 + T)| ≤ C * (1 / d ^ 2 + |ν ^ 2 * d ^ 2 - T|) := by
  obtain ⟨C, C0, HC⟩ := refr_second hM hT
  obtain ⟨G, hG⟩ : ∃ G, G = 8 * M + 2 * C := ⟨_, rfl⟩
  have G0 : 0 ≤ G := by rw [hG]; positivity
  refine ⟨C * (2 * (T + 1) + 1) + G * (2 * (T + 1) ^ 2 * (650 * (6 * exp 4)) + 2), by positivity, ?_⟩
  intro E _ _ _ _ _ d κ ν P s hs
  have d4 := P.d4
  have d0 : 0 < d := by linarith
  have hE : 2 ≤ Module.finrank ℝ E := le_trans (by norm_num) P.h16
  obtain ⟨n, hn, hun, hX0⟩ := exists_normal hE s.1 s.2
  have hR : ‖s.1‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hs 2
  have hQ : ⟪s.1, (s.2 : E)⟫ ^ 2 ≤ ‖s.1‖ ^ 2 := obs_le s
  have cs : ∀ v : Dir E, |⟪s.1, (v : E)⟫| ≤ M := fun v => by
    have := abs_real_inner_le_norm s.1 (v : E)
    rw [unit_dir, mul_one] at this; exact this.trans hs
  have b2 : |√(‖s.1‖ ^ 2 - ⟪s.1, (s.2 : E)⟫ ^ 2)| ≤ M := by
    rw [abs_of_nonneg (sqrt_nonneg _), sqrt_le_left hM]; nlinarith [sq_nonneg ⟪s.1, (s.2 : E)⟫]
  obtain ⟨α, β, γ, hγ, hα, hβ, HT⟩ := HC _ _ (cs s.2) b2
  obtain ⟨ε, hε⟩ : ∃ ε, ε = |ν ^ 2 * d ^ 2 - T| := ⟨_, rfl⟩
  have ε0 : 0 ≤ ε := by rw [hε]; positivity
  have ε1 : ε ≤ 1 := by rw [hε]; exact P.hνT
  have ν2 : ν ^ 2 ≤ (T + 1) / d ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; linarith [(abs_le.mp P.hνT).2]
  have mX : Measurable fun ζ : E => ⟪s.1, (nrm s.2 ((s.2 : E) + ν • ζ) : E)⟫ := by
    have k : Measurable fun ζ : E => nrm s.2 ((s.2 : E) + ν • ζ) :=
      measurable_nrm.comp (measurable_const.prodMk (by fun_prop))
    exact measurable_const.inner (measurable_subtypeVal.comp k)
  obtain ⟨i1, i2⟩ := linear_mean (unit_dir s.2) hn α β γ ν T
  obtain ⟨j1, j2⟩ := J3_moment P.hd P.hD P.h16 (unit_dir s.2) hn
  have key := mean_expansion (x₀ := ⟪s.1, (s.2 : E)⟫ / √(1 + T))
    (m := C * (2 * (T + 1) / d ^ 2 + ε))
    (r := G * (2 * (T + 1) ^ 2 * (650 * (6 * exp 4)) / d ^ 2 + 2 * ε))
    (R := fun ζ => G * (2 * (T + 1) ^ 2 * (650 * J3 d (s.2 : E) n ζ) / d ^ 2 + 2 * ε))
    (integrable_bdd mX fun ζ => cs _) i1
    ((((((j1.const_mul 650).const_mul (2 * (T + 1) ^ 2))).div_const (d ^ 2)).add
      (integrable_const (2 * ε))).const_mul G)
    ?_ ?_ ?_
  · refine key.trans ?_
    rw [← hε]
    have p : 0 ≤ 1 / d ^ 2 := by positivity
    have q1 : 0 ≤ C * (1 / d ^ 2) := by positivity
    have q2 : 0 ≤ C * (2 * (T + 1)) * ε := by positivity
    have q3 : 0 ≤ G * (1 / d ^ 2) := by positivity
    have q4 : 0 ≤ G * (2 * (T + 1) ^ 2 * (650 * (6 * exp 4))) * ε := by positivity
    have e : (C * (2 * (T + 1) + 1) + G * (2 * (T + 1) ^ 2 * (650 * (6 * exp 4)) + 2)) *
        (1 / d ^ 2 + ε) = C * (2 * (T + 1) / d ^ 2 + ε) +
          G * (2 * (T + 1) ^ 2 * (650 * (6 * exp 4)) / d ^ 2 + 2 * ε) + (C * (1 / d ^ 2) +
            C * (2 * (T + 1)) * ε + 2 * (G * (1 / d ^ 2)) +
              G * (2 * (T + 1) ^ 2 * (650 * (6 * exp 4))) * ε) := by ring
    rw [e]; linarith
  · intro ζ
    have tb := tau_bound' (by linarith : 1 ≤ d) hT P.hν P.hνT (s.2 : E) n ζ
    have w0 := WW1_nonneg d (s.2 : E) n ζ
    have w2 := W_sq d (s.2 : E) n ζ
    have hr := rest_nonneg (ζ := ν • ζ) (unit_dir s.2) hn hun
    have hXζ := abs_le.mp (cs (nrm s.2 ((s.2 : E) + ν • ζ)))
    have hx0 : |⟪s.1, (s.2 : E)⟫ / √(1 + T)| ≤ M := by
      have s1 : 1 ≤ √(1 + T) := one_le_sqrt.mpr (by linarith)
      rw [abs_div, abs_of_pos (by linarith : 0 < √(1 + T))]
      exact (div_le_self (abs_nonneg _) s1).trans (cs s.2)
    have hv : ⟪ν • ζ, (s.2 : E)⟫ ≠ -1 → (s.2 : E) + ν • ζ ≠ 0 := by
      intro ha hz
      apply ha
      have := congrArg (fun w => ⟪w, (s.2 : E)⟫) hz
      simp only [inner_add_left, inner_zero_left] at this
      rw [real_inner_self_eq_norm_sq, unit_dir] at this; linarith
    have hNI := fun ha => nrm_inner (u' := s.2) hn hun hX0 (hv ha)
    have e1 : ν * ⟪ζ, (s.2 : E)⟫ = ⟪ν • ζ, (s.2 : E)⟫ := by rw [inner_smul_left]; simp
    have e2 : ν * ⟪ζ, n⟫ = ⟪ν • ζ, n⟫ := by rw [inner_smul_left]; simp
    have e3 : ν ^ 2 * (‖ζ‖ ^ 2 - ⟪ζ, (s.2 : E)⟫ ^ 2 - ⟪ζ, n⟫ ^ 2) =
        ‖ν • ζ‖ ^ 2 - ⟪ν • ζ, (s.2 : E)⟫ ^ 2 - ⟪ν • ζ, n⟫ ^ 2 := by
      rw [← e1, ← e2, norm_smul, mul_pow, norm_eq_abs, sq_abs]; ring
    simp only [e1, e2, e3]
    rw [← hε] at tb
    generalize WW1 d (s.2 : E) n ζ = w at *
    generalize J3 d (s.2 : E) n ζ = J at *
    generalize ⟪s.1, (nrm s.2 ((s.2 : E) + ν • ζ) : E)⟫ = X at *
    generalize ⟪ν • ζ, (s.2 : E)⟫ = a at *
    generalize ⟪ν • ζ, n⟫ = b at *
    generalize ‖ν • ζ‖ ^ 2 - a ^ 2 - b ^ 2 = τ at *
    have n1 := abs_nonneg a; have n2 := abs_nonneg b; have n3 := abs_nonneg (τ - T)
    obtain ⟨S, hS⟩ : ∃ S, S = |a| + |b| + |τ - T| := ⟨_, rfl⟩
    have S0 : 0 ≤ S := by rw [hS]; positivity
    rw [← hS] at tb
    have hS2 : S ^ 2 ≤ 2 * (T + 1) ^ 2 * (650 * J) / d ^ 2 + 2 * ε := by
      calc _ ≤ ((T + 1) * w / d + ε) ^ 2 := pow_le_pow_left₀ S0 tb 2
        _ ≤ 2 * ((T + 1) * w / d) ^ 2 + 2 * ε ^ 2 := by nlinarith [sq_nonneg ((T + 1) * w / d - ε)]
        _ = 2 * (T + 1) ^ 2 * w ^ 2 / d ^ 2 + 2 * ε ^ 2 := by ring
        _ ≤ _ := by gcongr; nlinarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hS2 G0)
    by_cases hc : |a| ≤ 1 / 2 ∧ |b| ≤ 1 / 2 ∧ |τ - T| ≤ 1
    · have := HT a b τ hc.1 hc.2.1 hr hc.2.2
      rw [← hNI (by linarith [(abs_le.mp hc.1).1]), ← hS] at this
      nlinarith [mul_nonneg (by linarith : 0 ≤ G - C) (sq_nonneg S)]
    · have S1 : 1 / 2 ≤ S := by
        by_contra hh
        exact hc ⟨by linarith, by linarith, by linarith⟩
      have l1 : |α * a + β * b + γ * (τ - T)| ≤ C * S := by
        have q1 : |α * a| ≤ C * |a| := by rw [abs_mul]; gcongr
        have q2 : |β * b| ≤ C * |b| := by rw [abs_mul]; gcongr
        have q3 : |γ * (τ - T)| ≤ C * |τ - T| := by rw [abs_mul]; gcongr
        have := abs_add_le (α * a + β * b) (γ * (τ - T))
        have := abs_add_le (α * a) (β * b)
        rw [hS]; linarith
      have l2 : |X - ⟪s.1, (s.2 : E)⟫ / √(1 + T) - (α * a + β * b + γ * (τ - T))| ≤
          2 * M + C * S := by
        refine (abs_sub _ _).trans (add_le_add ?_ l1)
        have := abs_le.mp hx0
        rw [abs_le]; constructor <;> linarith
      have s2 : S ≤ 2 * S ^ 2 := by nlinarith
      have s3 : 1 ≤ 4 * S ^ 2 := by nlinarith
      rw [hG]
      nlinarith [mul_le_mul_of_nonneg_left s2 C0, mul_le_mul_of_nonneg_left s3 hM]
  · rw [i2, ← P.hD, abs_mul]
    refine mul_le_mul hγ ?_ (abs_nonneg _) C0
    have : ν ^ 2 * (d ^ 2 - 2) - T = (ν ^ 2 * d ^ 2 - T) - 2 * ν ^ 2 := by ring
    rw [this]
    refine (abs_sub _ _).trans ?_
    rw [← hε, abs_of_nonneg (by positivity : 0 ≤ 2 * ν ^ 2), mul_div_assoc]; linarith
  · have : ∫ ζ, G * (2 * (T + 1) ^ 2 * (650 * J3 d (s.2 : E) n ζ) / d ^ 2 + 2 * ε) ∂stdGaussian E =
        G * (2 * (T + 1) ^ 2 * (650 * ∫ ζ, J3 d (s.2 : E) n ζ ∂stdGaussian E) / d ^ 2 + 2 * ε) := by
      rw [integral_const_mul, integral_add (((j1.const_mul 650).const_mul (2 * (T + 1) ^ 2)).div_const
        (d ^ 2)) (integrable_const _), integral_div, integral_const_mul, integral_const_mul]
      simp
    rw [this]; gcongr

end RTS.MeanStep
