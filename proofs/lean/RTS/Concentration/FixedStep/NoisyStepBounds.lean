import RTS.Concentration.LimitMap.LimitMapFixedPoint
import RTS.Concentration.FixedStep.LargeRadiusReturn

/-!
# Pointwise bounds for one noisy step (paper: `lem:apx-reduced`, `lem:apx-drift`)

`WW1 u n ζ` collects the sizes of the noise components. `step_err` bounds the distance between the
step and the limit map by `δ (WW1 + WW1' + 3)` with `δ = 1/√D + |ν²D - T|`, and `step_good` gives the
inward motion at large radius when all components are of moderate size.
-/

open Real
open scoped RealInnerProductSpace

namespace RTS.StepNoise

open Sampler LyapunovStep PlanarStep NoisyStep LimitMap NoisyDrift

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `(|ζ|² - D)/√D`, with `d = √D`. -/
noncomputable def Yn (d : ℝ) (ζ : E) : ℝ := (‖ζ‖ ^ 2 - d ^ 2) / d
noncomputable def WW1 (d : ℝ) (u n ζ : E) : ℝ :=
  |⟪u, ζ⟫| + |⟪n, ζ⟫| + |Yn d ζ| + ⟪u, ζ⟫ ^ 2 + ⟪n, ζ⟫ ^ 2

theorem WW1_nonneg (d : ℝ) (u n ζ : E) : 0 ≤ WW1 d u n ζ := by unfold WW1; positivity

/-- The conclusion of `planar_close`. -/
def Close (h σ T M C : ℝ) : Prop :=
  ∀ R Q a b τ κ a' b' τ' e q₁ R₁ Q₁ : ℝ, Q ^ 2 ≤ R → R ≤ M ^ 2 → 0 ≤ τ' →
      e = eD h σ (pp h Q) √(R - Q ^ 2) a b τ κ → e ^ 2 ≤ rr h R Q →
      R₁ = rr h R Q + h * e + h ^ 2 / 4 → Q₁ = refr (e + h / 2) q₁ a' b' τ' →
      Q₁ ^ 2 ≤ R₁ → q₁ ^ 2 ≤ R₁ →
        |R₁ - (Fl h σ T (R, Q)).1| + |Q₁ - (Fl h σ T (R, Q)).2| ≤
          C * (|a| + |b| + |τ - 1| + |κ - 1| + |a'| + |b'| + |τ' - T|)

variable {h σ T d κ ν : ℝ}

/-- `|τ - 1|` for the first noise, scaled by `d`. -/
theorem tau_bound (hd : 1 ≤ d) (u n ζ : E) :
    |⟪ζ, u⟫ / d| + |⟪ζ, n⟫ / d| + |(‖ζ‖ ^ 2 - ⟪ζ, u⟫ ^ 2 - ⟪ζ, n⟫ ^ 2) / d ^ 2 - 1| ≤
      WW1 d u n ζ / d := by
  have d0 : 0 < d := by linarith
  have e : (‖ζ‖ ^ 2 - ⟪ζ, u⟫ ^ 2 - ⟪ζ, n⟫ ^ 2) / d ^ 2 - 1 =
      (Yn d ζ - (⟪ζ, u⟫ ^ 2 + ⟪ζ, n⟫ ^ 2) / d) / d := by unfold Yn; field_simp; ring
  rw [e, abs_div, abs_div, abs_div, abs_of_pos d0, ← add_div, ← add_div, WW1,
    real_inner_comm ζ u, real_inner_comm ζ n]
  refine div_le_div_of_nonneg_right ?_ d0.le
  have : |Yn d ζ - (⟪ζ, u⟫ ^ 2 + ⟪ζ, n⟫ ^ 2) / d| ≤ |Yn d ζ| + (⟪ζ, u⟫ ^ 2 + ⟪ζ, n⟫ ^ 2) := by
    refine (abs_sub _ _).trans (add_le_add_right ?_ _)
    rw [abs_of_nonneg (by positivity)]; exact div_le_self (by positivity) hd
  linarith

/-- The same for the refresh noise `νζ'`. -/
theorem tau_bound' (hd : 1 ≤ d) (hT : 0 ≤ T) (hν : 0 ≤ ν) (hνT : |ν ^ 2 * d ^ 2 - T| ≤ 1)
    (u n ζ : E) :
    |⟪ν • ζ, u⟫| + |⟪ν • ζ, n⟫| + |(‖ν • ζ‖ ^ 2 - ⟪ν • ζ, u⟫ ^ 2 - ⟪ν • ζ, n⟫ ^ 2) - T| ≤
      (T + 1) * WW1 d u n ζ / d + |ν ^ 2 * d ^ 2 - T| := by
  have d0 : 0 < d := by linarith
  have k := (abs_le.mp hνT).2
  have ν1 : ν * d ≤ T + 1 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    nlinarith
  have e : (‖ν • ζ‖ ^ 2 - ⟪ν • ζ, u⟫ ^ 2 - ⟪ν • ζ, n⟫ ^ 2) - T =
      ν ^ 2 * d ^ 2 * ((Yn d ζ - (⟪ζ, u⟫ ^ 2 + ⟪ζ, n⟫ ^ 2) / d) / d) + (ν ^ 2 * d ^ 2 - T) := by
    rw [norm_smul, inner_smul_left, inner_smul_left, norm_of_nonneg hν]
    simp only [conj_trivial]
    unfold Yn; field_simp; ring
  have b3 : |Yn d ζ - (⟪ζ, u⟫ ^ 2 + ⟪ζ, n⟫ ^ 2) / d| ≤ |Yn d ζ| + (⟪ζ, u⟫ ^ 2 + ⟪ζ, n⟫ ^ 2) := by
    refine (abs_sub _ _).trans (add_le_add_right ?_ _)
    rw [abs_of_nonneg (by positivity)]; exact div_le_self (by positivity) hd
  have b1 : ∀ w : E, |⟪ν • ζ, w⟫| ≤ (T + 1) * (|⟪ζ, w⟫| / d) := by
    intro w
    rw [inner_smul_left, conj_trivial, abs_mul, abs_of_nonneg hν]
    calc ν * |⟪ζ, w⟫| = ν * d * (|⟪ζ, w⟫| / d) := by field_simp
      _ ≤ _ := by gcongr
  have b2 : |(‖ν • ζ‖ ^ 2 - ⟪ν • ζ, u⟫ ^ 2 - ⟪ν • ζ, n⟫ ^ 2) - T| ≤
      (T + 1) * ((|Yn d ζ| + (⟪ζ, u⟫ ^ 2 + ⟪ζ, n⟫ ^ 2)) / d) + |ν ^ 2 * d ^ 2 - T| := by
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
    rw [abs_mul, abs_div, abs_of_pos d0, abs_of_nonneg (by positivity : 0 ≤ ν ^ 2 * d ^ 2)]
    gcongr; linarith
  have := b1 u; have := b1 n
  rw [WW1, real_inner_comm ζ u, real_inner_comm ζ n]
  calc _ ≤ (T + 1) * (|⟪ζ, u⟫| / d) + (T + 1) * (|⟪ζ, n⟫| / d) +
        ((T + 1) * ((|Yn d ζ| + (⟪ζ, u⟫ ^ 2 + ⟪ζ, n⟫ ^ 2)) / d) + |ν ^ 2 * d ^ 2 - T|) := by linarith
    _ = _ := by ring

theorem norm_mid_sq (h : ℝ) (s : E × Dir E) : ‖mid h s.1 s.2‖ ^ 2 = rr h (obs s).1 (obs s).2 := by
  rw [mid, norm_add_sq_real, inner_smul_right, norm_smul, unit_dir, rr, obs]
  simp only [norm_eq_abs, mul_one, sq_abs]; ring

/-- One step changes `|x|/√D` by at most `h`, whatever the noise. -/
theorem step_radius (h0 : 0 < h) (s : E × Dir E) (ω : E × E) :
    ‖(step h σ d κ ν s ω).1‖ ≤ ‖s.1‖ + h ∧ ‖s.1‖ ≤ ‖mid h s.1 s.2‖ + h / 2 ∧
      ‖mid h s.1 s.2‖ ≤ ‖(step h σ d κ ν s ω).1‖ + h / 2 := by
  have k : ∀ u : Dir E, ‖(h / 2) • (u : E)‖ = h / 2 := by
    intro u; rw [norm_smul, unit_dir, mul_one, norm_of_nonneg (by positivity)]
  have k1 := k s.2
  have k2 := k (dirK h σ d κ s.1 s.2 ω.1)
  have m1 : ‖mid h s.1 s.2‖ ≤ ‖s.1‖ + h / 2 := (norm_add_le _ _).trans_eq (by rw [k1])
  refine ⟨(norm_add_le _ _).trans (by rw [k2]; linarith), ?_, ?_⟩
  · have := norm_sub_le (mid h s.1 s.2) ((h / 2) • (s.2 : E))
    rwa [k1, mid, add_sub_cancel_right] at this
  · have := norm_sub_le (step h σ d κ ν s ω).1 ((h / 2) • (dirK h σ d κ s.1 s.2 ω.1 : E))
    rwa [k2, step, add_sub_cancel_right] at this

/-- The planar form of a step. The normals depend only on the earlier variables. -/
theorem step_planar (h0 : 0 < h) (hσ : 0 < σ) (hd : 0 < d) (hκ : 0 < κ)
    (hE : 2 ≤ Module.finrank ℝ E) (s : E × Dir E) :
    ∃ n : E, ‖n‖ = 1 ∧ ⟪(s.2 : E), n⟫ = 0 ∧ ∀ ζ : E, ∃ n' : E, ‖n'‖ = 1 ∧
      ⟪(dirK h σ d κ s.1 s.2 ζ : E), n'⟫ = 0 ∧ ∀ ζ' : E,
      let u' := dirK h σ d κ s.1 s.2 ζ
      let e := ⟪mid h s.1 s.2, (u' : E)⟫
      let z := obs (step h σ d κ ν s (ζ, ζ'))
      e ^ 2 ≤ rr h (obs s).1 (obs s).2 ∧ z.1 = rr h (obs s).1 (obs s).2 + h * e + h ^ 2 / 4 ∧
      (0 < (‖ζ‖ ^ 2 - ⟪ζ, (s.2 : E)⟫ ^ 2 - ⟪ζ, n⟫ ^ 2) / d ^ 2 →
        e = eD h σ (pp h (obs s).2) √((obs s).1 - (obs s).2 ^ 2) (⟪ζ, (s.2 : E)⟫ / d) (⟪ζ, n⟫ / d)
          ((‖ζ‖ ^ 2 - ⟪ζ, (s.2 : E)⟫ ^ 2 - ⟪ζ, n⟫ ^ 2) / d ^ 2) κ) ∧
      ∃ q₁, 0 ≤ q₁ ∧ q₁ ^ 2 ≤ z.1 ∧ (⟪ν • ζ', (u' : E)⟫ ≠ -1 →
        z.2 = refr (e + h / 2) q₁ ⟪ν • ζ', (u' : E)⟫ ⟪ν • ζ', n'⟫
          (‖ν • ζ'‖ ^ 2 - ⟪ν • ζ', (u' : E)⟫ ^ 2 - ⟪ν • ζ', n'⟫ ^ 2)) := by
  obtain ⟨n, hn, hun, hX⟩ := exists_normal hE s.1 s.2
  refine ⟨n, hn, hun, fun ζ => ?_⟩
  obtain ⟨X', hX'⟩ : ∃ X', X' = mid h s.1 s.2 + (h / 2) • (dirK h σ d κ s.1 s.2 ζ : E) := ⟨_, rfl⟩
  obtain ⟨n', hn', hun', hY⟩ := exists_normal hE X' (dirK h σ d κ s.1 s.2 ζ)
  refine ⟨n', hn', hun', fun ζ' => ?_⟩
  intro u' e z
  have hu' := unit_dir u'
  have e1 : ⟪X', (u' : E)⟫ = e + h / 2 := by
    rw [hX', inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, hu']; simp [e]
  have z1 : z.1 = ‖X'‖ ^ 2 := by rw [hX']; rfl
  refine ⟨?_, step_fst _ _ _ _ _ _ _, fun hτ => dirK_inner h0 hσ hd hκ hn hun hX hτ, ?_⟩
  · rw [← norm_mid_sq]
    have := abs_real_inner_le_norm (mid h s.1 s.2) (u' : E)
    rw [hu', mul_one] at this
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
  · have m0 : 0 ≤ ‖X'‖ ^ 2 - ⟪X', (u' : E)⟫ ^ 2 := sub_nonneg.mpr (obs_le (X', u'))
    refine ⟨√(‖X'‖ ^ 2 - ⟪X', (u' : E)⟫ ^ 2), sqrt_nonneg _, ?_, fun ha => ?_⟩
    · rw [sq_sqrt m0, z1]; linarith [sq_nonneg ⟪X', (u' : E)⟫]
    · have hv : (u' : E) + ν • ζ' ≠ 0 := by
        intro h0
        apply ha
        have := congrArg (fun w => ⟪w, (u' : E)⟫) h0
        simp only [inner_add_left, inner_zero_left] at this
        rw [real_inner_self_eq_norm_sq, hu'] at this; linarith
      rw [← e1]
      have : z.2 = ⟪X', (nrm u' ((u' : E) + ν • ζ') : E)⟫ := by rw [hX']; rfl
      rw [this]
      exact nrm_inner hn' hun' hY hv

/-- The distance to the limit map, for every value of the noise. -/
theorem step_err {M C : ℝ} (h0 : 0 < h) (hσ : 0 < σ) (hd : 1 ≤ d) (hκ : 0 < κ)
    (hκ' : |κ - 1| ≤ 2 / d) (hT : 0 ≤ T) (hν : 0 ≤ ν) (hνT : |ν ^ 2 * d ^ 2 - T| ≤ 1) (hM : 0 ≤ M)
    (hC0 : 0 ≤ C) (hC : Close h σ T M C) (hE : 2 ≤ Module.finrank ℝ E) (s : E × Dir E)
    (hs : ‖s.1‖ ≤ M) :
    ∃ n : E, ‖n‖ = 1 ∧ ∀ ζ : E, ∃ n' : E, ‖n'‖ = 1 ∧ ∀ ζ' : E,
      dist (obs (step h σ d κ ν s (ζ, ζ'))) (Fl h σ T (obs s)) ≤
        (C + 2 * ((M + h) ^ 2 + (M + h))) * (T + 1) * (1 / d + |ν ^ 2 * d ^ 2 - T|) *
          (WW1 d (s.2 : E) n ζ + WW1 d (dirK h σ d κ s.1 s.2 ζ : E) n' ζ' + 2) := by
  have d0 : 0 < d := by linarith
  obtain ⟨n, hn, hun, H⟩ := step_planar (ν := ν) h0 hσ d0 hκ hE s
  refine ⟨n, hn, fun ζ => ?_⟩
  obtain ⟨n', hn', hun', H'⟩ := H ζ
  refine ⟨n', hn', fun ζ' => ?_⟩
  obtain ⟨he, hz1, hee, q₁, q0, hq1, hz2⟩ := H' ζ'
  have hR : (obs s).1 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hs 2
  have R0 : 0 ≤ (obs s).1 := sq_nonneg _
  obtain ⟨z, hzd⟩ : ∃ z, z = obs (step h σ d κ ν s (ζ, ζ')) := ⟨_, rfl⟩
  rw [← hzd] at hz1 hq1 hz2 ⊢
  have hzm : z.2 ^ 2 ≤ z.1 := by rw [hzd]; exact obs_le _
  have t1 := tau_bound hd (s.2 : E) n ζ
  have t2 := tau_bound' hd hT hν hνT (dirK h σ d κ s.1 s.2 ζ : E) n' ζ'
  have w1 := WW1_nonneg d (s.2 : E) n ζ
  have w2 := WW1_nonneg d (dirK h σ d κ s.1 s.2 ζ : E) n' ζ'
  have hτ' : 0 ≤ ‖ν • ζ'‖ ^ 2 - ⟪ν • ζ', (dirK h σ d κ s.1 s.2 ζ : E)⟫ ^ 2 - ⟪ν • ζ', n'⟫ ^ 2 :=
    rest_nonneg (unit_dir _) hn' hun'
  generalize WW1 d (s.2 : E) n ζ = w at *
  generalize WW1 d (dirK h σ d κ s.1 s.2 ζ : E) n' ζ' = w' at *
  generalize ⟪mid h s.1 s.2, (dirK h σ d κ s.1 s.2 ζ : E)⟫ = e at *
  generalize ⟪ν • ζ', (dirK h σ d κ s.1 s.2 ζ : E)⟫ = a' at *
  generalize ⟪ν • ζ', n'⟫ = b' at *
  generalize ‖ν • ζ'‖ ^ 2 - a' ^ 2 - b' ^ 2 = τ' at *
  generalize ⟪ζ, (s.2 : E)⟫ / d = a at *
  generalize ⟪ζ, n⟫ / d = b at *
  generalize (‖ζ‖ ^ 2 - ⟪ζ, (s.2 : E)⟫ ^ 2 - ⟪ζ, n⟫ ^ 2) / d ^ 2 = τ at *
  obtain ⟨ε, hε⟩ : ∃ ε, ε = |ν ^ 2 * d ^ 2 - T| := ⟨_, rfl⟩
  rw [← hε] at t2 ⊢
  have ε0 : 0 ≤ ε := by rw [hε]; positivity
  obtain ⟨S, hS⟩ : ∃ S, S = |a| + |b| + |τ - 1| + |κ - 1| + |a'| + |b'| + |τ' - T| := ⟨_, rfl⟩
  have hS1 : S ≤ (T + 1) * (1 / d + ε) * (w + w' + 2) := by
    have : (T + 1) * (1 / d + ε) * (w + w' + 2) = w / d + (T + 1) * w' / d + 2 / d + ε +
        (T * (w / d) + T * (2 / d) + T * ε + (T + 1) * ε * (w + w' + 1)) := by ring
    have : 0 ≤ T * (w / d) + T * (2 / d) + T * ε + (T + 1) * ε * (w + w' + 1) := by positivity
    linarith
  have S0 : 0 ≤ S := by rw [hS]; positivity
  have G0 : 0 ≤ (M + h) ^ 2 + (M + h) := by positivity
  suffices dist z (Fl h σ T (obs s)) ≤ (C + 2 * ((M + h) ^ 2 + (M + h))) * S by
    refine this.trans ?_
    calc _ ≤ (C + 2 * ((M + h) ^ 2 + (M + h))) * ((T + 1) * (1 / d + ε) * (w + w' + 2)) := by gcongr
      _ = _ := by ring
  have dsum : dist z (Fl h σ T (obs s)) ≤
      |z.1 - (Fl h σ T (obs s)).1| + |z.2 - (Fl h σ T (obs s)).2| := by
    rw [Prod.dist_eq, dist_eq, dist_eq]
    exact max_le (by linarith [abs_nonneg (z.2 - (Fl h σ T (obs s)).2)])
      (by linarith [abs_nonneg (z.1 - (Fl h σ T (obs s)).1)])
  refine dsum.trans ?_
  by_cases hgen : 0 < τ ∧ a' ≠ -1
  · have := hC (obs s).1 (obs s).2 a b τ κ a' b' τ' e q₁ z.1 z.2 (obs_le s) hR hτ' (hee hgen.1) he
      hz1 (hz2 hgen.2) hzm hq1
    rw [← hS] at this
    nlinarith [mul_nonneg G0 S0]
  · have S1 : 1 ≤ S := by
      have := abs_nonneg a; have := abs_nonneg b; have := abs_nonneg (τ - 1)
      have := abs_nonneg (κ - 1); have := abs_nonneg a'; have := abs_nonneg b'
      have := abs_nonneg (τ' - T)
      by_cases h1 : 0 < τ
      · have h2 : a' = -1 := by by_contra h2; exact hgen ⟨h1, h2⟩
        have : |a'| = 1 := by rw [h2]; norm_num
        linarith
      · have : 1 ≤ |τ - 1| := by rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)
        linarith
    have bd : ∀ y : ℝ × ℝ, y.2 ^ 2 ≤ y.1 → y.1 ≤ (M + h) ^ 2 → |y.2| ≤ M + h := fun y h1 h2 =>
      abs_le_of_sq_le_sq (h1.trans h2) (by positivity)
    have r1 : z.1 ≤ (M + h) ^ 2 := by
      rw [hzd]
      exact pow_le_pow_left₀ (norm_nonneg _) ((step_radius h0 s (ζ, ζ')).1.trans (by linarith)) 2
    have f0 := Fl_mem (T := T) h0 hσ hT (obs_le s)
    have r2 : (Fl h σ T (obs s)).1 ≤ (M + h) ^ 2 := by
      have := Fl_radius (T := T) h0 hσ (obs_le s)
      refine (sqrt_le_left (by positivity)).mp (this.trans ?_)
      have : √(obs s).1 = ‖s.1‖ := sqrt_sq (norm_nonneg _)
      linarith
    have b1 := abs_le.mp (bd z hzm r1)
    have b2 := abs_le.mp (bd _ f0 r2)
    have z0 : 0 ≤ z.1 := (sq_nonneg _).trans hzm
    have f1 : 0 ≤ (Fl h σ T (obs s)).1 := (sq_nonneg _).trans f0
    have c1 : |z.1 - (Fl h σ T (obs s)).1| ≤ (M + h) ^ 2 := by rw [abs_le]; constructor <;> linarith
    have c2 : |z.2 - (Fl h σ T (obs s)).2| ≤ 2 * (M + h) := by rw [abs_le]; constructor <;> linarith
    have : (M + h) ^ 2 + 2 * (M + h) ≤ 2 * ((M + h) ^ 2 + (M + h)) * S := by
      nlinarith [sq_nonneg (M + h)]
    nlinarith [mul_nonneg hC0 S0]

/-- All noise components are at most `θ√D`. -/
def Mod (θ d : ℝ) (u n ζ : E) : Prop :=
  |⟪u, ζ⟫| ≤ θ * d ∧ |⟪n, ζ⟫| ≤ θ * d ∧ |Yn d ζ| ≤ θ * d

/-- The conclusion of `kick_far`. -/
def Far (h σ ρW : ℝ) : Prop := ∀ ρ p q a b τ κ : ℝ, ρW ≤ ρ →
    p ^ 2 + q ^ 2 = ρ ^ 2 → |a| ≤ 1 / 2 → |b| ≤ 1 / 2 → 1 / 2 ≤ τ → τ ≤ 2 → 1 ≤ κ →
      eD h σ p q a b τ κ ≤ -(3 / 4 * ρ)

set_option maxHeartbeats 1000000 in
theorem step_good {θ ρW : ℝ} (h0 : 0 < h) (hσ : 0 < σ) (K : Far h σ ρW)
    (hd : 1 ≤ d) (hκ : 1 ≤ κ) (hT : 0 ≤ T) (hν : 0 ≤ ν) (hνT : |ν ^ 2 * d ^ 2 - T| ≤ 1) (θ0 : 0 < θ)
    (hθ : (T + 1) * θ ≤ 1 / 20) (hE : 2 ≤ Module.finrank ℝ E) (s : E × Dir E) :
    ∃ n : E, ‖n‖ = 1 ∧ ∀ ζ : E, ∃ n' : E, ‖n'‖ = 1 ∧ ∀ ζ' : E, ρW ≤ ‖mid h s.1 s.2‖ → h ≤ ‖mid h s.1 s.2‖ →
      Mod θ d (s.2 : E) n ζ →
      ∃ e, (obs (step h σ d κ ν s (ζ, ζ'))).1 = radN h (‖mid h s.1 s.2‖ ^ 2) e ∧
        e ≤ -(3 / 4 * ‖mid h s.1 s.2‖) ∧ (Mod θ d (dirK h σ d κ s.1 s.2 ζ : E) n' ζ' →
          (obs (step h σ d κ ν s (ζ, ζ'))).2 ≤ √(obs (step h σ d κ ν s (ζ, ζ'))).1 / 10) := by
  have d0 : 0 < d := by linarith
  have θ1 : θ ≤ 1 / 20 := by nlinarith
  obtain ⟨n, hn, hun, H⟩ := step_planar (ν := ν) h0 hσ d0 (by linarith : 0 < κ) hE s
  refine ⟨n, hn, fun ζ => ?_⟩
  obtain ⟨n', hn', hun', H'⟩ := H ζ
  refine ⟨n', hn', fun ζ' hρ hh hmod => ?_⟩
  obtain ⟨he, hz1, hee, q₁, q0, hq1, hz2⟩ := H' ζ'
  obtain ⟨z, hzd⟩ : ∃ z, z = obs (step h σ d κ ν s (ζ, ζ')) := ⟨_, rfl⟩
  rw [← hzd] at hz1 hq1 hz2 ⊢
  have hmid := norm_mid_sq h s
  obtain ⟨m1, m2, m3⟩ := hmod
  rw [real_inner_comm] at m1 m2
  have sm : ∀ x : ℝ, |x| ≤ θ * d → |x / d| ≤ θ := fun x hx => by
    rw [abs_div, abs_of_pos d0, div_le_iff₀ d0]; exact hx
  have a1 := sm _ m1
  have a2 := sm _ m2
  have a3 := sm _ m3
  have sq2 : ∀ x : ℝ, |x| ≤ θ → x ^ 2 ≤ 1 / 400 := fun x hx => by
    rw [← sq_abs]; nlinarith [abs_nonneg x]
  have e1 : (‖ζ‖ ^ 2 - ⟪ζ, (s.2 : E)⟫ ^ 2 - ⟪ζ, n⟫ ^ 2) / d ^ 2 =
      1 + Yn d ζ / d - (⟪ζ, (s.2 : E)⟫ / d) ^ 2 - (⟪ζ, n⟫ / d) ^ 2 := by
    unfold Yn; field_simp; ring
  have b1 := sq2 _ a1
  have b2 := sq2 _ a2
  have b3 := abs_le.mp a3
  have τ1 : 1 / 2 ≤ (‖ζ‖ ^ 2 - ⟪ζ, (s.2 : E)⟫ ^ 2 - ⟪ζ, n⟫ ^ 2) / d ^ 2 := by rw [e1]; linarith
  have τ2 : (‖ζ‖ ^ 2 - ⟪ζ, (s.2 : E)⟫ ^ 2 - ⟪ζ, n⟫ ^ 2) / d ^ 2 ≤ 2 := by
    rw [e1]; linarith [sq_nonneg (⟪ζ, (s.2 : E)⟫ / d), sq_nonneg (⟪ζ, n⟫ / d)]
  have hee := hee (by linarith)
  have hm : 0 ≤ (obs s).1 - (obs s).2 ^ 2 := sub_nonneg.mpr (obs_le s)
  have hk := K ‖mid h s.1 s.2‖ (pp h (obs s).2) √((obs s).1 - (obs s).2 ^ 2) _ _ _ κ hρ
    (by rw [hmid, sq_sqrt hm, ← rr_sub h]; ring) (a1.trans (by linarith)) (a2.trans (by linarith))
    τ1 τ2 hκ
  rw [← hee] at hk
  refine ⟨_, by rw [radN, hmid]; exact hz1, hk, fun hmod' => ?_⟩
  obtain ⟨m1', m2', -⟩ := hmod'
  rw [real_inner_comm] at m1' m2'
  have ν1 : ν * d ≤ T + 1 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have := (abs_le.mp hνT).2
    nlinarith
  have sm' : ∀ w : E, |⟪ζ', w⟫| ≤ θ * d → |⟪ν • ζ', w⟫| ≤ 1 / 20 := by
    intro w hw
    rw [inner_smul_left, conj_trivial, abs_mul, abs_of_nonneg hν]
    calc ν * |⟪ζ', w⟫| ≤ ν * (θ * d) := by gcongr
      _ = ν * d * θ := by ring
      _ ≤ (T + 1) * θ := by gcongr
      _ ≤ _ := hθ
  have c1 := abs_le.mp (sm' _ m1')
  have c2 := abs_le.mp (sm' _ m2')
  rw [hz2 (by linarith [c1.1]), refr]
  have hτ' := rest_nonneg (ζ := ν • ζ') (unit_dir _) hn' hun'
  have qs : q₁ ≤ √z.1 := le_sqrt_of_sq_le hq1
  have dn : 1 / 2 ≤ √((1 + ⟪ν • ζ', (dirK h σ d κ s.1 s.2 ζ : E)⟫) ^ 2 + ⟪ν • ζ', n'⟫ ^ 2 +
      (‖ν • ζ'‖ ^ 2 - ⟪ν • ζ', (dirK h σ d κ s.1 s.2 ζ : E)⟫ ^ 2 - ⟪ν • ζ', n'⟫ ^ 2)) := by
    refine le_sqrt_of_sq_le ?_
    nlinarith [sq_nonneg ⟪ν • ζ', n'⟫]
  rw [div_le_iff₀ (by linarith)]
  have t1 : (1 + ⟪ν • ζ', (dirK h σ d κ s.1 s.2 ζ : E)⟫) *
      (⟪mid h s.1 s.2, (dirK h σ d κ s.1 s.2 ζ : E)⟫ + h / 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have t2 : ⟪ν • ζ', n'⟫ * q₁ ≤ 1 / 20 * √z.1 := by nlinarith
  have t3 := mul_le_mul_of_nonneg_left dn (by positivity : 0 ≤ √z.1 / 10)
  linarith

end RTS.StepNoise
