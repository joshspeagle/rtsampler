import RTS.Langevin.SquareTimes.FourObservables
import RTS.Langevin.SquareTimes.NoiseTwoCoordinates

/-!
# A frame for the state, the direction and the noise (paper: `thm:observable-times`(i), minorization)

For a state `(X, u)` with bounded observables and a unit vector `e` there are unit vectors `n` and `f`, orthogonal to each other and to `u`,
with `X = (X·u) u + w n` and `e = (e·u) u + (e·n) n + r f`, where `e·n` and `r - 1` are of order `1/√D` (`frame`). The noise with new
coordinates along `n` and `f` has explicit products with these vectors (`comb_u`, `comb_n`, `comb_f`, `comb_sq`).
-/

open MeasureTheory Measure Real ProbabilityTheory Metric
open scoped RealInnerProductSpace ENNReal

namespace RTS.ObsFrame

open Sampler NoisyStep StepNoise StepMoments ObsState ObsNoise

/-- A continuous function is bounded on a box. -/
theorem bdd {m : ℕ} {F : Type*} [SeminormedAddCommGroup F] {g : (Fin m → ℝ) → F} (hg : Continuous g) (M : ℝ) :
    ∃ K, 0 < K ∧ ∀ x : Fin m → ℝ, (∀ i, |x i| ≤ M) → ‖g x‖ ≤ K := by
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : Fin m → ℝ) |M|).exists_bound_of_continuousOn hg.continuousOn
  refine ⟨|K| + 1, by positivity, fun x hx => ?_⟩
  have : x ∈ closedBall (0 : Fin m → ℝ) |M| := by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (abs_nonneg M)]
    exact fun i => (hx i).trans (le_abs_self M)
  exact (hK x this).trans ((le_abs_self K).trans (by linarith))

section one

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The bounds that come from a bounded observable. -/
theorem yy_bound {d R C : ℝ} (hd : 0 < d) {e : E} {s : E × Dir E} (h : ‖yy d R e s‖ ≤ C) :
    |d * ⟪s.1, (s.2 : E)⟫| ≤ C ∧ |d * ⟪e, (s.2 : E)⟫| ≤ C ∧ |d * (‖s.1‖ ^ 2 - R)| ≤ 2 * C ∧ |d * ⟪e, s.1⟫| ≤ C := by
  rw [yy, Prod.norm_def, max_le_iff, Prod.norm_def, max_le_iff, Prod.norm_def, max_le_iff] at h
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  simp only [Real.norm_eq_abs] at h1 h2 h3 h4
  refine ⟨h1, h2, ?_, h4⟩
  rw [abs_div, abs_two] at h3
  linarith

/-- **The frame.** -/
structure Fr (d K : ℝ) (e : E) (s : E × Dir E) (n f : E) (w r : ℝ) : Prop where
  hn : ‖n‖ = 1
  hf : ‖f‖ = 1
  nf : ⟪n, f⟫ = 0
  un : ⟪(s.2 : E), n⟫ = 0
  uf : ⟪(s.2 : E), f⟫ = 0
  hX : s.1 = ⟪s.1, (s.2 : E)⟫ • (s.2 : E) + w • n
  hw : w = √(‖s.1‖ ^ 2 - ⟪s.1, (s.2 : E)⟫ ^ 2)
  he : e = ⟪e, (s.2 : E)⟫ • (s.2 : E) + ⟪e, n⟫ • n + r • f
  wK : |w| ≤ K
  eK : |d * ⟪e, n⟫| ≤ K
  rK : |d * (r - 1)| ≤ K

set_option maxHeartbeats 1000000 in
theorem frame {R : ℝ} (hR : 0 < R) (C : ℝ) : ∃ K D₀ : ℝ, 0 ≤ K ∧ 1 ≤ D₀ ∧ ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E], 2 ≤ Module.finrank ℝ E → ∀ d : ℝ, D₀ ≤ d → ∀ e : E, ‖e‖ = 1 → ∀ s : E × Dir E, ‖yy d R e s‖ ≤ C →
      ∃ n f : E, ∃ w r : ℝ, Fr d K e s n f w r := by
  obtain ⟨C', hC'⟩ : ∃ C', C' = |C| := ⟨_, rfl⟩
  have C0 : 0 ≤ C' := by rw [hC']; exact abs_nonneg C
  obtain ⟨w₀, hw₀⟩ : ∃ w₀, w₀ = √(R / 2) := ⟨_, rfl⟩
  have w00 : 0 < w₀ := by rw [hw₀]; positivity
  have w0s : w₀ ^ 2 = R / 2 := by rw [hw₀, sq_sqrt (by positivity)]
  obtain ⟨k, hk⟩ : ∃ k, k = (C' + C' ^ 2) / w₀ := ⟨_, rfl⟩
  have k0 : 0 ≤ k := by rw [hk]; positivity
  refine ⟨(R + 2 * C' + 1) + k + (C' ^ 2 + k ^ 2), 1 + 2 * (2 * C' + C' ^ 2) / R + 2 * (C' ^ 2 + k ^ 2), by positivity,
    by have : 0 ≤ 2 * (2 * C' + C' ^ 2) / R := by positivity
       nlinarith [sq_nonneg C', sq_nonneg k], ?_⟩
  intro E _ _ _ hE d hd e he s hs
  have q1 : 0 ≤ 2 * (2 * C' + C' ^ 2) / R := by positivity
  have q2 : 0 ≤ C' ^ 2 + k ^ 2 := by positivity
  have d1 : 1 ≤ d := by linarith
  have d0 : 0 < d := by linarith
  obtain ⟨X, u⟩ := s
  obtain ⟨b1, b2, b3, b4⟩ := yy_bound d0 (hs.trans ((le_abs_self C).trans hC'.symm.le))
  simp only at b1 b2 b3 b4
  have hu : ‖(u : E)‖ = 1 := norm_dir u
  obtain ⟨P, hP⟩ : ∃ P, P = ⟪X, (u : E)⟫ := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = ⟪e, (u : E)⟫ := ⟨_, rfl⟩
  obtain ⟨n, hn, un, hX⟩ := exists_normal hE X u
  obtain ⟨w, hw⟩ : ∃ w, w = √(‖X‖ ^ 2 - ⟪X, (u : E)⟫ ^ 2) := ⟨_, rfl⟩
  have w1 : 0 ≤ w := by rw [hw]; exact sqrt_nonneg _
  rw [← hw] at hX
  rw [← hP] at b1 hX hw
  rw [← hB] at b2
  have bP : |P| ≤ C' / d := by rw [le_div_iff₀ d0]; rwa [abs_mul, abs_of_pos d0, mul_comm] at b1
  have bB : |B| ≤ C' / d := by rw [le_div_iff₀ d0]; rwa [abs_mul, abs_of_pos d0, mul_comm] at b2
  have bA : |⟪e, X⟫| ≤ C' / d := by rw [le_div_iff₀ d0]; rwa [abs_mul, abs_of_pos d0, mul_comm] at b4
  have bR : |‖X‖ ^ 2 - R| ≤ 2 * C' / d := by rw [le_div_iff₀ d0]; rwa [abs_mul, abs_of_pos d0, mul_comm] at b3
  have cd : C' / d ≤ C' := div_le_self C0 d1
  have P2 : P ^ 2 ≤ C' ^ 2 / d := by
    rw [← sq_abs]
    calc |P| ^ 2 ≤ (C' / d) * (C' / d) := by rw [sq]; exact mul_le_mul bP bP (abs_nonneg _) (by positivity)
      _ ≤ (C' / d) * C' := mul_le_mul_of_nonneg_left cd (by positivity)
      _ = _ := by ring
  -- the length of the part of `X` that is orthogonal to `u`
  have small : (2 * C' + C' ^ 2) / d ≤ R / 2 := by
    rw [div_le_iff₀ d0]
    have : 2 * (2 * C' + C' ^ 2) / R ≤ d := by linarith
    rw [div_le_iff₀ hR] at this; linarith
  have split3 : (2 * C' + C' ^ 2) / d = 2 * C' / d + C' ^ 2 / d := by ring
  have ws : R / 2 ≤ ‖X‖ ^ 2 - P ^ 2 := by have := abs_le.mp bR; linarith
  have w2 : w ^ 2 = ‖X‖ ^ 2 - P ^ 2 := by rw [hw, sq_sqrt (by linarith)]
  have w3 : w₀ ≤ w := by rw [hw, hw₀]; exact sqrt_le_sqrt ws
  have w4 : w ≤ R + 2 * C' + 1 := by
    have t1 : 2 * C' / d ≤ 2 * C' := div_le_self (by positivity) d1
    have t2 : w ^ 2 ≤ R + 2 * C' := by have := abs_le.mp bR; nlinarith [sq_nonneg P]
    nlinarith [sq_nonneg (w - 1)]
  -- the product of `e` and `n`
  have en : ⟪e, X⟫ = P * B + w * ⟪e, n⟫ := by
    conv_lhs => rw [hX]
    rw [inner_add_right, inner_smul_right, inner_smul_right, ← hB]
  have e1 : |⟪e, n⟫| ≤ k / d := by
    have t : w * |⟪e, n⟫| ≤ (C' + C' ^ 2) / d := by
      rw [← abs_of_nonneg w1, ← abs_mul, show w * ⟪e, n⟫ = ⟪e, X⟫ - P * B by linarith]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul]
      have : |P| * |B| ≤ C' / d * C' := mul_le_mul bP (bB.trans cd) (abs_nonneg _) (by positivity)
      calc _ ≤ C' / d + C' / d * C' := add_le_add bA this
        _ = _ := by ring
    have t2 : w₀ * |⟪e, n⟫| ≤ (C' + C' ^ 2) / d := (mul_le_mul_of_nonneg_right w3 (abs_nonneg _)).trans t
    rw [hk, div_div, mul_comm w₀ d, ← div_div, le_div_iff₀ w00, mul_comm]; exact t2
  -- the rest of `e`
  obtain ⟨g, hg⟩ : ∃ g, g = e - B • (u : E) - ⟪e, n⟫ • n := ⟨_, rfl⟩
  have uu : ⟪(u : E), (u : E)⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have nn : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  have nu : ⟪n, (u : E)⟫ = 0 := by rw [real_inner_comm]; exact un
  have ug : ⟪(u : E), g⟫ = 0 := by
    rw [hg, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right, uu, un, real_inner_comm, ← hB]; ring
  have ng : ⟪n, g⟫ = 0 := by
    rw [hg, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right, nn, nu, real_inner_comm n e]; ring
  have gs : ‖g‖ ^ 2 = 1 - B ^ 2 - ⟪e, n⟫ ^ 2 := by
    have : e = B • (u : E) + ⟪e, n⟫ • n + g := by rw [hg]; abel
    have t := congrArg (fun x : E => ⟪x, x⟫) this
    simp only [real_inner_self_eq_norm_sq, he] at t
    rw [← real_inner_self_eq_norm_sq (B • (u : E) + ⟪e, n⟫ • n + g)] at t
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, uu, nn, un, nu, ug, ng,
      real_inner_comm (u : E) g, real_inner_comm n g, real_inner_self_eq_norm_sq g] at t
    linarith
  have sm : B ^ 2 + ⟪e, n⟫ ^ 2 ≤ (C' ^ 2 + k ^ 2) / d := by
    have a1 : B ^ 2 ≤ C' ^ 2 / d := by
      rw [← sq_abs]
      calc |B| ^ 2 ≤ (C' / d) * (C' / d) := by rw [sq]; exact mul_le_mul bB bB (abs_nonneg _) (by positivity)
        _ ≤ (C' / d) * C' := mul_le_mul_of_nonneg_left cd (by positivity)
        _ = _ := by ring
    have a2 : ⟪e, n⟫ ^ 2 ≤ k ^ 2 / d := by
      rw [← sq_abs]
      calc |⟪e, n⟫| ^ 2 ≤ (k / d) * (k / d) := by rw [sq]; exact mul_le_mul e1 e1 (abs_nonneg _) (by positivity)
        _ ≤ (k / d) * k := mul_le_mul_of_nonneg_left (div_le_self k0 d1) (by positivity)
        _ = _ := by ring
    rw [add_div]; exact add_le_add a1 a2
  have half : (C' ^ 2 + k ^ 2) / d ≤ 1 / 2 := by rw [div_le_iff₀ d0]; linarith
  have g0 : 0 < ‖g‖ := by
    refine norm_pos_iff.mpr fun h => ?_
    rw [h, norm_zero] at gs; norm_num at gs; linarith
  have r1 : |‖g‖ - 1| ≤ (C' ^ 2 + k ^ 2) / d := by
    have : (1 - ‖g‖) * (1 + ‖g‖) = B ^ 2 + ⟪e, n⟫ ^ 2 := by linear_combination -gs
    have p : 0 ≤ 1 - ‖g‖ := by
      by_contra hc
      push Not at hc
      have := mul_neg_of_neg_of_pos hc (by linarith : 0 < 1 + ‖g‖)
      linarith [sq_nonneg B, sq_nonneg ⟪e, n⟫]
    rw [abs_sub_comm, abs_of_nonneg p]
    have q : 1 - ‖g‖ ≤ (1 - ‖g‖) * (1 + ‖g‖) := le_mul_of_one_le_right p (by linarith)
    linarith
  refine ⟨n, ‖g‖⁻¹ • g, w, ‖g‖, hn, ?_, ?_, un, ?_, by simpa [← hP] using hX, by simpa [← hP] using hw, ?_, ?_, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ g0.ne']
  · rw [inner_smul_right, ng, mul_zero]
  · change ⟪(u : E), _⟫ = 0
    rw [inner_smul_right, ug, mul_zero]
  · change e = ⟪e, (u : E)⟫ • (u : E) + _ + _
    rw [smul_smul, mul_inv_cancel₀ g0.ne', one_smul, ← hB, hg]; abel
  · rw [abs_of_nonneg w1]; linarith
  · rw [abs_mul, abs_of_pos d0]
    calc d * |⟪e, n⟫| ≤ d * (k / d) := mul_le_mul_of_nonneg_left e1 d0.le
      _ = k := by field_simp
      _ ≤ _ := by linarith
  · rw [abs_mul, abs_of_pos d0]
    calc d * |‖g‖ - 1| ≤ d * ((C' ^ 2 + k ^ 2) / d) := mul_le_mul_of_nonneg_left r1 d0.le
      _ = C' ^ 2 + k ^ 2 := by field_simp
      _ ≤ _ := by linarith

variable {d K c₁ c₂ : ℝ} {e : E} {s : E × Dir E} {n f : E} {w r : ℝ}

theorem Fr.nn (F : Fr d K e s n f w r) : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, F.hn, one_pow]
theorem Fr.ff (F : Fr d K e s n f w r) : ⟪f, f⟫ = 1 := by rw [real_inner_self_eq_norm_sq, F.hf, one_pow]
theorem Fr.fn (F : Fr d K e s n f w r) : ⟪f, n⟫ = 0 := by rw [real_inner_comm]; exact F.nf

theorem comb_u (F : Fr d K e s n f w r) (ζ : E) (z : ℝ × ℝ) : ⟪(s.2 : E), comb n f c₁ c₂ ζ z⟫ = ⟪(s.2 : E), ζ⟫ := by
  simp only [comb, inner_add_right, inner_sub_right, inner_smul_right, F.un, F.uf]; ring

theorem comb_n (F : Fr d K e s n f w r) (ζ : E) (z : ℝ × ℝ) : ⟪n, comb n f c₁ c₂ ζ z⟫ = z.1 / c₁ := by
  simp only [comb, inner_add_right, inner_sub_right, inner_smul_right, F.nn, F.nf]; ring

theorem comb_f (F : Fr d K e s n f w r) (ζ : E) (z : ℝ × ℝ) : ⟪f, comb n f c₁ c₂ ζ z⟫ = z.2 / c₂ := by
  simp only [comb, inner_add_right, inner_sub_right, inner_smul_right, F.ff, F.fn]; ring

theorem comb_sq (F : Fr d K e s n f w r) (ζ : E) (z : ℝ × ℝ) :
    ‖comb n f c₁ c₂ ζ z‖ ^ 2 = ‖ζ‖ ^ 2 - ⟪n, ζ⟫ ^ 2 - ⟪f, ζ⟫ ^ 2 + (z.1 / c₁) ^ 2 + (z.2 / c₂) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [comb, inner_add_left, inner_sub_left, inner_add_right, inner_sub_right, real_inner_smul_left, real_inner_smul_right, F.nn, F.ff,
    F.fn, F.nf, real_inner_comm n ζ, real_inner_comm f ζ]
  ring

theorem comb_e (F : Fr d K e s n f w r) (ζ : E) (z : ℝ × ℝ) :
    ⟪e, comb n f c₁ c₂ ζ z⟫ = ⟪e, (s.2 : E)⟫ * ⟪(s.2 : E), ζ⟫ + ⟪e, n⟫ * (z.1 / c₁) + r * (z.2 / c₂) := by
  conv_lhs => rw [F.he]
  rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, comb_u F, comb_n F, comb_f F]

theorem comb_X (F : Fr d K e s n f w r) (ζ : E) (z : ℝ × ℝ) :
    ⟪s.1, comb n f c₁ c₂ ζ z⟫ = ⟪s.1, (s.2 : E)⟫ * ⟪(s.2 : E), ζ⟫ + w * (z.1 / c₁) := by
  conv_lhs => rw [F.hX]
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, comb_u F, comb_n F]

end one

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The event that some variables with an exponential moment are bounded has probability at least `1/2`. -/
theorem good {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (J : Finset ι) {X : ι → Ω → ℝ}
    (mX : ∀ i, Measurable (X i)) {A t : ℝ} (H : ∀ i ∈ J, ∫⁻ ω, ENNReal.ofReal (rexp |X i ω|) ∂P ≤ ENNReal.ofReal A)
    (ht : (J.card : ℝ) * (A * rexp (-t)) ≤ 1 / 2) : ENNReal.ofReal (1 / 2) ≤ P {ω | ∀ i ∈ J, |X i ω| ≤ t} := by
  have mG : MeasurableSet {ω | ∀ i ∈ J, |X i ω| ≤ t} := by
    have : {ω | ∀ i ∈ J, |X i ω| ≤ t} = ⋂ i ∈ J, {ω | |X i ω| ≤ t} := by ext ω; simp
    rw [this]
    exact Finset.measurableSet_biInter _ fun i _ => measurableSet_le (mX i).abs measurable_const
  have b : P {ω | ∀ i ∈ J, |X i ω| ≤ t}ᶜ ≤ ENNReal.ofReal (1 / 2) := by
    have c : {ω | ∀ i ∈ J, |X i ω| ≤ t}ᶜ ⊆ ⋃ i ∈ J, {ω | ¬ |X i ω| ≤ t} := fun ω hω => by
      simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_forall] at hω
      obtain ⟨i, hi, h⟩ := hω
      exact Set.mem_iUnion₂.mpr ⟨i, hi, h⟩
    refine (measure_mono c).trans ((measure_biUnion_finset_le _ _).trans ?_)
    refine (Finset.sum_le_sum fun i hi => CoordStep.tail (mX i) (H i hi)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal ht
  have s := prob_add_prob_compl (μ := P) mG
  have two : ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) = 1 := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  by_contra hc
  push Not at hc
  have := ENNReal.add_lt_add_of_lt_of_le (measure_ne_top P _) hc b
  rw [s, two] at this
  exact lt_irrefl _ this

/-- The constant of the exponential moments. -/
noncomputable def Ae : ℝ := 2 * rexp (4 * 1)

/-- The bound for the noise. -/
theorem t_ok {k : ℕ} (hk : k ≤ 8) : (k : ℝ) * (Ae * rexp (-36)) ≤ 1 / 2 := by
  have e1 : Ae * rexp (-36) = 2 * rexp (-32) := by rw [Ae, mul_assoc, ← Real.exp_add]; norm_num
  have e2 : rexp (-32) ≤ 1 / 33 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (32 : ℝ)])
  have hk' : (k : ℝ) ≤ 8 := by exact_mod_cast hk
  rw [e1]
  have := Real.exp_pos (-32)
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

end RTS.ObsFrame
