import RTS.Concentration.FullRefreshes.CycleFollowsLimit

/-!
# Second moments of the coordinates under full refreshes (paper: `ass:C`(ii) with full refreshes, `ass:F`)

The endpoint of a trajectory of `K ≥ 1` steps depends on its start through the first entry `a_K` of the `K`-th power of the step
matrix, and `|a_K| < 1`. The second moment of an endpoint coordinate therefore satisfies `I ≤ q I + C` with `q < 1` and constants
that do not depend on the dimension, the direction or the noise matrix.
-/

open MeasureTheory Measure Real ProbabilityTheory Matrix
open scoped RealInnerProductSpace ENNReal

set_option linter.unusedSectionVars false

namespace RTS.CoordRefreshMoment

open Sampler NoisyStep StepMoments StepDrift CoordNoise CoordPath CoordDrift CoordConcentration LimitLinear CoordStable CoordStep
  CoordMoment CoordChain CoordCycleChain CoordRefreshEntry CoordRefreshStep

section regroup

variable {A : Type} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A] {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- An integral over one trajectory, for each value of the control. -/
theorem cyc_int [Nontrivial E] (Λ : Measure A) [IsProbabilityMeasure Λ] (μ : Measure E) [IsProbabilityMeasure μ]
    {F : A → (E × Dir E) × (ℕ → E × E) → ℝ≥0∞} (hF : ∀ i, Measurable (F i)) :
    ∫⁻ p, F p.2.1 ((p.1, p.2.2.1), p.2.2.2) ∂μ.prod (cycN Λ E) = ∫⁻ i, ∫⁻ q, F i q ∂(μ.prod (unif E)).prod (seqL (NL E)) ∂Λ := by
  have m : Measurable fun q : A × ((E × Dir E) × (ℕ → E × E)) => F q.1 q.2 := measurable_from_prod_countable_right hF
  have g := regroup μ Λ (unif E) (seqL (NL E))
  have m2 : Measurable fun p : E × (A × (Dir E × (ℕ → E × E))) => (p.2.1, ((p.1, p.2.2.1), p.2.2.2)) := by fun_prop
  have e := lintegral_map (μ := μ.prod (cycN Λ E)) m m2
  rw [cycN, g] at e
  rw [cycN, ← lintegral_prod _ m.aemeasurable, e]

end regroup

/-- The square of one coordinate of a uniform direction. -/
theorem fresh_sq {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E]
    [Nontrivial E] {d : ℝ} (hd : 0 < d) (hD : d ^ 2 = Module.finrank ℝ E) {e : E} (he : ‖e‖ = 1) :
    ∫⁻ u, ENNReal.ofReal ((d * ⟪e, (u : E)⟫) ^ 2) ∂unif E ≤ ENNReal.ofReal √(RadiusCos.mN 2) := by
  have h := RadiusCos.cos_abs e 2 hd hD
  have e1 : ∀ u : Dir E, ENNReal.ofReal ((d * ⟪e, (u : E)⟫) ^ 2) = ENNReal.ofReal (d ^ 2) * ENNReal.ofReal
    (|⟪(u : E), e⟫| ^ 2) := fun u => by
    rw [← ENNReal.ofReal_mul (by positivity), sq_abs, real_inner_comm, mul_pow]
  simp only [e1]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right h _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity), he]
  congr 1
  field_simp

theorem sq_split {x y θ : ℝ} (hθ : 0 < θ) : (x + y) ^ 2 ≤ (1 + θ) * x ^ 2 + (1 + 1 / θ) * y ^ 2 := by
  rw [← sub_nonneg, show (1 + θ) * x ^ 2 + (1 + 1 / θ) * y ^ 2 - (x + y) ^ 2 = (θ * x - y) ^ 2 / θ by field_simp; ring]
  positivity

/-- The endpoint of a trajectory of the limit chain, plus the error of the coordinate. -/
theorem end_sq {h σ R d κ θ : ℝ} (hθ : 0 < θ) {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {K : E →L[ℝ] E} {e : E} (p : (E × Dir E) × (ℕ → E × E)) (n : ℕ) :
    (d * ⟪e, (run (stepK h σ d κ 0 K) p.1 p.2 n).1⟫) ^ 2 ≤ (1 + θ) * ((M h σ 0 R ^ n) 0 0) ^ 2 * (d * ⟪e, p.1.1⟫) ^ 2 +
      3 * (1 + 1 / θ) * (((M h σ 0 R ^ n) 0 1) ^ 2 * (d * ⟪e, (p.1.2 : E)⟫) ^ 2 + (‖lc h σ R K e (fun _ => 0) p n‖ ^ 2 +
        ‖co d e (run (stepK h σ d κ 0 K) p.1 p.2 n) - lc h σ R K e (co d e) p n‖ ^ 2)) := by
  obtain ⟨s, hs⟩ : ∃ s, s = run (stepK h σ d κ 0 K) p.1 p.2 n := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f, f = co d e s - lc h σ R K e (co d e) p n := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = lc h σ R K e (fun _ => 0) p n := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = M h σ 0 R ^ n := ⟨_, rfl⟩
  rw [← hs, ← hf, ← hw, ← hX]
  have l1 : lc h σ R K e (co d e) p n = X *ᵥ co d e p.1 + w := by
    have := run_nx_sub (h := h) (σ := σ) (T := 0) (R := R) (s := 1) (co d e p.1) 0 (fun m => inp K e (p.2 m)) n
    rw [sub_zero] at this
    rw [hw, hX, ← this, lc, lc]; abel
  have l2 : d * ⟪e, s.1⟫ = X 0 0 * (d * ⟪e, p.1.1⟫) + (X 0 1 * (d * ⟪e, (p.1.2 : E)⟫) + (w 0 + f 0)) := by
    have a : co d e s = X *ᵥ co d e p.1 + w + f := by rw [hf, ← l1]; abel
    have b := congrFun a 0
    simp only [co, Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at b
    rw [b]; ring
  rw [l2]
  refine (sq_split hθ).trans ?_
  have a1 : w 0 ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [← sq_abs (w 0)]; exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm w 0) 2
  have a2 : f 0 ^ 2 ≤ ‖f‖ ^ 2 := by
    rw [← sq_abs (f 0)]; exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm f 0) 2
  obtain ⟨y, hy⟩ : ∃ y, y = X 0 1 * (d * ⟪e, (p.1.2 : E)⟫) := ⟨_, rfl⟩
  have hy2 : X 0 1 ^ 2 * (d * ⟪e, (p.1.2 : E)⟫) ^ 2 = y ^ 2 := by rw [hy]; ring
  have hx2 : (1 + θ) * X 0 0 ^ 2 * (d * ⟪e, p.1.1⟫) ^ 2 = (1 + θ) * (X 0 0 * (d * ⟪e, p.1.1⟫)) ^ 2 := by ring
  rw [← hy, hy2, hx2]
  have a3 : (y + (w 0 + f 0)) ^ 2 ≤ 3 * (y ^ 2 + (‖w‖ ^ 2 + ‖f‖ ^ 2)) := by
    nlinarith [sq_nonneg (y - w 0), sq_nonneg (y - f 0), sq_nonneg (w 0 - f 0)]
  have t : 0 ≤ 1 + 1 / θ := by positivity
  have a4 := mul_le_mul_of_nonneg_left a3 t
  linarith

set_option maxHeartbeats 800000 in
/-- **Second moments of the endpoint coordinates** are bounded uniformly in the dimension, the direction, the noise matrix and
the law of the control. -/
theorem endpoint_moment {h σ R : ℝ} (h0 : 0 < h) (hσ : 0 < σ) (hR : 0 < R) (fix : Fl h σ 0 (R, 0) = (R, 0)) {A : Type}
    [Fintype A]
    [Nonempty A] {k : A → ℕ} (hk : ∀ i, k i ≠ 0) {J : ℕ} (hJ : ∀ i, k i ≤ J) (c : ℝ) {B C₆ : ℝ} (B0 : 0 ≤ B) (C60 : 0 ≤ C₆) :
    ∃ B₂, 0 ≤ B₂ ∧ ∃ D₀, ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E] (d κ : ℝ) (K : E →L[ℝ] E), Par E h σ 0 d κ 0 → Nrm K c → D₀ ≤ d →
      ∀ [MeasurableSpace A] [MeasurableSingletonClass A] (Λ : Measure A) [IsProbabilityMeasure Λ] (μ : Measure E)
        [IsProbabilityMeasure μ], Stat (cycK h σ d κ K k) (cycN Λ E) μ → Near h σ R B C₆ d κ K J (μ.prod (unif E)) →
        ∀ e : E, ‖e‖ = 1 → ∫⁻ X, ENNReal.ofReal ((d * ⟪e, X⟫) ^ 2) ∂μ ≤ ENNReal.ofReal B₂ := by
  obtain ⟨a, ha⟩ : ∃ a : A → ℝ, a = fun i => (M h σ 0 R ^ k i) 0 0 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : A → ℝ, b = fun i => (M h σ 0 R ^ k i) 0 1 := ⟨_, rfl⟩
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun i => a i ^ 2
  obtain ⟨q₀, hq₀⟩ : ∃ q₀, q₀ = a i₀ ^ 2 := ⟨_, rfl⟩
  have q00 : 0 ≤ q₀ := by rw [hq₀]; positivity
  have q01 : q₀ < 1 := by rw [hq₀, ha]; exact entry_lt h0 hR hσ le_rfl fix (hk i₀)
  obtain ⟨Sb, hSb⟩ : ∃ Sb, Sb = ∑ i, b i ^ 2 := ⟨_, rfl⟩
  have Sb0 : 0 ≤ Sb := by rw [hSb]; positivity
  have bS : ∀ i, b i ^ 2 ≤ Sb := fun i => by
    rw [hSb]; exact Finset.single_le_sum (f := fun i => b i ^ 2) (fun i _ => by positivity) (Finset.mem_univ i)
  choose Cw Cw0 HW using fun i => lc_moment h σ R c (k i)
  obtain ⟨Sw, hSw⟩ : ∃ Sw, Sw = ∑ i, Cw i := ⟨_, rfl⟩
  have Sw0 : 0 ≤ Sw := by rw [hSw]; exact Finset.sum_nonneg fun i _ => Cw0 i
  have wS : ∀ i, Cw i ≤ Sw := fun i => by rw [hSw]; exact Finset.single_le_sum (f := Cw) (fun i _ => Cw0 i) (Finset.mem_univ i)
  obtain ⟨V₀, hV₀⟩ : ∃ V₀, V₀ = √(RadiusCos.mN 2) := ⟨_, rfl⟩
  have V00 : 0 ≤ V₀ := by rw [hV₀]; positivity
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = (1 - q₀) / 2 := ⟨_, rfl⟩
  have θ0 : 0 < θ := by rw [hθ]; linarith
  obtain ⟨T, hT⟩ : ∃ T, T = 3 * (1 + 1 / θ) := ⟨_, rfl⟩
  have T0 : 0 < T := by rw [hT]; positivity
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = (1 - q₀) / (4 * T) := ⟨_, rfl⟩
  have δ0 : 0 < δ := by rw [hδ]; exact div_pos (by linarith) (by positivity)
  have Tδ : T * δ = (1 - q₀) / 4 := by rw [hδ]; field_simp
  choose D HD using fun i => compare h0 hσ hR c B0 C60 (k i) δ δ0
  obtain ⟨q, hq⟩ : ∃ q, q = (3 + q₀) / 4 := ⟨_, rfl⟩
  obtain ⟨b₀, hb₀⟩ : ∃ b₀, b₀ = T * (Sb * V₀ + (Sw + δ * (1 + V₀))) := ⟨_, rfl⟩
  have b00 : 0 ≤ b₀ := by rw [hb₀]; positivity
  refine ⟨b₀ / (1 - q), div_nonneg b00 (by rw [hq]; linarith), ∑ i, |D i|, ?_⟩
  intro E _ _ _ _ _ d κ K P hK hd _ _ Λ _ μ _ hμ hN e he
  have nt : Nontrivial E := Module.finrank_pos_iff.mp (lt_of_lt_of_le (by norm_num) P.h16)
  have d0 : 0 < d := by linarith [P.d4]
  have mX : Measurable fun X : E => ENNReal.ofReal ((d * ⟪e, X⟫) ^ 2) := by fun_prop
  obtain ⟨I, hI⟩ : ∃ I, I = ∫⁻ X, ENNReal.ofReal ((d * ⟪e, X⟫) ^ 2) ∂μ := ⟨_, rfl⟩
  rw [← hI]
  -- finiteness
  have If : I ≠ ∞ := by
    have m0 := hN.mom 0 (Nat.zero_le _)
    rw [Function.iterate_zero_apply, int_fstS μ (unif E) (f := fun X => ENNReal.ofReal ((1 + ‖X‖) ^ 4)) (by fun_prop)] at m0
    have : I ≤ ENNReal.ofReal (d ^ 2) * ENNReal.ofReal B := by
      rw [hI]
      refine le_trans (lintegral_mono (g := fun X : E => ENNReal.ofReal (d ^ 2) * ENNReal.ofReal ((1 + ‖X‖) ^ 4)) fun X => ?_) ?_
      · beta_reduce
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_pow]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have a1 := abs_real_inner_le_norm e X
        rw [he, one_mul] at a1
        have a2 : ⟪e, X⟫ ^ 2 ≤ ‖X‖ ^ 2 := by rw [← sq_abs ⟪e, X⟫]; exact pow_le_pow_left₀ (abs_nonneg _) a1 2
        have n0 := norm_nonneg X
        nlinarith [pow_nonneg n0 3, pow_nonneg n0 4]
      · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul_right m0 _
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) this
  -- the start of a trajectory
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = μ.prod (unif E) := ⟨_, rfl⟩
  have pρ : IsProbabilityMeasure ρ := by rw [hρ]; infer_instance
  have fr := fresh_sq d0 P.hD he
  rw [← hV₀] at fr
  have i1 : ∫⁻ s, ENNReal.ofReal ((d * ⟪e, s.1⟫) ^ 2) ∂ρ = I := by rw [hρ, hI]; exact int_fstS μ (unif E) mX
  have i2 : ∫⁻ s, ENNReal.ofReal ((d * ⟪e, (s.2 : E)⟫) ^ 2) ∂ρ ≤ ENNReal.ofReal V₀ := by
    have m2 : Measurable fun u : Dir E => ENNReal.ofReal ((d * ⟪e, (u : E)⟫) ^ 2) := by fun_prop
    rw [hρ, lintegral_prod (fun s : E × Dir E => ENNReal.ofReal ((d * ⟪e, (s.2 : E)⟫) ^ 2))
      (m2.comp measurable_snd).aemeasurable]
    exact sup_int fun X => fr
  have i3 : ∫⁻ s, ENNReal.ofReal (‖co d e s‖ ^ 2) ∂ρ ≤ I + ENNReal.ofReal V₀ := by
    have pt : ∀ s : E × Dir E, ENNReal.ofReal (‖co d e s‖ ^ 2) ≤ ENNReal.ofReal ((d * ⟪e, s.1⟫) ^ 2) +
        ENNReal.ofReal ((d * ⟪e, (s.2 : E)⟫) ^ 2) := fun s => by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), co, two_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      rcases max_choice |d * ⟪e, s.1⟫| |d * ⟪e, (s.2 : E)⟫| with h | h <;> rw [h, sq_abs]
      · exact le_add_of_nonneg_right (by positivity)
      · exact le_add_of_nonneg_left (by positivity)
    refine (lintegral_mono pt).trans ?_
    have m1 : Measurable fun s : E × Dir E => ENNReal.ofReal ((d * ⟪e, s.1⟫) ^ 2) := mX.comp measurable_fst
    rw [lintegral_add_left m1, i1]
    exact add_le_add_right i2 _
  -- one control
  have one : ∀ i, ∫⁻ p, ENNReal.ofReal ((d * ⟪e, (run (stepK h σ d κ 0 K) p.1 p.2 (k i)).1⟫) ^ 2) ∂ρ.prod (seqL (NL E)) ≤
      ENNReal.ofReal q * I + ENNReal.ofReal b₀ := fun i => by
    have Di : D i ≤ d := (le_abs_self _).trans ((Finset.single_le_sum (f := fun i => |D i|) (fun i _ => abs_nonneg _)
      (Finset.mem_univ i)).trans hd)
    have c1 := HD i E d κ K P hK Di ρ (by rw [hρ]; exact hN.le (hJ i)) e he
    have c2 := HW i E K hK ρ e he (fun _ => 0) measurable_const
    have c3 : ∫⁻ p, ENNReal.ofReal (‖lc h σ R K e (fun _ => 0) p (k i)‖ ^ 2) ∂ρ.prod (seqL (NL E)) ≤ ENNReal.ofReal Sw := by
      refine c2.trans ?_
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, ENNReal.ofReal_zero, lintegral_zero,
        add_zero, mul_one]
      exact ENNReal.ofReal_le_ofReal (wS i)
    have c4 := c1.trans (mul_le_mul_right (add_le_add_right i3 1) (ENNReal.ofReal δ))
    have pt : ∀ p : (E × Dir E) × (ℕ → E × E), ENNReal.ofReal ((d * ⟪e, (run (stepK h σ d κ 0 K) p.1 p.2 (k i)).1⟫) ^ 2) ≤
        ENNReal.ofReal ((1 + θ) * a i ^ 2) * ENNReal.ofReal ((d * ⟪e, p.1.1⟫) ^ 2) +
          ENNReal.ofReal T * (ENNReal.ofReal (b i ^ 2) * ENNReal.ofReal ((d * ⟪e, (p.1.2 : E)⟫) ^ 2) +
            (ENNReal.ofReal (‖lc h σ R K e (fun _ => 0) p (k i)‖ ^ 2) +
              ENNReal.ofReal (‖co d e (run (stepK h σ d κ 0 K) p.1 p.2 (k i)) - lc h σ R K e (co d e) p (k i)‖ ^ 2))) :=
                fun p => by
      have k1 := end_sq (h := h) (σ := σ) (R := R) (d := d) (κ := κ) (K := K) (e := e) θ0 p (k i)
      rw [← hT] at k1
      rw [← ENNReal.ofReal_mul (p := b i ^ 2) (by positivity),
        ← ENNReal.ofReal_add (p := ‖lc h σ R K e (fun _ => 0) p (k i)‖ ^ 2) (by positivity) (by positivity),
        ← ENNReal.ofReal_add (p := b i ^ 2 * (d * ⟪e, (p.1.2 : E)⟫) ^ 2) (by positivity) (by positivity),
        ← ENNReal.ofReal_mul (p := T) T0.le, ← ENNReal.ofReal_mul (p := (1 + θ) * a i ^ 2) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity), ha, hb]
      exact ENNReal.ofReal_le_ofReal k1
    refine (lintegral_mono pt).trans ?_
    have m1 : Measurable fun p : (E × Dir E) × (ℕ → E × E) => ENNReal.ofReal ((1 + θ) * a i ^ 2) * ENNReal.ofReal
      ((d * ⟪e, p.1.1⟫) ^ 2) := by
      fun_prop
    have m2 : Measurable fun p : (E × Dir E) × (ℕ → E × E) => ENNReal.ofReal (b i ^ 2) * ENNReal.ofReal
      ((d * ⟪e, (p.1.2 : E)⟫) ^ 2) := by
      fun_prop
    have m3 : Measurable fun p : (E × Dir E) × (ℕ → E × E) => ENNReal.ofReal (‖lc h σ R K e (fun _ => 0) p (k i)‖ ^ 2) :=
      ((measurable_lc measurable_const (k i)).norm.pow_const 2).ennreal_ofReal
    rw [lintegral_add_left m1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_add_left m2, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left m3,
      int_fstS ρ (seqL (NL E)) (f := fun s => ENNReal.ofReal ((d * ⟪e, s.1⟫) ^ 2)) (by fun_prop),
      int_fstS ρ (seqL (NL E)) (f := fun s => ENNReal.ofReal ((d * ⟪e, (s.2 : E)⟫) ^ 2)) (by fun_prop), i1]
    have qi : (1 + θ) * a i ^ 2 ≤ (1 + q₀) / 2 := by
      have : a i ^ 2 ≤ q₀ := by rw [hq₀]; exact hi₀ i
      have : (1 + θ) * a i ^ 2 ≤ (1 + θ) * q₀ := mul_le_mul_of_nonneg_left this (by positivity)
      rw [hθ] at this ⊢; nlinarith
    calc _ ≤ ENNReal.ofReal ((1 + q₀) / 2) * I + ENNReal.ofReal T * (ENNReal.ofReal Sb * ENNReal.ofReal V₀ +
          (ENNReal.ofReal Sw + ENNReal.ofReal δ * (1 + (I + ENNReal.ofReal V₀)))) := by
          refine add_le_add (mul_le_mul_left (ENNReal.ofReal_le_ofReal qi) _)
            (mul_le_mul_right (add_le_add ?_ (add_le_add c3 c4)) _)
          exact mul_le_mul' (ENNReal.ofReal_le_ofReal (bS i)) i2
      _ = _ := by
          have e1 : ENNReal.ofReal q = ENNReal.ofReal ((1 + q₀) / 2) + ENNReal.ofReal T * ENNReal.ofReal δ := by
            rw [← ENNReal.ofReal_mul T0.le, Tδ, ← ENNReal.ofReal_add (by positivity) (by linarith), hq]; congr 1; ring
          have e2 : ENNReal.ofReal b₀ = ENNReal.ofReal T * (ENNReal.ofReal Sb * ENNReal.ofReal V₀ + (ENNReal.ofReal Sw +
              ENNReal.ofReal δ * (1 + ENNReal.ofReal V₀))) := by
            rw [hb₀, ENNReal.ofReal_mul T0.le, ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul Sb0,
              ENNReal.ofReal_add Sw0 (by positivity), ENNReal.ofReal_mul δ0.le, ENNReal.ofReal_add zero_le_one V00,
                ENNReal.ofReal_one]
          rw [e1, e2]; ring
  -- stationarity
  have key : I ≤ ENNReal.ofReal q * I + ENNReal.ofReal b₀ := by
    have mF : ∀ i, Measurable fun p : (E × Dir E) × (ℕ → E × E) =>
        ENNReal.ofReal ((d * ⟪e, (run (stepK h σ d κ 0 K) p.1 p.2 (k i)).1⟫) ^ 2) := fun i =>
      mX.comp (measurable_fst.comp (measurable_run measurable_stepK (k i)))
    have s1 : I = ∫⁻ p, ENNReal.ofReal ((d * ⟪e, cycK h σ d κ K k p⟫) ^ 2) ∂μ.prod (cycN Λ E) := by
      rw [hI]; conv_lhs => rw [← hμ]
      exact lintegral_map mX measurable_cycK
    have s2 := cyc_int (A := A) Λ μ mF
    rw [← hρ] at s2
    calc I = _ := s1
      _ = _ := s2
      _ ≤ _ := sup_int one
  exact solve If (by rw [hq]; positivity) (by rw [hq]; linarith) b00 key

end RTS.CoordRefreshMoment
