import RTS.Bias.AveragedStep.NoisyKickMeanContinued

/-!
# Gaussian averages to second order (paper: `thm:averaged`(i), `prop:friction`)

`lap g W` is the sum of the second derivatives of `g` at `W` along an orthonormal basis. `mean_four` is the expansion
`E G(p, W + t ζ) = G(p, W) + ½ t² lap G(p, ·) W + O(t⁴)` for a `C⁴` function that grows at most exponentially, uniformly for
`p` in a bounded set. `lap_lip` compares two values of the Laplacian of a `C³` function.
-/

open Real MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal Nat ContDiff

namespace RTS.AvgLap

open AvgTaylor AvgGauss AvgMean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The Laplacian: the sum of the second derivatives along an orthonormal basis. -/
noncomputable def lap (g : E → ℝ) (W : E) : ℝ :=
  ∑ i, deriv (deriv fun t : ℝ => g (W + t • stdOrthonormalBasis ℝ E i)) 0

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {G : P × E → ℝ}

theorem deriv2_eq {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {F : Z → ℝ} (hF : ContDiff ℝ 2 F) (z d : Z) :
    deriv (deriv fun t : ℝ => F (z + t • d)) 0 = der F 2 z d := by
  have hF' : ContDiff ℝ (2 : ℕ) F := by exact_mod_cast hF
  have h0 : (deriv fun t : ℝ => F (z + t • d)) = fun t => der F 1 (z + t • d) d := by
    funext t
    simpa only [der_zero] using (hasDerivAt_der hF' (i := 0) (by norm_num) z d t).deriv
  rw [h0]
  simpa using (hasDerivAt_der hF' (i := 1) (by norm_num) z d 0).deriv

/-- The second derivative of `G` in the direction `(0, d)` along the second argument. -/
theorem lap_eq (hG : ContDiff ℝ 2 G) (p : P) (W : E) :
    lap (fun w => G (p, w)) W = ∑ i, der G 2 (p, W) (0, stdOrthonormalBasis ℝ E i) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← deriv2_eq hG]
  simp

/-- The value of `lap` from two derivatives along each basis vector. -/
theorem lap_of {g : E → ℝ} {W : E} {f1 : Fin (Module.finrank ℝ E) → ℝ → ℝ} {f2 : Fin (Module.finrank ℝ E) → ℝ}
    (h1 : ∀ i t, HasDerivAt (fun t : ℝ => g (W + t • stdOrthonormalBasis ℝ E i)) (f1 i t) t)
    (h2 : ∀ i, HasDerivAt (f1 i) (f2 i) 0) : lap g W = ∑ i, f2 i := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (deriv fun t : ℝ => g (W + t • stdOrthonormalBasis ℝ E i)) = f1 i from funext fun t => (h1 i t).deriv]
  exact (h2 i).deriv

/-- The second derivative as a bilinear form in the second argument. -/
noncomputable def bil (G : P × E → ℝ) (p : P) (W : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  (fderiv ℝ (fderiv ℝ G) (p, W)).bilinearComp (ContinuousLinearMap.inr ℝ P E) (ContinuousLinearMap.inr ℝ P E)

theorem bil_apply (p : P) (W d : E) : bil G p W d d = der G 2 (p, W) (0, d) := by
  rw [der, iteratedFDeriv_two_apply]; rfl

theorem tr_bil (hG : ContDiff ℝ 2 G) (p : P) (W : E) : tr (bil G p W) = lap (fun w => G (p, w)) W := by
  rw [lap_eq hG, tr]; exact Finset.sum_congr rfl fun i _ => bil_apply p W _

variable [FiniteDimensional ℝ P]

theorem lap_bound (hG : ContDiff ℝ 2 G) (R : ℝ) : ∃ B, 0 ≤ B ∧ ∀ p W, ‖p‖ ≤ R → ‖W‖ ≤ R →
    |lap (fun w => G (p, w)) W| ≤ B := by
  obtain ⟨B, B0, hB⟩ := der_bound (k := 2) (by exact_mod_cast hG) R
  refine ⟨Module.finrank ℝ E * B, by positivity, fun p W hp hW => ?_⟩
  rw [lap_eq hG]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ B fun i _ => ?_).trans (by simp))
  refine (abs_der_le 2 _ _).trans ?_
  have h1 : ‖((0 : P), stdOrthonormalBasis ℝ E i)‖ = 1 := by simp [Prod.norm_def]
  rw [h1, one_pow, mul_one]
  exact hB 2 le_rfl _ (by rw [Prod.norm_def]; exact max_le hp hW)

theorem lap_lip (hG : ContDiff ℝ 3 G) (R : ℝ) : ∃ B, 0 ≤ B ∧ ∀ p p' W W', ‖p‖ ≤ R → ‖p'‖ ≤ R → ‖W‖ ≤ R → ‖W'‖ ≤ R →
    |lap (fun w => G (p, w)) W - lap (fun w => G (p', w)) W'| ≤ B * max ‖p - p'‖ ‖W - W'‖ := by
  obtain ⟨B, B0, hB⟩ := der2_lip hG R
  refine ⟨Module.finrank ℝ E * B, by positivity, fun p p' W W' hp hp' hW hW' => ?_⟩
  rw [lap_eq (hG.of_le (by norm_num)), lap_eq (hG.of_le (by norm_num)), ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_card_nsmul _ _ (B * max ‖p - p'‖ ‖W - W'‖) fun i _ => ?_).trans (by simp [mul_assoc]))
  have h1 : ‖((0 : P), stdOrthonormalBasis ℝ E i)‖ = 1 := by simp [Prod.norm_def]
  have := hB (p, W) (p', W') (0, stdOrthonormalBasis ℝ E i) (by rw [Prod.norm_def]; exact max_le hp hW)
    (by rw [Prod.norm_def]; exact max_le hp' hW')
  rwa [h1, one_pow, mul_one, Prod.mk_sub_mk, Prod.norm_def] at this

variable [MeasurableSpace E] [BorelSpace E]

/-- **Second-order expansion of a Gaussian average**, with an error `O(t⁴)`. -/
theorem mean_four (hG : ContDiff ℝ 4 G) {S : Set P} {RS : ℝ} (hS : ∀ p ∈ S, ‖p‖ ≤ RS) {A c : ℝ} (A0 : 0 ≤ A) (c0 : 0 ≤ c)
    (hA : ∀ p ∈ S, ∀ w, |G (p, w)| ≤ A * exp (c * ‖w‖)) (R T : ℝ) : ∃ C, 0 ≤ C ∧ ∀ p ∈ S, ∀ (W : E) (t : ℝ),
      ‖W‖ ≤ R → 0 ≤ t → t ≤ T →
      |∫ ζ, G (p, W + t • ζ) ∂stdGaussian E - G (p, W) - 1 / 2 * (t ^ 2 * lap (fun w => G (p, w)) W)| ≤ C * t ^ 4 := by
  obtain ⟨M, M0, hM⟩ := mean_expand (E := E) R T (max c 1) (by positivity) 2
  obtain ⟨B, B0, hB⟩ := sd4 hG (max RS R) 1
  obtain ⟨B', B0', hB'⟩ := der_bound (k := 2) (by exact_mod_cast hG.of_le (by norm_num)) (max RS R)
  refine ⟨M * (B + 2 * B' + A), by positivity, fun p hp W t hW t0 tT => ?_⟩
  have hz : ‖(p, W)‖ ≤ max RS R := by rw [Prod.norm_def]; exact max_le_max (hS p hp) hW
  have nd : ∀ v : E, ‖((0 : P), v)‖ = ‖v‖ := fun v => by simp [Prod.norm_def]
  have G2 : ContDiff ℝ 2 G := hG.of_le (by norm_num)
  have mΦ : Measurable fun w : E => G (p, w) :=
    (hG.continuous.comp (Continuous.prodMk_right p)).measurable
  have mq : Measurable fun v : E => bil G p W v v := by
    have : Continuous fun v : E => bil G p W v v := by fun_prop
    exact this.measurable
  have c1 : 1 ≤ max c 1 := le_max_right _ _
  have key := hM (fun w => G (p, w)) (fun v => bil G p W v v) mΦ mq W t 0 (B + 2 * B') A hW t0 tT le_rfl
    (by positivity) A0 (fun w => (hA p hp w).trans (by gcongr; exact le_max_left _ _)) (fun v => by
      rw [bil_apply]
      refine (abs_der_le 2 _ _).trans ?_
      rw [nd]
      have h1 := hB' 2 le_rfl _ hz
      have h2 : ‖v‖ ^ 2 ≤ 2 * exp (max c 1 * ‖v‖) := by
        have := Real.pow_div_factorial_le_exp ‖v‖ (norm_nonneg v) 2
        norm_num [Nat.factorial] at this
        have h3 : exp ‖v‖ ≤ exp (max c 1 * ‖v‖) := by
          gcongr; exact le_mul_of_one_le_left (norm_nonneg v) c1
        linarith
      calc _ ≤ B' * (2 * exp (max c 1 * ‖v‖)) := by gcongr
        _ = 2 * B' * exp (max c 1 * ‖v‖) := by ring
        _ ≤ _ := by gcongr; linarith) (fun v hv => by
      have h1 := hB (p, W) (0, v) hz (by rw [nd]; exact hv)
      rw [bil_apply]
      have h2 : SD G (p, W) (0, v) = SD (fun w => G (p, w)) W v := by simp [SD]
      rw [h2, nd] at h1
      refine h1.trans ?_
      calc _ = B * (‖v‖ ^ 2 * (0 + ‖v‖) ^ 2) := by ring
        _ ≤ (B + 2 * B') * (‖v‖ ^ 2 * (0 + ‖v‖) ^ 2) := by gcongr; linarith
        _ = _ := by ring)
  have e : ∫ ζ, bil G p W (t • ζ) (t • ζ) ∂stdGaussian E = t ^ 2 * lap (fun w => G (p, w)) W := by
    rw [← tr_bil G2, ← (m_bil (bil G p W)).eq, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ζ => ?_)
    simp only [_root_.map_smul, _root_.smul_apply, smul_eq_mul]
    ring
  rw [e] at key
  refine key.trans (le_of_eq ?_)
  ring

end RTS.AvgLap
