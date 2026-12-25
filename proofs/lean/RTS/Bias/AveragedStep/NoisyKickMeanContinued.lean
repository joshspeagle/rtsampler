import RTS.Bias.AveragedStep.NoisyKickMean
import RTS.Directional.PoissonEquation.KineticOneStep

/-!
# Mean effect of isotropic noise in one kick, continued (paper: `thm:averaged`, `lem:onestep-noise`)

`ray_mean` turns a Taylor polynomial along rays into an expansion of the Gaussian mean. `AvgKickMean` applies it to the
three polynomials of `AvgRay`.
-/

open Real MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal Nat ContDiff

namespace RTS.AvgMean

open Sampler AvgKick AvgTaylor AvgGauss AvgExpand AvgRay

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

local notation "nn" => (cod E : ℝ)

/-! ### Means -/

/-- `f` is integrable for the standard Gaussian law and has mean `x`. -/
structure HasMean (f : E → ℝ) (x : ℝ) : Prop where
  int : Integrable f (stdGaussian E)
  eq : ∫ ζ, f ζ ∂stdGaussian E = x

namespace HasMean
variable {f g : E → ℝ} {x y : ℝ}

theorem add (hf : HasMean f x) (hg : HasMean g y) : HasMean (fun ζ => f ζ + g ζ) (x + y) :=
  ⟨hf.int.add hg.int, by rw [integral_add hf.int hg.int, hf.eq, hg.eq]⟩

theorem sub (hf : HasMean f x) (hg : HasMean g y) : HasMean (fun ζ => f ζ - g ζ) (x - y) :=
  ⟨hf.int.sub hg.int, by rw [integral_sub hf.int hg.int, hf.eq, hg.eq]⟩

theorem mul (c : ℝ) (hf : HasMean f x) : HasMean (fun ζ => c * f ζ) (c * x) :=
  ⟨hf.int.const_mul c, by rw [integral_const_mul, hf.eq]⟩

theorem congr (hf : HasMean f x) (h : ∀ ζ, g ζ = f ζ) (hy : y = x) : HasMean g y := by
  have : g = f := funext h
  subst this; subst hy; exact hf

end HasMean

theorem m_pair (a b : E) : HasMean (fun ζ : E => ⟪a, ζ⟫ * ⟪b, ζ⟫) ⟪a, b⟫ := by
  refine ⟨integrable_poly (by fun_prop) (B := ‖a‖ * ‖b‖) (k := 2) fun ζ => ?_, ?_⟩
  · rw [abs_mul]
    have h1 := abs_real_inner_le_norm a ζ
    have h2 := abs_real_inner_le_norm b ζ
    calc _ ≤ (‖a‖ * ‖ζ‖) * (‖b‖ * ‖ζ‖) := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = ‖a‖ * ‖b‖ * ‖ζ‖ ^ 2 := by ring
      _ ≤ _ := by gcongr; linarith
  · simpa only [real_inner_comm] using mean_pair a b

theorem m_norm : HasMean (fun ζ : E => ‖ζ‖ ^ 2) (Module.finrank ℝ E) :=
  ⟨integrable_poly (by fun_prop) (B := 1) (k := 2) fun ζ => by
    rw [abs_of_nonneg (by positivity), one_mul]; gcongr; linarith, SphereMoments.norm_moments.1⟩

theorem m_norm4 : HasMean (fun ζ : E => ‖ζ‖ ^ 4) (Module.finrank ℝ E * (Module.finrank ℝ E + 2)) :=
  ⟨integrable_poly (by fun_prop) (B := 1) (k := 4) fun ζ => by
    rw [abs_of_nonneg (by positivity), one_mul]; gcongr; linarith, SphereMoments.norm_moments.2⟩

theorem m_four (u : Dir E) : HasMean (fun ζ : E => ⟪(u : E), ζ⟫ ^ 4) 3 := by
  refine ⟨integrable_poly (by fun_prop) (B := 1) (k := 4) fun ζ => ?_, ?_⟩
  · have h := abs_real_inner_le_norm (u : E) ζ
    rw [norm_dir, one_mul] at h
    rw [abs_pow, one_mul]; gcongr; linarith
  · have h := SphereMoments.gauss_fourth (u : E)
    rw [norm_dir] at h
    norm_num at h
    simpa only [real_inner_comm] using h

theorem m_sqn [Nontrivial E] (u : Dir E) :
    HasMean (fun ζ : E => ⟪(u : E), ζ⟫ ^ 2 * ‖ζ‖ ^ 2) (Module.finrank ℝ E + 2) := by
  refine ⟨integrable_poly (by fun_prop) (B := 1) (k := 4) fun ζ => ?_, ?_⟩
  · have h := abs_real_inner_le_norm (u : E) ζ
    rw [norm_dir, one_mul] at h
    have n0 := norm_nonneg ζ
    rw [abs_mul, abs_pow, abs_of_nonneg (sq_nonneg ‖ζ‖), one_mul]
    calc |⟪(u : E), ζ⟫| ^ 2 * ‖ζ‖ ^ 2 ≤ (1 + ‖ζ‖) ^ 2 * (1 + ‖ζ‖) ^ 2 := by gcongr <;> linarith
      _ = _ := by ring
  · simpa only [real_inner_comm] using mean_sq_norm u

/-- The trace of a bilinear form. -/
noncomputable def tr (M : E →L[ℝ] E →L[ℝ] ℝ) : ℝ :=
  ∑ i, M (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E i)

theorem m_bil (M : E →L[ℝ] E →L[ℝ] ℝ) : HasMean (fun ζ : E => M ζ ζ) (tr M) :=
  ⟨(RTS.ChainGenerator.gauss_second M).1, (RTS.ChainGenerator.gauss_second M).2⟩

theorem m_mix (M : E →L[ℝ] E →L[ℝ] ℝ) (u : E) : HasMean (fun ζ : E => ⟪u, ζ⟫ * M u ζ) (M u u) := by
  have h := m_pair u ((InnerProductSpace.toDual ℝ E).symm (M u))
  refine h.congr (fun ζ => ?_) ?_
  · rw [InnerProductSpace.toDual_symm_apply]
  · rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]

/-! ### From rays to means -/

theorem pow_mul_exp {x c : ℝ} (hx : 0 ≤ x) (k : ℕ) : x ^ k * exp (c * x) ≤ k ! * exp ((c + 1) * x) := by
  have := Real.pow_div_factorial_le_exp x hx k
  rw [div_le_iff₀' (by positivity)] at this
  calc x ^ k * exp (c * x) ≤ k ! * exp x * exp (c * x) := by gcongr
    _ = _ := by rw [mul_assoc, ← exp_add]; ring_nf

/-- **Averages of a function with a Taylor polynomial along rays.** -/
theorem ray_mean {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {F Q : E × P → ℝ} (hF : ContDiff ℝ 5 F) (hQ : ContDiff ℝ 5 Q) {S : Set P} {RS : ℝ}
    (hS : ∀ p ∈ S, ‖p‖ ≤ RS) {m : ℕ} (hm : m ≤ 3) {A c G : ℝ} (A0 : 0 ≤ A) (c0 : 0 ≤ c) (G0 : 0 ≤ G)
    (h1 : ∀ p ∈ S, ∀ w, |F (w, p)| ≤ G * exp (c * ‖w‖))
    (h2 : ∀ p ∈ S, ∀ w, |F (w, p) - Q (w, p)| ≤ A * ‖w‖ ^ (m + 2) * exp (c * ‖w‖)) (R T : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ p ∈ S, ∀ w t, ‖w‖ ≤ R → 0 ≤ t → t ≤ T →
      |∫ ζ, F (w + t • ζ, p) ∂stdGaussian E - F (w, p) -
        1 / 2 * ∫ ζ, SD (fun w => Q (w, p)) w (t • ζ) ∂stdGaussian E| ≤ C * t ^ 2 * (‖w‖ + t) ^ m := by
  set T' := max 1 |R| with hT'
  have T1 : 1 ≤ T' := le_max_left _ _
  have T0 : 0 ≤ T' := by linarith
  obtain ⟨C₁, C₁0, hC₁⟩ := small (hF.sub hQ) (S := S) (R := RS) (T := T') (A := A * exp (c * (4 * T')))
    T0 (by positivity) hS hm (fun p hp w hw => by
      refine (h2 p hp w).trans ?_
      calc A * ‖w‖ ^ (m + 2) * exp (c * ‖w‖) ≤ A * ‖w‖ ^ (m + 2) * exp (c * (4 * T')) := by gcongr
        _ = _ := by ring)
  obtain ⟨M, M0, hM⟩ := mean_expand (E := E) |R| T (c + 1) (by linarith) m
  -- growth of the polynomial
  set G' := G + A * (m + 2)! with hG'
  have G'0 : 0 ≤ G' := by positivity
  have gQ : ∀ p ∈ S, ∀ w, |Q (w, p)| ≤ G' * exp ((c + 1) * ‖w‖) := fun p hp w => by
    have e1 := h1 p hp w
    have e2 := h2 p hp w
    have e3 := pow_mul_exp (c := c) (norm_nonneg w) (m + 2)
    have e4 : exp (c * ‖w‖) ≤ exp ((c + 1) * ‖w‖) := by gcongr; linarith
    have e5 : |Q (w, p)| ≤ |F (w, p)| + |F (w, p) - Q (w, p)| := by
      have := abs_sub (F (w, p)) (F (w, p) - Q (w, p))
      simpa using this
    calc |Q (w, p)| ≤ G * exp (c * ‖w‖) + A * ‖w‖ ^ (m + 2) * exp (c * ‖w‖) := e5.trans (add_le_add e1 e2)
      _ ≤ G * exp ((c + 1) * ‖w‖) + A * ((m + 2)! * exp ((c + 1) * ‖w‖)) := by
          rw [mul_assoc A]; gcongr
      _ = _ := by rw [hG']; ring
  set C₂ := 4 * G' * exp ((c + 1) * |R|) with hC₂
  have C₂0 : 0 ≤ C₂ := by positivity
  refine ⟨M * (C₁ + C₂ + G), by positivity, fun p hp w t hw t0 tT => ?_⟩
  have hw' : ‖w‖ ≤ |R| := hw.trans (le_abs_self R)
  have mF : Measurable fun w => F (w, p) := (hF.continuous.comp (by fun_prop)).measurable
  have mQ : Measurable fun w => Q (w, p) := (hQ.continuous.comp (by fun_prop)).measurable
  refine hM (fun w => F (w, p)) (fun v => SD (fun w => Q (w, p)) w v) mF (by
    unfold SD
    exact ((mQ.comp (by fun_prop : Measurable fun v : E => w + v)).add
      (mQ.comp (by fun_prop : Measurable fun v : E => w - v))).sub measurable_const) w t ‖w‖ (C₁ + C₂) G hw' t0 tT
    (norm_nonneg w) (by positivity) G0 (fun w' => (h1 p hp w').trans (by gcongr; linarith)) (fun v => ?_)
    (fun v hv => ?_)
  · have b : ∀ w', ‖w'‖ ≤ |R| + ‖v‖ → |Q (w', p)| ≤ G' * exp ((c + 1) * |R|) * exp ((c + 1) * ‖v‖) :=
      fun w' h' => by
        refine (gQ p hp w').trans ?_
        rw [mul_assoc, ← exp_add, ← mul_add]
        gcongr
    have b1 := abs_le.mp (b (w + v) ((norm_add_le _ _).trans (by linarith)))
    have b2 := abs_le.mp (b (w - v) ((norm_sub_le _ _).trans (by linarith)))
    have b3 := abs_le.mp (b w (by linarith [norm_nonneg v]))
    have e0 := exp_pos ((c + 1) * ‖v‖)
    have fin : |SD (fun w => Q (w, p)) w v| ≤ C₂ * exp ((c + 1) * ‖v‖) := by
      unfold SD; rw [hC₂]
      exact abs_le.mpr ⟨by linarith [b1.1, b2.1, b3.2], by linarith [b1.2, b2.2, b3.1]⟩
    refine fin.trans ?_
    gcongr; linarith
  · have k := hC₁ p hp w v (hw'.trans (le_max_right _ _)) (hv.trans T1)
    have e : SD (fun w => F (w, p) - Q (w, p)) w v = SD (fun w => F (w, p)) w v - SD (fun w => Q (w, p)) w v := by
      unfold SD; ring
    rw [e] at k
    refine k.trans ?_
    gcongr; linarith

end RTS.AvgMean
