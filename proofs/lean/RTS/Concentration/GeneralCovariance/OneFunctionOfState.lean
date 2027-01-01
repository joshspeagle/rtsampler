import RTS.Concentration.GeneralCovariance.BoundedRadiusDecrease
import RTS.Concentration.GeneralCovariance.CovLyapunov
import RTS.Concentration.GeneralCovariance.FixedPointRate
import RTS.Concentration.UniformStep.PrintedConstants

/-!
# One Lyapunov function of `(R, Q)` for all states (paper on constant-speed samplers, online appendix, `prop:s-one-function`)

`StepUStep.lyap` has the same construction for functions of the state and of the age of a trajectory. Here there is no age, the constants are the printed ones, and the
function depends on the state through `(R, Q)` only. It is the same function for every dimension and every noise matrix.

* `farF`: `f = cosh((Λ - l)₊)` as a function of `(R, Q)`, where `Λ = |Y| + (72/γ_n) φ(t - 3/4) + φ(t)/16`.
* `outer`: `U = 1 + (V_c + G (f - 1))/8` with the cut-off at `M₂ = (l + 2)² + 2`. `outer_fall`: its mean falls by at least `c h f` where `q(z - z*) ≥ q₁`.
* `glued`: `min {K₁ q^k, U}` where `q ≤ q₃`, and `U` elsewhere, with `K₁ = (5/4) q₃^{-k}`.
* `one_function`: the proposition.
-/

open MeasureTheory Measure Real ProbabilityTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace RTS.OneFunctionOfState

open Sampler NoisyStep DstarNear StepMoments DstarState DstarFlow CoordDrift
open DstarFarDrift (mid_norm)
open DstarGlue (half_cosh_le cosh_le_two Db_ge)
open CoordNoise (Nrm)
open DstarQuad (qf)
open StepUNoise StepUQuad StepURadial StepUFarDrift BoundedRadiusDecrease FixedPointRate

/-! ### Functions of `(R, Q)` -/

/-- `f = cosh((Λ - l)₊)` as a function of `(R, Q)`: `|Y|² = R + h Q + h²/4`, and `t = (Q + h/2)/|Y|` is the cosine between the direction and `Y`. -/
noncomputable def farF (A B l h : ℝ) (z : ℝ × ℝ) : ℝ :=
  cosh (max (√(LyapunovStep.rr h z.1 z.2) + Ph A B (LyapunovStep.pp h z.2 / √(LyapunovStep.rr h z.1 z.2)) - l) 0)

theorem fq_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (A B l h : ℝ) (s : E × Dir E) :
    fq A B l 0 h 0 s = farF A B l h (obs s) := by
  have e1 : ‖mid h s.1 s.2‖ = √(LyapunovStep.rr h (obs s).1 (obs s).2) := by rw [← StepNoise.norm_mid_sq, sqrt_sq (norm_nonneg _)]
  have e2 : ⟪mid h s.1 s.2, (s.2 : E)⟫ = LyapunovStep.pp h (obs s).2 := DstarObs.inner_mid h s.1 s.2
  rw [fq, yq, LL, e1, e2, farF, zero_mul, add_zero]

/-- Every `(R, Q)` with `Q² ≤ R` belongs to a state in the plane. -/
theorem exists_state {z : ℝ × ℝ} (hz : z.2 ^ 2 ≤ z.1) :
    ∃ s : EuclideanSpace ℝ (Fin 2) × Dir (EuclideanSpace ℝ (Fin 2)), obs s = z := by
  have n : ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2))‖ = 1 := by simp
  refine ⟨(!₂[z.2, √(z.1 - z.2 ^ 2)], ⟨EuclideanSpace.single 0 1, by simp⟩), ?_⟩
  refine Prod.ext ?_ ?_
  · simp only [obs]
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [sq_sqrt (sub_nonneg.mpr hz)]
  · simp [obs, EuclideanSpace.inner_single_right]

theorem one_le_farF (A B l h : ℝ) (z : ℝ × ℝ) : 1 ≤ farF A B l h z := one_le_cosh _

theorem farF_one {A B l h : ℝ} (A0 : 0 ≤ A) (B0 : 0 ≤ B) (h0 : 0 ≤ h) {z : ℝ × ℝ} (hz : z.2 ^ 2 ≤ z.1)
    (hs : √z.1 + h / 2 + 3 * (A + B) ≤ l) : farF A B l h z = 1 := by
  obtain ⟨s, rfl⟩ := exists_state hz
  have n : √(obs s).1 = ‖s.1‖ := sqrt_sq (norm_nonneg _)
  rw [n] at hs
  rw [← fq_eq]
  exact (fq_one A0 B0 le_rfl h0 zero_le_one (by linarith)).2

theorem farF_growth {A B l h R₀ : ℝ} (A0 : 0 ≤ A) (B0 : 0 ≤ B) (hl : 0 ≤ l) (h0 : 0 ≤ h) (h1 : h ≤ 1) (hR : |R₀| ≤ 2) (k : ℕ) {z : ℝ × ℝ}
    (hz : z.2 ^ 2 ≤ z.1) : ((z.1 - R₀) ^ 2 + z.2 ^ 2) ^ (k + 1) ≤ (((4 * (k + 1)).factorial : ℝ) * exp (l + 3) * 2) * farF A B l h z := by
  obtain ⟨s, rfl⟩ := exists_state hz
  rw [← fq_eq]
  exact StepUStep.growth A0 B0 le_rfl hl h0 h1 le_rfl hR k s

theorem measurable_farF (A B l h : ℝ) : Measurable (farF A B l h) := by
  have m : Measurable fun z : ℝ × ℝ =>
      max (√(LyapunovStep.rr h z.1 z.2) + Ph A B (LyapunovStep.pp h z.2 / √(LyapunovStep.rr h z.1 z.2)) - l) 0 := by
    unfold LyapunovStep.rr LyapunovStep.pp Ph DstarRadial.ph; fun_prop
  exact measurable_cosh.comp m

/-- `U = 1 + (V_c + G (f - 1))/8`. -/
noncomputable def outer (γn Γ l G h : ℝ) (z : ℝ × ℝ) : ℝ :=
  1 + 1 / 8 * (cutV smoothTransition (cross γn Γ) ((l + 2) ^ 2 + 2) z + G * (farF (72 / γn) (1 / 16) l h z - 1))

theorem measurable_outer (γn Γ l G h : ℝ) : Measurable (outer γn Γ l G h) := by
  have m1 : Measurable (cutV smoothTransition (cross γn Γ) ((l + 2) ^ 2 + 2)) := (cutV_smooth cut_smooth _ _).continuous.measurable
  have m2 := measurable_farF (72 / γn) (1 / 16) l h
  unfold outer; fun_prop

section bounds

variable {γn Γ l G h : ℝ} {z : ℝ × ℝ}

/-- `(3/4) f ≤ U`. -/
theorem outer_ge (hγ : 0 < γn) (hΓ : 0 ≤ Γ) (hG : 6 ≤ G) (hz : z.2 ^ 2 ≤ z.1) :
    3 / 4 * farF (72 / γn) (1 / 16) l h z ≤ outer γn Γ l G h z := by
  obtain ⟨e0, e1, -⟩ := cross_ok hγ hΓ
  have h1 := (abs_le.mp (cutV_le cut_smooth (M₂ := (l + 2) ^ 2 + 2) e0.le (by linarith) hz)).1
  have h2 := mul_le_mul_of_nonneg_right hG (by linarith [one_le_farF (72 / γn) (1 / 16) l h z] : 0 ≤ farF (72 / γn) (1 / 16) l h z - 1)
  unfold outer; linarith

/-- `U ≤ C f`. -/
theorem outer_le (hγ : 0 < γn) (hΓ : 0 ≤ Γ) (hG : 0 ≤ G) (hz : z.2 ^ 2 ≤ z.1) :
    outer γn Γ l G h z ≤ (5 / 4 + G / 8) * farF (72 / γn) (1 / 16) l h z := by
  obtain ⟨e0, e1, -⟩ := cross_ok hγ hΓ
  have h1 := (abs_le.mp (cutV_le cut_smooth (M₂ := (l + 2) ^ 2 + 2) e0.le (by linarith) hz)).2
  have h2 := one_le_farF (72 / γn) (1 / 16) l h z
  unfold outer; linarith

/-- `U ≤ 5/4` where `f = 1`. -/
theorem outer_one (hγ : 0 < γn) (hΓ : 0 ≤ Γ) (hz : z.2 ^ 2 ≤ z.1) (hf : farF (72 / γn) (1 / 16) l h z = 1) :
    outer γn Γ l G h z ≤ 5 / 4 := by
  obtain ⟨e0, e1, -⟩ := cross_ok hγ hΓ
  have h1 := (abs_le.mp (cutV_le cut_smooth (M₂ := (l + 2) ^ 2 + 2) e0.le (by linarith) hz)).2
  unfold outer; rw [hf]; linarith

end bounds

/-! ### One step away from the fixed point -/

set_option maxHeartbeats 1000000 in
/-- **The mean of `U` falls by at least `c h f` outside every neighbourhood of the fixed point.** -/
theorem outer_fall {γn Γ : ℝ} (hγ : 0 < γn) (hΓ : 0 ≤ Γ) : ∃ l G : ℝ, 6 + 3 * (72 / γn + 1 / 16) ≤ l ∧ 6 ≤ G ∧
    ∀ C q₁ : ℝ, 0 ≤ C → 0 < q₁ → ∃ c h₁ : ℝ, 0 < c ∧ 0 < h₁ ∧ h₁ ≤ 1 ∧ ∀ c' : ℝ, ∃ D₀ : ℝ, ∀ (E : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (K : E →L[ℝ] E) (h σ d κ ν : ℝ), Reg E γn Γ h σ d κ ν → Ns K c' d → h ≤ h₁ → D₀ ≤ d ^ 2 → ∀ R₀ : ℝ, |R₀ - 1| ≤ C * h →
    ∀ s : E × Dir E, Integrable (fun ω => outer γn Γ l G h (obs (stepK h σ d κ ν K (s, ω)))) (NL E) ∧
      (q₁ ≤ qf (weight γn Γ) ((obs s).1 - R₀) (obs s).2 →
        ∫ ω, outer γn Γ l G h (obs (stepK h σ d κ ν K (s, ω))) ∂NL E + h * (c * farF (72 / γn) (1 / 16) l h (obs s)) ≤
          outer γn Γ l G h (obs s)) := by
  obtain ⟨θ0, θ1, -⟩ := weight_ok hγ hΓ
  obtain ⟨e0, e1, -⟩ := cross_ok hγ hΓ
  obtain ⟨l, Cf, hf, hl, Cf0, hf0, hf1, HF⟩ := StepUFarDrift.far_drift (B := 1 / 16) (δ := 0) (a₀ := 1) hγ hΓ (by norm_num) le_rfl (by norm_num)
  obtain ⟨A, hA⟩ : ∃ A, A = 72 / γn := ⟨_, rfl⟩
  have A0 : 0 ≤ A := by rw [hA]; positivity
  have l6 : 6 ≤ l := by rw [← hA] at hl; linarith
  obtain ⟨M₂, hM⟩ : ∃ M₂, M₂ = (l + 2) ^ 2 + 2 := ⟨_, rfl⟩
  have M0 : 0 ≤ M₂ := by rw [hM]; positivity
  obtain ⟨Cv, hv, Cv0, hv0, hv1, HV⟩ := one_step hγ hΓ M0 cut_smooth
  obtain ⟨G, hG⟩ : ∃ G, G = 64 * (Cv + 2) := ⟨_, rfl⟩
  have G0 : 0 < G := by rw [hG]; positivity
  refine ⟨l, G, by linarith, by rw [hG]; linarith, fun C q₁ C0 q10 => ?_⟩
  obtain ⟨e, he⟩ : ∃ e, e = cross γn Γ := ⟨_, rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = weight γn Γ := ⟨_, rfl⟩
  rw [← hθ] at θ0 θ1 ⊢
  rw [← he] at e0 e1
  obtain ⟨c₇, hc7⟩ : ∃ c₇, c₇ = min γn (e / 2) * exp (-(2 * M₂)) := ⟨_, rfl⟩
  have c70 : 0 < c₇ := by rw [hc7]; positivity
  have cq : 0 < c₇ * q₁ := by positivity
  obtain ⟨a, haa⟩ : ∃ a, a = Cv + 2 * G * Cf := ⟨_, rfl⟩
  have aa0 : 0 ≤ a := by rw [haa]; positivity
  obtain ⟨T, hT⟩ : ∃ T, T = 1 + 128 * Cf + 64 * a / (c₇ * q₁) + 8 * C ^ 2 / q₁ := ⟨_, rfl⟩
  have T1 : 1 ≤ T := by rw [hT]; linarith [(by positivity : 0 ≤ 128 * Cf + 64 * a / (c₇ * q₁) + 8 * C ^ 2 / q₁)]
  have T0 : 0 < T := by linarith
  refine ⟨min (1 / 8) (c₇ * q₁ / 512), min (min hf hv) (1 / T), by positivity, by positivity,
    ((min_le_left _ _).trans (min_le_left _ _)).trans hf1, fun c' => ?_⟩
  obtain ⟨Cf', Cf'0, HF⟩ := HF c'
  obtain ⟨Cv', Cv'0, HV⟩ := HV c'
  obtain ⟨a', haa'⟩ : ∃ a', a' = Cv' + 2 * G * Cf' := ⟨_, rfl⟩
  have aa'0 : 0 ≤ a' := by rw [haa']; positivity
  refine ⟨1 + 128 * Cf' + Cv' + 64 * a' / (c₇ * q₁), ?_⟩
  intro E _ _ _ _ _ K h σ d κ ν P NK hh hD R₀ hR₀ s
  have h0 := P.par.h0
  have hhf : h ≤ hf := (hh.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hhv : h ≤ hv := (hh.trans (min_le_left _ _)).trans (min_le_right _ _)
  have h1 : h ≤ 1 := hhf.trans hf1
  have hT1 : h * T ≤ 1 := by have := hh.trans (min_le_right _ _); rwa [le_div_iff₀ T0] at this
  have D0 : 0 < d ^ 2 := by linarith [P.d16]
  obtain ⟨i, hi⟩ : ∃ i, i = 1 / d ^ 2 := ⟨_, rfl⟩
  have i0 : 0 ≤ i := by rw [hi]; positivity
  have hε : h / d ^ 2 = h * i := by rw [hi]; ring
  have hε2 : h ^ 2 = h * h := sq h
  obtain ⟨u1, u2, u3⟩ : 128 * Cf * h ≤ 1 ∧ 64 * a * h ≤ c₇ * q₁ ∧ 8 * C ^ 2 * h ≤ q₁ := by
    have b1 : 0 ≤ 128 * Cf * h := by positivity
    have b2 : 0 ≤ 64 * a / (c₇ * q₁) * h := by positivity
    have b3 : 0 ≤ 8 * C ^ 2 / q₁ * h := by positivity
    have e1 : h * T = h + 128 * Cf * h + 64 * a / (c₇ * q₁) * h + 8 * C ^ 2 / q₁ * h := by rw [hT]; ring
    rw [e1] at hT1
    refine ⟨by linarith, ?_, ?_⟩
    · have : 64 * a / (c₇ * q₁) * h ≤ 1 := by linarith
      rwa [div_mul_eq_mul_div, div_le_one cq] at this
    · have : 8 * C ^ 2 / q₁ * h ≤ 1 := by linarith
      rwa [div_mul_eq_mul_div, div_le_one q10] at this
  obtain ⟨v1, v2, v3⟩ : 128 * Cf' * i ≤ 1 ∧ 64 * a' * i ≤ c₇ * q₁ ∧ Cv' * i ≤ 1 := by
    have b1 : 0 ≤ 128 * Cf' * i := by positivity
    have b2 : 0 ≤ 64 * a' / (c₇ * q₁) * i := by positivity
    have b3 : 0 ≤ Cv' * i := by positivity
    have e1 : i * (1 + 128 * Cf' + Cv' + 64 * a' / (c₇ * q₁)) = i + 128 * Cf' * i + Cv' * i + 64 * a' / (c₇ * q₁) * i := by ring
    have e5 : i * (1 + 128 * Cf' + Cv' + 64 * a' / (c₇ * q₁)) ≤ 1 := by
      rw [hi, one_div_mul_eq_div]; exact (div_le_one D0).mpr hD
    rw [e1] at e5
    refine ⟨by linarith, ?_, by linarith⟩
    have : 64 * a' / (c₇ * q₁) * i ≤ 1 := by linarith
    rwa [div_mul_eq_mul_div, div_le_one cq] at this
  obtain ⟨F1, F2⟩ := HF E K h σ d κ ν P NK hhf 0 0 le_rfl le_rfl zero_le_one (by rw [sub_zero, div_one]; exact h0.le) s
  obtain ⟨V1, V2⟩ := HV E K h σ d κ ν P NK hhv s
  rw [← hA] at F1 F2 ⊢
  rw [← he] at V1 V2
  rw [hε] at F2 V1 V2
  rw [hε2] at F2 V2
  have mstep : Measurable fun ω : E × E => stepK h σ d κ ν K (s, ω) := measurable_stepK.comp measurable_prodMk_left
  have mV : Measurable (cutV smoothTransition e M₂) := (cutV_smooth cut_smooth _ _).continuous.measurable
  have iV : Integrable (fun ω => cutV smoothTransition e M₂ (obs (stepK h σ d κ ν K (s, ω)))) (NL E) :=
    integrable_bdd (mV.comp (measurable_obs.comp mstep)) ⟨2, fun ω => cutV_le cut_smooth e0.le (by linarith) (obs_le _)⟩
  have iF : Integrable (fun ω => G * (fq A (1 / 16) l 0 h 0 (stepK h σ d κ ν K (s, ω)) - 1)) (NL E) :=
    (F1.sub (integrable_const 1)).const_mul G
  have iVF : Integrable (fun ω => 1 / 8 * (cutV smoothTransition e M₂ (obs (stepK h σ d κ ν K (s, ω))) +
      G * (fq A (1 / 16) l 0 h 0 (stepK h σ d κ ν K (s, ω)) - 1))) (NL E) := (iV.add iF).const_mul (1 / 8)
  have eO : ∀ s' : E × Dir E, outer γn Γ l G h (obs s') = 1 + 1 / 8 * (cutV smoothTransition e M₂ (obs s') + G * (fq A (1 / 16) l 0 h 0 s' - 1)) :=
    fun s' => by rw [outer, fq_eq, ← he, ← hA, ← hM]
  simp only [eO, ← fq_eq]
  refine ⟨(integrable_const 1).add iVF, fun hq => ?_⟩
  have eU : ∫ ω, (1 + 1 / 8 * (cutV smoothTransition e M₂ (obs (stepK h σ d κ ν K (s, ω))) +
        G * (fq A (1 / 16) l 0 h 0 (stepK h σ d κ ν K (s, ω)) - 1))) ∂NL E =
      1 + 1 / 8 * (∫ ω, cutV smoothTransition e M₂ (obs (stepK h σ d κ ν K (s, ω))) ∂NL E +
        G * (∫ ω, fq A (1 / 16) l 0 h 0 (stepK h σ d κ ν K (s, ω)) ∂NL E - 1)) := by
    rw [integral_add (integrable_const 1) iVF, integral_const_mul (1 / 8), integral_add iV iF, integral_const_mul G,
      integral_sub F1 (integrable_const 1)]; simp
  rw [eU]
  have f1 := one_le_fq A (1 / 16) l 0 h 0 s
  have y0 := yq_nonneg A (1 / 16) l 0 h 0 s
  obtain ⟨c, hc⟩ : ∃ c, c = min (1 / 8) (c₇ * q₁ / 512) := ⟨_, rfl⟩
  have c1 : c ≤ 1 / 8 := by rw [hc]; exact min_le_left _ _
  have c2 : c ≤ c₇ * q₁ / 512 := by rw [hc]; exact min_le_right _ _
  rw [← hc]
  have hfc : fq A (1 / 16) l 0 h 0 s = cosh (yq A (1 / 16) l 0 h 0 s) := rfl
  have hi0 : 0 ≤ h * i := by positivity
  rcases le_total 1 (yq A (1 / 16) l 0 h 0 s) with hy | hy
  · -- far away
    have s1 := half_cosh_le hy
    rw [← hfc] at s1
    generalize ∫ ω, fq A (1 / 16) l 0 h 0 (stepK h σ d κ ν K (s, ω)) ∂NL E = I₁ at *
    generalize ∫ ω, cutV smoothTransition e M₂ (obs (stepK h σ d κ ν K (s, ω))) ∂NL E = I₂ at *
    generalize fq A (1 / 16) l 0 h 0 s = f at *
    generalize sinh (yq A (1 / 16) l 0 h 0 s) = sh at *
    generalize cutV smoothTransition e M₂ (obs s) = v at *
    have hf0 : 0 ≤ h * f := mul_nonneg h0.le (by linarith)
    have t1' : (Cf * (h * h) + Cf' * (h * i)) * f ≤ 1 / 64 * (h * f) := by
      have : Cf * h + Cf' * i ≤ 1 / 64 := by linarith
      calc (Cf * (h * h) + Cf' * (h * i)) * f = (Cf * h + Cf' * i) * (h * f) := by ring
        _ ≤ _ := by gcongr
    have t2 : h / 16 * (f / 2) ≤ h / 16 * sh := by gcongr
    have t3' : I₁ - f ≤ -(1 / 64 * (h * f)) := by linarith
    have t4 : I₂ - v ≤ (Cv + 1) * (h * f) := by
      have a1 : (Cv + 1) * h ≤ (Cv + 1) * (h * f) := by gcongr; exact le_mul_of_one_le_right h0.le f1
      have a2 := mul_le_mul_of_nonneg_left v3 h0.le
      linarith
    have t5 := mul_le_mul_of_nonneg_left t3' G0.le
    have t6 : I₂ - v + G * (I₁ - f) ≤ -(h * f) := by
      rw [hG] at t5 ⊢; linarith
    have t8 := mul_le_mul_of_nonneg_right c1 hf0
    linarith
  · -- bounded states away from the fixed point
    have f2 : fq A (1 / 16) l 0 h 0 s ≤ 2 := cosh_le_two y0 hy
    have sh0 : 0 ≤ sinh (yq A (1 / 16) l 0 h 0 s) := sinh_nonneg_iff.mpr y0
    have X1 : ‖s.1‖ ≤ l + 2 := by
      have a1 := (mid_norm h0.le s.1 s.2).1
      have a2 := LL_ge (rd_Ph A0 (by norm_num : (0 : ℝ) ≤ 1 / 16)) (mid h s.1 s.2) s.2
      have a4 : LL (Ph A (1 / 16)) (mid h s.1 s.2) s.2 + 0 * 0 - l ≤ yq A (1 / 16) l 0 h 0 s := le_max_left _ _
      linarith
    have R1 : (obs s).1 ≤ M₂ - 2 := by
      rw [hM, add_sub_cancel_right]; exact pow_le_pow_left₀ (norm_nonneg _) X1 2
    have R0 : 0 ≤ (obs s).1 := (sq_nonneg _).trans (obs_le s)
    have V3 := V2 (by linarith)
    have DB : c₇ * (q₁ / 8) ≤ Db γn e (obs s) := by
      rw [← half] at hq
      have q2 := hq.trans (qp_le θ0.le θ1 (by norm_num) _ _)
      have q3 : (R₀ - 1) ^ 2 ≤ q₁ / 8 := by
        rw [← sq_abs]
        calc |R₀ - 1| ^ 2 ≤ (C * h) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hR₀ 2
          _ = C ^ 2 * (h * h) := by ring
          _ ≤ C ^ 2 * (1 * h) := by gcongr
          _ ≤ q₁ / 8 := by linarith
      have q4 : q₁ / 8 ≤ ((obs s).1 - 1) ^ 2 + (obs s).2 ^ 2 := by
        have : ((obs s).1 - R₀) ^ 2 ≤ 2 * ((obs s).1 - 1) ^ 2 + 2 * (R₀ - 1) ^ 2 := by
          nlinarith [sq_nonneg ((obs s).1 - 1 + (R₀ - 1))]
        linarith [sq_nonneg (obs s).2]
      have R2 : (obs s).1 ≤ M₂ := by linarith
      exact Db_ge hγ e0 hc7 R0 R2 q4
    generalize ∫ ω, fq A (1 / 16) l 0 h 0 (stepK h σ d κ ν K (s, ω)) ∂NL E = I₁ at *
    generalize ∫ ω, cutV smoothTransition e M₂ (obs (stepK h σ d κ ν K (s, ω))) ∂NL E = I₂ at *
    generalize fq A (1 / 16) l 0 h 0 s = f at *
    generalize sinh (yq A (1 / 16) l 0 h 0 s) = sh at *
    generalize cutV smoothTransition e M₂ (obs s) = v at *
    generalize Db γn e (obs s) = db at *
    have t1' : (Cf * (h * h) + Cf' * (h * i)) * f ≤ (Cf * (h * h) + Cf' * (h * i)) * 2 := by gcongr
    have t2 : 0 ≤ h / 16 * sh := by positivity
    have t3' := mul_le_mul_of_nonneg_left DB h0.le
    have t4 : I₁ - f ≤ 2 * (Cf * (h * h) + Cf' * (h * i)) := by linarith
    have t5 := mul_le_mul_of_nonneg_left t4 G0.le
    have t6 : a * h + a' * i ≤ c₇ * q₁ / 32 := by linarith
    have t7 := mul_le_mul_of_nonneg_left t6 h0.le
    have t8 : I₂ - v + G * (I₁ - f) ≤ -(h * (c₇ * q₁ / 32)) := by
      have : 0 ≤ h * (c₇ * (q₁ / 8)) := by positivity
      rw [haa, haa'] at t7; linarith
    have t10 : c * f ≤ c₇ * q₁ / 512 * 2 := mul_le_mul c2 f2 (by linarith) (by positivity)
    have t11 := mul_le_mul_of_nonneg_left t10 h0.le
    linarith

/-! ### The glued function -/

section glue

variable {q₃ : ℝ} {q U : ℝ × ℝ → ℝ} {k : ℕ} {z : ℝ × ℝ}

/-- `min {K₁ q^{k+1}, U}` where `q ≤ q₃`, and `U` elsewhere, with `K₁ = (5/4) q₃^{-(k+1)}`. -/
noncomputable def glued (q₃ : ℝ) (q U : ℝ × ℝ → ℝ) (k : ℕ) (z : ℝ × ℝ) : ℝ :=
  if q z ≤ q₃ then min (5 / 4 / q₃ ^ (k + 1) * q z ^ (k + 1)) (U z) else U z

theorem glued_le (z : ℝ × ℝ) : glued q₃ q U k z ≤ U z := by
  unfold glued; split_ifs
  · exact min_le_right _ _
  · exact le_rfl

theorem glued_nonneg (h3 : 0 < q₃) (hq : 0 ≤ q z) (hU : 3 / 4 ≤ U z) : 0 ≤ glued q₃ q U k z := by
  unfold glued; split_ifs
  · exact le_min (by positivity) (by linarith)
  · linarith

/-- `W ≤ K₁ q^{k+1}` where `U ≤ 5/4`. -/
theorem glued_pow (h3 : 0 < q₃) (hU : U z ≤ 5 / 4) : glued q₃ q U k z ≤ 5 / 4 / q₃ ^ (k + 1) * q z ^ (k + 1) := by
  unfold glued; split_ifs with H
  · exact min_le_left _ _
  · refine hU.trans ?_
    have p : 0 < q₃ ^ (k + 1) := by positivity
    have := pow_le_pow_left₀ h3.le (not_le.mp H).le (k + 1)
    rw [div_mul_eq_mul_div, le_div_iff₀ p]; linarith

/-- Either `W = K₁ q^{k+1}` and `q ≤ q₃`, or `W = U` and `q ≥ (3/5) q₃`. -/
theorem glued_cases (h3 : 0 < q₃) (hq : 0 ≤ q z) (hU : 3 / 4 ≤ U z) :
    (q z ≤ q₃ ∧ glued q₃ q U k z = 5 / 4 / q₃ ^ (k + 1) * q z ^ (k + 1)) ∨ (3 / 5 * q₃ ≤ q z ∧ glued q₃ q U k z = U z) := by
  by_cases H : q z ≤ q₃
  · rcases le_or_gt (5 / 4 / q₃ ^ (k + 1) * q z ^ (k + 1)) (U z) with a | a
    · exact .inl ⟨H, by rw [glued, ite_eq_left H, min_eq_left a]⟩
    · refine .inr ⟨?_, by rw [glued, ite_eq_left H, min_eq_right a.le]⟩
      by_contra H4
      have p : 0 < q₃ ^ (k + 1) := by positivity
      have z1 : q z ^ (k + 1) ≤ (3 / 5 * q₃) ^ (k + 1) := pow_le_pow_left₀ hq (not_le.mp H4).le _
      have z2 : (3 / 5 : ℝ) ^ (k + 1) ≤ 3 / 5 := pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
      have z3 : 5 / 4 / q₃ ^ (k + 1) * q z ^ (k + 1) ≤ 3 / 4 := by
        calc 5 / 4 / q₃ ^ (k + 1) * q z ^ (k + 1) ≤ 5 / 4 / q₃ ^ (k + 1) * (3 / 5 * q₃) ^ (k + 1) := by gcongr
          _ = 5 / 4 * (3 / 5) ^ (k + 1) := by rw [mul_pow]; field_simp
          _ ≤ 5 / 4 * (3 / 5) := by gcongr
          _ = 3 / 4 := by norm_num
      linarith
  · exact .inr ⟨by linarith [not_le.mp H], by rw [glued, ite_eq_right H]⟩

theorem measurable_glued (mq : Measurable q) (mU : Measurable U) : Measurable (glued q₃ q U k) :=
  Measurable.ite (measurableSet_le mq measurable_const) (((mq.pow_const _).const_mul _).min mU) mU

end glue

set_option maxHeartbeats 2000000 in
/-- **One function of `(R, Q)` for all states.** For each power `k` and each step `h ≤ h₀` there is one function `W k h` of `(R, Q)`, the same for every dimension and
every noise matrix `K`. It controls `|(R, Q) - (Rs h, 0)|^{2k}`, and its mean falls by the factor `1 - c h` in one step, up to `C h/D^k`. The rate `c` and the largest
step `h₀` depend on `γ_n` and `Γ` only. -/
theorem one_function {γn Γ : ℝ} (hγ : 0 < γn) (hΓ : 0 ≤ Γ) :
    ∃ (h₀ c C₀ : ℝ) (Rs : ℝ → ℝ) (W : ℕ → ℝ → ℝ × ℝ → ℝ) (G : ℕ → ℝ), 0 < h₀ ∧ h₀ ≤ 1 ∧ 0 < c ∧ c * h₀ ≤ 1 ∧ 0 ≤ C₀ ∧
    (∀ h, 0 < h → h ≤ h₀ → |Rs h - 1| ≤ C₀ * h ∧ |Rs h - (1 + γn * h / 6)| ≤ C₀ * h ^ 2 ∧
      ∀ σ T, σ ^ 2 * h = 2 * γn → Fl h σ T (Rs h, 0) = (Rs h, 0)) ∧
    (∀ k h, Measurable (W k h)) ∧
    (∀ k h, 0 < h → h ≤ h₀ → ∀ z : ℝ × ℝ, z.2 ^ 2 ≤ z.1 →
      0 ≤ W k h z ∧ ((z.1 - Rs h) ^ 2 + z.2 ^ 2) ^ (k + 1) ≤ G k * W k h z) ∧
    ∀ c' : ℝ, ∃ D₀ : ℝ, ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (E : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (K : E →L[ℝ] E) (h σ d κ ν : ℝ), Reg E γn Γ h σ d κ ν → Nrm K c' → h ≤ h₀ → D₀ ≤ d ^ 2 → ∀ s : E × Dir E,
      Integrable (fun ω => W k h (obs (stepK h σ d κ ν K (s, ω)))) (NL E) ∧
      ∫ ω, W k h (obs (stepK h σ d κ ν K (s, ω))) ∂NL E ≤ (1 - c * h) * W k h (obs s) + C * (h / (d ^ 2) ^ (k + 1)) := by
  obtain ⟨θ0, θ1, -⟩ := weight_ok hγ hΓ
  obtain ⟨r, h₁, C, Rs, r0, r1, h10, h11, ch, C0, Cr, HR, HL⟩ := fixed_point hγ hΓ
  obtain ⟨l, G, hl, hG, HO⟩ := outer_fall hγ hΓ
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = weight γn Γ := ⟨_, rfl⟩
  rw [← hθ] at θ0 θ1 ch
  simp only [← hθ] at HL HO
  have A0 : 0 ≤ 72 / γn := by positivity
  have B0 : (0 : ℝ) ≤ 1 / 16 := by norm_num
  have l0 : 0 ≤ l := by linarith
  obtain ⟨q₃, hq3⟩ : ∃ q₃, q₃ = r ^ 2 / 16 := ⟨_, rfl⟩
  have q30 : 0 < q₃ := by rw [hq3]; positivity
  obtain ⟨c₈, h₂, c80, h20, h21, HO⟩ := HO C (3 / 5 * q₃) C0 (by positivity)
  obtain ⟨g, hg⟩ : ∃ g, g = 5 / 4 + G / 8 := ⟨_, rfl⟩
  have g0 : 0 < g := by rw [hg]; linarith
  obtain ⟨cl, hcl⟩ : ∃ cl, cl = θ / 32 := ⟨_, rfl⟩
  have cl0 : 0 < cl := by rw [hcl]; positivity
  rw [← hcl] at ch HL
  obtain ⟨c, hc⟩ : ∃ c, c = min cl (c₈ / g) := ⟨_, rfl⟩
  have c0 : 0 < c := by rw [hc]; positivity
  have ccl : c ≤ cl := by rw [hc]; exact min_le_left _ _
  have cc8 : c * g ≤ c₈ := by rw [← le_div_iff₀ g0, hc]; exact min_le_right _ _
  obtain ⟨h₀, hh0⟩ : ∃ h₀, h₀ = min (min h₁ h₂) (r / (2 * (C + 1))) := ⟨_, rfl⟩
  have h00 : 0 < h₀ := by rw [hh0]; positivity
  have b1 : h₀ ≤ h₁ := by rw [hh0]; exact (min_le_left _ _).trans (min_le_left _ _)
  have b2 : h₀ ≤ h₂ := by rw [hh0]; exact (min_le_left _ _).trans (min_le_right _ _)
  have b3 : C * h₀ ≤ r / 2 := by
    have : h₀ ≤ r / (2 * (C + 1)) := by rw [hh0]; exact min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  obtain ⟨q, hq⟩ : ∃ q : ℝ → ℝ × ℝ → ℝ, q = fun h z => qf θ (z.1 - Rs h) z.2 := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : ℝ → ℝ × ℝ → ℝ, U = fun h => outer γn Γ l G h := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ × ℝ → ℝ, f = fun h => farF (72 / γn) (1 / 16) l h := ⟨_, rfl⟩
  obtain ⟨G₀, hG0⟩ : ∃ G₀ : ℕ → ℝ, G₀ = fun k => ((4 * (k + 1)).factorial : ℝ) * exp (l + 3) * 2 := ⟨_, rfl⟩
  have G00 : ∀ k, 0 < G₀ k := fun k => by rw [hG0]; positivity
  -- the facts at one point
  have mq : ∀ h, Measurable (q h) := fun h => by rw [hq]; unfold qf; fun_prop
  have mU : ∀ h, Measurable (U h) := fun h => by rw [hU]; exact measurable_outer _ _ _ _ _
  have q0 : ∀ h z, 0 ≤ q h z := fun h z => by rw [hq]; simp only; rw [← half]; exact qp_nonneg θ0.le θ1 le_rfl _ _
  have q4 : ∀ h z, (z.1 - Rs h) ^ 2 + z.2 ^ 2 ≤ 4 * q h z := fun h z => by
    have := qp_ge θ0.le θ1 le_rfl (z.1 - Rs h) z.2
    rw [hq]; simp only; rw [half] at this; linarith
  have f1 : ∀ h z, 1 ≤ f h z := fun h z => by rw [hf]; exact one_le_farF _ _ _ _ z
  have U3 : ∀ h, ∀ z : ℝ × ℝ, z.2 ^ 2 ≤ z.1 → 3 / 4 * f h z ≤ U h z := fun h z hz => by
    rw [hU, hf]; exact outer_ge hγ hΓ hG hz
  have U4 : ∀ h, ∀ z : ℝ × ℝ, z.2 ^ 2 ≤ z.1 → U h z ≤ g * f h z := fun h z hz => by
    rw [hU, hf, hg]; exact outer_le hγ hΓ (by linarith) hz
  have U34 : ∀ h, ∀ z : ℝ × ℝ, z.2 ^ 2 ≤ z.1 → 3 / 4 ≤ U h z := fun h z hz => by linarith [U3 h z hz, f1 h z]
  have ff : ∀ h, 0 < h → h ≤ h₀ → ∀ z : ℝ × ℝ, z.2 ^ 2 ≤ z.1 → √z.1 ≤ 3 → f h z = 1 ∧ U h z ≤ 5 / 4 := fun h h0 hh z hz hs => by
    have h1 : h ≤ 1 := (hh.trans b1).trans h11
    have e : f h z = 1 := by rw [hf]; exact farF_one A0 B0 h0.le hz (by linarith)
    refine ⟨e, ?_⟩
    rw [hU]; rw [hf] at e; exact outer_one hγ hΓ hz e
  have hRr : ∀ h, 0 < h → h ≤ h₀ → |Rs h - 1| ≤ r / 2 := fun h h0 hh =>
    (HR h h0 (hh.trans b1)).1.trans ((mul_le_mul_of_nonneg_left hh C0).trans b3)
  have qg : ∀ k h, 0 < h → h ≤ h₀ → ∀ z : ℝ × ℝ, z.2 ^ 2 ≤ z.1 → ((z.1 - Rs h) ^ 2 + z.2 ^ 2) ^ (k + 1) ≤ G₀ k * f h z :=
    fun k h h0 hh z hz => by
      have hR2 : |Rs h| ≤ 2 := by obtain ⟨x, y⟩ := abs_le.mp (hRr h h0 hh); exact abs_le.mpr ⟨by linarith, by linarith⟩
      rw [hf, hG0]; exact farF_growth A0 B0 l0 h0.le ((hh.trans b1).trans h11) hR2 k hz
  refine ⟨h₀, c, C, Rs, fun k h => glued q₃ (q h) (U h) k, fun k => 4 ^ (k + 1) / (5 / 4 / q₃ ^ (k + 1)) + G₀ k * (4 / 3), h00, b1.trans h11, c0,
    (mul_le_mul ccl b1 h00.le cl0.le).trans ch, C0, fun h h0 hh => HR h h0 (hh.trans b1), fun k h => measurable_glued (mq h) (mU h),
    fun k h h0 hh z hz => ?_, fun c' => ?_⟩
  · -- the distance is controlled
    have w0 : 0 ≤ glued q₃ (q h) (U h) k z := glued_nonneg q30 (q0 h z) (U34 h z hz)
    refine ⟨w0, ?_⟩
    have K10 : 0 < 5 / 4 / q₃ ^ (k + 1) := by positivity
    simp only
    rw [add_mul]
    rcases glued_cases (k := k) q30 (q0 h z) (U34 h z hz) with ⟨-, hs⟩ | ⟨-, hs⟩
    · have a1 : ((z.1 - Rs h) ^ 2 + z.2 ^ 2) ^ (k + 1) ≤ (4 * q h z) ^ (k + 1) := pow_le_pow_left₀ (by positivity) (q4 h z) _
      have a2 : 4 ^ (k + 1) / (5 / 4 / q₃ ^ (k + 1)) * glued q₃ (q h) (U h) k z = (4 * q h z) ^ (k + 1) := by
        have e : ∀ K x y : ℝ, K ≠ 0 → x / K * (K * y) = x * y := fun K x y hK => by field_simp
        rw [hs, mul_pow]
        exact e _ _ _ K10.ne'
      have a3 : 0 ≤ G₀ k * (4 / 3) * glued q₃ (q h) (U h) k z := mul_nonneg (mul_nonneg (G00 k).le (by norm_num)) w0
      rw [a2]; linarith
    · have a1 := qg k h h0 hh z hz
      have a2 := mul_le_mul_of_nonneg_left (U3 h z hz) (G00 k).le
      rw [← hs] at a2
      have a3 : 0 ≤ 4 ^ (k + 1) / (5 / 4 / q₃ ^ (k + 1)) * glued q₃ (q h) (U h) k z := by positivity
      linarith
  · -- one step
    obtain ⟨D₁, HO⟩ := HO c'
    refine ⟨max (Dc c') D₁, fun k => ?_⟩
    obtain ⟨Cl, Cl0, HL⟩ := HL c' k
    obtain ⟨K₁, hK1⟩ : ∃ K₁, K₁ = 5 / 4 / q₃ ^ (k + 1) := ⟨_, rfl⟩
    have K10 : 0 < K₁ := by rw [hK1]; positivity
    refine ⟨K₁ * Cl, by positivity, ?_⟩
    intro E _ _ _ _ _ K h σ d κ ν P NK hh hD s
    have h0 := P.par.h0
    have h1 : h ≤ 1 := (hh.trans b1).trans h11
    have d0 := P.dpos
    have NS : Ns K c' d := Ns.of_le NK d0.le P.par.hD ((le_max_left _ _).trans hD)
    have mstep : Measurable fun ω : E × E => obs (stepK h σ d κ ν K (s, ω)) :=
      measurable_obs.comp (measurable_stepK.comp measurable_prodMk_left)
    obtain ⟨O1, O2⟩ := HO E K h σ d κ ν P NS (hh.trans b2) ((le_max_right _ _).trans hD) (Rs h) (HR h h0 (hh.trans b1)).1 s
    have eU : ∀ z, outer γn Γ l G h z = U h z := fun z => by rw [hU]
    have ef : ∀ z, farF (72 / γn) (1 / 16) l h z = f h z := fun z => by rw [hf]
    simp only [eU, ef] at O1 O2
    have hz := obs_le s
    have mW : Measurable (glued q₃ (q h) (U h) k) := measurable_glued (mq h) (mU h)
    have iW : Integrable (fun ω => glued q₃ (q h) (U h) k (obs (stepK h σ d κ ν K (s, ω)))) (NL E) := by
      refine O1.mono' (mW.comp mstep).aestronglyMeasurable (.of_forall fun ω => ?_)
      rw [Real.norm_of_nonneg (glued_nonneg q30 (q0 h _) (U34 h _ (obs_le _)))]; exact glued_le _
    refine ⟨iW, ?_⟩
    have hCl : 0 ≤ K₁ * Cl * (h / (d ^ 2) ^ (k + 1)) := by positivity
    have w0 : 0 ≤ glued q₃ (q h) (U h) k (obs s) := glued_nonneg q30 (q0 h _) (U34 h _ hz)
    rcases glued_cases (k := k) q30 (q0 h (obs s)) (U34 h (obs s) hz) with ⟨hs, eW⟩ | ⟨hs, eW⟩
    · -- near the fixed point
      have x1 := q4 h (obs s)
      have x2 : ((obs s).1 - Rs h) ^ 2 + (obs s).2 ^ 2 ≤ (r / 2) ^ 2 := by rw [hq3] at hs; linarith
      have x3 : |(obs s).1 - Rs h| ≤ r / 2 := abs_le_of_sq_le_sq (by linarith [sq_nonneg (obs s).2]) (by positivity)
      have x4 : |(obs s).2| ≤ r / 2 := abs_le_of_sq_le_sq (by linarith [sq_nonneg ((obs s).1 - Rs h)]) (by positivity)
      have x5 : |(obs s).1 - 1| ≤ r := by
        have := abs_sub_le (obs s).1 (Rs h) 1; linarith [hRr h h0 hh]
      have x6 : (obs s).1 = ‖s.1‖ ^ 2 := rfl
      have nX : ‖s.1‖ ≤ 3 / 2 := by
        have : ‖s.1‖ ^ 2 ≤ 2 := by rw [← x6]; have := (abs_le.mp x5).2; linarith
        exact (abs_le_of_sq_le_sq' (by norm_num; linarith) (by norm_num)).2
      have L := HL E K h σ d κ ν P NS (hh.trans b1) s x5 (x4.trans (by linarith))
      have eq' : ∀ z, qf θ (z.1 - Rs h) z.2 = q h z := fun z => by rw [hq]
      simp only [eq'] at L
      have fs : ∀ ω : E × E, f h (obs (stepK h σ d κ ν K (s, ω))) = 1 ∧ U h (obs (stepK h σ d κ ν K (s, ω))) ≤ 5 / 4 := fun ω => by
        have y1 : ‖(stepK h σ d κ ν K (s, ω)).1 - s.1‖ ≤ h := DstarCore.step_norm h0.le s _
        have y2 := norm_sub_norm_le (stepK h σ d κ ν K (s, ω)).1 s.1
        have y3 : √(obs (stepK h σ d κ ν K (s, ω))).1 = ‖(stepK h σ d κ ν K (s, ω)).1‖ := sqrt_sq (norm_nonneg _)
        exact ff h h0 hh _ (obs_le _) (by rw [y3]; linarith)
      have iq : Integrable (fun ω => q h (obs (stepK h σ d κ ν K (s, ω))) ^ (k + 1)) (NL E) := by
        refine integrable_bdd (((mq h).pow_const _).comp mstep) ⟨2 ^ (k + 1) * G₀ k, fun ω => ?_⟩
        rw [abs_of_nonneg (pow_nonneg (q0 h _) _)]
        have a1 : q h (obs (stepK h σ d κ ν K (s, ω))) ≤ 2 * (((obs (stepK h σ d κ ν K (s, ω))).1 - Rs h) ^ 2 +
            (obs (stepK h σ d κ ν K (s, ω))).2 ^ 2) := by
          rw [hq]; simp only; rw [← half]; exact qp_le θ0.le θ1 (by norm_num) _ _
        have a2 := qg k h h0 hh _ (obs_le (stepK h σ d κ ν K (s, ω)))
        rw [(fs ω).1, mul_one] at a2
        refine (pow_le_pow_left₀ (q0 h _) a1 _).trans ?_
        rw [mul_pow]; gcongr
      have M : ∫ ω, glued q₃ (q h) (U h) k (obs (stepK h σ d κ ν K (s, ω))) ∂NL E ≤
          K₁ * ∫ ω, q h (obs (stepK h σ d κ ν K (s, ω))) ^ (k + 1) ∂NL E := by
        rw [← integral_const_mul, hK1]
        exact integral_mono iW (iq.const_mul _) fun ω => glued_pow q30 (fs ω).2
      have a1 := mul_le_mul_of_nonneg_left L K10.le
      have a2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ccl h0.le) w0
      rw [← hK1] at eW
      rw [eW] at a2
      show ∫ ω, glued q₃ (q h) (U h) k (obs (stepK h σ d κ ν K (s, ω))) ∂NL E ≤
        (1 - c * h) * glued q₃ (q h) (U h) k (obs s) + K₁ * Cl * (h / (d ^ 2) ^ (k + 1))
      rw [eW]; linarith
    · -- away from the fixed point
      have M : ∫ ω, glued q₃ (q h) (U h) k (obs (stepK h σ d κ ν K (s, ω))) ∂NL E ≤ ∫ ω, U h (obs (stepK h σ d κ ν K (s, ω))) ∂NL E :=
        integral_mono iW O1 fun ω => glued_le _
      have O3 := O2 (by rw [hq] at hs; exact hs)
      have O4 : c * U h (obs s) ≤ c₈ * f h (obs s) := by
        calc c * U h (obs s) ≤ c * (g * f h (obs s)) := mul_le_mul_of_nonneg_left (U4 h _ hz) c0.le
          _ = c * g * f h (obs s) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right cc8 (by linarith [f1 h (obs s)])
      have O5 := mul_le_mul_of_nonneg_left O4 h0.le
      show ∫ ω, glued q₃ (q h) (U h) k (obs (stepK h σ d κ ν K (s, ω))) ∂NL E ≤
        (1 - c * h) * glued q₃ (q h) (U h) k (obs s) + K₁ * Cl * (h / (d ^ 2) ^ (k + 1))
      rw [eW]; linarith

end RTS.OneFunctionOfState
