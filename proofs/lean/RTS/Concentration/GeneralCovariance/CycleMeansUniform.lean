import RTS.Concentration.GeneralCovariance.CycleMeansOneStep
import RTS.Dynamics.GaussianPlane.ExponentialWeightsOnFlow

/-!
# Full refreshes: all statements with constants that do not depend on the step (`thm:uniform` for trajectories, `ass:C`)

`uniform_refreshed` adds the means to `StepUCycle.refreshed`: under every stationary law of the trajectory ends the means of
`|X|²/D - R_σ` and of `X·u/√D` are `O(1/D)`, at the ends and at every step after a refresh. The two means follow the linearized
limit map (`mean_rec`), its quadratic form contracts along the trajectory, and the mean of `X·u` vanishes after a refresh. -/

open MeasureTheory Measure Real ProbabilityTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.StepUCycleMean

open Sampler NoisyStep DstarNear StepMoments StepDrift LyapunovStep LocalContraction DstarState DstarJoint DstarMean
  DstarMeanRate DstarQuad CoordDrift CoordPath CoordCycleChain StepUCycle
open StepUNoise StepUObs StepUQuad StepUCycleLin
open CoordNoise (Nrm)

/-! ### Integrals over the law after one step -/

theorem law_integral {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω] {ν : Measure S} {P : Measure Ω}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure P] {Φ : S × Ω → S} (mΦ : Measurable Φ) {f : S → ℝ} (mf : Measurable f)
    {B : ℝ} (hB : ∀ s, |f s| ≤ B) : Integrable f ν ∧ Integrable (fun s => ∫ ω, f (Φ (s, ω)) ∂P) ν ∧
      ∫ s, f s ∂law Φ P ν = ∫ s, ∫ ω, f (Φ (s, ω)) ∂P ∂ν := by
  have mc : Measurable fun p : S × Ω => f (Φ (p.1, p.2)) := mf.comp mΦ
  have ic : Integrable (fun p : S × Ω => f (Φ (p.1, p.2))) (ν.prod P) := integrable_bdd mc ⟨B, fun p => hB _⟩
  refine ⟨integrable_bdd mf ⟨B, hB⟩, ic.integral_prod_left, ?_⟩
  rw [law, integral_map mΦ.aemeasurable mf.aestronglyMeasurable]
  exact integral_prod _ ic

section coord
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A second moment gives integrability and the second moment as a Bochner integral. -/
theorem sq_of_lp {ν : Measure (E × Dir E)} {R C d : ℝ} (C0 : 0 ≤ C) (d0 : 0 < d)
    (M : ∫⁻ s, ENNReal.ofReal (rad R (obs s) ^ (2 : ℝ)) ∂ν ≤ ENNReal.ofReal (C * (1 / d) ^ (2 : ℝ))) :
    Integrable (fun s => ((obs s).1 - R) ^ 2 + (obs s).2 ^ 2) ν ∧ ∫ s, (((obs s).1 - R) ^ 2 + (obs s).2 ^ 2) ∂ν ≤ C / d ^ 2 := by
  have mo := measurable_obs (E := E)
  have mq : Measurable fun s : E × Dir E => ((obs s).1 - R) ^ 2 + (obs s).2 ^ 2 := by fun_prop
  have e1 : ∀ s : E × Dir E, rad R (obs s) ^ (2 : ℝ) = ((obs s).1 - R) ^ 2 + (obs s).2 ^ 2 := fun s => by
    rw [rpow_two, rad_sq]
  simp only [e1] at M
  have e2 : C * (1 / d) ^ (2 : ℝ) = C / d ^ 2 := by rw [rpow_two, one_div, inv_pow]; rfl
  rw [e2] at M
  have n0 : ∀ s : E × Dir E, 0 ≤ ((obs s).1 - R) ^ 2 + (obs s).2 ^ 2 := fun s => by positivity
  have iq : Integrable (fun s : E × Dir E => ((obs s).1 - R) ^ 2 + (obs s).2 ^ 2) ν := by
    refine ⟨mq.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall n0)]
    exact M.trans_lt ENNReal.ofReal_lt_top
  refine ⟨iq, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal iq (.of_forall n0)] at M
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp M

/-- The means of the coordinates and of the cut-off coordinates differ by at most a multiple of the second moment. -/
theorem coord_diff {ν : Measure (E × Dir E)} [IsProbabilityMeasure ν] {R₀ : ℝ} (hR : |R₀ - 1| ≤ 1 / 4)
    (iq : Integrable (fun s => ((obs s).1 - R₀) ^ 2 + (obs s).2 ^ 2) ν) :
    Integrable (fun s => (obs s).1) ν ∧ Integrable (fun s => (obs s).2) ν ∧
      |∫ s, (obs s).1 ∂ν - ∫ s, V2 (obs s) ∂ν| ≤ 24 * ∫ s, (((obs s).1 - R₀) ^ 2 + (obs s).2 ^ 2) ∂ν ∧
      |∫ s, (obs s).2 ∂ν - ∫ s, V1 (obs s) ∂ν| ≤ 24 * ∫ s, (((obs s).1 - R₀) ^ 2 + (obs s).2 ^ 2) ∂ν := by
  have mo := measurable_obs (E := E)
  have iu : Integrable (fun s : E × Dir E => (obs s).1 - R₀) ν := by
    refine ((integrable_const (1 : ℝ)).add iq).mono' (by fun_prop) (.of_forall fun s => ?_)
    rw [Real.norm_eq_abs]
    change |(obs s).1 - R₀| ≤ 1 + (((obs s).1 - R₀) ^ 2 + (obs s).2 ^ 2)
    nlinarith [sq_abs ((obs s).1 - R₀), sq_nonneg (|(obs s).1 - R₀| - 1), sq_nonneg (obs s).2]
  have iv : Integrable (fun s : E × Dir E => (obs s).2) ν := by
    refine ((integrable_const (1 : ℝ)).add iq).mono' (by fun_prop) (.of_forall fun s => ?_)
    rw [Real.norm_eq_abs]
    change |(obs s).2| ≤ 1 + (((obs s).1 - R₀) ^ 2 + (obs s).2 ^ 2)
    nlinarith [sq_abs (obs s).2, sq_nonneg (|(obs s).2| - 1), sq_nonneg ((obs s).1 - R₀)]
  have iR : Integrable (fun s : E × Dir E => (obs s).1) ν := by
    have := iu.add (integrable_const R₀)
    refine this.congr (.of_forall fun s => ?_)
    simp
  have m1 : Measurable fun s : E × Dir E => V1 (obs s) := contDiff_V1.continuous.measurable.comp mo
  have m2 : Measurable fun s : E × Dir E => V2 (obs s) := contDiff_V2.continuous.measurable.comp mo
  have i1 : Integrable (fun s : E × Dir E => V1 (obs s)) ν := integrable_bdd m1 ⟨4, fun s => (cut_bdd (obs_le s)).1⟩
  have i2 : Integrable (fun s : E × Dir E => V2 (obs s)) ν := integrable_bdd m2 ⟨4, fun s => (cut_bdd (obs_le s)).2⟩
  refine ⟨iR, iv, ?_, ?_⟩
  · rw [← integral_sub iR i2, ← integral_const_mul]
    exact (abs_integral_le_integral_abs).trans
      (integral_mono (iR.sub i2).abs (iq.const_mul 24) fun s => (cut_diff hR).1)
  · rw [← integral_sub iv i1, ← integral_const_mul]
    exact (abs_integral_le_integral_abs).trans
      (integral_mono (iv.sub i1).abs (iq.const_mul 24) fun s => (cut_diff hR).2)

end coord

/-! ### One step -/

set_option maxHeartbeats 1000000 in
/-- **The means follow the linearized limit map.** The form of the two means contracts by `1 - θ h/32` in every step, up to
`A h X²` for `1/D + E|z - z*|² ≤ X`. -/
theorem mean_rec {γn C₀ θ a₀ : ℝ} (hγ : 0 < γn) (C00 : 0 ≤ C₀) (θ0 : 0 < θ) (θ1 : θ ≤ 1 / 2)
    (θ2 : θ * (2 + (γn + 0) ^ 2 / 2) ≤ γn) (θ3 : θ * (1 / a₀ + 30) ≤ 1 / 2) : ∃ h₁ : ℝ, 0 < h₁ ∧ h₁ ≤ 1 ∧ C₀ * h₁ ≤ 1 / 4 ∧
    ∀ c' : ℝ, ∃ A, 0 ≤ A ∧ ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E] (N : E →L[ℝ] E) (h σ d κ : ℝ), Reg E γn 0 h σ d κ 0 → Ns N c' d → h ≤ h₁ →
      ∀ R₀ : ℝ, |R₀ - 1| ≤ C₀ * h → Fl h σ 0 (R₀, 0) = (R₀, 0) → ∀ ν : Measure (E × Dir E), IsProbabilityMeasure ν →
      Integrable (fun s => ((obs s).1 - R₀) ^ 2 + (obs s).2 ^ 2) ν →
      ∀ X : ℝ, 1 / d ^ 2 + ∫ s, (((obs s).1 - R₀) ^ 2 + (obs s).2 ^ 2) ∂ν ≤ X →
      ∀ τ τ' : ℝ, 0 ≤ τ → τ ≤ τ' → τ' ≤ 1 → τ' - τ ≤ h / a₀ →
        qp (1 / 2 + τ' * (θ ^ 2 / 4)) θ (∫ s, V2 (obs s) ∂law (stepK h σ d κ 0 N) (NL E) ν - R₀)
            (∫ s, V1 (obs s) ∂law (stepK h σ d κ 0 N) (NL E) ν) ≤
          (1 - θ / 32 * h) * qp (1 / 2 + τ * (θ ^ 2 / 4)) θ (∫ s, V2 (obs s) ∂ν - R₀) (∫ s, V1 (obs s) ∂ν) +
            h * (A * X ^ 2) := by
  obtain ⟨ha, Ck, ha0, ha1, Ck0, ha4, EX, HP⟩ := pointwise hγ C00
  obtain ⟨r, hl, Cl, Rs, r0, r1, hl0, hl1, Cl0, Clr, HL⟩ := local_map hγ le_rfl θ0 θ1 θ2
  obtain ⟨ru, hu, ru0, hu0, HU⟩ := DstarUniform.orbit_unique hγ
  obtain ⟨h₁, eh⟩ : ∃ h₁, h₁ = min (min ha hl) (min hu (min (r / (2 * (C₀ + 1))) (min (ru / (C₀ + 1)) (ru / (Cl + 1))))) :=
    ⟨_, rfl⟩
  have b1 : h₁ ≤ ha := by rw [eh]; exact (min_le_left _ _).trans (min_le_left _ _)
  have b2 : h₁ ≤ hl := by rw [eh]; exact (min_le_left _ _).trans (min_le_right _ _)
  have b3 : h₁ ≤ hu := by rw [eh]; exact (min_le_right _ _).trans (min_le_left _ _)
  have b4 : h₁ ≤ r / (2 * (C₀ + 1)) := by
    rw [eh]; exact ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have b5 : h₁ ≤ ru / (C₀ + 1) := by
    rw [eh]; exact (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have b6 : h₁ ≤ ru / (Cl + 1) := by
    rw [eh]; exact (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at b4 b5 b6
  refine ⟨h₁, by rw [eh]; positivity, b1.trans ha1, (mul_le_mul_of_nonneg_left b1 C00).trans ha4, fun c' => ?_⟩
  obtain ⟨A₁, A10, HP⟩ := HP c'
  obtain ⟨A₂, hA2⟩ : ∃ A₂, A₂ = A₁ + 48 + 48 * Ck := ⟨_, rfl⟩
  refine ⟨256 / θ * A₂ ^ 2, by positivity, ?_⟩
  intro E _ _ _ _ _ N h σ d κ P NK hh R₀ hR hF ν pν iq X hX τ τ' t0 t1 t2 t3
  have h0 := P.par.h0
  have h1 : h ≤ 1 := (hh.trans b1).trans ha1
  have mono : ∀ {x y : ℝ}, 0 ≤ x → h₁ * (x + 1) ≤ y → x * h ≤ y := fun {x y} x0 k => by
    have := mul_le_mul_of_nonneg_left hh x0
    have : 0 ≤ h₁ := h0.le.trans hh
    linarith
  have hRr : |R₀ - 1| ≤ r / 2 := hR.trans (mono C00 (by linarith))
  have hR4 : |R₀ - 1| ≤ 1 / 4 := hR.trans ((mul_le_mul_of_nonneg_left (hh.trans b1) C00).trans ha4)
  obtain ⟨a1, a2, a3, a4⟩ := HL h h0 (hh.trans b2)
  -- the fixed point is the one of the local lemma
  have eR : Rs h = R₀ := by
    refine HU h σ σ 0 0 (Rs h) R₀ h0 (hh.trans b3) P.hs P.hs (a1.trans (mono Cl0 b6)) (hR.trans (mono C00 b5)) ?_ hF
    simp only [Fl]; rw [P.s_eq, a2, a3]
  rw [eR] at a4
  have hK : LocalContraction.KK γn h R₀ 0 = 1 := by
    have e := congrArg Prod.fst hF
    simp only [Fl] at e
    rw [P.s_eq, F1_eq] at e
    have h2 : 0 < h ^ 2 := by positivity
    have : h ^ 2 * (1 - LocalContraction.KK γn h R₀ 0) = 0 := by linarith
    rcases mul_eq_zero.mp this with h3 | h3 <;> linarith
  obtain ⟨l, m, hE⟩ := EX h R₀ h0 (hh.trans b1) hR hK
  have Lin := fun u v => lin_ineq r0 hRr (fun R Q k1 k2 => a4 0 R Q le_rfl le_rfl k1 k2) hE.ex u v
  have PT := HP E N h σ d κ P NK (hh.trans b1) R₀ l m hR hE
  -- integrals
  have mo := measurable_obs (E := E)
  have m1 : Measurable fun s : E × Dir E => V1 (obs s) := contDiff_V1.continuous.measurable.comp mo
  have m2 : Measurable fun s : E × Dir E => V2 (obs s) := contDiff_V2.continuous.measurable.comp mo
  obtain ⟨i1, j1, e1⟩ := law_integral (ν := ν) (P := NL E) (Φ := stepK h σ d κ 0 N) measurable_stepK m1
    fun s => (cut_bdd (obs_le s)).1
  obtain ⟨i2, j2, e2⟩ := law_integral (ν := ν) (P := NL E) (Φ := stepK h σ d κ 0 N) measurable_stepK m2
    fun s => (cut_bdd (obs_le s)).2
  obtain ⟨iR, iv, d1, d2⟩ := coord_diff hR4 iq
  have iu : Integrable (fun s : E × Dir E => (obs s).1 - R₀) ν := iR.sub (integrable_const _)
  have iL : Integrable (fun s : E × Dir E => l * ((obs s).1 - R₀) + m * (obs s).2) ν := (iu.const_mul l).add (iv.const_mul m)
  have eu : ∫ s, ((obs s).1 - R₀) ∂ν = ∫ s, (obs s).1 ∂ν - R₀ := by rw [integral_sub iR (integrable_const _)]; simp
  have eL : ∫ s, (l * ((obs s).1 - R₀) + m * (obs s).2) ∂ν = l * (∫ s, (obs s).1 ∂ν - R₀) + m * ∫ s, (obs s).2 ∂ν := by
    rw [integral_add (iu.const_mul l) (iv.const_mul m), integral_const_mul, integral_const_mul, eu]
  have iB : Integrable (fun s : E × Dir E => A₁ * h * (1 / d ^ 2 + (((obs s).1 - R₀) ^ 2 + (obs s).2 ^ 2))) ν :=
    ((integrable_const (1 / d ^ 2)).add iq).const_mul _
  have eB : ∫ s, A₁ * h * (1 / d ^ 2 + (((obs s).1 - R₀) ^ 2 + (obs s).2 ^ 2)) ∂ν =
      A₁ * h * (1 / d ^ 2 + ∫ s, (((obs s).1 - R₀) ^ 2 + (obs s).2 ^ 2) ∂ν) := by
    rw [integral_const_mul, integral_add (integrable_const _) iq]; simp
  have M0 : 0 ≤ ∫ s, (((obs s).1 - R₀) ^ 2 + (obs s).2 ^ 2) ∂ν := integral_nonneg fun s => by positivity
  have i0 : 0 ≤ 1 / d ^ 2 := by positivity
  have n1 : Integrable (fun s : E × Dir E => ∫ ω, V1 (obs (stepK h σ d κ 0 N (s, ω))) ∂NL E - V1 (obs s)) ν := j1.sub i1
  have n2 : Integrable (fun s : E × Dir E => ∫ ω, V2 (obs (stepK h σ d κ 0 N (s, ω))) ∂NL E - V2 (obs s)) ν := j2.sub i2
  have G1 : |∫ s, V1 (obs s) ∂law (stepK h σ d κ 0 N) (NL E) ν - ∫ s, V1 (obs s) ∂ν +
      h * (l * (∫ s, (obs s).1 ∂ν - R₀) + m * ∫ s, (obs s).2 ∂ν)| ≤ A₁ * h * X := by
    have e : ∫ s, V1 (obs s) ∂law (stepK h σ d κ 0 N) (NL E) ν - ∫ s, V1 (obs s) ∂ν +
        h * (l * (∫ s, (obs s).1 ∂ν - R₀) + m * ∫ s, (obs s).2 ∂ν) =
          ∫ s, (∫ ω, V1 (obs (stepK h σ d κ 0 N (s, ω))) ∂NL E - V1 (obs s) +
            h * (l * ((obs s).1 - R₀) + m * (obs s).2)) ∂ν := by
      rw [integral_add n1 (iL.const_mul h), integral_sub j1 i1, integral_const_mul, eL, e1]
    rw [e]
    refine (abs_integral_le_integral_abs).trans ((integral_mono (n1.add (iL.const_mul h)).abs iB
      fun s => (PT s).1).trans ?_)
    rw [eB]; exact mul_le_mul_of_nonneg_left hX (by positivity)
  have G2 : |∫ s, V2 (obs s) ∂law (stepK h σ d κ 0 N) (NL E) ν - ∫ s, V2 (obs s) ∂ν -
      h * (2 * ∫ s, (obs s).2 ∂ν - h * (l * (∫ s, (obs s).1 ∂ν - R₀) + m * ∫ s, (obs s).2 ∂ν))| ≤ A₁ * h * X := by
    have i3 : Integrable (fun s : E × Dir E => 2 * (obs s).2 - h * (l * ((obs s).1 - R₀) + m * (obs s).2)) ν :=
      (iv.const_mul 2).sub (iL.const_mul h)
    have e : ∫ s, V2 (obs s) ∂law (stepK h σ d κ 0 N) (NL E) ν - ∫ s, V2 (obs s) ∂ν -
        h * (2 * ∫ s, (obs s).2 ∂ν - h * (l * (∫ s, (obs s).1 ∂ν - R₀) + m * ∫ s, (obs s).2 ∂ν)) =
          ∫ s, (∫ ω, V2 (obs (stepK h σ d κ 0 N (s, ω))) ∂NL E - V2 (obs s) - h * (2 * (obs s).2 - h * (l * ((obs s).1 - R₀) +
            m * (obs s).2))) ∂ν := by
      rw [integral_sub n2 (i3.const_mul h), integral_sub j2 i2, integral_const_mul,
        integral_sub (iv.const_mul 2) (iL.const_mul h), integral_const_mul, integral_const_mul, eL, e2]
    rw [e]
    refine (abs_integral_le_integral_abs).trans ((integral_mono (n2.sub (i3.const_mul h)).abs iB
      fun s => (PT s).2).trans ?_)
    rw [eB]; exact mul_le_mul_of_nonneg_left hX (by positivity)
  -- compare with the linearization at the means of the cut-off coordinates
  generalize ∫ s, V1 (obs s) ∂law (stepK h σ d κ 0 N) (NL E) ν = b' at *
  generalize ∫ s, V2 (obs s) ∂law (stepK h σ d κ 0 N) (NL E) ν = a' at *
  generalize ∫ s, V1 (obs s) ∂ν = b at *
  generalize ∫ s, V2 (obs s) ∂ν = a at *
  generalize ∫ s, (obs s).1 ∂ν = x at *
  generalize ∫ s, (obs s).2 ∂ν = y at *
  generalize ∫ s, (((obs s).1 - R₀) ^ 2 + (obs s).2 ^ 2) ∂ν = M at *
  have MX : 24 * M ≤ 24 * X := by linarith
  have X0 : 0 ≤ X := by linarith
  have w : |l * (x - a) + m * (y - b)| ≤ 48 * Ck * X := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [hE.l0] : 0 ≤ l)]
    have y1 := mul_le_mul hE.l1 (d1.trans MX) (abs_nonneg _) Ck0
    have y2 := mul_le_mul hE.m1 (d2.trans MX) (abs_nonneg _) Ck0
    linarith
  have ea : |a' - R₀ - Lx h l m (a - R₀) b| ≤ h * (A₂ * X) := by
    have e : a' - R₀ - Lx h l m (a - R₀) b = (a' - a - h * (2 * y - h * (l * (x - R₀) + m * y))) +
        h * (2 * (y - b) - h * (l * (x - a) + m * (y - b))) := by unfold Lx; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul h, abs_of_pos h0]
    have k : |2 * (y - b) - h * (l * (x - a) + m * (y - b))| ≤ 48 * X + 48 * Ck * X := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul h, abs_two, abs_of_pos h0]
      have := mul_le_mul h1 w (abs_nonneg _) zero_le_one
      linarith [d2.trans MX]
    have := mul_le_mul_of_nonneg_left k h0.le
    rw [hA2]; linarith
  have eb : |b' - Ly h l m (a - R₀) b| ≤ h * (A₂ * X) := by
    have e : b' - Ly h l m (a - R₀) b = (b' - b + h * (l * (x - R₀) + m * y)) - h * (l * (x - a) + m * (y - b)) := by
      unfold Ly; ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul h, abs_of_pos h0]
    have := mul_le_mul_of_nonneg_left w h0.le
    have : 0 ≤ h * (48 * X) := by positivity
    rw [hA2]; linarith
  refine (quad_rec θ0 θ1 θ3 h0 h1 t0 t1 t2 t3 Lin ea eb).trans (le_of_eq ?_)
  ring

/-- A recursion with the factor `1 - c h` and errors `h Y`. -/
theorem iter_rec {y : ℕ → ℝ} {c h Y : ℝ} (c0 : 0 < c) (ch : c * h ≤ 1) (Y0 : 0 ≤ Y)
    (H : ∀ j, y (j + 1) ≤ (1 - c * h) * y j + h * Y) (j : ℕ) : y j ≤ (1 - c * h) ^ j * y 0 + Y / c := by
  induction j with
  | zero => rw [pow_zero, one_mul]; linarith [div_nonneg Y0 c0.le]
  | succ j ih =>
    have := mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ 1 - c * h)
    have e : (1 - c * h) * ((1 - c * h) ^ j * y 0 + Y / c) + h * Y = (1 - c * h) ^ (j + 1) * y 0 + Y / c := by
      field_simp; ring
    linarith [H j]

end RTS.StepUCycleMean
