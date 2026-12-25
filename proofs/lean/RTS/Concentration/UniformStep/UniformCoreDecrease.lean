import RTS.Concentration.UniformStep.UniformObservables
import RTS.Concentration.UniformStep.FlowLyapunovNoLog

/-!
# Decrease of the bounded Lyapunov function over one noisy step (`lem:unif-core`, used for `thm:uniform`)
-/

open MeasureTheory Measure Real ProbabilityTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace RTS.DstarCore

open Sampler NoisyStep DstarNear StepMoments LyapunovStep DstarState DstarObs DstarFlow

/-- The mean of a smooth function of two variables that are near `a` and `b`. -/
theorem near_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {f g : Ω → ℝ} {a b ε C l m : ℝ}
    {K K' : ℕ → ℝ} {V : ℝ × ℝ → ℝ} (hf : Near P ε K f a) (hg : Near P ε K' g b) (mV : Measurable V) (ε0 : 0 ≤ ε)
    (hl : |l| ≤ C) (hm : |m| ≤ C)
    (h : ∀ ω, |V (f ω, g ω) - V (a, b) - (l * (f ω - a) + m * (g ω - b))| ≤ C * ((f ω - a) ^ 2 + (g ω - b) ^ 2)) :
    ∫ ω, V (f ω, g ω) ∂P ≤ V (a, b) + C * (|K 0| + |K' 0| + |K 1| + |K' 1|) * ε := by
  have C0 := (abs_nonneg _).trans hl
  have i1 : Integrable (fun ω => f ω - a) P := hf.integrable.sub (integrable_const _)
  have i2 : Integrable (fun ω => g ω - b) P := hg.integrable.sub (integrable_const _)
  have i1' : Integrable (fun ω => l * (f ω - a)) P := i1.const_mul _
  have i2' : Integrable (fun ω => m * (g ω - b)) P := i2.const_mul _
  have q1 := hf.integrable_pow 2
  have q2 := hg.integrable_pow 2
  have iq : Integrable (fun ω => C * ((f ω - a) ^ 2 + (g ω - b) ^ 2)) P := (q1.add q2).const_mul _
  have il : Integrable (fun ω => l * (f ω - a) + m * (g ω - b)) P := i1'.add i2'
  have ic : Integrable (fun ω => V (a, b) + (l * (f ω - a) + m * (g ω - b))) P := (integrable_const _).add il
  have ir : Integrable (fun ω => V (a, b) + (l * (f ω - a) + m * (g ω - b)) + C * ((f ω - a) ^ 2 + (g ω - b) ^ 2)) P :=
    ic.add iq
  have mf := hf.meas
  have mg := hg.meas
  have mVf : Measurable fun ω => V (f ω, g ω) := mV.comp (mf.prodMk mg)
  have iV : Integrable (fun ω => V (f ω, g ω)) P := by
    have il' : Integrable (fun ω => ‖V (a, b) + (l * (f ω - a) + m * (g ω - b))‖ + C * ((f ω - a) ^ 2 + (g ω - b) ^ 2)) P :=
      ic.norm.add iq
    refine il'.mono' mVf.aestronglyMeasurable (.of_forall fun ω => ?_)
    have h1 := h ω
    have h2 := abs_add_le (V (f ω, g ω) - V (a, b) - (l * (f ω - a) + m * (g ω - b)))
      (V (a, b) + (l * (f ω - a) + m * (g ω - b)))
    rw [show V (f ω, g ω) - V (a, b) - (l * (f ω - a) + m * (g ω - b)) + (V (a, b) + (l * (f ω - a) + m * (g ω - b))) =
      V (f ω, g ω) by ring] at h2
    rw [Real.norm_eq_abs, Real.norm_eq_abs]; linarith
  calc ∫ ω, V (f ω, g ω) ∂P ≤
        ∫ ω, (V (a, b) + (l * (f ω - a) + m * (g ω - b)) + C * ((f ω - a) ^ 2 + (g ω - b) ^ 2)) ∂P :=
        integral_mono iV ir fun ω => by have := (abs_le.mp (h ω)).2; simp only; linarith
    _ = V (a, b) + (l * (∫ ω, f ω ∂P - a) + m * (∫ ω, g ω ∂P - b)) +
        C * (∫ ω, (f ω - a) ^ 2 ∂P + ∫ ω, (g ω - b) ^ 2 ∂P) := by
        rw [integral_add ic iq, integral_add (integrable_const _) il, integral_add i1' i2', integral_const_mul,
          integral_const_mul, integral_const_mul, integral_add q1 q2, integral_sub hf.integrable (integrable_const _),
          integral_sub hg.integrable (integrable_const _)]; simp
    _ ≤ _ := by
        have d1 : |∫ ω, f ω ∂P - a| ≤ |K 0| * ε := hf.mean.trans (mul_le_mul_of_nonneg_right (le_abs_self _) ε0)
        have d2 : |∫ ω, g ω ∂P - b| ≤ |K' 0| * ε := hg.mean.trans (mul_le_mul_of_nonneg_right (le_abs_self _) ε0)
        have d3 := hf.sq_le.trans (mul_le_mul_of_nonneg_right (le_abs_self _) ε0)
        have d4 := hg.sq_le.trans (mul_le_mul_of_nonneg_right (le_abs_self _) ε0)
        have u1 := mul_le_mul hl d1 (abs_nonneg _) C0
        have u2 := mul_le_mul hm d2 (abs_nonneg _) C0
        rw [← abs_mul] at u1 u2
        have u3 := mul_le_mul_of_nonneg_left (add_le_add d3 d4) C0
        linarith [le_abs_self (l * (∫ ω, f ω ∂P - a)), le_abs_self (m * (∫ ω, g ω ∂P - b))]

theorem step_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {h σ d κ ν : ℝ} (h0 : 0 ≤ h)
    (s : E × Dir E) (ω : E × E) : ‖(step h σ d κ ν s ω).1 - s.1‖ ≤ h := by
  have e : (step h σ d κ ν s ω).1 - s.1 = (h / 2) • ((s.2 : E) + (dirK h σ d κ s.1 s.2 ω.1 : E)) := by
    simp only [step, mid]; module
  rw [e, norm_smul, Real.norm_of_nonneg (by positivity)]
  have := norm_add_le (s.2 : E) (dirK h σ d κ s.1 s.2 ω.1 : E)
  rw [unit_dir, unit_dir] at this
  nlinarith

set_option maxHeartbeats 1000000 in
/-- `V = Vc` grows by at most `C h` in one step, and decreases by `h Db - C (h² + h/D)` where it is not cut off. -/
theorem core_drift {γn Γ M₂ : ℝ} (hγ : 0 < γn) (hΓ : 0 ≤ Γ) (hM₂ : 0 ≤ M₂) : ∃ C h₁ : ℝ, 0 ≤ C ∧ 0 < h₁ ∧ h₁ ≤ 1 ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (h σ d κ ν : ℝ), Reg E γn Γ h σ d κ ν → h ≤ h₁ → ∀ s : E × Dir E,
      ∫ ω, Vc (ep γn Γ) M₂ (obs (step h σ d κ ν s ω)) ∂NL E ≤ Vc (ep γn Γ) M₂ (obs s) + C * h ∧
      ((obs s).1 < M₂ - 1 → ∫ ω, Vc (ep γn Γ) M₂ (obs (step h σ d κ ν s ω)) ∂NL E ≤
        Vc (ep γn Γ) M₂ (obs s) - h * Db γn (ep γn Γ) (obs s) + C * (h ^ 2 + h / d ^ 2)) := by
  obtain ⟨m, hm⟩ : ∃ m, m = √M₂ + 1 := ⟨_, rfl⟩
  have m1 : 1 ≤ m := by rw [hm]; linarith [sqrt_nonneg M₂]
  obtain ⟨K, K', h₂, h20, h21, N⟩ := near_obs hγ hΓ (by linarith : (1 : ℝ) ≤ m + 1)
  obtain ⟨C₁, h₃, C10, h30, h31, HF⟩ := F_flow hγ hΓ (by linarith : (0 : ℝ) ≤ m)
  obtain ⟨W, hW⟩ : ∃ W, W = 2 * m + (1 + m ^ 2 + (γn + Γ) * m) := ⟨_, rfl⟩
  have W0 : 0 ≤ W := by rw [hW]; positivity
  obtain ⟨A, hA⟩ : ∃ A, A = (m + 2) ^ 2 + W + C₁ := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = Vc (ep γn Γ) M₂ := ⟨_, rfl⟩
  have cV : ContDiff ℝ 2 V := by rw [hV]; exact contDiff_Vc _ _
  obtain ⟨C₂, C20, HV⟩ := expand_fderiv cV A
  obtain ⟨S, hS⟩ : ∃ S, S = |K 0| + |K' 0| + |K 1| + |K' 1| := ⟨_, rfl⟩
  have S0 : 0 ≤ S := by rw [hS]; positivity
  refine ⟨C₂ * W + C₂ * C₁ + C₂ * (W + C₁) ^ 2 + C₂ * S, min h₂ h₃, by positivity, by positivity,
    (min_le_left _ _).trans h21, fun E _ _ _ _ _ h σ d κ ν P hh s => ?_⟩
  rw [← hV]
  have h0 := P.par.h0
  have h1 : h ≤ 1 := (hh.trans (min_le_left _ _)).trans h21
  obtain ⟨ε0, ε1⟩ := P.eps_le h1
  have ε2 : h / d ^ 2 ≤ h := div_le_self h0.le (by linarith [P.d16])
  have hR0 : (obs s).1 = ‖s.1‖ ^ 2 := rfl
  rcases le_or_gt m ‖s.1‖ with hX | hX
  · -- the cut-off region
    have z1 : ∀ x : E, ‖x - s.1‖ ≤ h → M₂ ≤ ‖x‖ ^ 2 := fun x hx => by
      have := norm_sub_norm_le s.1 x
      rw [norm_sub_rev] at this
      have h3 : √M₂ ≤ ‖x‖ := by linarith
      calc M₂ = √M₂ ^ 2 := (sq_sqrt hM₂).symm
        _ ≤ _ := pow_le_pow_left₀ (sqrt_nonneg _) h3 2
    have z0 : M₂ ≤ (obs s).1 := z1 s.1 (by simpa using h0.le)
    have zz : ∀ ω, V (obs (step h σ d κ ν s ω)) = 0 := fun ω => by rw [hV]; exact Vc_zero (z1 _ (step_norm h0.le s ω))
    simp only [zz, integral_zero]
    refine ⟨?_, fun h => absurd z0 (by linarith)⟩
    rw [hV, Vc_zero z0, zero_add]; positivity
  -- the bounded region
  have hQ2 := obs_le s
  have hR : (obs s).1 ≤ m ^ 2 := by rw [hR0]; exact pow_le_pow_left₀ (norm_nonneg _) hX.le 2
  have R0 : 0 ≤ (obs s).1 := by rw [hR0]; positivity
  have hQ : |(obs s).2| ≤ m := abs_le_of_sq_le_sq (hQ2.trans hR) (by linarith)
  have hmid : ‖mid h s.1 s.2‖ ≤ m + 1 := by
    refine (norm_add_le _ _).trans (add_le_add hX.le ?_)
    rw [norm_smul, unit_dir, mul_one, Real.norm_of_nonneg (by positivity)]; linarith
  obtain ⟨N1, N2⟩ := N E h σ d κ ν P (hh.trans (min_le_left _ _)) s hmid
  obtain ⟨g, g0, g1, hg⟩ : ∃ g, 0 ≤ g ∧ g ≤ Γ ∧ 1 / √(1 + ν ^ 2 * d ^ 2) = 1 - g * h := by
    have r := P.rho.2
    have H := P.href
    refine ⟨(1 - 1 / √(1 + ν ^ 2 * d ^ 2)) / h, div_nonneg (by linarith) h0.le, ?_, by field_simp; ring⟩
    rw [div_le_iff₀ h0]; linarith
  obtain ⟨b1, b2⟩ := HF h g _ _ h0 (hh.trans (min_le_right _ _)) g0 g1 hQ2 hR
  obtain ⟨F, hF⟩ : ∃ F, F = Fl h σ (ν ^ 2 * d ^ 2) (obs s) := ⟨_, rfl⟩
  have e1 : F1 h (2 * γn * h) (obs s).1 (obs s).2 = F.1 := by rw [hF]; simp only [Fl, P.s_eq]
  have e2 : F2 h (2 * γn * h) (1 - g * h) (obs s).1 (obs s).2 = F.2 := by rw [hF]; simp only [Fl, P.s_eq, hg]
  rw [e1] at b1
  rw [e2] at b2
  rw [← hF] at N1 N2
  obtain ⟨z, hz⟩ : ∃ z, z = obs s := ⟨_, rfl⟩
  rw [← hz] at b1 b2 hR R0 hQ hQ2 ⊢
  obtain ⟨w, hw⟩ : ∃ w : ℝ × ℝ, w = (2 * z.2, 1 - (z.1 - z.2 ^ 2) - (γn + g) * z.2) := ⟨_, rfl⟩
  have qb := abs_le.mp hQ
  have m0 : 0 ≤ z.1 - z.2 ^ 2 := by linarith
  have w1 : |w.1| ≤ W := by
    rw [hw, hW]; simp only [abs_mul, abs_two]; nlinarith [mul_nonneg (add_pos_of_pos_of_nonneg hγ hΓ).le (by linarith : 0 ≤ m)]
  have w2 : |w.2| ≤ W := by
    have t1 : |(γn + g) * z.2| ≤ (γn + Γ) * m := by
      rw [abs_mul, abs_of_nonneg (by linarith)]; exact mul_le_mul (by linarith) hQ (abs_nonneg _) (by linarith)
    have t2 := abs_le.mp t1
    rw [hw, hW]; simp only; rw [abs_le]
    constructor <;> nlinarith [sq_nonneg z.2]
  have nw : ‖w‖ ≤ W := by rw [Prod.norm_def]; exact max_le w1 w2
  have nr : ‖F - z - h • w‖ ≤ C₁ * h ^ 2 := by
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · rw [Real.norm_eq_abs]; refine le_trans (le_of_eq ?_) b1; congr 1; rw [hw]; simp
    · rw [Real.norm_eq_abs]; refine le_trans (le_of_eq ?_) b2; congr 1; rw [hw]; simp
  have nd : ‖F - z‖ ≤ (W + C₁) * h := by
    have h2 : ‖F - z‖ ≤ ‖F - z - h • w‖ + ‖h • w‖ := by
      have := norm_add_le (F - z - h • w) (h • w); rwa [sub_add_cancel] at this
    rw [norm_smul, Real.norm_of_nonneg h0.le] at h2
    have h3 := mul_le_mul_of_nonneg_left nw h0.le
    have h4 : C₁ * h ^ 2 ≤ C₁ * h := by gcongr; nlinarith
    linarith
  have m2 : m ^ 2 ≤ (m + 2) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have m3 : m + 2 ≤ (m + 2) ^ 2 := by nlinarith
  have box : ∀ x : ℝ × ℝ, |x.1| ≤ (m + 2) ^ 2 + W + C₁ → |x.2| ≤ (m + 2) ^ 2 + W + C₁ → x ∈ Icc (-A) A ×ˢ Icc (-A) A :=
    fun x h1 h2 => by rw [hA]; exact ⟨abs_le.mp h1, abs_le.mp h2⟩
  have zB : z ∈ Icc (-A) A ×ˢ Icc (-A) A := box z (by rw [abs_of_nonneg R0]; linarith) (by linarith)
  have dF : ‖F - z‖ ≤ W + C₁ := nd.trans (mul_le_of_le_one_right (by positivity) h1)
  rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs] at dF
  have FB : F ∈ Icc (-A) A ×ˢ Icc (-A) A := by
    refine box F ?_ ?_
    · have := abs_add_le (F.1 - z.1) z.1
      rw [sub_add_cancel, abs_of_nonneg R0] at this
      have h5 : |F.1 - z.1| ≤ W + C₁ := dF.1
      linarith
    · have := abs_add_le (F.2 - z.2) z.2
      rw [sub_add_cancel] at this
      have h5 : |F.2 - z.2| ≤ W + C₁ := dF.2
      linarith
  have B1 : ∀ ω, obs (step h σ d κ ν s ω) ∈ Icc (-A) A ×ˢ Icc (-A) A := fun ω => by
    have h2 : ‖(step h σ d κ ν s ω).1‖ ≤ m + 2 := by
      have := norm_sub_norm_le (step h σ d κ ν s ω).1 s.1
      have := step_norm (σ := σ) (d := d) (κ := κ) (ν := ν) h0.le s ω
      linarith
    have h3 : (obs (step h σ d κ ν s ω)).1 ≤ (m + 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    have h4 : 0 ≤ (obs (step h σ d κ ν s ω)).1 := sq_nonneg _
    have h5 := abs_le_of_sq_le_sq ((obs_le _).trans h3) (by linarith)
    exact box _ (by rw [abs_of_nonneg h4]; linarith) (by linarith)
  -- the mean of `V` after the step
  obtain ⟨L1, L2⟩ := HV F FB
  have n1 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
  have n2 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
  have E1 : ∫ ω, V (obs (step h σ d κ ν s ω)) ∂NL E ≤ V F + C₂ * S * (h / d ^ 2) := by
    rw [hS]
    refine near_two (V := V) (l := fderiv ℝ V F (1, 0)) (m := fderiv ℝ V F (0, 1)) N1 N2 cV.continuous.measurable ε0 ?_ ?_
      fun ω => ?_
    · have := (fderiv ℝ V F).le_opNorm (1, 0); rw [n1, mul_one] at this; exact this.trans L1
    · have := (fderiv ℝ V F).le_opNorm (0, 1); rw [n2, mul_one] at this; exact this.trans L1
    · have := L2 _ (B1 ω)
      change |V (obs (step h σ d κ ν s ω)) - V F - (fderiv ℝ V F (1, 0) * ((obs (step h σ d κ ν s ω)).1 - F.1) +
        fderiv ℝ V F (0, 1) * ((obs (step h σ d κ ν s ω)).2 - F.2))| ≤
          C₂ * (((obs (step h σ d κ ν s ω)).1 - F.1) ^ 2 + ((obs (step h σ d κ ν s ω)).2 - F.2) ^ 2)
      obtain ⟨y, hy⟩ : ∃ y, y = obs (step h σ d κ ν s ω) := ⟨_, rfl⟩
      rw [← hy] at this ⊢
      have e : fderiv ℝ V F (y - F) = fderiv ℝ V F (1, 0) * (y.1 - F.1) + fderiv ℝ V F (0, 1) * (y.2 - F.2) := by
        have : y - F = (y.1 - F.1) • ((1 : ℝ), (0 : ℝ)) + (y.2 - F.2) • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
        rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
      rw [← e]
      refine this.trans (mul_le_mul_of_nonneg_left ?_ C20)
      rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, Real.norm_eq_abs]
      rcases max_cases |y.1 - F.1| |y.2 - F.2| with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e, sq_abs]
      · linarith [sq_nonneg (y.2 - F.2)]
      · linarith [sq_nonneg (y.1 - F.1)]
  -- `V` at the image of the limit map
  obtain ⟨G1, G2⟩ := HV z zB
  have E2 : V F ≤ V z + h * fderiv ℝ V z w + C₂ * C₁ * h ^ 2 + C₂ * (W + C₁) ^ 2 * h ^ 2 := by
    have t1 := (abs_le.mp (G2 F FB)).2
    have t2 : fderiv ℝ V z (F - z) = h * fderiv ℝ V z w + fderiv ℝ V z (F - z - h • w) := by
      rw [← smul_eq_mul, ← map_smul, ← map_add]; congr 1; abel
    have t3 : fderiv ℝ V z (F - z - h • w) ≤ C₂ * (C₁ * h ^ 2) :=
      (le_abs_self _).trans (((fderiv ℝ V z).le_opNorm _).trans (mul_le_mul G1 nr (norm_nonneg _) C20))
    have t4 : ‖F - z‖ ^ 2 ≤ ((W + C₁) * h) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) nd 2
    have t5 := mul_le_mul_of_nonneg_left t4 C20
    rw [t2] at t1; linarith
  have hh2 : h ^ 2 ≤ h := by nlinarith
  constructor
  · have t1 : fderiv ℝ V z w ≤ C₂ * W :=
      (le_abs_self _).trans (((fderiv ℝ V z).le_opNorm _).trans (mul_le_mul G1 nw (norm_nonneg _) C20))
    have t2 := mul_le_mul_of_nonneg_left t1 h0.le
    have t3 := mul_le_mul_of_nonneg_left ε2 (by positivity : 0 ≤ C₂ * S)
    have t4 := mul_le_mul_of_nonneg_left hh2 (by positivity : 0 ≤ C₂ * C₁ + C₂ * (W + C₁) ^ 2)
    linarith
  · intro hc
    have ev : V =ᶠ[𝓝 z] Vb (ep γn Γ) := by
      have : ∀ᶠ y : ℝ × ℝ in 𝓝 z, y.1 < M₂ - 1 := (continuous_fst.tendsto z).eventually (gt_mem_nhds hc)
      filter_upwards [this] with y hy
      rw [hV]; exact Vc_eq hy.le
    have t1 : fderiv ℝ V z w ≤ -Db γn (ep γn Γ) z := by
      rw [ev.fderiv_eq, hw]; exact flow_decrease hγ g0 g1 R0
    have t2 := mul_le_mul_of_nonneg_left t1 h0.le
    have t3 : 0 ≤ C₂ * W * (h ^ 2 + h / d ^ 2) := by positivity
    have t4 : 0 ≤ (C₂ * C₁ + C₂ * (W + C₁) ^ 2) * (h / d ^ 2) := by positivity
    have t5 : 0 ≤ C₂ * S * h ^ 2 := by positivity
    linarith

end RTS.DstarCore
