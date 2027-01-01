import RTS.Concentration.GeneralCovariance.CovLyapunovGlue

/-!
# One Lyapunov function for the steps of a trajectory and for the full refresh
(`ass:C`, constants that do not depend on the step)

`lyap`: for each power `k` there is a function `W τ`, `0 ≤ τ ≤ 1`, that controls `|(R, Q) - (R_σ, 0)|^{2k}`. In a step in which
`τ` grows by at most `h/a₀` its mean contracts by `1 - c h` up to `C h/D^k`. A full refresh at `τ = 1`, which sets `τ`
to `0`, raises its mean at most by the factor `1 + c a₀/2`, up to `C/D^k`. The rate `c` and the largest step do not depend
on the noise. -/

open MeasureTheory Measure Real ProbabilityTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace RTS.StepUStep

open Sampler NoisyStep DstarNear StepMoments DstarState DstarFlow DstarQuad CoordDrift LyapunovStep
open DstarFarDrift (mid_norm)
open CoordNoise (Nrm)
open StepUNoise StepUQuad StepUCore StepURadial StepUFarDrift StepUGlue

theorem small {a c b f : ℝ} (a0 : 0 ≤ a) (c0 : 0 ≤ c) (b0 : 0 < b) (f0 : 0 < f) :
    ∃ x, 0 < x ∧ x ≤ 1 / 4 ∧ x * a ≤ b ∧ x * c ≤ f := by
  have ab : 0 ≤ a / b := by positivity
  have cf : 0 ≤ c / f := by positivity
  have S0 : 0 < 4 + a / b + c / f := by linarith
  refine ⟨1 / (4 + a / b + c / f), by positivity, one_div_le_one_div_of_le (by norm_num) (by linarith), ?_, ?_⟩
  · rw [one_div_mul_eq_div, div_le_iff₀ S0]
    have e : b * (4 + a / b + c / f) = 4 * b + a + b * (c / f) := by field_simp
    rw [e]; linarith [mul_nonneg b0.le cf]
  · rw [one_div_mul_eq_div, div_le_iff₀ S0]
    have e : f * (4 + a / b + c / f) = 4 * f + f * (a / b) + c := by field_simp
    rw [e]; linarith [mul_nonneg f0.le ab]

/-- The weights of the two cross terms. -/
theorem params {γn Γ a₀ : ℝ} (hγ : 0 < γn) (ha : 0 < a₀) : ∃ θ e : ℝ, 0 < θ ∧ θ ≤ 1 / 2 ∧
    θ * (2 + (γn + Γ) ^ 2 / 2) ≤ γn ∧ θ * (1 / a₀ + 30) ≤ 1 / 2 ∧ 0 < e ∧ e * (5 + (γn + Γ) ^ 2 / 2) ≤ γn ∧
    e ^ 2 ≤ γn / 2 ∧ e * (1 + 1 / (4 * a₀)) ≤ 1 / 4 := by
  obtain ⟨θ, θ0, θ1, θ2, θ3⟩ := small (by positivity : 0 ≤ 2 + (γn + Γ) ^ 2 / 2) (by positivity : 0 ≤ 1 / a₀ + 30) hγ
    (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨e, e0, e1, e2, e3⟩ := small (by positivity : 0 ≤ 5 + (γn + Γ) ^ 2 / 2) (by positivity : 0 ≤ 1 + 1 / (4 * a₀)) hγ
    (by norm_num : (0 : ℝ) < 1 / 4)
  refine ⟨θ, e, θ0, by linarith, θ2, θ3, e0, e2, ?_, e3⟩
  have : 0 ≤ e * ((γn + Γ) ^ 2 / 2) := by positivity
  nlinarith

/-- Powers of the distance are controlled by the exponential function `f`. -/
theorem growth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {A B l δ h τ R₀ : ℝ} (A0 : 0 ≤ A) (B0 : 0 ≤ B)
    (δ0 : 0 ≤ δ) (hl : 0 ≤ l) (h0 : 0 ≤ h) (h1 : h ≤ 1) (t0 : 0 ≤ τ) (hR : |R₀| ≤ 2) (k : ℕ) (s : E × Dir E) :
    (((obs s).1 - R₀) ^ 2 + (obs s).2 ^ 2) ^ (k + 1) ≤
      (((4 * (k + 1)).factorial : ℝ) * exp (l + 3) * 2) * fq A B l δ h τ s := by
  have y0 := yq_nonneg A B l δ h τ s
  obtain ⟨y, hy⟩ : ∃ y, y = yq A B l δ h τ s := ⟨_, rfl⟩
  have x0 := norm_nonneg s.1
  have hx : ‖s.1‖ ≤ y + l + 1 := by
    have a1 := (mid_norm h0 s.1 s.2).1
    have a2 := LL_ge (rd_Ph A0 B0) (mid h s.1 s.2) s.2
    have a4 : LL (Ph A B) (mid h s.1 s.2) s.2 + τ * δ - l ≤ yq A B l δ h τ s := le_max_left _ _
    have a5 : 0 ≤ τ * δ := mul_nonneg t0 δ0
    rw [hy]; linarith
  rw [← hy] at y0
  have hq : ((obs s).1 - R₀) ^ 2 + (obs s).2 ^ 2 ≤ (y + (l + 3)) ^ 4 := by
    have e1 : (obs s).1 = ‖s.1‖ ^ 2 := rfl
    have hQ := obs_le s
    rw [e1] at hQ ⊢
    generalize (obs s).2 = Q at *
    generalize ‖s.1‖ = x at *
    obtain ⟨r1, r2⟩ := abs_le.mp hR
    have b1 : (x ^ 2 - R₀) ^ 2 ≤ (x ^ 2 + 2) ^ 2 := by
      rw [← sq_abs]; refine pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨?_, ?_⟩) 2 <;> nlinarith
    have b2 : (x ^ 2 + 3) ^ 2 ≤ ((y + (l + 3)) ^ 2) ^ 2 := by
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      have : (x + 2) ^ 2 ≤ (y + (l + 3)) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      nlinarith
    have e2 : (y + (l + 3)) ^ 4 = ((y + (l + 3)) ^ 2) ^ 2 := by ring
    rw [e2]; nlinarith [sq_nonneg x]
  have z0 : 0 ≤ y + (l + 3) := by linarith
  have fac := pow_div_factorial_le_exp (y + (l + 3)) z0 (4 * (k + 1))
  rw [div_le_iff₀ (by positivity)] at fac
  have ey : exp y ≤ 2 * fq A B l δ h τ s := by
    rw [fq, ← hy, cosh_eq]; linarith [exp_pos (-y)]
  calc (((obs s).1 - R₀) ^ 2 + (obs s).2 ^ 2) ^ (k + 1) ≤ ((y + (l + 3)) ^ 4) ^ (k + 1) :=
        pow_le_pow_left₀ (by positivity) hq _
    _ = (y + (l + 3)) ^ (4 * (k + 1)) := by rw [← pow_mul]
    _ ≤ exp (y + (l + 3)) * ((4 * (k + 1)).factorial : ℝ) := fac
    _ = ((4 * (k + 1)).factorial : ℝ) * exp (l + 3) * exp y := by rw [exp_add]; ring
    _ ≤ ((4 * (k + 1)).factorial : ℝ) * exp (l + 3) * (2 * fq A B l δ h τ s) := by gcongr
    _ = _ := by ring

/-- The local form over one full refresh. -/
theorem refresh_q {θ η : ℝ} (θ0 : 0 ≤ θ) (θ1 : θ ≤ 1 / 2) (hη : 0 < η) (k : ℕ) : ∃ C, 0 ≤ C ∧ ∀ (E : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    (D : ℝ), D = Module.finrank ℝ E → ∀ (X : E) (x Q : ℝ), ‖X‖ ^ 2 ≤ 2 → |x| ≤ 1 →
      ∫ v : Dir E, qp (1 / 2) θ x ⟪(v : E), X⟫ ^ (k + 1) ∂unif E ≤
        (1 + η) * qp (1 / 2 + θ ^ 2 / 4) θ x Q ^ (k + 1) + C / D ^ (k + 1) := by
  obtain ⟨C, C0, H⟩ := near_qp θ0 θ1 (fun _ => 0) (fun j => RadiusCos.mN j * 2 ^ j) k
  obtain ⟨ε', he⟩ : ∃ ε', ε' = η / (C + 1) := ⟨_, rfl⟩
  have e0 : 0 < ε' := by rw [he]; positivity
  have e1 : C * ε' ≤ η := by
    rw [he, mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  refine ⟨C / ε' ^ k + C, by positivity, ?_⟩
  intro E _ _ _ _ _ _ D hD X x Q hX hx
  have D0 : 0 < D := by rw [hD]; exact_mod_cast Module.finrank_pos
  have N1 : Near (unif E) (1 / D) (fun _ => 0) (fun _ : Dir E => x) x :=
    ⟨measurable_const, ⟨|x|, fun _ => le_rfl⟩, by simp, fun j hj => by simp [hj]⟩
  have N2 : Near (unif E) (1 / D) (fun j => RadiusCos.mN j * 2 ^ j) (fun v : Dir E => ⟪(v : E), X⟫) 0 := by
    refine ⟨(by fun_prop : Continuous fun v : Dir E => ⟪(v : E), X⟫).measurable, ⟨‖X‖, fun v => ?_⟩, ?_, fun j _ => ?_⟩
    · have := abs_real_inner_le_norm (v : E) X; rwa [unit_dir, one_mul] at this
    · rw [mean_dir, sub_zero, abs_zero]
      have := RadiusCos.mN_nonneg 0; positivity
    · simp only [sub_zero]
      refine (RadiusCos.cos_moment X j).trans ?_
      rw [← hD, one_div, inv_pow, ← div_eq_mul_inv, pow_mul]
      have := RadiusCos.mN_nonneg j
      gcongr
  have F := H (Dir E) (unif E) _ _ (1 / 2) x 0 (1 / D) le_rfl (by norm_num) (by positivity) hx (by simp) N1 N2
  have A0 := qp_nonneg θ0 θ1 le_rfl x 0
  have A1 := pow_le_pow_left₀ A0 (qp_refresh θ x Q) (k + 1)
  have Y := DstarLocal.young A0 (by positivity : 0 ≤ 1 / D) e0 k
  generalize qp (1 / 2) θ x 0 = a at *
  generalize qp (1 / 2 + θ ^ 2 / 4) θ x Q = b at *
  have Y1 := mul_le_mul_of_nonneg_left Y C0
  have Y2 := mul_le_mul_of_nonneg_right e1 (pow_nonneg A0 (k + 1))
  have Y3 := mul_le_mul_of_nonneg_left A1 (by linarith : 0 ≤ 1 + η)
  have e2 : (C / ε' ^ k + C) / D ^ (k + 1) = C * ((1 / D) ^ (k + 1) / ε' ^ k) + C * (1 / D) ^ (k + 1) := by
    rw [one_div, inv_pow]; field_simp
  rw [e2]
  refine F.trans ?_
  linarith

set_option maxHeartbeats 2000000 in
/-- The Lyapunov functions. -/
theorem lyap {γn Γ a₀ : ℝ} (hγ : 0 < γn) (hΓ : 0 ≤ Γ) (ha : 0 < a₀) : ∃ (h₀ c C₀ : ℝ) (Rs : ℝ → ℝ), 0 < h₀ ∧ h₀ ≤ 1 ∧
    0 < c ∧ c * h₀ ≤ 1 ∧ 0 ≤ C₀ ∧ C₀ * h₀ ≤ 1 ∧
    (∀ h, 0 < h → h ≤ h₀ → |Rs h - 1| ≤ C₀ * h ∧ ∀ σ T, σ ^ 2 * h = 2 * γn → Fl h σ T (Rs h, 0) = (Rs h, 0)) ∧
    ∀ c' : ℝ, ∃ D₀ : ℝ, ∀ k : ℕ, ∃ G C : ℝ, 0 ≤ G ∧ 0 ≤ C ∧ ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (K : E →L[ℝ] E) (h σ d κ ν : ℝ), Reg E γn Γ h σ d κ ν →
    Nrm K c' → h ≤ h₀ → D₀ ≤ d ^ 2 → ∃ W : ℝ → E × Dir E → ℝ, (∀ τ, Measurable (W τ)) ∧
      (∀ τ, 0 ≤ τ → τ ≤ 1 → ∀ s, 0 ≤ W τ s ∧ (((obs s).1 - Rs h) ^ 2 + (obs s).2 ^ 2) ^ (k + 1) ≤ G * W τ s) ∧
      (∀ τ τ' : ℝ, 0 ≤ τ → τ ≤ τ' → τ' ≤ 1 → τ' - τ ≤ h / a₀ → ∀ s,
        Integrable (fun ω => W τ' (stepK h σ d κ ν K (s, ω))) (NL E) ∧
        ∫ ω, W τ' (stepK h σ d κ ν K (s, ω)) ∂NL E ≤ (1 - c * h) * W τ s + C * (h / (d ^ 2) ^ (k + 1))) ∧
      (∀ (X : E) (u : Dir E), Integrable (fun v : Dir E => W 0 (X, v)) (unif E) ∧
        ∫ v : Dir E, W 0 (X, v) ∂unif E ≤ (1 + c * a₀ / 2) * W 1 (X, u) + C / (d ^ 2) ^ (k + 1)) ∧
      ∀ τ, 0 ≤ τ → τ ≤ 1 → ∀ s, ‖s.1‖ ≤ 3 → W τ s ≤ 5 / 4 := by
  obtain ⟨θ, e, θ0, θ1, θ2, θ3, e0, e1, e2, e3⟩ := params (Γ := Γ) hγ ha
  have e4 : e ≤ 1 / 4 := by
    have : 0 ≤ e * (1 / (4 * a₀)) := by positivity
    linarith
  obtain ⟨B, hB⟩ : ∃ B, B = min 1 (a₀ / 16) := ⟨_, rfl⟩
  have B0 : 0 < B := by rw [hB]; positivity
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = B / 2 := ⟨_, rfl⟩
  have δ0 : 0 ≤ δ := by rw [hδ]; positivity
  have δa : δ / a₀ ≤ 1 / 32 := by
    rw [div_le_iff₀ ha, hδ, hB]; linarith [min_le_right (1 : ℝ) (a₀ / 16)]
  obtain ⟨r, h₁, C, Rs, r0, r1, h10, h11, ch, C0, Cr, HR, HL⟩ := StepULocal.local_powK hγ hΓ θ0 θ1 θ2 θ3
  obtain ⟨cl, hcl⟩ : ∃ cl, cl = θ / 32 := ⟨_, rfl⟩
  have cl0 : 0 < cl := by rw [hcl]; positivity
  rw [← hcl] at ch HL
  obtain ⟨A, l, M₂, G, A0, hl, hG, HO⟩ := outer_drift hγ hΓ ha B0 δ0 δa e0 e1 e2 e3 θ0.le θ1
  obtain ⟨q₃, hq3⟩ : ∃ q₃, q₃ = r ^ 2 / 16 := ⟨_, rfl⟩
  have q30 : 0 < q₃ := by rw [hq3]; positivity
  obtain ⟨c₈, h₂, c80, h20, h21, HO⟩ := HO C (3 / 5 * q₃) C0 (by positivity)
  obtain ⟨g, hg⟩ : ∃ g, g = 5 / 4 + G / 8 := ⟨_, rfl⟩
  have g0 : 0 < g := by rw [hg]; linarith
  obtain ⟨c, hc⟩ : ∃ c, c = min cl (c₈ / g) := ⟨_, rfl⟩
  have c0 : 0 < c := by rw [hc]; positivity
  have ccl : c ≤ cl := by rw [hc]; exact min_le_left _ _
  have cc8 : c * g ≤ c₈ := by rw [← le_div_iff₀ g0, hc]; exact min_le_right _ _
  obtain ⟨h₀, hh0⟩ : ∃ h₀, h₀ = min (min h₁ h₂) (min (min (1 / 8) (B / 16)) (r / (2 * (C + 1)))) := ⟨_, rfl⟩
  have h00 : 0 < h₀ := by rw [hh0]; positivity
  have b1 : h₀ ≤ h₁ := by rw [hh0]; exact (min_le_left _ _).trans (min_le_left _ _)
  have b2 : h₀ ≤ h₂ := by rw [hh0]; exact (min_le_left _ _).trans (min_le_right _ _)
  have b4 : h₀ ≤ 1 / 8 := by rw [hh0]; exact ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have b5 : h₀ ≤ B / 16 := by rw [hh0]; exact ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have b3 : C * h₀ ≤ r / 2 := by
    have : h₀ ≤ r / (2 * (C + 1)) := by rw [hh0]; exact (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  refine ⟨h₀, c, C, Rs, h00, b1.trans h11, c0, (mul_le_mul ccl b1 h00.le cl0.le).trans ch, C0, by linarith,
    fun h h0 hh => HR h h0 (hh.trans b1), fun c' => ?_⟩
  obtain ⟨D₁, HO⟩ := HO c'
  obtain ⟨η, hη⟩ : ∃ η, η = c * a₀ / 2 := ⟨_, rfl⟩
  have η0 : 0 < η := by rw [hη]; positivity
  obtain ⟨C₄, hC4⟩ : ∃ C₄, C₄ = RadiusCos.mN 1 * (1 + G * (exp (1 + 3 * (A + B)) * 1024)) := ⟨_, rfl⟩
  refine ⟨max (max (Dc c') D₁) (C₄ / η), fun k => ?_⟩
  obtain ⟨Cl, Cl0, HL⟩ := HL c' k
  obtain ⟨Cf, Cf0, HQ⟩ := refresh_q θ0.le θ1 η0 k
  obtain ⟨K₁, hK1⟩ : ∃ K₁, K₁ = 5 / 4 / q₃ ^ (k + 1) := ⟨_, rfl⟩
  have K10 : 0 < K₁ := by rw [hK1]; positivity
  have K1q : K₁ * q₃ ^ (k + 1) = 5 / 4 := by rw [hK1]; field_simp
  obtain ⟨G₀, hG0⟩ : ∃ G₀ : ℝ, G₀ = ((4 * (k + 1)).factorial : ℝ) * exp (l + 3) * 2 := ⟨_, rfl⟩
  have G00 : 0 < G₀ := by rw [hG0]; positivity
  refine ⟨4 ^ (k + 1) / K₁ + G₀ * (4 / 3), K₁ * Cl + K₁ * Cf, by positivity, by positivity, ?_⟩
  intro E _ _ _ _ _ K h σ d κ ν P NK hh hD
  have h0 := P.par.h0
  have h1 : h ≤ 1 := (hh.trans b1).trans h11
  have d0 := P.dpos
  have nt : Nontrivial E := Module.finrank_pos_iff.mp (lt_of_lt_of_le (by norm_num) P.par.h16)
  have NS : Ns K c' d := Ns.of_le NK d0.le P.par.hD (((le_max_left _ _).trans (le_max_left _ _)).trans hD)
  have hD1 : D₁ ≤ d ^ 2 := ((le_max_right _ _).trans (le_max_left _ _)).trans hD
  have hD2 : C₄ / d ^ 2 ≤ η := by
    have := (le_max_right _ _).trans hD
    rw [div_le_iff₀ η0] at this
    rw [div_le_iff₀ (by positivity)]; linarith
  have hR0 := (HR h h0 (hh.trans b1)).1
  have hRr : |Rs h - 1| ≤ r / 2 := hR0.trans ((mul_le_mul_of_nonneg_left hh C0).trans b3)
  have hR2 : |Rs h| ≤ 2 := by obtain ⟨x, y⟩ := abs_le.mp hRr; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have D0 : 0 < d ^ 2 := by linarith [P.d16]
  obtain ⟨w, hw⟩ : ∃ w : ℝ → ℝ, w = fun τ => 1 / 2 + τ * (θ ^ 2 / 4) := ⟨_, rfl⟩
  have wt : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 1 / 2 ≤ w x ∧ w x ≤ 1 := fun x x0 x1 => by
    have k1 : 0 ≤ x * (θ ^ 2 / 4) := by positivity
    have k2 : x * (θ ^ 2 / 4) ≤ 1 * (θ ^ 2 / 4) := mul_le_mul_of_nonneg_right x1 (by positivity)
    rw [hw]; simp only
    constructor <;> nlinarith
  obtain ⟨q, hq⟩ : ∃ q : ℝ → E × Dir E → ℝ, q = fun τ s => qp (w τ) θ ((obs s).1 - Rs h) (obs s).2 := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : ℝ → E × Dir E → ℝ, U = UU e M₂ A B l δ G h := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : ℝ → E × Dir E → ℝ, f = fq A B l δ h := ⟨_, rfl⟩
  have mq : ∀ τ, Measurable (q τ) := fun τ => by
    have := measurable_obs (E := E); rw [hq]; unfold qp; fun_prop
  have mU : ∀ τ, Measurable (U τ) := fun τ => by rw [hU]; exact measurable_UU _ _ _ _ _ _ _ _ _
  have q0 : ∀ τ, 0 ≤ τ → τ ≤ 1 → ∀ s, 0 ≤ q τ s := fun τ t0 t1 s => by
    rw [hq]; exact qp_nonneg θ0.le θ1 (wt τ t0 t1).1 _ _
  have q4 : ∀ τ, 0 ≤ τ → τ ≤ 1 → ∀ s, ((obs s).1 - Rs h) ^ 2 + (obs s).2 ^ 2 ≤ 4 * q τ s := fun τ t0 t1 s => by
    have := qp_ge θ0.le θ1 (wt τ t0 t1).1 ((obs s).1 - Rs h) (obs s).2
    rw [hq]; simp only; linarith
  have qf : ∀ τ, 0 ≤ τ → ∀ s, (((obs s).1 - Rs h) ^ 2 + (obs s).2 ^ 2) ^ (k + 1) ≤ G₀ * f τ s := fun τ t0 s => by
    rw [hf, hG0]; exact growth A0 B0.le δ0 (by linarith) h0.le h1 t0 hR2 k s
  have U3 : ∀ τ, 0 ≤ τ → τ ≤ 1 → ∀ s, 3 / 4 * f τ s ≤ U τ s := fun τ t0 t1 s => by
    rw [hU, hf]; exact UU_ge e0.le e4 hG t0 t1 s
  have U4 : ∀ τ, 0 ≤ τ → τ ≤ 1 → ∀ s, U τ s ≤ g * f τ s := fun τ t0 t1 s => by
    rw [hU, hf, hg]; exact UU_le e0.le e4 (by linarith) t0 t1 s
  have U5 : ∀ τ, 0 ≤ τ → τ ≤ 1 → ∀ s, f τ s = 1 → U τ s ≤ 5 / 4 := fun τ t0 t1 s hs => by
    rw [hU]; rw [hf] at hs; exact UU_le_one e0.le e4 t0 t1 hs
  have f1 : ∀ τ s, 1 ≤ f τ s := fun τ s => by rw [hf]; exact one_le_fq _ _ _ _ _ _ s
  have ff : ∀ τ, τ ≤ 1 → ∀ s : E × Dir E, ‖s.1‖ ≤ 3 → f τ s = 1 := fun τ t1 s hs => by
    rw [hf]; exact (fq_one A0 B0.le δ0 h0.le t1 (by linarith)).2
  -- the glued function
  classical
  obtain ⟨W, hW⟩ : ∃ W : ℝ → E × Dir E → ℝ, W = fun τ s =>
    if q τ s ≤ q₃ then min (K₁ * q τ s ^ (k + 1)) (U τ s) else U τ s := ⟨_, rfl⟩
  have mW : ∀ τ, Measurable (W τ) := fun τ => by
    rw [hW]
    exact Measurable.ite (measurableSet_le (mq τ) measurable_const) ((((mq τ).pow_const _).const_mul _).min (mU τ)) (mU τ)
  have p0 : ∀ τ, 0 ≤ τ → τ ≤ 1 → ∀ s, 0 ≤ K₁ * q τ s ^ (k + 1) := fun τ t0 t1 s =>
    mul_nonneg K10.le (pow_nonneg (q0 τ t0 t1 s) _)
  have W0 : ∀ τ, 0 ≤ τ → τ ≤ 1 → ∀ s, 0 ≤ W τ s := fun τ t0 t1 s => by
    have a1 := U3 τ t0 t1 s
    have a2 := f1 τ s
    rw [hW]; simp only; split_ifs
    · exact le_min (p0 τ t0 t1 s) (by linarith)
    · linarith
  have WU : ∀ τ s, W τ s ≤ U τ s := fun τ s => by
    rw [hW]; simp only; split_ifs
    · exact min_le_right _ _
    · exact le_rfl
  have WK : ∀ τ, 0 ≤ τ → τ ≤ 1 → ∀ s, f τ s = 1 → W τ s ≤ K₁ * q τ s ^ (k + 1) := fun τ t0 t1 s hs => by
    rw [hW]; simp only; split_ifs with H
    · exact min_le_left _ _
    · refine (U5 τ t0 t1 s hs).trans ?_
      rw [← K1q]; gcongr; exact (not_le.mp H).le
  have near : ∀ τ, 0 ≤ τ → τ ≤ 1 → ∀ s, q τ s ≤ q₃ → |(obs s).1 - 1| ≤ r ∧ |(obs s).2| ≤ r ∧ ‖s.1‖ ≤ 3 / 2 ∧
      ‖s.1‖ ^ 2 ≤ 2 ∧ |(obs s).1 - Rs h| ≤ 1 := fun τ t0 t1 s hs => by
    have x1 := q4 τ t0 t1 s
    have x2 : ((obs s).1 - Rs h) ^ 2 + (obs s).2 ^ 2 ≤ (r / 2) ^ 2 := by rw [hq3] at hs; linarith
    have x3 : |(obs s).1 - Rs h| ≤ r / 2 := abs_le_of_sq_le_sq (by linarith [sq_nonneg (obs s).2]) (by positivity)
    have x4 : |(obs s).2| ≤ r / 2 := abs_le_of_sq_le_sq (by linarith [sq_nonneg ((obs s).1 - Rs h)]) (by positivity)
    have x5 : |(obs s).1 - 1| ≤ r := by
      have := abs_sub_le (obs s).1 (Rs h) 1; linarith
    have x6 : (obs s).1 = ‖s.1‖ ^ 2 := rfl
    have x7 : ‖s.1‖ ^ 2 ≤ 2 := by rw [← x6]; have := (abs_le.mp x5).2; linarith
    refine ⟨x5, x4.trans (by linarith), ?_, x7, x3.trans (by linarith)⟩
    exact (abs_le_of_sq_le_sq' (by norm_num; linarith) (by norm_num)).2
  have far : ∀ τ, 0 ≤ τ → τ ≤ 1 → ∀ s, ¬(q τ s ≤ q₃ ∧ K₁ * q τ s ^ (k + 1) ≤ U τ s) → 3 / 5 * q₃ ≤ q τ s ∧ W τ s = U τ s :=
    fun τ t0 t1 s hs => by
      by_cases H : q τ s ≤ q₃
      · have H2 : U τ s < K₁ * q τ s ^ (k + 1) := by by_contra H3; exact hs ⟨H, not_lt.mp H3⟩
        refine ⟨?_, by rw [hW]; simp only; rw [if_pos H, min_eq_right H2.le]⟩
        by_contra H4
        have z1 : q τ s ^ (k + 1) ≤ (3 / 5 * q₃) ^ (k + 1) := pow_le_pow_left₀ (q0 τ t0 t1 s) (not_le.mp H4).le _
        have z2 : (3 / 5 : ℝ) ^ (k + 1) ≤ 3 / 5 := pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
        have z3 : K₁ * q τ s ^ (k + 1) ≤ 3 / 4 := by
          calc K₁ * q τ s ^ (k + 1) ≤ K₁ * (3 / 5 * q₃) ^ (k + 1) := by gcongr
            _ = (3 / 5) ^ (k + 1) * (K₁ * q₃ ^ (k + 1)) := by rw [mul_pow]; ring
            _ ≤ 3 / 5 * (K₁ * q₃ ^ (k + 1)) := by gcongr
            _ = 3 / 4 := by rw [K1q]; norm_num
        linarith [U3 τ t0 t1 s, f1 τ s]
      · exact ⟨by linarith [not_le.mp H], by rw [hW]; simp only; rw [if_neg H]⟩
  have eW : ∀ τ s, q τ s ≤ q₃ ∧ K₁ * q τ s ^ (k + 1) ≤ U τ s → W τ s = K₁ * q τ s ^ (k + 1) := fun τ s hs => by
    rw [hW]; simp only; rw [if_pos hs.1, min_eq_left hs.2]
  refine ⟨W, mW, fun τ t0 t1 s => ⟨W0 τ t0 t1 s, ?_⟩, ?_, ?_,
    fun τ t0 t1 s hs => (WU τ s).trans (U5 τ t0 t1 s (ff τ t1 s hs))⟩
  · -- the distance is controlled
    have w0 := W0 τ t0 t1 s
    rw [add_mul]
    by_cases hs : q τ s ≤ q₃ ∧ K₁ * q τ s ^ (k + 1) ≤ U τ s
    · have a1 : (((obs s).1 - Rs h) ^ 2 + (obs s).2 ^ 2) ^ (k + 1) ≤ (4 * q τ s) ^ (k + 1) :=
        pow_le_pow_left₀ (by positivity) (q4 τ t0 t1 s) _
      have a2 : 4 ^ (k + 1) / K₁ * W τ s = (4 * q τ s) ^ (k + 1) := by rw [eW τ s hs, mul_pow]; field_simp
      have a3 : 0 ≤ G₀ * (4 / 3) * W τ s := by positivity
      rw [a2]; linarith
    · have a1 := qf τ t0 s
      have a2 := mul_le_mul_of_nonneg_left (U3 τ t0 t1 s) G00.le
      rw [← (far τ t0 t1 s hs).2] at a2
      have a3 : 0 ≤ 4 ^ (k + 1) / K₁ * W τ s := by positivity
      linarith
  · -- one step
    intro τ τ' t0 tt t1 t3 s
    have t0' := t0.trans tt
    have t1' := tt.trans t1
    have mstep : Measurable fun ω : E × E => stepK h σ d κ ν K (s, ω) := measurable_stepK.comp measurable_prodMk_left
    obtain ⟨O1, O2⟩ := HO E K h σ d κ ν P NS (hh.trans b2) hD1 (Rs h) hR0 τ τ' t0 tt t1 t3 s
    rw [← hU] at O1 O2
    have iW : Integrable (fun ω => W τ' (stepK h σ d κ ν K (s, ω))) (NL E) := by
      refine O1.mono' ((mW τ').comp mstep).aestronglyMeasurable (.of_forall fun ω => ?_)
      rw [Real.norm_of_nonneg (W0 τ' t0' t1 _)]; exact WU τ' _
    refine ⟨iW, ?_⟩
    have hp0 : 0 ≤ h / (d ^ 2) ^ (k + 1) := by positivity
    have hCf : 0 ≤ K₁ * Cf * (h / (d ^ 2) ^ (k + 1)) := by positivity
    have hCl : 0 ≤ K₁ * Cl * (h / (d ^ 2) ^ (k + 1)) := by positivity
    have w0 := W0 τ t0 t1' s
    by_cases hs : q τ s ≤ q₃ ∧ K₁ * q τ s ^ (k + 1) ≤ U τ s
    · -- near the fixed point
      obtain ⟨x5, x4, nX, -, -⟩ := near τ t0 t1' s hs.1
      have L := HL E K h σ d κ ν P NS (hh.trans b1) τ τ' t0 tt t1 t3 s x5 x4
      have fs : ∀ ω : E × E, f τ' (stepK h σ d κ ν K (s, ω)) = 1 := fun ω => by
        have y1 : ‖(stepK h σ d κ ν K (s, ω)).1 - s.1‖ ≤ h := DstarCore.step_norm h0.le s _
        have y2 := norm_sub_norm_le (stepK h σ d κ ν K (s, ω)).1 s.1
        exact ff τ' t1 _ (by linarith)
      have iq : Integrable (fun ω => q τ' (stepK h σ d κ ν K (s, ω)) ^ (k + 1)) (NL E) := by
        refine integrable_bdd (((mq τ').pow_const _).comp mstep) ⟨2 ^ (k + 1) * G₀, fun ω => ?_⟩
        rw [abs_of_nonneg (pow_nonneg (q0 τ' t0' t1 _) _)]
        have a1 : q τ' (stepK h σ d κ ν K (s, ω)) ≤ 2 * (((obs (stepK h σ d κ ν K (s, ω))).1 - Rs h) ^ 2 +
            (obs (stepK h σ d κ ν K (s, ω))).2 ^ 2) := by rw [hq]; exact qp_le θ0.le θ1 (wt τ' t0' t1).2 _ _
        have a2 := qf τ' t0' (stepK h σ d κ ν K (s, ω))
        rw [fs, mul_one] at a2
        refine (pow_le_pow_left₀ (q0 τ' t0' t1 _) a1 _).trans ?_
        rw [mul_pow]; gcongr
      have L' : ∫ ω, q τ' (stepK h σ d κ ν K (s, ω)) ^ (k + 1) ∂NL E ≤
          (1 - cl * h) * q τ s ^ (k + 1) + Cl * (h / (d ^ 2) ^ (k + 1)) := by
        rw [hq, hw]; exact L
      have M : ∫ ω, W τ' (stepK h σ d κ ν K (s, ω)) ∂NL E ≤ K₁ * ∫ ω, q τ' (stepK h σ d κ ν K (s, ω)) ^ (k + 1) ∂NL E := by
        rw [← integral_const_mul]
        exact integral_mono iW (iq.const_mul _) fun ω => WK τ' t0' t1 _ (fs ω)
      have a1 := mul_le_mul_of_nonneg_left L' K10.le
      have a2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ccl h0.le) w0
      rw [eW τ s hs] at a2 ⊢; linarith
    · -- away from the fixed point
      obtain ⟨x1, x2⟩ := far τ t0 t1' s hs
      have M : ∫ ω, W τ' (stepK h σ d κ ν K (s, ω)) ∂NL E ≤ ∫ ω, U τ' (stepK h σ d κ ν K (s, ω)) ∂NL E :=
        integral_mono iW O1 fun ω => WU τ' _
      have O3 := O2 (by rw [hq, hw] at x1; exact x1)
      have O4 : c * U τ s ≤ c₈ * f τ s := by
        calc c * U τ s ≤ c * (g * f τ s) := mul_le_mul_of_nonneg_left (U4 τ t0 t1' s) c0.le
          _ = c * g * f τ s := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right cc8 (by linarith [f1 τ s])
      have O5 := mul_le_mul_of_nonneg_left O4 h0.le
      have e5 : fq A B l δ h τ s = f τ s := by rw [hf]
      rw [e5] at O3
      rw [x2]; linarith
  · -- one full refresh
    intro X u
    have hD' : d ^ 2 = Module.finrank ℝ E := P.par.hD
    obtain ⟨O1, O2⟩ := refresh_U (M₂ := M₂) e0.le e4 A0 B0 hδ hl hG h0 (hh.trans b4) (hh.trans b5) X u
    rw [← hC4, ← hD', ← hU] at O2
    rw [← hU] at O1
    have mpair : Measurable fun v : Dir E => (X, v) := measurable_prodMk_left
    have z0 : (0 : ℝ) ≤ 0 := le_rfl
    have z1 : (0 : ℝ) ≤ 1 := zero_le_one
    have iW : Integrable (fun v : Dir E => W 0 (X, v)) (unif E) := by
      refine O1.mono' ((mW 0).comp mpair).aestronglyMeasurable (.of_forall fun v => ?_)
      rw [Real.norm_of_nonneg (W0 0 z0 z1 _)]; exact WU 0 _
    refine ⟨iW, ?_⟩
    rw [← hη]
    have hCf : 0 ≤ K₁ * Cf / (d ^ 2) ^ (k + 1) := by positivity
    have hCl : 0 ≤ K₁ * Cl / (d ^ 2) ^ (k + 1) := by positivity
    have w0 := W0 1 z1 le_rfl (X, u)
    rw [add_div]
    by_cases hs : q 1 (X, u) ≤ q₃ ∧ K₁ * q 1 (X, u) ^ (k + 1) ≤ U 1 (X, u)
    · obtain ⟨-, -, nX, nX2, x6⟩ := near 1 z1 le_rfl (X, u) hs.1
      have L := HQ E (d ^ 2) hD' X ((obs (X, u)).1 - Rs h) (obs (X, u)).2 nX2 x6
      have eq0 : ∀ v : Dir E, q 0 (X, v) = qp (1 / 2) θ ((obs (X, u)).1 - Rs h) ⟪(v : E), X⟫ := fun v => by
        rw [hq, hw]; simp only [zero_mul, add_zero]
        rw [real_inner_comm]; rfl
      have eq1 : q 1 (X, u) = qp (1 / 2 + θ ^ 2 / 4) θ ((obs (X, u)).1 - Rs h) (obs (X, u)).2 := by
        rw [hq, hw]; simp only [one_mul]
      have fs : ∀ v : Dir E, f 0 (X, v) = 1 := fun v => ff 0 z1 _ (by simp only at nX ⊢; linarith)
      have iq : Integrable (fun v : Dir E => q 0 (X, v) ^ (k + 1)) (unif E) := by
        simp only [eq0]; unfold qp
        exact (by fun_prop : Continuous fun v : Dir E => (1 / 2 * ((obs (X, u)).1 - Rs h) ^ 2 + ⟪(v : E), X⟫ ^ 2 +
          θ * (((obs (X, u)).1 - Rs h) * ⟪(v : E), X⟫)) ^ (k + 1)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have M : ∫ v : Dir E, W 0 (X, v) ∂unif E ≤ K₁ * ∫ v : Dir E, q 0 (X, v) ^ (k + 1) ∂unif E := by
        rw [← integral_const_mul]
        exact integral_mono iW (iq.const_mul _) fun v => WK 0 z0 z1 _ (fs v)
      simp only [← eq0, ← eq1] at L
      have a1 := mul_le_mul_of_nonneg_left L K10.le
      have a2 : K₁ * (Cf / (d ^ 2) ^ (k + 1)) = K₁ * Cf / (d ^ 2) ^ (k + 1) := by ring
      rw [eW 1 _ hs]; linarith
    · obtain ⟨-, x2⟩ := far 1 z1 le_rfl (X, u) hs
      have M : ∫ v : Dir E, W 0 (X, v) ∂unif E ≤ ∫ v : Dir E, U 0 (X, v) ∂unif E :=
        integral_mono iW O1 fun v => WU 0 _
      have a1 := mul_le_mul_of_nonneg_left hD2 (x2 ▸ w0)
      rw [x2]; linarith

end RTS.StepUStep
