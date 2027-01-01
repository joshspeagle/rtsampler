import RTS.Concentration.GeneralCovariance.CovCoreDecrease
import RTS.Concentration.GeneralCovariance.CovLocalPowers
import RTS.Concentration.GeneralCovariance.CovFarDrift
import RTS.Concentration.UniformStep.UniformLyapunovGlue

/-!
# The Lyapunov function away from the fixed point, over one step and over one full refresh
(`ass:C`, constants that do not depend on the step)

`UU τ = 1 + (Vt τ + G (fq τ - 1)) / 8` with a weight `τ` in `[0, 1]` that may grow by `h/a₀` in one step. `outer_drift`: away
from the fixed point `UU` decreases by `c h fq`, where `c` and the largest step do not depend on the noise. `refresh_U`: a full
refresh at `τ = 1`, which sets `τ` to `0`, raises `UU` at most by a factor `1 + C/D`. -/

open MeasureTheory Measure Real ProbabilityTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace RTS.StepUGlue

open Sampler NoisyStep DstarNear StepMoments DstarState DstarFlow CoordDrift
open DstarFarDrift (mid_norm)
open DstarGlue (half_cosh_le cosh_le_two Db_ge)
open StepUNoise StepUQuad StepUCore StepURadial StepUFarDrift

section U
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {e M₂ A B l δ G h τ : ℝ}

noncomputable def UU (e M₂ A B l δ G h τ : ℝ) (s : E × Dir E) : ℝ :=
  1 + 1 / 8 * (Vt e M₂ τ (obs s) + G * (fq A B l δ h τ s - 1))

theorem UU_ge (e0 : 0 ≤ e) (e1 : e ≤ 1 / 4) (hG : 6 ≤ G) (t0 : 0 ≤ τ) (t1 : τ ≤ 1) (s : E × Dir E) :
    3 / 4 * fq A B l δ h τ s ≤ UU e M₂ A B l δ G h τ s := by
  have h1 := (abs_le.mp (Vt_bdd (M₂ := M₂) e0 e1 t0 t1 (obs_le s))).1
  have h2 := mul_le_mul_of_nonneg_right hG (by linarith [one_le_fq A B l δ h τ s] : 0 ≤ fq A B l δ h τ s - 1)
  unfold UU; linarith

theorem UU_le (e0 : 0 ≤ e) (e1 : e ≤ 1 / 4) (hG : 0 ≤ G) (t0 : 0 ≤ τ) (t1 : τ ≤ 1) (s : E × Dir E) :
    UU e M₂ A B l δ G h τ s ≤ (5 / 4 + G / 8) * fq A B l δ h τ s := by
  have h1 := (abs_le.mp (Vt_bdd (M₂ := M₂) e0 e1 t0 t1 (obs_le s))).2
  have h2 := one_le_fq A B l δ h τ s
  unfold UU; linarith

theorem UU_le_one (e0 : 0 ≤ e) (e1 : e ≤ 1 / 4) (t0 : 0 ≤ τ) (t1 : τ ≤ 1) {s : E × Dir E} (hs : fq A B l δ h τ s = 1) :
    UU e M₂ A B l δ G h τ s ≤ 5 / 4 := by
  have h1 := (abs_le.mp (Vt_bdd (M₂ := M₂) e0 e1 t0 t1 (obs_le s))).2
  unfold UU; rw [hs]; linarith

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem measurable_UU (e M₂ A B l δ G h τ : ℝ) : Measurable (UU e M₂ A B l δ G h τ : E × Dir E → ℝ) := by
  have h1 := measurable_Vt (E := E) e M₂ τ
  have h2 := measurable_fq (E := E) A B l δ h τ
  unfold UU; fun_prop

/-! ### One full refresh -/

theorem mean_dir (x : E) : ∫ v : Dir E, ⟪(v : E), x⟫ ∂unif E = 0 := by
  have c : Continuous fun v : Dir E => ⟪(v : E), x⟫ := by fun_prop
  have h1 : ∫ v : Dir E, ⟪(v : E), x⟫ ∂unif E = ∫ v : Dir E, ⟪((-v : Dir E) : E), x⟫ ∂unif E := by
    conv_lhs => rw [← (unif_neg (E := E)).map_eq]
    rw [integral_map (unif_neg (E := E)).measurable.aemeasurable c.aestronglyMeasurable]
  have h2 : ∀ v : Dir E, ⟪((-v : Dir E) : E), x⟫ = -⟪(v : E), x⟫ := fun v => inner_neg_left _ _
  simp only [h2, integral_neg] at h1
  linarith

theorem integrable_dir_pow [Nontrivial E] (x : E) (n : ℕ) : Integrable (fun v : Dir E => ⟪(v : E), x⟫ ^ n) (unif E) :=
  (by fun_prop : Continuous fun v : Dir E => ⟪(v : E), x⟫ ^ n).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem quad_mean [Nontrivial E] (x : E) (c k₁ k₂ : ℝ) :
    Integrable (fun v : Dir E => c + k₁ * ⟪(v : E), x⟫ + k₂ * ⟪(v : E), x⟫ ^ 2) (unif E) ∧
    ∫ v : Dir E, (c + k₁ * ⟪(v : E), x⟫ + k₂ * ⟪(v : E), x⟫ ^ 2) ∂unif E = c + k₂ * ∫ v : Dir E, ⟪(v : E), x⟫ ^ 2 ∂unif E := by
  have j1 : Integrable (fun v : Dir E => k₁ * ⟪(v : E), x⟫) (unif E) := by
    have := (integrable_dir_pow x 1).const_mul k₁
    simpa only [pow_one] using this
  have j2 : Integrable (fun v : Dir E => k₂ * ⟪(v : E), x⟫ ^ 2) (unif E) := (integrable_dir_pow x 2).const_mul k₂
  have j3 : Integrable (fun v : Dir E => c + k₁ * ⟪(v : E), x⟫) (unif E) := (integrable_const c).add j1
  refine ⟨j3.add j2, ?_⟩
  rw [integral_add j3 j2, integral_add (integrable_const c) j1, integral_const_mul, integral_const_mul, mean_dir]
  simp

theorem refresh_U [Nontrivial E] (e0 : 0 ≤ e) (e1 : e ≤ 1 / 4) (A0 : 0 ≤ A) (B0 : 0 < B) (hδ : δ = B / 2)
    (hl : 6 + 3 * (A + B) + δ ≤ l) (hG : 6 ≤ G) (h0 : 0 < h) (h1 : h ≤ 1 / 8) (hB : h ≤ B / 16) (X : E) (u : Dir E) :
    Integrable (fun v : Dir E => UU e M₂ A B l δ G h 0 (X, v)) (unif E) ∧
    ∫ v : Dir E, UU e M₂ A B l δ G h 0 (X, v) ∂unif E ≤ UU e M₂ A B l δ G h 1 (X, u) *
      (1 + RadiusCos.mN 1 * (1 + G * (exp (1 + 3 * (A + B)) * 1024)) / (Module.finrank ℝ E : ℝ)) := by
  have D0 : 0 < (Module.finrank ℝ E : ℝ) := by exact_mod_cast Module.finrank_pos
  obtain ⟨D, hD⟩ : ∃ D, D = (Module.finrank ℝ E : ℝ) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = RadiusCos.mN 1 := ⟨_, rfl⟩
  have m0 : 0 ≤ m := by rw [hm]; exact RadiusCos.mN_nonneg 1
  obtain ⟨S, hS⟩ : ∃ S, S = exp (1 + 3 * (A + B)) * 1024 := ⟨_, rfl⟩
  have S0 : 0 ≤ S := by rw [hS]; positivity
  have CM : ∀ a : E, ∫ v : Dir E, ⟪(v : E), a⟫ ^ 2 ∂unif E ≤ m * ‖a‖ ^ 2 / D := fun a => by
    have := RadiusCos.cos_moment a 1
    rwa [mul_one, pow_one, ← hm, ← hD] at this
  rw [← hD] at D0
  rw [← hD, ← hm, ← hS]
  have mpair : Measurable fun v : Dir E => (X, v) := measurable_prodMk_left
  have i2 : ∀ a : E, Integrable (fun v : Dir E => ⟪(v : E), a⟫ ^ 2) (unif E) := fun a => integrable_dir_pow a 2
  -- the bounded part
  obtain ⟨R, hR⟩ : ∃ R, R = ‖X‖ ^ 2 := ⟨_, rfl⟩
  have R0 : 0 ≤ R := by rw [hR]; positivity
  obtain ⟨χ, hχ⟩ : ∃ χ, χ = smoothTransition (M₂ - R) := ⟨_, rfl⟩
  have χ0 : 0 ≤ χ := by rw [hχ]; exact smoothTransition.nonneg _
  have χ1 : χ ≤ 1 := by rw [hχ]; exact smoothTransition.le_one _
  have ev : ∀ v : Dir E, Vt e M₂ 0 (obs (X, v)) = Vt e M₂ 0 (R, 0) + χ * e * (R - 1) * exp (-(2 * R)) * ⟪(v : E), X⟫ +
      χ * exp (-R) * ⟪(v : E), X⟫ ^ 2 := fun v => by
    have : obs (X, v) = (R, ⟪(v : E), X⟫) := by rw [hR, real_inner_comm]; rfl
    rw [this]; simp only [Vt, Vc, Vb, ← hχ]; ring
  have iV : Integrable (fun v : Dir E => Vt e M₂ 0 (obs (X, v))) (unif E) := by
    simp only [ev]; exact (quad_mean X _ _ _).1
  have mV : ∫ v : Dir E, Vt e M₂ 0 (obs (X, v)) ∂unif E ≤ Vt e M₂ 1 (obs (X, u)) + m / D := by
    simp only [ev]
    rw [(quad_mean X _ _ _).2]
    have a1 : Vt e M₂ 0 (R, 0) ≤ Vt e M₂ 1 (obs (X, u)) := by
      rw [hR]; exact Vt_refresh _ (by positivity)
    have a2 : χ * exp (-R) * ∫ v : Dir E, ⟪(v : E), X⟫ ^ 2 ∂unif E ≤ m / D := by
      have x1 : exp (-R) * R ≤ 1 := by
        rw [exp_neg, inv_mul_le_iff₀ (exp_pos R)]; linarith [add_one_le_exp R]
      have c1 := CM X
      rw [← hR] at c1
      calc χ * exp (-R) * ∫ v : Dir E, ⟪(v : E), X⟫ ^ 2 ∂unif E ≤ 1 * exp (-R) * (m * R / D) := by gcongr
        _ = (exp (-R) * R) * (m / D) := by ring
        _ ≤ 1 * (m / D) := by gcongr
        _ = _ := one_mul _
    linarith
  -- the exponential part
  obtain ⟨f₁, hf1⟩ : ∃ f₁, f₁ = fq A B l δ h 1 (X, u) := ⟨_, rfl⟩
  have f11 : 1 ≤ f₁ := by rw [hf1]; exact one_le_fq _ _ _ _ _ _ _
  have pt : ∀ v : Dir E, fq A B l δ h 0 (X, v) ≤ f₁ * (1 + S * ⟪(v : E), ‖X‖⁻¹ • X⟫ ^ 2) := fun v => by
    rw [hf1, hS]; exact full_refresh A0 B0 hδ hl h0 h1 hB X u v
  have ib : Integrable (fun v : Dir E => f₁ * (1 + S * ⟪(v : E), ‖X‖⁻¹ • X⟫ ^ 2)) (unif E) :=
    ((integrable_const _).add ((i2 _).const_mul _)).const_mul _
  have iF : Integrable (fun v : Dir E => fq A B l δ h 0 (X, v)) (unif E) := by
    refine ib.mono' ((measurable_fq A B l δ h 0).comp mpair).aestronglyMeasurable (.of_forall fun v => ?_)
    rw [Real.norm_of_nonneg (zero_le_one.trans (one_le_fq _ _ _ _ _ _ _))]; exact pt v
  have mF : ∫ v : Dir E, fq A B l δ h 0 (X, v) ∂unif E ≤ f₁ * (1 + S * (m / D)) := by
    refine (integral_mono iF ib pt).trans ?_
    rw [integral_const_mul, integral_add (integrable_const _) ((i2 _).const_mul _), integral_const_mul]
    simp only [integral_const, probReal_univ, one_smul]
    have n1 : ‖‖X‖⁻¹ • X‖ ^ 2 ≤ 1 := by
      refine pow_le_one₀ (norm_nonneg _) ?_
      rw [norm_smul, norm_inv, norm_norm]; exact inv_mul_le_one
    have c1 : ∫ v : Dir E, ⟪(v : E), ‖X‖⁻¹ • X⟫ ^ 2 ∂unif E ≤ m / D := by
      refine (CM _).trans ?_
      gcongr; exact mul_le_of_le_one_right m0 n1
    gcongr
  have iGF : Integrable (fun v : Dir E => G * (fq A B l δ h 0 (X, v) - 1)) (unif E) := (iF.sub (integrable_const 1)).const_mul G
  have iS : Integrable (fun v : Dir E => 1 / 8 * (Vt e M₂ 0 (obs (X, v)) + G * (fq A B l δ h 0 (X, v) - 1))) (unif E) :=
    (iV.add iGF).const_mul (1 / 8)
  refine ⟨(integrable_const 1).add iS, ?_⟩
  have eU : ∫ v : Dir E, UU e M₂ A B l δ G h 0 (X, v) ∂unif E = 1 + 1 / 8 * (∫ v : Dir E, Vt e M₂ 0 (obs (X, v)) ∂unif E +
      G * (∫ v : Dir E, fq A B l δ h 0 (X, v) ∂unif E - 1)) := by
    simp only [UU]
    rw [integral_add (integrable_const 1) iS, integral_const_mul (1 / 8), integral_add iV iGF, integral_const_mul G,
      integral_sub iF (integrable_const 1)]; simp
  rw [eU]
  have k1 := UU_ge (M₂ := M₂) (A := A) (B := B) (l := l) (δ := δ) (h := h) e0 e1 hG zero_le_one le_rfl (X, u)
  rw [← hf1] at k1
  have eU1 : UU e M₂ A B l δ G h 1 (X, u) = 1 + 1 / 8 * (Vt e M₂ 1 (obs (X, u)) + G * (f₁ - 1)) := by rw [hf1]; rfl
  obtain ⟨U₁, hU1⟩ : ∃ U₁, U₁ = UU e M₂ A B l δ G h 1 (X, u) := ⟨_, rfl⟩
  rw [← hU1] at k1 eU1 ⊢
  have G0 : 0 ≤ G := by linarith
  obtain ⟨i, hi⟩ : ∃ i, i = m / D := ⟨_, rfl⟩
  have i0 : 0 ≤ i := by rw [hi]; positivity
  have k2 : m * (1 + G * S) / D = (1 + G * S) * i := by rw [hi]; ring
  rw [k2]
  rw [← hi] at mV mF
  have k3 := mul_le_mul_of_nonneg_left mF G0
  have k4 : (1 + G * S) * i * f₁ ≤ (1 + G * S) * i * (4 / 3 * U₁) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have k5 : i * 1 ≤ i * f₁ := mul_le_mul_of_nonneg_left f11 i0
  have k6 : 0 ≤ (1 + G * S) * i * U₁ := mul_nonneg (by positivity) (by linarith)
  linarith

end U

/-! ### One step -/

set_option maxHeartbeats 1000000 in
/-- `UU` decreases by at least `c h f` in mean outside every neighbourhood of the fixed point. -/
theorem outer_drift {γn Γ B δ a₀ e θ : ℝ} (hγ : 0 < γn) (hΓ : 0 ≤ Γ) (ha : 0 < a₀) (B0 : 0 < B) (δ0 : 0 ≤ δ)
    (hδ : δ / a₀ ≤ 1 / 32) (e0 : 0 < e) (e1 : e * (5 + (γn + Γ) ^ 2 / 2) ≤ γn) (e2 : e ^ 2 ≤ γn / 2)
    (e3 : e * (1 + 1 / (4 * a₀)) ≤ 1 / 4) (θ0 : 0 ≤ θ) (θ1 : θ ≤ 1 / 2) : ∃ A l M₂ G : ℝ, 0 ≤ A ∧ 6 + 3 * (A + B) + δ ≤ l ∧
    6 ≤ G ∧ ∀ C q₁ : ℝ, 0 ≤ C → 0 < q₁ → ∃ c h₁ : ℝ, 0 < c ∧ 0 < h₁ ∧ h₁ ≤ 1 ∧ ∀ c' : ℝ, ∃ D₀ : ℝ, ∀ (E : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (K : E →L[ℝ] E) (h σ d κ ν : ℝ), Reg E γn Γ h σ d κ ν → Ns K c' d → h ≤ h₁ → D₀ ≤ d ^ 2 → ∀ R₀ : ℝ, |R₀ - 1| ≤ C * h →
    ∀ τ τ' : ℝ, 0 ≤ τ → τ ≤ τ' → τ' ≤ 1 → τ' - τ ≤ h / a₀ → ∀ s : E × Dir E,
      Integrable (fun ω => UU e M₂ A B l δ G h τ' (stepK h σ d κ ν K (s, ω))) (NL E) ∧
      (q₁ ≤ qp (1 / 2 + τ * (θ ^ 2 / 4)) θ ((obs s).1 - R₀) (obs s).2 →
        ∫ ω, UU e M₂ A B l δ G h τ' (stepK h σ d κ ν K (s, ω)) ∂NL E + h * (c * fq A B l δ h τ s) ≤
          UU e M₂ A B l δ G h τ s) := by
  obtain ⟨l, Cf, hf, hl, Cf0, hf0, hf1, HF⟩ := far_drift hγ hΓ B0 δ0 hδ
  obtain ⟨A, hA⟩ : ∃ A, A = 72 / γn := ⟨_, rfl⟩
  have A0 : 0 ≤ A := by rw [hA]; positivity
  rw [← hA] at hl HF
  have l6 : 6 ≤ l := by linarith
  obtain ⟨M₂, hM⟩ : ∃ M₂, M₂ = (l + 2) ^ 2 + 2 := ⟨_, rfl⟩
  have M0 : 0 ≤ M₂ := by rw [hM]; positivity
  obtain ⟨Cv, hv, Cv0, hv0, hv1, HV⟩ := core_drift hγ hΓ ha M0 e0 e1 e2 e3
  have e4 : e ≤ 1 / 4 := by
    have : 0 ≤ e * (1 / (4 * a₀)) := by positivity
    linarith
  obtain ⟨G, hG⟩ : ∃ G, G = 64 * (Cv + 2) := ⟨_, rfl⟩
  have G0 : 0 < G := by rw [hG]; positivity
  refine ⟨A, l, M₂, G, A0, hl, by rw [hG]; linarith, fun C q₁ C0 q10 => ?_⟩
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
  intro E _ _ _ _ _ K h σ d κ ν P NK hh hD R₀ hR₀ τ τ' t0 tt t1 t3 s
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
  obtain ⟨F1, F2⟩ := HF E K h σ d κ ν P NK hhf τ τ' t0 tt t1 t3 s
  obtain ⟨V1, V2⟩ := HV E K h σ d κ ν P NK hhv τ τ' t0 tt t1 t3 s
  rw [hε] at F2 V1 V2
  rw [hε2] at F2 V2
  have mstep : Measurable fun ω : E × E => stepK h σ d κ ν K (s, ω) := measurable_stepK.comp measurable_prodMk_left
  have iV : Integrable (fun ω => Vt e M₂ τ' (obs (stepK h σ d κ ν K (s, ω)))) (NL E) :=
    integrable_bdd ((measurable_Vt e M₂ τ').comp mstep) ⟨2, fun ω => Vt_bdd e0.le e4 (t0.trans tt) t1 (obs_le _)⟩
  have iF : Integrable (fun ω => G * (fq A B l δ h τ' (stepK h σ d κ ν K (s, ω)) - 1)) (NL E) :=
    (F1.sub (integrable_const 1)).const_mul G
  have iVF : Integrable (fun ω => 1 / 8 * (Vt e M₂ τ' (obs (stepK h σ d κ ν K (s, ω))) +
      G * (fq A B l δ h τ' (stepK h σ d κ ν K (s, ω)) - 1))) (NL E) := (iV.add iF).const_mul (1 / 8)
  refine ⟨(integrable_const 1).add iVF, fun hq => ?_⟩
  have eU : ∫ ω, UU e M₂ A B l δ G h τ' (stepK h σ d κ ν K (s, ω)) ∂NL E =
      1 + 1 / 8 * (∫ ω, Vt e M₂ τ' (obs (stepK h σ d κ ν K (s, ω))) ∂NL E +
        G * (∫ ω, fq A B l δ h τ' (stepK h σ d κ ν K (s, ω)) ∂NL E - 1)) := by
    simp only [UU]
    rw [integral_add (integrable_const 1) iVF, integral_const_mul (1 / 8), integral_add iV iF, integral_const_mul G,
      integral_sub F1 (integrable_const 1)]; simp
  rw [eU, UU]
  have f1 := one_le_fq A B l δ h τ s
  have y0 := yq_nonneg A B l δ h τ s
  obtain ⟨c, hc⟩ : ∃ c, c = min (1 / 8) (c₇ * q₁ / 512) := ⟨_, rfl⟩
  have c1 : c ≤ 1 / 8 := by rw [hc]; exact min_le_left _ _
  have c2 : c ≤ c₇ * q₁ / 512 := by rw [hc]; exact min_le_right _ _
  rw [← hc]
  have hfc : fq A B l δ h τ s = cosh (yq A B l δ h τ s) := rfl
  have hi0 : 0 ≤ h * i := by positivity
  rcases le_total 1 (yq A B l δ h τ s) with hy | hy
  · -- far away
    have s1 := half_cosh_le hy
    rw [← hfc] at s1
    generalize ∫ ω, fq A B l δ h τ' (stepK h σ d κ ν K (s, ω)) ∂NL E = I₁ at *
    generalize ∫ ω, Vt e M₂ τ' (obs (stepK h σ d κ ν K (s, ω))) ∂NL E = I₂ at *
    generalize fq A B l δ h τ s = f at *
    generalize sinh (yq A B l δ h τ s) = sh at *
    generalize Vt e M₂ τ (obs s) = v at *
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
    have f2 : fq A B l δ h τ s ≤ 2 := cosh_le_two y0 hy
    have sh0 : 0 ≤ sinh (yq A B l δ h τ s) := sinh_nonneg_iff.mpr y0
    have X1 : ‖s.1‖ ≤ l + 2 := by
      have a1 := (mid_norm h0.le s.1 s.2).1
      have a2 := LL_ge (rd_Ph A0 B0.le) (mid h s.1 s.2) s.2
      have a4 : LL (Ph A B) (mid h s.1 s.2) s.2 + τ * δ - l ≤ yq A B l δ h τ s := le_max_left _ _
      have a5 : 0 ≤ τ * δ := mul_nonneg t0 δ0
      linarith
    have R1 : (obs s).1 ≤ M₂ - 2 := by
      rw [hM, add_sub_cancel_right]; exact pow_le_pow_left₀ (norm_nonneg _) X1 2
    have R0 : 0 ≤ (obs s).1 := (sq_nonneg _).trans (obs_le s)
    have V3 := V2 (by linarith)
    have DB : c₇ * (q₁ / 8) ≤ Db γn e (obs s) := by
      have p1 : 1 / 2 + τ * (θ ^ 2 / 4) ≤ 1 := by
        have a1 : τ * (θ ^ 2 / 4) ≤ 1 * (θ ^ 2 / 4) := mul_le_mul_of_nonneg_right (tt.trans t1) (by positivity)
        have a2 : θ ^ 2 ≤ 1 := pow_le_one₀ θ0 (by linarith)
        linarith
      have q2 := hq.trans (qp_le θ0 θ1 p1 _ _)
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
    generalize ∫ ω, fq A B l δ h τ' (stepK h σ d κ ν K (s, ω)) ∂NL E = I₁ at *
    generalize ∫ ω, Vt e M₂ τ' (obs (stepK h σ d κ ν K (s, ω))) ∂NL E = I₂ at *
    generalize fq A B l δ h τ s = f at *
    generalize sinh (yq A B l δ h τ s) = sh at *
    generalize Vt e M₂ τ (obs s) = v at *
    generalize Db γn e (obs s) = db at *
    have t1' : (Cf * (h * h) + Cf' * (h * i)) * f ≤ (Cf * (h * h) + Cf' * (h * i)) * 2 := by gcongr
    have t2 : 0 ≤ h / 16 * sh := by positivity
    have t3' := mul_le_mul_of_nonneg_left DB h0.le
    have t4 : I₁ - f ≤ 2 * (Cf * (h * h) + Cf' * (h * i)) := by linarith
    have t5 := mul_le_mul_of_nonneg_left t4 G0.le
    have t6 : a * h + a' * i ≤ c₇ * q₁ / 32 := by linarith
    have t7 := mul_le_mul_of_nonneg_left t6 h0.le
    have t8 : I₂ - v + G * (I₁ - f) ≤ -(h * (c₇ * q₁ / 32)) := by rw [haa, haa'] at t7; linarith
    have t10 : c * f ≤ c₇ * q₁ / 512 * 2 := mul_le_mul c2 f2 (by linarith) (by positivity)
    have t11 := mul_le_mul_of_nonneg_left t10 h0.le
    linarith

end RTS.StepUGlue
