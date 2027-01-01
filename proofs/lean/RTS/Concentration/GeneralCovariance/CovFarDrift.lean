import RTS.Concentration.GeneralCovariance.CovFarIncrement
import RTS.Concentration.GeneralCovariance.CovObservables
import RTS.Concentration.UniformStep.FarDriftOneStep
import RTS.Concentration.LimitMap.UniformDirectionCosine

/-!
# Drift of `cosh((LL + τ δ - l)₊)` over one step (`ass:C`, constants that do not depend on the step)

`far_drift`: `E f' ≤ f - (h/16) sinh(y₊) + (C h² + C' h/D) f`, where the weight `τ` may grow by `h/a₀` in the step. Only `C'`
depends on the noise. `full_refresh`: a new uniform direction, together with the change of `τ` from `1` to `0`, raises `f` at
most by the factor `1 + C ⟪X/|X|, e⟫²`.
-/

open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace

namespace RTS.StepUFarDrift

open Sampler NoisyStep DstarNear DstarMoments DstarKick DstarState StepMoments CoordDrift
open DstarRadial (ph ph_mono ph_zero ph_of_nonneg cosh_step cosh_add_le cos_le)
open DstarIncr hiding near_incr
open DstarFar (unit_of)
open DstarFarDrift (mid_norm)
open StepUNoise StepURadial StepUFar

section fns
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def yq (A B l δ h τ : ℝ) (s : E × Dir E) : ℝ := max (LL (Ph A B) (mid h s.1 s.2) s.2 + τ * δ - l) 0
noncomputable def fq (A B l δ h τ : ℝ) (s : E × Dir E) : ℝ := cosh (yq A B l δ h τ s)

theorem yq_nonneg (A B l δ h τ : ℝ) (s : E × Dir E) : 0 ≤ yq A B l δ h τ s := le_max_right _ _
theorem one_le_fq (A B l δ h τ : ℝ) (s : E × Dir E) : 1 ≤ fq A B l δ h τ s := one_le_cosh _

theorem measurable_yq [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (A B l δ h τ : ℝ) :
    Measurable (yq A B l δ h τ : E × Dir E → ℝ) := by
  have h1 : Measurable fun s : E × Dir E => (s.2 : E) := measurable_subtypeVal.comp measurable_snd
  have h2 : Measurable fun s : E × Dir E => mid h s.1 s.2 := by
    simp only [mid]; exact measurable_fst.add (h1.const_smul (h / 2))
  unfold yq LL Ph ph; fun_prop

theorem measurable_fq [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (A B l δ h τ : ℝ) :
    Measurable (fq A B l δ h τ : E × Dir E → ℝ) := by
  have := measurable_yq (E := E) A B l δ h τ
  unfold fq; exact measurable_cosh.comp this

/-- `f = 1` for small positions. -/
theorem fq_one {A B l δ h τ : ℝ} (A0 : 0 ≤ A) (B0 : 0 ≤ B) (δ0 : 0 ≤ δ) (h0 : 0 ≤ h) (t1 : τ ≤ 1) {s : E × Dir E}
    (hs : ‖s.1‖ + h / 2 + 3 * (A + B) + δ ≤ l) : yq A B l δ h τ s = 0 ∧ fq A B l δ h τ s = 1 := by
  have k : yq A B l δ h τ s = 0 := by
    refine max_eq_right ?_
    have a1 := LL_le (rd_Ph A0 B0) (mid h s.1 s.2) s.2
    have a2 := (mid_norm h0 s.1 s.2).2
    have a3 : τ * δ ≤ 1 * δ := mul_le_mul_of_nonneg_right t1 δ0
    linarith
  exact ⟨k, by rw [fq, k, cosh_zero]⟩

/-- A new direction `e` in place of `u`, with weight `0` in place of `1`. -/
theorem full_refresh {A B l δ h : ℝ} (A0 : 0 ≤ A) (B0 : 0 < B) (hδ : δ = B / 2) (hl : 6 + 3 * (A + B) + δ ≤ l) (h0 : 0 < h)
    (h1 : h ≤ 1 / 8) (hB : h ≤ B / 16) (X : E) (u e : Dir E) :
    fq A B l δ h 0 (X, e) ≤
      fq A B l δ h 1 (X, u) * (1 + exp (1 + 3 * (A + B)) * 1024 * ⟪(e : E), ‖X‖⁻¹ • X⟫ ^ 2) := by
  obtain ⟨L, hL⟩ : ∃ L, L = 3 * (A + B) := ⟨_, rfl⟩
  have L0 : 0 ≤ L := by rw [hL]; positivity
  have δ0 : 0 ≤ δ := by rw [hδ]; positivity
  have hΦ := rd_Ph A0 B0.le
  rw [← hL] at hl hΦ ⊢
  have f1 := one_le_fq A B l δ h 1 (X, u)
  have f0 : 0 ≤ fq A B l δ h 1 (X, u) := by linarith
  have g0 : 0 ≤ exp (1 + L) * 1024 * ⟪(e : E), ‖X‖⁻¹ • X⟫ ^ 2 := by positivity
  rcases le_or_gt ‖X‖ 5 with c | c
  · rw [(fq_one A0 B0.le δ0 h0.le zero_le_one (s := (X, e)) (by rw [← hL]; simp only; linarith)).2]
    nlinarith
  obtain ⟨N, hN⟩ : ∃ N, N = ‖mid h X e‖ := ⟨_, rfl⟩
  obtain ⟨n1, n2⟩ := mid_norm h0.le X e
  have n3 := (mid_norm h0.le X u).1
  rw [← hN] at n1 n2
  have l1 := LL_ge hΦ (mid h X u) u
  have y1 : LL (Ph A B) (mid h X u) u + 1 * δ - l ≤ yq A B l δ h 1 (X, u) := le_max_left _ _
  have y0 := yq_nonneg A B l δ h 1 (X, u)
  have X0 : 0 < ‖X‖ := by linarith
  have ea : ⟪(e : E), ‖X‖⁻¹ • X⟫ = ⟪X, (e : E)⟫ / ‖X‖ := by rw [real_inner_smul_right, real_inner_comm]; ring
  rcases le_or_gt |⟪(e : E), ‖X‖⁻¹ • X⟫| (1 / 32) with g | g
  · have g1 := (abs_le.mp g).2
    rw [ea, div_le_iff₀ X0] at g1
    have N0 : 0 < N := by linarith
    have ce : ⟪mid h X e, (e : E)⟫ / N ≤ 1 / 8 := by
      rw [div_le_iff₀ N0, mid, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, unit_dir]
      linarith
    have p1 : Ph A B (⟪mid h X e, (e : E)⟫ / N) ≤ 25 / 64 * B := by
      refine (hΦ.mono ce).trans (le_of_eq ?_)
      rw [Ph, ph_zero (by norm_num), ph_of_nonneg (by norm_num)]; ring
    have le0 : LL (Ph A B) (mid h X e) e ≤ N + 25 / 64 * B := by rw [LL, ← hN]; linarith
    have key : yq A B l δ h 0 (X, e) ≤ yq A B l δ h 1 (X, u) := by
      refine max_le ?_ y0
      simp only; rw [zero_mul]; linarith
    calc fq A B l δ h 0 (X, e) ≤ fq A B l δ h 1 (X, u) :=
          cosh_le_cosh.mpr (by rw [abs_of_nonneg (yq_nonneg _ _ _ _ _ _ _), abs_of_nonneg y0]; exact key)
      _ ≤ _ := le_mul_of_one_le_right f0 (by linarith)
  · have g2 : 1 ≤ 1024 * ⟪(e : E), ‖X‖⁻¹ • X⟫ ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num) g.le 2
      rw [sq_abs] at this; linarith
    have le0 := LL_le hΦ (mid h X e) e
    have key : yq A B l δ h 0 (X, e) ≤ yq A B l δ h 1 (X, u) + (1 + L) := by
      refine max_le ?_ (by linarith)
      simp only; rw [zero_mul]; linarith
    calc fq A B l δ h 0 (X, e) ≤ cosh (yq A B l δ h 1 (X, u) + (1 + L)) :=
          cosh_le_cosh.mpr (by
            rw [abs_of_nonneg (yq_nonneg _ _ _ _ _ _ _), abs_of_nonneg (by linarith)]; exact key)
      _ ≤ exp (1 + L) * fq A B l δ h 1 (X, u) := cosh_add_le (by linarith)
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_left g2 (mul_nonneg f0 (exp_pos (1 + L)).le)
          linarith

end fns

/-- The part of the increment that the partial refresh decides: mean and square are at most a constant times `h/D`. -/
theorem refresh_bd {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {γn Γ h σ d κ ν L : ℝ} {Φ : ℝ → ℝ} (hΦ : Rd Φ L) (K : E →L[ℝ] E)
    (P : Reg E γn Γ h σ d κ ν) (h1 : h ≤ 1) (hΓh : 6 * (Γ * h) ≤ 1) (s : E × Dir E) {a : E} (na' : ‖a‖ ≤ 1) :
    Bd (NL E) (fun ω => h / 2 * (⟪a, ((stepK h σ d κ ν K (s, ω)).2 : E)⟫ -
        ⟪a, (dirK h σ d κ s.1 s.2 (K ω.1) : E)⟫ / √(1 + ν ^ 2 * d ^ 2)) +
      (Φ (1 * ⟪a, ((stepK h σ d κ ν K (s, ω)).2 : E)⟫) -
        Φ (1 * (⟪a, (dirK h σ d κ s.1 s.2 (K ω.1) : E)⟫ / √(1 + ν ^ 2 * d ^ 2)))))
      (Cl L (Ks (6 * Γ) (Kb CR MG)) * (h / d ^ 2)) (Cl L (Ks (6 * Γ) (Kb CR MG)) * (h / d ^ 2)) := by
  have h0 := P.par.h0
  have L0 := hΦ.L0
  obtain ⟨ε0, ε1⟩ := P.eps_le h1
  have hν := P.nu_le (by linarith)
  have hT := P.T_le (by linarith)
  obtain ⟨ρ0, ρ1⟩ := P.rho
  have sm : ∀ e : Dir E, |⟪a, (e : E)⟫ / √(1 + ν ^ 2 * d ^ 2)| ≤ 1 := fun e => by
    have eq0 : ⟪a, (e : E)⟫ / √(1 + ν ^ 2 * d ^ 2) = 1 / √(1 + ν ^ 2 * d ^ 2) * ⟪a, (e : E)⟫ := by ring
    rw [eq0, abs_mul, abs_of_pos ρ0]
    exact mul_le_one₀ ρ1 (abs_nonneg _) (inner_dir_le na' e)
  refine DstarFarDrift.Bd.prod ?_ ⟨2 + L * 2, fun ω => ?_⟩ fun ζ => ?_
  · have mstep : Measurable fun ω : E × E => stepK h σ d κ ν K (s, ω) := measurable_stepK.comp measurable_prodMk_left
    have m1 : Measurable fun ω : E × E => ((stepK h σ d κ ν K (s, ω)).2 : E) :=
      measurable_subtypeVal.comp (measurable_snd.comp mstep)
    have m2 : Measurable fun ω : E × E => (dirK h σ d κ s.1 s.2 (K ω.1) : E) :=
      measurable_subtypeVal.comp ((MeanStep.measurable_dirK_right s).comp (K.continuous.measurable.comp measurable_fst))
    have n1 : Measurable fun ω : E × E => ⟪a, ((stepK h σ d κ ν K (s, ω)).2 : E)⟫ := measurable_const.inner m1
    have n2 : Measurable fun ω : E × E => ⟪a, (dirK h σ d κ s.1 s.2 (K ω.1) : E)⟫ := measurable_const.inner m2
    have mp := hΦ.mono.measurable
    exact ((n1.sub (n2.div_const _)).const_mul _).add
      ((mp.comp (n1.const_mul 1)).sub (mp.comp ((n2.div_const _).const_mul 1)))
  · have b1 := inner_dir_le na' (stepK h σ d κ ν K (s, ω)).2
    have b2 := sm (dirK h σ d κ s.1 s.2 (K ω.1))
    have b3 := hΦ.lip _ ((le_abs_self _).trans b2) _ ((le_abs_self _).trans b1)
    have b4 := (abs_sub ⟪a, ((stepK h σ d κ ν K (s, ω)).2 : E)⟫
      (⟪a, (dirK h σ d κ s.1 s.2 (K ω.1) : E)⟫ / √(1 + ν ^ 2 * d ^ 2))).trans (add_le_add b1 b2)
    simp only [one_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (by positivity)]
      have := mul_le_mul (by linarith : h / 2 ≤ 1) b4 (abs_nonneg _) zero_le_one; linarith
    · exact b3.trans (mul_le_mul_of_nonneg_left (by linarith) L0)
  · have N := (near_refresh P.dpos P.par.hD P.par.h16 (by linarith) na' (dirK h σ d κ s.1 s.2 (K ζ))).scale
      (ε' := h / d ^ 2) (C := 6 * Γ) (sq_nonneg _) hν
    have n1 : ∀ ζ' : E, ⟪a, (nrm (dirK h σ d κ s.1 s.2 (K ζ)) ((dirK h σ d κ s.1 s.2 (K ζ) : E) + ν • ζ') : E)⟫ ≤ 1 :=
      fun ζ' => (le_abs_self _).trans (inner_dir_le na' _)
    have n2 : ⟪a, (dirK h σ d κ s.1 s.2 (K ζ) : E)⟫ / √(1 + ν ^ 2 * d ^ 2) ≤ 1 := (le_abs_self _).trans (sm _)
    have n3 : |h / 2| ≤ 1 := by rw [abs_of_nonneg (by positivity)]; linarith
    exact near_incr (α := h / 2) (c := 1) hΦ N ε0 n1 n2 zero_le_one le_rfl n3

set_option maxHeartbeats 1000000 in
/-- The drift at large radius, with the weight `72/γn`. The weight `B` of the middle range and the size `δ` of the term that grows along a
trajectory are free. The radius, the largest step and the term of order `h²` do not depend on the noise. -/
theorem far_drift {γn Γ B δ a₀ : ℝ} (hγ : 0 < γn) (hΓ : 0 ≤ Γ) (B0 : 0 < B) (δ0 : 0 ≤ δ) (hδ : δ / a₀ ≤ 1 / 32) :
    ∃ l C h₁ : ℝ, 6 + 3 * (72 / γn + B) + δ ≤ l ∧ 0 ≤ C ∧ 0 < h₁ ∧ h₁ ≤ 1 ∧ ∀ c' : ℝ, ∃ C', 0 ≤ C' ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (K : E →L[ℝ] E) (h σ d κ ν : ℝ), Reg E γn Γ h σ d κ ν → Ns K c' d → h ≤ h₁ →
    ∀ τ τ' : ℝ, 0 ≤ τ → τ ≤ τ' → τ' ≤ 1 → τ' - τ ≤ h / a₀ → ∀ s : E × Dir E,
      Integrable (fun ω => fq (72 / γn) B l δ h τ' (stepK h σ d κ ν K (s, ω))) (NL E) ∧
      ∫ ω, fq (72 / γn) B l δ h τ' (stepK h σ d κ ν K (s, ω)) ∂NL E ≤ fq (72 / γn) B l δ h τ s - h / 16 * sinh (yq (72 / γn) B l δ h τ s) +
        (C * h ^ 2 + C' * (h / d ^ 2)) * fq (72 / γn) B l δ h τ s := by
  obtain ⟨C, ρ₃, h₁, C0, ρ4, ρC, h10, h11, hΓ1, H⟩ := kick_incr hγ hΓ B0
  obtain ⟨A, hA⟩ : ∃ A, A = 72 / γn := ⟨_, rfl⟩
  have A0 : 0 ≤ A := by rw [hA]; positivity
  rw [← hA] at ρC H ⊢
  obtain ⟨L, hL⟩ : ∃ L, L = 3 * (A + B) := ⟨_, rfl⟩
  have L0 : 0 ≤ L := by rw [hL]; positivity
  have hΦ := rd_Ph A0 B0.le
  rw [← hL] at hΦ
  obtain ⟨c₁, hc1⟩ : ∃ c₁, c₁ = Cl L (Ks (6 * Γ) (Kb CR MG)) := ⟨_, rfl⟩
  have c10 : 0 ≤ c₁ := by rw [hc1]; exact Cl_nonneg L0 _
  obtain ⟨T, hT'⟩ : ∃ T, T = 3 + L := ⟨_, rfl⟩
  have T0 : 0 ≤ T := by rw [hT']; positivity
  refine ⟨ρ₃ + 2 + L + δ, C + 2 * exp T * (2 * (1 + 2 * C)), h₁, by linarith, by positivity, h10, h11, fun c' => ?_⟩
  obtain ⟨C', C'0, H⟩ := H c'
  refine ⟨C' + c₁ + 2 * exp T * (4 * (C' + c₁)), by positivity, ?_⟩
  intro E _ _ _ _ _ K h σ d κ ν P NK hh τ τ' t0 tt t1 t3 s
  obtain ⟨l, hl⟩ : ∃ l, l = ρ₃ + 2 + L + δ := ⟨_, rfl⟩
  rw [← hl]
  have h0 := P.par.h0
  have h1 : h ≤ 1 := hh.trans h11
  obtain ⟨ε0, ε1⟩ := P.eps_le h1
  have e0 : 0 ≤ h ^ 2 := sq_nonneg h
  have hΓh : 6 * (Γ * h) ≤ 1 := by have := mul_le_mul_of_nonneg_left hh hΓ; linarith
  obtain ⟨Y, hY⟩ : ∃ Y, Y = mid h s.1 s.2 := ⟨_, rfl⟩
  have mstep : Measurable fun ω : E × E => stepK h σ d κ ν K (s, ω) := measurable_stepK.comp measurable_prodMk_left
  have mf : Measurable fun ω : E × E => fq A B l δ h τ' (stepK h σ d κ ν K (s, ω)) := (measurable_fq A B l δ h τ').comp mstep
  have hmid : ∀ ω : E × E, mid h (stepK h σ d κ ν K (s, ω)).1 (stepK h σ d κ ν K (s, ω)).2 =
      Y + (h / 2) • (dirK h σ d κ s.1 s.2 (K ω.1) : E) + (h / 2) • ((stepK h σ d κ ν K (s, ω)).2 : E) :=
    fun ω => by rw [hY]; rfl
  have t1' : τ * δ ≤ 1 * δ := mul_le_mul_of_nonneg_right (tt.trans t1) δ0
  have t2' : τ' * δ ≤ 1 * δ := mul_le_mul_of_nonneg_right t1 δ0
  rcases le_or_gt ‖Y‖ ρ₃ with c | c
  · -- the function is constant near the origin
    have k1 : yq A B l δ h τ s = 0 := by
      refine max_eq_right ?_
      have := LL_le hΦ Y s.2
      rw [← hY]; linarith
    have k2 : ∀ ω : E × E, fq A B l δ h τ' (stepK h σ d κ ν K (s, ω)) = 1 := fun ω => by
      have : yq A B l δ h τ' (stepK h σ d κ ν K (s, ω)) = 0 := by
        refine max_eq_right ?_
        have a1 := LL_le hΦ (mid h (stepK h σ d κ ν K (s, ω)).1 (stepK h σ d κ ν K (s, ω)).2) (stepK h σ d κ ν K (s, ω)).2
        have a2 : ‖mid h (stepK h σ d κ ν K (s, ω)).1 (stepK h σ d κ ν K (s, ω)).2‖ ≤ ‖Y‖ + h := by
          rw [hmid]
          have b1 := norm_add_le (Y + (h / 2) • (dirK h σ d κ s.1 s.2 (K ω.1) : E))
            ((h / 2) • ((stepK h σ d κ ν K (s, ω)).2 : E))
          have b2 := norm_add_le Y ((h / 2) • (dirK h σ d κ s.1 s.2 (K ω.1) : E))
          rw [norm_smul, unit_dir, mul_one, Real.norm_of_nonneg (by positivity)] at b1 b2
          linarith
        linarith
      rw [fq, this, cosh_zero]
    simp only [k2]
    refine ⟨integrable_const _, ?_⟩
    rw [fq, k1, cosh_zero, sinh_zero]
    have a1 : 0 ≤ (C + 2 * exp T * (2 * (1 + 2 * C))) * h ^ 2 := by positivity
    have a2 : 0 ≤ (C' + c₁ + 2 * exp T * (4 * (C' + c₁))) * (h / d ^ 2) := by positivity
    simp; linarith
  have Y4 : 4 ≤ ‖Y‖ := by linarith
  have ρpos : 0 < ‖Y‖ := by linarith
  have Yn : Y ≠ 0 := norm_pos_iff.mp ρpos
  have na := unit_of Yn
  obtain ⟨X, x1, x2⟩ := H E K h σ d κ ν P NK hh Y s.2 c
  have hT := P.T_le (by linarith)
  have hν := P.nu_le (by linarith)
  obtain ⟨ρ0, ρ1⟩ := P.rho
  have eq0 : ∀ x : ℝ, x / √(1 + ν ^ 2 * d ^ 2) = 1 / √(1 + ν ^ 2 * d ^ 2) * x := fun x => by ring
  obtain ⟨a, ha⟩ : ∃ a, a = ‖Y‖⁻¹ • Y := ⟨_, rfl⟩
  have hdir : ∀ ζ : E, dirK h σ d κ s.1 s.2 (K ζ) = KK ((κ * h) • (-Y + (σ / d) • K ζ)) s.2 := fun ζ => by rw [hY]; rfl
  -- the part of the increment decided by the refresh
  obtain ⟨Φ, hP⟩ : ∃ Φ, Φ = Ph A B := ⟨_, rfl⟩
  rw [← hP] at hΦ x1
  obtain ⟨ξ, hξ⟩ : ∃ ξ : E × E → ℝ, ξ = fun ω => h / 2 * (⟪a, ((stepK h σ d κ ν K (s, ω)).2 : E)⟫ -
      ⟪a, (dirK h σ d κ s.1 s.2 (K ω.1) : E)⟫ / √(1 + ν ^ 2 * d ^ 2)) +
      (Φ (1 * ⟪a, ((stepK h σ d κ ν K (s, ω)).2 : E)⟫) -
        Φ (1 * (⟪a, (dirK h σ d κ s.1 s.2 (K ω.1) : E)⟫ / √(1 + ν ^ 2 * d ^ 2)))) := ⟨_, rfl⟩
  have na' : ‖a‖ ≤ 1 := by rw [ha]; exact na.le
  have Bξ : Bd (NL E) ξ (c₁ * (h / d ^ 2)) (c₁ * (h / d ^ 2)) := by
    rw [hξ, hc1]; exact refresh_bd hΦ K P h1 hΓh s na'
  have dτ : (τ' - τ) * δ ≤ h / 32 := by
    calc (τ' - τ) * δ ≤ h / a₀ * δ := mul_le_mul_of_nonneg_right t3 δ0
      _ = h * (δ / a₀) := by ring
      _ ≤ h * (1 / 32) := mul_le_mul_of_nonneg_left hδ h0.le
      _ = _ := by ring
  have BB := (Bd.const (P := NL E) (h / 32)).add ((DstarFarDrift.Bd.fst (P' := stdGaussian E) x2).add Bξ)
  -- the pointwise bound of the increment
  obtain ⟨y, hy⟩ : ∃ y, y = LL Φ Y s.2 + τ * δ - l := ⟨_, rfl⟩
  have hyp : yq A B l δ h τ s = max y 0 := by rw [hy, hY, hP]; rfl
  have qY : (2 * L + 1) * (h / ‖Y‖) ≤ h / 16 := by
    rw [← mul_div_assoc, div_le_div_iff₀ ρpos (by norm_num), hL]
    have := mul_le_mul_of_nonneg_left (ρC.trans c.le) h0.le; linarith
  have tY : ⟪Y, (s.2 : E)⟫ / ‖Y‖ = ⟪a, (s.2 : E)⟫ := by rw [ha, real_inner_smul_left, div_eq_inv_mul]
  have stepx : ∀ ω : E × E, LL Φ (mid h (stepK h σ d κ ν K (s, ω)).1 (stepK h σ d κ ν K (s, ω)).2)
        (stepK h σ d κ ν K (s, ω)).2 + τ' * δ - (LL Φ Y s.2 + τ * δ) ≤ h / 32 + (X ω.1 + ξ ω) ∧
      LL Φ (mid h (stepK h σ d κ ν K (s, ω)).1 (stepK h σ d κ ν K (s, ω)).2) (stepK h σ d κ ν K (s, ω)).2 + τ' * δ -
        (LL Φ Y s.2 + τ * δ) ≤ T := fun ω => by
    have Ls := LL_step hΦ (e₁ := dirK h σ d κ s.1 s.2 (K ω.1)) (e₂ := (stepK h σ d κ ν K (s, ω)).2) Y4 h0 h1
    rw [← hmid, ← ha] at Ls
    have Lz : LL Φ Y s.2 = ‖Y‖ + Φ ⟪a, (s.2 : E)⟫ := by rw [LL, tY]
    have X1 := x1 ω.1
    rw [← hdir, ← ha] at X1
    have b1 := (le_abs_self _).trans (inner_dir_le na' (stepK h σ d κ ν K (s, ω)).2)
    have b2 := (le_abs_self _).trans (inner_dir_le na' (dirK h σ d κ s.1 s.2 (K ω.1)))
    constructor
    · rw [hξ, Lz]
      unfold Bv at X1
      simp only [one_mul]
      rw [eq0]
      linarith
    · have b3 := hΦ.le _ b1
      have b4 := hΦ.nn ⟪a, (s.2 : E)⟫
      have b5 : h / 2 * (⟪a, (dirK h σ d κ s.1 s.2 (K ω.1) : E)⟫ + ⟪a, ((stepK h σ d κ ν K (s, ω)).2 : E)⟫) ≤ h / 2 * 2 := by
        gcongr; linarith
      rw [Lz, hT']; linarith
  obtain ⟨Z, hZ⟩ : ∃ Z : E × E → ℝ, Z = fun ω => h / 32 + (X ω.1 + ξ ω) := ⟨_, rfl⟩
  have BZ : Bd (NL E) Z (h / 32 + (-(h / 8) + (C * h ^ 2 + C' * (h / d ^ 2)) + c₁ * (h / d ^ 2)))
      (2 * ((h / 32) ^ 2 + 2 * ((C * h ^ 2 + C' * (h / d ^ 2)) + c₁ * (h / d ^ 2)))) := by rw [hZ]; exact BB
  have ptw : ∀ ω : E × E, fq A B l δ h τ' (stepK h σ d κ ν K (s, ω)) ≤ cosh (max y 0) + sinh (max y 0) * Z ω +
      2 * exp T * cosh (max y 0) * Z ω ^ 2 := fun ω => by
    obtain ⟨p1, p2⟩ := stepx ω
    have := cosh_step (y := y) p1 p2 T0
    rw [hZ]
    refine le_trans (le_of_eq ?_) this
    rw [fq, yq, hy, hP]; congr 2; ring
  have ir : Integrable (fun ω : E × E => cosh (max y 0) + sinh (max y 0) * Z ω) (NL E) :=
    (integrable_const _).add (BZ.i1.const_mul _)
  have ir' : Integrable (fun ω : E × E => cosh (max y 0) + sinh (max y 0) * Z ω +
      2 * exp T * cosh (max y 0) * Z ω ^ 2) (NL E) := ir.add (BZ.i2.const_mul _)
  have fi : Integrable (fun ω => fq A B l δ h τ' (stepK h σ d κ ν K (s, ω))) (NL E) := by
    refine ir'.mono' mf.aestronglyMeasurable (.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ fq A B l δ h τ' (stepK h σ d κ ν K (s, ω)) from (cosh_pos _).le)]; exact ptw ω
  refine ⟨fi, (integral_mono fi ir' ptw).trans ?_⟩
  have hf : fq A B l δ h τ s = cosh (max y 0) := by rw [fq, hyp]
  have e1 : ∫ ω, (cosh (max y 0) + sinh (max y 0) * Z ω) ∂NL E = cosh (max y 0) + sinh (max y 0) * ∫ ω, Z ω ∂NL E := by
    have := integral_add (μ := NL E) (integrable_const (cosh (max y 0))) (BZ.i1.const_mul (sinh (max y 0)))
    rw [integral_const_mul (sinh (max y 0))] at this
    simp only [integral_const, probReal_univ, one_smul] at this
    exact this
  rw [integral_add ir (BZ.i2.const_mul _), e1, integral_const_mul (2 * exp T * cosh (max y 0)), hf, hyp]
  have M1 := BZ.mean
  have M2 := BZ.sq
  obtain ⟨I₁, hI1⟩ : ∃ I₁, I₁ = ∫ ω, Z ω ∂NL E := ⟨_, rfl⟩
  obtain ⟨I₂, hI2⟩ : ∃ I₂, I₂ = ∫ ω, Z ω ^ 2 ∂NL E := ⟨_, rfl⟩
  rw [← hI1] at M1 ⊢
  rw [← hI2] at M2 ⊢
  have co : 0 < cosh (max y 0) := cosh_pos _
  have sc : sinh (max y 0) ≤ cosh (max y 0) := (sinh_lt_cosh _).le
  have s0 : 0 ≤ sinh (max y 0) := sinh_nonneg_iff.mpr (le_max_right _ _)
  generalize cosh (max y 0) = co' at *
  generalize sinh (max y 0) = si at *
  have eB := exp_pos T
  generalize exp T = eb at *
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = C * h ^ 2 + (C' + c₁) * (h / d ^ 2) := ⟨_, rfl⟩
  have Q0 : 0 ≤ Q := by rw [hQ]; positivity
  have t1 := mul_le_mul_of_nonneg_left (show I₁ ≤ -(h / 16) + Q by rw [hQ]; linarith) s0
  have t2 := mul_le_mul_of_nonneg_left (show I₂ ≤ 2 * h ^ 2 + 4 * Q by rw [hQ]; linarith) (by positivity : 0 ≤ 2 * eb * co')
  have t3 := mul_le_mul_of_nonneg_right sc Q0
  have e2 : (C + 2 * eb * (2 * (1 + 2 * C))) * h ^ 2 + (C' + c₁ + 2 * eb * (4 * (C' + c₁))) * (h / d ^ 2) =
      Q + 2 * eb * (2 * h ^ 2 + 4 * Q) := by rw [hQ]; ring
  rw [e2]
  linarith

end RTS.StepUFarDrift
