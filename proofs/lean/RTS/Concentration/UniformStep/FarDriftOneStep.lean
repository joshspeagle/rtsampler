import RTS.Concentration.UniformStep.FarDriftCosh
import RTS.Concentration.FixedStep.ConditionalStepMean

/-!
# Drift of `cosh((|Y| + C₂ ph - l₀)₊)` over one step (`lem:unif-far`, used for `thm:uniform`)

`far_drift`: with constants that depend only on the frictions, `E f₁ ≤ f - (h/8) sinh(y₊) + C(h² + h/D) f`, for all states and
all `h ≤ h₁`.
-/

open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace

namespace RTS.DstarFarDrift

open Sampler NoisyStep DstarNear DstarMoments DstarKick DstarState DstarTurn DstarRadial DstarIncr DstarFar StepMoments

section Bd
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} {a b : ℝ}

theorem Bd.fst [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {X : Ω → ℝ} (h : Bd P X a b) :
    Bd (P.prod P') (fun p => X p.1) a b := by
  refine ⟨h.i1.comp_fst P', h.i2.comp_fst P', ?_, ?_⟩
  · rw [integral_fun_fst (μ := P) (ν := P') X]; simpa using h.mean
  · rw [integral_fun_fst (μ := P) (ν := P') fun ω => X ω ^ 2]; simpa using h.sq

theorem Bd.prod [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {F : Ω × Ω' → ℝ} (mF : Measurable F)
    (bF : ∃ B, ∀ p, |F p| ≤ B) (h : ∀ ω, Bd P' (fun ω' => F (ω, ω')) a b) : Bd (P.prod P') F a b := by
  have i1 : Integrable F (P.prod P') := integrable_bdd mF bF
  have i2 : Integrable (fun p => F p ^ 2) (P.prod P') := by
    refine integrable_bdd (mF.pow_const 2) ?_
    obtain ⟨B, hB⟩ := bF
    exact ⟨B ^ 2, fun p => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hB p) 2⟩
  refine ⟨i1, i2, ?_, ?_⟩
  · rw [integral_prod _ i1]
    refine (integral_mono i1.integral_prod_left (integrable_const a) fun ω => (h ω).mean).trans ?_
    simp
  · rw [integral_prod _ i2]
    refine (integral_mono i2.integral_prod_left (integrable_const b) fun ω => (h ω).sq).trans ?_
    simp

end Bd

section fns
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def yp (C₂ l₀ h : ℝ) (s : E × Dir E) : ℝ := max (LL C₂ (mid h s.1 s.2) s.2 - l₀) 0
noncomputable def ff (C₂ l₀ h : ℝ) (s : E × Dir E) : ℝ := cosh (yp C₂ l₀ h s)

theorem yp_nonneg (C₂ l₀ h : ℝ) (s : E × Dir E) : 0 ≤ yp C₂ l₀ h s := le_max_right _ _

theorem LL_ge {C₂ : ℝ} (hC : 0 ≤ C₂) (Y : E) (u : Dir E) : ‖Y‖ ≤ LL C₂ Y u :=
  le_add_of_nonneg_right (mul_nonneg hC (ph_nonneg _))

theorem LL_le {C₂ : ℝ} (hC : 0 ≤ C₂) (Y : E) (u : Dir E) : LL C₂ Y u ≤ ‖Y‖ + 9 / 4 * C₂ := by
  have := mul_le_mul_of_nonneg_left (ph_le ((le_abs_self _).trans (cos_le Y u))) hC
  unfold LL; linarith

theorem mid_norm {h : ℝ} (h0 : 0 ≤ h) (X : E) (u : Dir E) : ‖X‖ - h / 2 ≤ ‖mid h X u‖ ∧ ‖mid h X u‖ ≤ ‖X‖ + h / 2 := by
  have e : ‖(h / 2) • (u : E)‖ = h / 2 := by rw [norm_smul, unit_dir, mul_one, Real.norm_of_nonneg (by positivity)]
  unfold mid
  constructor
  · have := norm_sub_norm_le X (-((h / 2) • (u : E)))
    rw [sub_neg_eq_add, norm_neg, e] at this; linarith
  · have := norm_add_le X ((h / 2) • (u : E)); rwa [e] at this

theorem measurable_yp [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (C₂ l₀ h : ℝ) :
    Measurable (yp C₂ l₀ h : E × Dir E → ℝ) := by
  have h1 : Measurable fun s : E × Dir E => (s.2 : E) := measurable_subtypeVal.comp measurable_snd
  have h2 : Measurable fun s : E × Dir E => mid h s.1 s.2 := by
    simp only [mid]; exact measurable_fst.add (h1.const_smul (h / 2))
  unfold yp LL ph; fun_prop

theorem measurable_ff [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (C₂ l₀ h : ℝ) :
    Measurable (ff C₂ l₀ h : E × Dir E → ℝ) := by
  have := measurable_yp (E := E) C₂ l₀ h
  unfold ff; exact measurable_cosh.comp this

end fns

/-- The part of the increment that the refresh decides: mean and square are at most a constant times `h/D`. -/
theorem refresh_bd {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {γn Γ h σ d κ ν C₂ : ℝ} (P : Reg E γn Γ h σ d κ ν) (h1 : h ≤ 1) (hΓh : 6 * (Γ * h) ≤ 1)
    (C20 : 0 ≤ C₂) (s : E × Dir E) {a : E} (na' : ‖a‖ ≤ 1) :
    Bd (NL E) (fun ω => h / 2 * (⟪a, ((step h σ d κ ν s ω).2 : E)⟫ - ⟪a, (dirK h σ d κ s.1 s.2 ω.1 : E)⟫ / √(1 + ν ^ 2 * d ^ 2)) +
      C₂ * (ph (1 * ⟪a, ((step h σ d κ ν s ω).2 : E)⟫) - ph (1 * (⟪a, (dirK h σ d κ s.1 s.2 ω.1 : E)⟫ / √(1 + ν ^ 2 * d ^ 2)))))
      (Cs C₂ (Ks (6 * Γ) (Kb CR MG)) * (h / d ^ 2)) (Cs C₂ (Ks (6 * Γ) (Kb CR MG)) * (h / d ^ 2)) := by
  have h0 := P.par.h0
  obtain ⟨ε0, ε1⟩ := P.eps_le h1
  have hν := P.nu_le (by linarith)
  have hT := P.T_le (by linarith)
  obtain ⟨ρ0, ρ1⟩ := P.rho
  have sm : ∀ e : Dir E, |⟪a, (e : E)⟫ / √(1 + ν ^ 2 * d ^ 2)| ≤ 1 := fun e => by
    have eq0 : ⟪a, (e : E)⟫ / √(1 + ν ^ 2 * d ^ 2) = 1 / √(1 + ν ^ 2 * d ^ 2) * ⟪a, (e : E)⟫ := by ring
    rw [eq0, abs_mul, abs_of_pos ρ0]
    exact mul_le_one₀ ρ1 (abs_nonneg _) (inner_dir_le na' e)
  refine Bd.prod ?_ ⟨2 + C₂ * 6, fun ω => ?_⟩ fun ζ => ?_
  · have mstep : Measurable fun ω : E × E => step h σ d κ ν s ω := measurable_step.comp measurable_prodMk_left
    have m1 : Measurable fun ω : E × E => ((step h σ d κ ν s ω).2 : E) :=
      measurable_subtypeVal.comp (measurable_snd.comp mstep)
    have m2 : Measurable fun ω : E × E => (dirK h σ d κ s.1 s.2 ω.1 : E) :=
      measurable_subtypeVal.comp ((MeanStep.measurable_dirK_right s).comp measurable_fst)
    have n1 : Measurable fun ω : E × E => ⟪a, ((step h σ d κ ν s ω).2 : E)⟫ := measurable_const.inner m1
    have n2 : Measurable fun ω : E × E => ⟪a, (dirK h σ d κ s.1 s.2 ω.1 : E)⟫ := measurable_const.inner m2
    have mp : Measurable ph := by unfold ph; fun_prop
    exact ((n1.sub (n2.div_const _)).const_mul _).add
      (((mp.comp (n1.const_mul 1)).sub (mp.comp ((n2.div_const _).const_mul 1))).const_mul _)
  · have b1 := inner_dir_le na' (step h σ d κ ν s ω).2
    have b2 := sm (dirK h σ d κ s.1 s.2 ω.1)
    have b3 := ph_lip ((le_abs_self _).trans b2) ((le_abs_self _).trans b1)
    have b4 := (abs_sub ⟪a, ((step h σ d κ ν s ω).2 : E)⟫
      (⟪a, (dirK h σ d κ s.1 s.2 ω.1 : E)⟫ / √(1 + ν ^ 2 * d ^ 2))).trans (add_le_add b1 b2)
    simp only [one_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (by positivity)]
      have := mul_le_mul (by linarith : h / 2 ≤ 1) b4 (abs_nonneg _) zero_le_one; linarith
    · rw [abs_mul, abs_of_nonneg C20]; exact mul_le_mul_of_nonneg_left (by linarith) C20
  · have N := (near_refresh P.dpos P.par.hD P.par.h16 (by linarith) na' (dirK h σ d κ s.1 s.2 ζ)).scale
      (ε' := h / d ^ 2) (C := 6 * Γ) (sq_nonneg _) hν
    have n1 : ∀ ζ' : E, ⟪a, (nrm (dirK h σ d κ s.1 s.2 ζ) ((dirK h σ d κ s.1 s.2 ζ : E) + ν • ζ') : E)⟫ ≤ 1 :=
      fun ζ' => (le_abs_self _).trans (inner_dir_le na' _)
    have n2 : ⟪a, (dirK h σ d κ s.1 s.2 ζ : E)⟫ / √(1 + ν ^ 2 * d ^ 2) ≤ 1 := (le_abs_self _).trans (sm _)
    have n3 : |h / 2| ≤ 1 := by rw [abs_of_nonneg (by positivity)]; linarith
    have R := near_incr (α := h / 2) (c := 1) (C₂ := C₂) N ε0 n1 n2 zero_le_one le_rfl n3 C20
    exact R

set_option maxHeartbeats 1000000 in
theorem far_drift {γn Γ : ℝ} (hγ : 0 < γn) (hΓ : 0 ≤ Γ) : ∃ C₂ l₀ C h₁ : ℝ, 0 ≤ C₂ ∧ 6 + 9 / 4 * C₂ ≤ l₀ ∧ 0 ≤ C ∧
    0 < h₁ ∧ h₁ ≤ 1 ∧ ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (h σ d κ ν : ℝ), Reg E γn Γ h σ d κ ν → h ≤ h₁ → ∀ s : E × Dir E,
      Integrable (fun ω => ff C₂ l₀ h (step h σ d κ ν s ω)) (NL E) ∧
      ∫ ω, ff C₂ l₀ h (step h σ d κ ν s ω) ∂NL E ≤ ff C₂ l₀ h s - h / 8 * sinh (yp C₂ l₀ h s) +
        C * (h ^ 2 + h / d ^ 2) * ff C₂ l₀ h s := by
  obtain ⟨C₂, C, ρ₃, h₁, C20, C0, ρ4, ρC, h10, h11, hΓ1, H⟩ := kick_incr hγ hΓ
  obtain ⟨c₁, hc1⟩ : ∃ c₁, c₁ = Cs C₂ (Ks (6 * Γ) (Kb CR MG)) := ⟨_, rfl⟩
  have c10 : 0 ≤ c₁ := by rw [hc1]; exact Cs_nonneg C20 _
  obtain ⟨B, hB⟩ : ∃ B, B = 2 + 9 / 4 * C₂ := ⟨_, rfl⟩
  have B0 : 0 ≤ B := by rw [hB]; positivity
  refine ⟨C₂, ρ₃ + 2 + 9 / 4 * C₂, C + c₁ + 2 * exp B * (2 * (C + c₁)), h₁, C20, by linarith, by positivity, h10, h11, ?_⟩
  intro E _ _ _ _ _ h σ d κ ν P hh s
  obtain ⟨l₀, hl⟩ : ∃ l₀, l₀ = ρ₃ + 2 + 9 / 4 * C₂ := ⟨_, rfl⟩
  rw [← hl]
  have h0 := P.par.h0
  have h1 : h ≤ 1 := hh.trans h11
  obtain ⟨ε0, ε1⟩ := P.eps_le h1
  have e0 : 0 ≤ h ^ 2 := sq_nonneg h
  have hΓh : 6 * (Γ * h) ≤ 1 := by have := mul_le_mul_of_nonneg_left hh hΓ; linarith
  obtain ⟨Y, hY⟩ : ∃ Y, Y = mid h s.1 s.2 := ⟨_, rfl⟩
  have mstep : Measurable fun ω : E × E => step h σ d κ ν s ω := measurable_step.comp measurable_prodMk_left
  have mf : Measurable fun ω : E × E => ff C₂ l₀ h (step h σ d κ ν s ω) := (measurable_ff C₂ l₀ h).comp mstep
  have hmid : ∀ ω, mid h (step h σ d κ ν s ω).1 (step h σ d κ ν s ω).2 =
      Y + (h / 2) • (dirK h σ d κ s.1 s.2 ω.1 : E) + (h / 2) • ((step h σ d κ ν s ω).2 : E) := fun ω => by rw [hY]; rfl
  rcases le_or_gt ‖Y‖ ρ₃ with c | c
  · -- the function is constant near the origin
    have k1 : yp C₂ l₀ h s = 0 := by
      refine max_eq_right ?_
      have := LL_le C20 Y s.2
      rw [← hY]; linarith
    have k2 : ∀ ω, ff C₂ l₀ h (step h σ d κ ν s ω) = 1 := fun ω => by
      have : yp C₂ l₀ h (step h σ d κ ν s ω) = 0 := by
        refine max_eq_right ?_
        have a1 := LL_le C20 (mid h (step h σ d κ ν s ω).1 (step h σ d κ ν s ω).2) (step h σ d κ ν s ω).2
        have a2 : ‖mid h (step h σ d κ ν s ω).1 (step h σ d κ ν s ω).2‖ ≤ ‖Y‖ + h := by
          rw [hmid]
          have b1 := norm_add_le (Y + (h / 2) • (dirK h σ d κ s.1 s.2 ω.1 : E)) ((h / 2) • ((step h σ d κ ν s ω).2 : E))
          have b2 := norm_add_le Y ((h / 2) • (dirK h σ d κ s.1 s.2 ω.1 : E))
          rw [norm_smul, unit_dir, mul_one, Real.norm_of_nonneg (by positivity)] at b1 b2
          linarith
        linarith
      rw [ff, this, cosh_zero]
    simp only [k2]
    refine ⟨integrable_const _, ?_⟩
    rw [ff, k1, cosh_zero, sinh_zero]
    have : 0 ≤ (C + c₁ + 2 * exp B * (2 * (C + c₁))) * (h ^ 2 + h / d ^ 2) := by positivity
    simp; linarith
  have Y4 : 4 ≤ ‖Y‖ := by linarith
  have ρpos : 0 < ‖Y‖ := by linarith
  have Yn : Y ≠ 0 := norm_pos_iff.mp ρpos
  have na := unit_of Yn
  obtain ⟨X, x1, x2⟩ := H E h σ d κ ν P hh Y s.2 c
  have hT := P.T_le (by linarith)
  have hν := P.nu_le (by linarith)
  obtain ⟨ρ0, ρ1⟩ := P.rho
  have eq0 : ∀ x : ℝ, x / √(1 + ν ^ 2 * d ^ 2) = 1 / √(1 + ν ^ 2 * d ^ 2) * x := fun x => by ring
  obtain ⟨a, ha⟩ : ∃ a, a = ‖Y‖⁻¹ • Y := ⟨_, rfl⟩
  have hdir : ∀ ζ : E, dirK h σ d κ s.1 s.2 ζ = KK ((κ * h) • (-Y + (σ / d) • ζ)) s.2 := fun ζ => by rw [hY]; rfl
  -- the part of the increment decided by the refresh
  obtain ⟨ξ, hξ⟩ : ∃ ξ : E × E → ℝ, ξ = fun ω => h / 2 * (⟪a, ((step h σ d κ ν s ω).2 : E)⟫ -
      ⟪a, (dirK h σ d κ s.1 s.2 ω.1 : E)⟫ / √(1 + ν ^ 2 * d ^ 2)) + C₂ * (ph (1 * ⟪a, ((step h σ d κ ν s ω).2 : E)⟫) -
        ph (1 * (⟪a, (dirK h σ d κ s.1 s.2 ω.1 : E)⟫ / √(1 + ν ^ 2 * d ^ 2)))) := ⟨_, rfl⟩
  have na' : ‖a‖ ≤ 1 := by rw [ha]; exact na.le
  have Bξ : Bd (NL E) ξ (c₁ * (h / d ^ 2)) (c₁ * (h / d ^ 2)) := by
    rw [hξ, hc1]; exact refresh_bd P h1 hΓh C20 s na'
  have BB := (Bd.fst (P' := stdGaussian E) x2).add Bξ
  -- the pointwise bound of the increment
  obtain ⟨y, hy⟩ : ∃ y, y = LL C₂ Y s.2 - l₀ := ⟨_, rfl⟩
  have hyp : yp C₂ l₀ h s = max y 0 := by rw [hy, hY]; rfl
  have qY : (6 * C₂ + 1) * (h / ‖Y‖) ≤ h / 16 := by
    rw [← mul_div_assoc, div_le_div_iff₀ ρpos (by norm_num)]
    have := mul_le_mul_of_nonneg_left (ρC.trans c.le) h0.le; linarith
  have tY : ⟪Y, (s.2 : E)⟫ / ‖Y‖ = ⟪a, (s.2 : E)⟫ := by rw [ha, real_inner_smul_left, div_eq_inv_mul]
  have stepx : ∀ ω, LL C₂ (mid h (step h σ d κ ν s ω).1 (step h σ d κ ν s ω).2) (step h σ d κ ν s ω).2 - LL C₂ Y s.2 ≤
      X ω.1 + ξ ω ∧
      LL C₂ (mid h (step h σ d κ ν s ω).1 (step h σ d κ ν s ω).2) (step h σ d κ ν s ω).2 - LL C₂ Y s.2 ≤ B := fun ω => by
    have L := LL_step C20 (e₁ := dirK h σ d κ s.1 s.2 ω.1) (e₂ := (step h σ d κ ν s ω).2) Y4 h0 h1
    rw [← hmid, ← ha] at L
    have L0 : LL C₂ Y s.2 = ‖Y‖ + C₂ * ph ⟪a, (s.2 : E)⟫ := by rw [LL, tY]
    have X1 := x1 ω.1
    rw [← hdir, ← ha] at X1
    have b1 := (le_abs_self _).trans (inner_dir_le na' (step h σ d κ ν s ω).2)
    have b2 := (le_abs_self _).trans (inner_dir_le na' (dirK h σ d κ s.1 s.2 ω.1))
    constructor
    · rw [hξ, L0]
      unfold Bf at X1
      simp only [one_mul]
      rw [eq0]
      linarith
    · have b3 := mul_le_mul_of_nonneg_left (ph_le b1) C20
      have b4 := mul_nonneg C20 (ph_nonneg ⟪a, (s.2 : E)⟫)
      have b5 : h / 2 * (⟪a, (dirK h σ d κ s.1 s.2 ω.1 : E)⟫ + ⟪a, ((step h σ d κ ν s ω).2 : E)⟫) ≤ h / 2 * 2 := by
        gcongr; linarith
      rw [L0, hB]; linarith
  have ptw : ∀ ω, ff C₂ l₀ h (step h σ d κ ν s ω) ≤ cosh (max y 0) + sinh (max y 0) * (X ω.1 + ξ ω) +
      2 * exp B * cosh (max y 0) * (X ω.1 + ξ ω) ^ 2 := fun ω => by
    obtain ⟨p1, p2⟩ := stepx ω
    have := cosh_step (y := y) p1 p2 B0
    refine le_trans (le_of_eq ?_) this
    rw [ff, yp, hy]; congr 2; ring
  have ir : Integrable (fun ω : E × E => cosh (max y 0) + sinh (max y 0) * (X ω.1 + ξ ω)) (NL E) :=
    (integrable_const _).add (BB.i1.const_mul _)
  have ir' : Integrable (fun ω : E × E => cosh (max y 0) + sinh (max y 0) * (X ω.1 + ξ ω) +
      2 * exp B * cosh (max y 0) * (X ω.1 + ξ ω) ^ 2) (NL E) := ir.add (BB.i2.const_mul _)
  have fi : Integrable (fun ω => ff C₂ l₀ h (step h σ d κ ν s ω)) (NL E) := by
    refine ir'.mono' mf.aestronglyMeasurable (.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ ff C₂ l₀ h (step h σ d κ ν s ω) from (cosh_pos _).le)]; exact ptw ω
  refine ⟨fi, (integral_mono fi ir' ptw).trans ?_⟩
  have hf : ff C₂ l₀ h s = cosh (max y 0) := by rw [ff, hyp]
  have e1 : ∫ ω, (cosh (max y 0) + sinh (max y 0) * (X ω.1 + ξ ω)) ∂NL E =
      cosh (max y 0) + sinh (max y 0) * ∫ ω, (X ω.1 + ξ ω) ∂NL E := by
    have := integral_add (μ := NL E) (integrable_const (cosh (max y 0))) (BB.i1.const_mul (sinh (max y 0)))
    rw [integral_const_mul (sinh (max y 0))] at this
    simp only [integral_const, probReal_univ, one_smul] at this
    exact this
  rw [integral_add ir (BB.i2.const_mul _), e1, integral_const_mul (2 * exp B * cosh (max y 0)), hf, hyp]
  have M1 : ∫ ω, (X ω.1 + ξ ω) ∂NL E ≤ _ := BB.mean
  have M2 : ∫ ω, (X ω.1 + ξ ω) ^ 2 ∂NL E ≤ _ := BB.sq
  obtain ⟨I₁, hI1⟩ : ∃ I₁, I₁ = ∫ ω, (X ω.1 + ξ ω) ∂NL E := ⟨_, rfl⟩
  obtain ⟨I₂, hI2⟩ : ∃ I₂, I₂ = ∫ ω, (X ω.1 + ξ ω) ^ 2 ∂NL E := ⟨_, rfl⟩
  rw [← hI1] at M1 ⊢
  rw [← hI2] at M2 ⊢
  have co : 0 < cosh (max y 0) := cosh_pos _
  have sc : sinh (max y 0) ≤ cosh (max y 0) := (sinh_lt_cosh _).le
  have s0 : 0 ≤ sinh (max y 0) := sinh_nonneg_iff.mpr (le_max_right _ _)
  generalize cosh (max y 0) = c' at *
  generalize sinh (max y 0) = s' at *
  have eB := exp_pos B
  generalize exp B = eb at *
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = h ^ 2 + h / d ^ 2 := ⟨_, rfl⟩
  have Q1 : h / d ^ 2 ≤ Q := by rw [hQ]; linarith
  have Q0 : 0 ≤ Q := ε0.trans Q1
  rw [← hQ] at M1 M2 ⊢
  have t0 := mul_le_mul_of_nonneg_left Q1 c10
  have t1 := mul_le_mul_of_nonneg_left (show I₁ ≤ -(h / 8) + (C + c₁) * Q by linarith) s0
  have t2 := mul_le_mul_of_nonneg_left (show I₂ ≤ 2 * (C + c₁) * Q by linarith) (by positivity : 0 ≤ 2 * eb * c')
  have t3 := mul_le_mul_of_nonneg_right sc (by positivity : 0 ≤ (C + c₁) * Q)
  linarith

end RTS.DstarFarDrift
