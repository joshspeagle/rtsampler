import RTS.Collapse.LimitProcess.LimitSemigroupKernels
import RTS.Directional.DirectionalLimit.StationaryWeakLimits

/-!
# The noisy step is a scheme with locally Lipschitz coefficients (paper: `thm:aniso`, `prop:directional`)

* `mk_scheme`: a step is a scheme as soon as its mean displacement and its distance to the Gaussian increment are small enough.
* `drB`, `drG`: drift and noise coefficient of the limit equation.
* `plain`: the averaged DKD step with a kick of shear `lam`, noise matrix `K` and score `S` is a scheme for these coefficients.
-/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped RealInnerProductSpace NNReal ENNReal

set_option linter.unusedSectionVars false

namespace RTS.AnisoPlain

open Sampler AnisoKick AnisoGenerator AnisoCompare AnisoEuler AnisoScheme AnisoSemigroup AnisoKernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {G : E × E → E →L[ℝ] E × E} {B : E × E → E × E} {Ω : Type*} [MeasurableSpace Ω]
  {ν : Measure Ω} [IsProbabilityMeasure ν] {ζ : Ω → E} {Φ : ℝ → Phase E → Ω → Phase E} {η : ℝ → ℝ}

theorem sq_int_le {f : Ω → ℝ} (hf : MemLp f 2 ν) : (∫ ω, f ω ∂ν) ^ 2 ≤ ∫ ω, f ω ^ 2 ∂ν := by
  obtain ⟨m, hm⟩ : ∃ m, m = ∫ ω, f ω ∂ν := ⟨_, rfl⟩
  have i1 : Integrable f ν := hf.integrable (by norm_num)
  have i2 : Integrable (fun ω => f ω ^ 2) ν := hf.integrable_sq
  have h0 : 0 ≤ ∫ ω, (f ω - m) ^ 2 ∂ν := integral_nonneg fun _ => sq_nonneg _
  have e : (fun ω => (f ω - m) ^ 2) = fun ω => f ω ^ 2 - 2 * m * f ω + m ^ 2 := by funext ω; ring
  have i3 : Integrable (fun ω => f ω ^ 2 - 2 * m * f ω) ν := i2.sub (i1.const_mul _)
  rw [e, integral_add i3 (integrable_const _), integral_sub i2 (i1.const_mul _), integral_const_mul, integral_const,
    probReal_univ, one_smul, ← hm] at h0
  rw [← hm]
  linarith

/-- The square of the mean is at most the mean of the square. -/
theorem mean_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {X : Ω → F} (hX : MemLp X 2 ν) :
    ‖∫ ω, X ω ∂ν‖ ^ 2 ≤ ∫ ω, ‖X ω‖ ^ 2 ∂ν :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2).trans (sq_int_le hX.norm)

/-- Linear images of a standard Gaussian vector in a normed space. -/
theorem gauss_clm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (mz : Measurable ζ) (law : ν.map ζ = stdGaussian E)
    (L : E →L[ℝ] F) : MemLp (fun ω => L (ζ ω)) 2 ν ∧ ∫ ω, L (ζ ω) ∂ν = 0 := by
  constructor
  · have a1 : MemLp (id : E → E) 2 (stdGaussian E) := IsGaussian.memLp_id (stdGaussian E) 2 (by simp)
    have a2 : MemLp (fun x : E => L x) 2 (stdGaussian E) := L.comp_memLp' a1
    rw [← law] at a2
    exact a2.comp_of_map mz.aemeasurable
  · by_cases hF : CompleteSpace F
    · have a1 : ∫ ω, L (ζ ω) ∂ν = ∫ x, L x ∂(ν.map ζ) :=
        (integral_map mz.aemeasurable L.continuous.aestronglyMeasurable).symm
      have a2 : Integrable (fun x : E => x) (stdGaussian E) :=
        (IsGaussian.memLp_id (stdGaussian E) 1 (by simp)).integrable le_rfl
      rw [a1, law, L.integral_comp_comm a2, integral_id_stdGaussian, map_zero]
    · exact integral_of_not_completeSpace hF

/-- **Criterion.** Mean displacement within `h √η(h)` of `h B` and distance `h η(h)` in mean square to `√h G ζ`. -/
theorem mk_scheme (mz : Measurable ζ) (law : ν.map ζ = stdGaussian E)
    (meas : ∀ h, 0 < h → h ≤ 1 → Measurable fun p : Phase E × Ω => Φ h p.1 p.2)
    (move : ∀ h z ω, 0 < h → h ≤ 1 → ‖(Φ h z ω).1‖ ≤ ‖z.1‖ + h) (eta : ∀ h, 0 ≤ η h)
    (H : ∀ R, ∃ C, 0 ≤ C ∧ ∀ h z, 0 < h → h ≤ 1 → ‖z.1‖ ≤ R → MemLp (fun ω => up (Φ h z ω) - up z) 2 ν ∧
      ‖∫ ω, (up (Φ h z ω) - up z) ∂ν - h • B (up z)‖ ≤ C * (h * √(η h)) ∧
      ∫ ω, ‖up (Φ h z ω) - up z - √h • G (up z) (ζ ω)‖ ^ 2 ∂ν ≤ C * (h * η h)) : Scheme ν ζ Φ G B η := by
  refine ⟨mz, law, meas, move, eta, fun R => ?_⟩
  obtain ⟨C, C0, hC⟩ := H R
  refine ⟨C ^ 2 + 4 * C, by positivity, fun h z h0 h1 hz => ?_⟩
  obtain ⟨m1, m2, m3⟩ := hC h z h0 h1 hz
  have η0 := eta h
  obtain ⟨L, hL⟩ : ∃ L, L = G (up z) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = ∫ ω, (up (Φ h z ω) - up z) ∂ν := ⟨_, rfl⟩
  rw [← hL] at m3
  rw [← hm] at m2
  obtain ⟨g1, g2⟩ := gauss_clm mz law L
  have g3 : MemLp (fun ω => √h • L (ζ ω)) 2 ν := g1.const_smul √h
  have x1 : MemLp (fun ω => up (Φ h z ω) - up z - √h • L (ζ ω)) 2 ν := m1.sub g3
  have x2 : ∫ ω, (up (Φ h z ω) - up z - √h • L (ζ ω)) ∂ν = m := by
    have i3 : Integrable (fun ω => √h • L (ζ ω)) ν := g3.integrable (by norm_num)
    rw [integral_sub (m1.integrable (by norm_num)) i3, integral_smul, g2, smul_zero, sub_zero, hm]
  have x3 : MemLp (fun ω => up (Φ h z ω) - up z - √h • L (ζ ω) - m) 2 ν := x1.sub (memLp_const m)
  have x4 : ‖m‖ ^ 2 ≤ C * (h * η h) := by
    have := mean_le x1
    rw [x2] at this
    exact this.trans m3
  refine ⟨h⁻¹ • m, L, fun ω => up (Φ h z ω) - up z - √h • L (ζ ω) - m, fun _ => 0, fun ω => ?_, x3, MemLp.zero, ?_, ?_, ?_, ?_, ?_⟩
  · change up (Φ h z ω) = up z + h • h⁻¹ • m + (√h • L (ζ ω) + (up (Φ h z ω) - up z - √h • L (ζ ω) - m)) + 0
    rw [smul_inv_smul₀ h0.ne']; abel
  · rw [integral_sub (x1.integrable (by norm_num)) (integrable_const _), x2, integral_const, probReal_univ, one_smul, sub_self]
  · have e1 : h⁻¹ • m - B (up z) = h⁻¹ • (m - h • B (up z)) := by rw [smul_sub, inv_smul_smul₀ h0.ne']
    rw [e1, norm_smul, mul_pow, norm_inv, Real.norm_of_nonneg h0.le]
    calc h⁻¹ ^ 2 * ‖m - h • B (up z)‖ ^ 2 ≤ h⁻¹ ^ 2 * (C * (h * √(η h))) ^ 2 := by gcongr
      _ = C ^ 2 * √(η h) ^ 2 := by field_simp
      _ = C ^ 2 * η h := by rw [Real.sq_sqrt η0]
      _ ≤ _ := by have : 0 ≤ 4 * C * η h := by positivity
                  linarith
  · have e1 : L - G (up z) = 0 := by rw [hL, sub_self]
    have e0 : ‖L - G (up z)‖ ^ 2 = 0 := by rw [e1, ContinuousLinearMap.opNorm_zero]; norm_num
    rw [e0]; positivity
  · have i1 := x1.integrable_norm_pow (p := 2) (by norm_num)
    have b1 : ∀ ω, ‖up (Φ h z ω) - up z - √h • L (ζ ω) - m‖ ^ 2 ≤
        2 * ‖up (Φ h z ω) - up z - √h • L (ζ ω)‖ ^ 2 + 2 * ‖m‖ ^ 2 := fun ω => by
      have a1 := norm_sub_le (up (Φ h z ω) - up z - √h • L (ζ ω)) m
      have a2 := pow_le_pow_left₀ (norm_nonneg _) a1 2
      nlinarith [sq_nonneg (‖up (Φ h z ω) - up z - √h • L (ζ ω)‖ - ‖m‖)]
    have i2 : Integrable (fun ω => 2 * ‖up (Φ h z ω) - up z - √h • L (ζ ω)‖ ^ 2) ν := i1.const_mul 2
    calc _ ≤ ∫ ω, (2 * ‖up (Φ h z ω) - up z - √h • L (ζ ω)‖ ^ 2 + 2 * ‖m‖ ^ 2) ∂ν :=
          integral_mono (x3.integrable_norm_pow (by norm_num)) (i2.add (integrable_const _)) b1
      _ = 2 * ∫ ω, ‖up (Φ h z ω) - up z - √h • L (ζ ω)‖ ^ 2 ∂ν + 2 * ‖m‖ ^ 2 := by
          rw [integral_add i2 (integrable_const _), integral_const_mul, integral_const, probReal_univ, one_smul]
      _ ≤ 2 * (C * (h * η h)) + 2 * (C * (h * η h)) := by gcongr
      _ ≤ _ := by have : 0 ≤ C ^ 2 * (h * η h) := by positivity
                  linarith
  · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero]
    positivity

/-- Only the coefficients on the phase space matter. -/
theorem congr_coef (S : Scheme ν ζ Φ G B η) {G' : E × E → E →L[ℝ] E × E} {B' : E × E → E × E} (hG : ∀ z : Phase E, G (up z) = G' (up z))
    (hB : ∀ z : Phase E, B (up z) = B' (up z)) : Scheme ν ζ Φ G' B' η :=
  ⟨S.mz, S.law, S.meas, S.move, S.eta, fun R => by simpa only [hG, hB] using S.exp R⟩

/-! ### The coefficients -/

/-- The drift `(u, c P_u S - γ' [tr(P_u C) u + 2 lam P_u C u])` of the limit equation, `γ' = (c τ)² / 2`. -/
noncomputable def drB (lam c τ : ℝ) (S : E × E → E) (K : E × E → E →L[ℝ] E) (z : E × E) : E × E :=
  (z.2, c • proj z.2 (S z) + (c * τ) ^ 2 • ∑ j, quad lam z.2 (K z (stdOrthonormalBasis ℝ E j)))

/-- The linear map `(0, a P_u K)`. -/
noncomputable def gg (a : ℝ) (q : E × (E →L[ℝ] E)) : E →L[ℝ] E × E :=
  (ContinuousLinearMap.inr ℝ E E).comp (a • (projL q.1).comp q.2)

/-- The noise coefficient `(0, c τ P_u K)` of the limit equation. -/
noncomputable def drG (c τ : ℝ) (K : E × E → E →L[ℝ] E) (z : E × E) : E →L[ℝ] E × E := gg (c * τ) (z.2, K z)

theorem drG_apply (c τ : ℝ) (K : E × E → E →L[ℝ] E) (z : E × E) (ζ : E) :
    drG c τ K z ζ = (0, proj z.2 ((c * τ) • K z ζ)) := by
  rw [proj_smul]; rfl

theorem cd_proj {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : F → E} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    ContDiff ℝ 1 fun q => proj (f q) (g q) := by
  unfold proj
  exact hg.sub ((hf.inner ℝ hg).smul hf)

theorem cd_quad (lam : ℝ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : F → E} (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) : ContDiff ℝ 1 fun q => quad lam (f q) (g q) := by
  unfold quad
  have h1 := cd_proj hf hg
  exact (((h1.norm_sq ℝ).div_const 2).neg.smul hf).sub ((contDiff_const.mul (hf.inner ℝ hg)).smul h1)

theorem lip_drB (lam c τ : ℝ) {S : E × E → E} {K : E × E → E →L[ℝ] E} (hS : LocallyLipschitz S) (hK : LocallyLipschitz K) :
    LocallyLipschitz (drB lam c τ S K) := by
  have a1 : ContDiff ℝ 1 fun q : E × (E × (E →L[ℝ] E)) => q.1 := contDiff_fst
  have a2 : ContDiff ℝ 1 fun q : E × (E × (E →L[ℝ] E)) => q.2.1 := contDiff_fst.comp contDiff_snd
  have a3 : ∀ j, ContDiff ℝ 1 fun q : E × (E × (E →L[ℝ] E)) => q.2.2 (stdOrthonormalBasis ℝ E j) := fun j =>
    (contDiff_snd.comp contDiff_snd).clm_apply contDiff_const
  have h1 : ContDiff ℝ 1 fun q : E × (E × (E →L[ℝ] E)) =>
      (q.1, c • proj q.1 q.2.1 + (c * τ) ^ 2 • ∑ j, quad lam q.1 (q.2.2 (stdOrthonormalBasis ℝ E j))) :=
    a1.prodMk (((cd_proj a1 a2).const_smul c).add
      ((ContDiff.sum fun j _ => cd_quad lam a1 (a3 j)).const_smul ((c * τ) ^ 2)))
  exact h1.locallyLipschitz.comp (LipschitzWith.prod_snd.locallyLipschitz.prodMk (hS.prodMk hK))

theorem cd_gg (a : ℝ) : ContDiff ℝ 1 (gg (E := E) a) := by
  rw [contDiff_clm_apply_iff]
  intro ζ
  have a1 : ContDiff ℝ 1 fun q : E × (E →L[ℝ] E) => q.2 ζ := contDiff_snd.clm_apply contDiff_const
  have a2 : ContDiff ℝ 1 fun q : E × (E →L[ℝ] E) => ((0 : E), a • proj q.1 (q.2 ζ)) :=
    contDiff_const.prodMk ((cd_proj contDiff_fst a1).const_smul a)
  exact a2

theorem lip_drG (c τ : ℝ) {K : E × E → E →L[ℝ] E} (hK : LocallyLipschitz K) : LocallyLipschitz (drG c τ K) := by
  have h1 : LocallyLipschitz (gg (E := E) (c * τ)) := (cd_gg (E := E) (c * τ)).locallyLipschitz
  have h2 : LocallyLipschitz fun z : E × E => (z.2, K z) := LipschitzWith.prod_snd.locallyLipschitz.prodMk hK
  exact h1.comp h2

/-! ### The step with a kick of shear `lam` -/

/-- The mean of the second-order term is the drift. -/
theorem mean_drB (lam c τ : ℝ) (S : E × E → E) (K : E × E → E →L[ℝ] E) {p : E × E} (hp : ‖p.2‖ = 1) :
    Integrable (fun ζ => (p.2, c • proj p.2 (S p) + quad lam p.2 ((c * τ) • K p ζ))) (stdGaussian E) ∧
      ∫ ζ, (p.2, c • proj p.2 (S p) + quad lam p.2 ((c * τ) • K p ζ)) ∂stdGaussian E = drB lam c τ S K p := by
  have c0 : Continuous fun ζ : E => quad lam p.2 ((c * τ) • K p ζ) := by
    have h1 : ContDiff ℝ 1 fun ζ : E => quad lam p.2 ((c * τ) • K p ζ) :=
      cd_quad lam contDiff_const ((K p).contDiff.const_smul (c * τ))
    exact h1.continuous
  have c1 : Continuous fun ζ : E => (p.2, c • proj p.2 (S p) + quad lam p.2 ((c * τ) • K p ζ)) :=
    continuous_const.prodMk (continuous_const.add c0)
  have i1 : Integrable (fun ζ => (p.2, c • proj p.2 (S p) + quad lam p.2 ((c * τ) • K p ζ))) (stdGaussian E) := by
    refine Integrable.mono' (g := fun ζ => ‖(p.2, c • proj p.2 (S p))‖ + (1 / 2 + |lam|) * (|c * τ| * ‖K p‖) ^ 2 * (1 + ‖ζ‖) ^ 2)
      ((integrable_const _).add ((int_pow 2).const_mul _)) c1.aestronglyMeasurable (.of_forall fun ζ => ?_)
    have e : (p.2, c • proj p.2 (S p) + quad lam p.2 ((c * τ) • K p ζ)) =
        (p.2, c • proj p.2 (S p)) + ((0 : E), quad lam p.2 ((c * τ) • K p ζ)) := by simp
    have h2 : ‖((0 : E), quad lam p.2 ((c * τ) • K p ζ))‖ = ‖quad lam p.2 ((c * τ) • K p ζ)‖ := by simp [Prod.norm_def]
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [h2]
    refine (norm_quad_le lam hp _).trans ?_
    have h3 : ‖(c * τ) • K p ζ‖ ≤ |c * τ| * ‖K p‖ * (1 + ‖ζ‖) := by
      rw [norm_smul, Real.norm_eq_abs, mul_assoc]
      have := (K p).le_opNorm ζ
      have h4 : ‖K p‖ * ‖ζ‖ ≤ ‖K p‖ * (1 + ‖ζ‖) := by gcongr; linarith
      gcongr
      linarith
    calc (1 / 2 + |lam|) * ‖(c * τ) • K p ζ‖ ^ 2 ≤ (1 / 2 + |lam|) * (|c * τ| * ‖K p‖ * (1 + ‖ζ‖)) ^ 2 := by gcongr
      _ = _ := by ring
  refine ⟨i1, ?_⟩
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr fun D => ?_
  have h := (mean_quad lam c τ D 0 p.2 (S p) (K p)).2
  have z0 : ∀ a b : E × E, (0 : E × E →L[ℝ] E × E →L[ℝ] ℝ) a b = 0 := fun _ _ => rfl
  simp only [z0, mul_zero, add_zero, Finset.sum_const_zero] at h
  exact (D.integral_comp_comm i1).symm.trans h

/-- The second-order term of the step. -/
noncomputable def X2 (lam c τ : ℝ) (S : E × E → E) (K : E × E → E →L[ℝ] E) (p : E × E) (ζ : E) : E × E :=
  (p.2, c • proj p.2 (S p) + quad lam p.2 ((c * τ) • K p ζ))

/-- The step as Gaussian increment, second-order term and remainder, with coefficients taken at the midpoint. -/
theorem split_plain {lam : ℝ} {κ : E → Dir E → Dir E} (hκ : IsShear lam κ) (c τ : ℝ) {S : E × E → E} {K : E × E → E →L[ℝ] E}
    (hS : LocallyLipschitz S) (hK : LocallyLipschitz K) (R : ℝ) :
    ∃ ℓ N₀, 0 ≤ ℓ ∧ 1 ≤ N₀ ∧ ∀ (h : ℝ) (z : Phase E), 0 < h → h ≤ 1 → ‖z.1‖ ≤ R → ∃ p : E × E, ‖p.2‖ = 1 ∧
      ‖drB lam c τ S K p - drB lam c τ S K (up z)‖ ≤ ℓ * h ∧ ‖drG c τ K p - drG c τ K (up z)‖ ≤ ℓ * h ∧
      ∀ ζ, ‖X2 lam c τ S K p ζ‖ ≤ (N₀ * (1 + ‖ζ‖)) ^ 2 ∧
        ‖up (stepG κ S K c τ h z ζ) - up z - √h • drG c τ K p ζ - h • X2 lam c τ S K p ζ‖ ≤ h * √h * (N₀ * (1 + ‖ζ‖)) ^ 3 := by
  obtain ⟨Q, hQ⟩ : ∃ Q : Set (E × E), Q = Metric.closedBall (0 : E) (R + 1) ×ˢ Metric.closedBall (0 : E) 1 := ⟨_, rfl⟩
  have cQ : IsCompact Q := hQ ▸ (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨A₁, hA₁⟩ := cQ.exists_bound_of_continuousOn hS.continuous.continuousOn
  obtain ⟨A₂, hA₂⟩ := cQ.exists_bound_of_continuousOn hK.continuous.continuousOn
  obtain ⟨ℓ₁, hℓ₁⟩ := ((lip_drB lam c τ hS hK).locallyLipschitzOn (s := Q)).exists_lipschitzOnWith_of_compact cQ
  obtain ⟨ℓ₂, hℓ₂⟩ := ((lip_drG c τ hK).locallyLipschitzOn (s := Q)).exists_lipschitzOnWith_of_compact cQ
  obtain ⟨N₀, N1, H⟩ := stepF_split hκ c τ (A := max 0 (max A₁ A₂)) (le_max_left _ _)
  refine ⟨ℓ₁ + ℓ₂, N₀, by positivity, N1, fun h z h0 h1 hz => ⟨(z.1 + (h / 2) • (z.2 : E), (z.2 : E)), norm_dir z.2, ?_⟩⟩
  obtain ⟨p, hp⟩ : ∃ p : E × E, p = (z.1 + (h / 2) • (z.2 : E), (z.2 : E)) := ⟨_, rfl⟩
  rw [← hp]
  have d0 : ‖p - up z‖ ≤ h := by
    have e : p - up z = ((h / 2) • (z.2 : E), (0 : E)) := by rw [hp]; ext <;> simp [up]
    rw [e, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), norm_smul, norm_dir, Real.norm_of_nonneg (by positivity)]
    linarith
  have q1 : p ∈ Q := by
    rw [hQ, hp]
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall_zero_iff]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_dir, Real.norm_of_nonneg (by positivity)]
      linarith
    · rw [mem_closedBall_zero_iff]; exact (norm_dir z.2).le
  have q2 : up z ∈ Q := by
    rw [hQ]
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall_zero_iff]; exact hz.trans (by linarith)
    · rw [mem_closedBall_zero_iff]; exact (norm_dir z.2).le
  refine ⟨?_, ?_, fun ζ => ?_⟩
  · have := hℓ₁.dist_le_mul p q1 (up z) q2
    rw [dist_eq_norm, dist_eq_norm] at this
    exact this.trans (mul_le_mul (by linarith [ℓ₂.coe_nonneg]) d0 (norm_nonneg _) (by positivity))
  · have := hℓ₂.dist_le_mul p q1 (up z) q2
    rw [dist_eq_norm, dist_eq_norm] at this
    exact this.trans (mul_le_mul (by linarith [ℓ₁.coe_nonneg]) d0 (norm_nonneg _) (by positivity))
  · have r2 : √h ^ 2 = h := Real.sq_sqrt h0.le
    obtain ⟨Δ, e1, -, e3, e4⟩ := H (S p) (K p) ((hA₁ p q1).trans ((le_max_left _ _).trans (le_max_right _ _)))
      ((hA₂ p q1).trans ((le_max_right _ _).trans (le_max_right _ _))) √h (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr h1) z ζ
    rw [r2] at e1
    have p2 : p.2 = z.2 := by rw [hp]
    have e5 : stepG κ S K c τ h z ζ = stepF κ (S p) (K p) c τ h z ζ := by rw [hp]; rfl
    refine ⟨by unfold X2; rw [p2]; exact e3, ?_⟩
    have e6 : up (stepG κ S K c τ h z ζ) - up z - √h • drG c τ K p ζ - h • X2 lam c τ S K p ζ = Δ := by
      rw [e5, e1, drG_apply, X2, p2]; abel
    rw [e6]
    refine e4.trans (le_of_eq ?_)
    rw [pow_succ √h 2, r2]

theorem int_X2 (lam c τ : ℝ) (S : E × E → E) (K : E × E → E →L[ℝ] E) {p : E × E} (hp : ‖p.2‖ = 1) :
    Integrable (X2 lam c τ S K p) (stdGaussian E) ∧ ∫ ζ, X2 lam c τ S K p ζ ∂stdGaussian E = drB lam c τ S K p :=
  mean_drB lam c τ S K hp

/-- **The averaged DKD step with a kick of shear `lam` is a scheme for the coefficients of the limit equation**, with relative
error `η(h) = |h|`. -/
theorem plain {lam : ℝ} {κ : E → Dir E → Dir E} (mκ : Measurable fun p : E × Dir E => κ p.1 p.2) (hκ : IsShear lam κ) (c τ : ℝ)
    {S : E × E → E} {K : E × E → E →L[ℝ] E} (hS : LocallyLipschitz S) (hK : LocallyLipschitz K) :
    Scheme (stdGaussian E) id (stepG κ S K c τ) (drG c τ K) (drB lam c τ S K) fun h => |h| := by
  have ms : ∀ h, Measurable fun p : Phase E × E => stepG κ S K c τ h p.1 p.2 := fun h =>
    AnisoStationary.measurable_stepG mκ hS.continuous hK.continuous c τ h
  have mv : ∀ (h : ℝ) (z : Phase E) (ζ : E), 0 < h → ‖(stepG κ S K c τ h z ζ).1 - z.1‖ ≤ h ∧
      ‖((stepG κ S K c τ h z ζ).2 : E) - z.2‖ ≤ 2 := fun h z ζ h0 => stepF_move κ _ _ c τ h0.le z ζ
  refine mk_scheme measurable_id Measure.map_id (fun h _ _ => ms h) (fun h z ζ h0 _ => ?_) (fun h => abs_nonneg h) fun R => ?_
  · have := norm_le_norm_add_norm_sub' (stepG κ S K c τ h z ζ).1 z.1
    linarith [(mv h z ζ h0).1]
  obtain ⟨ℓ, N₀, ℓ0, N1, H⟩ := split_plain hκ c τ hS hK R
  have N0 : 0 ≤ N₀ := by linarith
  have I3 : 0 ≤ ∫ ζ : E, (N₀ * (1 + ‖ζ‖)) ^ 3 ∂stdGaussian E := integral_nonneg fun ζ => by positivity
  have I6 : 0 ≤ ∫ ζ : E, (N₀ * (1 + ‖ζ‖)) ^ 6 ∂stdGaussian E := integral_nonneg fun ζ => by positivity
  have i3 : Integrable (fun ζ : E => (N₀ * (1 + ‖ζ‖)) ^ 3) (stdGaussian E) := by
    simp only [mul_pow]; exact (int_pow 3).const_mul _
  have i6 : Integrable (fun ζ : E => (N₀ * (1 + ‖ζ‖)) ^ 6) (stdGaussian E) := by
    simp only [mul_pow]; exact (int_pow 6).const_mul _
  refine ⟨ℓ + ∫ ζ : E, (N₀ * (1 + ‖ζ‖)) ^ 3 ∂stdGaussian E + (ℓ + 2) ^ 2 * ∫ ζ : E, (N₀ * (1 + ‖ζ‖)) ^ 6 ∂stdGaussian E,
    by positivity, fun h z h0 h1 hz => ?_⟩
  obtain ⟨p, up1, hB, hG, hs⟩ := H h z h0 h1 hz
  rw [abs_of_pos h0]
  have m0 : Measurable fun ζ => up (stepG κ S K c τ h z ζ) - up z :=
    (continuous_up.measurable.comp ((ms h).comp measurable_prodMk_left)).sub_const _
  have m1 : MemLp (fun ζ => up (stepG κ S K c τ h z ζ) - up z) 2 (stdGaussian E) := by
    refine MemLp.of_bound m0.aestronglyMeasurable 2 (.of_forall fun ζ => ?_)
    have h2 := mv h z ζ h0
    exact max_le (h2.1.trans (by linarith)) h2.2
  have r1 : √h ≤ 1 := Real.sqrt_le_one.mpr h1
  have r0 : 0 < √h := Real.sqrt_pos.mpr h0
  have r2 : √h * √h = h := Real.mul_self_sqrt h0.le
  have hr : h ≤ √h := by nlinarith
  obtain ⟨g1, g2⟩ := gauss_clm (ν := stdGaussian E) (ζ := id) measurable_id Measure.map_id (drG c τ K p)
  obtain ⟨x1, x2⟩ := int_X2 lam c τ S K up1
  have g3 : Integrable (fun ζ : E => √h • drG c τ K p ζ) (stdGaussian E) := (g1.integrable (by norm_num)).smul √h
  have x3 : Integrable (fun ζ : E => h • X2 lam c τ S K p ζ) (stdGaussian E) := x1.smul h
  have d1 : Integrable (fun ζ => up (stepG κ S K c τ h z ζ) - up z) (stdGaussian E) := m1.integrable (by norm_num)
  have d2 : Integrable (fun ζ => up (stepG κ S K c τ h z ζ) - up z - √h • drG c τ K p ζ) (stdGaussian E) := d1.sub g3
  refine ⟨m1, ?_, ?_⟩
  · have e1 : ∫ ζ, (up (stepG κ S K c τ h z ζ) - up z - √h • drG c τ K p ζ - h • X2 lam c τ S K p ζ) ∂stdGaussian E =
        ∫ ζ, (up (stepG κ S K c τ h z ζ) - up z) ∂stdGaussian E - h • drB lam c τ S K p := by
      rw [integral_sub d2 x3, integral_sub d1 g3, integral_smul, integral_smul, x2]
      have g4 : ∫ ζ : E, drG c τ K p ζ ∂stdGaussian E = 0 := g2
      rw [g4, smul_zero, sub_zero]
    have e2 : ∫ ζ, (up (stepG κ S K c τ h z ζ) - up z) ∂stdGaussian E - h • drB lam c τ S K (up z) =
        ∫ ζ, (up (stepG κ S K c τ h z ζ) - up z - √h • drG c τ K p ζ - h • X2 lam c τ S K p ζ) ∂stdGaussian E +
          h • (drB lam c τ S K p - drB lam c τ S K (up z)) := by rw [e1, smul_sub]; abel
    have e3 : ‖∫ ζ, (up (stepG κ S K c τ h z ζ) - up z - √h • drG c τ K p ζ - h • X2 lam c τ S K p ζ) ∂stdGaussian E‖ ≤
        h * √h * ∫ ζ : E, (N₀ * (1 + ‖ζ‖)) ^ 3 ∂stdGaussian E := by
      rw [← integral_const_mul]
      exact norm_integral_le_of_norm_le (i3.const_mul _) (.of_forall fun ζ => (hs ζ).2)
    rw [e2]
    refine (norm_add_le _ _).trans ((add_le_add e3 (?_ : _ ≤ h * √h * ℓ)).trans ?_)
    · rw [norm_smul, Real.norm_of_nonneg h0.le]
      calc h * ‖drB lam c τ S K p - drB lam c τ S K (up z)‖ ≤ h * (ℓ * h) := by gcongr
        _ ≤ h * (ℓ * √h) := by gcongr
        _ = _ := by ring
    · have t1 : 0 ≤ (ℓ + 2) ^ 2 * (∫ ζ : E, (N₀ * (1 + ‖ζ‖)) ^ 6 ∂stdGaussian E) * (h * √h) := by positivity
      linarith
  · have pt : ∀ ζ, ‖up (stepG κ S K c τ h z ζ) - up z - √h • drG c τ K (up z) ζ‖ ^ 2 ≤
        (ℓ + 2) ^ 2 * (h * h) * (N₀ * (1 + ‖ζ‖)) ^ 6 := fun ζ => by
      obtain ⟨q, hq⟩ : ∃ q, q = N₀ * (1 + ‖ζ‖) := ⟨_, rfl⟩
      have n0 := norm_nonneg ζ
      have q1 : 1 ≤ q := by rw [hq]; nlinarith
      have q2 : ‖ζ‖ ≤ q := by rw [hq]; nlinarith
      have q0 : 0 ≤ q := by linarith
      have q3 : q ≤ q ^ 3 := le_self_pow₀ q1 (by norm_num)
      have q4 : q ^ 2 ≤ q ^ 3 := pow_le_pow_right₀ q1 (by norm_num)
      have a1 : up (stepG κ S K c τ h z ζ) - up z - √h • drG c τ K (up z) ζ =
          √h • (drG c τ K p - drG c τ K (up z)) ζ + h • X2 lam c τ S K p ζ +
            (up (stepG κ S K c τ h z ζ) - up z - √h • drG c τ K p ζ - h • X2 lam c τ S K p ζ) := by
        have : (drG c τ K p - drG c τ K (up z)) ζ = drG c τ K p ζ - drG c τ K (up z) ζ := rfl
        rw [this, smul_sub]; abel
      have b1 : ‖√h • (drG c τ K p - drG c τ K (up z)) ζ‖ ≤ h * ℓ * q ^ 3 := by
        rw [norm_smul, Real.norm_of_nonneg r0.le]
        calc √h * ‖(drG c τ K p - drG c τ K (up z)) ζ‖ ≤ 1 * (ℓ * h * q ^ 3) := by
              gcongr
              exact ((drG c τ K p - drG c τ K (up z)).le_opNorm ζ).trans (by gcongr; exact q2.trans q3)
          _ = _ := by ring
      have b2 : ‖h • X2 lam c τ S K p ζ‖ ≤ h * q ^ 3 := by
        rw [norm_smul, Real.norm_of_nonneg h0.le]
        have := (hs ζ).1
        rw [← hq] at this
        gcongr
        exact this.trans q4
      have b3 := (hs ζ).2
      rw [← hq] at b3
      have b4 : h * √h * q ^ 3 ≤ h * q ^ 3 := by
        have : h * √h ≤ h * 1 := by gcongr
        have q5 : 0 ≤ q ^ 3 := by positivity
        nlinarith
      have b5 : ‖up (stepG κ S K c τ h z ζ) - up z - √h • drG c τ K (up z) ζ‖ ≤ (ℓ + 2) * h * q ^ 3 := by
        rw [a1]
        refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
        linarith
      rw [← hq]
      calc _ ≤ ((ℓ + 2) * h * q ^ 3) ^ 2 := by gcongr
        _ = _ := by ring
    calc _ ≤ ∫ ζ : E, (ℓ + 2) ^ 2 * (h * h) * (N₀ * (1 + ‖ζ‖)) ^ 6 ∂stdGaussian E := by
          refine integral_mono_of_nonneg (.of_forall fun _ => by positivity) (i6.const_mul _) (.of_forall fun ζ => ?_)
          exact pt ζ
      _ = (ℓ + 2) ^ 2 * (h * h) * ∫ ζ : E, (N₀ * (1 + ‖ζ‖)) ^ 6 ∂stdGaussian E := integral_const_mul _ _
      _ ≤ _ := by
          have t1 : 0 ≤ (ℓ + ∫ ζ : E, (N₀ * (1 + ‖ζ‖)) ^ 3 ∂stdGaussian E) * (h * h) := by positivity
          linarith

end RTS.AnisoPlain
