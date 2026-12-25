import RTS.Collapse.LimitProcess.EulerStepSizes
import RTS.Directional.DirectionalLimit.NoisyGenerator

/-!
# Chains on phase space and Euler schemes (tool for `thm:aniso`)

`Scheme ν ζ Φ G B η`: one step `Φ h z` of size `h` equals `z + h B(z) + √h G(z)ζ` up to a centered term and a remainder
whose mean squares are `O(h η(h))` and `O(h² η(h))`, uniformly for bounded positions. `cauchy2`: two such families
with the same locally Lipschitz coefficients have averages that differ by `O(√η(h) + √h + √η'(h') + √h' + √|n h - n' h'|)`
for Lipschitz test functions.
-/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace RTS.AnisoScheme

open Sampler AnisoGenerator AnisoCompare AnisoEuler AnisoCauchy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- Pairs of vectors with the Euclidean norm. -/
abbrev HH (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] := WithLp 2 (E × E)

/-- The identification of `E × E` with the Euclidean product. -/
noncomputable def J : (E × E) ≃L[ℝ] HH E := (WithLp.prodContinuousLinearEquiv 2 ℝ E E).symm

/-- `J` as a continuous linear map. -/
noncomputable def JL : E × E →L[ℝ] HH E := (J (E := E)).toContinuousLinearMap

theorem nJ (p : E × E) : ‖J p‖ ^ 2 = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]; rfl

theorem norm_le_J (p : E × E) : ‖p‖ ≤ ‖J p‖ := by
  have h := nJ p
  refine max_le ?_ ?_
  · exact abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg ‖p.2‖]) (norm_nonneg _) |>.2
  · exact abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg ‖p.1‖]) (norm_nonneg _) |>.2

theorem J_le (p : E × E) : ‖J p‖ ≤ 2 * ‖p‖ := by
  have h := nJ p
  have h1 : ‖p.1‖ ^ 2 ≤ ‖p‖ ^ 2 := by gcongr; exact norm_fst_le p
  have h2 : ‖p.2‖ ^ 2 ≤ ‖p‖ ^ 2 := by gcongr; exact norm_snd_le p
  exact abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg ‖p‖]) (by positivity) |>.2

theorem symm_le (y : HH E) : ‖J.symm y‖ ≤ ‖y‖ := by
  have := norm_le_J (J.symm y)
  rwa [ContinuousLinearEquiv.apply_symm_apply] at this

theorem comp_le (A : E →L[ℝ] E × E) : ‖JL.comp A‖ ≤ 2 * ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ζ => ?_
  calc ‖J (A ζ)‖ ≤ 2 * ‖A ζ‖ := J_le _
    _ ≤ 2 * (‖A‖ * ‖ζ‖) := by gcongr; exact A.le_opNorm ζ
    _ = _ := by ring

/-- A phase point in the Euclidean product. -/
noncomputable def em (z : Phase E) : HH E := J (up z)

theorem continuous_em : Continuous (em : Phase E → HH E) := J.continuous.comp continuous_up

theorem up_le {z : Phase E} {R : ℝ} (hR : 1 ≤ R) (hz : ‖z.1‖ ≤ R) : ‖up z‖ ≤ R :=
  max_le hz ((norm_dir z.2).le.trans hR)

/-! ### Bounded Lipschitz extensions of the coefficients -/

section ret
variable {F W : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The radial retraction to the ball of radius `R`. -/
noncomputable def ret (R : ℝ) (p : F) : F := (R / max R ‖p‖) • p

theorem ret_eq {R : ℝ} (hR : 0 < R) {p : F} (hp : ‖p‖ ≤ R) : ret R p = p := by
  rw [ret, max_eq_left hp, div_self hR.ne', one_smul]

theorem ret_norm {R : ℝ} (hR : 0 < R) (p : F) : ‖ret R p‖ ≤ R := by
  have hm : 0 < max R ‖p‖ := lt_max_of_lt_left hR
  rw [ret, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_iff₀ hm]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) hR.le

theorem ret_lip {R : ℝ} (hR : 0 < R) (p q : F) : ‖ret R p - ret R q‖ ≤ 2 * ‖p - q‖ := by
  obtain ⟨a, ha⟩ : ∃ a, a = max R ‖p‖ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = max R ‖q‖ := ⟨_, rfl⟩
  have a1 : R ≤ a := ha ▸ le_max_left _ _
  have b1 : ‖q‖ ≤ b := hb ▸ le_max_right _ _
  have a0 : 0 < a := hR.trans_le a1
  have b0 : 0 < b := hR.trans_le (hb ▸ le_max_left _ _)
  have ab : |b - a| ≤ ‖p - q‖ := by
    rw [ha, hb, max_comm R, max_comm R]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [norm_sub_rev]; exact abs_norm_sub_norm_le _ _
  have e : ret R p - ret R q = (R / a) • (p - q) + (R / a * ((b - a) / b)) • q := by
    rw [ret, ret, ← ha, ← hb, smul_sub, sub_add_eq_add_sub, add_sub_assoc, ← sub_smul]
    have : R / b = R / a - R / a * ((b - a) / b) := by field_simp; ring
    rw [this]; module
  have r1 : R / a ≤ 1 := (div_le_one a0).mpr a1
  have r0 : 0 ≤ R / a := by positivity
  have t1 : ‖(R / a) • (p - q)‖ ≤ ‖p - q‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg r0]
    exact mul_le_of_le_one_left (norm_nonneg _) r1
  have t2 : ‖(R / a * ((b - a) / b)) • q‖ ≤ ‖p - q‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg r0, abs_div, abs_of_pos b0]
    calc R / a * (|b - a| / b) * ‖q‖ ≤ 1 * (|b - a| / b) * b := by gcongr
      _ = |b - a| := by field_simp
      _ ≤ _ := ab
  rw [e]
  linarith [norm_add_le ((R / a) • (p - q)) ((R / a * ((b - a) / b)) • q)]

/-- A locally Lipschitz function composed with the retraction is bounded and Lipschitz. -/
theorem ret_comp [FiniteDimensional ℝ F] {A : F → W} (hA : LocallyLipschitz A) {R : ℝ} (hR : 0 < R) :
    ∃ M, 0 ≤ M ∧ (∀ p, ‖A (ret R p)‖ ≤ M) ∧ ∀ p q, ‖A (ret R p) - A (ret R q)‖ ≤ M * ‖p - q‖ := by
  obtain ⟨K, hK⟩ := (hA.locallyLipschitzOn (s := Metric.closedBall 0 R)).exists_lipschitzOnWith_of_compact
    (isCompact_closedBall 0 R)
  have mem : ∀ p, ret R p ∈ Metric.closedBall (0 : F) R := fun p => by
    rw [mem_closedBall_zero_iff]; exact ret_norm hR p
  have m0 : (0 : F) ∈ Metric.closedBall (0 : F) R := by simp [hR.le]
  have lip : ∀ p ∈ Metric.closedBall (0 : F) R, ∀ q ∈ Metric.closedBall (0 : F) R, ‖A p - A q‖ ≤ K * ‖p - q‖ :=
    fun p hp q hq => by simpa only [dist_eq_norm] using hK.dist_le_mul p hp q hq
  have K0 : (0 : ℝ) ≤ K := K.2
  refine ⟨‖A 0‖ + K * R + 2 * K, by positivity, fun p => ?_, fun p q => ?_⟩
  · have h1 := lip _ (mem p) 0 m0
    rw [sub_zero] at h1
    have h2 : ‖A (ret R p)‖ ≤ ‖A (ret R p) - A 0‖ + ‖A 0‖ := by
      simpa using norm_add_le (A (ret R p) - A 0) (A 0)
    have h3 : K * ‖ret R p‖ ≤ K * R := by gcongr; exact ret_norm hR p
    linarith
  · have h1 := lip _ (mem p) _ (mem q)
    have h2 : K * ‖ret R p - ret R q‖ ≤ K * (2 * ‖p - q‖) := by gcongr; exact ret_lip hR p q
    have h3 : 0 ≤ (‖A 0‖ + K * R) * ‖p - q‖ := by positivity
    linarith

end ret

variable {G : E × E → E →L[ℝ] E × E} {B : E × E → E × E}

/-- Coefficients of an Euler scheme that agree with `G`, `B` on a bounded set. -/
def Agree (G : E × E → E →L[ℝ] E × E) (B : E × E → E × E) (R : ℝ) (g : HH E → E →L[ℝ] HH E) (b : HH E → HH E) : Prop :=
  ∀ z : Phase E, ‖z.1‖ ≤ R → (∀ ζ, g (em z) ζ = J (G (up z) ζ)) ∧ b (em z) = J (B (up z))

theorem exists_coef (hG : LocallyLipschitz G) (hB : LocallyLipschitz B) (R : ℝ) :
    ∃ (g : HH E → E →L[ℝ] HH E) (b : HH E → HH E) (Λ : ℝ), Coef g b Λ ∧ Agree G B R g b := by
  obtain ⟨R', hR'⟩ : ∃ R', R' = max R 1 := ⟨_, rfl⟩
  have r1 : 1 ≤ R' := hR' ▸ le_max_right _ _
  have r0 : 0 < R' := by linarith
  obtain ⟨M₁, m1, a1, a2⟩ := ret_comp hG r0
  obtain ⟨M₂, m2, b1, b2⟩ := ret_comp hB r0
  refine ⟨fun y => JL.comp (G (ret R' (J.symm y))), fun y => J (B (ret R' (J.symm y))),
    2 * M₁ + 2 * M₂, ⟨by positivity, fun y => ?_, fun y => ?_, fun y y' => ?_, fun y y' => ?_⟩, fun z hz => ?_⟩
  · refine (comp_le _).trans ?_
    linarith [a1 (J.symm y)]
  · refine (J_le _).trans ?_
    linarith [b1 (J.symm y)]
  · rw [← ContinuousLinearMap.comp_sub]
    refine (comp_le _).trans ?_
    have h1 := a2 (J.symm y) (J.symm y')
    rw [← map_sub] at h1
    have h2 : M₁ * ‖J.symm (y - y')‖ ≤ M₁ * ‖y - y'‖ := by gcongr; exact symm_le _
    have h3 : 0 ≤ M₂ * ‖y - y'‖ := by positivity
    linarith
  · rw [← map_sub]
    refine (J_le _).trans ?_
    have h1 := b2 (J.symm y) (J.symm y')
    rw [← map_sub] at h1
    have h2 : M₂ * ‖J.symm (y - y')‖ ≤ M₂ * ‖y - y'‖ := by gcongr; exact symm_le _
    have h3 : 0 ≤ M₁ * ‖y - y'‖ := by positivity
    linarith
  · have h1 : ret R' (up z) = up z := ret_eq r0 (up_le r1 (hz.trans (hR' ▸ le_max_left _ _)))
    have h2 : J.symm (em z) = up z := J.symm_apply_apply _
    simp only [h2, h1]
    exact ⟨fun ζ => rfl, trivial⟩

/-! ### Schemes -/

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A family of chains on phase space whose steps of size `h` agree with the Euler step of the coefficients `G`, `B` up to
errors of relative size `η h`. -/
structure Scheme (ν : Measure Ω) (ζ : Ω → E) (Φ : ℝ → Phase E → Ω → Phase E) (G : E × E → E →L[ℝ] E × E)
    (B : E × E → E × E) (η : ℝ → ℝ) : Prop where
  mz : Measurable ζ
  law : ν.map ζ = stdGaussian E
  meas : ∀ h, 0 < h → h ≤ 1 → Measurable fun p : Phase E × Ω => Φ h p.1 p.2
  move : ∀ h z ω, 0 < h → h ≤ 1 → ‖(Φ h z ω).1‖ ≤ ‖z.1‖ + h
  eta : ∀ h, 0 ≤ η h
  exp : ∀ R, ∃ C, 0 ≤ C ∧ ∀ h z, 0 < h → h ≤ 1 → ‖z.1‖ ≤ R → ∃ (w : E × E) (L : E →L[ℝ] E × E) (M Δ : Ω → E × E),
    (∀ ω, up (Φ h z ω) = up z + h • w + (√h • L (ζ ω) + M ω) + Δ ω) ∧ MemLp M 2 ν ∧ MemLp Δ 2 ν ∧ ∫ ω, M ω ∂ν = 0 ∧
    ‖w - B (up z)‖ ^ 2 ≤ C * η h ∧ ‖L - G (up z)‖ ^ 2 ≤ C * η h ∧ ∫ ω, ‖M ω‖ ^ 2 ∂ν ≤ C * (h * η h) ∧
    ∫ ω, ‖Δ ω‖ ^ 2 ∂ν ≤ C * (h * (h * η h))

variable {ν : Measure Ω} [IsProbabilityMeasure ν] {ζ : Ω → E} {Φ : ℝ → Phase E → Ω → Phase E} {η : ℝ → ℝ}
  {g : HH E → E →L[ℝ] HH E} {b : HH E → HH E} {Λ : ℝ}

theorem sqJ {N : Ω → E × E} (mN : MemLp N 2 ν) :
    MemLp (fun ω => J (N ω)) 2 ν ∧ ∫ ω, ‖J (N ω)‖ ^ 2 ∂ν ≤ 4 * ∫ ω, ‖N ω‖ ^ 2 ∂ν := by
  have m1 : MemLp (fun ω => J (N ω)) 2 ν := (JL (E := E)).comp_memLp' mN
  refine ⟨m1, ?_⟩
  rw [← integral_const_mul]
  refine integral_mono (m1.integrable_norm_pow (by norm_num)) ((mN.integrable_norm_pow (by norm_num)).const_mul _) fun ω => ?_
  calc ‖J (N ω)‖ ^ 2 ≤ (2 * ‖N ω‖) ^ 2 := by gcongr; exact J_le _
    _ = _ := by ring

theorem drift_diff (C : Coef g b Λ) {e : HH E} {q : E × E} (hb : b e = J q) (w : E × E) (y : HH E) :
    ‖J w - b y‖ ^ 2 ≤ 2 * Λ ^ 2 * ‖e - y‖ ^ 2 + 8 * ‖w - q‖ ^ 2 := by
  have t : ‖J w - b y‖ ≤ 2 * ‖w - q‖ + Λ * ‖e - y‖ := by
    have e1 : J w - b y = J (w - q) + (b e - b y) := by rw [hb, map_sub]; abel
    rw [e1]
    exact (norm_add_le _ _).trans (add_le_add (J_le _) (C.bl _ _))
  have := sq_le_of_le (norm_nonneg _) t
  linarith

theorem noise_diff (C : Coef g b Λ) {e : HH E} {A : E →L[ℝ] E × E} (hg : ∀ ζ, g e ζ = J (A ζ)) (L : E →L[ℝ] E × E) (y : HH E) :
    ‖JL.comp L - g y‖ ^ 2 ≤ 2 * Λ ^ 2 * ‖e - y‖ ^ 2 + 8 * ‖L - A‖ ^ 2 := by
  have t : ‖JL.comp L - g y‖ ≤ 2 * ‖L - A‖ + Λ * ‖e - y‖ := by
    have e1 : JL.comp L - g y = JL.comp (L - A) + (g e - g y) := by
      have : g e = JL.comp A := ContinuousLinearMap.ext fun ζ => hg ζ
      rw [this, ContinuousLinearMap.comp_sub]; abel
    rw [e1]
    exact (norm_add_le _ _).trans (add_le_add (comp_le _) (C.gl _ _))
  have := sq_le_of_le (norm_nonneg (JL.comp L - g y)) t
  linarith

theorem split_eq {z z' : Phase E} {h : ℝ} {w M Δ : E × E} {L : E →L[ℝ] E × E} {ξ : E}
    (e : up z' = up z + h • w + (√h • L ξ + M) + Δ) (y : HH E) :
    em z' - eul g b h y ξ = em z - y + h • (J w - b y) + (√h • (JL.comp L - g y) ξ + J M) + J Δ := by
  have e1 : (JL.comp L - g y) ξ = J (L ξ) - g y ξ := rfl
  have e2 : em z' = em z + h • J w + (√h • J (L ξ) + J M) + J Δ := by
    rw [em, e]; simp only [map_add, map_smul]; rfl
  rw [e1, e2, eul]
  module

/-- One step of the scheme against one Euler step. -/
theorem Scheme.one (S : Scheme ν ζ Φ G B η) (C : Coef g b Λ) {R : ℝ} (hgb : Agree G B R g b) :
    ∃ κ, 0 ≤ κ ∧ ∀ (h : ℝ) (z : Phase E) (y : HH E), 0 < h → h ≤ 1 → ‖z.1‖ ≤ R →
      Integrable (fun ω => ‖em (Φ h z ω) - eul g b h y (ζ ω)‖ ^ 2) ν ∧
      ∫ ω, ‖em (Φ h z ω) - eul g b h y (ζ ω)‖ ^ 2 ∂ν ≤ (1 + κ * h) * ‖em z - y‖ ^ 2 + κ * (h * η h) := by
  obtain ⟨C₀, C0, hC⟩ := S.exp R
  have D0 : (0 : ℝ) ≤ Module.finrank ℝ E := by positivity
  obtain ⟨c1, -, -, -⟩ := cst_ge D0 Λ
  refine ⟨kap (2 * Λ ^ 2) (Module.finrank ℝ E) * (1 + 12 * C₀), by positivity, fun h z y h0 h1 hz => ?_⟩
  obtain ⟨w, L, M, Δ, e, mM, mΔ, M0, hw, hL, hM, hΔ⟩ := hC h z h0 h1 hz
  obtain ⟨g1, b1⟩ := hgb z hz
  have η0 := S.eta h
  obtain ⟨mM', iM⟩ := sqJ mM
  obtain ⟨mΔ', iΔ⟩ := sqJ mΔ
  have M0' : ∫ ω, J (M ω) ∂ν = 0 := by
    have := (JL (E := E)).integral_comp_comm (mM.integrable (by norm_num))
    rw [M0, map_zero] at this
    exact this
  have hw' : ‖J w - b y‖ ^ 2 ≤ 2 * Λ ^ 2 * ‖em z - y‖ ^ 2 + 8 * (C₀ * η h) := by
    linarith [drift_diff C b1 w y]
  have hL' : ‖JL.comp L - g y‖ ^ 2 ≤ 2 * Λ ^ 2 * ‖em z - y‖ ^ 2 + 8 * (C₀ * η h) := by
    linarith [noise_diff C g1 L y]
  have key := step_sq S.mz S.law h0 h1 (by positivity) (by positivity) (by positivity : 0 ≤ 4 * (C₀ * (h * η h))) le_rfl
    mM' mΔ' M0' hw' hL' (by linarith) (by linarith)
  simp only [split_eq (e _) y]
  refine ⟨key.1, key.2.trans ?_⟩
  have p1 : 0 ≤ kap (2 * Λ ^ 2) (Module.finrank ℝ E) * (12 * C₀) * h * ‖em z - y‖ ^ 2 := by positivity
  have p2 : 0 ≤ kap (2 * Λ ^ 2) (Module.finrank ℝ E) * (h * η h) := by positivity
  linarith

end RTS.AnisoScheme
