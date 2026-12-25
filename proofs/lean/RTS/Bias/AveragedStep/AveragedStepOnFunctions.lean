import RTS.Bias.AveragedStep.GaussianLaplacian
import RTS.Bias.AveragedStep.NoiseSourceFourthOrder

/-!
# The averaged DKD step on functions (paper: `thm:averaged`(i), `prop:friction`)

`Fn c s σ h f` is the mean of `f` at the end of the sampler's own DKD step with the field `c (s + σ ζ)`, `ζ ~ N(0, I)`.
`L1 c s h f z = ½ ∑ᵢ ∂²_{ξᵢ} f(Ψ_ξ z)` at `ξ = 0`, where `Ψ_ξ` is the step with the field `c (s + ξ)`.

* `averaged_i`: `F_σ f = F f + σ² L₁ f + O(σ⁴ h⁴)`, uniformly on compact sets and for `σ h ≤ T`.
* `L1_leading`: `L₁ f = ½ c² h² Δ_S f + O(h³)`, and `lapS_eq`: `Δ_S = ∑ᵢ Vᵢ²` with `Vᵢ = (P_u eᵢ)·∇_u`.
* `friction_ii`: `F_σ f - f = h (𝒜 + ℬ) f + ½ σ² c² h² Δ_S f + O(h²)`, uniformly for `σ² h ≤ Γ`.
-/

open Real MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal Nat ContDiff

namespace RTS.AvgFriction

open Sampler AvgKick AvgTaylor AvgGauss AvgMean AvgKickMean AvgStep AvgLap AvgFourth FlowMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The coefficient of `σ²`: half the Laplacian of `ξ ↦ f(Ψ_ξ z)` at `ξ = 0`. -/
noncomputable def L1 (c : ℝ) (s : E → E) (h : ℝ) (f : E × E → ℝ) (z : Phase E) : ℝ :=
  1 / 2 * lap (fun ξ => f (emb (run (fun (ξ : E) x => c • (s x + ξ)) ((DKD h).map fun m => (m, ξ)) z))) 0

/-- `Δ_S f`, the sum of the second derivatives along the kicks in the directions of an orthonormal basis. -/
noncomputable def lapS (f : E × E → ℝ) (z : Phase E) : ℝ := lap (fun w => f (z.1, (KK w z.2 : E))) 0

/-- The derivative along `V_e = (P_u e)·∇_u`. -/
noncomputable def V (e : E) (f : E × E → ℝ) (p : E × E) : ℝ := fderiv ℝ f p (0, e - ⟪p.2, e⟫ • p.2)

/-- `𝒜 f = u·∇_x f`. -/
noncomputable def opA (f : E × E → ℝ) (p : E × E) : ℝ := fderiv ℝ f p (p.2, 0)

/-- `ℬ f = c (P_u s(x))·∇_u f`. -/
noncomputable def opB (c : ℝ) (s : E → E) (f : E × E → ℝ) (p : E × E) : ℝ :=
  fderiv ℝ f p (0, c • (s p.1 - ⟪p.2, s p.1⟫ • p.2))

/-- The value of `f` after the kick `w` at the midpoint and the second half drift. -/
noncomputable def G (f : E × E → ℝ) (q : ((E × E) × ℝ) × E) : ℝ :=
  f (q.1.1.1 + (q.1.2 / 2) • q.1.1.2 + (q.1.2 / 2) • Ut q.2 q.1.1.2, Ut q.2 q.1.1.2)

theorem cd_G {k : WithTop ℕ∞} {f : E × E → ℝ} (hf : ContDiff ℝ k f) : ContDiff ℝ k (G f) := by
  have u : ContDiff ℝ k fun q : ((E × E) × ℝ) × E => q.1.1.2 := contDiff_fst.fst.snd
  have x : ContDiff ℝ k fun q : ((E × E) × ℝ) × E => q.1.1.1 := contDiff_fst.fst.fst
  have h : ContDiff ℝ k fun q : ((E × E) × ℝ) × E => q.1.2 / 2 := contDiff_fst.snd.div_const 2
  have U : ContDiff ℝ k fun q : ((E × E) × ℝ) × E => Ut q.2 q.1.1.2 := cd_Ut contDiff_snd u
  exact comp2 (F := fun a b => f (a, b)) hf ((x.add (h.smul u)).add (h.smul U)) U

/-- The end point of the step. -/
theorem step_eq (c : ℝ) (s : E → E) (h : ℝ) (f : E × E → ℝ) (ξ : E) (z : Phase E) :
    f (emb (run (fun (ξ : E) x => c • (s x + ξ)) ((DKD h).map fun m => (m, ξ)) z)) =
      G f ((((z.1, (z.2 : E)), h)), (h * c) • s (z.1 + (h / 2) • (z.2 : E)) + (h * c) • ξ) := by
  have e : h • c • (s (z.1 + (h / 2) • (z.2 : E)) + ξ) =
      (h * c) • s (z.1 + (h / 2) • (z.2 : E)) + (h * c) • ξ := by module
  simp only [DKD, List.map, run, act, emb, G, Ut_dir, e]

theorem lap_scale {g : E → ℝ} (hg : ContDiff ℝ 2 g) (a : ℝ) (W : E) :
    lap (fun ξ => g (W + a • ξ)) 0 = a ^ 2 * lap g W := by
  rw [lap, lap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : (fun t : ℝ => g (W + a • (0 + t • stdOrthonormalBasis ℝ E i))) =
      fun t : ℝ => g (W + t • (a • stdOrthonormalBasis ℝ E i)) := by
    funext t; rw [zero_add, smul_comm]
  rw [e, deriv2_eq hg, deriv2_eq hg, der, der, iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
  simp only [_root_.map_smul, _root_.smul_apply, smul_eq_mul]
  ring

theorem L1_eq (c : ℝ) (s : E → E) (h : ℝ) {f : E × E → ℝ} (hf : ContDiff ℝ 2 f) (z : Phase E) :
    L1 c s h f z = 1 / 2 * ((h * c) ^ 2 * lap (fun w => G f (((z.1, (z.2 : E)), h), w))
      ((h * c) • s (z.1 + (h / 2) • (z.2 : E)))) := by
  have g2 : ContDiff ℝ 2 fun w => G f (((z.1, (z.2 : E)), h), w) := (cd_G hf).comp (contDiff_const.prodMk contDiff_id)
  rw [L1, ← lap_scale g2]
  congr 2
  funext ξ
  exact step_eq c s h f ξ z

/-! ### The spherical Laplacian -/

theorem der_V {f : E × E → ℝ} (hf : Differentiable ℝ f) (x : E) (u : Dir E) (e : E) (t : ℝ) :
    HasDerivAt (fun t : ℝ => f (x, (KK (t • e) u : E))) (V e f (x, (KK (t • e) u : E))) t := by
  have h1 := (hasDerivAt_const t x).prodMk (hasDerivAt_KK e u t)
  exact (hf (x, (KK (t • e) u : E))).hasFDerivAt.comp_hasDerivAt t h1

theorem cd_V {k : ℕ} {f : E × E → ℝ} (hf : ContDiff ℝ (k + 1 : ℕ) f) (e : E) : ContDiff ℝ k (V e f) := by
  have h1 : ContDiff ℝ k (fderiv ℝ f) := hf.fderiv_right (by norm_cast)
  have h2 : ContDiff ℝ k fun p : E × E => ((0 : E), e - ⟪p.2, e⟫ • p.2) :=
    contDiff_const.prodMk (contDiff_const.sub ((contDiff_snd.inner ℝ contDiff_const).smul contDiff_snd))
  exact h1.clm_apply h2

/-- `Δ_S f = ∑ᵢ Vᵢ (Vᵢ f)`. -/
theorem lapS_eq {f : E × E → ℝ} (hf : ContDiff ℝ 2 f) (z : Phase E) :
    lapS f z = ∑ i, V (stdOrthonormalBasis ℝ E i) (V (stdOrthonormalBasis ℝ E i) f) (z.1, (z.2 : E)) := by
  refine lap_of (f1 := fun i t => V (stdOrthonormalBasis ℝ E i) f (z.1, (KK (t • stdOrthonormalBasis ℝ E i) z.2 : E)))
    (fun i t => ?_) fun i => ?_
  · simpa only [zero_add] using der_V (hf.differentiable (by norm_num)) z.1 z.2 (stdOrthonormalBasis ℝ E i) t
  · have c1 : ContDiff ℝ (1 : ℕ) (V (stdOrthonormalBasis ℝ E i) f) := cd_V (by exact_mod_cast hf) _
    have := der_V (c1.differentiable (by norm_num)) z.1 z.2 (stdOrthonormalBasis ℝ E i) 0
    simpa only [zero_smul, KK_zero] using this

/-! ### Expansion in the noise level -/

theorem bdd_G {f : E × E → ℝ} (hf : Continuous f) (R : ℝ) : ∃ A, 0 ≤ A ∧ ∀ (x : E) (u : Dir E) (h : ℝ) (w : E),
    ‖x‖ ≤ R → |h| ≤ 1 → |G f (((x, (u : E)), h), w)| ≤ A := by
  obtain ⟨A, hA⟩ := (isCompact_closedBall (0 : E × E) (max (R + 1) 1)).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨|A|, abs_nonneg A, fun x u h w hx hh => ?_⟩
  refine (hA _ ?_).trans (le_abs_self A)
  have h2 : ∀ v : Dir E, ‖(h / 2) • (v : E)‖ ≤ 1 / 2 := fun v => by
    rw [norm_smul, norm_dir, mul_one, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  simp only [Ut_dir, mem_closedBall_zero_iff, Prod.norm_def, norm_dir]
  refine max_le_max ?_ le_rfl
  calc _ ≤ ‖x‖ + ‖(h / 2) • (u : E)‖ + ‖(h / 2) • (KK w u : E)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ R + 1 / 2 + 1 / 2 := by gcongr <;> exact h2 _
    _ = _ := by ring

variable [MeasurableSpace E] [BorelSpace E]

/-- The averaged step on functions: the mean of `f` at the end of the sampler's DKD step with the field `c (s + σ ζ)`. -/
noncomputable def Fn (c : ℝ) (s : E → E) (σ h : ℝ) (f : E × E → ℝ) (z : Phase E) : ℝ :=
  ∫ ζ, f (emb (run (fun (ζ : E) x => c • (s x + σ • ζ)) ((DKD h).map fun m => (m, ζ)) z)) ∂stdGaussian E

theorem Fn_eq (c : ℝ) (s : E → E) (σ h : ℝ) (f : E × E → ℝ) (z : Phase E) :
    Fn c s σ h f z = ∫ ζ, G f (((z.1, (z.2 : E)), h),
      (h * c) • s (z.1 + (h / 2) • (z.2 : E)) + (h * c * σ) • ζ) ∂stdGaussian E := by
  refine integral_congr_ae (.of_forall fun ζ => ?_)
  have := step_eq c s h f (σ • ζ) z
  rw [smul_smul] at this
  exact this

theorem Fn_zero (c : ℝ) (s : E → E) (h : ℝ) (f : E × E → ℝ) (z : Phase E) :
    Fn c s 0 h f z = G f (((z.1, (z.2 : E)), h), (h * c) • s (z.1 + (h / 2) • (z.2 : E))) := by
  rw [Fn_eq]; simp

/-- **`thm:averaged`(i), `prop:friction`(i).** For a continuous field `s`, `c ≥ 0` and `f ∈ C⁴`,
`F_σ f = F f + σ² L₁ f + O((σ h)⁴)`, uniformly for `|x| ≤ R`, `h ≤ 1` and `σ h ≤ T`. -/
theorem averaged_i {c : ℝ} (c0 : 0 ≤ c) {s : E → E} (hs : Continuous s) {f : E × E → ℝ} (hf : ContDiff ℝ 4 f) (R T : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ (z : Phase E) (h σ : ℝ), ‖z.1‖ ≤ R → 0 ≤ h → h ≤ 1 → 0 ≤ σ → σ * h ≤ T →
      |Fn c s σ h f z - Fn c s 0 h f z - σ ^ 2 * L1 c s h f z| ≤ C * (σ * h) ^ 4 := by
  obtain ⟨S, S0, hS⟩ := bdd_field hs (R + 1)
  obtain ⟨A, A0, hA⟩ := bdd_G hf.continuous R
  obtain ⟨C, C0, hC⟩ := mean_four (G := G f) (cd_G hf)
    (S := {p : (E × E) × ℝ | ‖p.1.1‖ ≤ R ∧ ‖p.1.2‖ = 1 ∧ |p.2| ≤ 1}) (RS := max (max R 1) 1) (fun p hp => by
      rw [Prod.norm_def, Prod.norm_def]
      exact max_le_max (max_le_max hp.1 hp.2.1.le) hp.2.2) A0 le_rfl (fun p hp w => by
      obtain ⟨⟨x, v⟩, h⟩ := p
      have := hA x ⟨v, by simpa using hp.2.1⟩ h w hp.1 hp.2.2
      simpa using this) (c * S) (c * T)
  refine ⟨C * c ^ 4, by positivity, fun z h σ hz h0 h1 σ0 σT => ?_⟩
  have hy : ‖z.1 + (h / 2) • (z.2 : E)‖ ≤ R + 1 := by
    refine (norm_add_le _ _).trans (add_le_add hz ?_)
    rw [norm_smul, norm_dir, mul_one, Real.norm_eq_abs, abs_of_nonneg (by positivity)]; linarith
  have hW : ‖(h * c) • s (z.1 + (h / 2) • (z.2 : E))‖ ≤ c * S := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc _ ≤ 1 * c * S := by gcongr; exact hS _ hy
      _ = _ := by ring
  have k := hC ((z.1, (z.2 : E)), h) ⟨hz, norm_dir z.2, by rwa [abs_of_nonneg h0]⟩ _ (h * c * σ) hW (by positivity) (by
    calc h * c * σ = c * (σ * h) := by ring
      _ ≤ _ := by gcongr)
  rw [Fn_eq, Fn_zero, L1_eq c s h (hf.of_le (by norm_num))]
  refine le_trans (le_of_eq ?_) (k.trans (le_of_eq (by ring)))
  congr 1; ring

/-- `thm:averaged`(i): `L₁ f = ½ c² h² Δ_S f + O(h³)`. -/
theorem L1_leading {c : ℝ} (c0 : 0 ≤ c) {s : E → E} (hs : Continuous s) {f : E × E → ℝ} (hf : ContDiff ℝ 3 f) (R : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ (z : Phase E) (h : ℝ), ‖z.1‖ ≤ R → 0 ≤ h → h ≤ 1 →
      |L1 c s h f z - 1 / 2 * c ^ 2 * h ^ 2 * lapS f z| ≤ C * h ^ 3 := by
  obtain ⟨S, S0, hS⟩ := bdd_field hs (R + 1)
  set ϱ := max (max (max R 1) 1) (c * S) with hϱ
  obtain ⟨B, B0, hB⟩ := lap_lip (cd_G hf) ϱ
  refine ⟨1 / 2 * c ^ 2 * (B * max 1 (c * S)), by positivity, fun z h hz h0 h1 => ?_⟩
  have hy : ‖z.1 + (h / 2) • (z.2 : E)‖ ≤ R + 1 := by
    refine (norm_add_le _ _).trans (add_le_add hz ?_)
    rw [norm_smul, norm_dir, mul_one, Real.norm_eq_abs, abs_of_nonneg (by positivity)]; linarith
  set W := (h * c) • s (z.1 + (h / 2) • (z.2 : E)) with hW
  have wb : ‖W‖ ≤ c * S * h := by
    rw [hW, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc _ ≤ h * c * S := by gcongr; exact hS _ hy
      _ = _ := by ring
  have ah : |h| ≤ 1 := by rwa [abs_of_nonneg h0]
  have np : ∀ t : ℝ, |t| ≤ 1 → ‖(((z.1, (z.2 : E)), t) : (E × E) × ℝ)‖ ≤ ϱ := fun t ht => by
    rw [Prod.norm_def, Prod.norm_def, norm_dir]
    exact (max_le_max (max_le_max hz le_rfl) ht).trans (le_max_left _ _)
  have cS : 0 ≤ c * S := by positivity
  have k := hB ((z.1, (z.2 : E)), h) ((z.1, (z.2 : E)), 0) W 0 (np h ah) (np 0 (by simp))
    ((wb.trans (mul_le_of_le_one_right cS h1)).trans (le_max_right _ _)) (by
      rw [norm_zero]; exact cS.trans (le_max_right _ _))
  have e1 : lap (fun w => G f (((z.1, (z.2 : E)), 0), w)) 0 = lapS f z := by
    rw [lapS]; congr 1; funext w; simp [G, Ut_dir]
  have e2 : ‖(((z.1, (z.2 : E)), h) : (E × E) × ℝ) - ((z.1, (z.2 : E)), 0)‖ = h := by
    rw [Prod.mk_sub_mk, sub_self, sub_zero, Prod.norm_def, norm_zero, Real.norm_eq_abs, abs_of_nonneg h0]
    exact max_eq_right h0
  rw [e1, e2, sub_zero] at k
  have k2 : max h ‖W‖ ≤ max 1 (c * S) * h := by
    refine max_le (le_mul_of_one_le_left h0 (le_max_left _ _)) (wb.trans ?_)
    gcongr; exact le_max_right _ _
  rw [L1_eq c s h (hf.of_le (by norm_num)), ← hW, show 1 / 2 * ((h * c) ^ 2 *
    lap (fun w => G f (((z.1, (z.2 : E)), h), w)) W) - 1 / 2 * c ^ 2 * h ^ 2 * lapS f z =
      1 / 2 * c ^ 2 * h ^ 2 * (lap (fun w => G f (((z.1, (z.2 : E)), h), w)) W - lapS f z) by ring, abs_mul,
    abs_of_nonneg (by positivity)]
  calc _ ≤ 1 / 2 * c ^ 2 * h ^ 2 * (B * (max 1 (c * S) * h)) := by gcongr; exact k.trans (by gcongr)
    _ = _ := by ring

/-! ### The generator -/

omit [MeasurableSpace E] [BorelSpace E] in
theorem Ut_deriv (u : Dir E) (v : E) {p : ℝ → E} (h0 : p 0 = 0) (hp : HasDerivAt p v 0) :
    HasDerivAt (fun t => Ut (p t) u) (v - ⟪(u : E), v⟫ • (u : E)) 0 := by
  have hU : Differentiable ℝ fun w : E => Ut w u :=
    (cd_Ut contDiff_id contDiff_const : ContDiff ℝ 1 fun w : E => Ut w u).differentiable (by norm_num)
  have h1 := (hU 0).hasFDerivAt
  have h2 : HasDerivAt (fun t : ℝ => t • v) v 0 := by simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have h1' : HasFDerivAt (fun w : E => Ut w u) (fderiv ℝ (fun w : E => Ut w u) 0) ((0 : ℝ) • v) := by
    rw [zero_smul]; exact h1
  have h3 : HasDerivAt (fun t : ℝ => Ut (t • v) u) (fderiv ℝ (fun w : E => Ut w u) 0 v) 0 :=
    HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => t • v) (0 : ℝ) h1' h2
  have h4 := hasDerivAt_KK v u 0
  simp only [← Ut_dir] at h4
  have e := h3.unique h4
  rw [zero_smul, Ut_dir, KK_zero] at e
  rw [← e]
  have h1'' : HasFDerivAt (fun w : E => Ut w u) (fderiv ℝ (fun w : E => Ut w u) 0) (p 0) := by rw [h0]; exact h1
  exact HasFDerivAt.comp_hasDerivAt (f := p) (0 : ℝ) h1'' hp

/-- The clean step to first order: `F f = f + h (𝒜 + ℬ) f + O(h²)`. -/
theorem clean_first (c : ℝ) {s : E → E} (hs : ContDiff ℝ 2 s) {f : E × E → ℝ} (hf : ContDiff ℝ 2 f) (R : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ (z : Phase E) (h : ℝ), ‖z.1‖ ≤ R → 0 ≤ h → h ≤ 1 →
      |Fn c s 0 h f z - f (emb z) - h * (opA f (emb z) + opB c s f (emb z))| ≤ C * h ^ 2 := by
  have cF : ContDiff ℝ 2 fun q : (E × E) × ℝ => G f (q, (q.2 * c) • s (q.1.1 + (q.2 / 2) • q.1.2)) := by
    have h1 : ContDiff ℝ 2 fun q : (E × E) × ℝ => q.1.1 + (q.2 / 2) • q.1.2 := by fun_prop
    have h2 : ContDiff ℝ 2 fun q : (E × E) × ℝ => (q.2 * c) • s (q.1.1 + (q.2 / 2) • q.1.2) :=
      (contDiff_snd.mul contDiff_const).smul (hs.comp h1)
    exact (cd_G hf).comp (contDiff_id.prodMk h2)
  obtain ⟨C, C0, hC⟩ := tay2 cF (max R 1)
  refine ⟨C, C0, fun z h hz h0 h1 => ?_⟩
  have y1 : HasDerivAt (fun h : ℝ => z.1 + (h / 2) • (z.2 : E)) ((1 / 2 : ℝ) • (z.2 : E)) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).div_const 2).smul_const (z.2 : E)).const_add z.1
  have w1 : HasDerivAt (fun h : ℝ => (h * c) • s (z.1 + (h / 2) • (z.2 : E))) (c • s z.1) 0 := by
    have a := (hasDerivAt_id (0 : ℝ)).mul_const c
    have b := ((hs.differentiable (by norm_num)) (z.1 + ((0 : ℝ) / 2) • (z.2 : E))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) y1
    refine (a.fun_smul b).congr_deriv ?_
    simp
  have u1 := Ut_deriv z.2 (c • s z.1) (by simp) w1
  have h2 : HasDerivAt (fun h : ℝ => (h / 2) • Ut ((h * c) • s (z.1 + (h / 2) • (z.2 : E))) z.2)
      ((1 / 2 : ℝ) • (z.2 : E)) 0 := by
    refine (((hasDerivAt_id (0 : ℝ)).div_const 2).fun_smul u1).congr_deriv ?_
    simp [Ut_dir, KK_zero]
  have d := (y1.fun_add h2).prodMk u1
  have hd : HasDerivAt (fun h : ℝ => G f (((z.1, (z.2 : E)), h), (h * c) • s (z.1 + (h / 2) • (z.2 : E))))
      (opA f (emb z) + opB c s f (emb z)) 0 := by
    have k := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by
      simpa [Ut_dir, KK_zero] using ((hf.differentiable (by norm_num)) (z.1, (z.2 : E))).hasFDerivAt) d
    refine k.congr_deriv ?_
    rw [opA, opB, emb, ← _root_.map_add, Prod.mk_add_mk]
    congr 2
    · module
    · rw [real_inner_smul_right]; module
  have k := hC (z.1, (z.2 : E)) h _ (by rw [Prod.norm_def, norm_dir]; exact max_le_max hz le_rfl)
    (by rwa [abs_of_nonneg h0]) hd
  rw [Fn_zero]
  simpa [G, Ut_dir, KK_zero, emb, abs_of_nonneg h0] using k

/-- **`prop:friction`(ii).** For `s ∈ C²`, `f ∈ C⁴` and `σ² h ≤ Γ`, uniformly on compact sets,
`F_σ f = f + h (𝒜 + ℬ) f + ½ σ² c² h² Δ_S f + O(h²)`. -/
theorem friction_ii {c : ℝ} (c0 : 0 ≤ c) {s : E → E} (hs : ContDiff ℝ 2 s) {f : E × E → ℝ} (hf : ContDiff ℝ 4 f)
    (R : ℝ) {Γ : ℝ} (Γ0 : 0 ≤ Γ) : ∃ C, 0 ≤ C ∧ ∀ (z : Phase E) (h σ : ℝ), ‖z.1‖ ≤ R → 0 ≤ h → h ≤ 1 → 0 ≤ σ →
      σ ^ 2 * h ≤ Γ → |Fn c s σ h f z - f (emb z) - h * (opA f (emb z) + opB c s f (emb z)) -
        1 / 2 * σ ^ 2 * c ^ 2 * h ^ 2 * lapS f z| ≤ C * h ^ 2 := by
  obtain ⟨C₁, C10, h1⟩ := averaged_i c0 hs.continuous hf R (√Γ)
  obtain ⟨C₂, C20, h2⟩ := L1_leading c0 hs.continuous (hf.of_le (by norm_num)) R
  obtain ⟨C₃, C30, h3⟩ := clean_first c hs (hf.of_le (by norm_num)) R
  refine ⟨C₁ * Γ ^ 2 + Γ * C₂ + C₃, by positivity, fun z h σ hz h0 hh σ0 hΓ => ?_⟩
  have sh : σ * h ≤ √Γ := by
    refine Real.le_sqrt_of_sq_le ?_
    calc (σ * h) ^ 2 = σ ^ 2 * h * h := by ring
      _ ≤ σ ^ 2 * h * 1 := by gcongr
      _ ≤ Γ := by rw [mul_one]; exact hΓ
  have k1 := h1 z h σ hz h0 hh σ0 sh
  have k2 := h2 z h hz h0 hh
  have k3 := h3 z h hz h0 hh
  have e : Fn c s σ h f z - f (emb z) - h * (opA f (emb z) + opB c s f (emb z)) -
      1 / 2 * σ ^ 2 * c ^ 2 * h ^ 2 * lapS f z =
      (Fn c s σ h f z - Fn c s 0 h f z - σ ^ 2 * L1 c s h f z) +
        σ ^ 2 * (L1 c s h f z - 1 / 2 * c ^ 2 * h ^ 2 * lapS f z) +
        (Fn c s 0 h f z - f (emb z) - h * (opA f (emb z) + opB c s f (emb z))) := by ring
  rw [e]
  refine (abs_add_le _ _).trans
    ((add_le_add ((abs_add_le _ _).trans (add_le_add k1 (?_ : _ ≤ σ ^ 2 * (C₂ * h ^ 3)))) k3).trans ?_)
  · rw [abs_mul, abs_of_nonneg (sq_nonneg σ)]; gcongr
  · have s2 : 0 ≤ σ ^ 2 * h := by positivity
    calc _ = C₁ * (σ ^ 2 * h) ^ 2 * h ^ 2 + σ ^ 2 * h * C₂ * h ^ 2 + C₃ * h ^ 2 := by ring
      _ ≤ C₁ * Γ ^ 2 * h ^ 2 + Γ * C₂ * h ^ 2 + C₃ * h ^ 2 := by gcongr
      _ = _ := by ring

end RTS.AvgFriction
