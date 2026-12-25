import RTS.Bias.AveragedStep.AveragedStepOnFunctions
import RTS.Bias.AveragedStep.TemperedLeadingOrder
import RTS.Dynamics.Flow.StepsToFlowRate
import RTS.Dynamics.Flow.FlowInvariance

/-!
# The adjoint of the averaged step (paper: `eq:onestep-G`, `thm:averaged`(ii)(iii), `lem:g4`)

* `dual_word`, `dual_dkd`: `∫ (E f(step)) ρ = ∫ f (dens ρ)` for every measurable `ρ` that is bounded over bounded sets of
  positions, of any sign. So `dens` is the adjoint of the averaged step with respect to `dx ⊗ Unif(S)`.
* `L1s`: the coefficient of `σ²` in the averaged density, `½ h² Δ_v G_ρ(z; h, 0)` in the notation of `eq:onestep-G`.
  `noise_L1`: `dens_σ ρ = dens_0 ρ + σ² L₁* ρ + O(σ⁴ h⁴)`, and `adjoint`: `∫ (L₁ f) ρ = ∫ f (L₁* ρ)`.

The leading terms of `L₁* ρ₀` are in `AvgG4`.
-/

open Real MeasureTheory ProbabilityTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal Nat ContDiff

namespace RTS.AvgAdjoint

open Sampler AvgKick AvgTaylor AvgGauss AvgExpand AvgRay AvgMean AvgKickMean AvgNoise AvgStep AvgWord AvgSource
open AvgTemper AvgLap AvgFourth AvgFriction ShadowThm FlowSteps FlowMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

local notation "nn" => (cod E : ℝ)

set_option quotPrecheck false in
local notation "μE" => (Measure.prod (volume : Measure E) (unif E))

/-! ### Duality for densities of any sign -/

/-- A bounded function that vanishes for `|x| > R` is integrable against a density that is bounded over bounded sets. -/
theorem int_dens [Nontrivial E] {ρ f : Phase E → ℝ} (hρ : Good ρ) (mf : Measurable f) {B R : ℝ} (bf : ∀ z, |f z| ≤ B)
    (fs : ∀ z : Phase E, R < ‖z.1‖ → f z = 0) : Integrable f ((μE).withDensity fun z => ENNReal.ofReal (ρ z)) := by
  obtain ⟨B', hB'⟩ := hρ.bdd R
  let K : Set (Phase E) := {z | ‖z.1‖ ≤ R}
  have mK : MeasurableSet K := measurableSet_le (by fun_prop) measurable_const
  have fK : (μE) K < ⊤ := by
    have : K = (Metric.closedBall (0 : E) R) ×ˢ univ := by ext z; simp [K]
    rw [this, Measure.prod_prod, measure_univ, mul_one]
    exact measure_closedBall_lt_top
  have fin : ((μE).withDensity fun z => ENNReal.ofReal (ρ z)) K < ⊤ := by
    rw [withDensity_apply _ mK]
    calc _ ≤ ∫⁻ _ in K, ENNReal.ofReal B' ∂(μE) :=
          setLIntegral_mono measurable_const fun z hz => ENNReal.ofReal_le_ofReal (hB' z hz)
      _ = ENNReal.ofReal B' * (μE) K := by rw [setLIntegral_const]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top fK
  have h1 : IntegrableOn f K ((μE).withDensity fun z => ENNReal.ofReal (ρ z)) :=
    Measure.integrableOn_of_bounded fin.ne mf.aestronglyMeasurable (.of_forall fun z => bf z)
  exact h1.integrable_of_forall_notMem_eq_zero fun z hz => fs z (not_le.mp hz)

/-- Duality from the law of the end point, for a nonnegative density. -/
theorem dual_good [Nontrivial E] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Φ : Phase E × Ω → Phase E} (mΦ : Measurable Φ) {ρ d : Phase E → ℝ} (hρ : Good ρ) (hd : Good d)
    (law : (((μE).withDensity fun z => ENNReal.ofReal (ρ z)).prod P).map Φ = (μE).withDensity fun z => ENNReal.ofReal (d z))
    {f : Phase E → ℝ} (mf : Measurable f) {B R : ℝ} (bf : ∀ z, |f z| ≤ B) (fs : ∀ z : Phase E, R < ‖z.1‖ → f z = 0) :
    Integrable (fun z => ρ z * ∫ o, f (Φ (z, o)) ∂P) (μE) ∧ Integrable (fun z => d z * f z) (μE) ∧
      ∫ z, ρ z * ∫ o, f (Φ (z, o)) ∂P ∂(μE) = ∫ z, d z * f z ∂(μE) := by
  have i1 := int_dens hd mf bf fs
  have i2 : Integrable (f ∘ Φ) (((μE).withDensity fun z => ENNReal.ofReal (ρ z)).prod P) := by
    rw [← integrable_map_measure mf.aestronglyMeasurable mΦ.aemeasurable, law]; exact i1
  have i3 := i2.integral_prod_left
  have wd : ∀ {r : Phase E → ℝ}, Good r → ∀ g : Phase E → ℝ,
      (Integrable g ((μE).withDensity fun z => ENNReal.ofReal (r z)) ↔ Integrable (fun z => r z * g z) (μE)) ∧
      ∫ z, g z ∂((μE).withDensity fun z => ENNReal.ofReal (r z)) = ∫ z, r z * g z ∂(μE) := fun {r} hr g => by
    have m := hr.meas.ennreal_ofReal
    have ft : ∀ᵐ z ∂(μE), ENNReal.ofReal (r z) < ⊤ := .of_forall fun z => ENNReal.ofReal_lt_top
    constructor
    · rw [integrable_withDensity_iff_integrable_smul' m ft]
      refine integrable_congr (.of_forall fun z => ?_)
      simp only [ENNReal.toReal_ofReal (hr.nonneg z), smul_eq_mul]
    · rw [integral_withDensity_eq_integral_toReal_smul m ft]
      refine integral_congr_ae (.of_forall fun z => ?_)
      simp only [ENNReal.toReal_ofReal (hr.nonneg z), smul_eq_mul]
  refine ⟨((wd hρ _).1).mp i3, ((wd hd _).1).mp i1, ?_⟩
  rw [← (wd hd f).2, ← law, integral_map mΦ.aemeasurable mf.aestronglyMeasurable]
  exact (wd hρ _).2.symm.trans (integral_prod (fun p => f (Φ p)) i2).symm

theorem Bd.pos {ρ : Phase E → ℝ} (h : Bd ρ) : Good fun z => max (ρ z) 0 where
  meas := h.meas.max measurable_const
  nonneg z := le_max_right _ _
  bdd R := by
    obtain ⟨B, hB⟩ := h.bdd R
    exact ⟨|B|, fun z hz => max_le ((le_abs_self _).trans ((hB z hz).trans (le_abs_self B))) (abs_nonneg B)⟩

theorem Good.bd {ρ : Phase E → ℝ} (h : Good ρ) : Bd ρ where
  meas := h.meas
  bdd R := by
    obtain ⟨B, hB⟩ := h.bdd R
    exact ⟨B, fun z hz => by rw [abs_of_nonneg (h.nonneg z)]; exact hB z hz⟩

/-- Duality from the law of the end point, for a density of any sign. -/
theorem dual [Nontrivial E] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Φ : Phase E × Ω → Phase E} (mΦ : Measurable Φ) (c σ : ℝ) {s : E → E} (hs : Continuous s) (l : List (Sub × ℝ))
    (law : ∀ ρ : Phase E → ℝ, Good ρ → (((μE).withDensity fun z => ENNReal.ofReal (ρ z)).prod P).map Φ =
      (μE).withDensity fun z => ENNReal.ofReal (dens c σ s l ρ z)) {ρ : Phase E → ℝ} (hρ : Bd ρ)
    {f : Phase E → ℝ} (mf : Measurable f) {B R : ℝ} (bf : ∀ z, |f z| ≤ B) (fs : ∀ z : Phase E, R < ‖z.1‖ → f z = 0) :
    Integrable (fun z => ρ z * ∫ o, f (Φ (z, o)) ∂P) (μE) ∧ Integrable (fun z => dens c σ s l ρ z * f z) (μE) ∧
      ∫ z, ρ z * ∫ o, f (Φ (z, o)) ∂P ∂(μE) = ∫ z, dens c σ s l ρ z * f z ∂(μE) := by
  have hn : Bd fun z => -ρ z := ⟨hρ.meas.neg, fun R => by
    obtain ⟨B, hB⟩ := hρ.bdd R; exact ⟨B, fun z hz => by rw [abs_neg]; exact hB z hz⟩⟩
  have g1 := Bd.pos hρ
  have g2 := Bd.pos hn
  obtain ⟨a1, b1, e1⟩ := dual_good mΦ g1 (good_dens c σ hs l g1) (law _ g1) mf bf fs
  obtain ⟨a2, b2, e2⟩ := dual_good mΦ g2 (good_dens c σ hs l g2) (law _ g2) mf bf fs
  have sp : ∀ z, ρ z = max (ρ z) 0 + -1 * max (-ρ z) 0 := fun z => by
    rcases le_total 0 (ρ z) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have ds : dens c σ s l ρ = fun z => dens c σ s l (fun z => max (ρ z) 0) z + -1 * dens c σ s l (fun z => max (-ρ z) 0) z := by
    rw [← dens_lin c σ hs (-1) l (Good.bd g1) (Good.bd g2)]
    congr 1; funext z; exact sp z
  have u1 : (fun z => ρ z * ∫ o, f (Φ (z, o)) ∂P) = fun z => max (ρ z) 0 * (∫ o, f (Φ (z, o)) ∂P) -
      max (-ρ z) 0 * ∫ o, f (Φ (z, o)) ∂P := by
    funext z; conv_lhs => rw [sp z]
    ring
  have u2 : (fun z => dens c σ s l ρ z * f z) = fun z => dens c σ s l (fun z => max (ρ z) 0) z * f z -
      dens c σ s l (fun z => max (-ρ z) 0) z * f z := by
    funext z; rw [congrFun ds z]; ring
  refine ⟨by rw [u1]; exact a1.sub a2, by rw [u2]; exact b1.sub b2, ?_⟩
  rw [u1, u2, integral_sub a1 a2, integral_sub b1 b2, e1, e2]

/-- **`dens` is the adjoint of the averaged word** with respect to `dx ⊗ Unif(S)`, on densities of any sign. -/
theorem dual_word [Nontrivial E] (c σ : ℝ) {s : E → E} (hs : Continuous s) (l : List (Sub × ℝ)) {ρ : Phase E → ℝ}
    (hρ : Bd ρ) {f : Phase E → ℝ} (mf : Measurable f) {B R : ℝ} (bf : ∀ z, |f z| ≤ B)
    (fs : ∀ z : Phase E, R < ‖z.1‖ → f z = 0) :
    ∫ z, ρ z * ∫ o, f (run (nf c σ s) (wrd l o) z) ∂(Measure.pi fun _ : Fin l.length => stdGaussian E) ∂(μE) =
      ∫ z, dens c σ s l ρ z * f z ∂(μE) :=
  (dual (Φ := fun p : Phase E × (Fin l.length → E) => run (nf c σ s) (wrd l p.2) p.1)
    (measurable_wrd (measurable_nf c σ hs.measurable) l) c σ hs l (fun ρ h => word_law c σ hs l h) hρ mf bf fs).2.2

theorem measurable_dkd (c σ h : ℝ) {s : E → E} (hs : Continuous s) : Measurable fun p : Phase E × E =>
    run (fun (ζ : E) x => c • (s x + σ • ζ)) ((DKD h).map fun m => (m, p.2)) p.1 := by
  have hg := measurable_nf c σ hs.measurable
  have b1 := (measurable_actz hg (.drift (h / 2)) 1).comp (measurable_id : Measurable (id : Phase E × E → Phase E × E))
  have b2 := (measurable_actz hg (.kick h) 1).comp (b1.prodMk measurable_snd)
  have b3 := (measurable_actz hg (.drift (h / 2)) 1).comp (b2.prodMk measurable_snd)
  convert b3 using 1
  funext p
  simp [DKD, run, act, nf]

/-- `dens` is the adjoint of the averaged DKD step. -/
theorem dual_dkd [Nontrivial E] (c σ h : ℝ) {s : E → E} (hs : Continuous s) {ρ : Phase E → ℝ}
    (hρ : Bd ρ) {f : Phase E → ℝ} (mf : Measurable f) {B R : ℝ} (bf : ∀ z, |f z| ≤ B)
    (fs : ∀ z : Phase E, R < ‖z.1‖ → f z = 0) :
    Integrable (fun z => ρ z * ∫ ζ, f (run (fun (ζ : E) x => c • (s x + σ • ζ)) ((DKD h).map fun m => (m, ζ)) z)
      ∂stdGaussian E) (μE) ∧ Integrable (fun z => dens c σ s (dkd h) ρ z * f z) (μE) ∧
    ∫ z, ρ z * ∫ ζ, f (run (fun (ζ : E) x => c • (s x + σ • ζ)) ((DKD h).map fun m => (m, ζ)) z) ∂stdGaussian E ∂(μE) =
      ∫ z, dens c σ s (dkd h) ρ z * f z ∂(μE) :=
  dual (Φ := fun p : Phase E × E => run (fun (ζ : E) x => c • (s x + σ • ζ)) ((DKD h).map fun m => (m, p.2)) p.1)
    (measurable_dkd c σ h hs) c σ hs (dkd h) (fun ρ hr => dkd_law c σ h hs hr) hρ mf bf fs

/-! ### The coefficient of `σ²` -/

/-- `G_ρ(z; h, v)` of `eq:onestep-G`: the density `F` at the start point times the Jacobian, for the kick field
`c (s + v / h)` at the midpoint `y = x - (h/2) u`. -/
noncomputable def Gr (c : ℝ) (s : E → E) (h : ℝ) (F : E × E → ℝ) (z : Phase E) (v : E) : ℝ :=
  F (z.1 - (h / 2) • (z.2 : E) - (h / 2) • (KK (-((h * c) • s (z.1 - (h / 2) • (z.2 : E)) + c • v)) z.2 : E),
    (KK (-((h * c) • s (z.1 - (h / 2) • (z.2 : E)) + c • v)) z.2 : E)) *
      jac (-((h * c) • s (z.1 - (h / 2) • (z.2 : E)) + c • v)) z.2

/-- `L₁* ρ = ½ h² Δ_v G_ρ(z; h, 0)`. -/
noncomputable def L1s (c : ℝ) (s : E → E) (h : ℝ) (F : E × E → ℝ) (z : Phase E) : ℝ :=
  1 / 2 * h ^ 2 * lap (fun v => Gr c s h F z v) 0

/-- `G_ρ` as a smooth function of all variables, with the kick vector in the last one. -/
noncomputable def Gs (F : E × E → ℝ) (q : ((E × E) × ℝ) × E) : ℝ :=
  F (q.1.1.1 - (q.1.2 / 2) • q.1.1.2 - (q.1.2 / 2) • Ut q.2 q.1.1.2, Ut q.2 q.1.1.2) * Jt q.2 q.1.1.2

omit [MeasurableSpace E] [BorelSpace E] in
theorem cd_Gs {k : WithTop ℕ∞} {F : E × E → ℝ} (hF : ContDiff ℝ k F) : ContDiff ℝ k (Gs F) := by
  have u : ContDiff ℝ k fun q : ((E × E) × ℝ) × E => q.1.1.2 := contDiff_fst.fst.snd
  have x : ContDiff ℝ k fun q : ((E × E) × ℝ) × E => q.1.1.1 := contDiff_fst.fst.fst
  have h : ContDiff ℝ k fun q : ((E × E) × ℝ) × E => q.1.2 / 2 := contDiff_fst.snd.div_const 2
  have U : ContDiff ℝ k fun q : ((E × E) × ℝ) × E => Ut q.2 q.1.1.2 := cd_Ut contDiff_snd u
  exact (comp2 (F := fun a b => F (a, b)) hF ((x.sub (h.smul u)).sub (h.smul U)) U).mul (cd_Jt contDiff_snd u)

omit [MeasurableSpace E] [BorelSpace E] in
theorem Gr_eq (c : ℝ) (s : E → E) (h : ℝ) (F : E × E → ℝ) (z : Phase E) (v : E) : Gr c s h F z v =
    Gs F (((z.1, (z.2 : E)), h), -(h * c) • s (z.1 - (h / 2) • (z.2 : E)) + (-c) • v) := by
  have e : -((h * c) • s (z.1 - (h / 2) • (z.2 : E)) + c • v) =
      -(h * c) • s (z.1 - (h / 2) • (z.2 : E)) + (-c) • v := by module
  rw [Gr, e, Gs, Ut_dir, Jt_dir]

omit [MeasurableSpace E] [BorelSpace E] in
theorem L1s_eq (c : ℝ) (s : E → E) (h : ℝ) {F : E × E → ℝ} (hF : ContDiff ℝ 2 F) (z : Phase E) :
    L1s c s h F z = 1 / 2 * ((h * c) ^ 2 * lap (fun w => Gs F (((z.1, (z.2 : E)), h), w))
      (-(h * c) • s (z.1 - (h / 2) • (z.2 : E)))) := by
  have g2 : ContDiff ℝ 2 fun w => Gs F (((z.1, (z.2 : E)), h), w) := (cd_Gs hF).comp (contDiff_const.prodMk contDiff_id)
  have e : (fun v => Gr c s h F z v) = fun v => Gs F (((z.1, (z.2 : E)), h),
      -(h * c) • s (z.1 - (h / 2) • (z.2 : E)) + (-c) • v) := funext fun v => Gr_eq c s h F z v
  rw [L1s, e, lap_scale (g := fun w => Gs F (((z.1, (z.2 : E)), h), w)) g2]
  ring

theorem dens_mean (c σ h : ℝ) (s : E → E) (F : E × E → ℝ) (z : Phase E) :
    dens c σ s (dkd h) (fun z => F (emb z)) z = ∫ ζ, Gs F (((z.1, (z.2 : E)), h),
      -(h * c) • s (z.1 - (h / 2) • (z.2 : E)) + (h * c * σ) • ζ) ∂stdGaussian E := by
  rw [dens_dkd, mkD, mul_one]
  refine integral_congr_ae (.of_forall fun ζ => ?_)
  simp only [Gs, Ut_dir, Jt_dir, emb]

/-- **`eq:onestep-G`**: the averaged density is the Gaussian mean of `G_ρ(z; h, h σ ζ)`. -/
theorem onestep_G (c σ h : ℝ) (s : E → E) (F : E × E → ℝ) (z : Phase E) :
    dens c σ s (dkd h) (fun z => F (emb z)) z = ∫ ζ, Gr c s h F z ((h * σ) • ζ) ∂stdGaussian E := by
  rw [dens_mean, ← AvgGauss.integral_neg]
  refine integral_congr_ae (.of_forall fun ζ => ?_)
  simp only [Gr_eq]
  congr 2
  module

omit [MeasurableSpace E] [BorelSpace E] in
theorem bdd_Gs {F : E × E → ℝ} (hF : Continuous F) (R : ℝ) : ∃ A, 0 ≤ A ∧ ∀ (x : E) (u : Dir E) (h : ℝ) (w : E),
    ‖x‖ ≤ R → |h| ≤ 1 → |Gs F (((x, (u : E)), h), w)| ≤ A * exp (nn * ‖w‖) := by
  obtain ⟨A, hA⟩ := (isCompact_closedBall (0 : E × E) (max (R + 1) 1)).exists_bound_of_continuousOn hF.continuousOn
  refine ⟨|A|, abs_nonneg A, fun x u h w hx hh => ?_⟩
  have h2 : ∀ v : Dir E, ‖(h / 2) • (v : E)‖ ≤ 1 / 2 := fun v => by
    rw [norm_smul, norm_dir, mul_one, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  rw [Gs, abs_mul]
  refine mul_le_mul ((hA _ ?_).trans (le_abs_self A)) ?_ (abs_nonneg _) (abs_nonneg A)
  · simp only [Ut_dir, mem_closedBall_zero_iff, Prod.norm_def, norm_dir]
    refine max_le_max ?_ le_rfl
    calc _ ≤ ‖x‖ + ‖(h / 2) • (u : E)‖ + ‖(h / 2) • (KK w u : E)‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ R + 1 / 2 + 1 / 2 := by gcongr <;> exact h2 _
      _ = _ := by ring
  · simp only [Jt_dir]; rw [abs_of_pos (jac_pos _ _)]; exact jac_le w u

/-- **The averaged density to second order in `σ`**: `dens_σ ρ = dens_0 ρ + σ² L₁* ρ + O((σ h)⁴)` for `ρ ∈ C⁴`. -/
theorem noise_L1 {c : ℝ} (c0 : 0 ≤ c) {s : E → E} (hs : Continuous s) {F : E × E → ℝ} (hF : ContDiff ℝ 4 F) (R T : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ (z : Phase E) (h σ : ℝ), ‖z.1‖ ≤ R → 0 ≤ h → h ≤ 1 → 0 ≤ σ → σ * h ≤ T →
      |dens c σ s (dkd h) (fun z => F (emb z)) z - dens c 0 s (dkd h) (fun z => F (emb z)) z - σ ^ 2 * L1s c s h F z| ≤
        C * (σ * h) ^ 4 := by
  obtain ⟨S, S0, hS⟩ := bdd_field hs (R + 1)
  obtain ⟨A, A0, hA⟩ := bdd_Gs hF.continuous R
  obtain ⟨C, C0, hC⟩ := mean_four (G := Gs F) (cd_Gs hF)
    (S := {p : (E × E) × ℝ | ‖p.1.1‖ ≤ R ∧ ‖p.1.2‖ = 1 ∧ |p.2| ≤ 1}) (RS := max (max R 1) 1) (fun p hp => by
      rw [Prod.norm_def, Prod.norm_def]
      exact max_le_max (max_le_max hp.1 hp.2.1.le) hp.2.2) A0 (Nat.cast_nonneg (cod E)) (fun p hp w => by
      obtain ⟨⟨x, v⟩, h⟩ := p
      exact hA x ⟨v, by simpa using hp.2.1⟩ h w hp.1 hp.2.2) (c * S) (c * T)
  refine ⟨C * c ^ 4, by positivity, fun z h σ hz h0 h1 σ0 σT => ?_⟩
  have hy : ‖z.1 - (h / 2) • (z.2 : E)‖ ≤ R + 1 := by
    refine (norm_sub_le _ _).trans (add_le_add hz ?_)
    rw [norm_smul, norm_dir, mul_one, Real.norm_eq_abs, abs_of_nonneg (by positivity)]; linarith
  have hW : ‖-(h * c) • s (z.1 - (h / 2) • (z.2 : E))‖ ≤ c * S := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
    calc _ ≤ 1 * c * S := by gcongr; exact hS _ hy
      _ = _ := by ring
  have k := hC ((z.1, (z.2 : E)), h) ⟨hz, norm_dir z.2, by rwa [abs_of_nonneg h0]⟩ _ (h * c * σ) hW (by positivity) (by
    calc h * c * σ = c * (σ * h) := by ring
      _ ≤ _ := by gcongr)
  have e0 : dens c 0 s (dkd h) (fun z => F (emb z)) z = Gs F (((z.1, (z.2 : E)), h),
      -(h * c) • s (z.1 - (h / 2) • (z.2 : E))) := by rw [dens_mean]; simp
  rw [dens_mean, e0, L1s_eq c s h (hF.of_le (by norm_num))]
  refine le_trans (le_of_eq ?_) (k.trans (le_of_eq (by ring)))
  congr 1; ring

/-! ### `L₁*` is the adjoint of `L₁` -/

omit [MeasurableSpace E] [BorelSpace E] in
theorem cont_lap {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {G : P × E → ℝ} (hG : ContDiff ℝ 2 G) :
    Continuous fun q : P × E => lap (fun w => G (q.1, w)) q.2 := by
  have e : (fun q : P × E => lap (fun w => G (q.1, w)) q.2) =
      fun q => ∑ i, iteratedFDeriv ℝ 2 G q fun _ => ((0 : P), stdOrthonormalBasis ℝ E i) := by
    funext q; exact lap_eq hG q.1 q.2
  rw [e]
  refine continuous_finsetSum _ fun i _ => ?_
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => P × E) ℝ
    fun _ => ((0 : P), stdOrthonormalBasis ℝ E i)).continuous.comp (hG.continuous_iteratedFDeriv le_rfl)

omit [MeasurableSpace E] [BorelSpace E] in
theorem cont_L1 (c : ℝ) {s : E → E} (hs : Continuous s) (h : ℝ) {f : E × E → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous fun z : Phase E => L1 c s h f z := by
  have h1 : Continuous fun p : E × E => ((p, h), (h * c) • s (p.1 + (h / 2) • p.2)) := by fun_prop
  have h2 := ((cont_lap (cd_G hf)).comp h1).comp (isometry_emb (E := E)).continuous
  have h3 := (h2.const_mul ((h * c) ^ 2)).const_mul (1 / 2)
  exact h3.congr fun z => (L1_eq c s h hf z).symm

omit [MeasurableSpace E] [BorelSpace E] in
theorem cont_L1s (c : ℝ) {s : E → E} (hs : Continuous s) (h : ℝ) {F : E × E → ℝ} (hF : ContDiff ℝ 2 F) :
    Continuous fun z : Phase E => L1s c s h F z := by
  have h1 : Continuous fun p : E × E => ((p, h), -(h * c) • s (p.1 - (h / 2) • p.2)) := by fun_prop
  have h2 := ((cont_lap (cd_Gs hF)).comp h1).comp (isometry_emb (E := E)).continuous
  have h3 := (h2.const_mul ((h * c) ^ 2)).const_mul (1 / 2)
  exact h3.congr fun z => (L1s_eq c s h hF z).symm

theorem int_cpt [Nontrivial E] {g : Phase E → ℝ} (cg : Continuous g) {R : ℝ} (h : ∀ z : Phase E, R < ‖z.1‖ → g z = 0) :
    Integrable g (μE) := by
  have hK : IsCompact ((Metric.closedBall (0 : E) R) ×ˢ (univ : Set (Dir E))) := (isCompact_closedBall _ _).prod isCompact_univ
  refine cg.integrable_of_hasCompactSupport (HasCompactSupport.intro hK fun z hz => h z ?_)
  by_contra hh
  exact hz ⟨by simpa using not_lt.mp hh, mem_univ _⟩

theorem near_int [Nontrivial E] {a A : Phase E → ℝ} (ia : Integrable a (μE)) (iA : Integrable A (μE)) {M R : ℝ}
    (h : ∀ z : Phase E, ‖z.1‖ ≤ R → |a z - A z| ≤ M) (h' : ∀ z : Phase E, R < ‖z.1‖ → a z = A z) :
    |∫ z, a z ∂(μE) - ∫ z, A z ∂(μE)| ≤ M * (μE).real {z : Phase E | ‖z.1‖ ≤ R} := by
  have mK : MeasurableSet {z : Phase E | ‖z.1‖ ≤ R} := measurableSet_le (by fun_prop) measurable_const
  have fK : (μE) {z : Phase E | ‖z.1‖ ≤ R} < ⊤ := by
    have : {z : Phase E | ‖z.1‖ ≤ R} = (Metric.closedBall (0 : E) R) ×ˢ univ := by ext z; simp
    rw [this, Measure.prod_prod, measure_univ, mul_one]
    exact measure_closedBall_lt_top
  have e : ∫ z, (a z - A z) ∂(μE) = ∫ z in {z : Phase E | ‖z.1‖ ≤ R}, (a z - A z) ∂(μE) :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => sub_eq_zero.mpr (h' z (not_le.mp hz))).symm
  rw [← integral_sub ia iA, e, ← Real.norm_eq_abs]
  exact norm_setIntegral_le_of_norm_le_const fK fun z hz => by rw [Real.norm_eq_abs]; exact h z hz

/-- **`L₁*` is the adjoint of `L₁`** with respect to `dx ⊗ Unif(S)`: `∫ F (L₁ f) = ∫ (L₁* F) f` for `F ∈ C⁴` and
`f ∈ C⁴` with bounded support in `x`. -/
theorem adjoint [Nontrivial E] {c : ℝ} (c0 : 0 ≤ c) {s : E → E} (hs : Continuous s) {f F : E × E → ℝ}
    (hf : ContDiff ℝ 4 f) {R : ℝ} (fs : ∀ p : E × E, R < ‖p.1‖ → ‖p.2‖ = 1 → f p = 0) (hF : ContDiff ℝ 4 F)
    {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    ∫ z : Phase E, F (emb z) * L1 c s h f z ∂(μE) = ∫ z : Phase E, L1s c s h F z * f (emb z) ∂(μE) := by
  have ce : Continuous (emb : Phase E → E × E) := (isometry_emb (E := E)).continuous
  have cf : Continuous fun z : Phase E => f (emb z) := hf.continuous.comp ce
  have cF : Continuous fun z : Phase E => F (emb z) := hF.continuous.comp ce
  have fz : ∀ z : Phase E, R < ‖z.1‖ → f (emb z) = 0 := fun z hz => fs _ hz (norm_dir z.2)
  -- bounds on compact sets
  have bd : ∀ {g : Phase E → ℝ}, Continuous g → ∀ R' : ℝ, ∃ B, 0 ≤ B ∧ ∀ z : Phase E, ‖z.1‖ ≤ R' → |g z| ≤ B := by
    intro g cg R'
    obtain ⟨B, hB⟩ := ((isCompact_closedBall (0 : E) R').prod
      (isCompact_univ : IsCompact (univ : Set (Dir E)))).exists_bound_of_continuousOn cg.continuousOn
    exact ⟨|B|, abs_nonneg B, fun z hz => (hB z ⟨by simpa using hz, mem_univ _⟩).trans (le_abs_self B)⟩
  obtain ⟨Bf, Bf0, hBf⟩ := bd cf R
  have bf : ∀ z : Phase E, |f (emb z)| ≤ Bf := fun z => by
    rcases le_or_gt ‖z.1‖ R with hz | hz
    · exact hBf z hz
    · rw [fz z hz, abs_zero]; exact Bf0
  obtain ⟨BF, BF0, hBF⟩ := bd cF (R + 1)
  -- the step moves positions by at most `h`
  have far : ∀ (z : Phase E) (ξ : E), R + 1 < ‖z.1‖ →
      f (emb (run (fun (ξ : E) x => c • (s x + ξ)) ((DKD h).map fun m => (m, ξ)) z)) = 0 := fun z ξ hz => by
    refine fz _ ?_
    simp only [DKD, List.map, run, act]
    have h2 : ∀ v : Dir E, ‖(h / 2) • (v : E)‖ ≤ 1 / 2 := fun v => by
      rw [norm_smul, norm_dir, mul_one, Real.norm_eq_abs, abs_of_nonneg (by positivity)]; linarith
    set v := KK (h • c • (s (z.1 + (h / 2) • (z.2 : E)) + ξ)) z.2
    have e : z.1 = z.1 + (h / 2) • (z.2 : E) + (h / 2) • (v : E) - ((h / 2) • (z.2 : E) + (h / 2) • (v : E)) := by abel
    have t : ‖z.1‖ ≤ ‖z.1 + (h / 2) • (z.2 : E) + (h / 2) • (v : E)‖ + (1 / 2 + 1 / 2) := by
      conv_lhs => rw [e]
      exact (norm_sub_le _ _).trans (add_le_add le_rfl ((norm_add_le _ _).trans (add_le_add (h2 _) (h2 _))))
    linarith
  have Lz : ∀ z : Phase E, R + 1 < ‖z.1‖ → L1 c s h f z = 0 := fun z hz => by
    rw [L1, show (fun ξ => f (emb (run (fun (ξ : E) x => c • (s x + ξ)) ((DKD h).map fun m => (m, ξ)) z))) = fun _ => 0 from
      funext fun ξ => far z ξ hz]
    simp [lap]
  have Fz : ∀ (σ : ℝ) (z : Phase E), R + 1 < ‖z.1‖ → Fn c s σ h f z = 0 := fun σ z hz => by
    have e : ∀ ζ : E, f (emb (run (fun (ζ : E) x => c • (s x + σ • ζ)) ((DKD h).map fun m => (m, ζ)) z)) = 0 :=
      fun ζ => far z (σ • ζ) hz
    rw [Fn]; simp only [e, integral_zero]
  have iA : Integrable (fun z : Phase E => F (emb z) * L1 c s h f z) (μE) :=
    int_cpt (cF.mul (cont_L1 c hs h (hf.of_le (by norm_num)))) (R := R + 1) fun z hz => by
      rw [Lz z hz, mul_zero]
  have iB : Integrable (fun z : Phase E => L1s c s h F z * f (emb z)) (μE) :=
    int_cpt ((cont_L1s c hs h (hF.of_le (by norm_num))).mul cf) (R := R) fun z hz => by
      rw [fz z hz, mul_zero]
  have bF : Bd fun z : Phase E => F (emb z) := ⟨cF.measurable, fun R' => by
    obtain ⟨B, -, hB⟩ := bd cF R'; exact ⟨B, hB⟩⟩
  obtain ⟨C₁, C10, k1⟩ := averaged_i c0 hs hf (R + 1) 1
  obtain ⟨C₂, C20, k2⟩ := noise_L1 c0 hs hF R 1
  set A := ∫ z : Phase E, F (emb z) * L1 c s h f z ∂(μE) with hA
  set B := ∫ z : Phase E, L1s c s h F z * f (emb z) ∂(μE) with hB
  set V₁ := (μE).real {z : Phase E | ‖z.1‖ ≤ R + 1}
  set V₂ := (μE).real {z : Phase E | ‖z.1‖ ≤ R}
  have V10 : 0 ≤ V₁ := measureReal_nonneg
  have V20 : 0 ≤ V₂ := measureReal_nonneg
  set M := BF * C₁ * V₁ + C₂ * Bf * V₂ with hM
  have M0 : 0 ≤ M := by positivity
  have key : ∀ σ : ℝ, 0 < σ → σ ≤ 1 → |A - B| ≤ σ ^ 2 * M := fun σ σ0 σ1 => by
    obtain ⟨a1', b1, e1⟩ := dual_dkd c σ h hs bF cf.measurable bf fz
    obtain ⟨a2', b2, e2⟩ := dual_dkd c 0 h hs bF cf.measurable bf fz
    have a1 : Integrable (fun z : Phase E => F (emb z) * Fn c s σ h f z) (μE) := a1'
    have a2 : Integrable (fun z : Phase E => F (emb z) * Fn c s 0 h f z) (μE) := a2'
    have sh : (σ * h) ^ 4 ≤ σ ^ 4 := by
      have : σ * h ≤ σ := mul_le_of_le_one_right σ0.le h1
      gcongr
    have sT : σ * h ≤ 1 := by nlinarith
    have n1 := near_int (a := fun z : Phase E => F (emb z) * Fn c s σ h f z - F (emb z) * Fn c s 0 h f z)
      (A := fun z => σ ^ 2 * (F (emb z) * L1 c s h f z)) (M := BF * (C₁ * σ ^ 4)) (R := R + 1) (a1.sub a2)
      (iA.const_mul _) (fun z hz => by
        have := k1 z h σ hz h0 h1 σ0.le sT
        rw [show F (emb z) * Fn c s σ h f z - F (emb z) * Fn c s 0 h f z - σ ^ 2 * (F (emb z) * L1 c s h f z) =
          F (emb z) * (Fn c s σ h f z - Fn c s 0 h f z - σ ^ 2 * L1 c s h f z) by ring, abs_mul]
        exact mul_le_mul (hBF z hz) (this.trans (by gcongr)) (abs_nonneg _) BF0) (fun z hz => by
        simp only [Fz _ z hz, Lz z hz]; ring)
    have n2 := near_int (a := fun z : Phase E => dens c σ s (dkd h) (fun z => F (emb z)) z * f (emb z) -
        dens c 0 s (dkd h) (fun z => F (emb z)) z * f (emb z))
      (A := fun z => σ ^ 2 * (L1s c s h F z * f (emb z))) (M := C₂ * σ ^ 4 * Bf) (R := R) (b1.sub b2)
      (iB.const_mul _) (fun z hz => by
        have := k2 z h σ hz h0 h1 σ0.le sT
        rw [show dens c σ s (dkd h) (fun z => F (emb z)) z * f (emb z) - dens c 0 s (dkd h) (fun z => F (emb z)) z * f (emb z) -
          σ ^ 2 * (L1s c s h F z * f (emb z)) = (dens c σ s (dkd h) (fun z => F (emb z)) z -
            dens c 0 s (dkd h) (fun z => F (emb z)) z - σ ^ 2 * L1s c s h F z) * f (emb z) by ring, abs_mul]
        exact mul_le_mul (this.trans (by gcongr)) (bf z) (abs_nonneg _) (by positivity)) (fun z hz => by
        simp only [fz z hz]; ring)
    rw [integral_sub a1 a2, integral_const_mul] at n1
    rw [integral_sub b1 b2, integral_const_mul] at n2
    have e1' : ∫ z : Phase E, F (emb z) * Fn c s σ h f z ∂(μE) =
      ∫ z, dens c σ s (dkd h) (fun z => F (emb z)) z * f (emb z) ∂(μE) := e1
    have e2' : ∫ z : Phase E, F (emb z) * Fn c s 0 h f z ∂(μE) =
      ∫ z, dens c 0 s (dkd h) (fun z => F (emb z)) z * f (emb z) ∂(μE) := e2
    rw [e1', e2'] at n1
    set D := ∫ z, dens c σ s (dkd h) (fun z => F (emb z)) z * f (emb z) ∂(μE) -
      ∫ z, dens c 0 s (dkd h) (fun z => F (emb z)) z * f (emb z) ∂(μE)
    have s2 : 0 < σ ^ 2 := by positivity
    have m : σ ^ 2 * |A - B| ≤ σ ^ 2 * (σ ^ 2 * M) := by
      calc σ ^ 2 * |A - B| = |(D - σ ^ 2 * B) - (D - σ ^ 2 * A)| := by
            rw [show (D - σ ^ 2 * B) - (D - σ ^ 2 * A) = σ ^ 2 * (A - B) by ring, abs_mul, abs_of_pos s2]
        _ ≤ C₂ * σ ^ 4 * Bf * V₂ + BF * (C₁ * σ ^ 4) * V₁ := (abs_sub _ _).trans (add_le_add n2 n1)
        _ = _ := by rw [hM]; ring
    exact le_of_mul_le_mul_left m s2
  by_contra hne
  have δ0 : 0 < |A - B| := abs_pos.mpr (sub_ne_zero.mpr hne)
  set δ := |A - B|
  have q0 : 0 < δ / (M + δ) := by positivity
  have q1 : δ / (M + δ) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have := key (√(δ / (M + δ))) (sqrt_pos.mpr q0) (Real.sqrt_le_one.mpr q1)
  rw [Real.sq_sqrt q0.le, div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at this
  nlinarith

end RTS.AvgAdjoint
