import RTS.Langevin.GeneralTargets.PartialRefreshRayTracer
import RTS.Langevin.GeneralTargets.RayTracerFollowsLangevin
/-!
# The ray tracer with partial refreshes follows the Langevin equation (paper: `thm:langevin-general`)

`W₁` and `W₂` are independent Brownian motions (`BM2`). The kick of the step `n` uses the scaled increment of `W₁` as the normal vector of the score noise, and
the refresh of the step `n` uses the scaled increment of `W₂`. The friction is `γ`, the share `c₁²` of it comes from the noise of the score and
the share `c₂² = 1 - c₁²` from the refresh. The Langevin equation is driven by `W = c₁ W₁ + c₂ W₂`, which is a Brownian motion (`BM2.comb`), so all
theorems about the equation with one Brownian motion apply to it (`GelOde.sol_unique`, `GelStat.lang_law`, `GelIndep.copies_sol`,
`GelStat.equi_copies`).

* `langevin`: the ray tracer with refreshes differs from the solution by `C κ (1/D + h²)` in the mean square per coordinate.
* `exists_langevin`: the objects of this theorem exist for every target with a Lipschitz score, and `split` gives `c₁` and `c₂` for two given frictions.
* `rayP_zero`: without refresh the chain is the ray tracer of `GelLang.langevin`.
-/
open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal

namespace RTS.GelPrLang
open Sampler GelScore GelRef GelRay GelRun GelOde GelBm GelErr GelMean GelLang NearFlow
open GelMain (start_meas)
open GelPrRay (rayP refP rayP_meas refP_meas comb_pres)
open GelPrRun (csb)
open GelPrOne (c2)
open CostSequential (draws)
open GrowRuns (run)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {s : E → E} {U : E → ℝ} {M γ h c₁ c₂ : ℝ}

local notation "dd" => (Module.finrank ℝ E : ℝ)

/-- **The two shares of the friction.** -/
theorem split {a b : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) :
    ∃ c₁ c₂ : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ c₁ ^ 2 + c₂ ^ 2 = 1 ∧ c₁ ^ 2 * (a + b) = a ∧ c₂ ^ 2 * (a + b) = b := by
  rcases (add_nonneg a0 b0).eq_or_lt with z | p
  · exact ⟨1, 0, zero_le_one, le_rfl, by norm_num, by linarith, by linarith⟩
  · refine ⟨√(a / (a + b)), √(b / (a + b)), sqrt_nonneg _, sqrt_nonneg _, ?_, ?_, ?_⟩ <;>
      simp only [sq_sqrt (div_nonneg a0 p.le), sq_sqrt (div_nonneg b0 p.le)] <;> field_simp

/-- The size `ν` of the refresh in the form of the paper, `ν² = 2 γ_r h / D`. -/
theorem nu_eq (c0 : 0 ≤ c₂) (D : ℝ) (D0 : 0 ≤ D) : c₂ * (√(2 * γ * h) / √D) = √(2 * (c₂ ^ 2 * γ) * h / D) := by
  rw [← sqrt_div' _ D0, show 2 * (c₂ ^ 2 * γ) * h / D = c₂ ^ 2 * (2 * γ * h / D) by ring, sqrt_mul (sq_nonneg _), sqrt_sq c0]

/-- Without refresh the chain is the ray tracer. -/
theorem rayP_zero (z : Phase E) (ω : E × E) (σ : ℝ) : rayP s h σ 0 z ω = ray s h σ z ω.1 := by
  have n1 := norm_dir (ray s h σ z ω.1).2
  have n0 : ((ray s h σ z ω.1).2 : E) ≠ 0 := by intro e; rw [e, norm_zero] at n1; exact zero_ne_one n1
  refine Prod.ext rfl (Subtype.ext ?_)
  change ((NoisyStep.nrm (ray s h σ z ω.1).2 (((ray s h σ z ω.1).2 : E) + (0 : ℝ) • ω.2) : Dir E) : E) = ((ray s h σ z ω.1).2 : E)
  rw [zero_smul, add_zero, NoisyStep.nrm_coe n0, n1, inv_one, one_smul]

/-- The pair of the scaled increments of two paths. -/
noncomputable def nz2 (h : ℝ) (w₁ w₂ : ℝ → E) (m : ℕ) : E × E := (nz h w₁ m, nz h w₂ m)

theorem nz_comb (w₁ w₂ : ℝ → E) : (fun m => c₁ • (nz2 h w₁ w₂ m).1 + c₂ • (nz2 h w₁ w₂ m).2) = nz h fun t => c₁ • w₁ t + c₂ • w₂ t := by
  funext m; simp only [nz2, nz]; module

theorem run_refP (w : E × E) (ω : ℕ → E × E) (n : ℕ) :
    run (refP s γ h c₁ c₂) w ω n = run (ref s γ h) w (fun m => c₁ • (ω m).1 + c₂ • (ω m).2) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change refP s γ h c₁ c₂ (run (refP s γ h c₁ c₂) w ω n) (ω n) = ref s γ h (run (ref s γ h) w (fun m => c₁ • (ω m).1 + c₂ • (ω m).2) n) _
    rw [ih]; rfl

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W₁ W₂ : Ω → ℝ → E}

/-- **Two independent Brownian motions in `E`.** The two paths are independent random functions. -/
structure BM2 (W₁ W₂ : Ω → ℝ → E) (P : Measure Ω) : Prop where
  b₁ : BM W₁ P
  b₂ : BM W₂ P
  ind : IndepFun W₁ W₂ P

theorem zip_draws : MeasurePreserving (fun (p : (ℕ → E) × (ℕ → E)) n => (p.1 n, p.2 n)) ((draws (stdGaussian E)).prod (draws (stdGaussian E)))
    (draws ((stdGaussian E).prod (stdGaussian E))) :=
  ⟨by fun_prop, infinitePi_prod_infinitePi (μ := fun _ : ℕ => stdGaussian E) (ν := fun _ : ℕ => stdGaussian E)⟩

theorem BM2.pair [IsProbabilityMeasure P] (H : BM2 W₁ W₂ P) {X : Type*} [MeasurableSpace X] {f : (ℝ → E) → X} (mf : Measurable f) :
    P.map (fun ω => (f (W₁ ω), f (W₂ ω))) = (P.map fun ω => f (W₁ ω)).prod (P.map fun ω => f (W₂ ω)) :=
  (indepFun_iff_map_prod_eq_prod_map_map (mf.comp (measurable_pi_iff.mpr H.b₁.meas)).aemeasurable
    (mf.comp (measurable_pi_iff.mpr H.b₂.meas)).aemeasurable).mp (H.ind.comp mf mf)

/-- **The scaled increments of two independent Brownian motions** are independent pairs of independent standard normal vectors. -/
theorem BM2.nz_law [IsProbabilityMeasure P] (H : BM2 W₁ W₂ P) (h0 : 0 < h) :
    MeasurePreserving (fun ω => nz2 h (W₁ ω) (W₂ ω)) P (draws ((stdGaussian E).prod (stdGaussian E))) := by
  have mn : Measurable fun w : ℝ → E => nz h w :=
    measurable_pi_iff.mpr fun n => by unfold nz; fun_prop
  have a := H.b₁.nz_law h0
  have b := H.b₂.nz_law h0
  have p := H.pair mn
  rw [a.map_eq, b.map_eq] at p
  exact zip_draws.comp (⟨a.measurable.prodMk b.measurable, p⟩ :
    MeasurePreserving (fun ω => (nz h (W₁ ω), nz h (W₂ ω))) P ((draws (stdGaussian E)).prod (draws (stdGaussian E))))

/-- **The combination `c₁ W₁ + c₂ W₂` with `c₁² + c₂² = 1` is a Brownian motion.** -/
theorem BM2.comb [IsProbabilityMeasure P] (H : BM2 W₁ W₂ P) (hs : c₁ ^ 2 + c₂ ^ 2 = 1) : BM (fun ω t => c₁ • W₁ ω t + c₂ • W₂ ω t) P where
  meas t := ((H.b₁.meas t).const_smul c₁).add ((H.b₂.meas t).const_smul c₂)
  cont ω := ((H.b₁.cont ω).const_smul c₁).add ((H.b₂.cont ω).const_smul c₂)
  zero ω := by simp [H.b₁.zero ω, H.b₂.zero ω]
  inc t t0 mo := by
    obtain ⟨I, hI⟩ : ∃ I : (ℝ → E) → ℕ → E, I = fun w n => w (t (n + 1)) - w (t n) := ⟨_, rfl⟩
    obtain ⟨S, hS⟩ : ∃ S : (ℕ → E) → ℕ → E, S = fun z n => √(t (n + 1) - t n) • z n := ⟨_, rfl⟩
    obtain ⟨C, hC⟩ : ∃ C : (ℕ → E) × (ℕ → E) → ℕ → E, C = fun p n => c₁ • p.1 n + c₂ • p.2 n := ⟨_, rfl⟩
    have mI : Measurable I := by rw [hI]; exact measurable_pi_iff.mpr fun n => (measurable_pi_apply _).sub (measurable_pi_apply _)
    have mS : Measurable S := by rw [hS]; exact measurable_pi_iff.mpr fun n => by fun_prop
    have mC : Measurable C := by rw [hC]; exact measurable_pi_iff.mpr fun n => by fun_prop
    have i₁ : P.map (fun ω => I (W₁ ω)) = (draws (stdGaussian E)).map S := by rw [hI, hS]; exact H.b₁.inc t t0 mo
    have i₂ : P.map (fun ω => I (W₂ ω)) = (draws (stdGaussian E)).map S := by rw [hI, hS]; exact H.b₂.inc t t0 mo
    have p := H.pair mI
    rw [i₁, i₂, Measure.map_prod_map _ _ mS mS] at p
    have e : (fun ω n => (c₁ • W₁ ω (t (n + 1)) + c₂ • W₂ ω (t (n + 1))) - (c₁ • W₁ ω (t n) + c₂ • W₂ ω (t n))) =
        C ∘ fun ω => (I (W₁ ω), I (W₂ ω)) := by
      funext ω n; simp only [hC, hI, Function.comp]; module
    have e2 : C ∘ Prod.map S S = S ∘ C := by funext p n; simp only [hC, hS, Function.comp, Prod.map]; module
    have d : ((draws (stdGaussian E)).prod (draws (stdGaussian E))).map C = draws (stdGaussian E) := by
      have z := zip_draws (E := E)
      have f : C = (fun (ω : ℕ → E × E) n => c₁ • (ω n).1 + c₂ • (ω n).2) ∘ fun p n => (p.1 n, p.2 n) := by rw [hC]; rfl
      rw [f, ← Measure.map_map (measurable_pi_iff.mpr fun n => by fun_prop) z.measurable, z.map_eq, draws,
        infinitePi_map_pi (fun _ => (stdGaussian E).prod (stdGaussian E)) (f := fun _ p => c₁ • p.1 + c₂ • p.2) fun _ => by fun_prop,
        (comb_pres hs).map_eq]
      rfl
    have m₁ : Measurable W₁ := measurable_pi_iff.mpr H.b₁.meas
    have m₂ : Measurable W₂ := measurable_pi_iff.mpr H.b₂.meas
    have m : Measurable fun ω => (I (W₁ ω), I (W₂ ω)) := (mI.comp m₁).prodMk (mI.comp m₂)
    rw [e, ← Measure.map_map mC m, p, Measure.map_map mC (mS.prodMap mS), e2, ← Measure.map_map mS mC, d, hS]

/-- The constant of `langevin`. -/
noncomputable def cP (M γ T₀ : ℝ) : ℝ := 2 * csb (c2 (lam M γ)) M T₀ + 4 * cS M γ T₀

theorem csb_nonneg {T₀ : ℝ} (M0 : 0 ≤ M) (T0 : 0 ≤ T₀) (γ : ℝ) : 0 ≤ csb (c2 (lam M γ)) M T₀ := by
  have : 0 ≤ c2 (lam M γ) := by unfold c2; positivity
  unfold csb GelMain.cq; positivity

/-- **The ray tracer with partial refreshes follows the kinetic Langevin equation on every target with a Lipschitz score.** The target `π ∝ e^{-U}` has the
score `s = -∇U` with the Lipschitz constant `M`. `W₁` and `W₂` are independent Brownian motions, `c₁² + c₂² = 1`, `γ_n = c₁² γ` and `γ_r = c₂² γ`.
The solution `y = (X, V)` of `dX = V dt`, `dV = s(X) dt - γ V dt + √(2γ) (c₁ dW₁ + c₂ dW₂)` starts at `(x₀, |ζ₀| u₀)`. The ray tracer starts at
`(x₀, u₀)`. Each step consists of a DKD step of arc `h √D` with the noisy score `s + σ ζ`, `σ² h = 2 γ_n`, and of the partial refresh
`u ↦ (u + ν ξ)/|u + ν ξ|` with `ν² D = 2 γ_r h`. The vectors `ζ` and `ξ` are the scaled increments of `W₁` and `W₂`. If the law of `(x₀, u₀)` has a
density of at most `κ` with respect to `π ⊗ Unif`, then the mean of `(|x_n - X_{nh}|² + |√D u_n - V_{nh}|²) / D` is at most `κ C (1/D + h²)` for all
`n h ≤ T`, and `C` depends only on `M`, `γ` and `T`. -/
theorem langevin [IsProbabilityMeasure P] (T : Tar U s M) (hD : 2 ≤ Module.finrank ℝ E) (g0 : 0 ≤ γ) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hs : c₁ ^ 2 + c₂ ^ 2 = 1) (H : BM2 W₁ W₂ P) (h0 : 0 < h) (h1 : h ≤ 1) {T₀ : ℝ} {n : ℕ} (hn : n * h ≤ T₀) {κ : ℝ≥0∞} {μ : Measure (Phase E)}
    [SFinite μ] (hμ : μ ≤ κ • (law U).prod (unif E)) {y : Phase E × E → Ω → ℝ → E × E}
    (hy : ∀ q ω, Sol s γ √(2 * γ) (fun t => c₁ • W₁ ω t + c₂ • W₂ ω t) (fun t => (y q ω t).1) (fun t => (y q ω t).2) ∧ y q ω 0 = GelMain.start q) :
    ∫⁻ q, ∫⁻ ω, ENNReal.ofReal (gap (run (rayP s h √(2 * (c₁ ^ 2 * γ) / h) √(2 * (c₂ ^ 2 * γ) * h / dd)) q.1 (nz2 h (W₁ ω) (W₂ ω)) n)
        (y q ω (n * h))) ∂P ∂μ.prod (stdGaussian E) ≤ κ * ENNReal.ofReal (cP M γ T₀ * (1 / dd + h ^ 2)) := by
  have M0 := T.M0
  have T0 : 0 ≤ T₀ := le_trans (by positivity) hn
  have D0 : (0 : ℝ) < dd := by exact_mod_cast (by omega : 0 < Module.finrank ℝ E)
  obtain ⟨R, hR⟩ : ∃ R, R = rayP s h √(2 * (c₁ ^ 2 * γ) / h) √(2 * (c₂ ^ 2 * γ) * h / dd) := ⟨_, rfl⟩
  have mR : Measurable fun q : Phase E × (E × E) => R q.1 q.2 := by rw [hR]; exact rayP_meas T.cont
  rw [← hR]
  obtain ⟨F, hF⟩ : ∃ F : Phase E × E → Ω → ℝ≥0∞, F = fun q ω => ENNReal.ofReal (gap (run R q.1 (nz2 h (W₁ ω) (W₂ ω)) n) (y q ω (n * h))) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : Phase E × E → (ℕ → E × E) → ℝ≥0∞, G = fun q ω =>
    ENNReal.ofReal (gap (run R q.1 ω n) (run (refP s γ h c₁ c₂) (GelMain.start q) ω n)) := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : Phase E × E → Ω → ℝ≥0∞, K = fun q ω =>
    ENNReal.ofReal (‖y q ω (n * h) - run (ref s γ h) (GelMain.start q) (nz h fun t => c₁ • W₁ ω t + c₂ • W₂ ω t) n‖ ^ 2) := ⟨_, rfl⟩
  have a1 : ∫⁻ q, ∫⁻ ω, G q ω ∂draws ((stdGaussian E).prod (stdGaussian E)) ∂μ.prod (stdGaussian E) ≤
      κ * ENNReal.ofReal (csb (c2 (lam M γ)) M T₀ * (1 / dd + h ^ 2)) := by
    rw [hG, hR, ← nu_eq hc₂ _ D0.le]; exact GelPrRay.main T hD g0 h0 h1 hc₁ hs hn hμ
  have a2 : ∫⁻ q, ∫⁻ ω, K q ω ∂P ∂μ.prod (stdGaussian E) ≤ κ * ENNReal.ofReal (cS M γ T₀ * (h ^ 2 * dd)) := by
    rw [hK]; exact chain_sde T (by omega) g0 (H.comb hs) h0 h1 hn start_meas (start_dens T (by omega) hμ) hy
  have mG : Measurable fun p : (Phase E × E) × (ℕ → E × E) => G p.1 p.2 := by
    have a := (run_joint mR n).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd :
      Measurable fun p : (Phase E × E) × (ℕ → E × E) => (p.1.1, p.2))
    have b := (run_joint (refP_meas (γ := γ) (h := h) (c₁ := c₁) (c₂ := c₂) T.fld) n).comp ((start_meas.comp measurable_fst).prodMk measurable_snd :
      Measurable fun p : (Phase E × E) × (ℕ → E × E) => (GelMain.start p.1, p.2))
    rw [hG]; exact (gap_meas.comp (a.prodMk b)).ennreal_ofReal
  have pt : ∀ q ω, F q ω ≤ ENNReal.ofReal 2 * G q (nz2 h (W₁ ω) (W₂ ω)) + ENNReal.ofReal (4 / dd) * K q ω := fun q ω => by
    rw [hF, hG, hK]
    simp only [run_refP, nz_comb]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (mul_nonneg (by norm_num) (gap_nonneg _ _)) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (gap_tri D0 _ _ _)
  have r := two_int (ρ := μ.prod (stdGaussian E)) (H.nz_law h0) mG ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top pt
  have f := r.trans ((add_le_add (mul_le_mul_right a1 _) (mul_le_mul_right a2 _)).trans
    (lang_num D0 (csb_nonneg M0.le T0 γ) (cS_nonneg (γ := γ) M0.le T0) κ h))
  rw [hF] at f
  exact f

omit [MeasurableSpace Ω] in
/-- **The objects of `langevin` exist** for every target with a Lipschitz score, from every start and for all times. -/
theorem exists_langevin (T : Tar U s M) (γ c₁ c₂ : ℝ) : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (W₁ W₂ : Ω → ℝ → E)
    (y : Phase E × E → Ω → ℝ → E × E), IsProbabilityMeasure P ∧ BM2 W₁ W₂ P ∧
      (∀ q ω, Sol s γ √(2 * γ) (fun t => c₁ • W₁ ω t + c₂ • W₂ ω t) (fun t => (y q ω t).1) (fun t => (y q ω t).2) ∧ y q ω 0 = GelMain.start q) ∧
        ∀ t, Measurable fun p : (Phase E × E) × Ω => y p.1 p.2 t := by
  obtain ⟨Ω, i, P, W, hP, H⟩ := exists_bm (E := E)
  have via : ∀ {φ : Ω × Ω → Ω}, MeasurePreserving φ (P.prod P) P → BM (fun ω => W (φ ω)) (P.prod P) := fun {φ} hφ =>
    ⟨fun t => (H.meas t).comp hφ.measurable, fun ω => H.cont _, fun ω => H.zero _, fun t t0 mo => by
      have m : Measurable fun ω n => W ω (t (n + 1)) - W ω (t n) := measurable_pi_iff.mpr fun n => (H.meas _).sub (H.meas _)
      calc _ = ((P.prod P).map φ).map (fun ω n => W ω (t (n + 1)) - W ω (t n)) := (Measure.map_map m hφ.measurable).symm
        _ = _ := by rw [hφ.map_eq, H.inc t t0 mo]⟩
  have b₁ : BM (fun ω : Ω × Ω => W ω.1) (P.prod P) := via measurePreserving_fst
  have b₂ : BM (fun ω : Ω × Ω => W ω.2) (P.prod P) := via measurePreserving_snd
  have mW : Measurable W := measurable_pi_iff.mpr H.meas
  obtain ⟨y, h1, h2⟩ := exists_sol (γ := γ) (c := √(2 * γ)) T.M0.le T.lip (A := (Phase E × E) × (Ω × Ω)) (z := fun p => GelMain.start p.1)
    (w := fun p t => c₁ • W p.2.1 t + c₂ • W p.2.2 t) (start_meas.comp measurable_fst)
    (fun p => ((H.cont p.2.1).const_smul c₁).add ((H.cont p.2.2).const_smul c₂)) (fun p => by simp [H.zero])
    fun t => (((H.meas t).comp measurable_snd.fst).const_smul c₁).add (((H.meas t).comp measurable_snd.snd).const_smul c₂)
  exact ⟨Ω × Ω, inferInstance, P.prod P, fun ω => W ω.1, fun ω => W ω.2, fun q ω => y (q, ω), inferInstance, ⟨b₁, b₂, indepFun_prod mW mW⟩,
    fun q ω => h1 (q, ω), h2⟩

end RTS.GelPrLang
