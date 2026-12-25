import RTS.Langevin.GeneralTargets.RayTracerFollowsLangevin
import RTS.Langevin.GeneralTargets.LangevinBatchExamples
/-!
# Each coordinate follows its own Langevin equation on a product target (paper: `thm:langevin-general`)

The target has the density `∏ e^{-l(x_i)}`, and `s₁ = -l'`. The coordinate `i` of a Brownian motion in `ℝ^k` is a Brownian motion on the line
(`bm_coord`), and the coordinate `i` of the solution of the Langevin equation solves the one-dimensional equation with the score `s₁`
(`sol_coord`). In equilibrium these solutions are independent for different `i` and have the same law, because their starts and the
increments of their Brownian motions are independent (`copies_bm`). Every coordinate of the ray tracer is close to its solution
(`product_langevin`).
-/
open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal

namespace RTS.GelMany
open Sampler GelScore GelRef GelRay GelRun GelMain GelCoord GelOde GelBm GelLang NearFlow
open CostSequential (draws)
open GrowRuns (run)
open Existence (rotS)

variable {k : ℕ} {l s₁ : ℝ → ℝ} {M γ h c : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : Ω → ℝ → Rn k}

theorem coord_meas (i : Fin k) : Measurable fun x : Rn k => x i := by fun_prop

theorem std_coord (i : Fin k) : (stdGaussian (Rn k)).map (fun x => x i) = stdGaussian ℝ := by
  have mL : Measurable (WithLp.toLp 2 : (Fin k → ℝ) → Rn k) := (PiLp.volume_preserving_toLp (Fin k)).measurable
  have e : (Measure.pi fun _ : Fin k => stdGaussian ℝ).map (WithLp.toLp 2) = stdGaussian (Rn k) := by
    rw [CoordNoise.std_real]; exact map_pi_eq_stdGaussian
  rw [← e, Measure.map_map (coord_meas i) mL]
  exact (measurePreserving_eval (fun _ : Fin k => stdGaussian ℝ) i).map_eq

theorem law_coord (T : Tar l s₁ M) (i : Fin k) : (law (sumU l : Rn k → ℝ)).map (fun x => x i) = law l := by
  haveI := T.prob
  have mL : Measurable (WithLp.toLp 2 : (Fin k → ℝ) → Rn k) := (PiLp.volume_preserving_toLp (Fin k)).measurable
  rw [← law_prod T, Measure.map_map (coord_meas i) mL]
  exact (measurePreserving_eval (fun _ : Fin k => law l) i).map_eq

/-- **A coordinate of a Brownian motion is a Brownian motion on the line.** -/
theorem bm_coord (H : BM W P) (i : Fin k) : BM (fun ω t => W ω t i) P where
  meas t := (coord_meas i).comp (H.meas t)
  cont ω := (by fun_prop : Continuous fun x : Rn k => x i).comp (H.cont ω)
  zero ω := by simp [H.zero ω]
  inc t t0 mo := by
    have mp : Measurable fun (z : ℕ → Rn k) (n : ℕ) => z n i := measurable_pi_iff.mpr fun n => (coord_meas i).comp (measurable_pi_apply n)
    have mi : Measurable fun ω n => W ω (t (n + 1)) - W ω (t n) := measurable_pi_iff.mpr fun n => (H.meas _).sub (H.meas _)
    have ms : Measurable fun (z : ℕ → Rn k) n => √(t (n + 1) - t n) • z n := measurable_pi_iff.mpr fun n => by fun_prop
    have ms' : Measurable fun (z : ℕ → ℝ) n => √(t (n + 1) - t n) • z n := measurable_pi_iff.mpr fun n => by fun_prop
    have e : (fun ω n => W ω (t (n + 1)) i - W ω (t n) i) = (fun (z : ℕ → Rn k) (n : ℕ) => z n i) ∘ fun ω n => W ω (t (n + 1)) - W ω (t n) := by
      funext ω n; simp
    have e2 : (fun (z : ℕ → Rn k) (n : ℕ) => z n i) ∘ (fun (z : ℕ → Rn k) n => √(t (n + 1) - t n) • z n) =
        (fun (z : ℕ → ℝ) n => √(t (n + 1) - t n) • z n) ∘ fun z n => z n i := by
      funext z n; simp
    have d : (draws (stdGaussian (Rn k))).map (fun z n => z n i) = draws (stdGaussian ℝ) := by
      rw [draws, infinitePi_map_pi (fun _ => stdGaussian (Rn k)) (f := fun _ x => x i) fun _ => coord_meas i, std_coord]; rfl
    rw [e, ← Measure.map_map mp mi, H.inc t t0 mo, Measure.map_map mp ms, e2, ← Measure.map_map ms' mp, d]

/-- **A coordinate of the solution solves the one-dimensional equation.** -/
theorem sol_coord (cs : Continuous s₁) {w x v : ℝ → Rn k} (S : Sol (lift s₁) γ c w x v) (i : Fin k) :
    Sol s₁ γ c (fun t => w t i) (fun t => x t i) (fun t => v t i) := by
  have cp : Continuous fun x : Rn k => x i := by fun_prop
  have cl : Continuous (lift s₁ : Rn k → Rn k) := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => cs.comp (by fun_prop))
  have int : ∀ {f : ℝ → Rn k} (_ : Continuous f) (t : ℝ), (∫ r in (0 : ℝ)..t, f r) i = ∫ r in (0 : ℝ)..t, f r i := fun {f} cf t =>
    ((EuclideanSpace.proj i : Rn k →L[ℝ] ℝ).intervalIntegral_comp_comm (cf.intervalIntegrable 0 t)).symm
  have cx := S.cx
  have cv := S.cv
  refine ⟨cp.comp cx, cp.comp cv, fun t t0 => ?_, fun t t0 => ?_⟩
  · have := congrArg (fun x : Rn k => x i) (S.hx t t0)
    simpa only [PiLp.add_apply, int cv] using this
  · have := congrArg (fun x : Rn k => x i) (S.hv t t0)
    have cf : Continuous fun r => lift s₁ (x r) - γ • v r := (cl.comp cx).sub (cv.const_smul γ)
    have e : (∫ r in (0 : ℝ)..t, (lift s₁ (x r) - γ • v r)) i = ∫ r in (0 : ℝ)..t, (s₁ (x r i) - γ • v r i) := int cf t
    simp only [PiLp.add_apply, PiLp.smul_apply] at this
    rw [e] at this
    exact this

/-- **Independent copies.** In equilibrium the starts `(x_i, |ζ₀| u_i)` of the coordinates and the increments of the coordinates of the Brownian
motion are independent for different `i`, for every increasing sequence of times. Each start has the law `π₁ ⊗ N(0, 1)`. -/
theorem copies_bm [IsProbabilityMeasure P] (T : Tar l s₁ M) (hk : 2 ≤ k) (H : BM W P) {t : ℕ → ℝ} (t0 : 0 ≤ t 0) (mo : Monotone t) :
    ((((law (sumU l)).prod (unif (Rn k))).prod (stdGaussian (Rn k))).prod P).map
        (fun q (i : Fin k) => ((q.1.1.1 i, ‖q.1.2‖ * (q.1.1.2 : Rn k) i), fun n => W q.2 (t (n + 1)) i - W q.2 (t n) i)) =
      Measure.pi fun _ : Fin k => ((law l).prod (stdGaussian ℝ)).prod ((draws (stdGaussian ℝ)).map fun z n => √(t (n + 1) - t n) • z n) := by
  haveI := T.prob
  haveI := (prodTar (k := k) T).prob
  haveI : Nontrivial (Rn k) := Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have mi : Measurable fun ω n => W ω (t (n + 1)) - W ω (t n) := measurable_pi_iff.mpr fun n => (H.meas _).sub (H.meas _)
  have ms : Measurable fun (z : ℕ → Rn k) n => √(t (n + 1) - t n) • z n := measurable_pi_iff.mpr fun n => by fun_prop
  have ms' : Measurable fun (z : ℕ → ℝ) n => √(t (n + 1) - t n) • z n := measurable_pi_iff.mpr fun n => by fun_prop
  let S : (Phase (Rn k) × Rn k) × (ℕ → Rn k) → Fin k → (ℝ × ℝ) × (ℕ → ℝ) := fun q i => ((q.1.1.1 i, ‖q.1.2‖ * (q.1.1.2 : Rn k) i), fun n => q.2 n i)
  have mS : Measurable S := by
    refine measurable_pi_iff.mpr fun i => ?_
    have a1 : Measurable fun q : (Phase (Rn k) × Rn k) × (ℕ → Rn k) => q.1.1.1 i := (coord_meas i).comp measurable_fst.fst.fst
    have a2 : Measurable fun q : (Phase (Rn k) × Rn k) × (ℕ → Rn k) => (q.1.1.2 : Rn k) i :=
      (coord_meas i).comp (measurable_subtype_coe.comp measurable_fst.fst.snd)
    exact (a1.prodMk (measurable_fst.snd.norm.mul a2)).prodMk
      (measurable_pi_iff.mpr fun n => (coord_meas i).comp ((measurable_pi_apply n).comp measurable_snd))
  have R : (P.map fun ω n => W ω (t (n + 1)) - W ω (t n)) = (draws (stdGaussian (Rn k))).map fun z n => √(t (n + 1) - t n) • z n := H.inc t t0 mo
  have e1 : (fun (q : (Phase (Rn k) × Rn k) × Ω) (i : Fin k) =>
      ((q.1.1.1 i, ‖q.1.2‖ * (q.1.1.2 : Rn k) i), fun n => W q.2 (t (n + 1)) i - W q.2 (t n) i)) =
      S ∘ Prod.map id fun ω n => W ω (t (n + 1)) - W ω (t n) := by
    funext q i; simp [S]
  have e2 : S ∘ (Prod.map id fun (z : ℕ → Rn k) n => √(t (n + 1) - t n) • z n) =
      (fun (p : Fin k → (ℝ × ℝ) × (ℕ → ℝ)) i => Prod.map id (fun (z : ℕ → ℝ) n => √(t (n + 1) - t n) • z n) (p i)) ∘ S := by
    funext q i; simp [S]
  have mT : Measurable (Prod.map (id : ℝ × ℝ → ℝ × ℝ) fun (z : ℕ → ℝ) n => √(t (n + 1) - t n) • z n) := measurable_id.prodMap ms'
  have mU : Measurable fun (p : Fin k → (ℝ × ℝ) × (ℕ → ℝ)) i => Prod.map id (fun (z : ℕ → ℝ) n => √(t (n + 1) - t n) • z n) (p i) :=
    measurable_pi_iff.mpr fun i => mT.comp (measurable_pi_apply i)
  rw [e1, ← Measure.map_map mS (measurable_id.prodMap mi), ← Measure.map_prod_map _ _ measurable_id mi, Measure.map_id, R,
    show (((law (sumU l)).prod (unif (Rn k))).prod (stdGaussian (Rn k))).prod ((draws (stdGaussian (Rn k))).map fun z n => √(t (n + 1) - t n) • z n) =
      ((((law (sumU l)).prod (unif (Rn k))).prod (stdGaussian (Rn k))).prod (draws (stdGaussian (Rn k)))).map
        (Prod.map id fun (z : ℕ → Rn k) n => √(t (n + 1) - t n) • z n) by rw [← Measure.map_prod_map _ _ measurable_id ms, Measure.map_id],
    Measure.map_map mS (measurable_id.prodMap ms), e2,
    ← Measure.map_map mU mS, copies T hk,
    Measure.pi_map_pi (μ := fun _ : Fin k => ((law l).prod (stdGaussian ℝ)).prod (draws (stdGaussian ℝ)))
      (f := fun _ => Prod.map id fun (z : ℕ → ℝ) n => √(t (n + 1) - t n) • z n) fun _ => mT.aemeasurable]
  congr 1
  funext i
  rw [← Measure.map_prod_map _ _ measurable_id ms', Measure.map_id]

theorem nz_coord (w : ℝ → Rn k) (h : ℝ) (i : Fin k) : (fun m => nz h w m i) = nz h fun t => w t i := by
  funext m; simp [nz]

/-- The start of one coordinate has a density of at most `κ` with respect to `π₁ ⊗ N(0, 1)`. -/
theorem start_coord (T : Tar l s₁ M) (hk : 2 ≤ k) {κ : ℝ≥0∞} {μ : Measure (Phase (Rn k))} (hμ : μ ≤ κ • (law (sumU l)).prod (unif (Rn k)))
    (i : Fin k) : Measurable (fun q : Phase (Rn k) × Rn k => (q.1.1 i, ‖q.2‖ * (q.1.2 : Rn k) i)) ∧
      (μ.prod (stdGaussian (Rn k))).map (fun q => (q.1.1 i, ‖q.2‖ * (q.1.2 : Rn k) i)) ≤ κ • (law l).prod (stdGaussian ℝ) := by
  haveI := T.prob
  haveI := (prodTar (k := k) T).prob
  have m1 : Measurable (Prod.map (fun x : Rn k => x i) fun x : Rn k => x i) := (coord_meas i).prodMap (coord_meas i)
  have e : (fun q : Phase (Rn k) × Rn k => (q.1.1 i, ‖q.2‖ * (q.1.2 : Rn k) i)) = Prod.map (fun x : Rn k => x i) (fun x : Rn k => x i) ∘ GelMain.start := by
    funext q; simp [GelMain.start]
  refine ⟨by rw [e]; exact m1.comp start_meas, ?_⟩
  rw [e, ← Measure.map_map m1 start_meas]
  refine (Measure.map_mono (start_dens (prodTar T) (by rw [finrank_euclideanSpace_fin]; omega) hμ) m1).trans (le_of_eq ?_)
  rw [Measure.map_smul (hf := m1.aemeasurable), ← Measure.map_prod_map _ _ (coord_meas i) (coord_meas i), law_coord T i, std_coord i]

theorem sq_tri (a b c d r e : ℝ) : (a - c) ^ 2 + (b - d) ^ 2 ≤ 2 * ((a - r) ^ 2 + (b - e) ^ 2) + 4 * ‖((c, d) : ℝ × ℝ) - (r, e)‖ ^ 2 := by
  have n1 := pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le (((c, d) : ℝ × ℝ) - (r, e))) 2
  have n2 := pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le (((c, d) : ℝ × ℝ) - (r, e))) 2
  simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, sq_abs] at n1 n2
  nlinarith [sq_nonneg (a - r + (c - r)), sq_nonneg (b - e + (d - e))]

theorem coord_joint (T : Tar l s₁ M) (γ h : ℝ) (n : ℕ) (i : Fin k) : Measurable fun p : (Phase (Rn k) × Rn k) × (ℕ → Rn k) =>
    ENNReal.ofReal (((run (ray (lift s₁) h √(2 * γ / h)) p.1.1 p.2 n).1 i -
          (run (ref s₁ γ h) (p.1.1.1 i, ‖p.1.2‖ * (p.1.1.2 : Rn k) i) (fun m => p.2 m i) n).1) ^ 2 +
        (√k * ((run (ray (lift s₁) h √(2 * γ / h)) p.1.1 p.2 n).2 : Rn k) i -
          (run (ref s₁ γ h) (p.1.1.1 i, ‖p.1.2‖ * (p.1.1.2 : Rn k) i) (fun m => p.2 m i) n).2) ^ 2) := by
  have cs := (prodTar (k := k) T).cont
  have mr := (run_joint (ray_meas cs h √(2 * γ / h)) n).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd :
    Measurable fun p : (Phase (Rn k) × Rn k) × (ℕ → Rn k) => (p.1.1, p.2))
  have a1 : Measurable fun p : (Phase (Rn k) × Rn k) × (ℕ → Rn k) => p.1.1.1 i := (coord_meas i).comp measurable_fst.fst.fst
  have a2 : Measurable fun p : (Phase (Rn k) × Rn k) × (ℕ → Rn k) => (p.1.1.2 : Rn k) i :=
    (coord_meas i).comp (measurable_subtype_coe.comp measurable_fst.fst.snd)
  have a3 : Measurable fun p : (Phase (Rn k) × Rn k) × (ℕ → Rn k) => fun m => p.2 m i :=
    measurable_pi_iff.mpr fun m => (coord_meas i).comp ((measurable_pi_apply m).comp measurable_snd)
  have mc := (run_joint (ref_cont T.fld γ h).measurable n).comp ((a1.prodMk (measurable_fst.snd.norm.mul a2)).prodMk a3)
  have b1 := (coord_meas i).comp mr.fst
  have b2 := (coord_meas i).comp (measurable_subtype_coe.comp mr.snd)
  exact (((b1.sub mc.fst).pow_const 2).add (((b2.const_mul √k).sub mc.snd).pow_const 2)).ennreal_ofReal

/-- **Every coordinate of the ray tracer follows its own one-dimensional Langevin equation.** The target is the product `∏ e^{-l(x_i)}`, and the
law `μ` of the start does not change when the coordinates are permuted. The process `y = (X, V)` solves the Langevin equation in `ℝ^k`, which
by `sol_coord` consists of `k` separate equations `dX_i = V_i dt`, `dV_i = s₁(X_i) dt - γ V_i dt + √(2γ) dW_i`. The bound holds for every
single coordinate `i`, and `C = cL M γ T` depends only on the one-dimensional score, on `γ` and on the time `T`. -/
theorem product_langevin [IsProbabilityMeasure P] (T : Tar l s₁ M) (hk : 2 ≤ k) (g0 : 0 ≤ γ) (H : BM W P) (h0 : 0 < h) (h1 : h ≤ 1) {T₀ : ℝ}
    {n : ℕ} (hn : n * h ≤ T₀) {κ : ℝ≥0∞} {μ : Measure (Phase (Rn k))} [SFinite μ] (hμ : μ ≤ κ • (law (sumU l)).prod (unif (Rn k)))
    (sym : ∀ σ, μ.map (rotS (perm σ)) = μ) {y : Phase (Rn k) × Rn k → Ω → ℝ → Rn k × Rn k}
    (hy : ∀ q ω, Sol (lift s₁) γ √(2 * γ) (W ω) (fun t => (y q ω t).1) (fun t => (y q ω t).2) ∧ y q ω 0 = GelMain.start q) (i : Fin k) :
    ∫⁻ q, ∫⁻ ω, ENNReal.ofReal (((run (ray (lift s₁) h √(2 * γ / h)) q.1 (nz h (W ω)) n).1 i - (y q ω (n * h)).1 i) ^ 2 +
        (√k * ((run (ray (lift s₁) h √(2 * γ / h)) q.1 (nz h (W ω)) n).2 : Rn k) i - (y q ω (n * h)).2 i) ^ 2) ∂P ∂μ.prod (stdGaussian (Rn k)) ≤
      κ * ENNReal.ofReal (cL M γ T₀ * (1 / k + h ^ 2)) := by
  have M0 := T.M0
  have T0 : 0 ≤ T₀ := le_trans (by positivity) hn
  have k0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  obtain ⟨st, hs⟩ : ∃ st : Phase (Rn k) × Rn k → ℝ × ℝ, st = fun q => (q.1.1 i, ‖q.2‖ * (q.1.2 : Rn k) i) := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : Phase (Rn k) × Rn k → Ω → ℝ≥0∞, F = fun q ω =>
    ENNReal.ofReal (((run (ray (lift s₁) h √(2 * γ / h)) q.1 (nz h (W ω)) n).1 i - (y q ω (n * h)).1 i) ^ 2 +
        (√k * ((run (ray (lift s₁) h √(2 * γ / h)) q.1 (nz h (W ω)) n).2 : Rn k) i - (y q ω (n * h)).2 i) ^ 2) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : Phase (Rn k) × Rn k → (ℕ → Rn k) → ℝ≥0∞, G = fun q ω =>
    ENNReal.ofReal (((run (ray (lift s₁) h √(2 * γ / h)) q.1 ω n).1 i - (run (ref s₁ γ h) (st q) (fun m => ω m i) n).1) ^ 2 +
        (√k * ((run (ray (lift s₁) h √(2 * γ / h)) q.1 ω n).2 : Rn k) i - (run (ref s₁ γ h) (st q) (fun m => ω m i) n).2) ^ 2) := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : Phase (Rn k) × Rn k → Ω → ℝ≥0∞, K = fun q ω =>
    ENNReal.ofReal (‖(((y q ω (n * h)).1 i, (y q ω (n * h)).2 i) : ℝ × ℝ) - run (ref s₁ γ h) (st q) (nz h fun t => W ω t i) n‖ ^ 2) := ⟨_, rfl⟩
  have a1 : ∫⁻ q, ∫⁻ ω, G q ω ∂draws (stdGaussian (Rn k)) ∂μ.prod (stdGaussian (Rn k)) ≤ κ * ENNReal.ofReal (cst M γ T₀ * (1 / k + h ^ 2)) := by
    rw [hG, hs]; exact product T hk g0 h0 h1 hn hμ sym i
  have sd := start_coord T hk hμ i
  rw [← hs] at sd
  have a2 : ∫⁻ q, ∫⁻ ω, K q ω ∂P ∂μ.prod (stdGaussian (Rn k)) ≤ κ * ENNReal.ofReal (cS M γ T₀ * (h ^ 2 * 1)) := by
    have r := chain_sde (E := ℝ) T (by simp) g0 (bm_coord H i) h0 h1 hn sd.1 sd.2 (y := fun q ω t => ((y q ω t).1 i, (y q ω t).2 i)) fun q ω =>
      ⟨sol_coord T.cont (hy q ω).1 i, by rw [(hy q ω).2, hs]; simp [GelMain.start]⟩
    rw [Module.finrank_self, Nat.cast_one] at r
    rw [hK]; exact r
  have mG : Measurable fun p : (Phase (Rn k) × Rn k) × (ℕ → Rn k) => G p.1 p.2 := by rw [hG, hs]; exact coord_joint T γ h n i
  have pt : ∀ q ω, F q ω ≤ ENNReal.ofReal 2 * G q (nz h (W ω)) + ENNReal.ofReal 4 * K q ω := fun q ω => by
    rw [hF, hG, hK]
    simp only [nz_coord]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (sq_tri _ _ _ _ _ _)
  have r := two_int (ρ := μ.prod (stdGaussian (Rn k))) (H.nz_law h0) mG ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top pt
  have c1 := cst_nonneg (γ := γ) M0.le T0
  have c2 := cS_nonneg (γ := γ) M0.le T0
  have f := r.trans (add_le_add (mul_le_mul_right a1 _) (mul_le_mul_right a2 _))
  rw [hF] at f
  refine f.trans ?_
  rw [mul_left_comm, mul_left_comm (ENNReal.ofReal 4), ← mul_add, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) κ
  have p : 0 ≤ 4 * cS M γ T₀ * (1 / k) := by positivity
  rw [cL]; linarith

end RTS.GelMany
