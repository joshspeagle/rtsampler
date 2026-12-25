import RTS.Langevin.GeneralTargets.LangevinIndependentCoordinates
import RTS.Langevin.GeneralTargets.LangevinComparisonExamples
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
/-!
# The invariant law of the Langevin equation (paper: `thm:langevin-general`)

If the start has the law `π ⊗ N(0, I)`, then the solution of the Langevin equation has this law at all times (`lang_law`). The reference chain with
the step `t/n` has this law after `n` steps, and by `GelLang.chain_sde` it converges to the solution at time `t` in the mean square. So the
solution of `GelLang.langevin` is in equilibrium if the ray tracer starts with the law `π ⊗ Unif` (`equi_law`). For product targets the same holds for
every coordinate (`coord_law`). `equi_copies` collects the results for product targets in equilibrium, with the existence of all objects.
-/
open MeasureTheory Measure Real ProbabilityTheory Filter
open scoped RealInnerProductSpace ENNReal NNReal Topology

namespace RTS.GelStat
open Sampler GelScore GelRef GelRun GelMain GelOde GelBm GelLang NearFlow
open CostSequential (draws)
open GrowRuns (run)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {s : E → E} {U : E → ℝ} {M γ : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℝ → E}

local notation "dd" => (Module.finrank ℝ E : ℝ)

/-- The square of the distance and Markov's inequality. -/
theorem markov {A V : Type*} [MeasurableSpace A] {Q : Measure A} [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V]
    [SecondCountableTopology V] {f g : A → V} (mf : Measurable f) (mg : Measurable g) {ε : ℝ≥0∞} (ε0 : ε ≠ 0) (εt : ε ≠ ∞) {C : ℝ≥0∞}
    (h : ∫⁻ a, ENNReal.ofReal (‖g a - f a‖ ^ 2) ∂Q ≤ C) : Q {a | ε ≤ edist (f a) (g a)} ≤ (ε ^ 2)⁻¹ * C := by
  have e : ∀ a, ENNReal.ofReal (‖g a - f a‖ ^ 2) = edist (f a) (g a) ^ 2 := fun a => by
    rw [ENNReal.ofReal_pow (norm_nonneg _), edist_comm, edist_dist, dist_eq_norm]
  have m : Measurable fun a => edist (f a) (g a) ^ 2 := (mf.edist mg).pow_const 2
  simp only [e] at h
  have k := (mul_meas_ge_le_lintegral₀ (μ := Q) m.aemeasurable (ε ^ 2)).trans h
  have s : {a | ε ≤ edist (f a) (g a)} ⊆ {a | ε ^ 2 ≤ edist (f a) (g a) ^ 2} := fun a (ha : ε ≤ _) => pow_le_pow_left ha 2
  refine (measure_mono s).trans ?_
  have i0 : ε ^ 2 ≠ 0 := pow_ne_zero 2 ε0
  have i1 : ε ^ 2 ≠ ∞ := ENNReal.pow_ne_top εt
  calc Q {a | ε ^ 2 ≤ edist (f a) (g a) ^ 2} = (ε ^ 2)⁻¹ * (ε ^ 2 * Q {a | ε ^ 2 ≤ edist (f a) (g a) ^ 2}) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel i0 i1, one_mul]
    _ ≤ _ := mul_le_mul_right k _

/-- **The Langevin equation keeps the law `π ⊗ N(0, I)`.** -/
theorem lang_law (T : Tar U s M) (hD : 1 ≤ Module.finrank ℝ E) (g0 : 0 ≤ γ) (H : BM W P) {A : Type*} [MeasurableSpace A] {Q : Measure A}
    [IsProbabilityMeasure Q] {w₀ : A → E × E} (mw : Measurable w₀) (hw : Q.map w₀ = (law U).prod (stdGaussian E)) {y : A → Ω → ℝ → E × E}
    (hy : ∀ a ω, Sol s γ √(2 * γ) (W ω) (fun t => (y a ω t).1) (fun t => (y a ω t).2) ∧ y a ω 0 = w₀ a) {t : ℝ} (t0 : 0 ≤ t)
    (my : Measurable fun p : A × Ω => y p.1 p.2 t) : (Q.prod P).map (fun p => y p.1 p.2 t) = (law U).prod (stdGaussian E) := by
  haveI := T.prob
  rcases t0.eq_or_lt with rfl | tp
  · have e : (fun p : A × Ω => y p.1 p.2 0) = w₀ ∘ Prod.fst := by funext p; exact (hy p.1 p.2).2
    rw [e, ← Measure.map_map mw measurable_fst, (measurePreserving_fst (μ := Q) (ν := P)).map_eq, hw]
  obtain ⟨N, hN⟩ := exists_nat_ge t
  obtain ⟨n, hn⟩ : ∃ n : ℕ → ℕ, n = fun j => N + j + 1 := ⟨_, rfl⟩
  have n1 : ∀ j, (n j : ℝ) = N + j + 1 := fun j => by rw [hn]; push_cast; ring
  have n0 : ∀ j, (0 : ℝ) < n j := fun j => by rw [n1]; positivity
  obtain ⟨h, hh⟩ : ∃ h : ℕ → ℝ, h = fun j => t / n j := ⟨_, rfl⟩
  have h0 : ∀ j, 0 < h j := fun j => by rw [hh]; exact div_pos tp (n0 j)
  have h1 : ∀ j, h j ≤ 1 := fun j => by
    rw [hh]; refine (div_le_one (n0 j)).mpr ?_
    rw [n1]; have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; linarith
  have nh : ∀ j, (n j : ℝ) * h j = t := fun j => by rw [hh]; exact mul_div_cancel₀ t (n0 j).ne'
  have hl : Tendsto h atTop (𝓝 0) := by
    rw [hh]
    refine Tendsto.div_atTop tendsto_const_nhds ?_
    refine tendsto_atTop_mono (fun j => ?_) tendsto_natCast_atTop_atTop
    rw [n1]; have : (0 : ℝ) ≤ N := Nat.cast_nonneg N; linarith
  obtain ⟨R, hR⟩ : ∃ R : ℕ → A × Ω → E × E, R = fun j p => run (ref s γ (h j)) (w₀ p.1) (nz (h j) (W p.2)) (n j) := ⟨_, rfl⟩
  have mp : ∀ j, MeasurePreserving (R j) (Q.prod P) ((law U).prod (stdGaussian E)) := fun j => by
    have a : MeasurePreserving w₀ Q ((law U).prod (stdGaussian E)) := ⟨mw, hw⟩
    have b := (run_pres (ref_cont T.fld γ (h j)).measurable (ref_pres (pr := law U) T.fld T.grad rfl g0 (h0 j).le) (n j)).comp
      (a.prod (H.nz_law (h0 j)))
    rw [hR]; exact b
  have mean : ∀ j, ∫⁻ p, ENNReal.ofReal (‖y p.1 p.2 t - R j p‖ ^ 2) ∂Q.prod P ≤ ENNReal.ofReal (cS M γ t * (h j ^ 2 * dd)) := fun j => by
    have c := chain_sde T hD g0 H (h0 j) (h1 j) (nh j).le mw (κ := 1) (by rw [one_smul, hw]) hy
    rw [one_mul, nh j] at c
    have m : Measurable fun p : A × Ω => ENNReal.ofReal (‖y p.1 p.2 t - R j p‖ ^ 2) := ((my.sub (mp j).measurable).norm.pow_const 2).ennreal_ofReal
    rw [lintegral_prod _ m.aemeasurable, hR]
    exact c
  have lim : Tendsto (fun j => ENNReal.ofReal (cS M γ t * (h j ^ 2 * dd))) atTop (𝓝 0) := by
    have a : Tendsto (fun j => cS M γ t * (h j ^ 2 * dd)) atTop (𝓝 (cS M γ t * (0 ^ 2 * dd))) := ((hl.pow 2).mul_const dd).const_mul _
    have b := ENNReal.tendsto_ofReal a
    simpa using b
  have tm : TendstoInMeasure (Q.prod P) R atTop fun p => y p.1 p.2 t := tendstoInMeasure_of_ne_top fun ε ε0 εt => by
    have c : Tendsto (fun j => (ε ^ 2)⁻¹ * ENNReal.ofReal (cS M γ t * (h j ^ 2 * dd))) atTop (𝓝 0) := by
      have := ENNReal.Tendsto.const_mul (a := (ε ^ 2)⁻¹) lim (Or.inr (ENNReal.inv_ne_top.mpr (pow_ne_zero 2 ε0.ne')))
      rwa [mul_zero] at this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds c (fun _ => zero_le) fun j => markov (mp j).measurable my ε0.ne' εt (mean j)
  have d1 := tm.tendstoInDistribution fun j => (mp j).measurable.aemeasurable
  have d2 : TendstoInDistribution R atTop (id : E × E → E × E) (fun _ => Q.prod P) ((law U).prod (stdGaussian E)) :=
    tendstoInDistribution_of_identDistrib 0
      (fun j => ⟨(mp 0).measurable.aemeasurable, (mp j).measurable.aemeasurable, by rw [(mp 0).map_eq, (mp j).map_eq]⟩)
      ⟨(mp 0).measurable.aemeasurable, aemeasurable_id, by rw [(mp 0).map_eq, Measure.map_id]⟩
  have := tendstoInDistribution_unique R d1 d2
  rwa [Measure.map_id] at this

/-- **The solution in equilibrium.** If the ray tracer starts with the law `π ⊗ Unif`, then the solution of `GelLang.langevin` has the law
`π ⊗ N(0, I)` at all times. -/
theorem equi_law (T : Tar U s M) (hD : 1 ≤ Module.finrank ℝ E) (g0 : 0 ≤ γ) (H : BM W P) {y : Phase E × E → Ω → ℝ → E × E}
    (hy : ∀ q ω, Sol s γ √(2 * γ) (W ω) (fun t => (y q ω t).1) (fun t => (y q ω t).2) ∧ y q ω 0 = GelMain.start q) {t : ℝ} (t0 : 0 ≤ t)
    (my : Measurable fun p : (Phase E × E) × Ω => y p.1 p.2 t) :
    ((((law U).prod (unif E)).prod (stdGaussian E)).prod P).map (fun p => y p.1 p.2 t) = (law U).prod (stdGaussian E) := by
  haveI := T.prob
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  exact lang_law T hD g0 H start_meas (start_law (law U)).map_eq hy t0 my

open GelCoord GelMany GelIndep in
/-- **One coordinate in equilibrium.** On a product target every coordinate `(X_i, V_i)` of the solution has the law `π₁ ⊗ N(0, 1)` at all times. -/
theorem coord_law {k : ℕ} {l s₁ : ℝ → ℝ} {W : Ω → ℝ → Rn k} (T : Tar l s₁ M) (hk : 2 ≤ k) (g0 : 0 ≤ γ) (H : BM W P)
    {y : Phase (Rn k) × Rn k → Ω → ℝ → Rn k × Rn k}
    (hy : ∀ q ω, Sol (lift s₁) γ √(2 * γ) (W ω) (fun t => (y q ω t).1) (fun t => (y q ω t).2) ∧ y q ω 0 = GelMain.start q) (t : ℝ≥0)
    (my : Measurable fun p : (Phase (Rn k) × Rn k) × Ω => y p.1 p.2 t) (i : Fin k) :
    (Eq0 l k P).map (fun p => co y i p t) = (law l).prod (stdGaussian ℝ) := by
  haveI := T.prob
  haveI := (prodTar (k := k) T).prob
  have m : Measurable (Prod.map (fun x : Rn k => x i) fun x : Rn k => x i) := (coord_meas i).prodMap (coord_meas i)
  have e : (fun p => co y i p t) = Prod.map (fun x : Rn k => x i) (fun x : Rn k => x i) ∘ fun p => y p.1 p.2 t := rfl
  have q : (Eq0 l k P).map (fun p => y p.1 p.2 t) = (law (sumU l : Rn k → ℝ)).prod (stdGaussian (Rn k)) :=
    equi_law (prodTar T) (by rw [finrank_euclideanSpace_fin]; omega) g0 H hy t.2 my
  rw [e, ← Measure.map_map m my, q, ← Measure.map_prod_map _ _ (coord_meas i) (coord_meas i), law_coord T i, std_coord i]

open GelCoord GelMany GelIndep GelEx GelRay in
/-- **Product targets in equilibrium.** For every one-dimensional target with a Lipschitz score, every `k ≥ 2` and every friction `γ ≥ 0` there are a
Brownian motion `W` in `ℝ^k` and solutions `y = (X, V)` of the Langevin equation with these properties. The coordinates `(X_i, V_i)` of the
solution are independent, each of them has the law `π₁ ⊗ N(0, 1)` at all times, and the coordinate `i` of the ray tracer, which starts with the law
`π ⊗ Unif` and uses the scaled increments of `W`, differs from `(X_i, V_i)` by at most `C (1/k + h²)` in the mean square. -/
theorem equi_copies {k : ℕ} {l s₁ : ℝ → ℝ} (T : Tar l s₁ M) (hk : 2 ≤ k) (g0 : 0 ≤ γ) : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
    (W : Ω → ℝ → Rn k) (y : Phase (Rn k) × Rn k → Ω → ℝ → Rn k × Rn k), IsProbabilityMeasure P ∧ BM W P ∧
      (∀ q ω, Sol (lift s₁) γ √(2 * γ) (W ω) (fun t => (y q ω t).1) (fun t => (y q ω t).2) ∧ y q ω 0 = GelMain.start q) ∧
        iIndepFun (co y) (Eq0 l k P) ∧ (∀ (i : Fin k) (t : ℝ≥0), (Eq0 l k P).map (fun p => co y i p t) = (law l).prod (stdGaussian ℝ)) ∧
          ∀ (h : ℝ) (n : ℕ) (T₀ : ℝ) (i : Fin k), 0 < h → h ≤ 1 → n * h ≤ T₀ →
            ∫⁻ q, ∫⁻ ω, ENNReal.ofReal (((run (ray (lift s₁) h √(2 * γ / h)) q.1 (nz h (W ω)) n).1 i - (y q ω (n * h)).1 i) ^ 2 +
                (√k * ((run (ray (lift s₁) h √(2 * γ / h)) q.1 (nz h (W ω)) n).2 : Rn k) i - (y q ω (n * h)).2 i) ^ 2) ∂P
              ∂((law (sumU l)).prod (unif (Rn k))).prod (stdGaussian (Rn k)) ≤ ENNReal.ofReal (cL M γ T₀ * (1 / k + h ^ 2)) := by
  haveI := (prodTar (k := k) T).prob
  obtain ⟨Ω, i, P, W, y, hP, H, hy, my⟩ := exists_langevin (prodTar (k := k) T) γ
  refine ⟨Ω, i, P, W, y, hP, H, hy, (copies_sol T hk H hy).1, fun i t => coord_law T hk g0 H hy t (my t) i, fun h n T₀ i h0 h1 hn => ?_⟩
  have r := product_langevin T hk g0 H h0 h1 hn (κ := 1) (μ := (law (sumU l)).prod (unif (Rn k))) (by rw [one_smul]) (equi_sym T hk) hy i
  rwa [one_mul] at r

end RTS.GelStat
