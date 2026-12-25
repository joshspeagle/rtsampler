import RTS.Langevin.CoordinateTimes.RunAverageCost

/-!
# The average over a run for a target with any center (paper: `cor:attained`)

`pstep` is one step of the chain without refresh in the coordinates of the paper. The target is `N(c, I_D)`, the arc step is
`η = √D h`, and the kick has the field `(D-1)⁻¹ a`, where `a = -(y - c) + σ ζ` is the answer of the oracle at the midpoint `y`.

* `prun_eq`: the chain from `c + √D X` is `c + √D X_k`, where `X_k` is the scaled chain for the center zero.
* `pstart_eq`: the start `x ~ N(c, I_D)` with a uniform direction is the image of the scaled start `gstart`.
* `moments`: the average of the first `n` positions along `e` has the mean `⟪e, c⟫` and the variance of the chain for the center zero.
* `attained`: `cor:attained` as printed, for every center `c`, with `h = 2 γₙ B/σ₁²` and `σ = σ₁/√B`.
-/

open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.RevFCenter

open Sampler NoisyStep StepMoments CoordPath IatNear IatCorr IatAttain

section chain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- One step for the target `N(c, I_D)`: a drift to the midpoint, a kick with the answer of the oracle there, and a drift. -/
noncomputable def pstep (η σ D : ℝ) (c : E) (s : E × Dir E) (ζ : E) : E × Dir E :=
  let y := s.1 + (η / 2) • (s.2 : E)
  let u := KK (η • ((D - 1)⁻¹ • (-(y - c) + σ • ζ))) s.2
  (y + (η / 2) • (u : E), u)

/-- The chain from the state `s`. A step uses the first vector of a pair of normal vectors. -/
noncomputable def prun (η σ D : ℝ) (c : E) (s : E × Dir E) (ω : ℕ → E × E) : ℕ → E × Dir E :=
  run (fun p : (E × Dir E) × (E × E) => pstep η σ D c p.1 p.2.1) s ω

/-- The state `(c + d X, u)` of the paper for the scaled state `(X, u)`. -/
noncomputable def place (d : ℝ) (c : E) (s : E × Dir E) : E × Dir E := (c + d • s.1, s.2)

theorem nrm_self (u : Dir E) : nrm u (u : E) = u := by
  have hu : (u : E) ≠ 0 := by rw [← norm_ne_zero_iff, unit_dir]; exact one_ne_zero
  apply Subtype.ext
  rw [nrm_coe hu, unit_dir, inv_one, one_smul]

theorem pstep_eq {d : ℝ} (d0 : d ≠ 0) (h σ : ℝ) (c : E) (s : E × Dir E) (ω : E × E) :
    pstep (d * h) σ (d ^ 2) c (place d c s) ω.1 = place d c (step h σ d (d ^ 2 / (d ^ 2 - 1)) 0 s ω) := by
  have k : KK ((d * h) • ((d ^ 2 - 1)⁻¹ • (-(c + d • s.1 + (d * h / 2) • (s.2 : E) - c) + σ • ω.1))) s.2 =
      dirK h σ d (d ^ 2 / (d ^ 2 - 1)) s.1 s.2 ω.1 := by
    have e1 : σ • ω.1 = d • ((σ / d) • ω.1) := by rw [smul_smul]; congr 1; field_simp
    have e : -(c + d • s.1 + (d * h / 2) • (s.2 : E) - c) + σ • ω.1 =
        d • (-(s.1 + (h / 2) • (s.2 : E)) + (σ / d) • ω.1) := by rw [e1]; module
    rw [dirK, mid, e, smul_smul, smul_smul]
    congr 2
    ring
  change (c + d • s.1 + (d * h / 2) • (s.2 : E) + (d * h / 2) •
      (KK ((d * h) • ((d ^ 2 - 1)⁻¹ • (-(c + d • s.1 + (d * h / 2) • (s.2 : E) - c) + σ • ω.1))) s.2 : E),
    KK ((d * h) • ((d ^ 2 - 1)⁻¹ • (-(c + d • s.1 + (d * h / 2) • (s.2 : E) - c) + σ • ω.1))) s.2) = _
  rw [k, place, step, zero_smul, add_zero, nrm_self, mid]
  refine Prod.ext ?_ rfl
  change c + d • s.1 + (d * h / 2) • (s.2 : E) + (d * h / 2) • (dirK h σ d (d ^ 2 / (d ^ 2 - 1)) s.1 s.2 ω.1 : E) =
    c + d • (s.1 + (h / 2) • (s.2 : E) + (h / 2) • (dirK h σ d (d ^ 2 / (d ^ 2 - 1)) s.1 s.2 ω.1 : E))
  module

/-- **The chain for the target `N(c, I_D)` is a translate** of the chain for `N(0, I_D)`, for every value of the noise. -/
theorem prun_eq {d : ℝ} (d0 : d ≠ 0) (h σ : ℝ) (c : E) (s : E × Dir E) (ω : ℕ → E × E) (k : ℕ) :
    prun (d * h) σ (d ^ 2) c (place d c s) ω k = place d c (run (Φ h σ d (d ^ 2 / (d ^ 2 - 1)) 0) s ω k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change pstep (d * h) σ (d ^ 2) c (prun (d * h) σ (d ^ 2) c (place d c s) ω k) (ω k).1 = _
    rw [ih, pstep_eq d0]
    rfl

end chain

section start

variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The start `x ~ N(c, I_D)` with a uniform direction that is independent of `x`. -/
noncomputable def pstart (c : E) : Measure (E × Dir E) := ((stdGaussian E).map fun y => c + y).prod (unif E)

theorem measurable_place (d : ℝ) (c : E) : Measurable (place d c : E × Dir E → E × Dir E) := by
  unfold place; fun_prop

theorem pstart_eq [Nontrivial E] (c : E) : pstart E c = (gstart E).map (place √(Module.finrank ℝ E : ℝ) c) := by
  have D0 : √(Module.finrank ℝ E : ℝ) ≠ 0 :=
    (sqrt_pos.mpr (by exact_mod_cast Module.finrank_pos (R := ℝ) (M := E))).ne'
  have m : Measurable fun x : E => c + √(Module.finrank ℝ E : ℝ) • x := by fun_prop
  haveI : IsProbabilityMeasure ((stdGaussian E).map fun y => (√(Module.finrank ℝ E : ℝ))⁻¹ • y) :=
    (Measure.isProbabilityMeasure_map_iff (meas_scale E).aemeasurable).mpr inferInstance
  have e : (place √(Module.finrank ℝ E : ℝ) c : E × Dir E → E × Dir E) =
      Prod.map (fun x : E => c + √(Module.finrank ℝ E : ℝ) • x) id := rfl
  have a : ((stdGaussian E).map fun y => (√(Module.finrank ℝ E : ℝ))⁻¹ • y).map
      (fun x : E => c + √(Module.finrank ℝ E : ℝ) • x) = (stdGaussian E).map fun y => c + y := by
    rw [Measure.map_map m (meas_scale E)]
    congr 1
    funext y
    simp only [Function.comp_apply]
    rw [smul_smul, mul_inv_cancel₀ D0, one_smul]
  unfold pstart gstart
  rw [e, ← Measure.map_prod_map _ _ m measurable_id, a, Measure.map_id]

end start

/-- **Mean and variance of the average over a run for the target `N(c, I_D)`**: the mean is the center, and the variance is that of the
scaled chain for the center zero. -/
theorem moments {h : ℝ} (h0 : 0 < h) (σ : ℝ) {N n : ℕ} (N16 : 16 ≤ N) (n0 : n ≠ 0) (e c : EuclideanSpace ℝ (Fin N)) :
    let P := (pstart (EuclideanSpace ℝ (Fin N)) c).prod (seqL (NL (EuclideanSpace ℝ (Fin N))))
    let xbar := fun p : (EuclideanSpace ℝ (Fin N) × Dir (EuclideanSpace ℝ (Fin N))) ×
        (ℕ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) =>
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ⟪e, (prun (√(N : ℝ) * h) σ N c p.1 p.2 i).1⟫
    ∫ p, xbar p ∂P = ⟪e, c⟫ ∧ Var[xbar; P] =
      Var[fun p => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, coord h σ √(N : ℝ) ((N : ℝ) / ((N : ℝ) - 1)) 0 e i p;
        (gstart (EuclideanSpace ℝ (Fin N))).prod (seqL (NL (EuclideanSpace ℝ (Fin N))))] := by
  have n1 : (n : ℝ) ≠ 0 := by exact_mod_cast n0
  have fr : Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = N := finrank_euclideanSpace_fin
  haveI : Nontrivial (EuclideanSpace ℝ (Fin N)) := Module.finrank_pos_iff.mp (by rw [fr]; omega)
  haveI := gstart_prob (EuclideanSpace ℝ (Fin N))
  have N0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have d0 : √(N : ℝ) ≠ 0 := (sqrt_pos.mpr N0).ne'
  have dd : √(N : ℝ) ^ 2 = N := sq_sqrt N0.le
  intro P xbar
  let P0 := (gstart (EuclideanSpace ℝ (Fin N))).prod (seqL (NL (EuclideanSpace ℝ (Fin N))))
  let T : (EuclideanSpace ℝ (Fin N) × Dir (EuclideanSpace ℝ (Fin N))) × (ℕ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) →
    (EuclideanSpace ℝ (Fin N) × Dir (EuclideanSpace ℝ (Fin N))) × (ℕ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) :=
      Prod.map (place √(N : ℝ) c) id
  have mT : Measurable T := (measurable_place _ _ _).prodMap measurable_id
  have hP : P = P0.map T := by
    have a := pstart_eq (EuclideanSpace ℝ (Fin N)) c
    rw [fr] at a
    change (pstart (EuclideanSpace ℝ (Fin N)) c).prod _ = _
    rw [a, ← Measure.map_prod_map _ _ (measurable_place _ _ _) measurable_id, Measure.map_id]
  let g : (EuclideanSpace ℝ (Fin N) × Dir (EuclideanSpace ℝ (Fin N))) × (ℕ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) → ℝ :=
    fun p => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, coord h σ √(N : ℝ) ((N : ℝ) / ((N : ℝ) - 1)) 0 e i p
  have mg : Measurable g := (Finset.measurable_fun_sum _ fun i _ => measurable_coord e i).const_mul _
  have fx : ∀ p, xbar (T p) = ⟪e, c⟫ + g p := fun p => by
    have a : ∀ i, ⟪e, (prun (√(N : ℝ) * h) σ N c (T p).1 (T p).2 i).1⟫ =
        ⟪e, c⟫ + coord h σ √(N : ℝ) ((N : ℝ) / ((N : ℝ) - 1)) 0 e i p := fun i => by
      have b := prun_eq d0 h σ c p.1 p.2 i
      rw [dd] at b
      change ⟪e, (prun (√(N : ℝ) * h) σ N c (place √(N : ℝ) c p.1) p.2 i).1⟫ = _
      rw [b, place, inner_add_right, inner_smul_right]
      rfl
    change (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ⟪e, (prun (√(N : ℝ) * h) σ N c (T p).1 (T p).2 i).1⟫ = _
    simp only [a, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [mul_add, inv_mul_cancel_left₀ n1]
  -- `xbar` is measurable, because `T` has a measurable inverse
  have mx : Measurable xbar := by
    let T' : (EuclideanSpace ℝ (Fin N) × Dir (EuclideanSpace ℝ (Fin N))) × (ℕ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) →
        (EuclideanSpace ℝ (Fin N) × Dir (EuclideanSpace ℝ (Fin N))) × (ℕ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) :=
      fun q => (((√(N : ℝ))⁻¹ • (q.1.1 - c), q.1.2), q.2)
    have mT' : Measurable T' := by fun_prop
    have inv : ∀ q, T (T' q) = q := fun q => by
      refine Prod.ext (Prod.ext ?_ rfl) rfl
      change c + √(N : ℝ) • ((√(N : ℝ))⁻¹ • (q.1.1 - c)) = q.1.1
      rw [smul_smul, mul_inv_cancel₀ d0, one_smul, add_sub_cancel]
    have e1 : xbar = fun q => ⟪e, c⟫ + g (T' q) := funext fun q => by rw [← fx, inv]
    rw [e1]
    exact measurable_const.add (mg.comp mT')
  have ie : Integrable (fun s : EuclideanSpace ℝ (Fin N) × Dir (EuclideanSpace ℝ (Fin N)) => exp (2 * ‖s.1‖))
      (gstart (EuclideanSpace ℝ (Fin N))) := by
    refine ⟨(measurable_exp.comp ((measurable_norm.comp measurable_fst).const_mul 2)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun s => (exp_pos _).le)]
    exact (gstart_exp _ (by rw [fr]; exact N16)).trans_lt ENNReal.ofReal_lt_top
  have ic : ∀ i, Integrable (coord h σ √(N : ℝ) ((N : ℝ) / ((N : ℝ) - 1)) 0 e i) P0 := fun i =>
    (IatStart.memLp_run h0 ie e i).integrable one_le_two
  have ig : Integrable g P0 := (integrable_finsetSum _ fun i _ => ic i).const_mul _
  have mean : ∫ p, g p ∂P0 = 0 := by
    change ∫ p, (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, coord h σ √(N : ℝ) ((N : ℝ) / ((N : ℝ) - 1)) 0 e i p ∂P0 = 0
    rw [integral_const_mul, integral_finsetSum _ fun i _ => ic i,
      Finset.sum_eq_zero fun i _ => IatStart.mean_run (gstart_inv _) e i, mul_zero]
  constructor
  · rw [hP, integral_map mT.aemeasurable mx.aestronglyMeasurable]
    simp only [fx]
    rw [integral_add (integrable_const _) ig, mean, add_zero, integral_const, probReal_univ, one_smul]
  · rw [hP, variance_map mx.aemeasurable mT.aemeasurable]
    have e1 : xbar ∘ T = fun p => ⟪e, c⟫ + g p := funext fx
    rw [e1, variance_const_add mg.aestronglyMeasurable]

/-- The noise level of the oracle at the step `h = 2 γₙ B/σ₁²`. -/
theorem level {γn h B σ1 : ℝ} (hγ : 0 < γn) (h0 : 0 < h) (hB : 0 < B) (hσ1 : 0 < σ1) (hh : h = 2 * γn * B / σ1 ^ 2) :
    σ1 / √B = √(2 * γn / h) := by
  have a : (σ1 / √B) ^ 2 = √(2 * γn / h) ^ 2 := by
    rw [div_pow, sq_sqrt hB.le, sq_sqrt (by positivity), hh]; field_simp
  exact (pow_left_inj₀ (by positivity) (sqrt_nonneg _) two_ne_zero).mp a

/-- **`cor:attained`** as printed. The average `xbar` of the first `n` positions along the unit vector `e` has the mean `⟪e, c⟫`
at every center `c`, and `n B Var(xbar)` is within `ε σ₁²` of `σ₁²`. -/
theorem attained {γn : ℝ} (hγ : 0 < γn) {ε : ℝ} (hε : 0 < ε) : ∃ h1, 0 < h1 ∧ ∀ h, 0 < h → h ≤ h1 →
    ∃ N₀ n₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ n : ℕ, n₀ ≤ n → ∀ e c : EuclideanSpace ℝ (Fin N), ‖e‖ = 1 →
    ∀ B σ1 : ℝ, 0 < B → 0 < σ1 → h = 2 * γn * B / σ1 ^ 2 →
      let P := (pstart (EuclideanSpace ℝ (Fin N)) c).prod (seqL (NL (EuclideanSpace ℝ (Fin N))))
      let xbar := fun p : (EuclideanSpace ℝ (Fin N) × Dir (EuclideanSpace ℝ (Fin N))) ×
          (ℕ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) =>
        (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ⟪e, (prun (√(N : ℝ) * h) (σ1 / √B) N c p.1 p.2 i).1⟫
      ∫ p, xbar p ∂P = ⟪e, c⟫ ∧ |n * B * Var[xbar; P] - σ1 ^ 2| ≤ ε * σ1 ^ 2 := by
  obtain ⟨h1, h10, H⟩ := IatAttain.attained hγ hε
  refine ⟨h1, h10, fun h h0 hle => ?_⟩
  have s2 : √(2 * γn / h) ^ 2 = 2 * γn / h := sq_sqrt (by positivity)
  obtain ⟨N₀, n₀, K⟩ := H h √(2 * γn / h) h0 hle (by positivity) (by rw [s2]; field_simp)
  refine ⟨max N₀ 16, max n₀ 1, fun N hN n hn e c he B σ1 hB hσ1 hh => ?_⟩
  have sB := level hγ h0 hB hσ1 hh
  have n1 : 1 ≤ n := le_of_max_le_right hn
  obtain ⟨m1, m2⟩ := moments h0 √(2 * γn / h) (le_of_max_le_right hN) (by omega : n ≠ 0) e c
  have k2 := (K N (le_of_max_le_left hN) n (le_of_max_le_left hn) e he B σ1 hB (by rw [← sB, div_pow, sq_sqrt hB.le])).2
  rw [sB]
  refine ⟨m1, ?_⟩
  rw [m2, mul_comm]
  exact k2

end RTS.RevFCenter
