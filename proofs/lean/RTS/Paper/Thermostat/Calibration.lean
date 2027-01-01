import RTS.Paper.Thermostat.AnyErrors
import RTS.Paper.Thermostat.NormalMoments
import RTS.Paper.Thermostat.StationaryLaw

/-!
# The conclusion of the step rule (`thm:rule`, `thm:automatic`)

**Definition.** `Calibrated` is the conclusion of Theorem 6 and of part (i) of Theorem 7. The chain has exactly one stationary distribution.
Its mean is exact, and its covariance matrices of the positions and of the velocities are bounded by multiples of `H⁻¹` and of `I`. The
means and the covariance matrices converge geometrically (`Geometric`) to those of this distribution from every start. `Calibrated.converge` is
the same without the rate.

**Technical part.** `calibrated_of_forms` proves it from inequalities between quadratic forms, which are the conditions of
`AnyError.HalfLaw.band` in the archive.
-/

open MeasureTheory ProbabilityTheory Finset Real Filter Topology
open scoped RealInnerProductSpace
open RTS.AnyError (gen)

namespace RTS.Paper.Thermostat

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {J ι : Type*} [Fintype J] [MeasurableSpace ι]

/-- **Geometric convergence**: `|x k - l| ≤ C ρ^k` for all `k`, with one number `C` and one number `ρ < 1`. -/
def Geometric {F : Type*} [NormedAddCommGroup F] (x : ℕ → F) (l : F) : Prop :=
  ∃ C ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ k, ‖x k - l‖ ≤ C * ρ ^ k

/-- **The conclusion of the step rule** at the step size `h`, for the stationary distribution `μ` and the factors `lo`, `up` and `vel`. -/
structure Calibrated (J : Type*) [Fintype J] (p : Measure ι) [IsProbabilityMeasure p] (H Hinv : E →L[ℝ] E) (m : E) (ζ : ι → E) (γ h : ℝ)
    (lo up vel : ℝ) (μ : Measure (State E)) : Prop where
  /-- The chain has exactly one stationary distribution `μ`, -/
  only : OnlyStationary (step (J := J) h γ (normalScore H m ζ)) (drawLaw J E p) μ
  /-- its second moments are finite, -/
  finite : MemLp id 2 μ
  /-- the mean of the position is the posterior mean, -/
  mean : ∫ z, z.1 ∂μ = m
  /-- and the mean of the velocity is zero. -/
  mean_velocity : ∫ z, z.2 ∂μ = 0
  /-- The covariance matrix of the positions lies between `lo H⁻¹` and `up H⁻¹`, -/
  positions : lo • Hinv ≤ covMatrix μ Prod.fst ∧ covMatrix μ Prod.fst ≤ up • Hinv
  /-- and the covariance matrix of the velocities lies between `lo I` and `vel I`. -/
  velocities : lo • (1 : E →L[ℝ] E) ≤ covMatrix μ Prod.snd ∧ covMatrix μ Prod.snd ≤ vel • (1 : E →L[ℝ] E)
  /-- From every start with finite second moments the second moments stay finite, and the covariance matrices and the means of the positions
  and of the velocities converge geometrically to those of `μ`. -/
  geometric : ∀ start : Measure (State E), IsProbabilityMeasure start → MemLp id 2 start →
    (∀ k, MemLp (state h γ (normalScore H m ζ) k) 2 (runLaw J p start)) ∧
    Geometric (fun k => covMatrix (runLaw J p start) fun ω => (state h γ (normalScore H m ζ) k ω).1) (covMatrix μ Prod.fst) ∧
    Geometric (fun k => covMatrix (runLaw J p start) fun ω => (state h γ (normalScore H m ζ) k ω).2) (covMatrix μ Prod.snd) ∧
    Geometric (fun k => ∫ ω, (state h γ (normalScore H m ζ) k ω).1 ∂runLaw J p start) m ∧
    Geometric (fun k => ∫ ω, (state h γ (normalScore H m ζ) k ω).2 ∂runLaw J p start) 0

/-! ### Geometric convergence -/

namespace Geometric

variable {F G : Type*} [NormedAddCommGroup F] [NormedAddCommGroup G] {x y : ℕ → F} {l l' : F}

theorem tendsto (hx : Geometric x l) : Tendsto x atTop (𝓝 l) := by
  obtain ⟨C, ρ, ρ0, ρ1, b⟩ := hx
  have lim : Tendsto (fun k : ℕ => C * ρ ^ k) atTop (𝓝 0) := by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ρ0.le ρ1).const_mul C
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) b lim)

theorem const (l : F) : Geometric (fun _ => l) l := ⟨0, 1 / 2, by norm_num, by norm_num, by simp⟩

theorem add (hx : Geometric x l) (hy : Geometric y l') : Geometric (fun k => x k + y k) (l + l') := by
  obtain ⟨C, ρ, ρ0, ρ1, b⟩ := hx
  obtain ⟨D, σ, σ0, σ1, d⟩ := hy
  have C0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (b 0)
  have D0 : 0 ≤ D := by simpa using (norm_nonneg _).trans (d 0)
  refine ⟨C + D, max ρ σ, lt_max_of_lt_left ρ0, max_lt ρ1 σ1, fun k => ?_⟩
  rw [add_sub_add_comm, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ((b k).trans ?_) ((d k).trans ?_))
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ρ0.le (le_max_left _ _) k) C0
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ σ0.le (le_max_right _ _) k) D0

/-- Linear maps preserve geometric convergence. -/
theorem map [NormedSpace ℝ F] [NormedSpace ℝ G] (hx : Geometric x l) (T : F →L[ℝ] G) : Geometric (fun k => T (x k)) (T l) := by
  obtain ⟨C, ρ, ρ0, ρ1, b⟩ := hx
  refine ⟨‖T‖ * C, ρ, ρ0, ρ1, fun k => ?_⟩
  rw [← map_sub, mul_assoc]
  exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (b k) (norm_nonneg _))

theorem sub [NormedSpace ℝ F] (hx : Geometric x l) (hy : Geometric y l') : Geometric (fun k => x k - y k) (l - l') := by
  simpa [sub_eq_add_neg] using hx.add (hy.map (-ContinuousLinearMap.id ℝ F))

theorem const_mul {x : ℕ → ℝ} {l : ℝ} (hx : Geometric x l) (c : ℝ) : Geometric (fun k => c * x k) (c * l) :=
  hx.map (c • ContinuousLinearMap.id ℝ ℝ)

theorem smul_const [NormedSpace ℝ F] {x : ℕ → ℝ} {l : ℝ} (hx : Geometric x l) (v : F) : Geometric (fun k => x k • v) (l • v) :=
  hx.map (ContinuousLinearMap.toSpanSingleton ℝ v)

theorem sum {α : Type*} (s : Finset α) {x : α → ℕ → F} {l : α → F} (h : ∀ i, Geometric (x i) (l i)) :
    Geometric (fun k => ∑ i ∈ s, x i k) (∑ i ∈ s, l i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (0 : F)
  | insert i s hi ih => simp only [sum_insert hi]; exact (h i).add ih

/-- A quantity of a fixed point of `T` is the limit of this quantity along the iterates of `T`. -/
theorem fixed {α : Type*} {T : α → α} {a : α} (inv : T a = a) {φ : α → F} (h : Geometric (fun k => φ (T^[k] a)) l) : φ a = l := by
  simp only [Function.iterate_fixed inv] at h
  exact tendsto_nhds_unique tendsto_const_nhds h.tendsto

/-- A sequence tends to zero geometrically if its squares do. -/
theorem of_sq {x : ℕ → ℝ} (h : Geometric (fun k => x k ^ 2) 0) : Geometric x 0 := by
  obtain ⟨C, ρ, ρ0, ρ1, b⟩ := h
  refine ⟨√C, √ρ, sqrt_pos.mpr ρ0, (sqrt_lt' one_pos).mpr (by simpa using ρ1), fun k => ?_⟩
  have C0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (b 0)
  refine le_of_sq_le_sq ?_ (by positivity)
  have := b k
  rw [mul_pow, sq_sqrt C0, ← pow_mul, mul_comm k, pow_mul, sq_sqrt ρ0.le]
  simpa using this

end Geometric

omit [MeasurableSpace E] [BorelSpace E] in
/-- Vectors converge geometrically if their components do. -/
theorem geometric_of_inner {x : ℕ → E} {y : E} (h : ∀ a, Geometric (fun k => ⟪a, x k⟫) ⟪a, y⟫) : Geometric x y := by
  have e : ∀ x : E, x = ∑ i, ⟪stdOrthonormalBasis ℝ E i, x⟫ • stdOrthonormalBasis ℝ E i :=
      fun x => ((stdOrthonormalBasis ℝ E).sum_repr' x).symm
  rw [e y, show x = fun k => ∑ i, ⟪stdOrthonormalBasis ℝ E i, x k⟫ • stdOrthonormalBasis ℝ E i from funext fun k => e (x k)]
  exact .sum _ fun i => (h _).smul_const _

omit [MeasurableSpace E] [BorelSpace E] in
/-- Symmetric matrices converge geometrically if their quadratic forms do. -/
theorem geometric_of_forms {A : ℕ → E →L[ℝ] E} {S : E →L[ℝ] E} (sA : ∀ k x y, ⟪A k x, y⟫ = ⟪x, A k y⟫) (sS : ∀ x y, ⟪S x, y⟫ = ⟪x, S y⟫)
    (h : ∀ a, Geometric (fun k => ⟪a, A k a⟫) ⟪a, S a⟫) : Geometric A S := by
  rw [sum_forms sS, show A = _ from funext fun k => sum_forms (sA k)]
  exact .sum _ fun j => .sum _ fun i => (((h _).sub (h _)).const_mul _).smul_const _

/-! ### Means and covariance matrices of one component of the state -/

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The variance of a component `f` of the state, for a distribution with finite second moments around `(m, 0)`. -/
theorem component_var {m c : E} {f : State E → E} {j : E → State E} (hj : ∀ a z, NoiseLimit.lin m (j a) z = ⟪a, f z⟫ - ⟪a, c⟫)
    {Y : Measure (State E)} (hY : NoiseLimit.Fin2 m Y) (a : E) : MemLp (fun z => ⟪a, f z⟫) 2 Y ∧
      Var[fun z => ⟪a, f z⟫; Y] = ∫ z, NoiseLimit.lin m (j a) z ^ 2 ∂Y - (∫ z, NoiseLimit.lin m (j a) z ∂Y) ^ 2 ∧
      ∫ z, ⟪a, f z⟫ ∂Y = ∫ z, NoiseLimit.lin m (j a) z ∂Y + ⟪a, c⟫ := by
  have := hY.1
  have e : (fun z => ⟪a, f z⟫) = fun z => NoiseLimit.lin m (j a) z + ⟪a, c⟫ := funext fun z => by rw [hj]; ring
  have l := hY.2 (j a)
  refine ⟨by rw [e]; exact l.add (memLp_const _), ?_, ?_⟩
  · rw [e, variance_add_const l.aestronglyMeasurable, variance_eq_sub l]; rfl
  · rw [e, integral_add (l.integrable one_le_two) (integrable_const _)]; simp

/-- **From the second moments of the archive to means and covariance matrices**, for one component `f` of the state. The random vectors `Z
k` have the distributions `Y k`, and `μ` is a distribution whose mean is zero around `(m, 0)`. -/
theorem component_limit {m c : E} {f : State E → E} (mf : Measurable f) {j : E → State E}
    (hj : ∀ a z, NoiseLimit.lin m (j a) z = ⟪a, f z⟫ - ⟪a, c⟫) {μ : Measure (State E)} (hμ : NoiseLimit.Fin2 m μ)
    (μ0 : ∀ z, ∫ w, NoiseLimit.lin m z w ∂μ = 0) :
    ∫ z, f z ∂μ = c ∧ (∀ a, ⟪a, covMatrix μ f a⟫ = ∫ w, NoiseLimit.lin m (j a) w ^ 2 ∂μ) ∧
    ∀ {Ω : Type _} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → State E}, (∀ k, Measurable (Z k)) →
      (∀ k, NoiseLimit.Fin2 m (P.map (Z k))) → (∀ z, Geometric (fun k => (∫ w, NoiseLimit.lin m z w ∂P.map (Z k)) ^ 2) 0) →
      (∀ a, Geometric (fun k => ∫ w, NoiseLimit.lin m (j a) w ^ 2 ∂P.map (Z k)) (∫ w, NoiseLimit.lin m (j a) w ^ 2 ∂μ)) →
      (∀ k, MemLp (fun ω => f (Z k ω)) 2 P) ∧ Geometric (fun k => covMatrix P fun ω => f (Z k ω)) (covMatrix μ f) ∧
        Geometric (fun k => ∫ ω, f (Z k ω) ∂P) c := by
  have := hμ.1
  have cμ := component_var hj hμ
  have lμ : MemLp f 2 μ := memLp_of_forms fun a => (cμ a).1
  have form : ∀ a, ⟪a, covMatrix μ f a⟫ = ∫ w, NoiseLimit.lin m (j a) w ^ 2 ∂μ := fun a => by
    rw [covMatrix_form lμ, (cμ a).2.1, μ0]; ring
  refine ⟨ext_inner_left ℝ fun a => ?_, form, fun {Ω _ P _ Z} mZ f2 t0 t2 => ?_⟩
  · rw [← integral_inner (lμ.integrable one_le_two), (cμ a).2.2, μ0, zero_add]
  have cZ := fun k a => component_var hj (f2 k) a
  have lZ : ∀ k, MemLp (fun ω => f (Z k ω)) 2 P := fun k => memLp_of_forms fun a =>
    ((memLp_map_measure_iff ((measurable_const.inner mf).aestronglyMeasurable) (mZ k).aemeasurable).mp (cZ k a).1)
  refine ⟨lZ, geometric_of_forms (fun k => covMatrix_sym (lZ k)) (covMatrix_sym lμ) fun a => ?_, geometric_of_inner fun a => ?_⟩
  · have v : ∀ k, ⟪a, covMatrix P (fun ω => f (Z k ω)) a⟫ = ∫ w, NoiseLimit.lin m (j a) w ^ 2 ∂P.map (Z k) -
        (∫ w, NoiseLimit.lin m (j a) w ∂P.map (Z k)) ^ 2 := fun k => by
      rw [covMatrix_form (lZ k), ← (cZ k a).2.1, variance_map ((measurable_const.inner mf).aemeasurable) (mZ k).aemeasurable]; rfl
    simp only [v, form]
    simpa using (t2 a).sub (t0 (j a))
  · have v : ∀ k, ⟪a, ∫ ω, f (Z k ω) ∂P⟫ = ∫ w, NoiseLimit.lin m (j a) w ∂P.map (Z k) + ⟪a, c⟫ := fun k => by
      rw [← integral_inner ((lZ k).integrable one_le_two), ← (cZ k a).2.2,
        integral_map (mZ k).aemeasurable (measurable_const.inner mf).aestronglyMeasurable]
    simp only [v]
    simpa using (t0 (j a)).of_sq.add (.const ⟪a, c⟫)

/-! ### The conclusion from the archive -/

variable {p : Measure ι} [IsProbabilityMeasure p] {H Hinv : E →L[ℝ] E} {m : E} {ζ : ι → E} {γ h q t L a : ℝ}

/-- The distribution of the state after `k` steps for errors with any law. -/
theorem state_gen (mζ : Measurable ζ) (hζ : MemLp ζ 2 p) (mean0 : ∫ i, ζ i ∂p = 0) (hB : 2 ≤ Fintype.card J) (start : Measure (State E))
    [IsProbabilityMeasure start] (k : ℕ) : (runLaw J p start).map (state h γ (normalScore H m ζ) k) =
      (gen (Measure.pi fun _ : J => p) (fun β : J → ι => halfCov h fun j => ζ (β j)) (fun β => halfMean fun j => ζ (β j)) H m h
        (exp (-γ * h)) √(1 - exp (-2 * γ * h)))^[k] start := by
  have mS := normalStep_measurable (J := J) (H := H) (m := m) mζ hζ mean0 hB h γ
  have e : ∀ k, IsProbabilityMeasure
      ((fun X : Measure (State E) => (X.prod (drawLaw J E p)).map fun q => step h γ (normalScore H m ζ) q.1 q.2)^[k] start) ∧
      (fun X : Measure (State E) => (X.prod (drawLaw J E p)).map fun q => step h γ (normalScore H m ζ) q.1 q.2)^[k] start =
        (gen (Measure.pi fun _ : J => p) (fun β : J → ι => halfCov h fun j => ζ (β j)) (fun β => halfMean fun j => ζ (β j)) H m h
          (exp (-γ * h)) √(1 - exp (-2 * γ * h)))^[k] start := fun k => by
    induction k with
    | zero => exact ⟨‹_›, rfl⟩
    | succ k ih =>
      obtain ⟨i1, i2⟩ := ih
      simp only [Function.iterate_succ_apply']
      refine ⟨(Measure.isProbabilityMeasure_map_iff mS.aemeasurable).mpr inferInstance, ?_⟩
      rw [step_gen mζ hζ mean0 hB, i2]
  exact (law_path mS start k).trans (e k).2

/-- **The step rule in terms of matrices**, for errors with any law with finite second moments. The matrices are written as quadratic forms:
`(19/16) E X̂₁ + h² H ≼ q I` and `E X₁ ≼ t E X̂₁ + L I`. -/
theorem calibrated_of_forms (setting : Setting J p H Hinv ζ γ) (mζ : Measurable ζ) (hζ : MemLp ζ 2 p) (m : E) (h0 : 0 < h) (q0 : 0 < q)
    (q4 : q < 4)
    (noise : ∀ x, 19 / 16 * ∫ β : J → ι, ⟪cut (halfCov h fun j => ζ (β j)) x, x⟫ ∂(Measure.pi fun _ : J => p) + h ^ 2 * ⟪H x, x⟫ ≤ q *
        ‖x‖ ^ 2)
    (t0 : 0 < t) (L0 : 0 ≤ L)
    (loss : ∀ x, ∫ β : J → ι, ⟪halfCov h (fun j => ζ (β j)) x, x⟫ ∂(Measure.pi fun _ : J => p) ≤
      t * ∫ β : J → ι, ⟪cut (halfCov h fun j => ζ (β j)) x, x⟫ ∂(Measure.pi fun _ : J => p) + L * ‖x‖ ^ 2)
    (ha : t ≤ a * (1 - 3 / 16 * CutSharp.Gu (3 / 2) q)) (hL : L ≤ 4 * (1 - q / 4) ^ 2 * (a - 1) * tanh (γ * h / 2)) :
    ∃ μ, Calibrated J p H Hinv m ζ γ h (min (1 - q / 4) 0.94) a (a / (1 - q / 4)) μ := by
  have T := halfLaw (J := J) mζ hζ setting.mean_zero setting.batch h
  have B := T.band (m := m) setting.symm setting.pos' h0 setting.friction q0 q4 noise t0 L0 loss ha hL
  have one := fun (X : Measure (State E)) [SFinite X] =>
    step_gen (J := J) (h := h) (γ := γ) (H := H) (m := m) mζ hζ setting.mean_zero setting.batch X
  have law := fun (X : Measure (State E)) [IsProbabilityMeasure X] =>
    state_gen (J := J) (h := h) (γ := γ) (H := H) (m := m) mζ hζ setting.mean_zero setting.batch X
  have fin := fun (X : Measure (State E)) (hX : NoiseLimit.Fin2 m X) =>
    T.fin2_iterate (c := exp (-γ * h)) (s := √(1 - exp (-2 * γ * h))) setting.symm hX
  -- the step of the archive as a map `g` of distributions
  obtain ⟨g, hg⟩ : ∃ g, g = gen (Measure.pi fun _ : J => p) (fun β : J → ι => halfCov h fun j => ζ (β j)) (fun β => halfMean fun j => ζ (β j))
    H m h (exp (-γ * h)) √(1 - exp (-2 * γ * h)) := ⟨_, rfl⟩
  simp only [← hg] at B one law fin
  obtain ⟨⟨⟨I, S, hI, sS, bS, cS⟩, Θ, bΘ, cΘ⟩, means, μ, pμ, l2, inv, uni⟩ := B
  obtain rfl := setting.unique hI
  have fμ : NoiseLimit.Fin2 m μ := fin2 l2
  -- the means and the second moments of both components
  have mean2 : ∀ X, NoiseLimit.Fin2 m X → ∀ z, Geometric (fun k => (∫ w, NoiseLimit.lin m z w ∂g^[k] X) ^ 2) 0 := fun X hX z => by
    obtain ⟨G, ρ, ρ0, ρ1, k⟩ := means X hX z
    exact ⟨G, ρ, ρ0, ρ1, fun j => by simpa using k j⟩
  have x2 : ∀ X, NoiseLimit.Fin2 m X → ∀ u : E, Geometric (fun k => ∫ w, NoiseLimit.lin m (u, 0) w ^ 2 ∂g^[k] X) ⟪u, S u⟫ := fun X hX u => by
    obtain ⟨C, ρ, -, ρ0, ρ1, c⟩ := cS X hX
    refine ⟨C * (⟪u, I u⟫ + ⟪u, I u⟫), ρ, ρ0, ρ1, fun k => ?_⟩
    rw [mul_right_comm, Real.norm_eq_abs]
    simpa only [NoiseLimit.lin, inner_zero_left, add_zero, ← sq] using c k u u
  have v2 : ∀ X, NoiseLimit.Fin2 m X → ∀ u : E, Geometric (fun k => ∫ w, NoiseLimit.lin m (0, u) w ^ 2 ∂g^[k] X) (Θ u) := fun X hX u => by
    obtain ⟨C, ρ, -, ρ0, ρ1, c⟩ := cΘ X hX
    refine ⟨C * ‖u‖ ^ 2, ρ, ρ0, ρ1, fun k => ?_⟩
    rw [mul_right_comm, Real.norm_eq_abs]
    simpa only [NoiseLimit.lin, inner_zero_left, zero_add] using c k u
  have μ0 : ∀ z, ∫ w, NoiseLimit.lin m z w ∂μ = 0 := fun z =>
    Geometric.fixed inv (φ := fun X => ∫ w, NoiseLimit.lin m z w ∂X) (mean2 μ fμ z).of_sq
  have xμ : ∀ u : E, ∫ w, NoiseLimit.lin m (u, 0) w ^ 2 ∂μ = ⟪u, S u⟫ := fun u =>
    Geometric.fixed inv (φ := fun X => ∫ w, NoiseLimit.lin m (u, 0) w ^ 2 ∂X) (x2 μ fμ u)
  have vμ : ∀ u : E, ∫ w, NoiseLimit.lin m (0, u) w ^ 2 ∂μ = Θ u := fun u =>
    Geometric.fixed inv (φ := fun X => ∫ w, NoiseLimit.lin m (0, u) w ^ 2 ∂X) (v2 μ fμ u)
  obtain ⟨e1, f1, c1⟩ := component_limit (m := m) (c := m) (f := Prod.fst) measurable_fst (j := fun u : E => (u, 0))
    (fun u z => by simp [NoiseLimit.lin, inner_sub_right]) fμ μ0
  obtain ⟨e2, f2, c2⟩ := component_limit (m := m) (c := 0) (f := Prod.snd) measurable_snd (j := fun u : E => (0, u))
    (fun u z => by simp [NoiseLimit.lin]) fμ μ0
  have sc : ∀ (c : ℝ) (x y : E), ⟪(c • I) x, y⟫ = ⟪x, (c • I) y⟫ := fun c x y => by
    change ⟪c • I x, y⟫ = ⟪x, c • I y⟫
    rw [real_inner_smul_left, real_inner_smul_right, setting.symC]
  have s1 : ∀ (c : ℝ) (x y : E), ⟪(c • (1 : E →L[ℝ] E)) x, y⟫ = ⟪x, (c • (1 : E →L[ℝ] E)) y⟫ := fun c x y => by
      simp [real_inner_smul_left, real_inner_smul_right]
  have o1 : ∀ (c : ℝ) (x : E), ⟪x, (c • (1 : E →L[ℝ] E)) x⟫ = c * ‖x‖ ^ 2 := fun c x => by simp [real_inner_smul_right]
  have oI : ∀ (c : ℝ) (x : E), ⟪x, (c • I) x⟫ = c * ⟪x, I x⟫ := fun c x => real_inner_smul_right _ _ _
  have k1 := covMatrix_sym (P := μ) (X := Prod.fst) l2.fst
  have k2 := covMatrix_sym (P := μ) (X := Prod.snd) l2.snd
  refine ⟨μ, ⟨⟨pμ, fun ν pν => ?_⟩, l2, e1, e2, ⟨le_of_form (sc _) k1 fun u => ?_, le_of_form k1 (sc _) fun u => ?_⟩,
    ⟨le_of_form (s1 _) k2 fun u => ?_, le_of_form k2 (s1 _) fun u => ?_⟩, fun start ps hs => ?_⟩⟩
  · rw [Stationary, one]; exact ⟨uni ν pν, fun e => e ▸ inv⟩
  · rw [f1, xμ, oI]; exact (bS u).1
  · rw [f1, xμ, oI]; exact (bS u).2
  · rw [f2, vμ, o1]; exact (bΘ u).1
  · rw [f2, vμ, o1]; exact (bΘ u).2
  · have mS := normalStep_measurable (J := J) (H := H) (m := m) mζ hζ setting.mean_zero setting.batch h γ
    have mZ : ∀ k, Measurable (state (J := J) h γ (normalScore H m ζ) k) := fun k => path_measurable mS k
    have fk : ∀ k, NoiseLimit.Fin2 m ((runLaw J p start).map (state h γ (normalScore H m ζ) k)) := fun k => by
      rw [law]; exact fin start (fin2 hs) k
    have tk : ∀ z, Geometric (fun k => (∫ w, NoiseLimit.lin m z w ∂(runLaw J p start).map (state h γ (normalScore H m ζ) k)) ^ 2) 0 :=
      fun z => by simp only [law]; exact mean2 start (fin2 hs) z
    obtain ⟨l1, r1, r2⟩ := c1 mZ fk tk fun u => by simp only [law]; rw [xμ]; exact x2 start (fin2 hs) u
    obtain ⟨l2, r3, r4⟩ := c2 mZ fk tk fun u => by simp only [law]; rw [vμ]; exact v2 start (fin2 hs) u
    exact ⟨fun k => memLp_prod_iff.mpr ⟨l1 k, l2 k⟩, r1, r3, r2, r4⟩

/-- The means and the covariance matrices of the positions and of the velocities converge to those of the stationary distribution. -/
theorem Calibrated.converge {lo up vel : ℝ} {μ : Measure (State E)} (c : Calibrated J p H Hinv m ζ γ h lo up vel μ)
    (start : Measure (State E)) (ps : IsProbabilityMeasure start) (hs : MemLp id 2 start) :
    CovConverges (runLaw J p start) (fun k ω => (state h γ (normalScore H m ζ) k ω).1) (covMatrix μ Prod.fst) ∧
    CovConverges (runLaw J p start) (fun k ω => (state h γ (normalScore H m ζ) k ω).2) (covMatrix μ Prod.snd) ∧
    Tendsto (fun k => ∫ ω, (state h γ (normalScore H m ζ) k ω).1 ∂runLaw J p start) atTop (𝓝 m) ∧
    Tendsto (fun k => ∫ ω, (state h γ (normalScore H m ζ) k ω).2 ∂runLaw J p start) atTop (𝓝 0) := by
  obtain ⟨l, a, b, d, e⟩ := c.geometric start ps hs
  exact ⟨⟨fun k => (l k).fst, a.tendsto⟩, ⟨fun k => (l k).snd, b.tendsto⟩, d.tendsto, e.tendsto⟩

/-- A wider band. -/
theorem Calibrated.mono (setting : Setting J p H Hinv ζ γ) {lo up vel lo' up' vel' : ℝ} {μ : Measure (State E)}
    (c : Calibrated J p H Hinv m ζ γ h lo up vel μ) (h1 : lo' ≤ lo) (h2 : up ≤ up') (h3 : vel ≤ vel') :
    Calibrated J p H Hinv m ζ γ h lo' up' vel' μ := by
  have Hi : (0 : E →L[ℝ] E) ≤ Hinv := le_of_form (fun x y => by simp) setting.symC fun x => by
    have : (0 : E →L[ℝ] E) x = 0 := rfl
    rw [this, inner_zero_right]
    exact CutSharp.inv_form setting.pos' setting.inv x
  have I0 : (0 : E →L[ℝ] E) ≤ 1 := le_of_form (fun x y => by simp) (fun x y => rfl) fun x => by
    have : (0 : E →L[ℝ] E) x = 0 := rfl
    rw [this, inner_zero_right]; exact real_inner_self_nonneg
  exact { c with
    positions := ⟨(smul_le_smul_of_nonneg_right h1 Hi).trans c.positions.1, c.positions.2.trans (smul_le_smul_of_nonneg_right h2 Hi)⟩
    velocities := ⟨(smul_le_smul_of_nonneg_right h1 I0).trans c.velocities.1, c.velocities.2.trans (smul_le_smul_of_nonneg_right h3 I0)⟩ }

end RTS.Paper.Thermostat
