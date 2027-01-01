import RTS.Cost.Subsampling.FiniteDataReading
import RTS.Directional.NoiseLimit.NoiseLimitRule

/-!
# Linear regression with a finite data set (paper: `prop:f-finite-data`)

`θ ~ N(0, λ⁻¹)`, `y_j = ⟪a_j, θ⟫ + s ε_j` for `j : ι`. `prec S = λ + ∑_{j ∈ S} a_j a_j' / s²` is the precision given the data in
`S`. `floor` bounds the error of any estimate by the posterior variance given the data that were read, `share` bounds the
information that the data read must carry, `location` is the case of one mean, and `one_pass` shows that nothing remains to be
learned after one pass. `simulate` turns a sampler that evaluates gradients at points of its choice into one that reads data. -/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology Finset RTS.CostFinite
open scoped RealInnerProductSpace ENNReal

namespace RTS.CostPass

variable {E ι U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι] [DecidableEq ι]

/-- The precision of the posterior given the data in `S`. -/
noncomputable def prec (lam s : ℝ) (a : ι → E) (S : Finset ι) (x : E) : E := lam • x + ∑ j ∈ S, (⟪a j, x⟫ / s ^ 2) • a j

/-- The space of all unknowns. -/
abbrev Space (E ι : Type*) [Fintype ι] := WithLp 2 (E × EuclideanSpace ℝ ι)

/-- The parameter `θ`. -/
noncomputable def par (lam : ℝ) (x : Space E ι) : E := (√lam)⁻¹ • x.fst

/-- The data `y_j = ⟪a_j, θ⟫ + s ε_j`. -/
noncomputable def data (lam s : ℝ) (a : ι → E) (x : Space E ι) (j : ι) : ℝ := ⟪a j, par lam x⟫ + s * x.snd j

/-- The datum `y_j` as a linear function of the unknowns. -/
noncomputable def vec (lam s : ℝ) (a : ι → E) (j : ι) : Space E ι :=
  WithLp.toLp 2 ((√lam)⁻¹ • a j, s • EuclideanSpace.single j (1 : ℝ))

/-- The target `⟪w, θ⟫` as a linear function of the unknowns. -/
noncomputable def tgt (lam : ℝ) (w : E) : Space E ι := WithLp.toLp 2 ((√lam)⁻¹ • w, 0)

variable {lam s : ℝ} {a : ι → E} {J : Finset ι → E → E} {w : E}

theorem inner_vec (j : ι) (x : Space E ι) : ⟪vec lam s a j, x⟫ = data lam s a x j := by
  rw [WithLp.prod_inner_apply]
  change ⟪(√lam)⁻¹ • a j, x.fst⟫ + ⟪s • EuclideanSpace.single j (1:ℝ), x.snd⟫ = _
  rw [real_inner_smul_left, real_inner_smul_left, EuclideanSpace.inner_single_left, data, par, real_inner_smul_right]
  simp

omit [DecidableEq ι] in
theorem inner_tgt (x : Space E ι) : ⟪tgt lam w, x⟫ = ⟪w, par lam x⟫ := by
  rw [WithLp.prod_inner_apply]
  change ⟪(√lam)⁻¹ • w, x.fst⟫ + ⟪(0 : EuclideanSpace ℝ ι), x.snd⟫ = _
  rw [real_inner_smul_left, inner_zero_left, add_zero, par, real_inner_smul_right]

/-- The coefficients of the posterior mean given the data in `S`. -/
noncomputable def coef (s : ℝ) (a : ι → E) (J : Finset ι → E → E) (w : E) (S : Finset ι) (j : ι) : ℝ := ⟪a j, J S w⟫ / s ^ 2

/-- What the data in `S` leave of the target. -/
theorem rest_eq (l0 : 0 < lam) (s0 : 0 < s) (hJ : ∀ S x, prec lam s a S (J S x) = x) (S : Finset ι) :
    rest (vec lam s a) (tgt lam w) (coef s a J w) S =
      WithLp.toLp 2 (√lam • J S w, ∑ j ∈ S, (-(⟪a j, J S w⟫ / s)) • EuclideanSpace.single j (1 : ℝ)) := by
  have r0 : √lam ≠ 0 := (Real.sqrt_pos.mpr l0).ne'
  have h := hJ S w
  rw [prec] at h
  have e1 : ∑ j ∈ S, coef s a J w S j • vec lam s a j = WithLp.toLp 2 ((√lam)⁻¹ • ∑ j ∈ S, (⟪a j, J S w⟫ / s ^ 2) • a j,
      ∑ j ∈ S, (⟪a j, J S w⟫ / s) • EuclideanSpace.single j (1 : ℝ)) := by
    have : ∀ j, coef s a J w S j • vec lam s a j = WithLp.toLp 2 ((√lam)⁻¹ • ((⟪a j, J S w⟫ / s ^ 2) • a j),
        (⟪a j, J S w⟫ / s) • EuclideanSpace.single j (1 : ℝ)) := fun j => by
      rw [vec, coef, ← WithLp.toLp_smul, Prod.smul_mk, smul_smul, smul_smul, smul_smul]
      congr 3
      · ring
      · field_simp
    simp only [this]
    rw [← WithLp.toLp_sum]
    congr 1
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum, smul_sum]
    · rw [Prod.snd_sum]
  have e2 : ∑ j ∈ S, (⟪a j, J S w⟫ / s ^ 2) • a j = w - lam • J S w := by rw [eq_sub_iff_add_eq, add_comm]; exact h
  rw [rest, e1, e2, tgt, ← WithLp.toLp_sub, Prod.mk_sub_mk]
  congr 2
  · rw [← smul_sub, sub_sub_cancel, smul_smul]
    congr 1
    rw [inv_mul_eq_div, div_eq_iff r0, Real.mul_self_sqrt l0.le]
  · rw [zero_sub, ← sum_neg_distrib]
    exact sum_congr rfl fun j _ => (neg_smul _ _).symm

theorem orth (l0 : 0 < lam) (s0 : 0 < s) (hJ : ∀ S x, prec lam s a S (J S x) = x) (S : Finset ι) (j : ι) (hj : j ∈ S) :
    ⟪vec lam s a j, rest (vec lam s a) (tgt lam w) (coef s a J w) S⟫ = 0 := by
  have r0 : √lam ≠ 0 := (Real.sqrt_pos.mpr l0).ne'
  rw [rest_eq l0 s0 hJ, WithLp.prod_inner_apply]
  change ⟪(√lam)⁻¹ • a j, √lam • J S w⟫ + ⟪s • EuclideanSpace.single j (1:ℝ), ∑ i ∈ S,
      (-(⟪a i, J S w⟫ / s)) • EuclideanSpace.single i (1 : ℝ)⟫ = 0
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, inner_sum]
  have : ∀ i ∈ S, ⟪EuclideanSpace.single j (1:ℝ), (-(⟪a i, J S w⟫ / s)) • EuclideanSpace.single i (1 : ℝ)⟫ =
      if i = j then -(⟪a i, J S w⟫ / s) else 0 := fun i _ => by
    rw [real_inner_smul_right, EuclideanSpace.inner_single_left]
    simp [PiLp.single_apply, eq_comm]
  rw [sum_congr rfl this, sum_ite_eq' S j, if_pos hj]
  field_simp; ring

theorem norm_rest (l0 : 0 < lam) (s0 : 0 < s) (hJ : ∀ S x, prec lam s a S (J S x) = x) (S : Finset ι) :
    ‖rest (vec lam s a) (tgt lam w) (coef s a J w) S‖ ^ 2 = ⟪w, J S w⟫ := by
  have r0 : √lam ≠ 0 := (Real.sqrt_pos.mpr l0).ne'
  have h0 : ⟪rest (vec lam s a) (tgt lam w) (coef s a J w) S, rest (vec lam s a) (tgt lam w) (coef s a J w) S⟫ =
      ⟪tgt lam w, rest (vec lam s a) (tgt lam w) (coef s a J w) S⟫ := by
    have z : ∑ j ∈ S, ⟪coef s a J w S j • vec lam s a j, rest (vec lam s a) (tgt lam w) (coef s a J w) S⟫ = 0 :=
      sum_eq_zero fun j hj => by rw [real_inner_smul_left, orth l0 s0 hJ S j hj, mul_zero]
    conv_lhs => rw [rest, inner_sub_left, sum_inner]
    rw [← rest, z, sub_zero]
  rw [← real_inner_self_eq_norm_sq, h0, inner_tgt, par, rest_eq l0 s0 hJ]
  change ⟪w, (√lam)⁻¹ • √lam • J S w⟫ = _
  rw [smul_smul, inv_mul_cancel₀ r0, one_smul]

/-! ### Samplers that read data -/

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace U]
  {μ : Measure U} [IsProbabilityMeasure μ] {pick : ℕ → U × (ℕ → ℝ) → Option ι}

/-- `prop:f-finite-data`(i): the mean squared error of any estimate of `⟪w, θ⟫` is at least the mean of `⟪w, H_S⁻¹ w⟫` over the sets
`S` of data that were read. `U` carries the start and all auxiliary randomness, and `pick` chooses the next datum from these and
the values read. -/
theorem floor (l0 : 0 < lam) (s0 : 0 < s) (hJ : ∀ S x, prec lam s a S (J S x) = x)
    (mp : ∀ k o, MeasurableSet {q | pick k q = o}) (n : ℕ)
    {T : U × (ℕ → ℝ) → ℝ} (mT : Measurable T) (w : E) :
    ∫⁻ q : U × Space E ι, ENNReal.ofReal ⟪w, J (seen pick q.1 (data lam s a q.2) n) w⟫ ∂μ.prod (stdGaussian _) ≤
      ∫⁻ q : U × Space E ι, ENNReal.ofReal ((T (q.1, look pick q.1 (data lam s a q.2) n) - ⟪w,
          par lam q.2⟫) ^ 2) ∂μ.prod (stdGaussian _) := by
  have h := CostFinite.floor (μ := μ) (g := vec lam s a) (f := tgt lam w) (c := coef s a J w)
      (fun S j hj => orth l0 s0 hJ S j hj) mp n mT
  simpa only [inner_vec, inner_tgt, norm_rest l0 s0 hJ] using h

/-- The mean of the posterior given all data. -/
noncomputable def post (lam s : ℝ) (a : ι → E) (J : Finset ι → E → E) (x : Space E ι) : E :=
  J univ (∑ j, (data lam s a x j / s ^ 2) • a j)

omit [DecidableEq ι] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem sprec (S : Finset ι) (x y : E) : ⟪prec lam s a S x, y⟫ = ⟪x, prec lam s a S y⟫ := by
  rw [prec, prec, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, sum_inner, inner_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm (a j) x]; ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem post_eq (hJ : ∀ S x, prec lam s a S (J S x) = x) (x : Space E ι) (w : E) :
    ∑ i, coef s a J w univ i * data lam s a x i = ⟪w, post lam s a J x⟫ := by
  conv_rhs => rw [← hJ univ w, sprec, post, hJ, inner_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [coef, real_inner_smul_right, real_inner_comm (a i)]; ring

/-- The error for `⟪w, θ⟫` is the error for the posterior mean plus the posterior variance. -/
theorem split_post (l0 : 0 < lam) (s0 : 0 < s) (hJ : ∀ S x, prec lam s a S (J S x) = x)
    (mp : ∀ k o, MeasurableSet {q | pick k q = o})
    (n : ℕ) {T : U × (ℕ → ℝ) → ℝ} (mT : Measurable T) (w : E) :
    ∫⁻ q : U × Space E ι, ENNReal.ofReal ((T (q.1, look pick q.1 (data lam s a q.2) n) - ⟪w,
        par lam q.2⟫) ^ 2) ∂μ.prod (stdGaussian _) =
      ∫⁻ q : U × Space E ι, ENNReal.ofReal ((T (q.1, look pick q.1 (data lam s a q.2) n) - ⟪w, post lam s a J q.2⟫) ^ 2 + ⟪w,
          J univ w⟫)
        ∂μ.prod (stdGaussian _) := by
  have h := CostFinite.split_all (μ := μ) (g := vec lam s a) (f := tgt lam w) (c := coef s a J w)
    (fun j => orth l0 s0 hJ univ j (mem_univ j)) mp n mT
  simp only [inner_vec, inner_tgt, norm_rest l0 s0 hJ, post_eq hJ] at h
  exact h

omit [DecidableEq ι] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem prec_inner (S : Finset ι) (x : E) : ⟪prec lam s a S x, x⟫ = lam * ‖x‖ ^ 2 + ∑ j ∈ S, ⟪a j, x⟫ ^ 2 / s ^ 2 := by
  rw [prec, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, sum_inner]
  congr 1
  exact sum_congr rfl fun j _ => by rw [real_inner_smul_left]; ring

omit [DecidableEq ι] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem prec_nonneg (l0 : 0 < lam) (S : Finset ι) (x : E) : 0 ≤ ⟪prec lam s a S x, x⟫ := by
  rw [prec_inner]
  have : 0 ≤ ∑ j ∈ S, ⟪a j, x⟫ ^ 2 / s ^ 2 := sum_nonneg fun j _ => by positivity
  positivity

omit [DecidableEq ι] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Cauchy-Schwarz for the precision given `S`. -/
theorem cs (l0 : 0 < lam) (S : Finset ι) (x y : E) :
    ⟪prec lam s a S x, y⟫ ^ 2 ≤ ⟪prec lam s a S x, x⟫ * ⟪prec lam s a S y, y⟫ := by
  have q : ∀ t : ℝ, 0 ≤ ⟪prec lam s a S x, x⟫ * (t * t) + 2 * ⟪prec lam s a S x, y⟫ * t + ⟪prec lam s a S y, y⟫ := fun t => by
    have h := prec_nonneg (s := s) (a := a) l0 S (t • x + y)
    have l : prec lam s a S (t • x + y) = t • prec lam s a S x + prec lam s a S y := by
      simp only [prec, inner_add_right, real_inner_smul_right, add_div, add_smul, sum_add_distrib, smul_add, smul_sum, smul_smul]
      have : ∀ j, t * ⟪a j, x⟫ / s ^ 2 = t * (⟪a j, x⟫ / s ^ 2) := fun j => by ring
      simp only [this, mul_comm t lam]
      abel
    have c : ⟪prec lam s a S y, x⟫ = ⟪prec lam s a S x, y⟫ := by rw [sprec, real_inner_comm]
    rw [l, inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_right, c] at h
    linarith
  have d := discrim_le_zero q
  rw [discrim] at d
  linarith

/-- The tangent of `1 / x` at `t` lies below it. -/
theorem tangent {x t : ℝ} (hx : 0 < x) (ht : 0 < t) : 2 / t - x / t ^ 2 ≤ x⁻¹ := by
  have : 2 / t - x / t ^ 2 = x⁻¹ - (x - t) ^ 2 / (x * t ^ 2) := by field_simp; ring
  rw [this]
  have : 0 ≤ (x - t) ^ 2 / (x * t ^ 2) := by positivity
  linarith

/-- `prop:f-finite-data`(ii): if an estimate of `⟪w, m⟫`, for the posterior mean `m`, is as accurate as the mean of `k` independent
draws from the posterior, then the prior and the data that were read carry at least the share `k / (1 + k)` of the information
`⟪w, H⁻¹ w⟫ = λ ‖H⁻¹ w‖² + ∑ j, ⟪a_j, H⁻¹ w⟫² / s²`. -/
theorem share (l0 : 0 < lam) (s0 : 0 < s) (hJ : ∀ S x, prec lam s a S (J S x) = x)
    (mp : ∀ k o, MeasurableSet {q | pick k q = o}) (n : ℕ)
    {T : U × (ℕ → ℝ) → ℝ} (mT : Measurable T) (w : E) {k : ℝ} (k0 : 0 < k)
    (h : ∫⁻ q : U × Space E ι, ENNReal.ofReal ((T (q.1, look pick q.1 (data lam s a q.2) n) - ⟪w,
        post lam s a J q.2⟫) ^ 2) ∂μ.prod (stdGaussian _)
      ≤ ENNReal.ofReal (⟪w, J univ w⟫ / k)) :
    k / (1 + k) * ⟪w, J univ w⟫ ≤ lam * ‖J univ w‖ ^ 2 +
      ∑ j, (μ.prod (stdGaussian (Space E ι))).real {q | j ∈ seen pick q.1 (data lam s a q.2) n} *
          (⟪a j, J univ w⟫ ^ 2 / s ^ 2) := by
  classical
  obtain ⟨V, hV⟩ : ∃ V, V = ⟪w, J univ w⟫ := ⟨_, rfl⟩
  have eV : V = ⟪prec lam s a univ (J univ w), J univ w⟫ := by rw [hJ, hV]
  have V0 : 0 ≤ V := eV ▸ prec_nonneg l0 _ _
  let X : Finset ι → ℝ := fun S => ⟪prec lam s a S (J univ w), J univ w⟫
  have mY : Measurable fun q : U × Space E ι => (q.1, data lam s a q.2) := by
    have : (fun q : U × Space E ι => (q.1, data lam s a q.2)) = fun q => (q.1, fun j => ⟪vec lam s a j, q.2⟫) := by
      funext q; simp only [inner_vec]
    rw [this]
    exact measurable_fst.prodMk ((measurable_data _).comp measurable_snd)
  have mS : ∀ S, MeasurableSet {q : U × Space E ι | seen pick q.1 (data lam s a q.2) n = S} := fun S =>
      mY (measurable_seen mp n S)
  have mf : ∀ F : Finset ι → ℝ, Measurable fun q : U × Space E ι => F (seen pick q.1 (data lam s a q.2) n) := fun F =>
    measurable_cases (o := fun q : U × Space E ι => seen pick q.1 (data lam s a q.2) n) (F := fun S _ => F S) mS fun _ =>
        measurable_const
  have iF : ∀ F : Finset ι → ℝ, Integrable (fun q : U × Space E ι => F (seen pick q.1 (data lam s a q.2) n))
      (μ.prod (stdGaussian _)) :=
    fun F => by
      refine Integrable.mono' (integrable_const (∑ S, |F S|)) (mf F).aestronglyMeasurable (.of_forall fun q => ?_)
      rw [Real.norm_eq_abs]
      exact single_le_sum (f := fun S => |F S|) (fun S _ => abs_nonneg _) (mem_univ _)
  -- the two bounds in real numbers
  have b1 : ∫ q : U × Space E ι, ⟪w, J (seen pick q.1 (data lam s a q.2) n) w⟫ ∂μ.prod (stdGaussian _) ≤ V / k + V := by
    have f := floor (μ := μ) l0 s0 hJ mp n mT w
    have g := split_post (μ := μ) l0 s0 hJ mp n mT w
    have nn : ∀ S, 0 ≤ ⟪w, J S w⟫ := fun S => by
      have := prec_nonneg (s := s) (a := a) l0 S (J S w)
      rwa [hJ] at this
    rw [← ofReal_integral_eq_lintegral_ofReal (iF fun S => ⟪w, J S w⟫) (.of_forall fun q => nn _)] at f
    have mT' : Measurable fun q : U × Space E ι => T (q.1, look pick q.1 (data lam s a q.2) n) :=
      (mT.comp (measurable_fst.prodMk (measurable_look mp n))).comp mY
    have mp' : Measurable fun q : U × Space E ι => ⟪w, post lam s a J q.2⟫ := by
      simp only [← post_eq hJ, ← inner_vec]; fun_prop
    have e : ∫⁻ q : U × Space E ι, ENNReal.ofReal ((T (q.1, look pick q.1 (data lam s a q.2) n) - ⟪w, post lam s a J q.2⟫) ^ 2 +
        ⟪w, J univ w⟫)
        ∂μ.prod (stdGaussian _) = ∫⁻ q : U × Space E ι, ENNReal.ofReal ((T (q.1, look pick q.1 (data lam s a q.2) n) -
          ⟪w, post lam s a J q.2⟫) ^ 2) ∂μ.prod (stdGaussian _) + ENNReal.ofReal V := by
      rw [← hV]
      have : ∀ q : U × Space E ι, ENNReal.ofReal ((T (q.1, look pick q.1 (data lam s a q.2) n) - ⟪w, post lam s a J q.2⟫) ^ 2 +
          V) =
          ENNReal.ofReal ((T (q.1, look pick q.1 (data lam s a q.2) n) - ⟪w, post lam s a J q.2⟫) ^ 2) + ENNReal.ofReal V :=
              fun q =>
        ENNReal.ofReal_add (sq_nonneg _) V0
      simp only [this]
      rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    rw [g, e] at f
    have f' := f.trans (add_le_add_left h _)
    rw [← hV, ← ENNReal.ofReal_add (by positivity) V0] at f'
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp f'
  -- the mean of `X`
  have b2 : ∫ q : U × Space E ι, X (seen pick q.1 (data lam s a q.2) n) ∂μ.prod (stdGaussian _) = lam * ‖J univ w‖ ^ 2 +
      ∑ j, (μ.prod (stdGaussian (Space E ι))).real {q | j ∈ seen pick q.1 (data lam s a q.2) n} *
          (⟪a j, J univ w⟫ ^ 2 / s ^ 2) := by
    have e : ∀ q : U × Space E ι, X (seen pick q.1 (data lam s a q.2) n) = lam * ‖J univ w‖ ^ 2 +
        ∑ j, (if j ∈ seen pick q.1 (data lam s a q.2) n then 1 else 0) * (⟪a j, J univ w⟫ ^ 2 / s ^ 2) := fun q => by
      simp only [X, prec_inner, ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter]
    have ij : ∀ j, Integrable (fun q : U × Space E ι => (if j ∈ seen pick q.1 (data lam s a q.2) n then (1:ℝ) else 0) *
        (⟪a j, J univ w⟫ ^ 2 / s ^ 2)) (μ.prod (stdGaussian _)) := fun j => (iF fun S => if j ∈ S then 1 else 0).mul_const _
    simp only [e]
    rw [integral_add (integrable_const _) (integrable_finsetSum _ fun j _ => ij j), integral_finsetSum _ fun j _ => ij j]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [integral_mul_const]
    congr 1
    have mj : MeasurableSet {q : U × Space E ι | j ∈ seen pick q.1 (data lam s a q.2) n} := by
      have : {q : U × Space E ι | j ∈ seen pick q.1 (data lam s a q.2) n} =
          (fun q => (if j ∈ seen pick q.1 (data lam s a q.2) n then (1:ℝ) else 0)) ⁻¹' {1} := by ext q; simp
      rw [this]; exact mf (fun S => if j ∈ S then 1 else 0) (measurableSet_singleton _)
    have : (fun q : U × Space E ι => if j ∈ seen pick q.1 (data lam s a q.2) n then (1:ℝ) else 0) =
        {q : U × Space E ι | j ∈ seen pick q.1 (data lam s a q.2) n}.indicator 1 := by
      funext q; simp [Set.indicator]
    rw [this, integral_indicator_one mj]
  rw [← b2, ← hV]
  obtain ⟨t, ht⟩ : ∃ t, t = ∫ q : U × Space E ι, X (seen pick q.1 (data lam s a q.2) n) ∂μ.prod (stdGaussian _) := ⟨_, rfl⟩
  rw [← ht]
  rcases eq_or_ne (J univ w) 0 with z | z
  · have : V = 0 := by rw [hV, z, inner_zero_right]
    rw [this, mul_zero, ht]
    exact integral_nonneg fun q => prec_nonneg l0 _ _
  · have xp : ∀ S, lam * ‖J univ w‖ ^ 2 ≤ X S := fun S => by
      simp only [X, prec_inner]
      exact le_add_of_nonneg_right (sum_nonneg fun j _ => by positivity)
    have x0 : 0 < lam * ‖J univ w‖ ^ 2 := by have := norm_pos_iff.mpr z; positivity
    have t0 : 0 < t := by
      refine x0.trans_le ?_
      have := integral_mono (μ := μ.prod (stdGaussian (Space E ι))) (integrable_const (lam * ‖J univ w‖ ^ 2)) (iF X) fun q =>
          xp _
      rw [integral_const, probReal_univ, one_smul, ← ht] at this
      exact this
    -- the tangent of `1 / x` at `t`
    have pt : ∀ S, V ^ 2 * (2 / t - X S / t ^ 2) ≤ ⟪w, J S w⟫ := fun S => by
      have c := cs (s := s) (a := a) l0 S (J S w) (J univ w)
      rw [hJ, ← hV] at c
      have X0 := x0.trans_le (xp S)
      have d : V ^ 2 / X S ≤ ⟪w, J S w⟫ := by rw [div_le_iff₀ X0]; exact c
      refine le_trans (mul_le_mul_of_nonneg_left (tangent X0 t0) (sq_nonneg _)) (le_of_eq_of_le ?_ d)
      exact (div_eq_mul_inv _ _).symm
    have b3 : V ^ 2 * (2 / t - t / t ^ 2) ≤ V / k + V := by
      refine le_trans ?_ b1
      have m := integral_mono (μ := μ.prod (stdGaussian (Space E ι))) (iF fun S => V ^ 2 * (2 / t - X S / t ^ 2))
          (iF fun S => ⟪w, J S w⟫)
        fun q => pt _
      refine le_trans (le_of_eq ?_) m
      rw [integral_const_mul, integral_sub (integrable_const _) ((iF X).div_const _), integral_const, probReal_univ, one_smul,
        integral_div, ← ht]
    have V1 : 0 < V := by
      rw [eV, prec_inner]
      have : 0 ≤ ∑ j, ⟪a j, J univ w⟫ ^ 2 / s ^ 2 := sum_nonneg fun j _ => by positivity
      linarith
    have b4 : V ^ 2 / t ≤ V * ((1 + k) / k) := by
      have e1 : V ^ 2 * (2 / t - t / t ^ 2) = V ^ 2 / t := by field_simp; ring
      have e2 : V / k + V = V * ((1 + k) / k) := by field_simp
      rw [← e1, ← e2]; exact b3
    rw [div_le_iff₀ t0] at b4
    have b5 : V ≤ (1 + k) / k * t := by
      have : V * V ≤ V * ((1 + k) / k * t) := by nlinarith
      exact le_of_mul_le_mul_left this V1
    calc k / (1 + k) * V ≤ k / (1 + k) * ((1 + k) / k * t) := by gcongr
      _ = t := by field_simp

/-- The mean number of data read is at most the number of steps, and it is the sum of the probabilities in `share`. -/
theorem count (mp : ∀ k o, MeasurableSet {q | pick k q = o}) (n : ℕ) :
    ∑ j, (μ.prod (stdGaussian (Space E ι))).real {q | j ∈ seen pick q.1 (data lam s a q.2) n} ≤ n := by
  classical
  have mY : Measurable fun q : U × Space E ι => (q.1, data lam s a q.2) := by
    have : (fun q : U × Space E ι => (q.1, data lam s a q.2)) = fun q => (q.1, fun j => ⟪vec lam s a j, q.2⟫) := by
      funext q; simp only [inner_vec]
    rw [this]
    exact measurable_fst.prodMk ((measurable_data _).comp measurable_snd)
  have mS : ∀ S, MeasurableSet {q : U × Space E ι | seen pick q.1 (data lam s a q.2) n = S} := fun S =>
      mY (measurable_seen mp n S)
  have mj : ∀ j, MeasurableSet {q : U × Space E ι | j ∈ seen pick q.1 (data lam s a q.2) n} := fun j => by
    have : {q : U × Space E ι | j ∈ seen pick q.1 (data lam s a q.2) n} =
        ⋃ S ∈ univ.filter (fun S : Finset ι => j ∈ S), {q : U × Space E ι | seen pick q.1 (data lam s a q.2) n = S} :=
            by ext q; simp
    rw [this]; exact Finset.measurableSet_biUnion _ fun S _ => mS S
  have i : ∀ j, Integrable ({q : U × Space E ι | j ∈ seen pick q.1 (data lam s a q.2) n}.indicator (1 : U × Space E ι → ℝ))
      (μ.prod (stdGaussian _)) := fun j => (integrable_const (1:ℝ)).indicator (mj j)
  calc _ = ∫ q, ∑ j, {q : U × Space E ι | j ∈ seen pick q.1 (data lam s a q.2) n}.indicator (1 : U × Space E ι → ℝ) q
        ∂μ.prod (stdGaussian _) := by
        rw [integral_finsetSum _ fun j _ => i j]
        exact sum_congr rfl fun j _ => (integral_indicator_one (mj j)).symm
    _ ≤ ∫ _q : U × Space E ι, (n : ℝ) ∂μ.prod (stdGaussian _) := by
        refine integral_mono (integrable_finsetSum _ fun j _ => i j) (integrable_const _) fun q => ?_
        have : ∑ j, {q : U × Space E ι | j ∈ seen pick q.1 (data lam s a q.2) n}.indicator (1 : U × Space E ι → ℝ) q =
            ((seen pick q.1 (data lam s a q.2) n).card : ℝ) := by
          simp [Set.indicator]
        simp only [this]
        exact_mod_cast card_seen _ n
    _ = n := by simp

/-- `prop:f-finite-data`(ii), the number of data: if no datum carries more than the share `r` of the information along `w`, then the
number `n` of datum-gradients satisfies `n r ≥ k / (1 + k) - (share of the prior)`. -/
theorem reads (l0 : 0 < lam) (s0 : 0 < s) (hJ : ∀ S x, prec lam s a S (J S x) = x)
    (mp : ∀ k o, MeasurableSet {q | pick k q = o}) (n : ℕ)
    {T : U × (ℕ → ℝ) → ℝ} (mT : Measurable T) (w : E) {k r : ℝ} (k0 : 0 < k) (r0 : 0 ≤ r)
    (hr : ∀ j, ⟪a j, J univ w⟫ ^ 2 / s ^ 2 ≤ r)
    (h : ∫⁻ q : U × Space E ι, ENNReal.ofReal ((T (q.1, look pick q.1 (data lam s a q.2) n) - ⟪w,
        post lam s a J q.2⟫) ^ 2) ∂μ.prod (stdGaussian _)
      ≤ ENNReal.ofReal (⟪w, J univ w⟫ / k)) :
    k / (1 + k) * ⟪w, J univ w⟫ - lam * ‖J univ w‖ ^ 2 ≤ n * r := by
  have a1 := share (μ := μ) l0 s0 hJ mp n mT w k0 h
  have a2 := count (μ := μ) (lam := lam) (s := s) (a := a) mp n
  have a3 : ∑ j, (μ.prod (stdGaussian (Space E ι))).real {q | j ∈ seen pick q.1 (data lam s a q.2) n} *
      (⟪a j, J univ w⟫ ^ 2 / s ^ 2) ≤ n * r :=
    calc _ ≤ ∑ j, (μ.prod (stdGaussian (Space E ι))).real {q | j ∈ seen pick q.1 (data lam s a q.2) n} * r :=
          sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hr j) measureReal_nonneg
      _ = (∑ j, (μ.prod (stdGaussian (Space E ι))).real {q | j ∈ seen pick q.1 (data lam s a q.2) n}) * r := (sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right a2 r0
  linarith

omit [DecidableEq ι] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Every precision has an inverse, so the hypothesis `hJ` can hold. -/
theorem exists_inv [FiniteDimensional ℝ E] (l0 : 0 < lam) (s : ℝ) (a : ι → E) : ∃ J : Finset ι → E → E, ∀ S x,
    prec lam s a S (J S x) = x := by
  have : ∀ S : Finset ι, ∃ N : E → E, ∀ x, prec lam s a S (N x) = x := fun S => by
    let M : E →L[ℝ] E := lam • ContinuousLinearMap.id ℝ E + ∑ j ∈ S, (s ^ 2)⁻¹ • (innerSL ℝ (a j)).smulRight (a j)
    have e : ∀ x, M x = prec lam s a S x := fun x => by
      simp only [M, prec]
      change lam • x + (∑ j ∈ S, (s ^ 2)⁻¹ • (innerSL ℝ (a j)).smulRight (a j)) x = _
      have hs : (∑ j ∈ S, (s ^ 2)⁻¹ • (innerSL ℝ (a j)).smulRight (a j)) x = ∑ j ∈ S,
          ((s ^ 2)⁻¹ • (innerSL ℝ (a j)).smulRight (a j)) x :=
        _root_.sum_apply _ _ _
      rw [hs]
      congr 1
      refine sum_congr rfl fun j _ => ?_
      change (s ^ 2)⁻¹ • ⟪a j, x⟫ • a j = _
      rw [smul_smul]; congr 1; ring
    obtain ⟨N, h1, -⟩ := NoiseLimit.inverse M fun x hx => by
      rw [e, prec_inner]
      have : 0 ≤ ∑ j ∈ S, ⟪a j, x⟫ ^ 2 / s ^ 2 := sum_nonneg fun j _ => by positivity
      have := norm_pos_iff.mpr hx
      positivity
    exact ⟨N, fun x => by rw [← e]; exact h1 x⟩
  choose J hJ using this
  exact ⟨J, hJ⟩

/-- `prop:f-finite-data`(iii): after one pass over the data the posterior mean is known without error. No bound on the cost of one more
effective sample can hold beyond this point. -/
theorem one_pass (hJ : ∀ S x, prec lam s a S (J S x) = x) (w : E) : ∃ pick : ℕ → U × (ℕ → ℝ) → Option ι,
    (∀ k o, MeasurableSet {q | pick k q = o}) ∧ ∃ T : U × (ℕ → ℝ) → ℝ, Measurable T ∧ ∀ u (x : Space E ι),
      T (u, look pick u (data lam s a x) (Fintype.card ι)) = ⟪w, post lam s a J x⟫ := by
  classical
  let e := Fintype.equivFin ι
  let pick : ℕ → U × (ℕ → ℝ) → Option ι := fun k _ => if h : k < Fintype.card ι then some (e.symm ⟨k, h⟩) else none
  refine ⟨pick, fun k o => ?_, fun q => ∑ i, coef s a J w univ i * q.2 (e i), by fun_prop, fun u x => ?_⟩
  · exact MeasurableSet.const ((if h : k < Fintype.card ι then some (e.symm ⟨k, h⟩) else none) = o)
  have key : ∀ n (y : ι → ℝ) k, k < n → ∀ h : k < Fintype.card ι, look pick u y n k = y (e.symm ⟨k, h⟩) := fun n y => by
    induction n with
    | zero => intro k hk; omega
    | succ n ih =>
      intro k hk h
      rw [look_succ]
      rcases (Nat.lt_succ_iff.mp hk).eq_or_lt with rfl | h'
      · rw [Function.update_self]; simp only [pick, dif_pos h]; rfl
      · rw [Function.update_of_ne h'.ne]; exact ih k h' h
  rw [← post_eq hJ]
  refine sum_congr rfl fun i _ => ?_
  dsimp only
  rw [key _ _ _ (e i).2 (e i).2]
  simp

end RTS.CostPass
