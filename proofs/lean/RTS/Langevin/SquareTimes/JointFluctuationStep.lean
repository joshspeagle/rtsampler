import RTS.Langevin.SquareTimes.JointFluctuationNoise
import RTS.Langevin.RadialOscillator.RadialLimitFixedStep
import RTS.Concentration.Coordinates.CoordinateSecondMoments

/-!
# One step of the four fluctuations (ray tracer paper, online appendix, lemma on the linear recursion, part (i))

The state is `s = (X, u)` with `X = x/√D`, and `e` is a unit vector. `fluct` is the vector of the four fluctuations
`q = √D (½(|X|² - R), e·X)` and `p = √D (X·u, e·u)`. The number `R > 0` belongs to the fixed point `(R, 0)` of the limit map.

* `Jh` and `Nh` are the matrix `J_h` and the covariance `N_h`. Both consist of one block for each pair `(q_i, p_i)`.
* `noise` is the noise of one step to leading order. It depends only on the numbers `ζ·u`, `ζ·n`, `ζ·e`, `(|ζ|² - D)/√D`, `ξ·n₁` and `ξ·e`.
* `Starts` collects sequences of chains with `D → ∞` and starts with bounded fluctuations.
* `coord_small`: for such starts the pair `(q₂, p₂)` follows the limit chain of a coordinate up to an error that vanishes in probability.
* The limit theorem is in `JointFluctuationLimit.lean`.
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology Matrix
open scoped RealInnerProductSpace ENNReal BoundedContinuousFunction

namespace RTS.JointFluctuationStep

open Sampler LyapunovStep NoisyStep StepNoise StepMoments StepDrift CoordNoise LimitLinear CoordStep CoordMoment CoordProb RadiusKick
  RadiusNormal RadiusOsc RadiusOscLaw RadiusProcess JointFluctuationNoise

/-! ### The four numbers, the matrix and the covariance -/

/-- The space of the four fluctuations. The index is `(a, i)`, with `a = 0` for the position and `a = 1` for the velocity of the pair `i`. -/
abbrev R4 := EuclideanSpace ℝ (Fin 2 × Fin 2)

/-- The fluctuations `q = d (½(|X|² - R), e·X)` and `p = d (X·u, e·u)` of a state, with `d = √D`. -/
noncomputable def fluct {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d R : ℝ) (e : E) (s : E × Dir E) : R4 :=
  WithLp.toLp 2 fun a => !![d * (‖s.1‖ ^ 2 - R) / 2, d * ⟪e, s.1⟫; d * ⟪s.1, (s.2 : E)⟫, d * ⟪e, (s.2 : E)⟫] a.1 a.2

/-- The block of `J_h` for the pair `(q₁, p₁)` of the radius. -/
noncomputable def J1 (h σ T R : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 + h * cR h σ R, (h + h * cQ h σ R) / 2; 2 * (rf T * cR h σ R), rf T * cQ h σ R]

/-- A root of the block of `N_h` for the pair of the radius. -/
noncomputable def B1 (h σ T R : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![h / 2 * sn h σ R, 0; rf T * sn h σ R, rf T * (√T * √R)]

/-- The matrix `J_h`. The second block is the matrix `M` of the limit chain of a coordinate. -/
noncomputable def Jh (h σ T R : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := blockDiagonal ![J1 h σ T R, M h σ T R]

/-- The covariance `N_h`. -/
noncomputable def Nh (h σ T R : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  blockDiagonal ![B1 h σ T R * (B1 h σ T R)ᵀ, N h σ T R 1 * (N h σ T R 1)ᵀ]

theorem Nh_psd (h σ T R : ℝ) : (Nh h σ T R).PosSemidef := by
  have e : Nh h σ T R = blockDiagonal ![B1 h σ T R, N h σ T R 1] * (blockDiagonal ![B1 h σ T R, N h σ T R 1])ᴴ := by
    rw [conjTranspose_eq_transpose_of_trivial, blockDiagonal_transpose, ← blockDiagonal_mul, Nh]
    congr 1
    funext k; fin_cases k <;> rfl
  rw [e]; exact posSemidef_self_mul_conjTranspose _

theorem gram_form (P K : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 × Fin 2 → ℝ) : x ⬝ᵥ blockDiagonal ![P * Pᵀ, K * Kᵀ] *ᵥ x =
    (x (0, 0) * P 0 0 + x (1, 0) * P 1 0) ^ 2 + (x (0, 0) * P 0 1 + x (1, 0) * P 1 1) ^ 2 +
      (x (0, 1) * K 0 0 + x (1, 1) * K 1 0) ^ 2 + (x (0, 1) * K 0 1 + x (1, 1) * K 1 1) ^ 2 := by
  simp [mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply, Fin.sum_univ_two, Matrix.mul_apply]
  ring

/-- The quadratic form of `N_h`. -/
theorem Nh_form (h σ T R : ℝ) (x : Fin 2 × Fin 2 → ℝ) : x ⬝ᵥ Nh h σ T R *ᵥ x =
    (sn h σ R * (x (0, 0) * (h / 2) + x (1, 0) * rf T)) ^ 2 + (x (1, 0) * (rf T * (√T * √R))) ^ 2 +
      (x (0, 1) * N h σ T R 1 0 0 + x (1, 1) * N h σ T R 1 1 0) ^ 2 + (x (0, 1) * N h σ T R 1 0 1 + x (1, 1) * N h σ T R 1 1 1) ^ 2 := by
  have b : B1 h σ T R 0 0 = h / 2 * sn h σ R ∧ B1 h σ T R 0 1 = 0 ∧ B1 h σ T R 1 0 = rf T * sn h σ R ∧
      B1 h σ T R 1 1 = rf T * (√T * √R) := ⟨rfl, rfl, rfl, rfl⟩
  rw [Nh, gram_form, b.1, b.2.1, b.2.2.1, b.2.2.2]; ring

theorem Jh_radius (h σ T R : ℝ) (x : Fin 2 × Fin 2 → ℝ) :
    (Jh h σ T R *ᵥ x) (0, 0) = (1 + h * cR h σ R) * x (0, 0) + (h + h * cQ h σ R) / 2 * x (1, 0) ∧
      (Jh h σ T R *ᵥ x) (1, 0) = 2 * (rf T * cR h σ R) * x (0, 0) + rf T * cQ h σ R * x (1, 0) := by
  constructor <;> simp [Jh, J1, mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply, Fin.sum_univ_two]

theorem Jh_coordinate (h σ T R : ℝ) (x : Fin 2 × Fin 2 → ℝ) (a : Fin 2) :
    (Jh h σ T R *ᵥ x) (a, 1) = (M h σ T R *ᵥ ![x (0, 1), x (1, 1)]) a := by
  simp [Jh, mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply, Fin.sum_univ_two]

theorem norm_le_four (x : R4) : ‖x‖ ≤ |x (0, 0)| + |x (1, 0)| + |x (0, 1)| + |x (1, 1)| := by
  have h := EuclideanSpace.real_norm_sq_eq x
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two] at h
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [h, ← sq_abs (x (0, 0)), ← sq_abs (x (0, 1)), ← sq_abs (x (1, 0)), ← sq_abs (x (1, 1))]
  have a := abs_nonneg (x (0, 0)); have b := abs_nonneg (x (0, 1)); have c := abs_nonneg (x (1, 0)); have d := abs_nonneg (x (1, 1))
  nlinarith [mul_nonneg a b, mul_nonneg a c, mul_nonneg a d, mul_nonneg b c, mul_nonneg b d, mul_nonneg c d]

theorem inner_four (x y : R4) :
    ⟪x, y⟫ = x (0, 0) * y (0, 0) + x (1, 0) * y (1, 0) + x (0, 1) * y (0, 1) + x (1, 1) * y (1, 1) := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]; ring

/-- A family of vectors of four numbers with measurable components. -/
theorem meas_four {Ω : Type*} [MeasurableSpace Ω] {f : Ω → Matrix (Fin 2) (Fin 2) ℝ} (hf : ∀ i j, Measurable fun ω => f ω i j) :
    Measurable fun ω => (WithLp.toLp 2 fun a : Fin 2 × Fin 2 => f ω a.1 a.2 : R4) :=
  (MeasurableEquiv.toLp 2 (Fin 2 × Fin 2 → ℝ)).measurable.comp (measurable_pi_iff.mpr fun a => hf a.1 a.2)

section one

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem fluct_meas (d R : ℝ) (e : E) : Measurable (fluct d R e) := by
  have c : ∀ a : Fin 2, Measurable fun s : E × Dir E => co d e s a := fun a => (measurable_pi_apply a).comp measurable_co
  refine meas_four fun i j => ?_
  fin_cases i <;> fin_cases j
  · exact (zR_meas d R).div_const 2
  · exact c 0
  · exact zQ_meas d
  · exact c 1

/-- The noise of one step to leading order. The vector `n` is the unit normal to `u` in the plane of `X` and `u`, and `n₁` is the unit normal
after the turn. -/
noncomputable def noise (h σ T R d : ℝ) (e u n n₁ : E) (ω : E × E) : R4 :=
  WithLp.toLp 2 fun a => !![h / 2 * om h σ R d u n ω.1, (N h σ T R 1 *ᵥ ![⟪e, ω.1⟫, ⟪e, ω.2⟫]) 0;
    rf T * om h σ R d u n ω.1 + rf T * (√T * √R * ⟪ω.2, n₁⟫), (N h σ T R 1 *ᵥ ![⟪e, ω.1⟫, ⟪e, ω.2⟫]) 1] a.1 a.2

theorem noise_meas (h σ T R d : ℝ) (e u n : E) {n₁ : E → E} (m₁ : Measurable n₁) :
    Measurable fun ω : E × E => noise h σ T R d e u n (n₁ ω.1) ω := by
  have o : Measurable fun ω : E × E => om h σ R d u n ω.1 := by unfold om; fun_prop
  have k : ∀ i, Measurable fun ω : E × E => (N h σ T R 1 *ᵥ ![⟪e, ω.1⟫, ⟪e, ω.2⟫]) i := fun i => by
    simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    fun_prop
  have g : Measurable fun ω : E × E => ⟪ω.2, n₁ ω.1⟫ := measurable_snd.inner (m₁.comp measurable_fst)
  refine meas_four fun i j => ?_
  fin_cases i <;> fin_cases j
  · exact o.const_mul _
  · exact k 0
  · exact (o.const_mul _).add ((g.const_mul _).const_mul _)
  · exact k 1

end one

/-! ### Sequences of chains with bounded starts -/

section seq

variable {E : ℕ → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
  [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] {d κ ν : ℕ → ℝ} {s : ∀ i, E i × Dir (E i)} {e : ∀ i, E i} {h σ T R C : ℝ}

/-- Chains with `D → ∞`, unit vectors and starts with bounded fluctuations. -/
structure Starts (h σ T R C : ℝ) (E : ℕ → Type) [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)] [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] (d κ ν : ℕ → ℝ) (s : ∀ i, E i × Dir (E i))
    (e : ∀ i, E i) : Prop where
  R0 : 0 < R
  fix : Fl h σ T (R, 0) = (R, 0)
  par : ∀ i, Par (E i) h σ T (d i) (κ i) (ν i)
  dim : Tendsto d atTop atTop
  refr : Tendsto (fun i => ν i ^ 2 * d i ^ 2) atTop (𝓝 T)
  unit : ∀ i, ‖e i‖ = 1
  bdd : ∀ i, ‖fluct (d i) R (e i) (s i)‖ ≤ C

/-- From the product with a point mass to a fixed start. -/
theorem at_start {F : Type*} [SeminormedAddCommGroup F] {X : ∀ i, (E i × Dir (E i)) × (E i × E i) → F}
    (k : Small atTop (fun i => (dirac (s i)).prod (NL (E i))) X) : Small atTop (fun i => NL (E i)) fun i ω => X i (s i, ω) :=
  Small.comp (P := fun i => NL (E i)) (T := fun i => Prod.mk (s i)) k (fun _ => measurable_prodMk_left)
    (.of_forall fun i => (Measure.dirac_prod (s i)).symm)

theorem at_start_tight {F : Type*} [SeminormedAddCommGroup F] {X : ∀ i, (E i × Dir (E i)) × (E i × E i) → F}
    (k : Tight atTop (fun i => (dirac (s i)).prod (NL (E i))) X) : Tight atTop (fun i => NL (E i)) fun i ω => X i (s i, ω) :=
  Tight.comp (P := fun i => NL (E i)) (T := fun i => Prod.mk (s i)) k (fun _ => measurable_prodMk_left)
    (.of_forall fun i => (Measure.dirac_prod (s i)).symm)

omit [∀ i, FiniteDimensional ℝ (E i)] [∀ i, BorelSpace (E i)] in
theorem tight_start {X : ∀ i, E i × Dir (E i) → ℝ} (mX : ∀ i, Measurable (X i)) {C : ℝ} (hX : ∀ i, |X i (s i)| ≤ C) :
    Tight atTop (fun i => dirac (s i)) X := fun ε _ => by
  refine ⟨|C| + 1, by positivity, .of_forall fun i => ?_⟩
  rw [Measure.dirac_apply' _ (measurableSet_le measurable_const (mX i).norm), Set.indicator_of_notMem]
  · exact zero_le
  · simp only [Set.mem_ofPred_eq, not_le, norm_eq_abs]; linarith [hX i, le_abs_self C]

/-- A deterministic family that is small in probability converges to zero. -/
theorem det_small {Ω : ℕ → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)] {x : ℕ → ℝ}
    (k : Small atTop P fun i _ => x i) : Tendsto x atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_order.mpr ⟨fun b hb => .of_forall fun i => hb.trans_le (norm_nonneg _), fun b hb => ?_⟩)
  filter_upwards [(tendsto_order.mp (k b hb)).2 1 one_pos] with i hi
  by_contra hc
  rw [not_lt] at hc
  have : {ω : Ω i | b ≤ ‖x i‖} = Set.univ := Set.eq_univ_of_forall fun _ => hc
  rw [this, measure_univ] at hi
  exact lt_irrefl _ hi

theorem Starts.comp (H : Starts h σ T R C E d κ ν s e) (i : ℕ) (a : Fin 2 × Fin 2) : |fluct (d i) R (e i) (s i) a| ≤ C := by
  have := PiLp.norm_apply_le (fluct (d i) R (e i) (s i)) a
  rw [← norm_eq_abs]; exact this.trans (H.bdd i)

theorem Starts.radius (H : Starts h σ T R C E d κ ν s e) (i : ℕ) : |zR (d i) R (s i)| ≤ 2 * C := by
  have k := H.comp i (0, 0)
  change |zR (d i) R (s i) / 2| ≤ C at k
  rw [abs_div, abs_two, div_le_iff₀ two_pos] at k; linarith

theorem Starts.reg (H : Starts h σ T R C E d κ ν s e) : Reg h σ T R E d κ ν fun i => dirac (s i) :=
  ⟨H.R0, H.fix, H.par, H.dim, H.refr, tight_start (fun _ => zR_meas _ _) H.radius,
    tight_start (fun _ => zQ_meas _) fun i => H.comp i (1, 0)⟩

theorem Starts.d0 (H : Starts h σ T R C E d κ ν s e) (i : ℕ) : 0 < d i := by linarith [(H.par i).d4]

theorem Starts.inputs (H : Starts h σ T R C E d κ ν s e) : Tight atTop (fun i => NL (E i)) (fun i ω => ⟪e i, ω.1⟫) ∧
    Tight atTop (fun i => NL (E i)) (fun i ω => ⟪e i, ω.2⟫) := by
  constructor
  · have k := at_start_tight (tight_fst (μ := fun i => dirac (s i)) (v := fun i _ => e i) (fun _ => measurable_const) fun i _ => H.unit i)
    exact k.of_le (.of_forall fun i ω => by rw [real_inner_comm])
  · have k := at_start_tight (tight_snd (μ := fun i => dirac (s i)) (v := fun i _ => e i) (fun _ => measurable_const) fun i _ => H.unit i)
    exact k.of_le (.of_forall fun i ω => by rw [real_inner_comm])

/-- The state is close to the fixed point `(R, 0)`. -/
theorem Starts.close (H : Starts h σ T R C E d κ ν s e) {η : ℝ} (hη : 0 < η) : ∀ᶠ i in atTop, dist (obs (s i)) (R, 0) < η := by
  have k : Tendsto (fun i => (2 * |C| + 1) * (d i)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp H.dim).const_mul (2 * |C| + 1)
  filter_upwards [(tendsto_order.mp k).2 η hη] with i hi
  have d0 := H.d0 i
  rw [← div_eq_mul_inv] at hi
  refine lt_of_le_of_lt ?_ hi
  have a1 := H.radius i
  have a2 : |zQ (d i) (s i)| ≤ C := H.comp i (1, 0)
  rw [zR, abs_mul, abs_of_pos d0] at a1
  rw [zQ, abs_mul, abs_of_pos d0] at a2
  rw [Prod.dist_eq, dist_eq, dist_eq, sub_zero]
  refine max_le ?_ ?_
  · rw [le_div_iff₀ d0]
    change |‖(s i).1‖ ^ 2 - R| * d i ≤ _
    linarith [le_abs_self C]
  · rw [le_div_iff₀ d0]
    change |⟪(s i).1, ((s i).2 : E i)⟫| * d i ≤ _
    linarith [le_abs_self C, abs_nonneg C]

/-- **The second pair.** It follows the limit chain of a coordinate up to an error that vanishes in probability. -/
theorem coord_small (H : Starts h σ T R C E d κ ν s e) : Small atTop (fun i => NL (E i)) fun i ω =>
    co (d i) (e i) (step h σ (d i) (κ i) (ν i) (s i) ω) -
      (M h σ T R *ᵥ co (d i) (e i) (s i) + N h σ T R 1 *ᵥ ![⟪e i, ω.1⟫, ⟪e i, ω.2⟫]) := by
  have P0 := H.par 0
  obtain ⟨W, hW⟩ : ∃ W : ∀ i, E i × E i → ℝ, W = fun i ω => ‖co (d i) (e i) (s i)‖ + ‖(![⟪e i, ω.1⟫, ⟪e i, ω.2⟫] : Fin 2 → ℝ)‖ := ⟨_, rfl⟩
  have tW : Tight atTop (fun i => NL (E i)) W := by
    have k1 : Tight atTop (fun i => NL (E i)) fun i (_ : E i × E i) => co (d i) (e i) (s i) := tight_bdd (C := |C|) (.of_forall fun i _ => by
      refine (pi_norm_le_iff_of_nonneg (abs_nonneg C)).mpr fun a => ?_
      fin_cases a
      · exact (H.comp i (0, 1)).trans (le_abs_self C)
      · exact (H.comp i (1, 1)).trans (le_abs_self C))
    have k2 : Tight atTop (fun i => NL (E i)) fun i ω => (![⟪e i, ω.1⟫, ⟪e i, ω.2⟫] : Fin 2 → ℝ) := tight_pi fun a => by
      fin_cases a
      · exact H.inputs.1
      · exact H.inputs.2
    rw [hW]; exact (tight_norm.mpr k1).add (tight_norm.mpr k2)
  have W0 : ∀ i ω, 0 ≤ W i ω := fun i ω => by rw [hW]; positivity
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  obtain ⟨m, m0, hm⟩ := tW (δ / 2) (ENNReal.half_pos hδ.ne')
  obtain ⟨η, η0, D₀, Hn⟩ := near P0.h0 P0.hσ P0.hT H.R0 (ε := ε / (2 * m)) (by positivity)
  obtain ⟨C₂, C₂0, Hb⟩ := bad_le (h := h) (σ := σ) (T := T) η0 1 1
  have l1 : Tendsto (fun i => ENNReal.ofReal (C₂ * (1 / d i) ^ 1)) atTop (𝓝 0) := by
    have : Tendsto (fun i => C₂ * (1 / d i) ^ 1) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp H.dim).const_mul C₂
    simpa using ENNReal.tendsto_ofReal this
  have l2 : ∀ᶠ i in atTop, |ν i ^ 2 * d i ^ 2 - T| ≤ η :=
    (Metric.tendsto_nhds.mp H.refr η η0).mono fun i hi => by rw [← Real.dist_eq]; exact hi.le
  filter_upwards [hm, H.dim.eventually_ge_atTop D₀, l2, H.close η0, (ENNReal.tendsto_nhds_zero.mp l1) (δ / 2) (ENNReal.half_pos hδ.ne')]
    with i i1 i2 i3 i4 i5
  have d4 := (H.par i).d4
  have bad : NL (E i) {ω | ¬ Good h σ (d i) (κ i) R η (1 : E i →L[ℝ] E i) (s i, ω)} ≤ δ / 2 := by
    have b := Hb (E i) (d i) (κ i) (ν i) 1 (H.par i) nrm_one (by linarith) R (dirac (s i)) inferInstance
    have mo : MeasurableSet {s : E i × Dir (E i) | η ≤ dist (obs s) (R, 0)} :=
      measurableSet_le measurable_const (measurable_obs.dist measurable_const)
    rw [Measure.dirac_apply' _ mo, Set.indicator_of_notMem (by simpa using i4), zero_add, Measure.dirac_prod] at b
    refine le_trans ?_ (b.trans i5)
    exact Measure.le_map_apply (μ := NL (E i)) (f := Prod.mk (s i)) measurable_prodMk_left.aemeasurable
      {q | ¬ Good h σ (d i) (κ i) R η (1 : E i →L[ℝ] E i) q}
  refine (cover (NL (E i)) (q := fun ω => m ≤ ‖W i ω‖) (r := fun ω => ¬ Good h σ (d i) (κ i) R η (1 : E i →L[ℝ] E i) (s i, ω))
    fun ω hω hc G => ?_).trans ((add_le_add i1 bad).trans_eq (ENNReal.add_halves δ))
  have g := Hn (E i) (d i) (κ i) (ν i) 1 (H.par i) i2 i3 (s i, ω) G (e i)
  change ‖co (d i) (e i) (step h σ (d i) (κ i) (ν i) (s i) ω) - lin h σ (c0 h σ T R) (co (d i) (e i) (s i)) ![⟪e i, ω.1⟫, ⟪e i, ω.2⟫]‖ ≤
    ε / (2 * m) * (‖co (d i) (e i) (s i)‖ + ‖(![⟪e i, ω.1⟫, ⟪e i, ω.2⟫] : Fin 2 → ℝ)‖) at g
  rw [lin_eq] at g
  have hWi : W i ω = ‖co (d i) (e i) (s i)‖ + ‖(![⟪e i, ω.1⟫, ⟪e i, ω.2⟫] : Fin 2 → ℝ)‖ := by rw [hW]
  rw [← hWi] at g
  rw [not_le, Real.norm_of_nonneg (W0 i ω)] at hc
  have : ε / (2 * m) * W i ω ≤ ε / (2 * m) * m := mul_le_mul_of_nonneg_left hc.le (by positivity)
  have e2 : ε / (2 * m) * m = ε / 2 := by field_simp
  linarith
