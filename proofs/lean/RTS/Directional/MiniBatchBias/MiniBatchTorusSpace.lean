import RTS.Directional.MiniBatchBias.MiniBatchTheorem

/-!
# The mini-batch bias on a torus and on the whole space (paper: `thm:minibatch`)

`minibatch_torus`: the potential is smooth and periodic with respect to a lattice.
`minibatch_space`: the score is smooth with bounded derivatives and points inward at large distances.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.MinibatchInstances

open StepLyap ChainStep StepSplitting StepExpansion StepBias ChainDecay ChainBounds ChainGenerator StationaryLaw TargetLaw
  BiasFormula MinibatchBias MinibatchTheorem DerivNorm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {β : Type*} [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]

/-- The statement. `N` measures growth: test functions and solutions have derivatives that grow more slowly than
`exp (θ N)` for every `θ > 0`. -/
def Bias (N : E × E → ℝ) (Γ : Set E) (pr : Measure E) (s : E → E) (n : β → E → E) (Sh : β → E → E →L[ℝ] E)
    (ν : Measure β) (Kh : ℝ → β → E → E →L[ℝ] E) (γ : ℝ) : Prop :=
  ∃ h₁, 0 < h₁ ∧
    (∀ h, 0 < h → h ≤ h₁ → (∃ μ : Measure (E × E), IsProbabilityMeasure μ ∧ Stat Γ (Pk s n ν Kh γ h) μ) ∧
      ∀ μ μ' : Measure (E × E), IsProbabilityMeasure μ → IsProbabilityMeasure μ' → Stat Γ (Pk s n ν Kh γ h) μ →
        Stat Γ (Pk s n ν Kh γ h) μ' → ∀ f : E × E → ℝ≥0∞, Measurable f → InvE Γ f →
          ∫⁻ z, f z ∂μ = ∫⁻ z, f z ∂μ') ∧
    ∀ f : E → ℝ, Test N Γ (fun z : E × E => f z.1) → ∃ φ, Test N Γ φ ∧
      (∀ z, gen s γ φ z = f z.1 - ∫ x, f x ∂pr) ∧
      ∃ D, 0 ≤ D ∧ ∀ h, 0 < h → h ≤ h₁ → ∀ μ : Measure (E × E), IsProbabilityMeasure μ →
        Stat Γ (Pk s n ν Kh γ h) μ → Integrable (fun z => f z.1) μ ∧
        |∫ z, f z.1 ∂μ - (∫ x, f x ∂pr + h ^ 2 * (-∫ z, T0 s γ φ z ∂pr.prod (stdGaussian E) -
          ∫ z, noiseTerm s n Sh ν φ z ∂pr.prod (stdGaussian E)))| ≤ D * h ^ 3

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem slow_swap {V N : E × E → ℝ} {C : ℝ} (hC : 0 < C) (h : ∀ z, V z ≤ C * (1 + N z)) {f : E × E → ℝ}
    (hf : Slow V f) : Slow N f := fun θ hθ => by
  obtain ⟨A, A0, hA⟩ := hf (θ / C) (by positivity)
  refine ⟨A * exp θ, by positivity, fun z => (hA z).trans ?_⟩
  rw [mul_assoc, ← exp_add]
  gcongr
  calc θ / C * V z ≤ θ / C * (C * (1 + N z)) := by gcongr; exact h z
    _ = _ := by field_simp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem test_swap {V N : E × E → ℝ} {C : ℝ} (hC : 0 < C) (h : ∀ z, V z ≤ C * (1 + N z)) {Γ : Set E}
    {f : E × E → ℝ} (hf : Test V Γ f) : Test N Γ f :=
  ⟨⟨hf.1.1, fun k => slow_swap hC h (hf.1.2 k)⟩, hf.2⟩

variable {n : β → E → E} {Sh : β → E → E →L[ℝ] E} {ν : Measure β} [IsProbabilityMeasure ν]
  {Kh : ℝ → β → E → E →L[ℝ] E} {M : ℕ → ℝ} {h₀ R : ℝ} {U : E → ℝ} {s : E → E} {γ : ℝ}

theorem bias_of {Γ : Set E} {r : E → E} {m : Measure E} {g : E → E} {W : E → ℝ} {S : ℕ → ℝ} {a κ K L C : ℝ}
    (T : Space Γ r m U s g W S γ a κ K L C) (B : Batch Γ n Sh ν Kh M h₀ R) {N : E × E → ℝ} {c : ℝ} (hc : 0 < c)
    (h1 : ∀ z, Vq a W z ≤ c * (1 + N z)) (h2 : ∀ z, N z ≤ c * (1 + Vq a W z)) :
    Bias N Γ (m.tilted fun x => -U x) s n Sh ν Kh γ := by
  obtain ⟨h₁, h10, e, F⟩ := minibatch T B
  refine ⟨h₁, h10, e, fun f hf => ?_⟩
  obtain ⟨φ, t, q⟩ := F f (test_swap hc h2 hf)
  exact ⟨φ, test_swap hc h1 t, q⟩

/-- The target satisfies the conditions of `Space` with an energy equivalent to `N`. -/
def Good (N : E × E → ℝ) (Γ : Set E) (r : E → E) (m : Measure E) (U : E → ℝ) (s : E → E) (γ : ℝ) : Prop :=
  ∃ (g : E → E) (W : E → ℝ) (S : ℕ → ℝ) (a κ K L C c : ℝ), Space Γ r m U s g W S γ a κ K L C ∧ 0 < c ∧
    (∀ z, Vq a W z ≤ c * (1 + N z)) ∧ ∀ z, N z ≤ c * (1 + Vq a W z)

/-- The Poisson equation `gen φ = g - ∫ g` has a solution of slow growth for every `g` of slow growth. -/
def Solvable (N : E × E → ℝ) (Γ : Set E) (pr : Measure E) (s : E → E) (γ : ℝ) : Prop :=
  ∀ g, Test N Γ g → ∃ φ, Test N Γ φ ∧ ∀ z, gen s γ φ z = g z - ∫ y, g y ∂pr.prod (stdGaussian E)

theorem Good.bias {N : E × E → ℝ} {Γ : Set E} {r : E → E} {m : Measure E} (G : Good N Γ r m U s γ)
    (B : Batch Γ n Sh ν Kh M h₀ R) : Bias N Γ (m.tilted fun x => -U x) s n Sh ν Kh γ := by
  obtain ⟨g, W, S, a, κ, K, L, C, c, T, hc, h1, h2⟩ := G
  exact bias_of T B hc h1 h2

omit [IsProbabilityMeasure ν] in
theorem Good.solvable {N : E × E → ℝ} {Γ : Set E} {r : E → E} {m : Measure E} (G : Good N Γ r m U s γ) :
    Solvable N Γ (m.tilted fun x => -U x) s γ := fun g hg => by
  obtain ⟨g', W, S, a, κ, K, L, C, c, T, hc, h1, h2⟩ := G
  obtain ⟨κ', K', θ₀, Cv, n₀, Y⟩ := sys T
  obtain ⟨θ, θ0, iV⟩ := T.iV
  have Q := quad_of_sys Y
  have P : Prd (Vq a W) Γ s (m.tilted fun x => -U x) :=
    prd Q T.base T.smooth T.grad T.pU T.iU (scs T) θ0 iV
  have pp := P.prob
  -- the generator has mean zero: the case of one batch without noise
  have H0 : Noise (Vq a W) Γ s (fun (_ : Unit) _ => (0 : E)) (fun _ _ => 0) (dirac ()) (fun _ _ _ => 1) 1
      (max C 0) := by
    have V0 := Vq_nonneg T.conf
    refine ⟨le_max_right _ _, scs T, fun _ => SC.const V0 _, fun _ => SC.const V0 _, T.ps, fun _ _ _ _ => rfl,
      fun _ _ _ _ => rfl, fun z => (T.conf.bs z).trans ?_, fun _ _ => by simp, fun _ _ => by simp, fun _ => by simp,
      fun _ _ => by simp, fun h _ _ _ _ => ?_, fun _ _ => continuous_const⟩
    · have := V0 z
      gcongr; exact le_max_left _ _
    · simp only [smul_zero, sub_zero, sub_self, norm_zero]
      have := le_max_right C 0
      positivity
  have hρ : Ref (Vq a W) Γ s γ ((m.tilted fun x => -U x).prod (stdGaussian E)) :=
    ⟨by infer_instance, P.int, fun φ hφ => int_gen Q P H0 hφ γ⟩
  obtain ⟨φ, t, e⟩ := solve Y hρ (test_swap hc h2 hg)
  exact ⟨φ, test_swap hc h1 t, e⟩

section torus
variable {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem fract_meas [NormedSpace ℝ E] [FiniteDimensional ℝ E] (b : Module.Basis ι ℝ E) : Measurable (ZSpan.fract b) := by
  have e : ZSpan.fract b = fun x => ∑ i, Int.fract (b.repr x i) • b i := funext fun x => by
    conv_lhs => rw [← b.sum_repr (ZSpan.fract b x)]
    simp only [ZSpan.repr_fract_apply]
  rw [e]
  refine Finset.measurable_sum _ fun i _ => ?_
  have c : Continuous fun x => b.repr x i := (b.coord i).continuous_of_finiteDimensional
  exact (measurable_fract.comp c.measurable).smul_const _

omit [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem fract_le [NormedSpace ℝ E] (b : Module.Basis ι ℝ E) (x : E) : ‖ZSpan.fract b x‖ ≤ ∑ i, ‖b i‖ :=
  ZSpan.norm_fract_le b x

theorem good_torus (hγ : 0 < γ) (hU : ContDiff ℝ ∞ U) (hs : ContDiff ℝ ∞ s)
    (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫) (pU : ∀ g ∈ lat b, ∀ x, U (x + g) = U x) :
    Good (fun z : E × E => ‖z.2‖ ^ 2) (lat b) (ZSpan.fract b) (volume.restrict (ZSpan.fundamentalDomain b)) U s γ := by
  have ps : ∀ g ∈ lat b, ∀ x, s (x + g) = s x := fun g hg x => by
    refine ext_inner_right ℝ fun w => ?_
    have := congrArg (fun L : E →L[ℝ] ℝ => L w) (per_fderiv pU g hg x)
    beta_reduce at this
    rw [gr, gr] at this; linarith
  have bd : ∀ i, ∃ A, 0 ≤ A ∧ ∀ x, ‖iteratedFDeriv ℝ i s x‖ ≤ A := fun i =>
    per_bdd b (hs.continuous_iteratedFDeriv (m := i) (by exact_mod_cast le_top)) fun g hg x => by
      rw [← iteratedFDeriv_comp_add_right]; congr 1; exact funext fun y => ps g hg y
  choose S S0 hS using bd
  obtain ⟨A, A0, hA⟩ := per_bdd b hs.continuous ps
  obtain ⟨A', A'0, hA'⟩ := per_bdd b hU.continuous pU
  have ev : ∀ z : E × E, Vq 0 (fun _ : E => (0 : ℝ)) z = ‖z.2‖ ^ 2 := fun z => by simp [Vq]
  have fin : IsFiniteMeasure ((volume : Measure E).restrict (ZSpan.fundamentalDomain b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (ZSpan.fundamentalDomain_isBounded b).measure_lt_top⟩
  have B0 := base_cell (E := E) b
  have iU : Integrable (fun x => exp (-U x)) (volume.restrict (ZSpan.fundamentalDomain b)) :=
    Integrable.of_bound (by have := hU.continuous; fun_prop) (exp A') (.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
      have := (abs_le.mp (hA' x)).1
      exact exp_le_exp.mpr (by linarith))
  have T : Space (lat b) (ZSpan.fract b) (volume.restrict (ZSpan.fundamentalDomain b)) U s (fun _ => 0) (fun _ => 0) S
      γ 0 γ (A ^ 2 / γ) 0 (1 + A ^ 2) := by
    refine ⟨⟨hγ, le_rfl, hγ, by positivity, le_rfl, by positivity, fun _ => le_rfl, continuous_const, fun x d => by simp,
      fun z => ?_, fun z => ?_, fun z => ?_, fun z => ?_⟩, ⟨hs, fun i _ => hS i⟩, ps, fun g _ z => by simp [Vq],
      fun Q => ?_, ⟨fract_meas b, fun x => ?_, fun g hg x => ZSpan.fract_add_ZSpan b x hg⟩, B0, hU, gr, pU, iU, ?_⟩
    · rw [ev]; nlinarith [sq_nonneg ‖z.2‖, sq_nonneg A, mul_nonneg (sq_nonneg A) (sq_nonneg ‖z.2‖)]
    · rw [ev]
      have : ‖s z.1‖ ^ 2 ≤ A ^ 2 := by gcongr; exact hA _
      nlinarith [sq_nonneg ‖z.2‖, mul_nonneg (sq_nonneg A) (sq_nonneg ‖z.2‖)]
    · rw [ev]
      have : 0 ≤ (1 + A ^ 2) * (1 + ‖z.2‖ ^ 2) := by positivity
      simpa using this
    · rw [ev]
      simp only [zero_smul, add_zero, inner_zero_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
      have x1 := real_inner_le_norm z.2 (s z.1)
      have x2 : ‖z.2‖ * ‖s z.1‖ ≤ ‖z.2‖ * A := by gcongr; exact hA _
      have x3 : 2 * (‖z.2‖ * A) ≤ γ * ‖z.2‖ ^ 2 + A ^ 2 / γ := by
        have : γ * ‖z.2‖ ^ 2 + A ^ 2 / γ - 2 * (‖z.2‖ * A) = (γ * ‖z.2‖ - A) ^ 2 / γ := by field_simp; ring
        have := this ▸ (by positivity : 0 ≤ (γ * ‖z.2‖ - A) ^ 2 / γ)
        linarith
      linarith
    · refine ⟨2 * ∑ i, ‖b i‖ + 2 * (1 + |Q|), fun z z' hz hz' => ?_⟩
      rw [ev] at hz hz'
      have vb : ∀ v : E, ‖v‖ ^ 2 ≤ Q → ‖v‖ ≤ 1 + |Q| := fun v hv => by
        nlinarith [le_abs_self Q, abs_nonneg Q, norm_nonneg v, sq_nonneg (‖v‖ - 1)]
      have p1 : 0 ≤ ∑ i, ‖b i‖ := sum_nonneg fun _ _ => norm_nonneg _
      refine ⟨-(ZSpan.floor b z'.1 : E) + (ZSpan.floor b z.1 : E),
        add_mem (neg_mem (ZSpan.floor b z'.1).2) (ZSpan.floor b z.1).2, ?_⟩
      have e : z' + (-(ZSpan.floor b z'.1 : E) + (ZSpan.floor b z.1 : E), 0) - z =
          (ZSpan.fract b z'.1 - ZSpan.fract b z.1, z'.2 - z.2) := by
        refine Prod.ext ?_ ?_
        · simp only [Prod.fst_add, Prod.fst_sub, ZSpan.fract_apply]; abel
        · simp only [Prod.snd_add, Prod.snd_sub, add_zero]
      rw [e, Prod.norm_def]
      have q := abs_nonneg Q
      refine max_le ?_ ?_
      · exact (norm_sub_le _ _).trans (by linarith [fract_le b z.1, fract_le b z'.1])
      · exact (norm_sub_le _ _).trans (by linarith [vb _ hz, vb _ hz'])
    · have : ZSpan.fract b x - x = -(ZSpan.floor b x : E) := by rw [ZSpan.fract_apply]; abel
      rw [this]; exact neg_mem (ZSpan.floor b x).2
    · refine ⟨1 / 4, by norm_num, ?_⟩
      simp only [ev]
      have : NeZero ((volume : Measure E).restrict (ZSpan.fundamentalDomain b)) := ⟨B0.ne⟩
      have := isProbabilityMeasure_tilted iU
      have g : Integrable (fun v : E => exp (1 / 4 * ‖v‖ ^ 2)) (stdGaussian E) :=
        ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal (.of_forall fun _ => (exp_pos _).le)).mpr (by
          rw [NoiseMoments.lintegral_exp_sq (by norm_num)]; exact ENNReal.ofReal_lt_top)⟩
      exact g.comp_snd _
  exact ⟨_, _, _, _, _, _, _, _, 1, T, one_pos, fun z => by rw [ev]; linarith, fun z => by rw [ev]; linarith⟩

/-- **The mini-batch bias on a torus.** -/
theorem minibatch_torus (hγ : 0 < γ) (hU : ContDiff ℝ ∞ U) (hs : ContDiff ℝ ∞ s)
    (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫) (pU : ∀ g ∈ lat b, ∀ x, U (x + g) = U x)
    (B : Batch (lat b) n Sh ν Kh M h₀ R) :
    Bias (fun z : E × E => ‖z.2‖ ^ 2) (lat b)
      ((volume.restrict (ZSpan.fundamentalDomain b)).tilted fun x => -U x) s n Sh ν Kh γ :=
  (good_torus b hγ hU hs gr pU).bias B

/-- **The Poisson equation on a torus.** -/
theorem poisson_torus (hγ : 0 < γ) (hU : ContDiff ℝ ∞ U) (hs : ContDiff ℝ ∞ s)
    (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫) (pU : ∀ g ∈ lat b, ∀ x, U (x + g) = U x) :
    Solvable (fun z : E × E => ‖z.2‖ ^ 2) (lat b)
      ((volume.restrict (ZSpan.fundamentalDomain b)).tilted fun x => -U x) s γ :=
  (good_torus b hγ hU hs gr pU).solvable

end torus

section space

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem ray (hU : ContDiff ℝ ∞ U) (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫) (x d : E) (t : ℝ) :
    HasDerivAt (fun t : ℝ => U (x + t • d)) (-⟪s (x + t • d), d⟫) t := by
  have h1 : HasDerivAt (fun t : ℝ => x + t • d) d t := by
    simpa using ((hasDerivAt_id t).smul_const d).const_add x
  rw [← gr]
  exact ((hU.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt t h1

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- The potential along a step. -/
theorem descent (hU : ContDiff ℝ ∞ U) (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫) {l : ℝ} (l0 : 0 ≤ l)
    (hl : ∀ x y, ‖s x - s y‖ ≤ l * ‖x - y‖) (x d : E) : U (x + d) ≤ U x - ⟪d, s x⟫ + l * ‖d‖ ^ 2 := by
  let f : ℝ → ℝ := fun t => U (x + t • d) + t * ⟪d, s x⟫ - l * ‖d‖ ^ 2 * t ^ 2
  have df : ∀ t, HasDerivAt f (-⟪s (x + t • d), d⟫ + ⟪d, s x⟫ - l * ‖d‖ ^ 2 * (2 * t)) t := fun t => by
    have := ((ray hU gr x d t).add ((hasDerivAt_id t).mul_const ⟪d, s x⟫)).sub
      (((hasDerivAt_id t).pow 2).const_mul (l * ‖d‖ ^ 2))
    refine this.congr_deriv ?_
    simp
  have an : AntitoneOn f (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) (fun t _ => (df t).continuousAt.continuousWithinAt)
      (fun t _ => (df t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(df t).deriv]
    have a1 : ⟪s x - s (x + t • d), d⟫ ≤ l * (t * ‖d‖) * ‖d‖ := by
      refine (real_inner_le_norm _ _).trans ?_
      gcongr
      refine (hl _ _).trans (le_of_eq ?_)
      rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
    rw [inner_sub_left] at a1
    rw [real_inner_comm (s x) d]
    have : 0 ≤ l * ‖d‖ ^ 2 * t := by have := ht.1; positivity
    nlinarith
  have := an (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [f, one_smul, zero_smul, add_zero, one_mul, zero_mul, one_pow] at this
  norm_num at this
  linarith

omit [MeasurableSpace E] [BorelSpace E] in
/-- A potential with an inward score is bounded below. -/
theorem below (hU : ContDiff ℝ ∞ U) (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫) {α ζ : ℝ} (α0 : 0 < α)
    (z0 : 0 ≤ ζ) (inw : ∀ x, ⟪x, s x⟫ ≤ -α * ‖x‖ ^ 2 + ζ) : ∃ c, ∀ x, c ≤ U x := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = √(ζ / α) := ⟨_, rfl⟩
  have r0 : 0 ≤ ρ := by rw [hρ]; exact sqrt_nonneg _
  have r2 : α * ρ ^ 2 = ζ := by rw [hρ, sq_sqrt (by positivity)]; field_simp
  obtain ⟨c, hc⟩ := (isCompact_closedBall (0 : E) ρ).exists_bound_of_continuousOn hU.continuous.continuousOn
  have hc' : ∀ x, ‖x‖ ≤ ρ → -c ≤ U x := fun x hx => (abs_le.mp (hc x (by simpa using hx))).1
  refine ⟨-c, fun x => ?_⟩
  rcases le_or_gt ‖x‖ ρ with h | h
  · exact hc' x h
  · have x0 : 0 < ‖x‖ := r0.trans_lt h
    have mo : MonotoneOn (fun t : ℝ => U (0 + t • x)) (Set.Icc (ρ / ‖x‖) 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun t _ => (ray hU gr 0 x t).continuousAt.continuousWithinAt)
        (fun t _ => (ray hU gr 0 x t).differentiableAt.differentiableWithinAt) fun t ht => ?_
      rw [interior_Icc] at ht
      rw [(ray hU gr 0 x t).deriv]
      have t0 : 0 < t := (by positivity : 0 ≤ ρ / ‖x‖).trans_lt ht.1
      have k := inw (t • x)
      rw [inner_smul_left, conj_trivial, norm_smul, Real.norm_eq_abs, abs_of_pos t0] at k
      have t1 : ρ ≤ t * ‖x‖ := ((div_lt_iff₀ x0).mp ht.1).le
      have t2 : α * ρ ^ 2 ≤ α * (t * ‖x‖) ^ 2 := by gcongr
      have : t * ⟪x, s (t • x)⟫ ≤ 0 := by linarith
      rw [zero_add, real_inner_comm]
      have := nonpos_of_mul_nonpos_right this t0
      linarith
    have q1 : ρ / ‖x‖ ≤ 1 := (div_le_one x0).mpr h.le
    have := mo (Set.left_mem_Icc.mpr q1) (Set.right_mem_Icc.mpr q1) q1
    simp only [zero_add, one_smul] at this
    refine (hc' _ ?_).trans this
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_mul_cancel₀ _ x0.ne']

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- A nonnegative potential with an inward score grows quadratically. -/
theorem grows (hU : ContDiff ℝ ∞ U) (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫) (U0 : ∀ x, 0 ≤ U x) {α ζ : ℝ}
    (z0 : 0 ≤ ζ) (inw : ∀ x, ⟪x, s x⟫ ≤ -α * ‖x‖ ^ 2 + ζ) (x : E) : 3 / 8 * α * ‖x‖ ^ 2 - ζ ≤ U x := by
  let f : ℝ → ℝ := fun t => U (0 + t • x) - α * ‖x‖ ^ 2 / 2 * t ^ 2 + 2 * ζ * t
  have df : ∀ t, HasDerivAt f (-⟪s (0 + t • x), x⟫ - α * ‖x‖ ^ 2 / 2 * (2 * t) + 2 * ζ) t := fun t => by
    have := ((ray hU gr 0 x t).sub (((hasDerivAt_id t).pow 2).const_mul (α * ‖x‖ ^ 2 / 2))).add
      ((hasDerivAt_id t).const_mul (2 * ζ))
    refine this.congr_deriv ?_
    simp
  have mo : MonotoneOn f (Set.Icc (1 / 2) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun t _ => (df t).continuousAt.continuousWithinAt)
      (fun t _ => (df t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(df t).deriv]
    have t0 : 0 < t := by linarith [ht.1]
    have k := inw (t • x)
    rw [inner_smul_left, conj_trivial, norm_smul, Real.norm_eq_abs, abs_of_pos t0] at k
    rw [zero_add, real_inner_comm]
    have : 0 ≤ t * (-⟪x, s (t • x)⟫ - α * ‖x‖ ^ 2 / 2 * (2 * t) + 2 * ζ) := by nlinarith [ht.1]
    exact nonneg_of_mul_nonneg_right this t0
  have := mo (Set.left_mem_Icc.mpr (by norm_num)) (Set.right_mem_Icc.mpr (by norm_num)) (by norm_num)
  simp only [f, zero_add, one_smul] at this
  have := U0 ((1 / 2 : ℝ) • x)
  linarith

theorem gauss_int {c : ℝ} (hc : 0 < c) : Integrable (fun x : E => exp (-c * ‖x‖ ^ 2)) := by
  have I := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := E) hc
  exact Integrable.of_integral_ne_zero (by rw [I]; positivity)

omit [IsProbabilityMeasure ν] in
/-- Adding a constant to the potential does not change the target. -/
theorem tilt_const (m : Measure E) (U : E → ℝ) (c : ℝ) :
    (m.tilted fun x => -(U x + c)) = m.tilted fun x => -U x := by
  have e : ∀ x, exp (-(U x + c)) = exp (-c) * exp (-U x) := fun x => by rw [← exp_add]; congr 1; ring
  simp only [Measure.tilted, e, integral_const_mul]
  congr 1; funext x
  rw [mul_div_mul_left _ _ (exp_pos _).ne']

/-- The whole space, for a nonnegative potential. -/
theorem space_nonneg (hγ : 0 < γ) (hU : ContDiff ℝ ∞ U) (U0 : ∀ x, 0 ≤ U x) (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫)
    {S : ℕ → ℝ} (hs : Force s S) {α ζ : ℝ} (α0 : 0 < α) (z0 : 0 ≤ ζ) (inw : ∀ x, ⟪x, s x⟫ ≤ -α * ‖x‖ ^ 2 + ζ) :
    Good (fun z : E × E => ‖z‖ ^ 2) {0} id volume U s γ := by
  obtain ⟨l, hl'⟩ : ∃ l, l = S 1 := ⟨_, rfl⟩
  have l0 : 0 ≤ l := hl' ▸ (norm_nonneg _).trans (hs.bound 1 le_rfl 0)
  have hl : ∀ x y, ‖s x - s y‖ ≤ l * ‖x - y‖ := hl' ▸ lip_of hs.smooth (hs.bound 1 le_rfl)
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = ‖s 0‖ := ⟨_, rfl⟩
  have σ0 : 0 ≤ σ := hσ ▸ norm_nonneg _
  let W : E → ℝ := fun x => 2 * U x + γ ^ 2 / 4 * ‖x‖ ^ 2
  let g : E → E := fun x => (-2 : ℝ) • s x + (γ ^ 2 / 2) • x
  have W0 : ∀ x, 0 ≤ W x := fun x => by have := U0 x; positivity
  -- lower bounds for the energy
  have lx : ∀ z : E × E, γ ^ 2 / 4 * ‖z.1‖ ^ 2 ≤ Vq (γ / 2) W z := fun z => by
    simp only [Vq, W]; nlinarith [sq_nonneg ‖z.2 + (γ / 2) • z.1‖, U0 z.1]
  have V0 : ∀ z : E × E, 0 ≤ Vq (γ / 2) W z := fun z => le_trans (by positivity) (lx z)
  have lv : ∀ z : E × E, ‖z.2‖ ^ 2 ≤ 4 * Vq (γ / 2) W z := fun z => by
    have e : z.2 = (z.2 + (γ / 2) • z.1) - (γ / 2) • z.1 := by abel
    have a1 : ‖z.2‖ ≤ ‖z.2 + (γ / 2) • z.1‖ + γ / 2 * ‖z.1‖ := by
      conv_lhs => rw [e]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul (γ / 2), Real.norm_eq_abs, abs_of_pos (by positivity)]
    have a2 : ‖z.2‖ ^ 2 ≤ (‖z.2 + (γ / 2) • z.1‖ + γ / 2 * ‖z.1‖) ^ 2 := by gcongr
    have a3 : ‖z.2 + (γ / 2) • z.1‖ ^ 2 ≤ Vq (γ / 2) W z := by simp only [Vq]; linarith [W0 z.1]
    nlinarith [lx z, sq_nonneg (‖z.2 + (γ / 2) • z.1‖ - γ / 2 * ‖z.1‖)]
  have l1 : ∀ z : E × E, ‖z.1‖ ^ 2 ≤ 4 / γ ^ 2 * Vq (γ / 2) W z := fun z => by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith [lx z]
  have ns : ∀ x, ‖s x‖ ^ 2 ≤ 2 * σ ^ 2 + 2 * l ^ 2 * ‖x‖ ^ 2 := fun x => by
    have a1 : ‖s x‖ ≤ σ + l * ‖x‖ := by
      have := hl x 0
      rw [sub_zero] at this
      rw [hσ]; linarith [norm_sub_norm_le (s x) (s 0)]
    calc _ ≤ (σ + l * ‖x‖) ^ 2 := by gcongr
      _ ≤ _ := by nlinarith [sq_nonneg (σ - l * ‖x‖)]
  obtain ⟨c₂, hc₂⟩ : ∃ c₂, c₂ = 2 * σ ^ 2 + 2 * l ^ 2 * (4 / γ ^ 2) := ⟨_, rfl⟩
  have c20 : 0 ≤ c₂ := by rw [hc₂]; positivity
  have nsV : ∀ z : E × E, ‖s z.1‖ ^ 2 ≤ c₂ * (1 + Vq (γ / 2) W z) := fun z => by
    have a := mul_le_mul_of_nonneg_left (l1 z) (by positivity : 0 ≤ 2 * l ^ 2)
    have b1 : 0 ≤ 2 * l ^ 2 * (4 / γ ^ 2) := by positivity
    have b2 : 0 ≤ 2 * σ ^ 2 * Vq (γ / 2) W z := mul_nonneg (by positivity) (V0 z)
    rw [hc₂]; linarith [ns z.1]
  -- an upper bound for the energy
  have hUu : ∀ x, U x ≤ U 0 + σ ^ 2 + (1 + l) * ‖x‖ ^ 2 := fun x => by
    have := descent hU gr l0 hl 0 x
    rw [zero_add] at this
    have i := neg_le_of_abs_le (abs_real_inner_le_norm x (s 0))
    rw [← hσ] at i
    nlinarith [sq_nonneg (‖x‖ - σ), sq_nonneg ‖x‖, sq_nonneg σ]
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = 3 / 4 * γ ^ 2 + 2 * (1 + l) := ⟨_, rfl⟩
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ = 2 * U 0 + 2 * σ ^ 2 := ⟨_, rfl⟩
  have c10 : 0 < c₁ := by rw [hc₁]; positivity
  have c00 : 0 ≤ c₀ := by rw [hc₀]; have := U0 0; positivity
  have uV : ∀ z : E × E, Vq (γ / 2) W z ≤ 2 * ‖z.2‖ ^ 2 + c₁ * ‖z.1‖ ^ 2 + c₀ := fun z => by
    have a1 : ‖z.2 + (γ / 2) • z.1‖ ^ 2 ≤ (‖z.2‖ + γ / 2 * ‖z.1‖) ^ 2 := by
      gcongr
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have a2 := hUu z.1
    simp only [Vq, W]
    rw [hc₁, hc₀]
    nlinarith [sq_nonneg (‖z.2‖ - γ / 2 * ‖z.1‖)]
  have low := grows hU gr U0 z0 inw
  have iU : Integrable (fun x => exp (-U x)) (volume : Measure E) := by
    refine ((gauss_int (E := E) (by positivity : 0 < 3 / 8 * α)).const_mul (exp ζ)).mono'
      (by have := hU.continuous; fun_prop) (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), ← exp_add]
    exact exp_le_exp.mpr (by linarith [low x])
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = min (γ / 2) (γ * α / c₁) := ⟨_, rfl⟩
  have κ0 : 0 < κ := by rw [hκ]; positivity
  have κ1 : κ ≤ γ / 2 := by rw [hκ]; exact min_le_left _ _
  have κ2 : κ * c₁ ≤ γ * α := (le_div_iff₀ c10).mp (by rw [hκ]; exact min_le_right _ _)
  have T : Space ({0} : Set E) id volume U s g W S γ (γ / 2) κ (γ * ζ + κ * c₀) (2 * l + γ ^ 2 / 4)
      (4 + 9 * c₂ + 2 * γ ^ 2) := by
    have big : ∀ z : E × E, 0 ≤ 1 + Vq (γ / 2) W z := fun z => by linarith [V0 z]
    refine ⟨⟨hγ, by positivity, κ0, by positivity, by positivity, by positivity, W0, ?_, fun x d => ?_, fun z => ?_,
      fun z => ?_, fun z => ?_, fun z => ?_⟩, hs, fun g hg x => ?_, fun g hg z => ?_, fun Q => ?_,
      ⟨measurable_id, fun x => by simp, fun g hg x => ?_⟩, base_space, hU, gr, fun g hg x => ?_, iU, ?_⟩
    · have := hU.continuous
      fun_prop
    · have a1 := descent hU gr l0 hl x d
      simp only [W, g]
      rw [norm_add_sq_real, inner_add_right, inner_smul_right, inner_smul_right, real_inner_comm d x]
      linarith
    · have := lv z
      have b1 : 0 ≤ (9 * c₂ + 2 * γ ^ 2) * (1 + Vq (γ / 2) W z) := mul_nonneg (by positivity) (big z)
      linarith
    · have := nsV z
      have b1 : 0 ≤ (4 + 8 * c₂ + 2 * γ ^ 2) * (1 + Vq (γ / 2) W z) := mul_nonneg (by positivity) (big z)
      linarith
    · have a1 : ‖g z.1‖ ^ 2 ≤ (2 * ‖s z.1‖ + γ ^ 2 / 2 * ‖z.1‖) ^ 2 := by
        gcongr
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < γ ^ 2 / 2)]
        norm_num
      have a2 : (2 * ‖s z.1‖ + γ ^ 2 / 2 * ‖z.1‖) ^ 2 ≤ 8 * ‖s z.1‖ ^ 2 + 2 * γ ^ 2 * (γ ^ 2 / 4 * ‖z.1‖ ^ 2) := by
        nlinarith [sq_nonneg (2 * ‖s z.1‖ - γ ^ 2 / 2 * ‖z.1‖)]
      have a3 := mul_le_mul_of_nonneg_left (lx z) (by positivity : 0 ≤ 2 * γ ^ 2)
      have b1 : 0 ≤ (4 + c₂) * (1 + Vq (γ / 2) W z) := mul_nonneg (by positivity) (big z)
      have b2 : 0 ≤ 2 * γ ^ 2 := by positivity
      linarith [nsV z]
    · have a1 := inw z.1
      have a2 := uV z
      have e : 2 * ⟪z.2 + (γ / 2) • z.1, s z.1 - γ • z.2 + (γ / 2) • z.2⟫ + ⟪z.2, g z.1⟫ =
          γ * ⟪z.1, s z.1⟫ - γ * ‖z.2‖ ^ 2 := by
        simp only [g, inner_add_left, inner_add_right, inner_sub_right, inner_smul_left, inner_smul_right, conj_trivial,
          real_inner_self_eq_norm_sq, real_inner_comm z.1 z.2]
        ring
      rw [e]
      have b1 := mul_le_mul_of_nonneg_left a1 hγ.le
      have b2 := mul_le_mul_of_nonneg_left a2 κ0.le
      have b3 := mul_le_mul_of_nonneg_right κ1 (sq_nonneg ‖z.2‖)
      have b4 := mul_le_mul_of_nonneg_right κ2 (sq_nonneg ‖z.1‖)
      linarith
    · rw [Set.mem_singleton_iff.mp hg, add_zero]
    · rw [Set.mem_singleton_iff.mp hg]
      have : z + ((0 : E), (0 : E)) = z := add_zero z
      rw [this]
    · have fin : ∀ z : E × E, Vq (γ / 2) W z ≤ Q → ‖z‖ ≤ 1 + 4 / γ ^ 2 * |Q| + 4 * |Q| := fun z hz => by
        have q := hz.trans (le_abs_self Q)
        have a1 := (l1 z).trans (mul_le_mul_of_nonneg_left q (by positivity))
        have a2 := lv z
        have b1 : 0 ≤ 4 / γ ^ 2 * |Q| := by positivity
        have b2 := abs_nonneg Q
        rw [Prod.norm_def]
        refine max_le ?_ ?_
        · nlinarith [sq_nonneg (‖z.1‖ - 1), norm_nonneg z.1]
        · nlinarith [sq_nonneg (‖z.2‖ - 1), norm_nonneg z.2]
      refine ⟨2 * (1 + 4 / γ ^ 2 * |Q| + 4 * |Q|), fun z z' hz hz' => ⟨0, rfl, ?_⟩⟩
      have : z' + ((0 : E), (0 : E)) - z = z' - z := by
        rw [show ((0 : E), (0 : E)) = 0 from rfl, add_zero]
      rw [this]
      exact (norm_sub_le _ _).trans (by linarith [fin z hz, fin z' hz'])
    · rw [Set.mem_singleton_iff.mp hg, add_zero]
    · rw [Set.mem_singleton_iff.mp hg, add_zero]
    · obtain ⟨θ, hθ⟩ : ∃ θ, θ = min (1 / 8) (α / (8 * c₁)) := ⟨_, rfl⟩
      have θ0 : 0 < θ := by rw [hθ]; positivity
      have θ1 : θ ≤ 1 / 8 := by rw [hθ]; exact min_le_left _ _
      have θ2 : θ * c₁ ≤ α / 8 := by
        have := (le_div_iff₀ (by positivity)).mp (hθ ▸ min_le_right (1 / 8) (α / (8 * c₁))); linarith
      refine ⟨θ, θ0, ?_⟩
      have := isProbabilityMeasure_tilted iU
      have g1 : Integrable (fun v : E => exp (2 * θ * ‖v‖ ^ 2)) (stdGaussian E) :=
        ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal (.of_forall fun _ => (exp_pos _).le)).mpr (by
          rw [NoiseMoments.lintegral_exp_sq (by linarith)]; exact ENNReal.ofReal_lt_top)⟩
      have g2 : Integrable (fun x : E => exp (θ * c₁ * ‖x‖ ^ 2)) (volume.tilted fun x => -U x) := by
        rw [integrable_tilted_iff iU]
        refine ((gauss_int (E := E) (by positivity : 0 < α / 4)).const_mul (exp ζ)).mono'
          (by have := hU.continuous; fun_prop) (.of_forall fun x => ?_)
        rw [smul_eq_mul, ← exp_add, Real.norm_eq_abs, abs_of_pos (exp_pos _), ← exp_add]
        have := mul_le_mul_of_nonneg_right θ2 (sq_nonneg ‖x‖)
        exact exp_le_exp.mpr (by linarith [low x])
      refine ((g2.mul_prod g1).const_mul (exp (θ * c₀))).mono' ?_ (.of_forall fun z => ?_)
      · have c : Continuous W := by have := hU.continuous; fun_prop
        have : Continuous (Vq (γ / 2) W : E × E → ℝ) := by unfold Vq; fun_prop
        fun_prop
      · rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), ← exp_add, ← exp_add]
        exact exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left (uV z) θ0.le])
  have n1 : ∀ z : E × E, ‖z.1‖ ^ 2 ≤ ‖z‖ ^ 2 := fun z => by gcongr; exact norm_fst_le z
  have n2 : ∀ z : E × E, ‖z.2‖ ^ 2 ≤ ‖z‖ ^ 2 := fun z => by gcongr; exact norm_snd_le z
  refine ⟨_, _, _, _, _, _, _, _, 2 + c₁ + c₀ + 4 / γ ^ 2 + 4, T, by positivity, fun z => ?_, fun z => ?_⟩
  · refine (uV z).trans ?_
    have a1 := mul_le_mul_of_nonneg_left (n1 z) c10.le
    have a2 := n2 z
    have p := sq_nonneg ‖z‖
    have q : 0 ≤ (4 / γ ^ 2 + 4) * (1 + ‖z‖ ^ 2) := by positivity
    have q' : 0 ≤ c₀ * ‖z‖ ^ 2 := by positivity
    linarith
  · have a1 := l1 z
    have a2 := lv z
    have v := V0 z
    have p1 : 0 ≤ 4 / γ ^ 2 * Vq (γ / 2) W z := by positivity
    have q : 0 ≤ (2 + c₁ + c₀) * (1 + Vq (γ / 2) W z) := by positivity
    have q' : 0 ≤ 4 / γ ^ 2 := by positivity
    have : ‖z‖ ^ 2 ≤ 4 / γ ^ 2 * Vq (γ / 2) W z + 4 * Vq (γ / 2) W z := by
      rw [Prod.norm_def]
      rcases max_cases ‖z.1‖ ‖z.2‖ with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> linarith
    linarith

theorem good_space (hγ : 0 < γ) (hU : ContDiff ℝ ∞ U) (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫)
    {S : ℕ → ℝ} (hs : Force s S) {α ζ : ℝ} (α0 : 0 < α) (inw : ∀ x, ⟪x, s x⟫ ≤ -α * ‖x‖ ^ 2 + ζ) :
    ∃ c, Good (fun z : E × E => ‖z‖ ^ 2) {0} id volume (fun x => U x + c) s γ := by
  have z0 : 0 ≤ ζ := by simpa using inw 0
  obtain ⟨c, hc⟩ := below hU gr α0 z0 inw
  exact ⟨-c, space_nonneg hγ (hU.add contDiff_const) (fun x => by linarith [hc x])
    (fun x w => by rw [fderiv_add_const, gr]) hs α0 z0 inw⟩

/-- **The mini-batch bias on the whole space.** -/
theorem minibatch_space (hγ : 0 < γ) (hU : ContDiff ℝ ∞ U) (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫)
    {S : ℕ → ℝ} (hs : Force s S) {α ζ : ℝ} (α0 : 0 < α) (inw : ∀ x, ⟪x, s x⟫ ≤ -α * ‖x‖ ^ 2 + ζ)
    (B : Batch ({0} : Set E) n Sh ν Kh M h₀ R) :
    Bias (fun z : E × E => ‖z‖ ^ 2) {0} (volume.tilted fun x => -U x) s n Sh ν Kh γ := by
  obtain ⟨c, G⟩ := good_space hγ hU gr hs α0 inw
  have := G.bias B
  rwa [tilt_const] at this

/-- **The Poisson equation on the whole space.** -/
theorem poisson_space (hγ : 0 < γ) (hU : ContDiff ℝ ∞ U) (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫)
    {S : ℕ → ℝ} (hs : Force s S) {α ζ : ℝ} (α0 : 0 < α) (inw : ∀ x, ⟪x, s x⟫ ≤ -α * ‖x‖ ^ 2 + ζ) :
    Solvable (fun z : E × E => ‖z‖ ^ 2) {0} (volume.tilted fun x => -U x) s γ := by
  obtain ⟨c, G⟩ := good_space hγ hU gr hs α0 inw
  have := G.solvable
  rwa [tilt_const] at this

end space

end RTS.MinibatchInstances
