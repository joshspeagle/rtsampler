import RTS.Dynamics.GaussianEnergy.TrajectoryAgainstRotation
import RTS.Dynamics.GaussianEnergy.EnergyErrorLimit

/-!
# The limit law and the acceptance rate (paper: `thm:energy`(iii), for MARTS)

The start is drawn from independent standard normals `X₀, X₁, …`: with `D = n + 1`, `q₀ = X₀` is
`N(0, 1)` and `m₀ = X₁² + ⋯ + X_n²` is an independent `χ²_n`, as in `prop:reduction`(ii). Convergence
in law involves only the law at each `D`, so using one sequence for every `D` is no restriction.
-/

open MeasureTheory ProbabilityTheory Filter Topology Real

namespace RTS.EnergyLaw

open RadialStep Trajectory

/-! ### Moments -/

theorem gaussian_fourth : ∫ x, x ^ 4 ∂gaussianReal 0 1 = 3 := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have e : (fun x : ℝ => gaussianPDFReal 0 1 x • x ^ 4) = fun x =>
      (√(2 * π))⁻¹ * (fun y : ℝ => y ^ (4 : ℝ) * exp (-(1 / 2) * y ^ (2 : ℝ))) |x| := by
    funext x
    have h4 : |x| ^ (4 : ℝ) = x ^ 4 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, rpow_natCast, Even.pow_abs (by decide)]
    have h2 : |x| ^ (2 : ℝ) = x ^ 2 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast, sq_abs]
    simp only [gaussianPDFReal, smul_eq_mul, h4, h2, NNReal.coe_one, mul_one, sub_zero]
    rw [show -x ^ 2 / 2 = -(1 / 2) * x ^ 2 by ring]; ring
  rw [e, integral_const_mul, integral_comp_abs (f := fun y : ℝ => y ^ (4 : ℝ) *
    exp (-(1 / 2) * y ^ (2 : ℝ))), integral_rpow_mul_exp_neg_mul_rpow (by norm_num) (by norm_num)
    (by norm_num)]
  have g : Gamma ((4 + 1) / 2) = 3 / 4 * √π := by
    rw [show ((4 : ℝ) + 1) / 2 = (1 / 2 + 1) + 1 by norm_num, Gamma_add_one (by norm_num),
      Gamma_add_one (by norm_num), Gamma_one_half_eq]; ring
  have p : (1 / 2 : ℝ) ^ (-((4 : ℝ) + 1) / 2) = 4 * √2 := by
    rw [one_div, inv_rpow (by norm_num), ← rpow_neg (by norm_num),
      show -(-((4 : ℝ) + 1) / 2) = 2 + 1 / 2 by norm_num, rpow_add (by norm_num), ← sqrt_eq_rpow]
    norm_num
  rw [g, p, sqrt_mul (by norm_num)]
  have : 0 < √π := sqrt_pos.mpr pi_pos
  field_simp

section

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

theorem memLp_sq {X : Ω → ℝ} (h : HasLaw X (gaussianReal 0 1) P) :
    MemLp (fun ω => X ω ^ 2) 2 P := by
  have a : MemLp X 4 P := by
    have := memLp_id_gaussianReal' (μ := 0) (v := 1) 4 (by norm_num)
    rw [← h.map_eq] at this
    exact (memLp_map_measure_iff (by fun_prop) h.aemeasurable).mp this
  rw [memLp_two_iff_integrable_sq (h.aemeasurable.pow_const 2).aestronglyMeasurable]
  have := a.integrable_norm_pow (p := 4) (by norm_num)
  refine this.congr (.of_forall fun ω => ?_)
  simp only [norm_eq_abs, Even.pow_abs (show Even 4 by decide)]; ring

theorem mean_sq {X : Ω → ℝ} (h : HasLaw X (gaussianReal 0 1) P) : ∫ ω, X ω ^ 2 ∂P = 1 := by
  have a := h.integral_comp (f := fun x : ℝ => x ^ 2) (by fun_prop)
  have v := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral aemeasurable_id] at v
  simp only [id, integral_id_gaussianReal, sub_zero, NNReal.coe_one] at v
  exact a.trans v

theorem var_sq {X : Ω → ℝ} (h : HasLaw X (gaussianReal 0 1) P) : Var[fun ω => X ω ^ 2; P] = 2 := by
  have a := h.integral_comp (f := fun x : ℝ => x ^ 4) (by fun_prop)
  rw [variance_eq_sub (memLp_sq h), mean_sq h]
  have e : ∫ ω, ((fun ω => X ω ^ 2) ^ 2) ω ∂P = 3 := by
    rw [← gaussian_fourth, ← a]
    refine integral_congr_ae (.of_forall fun ω => ?_)
    simp only [Pi.pow_apply, Function.comp]; ring
  rw [e]; norm_num

/-! ### The start -/

/-- The standardized squared angular momentum `m̃₀ = (m₀ - n)/√(2n)`. -/
noncomputable def mt (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (∑ k ∈ Finset.range n, X (k + 1) ω ^ 2 - n) / √(2 * n)

variable {X : ℕ → Ω → ℝ} (hX : ∀ i, HasLaw (X i) (gaussianReal 0 1) P) (hi : iIndepFun X P)
include hX

theorem aemeasurable_mt (n : ℕ) : AEMeasurable (mt X n) P := by
  have := fun i => (hX i).aemeasurable
  unfold mt; fun_prop

include hi

theorem second_moment (n : ℕ) : Integrable (fun ω => mt X n ω ^ 2) P ∧ ∫ ω, mt X n ω ^ 2 ∂P ≤ 1 := by
  have L : ∀ k ∈ Finset.range n, MemLp (fun ω => X (k + 1) ω ^ 2) 2 P := fun k _ => memLp_sq (hX _)
  have LS : MemLp (fun ω => ∑ k ∈ Finset.range n, X (k + 1) ω ^ 2) 2 P := memLp_finsetSum _ L
  have hv : Var[fun ω => ∑ k ∈ Finset.range n, X (k + 1) ω ^ 2; P] = 2 * n := by
    have := IndepFun.variance_sum (X := fun (k : ℕ) ω => X (k + 1) ω ^ 2) L fun i _ j _ hij =>
      (hi.indepFun (show i + 1 ≠ j + 1 by simpa using hij)).comp (φ := fun x => x ^ 2)
        (ψ := fun x => x ^ 2) (by fun_prop) (by fun_prop)
    have e : (∑ k ∈ Finset.range n, fun ω => X (k + 1) ω ^ 2) =
        fun ω => ∑ k ∈ Finset.range n, X (k + 1) ω ^ 2 := by ext ω; simp
    rw [e] at this
    rw [this, Finset.sum_congr rfl fun k _ => var_sq (hX (k + 1))]
    simp [mul_comm]
  have hm : ∫ ω, ∑ k ∈ Finset.range n, X (k + 1) ω ^ 2 ∂P = n := by
    rw [integral_finsetSum _ fun k hk => (L k hk).integrable (by norm_num),
      Finset.sum_congr rfl fun k _ => mean_sq (hX (k + 1))]
    simp
  have e : (fun ω => mt X n ω ^ 2) =
      fun ω => (∑ k ∈ Finset.range n, X (k + 1) ω ^ 2 - n) ^ 2 / (2 * n) := by
    funext ω; rw [mt, div_pow, sq_sqrt (by positivity)]
  rw [variance_eq_integral LS.aemeasurable, hm] at hv
  rw [e]
  refine ⟨((LS.sub (memLp_const _)).integrable_sq).div_const _, ?_⟩
  rw [integral_div, hv]
  exact div_self_le_one _

theorem indep_start (n : ℕ) : IndepFun (mt X n) (X 0) P := by
  have mX := fun i => (hX i).aemeasurable
  have m0 : Measurable fun v : ({0} : Finset ℕ) → ℝ => v ⟨0, Finset.mem_singleton_self 0⟩ :=
    measurable_pi_apply (X := fun _ : ({0} : Finset ℕ) => ℝ) _
  have a := hi.indepFun_finset₀ (Finset.image (· + 1) (Finset.range n)) {0}
    (by simp [Finset.disjoint_left]) mX
  have b := a.comp (φ := fun v => (∑ k : Finset.range n,
      v ⟨k.1 + 1, Finset.mem_image_of_mem _ k.2⟩ ^ 2 - n) / √(2 * n))
    (ψ := fun v : ({0} : Finset ℕ) → ℝ => v ⟨0, Finset.mem_singleton_self 0⟩) (by fun_prop) m0
  convert b using 1
  · funext ω
    simp only [mt, Function.comp]
    rw [← Finset.sum_coe_sort]
  · rfl

omit hX hi in
/-- The central limit theorem for independent, identically distributed `Y_k` of mean 1 and
variance 2. -/
theorem clt_two {Y : ℕ → Ω → ℝ} (h2 : MemLp (Y 0) 2 P) (hm : ∫ ω, Y 0 ω ∂P = 1)
    (hv : Var[Y 0; P] = 2) (hYi : iIndepFun Y P) (hid : ∀ k, IdentDistrib (Y k) (Y 0) P P) :
    TendstoInDistribution (fun (n : ℕ) ω => (∑ k ∈ Finset.range n, Y k ω - n) / √(2 * n)) atTop
      (id : ℝ → ℝ) (fun _ => P) (gaussianReal 0 1) := by
  have hY : HasLaw (fun x : ℝ => √2 * x) (gaussianReal 0 Var[Y 0; P].toNNReal)
      (gaussianReal 0 1) := by
    have := gaussianReal_const_mul (HasLaw.id (μ := gaussianReal 0 1)) (√2)
    have e : gaussianReal 0 Var[Y 0; P].toNNReal =
        gaussianReal (√2 * 0) (.mk (√2 ^ 2) (sq_nonneg _) * 1) := by
      rw [hv]
      congr 1
      · simp
      · ext; simp
    rw [e]; exact this
  have clt := tendstoInDistribution_inv_sqrt_mul_sum_sub hY h2 hYi hid
  rw [hm] at clt
  have c2 := clt.continuous_comp (g := fun x => (√2)⁻¹ * x) (by fun_prop)
  have h2 : √2 ≠ 0 := by positivity
  have hZ : ((fun x => (√2)⁻¹ * x) ∘ fun x : ℝ => √2 * x) = id := by
    funext x; simp [Function.comp, h2]
  rw [hZ] at c2
  convert c2 using 1
  funext n ω
  simp only [Function.comp, mul_one]
  rw [sqrt_mul (by norm_num), div_eq_inv_mul, mul_inv, mul_assoc]

/-- Central limit theorem for `m̃₀`. -/
theorem mt_tendsto : TendstoInDistribution (mt X) atTop (id : ℝ → ℝ) (fun _ => P)
    (gaussianReal 0 1) := by
  have hYi : iIndepFun (fun (k : ℕ) ω => X (k + 1) ω ^ 2) P :=
    (hi.precomp (g := fun k : ℕ => k + 1) (add_left_injective 1)).comp (fun _ x => x ^ 2)
      (by fun_prop)
  have hid : ∀ j k : ℕ, IdentDistrib (fun ω => X j ω ^ 2) (fun ω => X k ω ^ 2) P P :=
    fun j k => IdentDistrib.comp (u := fun x : ℝ => x ^ 2)
      ⟨(hX j).aemeasurable, (hX k).aemeasurable, by rw [(hX j).map_eq, (hX k).map_eq]⟩
      (by fun_prop)
  exact clt_two (Y := fun (k : ℕ) ω => X (k + 1) ω ^ 2) (memLp_sq (hX _)) (mean_sq (hX _))
    (var_sq (hX _)) hYi fun k => hid _ _

omit hX hi in
/-- Convergence in law of one coordinate, with the other independent and of fixed law. -/
theorem prod_tendsto {Y : ℕ → Ω → ℝ} {Q : Ω → ℝ} {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hY : TendstoInDistribution Y atTop (id : ℝ → ℝ) (fun _ => P) μ)
    (hQ : HasLaw Q ν P) (h : ∀ n, IndepFun (Y n) Q P) :
    TendstoInDistribution (fun n ω => (Y n ω, Q ω)) atTop (id : ℝ × ℝ → ℝ × ℝ) (fun _ => P)
      (μ.prod ν) := by
  refine ⟨fun n => (hY.forall_aemeasurable n).prodMk hQ.aemeasurable, aemeasurable_id, ?_⟩
  have T := (ProbabilityMeasure.continuous_prod (α := ℝ) (β := ℝ)).tendsto
    ((μ.map id).toProbabilityMeasure, ν.toProbabilityMeasure)
  have T2 := T.comp (hY.tendsto.prodMk_nhds (tendsto_const_nhds (x := ν.toProbabilityMeasure)))
  have e : ((μ.prod ν).map id).toProbabilityMeasure =
      (μ.map id).toProbabilityMeasure.prod ν.toProbabilityMeasure := by
    refine Subtype.ext ?_
    change (μ.prod ν).map id = (μ.map id).prod ν
    rw [Measure.map_id, Measure.map_id]
  rw [e]
  refine T2.congr fun n => Subtype.ext ?_
  have := (indepFun_iff_map_prod_eq_prod_map_map (hY.forall_aemeasurable n) hQ.aemeasurable).mp (h n)
  rw [hQ.map_eq] at this
  exact this.symm

/-- `(m̃₀, q₀)` converges in law to a standard normal pair. -/
theorem start_tendsto : TendstoInDistribution (fun n ω => (mt X n ω, X 0 ω)) atTop
    (id : ℝ × ℝ → ℝ × ℝ) (fun _ => P) ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
  prod_tendsto (mt_tendsto hX hi) (hX 0) (indep_start hX hi)

end

section

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- If energy errors converge in law to `N(σ²/2, σ²)`, the acceptance rate converges to
`2 Φ(-σ/2)`. -/
theorem acceptance_tendsto {W : ℕ → Ω → ℝ} {σ : NNReal}
    (D : TendstoInDistribution W atTop (id : ℝ → ℝ) (fun _ => P)
      (gaussianReal ((σ : ℝ) ^ 2 / 2) (σ ^ 2))) :
    Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (min 1 (exp (-W n ω))) ∂P) atTop
      (𝓝 (2 * gaussianReal 0 1 (Set.Iic (-(σ : ℝ) / 2)))) := by
  have cf : Continuous fun x : ℝ => (min 1 (exp (-x))).toNNReal := by fun_prop
  let f : BoundedContinuousFunction ℝ NNReal :=
    BoundedContinuousFunction.mkOfBound ⟨_, cf⟩ 1 fun x y => by
      have a : ∀ x : ℝ, 0 ≤ min 1 (exp (-x)) ∧ min 1 (exp (-x)) ≤ 1 := fun x =>
        ⟨le_min zero_le_one (exp_pos _).le, min_le_left _ _⟩
      rw [NNReal.dist_eq, ContinuousMap.coe_mk, Real.coe_toNNReal _ (a x).1,
        Real.coe_toNNReal _ (a y).1, abs_le]
      constructor <;> linarith [(a x).1, (a x).2, (a y).1, (a y).2]
  have A := (ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp D.tendsto) f
  rw [← EnergyLimit.meanAcc_gaussian σ]
  have e : ∀ μ : Measure ℝ, ∫⁻ x, (f x : ENNReal) ∂μ = Acceptance.meanAcc μ := fun μ => rfl
  simp only [Measure.coe_toProbabilityMeasure, e, Measure.map_id] at A
  refine A.congr fun n => ?_
  rw [Acceptance.meanAcc, lintegral_map' (by fun_prop) (D.forall_aemeasurable n)]

end

/-! ### The energy error of a trajectory -/

/-- `t = D^{-1/8}` with `D = n + 1`. -/
noncomputable def tt (n : ℕ) : ℝ := ((n : ℝ) + 1) ^ (-(1 / 8) : ℝ)

theorem tt_pos (n : ℕ) : 0 < tt n := by unfold tt; positivity

theorem tt_pow (n : ℕ) : tt n ^ 8 = 1 / ((n : ℝ) + 1) := by
  rw [tt, ← rpow_natCast, ← rpow_mul (by positivity)]
  norm_num [rpow_neg_one]

theorem nn_tt (n : ℕ) : nn (tt n) = n := by rw [nn, tt_pow]; simp

theorem tt_tendsto : Tendsto tt atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)

/-- The number of steps `K = ⌊ϑ/h_⊥ + 1/2⌋`, with `h_⊥ = ℓ t² = ℓ D^{-1/4}`. -/
noncomputable def steps (ℓ ϑ t : ℝ) : ℕ := ⌊ϑ / (ℓ * t ^ 2) + 1 / 2⌋₊

/-- The energy error `W` of a trajectory of `K` steps from `V = (m̃₀ + κ) + i q₀`. -/
noncomputable def WW (ℓ t : ℝ) (K : ℕ) (V : ℂ) : ℝ :=
  ∑ k ∈ Finset.range K, nn t *
    EnergyIdentity.Gam (del ℓ t (((Phi ℓ t)^[k] V).re - kap ℓ) ((Phi ℓ t)^[k] V).im)
      (bet ℓ t (((Phi ℓ t)^[k] V).re - kap ℓ) ((Phi ℓ t)^[k] V).im)

theorem measurable_tanh : Measurable tanh := by
  have : tanh = fun x => sinh x / cosh x := funext tanh_eq_sinh_div_cosh
  rw [this]; fun_prop

theorem measurable_parts (ℓ t : ℝ) :
    Measurable (fun V : ℂ => PP ℓ t (V.re - kap ℓ) V.im) ∧
    Measurable (fun V : ℂ => del ℓ t (V.re - kap ℓ) V.im) ∧
    Measurable (fun V : ℂ => bet ℓ t (V.re - kap ℓ) V.im) := by
  have a : Measurable (fun V : ℂ => PP ℓ t (V.re - kap ℓ) V.im) := by unfold PP; fun_prop
  have b : Measurable (fun V : ℂ => del ℓ t (V.re - kap ℓ) V.im) := by unfold del; fun_prop
  refine ⟨a, b, ?_⟩
  unfold bet artanh; fun_prop

theorem measurable_Phi (ℓ t : ℝ) : Measurable (Phi ℓ t) := by
  obtain ⟨a, b, c⟩ := measurable_parts ℓ t
  have p : Measurable (fun V : ℂ => pout ℓ t (V.re - kap ℓ) V.im) := by
    unfold pout; exact a.sqrt.mul (measurable_tanh.comp (c.sub (b.div_const 2)))
  have e : Phi ℓ t = fun V => ((muout ℓ t (V.re - kap ℓ) V.im + kap ℓ : ℝ) : ℂ) +
      ((qout ℓ t (V.re - kap ℓ) V.im : ℝ) : ℂ) * Complex.I := by
    funext V; exact Complex.mk_eq_add_mul_I _ _
  rw [e]; unfold muout qout; fun_prop

theorem measurable_WW (ℓ t : ℝ) (K : ℕ) : Measurable (WW ℓ t K) := by
  obtain ⟨-, b, c⟩ := measurable_parts ℓ t
  refine Finset.measurable_fun_sum _ fun k _ => Measurable.const_mul ?_ _
  have g : Measurable fun V : ℂ => EnergyIdentity.Gam (del ℓ t (V.re - kap ℓ) V.im)
      (bet ℓ t (V.re - kap ℓ) V.im) := by
    have h := measurable_tanh
    unfold EnergyIdentity.Gam; fun_prop
  exact g.comp ((measurable_Phi ℓ t).iterate k)

section

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → ℝ}

/-- The start in the coordinates `V₀ = (m̃₀ + κ) + i q₀`. -/
noncomputable def V0 (ℓ : ℝ) (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℂ := ⟨mt X n ω + kap ℓ, X 0 ω⟩

/-- The energy error in dimension `D = n + 1`. -/
noncomputable def W (ℓ ϑ : ℝ) (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  WW ℓ (tt n) (steps ℓ ϑ (tt n)) (V0 ℓ X n ω)

variable (hX : ∀ i, HasLaw (X i) (gaussianReal 0 1) P)
include hX

theorem aemeasurable_W (ℓ ϑ : ℝ) (n : ℕ) : AEMeasurable (W ℓ ϑ X n) P := by
  have a := aemeasurable_mt hX n
  have b := (hX 0).aemeasurable
  have e : V0 ℓ X n = fun ω => ((mt X n ω + kap ℓ : ℝ) : ℂ) + ((X 0 ω : ℝ) : ℂ) * Complex.I := by
    funext ω; exact Complex.mk_eq_add_mul_I _ _
  have c : AEMeasurable (V0 ℓ X n) P := by rw [e]; fun_prop
  exact (measurable_WW _ _ _).comp_aemeasurable c

variable (hi : iIndepFun X P)
include hi

/-- Chebyshev: `P(|V₀| ≥ r) ≤ (3 + 2κ²)/r²`, uniformly in `D`. -/
theorem tail (ℓ : ℝ) (n : ℕ) {r : ℝ} (hr : 0 < r) :
    P.real {ω | r ≤ ‖V0 ℓ X n ω‖} ≤ (3 + 2 * kap ℓ ^ 2) / r ^ 2 := by
  obtain ⟨i1, h1⟩ := second_moment hX hi n
  have i2 : Integrable (fun ω => X 0 ω ^ 2) P := (memLp_sq (hX 0)).integrable (by norm_num)
  have h2 := mean_sq (hX 0)
  have iS : Integrable (fun ω => 2 * mt X n ω ^ 2 + 2 * kap ℓ ^ 2 + X 0 ω ^ 2) P :=
    ((i1.const_mul 2).add (integrable_const _)).add i2
  have m := mul_meas_ge_le_integral_of_nonneg (μ := P) (.of_forall fun ω => by positivity) iS (r ^ 2)
  have hs : {ω | r ≤ ‖V0 ℓ X n ω‖} ⊆
      {ω | r ^ 2 ≤ 2 * mt X n ω ^ 2 + 2 * kap ℓ ^ 2 + X 0 ω ^ 2} := fun ω h => by
    have h : r ≤ ‖V0 ℓ X n ω‖ := h
    have a := pow_le_pow_left₀ hr.le h 2
    rw [Complex.sq_norm, Complex.normSq_apply] at a
    simp only [V0] at a
    simp only [Set.mem_setOf_eq]
    nlinarith [sq_nonneg (mt X n ω - kap ℓ)]
  have eI : ∫ ω, (2 * mt X n ω ^ 2 + 2 * kap ℓ ^ 2 + X 0 ω ^ 2) ∂P ≤ 3 + 2 * kap ℓ ^ 2 := by
    have a1 := integral_add ((i1.const_mul 2).add (integrable_const (2 * kap ℓ ^ 2))) i2
    have a2 := integral_add (i1.const_mul 2) (integrable_const (μ := P) (2 * kap ℓ ^ 2))
    rw [integral_const_mul, integral_const, probReal_univ, one_smul] at a2
    exact (a1.trans (congrArg₂ (· + ·) a2 h2)).trans_le (by beta_reduce; linarith)
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact (mul_le_mul_of_nonneg_left (measureReal_mono hs) (by positivity)).trans (m.trans eI)

/-- `W - F_∞(q₀, m̃₀) → 0` in probability. -/
theorem error_tendsto {ℓ ϑ : ℝ} (hℓ : 0 < ℓ) (hϑ : 0 < ϑ) :
    TendstoInMeasure P ((fun n => W ℓ ϑ X n) - fun n ω => Flim ℓ ϑ (V0 ℓ X n ω)) atTop 0 := by
  obtain ⟨C, hC, t₀, ht₀, h⟩ := uniform_limit hℓ hϑ
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  have lim : Tendsto (fun n => (3 + 2 * kap ℓ ^ 2) * (2 * tt n) ^ 2) atTop (𝓝 0) := by
    simpa using ((tt_tendsto.const_mul 2).pow 2).const_mul (3 + 2 * kap ℓ ^ 2)
  refine squeeze_zero' (.of_forall fun n => measureReal_nonneg) ?_ lim
  have s1 := tt_tendsto.eventually (gt_mem_nhds (lt_min ht₀ (lt_min one_pos
    (by positivity : 0 < ε / (2 * C)))))
  filter_upwards [s1] with n hn
  obtain ⟨n1, n2, n3⟩ : tt n < t₀ ∧ tt n < 1 ∧ tt n < ε / (2 * C) := by simpa [lt_min_iff] using hn
  have t0 := tt_pos n
  have T := tail hX hi ℓ n (r := 1 / tt n / 2) (by positivity)
  have eT : (3 + 2 * kap ℓ ^ 2) / (1 / tt n / 2) ^ 2 = (3 + 2 * kap ℓ ^ 2) * (2 * tt n) ^ 2 := by
    field_simp
  rw [eT] at T
  refine le_trans (measureReal_mono fun ω hω => ?_) T
  have hω : ε ≤ ‖W ℓ ϑ X n ω - Flim ℓ ϑ (V0 ℓ X n ω) - 0‖ := hω
  by_contra hc
  have hc : ‖V0 ℓ X n ω‖ < 1 / tt n / 2 := not_le.mp hc
  have p2 : 0 < ℓ * tt n ^ 2 := by positivity
  have b := h (tt n) (steps ℓ ϑ (tt n)) (fun k => (Phi ℓ (tt n))^[k] (V0 ℓ X n ω)) t0 n1.le hc.le
    (floor_steps p2 hϑ) fun k => Function.iterate_succ_apply' _ _ _
  have b : |W ℓ ϑ X n ω - Flim ℓ ϑ (V0 ℓ X n ω)| ≤ C * (1 + ‖V0 ℓ X n ω‖) * tt n ^ 2 := b
  rw [sub_zero, norm_eq_abs] at hω
  have c1 : (1 + ‖V0 ℓ X n ω‖) * tt n ^ 2 ≤ 2 * tt n := by
    have : ‖V0 ℓ X n ω‖ * tt n ^ 2 ≤ 1 / tt n / 2 * tt n ^ 2 :=
      mul_le_mul_of_nonneg_right hc.le (by positivity)
    have e : 1 / tt n / 2 * tt n ^ 2 = tt n / 2 := by field_simp
    nlinarith
  have c2 : 2 * C * tt n < ε := by
    rw [lt_div_iff₀ (by positivity)] at n3; linarith
  nlinarith [mul_le_mul_of_nonneg_left c1 hC.le]

/-- `thm:energy`(iii) for MARTS: `W` converges in law to `F_∞(G₂, G₁)`. -/
theorem energy_tendsto {ℓ ϑ : ℝ} (hℓ : 0 < ℓ) (hϑ : 0 < ϑ) :
    TendstoInDistribution (W ℓ ϑ X) atTop (EnergyLimit.Finf (kap ℓ) (√2 * ϑ)) (fun _ => P)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  have c : Continuous (EnergyLimit.Finf (kap ℓ) (√2 * ϑ)) := by unfold EnergyLimit.Finf; fun_prop
  have F : TendstoInDistribution (fun n ω => Flim ℓ ϑ (V0 ℓ X n ω)) atTop
      (EnergyLimit.Finf (kap ℓ) (√2 * ϑ)) (fun _ => P)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := (start_tendsto hX hi).continuous_comp
      (g := EnergyLimit.Finf (kap ℓ) (√2 * ϑ)) c
  exact tendstoInDistribution_of_tendstoInMeasure_sub (W ℓ ϑ X) _ F (error_tendsto hX hi hℓ hϑ)
    (aemeasurable_W hX ℓ ϑ)

/-- `thm:energy`(iii) for MARTS, with `σ_W² = ℓ⁴ sin²(ϑ/√2)/18`: the laws of `W` converge weakly to
`N(σ_W²/2, σ_W²)`, and the acceptance rate converges to `2 Φ(-σ_W/2)`. Here `σ_W = 0` is allowed. -/
theorem energy_limit {ℓ ϑ : ℝ} (hℓ : 0 < ℓ) (hϑ : 0 < ϑ) {σ : NNReal}
    (hσ : (σ : ℝ) ^ 2 = ℓ ^ 4 * (1 / 18 * sin (ϑ / √2) ^ 2)) :
    TendstoInDistribution (W ℓ ϑ X) atTop (id : ℝ → ℝ) (fun _ => P)
        (gaussianReal ((σ : ℝ) ^ 2 / 2) (σ ^ 2)) ∧
      Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (min 1 (exp (-W ℓ ϑ X n ω))) ∂P) atTop
        (𝓝 (2 * gaussianReal 0 1 (Set.Iic (-(σ : ℝ) / 2)))) := by
  have hv : ((σ ^ 2 : NNReal) : ℝ) = 2 * kap ℓ ^ 2 * (1 - cos (√2 * ϑ)) := by
    have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
    have : √2 * ϑ / 2 = ϑ / √2 := by
      rw [div_eq_div_iff two_ne_zero (by positivity)]; linear_combination ϑ * h2
    rw [kap, EnergyLimit.variance_profile, this]; push_cast; exact hσ
  have L := EnergyLimit.law_Finf (kap ℓ) (√2 * ϑ) hv
  have T := energy_tendsto hX hi hℓ hϑ
  have mW := aemeasurable_W hX ℓ ϑ
  have D : TendstoInDistribution (W ℓ ϑ X) atTop (id : ℝ → ℝ) (fun _ => P)
      (gaussianReal ((σ : ℝ) ^ 2 / 2) (σ ^ 2)) := by
    refine ⟨mW, aemeasurable_id, ?_⟩
    convert T.tendsto using 3
    rw [Measure.map_id, L]; push_cast; rfl
  exact ⟨D, acceptance_tendsto D⟩

end

end RTS.EnergyLaw
