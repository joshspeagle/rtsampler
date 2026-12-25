import RTS.Basics.MarkovChains.SquaredJumpBound

/-!
# Reversible chains on `L²(π)` and the squared-jump bound (paper: `lem:ess`)

A reversible Markov kernel acts on `L²(π)` as a self-adjoint contraction `op`, and the
autocovariances of a stationary chain are `⟪f, op^k f⟫`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped RealInnerProductSpace ENNReal

namespace RTS.ReversibleChain

variable {X : Type*} [MeasurableSpace X] {P : Kernel X X} [IsMarkovKernel P] {π : Measure X}
  [IsProbabilityMeasure π]

theorem mp_fst : MeasurePreserving Prod.fst (π ⊗ₘ P) π :=
  ⟨measurable_fst, Measure.fst_compProd π P⟩

theorem mp_snd (h : P.Invariant π) : MeasurePreserving Prod.snd (π ⊗ₘ P) π :=
  ⟨measurable_snd, by rw [← Measure.snd, Measure.snd_compProd]; exact h⟩

theorem integral_mp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {u : α → β}
    (hu : MeasurePreserving u μ ν) {g : β → ℝ} (hg : AEStronglyMeasurable g ν) : ∫ a, g (u a) ∂μ = ∫ b, g b ∂ν := by
  rw [← hu.map_eq, integral_map hu.measurable.aemeasurable (by rwa [hu.map_eq])]

theorem norm_sq (g : Lp ℝ 2 π) : ∫ y, g y ^ 2 ∂π = ‖g‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (.of_forall fun y => by simp [sq])

/-- The kernel as an operator on `L²(π)`. -/
noncomputable def op (h : P.Invariant π) : Lp ℝ 2 π →L[ℝ] Lp ℝ 2 π :=
  ContinuousLinearMap.adjoint (Lp.compMeasurePreservingₗᵢ ℝ Prod.fst (mp_fst (P := P) (π := π))).toContinuousLinearMap ∘L
    (Lp.compMeasurePreservingₗᵢ ℝ Prod.snd (mp_snd h)).toContinuousLinearMap

theorem inner_op (h : P.Invariant π) (f g : Lp ℝ 2 π) :
    ⟪f, op h g⟫ = ∫ z, f z.1 * g z.2 ∂(π ⊗ₘ P) := by
  rw [op, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_compMeasurePreserving f (mp_fst (P := P) (π := π)),
    Lp.coeFn_compMeasurePreserving g (mp_snd h)] with z h1 h2
  change ⟪(Lp.compMeasurePreserving Prod.fst (mp_fst (P := P) (π := π)) f) z,
    (Lp.compMeasurePreserving Prod.snd (mp_snd h) g) z⟫ = _
  rw [h1, h2]
  simp [mul_comm]

theorem norm_op (h : P.Invariant π) (f : Lp ℝ 2 π) : ‖op h f‖ ≤ ‖f‖ := by
  rw [op, ContinuousLinearMap.comp_apply]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  have h1 : ‖(Lp.compMeasurePreservingₗᵢ ℝ Prod.fst (mp_fst (P := P) (π := π)) :
      Lp ℝ 2 π →ₗᵢ[ℝ] Lp ℝ 2 (π ⊗ₘ P)).toContinuousLinearMap‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by
      rw [one_mul]; exact ((Lp.compMeasurePreservingₗᵢ ℝ Prod.fst (mp_fst (P := P) (π := π))).norm_map f).le
  have h2 : ‖(Lp.compMeasurePreservingₗᵢ ℝ Prod.snd (mp_snd h)).toContinuousLinearMap f‖ = ‖f‖ :=
    (Lp.compMeasurePreservingₗᵢ ℝ Prod.snd (mp_snd h)).norm_map f
  rw [h2]
  exact mul_le_of_le_one_left (norm_nonneg _) h1

theorem swap_law (h : P.IsReversible π) : (π ⊗ₘ P).map Prod.swap = π ⊗ₘ P := by
  refine (Measure.ext_prod_iff.mpr fun {A B} hA hB => ?_)
  rw [Measure.map_apply measurable_swap (hA.prod hB), Set.preimage_swap_prod,
    Measure.compProd_apply_prod hB hA, Measure.compProd_apply_prod hA hB]
  exact h hB hA

theorem op_symm (h : P.Invariant π) (hr : P.IsReversible π) (f g : Lp ℝ 2 π) : ⟪op h f, g⟫ = ⟪f, op h g⟫ := by
  rw [real_inner_comm, inner_op, inner_op]
  conv_rhs => rw [← swap_law hr]
  rw [integral_map measurable_swap.aemeasurable]
  · exact integral_congr_ae (.of_forall fun z => by simp [mul_comm])
  · rw [swap_law hr]
    exact ((Lp.aestronglyMeasurable f).comp_measurePreserving mp_fst).mul
      ((Lp.aestronglyMeasurable g).comp_measurePreserving (mp_snd h))

/-- The operator averages over the next state. -/
theorem op_apply (h : P.Invariant π) (g : Lp ℝ 2 π) : op h g =ᵐ[π] fun x => ∫ y, g y ∂P x := by
  have ig : Integrable (fun z : X × X => g z.2) (π ⊗ₘ P) :=
    ((mp_snd h).integrable_comp (Lp.aestronglyMeasurable g)).mpr ((Lp.memLp g).integrable (by norm_num))
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ ((Lp.memLp (op h g)).integrable (by norm_num))
    ig.integral_compProd fun A hA _ => ?_
  have hA2 : MemLp (A.indicator fun _ => (1:ℝ)) 2 π := memLp_indicator_const 2 hA.nullMeasurableSet 1 (.inr (measure_ne_top _ _))
  let φ : Lp ℝ 2 π := MemLp.toLp _ hA2
  have e1 : ∫ x in A, op h g x ∂π = ⟪φ, op h g⟫ := by
    rw [L2.inner_def, ← integral_indicator hA]
    refine integral_congr_ae ?_
    filter_upwards [hA2.coeFn_toLp] with x hx
    rw [hx]; by_cases h : x ∈ A <;> simp [h]
  rw [e1, inner_op]
  have e2 : ∫ z, φ z.1 * g z.2 ∂(π ⊗ₘ P) = ∫ z in A ×ˢ Set.univ, g z.2 ∂(π ⊗ₘ P) := by
    rw [← integral_indicator (hA.prod MeasurableSet.univ)]
    refine integral_congr_ae ?_
    filter_upwards [(mp_fst (P := P) (π := π)).quasiMeasurePreserving.ae hA2.coeFn_toLp] with z hz
    rw [hz]; by_cases h : z.1 ∈ A <;> simp [h]
  rw [e2, Measure.setIntegral_compProd hA MeasurableSet.univ ig.integrableOn]
  simp

/-! ### Stationary chains -/

/-- `x` is a Markov chain with kernel `P`, started from `π` and adapted to `ℱ`. -/
structure Chain {Ω : Type*} {m0 : MeasurableSpace Ω} (Q : Measure Ω) (ℱ : Filtration ℕ m0) (P : Kernel X X)
    (π : Measure X) (x : ℕ → Ω → X) : Prop where
  adapted : ∀ k, Measurable[ℱ k] (x k)
  start : Q.map (x 0) = π
  next : ∀ k A, MeasurableSet A → ∀ F, MeasurableSet[ℱ k] F → Q (F ∩ x (k + 1) ⁻¹' A) = ∫⁻ ω in F, P (x k ω) A ∂Q

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {Q : Measure Ω} [IsProbabilityMeasure Q] {ℱ : Filtration ℕ m0}
  {x : ℕ → Ω → X}

theorem Chain.meas (C : Chain Q ℱ P π x) (k : ℕ) : Measurable (x k) := (C.adapted k).mono (ℱ.le k) le_rfl

theorem Chain.law (C : Chain Q ℱ P π x) (h : P.Invariant π) (k : ℕ) : MeasurePreserving (x k) Q π := by
  refine ⟨C.meas k, ?_⟩
  induction k with
  | zero => exact C.start
  | succ k ih =>
    ext A hA
    have := C.next k A hA Set.univ MeasurableSet.univ
    rw [Set.univ_inter, Measure.restrict_univ] at this
    rw [Measure.map_apply (C.meas _) hA, this, ← lintegral_map (P.measurable_coe hA) (C.meas k), ih]
    rw [← Measure.bind_apply hA P.aemeasurable]
    exact congrArg (fun μ : Measure X => μ A) h

/-- For the past `Y`, the average of `Y ψ(x_{k+1})` is that of `Y (op ψ)(x_k)`. -/
theorem Chain.step (C : Chain Q ℱ P π x) (h : P.Invariant π) (k : ℕ) (ψ : Lp ℝ 2 π) :
    Q[fun ω => ψ (x (k + 1) ω)|ℱ k] =ᵐ[Q] fun ω => op h ψ (x k ω) := by
  have hk := C.law h k
  have hk1 := C.law h (k + 1)
  have iψ : Integrable ψ π := (Lp.memLp ψ).integrable (by norm_num)
  have io : Integrable (op h ψ) π := (Lp.memLp (op h ψ)).integrable (by norm_num)
  obtain ⟨u, mu, hu⟩ : ∃ u : X → ℝ, StronglyMeasurable u ∧ op h ψ =ᵐ[π] u :=
    ⟨_, (Lp.stronglyMeasurable (op h ψ)), ae_eq_rfl⟩
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le k) (hk1.integrable_comp_of_integrable iψ)
    (fun _ _ _ => (hk.integrable_comp_of_integrable io).integrableOn) (fun F hF _ => ?_)
    ((mu.comp_measurable (C.adapted k)).aestronglyMeasurable.congr (hk.quasiMeasurePreserving.ae_eq_comp hu.symm))
  have hF' := ℱ.le k F hF
  -- both sides are integrals against the law of `x_{k+1}` on `F`
  have e1 : (Q.restrict F).map (x (k + 1)) = ((Q.restrict F).map (x k)).bind P := by
    ext A hA
    rw [Measure.map_apply (C.meas _) hA, Measure.restrict_apply (C.meas _ hA), Set.inter_comm, C.next k A hA F hF,
      Measure.bind_apply hA P.aemeasurable, lintegral_map (P.measurable_coe hA) (C.meas k)]
  have ac : (Q.restrict F).map (x k) ≪ π := by
    rw [← hk.map_eq]; exact (Measure.restrict_le_self.absolutelyContinuous).map (C.meas k)
  have ac1 : (Q.restrict F).map (x (k + 1)) ≪ π := by
    rw [← hk1.map_eq]; exact (Measure.restrict_le_self.absolutelyContinuous).map (C.meas _)
  have iF : Integrable ψ ((Q.restrict F).map (x (k + 1))) := by
    rw [integrable_map_measure ((Lp.aestronglyMeasurable ψ).mono_ac ac1) (C.meas _).aemeasurable]
    exact (hk1.integrable_comp_of_integrable iψ).integrableOn
  calc ∫ ω in F, op h ψ (x k ω) ∂Q = ∫ y, op h ψ y ∂((Q.restrict F).map (x k)) :=
        (integral_map (C.meas k).aemeasurable ((Lp.aestronglyMeasurable _).mono_ac ac)).symm
    _ = ∫ y, ∫ z, ψ z ∂P y ∂((Q.restrict F).map (x k)) := integral_congr_ae (ac.ae_le (op_apply h ψ))
    _ = ∫ z, ψ z ∂((Q.restrict F).map (x (k + 1))) := by
        rw [e1]; rw [e1] at iF
        have : ((Q.restrict F).map (x k)).bind P = (((Q.restrict F).map (x k)) ⊗ₘ P).map Prod.snd :=
          (Measure.snd_compProd _ P).symm
        rw [this] at iF ⊢
        have hc := Measure.integral_compProd (f := fun z : X × X => ψ z.2) (iF.comp_measurable measurable_snd)
        rw [integral_map measurable_snd.aemeasurable iF.1, hc]
    _ = _ := integral_map (C.meas _).aemeasurable ((Lp.aestronglyMeasurable ψ).mono_ac ac1)

/-- The autocovariances of a stationary chain. -/
theorem Chain.cov (C : Chain Q ℱ P π x) (h : P.Invariant π) (φ : Lp ℝ 2 π) (j m : ℕ) (ψ : Lp ℝ 2 π) :
    ∫ ω, φ (x j ω) * ψ (x (j + m) ω) ∂Q = ⟪φ, (op h ^ m) ψ⟫ := by
  have mc : ∀ (f : Lp ℝ 2 π) k, MemLp (fun ω => f (x k ω)) 2 Q := fun f k =>
    (Lp.memLp f).comp_measurePreserving (C.law h k)
  induction m generalizing ψ with
  | zero =>
    have e : (op h ^ 0) ψ = ψ := by rw [pow_zero]; rfl
    rw [e, L2.inner_def, add_zero, integral_mp (g := fun y => φ y * ψ y) (C.law h j)
      ((Lp.aestronglyMeasurable φ).mul (Lp.aestronglyMeasurable ψ))]
    exact integral_congr_ae (.of_forall fun ω => by simp [mul_comm])
  | succ m ih =>
    have e : (op h ^ (m + 1)) ψ = (op h ^ m) (op h ψ) := by rw [pow_succ]; rfl
    rw [e, ← ih]
    have i1 : Integrable ((fun ω => φ (x j ω)) * fun ω => ψ (x (j + m + 1) ω)) Q := (mc φ j).integrable_mul (mc ψ _)
    have sm : AEStronglyMeasurable[ℱ (j + m)] (fun ω => φ (x j ω)) Q :=
      (((Lp.stronglyMeasurable φ).comp_measurable (C.adapted j)).mono (ℱ.mono (Nat.le_add_right j m))).aestronglyMeasurable
    have c := condExp_mul_of_aestronglyMeasurable_left sm i1 ((mc ψ _).integrable (by norm_num))
    have s := C.step h (j + m) ψ
    rw [← add_assoc, ← integral_condExp (ℱ.le (j + m))]
    refine integral_congr_ae ?_
    filter_upwards [c, s] with ω h1 h2
    have : (fun ω => φ (x j ω) * ψ (x (j + m + 1) ω)) = (fun ω => φ (x j ω)) * fun ω => ψ (x (j + m + 1) ω) := rfl
    rw [this, h1, Pi.mul_apply, h2]

/-- The centered version of `f` in `L²(π)`. -/
noncomputable def cen {f : X → ℝ} (hf : MemLp f 2 π) : Lp ℝ 2 π :=
  MemLp.toLp (fun y => f y - ∫ z, f z ∂π) (hf.sub (memLp_const _))

theorem cen_ae {f : X → ℝ} (hf : MemLp f 2 π) : cen hf =ᵐ[π] fun y => f y - ∫ z, f z ∂π :=
  (hf.sub (memLp_const _)).coeFn_toLp

theorem norm_cen {f : X → ℝ} (hf : MemLp f 2 π) : ‖cen hf‖ ^ 2 = Var[f; π] := by
  rw [← norm_sq, variance_eq_integral hf.aestronglyMeasurable.aemeasurable]
  refine integral_congr_ae ?_
  filter_upwards [cen_ae hf] with y hy
  rw [hy]

/-- `J = E (f(x_1) - f(x_0))² = 2 (v - ⟪f, op f⟫)` for the centered `f`. -/
theorem sq_jump (h : P.Invariant π) {f : X → ℝ} (hf : MemLp f 2 π) :
    ∫ z, (f z.2 - f z.1) ^ 2 ∂(π ⊗ₘ P) = 2 * (‖cen hf‖ ^ 2 - ⟪cen hf, op h (cen hf)⟫) := by
  obtain ⟨g, hg⟩ : ∃ g, g = cen hf := ⟨_, rfl⟩
  have eg := cen_ae hf
  rw [← hg] at eg ⊢
  have m1 : MemLp (fun z : X × X => g z.1) 2 (π ⊗ₘ P) := (Lp.memLp g).comp_measurePreserving mp_fst
  have m2 : MemLp (fun z : X × X => g z.2) 2 (π ⊗ₘ P) := (Lp.memLp g).comp_measurePreserving (mp_snd h)
  have a1 : ∫ z, (f z.2 - f z.1) ^ 2 ∂(π ⊗ₘ P) = ∫ z, (g z.2 ^ 2 + (g z.1 ^ 2 - 2 * (g z.1 * g z.2))) ∂(π ⊗ₘ P) := by
    refine integral_congr_ae ?_
    filter_upwards [(mp_fst (P := P) (π := π)).quasiMeasurePreserving.ae eg, (mp_snd h).quasiMeasurePreserving.ae eg]
      with z h1 h2
    rw [h1, h2]; ring
  have ms : AEStronglyMeasurable (fun y => g y ^ 2) π := (Lp.aestronglyMeasurable g).pow 2
  have b1 : ∫ z, g z.1 ^ 2 ∂(π ⊗ₘ P) = ‖g‖ ^ 2 := by
    rw [← norm_sq]; exact integral_mp (g := fun y => g y ^ 2) mp_fst ms
  have b2 : ∫ z, g z.2 ^ 2 ∂(π ⊗ₘ P) = ‖g‖ ^ 2 := by
    rw [← norm_sq]; exact integral_mp (g := fun y => g y ^ 2) (mp_snd h) ms
  have i3 : Integrable (fun z : X × X => g z.1 * g z.2) (π ⊗ₘ P) := m1.integrable_mul m2
  have s1 := integral_add m2.integrable_sq (m1.integrable_sq.sub (i3.const_mul 2))
  simp only [Pi.sub_apply] at s1
  rw [a1, s1, integral_sub m1.integrable_sq (i3.const_mul 2), integral_const_mul, b1, b2, inner_op]; ring

/-- The variance of `f(x_0) + ⋯ + f(x_{n-1})` in terms of the operator. -/
theorem Chain.var_sum (C : Chain Q ℱ P π x) (h : P.Invariant π) {f : X → ℝ} (hf : MemLp f 2 π) (n : ℕ) :
    Var[fun ω => ∑ k ∈ range n, f (x k ω); Q] =
      SquaredJump.varSum (fun k => ⟪cen hf, (op h ^ k) (cen hf)⟫) n := by
  obtain ⟨g, hg⟩ : ∃ g, g = cen hf := ⟨_, rfl⟩
  have eg := cen_ae hf
  rw [← hg] at eg ⊢
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = ∫ y, f y ∂π := ⟨_, rfl⟩
  rw [← hμ] at eg
  have mf : ∀ k, MemLp (fun ω => f (x k ω)) 2 Q := fun k => hf.comp_measurePreserving (C.law h k)
  have mg : ∀ k, MemLp (fun ω => g (x k ω)) 2 Q := fun k => (Lp.memLp g).comp_measurePreserving (C.law h k)
  have ae : ∀ k, (fun ω => g (x k ω)) =ᵐ[Q] fun ω => f (x k ω) - μ := fun k =>
    (C.law h k).quasiMeasurePreserving.ae_eq_comp eg
  have ii : ∀ i j, Integrable (fun ω => g (x i ω) * g (x j ω)) Q := fun i j => (mg i).integrable_mul (mg j)
  have mean : ∀ k, ∫ ω, f (x k ω) ∂Q = μ := fun k => by
    rw [hμ]; exact integral_mp (C.law h k) hf.aestronglyMeasurable
  have mS : ∫ ω, ∑ k ∈ range n, f (x k ω) ∂Q = n * μ := by
    rw [integral_finsetSum _ fun k _ => (mf k).integrable (by norm_num)]; simp [mean]
  rw [variance_eq_integral (memLp_finsetSum _ fun k _ => mf k).aestronglyMeasurable.aemeasurable, mS]
  have e1 : ∫ ω, (∑ k ∈ range n, f (x k ω) - n * μ) ^ 2 ∂Q =
      ∫ ω, ∑ i ∈ range n, ∑ j ∈ range n, g (x i ω) * g (x j ω) ∂Q := by
    refine integral_congr_ae ?_
    filter_upwards [ae_all_iff.mpr ae] with ω hω
    simp only [hω]
    rw [← sum_mul_sum, sum_sub_distrib]; simp [sq]
  rw [e1, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ii i j]
  unfold SquaredJump.varSum
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => ii i j]
  refine sum_congr rfl fun j _ => ?_
  rcases le_total i j with hij | hij
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
    rw [C.cov h, show i - (i + m) + (i + m - i) = m by omega]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
    rw [show j + m - j + (j - (j + m)) = m by omega]
    refine Eq.trans ?_ (C.cov h g j m g)
    exact integral_congr_ae (.of_forall fun ω => mul_comm _ _)

/-- `lem:ess` for a stationary reversible chain: if the variance of the sums `f(x_0) + ⋯ + f(x_{n-1})`
divided by `n` tends to `avar`, then the squared jump `J = E (f(x_1) - f(x_0))²` is positive and
`avar ≥ v (4 v - J) / J` with `v = Var_π f`. -/
theorem ess (C : Chain Q ℱ P π x) (h : P.Invariant π) (hr : P.IsReversible π) {f : X → ℝ} (hf : MemLp f 2 π)
    (hv : 0 < Var[f; π]) {avar J : ℝ} (hJ : J = ∫ z, (f z.2 - f z.1) ^ 2 ∂(π ⊗ₘ P))
    (hA : Tendsto (fun n : ℕ => Var[fun ω => ∑ k ∈ range n, f (x k ω); Q] / n) atTop (𝓝 avar)) :
    0 < J ∧ Var[f; π] * (4 * Var[f; π] - J) / J ≤ avar := by
  simp only [C.var_sum h hf] at hA
  rw [sq_jump h hf] at hJ
  rw [← norm_cen hf] at hv ⊢
  generalize cen hf = g at *
  have g0 : g ≠ 0 := fun e => by rw [e, norm_zero] at hv; norm_num at hv
  have cs : ⟪g, op h g⟫ ≤ ‖g‖ ^ 2 := by
    refine (real_inner_le_norm _ _).trans ?_
    rw [sq]; exact mul_le_mul_of_nonneg_left (norm_op h g) (norm_nonneg _)
  have J0 : 0 < J := by
    rcases cs.eq_or_lt with e | e
    · -- constant autocovariances have no finite asymptotic variance
      exfalso
      have fix : op h g = g := by
        have : ‖op h g - g‖ ^ 2 ≤ 0 := by
          rw [norm_sub_sq_real, real_inner_comm, e]
          have := pow_le_pow_left₀ (norm_nonneg _) (norm_op h g) 2
          linarith
        have h0 : ‖op h g - g‖ = 0 := by nlinarith [norm_nonneg (op h g - g)]
        exact sub_eq_zero.mp (norm_eq_zero.mp h0)
      have fk : ∀ k : ℕ, (op h ^ k) g = g := fun k => by
        induction k with
        | zero => rfl
        | succ k ih => rw [pow_succ']; change op h ((op h ^ k) g) = g; rw [ih, fix]
      have hn : Tendsto (fun n : ℕ => (n : ℝ) * ‖g‖ ^ 2) atTop (𝓝 avar) := by
        refine hA.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with n hn
        have : (n:ℝ) ≠ 0 := by positivity
        simp only [SquaredJump.varSum, fk, real_inner_self_eq_norm_sq, sum_const, card_range, nsmul_eq_mul]
        field_simp
      exact not_tendsto_nhds_of_tendsto_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const hv) _ hn
    · rw [hJ]; linarith
  exact ⟨J0, SquaredJump.asymptotic_variance_ge (P := op h) (fun a b => op_symm h hr a b) (norm_op h) g0 hJ J0 hA⟩

end RTS.ReversibleChain
