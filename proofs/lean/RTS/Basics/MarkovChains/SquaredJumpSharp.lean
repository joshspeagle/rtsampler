import RTS.Basics.MarkovChains.ReversibleChains

/-!
# Stationary chains exist, and the bound of `lem:ess` is attained (paper: `lem:ess` and the sentence after `prop:any-rule`)

`exists_chain` constructs the stationary chain of any Markov kernel on any measurable space. If `f` has mean zero and
`P f = λ f` with `|λ| < 1`, the bound of `lem:ess` is an equality (`eigen`). This holds for the autoregression
`X_{k+1} = λ X_k + (1 - λ²)^{1/2} ξ_k` and `f(x) = x` (`autoregression`).
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped RealInnerProductSpace ENNReal

namespace RTS.EssSharp

open ReversibleChain

variable {X : Type*} [MeasurableSpace X]

/-! ### Existence -/

/-- The kernel as a function of the whole past. -/
noncomputable def past (P : Kernel X X) (n : ℕ) : Kernel (Π _ : Iic n, X) X :=
  P.comap (fun y => y ⟨n, mem_Iic.mpr le_rfl⟩) (measurable_pi_apply _)

instance (P : Kernel X X) [IsMarkovKernel P] (n : ℕ) : IsMarkovKernel (past P n) := by unfold past; infer_instance

/-- The law of the chain with kernel `P` from the law `π`. -/
noncomputable def pathLaw (P : Kernel X X) [IsMarkovKernel P] (π : Measure X) : Measure (ℕ → X) :=
  Kernel.trajMeasure (X := fun _ : ℕ => X) π (past P)

instance (P : Kernel X X) [IsMarkovKernel P] (π : Measure X) [IsProbabilityMeasure π] : IsProbabilityMeasure (pathLaw P π) := by
  unfold pathLaw; infer_instance

/-- Every Markov kernel has a chain from every initial law. -/
theorem exists_chain (P : Kernel X X) [IsMarkovKernel P] (π : Measure X) [IsProbabilityMeasure π] :
    Chain (pathLaw P π) (Filtration.piLE (X := fun _ : ℕ => X)) P π fun k ω => ω k where
  adapted k := by
    rw [Filtration.piLE_eq_comap_frestrictLe]
    exact (measurable_pi_apply (⟨k, mem_Iic.mpr le_rfl⟩ : Iic k)).comp (comap_measurable (Preorder.frestrictLe (π := fun _ : ℕ => X) k))
  start := by
    have e : (fun ω : ℕ → X => ω 0) = (fun y : Iic 0 → X => y ⟨0, mem_Iic.mpr le_rfl⟩) ∘ Preorder.frestrictLe (π := fun _ : ℕ => X) 0 := rfl
    rw [e, ← Measure.map_map (measurable_pi_apply _) (by fun_prop), pathLaw, Kernel.trajMeasure,
      Measure.map_comp _ _ (by fun_prop), Kernel.traj_map_frestrictLe_of_le le_rfl, Measure.deterministic_comp_eq_map]
    have c1 : Measurable fun y : Iic 0 → X => y ⟨0, mem_Iic.mpr le_rfl⟩ := measurable_pi_apply _
    have c2 : Measurable (Preorder.frestrictLe₂ (π := fun _ : ℕ => X) (le_refl 0)) := Preorder.measurable_frestrictLe₂ _
    refine (congrArg (Measure.map fun y : Iic 0 → X => y ⟨0, mem_Iic.mpr le_rfl⟩)
      (Measure.map_map c2 (MeasurableEquiv.measurable _))).trans
      ((Measure.map_map c1 (c2.comp (MeasurableEquiv.measurable _))).trans ?_)
    exact Measure.map_id
  next k A hA F hF := by
    rw [Filtration.piLE_eq_comap_frestrictLe] at hF
    obtain ⟨G, hG, rfl⟩ := hF
    have m1 : Measurable (Preorder.frestrictLe (π := fun _ : ℕ => X) k) := by fun_prop
    have m2 : Measurable fun ω : ℕ → X => (Preorder.frestrictLe (π := fun _ : ℕ => X) k ω, ω (k + 1)) :=
      m1.prodMk (measurable_pi_apply _)
    have T := congrArg (fun μ => μ (G ×ˢ A)) (Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
      (X := fun _ : ℕ => X) (μ₀ := π) (κ := past P) (a := k))
    change (_ ⊗ₘ past P k) (G ×ˢ A) = Measure.map _ _ (G ×ˢ A) at T
    rw [Measure.compProd_apply_prod hG hA, Measure.map_apply m2 (hG.prod hA), setLIntegral_map hG ((past P k).measurable_coe hA) m1] at T
    exact T.symm

/-! ### Eigenfunctions -/

variable {P : Kernel X X} [IsMarkovKernel P] {π : Measure X} [IsProbabilityMeasure π] {Ω : Type*} {m0 : MeasurableSpace Ω}
  {Q : Measure Ω} [IsProbabilityMeasure Q] {ℱ : Filtration ℕ m0} {x : ℕ → Ω → X}

/-- For a centered eigenfunction the jump is `J = 2v(1 - λ)`, the asymptotic variance is `v(1 + λ)/(1 - λ)`, and `lem:ess` holds
with equality. -/
theorem eigen (C : Chain Q ℱ P π x) (h : P.Invariant π) {f : X → ℝ} (hf : MemLp f 2 π) (hm : ∫ y, f y ∂π = 0) {l : ℝ} (hl : |l| < 1)
    (hP : ∀ᵐ y ∂π, ∫ z, f z ∂P y = l * f y) :
    ∫ z, (f z.2 - f z.1) ^ 2 ∂(π ⊗ₘ P) = 2 * Var[f; π] * (1 - l) ∧
      Tendsto (fun n : ℕ => Var[fun ω => ∑ k ∈ range n, f (x k ω); Q] / n) atTop (𝓝 (Var[f; π] * (1 + l) / (1 - l))) ∧
      Var[f; π] * (1 + l) / (1 - l) * (2 * Var[f; π] * (1 - l)) =
        Var[f; π] * (4 * Var[f; π] - 2 * Var[f; π] * (1 - l)) := by
  have l1 : 0 < 1 - l := by linarith [(abs_lt.mp hl).2]
  have eg := cen_ae hf
  simp only [hm, sub_zero] at eg
  have ev : op h (cen hf) = l • cen hf := by
    refine Lp.ext ((op_apply h _).trans ?_)
    have a : ∀ᵐ y ∂π, ∀ᵐ z ∂P y, cen hf z = f z := by
      have := (mp_snd (P := P) h).quasiMeasurePreserving.ae eg
      exact Measure.ae_ae_of_ae_compProd this
    filter_upwards [a, hP, eg, Lp.coeFn_smul l (cen hf)] with y h1 h2 h3 h4
    rw [integral_congr_ae h1, h2, h4, Pi.smul_apply, h3, smul_eq_mul]
  have ev' : ∀ k : ℕ, (op h ^ k) (cen hf) = l ^ k • cen hf := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ']
      change op h ((op h ^ k) (cen hf)) = _
      rw [ih, map_smul, ev, smul_smul, pow_succ]
  have ck : ∀ k : ℕ, ⟪cen hf, (op h ^ k) (cen hf)⟫ = Var[f; π] * l ^ k := fun k => by
    rw [ev', inner_smul_right, real_inner_self_eq_norm_sq, norm_cen]; ring
  refine ⟨?_, ?_, by field_simp; ring⟩
  · have := ck 1
    rw [pow_one, pow_one] at this
    rw [sq_jump h hf, this, norm_cen]; ring
  · simp only [C.var_sum h hf, ck, SquaredJump.varSum_eq]
    have inc : ∀ n, SquaredJump.incr (fun k => Var[f; π] * l ^ k) n = Var[f; π] * (2 * ∑ k ∈ range (n + 1), l ^ k - 1) := fun n => by
      rw [SquaredJump.incr, sum_sub_distrib, sum_ite_eq' (range (n + 1)) 0 fun _ => Var[f; π] * l ^ 0]
      simp only [mem_range, Nat.succ_pos, if_true, pow_zero, mul_one]
      rw [mul_sub, mul_one, mul_left_comm, ← mul_sum, ← mul_sum]
    have lim : Tendsto (fun n => SquaredJump.incr (fun k => Var[f; π] * l ^ k) n) atTop (𝓝 (Var[f; π] * (1 + l) / (1 - l))) := by
      simp only [inc]
      have g := ((hasSum_geometric_of_abs_lt_one hl).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).const_mul 2
      have e : Var[f; π] * (1 + l) / (1 - l) = Var[f; π] * (2 * (1 - l)⁻¹ - 1) := by field_simp; ring
      rw [e]
      exact (g.sub_const 1).const_mul Var[f; π]
    refine lim.cesaro.congr fun n => ?_
    rw [div_eq_inv_mul]

/-! ### The autoregression of order one -/

local notation "N" => gaussianReal 0 1

/-- `x' = l x + (1 - l²)^{1/2} ξ`. -/
noncomputable def ar (l : ℝ) : Kernel ℝ ℝ :=
  (Kernel.id ×ₖ Kernel.const ℝ N).map fun p => l * p.1 + √(1 - l ^ 2) * p.2

instance (l : ℝ) : IsMarkovKernel (ar l) := by unfold ar; exact Kernel.IsMarkovKernel.map _ (by fun_prop)

theorem lintegral_ar (l : ℝ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) (y : ℝ) :
    ∫⁻ z, g z ∂ar l y = ∫⁻ e, g (l * y + √(1 - l ^ 2) * e) ∂N := by
  have m : Measurable fun p : ℝ × ℝ => l * p.1 + √(1 - l ^ 2) * p.2 := by fun_prop
  have m' : Measurable fun p : ℝ × ℝ => g (l * p.1 + √(1 - l ^ 2) * p.2) := hg.comp m
  rw [ar, Kernel.map_apply _ m, lintegral_map hg m, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
    lintegral_prod _ m'.aemeasurable]
  exact lintegral_dirac' _ m'.lintegral_prod_right'

/-- The reflection `(x, ξ) ↦ (l x + s ξ, s x - l ξ)`, `s² = 1 - l²`, preserves the standard normal law of the plane. -/
theorem reflection {l : ℝ} (hl : |l| < 1) :
    (Measure.prod N N).map (fun p : ℝ × ℝ => (l * p.1 + √(1 - l ^ 2) * p.2, √(1 - l ^ 2) * p.1 - l * p.2)) = Measure.prod N N := by
  have l2 : l ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hl.le
  obtain ⟨s, hs⟩ : ∃ s, s = √(1 - l ^ 2) := ⟨_, rfl⟩
  have s2 : s ^ 2 = 1 - l ^ 2 := by rw [hs, Real.sq_sqrt (by linarith)]
  rw [← hs]
  have h1 : HasLaw (Prod.fst : ℝ × ℝ → ℝ) N (Measure.prod N N) := ⟨measurable_fst.aemeasurable, Measure.fst_prod⟩
  have h2 : HasLaw (Prod.snd : ℝ × ℝ → ℝ) N (Measure.prod N N) := ⟨measurable_snd.aemeasurable, Measure.snd_prod⟩
  have ind : IndepFun (Prod.fst : ℝ × ℝ → ℝ) Prod.snd (Measure.prod N N) := indepFun_prod (X := id) (Y := id) measurable_id measurable_id
  have law : ∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 → (Measure.prod N N).map (fun p : ℝ × ℝ => a * p.1 + b * p.2) = N := fun a b hab => by
    have g1 := gaussianReal_const_mul h1 a
    have g2 := gaussianReal_const_mul h2 b
    have i := ind.comp (φ := fun y => a * y) (ψ := fun y => b * y) (by fun_prop) (by fun_prop)
    have := gaussianReal_add_gaussianReal_of_indepFun (X := fun p : ℝ × ℝ => a * p.1) (Y := fun p : ℝ × ℝ => b * p.2) i g1 g2
    have e : ((fun p : ℝ × ℝ => a * p.1) + fun p : ℝ × ℝ => b * p.2) = fun p => a * p.1 + b * p.2 := rfl
    rw [e] at this
    rw [this]; congr 1
    · simp
    · ext; simpa using hab
  have a1 := law l s (by rw [s2]; ring)
  have a2 : (Measure.prod N N).map (fun p : ℝ × ℝ => s * p.1 - l * p.2) = N := by
    have := law s (-l) (by rw [neg_sq, s2]; ring)
    simpa only [neg_mul, ← sub_eq_add_neg] using this
  have G : HasGaussianLaw (fun p : ℝ × ℝ => (p.1, p.2)) (Measure.prod N N) :=
    ind.hasGaussianLaw (h1.hasGaussianLaw) (h2.hasGaussianLaw)
  let T : ℝ × ℝ →L[ℝ] ℝ × ℝ := (l • ContinuousLinearMap.fst ℝ ℝ ℝ + s • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (s • ContinuousLinearMap.fst ℝ ℝ ℝ - l • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have G2 : HasGaussianLaw (fun p : ℝ × ℝ => (l * p.1 + s * p.2, s * p.1 - l * p.2)) (Measure.prod N N) := G.map T
  have L1 : MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 (Measure.prod N N) := h1.hasGaussianLaw.memLp_two
  have L2 : MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 (Measure.prod N N) := h2.hasGaussianLaw.memLp_two
  have v1 : Var[(Prod.fst : ℝ × ℝ → ℝ); Measure.prod N N] = 1 := by rw [h1.variance_eq]; simp
  have v2 : Var[(Prod.snd : ℝ × ℝ → ℝ); Measure.prod N N] = 1 := by rw [h2.variance_eq]; simp
  have c0 : cov[(Prod.fst : ℝ × ℝ → ℝ), Prod.snd; Measure.prod N N] = 0 := ind.covariance_eq_zero L1 L2
  have cv : cov[fun p : ℝ × ℝ => l * p.1 + s * p.2, fun p => s * p.1 - l * p.2; Measure.prod N N] = 0 := by
    have m1 := L1.const_mul l
    have m2 := L2.const_mul s
    have m3 := L1.const_mul s
    have m4 := L2.const_mul l
    have e1 : (fun p : ℝ × ℝ => l * p.1 + s * p.2) = (fun p => l * p.1) + fun p => s * p.2 := rfl
    have e2 : (fun p : ℝ × ℝ => s * p.1 - l * p.2) = (fun p => s * p.1) - fun p => l * p.2 := rfl
    rw [e1, e2, covariance_add_left m1 m2 (m3.sub m4), covariance_sub_right m1 m3 m4, covariance_sub_right m2 m3 m4]
    simp only [covariance_const_mul_left, covariance_const_mul_right, c0, covariance_comm Prod.snd Prod.fst,
      covariance_self measurable_fst.aemeasurable, covariance_self measurable_snd.aemeasurable, v1, v2]
    ring
  have I := G2.indepFun_of_covariance_eq_zero cv
  have := (indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)).mp I
  rw [this, a1, a2]

/-- The law of two consecutive states. -/
theorem pair_ar (l : ℝ) : N ⊗ₘ ar l = (Measure.prod N N).map fun p => (p.1, l * p.1 + √(1 - l ^ 2) * p.2) := by
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  have m : Measurable fun p : ℝ × ℝ => (p.1, l * p.1 + √(1 - l ^ 2) * p.2) := by fun_prop
  have m' : Measurable fun p : ℝ × ℝ => g (p.1, l * p.1 + √(1 - l ^ 2) * p.2) := hg.comp m
  rw [Measure.lintegral_compProd hg, lintegral_map hg m, lintegral_prod _ m'.aemeasurable]
  exact lintegral_congr fun y => lintegral_ar l (hg.comp measurable_prodMk_left) y

theorem ar_reversible {l : ℝ} (hl : |l| < 1) : (ar l).IsReversible N := by
  have l2 : l ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hl.le
  have s2 : √(1 - l ^ 2) ^ 2 = 1 - l ^ 2 := Real.sq_sqrt (by linarith)
  have sw : (N ⊗ₘ ar l).map Prod.swap = N ⊗ₘ ar l := by
    rw [pair_ar, Measure.map_map measurable_swap (by fun_prop)]
    conv_rhs => rw [← reflection hl]
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1; funext p
    simp only [Function.comp_apply, Prod.swap_prod_mk]
    refine Prod.ext rfl ?_
    simp only
    linear_combination (-p.1) * s2
  intro A B hA hB
  rw [← Measure.compProd_apply_prod hA hB, ← Measure.compProd_apply_prod hB hA, ← Set.preimage_swap_prod,
    ← Measure.map_apply measurable_swap (hB.prod hA), sw]

/-- The autoregression `X_{k+1} = l X_k + (1 - l²)^{1/2} ξ_k` is reversible for `N(0, 1)`, and `f(x) = x` attains the bound of
`lem:ess`: `J = 2(1 - l)`, the asymptotic variance is `(1 + l)/(1 - l) = v(4v - J)/J` with `v = 1`. -/
theorem autoregression {l : ℝ} (hl : |l| < 1) :
    (ar l).IsReversible N ∧ (ar l).Invariant N ∧ Var[fun y : ℝ => y; N] = 1 ∧
      ∫ z, (z.2 - z.1) ^ 2 ∂(N ⊗ₘ ar l) = 2 * (1 - l) ∧
      Tendsto (fun n : ℕ => Var[fun ω : ℕ → ℝ => ∑ k ∈ range n, ω k; pathLaw (ar l) N] / n) atTop (𝓝 ((1 + l) / (1 - l))) ∧
      (1 + l) / (1 - l) = 1 * (4 * 1 - 2 * (1 - l)) / (2 * (1 - l)) := by
  have l1 : 0 < 1 - l := by linarith [(abs_lt.mp hl).2]
  have r := ar_reversible hl
  have inv : (ar l).Invariant N := r.invariant
  have hf : MemLp (fun y : ℝ => y) 2 N := memLp_id_gaussianReal' 2 (by simp)
  have v : Var[fun y : ℝ => y; N] = 1 := by simp
  have hP : ∀ y : ℝ, ∫ z, z ∂ar l y = l * y := fun y => by
    have m : Measurable fun p : ℝ × ℝ => l * p.1 + √(1 - l ^ 2) * p.2 := by fun_prop
    have i : Integrable (fun e : ℝ => e) N := hf.integrable (by norm_num)
    have e : ar l y = Measure.map (fun e => l * y + √(1 - l ^ 2) * e) N := by
      refine Measure.ext_of_lintegral _ fun g hg => ?_
      rw [lintegral_ar l hg, lintegral_map hg (by fun_prop)]
    have z : ∫ a, √(1 - l ^ 2) * a ∂N = 0 := by rw [integral_const_mul]; simp
    rw [e, integral_map (by fun_prop) (by fun_prop), integral_add (integrable_const _) (i.const_mul _), z]
    simp
  obtain ⟨a, b, -⟩ := eigen (exists_chain (ar l) N) inv hf (by simp) hl (.of_forall hP)
  rw [v] at a b
  exact ⟨r, inv, v, by rw [a]; ring, by simpa using b, by field_simp; ring⟩

end RTS.EssSharp
