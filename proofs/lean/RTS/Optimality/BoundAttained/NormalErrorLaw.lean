import RTS.Optimality.BoundAttained.NormalErrorKickFunction
import RTS.Bias.AveragedStep.GaussianSecondDifferences

/-!
# The law of the normal errors of one step (paper: `thm:optimal`)

The random numbers of one step are `w = ((w₁, w₂), ζ)`: the errors of the two halves of the batch and the refresh, all independent standard normal vectors.
* `exp_sq`: `exp (l |w|²)` has a finite mean for some `l > 0`.
* `noise_neg`, `odd_zero`: the law is symmetric, so odd functions of `w` have mean zero.
* `noise_pair`: the covariance of `T (mean of w₁ + mean of w₂) + r ζ` is `(2 / |J|) T Tᵀ + r²`.
* `samp_mean_half`: the estimate `samp B w₁` of one half of the batch has the mean `B Bᵀ / (2 |J|)`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal

namespace RTS.LamNormLaw

open AlgoTwo (avg)
open LamDefs LamNormCut

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {J : Type*} [Fintype J]

/-! ### Gaussian law, exponential moments, symmetry -/

instance gauss_pi : IsGaussian (Measure.pi fun _ : J => stdGaussian E) := by
  have i : iIndepFun (fun (j : J) (w : J → E) => w j) (Measure.pi fun _ : J => stdGaussian E) :=
    iIndepFun_pi (X := fun _ v => v) fun _ => aemeasurable_id
  have h := iIndepFun.hasGaussianLaw (X := fun (j : J) (w : J → E) => w j) (fun j => ⟨(measurable_pi_apply j).aemeasurable, by
    have e : (Measure.pi fun _ : J => stdGaussian E).map (fun w => w j) = stdGaussian E :=
      (measurePreserving_eval (fun _ : J => stdGaussian E) j).map_eq
    rw [e]; infer_instance⟩) i
  have g := h.isGaussian_map
  rwa [show (fun (w : J → E) => fun j => w j) = id from rfl, Measure.map_id] at g

/-- A product of two normal laws is normal. -/
theorem gauss_prod {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y] {μ : Measure X} {ν : Measure Y}
    [IsGaussian μ] [IsGaussian ν] : IsGaussian (μ.prod ν) := inferInstance

/-- The random numbers of one step form a normal vector. -/
theorem gauss_noise : IsGaussian (noise J E) := by
  unfold noise
  have := gauss_prod (μ := Measure.pi fun _ : J => stdGaussian E) (ν := Measure.pi fun _ : J => stdGaussian E)
  exact gauss_prod

/-- Fernique's theorem: the square of the norm of a normal vector has a finite exponential moment. -/
theorem exp_gen {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    [CompleteSpace X] (μ : Measure X) [IsGaussian μ] : ∃ l, 0 < l ∧ ∫⁻ w, ENNReal.ofReal (exp (l * ‖w‖ ^ 2)) ∂μ < ⊤ := by
  obtain ⟨l, l0, h⟩ := IsGaussian.exists_integrable_exp_sq μ
  exact ⟨l, l0, h.lintegral_lt_top⟩

/-- **Exponential moments** of the square of the size of the errors. -/
theorem exp_sq (J E : Type*) [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] : ∃ l, 0 < l ∧ ∫⁻ w, ENNReal.ofReal (exp (l * ‖w‖ ^ 2)) ∂noise J E < ⊤ := by
  have g := gauss_noise (J := J) (E := E)
  have b : BorelSpace (((J → E) × (J → E)) × E) := inferInstance
  have s : SecondCountableTopology (((J → E) × (J → E)) × E) := inferInstance
  have c : CompleteSpace (((J → E) × (J → E)) × E) := inferInstance
  exact @exp_gen (((J → E) × (J → E)) × E) _ _ _ b s c (noise J E) g

/-- The law of the errors is symmetric. -/
theorem noise_neg : MeasurePreserving (fun w : ((J → E) × (J → E)) × E => -w) (noise J E) (noise J E) := by
  have a : MeasurePreserving (fun x : E => -x) (stdGaussian E) (stdGaussian E) := ⟨measurable_neg, AvgGauss.map_neg⟩
  have b : MeasurePreserving (fun (w : J → E) j => -w j) (Measure.pi fun _ => stdGaussian E) (Measure.pi fun _ => stdGaussian E) :=
    measurePreserving_pi _ _ fun _ => a
  exact (b.prod b).prod a

/-- **Odd functions of the errors have mean zero.** -/
theorem odd_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ((J → E) × (J → E)) × E → F} (h : ∀ w, f (-w) = -f w) :
    ∫ w, f w ∂noise J E = 0 := by
  have e : ∫ w, f (-w) ∂noise J E = ∫ w, f w ∂noise J E :=
    noise_neg.integral_comp (MeasurableEquiv.neg (((J → E) × (J → E)) × E)).measurableEmbedding f
  simp only [h, integral_neg] at e
  have k : (2 : ℝ) • ∫ w, f w ∂noise J E = 0 := by
    rw [two_smul]; nth_rewrite 1 [← e]; exact neg_add_cancel _
  exact (smul_eq_zero.mp k).resolve_left two_ne_zero

/-! ### Covariances -/

theorem memLp_eval (j : J) (u : E) : MemLp (fun w : J → E => ⟪w j, u⟫) 2 (Measure.pi fun _ : J => stdGaussian E) :=
  ((IsGaussian.memLp_two_id (μ := stdGaussian E)).inner_const (𝕜 := ℝ) u).comp_measurePreserving
    (measurePreserving_eval (fun _ : J => stdGaussian E) j)

theorem mean_inner (u : E) : ∫ v, ⟪v, u⟫ ∂stdGaussian E = 0 := by
  have := integral_strongDual_stdGaussian (innerSL ℝ u)
  simpa only [innerSL_apply_apply, real_inner_comm] using this

/-- The covariance of two linear functions of independent standard normal vectors. -/
theorem pi_pair (x y : J → E) : ∫ w, (∑ j, ⟪w j, x j⟫) * ∑ j, ⟪w j, y j⟫ ∂(Measure.pi fun _ : J => stdGaussian E) = ∑ j, ⟪x j, y j⟫ := by
  classical
  have k : ∀ i j, ∫ w : J → E, ⟪w i, x i⟫ * ⟪w j, y j⟫ ∂(Measure.pi fun _ : J => stdGaussian E) = if i = j then ⟪x i, y j⟫ else 0 := fun i j => by
    split_ifs with h
    · subst h
      rw [integral_comp_eval (μ := fun _ : J => stdGaussian E) (i := i) (f := fun v => ⟪v, x i⟫ * ⟪v, y i⟫) (by fun_prop), AvgGauss.mean_pair]
    · have ind := (iIndepFun_pi (μ := fun _ : J => stdGaussian E) (X := fun _ v => v) fun _ => aemeasurable_id).indepFun h
      have ind' := ind.comp (φ := fun v : E => ⟪v, x i⟫) (ψ := fun v : E => ⟪v, y j⟫) (by fun_prop) (by fun_prop)
      have e := ind'.integral_fun_mul_eq_mul_integral (memLp_eval i (x i)).aestronglyMeasurable (memLp_eval j (y j)).aestronglyMeasurable
      refine e.trans ?_
      have z : ∫ w : J → E, ⟪w i, x i⟫ ∂(Measure.pi fun _ : J => stdGaussian E) = 0 := by
        rw [integral_comp_eval (μ := fun _ : J => stdGaussian E) (i := i) (f := fun v => ⟪v, x i⟫) (by fun_prop), mean_inner]
      exact mul_eq_zero_of_left z _
  have l : ∀ i j, Integrable (fun w : J → E => ⟪w i, x i⟫ * ⟪w j, y j⟫) (Measure.pi fun _ : J => stdGaussian E) := fun i j =>
    (memLp_eval i (x i)).integrable_mul (memLp_eval j (y j))
  simp only [sum_mul_sum]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => l i j]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => l i j]
  simp only [k, sum_ite_eq, mem_univ, if_true]

theorem avg_sum (w : J → E) (u : E) : ⟪avg w, u⟫ = ∑ j, ⟪w j, (Fintype.card J : ℝ)⁻¹ • u⟫ := by
  rw [avg, real_inner_smul_left, sum_inner, mul_sum]
  exact sum_congr rfl fun j _ => by rw [real_inner_smul_right]

theorem memLp_avg (u : E) : MemLp (fun w : J → E => ⟪avg w, u⟫) 2 (Measure.pi fun _ : J => stdGaussian E) := by
  simp only [avg_sum]; exact memLp_finsetSum _ fun j _ => memLp_eval j _

theorem mean_avg (u : E) : ∫ w : J → E, ⟪avg w, u⟫ ∂(Measure.pi fun _ : J => stdGaussian E) = 0 := by
  simp only [avg_sum]
  rw [integral_finsetSum _ fun j _ => (memLp_eval j _).integrable one_le_two]
  refine sum_eq_zero fun j _ => ?_
  rw [integral_comp_eval (μ := fun _ : J => stdGaussian E) (i := j) (f := fun v => ⟪v, (Fintype.card J : ℝ)⁻¹ • u⟫) (by fun_prop), mean_inner]

/-- The covariance of the mean of `|J|` standard normal vectors is `1 / |J|`. -/
theorem avg_pair [Nonempty J] (u v : E) : ∫ w : J → E, ⟪avg w, u⟫ * ⟪avg w, v⟫ ∂(Measure.pi fun _ : J => stdGaussian E) =
    (Fintype.card J : ℝ)⁻¹ * ⟪u, v⟫ := by
  have h0 : (Fintype.card J : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [avg_sum]
  rw [pi_pair, sum_const, card_univ, nsmul_eq_mul, real_inner_smul_left, real_inner_smul_right]
  field_simp

/-- The covariance of a sum of two independent parts. -/
theorem prod_pair {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {f f' : X → ℝ} {g g' : Y → ℝ} (hf : MemLp f 2 μ) (hf' : MemLp f' 2 μ) (hg : MemLp g 2 ν) (hg' : MemLp g' 2 ν)
    (f0 : ∫ x, f x ∂μ = 0) (f0' : ∫ x, f' x ∂μ = 0) :
    ∫ q, (f q.1 + g q.2) * (f' q.1 + g' q.2) ∂μ.prod ν = ∫ x, f x * f' x ∂μ + ∫ y, g y * g' y ∂ν := by
  have i1 : Integrable (fun q : X × Y => f q.1 * f' q.1) (μ.prod ν) := (hf.integrable_mul hf').comp_fst ν
  have i2 : Integrable (fun q : X × Y => g q.2 * g' q.2) (μ.prod ν) := (hg.integrable_mul hg').comp_snd μ
  have i3 : Integrable (fun q : X × Y => f q.1 * g' q.2) (μ.prod ν) := (hf.integrable one_le_two).mul_prod (hg'.integrable one_le_two)
  have i4 : Integrable (fun q : X × Y => f' q.1 * g q.2) (μ.prod ν) := (hf'.integrable one_le_two).mul_prod (hg.integrable one_le_two)
  have e : ∀ q : X × Y, (f q.1 + g q.2) * (f' q.1 + g' q.2) = f q.1 * f' q.1 + g q.2 * g' q.2 + (f q.1 * g' q.2 + f' q.1 * g q.2) :=
    fun q => by ring
  have i5 : Integrable (fun q : X × Y => f q.1 * f' q.1 + g q.2 * g' q.2) (μ.prod ν) := i1.add i2
  have i6 : Integrable (fun q : X × Y => f q.1 * g' q.2 + f' q.1 * g q.2) (μ.prod ν) := i3.add i4
  simp only [e]
  rw [integral_add i5 i6, integral_add i1 i2, integral_add i3 i4, integral_prod_mul, integral_prod_mul, f0, f0',
    zero_mul, zero_mul, add_zero, add_zero, integral_fun_fst (f := fun x => f x * f' x), integral_fun_snd (f := fun y => g y * g' y)]
  simp

/-- **The covariance of the odd part of the kick.** -/
theorem noise_pair [Nonempty J] (T : E →L[ℝ] E) (r : ℝ) (a b : E) :
    ∫ w, ⟪T (avg w.1.1 + avg w.1.2) + r • w.2, a⟫ * ⟪T (avg w.1.1 + avg w.1.2) + r • w.2, b⟫ ∂noise J E =
      2 / Fintype.card J * ⟪ContinuousLinearMap.adjoint T a, ContinuousLinearMap.adjoint T b⟫ + r ^ 2 * ⟪a, b⟫ := by
  have e : ∀ (w : ((J → E) × (J → E)) × E) (u : E), ⟪T (avg w.1.1 + avg w.1.2) + r • w.2, u⟫ =
      (⟪avg w.1.1, ContinuousLinearMap.adjoint T u⟫ + ⟪avg w.1.2, ContinuousLinearMap.adjoint T u⟫) + ⟪w.2, r • u⟫ := fun w u => by
    rw [inner_add_left, ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right, map_add, inner_add_left,
      real_inner_smul_left, real_inner_smul_right]
  have m : ∀ u : E, MemLp (fun q : (J → E) × (J → E) => ⟪avg q.1, u⟫ + ⟪avg q.2, u⟫) 2
      ((Measure.pi fun _ : J => stdGaussian E).prod (Measure.pi fun _ : J => stdGaussian E)) := fun u =>
    ((memLp_avg u).comp_fst _).add ((memLp_avg u).comp_snd _)
  have z : ∀ u : E, ∫ q : (J → E) × (J → E), ⟪avg q.1, u⟫ + ⟪avg q.2, u⟫
      ∂((Measure.pi fun _ : J => stdGaussian E).prod (Measure.pi fun _ : J => stdGaussian E)) = 0 := fun u => by
    rw [integral_add (((memLp_avg u).integrable one_le_two).comp_fst _) (((memLp_avg u).integrable one_le_two).comp_snd _),
      integral_fun_fst (f := fun w : J → E => ⟪avg w, u⟫), integral_fun_snd (f := fun w : J → E => ⟪avg w, u⟫), mean_avg]
    simp
  have g : ∀ u : E, MemLp (fun v : E => ⟪v, u⟫) 2 (stdGaussian E) := fun u =>
    (IsGaussian.memLp_two_id (μ := stdGaussian E)).inner_const (𝕜 := ℝ) u
  simp only [e]
  rw [noise, prod_pair (m _) (m _) (g _) (g _) (z _) (z _), prod_pair (memLp_avg _) (memLp_avg _) (memLp_avg _) (memLp_avg _) (mean_avg _)
    (mean_avg _), avg_pair, AvgGauss.mean_pair, real_inner_smul_left, real_inner_smul_right]
  ring

/-! ### The mean of the estimates -/

/-- **The mean of the sample covariance.** -/
theorem samp_mean_half (hN : 2 ≤ Fintype.card J) (B : E →L[ℝ] E) (a b : E) :
    ∫ w : J → E, ⟪samp B w a, b⟫ ∂(Measure.pi fun _ : J => stdGaussian E) =
      (2 * Fintype.card J : ℝ)⁻¹ * ⟪B (ContinuousLinearMap.adjoint B a), b⟫ := by
  haveI : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  have h2 : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hN
  obtain ⟨u, hu⟩ : ∃ u, u = ContinuousLinearMap.adjoint B a := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = ContinuousLinearMap.adjoint B b := ⟨_, rfl⟩
  have e : ∀ w : J → E, ⟪samp B w a, b⟫ = (2 * (Fintype.card J * (Fintype.card J - 1)) : ℝ)⁻¹ *
      (∑ j, ⟪w j, u⟫ * ⟪w j, v⟫ - Fintype.card J * (⟪avg w, u⟫ * ⟪avg w, v⟫)) := fun w => by
    rw [samp_form hN]
    congr 1
    have s1 : ∀ x : E, ∑ j, ⟪w j, x⟫ = Fintype.card J * ⟪avg w, x⟫ := fun x => by
      rw [avg, real_inner_smul_left, sum_inner, mul_inv_cancel_left₀ (by linarith)]
    have s2 : ∀ j, ⟪B (w j - avg w), a⟫ * ⟪B (w j - avg w), b⟫ = ⟪w j, u⟫ * ⟪w j, v⟫ - ⟪avg w, v⟫ * ⟪w j, u⟫ - ⟪avg w, u⟫ * ⟪w j, v⟫ +
        ⟪avg w, u⟫ * ⟪avg w, v⟫ := fun j => by
      rw [hu, hv, ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.adjoint_inner_right, inner_sub_left, inner_sub_left]; ring
    simp only [s2]
    rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, s1, s1, sum_const, card_univ, nsmul_eq_mul]
    ring
  have i : ∀ j, Integrable (fun w : J → E => ⟪w j, u⟫ * ⟪w j, v⟫) (Measure.pi fun _ : J => stdGaussian E) := fun j =>
    (memLp_eval j u).integrable_mul (memLp_eval j v)
  have i' : Integrable (fun w : J → E => ⟪avg w, u⟫ * ⟪avg w, v⟫) (Measure.pi fun _ : J => stdGaussian E) :=
    (memLp_avg u).integrable_mul (memLp_avg v)
  have k : ∀ j, ∫ w : J → E, ⟪w j, u⟫ * ⟪w j, v⟫ ∂(Measure.pi fun _ : J => stdGaussian E) = ⟪u, v⟫ := fun j => by
    rw [integral_comp_eval (μ := fun _ : J => stdGaussian E) (i := j) (f := fun x => ⟪x, u⟫ * ⟪x, v⟫) (by fun_prop), AvgGauss.mean_pair]
  simp only [e]
  rw [integral_const_mul, integral_sub (integrable_finsetSum _ fun j _ => i j) (i'.const_mul _), integral_const_mul, avg_pair,
    integral_finsetSum _ fun j _ => i j]
  simp only [k]
  have uv : ⟪B (ContinuousLinearMap.adjoint B a), b⟫ = ⟪u, v⟫ := by rw [hu, hv, ContinuousLinearMap.adjoint_inner_right]
  rw [uv, sum_const, card_univ, nsmul_eq_mul]
  have n1 : (Fintype.card J : ℝ) - 1 ≠ 0 := by linarith
  have n0 : (Fintype.card J : ℝ) ≠ 0 := by linarith
  field_simp

end RTS.LamNormLaw
