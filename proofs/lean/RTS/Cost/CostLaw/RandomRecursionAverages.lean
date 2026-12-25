import RTS.Cost.CostLaw.RandomRecursionMoments
import RTS.Directional.NoiseLimit.NoiseLimitCost

/-!
# Averages along a random linear recursion (paper: `prop:recursion`)

The state `(x, v)` and a running sum evolve by one of finitely many random maps, chosen with probability `p b`, plus an
independent Gaussian vector. All maps are affine, so they act on linear functions of the state by linear maps `T b` (`Rec.act`).
`moments` computes the first two moments after a step. `converge`: if a quadratic function contracts in two steps, the second
moments converge to the unique solution `Γ` of `Γ = Op Γ + N` at a geometric rate. `cost`: if `z` solves
`∑ b, p b • T b z + ψ w = z`, the running sum of `K` steps along `w` has the second moment `K R` up to `c (√K + 1)`, where
`R = ∑ b, p b Γ (T b z - T z) + N z` is the stationary variance of the change of one step. -/

open Real Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace RTS.CostLinear

open NoiseLimit (lin gm lin_meas)
open NoiseCost (fn fn_meas)
open CostDecay (Op)

variable {B : Type*} [Fintype B] {p : B → ℝ}

/-- Cauchy-Schwarz with weights. -/
theorem wcs (p0 : ∀ b, 0 ≤ p b) (x y : B → ℝ) : (∑ b, p b * (x b * y b)) ^ 2 ≤ (∑ b, p b * x b ^ 2) * ∑ b, p b * y b ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq univ (fun b => √(p b) * x b) fun b => √(p b) * y b
  have e1 : ∀ b, √(p b) * x b * (√(p b) * y b) = p b * (x b * y b) := fun b => by
    calc _ = √(p b) * √(p b) * (x b * y b) := by ring
      _ = _ := by rw [mul_self_sqrt (p0 b)]
  have e2 : ∀ (x : B → ℝ) b, (√(p b) * x b) ^ 2 = p b * x b ^ 2 := fun x b => by rw [mul_pow, sq_sqrt (p0 b)]
  simpa only [e1, e2] using h

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Moments of a square integrable function plus independent Gaussian noise. -/
theorem sqsum {Ω : Type*} [MeasurableSpace Ω] {X : Measure Ω} [IsProbabilityMeasure X] {g : Ω → ℝ} (hg : MemLp g 2 X) (α : ℝ)
    (b : E) :
    MemLp (fun w : Ω × E => g w.1 + α + ⟪b, w.2⟫) 2 (X.prod (stdGaussian E)) ∧
    ∫ w : Ω × E, (g w.1 + α + ⟪b, w.2⟫) ∂X.prod (stdGaussian E) = ∫ w, g w ∂X + α ∧
    ∫ w : Ω × E, (g w.1 + α + ⟪b, w.2⟫) ^ 2 ∂X.prod (stdGaussian E) = ∫ w, g w ^ 2 ∂X + α ^ 2 + ‖b‖ ^ 2 + 2 * α * ∫ w, g w ∂X :=
        by
  obtain ⟨g1, g2, g3⟩ := gm b
  have M1 : MemLp (fun w : Ω × E => g w.1) 2 (X.prod (stdGaussian E)) := hg.comp_fst _
  have M2 : MemLp (fun w : Ω × E => ⟪b, w.2⟫) 2 (X.prod (stdGaussian E)) := g1.comp_snd _
  have i1 := M1.integrable one_le_two
  have i2 := M2.integrable one_le_two
  have s1 := M1.integrable_sq
  have s2 := M2.integrable_sq
  have I1 : ∫ w : Ω × E, g w.1 ∂X.prod (stdGaussian E) = ∫ w, g w ∂X := by rw [integral_fun_fst]; simp
  have I2 : ∫ w : Ω × E, ⟪b, w.2⟫ ∂X.prod (stdGaussian E) = 0 := by
    rw [integral_fun_snd (f := fun ξ => ⟪b, ξ⟫), g2]; simp
  have J1 : ∫ w : Ω × E, g w.1 ^ 2 ∂X.prod (stdGaussian E) = ∫ w, g w ^ 2 ∂X := by
    rw [integral_fun_fst (f := fun w => g w ^ 2)]; simp
  have J2 : ∫ w : Ω × E, ⟪b, w.2⟫ ^ 2 ∂X.prod (stdGaussian E) = ‖b‖ ^ 2 := by
    rw [integral_fun_snd (f := fun ξ => ⟪b, ξ⟫ ^ 2), g3]; simp
  have c1 : Integrable (fun w : Ω × E => g w.1 * ⟪b, w.2⟫) (X.prod (stdGaussian E)) := M1.integrable_mul M2
  have C1 : ∫ w : Ω × E, g w.1 * ⟪b, w.2⟫ ∂X.prod (stdGaussian E) = 0 := by
    rw [integral_prod_mul g fun ξ => ⟪b, ξ⟫, g2, mul_zero]
  refine ⟨(M1.add (memLp_const α)).add M2, ?_, ?_⟩
  · have k : Integrable (fun w : Ω × E => g w.1 + α) (X.prod (stdGaussian E)) := i1.add (integrable_const _)
    rw [integral_add k i2, integral_add i1 (integrable_const _), I1, I2]; simp
  · have e : ∀ w : Ω × E, (g w.1 + α + ⟪b, w.2⟫) ^ 2 =
        (g w.1 ^ 2 + α ^ 2) + ⟪b, w.2⟫ ^ 2 + (2 * α * g w.1 + (2 * α * ⟪b, w.2⟫ + 2 * (g w.1 * ⟪b, w.2⟫))) := fun w => by ring
    simp only [e]
    have k1 : Integrable (fun w : Ω × E => g w.1 ^ 2 + α ^ 2) (X.prod (stdGaussian E)) := s1.add (integrable_const _)
    have k2 : Integrable (fun w : Ω × E => 2 * α * ⟪b, w.2⟫ + 2 * (g w.1 * ⟪b, w.2⟫)) (X.prod (stdGaussian E)) :=
      (i2.const_mul _).add (c1.const_mul _)
    have k3 : Integrable (fun w : Ω × E => (g w.1 ^ 2 + α ^ 2) + ⟪b, w.2⟫ ^ 2) (X.prod (stdGaussian E)) := k1.add s2
    have k4 : Integrable (fun w : Ω × E => 2 * α * g w.1 + (2 * α * ⟪b, w.2⟫ + 2 * (g w.1 * ⟪b, w.2⟫)))
        (X.prod (stdGaussian E)) :=
      (i1.const_mul _).add k2
    rw [integral_add k3 k4, integral_add k1 s2, integral_add s1 (integrable_const _), integral_add (i1.const_mul _) k2,
      integral_add (i2.const_mul _) (c1.const_mul _), integral_const_mul, integral_const_mul, integral_const_mul, I1, I2, J1,
          J2, C1]
    simp

/-! ### One step -/

/-- The law after one step. The map `st b` acts on the state with its running sum and on a standard Gaussian vector. -/
noncomputable def nxt (p : B → ℝ) (st : B → ((E × E) × E) × E → (E × E) × E)
    (X : Measure ((E × E) × E)) : Measure ((E × E) × E) :=
  ∑ b, ENNReal.ofReal (p b) • (X.prod (stdGaussian E)).map (st b)

/-- The laws of the run. -/
noncomputable def law (p : B → ℝ) (st : B → ((E × E) × E) × E → (E × E) × E) (X : Measure ((E × E) × E))
    (k : ℕ) : Measure ((E × E) × E) :=
  (nxt p st)^[k] X

/-- A random linear recursion. `T b` is the action on linear functions of the centered state, `r b` the part of the noise that
depends on the batch, `C'` gives the coefficients of the Gaussian vector, and the running sum along `w` grows by the linear
function `ψ w` of the state. -/
structure Rec (p : B → ℝ) (st : B → ((E × E) × E) × E → (E × E) × E) (T : B → (E × E) →L[ℝ] (E × E)) (r : B → (E × E) →L[ℝ] ℝ)
    (C' : (E × E) →L[ℝ] E) (ψ : E →L[ℝ] (E × E)) (m : E) : Prop where
  p0 : ∀ b, 0 ≤ p b
  p1 : ∑ b, p b = 1
  meas : ∀ b, Measurable (st b)
  act : ∀ b z w x, fn m z w (st b x) = fn m (T b z + ψ w) w x.1 + r b z + ⟪C' z, x.2⟫
  r0 : ∀ z, ∑ b, p b * r b z = 0

/-- The variance that one step adds. -/
noncomputable def N (p : B → ℝ) (r : B → (E × E) →L[ℝ] ℝ) (C' : (E × E) →L[ℝ] E) (z : E × E) : ℝ := ∑ b, p b * r b z ^ 2 +
    ‖C' z‖ ^ 2

/-- All linear functions of the state and the running sum are square integrable. -/
def Fin3 (m : E) (X : Measure ((E × E) × E)) : Prop := IsProbabilityMeasure X ∧ ∀ z w, MemLp (fn m z w) 2 X

variable {st : B → ((E × E) × E) × E → (E × E) × E} {T : B → (E × E) →L[ℝ] (E × E)} {r : B → (E × E) →L[ℝ] ℝ}
    {C' : (E × E) →L[ℝ] E}
  {ψ : E →L[ℝ] (E × E)} {m : E}

/-- Expectations after one step. -/
theorem int_nxt (p0 : ∀ b, 0 ≤ p b) (ms : ∀ b, Measurable (st b)) {X : Measure ((E × E) × E)} [SFinite X] {f : (E × E) × E → ℝ}
    (mf : Measurable f)
    (hf : ∀ b, Integrable (fun w => f (st b w)) (X.prod (stdGaussian E))) : Integrable f (nxt p st X) ∧
    ∫ w, f w ∂nxt p st X = ∑ b, p b * ∫ w, f (st b w) ∂X.prod (stdGaussian E) := by
  have i : ∀ b, Integrable f (ENNReal.ofReal (p b) • (X.prod (stdGaussian E)).map (st b)) := fun b =>
    ((integrable_map_measure mf.aestronglyMeasurable (ms b).aemeasurable).mpr (hf b)).smul_measure ENNReal.ofReal_ne_top
  refine ⟨integrable_finsetSum_measure.mpr fun b _ => i b, ?_⟩
  rw [nxt, integral_finsetSum_measure fun b _ => i b]
  exact sum_congr rfl fun b _ => by
    rw [integral_smul_measure, ENNReal.toReal_ofReal (p0 b), integral_map (ms b).aemeasurable mf.aestronglyMeasurable,
        smul_eq_mul]

theorem law_succ (X : Measure ((E × E) × E)) (k : ℕ) : law p st X (k + 1) = nxt p st (law p st X k) :=
    Function.iterate_succ_apply' _ _ _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem N_nonneg (p0 : ∀ b, 0 ≤ p b) (z : E × E) : 0 ≤ N p r C' z :=
  add_nonneg (sum_nonneg fun b _ => mul_nonneg (p0 b) (sq_nonneg _)) (sq_nonneg _)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem N_cont : Continuous (N p r C') := by unfold N; fun_prop

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem N_smul (t : ℝ) (z : E × E) : N p r C' (t • z) = t ^ 2 * N p r C' z := by
  simp only [N, map_smul, smul_eq_mul, norm_smul, mul_pow, norm_eq_abs, sq_abs, mul_add, mul_sum]
  congr 1; exact sum_congr rfl fun b _ => by ring

namespace Rec

/-- Moments after one step. -/
theorem moments (S : Rec p st T r C' ψ m) {X : Measure ((E × E) × E)} (hX : Fin3 m X) :
    Fin3 m (nxt p st X) ∧ (∀ z w, ∫ x, fn m z w x ∂nxt p st X = ∑ b, p b * ∫ x, fn m (T b z + ψ w) w x ∂X) ∧
    ∀ z w, ∫ x, fn m z w x ^ 2 ∂nxt p st X = ∑ b, p b * (∫ x, fn m (T b z + ψ w) w x ^ 2 ∂X + 2 * r b z * ∫ x,
        fn m (T b z + ψ w) w x ∂X) +
      N p r C' z := by
  have := hX.1
  have fin : ∀ b, IsProbabilityMeasure ((X.prod (stdGaussian E)).map (st b)) := fun b =>
    (Measure.isProbabilityMeasure_map_iff (S.meas b).aemeasurable).mpr inferInstance
  have q := fun z w b => sqsum (hX.2 (T b z + ψ w) w) (r b z) (C' z)
  have I1 := fun z w => int_nxt S.p0 S.meas (fn_meas (m := m) z w) (X := X) fun b =>
      by simp only [S.act]; exact (q z w b).1.integrable one_le_two
  have I2 := fun z w => int_nxt S.p0 S.meas ((fn_meas (m := m) z w).pow_const 2) (X := X) fun b =>
      by simp only [S.act]; exact (q z w b).1.integrable_sq
  refine ⟨⟨⟨?_⟩, fun z w => (memLp_two_iff_integrable_sq (fn_meas z w).aestronglyMeasurable).mpr (I2 z w).1⟩, fun z w => ?_,
      fun z w => ?_⟩
  · simp only [nxt, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun b _ => S.p0 b, S.p1, ENNReal.ofReal_one]
  · rw [(I1 z w).2]
    simp only [S.act, fun b => (q z w b).2.1, mul_add, sum_add_distrib]
    rw [S.r0, add_zero]
  · rw [(I2 z w).2]
    simp only [S.act, fun b => (q z w b).2.2]
    have e : ∀ b, p b * (∫ x, fn m (T b z + ψ w) w x ^ 2 ∂X + r b z ^ 2 + ‖C' z‖ ^ 2 + 2 * r b z * ∫ x,
        fn m (T b z + ψ w) w x ∂X) =
        p b * (∫ x, fn m (T b z + ψ w) w x ^ 2 ∂X + 2 * r b z * ∫ x, fn m (T b z + ψ w) w x ∂X) +
            (p b * r b z ^ 2 + p b * ‖C' z‖ ^ 2) :=
      fun b => by ring
    simp only [e, sum_add_distrib, ← sum_mul, S.p1, one_mul, N]

theorem fin3_law (S : Rec p st T r C' ψ m) {X : Measure ((E × E) × E)} (hX : Fin3 m X) (k : ℕ) : Fin3 m (law p st X k) := by
  induction k with
  | zero => exact hX
  | succ k ih => rw [law_succ]; exact (S.moments ih).1

/-- One step of the errors of the second moments with respect to a solution `Γ`. -/
theorem second_step (S : Rec p st T r C' ψ m) {Γ : E × E → ℝ} (hΓ : ∀ z, Γ z = Op p T Γ z + N p r C' z)
    {X : Measure ((E × E) × E)}
    (hX : Fin3 m X) (z : E × E) :
    (∫ x, lin m z x.1 ∂nxt p st X) ^ 2 ≤ Op p T (fun z => (∫ x, lin m z x.1 ∂X) ^ 2) z ∧
    ∃ q, 0 ≤ q ∧ q ^ 2 ≤ N p r C' z * Op p T (fun z => (∫ x, lin m z x.1 ∂X) ^ 2) z ∧
      |∫ x, lin m z x.1 ^ 2 ∂nxt p st X - Γ z| ≤ Op p T (fun z => |∫ x, lin m z x.1 ^ 2 ∂X - Γ z|) z + 2 * q := by
  have fe : ∀ z (x : (E × E) × E), fn m z 0 x = lin m z x.1 := fun z x => by simp [fn]
  have T0 : ∀ (b : B) z, T b z + ψ 0 = T b z := fun b z => by rw [map_zero, add_zero]
  obtain ⟨-, m1, m2⟩ := S.moments hX
  have h1 := m1 z 0
  have h2 := m2 z 0
  simp only [T0, fe] at h1 h2
  obtain ⟨l, hl⟩ : ∃ l : E × E → ℝ, l = fun z => ∫ x, lin m z x.1 ∂X := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : E × E → ℝ, u = fun z => ∫ x, lin m z x.1 ^ 2 ∂X := ⟨_, rfl⟩
  have l1 : ∀ z, ∫ x, lin m z x.1 ∂X = l z := fun z => by rw [hl]
  have u1 : ∀ z, ∫ x, lin m z x.1 ^ 2 ∂X = u z := fun z => by rw [hu]
  simp only [l1, u1] at h1 h2 ⊢
  rw [h1, h2]
  refine ⟨?_, |∑ b, p b * (r b z * l (T b z))|, abs_nonneg _, ?_, ?_⟩
  · have := wcs S.p0 (fun _ => 1) fun b => l (T b z)
    simp only [one_mul, one_pow, mul_one, S.p1] at this
    exact this
  · rw [sq_abs]
    refine (wcs S.p0 _ _).trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun b _ => mul_nonneg (S.p0 b) (sq_nonneg _)))
    unfold N; linarith [sq_nonneg ‖C' z‖]
  · have e : ∑ b, p b * (u (T b z) + 2 * r b z * l (T b z)) + N p r C' z - Γ z =
        ∑ b, p b * (u (T b z) - Γ (T b z)) + 2 * ∑ b, p b * (r b z * l (T b z)) := by
      have e1 : ∀ b, p b * (u (T b z) + 2 * r b z * l (T b z)) = p b * u (T b z) + 2 * (p b * (r b z * l (T b z))) := fun b =>
          by ring
      have e2 : Γ z = ∑ b, p b * Γ (T b z) + N p r C' z := hΓ z
      simp only [e1, mul_sub, sum_add_distrib, sum_sub_distrib, ← mul_sum]
      rw [e2]; ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
      exact sum_congr rfl fun b _ => by rw [abs_mul, abs_of_nonneg (S.p0 b)]
    · rw [abs_mul, abs_two]

/-- **Convergence of the second moments** to a solution `Γ` that is bounded by a multiple of `G`, from every start with finite
second moments. -/
theorem converge (S : Rec p st T r C' ψ m) {G Γ : E × E → ℝ} (cG : Continuous G) (sG : ∀ (t : ℝ) z, G (t • z) = t ^ 2 * G z)
    (G1 : ∀ z, z ≠ 0 → 0 < G z) (le1 : ∀ z, Op p T G z ≤ G z) (lt2 : ∀ z, z ≠ 0 → Op p T (Op p T G) z < G z)
    (hΓ : ∀ z, Γ z = Op p T Γ z + N p r C' z) {D₁ : ℝ} (Γ0 : ∀ z, 0 ≤ Γ z) (Γ1 : ∀ z, Γ z ≤ D₁ * G z) (D1 : 0 ≤ D₁)
    {X : Measure ((E × E) × E)} (hX : Fin3 m X) :
    ∃ A γ, 0 ≤ A ∧ 0 < γ ∧ γ < 1 ∧ ∀ k z, (∫ x, lin m z x.1 ∂law p st X k) ^ 2 ≤ (A * γ ^ k) ^ 2 * G z ∧
      |∫ x, lin m z x.1 ^ 2 ∂law p st X k - Γ z| ≤ A * γ ^ k * G z := by
  have G0 : ∀ z, 0 ≤ G z := fun z => by
    rcases eq_or_ne z 0 with rfl | hz
    · have := sG 0 0; rw [zero_smul, zero_pow two_ne_zero, zero_mul] at this; exact this.ge
    · exact (G1 z hz).le
  have fe : ∀ z (x : (E × E) × E), fn m z 0 x = lin m z x.1 := fun z x => by simp [fn]
  have := hX.1
  have mf : Measurable (Prod.fst : (E × E) × E → E × E) := measurable_fst
  have X2 : NoiseLimit.Fin2 m (X.map Prod.fst) := by
    refine ⟨(Measure.isProbabilityMeasure_map_iff mf.aemeasurable).mpr inferInstance, fun z => ?_⟩
    rw [memLp_map_measure_iff (lin_meas z).aestronglyMeasurable mf.aemeasurable]
    exact (hX.2 z 0).ae_eq (.of_forall fun x => fe z x)
  have us : ∀ z, ∫ x, lin m z x.1 ^ 2 ∂X = ∫ y, lin m z y ^ 2 ∂X.map Prod.fst := fun z =>
    (integral_map mf.aemeasurable ((lin_meas z).pow_const 2).aestronglyMeasurable).symm
  have ls : ∀ z, ∫ x, lin m z x.1 ∂X = ∫ y, lin m z y ∂X.map Prod.fst := fun z =>
    (integral_map mf.aemeasurable (lin_meas z).aestronglyMeasurable).symm
  obtain ⟨⟨D, D0, hD⟩, -⟩ := CostDecay.quad (F := fun z => ∫ x, lin m z x.1 ^ 2 ∂X) (G := G)
      (by simp only [us]; exact NoiseLimit.second_cont X2)
    (fun t z => by simp only [NoiseLimit.lin_smul, mul_pow, integral_const_mul]) cG sG G1
  obtain ⟨⟨D', D0', hD'⟩, -⟩ := CostDecay.quad (F := N p r C') (G := G) N_cont N_smul cG sG G1
  have u0 : ∀ z, ∫ x, lin m z x.1 ^ 2 ∂X ≤ D * G z := fun z => (le_abs_self _).trans (hD z)
  have n0 : ∀ z, N p r C' z ≤ D' * G z := fun z => (le_abs_self _).trans (hD' z)
  refine CostDecay.track (p := p) (T := T) (G := G) S.p0 cG sG G1 le1 lt2 (D := D + D' + D₁)
    (l := fun k z => ∫ x, lin m z x.1 ∂law p st X k) (e := fun k z => |∫ x, lin m z x.1 ^ 2 ∂law p st X k - Γ z|) (by linarith)
    (fun z => ?_) (fun z => ?_) (fun k z => ?_) fun k z => ?_
  · change (∫ x, lin m z x.1 ∂X) ^ 2 ≤ _
    have h1 := NoiseLimit.mean_sq_le X2 z
    rw [← us, ← ls] at h1
    have := G0 z
    nlinarith [u0 z, mul_nonneg D0' this, mul_nonneg D1 this]
  · change |∫ x, lin m z x.1 ^ 2 ∂X - Γ z| ≤ _
    have a := G0 z
    have b : 0 ≤ ∫ x, lin m z x.1 ^ 2 ∂X := integral_nonneg fun x => sq_nonneg _
    rw [abs_le]
    constructor <;> nlinarith [u0 z, Γ0 z, Γ1 z, mul_nonneg D0' a, mul_nonneg D1 a, mul_nonneg D0 a]
  · rw [law_succ]; exact (S.second_step hΓ (S.fin3_law hX k) z).1
  · rw [law_succ]
    obtain ⟨-, q, q0, q1, q2⟩ := S.second_step hΓ (S.fin3_law hX k) z
    refine ⟨q, q0, q1.trans (mul_le_mul_of_nonneg_right ?_ (CostDecay.Op_nonneg S.p0 (fun z => sq_nonneg _) z)), q2⟩
    have a := G0 z
    nlinarith [n0 z, mul_nonneg D0 a, mul_nonneg D1 a]

/-- **The variance of a sum along the recursion.** `z` turns the running sum along `w` into a sum of uncorrelated changes. `R`
is the stationary variance of one change. The linear function `y` of the last state may be added to the sum. -/
theorem cost_add (S : Rec p st T r C' ψ m) {G Γ : E × E → ℝ} (G0 : ∀ z, 0 ≤ G z) (Γ0 : ∀ z, 0 ≤ Γ z) {D₁ : ℝ}
    (Γ1 : ∀ z, Γ z ≤ D₁ * G z)
    {X : Measure ((E × E) × E)} (hX : Fin3 m X) {A γ : ℝ} (A0 : 0 ≤ A) (γ0 : 0 < γ) (γ1 : γ < 1)
    (hc : ∀ k z, (∫ x, lin m z x.1 ∂law p st X k) ^ 2 ≤ (A * γ ^ k) ^ 2 * G z ∧
      |∫ x, lin m z x.1 ^ 2 ∂law p st X k - Γ z| ≤ A * γ ^ k * G z) {z : E × E} {w : E} (hz : ∑ b, p b • T b z + ψ w = z) {R : ℝ}
    (hR : R = ∑ b, p b * Γ (T b z + ψ w - z) + N p r C' z) (y : E × E) :
    ∃ c, 0 ≤ c ∧ ∀ k : ℕ, |∫ x, fn m y w x ∂law p st X k| ≤ c ∧ |∫ x, fn m y w x ^ 2 ∂law p st X k - k * R| ≤ c * (√k + 1) := by
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = law p st X := ⟨_, rfl⟩
  have μs : ∀ k, μ (k + 1) = nxt p st (μ k) := fun k => by rw [hμ, law_succ]
  have f3 : ∀ k, Fin3 m (μ k) := fun k => by rw [hμ]; exact S.fin3_law hX k
  rw [← hμ] at hc ⊢
  obtain ⟨d, hd⟩ : ∃ d : B → E × E, d = fun b => T b z + ψ w - z := ⟨_, rfl⟩
  have mt : ∀ b, T b z + ψ w = z + d b := fun b => by rw [hd]; exact (add_sub_cancel z _).symm
  have fs : ∀ b x, fn m (z + d b) w x = fn m z w x + lin m (d b) x.1 := fun b x => by
    simp only [fn, lin, Prod.fst_add, Prod.snd_add, inner_add_left]; ring
  have Ld : ∀ k b, MemLp (fun x : (E × E) × E => lin m (d b) x.1) 2 (μ k) := fun k b =>
    ((f3 k).2 (d b) 0).ae_eq (.of_forall fun x => by simp [fn])
  -- the mean of the changes over the batches
  have dm : ∑ b, p b • d b = 0 := by
    have : ∀ b, p b • d b = p b • T b z + p b • (ψ w - z) := fun b => by rw [hd, ← smul_add]; congr 1; abel
    rw [sum_congr rfl fun b _ => this b, sum_add_distrib, ← sum_smul, S.p1, one_smul, ← add_sub_assoc, hz, sub_self]
  have d0 : ∀ x : (E × E) × E, ∑ b, p b * lin m (d b) x.1 = 0 := fun x => by
    have e : ∀ b, p b * lin m (d b) x.1 = ⟪(p b • d b).1, x.1.1 - m⟫ + ⟪(p b • d b).2, x.1.2⟫ := fun b => by
      simp only [lin, Prod.smul_fst, Prod.smul_snd, real_inner_smul_left]; ring
    rw [sum_congr rfl fun b _ => e b, sum_add_distrib, ← sum_inner, ← sum_inner, ← Prod.fst_sum, ← Prod.snd_sum, dm]; simp
  have hR' : R = ∑ b, p b * Γ (d b) + N p r C' z := by rw [hR, hd]
  -- one step of the second moment
  let M : ℕ → ℝ := fun k => ∫ x, fn m z w x ^ 2 ∂μ k
  have inc : ∀ k, M (k + 1) = M k + R + (∑ b, p b * (∫ x, lin m (d b) x.1 ^ 2 ∂μ k - Γ (d b)) +
      ∑ b, p b * (2 * r b z * ∫ x, lin m (d b) x.1 ∂μ k)) := fun k => by
    have := (f3 k).1
    have hF := (f3 k).2 z w
    have a := (S.moments (f3 k)).2.2 z w
    rw [← μs] at a
    simp only [mt, fs] at a
    have i1 : ∀ b, Integrable (fun x => fn m z w x * lin m (d b) x.1) (μ k) := fun b => hF.integrable_mul (Ld k b)
    have b1 : ∀ b, ∫ x, (fn m z w x + lin m (d b) x.1) ^ 2 ∂μ k = M k + 2 * ∫ x, fn m z w x * lin m (d b) x.1 ∂μ k +
        ∫ x, lin m (d b) x.1 ^ 2 ∂μ k := fun b => by
      have e : ∀ x : (E × E) × E, (fn m z w x + lin m (d b) x.1) ^ 2 = (fn m z w x ^ 2 + 2 * (fn m z w x * lin m (d b) x.1)) +
          lin m (d b) x.1 ^ 2 :=
        fun x => by ring
      have j1 : Integrable (fun x => fn m z w x ^ 2 + 2 * (fn m z w x * lin m (d b) x.1)) (μ k) :=
          hF.integrable_sq.add ((i1 b).const_mul _)
      simp only [e]
      rw [integral_add j1 (Ld k b).integrable_sq, integral_add hF.integrable_sq ((i1 b).const_mul _), integral_const_mul]
    have b2 : ∀ b, ∫ x, (fn m z w x + lin m (d b) x.1) ∂μ k = ∫ x, fn m z w x ∂μ k + ∫ x, lin m (d b) x.1 ∂μ k := fun b =>
      integral_add (hF.integrable one_le_two) ((Ld k b).integrable one_le_two)
    have b3 : ∑ b, p b * ∫ x, fn m z w x * lin m (d b) x.1 ∂μ k = 0 := by
      have e : ∀ b, p b * ∫ x, fn m z w x * lin m (d b) x.1 ∂μ k = ∫ x, p b * (fn m z w x * lin m (d b) x.1) ∂μ k := fun b =>
        (integral_const_mul _ _).symm
      rw [sum_congr rfl fun b _ => e b, ← integral_finsetSum _ fun b _ => (i1 b).const_mul _]
      have e2 : ∀ x, ∑ b, p b * (fn m z w x * lin m (d b) x.1) = 0 := fun x => by
        have : ∑ b, p b * (fn m z w x * lin m (d b) x.1) = fn m z w x * ∑ b, p b * lin m (d b) x.1 := by
          rw [mul_sum]; exact sum_congr rfl fun b _ => by ring
        rw [this, d0, mul_zero]
      simp only [e2, integral_zero]
    have b4 : ∑ b, p b * (2 * r b z * ∫ x, fn m z w x ∂μ k) = 0 := by
      have e : ∀ b, p b * (2 * r b z * ∫ x, fn m z w x ∂μ k) = (2 * ∫ x, fn m z w x ∂μ k) * (p b * r b z) := fun b => by ring
      rw [sum_congr rfl fun b _ => e b, ← mul_sum, S.r0, mul_zero]
    change ∫ x, fn m z w x ^ 2 ∂μ (k + 1) = _
    rw [a, hR']
    simp only [b1, b2]
    have e : ∀ b, p b * (M k + 2 * ∫ x, fn m z w x * lin m (d b) x.1 ∂μ k + ∫ x, lin m (d b) x.1 ^ 2 ∂μ k +
        2 * r b z * (∫ x, fn m z w x ∂μ k + ∫ x, lin m (d b) x.1 ∂μ k)) =
        p b * M k + 2 * (p b * ∫ x, fn m z w x * lin m (d b) x.1 ∂μ k) + p b * ∫ x, lin m (d b) x.1 ^ 2 ∂μ k +
          p b * (2 * r b z * ∫ x, fn m z w x ∂μ k) + p b * (2 * r b z * ∫ x, lin m (d b) x.1 ∂μ k) := fun b => by ring
    have e3 : ∑ b, p b * (∫ x, lin m (d b) x.1 ^ 2 ∂μ k - Γ (d b)) = ∑ b, p b * ∫ x, lin m (d b) x.1 ^ 2 ∂μ k - ∑ b, p b *
        Γ (d b) := by
      simp only [mul_sub, sum_sub_distrib]
    rw [e3, sum_congr rfl fun b _ => e b]
    simp only [sum_add_distrib]
    rw [← mul_sum, b3, b4, ← sum_mul, S.p1]; ring
  -- the mean
  have mean : ∀ k, ∫ x, fn m z w x ∂μ k = ∫ x, fn m z w x ∂μ 0 := fun k => by
    induction k with
    | zero => rfl
    | succ k ih =>
      have := (f3 k).1
      have hF := (f3 k).2 z w
      have a := (S.moments (f3 k)).2.1 z w
      rw [← μs] at a
      simp only [mt, fs] at a
      have b2 : ∀ b, p b * ∫ x, (fn m z w x + lin m (d b) x.1) ∂μ k = p b * ∫ x, fn m z w x ∂μ k + ∫ x, p b *
          lin m (d b) x.1 ∂μ k := fun b => by
        rw [integral_add (hF.integrable one_le_two) ((Ld k b).integrable one_le_two), integral_const_mul]; ring
      rw [a, sum_congr rfl fun b _ => b2 b, sum_add_distrib, ← sum_mul, S.p1, one_mul,
        ← integral_finsetSum _ fun b _ => ((Ld k b).integrable one_le_two).const_mul _]
      simp only [d0, integral_zero, add_zero]; exact ih
  -- the error of the second moment
  obtain ⟨Q₀, hQ₀⟩ : ∃ Q₀, Q₀ = ∑ b, p b * (A * G (d b) + 2 * |r b z| * (A * √(G (d b)))) := ⟨_, rfl⟩
  have Q00 : 0 ≤ Q₀ := by
    rw [hQ₀]
    exact sum_nonneg fun b _ => mul_nonneg (S.p0 b) (by have := G0 (d b); positivity)
  have lk : ∀ k z, |∫ x, lin m z x.1 ∂μ k| ≤ A * γ ^ k * √(G z) := fun k z => by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, sq_sqrt (G0 z)]; exact (hc k z).1
  have err : ∀ k, |M (k + 1) - M k - R| ≤ Q₀ * γ ^ k := fun k => by
    have e : M (k + 1) - M k - R = ∑ b, p b * ((∫ x, lin m (d b) x.1 ^ 2 ∂μ k - Γ (d b)) + 2 * r b z * ∫ x,
        lin m (d b) x.1 ∂μ k) := by
      rw [inc]; simp only [mul_add, sum_add_distrib]; ring
    rw [e, hQ₀, sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => ?_)
    rw [abs_mul, abs_of_nonneg (S.p0 b), mul_assoc (p b)]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (S.p0 b)
    have a1 := (hc k (d b)).2
    have a2 := lk k (d b)
    have a3 : |2 * r b z * ∫ x, lin m (d b) x.1 ∂μ k| ≤ 2 * |r b z| * (A * γ ^ k * √(G (d b))) := by
      rw [abs_mul, abs_mul, abs_two]
      exact mul_le_mul_of_nonneg_left a2 (by positivity)
    calc _ ≤ A * γ ^ k * G (d b) + 2 * |r b z| * (A * γ ^ k * √(G (d b))) := add_le_add a1 a3
      _ = _ := by ring
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = Q₀ / (1 - γ) := ⟨_, rfl⟩
  have g1 : 0 < 1 - γ := by linarith
  have Q0 : 0 ≤ Q := by rw [hQ]; positivity
  have tot : ∀ k : ℕ, |M k - M 0 - k * R| ≤ Q * (1 - γ ^ k) := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have e : M (k + 1) - M 0 - (k + 1 : ℕ) * R = (M (k + 1) - M k - R) + (M k - M 0 - k * R) := by push_cast; ring
      rw [e]
      have e2 : Q₀ * γ ^ k + Q * (1 - γ ^ k) = Q * (1 - γ ^ (k + 1)) := by rw [hQ, pow_succ]; field_simp; ring
      exact (abs_add_le _ _).trans ((add_le_add (err k) ih).trans e2.le)
  have M0 : ∀ k, 0 ≤ M k := fun k => integral_nonneg fun x => sq_nonneg _
  have R0 : 0 ≤ R := by rw [hR']; exact add_nonneg (sum_nonneg fun b _ => mul_nonneg (S.p0 b) (Γ0 _)) (N_nonneg S.p0 _)
  obtain ⟨e, he⟩ : ∃ e, e = y - z := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = Γ e + A * G e := ⟨_, rfl⟩
  have q0 : 0 ≤ q := by rw [hq]; exact add_nonneg (Γ0 e) (mul_nonneg A0 (G0 e))
  have γk : ∀ k : ℕ, γ ^ k ≤ 1 := fun k => pow_le_one₀ γ0.le γ1.le
  have uz : ∀ k, ∫ x, lin m e x.1 ^ 2 ∂μ k ≤ q := fun k => by
    have a := (abs_le.mp (hc k e).2).2
    have b : A * γ ^ k * G e ≤ A * G e := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right A0 (γk k)) (G0 e)
    rw [hq]; linarith
  have we : ∀ x : (E × E) × E, fn m y w x = fn m z w x + lin m e x.1 := fun x => by
    simp only [fn, lin, he, Prod.fst_sub, Prod.snd_sub, inner_sub_left]; ring
  have Le : ∀ k, MemLp (fun x : (E × E) × E => lin m e x.1) 2 (μ k) := fun k =>
      ((f3 k).2 e 0).ae_eq (.of_forall fun x => by simp [fn])
  refine ⟨|∫ x, fn m z w x ∂μ 0| + A * √(G e) + (M 0 + Q + q + 2 * (√(M 0 + Q) * √q) + 2 * (√R * √q)),
      by have := M0 0; positivity,
    fun k => ⟨?_, ?_⟩⟩
  · have := (f3 k).1
    have hF := (f3 k).2 z w
    simp only [we]
    rw [integral_add (hF.integrable one_le_two) ((Le k).integrable one_le_two), mean]
    have a := lk k e
    have b : A * γ ^ k * √(G e) ≤ A * √(G e) := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right A0 (γk k)) (sqrt_nonneg _)
    refine (abs_add_le _ _).trans ?_
    have : 0 ≤ M 0 + Q + q + 2 * (√(M 0 + Q) * √q) + 2 * (√R * √q) := by have := M0 0; positivity
    linarith
  · have := (f3 k).1
    have hF := (f3 k).2 z w
    have a := NoiseCost.l2 hF (Le k)
    simp only [← we] at a
    have t := tot k
    have gk : Q * (1 - γ ^ k) ≤ Q := mul_le_of_le_one_right Q0 (by have : 0 ≤ γ ^ k := by positivity
                                                                   linarith)
    have t1 := abs_le.mp (t.trans gk)
    have m0 := M0 0
    have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have r1 : √(M k) ≤ √(M 0 + Q) + √k * √R := by
      rw [← sqrt_mul k0]
      refine sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [add_sq, sq_sqrt (by positivity), sq_sqrt (by positivity)]
      have : 0 ≤ 2 * √(M 0 + Q) * √(k * R) := by positivity
      linarith [t1.2]
    have r2 := sqrt_le_sqrt (uz k)
    have r3 : √(M k) * √(∫ x, lin m e x.1 ^ 2 ∂μ k) ≤ (√(M 0 + Q) + √k * √R) * √q := mul_le_mul r1 r2 (sqrt_nonneg _)
        (by positivity)
    have r4 : |∫ x, fn m y w x ^ 2 ∂μ k - M k| ≤ q + 2 * ((√(M 0 + Q) + √k * √R) * √q) :=
        a.trans (add_le_add (uz k) (by linarith))
    have r5 : |∫ x, fn m y w x ^ 2 ∂μ k - k * R| ≤ |∫ x, fn m y w x ^ 2 ∂μ k - M k| + |M k - k * R| := abs_sub_le _ _ _
    have r6 : |M k - k * R| ≤ M 0 + Q := abs_le.mpr ⟨by linarith [t1.1], by linarith [t1.2]⟩
    have s0 := sqrt_nonneg (k : ℝ)
    obtain ⟨c1, hc1⟩ : ∃ c1, c1 = |∫ x, fn m z w x ∂μ 0| + A * √(G e) := ⟨_, rfl⟩
    obtain ⟨c2, hc2⟩ : ∃ c2, c2 = M 0 + Q + q + 2 * (√(M 0 + Q) * √q) := ⟨_, rfl⟩
    obtain ⟨c3, hc3⟩ : ∃ c3, c3 = 2 * (√R * √q) := ⟨_, rfl⟩
    have c1' : 0 ≤ c1 := by rw [hc1]; positivity
    have c2' : 0 ≤ c2 := by rw [hc2]; positivity
    have c3' : 0 ≤ c3 := by rw [hc3]; positivity
    rw [← hc1, ← hc2, ← hc3]
    have r7 : |∫ x, fn m y w x ^ 2 ∂μ k - k * R| ≤ c2 + √k * c3 := by
      refine r5.trans ((add_le_add r4 r6).trans (le_of_eq ?_))
      rw [hc2, hc3]; ring
    nlinarith [mul_nonneg c1' s0, mul_nonneg c2' s0]

/-- The same for the running sum alone. -/
theorem cost (S : Rec p st T r C' ψ m) {G Γ : E × E → ℝ} (G0 : ∀ z, 0 ≤ G z) (Γ0 : ∀ z, 0 ≤ Γ z) {D₁ : ℝ}
    (Γ1 : ∀ z, Γ z ≤ D₁ * G z)
    {X : Measure ((E × E) × E)} (hX : Fin3 m X) {A γ : ℝ} (A0 : 0 ≤ A) (γ0 : 0 < γ) (γ1 : γ < 1)
    (hc : ∀ k z, (∫ x, lin m z x.1 ∂law p st X k) ^ 2 ≤ (A * γ ^ k) ^ 2 * G z ∧
      |∫ x, lin m z x.1 ^ 2 ∂law p st X k - Γ z| ≤ A * γ ^ k * G z) {z : E × E} {w : E} (hz : ∑ b, p b • T b z + ψ w = z) {R : ℝ}
    (hR : R = ∑ b, p b * Γ (T b z + ψ w - z) + N p r C' z) :
    ∃ c, 0 ≤ c ∧ ∀ k : ℕ, |∫ x, ⟪w, x.2⟫ ∂law p st X k| ≤ c ∧ |∫ x, ⟪w, x.2⟫ ^ 2 ∂law p st X k - k * R| ≤ c * (√k + 1) := by
  have e : ∀ x : (E × E) × E, fn m 0 w x = ⟪w, x.2⟫ := fun x => by simp [fn, lin]
  simpa only [e] using S.cost_add G0 Γ0 Γ1 hX A0 γ0 γ1 hc hz hR 0

end Rec

/-! ### Another sum for the same states -/

/-- If the maps `st'` and `st` are related by a change `Φ` of the running sum, so are the laws of the runs. -/
theorem law_map {st' : B → ((E × E) × E) × E → (E × E) × E} (ms : ∀ b, Measurable (st b)) (ms' : ∀ b, Measurable (st' b))
    {Φ : (E × E) × E → (E × E) × E}
    (mΦ : Measurable Φ) (h : ∀ b x ξ, st' b (Φ x, ξ) = Φ (st b (x, ξ))) (X : Measure ((E × E) × E)) [IsProbabilityMeasure X]
        (p1 : ∑ b, p b = 1)
    (p0 : ∀ b, 0 ≤ p b) (k : ℕ) : law p st' (X.map Φ) k = (law p st X k).map Φ := by
  have step : ∀ Y : Measure ((E × E) × E), IsProbabilityMeasure Y → nxt p st' (Y.map Φ) = (nxt p st Y).map Φ ∧
      IsProbabilityMeasure (nxt p st Y) := fun Y hY => by
    refine ⟨?_, ⟨?_⟩⟩
    · rw [nxt, nxt, Measure.map_finset_sum mΦ.aemeasurable]
      refine sum_congr rfl fun b _ => ?_
      have a := Measure.map_prod_map Y (stdGaussian E) (f := Φ) (g := id) mΦ measurable_id
      rw [Measure.map_id] at a
      have mP : Measurable (Prod.map Φ (id : E → E)) := mΦ.prodMap measurable_id
      rw [Measure.map_smul, Measure.map_map mΦ (ms b), a, Measure.map_map (ms' b) mP]
      · congr 2; funext x; exact h b x.1 x.2
      · exact mΦ.aemeasurable
    · have fin : ∀ b, IsProbabilityMeasure ((Y.prod (stdGaussian E)).map (st b)) := fun b =>
        (Measure.isProbabilityMeasure_map_iff (ms b).aemeasurable).mpr inferInstance
      simp only [nxt, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_sum_of_nonneg fun b _ => p0 b, p1, ENNReal.ofReal_one]
  have all : law p st' (X.map Φ) k = (law p st X k).map Φ ∧ IsProbabilityMeasure (law p st X k) := by
    induction k with
    | zero => exact ⟨rfl, ‹IsProbabilityMeasure X›⟩
    | succ k ih => rw [law_succ, law_succ, ih.1]; exact step _ ih.2
  exact all.1

/-- From the sum of `k` points to the average, in units of the cost. `B` is the number of datum-gradients per step and `V` the
variance of the target. -/
theorem to_average {Y r V B C' : ℝ} (V0 : 0 < V) (B0 : 0 ≤ B) (C0 : 0 ≤ C') {k : ℕ} (hk : 0 < k)
    (hY : |Y - k * r| ≤ C' * (√k + 1)) :
    |(k * B) * ((k : ℝ)⁻¹ ^ 2 * Y) / V - B * r / V| ≤ 2 * B * C' / V / √k := by
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  have s0 : 0 < √(k:ℝ) := Real.sqrt_pos.mpr k0
  have s1 : 1 ≤ √(k:ℝ) := by rw [Real.one_le_sqrt]; exact_mod_cast hk
  have ss : √(k:ℝ) * √k = k := Real.mul_self_sqrt k0.le
  have e1 : (k * B) * ((k : ℝ)⁻¹ ^ 2 * Y) / V - B * r / V = B / (k * V) * (Y - k * r) := by field_simp
  have f0 : 0 ≤ B / (k * V) := by positivity
  rw [e1, abs_mul, abs_of_nonneg f0]
  calc _ ≤ B / (k * V) * (C' * (2 * √k)) := by
        refine mul_le_mul_of_nonneg_left (hY.trans (mul_le_mul_of_nonneg_left (by linarith) C0)) f0
    _ = B / (√k * √k * V) * (C' * (2 * √k)) := by rw [ss]
    _ = _ := by field_simp

end RTS.CostLinear
