import RTS.Optimality.FrictionMatrix.FrictionMatrixDefs
import RTS.Bias.ShortTrajectories.ShortLengthsFromOne

/-!
# Integrals over the noise of one step (paper: `lem:friction-matrix`)

* `bs`, `co`: the coordinates of the state `(x, v)`, first the positions and then the velocities.
* `Lg`: functions of the state and the noise that grow more slowly than every Gaussian. They form an algebra, they are integrable in the noise,
  and their integrals grow slowly in the state.
* `diff`: the derivative passes under the integral if all directional derivatives are in the class.
* `mom`: the moments of `(√h |ζ| + x)² exp (C (√h |ζ| + x))`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.FricLight

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-! ### Coordinates of the state -/

/-- The index of a coordinate of the state: a position or a velocity. -/
abbrev Cd (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Type :=
  Fin (Module.finrank ℝ E) ⊕ Fin (Module.finrank ℝ E)

/-- The directions of the coordinates. -/
noncomputable def bs : Cd E → E × E
  | .inl a => (stdOrthonormalBasis ℝ E a, 0)
  | .inr a => (0, stdOrthonormalBasis ℝ E a)

/-- The coordinates. -/
noncomputable def co : Cd E → (E × E) →L[ℝ] ℝ
  | .inl a => (innerSL ℝ (stdOrthonormalBasis ℝ E a)).comp (ContinuousLinearMap.fst ℝ E E)
  | .inr a => (innerSL ℝ (stdOrthonormalBasis ℝ E a)).comp (ContinuousLinearMap.snd ℝ E E)

theorem sum_bs (w : E × E) : ∑ κ, co κ w • bs κ = w := by
  have h := fun x : E => (stdOrthonormalBasis ℝ E).sum_repr' x
  rw [Fintype.sum_sum_type]
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_add, Prod.fst_sum, Prod.fst_sum]
    simpa [bs, co] using h w.1
  · rw [Prod.snd_add, Prod.snd_sum, Prod.snd_sum]
    simpa [bs, co] using h w.2

theorem co_le (κ : Cd E) (w : E × E) : |co κ w| ≤ ‖w‖ := by
  have h := fun (a : Fin (Module.finrank ℝ E)) (x : E) =>
    (abs_real_inner_le_norm (stdOrthonormalBasis ℝ E a) x).trans (by rw [(stdOrthonormalBasis ℝ E).norm_eq_one, one_mul])
  rcases κ with a | a
  · exact (h a w.1).trans (norm_fst_le w)
  · exact (h a w.2).trans (norm_snd_le w)

/-- A linear function through its values in the coordinate directions. -/
theorem clm_eq (L : (E × E) →L[ℝ] ℝ) (w : E × E) : L w = ∑ κ, co κ w * L (bs κ) := by
  conv_lhs => rw [← sum_bs w]
  rw [_root_.map_sum]
  simp only [map_smul, smul_eq_mul]

theorem clm_le (L : (E × E) →L[ℝ] ℝ) : ‖L‖ ≤ ∑ κ, |L (bs κ)| := by
  refine L.opNorm_le_bound (sum_nonneg fun _ _ => abs_nonneg _) fun w => ?_
  rw [clm_eq L w, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun κ _ => ?_)
  rw [Real.norm_eq_abs, abs_mul, mul_comm]
  gcongr
  exact co_le κ w

/-! ### Functions of slow growth -/

/-- Functions of the state and the noise that grow more slowly than every Gaussian. -/
def Lg (G : E × E → F → ℝ) : Prop :=
  (∀ z, Continuous (G z)) ∧ ∀ ε : ℝ, 0 < ε → ∃ C, 0 ≤ C ∧ ∀ z ζ, |G z ζ| ≤ C * exp (ε * (‖z‖ ^ 2 + ‖ζ‖ ^ 2))

namespace Lg

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem const (c : ℝ) : Lg fun (_ : E × E) (_ : F) => c :=
  ⟨fun _ => continuous_const, fun ε hε => ⟨|c|, abs_nonneg _, fun z ζ =>
    le_mul_of_one_le_right (abs_nonneg _) (one_le_exp (by positivity))⟩⟩

theorem add {G H : E × E → F → ℝ} (hG : Lg G) (hH : Lg H) : Lg fun z ζ => G z ζ + H z ζ :=
  ⟨fun z => (hG.1 z).add (hH.1 z), fun ε hε => by
    obtain ⟨A, A0, hA⟩ := hG.2 ε hε
    obtain ⟨B, B0, hB⟩ := hH.2 ε hε
    exact ⟨A + B, by positivity, fun z ζ => (abs_add_le _ _).trans (by linarith [hA z ζ, hB z ζ])⟩⟩

theorem mul {G H : E × E → F → ℝ} (hG : Lg G) (hH : Lg H) : Lg fun z ζ => G z ζ * H z ζ :=
  ⟨fun z => (hG.1 z).mul (hH.1 z), fun ε hε => by
    obtain ⟨A, A0, hA⟩ := hG.2 (ε / 2) (by linarith)
    obtain ⟨B, B0, hB⟩ := hH.2 (ε / 2) (by linarith)
    refine ⟨A * B, by positivity, fun z ζ => ?_⟩
    rw [abs_mul]
    calc _ ≤ A * exp (ε / 2 * (‖z‖ ^ 2 + ‖ζ‖ ^ 2)) * (B * exp (ε / 2 * (‖z‖ ^ 2 + ‖ζ‖ ^ 2))) := by
          gcongr
          · exact hA z ζ
          · exact hB z ζ
      _ = A * B * (exp (ε / 2 * (‖z‖ ^ 2 + ‖ζ‖ ^ 2)) * exp (ε / 2 * (‖z‖ ^ 2 + ‖ζ‖ ^ 2))) := by ring
      _ = _ := by rw [← exp_add]; congr 2; ring⟩

theorem sum {ι : Type*} (u : Finset ι) {G : ι → E × E → F → ℝ} (hG : ∀ i ∈ u, Lg (G i)) : Lg fun z ζ => ∑ i ∈ u, G i z ζ := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using Lg.const (E := E) (F := F) 0
  | insert a u ha ih =>
    simp only [sum_insert ha]
    exact (hG a (mem_insert_self a u)).add (ih fun i hi => hG i (mem_insert_of_mem hi))

/-- Exponential growth is slow. -/
theorem of_exp {G : E × E → F → ℝ} (hc : ∀ z, Continuous (G z)) {C : ℝ} (C0 : 0 ≤ C)
    (h : ∀ z ζ, |G z ζ| ≤ C * exp (C * (1 + ‖z‖ + ‖ζ‖))) : Lg G :=
  ⟨hc, fun ε hε => ⟨C * exp (C + C ^ 2 / (2 * ε)), by positivity, fun z ζ => (h z ζ).trans (by
    rw [mul_assoc, ← exp_add]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) C0
    have q : ∀ a : ℝ, C * a ≤ ε * a ^ 2 + C ^ 2 / (4 * ε) := fun a => by
      have : ε * a ^ 2 + C ^ 2 / (4 * ε) - C * a = ε * (a - C / (2 * ε)) ^ 2 := by field_simp; ring
      have : 0 ≤ ε * (a - C / (2 * ε)) ^ 2 := by positivity
      linarith
    have e : C ^ 2 / (2 * ε) = C ^ 2 / (4 * ε) + C ^ 2 / (4 * ε) := by field_simp; ring
    rw [e]
    linarith [q ‖z‖, q ‖ζ‖])⟩⟩

variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

theorem int {G : E × E → F → ℝ} (hG : Lg G) (z : E × E) : Integrable (G z) (stdGaussian F) := by
  obtain ⟨C, C0, hC⟩ := hG.2 (1 / 4) (by norm_num)
  refine ((ChainGenerator.exp_sq_int (E := F)).const_mul (C * exp (1 / 4 * ‖z‖ ^ 2))).mono' (hG.1 z).aestronglyMeasurable
    (.of_forall fun ζ => (hC z ζ).trans (le_of_eq ?_))
  rw [mul_assoc, ← exp_add]; congr 2; ring

theorem memLp {G : E × E → F → ℝ} (hG : Lg G) (z : E × E) : MemLp (G z) 2 (stdGaussian F) := by
  refine (memLp_two_iff_integrable_sq (hG.1 z).aestronglyMeasurable).mpr ?_
  simpa only [pow_two] using (hG.mul hG).int z

/-- The integral over the noise grows slowly in the state. -/
theorem bound {G : E × E → F → ℝ} (hG : Lg G) {ε : ℝ} (hε : 0 < ε) :
    ∃ C, 0 ≤ C ∧ ∀ z, |∫ ζ, G z ζ ∂stdGaussian F| ≤ C * exp (ε * ‖z‖ ^ 2) := by
  obtain ⟨C, C0, hC⟩ := hG.2 (min ε (1 / 4)) (by positivity)
  have I := ChainGenerator.exp_sq_int (E := F)
  refine ⟨C * ∫ ζ : F, exp (1 / 4 * ‖ζ‖ ^ 2) ∂stdGaussian F, mul_nonneg C0 (integral_nonneg fun _ => (exp_pos _).le), fun z => ?_⟩
  refine (abs_integral_le_integral_abs).trans ?_
  calc _ ≤ ∫ ζ : F, C * exp (ε * ‖z‖ ^ 2) * exp (1 / 4 * ‖ζ‖ ^ 2) ∂stdGaussian F := by
        refine integral_mono (hG.int z).abs (I.const_mul _) fun ζ => (hC z ζ).trans ?_
        rw [mul_assoc, ← exp_add, mul_add]
        gcongr
        · exact min_le_left _ _
        · exact min_le_right _ _
    _ = _ := by rw [integral_const_mul]; ring

end Lg

variable [MeasurableSpace F] [BorelSpace F]

set_option maxHeartbeats 1000000 in
/-- **The derivative passes under the integral.** -/
theorem diff {G : E × E → F → ℝ} (hG : Lg G) (d : ∀ ζ, Differentiable ℝ fun z => G z ζ)
    (hd : ∀ e, Lg fun z ζ => fderiv ℝ (fun z => G z ζ) z e) :
    Differentiable ℝ (fun z => ∫ ζ, G z ζ ∂stdGaussian F) ∧
      ∀ z e, fderiv ℝ (fun z => ∫ ζ, G z ζ ∂stdGaussian F) z e = ∫ ζ, fderiv ℝ (fun z => G z ζ) z e ∂stdGaussian F := by
  choose C C0 hC using fun κ : Cd E => (hd (bs κ)).2 (1 / 4) (by norm_num)
  have ms : ∀ z, StronglyMeasurable fun ζ => fderiv ℝ (fun z => G z ζ) z := fun z =>
    SmoothTools.stronglyMeasurable_fderiv (fun w => (hG.1 w).stronglyMeasurable) d z
  let bd : E × E → F → ℝ := fun z ζ => (∑ κ, C κ) * exp (1 / 4 * (‖z‖ + 1) ^ 2) * exp (1 / 4 * ‖ζ‖ ^ 2)
  have ib : ∀ z, Integrable (bd z) (stdGaussian F) := fun z => (ChainGenerator.exp_sq_int (E := F)).const_mul _
  have hb : ∀ z ζ, ∀ w ∈ Metric.ball z 1, ‖fderiv ℝ (fun z => G z ζ) w‖ ≤ bd z ζ := fun z ζ w hw => by
    refine (clm_le _).trans ?_
    simp only [bd]
    rw [mul_assoc, sum_mul]
    refine sum_le_sum fun κ _ => (hC κ w ζ).trans ?_
    have hn : ‖w‖ ≤ ‖z‖ + 1 := by
      have := norm_sub_norm_le w z
      have := (mem_ball_iff_norm.mp hw).le
      linarith
    rw [← exp_add, mul_add]
    have := C0 κ
    gcongr
  have H : ∀ z, HasFDerivAt (fun z => ∫ ζ, G z ζ ∂stdGaussian F) (∫ ζ, fderiv ℝ (fun z => G z ζ) z ∂stdGaussian F) z := fun z =>
    hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds z one_pos)
      (.of_forall fun w => (hG.1 w).aestronglyMeasurable) (hG.int z) (ms z).aestronglyMeasurable (.of_forall fun ζ => hb z ζ) (ib z)
      (.of_forall fun ζ w _ => (d ζ w).hasFDerivAt)
  refine ⟨fun z => (H z).differentiableAt, fun z e => ?_⟩
  rw [(H z).fderiv]
  exact ContinuousLinearMap.integral_apply (Integrable.mono' (ib z) (ms z).aestronglyMeasurable
    (.of_forall fun ζ => hb z ζ z (Metric.mem_ball_self one_pos))) e

/-- **Moments of the noise.** -/
theorem mom {C : ℝ} (hC : 0 ≤ C) : ∃ D, 0 ≤ D ∧ ∀ h x : ℝ, 0 ≤ h → h ≤ 1 → 0 ≤ x →
    Integrable (fun ζ : F => (√h * ‖ζ‖ + x) ^ 2 * exp (C * (√h * ‖ζ‖ + x))) (stdGaussian F) ∧
      ∫ ζ : F, (√h * ‖ζ‖ + x) ^ 2 * exp (C * (√h * ‖ζ‖ + x)) ∂stdGaussian F ≤ D * (h + x ^ 2) * exp (C * x) := by
  have I := ChainGenerator.exp_sq_int (E := F)
  obtain ⟨J, hJ⟩ : ∃ J, J = ∫ ζ : F, exp (1 / 4 * ‖ζ‖ ^ 2) ∂stdGaussian F := ⟨_, rfl⟩
  have J0 : 0 ≤ J := hJ ▸ integral_nonneg fun _ => (exp_pos _).le
  -- the noise part is at most a constant times `exp (|ζ|² / 4)`
  obtain ⟨K, K0, p⟩ : ∃ K, 0 ≤ K ∧ ∀ t : ℝ, 0 ≤ t → (1 + t ^ 2) * exp (C * t) ≤ K * exp (1 / 4 * t ^ 2) := by
    refine ⟨8 * exp (2 * C ^ 2), by positivity, fun t ht => ?_⟩
    have h1 : 1 + t ^ 2 ≤ 8 * exp (1 / 8 * t ^ 2) := by nlinarith [add_one_le_exp (1 / 8 * t ^ 2), sq_nonneg t]
    have h2 : exp (C * t) ≤ exp (2 * C ^ 2 + 1 / 8 * t ^ 2) := exp_le_exp.mpr (by nlinarith [sq_nonneg (t - 4 * C)])
    calc _ ≤ 8 * exp (1 / 8 * t ^ 2) * exp (2 * C ^ 2 + 1 / 8 * t ^ 2) := by gcongr
      _ = 8 * (exp (1 / 8 * t ^ 2) * exp (2 * C ^ 2 + 1 / 8 * t ^ 2)) := by ring
      _ = 8 * (exp (2 * C ^ 2) * exp (1 / 4 * t ^ 2)) := by rw [← exp_add, ← exp_add]; congr 2; ring
      _ = _ := by ring
  refine ⟨2 * K * J, by positivity, fun h x h0 h1 x0 => ?_⟩
  have s1 : √h ≤ 1 := sqrt_le_one.mpr h1
  have s0 := sqrt_nonneg h
  have pt : ∀ ζ : F, (√h * ‖ζ‖ + x) ^ 2 * exp (C * (√h * ‖ζ‖ + x)) ≤
      2 * K * (h + x ^ 2) * exp (C * x) * exp (1 / 4 * ‖ζ‖ ^ 2) := fun ζ => by
    have n0 := norm_nonneg ζ
    have a1 : (√h * ‖ζ‖ + x) ^ 2 ≤ 2 * (h + x ^ 2) * (1 + ‖ζ‖ ^ 2) := by
      have e : (√h * ‖ζ‖) ^ 2 = h * ‖ζ‖ ^ 2 := by rw [mul_pow, sq_sqrt h0]
      have : 0 ≤ x ^ 2 * ‖ζ‖ ^ 2 := by positivity
      nlinarith [sq_nonneg (√h * ‖ζ‖ - x)]
    have a2 : exp (C * (√h * ‖ζ‖ + x)) ≤ exp (C * x) * exp (C * ‖ζ‖) := by
      rw [← exp_add]
      refine exp_le_exp.mpr ?_
      have : C * (√h * ‖ζ‖) ≤ C * (1 * ‖ζ‖) := by gcongr
      linarith
    have a3 := mul_le_mul_of_nonneg_left (p _ n0) (by positivity : 0 ≤ 2 * (h + x ^ 2) * exp (C * x))
    calc _ ≤ 2 * (h + x ^ 2) * (1 + ‖ζ‖ ^ 2) * (exp (C * x) * exp (C * ‖ζ‖)) := by gcongr
      _ = 2 * (h + x ^ 2) * exp (C * x) * ((1 + ‖ζ‖ ^ 2) * exp (C * ‖ζ‖)) := by ring
      _ ≤ _ := a3
      _ = _ := by ring
  have i : Integrable (fun ζ : F => (√h * ‖ζ‖ + x) ^ 2 * exp (C * (√h * ‖ζ‖ + x))) (stdGaussian F) :=
    (I.const_mul (2 * K * (h + x ^ 2) * exp (C * x))).mono' (by fun_prop) (.of_forall fun ζ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact pt ζ)
  refine ⟨i, ?_⟩
  calc _ ≤ ∫ ζ : F, 2 * K * (h + x ^ 2) * exp (C * x) * exp (1 / 4 * ‖ζ‖ ^ 2) ∂stdGaussian F :=
        integral_mono i (I.const_mul _) pt
    _ = _ := by rw [integral_const_mul, ← hJ]; ring

end RTS.FricLight
