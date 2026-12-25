import RTS.Directional.OtherKicks.BatchErrorProducts

/-!
# The spread of the single estimate, for errors with any law

Paper: `lem:s-spread` in section `sec:s-halves` of the online appendix of the mini-batch paper, and `eq:trace` of the paper.

The errors of the `n = |J| ≥ 2` data of a batch are independent with a common law `ν` that has mean zero, the covariance `C` and finite fourth
moments (`Errors ν C`). The estimate `Ẑ` is `OtherKicks.Zhat`, and `Z = (h² / n) C`.

* `Errors.unbiased`: **`E Ẑ = Z`**.
* `Errors.spread`: **the formula `eq:s-spread` for `E |(Ẑ - Z) e|²`**.
* `normal_square`: **`E Ẑ² - Z² = (Z² + Z tr Z) / (n - 1)` for normal errors**.
* `uniform_errors`, `uniform_spread`: the uniform law on `[-1, 1]`, which has infinitely many values and is not normal.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace RTS.SpreadAnyErrors

open OtherKicks
open ConstFrictionMoments (HI)
open MidpointOrder (Gs)
open OneDatum (tr tr_smul)

section law

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {J : Type*} [Fintype J] [DecidableEq J] [MeasurableSpace E]
  [FiniteDimensional ℝ E] [BorelSpace E] {ν : Measure E} {C : E →L[ℝ] E}

namespace Errors

/-! ### The statements of the lemma -/

/-- **The estimate has the mean `Z = (h² / n) C`.** -/
theorem unbiased (hν : Errors ν C) (hn : 2 ≤ Fintype.card J) (h : ℝ) :
    Integrable (fun ε : J → E => Zhat h ε) (batch J ν) ∧ ∫ ε : J → E, Zhat h ε ∂batch J ν = (h ^ 2 / Fintype.card J : ℝ) • C := by
  have := hν.prob
  have i : Integrable (fun ε : J → E => Zhat h ε) (batch J ν) :=
    (integrable_norm_iff (Zhat_continuous h).aestronglyMeasurable).mp (Zhat_norm_integrable hν.third h)
  refine ⟨i, ContinuousLinearMap.ext fun e => ?_⟩
  rw [ContinuousLinearMap.integral_apply i]
  have p : ∀ i j : J, Integrable (fun ε : J → E => ⟪ε j, e⟫ • ε i) (batch J ν) := fun i j => (hν.memLp_product e i j).integrable (by norm_num)
  have y : ∀ j : J, Integrable (fun ε : J → E => Y (C e) e (ε j)) (batch J ν) ∧ ∫ ε : J → E, Y (C e) e (ε j) ∂batch J ν = 0 := fun j =>
    ⟨batch_integrable (hν.Y_mean e).1 j, (batch_integral (hν.Y_mean e).1.aestronglyMeasurable j).trans (hν.Y_mean e).2⟩
  have w : ∀ i j : J, Integrable (fun ε : J → E => if i = j then 0 else ⟪ε j, e⟫ • ε i) (batch J ν) ∧
      ∫ ε : J → E, (if i = j then 0 else ⟪ε j, e⟫ • ε i) ∂batch J ν = 0 := fun i j => by
    by_cases ij : i = j
    · simp [ij]
    · simp only [ij, ite_false]
      refine ⟨p i j, integral_zero i (p i j) fun ε => ?_⟩
      simp only [Function.update_self, Function.update_of_ne (Ne.symm ij)]
      rw [integral_smul, hν.mean, smul_zero]
  have iY : Integrable (fun ε : J → E => ∑ j, Y (C e) e (ε j)) (batch J ν) := integrable_finsetSum _ fun j _ => (y j).1
  have iW : Integrable (fun ε : J → E => W e ε) (batch J ν) := integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (w i j).1
  have vY : ∫ ε : J → E, ∑ j, Y (C e) e (ε j) ∂batch J ν = 0 := by
    rw [integral_finsetSum _ fun j _ => (y j).1]; exact sum_eq_zero fun j _ => (y j).2
  have vW : ∫ ε : J → E, W e ε ∂batch J ν = 0 := by
    simp only [W]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (w i j).1]
    refine sum_eq_zero fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => (w i j).1]; exact sum_eq_zero fun j _ => (w i j).2
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = h ^ 2 / Fintype.card J ^ 2 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = h ^ 2 / (Fintype.card J ^ 2 * (Fintype.card J - 1)) := ⟨_, rfl⟩
  have s : ∀ ε : J → E, Zhat h ε e = (h ^ 2 / Fintype.card J : ℝ) • C e + (a • ∑ j, Y (C e) e (ε j) - b • W e ε) := fun ε => by
    rw [ha, hb, ← split hn h ε e (C e)]; abel
  have iY' : Integrable (fun ε : J → E => a • ∑ j, Y (C e) e (ε j)) (batch J ν) := iY.smul a
  have iW' : Integrable (fun ε : J → E => b • W e ε) (batch J ν) := iW.smul b
  have d0 : ∫ ε : J → E, (a • ∑ j, Y (C e) e (ε j) - b • W e ε) ∂batch J ν = 0 := by
    rw [integral_sub iY' iW', integral_smul, integral_smul, vY, vW, smul_zero, smul_zero, sub_zero]
  have iD : Integrable (fun ε : J → E => a • ∑ j, Y (C e) e (ε j) - b • W e ε) (batch J ν) := iY'.sub iW'
  simp only [s]
  rw [integral_add (integrable_const _) iD, d0, integral_const]
  simp

/-- **The spread of one estimate** (`eq:s-spread`): with `n = |J|`,
`E |(Ẑ - Z) e|² = (h⁴ / n³) (E[|ε|² (ε · e)²] - |C e|² + (tr C (e · C e) + |C e|²) / (n - 1))`. -/
theorem spread (hν : Errors ν C) (hn : 2 ≤ Fintype.card J) (h : ℝ) (e : E) :
    HI (batch J ν) (fun ε => ‖(Zhat h ε - (h ^ 2 / Fintype.card J : ℝ) • C) e‖ ^ 2)
      (h ^ 4 / Fintype.card J ^ 3 * (∫ x, ‖x‖ ^ 2 * ⟪x, e⟫ ^ 2 ∂ν - ‖C e‖ ^ 2 +
        (tr C * ⟪e, C e⟫ + ‖C e‖ ^ 2) / (Fintype.card J - 1))) := by
  have N2 : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hn
  have n0 : (Fintype.card J : ℝ) ≠ 0 := by linarith
  have n1 : (Fintype.card J : ℝ) - 1 ≠ 0 := by linarith
  refine ((((hν.squares e).mul ((h ^ 2 / Fintype.card J ^ 2) ^ 2)).sub ((hν.cross e).mul
    (2 * (h ^ 2 / Fintype.card J ^ 2) * (h ^ 2 / (Fintype.card J ^ 2 * (Fintype.card J - 1)))))).add
      ((hν.pairs e).mul ((h ^ 2 / (Fintype.card J ^ 2 * (Fintype.card J - 1))) ^ 2))).congr (fun ε => ?_) ?_
  · rw [_root_.sub_apply, _root_.smul_apply, split hn, norm_sub_sq_real, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
      sq_abs, real_inner_smul_left, real_inner_smul_right]
    ring
  · rw [real_inner_comm e (C e)]
    generalize ∫ x, ‖x‖ ^ 2 * ⟪x, e⟫ ^ 2 ∂ν = q
    field_simp
    ring

/-- The mean of `|Ẑ e|²` is `|Z e|²` plus the spread. -/
theorem second_moment (hν : Errors ν C) (hn : 2 ≤ Fintype.card J) (h : ℝ) (e : E) :
    HI (batch J ν) (fun ε => ‖Zhat h ε e‖ ^ 2) (‖(h ^ 2 / Fintype.card J : ℝ) • C e‖ ^ 2 +
      h ^ 4 / Fintype.card J ^ 3 * (∫ x, ‖x‖ ^ 2 * ⟪x, e⟫ ^ 2 ∂ν - ‖C e‖ ^ 2 +
        (tr C * ⟪e, C e⟫ + ‖C e‖ ^ 2) / (Fintype.card J - 1))) := by
  have := hν.prob
  obtain ⟨i, v⟩ := hν.unbiased hn h
  have ie : Integrable (fun ε : J → E => Zhat h ε e) (batch J ν) := (ContinuousLinearMap.apply ℝ E e).integrable_comp i
  have ve : ∫ ε : J → E, Zhat h ε e ∂batch J ν = (h ^ 2 / Fintype.card J : ℝ) • C e := by
    rw [← ContinuousLinearMap.integral_apply i, v]; rfl
  have m : HI (batch J ν) (fun ε => ⟪(h ^ 2 / Fintype.card J : ℝ) • C e, Zhat h ε e⟫) (‖(h ^ 2 / Fintype.card J : ℝ) • C e‖ ^ 2) :=
    ⟨ie.const_inner _, by rw [integral_inner ie, ve, real_inner_self_eq_norm_sq]⟩
  have c : HI (batch J ν) (fun _ => ‖(h ^ 2 / Fintype.card J : ℝ) • C e‖ ^ 2) (‖(h ^ 2 / Fintype.card J : ℝ) • C e‖ ^ 2) :=
    ⟨integrable_const _, by simp⟩
  refine (((hν.spread hn h e).add (m.mul 2)).sub c).congr (fun ε => ?_) (by ring)
  rw [_root_.sub_apply, _root_.smul_apply, norm_sub_sq_real, real_inner_comm (Zhat h ε e)]; ring

/-- The square of the estimate has a mean. -/
theorem square_mean (hν : Errors ν C) (hn : 2 ≤ Fintype.card J) (h : ℝ) :
    Integrable (fun ε : J → E => Zhat h ε ∘L Zhat h ε) (batch J ν) := by
  have := hν.prob
  obtain ⟨c, hc⟩ : ∃ c, c = h ^ 2 / (Fintype.card J * (Fintype.card J - 1) : ℝ) := ⟨_, rfl⟩
  have T : Integrable (fun ε : J → E => ∑ j, ‖ε j‖ ^ 4) (batch J ν) :=
    integrable_finsetSum _ fun j _ => batch_integrable (f := fun x : E => ‖x‖ ^ 4) hν.fourth j
  refine (T.const_mul (c ^ 2 * Fintype.card J)).mono' ((Zhat_continuous h).clm_comp (Zhat_continuous h)).aestronglyMeasurable
    (.of_forall fun ε => ?_)
  have a : ‖Zhat h ε‖ ≤ c * ∑ j, ‖ε j‖ ^ 2 := by rw [hc]; exact Zhat_norm_le hn h ε
  have b := sq_sum_le_card_mul_sum_sq (s := (univ : Finset J)) (f := fun j => ‖ε j‖ ^ 2)
  rw [card_univ] at b
  calc _ ≤ ‖Zhat h ε‖ * ‖Zhat h ε‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (c * ∑ j, ‖ε j‖ ^ 2) * (c * ∑ j, ‖ε j‖ ^ 2) := mul_le_mul a a (norm_nonneg _) ((norm_nonneg _).trans a)
    _ = c ^ 2 * (∑ j, ‖ε j‖ ^ 2) ^ 2 := by ring
    _ ≤ c ^ 2 * (Fintype.card J * ∑ j, (‖ε j‖ ^ 2) ^ 2) := mul_le_mul_of_nonneg_left b (sq_nonneg _)
    _ = c ^ 2 * Fintype.card J * ∑ j, ‖ε j‖ ^ 4 := by simp only [← pow_mul]; ring

end Errors

/-! ### Normal errors -/

variable {κ : Measure E} {S : E →L[ℝ] E}

/-- Normal errors with the covariance `C` satisfy the assumptions. -/
theorem normal_errors (G : Gs κ C S) : Errors κ C where
  prob := G.law.prob
  fourth := G.norm4.1
  mean := by
    have := G.law.prob
    have i : Integrable (fun x : E => x) κ :=
      (moment G.norm4.1 (k := 1) (by norm_num)).mono' (by fun_prop) (.of_forall fun x => (pow_one _).ge)
    refine ext_inner_left ℝ fun u => ?_
    rw [← integral_inner i, inner_zero_right, ← (G.one u).2]
    exact integral_congr_ae (.of_forall fun x => real_inner_comm _ _)
  cov e := by
    have := G.law.prob
    refine ext_inner_left ℝ fun u => ?_
    rw [← integral_inner (square_integrable G.norm4.1 e), real_inner_comm, ← (G.two e u).2]
    refine integral_congr_ae (.of_forall fun x => ?_)
    change ⟪u, ⟪x, e⟫ • x⟫ = ⟪x, e⟫ * ⟪x, u⟫
    rw [real_inner_smul_right, real_inner_comm x u]

/-- **Normal errors**: `E Ẑ² - Z² = (Z² + Z tr Z) / (n - 1)` with `Z = (h² / n) C`. The fourth moment `E[|ε|² (ε · e)²]` is
`tr C (e · C e) + 2 |C e|²` (`MidpointOrder.Gs.norm_four`). -/
theorem normal_square (G : Gs κ C S) (hn : 2 ≤ Fintype.card J) (h : ℝ) {Z : E →L[ℝ] E} (hZ : Z = (h ^ 2 / Fintype.card J : ℝ) • C) :
    ∫ ε : J → E, Zhat h ε ∘L Zhat h ε ∂batch J κ - Z ∘L Z = (1 / (Fintype.card J - 1) : ℝ) • (Z ∘L Z + tr Z • Z) := by
  have hν := normal_errors G
  have := hν.prob
  have N2 : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hn
  have n0 : (Fintype.card J : ℝ) ≠ 0 := by linarith
  have n1 : (Fintype.card J : ℝ) - 1 ≠ 0 := by linarith
  have i := hν.square_mean hn h (J := J)
  have Za : ∀ x, Z x = (h ^ 2 / Fintype.card J : ℝ) • C x := fun x => by rw [hZ]; rfl
  have Zs : ∀ x y, ⟪Z x, y⟫ = ⟪x, Z y⟫ := fun x y => by rw [Za, Za, real_inner_smul_left, real_inner_smul_right, G.symC]
  have A : ∀ x y, ⟪(∫ ε : J → E, Zhat h ε ∘L Zhat h ε ∂batch J κ) x, y⟫ = ∫ ε : J → E, ⟪Zhat h ε x, Zhat h ε y⟫ ∂batch J κ := fun x y => by
    have ix : Integrable (fun ε : J → E => (Zhat h ε ∘L Zhat h ε) x) (batch J κ) := (ContinuousLinearMap.apply ℝ E x).integrable_comp i
    rw [ContinuousLinearMap.integral_apply i, real_inner_comm, ← integral_inner ix]
    refine integral_congr_ae (.of_forall fun ε => ?_)
    change ⟪y, Zhat h ε (Zhat h ε x)⟫ = _
    rw [real_inner_comm, (Zhat_psd h ε).sym]
  rw [← sub_eq_zero]
  obtain ⟨D, hD⟩ : ∃ D, D = ∫ ε : J → E, Zhat h ε ∘L Zhat h ε ∂batch J κ - Z ∘L Z - (1 / (Fintype.card J - 1) : ℝ) • (Z ∘L Z + tr Z • Z) := ⟨_, rfl⟩
  have Dx : ∀ x y, ⟪D x, y⟫ = ∫ ε : J → E, ⟪Zhat h ε x, Zhat h ε y⟫ ∂batch J κ - ⟪Z x, Z y⟫ -
      1 / (Fintype.card J - 1) * (⟪Z x, Z y⟫ + tr Z * ⟪Z x, y⟫) := fun x y => by
    rw [hD]
    simp only [_root_.sub_apply, _root_.smul_apply, _root_.add_apply, ContinuousLinearMap.comp_apply, inner_sub_left, inner_add_left, real_inner_smul_left]
    rw [A, Zs (Z x) y]
  have sy : (D : E →ₗ[ℝ] E).IsSymmetric := fun x y => by
    change ⟪D x, y⟫ = ⟪x, D y⟫
    rw [real_inner_comm (D y) x, Dx, Dx, Zs x y, real_inner_comm (Z y) x, real_inner_comm (Z y) (Z x)]
    simp only [real_inner_comm (Zhat h _ y) (Zhat h _ x)]
  have z := sy.inner_map_self_eq_zero.mp fun e => by
    change ⟪D e, e⟫ = 0
    rw [Dx]
    simp only [real_inner_self_eq_norm_sq]
    rw [(hν.second_moment hn h e).2, (G.norm_four e).2, ← Za, real_inner_comm (C e) e]
    have t : tr Z = h ^ 2 / Fintype.card J * tr C := by rw [hZ, tr_smul]
    have q : ‖Z e‖ ^ 2 = (h ^ 2 / Fintype.card J) ^ 2 * ‖C e‖ ^ 2 := by rw [Za, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have r : ⟪Z e, e⟫ = h ^ 2 / Fintype.card J * ⟪C e, e⟫ := by rw [Za, real_inner_smul_left]
    rw [t, q, r]
    field_simp
    ring
  rw [← hD]
  exact ContinuousLinearMap.coe_injective z

end law

/-! ### An instance with infinitely many values -/

/-- The uniform law on the interval `[-1, 1]`. -/
noncomputable def uniform : Measure ℝ := (2⁻¹ : ENNReal) • volume.restrict (Set.Icc (-1) 1)

theorem uniform_integral (f : ℝ → ℝ) : ∫ x, f x ∂uniform = 1 / 2 * ∫ x in (-1)..1, f x := by
  rw [uniform, integral_smul_measure, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  simp

/-- **The uniform law on `[-1, 1]` satisfies the assumptions**, with the variance `1 / 3`. -/
theorem uniform_errors : Errors uniform ((1 / 3 : ℝ) • ContinuousLinearMap.id ℝ ℝ) where
  prob := ⟨by
    rw [uniform, _root_.smul_apply, Measure.restrict_apply_univ, Real.volume_Icc]
    norm_num
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  fourth := by
    have c : ContinuousOn (fun x : ℝ => ‖x‖ ^ 4) (Set.Icc (-1) 1) := by fun_prop
    exact (c.integrableOn_Icc).smul_measure (by norm_num)
  mean := by rw [uniform_integral fun x => x, integral_id]; norm_num
  cov e := by
    have a : ∀ x : ℝ, ⟪x, e⟫ • x = e * x ^ 2 := fun x => by simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul]; ring
    simp only [a]
    rw [uniform_integral, intervalIntegral.integral_const_mul, integral_pow]
    simp only [_root_.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    norm_num
    ring

/-- For two uniform errors and `h = 1` the mean square of `Ẑ - 1 / 6` is `7 / 180`. -/
theorem uniform_spread : ∫ ε : Fin 2 → ℝ, (Zhat 1 ε 1 - 1 / 6) ^ 2 ∂batch (Fin 2) uniform = 7 / 180 := by
  have s := (uniform_errors.spread (J := Fin 2) (by simp) 1 1).2
  have t : tr ((1 / 3 : ℝ) • ContinuousLinearMap.id ℝ ℝ) = 1 / 3 := by rw [tr_smul, tr]; simp
  have q : ∫ x : ℝ, ‖x‖ ^ 2 * ⟪x, 1⟫ ^ 2 ∂uniform = 1 / 5 := by
    have a : ∀ x : ℝ, ‖x‖ ^ 2 * ⟪x, 1⟫ ^ 2 = x ^ 4 := fun x => by
      simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]; ring
    simp only [a]
    rw [uniform_integral, integral_pow]; norm_num
  rw [t, q] at s
  simp only [_root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs, Fintype.card_fin, RCLike.inner_apply,
    conj_trivial] at s
  norm_num at s ⊢
  exact s

end RTS.SpreadAnyErrors
