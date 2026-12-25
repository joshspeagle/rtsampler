import RTS.Accuracy.TwoSided.TwoSidedWholeSpace

/-!
# The two-sided bound for every test function (paper: `prop:two-sided`)

`value U f` is `V(f)`, the supremum of `(E_π [(f - E_π f) u])² / E_π |∇u|²` over the functions `u(x)` of the class.
The theorems of `DuoSpace` need a solution `ψ` of `Λψ = f - E_π f` in the class. Here `f` is any function of the class.
* `value_eq`: if there is such a solution then `V(f) = E_π |∇ψ|²`.
* `value_le_var`, `var_le_value`: `V(f) ≤ Var f / lam` and `(Var f)² ≤ V(f) E_π |∇f|²`.
* `approx`: the functions `Λu` are dense in the functions of mean zero in `L²(π)`.
* `value_low`, `value_high`, `value_two`: `V(f) ≤ E |∇_v φ|² ≤ V(f) + (Var f - η V(f)) / γ²` at every friction.
* `value_lead`: the same for the leading term `2 γ E |∇_v φ|²` of the error of averages.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.DuoValue

open DerivNorm StepExpansion CurveTaylor RandomStep KineticRefresh StepSplitting BiasTerm BiasFormula ExplGrad GrowExpand
  HypoBoch HypoGrad HypoSize DuoForm DuoBound DuoSpace
open ChainGenerator (gen)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {U : E → ℝ} {s : E → E} {η lam γ : ℝ} {φ : E × E → ℝ} {f u ψ F : E → ℝ} {c : ℝ}

/-- The target `π ∝ exp (- U)`. -/
local notation "π[" U "]" => Measure.tilted volume fun x => -U x

/-- **The value `V(f)`**: the supremum of `(E_π [(f - E_π f) u])² / E_π |∇u|²` over the functions `u(x)` of the class. A constant `u`
contributes the number zero. -/
noncomputable def value (U f : E → ℝ) : ℝ :=
  sSup {q | ∃ u : E → ℝ, Test (fun z : E × E => ‖z‖ ^ 2) {0} (fun z : E × E => u z.1) ∧
    q = (∫ x, (f x - ∫ y, f y ∂π[U]) * u x ∂π[U]) ^ 2 / ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂π[U]}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem grad_nonneg [NormedSpace ℝ E] {μ : Measure E} (u : E → ℝ) : 0 ≤ ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ := integral_nonneg fun _ => by positivity

/-- A function of mean zero against `u`, with the Poincaré inequality for `u`. -/
theorem cov_le (T : Target U s η lam) (hF : MemLp F 2 π[U]) (F0 : ∫ x, F x ∂π[U] = 0)
    (t : Test (fun z : E × E => ‖z‖ ^ 2) {0} fun z : E × E => u z.1) :
    |∫ x, F x * u x ∂π[U]| ≤ √(∫ x, F x ^ 2 ∂π[U]) * (√lam)⁻¹ * √(∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂π[U]) := by
  have P := (setting T).1
  have := P.prob
  have mu := mem1 quadN P t.1
  have e : ∫ x, F x * u x ∂π[U] = ∫ x, F x * (u x - ∫ y, u y ∂π[U]) ∂π[U] := by
    have i1 : Integrable (fun x => F x * u x) π[U] := hF.integrable_mul mu
    simp only [mul_sub]
    rw [integral_sub i1 ((hF.integrable (by norm_num)).mul_const _), integral_mul_const, F0, zero_mul, sub_zero]
  rw [e, mul_assoc]
  refine (GapSmall.cs hF (mem_center mu _)).2.trans (mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg _))
  rw [← sqrt_inv, ← sqrt_mul (by have := T.pos; positivity)]
  refine sqrt_le_sqrt ((T.poinc u t).trans (le_of_eq ?_))
  rw [inv_mul_eq_div]

/-- The mean of the right side of the kinetic Poisson equation. -/
theorem mean_eq (T : Target U s η lam) (h : Test (fun z : E × E => ‖z‖ ^ 2) {0} φ) (e : ∀ z, gen s γ φ z = f z.1 - c)
    (tf : Test (fun z : E × E => ‖z‖ ^ 2) {0} fun z : E × E => f z.1) : ∫ y, f y ∂π[U] = c := by
  obtain ⟨P, scs, ps, -⟩ := setting T
  have := P.prob
  have m := mean_gen quadN P scs h γ
  simp only [e] at m
  rw [mean_fst P fun x => f x - c, integral_sub (int1 P tf.1) (integrable_const _)] at m
  simp only [integral_const, probReal_univ, one_smul] at m; linarith

section value
variable (T : Target U s η lam) (tf : Test (fun z : E × E => ‖z‖ ^ 2) {0} fun z : E × E => f z.1)
include T tf

/-- The centered function is square integrable and has mean zero. -/
theorem center_facts : MemLp (fun x => f x - ∫ y, f y ∂π[U]) 2 π[U] ∧ ∫ x, (f x - ∫ y, f y ∂π[U]) ∂π[U] = 0 := by
  have P := (setting T).1
  have := P.prob
  refine ⟨mem_center (mem1 quadN P tf.1) _, ?_⟩
  rw [integral_sub (int1 P tf.1) (integrable_const _)]; simp

/-- Every quotient is at most `Var f / lam`. -/
theorem quot_le (t : Test (fun z : E × E => ‖z‖ ^ 2) {0} fun z : E × E => u z.1) :
    (∫ x, (f x - ∫ y, f y ∂π[U]) * u x ∂π[U]) ^ 2 ≤
      (∫ x, (f x - ∫ y, f y ∂π[U]) ^ 2 ∂π[U]) / lam * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂π[U] := by
  obtain ⟨m, z⟩ := center_facts T tf
  have k := pow_le_pow_left₀ (abs_nonneg _) (cov_le T m z t) 2
  rwa [sq_abs, mul_pow, mul_pow, inv_pow, sq_sqrt T.pos.le, sq_sqrt (grad_nonneg u), sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
    ← div_eq_mul_inv] at k

theorem bdd : BddAbove {q | ∃ u : E → ℝ, Test (fun z : E × E => ‖z‖ ^ 2) {0} (fun z : E × E => u z.1) ∧
    q = (∫ x, (f x - ∫ y, f y ∂π[U]) * u x ∂π[U]) ^ 2 / ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂π[U]} := by
  refine ⟨(∫ x, (f x - ∫ y, f y ∂π[U]) ^ 2 ∂π[U]) / lam, ?_⟩
  rintro q ⟨u, t, rfl⟩
  exact div_le_of_le_mul₀ (grad_nonneg u) (div_nonneg (integral_nonneg fun _ => sq_nonneg _) T.pos.le) (quot_le T tf t)

/-- `V(f)` bounds every test function. -/
theorem le_value (t : Test (fun z : E × E => ‖z‖ ^ 2) {0} fun z : E × E => u z.1) :
    (∫ x, (f x - ∫ y, f y ∂π[U]) * u x ∂π[U]) ^ 2 ≤ value U f * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂π[U] := by
  rcases (grad_nonneg (μ := π[U]) u).eq_or_lt with z | z
  · have := quot_le T tf t
    rw [← z, mul_zero] at this ⊢; exact this
  · rw [← div_le_iff₀ z]; exact le_csSup (bdd T tf) ⟨u, t, rfl⟩

omit T tf in
/-- `V(f)` is the smallest number that bounds every test function. -/
theorem value_le {W : ℝ} (W0 : 0 ≤ W) (h : ∀ u : E → ℝ, Test (fun z : E × E => ‖z‖ ^ 2) {0} (fun z : E × E => u z.1) →
    (∫ x, (f x - ∫ y, f y ∂π[U]) * u x ∂π[U]) ^ 2 ≤ W * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂π[U]) : value U f ≤ W := by
  refine Real.sSup_le ?_ W0
  rintro q ⟨u, t, rfl⟩
  exact div_le_of_le_mul₀ (grad_nonneg u) W0 (h u t)

omit T tf in
theorem value_nonneg : 0 ≤ value U f := by
  refine Real.sSup_nonneg ?_
  rintro q ⟨u, t, rfl⟩
  exact div_nonneg (sq_nonneg _) (grad_nonneg u)

/-- `V(f) ≤ Var f / lam`. -/
theorem value_le_var : value U f ≤ (∫ x, (f x - ∫ y, f y ∂π[U]) ^ 2 ∂π[U]) / lam :=
  value_le (div_nonneg (integral_nonneg fun _ => sq_nonneg _) T.pos.le) fun _ t => quot_le T tf t

/-- `(Var f)² ≤ V(f) E_π |∇f|²`. -/
theorem var_le_value : (∫ x, (f x - ∫ y, f y ∂π[U]) ^ 2 ∂π[U]) ^ 2 ≤ value U f * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂π[U] := by
  have P := (setting T).1
  have := P.prob
  obtain ⟨m, z⟩ := center_facts T tf
  have k := le_value T tf tf
  have q : ∫ x, (f x - ∫ y, f y ∂π[U]) * f x ∂π[U] = ∫ x, (f x - ∫ y, f y ∂π[U]) ^ 2 ∂π[U] := by
    have r : ∀ x, (f x - ∫ y, f y ∂π[U]) * f x = (f x - ∫ y, f y ∂π[U]) ^ 2 + (f x - ∫ y, f y ∂π[U]) * ∫ y, f y ∂π[U] := fun x => by ring
    simp only [r]
    rw [integral_add m.integrable_sq ((m.integrable (by norm_num)).mul_const _), integral_mul_const, z, zero_mul, add_zero]
  rwa [q] at k

/-- **The value of a solution.** If `Λψ = f - c` then `V(f) = E_π |∇ψ|²`. -/
theorem value_eq (t : Test (fun z : E × E => ‖z‖ ^ 2) {0} fun z : E × E => ψ z.1) (l : ∀ x, OverStep.gen s ψ x = f x - c) :
    value U f = ∫ x, ‖fderiv ℝ ψ x‖ ^ 2 ∂π[U] := by
  obtain ⟨a, b⟩ := dual_max T t l
  have cf := mean_right T t l
  refine le_antisymm (value_le (grad_nonneg ψ) fun u hu => by rw [cf]; exact b u hu) ?_
  have k := le_value T tf t
  rw [cf] at k
  have a' : (∫ x, (f x - c) * ψ x ∂π[U]) ^ 2 = (∫ x, ‖fderiv ℝ ψ x‖ ^ 2 ∂π[U]) ^ 2 := by rw [a, neg_sq]
  rw [a'] at k
  rcases (grad_nonneg (μ := π[U]) ψ).eq_or_lt with z | z
  · rw [← z]; exact value_nonneg
  · nlinarith

end value

/-- **The functions `Λu` are dense** in the functions of mean zero in `L²(π)`. -/
theorem approx (T : Target U s η lam) (hF : MemLp F 2 π[U]) {δ : ℝ} (δ0 : 0 < δ) :
    ∃ u : E → ℝ, Test (fun z : E × E => ‖z‖ ^ 2) {0} (fun z : E × E => u z.1) ∧
      √(∫ x, ((F x - ∫ y, F y ∂π[U]) - OverStep.gen s u x) ^ 2 ∂π[U]) ≤ δ := by
  have P := (setting T).1
  have := P.prob
  obtain ⟨S, hs⟩ := T.force
  obtain ⟨α, ζ, α0, inw⟩ := T.inward
  obtain ⟨g, sg, cg, hg⟩ := hF.exist_eLpNorm_sub_le (by simp) (by norm_num) δ0
  obtain ⟨u, t, e⟩ := solv_space T.smooth T.grad hs α0 inw g cg sg
  have mg : MemLp g 2 π[U] := cg.continuous.memLp_of_hasCompactSupport sg
  have md : MemLp (fun x => F x - g x) 2 π[U] := hF.sub mg
  refine ⟨u, t, ?_⟩
  have r : ∀ x, (F x - ∫ y, F y ∂π[U]) - OverStep.gen s u x = (F x - g x) - ∫ y, (F y - g y) ∂π[U] := fun x => by
    rw [e, integral_sub (hF.integrable (by norm_num)) (mg.integrable (by norm_num))]; ring
  simp only [r]
  rw [center md]
  refine (sqrt_le_sqrt (sub_le_self _ (sq_nonneg _))).trans ?_
  rw [← GapSmall.nrm md, Lp.norm_toLp]
  exact ENNReal.toReal_le_of_le_ofReal δ0.le hg

/-- **The lower bound for every `f` in the class.** -/
theorem value_low (T : Target U s η lam) (h : Test (fun z : E × E => ‖z‖ ^ 2) {0} φ) (e : ∀ z, gen s γ φ z = f z.1 - c)
    (tf : Test (fun z : E × E => ‖z‖ ^ 2) {0} fun z : E × E => f z.1) :
    value U f ≤ ∫ z, ‖gv φ z‖ ^ 2 ∂(π[U]).prod (stdGaussian E) :=
  value_le (integral_nonneg fun _ => by positivity) fun u t => by rw [mean_eq T h e tf]; exact low_all T h e t

/-- **The upper bound for every `f` in the class**: `γ² E |∇_v φ|² ≤ (γ² - η) V(f) + Var f`. -/
theorem value_high (T : Target U s η lam) (γ0 : 0 < γ) (h : Test (fun z : E × E => ‖z‖ ^ 2) {0} φ)
    (e : ∀ z, gen s γ φ z = f z.1 - c) (tf : Test (fun z : E × E => ‖z‖ ^ 2) {0} fun z : E × E => f z.1) :
    γ ^ 2 * ∫ z, ‖gv φ z‖ ^ 2 ∂(π[U]).prod (stdGaussian E) ≤
      (γ ^ 2 - η) * value U f + ∫ x, (f x - ∫ y, f y ∂π[U]) ^ 2 ∂π[U] := by
  obtain ⟨P, scs, ps, cs⟩ := setting T
  have := P.prob
  have V0 := (quadN (E := E)).nonneg
  have cf := mean_eq T h e tf
  obtain ⟨mF, F0⟩ := center_facts T tf
  obtain ⟨A, hA⟩ : ∃ A, A = ∫ z, ‖gv φ z‖ ^ 2 ∂(π[U]).prod (stdGaussian E) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = √(∫ z, φ z ^ 2 ∂(π[U]).prod (stdGaussian E)) := ⟨_, rfl⟩
  have A0 : 0 ≤ A := by rw [hA]; exact integral_nonneg fun _ => by positivity
  have v0 : 0 ≤ value U f := value_nonneg
  have low := value_low T h e tf
  rw [← hA] at low ⊢
  -- functions `Λu` that approach `f - c`
  choose u t hδ using fun k : ℕ => approx T (mem1 quadN P tf.1) (δ := 1 / ((k : ℝ) + 1)) (by positivity)
  have d0 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have mL : ∀ k, MemLp (fun x => OverStep.gen s (u k) x) 2 π[U] := fun k => mem1 quadN P (test_L quadN scs ps (t k)).1
  have mG : ∀ k, MemLp (fun x => (f x - ∫ y, f y ∂π[U]) - OverStep.gen s (u k) x) 2 π[U] := fun k => mF.sub (mL k)
  have G0 : ∀ k, ∫ x, ((f x - ∫ y, f y ∂π[U]) - OverStep.gen s (u k) x) ∂π[U] = 0 := fun k => by
    rw [integral_sub (mF.integrable (by norm_num)) ((mL k).integrable (by norm_num)), F0, mean_L quadN P scs (t k), sub_zero]
  have small : ∀ k (w : E → ℝ), Test (fun z : E × E => ‖z‖ ^ 2) {0} (fun z : E × E => w z.1) →
      |∫ x, ((f x - ∫ y, f y ∂π[U]) - OverStep.gen s (u k) x) * w x ∂π[U]| ≤
        1 / ((k : ℝ) + 1) * (√lam)⁻¹ * √(∫ x, ‖fderiv ℝ w x‖ ^ 2 ∂π[U]) := fun k w hw =>
    (cov_le T (mG k) (G0 k) hw).trans (by have := hδ k; gcongr)
  have split : ∀ k (w : E → ℝ), Test (fun z : E × E => ‖z‖ ^ 2) {0} (fun z : E × E => w z.1) →
      ∫ x, (f x - ∫ y, f y ∂π[U]) * w x ∂π[U] = ∫ x, w x * OverStep.gen s (u k) x ∂π[U] +
        ∫ x, ((f x - ∫ y, f y ∂π[U]) - OverStep.gen s (u k) x) * w x ∂π[U] := fun k w hw => by
    have mw := mem1 quadN P hw.1
    have i1 : Integrable (fun x => w x * OverStep.gen s (u k) x) π[U] := mw.integrable_mul (mL k)
    have i2 : Integrable (fun x => ((f x - ∫ y, f y ∂π[U]) - OverStep.gen s (u k) x) * w x) π[U] := (mG k).integrable_mul mw
    rw [← integral_add i1 i2]
    exact integral_congr_ae (.of_forall fun x => by simp only; ring)
  -- the norms of the gradients converge to the root of the value
  have nlim : Tendsto (fun k => √(∫ x, ‖fderiv ℝ (u k) x‖ ^ 2 ∂π[U])) atTop (𝓝 √(value U f)) := by
    have up : ∀ k : ℕ, √(∫ x, ‖fderiv ℝ (u k) x‖ ^ 2 ∂π[U]) ≤ √(value U f) + 1 / ((k : ℝ) + 1) * (√lam)⁻¹ := fun k => by
      obtain ⟨n, hn⟩ : ∃ n, n = √(∫ x, ‖fderiv ℝ (u k) x‖ ^ 2 ∂π[U]) := ⟨_, rfl⟩
      have n0 : 0 ≤ n := by rw [hn]; exact sqrt_nonneg _
      have n2 : n ^ 2 = ∫ x, ‖fderiv ℝ (u k) x‖ ^ 2 ∂π[U] := by rw [hn, sq_sqrt (grad_nonneg _)]
      have a1 := (dual_max T (t k) (f := fun x => OverStep.gen s (u k) x) (c := 0) fun x => (sub_zero _).symm).1
      have a2 := small k (u k) (t k)
      have a3 := split k (u k) (t k)
      have a4 : |∫ x, (f x - ∫ y, f y ∂π[U]) * u k x ∂π[U]| ≤ √(value U f) * n := by
        rw [hn, ← sqrt_mul v0]; exact abs_le_sqrt (le_value T tf (t k))
      simp only [sub_zero, mul_comm (OverStep.gen s (u k) _)] at a1
      rw [← n2] at a1
      rw [← hn] at a2 ⊢
      have b1 := (abs_le.mp a4).1
      have b2 := (abs_le.mp a2).2
      rcases n0.eq_or_lt with z | z
      · rw [← z]; have := T.pos; positivity
      · refine le_of_mul_le_mul_right ?_ z
        rw [← pow_two, add_mul]; linarith
    have dn : ∀ k : ℕ, √(value U f) - 1 / ((k : ℝ) + 1) * (√lam)⁻¹ ≤ √(∫ x, ‖fderiv ℝ (u k) x‖ ^ 2 ∂π[U]) := fun k => by
      obtain ⟨n, hn⟩ : ∃ n, n = √(∫ x, ‖fderiv ℝ (u k) x‖ ^ 2 ∂π[U]) := ⟨_, rfl⟩
      have n0 : 0 ≤ n := by rw [hn]; exact sqrt_nonneg _
      have p0 : 0 ≤ 1 / ((k : ℝ) + 1) * (√lam)⁻¹ := by positivity
      rw [← hn, _root_.sub_le_iff_le_add]
      refine (sqrt_le_left (by positivity)).mpr (value_le (sq_nonneg _) fun w hw => ?_)
      have a1 := cs_d quadN P scs ps hw (t k)
      have a2 := small k w hw
      rw [← hn] at a1
      have a3 : |∫ x, (f x - ∫ y, f y ∂π[U]) * w x ∂π[U]| ≤
          (n + 1 / ((k : ℝ) + 1) * (√lam)⁻¹) * √(∫ x, ‖fderiv ℝ w x‖ ^ 2 ∂π[U]) := by
        rw [split k w hw]
        refine (abs_add_le _ _).trans ((add_le_add a1 a2).trans (le_of_eq (by ring)))
      have := pow_le_pow_left₀ (abs_nonneg _) a3 2
      rwa [sq_abs, mul_pow, sq_sqrt (grad_nonneg w)] at this
    have z1 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1) * (√lam)⁻¹) atTop (𝓝 0) := by simpa using d0.mul_const (√lam)⁻¹
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ ?_ dn up
    · simpa using tendsto_const_nhds.sub z1
    · simpa using tendsto_const_nhds.add z1
  -- the norms of `Λu` converge to the standard deviation
  have blim : Tendsto (fun k => √(∫ x, OverStep.gen s (u k) x ^ 2 ∂π[U])) atTop (𝓝 √(∫ x, (f x - ∫ y, f y ∂π[U]) ^ 2 ∂π[U])) := by
    have up : ∀ k : ℕ, √(∫ x, OverStep.gen s (u k) x ^ 2 ∂π[U]) ≤
        √(∫ x, (f x - ∫ y, f y ∂π[U]) ^ 2 ∂π[U]) + 1 / ((k : ℝ) + 1) := fun k => by
      have a := GapSmall.tri mF (mG k).neg
      have r1 : ∀ x, (f x - ∫ y, f y ∂π[U]) + (-fun x => (f x - ∫ y, f y ∂π[U]) - OverStep.gen s (u k) x) x = OverStep.gen s (u k) x :=
        fun x => by simp
      simp only [r1] at a
      simp only [Pi.neg_apply, neg_sq] at a
      exact a.trans (by gcongr; exact hδ k)
    have dn : ∀ k : ℕ, √(∫ x, (f x - ∫ y, f y ∂π[U]) ^ 2 ∂π[U]) - 1 / ((k : ℝ) + 1) ≤
        √(∫ x, OverStep.gen s (u k) x ^ 2 ∂π[U]) := fun k => by
      have a := GapSmall.tri (mL k) (mG k)
      have r1 : ∀ x, OverStep.gen s (u k) x + ((f x - ∫ y, f y ∂π[U]) - OverStep.gen s (u k) x) = f x - ∫ y, f y ∂π[U] := fun x => by ring
      simp only [r1] at a
      linarith [hδ k]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ ?_ dn up
    · simpa using tendsto_const_nhds.sub d0
    · simpa using tendsto_const_nhds.add d0
  -- the inequality for each `u`
  have key : ∀ k : ℕ, γ * A ≤ √A * √((γ ^ 2 - η) * √(∫ x, ‖fderiv ℝ (u k) x‖ ^ 2 ∂π[U]) ^ 2 + √(∫ x, OverStep.gen s (u k) x ^ 2 ∂π[U]) ^ 2) +
      M * (1 / ((k : ℝ) + 1)) := fun k => by
    have en := energy quadN P scs ps h e
    rw [← hA] at en
    have hb := high_bound quadN P scs ps h e (t k)
    have bo := boch_low quadN P scs ps (H := fun x => -(fderiv ℝ s x))
      (fun x => by rw [neg_neg]; exact (cs.differentiable (by simp)).differentiableAt.hasFDerivAt) cs (η := η)
      (fun x w => by simpa using T.hess x w) (t k)
    rw [← hA] at hb
    rw [sq_sqrt (grad_nonneg _), sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
    have a1 : |∫ z, φ z * OverStep.gen s (u k) z.1 ∂(π[U]).prod (stdGaussian E)| ≤
        √A * √((γ ^ 2 - η) * ∫ x, ‖fderiv ℝ (u k) x‖ ^ 2 ∂π[U] + ∫ x, OverStep.gen s (u k) x ^ 2 ∂π[U]) := by
      rw [← sqrt_mul A0]
      refine abs_le_sqrt (hb.trans (mul_le_mul_of_nonneg_left ?_ A0))
      linarith
    have sG : SC (fun z : E × E => ‖z‖ ^ 2) fun z : E × E => (f z.1 - ∫ y, f y ∂π[U]) - OverStep.gen s (u k) z.1 := by
      have := (tf.1.add (SC.const V0 (-∫ y, f y ∂π[U]))).add ((test_L quadN scs ps (t k)).1.smul (-1))
      refine cast (congrArg (SC _) (funext fun z => ?_)) this
      simp only [smul_eq_mul]; ring
    have mφ : MemLp φ 2 ((π[U]).prod (stdGaussian E)) :=
      (memLp_two_iff_integrable_sq h.1.1.continuous.aestronglyMeasurable).mpr (P.int _ (test_sq V0 h).1)
    have mg : MemLp (fun z : E × E => (f z.1 - ∫ y, f y ∂π[U]) - OverStep.gen s (u k) z.1) 2 ((π[U]).prod (stdGaussian E)) :=
      (memLp_two_iff_integrable_sq sG.1.continuous.aestronglyMeasurable).mpr
        ((P.int _ (SC_mul V0 sG sG)).congr (.of_forall fun z => (pow_two _).symm))
    have a2 : |∫ z, φ z * ((f z.1 - ∫ y, f y ∂π[U]) - OverStep.gen s (u k) z.1) ∂(π[U]).prod (stdGaussian E)| ≤ M * (1 / ((k : ℝ) + 1)) := by
      refine (GapSmall.cs mφ mg).2.trans ?_
      rw [← hM, mean_fst P fun x => ((f x - ∫ y, f y ∂π[U]) - OverStep.gen s (u k) x) ^ 2]
      exact mul_le_mul_of_nonneg_left (hδ k) (by rw [hM]; exact sqrt_nonneg _)
    have a3 : ∫ z, φ z * (f z.1 - c) ∂(π[U]).prod (stdGaussian E) = ∫ z, φ z * OverStep.gen s (u k) z.1 ∂(π[U]).prod (stdGaussian E) +
        ∫ z, φ z * ((f z.1 - ∫ y, f y ∂π[U]) - OverStep.gen s (u k) z.1) ∂(π[U]).prod (stdGaussian E) := by
      rw [← integral_add (P.int _ (SC_mul V0 h.1 (test_L quadN scs ps (t k)).1)) (P.int _ (SC_mul V0 h.1 sG)), cf]
      exact integral_congr_ae (.of_forall fun x => by simp only; ring)
    have b1 := (abs_le.mp a1).1
    have b2 := (abs_le.mp a2).1
    linarith
  -- the limit
  have lim := le_of_tendsto_of_tendsto' (tendsto_const_nhds (x := γ * A))
    ((((((nlim.pow 2).const_mul (γ ^ 2 - η)).add (blim.pow 2)).sqrt).const_mul √A).add (d0.const_mul M)) key
  rw [mul_zero, add_zero, sq_sqrt v0, sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at lim
  obtain ⟨R, hR⟩ : ∃ R, R = (γ ^ 2 - η) * value U f + ∫ x, (f x - ∫ y, f y ∂π[U]) ^ 2 ∂π[U] := ⟨_, rfl⟩
  rw [← hR] at lim ⊢
  rcases A0.eq_or_lt with z | z
  · have : value U f = 0 := le_antisymm (by rw [z]; exact low) v0
    rw [← z, mul_zero, hR, this, mul_zero, zero_add]; exact integral_nonneg fun _ => sq_nonneg _
  · have r0 : 0 ≤ R := by
      by_contra n
      rw [sqrt_eq_zero_of_nonpos (not_le.mp n).le, mul_zero] at lim
      nlinarith
    have k := pow_le_pow_left₀ (by positivity) lim 2
    rw [mul_pow, mul_pow, sq_sqrt A0, sq_sqrt r0] at k
    nlinarith

/-- **The two-sided bound for every `f` in the class**: `V(f) ≤ E |∇_v φ|² ≤ V(f) + (Var f - η V(f)) / γ²` at every friction. -/
theorem value_two (T : Target U s η lam) (γ0 : 0 < γ) (h : Test (fun z : E × E => ‖z‖ ^ 2) {0} φ)
    (e : ∀ z, gen s γ φ z = f z.1 - c) (tf : Test (fun z : E × E => ‖z‖ ^ 2) {0} fun z : E × E => f z.1) :
    value U f ≤ ∫ z, ‖gv φ z‖ ^ 2 ∂(π[U]).prod (stdGaussian E) ∧
    ∫ z, ‖gv φ z‖ ^ 2 ∂(π[U]).prod (stdGaussian E) ≤
      value U f + (∫ x, (f x - ∫ y, f y ∂π[U]) ^ 2 ∂π[U] - η * value U f) / γ ^ 2 := by
  refine ⟨value_low T h e tf, ?_⟩
  have k := value_high T γ0 h e tf
  have g2 : 0 < γ ^ 2 := by positivity
  rw [← _root_.sub_le_iff_le_add', le_div_iff₀ g2]
  linarith

/-- **The leading term of the error of averages** for every `f` in the class:
`2 γ V(f) ≤ 2 γ E |∇_v φ|² ≤ 2 γ V(f) + 2 (Var f - η V(f)) / γ`. -/
theorem value_lead (T : Target U s η lam) (γ0 : 0 < γ) (h : Test (fun z : E × E => ‖z‖ ^ 2) {0} φ)
    (e : ∀ z, gen s γ φ z = f z.1 - c) (tf : Test (fun z : E × E => ‖z‖ ^ 2) {0} fun z : E × E => f z.1) :
    2 * γ * value U f ≤ 2 * γ * ∫ z, ‖gv φ z‖ ^ 2 ∂(π[U]).prod (stdGaussian E) ∧
    2 * γ * ∫ z, ‖gv φ z‖ ^ 2 ∂(π[U]).prod (stdGaussian E) ≤
      2 * γ * value U f + 2 * (∫ x, (f x - ∫ y, f y ∂π[U]) ^ 2 ∂π[U] - η * value U f) / γ := by
  obtain ⟨a, b⟩ := value_two T γ0 h e tf
  refine ⟨by gcongr, ?_⟩
  calc _ ≤ 2 * γ * (value U f + (∫ x, (f x - ∫ y, f y ∂π[U]) ^ 2 ∂π[U] - η * value U f) / γ ^ 2) := by gcongr
    _ = _ := by field_simp

end RTS.DuoValue
