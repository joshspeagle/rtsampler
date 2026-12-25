import RTS.Cost.CostLaw.RandomRecursionAverages

/-!
# The second moment of a sum along a random linear recursion with a bounded error (paper: `prop:recursion`(ii))

`CostLinear.Rec.cost_add` has the error `c (√k + 1)`, because it bounds the mean of the product of the running sum and a linear
function of the last state by the Cauchy-Schwarz inequality. This mean satisfies a recursion of its own (`cross`), which
contracts. So it is bounded along the run (`cross_bound`), and the error of the second moment is at most `c` (`cost_add`). After
division by the number of points the cost of an effective sample has an error of at most `C / k` (`to_average`).
-/

open Real Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace RTS.RvDRate

open NoiseLimit (lin lin_add lin_smul)
open NoiseCost (fn)
open CostDecay (Op)
open CostLinear (Rec Fin3 nxt law law_succ N wcs)

/-- The Cauchy-Schwarz inequality. -/
theorem cs {Ω : Type*} [MeasurableSpace Ω] {X : Measure Ω} {f g : Ω → ℝ} (hf : MemLp f 2 X) (hg : MemLp g 2 X) :
    |∫ x, f x * g x ∂X| ≤ √(∫ x, f x ^ 2 ∂X) * √(∫ x, g x ^ 2 ∂X) := by
  have i : ∀ t : ℝ, 0 ≤ (∫ x, g x ^ 2 ∂X) * (t * t) + (2 * ∫ x, f x * g x ∂X) * t + ∫ x, f x ^ 2 ∂X := fun t => by
    have : ∫ x, (f x + t * g x) ^ 2 ∂X = (∫ x, g x ^ 2 ∂X) * (t * t) + (2 * ∫ x, f x * g x ∂X) * t + ∫ x, f x ^ 2 ∂X := by
      have e : ∀ x, (f x + t * g x) ^ 2 = (f x ^ 2 + t ^ 2 * g x ^ 2) + 2 * t * (f x * g x) := fun x => by ring
      have fg : Integrable (fun x => f x * g x) X := hf.integrable_mul hg
      have k : Integrable (fun x => f x ^ 2 + t ^ 2 * g x ^ 2) X := hf.integrable_sq.add (hg.integrable_sq.const_mul _)
      simp only [e]
      rw [integral_add k (fg.const_mul _), integral_add hf.integrable_sq (hg.integrable_sq.const_mul _), integral_const_mul,
        integral_const_mul]
      ring
    rw [← this]; exact integral_nonneg fun x => sq_nonneg _
  have d := discrim_le_zero i
  rw [discrim] at d
  rw [← sqrt_mul (integral_nonneg fun x => sq_nonneg _)]
  exact abs_le_sqrt (by nlinarith)

variable {B : Type*} [Fintype B] {p : B → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {st : B → ((E × E) × E) × E → (E × E) × E} {T : B → (E × E) →L[ℝ] (E × E)} {r : B → (E × E) →L[ℝ] ℝ}
  {C' : (E × E) →L[ℝ] E} {ψ : E →L[ℝ] (E × E)} {m : E}

/-! ### Products with a linear function of the state -/

theorem fn_add (z e : E × E) (w : E) (x : (E × E) × E) : fn m (z + e) w x = fn m z w x + lin m e x.1 := by
  simp only [fn, lin_add]; ring

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem lin_mem {X : Measure ((E × E) × E)} (hX : Fin3 m X) (e : E × E) : MemLp (fun x : (E × E) × E => lin m e x.1) 2 X :=
  (hX.2 e 0).ae_eq (.of_forall fun x => by simp [fn])

theorem mean_add {X : Measure ((E × E) × E)} (hX : Fin3 m X) (z e : E × E) (w : E) :
    ∫ x, fn m (z + e) w x ∂X = ∫ x, fn m z w x ∂X + ∫ x, lin m e x.1 ∂X := by
  have := hX.1
  simp only [fn_add]
  exact integral_add ((hX.2 z w).integrable one_le_two) ((lin_mem hX e).integrable one_le_two)

theorem sq_add {X : Measure ((E × E) × E)} (hX : Fin3 m X) (z e : E × E) (w : E) :
    ∫ x, fn m (z + e) w x ^ 2 ∂X = ∫ x, fn m z w x ^ 2 ∂X + 2 * ∫ x, fn m z w x * lin m e x.1 ∂X +
      ∫ x, lin m e x.1 ^ 2 ∂X := by
  have a := hX.2 z w
  have b := lin_mem hX e
  have i : Integrable (fun x => fn m z w x * lin m e x.1) X := a.integrable_mul b
  have j : Integrable (fun x => fn m z w x ^ 2 + 2 * (fn m z w x * lin m e x.1)) X := a.integrable_sq.add (i.const_mul 2)
  have e1 : ∀ x : (E × E) × E, fn m (z + e) w x ^ 2 = (fn m z w x ^ 2 + 2 * (fn m z w x * lin m e x.1)) + lin m e x.1 ^ 2 :=
    fun x => by rw [fn_add]; ring
  simp only [e1]
  rw [integral_add j b.integrable_sq, integral_add a.integrable_sq (i.const_mul 2), integral_const_mul]

theorem prod_add {X : Measure ((E × E) × E)} (hX : Fin3 m X) (z d e : E × E) (w : E) :
    ∫ x, fn m (z + d) w x * lin m e x.1 ∂X = ∫ x, fn m z w x * lin m e x.1 ∂X + ∫ x, lin m d x.1 * lin m e x.1 ∂X := by
  have e1 : ∀ x : (E × E) × E, fn m (z + d) w x * lin m e x.1 = fn m z w x * lin m e x.1 + lin m d x.1 * lin m e x.1 :=
    fun x => by rw [fn_add]; ring
  simp only [e1]
  exact integral_add ((hX.2 z w).integrable_mul (lin_mem hX e)) ((lin_mem hX d).integrable_mul (lin_mem hX e))

/-- The mean of the product of the noise of one step along `z` and along `e`. -/
noncomputable def NN (p : B → ℝ) (r : B → (E × E) →L[ℝ] ℝ) (C' : (E × E) →L[ℝ] E) (z e : E × E) : ℝ :=
  ∑ b, p b * (r b z * r b e) + ⟪C' z, C' e⟫

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem N_add (z e : E × E) : N p r C' (z + e) = N p r C' z + 2 * NN p r C' z e + N p r C' e := by
  have a : ∀ b, p b * r b (z + e) ^ 2 = p b * r b z ^ 2 + 2 * (p b * (r b z * r b e)) + p b * r b e ^ 2 := fun b => by
    rw [map_add]; ring
  simp only [N, NN, a, sum_add_distrib, ← mul_sum]
  rw [map_add, norm_add_sq_real]; ring

/-- **The mean of the product of the running sum and a linear function of the state after one step.** -/
theorem cross (S : Rec p st T r C' ψ m) {X : Measure ((E × E) × E)} (hX : Fin3 m X) (z e : E × E) (w : E) :
    ∫ x, fn m z w x * lin m e x.1 ∂nxt p st X =
      ∑ b, p b * (∫ x, fn m (T b z + ψ w) w x * lin m (T b e) x.1 ∂X + r b z * ∫ x, lin m (T b e) x.1 ∂X +
        r b e * ∫ x, fn m (T b z + ψ w) w x ∂X) + NN p r C' z e := by
  obtain ⟨hY, -, m2⟩ := S.moments hX
  have fe : ∀ (y : E × E) (x : (E × E) × E), fn m y 0 x = lin m y x.1 := fun y x => by simp [fn]
  have T0 : ∀ b, T b e + ψ 0 = T b e := fun b => by rw [map_zero, add_zero]
  have k : ∀ b, T b (z + e) + ψ w = (T b z + ψ w) + T b e := fun b => by rw [map_add]; abel
  have a1 := m2 (z + e) w
  have a2 := m2 z w
  have a3 := m2 e 0
  simp only [T0, fe] at a3
  have s : ∀ b, p b * (∫ x, fn m (T b (z + e) + ψ w) w x ^ 2 ∂X + 2 * r b (z + e) * ∫ x, fn m (T b (z + e) + ψ w) w x ∂X) =
      p b * (∫ x, fn m (T b z + ψ w) w x ^ 2 ∂X + 2 * r b z * ∫ x, fn m (T b z + ψ w) w x ∂X) +
        2 * (p b * (∫ x, fn m (T b z + ψ w) w x * lin m (T b e) x.1 ∂X + r b z * ∫ x, lin m (T b e) x.1 ∂X +
          r b e * ∫ x, fn m (T b z + ψ w) w x ∂X)) +
        p b * (∫ x, lin m (T b e) x.1 ^ 2 ∂X + 2 * r b e * ∫ x, lin m (T b e) x.1 ∂X) := fun b => by
    rw [k b, sq_add hX (T b z + ψ w) (T b e) w, mean_add hX (T b z + ψ w) (T b e) w, map_add]; ring
  rw [sum_congr rfl fun b _ => s b, sum_add_distrib, sum_add_distrib, ← mul_sum, sq_add hY z e w, N_add] at a1
  linarith

/-! ### The product along a run -/

/-- **The mean of the product of the running sum and a linear function of the state is bounded along the run**, if a quadratic
function contracts in two steps and bounds the second moments of the state. -/
theorem cross_bound (S : Rec p st T r C' ψ m) {G : E × E → ℝ} (cG : Continuous G) (sG : ∀ (t : ℝ) z, G (t • z) = t ^ 2 * G z)
    (G1 : ∀ z, z ≠ 0 → 0 < G z) (le1 : ∀ z, Op p T G z ≤ G z) (lt2 : ∀ z, z ≠ 0 → Op p T (Op p T G) z < G z)
    {μ : ℕ → Measure ((E × E) × E)} (μs : ∀ k, μ (k + 1) = nxt p st (μ k)) (f3 : ∀ k, Fin3 m (μ k)) {D : ℝ} (D0 : 0 ≤ D)
    (U : ∀ k z, ∫ x, lin m z x.1 ^ 2 ∂μ k ≤ D * G z) (z : E × E) (w : E) (e : E × E) :
    ∃ c, 0 ≤ c ∧ ∀ k, |∫ x, fn m z w x * lin m e x.1 ∂μ k| ≤ c := by
  obtain ⟨δ, A, L, δ0, δ1, A0, G0, gL, -, con⟩ := CostDecay.contract S.p0 cG sG G1 le1 lt2
  have L0 : ∀ y, 0 ≤ L y := fun y => (G0 y).trans (gL y)
  obtain ⟨d, hd⟩ : ∃ d : B → E × E, d = fun b => T b z + ψ w - z := ⟨_, rfl⟩
  have mt : ∀ b, T b z + ψ w = z + d b := fun b => by rw [hd]; exact (add_sub_cancel z _).symm
  obtain ⟨g, hg⟩ : ∃ g : ℕ → E × E → ℝ, g = fun k e => ∫ x, fn m z w x * lin m e x.1 ∂μ k := ⟨_, rfl⟩
  have sG' : ∀ (t : ℝ) y, √(G (t • y)) = |t| * √(G y) := fun t y => by rw [sG, sqrt_mul (sq_nonneg t), sqrt_sq_eq_abs]
  -- linear functions of the state
  have v1 : ∀ k y, √(∫ x, lin m y x.1 ^ 2 ∂μ k) ≤ √D * √(G y) := fun k y => by
    rw [← sqrt_mul D0]; exact sqrt_le_sqrt (U k y)
  have v2 : ∀ k y, |∫ x, lin m y x.1 ∂μ k| ≤ √D * √(G y) := fun k y => by
    have := (f3 k).1
    have a := cs (lin_mem (f3 k) y) (memLp_const (1 : ℝ))
    simp only [mul_one, one_pow, integral_const, probReal_univ, smul_eq_mul, sqrt_one] at a
    exact a.trans (v1 k y)
  have v3 : ∀ k y y', |∫ x, lin m y x.1 * lin m y' x.1 ∂μ k| ≤ √D * √(G y) * (√D * √(G y')) := fun k y y' =>
    (cs (lin_mem (f3 k) y) (lin_mem (f3 k) y')).trans (mul_le_mul (v1 k y) (v1 k y') (sqrt_nonneg _) (by positivity))
  -- what one step adds
  obtain ⟨P, hP⟩ : ∃ P : E × E → ℝ, P = fun e => ∑ b, p b * (√D * √(G (d b)) * (√D * √(G (T b e))) +
      |r b z| * (√D * √(G (T b e))) + |r b e| * (√D * √(G (d b)))) + (∑ b, p b * (|r b z| * |r b e|) + ‖C' z‖ * ‖C' e‖) :=
    ⟨_, rfl⟩
  have cP : Continuous P := by rw [hP]; fun_prop
  have sP : ∀ (t : ℝ) e, P (t • e) = |t| * P e := fun t e => by
    rw [hP]
    simp only [map_smul, sG', smul_eq_mul, abs_mul, norm_smul, norm_eq_abs, mul_add, mul_sum]
    congr 1
    · exact sum_congr rfl fun b _ => by ring
    · congr 1
      · exact sum_congr rfl fun b _ => by ring
      · ring
  obtain ⟨⟨D₂, D20, hD⟩, -⟩ := CostDecay.quad (F := fun e => P e ^ 2) (G := G) (cP.pow 2)
    (fun t e => by rw [sP, mul_pow, sq_abs]) cG sG G1
  have PL : ∀ e, P e ≤ √D₂ * √(L e) := fun e => by
    rw [← sqrt_mul D20]
    exact le_sqrt_of_sq_le (((le_abs_self _).trans (hD e)).trans (mul_le_mul_of_nonneg_left (gL e) D20))
  have step : ∀ k e, |g (k + 1) e| ≤ ∑ b, p b * |g k (T b e)| + P e := fun k e => by
    have a := cross S (f3 k) z e w
    rw [← μs] at a
    have a1 : ∀ b, p b * (∫ x, fn m (T b z + ψ w) w x * lin m (T b e) x.1 ∂μ k + r b z * ∫ x, lin m (T b e) x.1 ∂μ k +
        r b e * ∫ x, fn m (T b z + ψ w) w x ∂μ k) =
        p b * g k (T b e) + p b * (∫ x, lin m (d b) x.1 * lin m (T b e) x.1 ∂μ k + r b z * ∫ x, lin m (T b e) x.1 ∂μ k +
          r b e * ∫ x, lin m (d b) x.1 ∂μ k) + (∫ x, fn m z w x ∂μ k) * (p b * r b e) := fun b => by
      rw [mt b, prod_add (f3 k), mean_add (f3 k), hg]; ring
    rw [sum_congr rfl fun b _ => a1 b, sum_add_distrib, sum_add_distrib, ← mul_sum, S.r0, mul_zero, add_zero] at a
    have ge : g (k + 1) e = ∫ x, fn m z w x * lin m e x.1 ∂μ (k + 1) := by rw [hg]
    rw [ge, a, add_assoc]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun b _ => by rw [abs_mul, abs_of_nonneg (S.p0 b)]))
    · rw [hP]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => ?_)
        rw [abs_mul, abs_of_nonneg (S.p0 b)]
        refine mul_le_mul_of_nonneg_left ?_ (S.p0 b)
        refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (v3 k _ _) ?_)) ?_)
        · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (v2 k _) (abs_nonneg _)
        · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (v2 k _) (abs_nonneg _)
      · unfold NN
        refine (abs_add_le _ _).trans (add_le_add ?_ (abs_real_inner_le_norm _ _))
        exact (abs_sum_le_sum_abs _ _).trans
          (le_of_eq (sum_congr rfl fun b _ => by rw [abs_mul, abs_mul, abs_of_nonneg (S.p0 b)]))
  -- one step contracts
  have op : ∀ e, ∑ b, p b * √(L (T b e)) ≤ δ * √(L e) := fun e => by
    have a := wcs S.p0 (fun _ => 1) fun b => √(L (T b e))
    simp only [one_mul, one_pow, mul_one, S.p1, sq_sqrt (L0 _)] at a
    refine (sq_le_sq₀ (sum_nonneg fun b _ => mul_nonneg (S.p0 b) (sqrt_nonneg _)) (by positivity)).mp ?_
    rw [mul_pow, sq_sqrt (L0 e)]
    exact a.trans (con e)
  have d1 : 0 < 1 - δ := by linarith
  obtain ⟨M, hM⟩ : ∃ M, M = √(∫ x, fn m z w x ^ 2 ∂μ 0) * √D := ⟨_, rfl⟩
  have M0 : 0 ≤ M := by rw [hM]; positivity
  obtain ⟨K, hK⟩ : ∃ K, K = √D₂ / (1 - δ) + M := ⟨_, rfl⟩
  have K0 : 0 ≤ K := by rw [hK]; positivity
  have K1 : K * δ + √D₂ ≤ K := by
    have a : √D₂ / (1 - δ) * (1 - δ) = √D₂ := by field_simp
    have c : K * (1 - δ) = √D₂ + M * (1 - δ) := by rw [hK, add_mul, a]
    nlinarith [mul_nonneg M0 d1.le]
  have all : ∀ k e, |g k e| ≤ K * √(L e) := fun k => by
    induction k with
    | zero =>
      intro e
      have a := cs ((f3 0).2 z w) (lin_mem (f3 0) e)
      have b := (v1 0 e).trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (gL e)) (sqrt_nonneg D))
      have c : M ≤ K := by rw [hK]; exact le_add_of_nonneg_left (by positivity)
      rw [hg]
      calc _ ≤ _ := a
        _ ≤ √(∫ x, fn m z w x ^ 2 ∂μ 0) * (√D * √(L e)) := mul_le_mul_of_nonneg_left b (sqrt_nonneg _)
        _ = M * √(L e) := by rw [hM]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right c (sqrt_nonneg _)
    | succ k ih =>
      intro e
      have a : ∑ b, p b * |g k (T b e)| ≤ K * (δ * √(L e)) := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (op e) K0)
        rw [mul_sum]
        exact sum_le_sum fun b _ => (mul_le_mul_of_nonneg_left (ih (T b e)) (S.p0 b)).trans (le_of_eq (by ring))
      calc _ ≤ _ := step k e
        _ ≤ K * (δ * √(L e)) + √D₂ * √(L e) := add_le_add a (PL e)
        _ = (K * δ + √D₂) * √(L e) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right K1 (sqrt_nonneg _)
  refine ⟨K * √(L e), by positivity, fun k => ?_⟩
  have := all k e
  rwa [hg] at this

/-! ### The second moment of the sum -/

/-- **The second moment of a sum along the recursion with a bounded error.** The hypotheses are the ones of `Rec.converge` and of
`Rec.cost_add`. The linear function `y` of the last state may be added to the sum, and the sum may start with any square
integrable value. -/
theorem cost_add (S : Rec p st T r C' ψ m) {G Γ : E × E → ℝ} (cG : Continuous G) (sG : ∀ (t : ℝ) z, G (t • z) = t ^ 2 * G z)
    (G1 : ∀ z, z ≠ 0 → 0 < G z) (le1 : ∀ z, Op p T G z ≤ G z) (lt2 : ∀ z, z ≠ 0 → Op p T (Op p T G) z < G z)
    (Γ0 : ∀ z, 0 ≤ Γ z) {D₁ : ℝ} (D1 : 0 ≤ D₁) (Γ1 : ∀ z, Γ z ≤ D₁ * G z)
    {X : Measure ((E × E) × E)} (hX : Fin3 m X) {A γ : ℝ} (A0 : 0 ≤ A) (γ0 : 0 < γ) (γ1 : γ < 1)
    (hc : ∀ k z, (∫ x, lin m z x.1 ∂law p st X k) ^ 2 ≤ (A * γ ^ k) ^ 2 * G z ∧
      |∫ x, lin m z x.1 ^ 2 ∂law p st X k - Γ z| ≤ A * γ ^ k * G z) {z : E × E} {w : E} (hz : ∑ b, p b • T b z + ψ w = z) {R : ℝ}
    (hR : R = ∑ b, p b * Γ (T b z + ψ w - z) + N p r C' z) (y : E × E) :
    ∃ c, 0 ≤ c ∧ ∀ k : ℕ, |∫ x, fn m y w x ∂law p st X k| ≤ c ∧ |∫ x, fn m y w x ^ 2 ∂law p st X k - k * R| ≤ c := by
  have G0 : ∀ z, 0 ≤ G z := fun z => by
    rcases eq_or_ne z 0 with rfl | h
    · have := sG 0 0; rw [zero_smul, zero_pow two_ne_zero, zero_mul] at this; exact this.ge
    · exact (G1 z h).le
  obtain ⟨c₀, c00, old⟩ := S.cost_add G0 Γ0 Γ1 hX A0 γ0 γ1 hc hz hR y
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = law p st X := ⟨_, rfl⟩
  have μs : ∀ k, μ (k + 1) = nxt p st (μ k) := fun k => by rw [hμ, law_succ]
  have f3 : ∀ k, Fin3 m (μ k) := fun k => by rw [hμ]; exact S.fin3_law hX k
  rw [← hμ] at hc old ⊢
  have γk : ∀ k : ℕ, γ ^ k ≤ 1 := fun k => pow_le_one₀ γ0.le γ1.le
  have U : ∀ k z, ∫ x, lin m z x.1 ^ 2 ∂μ k ≤ (D₁ + A) * G z := fun k z => by
    have a := (abs_le.mp (hc k z).2).2
    have b : A * γ ^ k * G z ≤ A * G z := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right A0 (γk k)) (G0 z)
    linarith [Γ1 z]
  obtain ⟨c₁, c10, h1⟩ := cross_bound S cG sG G1 le1 lt2 μs f3 (add_nonneg D1 A0) U z w (y - z)
  obtain ⟨d, hd⟩ : ∃ d : B → E × E, d = fun b => T b z + ψ w - z := ⟨_, rfl⟩
  have mt : ∀ b, T b z + ψ w = z + d b := fun b => by rw [hd]; exact (add_sub_cancel z _).symm
  have hR' : R = ∑ b, p b * Γ (d b) + N p r C' z := by rw [hR, hd]
  -- the changes of the sum have the mean zero
  have dm : ∑ b, p b • d b = 0 := by
    have : ∀ b, p b • d b = p b • T b z + p b • (ψ w - z) := fun b => by simp only [hd]; rw [← smul_add, add_sub_assoc]
    rw [sum_congr rfl fun b _ => this b, sum_add_distrib, ← sum_smul, S.p1, one_smul, ← add_sub_assoc, hz, sub_self]
  have d0 : ∀ x : (E × E) × E, ∑ b, p b * lin m (d b) x.1 = 0 := fun x => by
    have e : ∀ b, p b * lin m (d b) x.1 = ⟪(p b • d b).1, x.1.1 - m⟫ + ⟪(p b • d b).2, x.1.2⟫ := fun b => by
      simp only [lin, Prod.smul_fst, Prod.smul_snd, real_inner_smul_left]; ring
    rw [sum_congr rfl fun b _ => e b, sum_add_distrib, ← sum_inner, ← sum_inner, ← Prod.fst_sum, ← Prod.snd_sum, dm]; simp
  obtain ⟨M, hM⟩ : ∃ M : ℕ → ℝ, M = fun k => ∫ x, fn m z w x ^ 2 ∂μ k := ⟨_, rfl⟩
  have inc : ∀ k, M (k + 1) - M k - R =
      ∑ b, p b * ((∫ x, lin m (d b) x.1 ^ 2 ∂μ k - Γ (d b)) + 2 * r b z * ∫ x, lin m (d b) x.1 ∂μ k) := fun k => by
    have a := (S.moments (f3 k)).2.2 z w
    rw [← μs] at a
    have a1 : ∀ b, p b * (∫ x, fn m (T b z + ψ w) w x ^ 2 ∂μ k + 2 * r b z * ∫ x, fn m (T b z + ψ w) w x ∂μ k) =
        p b * M k + 2 * (p b * ∫ x, fn m z w x * lin m (d b) x.1 ∂μ k) + p b * Γ (d b) +
          p b * ((∫ x, lin m (d b) x.1 ^ 2 ∂μ k - Γ (d b)) + 2 * r b z * ∫ x, lin m (d b) x.1 ∂μ k) +
          (2 * ∫ x, fn m z w x ∂μ k) * (p b * r b z) := fun b => by
      rw [mt b, sq_add (f3 k), mean_add (f3 k), hM]; ring
    have a2 : ∑ b, p b * ∫ x, fn m z w x * lin m (d b) x.1 ∂μ k = 0 := by
      have e : ∀ b, p b * ∫ x, fn m z w x * lin m (d b) x.1 ∂μ k = ∫ x, p b * (fn m z w x * lin m (d b) x.1) ∂μ k :=
        fun b => (integral_const_mul _ _).symm
      have i : ∀ b, Integrable (fun x => fn m z w x * lin m (d b) x.1) (μ k) := fun b =>
        ((f3 k).2 z w).integrable_mul (lin_mem (f3 k) (d b))
      rw [sum_congr rfl fun b _ => e b, ← integral_finsetSum _ fun b _ => (i b).const_mul _]
      have e2 : ∀ x, ∑ b, p b * (fn m z w x * lin m (d b) x.1) = 0 := fun x => by
        have : ∑ b, p b * (fn m z w x * lin m (d b) x.1) = fn m z w x * ∑ b, p b * lin m (d b) x.1 := by
          rw [mul_sum]; exact sum_congr rfl fun b _ => by ring
        rw [this, d0, mul_zero]
      simp only [e2, integral_zero]
    rw [sum_congr rfl fun b _ => a1 b, sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib, ← sum_mul, S.p1,
      ← mul_sum, a2, ← mul_sum, S.r0] at a
    have ge : M (k + 1) = ∫ x, fn m z w x ^ 2 ∂μ (k + 1) := by rw [hM]
    rw [ge, a, hR']; ring
  -- the error of the second moment
  obtain ⟨Q₀, hQ₀⟩ : ∃ Q₀, Q₀ = ∑ b, p b * (A * G (d b) + 2 * |r b z| * (A * √(G (d b)))) := ⟨_, rfl⟩
  have Q00 : 0 ≤ Q₀ := by
    rw [hQ₀]
    exact sum_nonneg fun b _ => mul_nonneg (S.p0 b) (by have := G0 (d b); positivity)
  have lk : ∀ k z, |∫ x, lin m z x.1 ∂μ k| ≤ A * γ ^ k * √(G z) := fun k z => by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, sq_sqrt (G0 z)]; exact (hc k z).1
  have err : ∀ k, |M (k + 1) - M k - R| ≤ Q₀ * γ ^ k := fun k => by
    rw [inc, hQ₀, sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => ?_)
    rw [abs_mul, abs_of_nonneg (S.p0 b), mul_assoc (p b)]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (S.p0 b)
    have a3 : |2 * r b z * ∫ x, lin m (d b) x.1 ∂μ k| ≤ 2 * |r b z| * (A * γ ^ k * √(G (d b))) := by
      rw [abs_mul, abs_mul, abs_two]
      exact mul_le_mul_of_nonneg_left (lk k (d b)) (by positivity)
    calc _ ≤ A * γ ^ k * G (d b) + 2 * |r b z| * (A * γ ^ k * √(G (d b))) := add_le_add (hc k (d b)).2 a3
      _ = _ := by ring
  have g1 : 0 < 1 - γ := by linarith
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = Q₀ / (1 - γ) := ⟨_, rfl⟩
  have Q0 : 0 ≤ Q := by rw [hQ]; positivity
  have tot : ∀ k : ℕ, |M k - M 0 - k * R| ≤ Q * (1 - γ ^ k) := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have e : M (k + 1) - M 0 - (k + 1 : ℕ) * R = (M (k + 1) - M k - R) + (M k - M 0 - k * R) := by push_cast; ring
      rw [e]
      have e2 : Q₀ * γ ^ k + Q * (1 - γ ^ k) = Q * (1 - γ ^ (k + 1)) := by rw [hQ, pow_succ]; field_simp; ring
      exact (abs_add_le _ _).trans ((add_le_add (err k) ih).trans e2.le)
  have M0 : 0 ≤ M 0 := by rw [hM]; exact integral_nonneg fun x => sq_nonneg _
  have DA : 0 ≤ (D₁ + A) * G (y - z) := mul_nonneg (add_nonneg D1 A0) (G0 _)
  refine ⟨c₀ + (M 0 + Q + 2 * c₁ + (D₁ + A) * G (y - z)), by positivity, fun k => ⟨(old k).1.trans (by linarith), ?_⟩⟩
  have a := sq_add (f3 k) z (y - z) w
  rw [add_sub_cancel] at a
  have b := abs_le.mp ((tot k).trans (mul_le_of_le_one_right Q0 (by have : 0 ≤ γ ^ k := by positivity
                                                                    linarith)))
  have c := abs_le.mp (h1 k)
  have v0 : 0 ≤ ∫ x, lin m (y - z) x.1 ^ 2 ∂μ k := integral_nonneg fun x => sq_nonneg _
  have Mk : M k = ∫ x, fn m z w x ^ 2 ∂μ k := by rw [hM]
  rw [a, ← Mk, abs_le]
  constructor <;> linarith [b.1, b.2, c.1, c.2, U k (y - z)]

/-- From the sum of `k` points to the average, in units of the cost, as in `CostLinear.to_average`. -/
theorem to_average {Y r V B C' : ℝ} (V0 : 0 < V) (B0 : 0 ≤ B) {k : ℕ} (hk : 0 < k) (hY : |Y - k * r| ≤ C') :
    |(k * B) * ((k : ℝ)⁻¹ ^ 2 * Y) / V - B * r / V| ≤ B * C' / V / k := by
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  have e1 : (k * B) * ((k : ℝ)⁻¹ ^ 2 * Y) / V - B * r / V = B / (k * V) * (Y - k * r) := by field_simp
  have f0 : 0 ≤ B / (k * V) := by positivity
  rw [e1, abs_mul, abs_of_nonneg f0]
  calc _ ≤ B / (k * V) * C' := mul_le_mul_of_nonneg_left hY f0
    _ = _ := by field_simp

end RTS.RvDRate
