import RTS.Accuracy.Blocks.SparseRegression
import RTS.Accuracy.Blocks.LocalInteractions

/-!
# Sparse logistic regression and a chain (paper: text after `thm:delocal`)

Logistic regression with a Gaussian prior of precision `λ`. Every datum contains at most `k` parameters, and every parameter occurs in at most
`q` data.
* `ridge_local`: sparse data give local interactions (`BlkLocal.Local`) for every `λ > 0`.
* `sparse_logistic`: the bias of Algorithm 2 for numbers `a j` that bound the velocity gradient. The bound contains `∑ a j`, `λ`, `k`, `q`
  and the quotient `n / B` of the number of data and the size of the batch.
* `weak_logistic`: for `λ > q (k - 1) / 4` such numbers exist with a sum that contains only `λ`, `k`, `q` and the constants of `f`.
* `local_logistic`: for every `λ > 0` the numbers `(2 L / λ) θ ^ δ j` have this property, where `δ` is a distance between the parameters.
* `chain`: `D + 3` parameters, and the datum `i` compares the parameters `i` and `i + 1`. The bound holds for every `D` and every `λ > 0`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff

namespace RTS.BlkChain

open StepExpansion BiasFormula MinibatchBias BatchVar ExplAlgo NfxBias AlgoTwo TargetLaw BlkGeom BlkEntry BlkSparse BlkEx BlkOwn BlkDeloc
  BlkLocal BlkWeight
open LogisticBias (full err)
open ChainStep (Pk)
open CutSharp (nv Rb pp Kx BD)

/-! ### Two derivatives of the logistic function -/

theorem lin (y t : ℝ) : HasDerivAt (fun t => -(y * t)) (-y) t := by
  have := ((hasDerivAt_id t).const_mul y).neg
  rw [mul_one] at this
  exact this

theorem sig_lin (y t : ℝ) : HasDerivAt (fun t => sigmoid (-(y * t))) (sigmoid (-(y * t)) * (1 - sigmoid (-(y * t))) * (-y)) t := by
  have g : HasDerivAt sigmoid (sigmoid (-(y * t)) * (1 - sigmoid (-(y * t)))) ((fun t => -(y * t)) t) := hasDerivAt_sigmoid (-(y * t))
  exact HasDerivAt.comp (h₂ := sigmoid) (h := fun t => -(y * t)) t g (lin y t)

theorem sig_one (y t : ℝ) : HasDerivAt (fun t => sigmoid (-(y * t)) * y) (-(sigmoid (-(y * t)) * (1 - sigmoid (-(y * t)))) * y ^ 2) t := by
  exact ((sig_lin y t).mul_const y).congr_deriv (by ring)

theorem sig_two (y t : ℝ) : HasDerivAt (fun t => -(sigmoid (-(y * t)) * (1 - sigmoid (-(y * t)))) * y ^ 2)
    (sigmoid (-(y * t)) * (1 - sigmoid (-(y * t))) * (1 - 2 * sigmoid (-(y * t))) * y ^ 3) t := by
  have g := sig_lin y t
  exact ((g.mul (g.const_sub 1)).neg.mul_const (y ^ 2)).congr_deriv (by ring)

/-- The second derivative of the logistic function is at most `1 / 10`. -/
theorem sig_two_le (t : ℝ) : |sigmoid t * (1 - sigmoid t) * (1 - 2 * sigmoid t)| ≤ 1 / 10 := by
  obtain ⟨p, hp⟩ : ∃ p, p = sigmoid t := ⟨_, rfl⟩
  have p0 : 0 ≤ p := hp ▸ sigmoid_nonneg t
  have p1 : p ≤ 1 := hp ▸ sigmoid_le_one t
  rw [← hp]
  refine abs_le.mpr ⟨?_, ?_⟩
  · nlinarith [mul_nonneg (by linarith : 0 ≤ 2 * p - 1 + 1.154) (sq_nonneg (2 * p - 1 - 0.577))]
  · nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - 2 * p + 1.154) (sq_nonneg (1 - 2 * p - 0.577))]

/-- The bounds for the functions of logistic regression with labels `±1`. -/
theorem sig_abs {ι : Type*} {y : ι → ℝ} (hy : ∀ i, |y i| = 1) (i : ι) (t : ℝ) : |sigmoid (-(y i * t)) * y i| ≤ 1 := by
  rw [abs_mul, hy, mul_one, abs_of_nonneg (sigmoid_nonneg _)]; exact sigmoid_le_one _

theorem sig_one_le {ι : Type*} {y : ι → ℝ} (hy : ∀ i, |y i| = 1) (i : ι) (t : ℝ) :
    -(1 / 4) ≤ -(sigmoid (-(y i * t)) * (1 - sigmoid (-(y i * t)))) * y i ^ 2 ∧
      -(sigmoid (-(y i * t)) * (1 - sigmoid (-(y i * t)))) * y i ^ 2 ≤ 0 := by
  obtain ⟨h1, h2⟩ := RateExample.quarter (-(y i * t))
  rw [← sq_abs (y i), hy, one_pow, mul_one]; exact ⟨by linarith, by linarith⟩

theorem sig_two_abs {ι : Type*} {y : ι → ℝ} (hy : ∀ i, |y i| = 1) (i : ι) (t : ℝ) :
    |sigmoid (-(y i * t)) * (1 - sigmoid (-(y i * t))) * (1 - 2 * sigmoid (-(y i * t))) * y i ^ 3| ≤ 1 / 10 := by
  rw [abs_mul, abs_pow, hy, one_pow, mul_one]; exact sig_two_le _

section logistic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {α : Type*} [Fintype α] [DecidableEq α]
  {e : OrthonormalBasis α ℝ E} {ι : Type*} [Fintype ι] {a : ι → E} {k q : ℕ}

/-- The square of `a i · u`, summed over the data. -/
theorem data_sq (H : Sparse e a k q) (u : E) : ∑ i, ⟪a i, u⟫ ^ 2 ≤ q * k * ‖u‖ ^ 2 := by
  have one : ∀ i, ⟪a i, u⟫ ^ 2 ≤ k * ∑ j, |⟪a i, e j⟫| * ⟪e j, u⟫ ^ 2 := fun i => by
    rw [← e.sum_inner_mul_inner (a i) u]
    refine (sum_sq_le_sum_mul_sum_of_sq_le_mul univ (r := fun j => ⟪a i, e j⟫ * ⟪e j, u⟫) (f := fun j => |⟪a i, e j⟫|)
      (g := fun j => |⟪a i, e j⟫| * ⟪e j, u⟫ ^ 2) (fun j _ => abs_nonneg _) (fun j _ => by positivity)
      fun j _ => le_of_eq (by rw [mul_pow, ← mul_assoc, abs_mul_abs_self, pow_two ⟪a i, e j⟫])).trans ?_
    exact mul_le_mul_of_nonneg_right (H.sum_row i) (sum_nonneg fun j _ => by positivity)
  refine (sum_le_sum fun i _ => one i).trans ?_
  rw [← mul_sum, Finset.sum_comm]
  have : ∑ j, ∑ i, |⟪a i, e j⟫| * ⟪e j, u⟫ ^ 2 ≤ q * ‖u‖ ^ 2 := by
    rw [← e.sum_sq_inner_right u, mul_sum]
    exact sum_le_sum fun j _ => by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (H.sum_col j) (sq_nonneg _)
  exact (mul_le_mul_of_nonneg_left this (Nat.cast_nonneg k)).trans_eq (by ring)

/-- **Sparse data give local interactions.** The number `δ j` is a distance of the parameter `j`, and the distances of two parameters in one
datum differ by at most one. -/
theorem ridge_local [Nonempty ι] (H : Sparse e a k q) {g g' g'' : ι → ℝ → ℝ} (h1 : ∀ i t, HasDerivAt (g i) (g' i t) t)
    (h2 : ∀ i t, HasDerivAt (g' i) (g'' i t) t) {c₂ c₃ lam : ℝ} (b0 : ∀ i t, |g i t| ≤ 1) (b1 : ∀ i t, -c₂ ≤ g' i t ∧ g' i t ≤ 0)
    (b2 : ∀ i t, |g'' i t| ≤ c₃) {δ : α → ℕ} (hδ : ∀ i j l, ⟪a i, e j⟫ ≠ 0 → ⟪a i, e l⟫ ≠ 0 → δ j ≤ δ l + 1) :
    Local (co e) (full (fun i x => g i ⟪a i, x⟫ • a i) lam) lam (lam + c₂ * q * k) (c₂ * q * (k - 1))
      (fun j l => c₂ * ∑ i, |⟪a i, e j⟫| * |⟪a i, e l⟫|) δ := by
  have W := (ridge_entries H h1 h2 b0 b1 b2 (lam := lam) (B := 1) one_pos).weak
  have d : ∀ x u, -⟪fderiv ℝ (full (fun i x => g i ⟪a i, x⟫ • a i) lam) x u, u⟫ = lam * ‖u‖ ^ 2 + ∑ i, -g' i ⟪a i, x⟫ * ⟪a i, u⟫ ^ 2 :=
    fun x u => by
      rw [(ridge_one h1 x).fderiv]
      simp only [_root_.sub_apply, _root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
        ContinuousLinearMap.id_apply, inner_sub_left, sum_inner, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq, neg_mul,
        sum_neg_distrib, pow_two]
      ring
  refine ⟨fun x u => ?_, fun x u => ?_, W.nonneg, fun j l => by simp only [mul_comm |⟪a _, e j⟫|], W.off, W.row, fun j l _ h => ?_⟩
  · rw [d]
    have : 0 ≤ ∑ i, -g' i ⟪a i, x⟫ * ⟪a i, u⟫ ^ 2 := sum_nonneg fun i _ => mul_nonneg (by linarith [(b1 i ⟪a i, x⟫).2]) (sq_nonneg _)
    linarith
  · rw [d]
    have c0 : 0 ≤ c₂ := by obtain ⟨i₀⟩ := ‹Nonempty ι›; linarith [(b1 i₀ 0).1, (b1 i₀ 0).2]
    have : ∑ i, -g' i ⟪a i, x⟫ * ⟪a i, u⟫ ^ 2 ≤ c₂ * ∑ i, ⟪a i, u⟫ ^ 2 := by
      rw [mul_sum]
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (by linarith [(b1 i ⟪a i, x⟫).1]) (sq_nonneg _)
    have h2 := mul_le_mul_of_nonneg_left (data_sq H u) c0
    linarith
  · by_contra c
    refine h ?_
    rw [Finset.sum_eq_zero, mul_zero]
    intro i _
    rcases eq_or_ne ⟪a i, e j⟫ 0 with o | o
    · rw [o, abs_zero, zero_mul]
    · rcases eq_or_ne ⟪a i, e l⟫ 0 with o' | o'
      · rw [o', abs_zero, mul_zero]
      · exact absurd (hδ i j l o o') c

variable [Nonempty ι] {y : ι → ℝ} {lam γ κ : ℝ}

/-- The conditions of `BlkEntry.Entries` for sparse logistic regression. -/
theorem logistic_entries (H : Sparse e a k q) (hy : ∀ i, |y i| = 1) {B : ℝ} (B0 : 0 < B) :
    Entries e (full (fun i => LogisticBias.score (a i) (y i)) lam) (fun _ : ι => (Fintype.card ι : ℝ)⁻¹)
      (fun i x => err (fun i => LogisticBias.score (a i) (y i)) i x) B lam (lam + 1 / 4 * q) (1 / 4 * q * (k - 1)) (1 / 10 * q * k ^ 2)
      (2 * (Fintype.card ι / B) * q * k) (8 * (Fintype.card ι / B) ^ 2 * q * k ^ 2) (fun j l => 1 / 4 * ∑ i, |⟪a i, e j⟫| * |⟪a i, e l⟫|)
      (fun j l => (Fintype.card ι * ∑ i, |⟪a i, e j⟫| * |⟪a i, e l⟫| + (∑ i, |⟪a i, e j⟫|) * ∑ i, |⟪a i, e l⟫|) / B) :=
  ridge_entries H (fun i t => sig_one (y i) t) (fun i t => sig_two (y i) t) (sig_abs hy) (sig_one_le hy) (sig_two_abs hy) B0

variable [MeasurableSpace E] [BorelSpace E]

omit [Nonempty ι] [MeasurableSpace E] [BorelSpace E] in
/-- The potential of logistic regression. -/
theorem logistic_pot (a : ι → E) (y : ι → ℝ) (l0 : 0 < lam) :
    Pot (fun x => ∑ i, log (1 + exp (-(y i * ⟪a i, x⟫))) + lam / 2 * ‖x‖ ^ 2) (full (fun i => LogisticBias.score (a i) (y i)) lam) :=
  pot_bounded (l := fun i => LogisticBias.loss (a i) (y i)) (fun _ => LogisticBias.loss_smooth _ _) (fun i => LogisticBias.score_bd (a i) (y i))
    (fun _ => LogisticBias.loss_grad _ _) l0

/-- **Weak interactions.** If `lam > q (k - 1) / 4` and `γ² ≥ 4 lam + q / 2`, then every function `f` that changes by at most
`∑ l j |x_j - y_j|` has numbers `a j` that bound the derivatives `∂φ / ∂v_j` of its solutions, and their sum is at most
`(∑ l j) / (lam - q (k - 1) / 4)`. -/
theorem weak_logistic (H : Sparse e a k q) (hy : ∀ i, |y i| = 1) (hl : q * (k - 1) / 4 < lam) (γ0 : 0 < γ)
    (hγ : 4 * lam + q / 2 ≤ γ ^ 2) {f : E → ℝ} {l : α → ℝ} (hf : Test (fun z : E × E => ‖z‖ ^ 2) {0} fun z : E × E => f z.1)
    (l0 : ∀ j, 0 ≤ l j) (hL : ∀ x z, |f z - f x| ≤ ∑ j, l j * |⟪e j, z - x⟫|) :
    ∃ b : α → ℝ, Loc (co e) (full (fun i => LogisticBias.score (a i) (y i)) lam) γ f b ∧
      ∑ j, b j ≤ (∑ j, l j) / (lam - q * (k - 1) / 4) := by
  have k1 : (0 : ℝ) ≤ k - 1 := by have : (1 : ℝ) ≤ k := by exact_mod_cast H.one
                                  linarith
  have p0 : 0 < lam := lt_of_le_of_lt (by positivity) hl
  obtain ⟨b, h, s⟩ := entry_weak (logistic_pot a y p0) (logistic_entries H hy one_pos) p0 (by linarith) γ0 (by linarith) hf l0 hL
  exact ⟨b, h, s.trans_eq (by ring)⟩

/-- **Local interactions, for every `lam > 0`.** The distances `δ` of two parameters in one datum differ by at most one, and `f` is
`L`-Lipschitz and depends only on the parameters with the distance zero. If `γ² ≥ 4 lam + q k / 2` and
`q (k - 1) (1 - θ) ≤ 2 lam θ`, then the numbers `(2 L / lam) θ ^ δ j` bound the derivatives `∂φ / ∂v_j` of the solutions. -/
theorem local_logistic (H : Sparse e a k q) (hy : ∀ i, |y i| = 1) (p0 : 0 < lam) (γ0 : 0 < γ) (hγ : 4 * lam + q * k / 2 ≤ γ ^ 2)
    {δ : α → ℕ} (hδ : ∀ i j l, ⟪a i, e j⟫ ≠ 0 → ⟪a i, e l⟫ ≠ 0 → δ j ≤ δ l + 1) {θ L : ℝ} (θ0 : 0 < θ) (θ1 : θ ≤ 1)
    (hθ : q * (k - 1) * (1 - θ) ≤ 2 * lam * θ) (L0 : 0 ≤ L) {f : E → ℝ} (hf : Test (fun z : E × E => ‖z‖ ^ 2) {0} fun z : E × E => f z.1)
    (hL : ∀ x z, |f z - f x| ≤ L * √(∑ j with δ j = 0, ⟪e j, z - x⟫ ^ 2)) :
    Loc (co e) (full (fun i => LogisticBias.score (a i) (y i)) lam) γ f fun j => 2 * L / lam * θ ^ δ j := by
  have W := ridge_local (lam := lam) H (fun i t => sig_one (y i) t) (fun i t => sig_two (y i) t) (sig_abs hy) (sig_one_le hy)
    (sig_two_abs hy) hδ
  refine loc_local (logistic_pot a y p0) co_split W p0 θ0 θ1 (by linarith) γ0 (by linarith) L0 hf fun x z => ?_
  simpa only [co_norm, sq_abs] using hL x z

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- **The bias of Algorithm 2 for sparse logistic regression** with labels `±1` and a Gaussian prior of precision `lam`. Every datum contains
at most `k` parameters, every parameter occurs in at most `q` data, and the entries of the data are at most one in absolute value. The numbers
`b j` bound the derivatives `∂φ / ∂v_j` of the solutions for `f`. Apart from their sum, the bounds contain `lam`, `k`, `q` and `R = n / B`,
where `n` is the number of data and `B` the size of the batch. The law `ν` of the batch consists of `B` uniform draws. -/
theorem sparse_logistic (H : Sparse e a k q) (hy : ∀ i, |y i| = 1) (p0 : 0 < lam) (γ0 : 0 < γ)
    (κ0 : 0 < κ) (hN : 2 ≤ Fintype.card J) {R : ℝ} (hR : R = Fintype.card ι / (2 * Fintype.card J))
    [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))] :
    ∃ ν : Measure ((J → ι) × (J → ι)), IsProbabilityMeasure ν ∧ (∀ b, ν.real {b} = pp (pr fun _ : ι => (Fintype.card ι : ℝ)⁻¹) b) ∧
    ∃ h₁, 0 < h₁ ∧ (∀ h, 0 < h → h ≤ h₁ →
        One {0} (Pk (full (fun i => LogisticBias.score (a i) (y i)) lam)
          (fun b x => nv (av fun i => err (fun i => LogisticBias.score (a i) (y i)) i x) b) ν
          (Kx κ fun (b : J → ι) x => Rb (fun i => err (fun i => LogisticBias.score (a i) (y i)) i x) 1 b) γ h) ∧
        One {0} (fullG (full (fun i => LogisticBias.score (a i) (y i)) lam) γ h)) ∧
    ∀ (f : E → ℝ) (b : α → ℝ), Test (fun z : E × E => ‖z‖ ^ 2) {0} (fun z : E × E => f z.1) →
      Loc (co e) (full (fun i => LogisticBias.score (a i) (y i)) lam) γ f b → ∃ b₀ b₁ : ℝ,
        Order2 {0} (volume.tilted fun x => -(∑ i, log (1 + exp (-(y i * ⟪a i, x⟫))) + lam / 2 * ‖x‖ ^ 2))
          (fullG (full (fun i => LogisticBias.score (a i) (y i)) lam) γ) h₁ f b₀ ∧
        Order2 {0} (volume.tilted fun x => -(∑ i, log (1 + exp (-(y i * ⟪a i, x⟫))) + lam / 2 * ‖x‖ ^ 2))
          (Pk (full (fun i => LogisticBias.score (a i) (y i)) lam)
            (fun b x => nv (av fun i => err (fun i => LogisticBias.score (a i) (y i)) i x) b) ν
            (Kx κ fun (b : J → ι) x => Rb (fun i => err (fun i => LogisticBias.score (a i) (y i)) i x) 1 b) γ) h₁ f b₁ ∧
        |b₁ - b₀| ≤ (∑ j, b j) * (R * q * k / 2 * √(lam + q / 4) + 8 * √2 / 3 * (R ^ 2 * q * k ^ 2)) ∧
        |b₁| ≤ (∑ j, b j) * ((lam + q * k / 4 + 2 * R * q * k) / 4 * √(lam + q / 4) + (1 / 8 + √2 / 24) * (q * k ^ 2 / 10) +
          8 * √2 / 3 * (R ^ 2 * q * k ^ 2)) := by
  have M0 : 0 < lam + 1 / 4 * q := by positivity
  have B0 : (0 : ℝ) < 2 * Fintype.card J := by
    have : (0 : ℝ) < Fintype.card J := by exact_mod_cast (by omega : 0 < Fintype.card J)
    positivity
  obtain ⟨w1, hξ, mz⟩ := uniform_err fun i => LogisticBias.score_bd (a i) (y i)
  have w0 : ∀ _ : ι, 0 ≤ (Fintype.card ι : ℝ)⁻¹ := fun _ => by positivity
  have pp0 : ∀ b : (J → ι) × (J → ι), 0 ≤ pp (pr fun _ : ι => (Fintype.card ι : ℝ)⁻¹) b := fun b =>
    mul_nonneg (prod_nonneg fun j _ => w0 (b.1 j)) (prod_nonneg fun j _ => w0 (b.2 j))
  have pr1 : ∑ β : J → ι, pr (fun _ : ι => (Fintype.card ι : ℝ)⁻¹) β = 1 := pr_sum w1
  have pp1 : ∑ b : (J → ι) × (J → ι), pp (pr fun _ : ι => (Fintype.card ι : ℝ)⁻¹) b = 1 := by
    simp only [pp, Fintype.sum_prod_type, ← mul_sum, pr1, mul_one]
  obtain ⟨ν, hν, h⟩ := CutSharp.law_batch pp0 pp1
  obtain ⟨h₁, h10, O, F⟩ := entry_bias (κ := κ) (logistic_pot a y p0) (logistic_entries (B := 2 * Fintype.card J) H hy B0) p0 M0 γ0 κ0 hN w0
    w1 hξ mz h
  refine ⟨ν, hν, h, h₁, h10, O, fun f b hf hb => ?_⟩
  obtain ⟨b₀, b₁, o₀, o, i1, i2⟩ := F f b hf hb
  refine ⟨b₀, b₁, o₀, o, i1.trans_eq ?_, i2.trans_eq ?_⟩
  · rw [← hR, show lam + 1 / 4 * (q : ℝ) = lam + q / 4 by ring]; ring
  · rw [← hR, show lam + 1 / 4 * (q : ℝ) = lam + q / 4 by ring]; ring

end logistic

/-! ### The chain -/

/-- The datum `i` compares the parameters `i` and `i + 1`. -/
noncomputable def link (D : ℕ) (i : Fin (D + 2)) : EuclideanSpace ℝ (Fin (D + 3)) :=
  EuclideanSpace.single i.castSucc 1 - EuclideanSpace.single i.succ 1

theorem link_in (D : ℕ) (i : Fin (D + 2)) (j : Fin (D + 3)) :
    ⟪link D i, EuclideanSpace.basisFun (Fin (D + 3)) ℝ j⟫ = (if j = i.castSucc then 1 else 0) - if j = i.succ then 1 else 0 := by
  rw [link, inner_sub_left, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right]
  simp

theorem link_ne {D : ℕ} {i : Fin (D + 2)} {j : Fin (D + 3)} (h : ⟪link D i, EuclideanSpace.basisFun (Fin (D + 3)) ℝ j⟫ ≠ 0) :
    (j : ℕ) = i ∨ (j : ℕ) = i + 1 := by
  rw [link_in] at h
  by_contra c
  push Not at c
  refine h ?_
  rw [ite_eq_right (fun h => c.1 (by rw [h]; simp)), ite_eq_right (fun h => c.2 (by rw [h]; simp)), sub_zero]

/-- **The data of the chain are sparse**, with `k = q = 2`. -/
theorem link_sparse (D : ℕ) : Sparse (EuclideanSpace.basisFun (Fin (D + 3)) ℝ) (link D) 2 2 where
  one := by norm_num
  le i j := by rw [link_in]; split_ifs <;> norm_num
  row i := by
    refine (card_le_card (t := {i.castSucc, i.succ}) fun j hj => ?_).trans card_le_two
    rcases link_ne (mem_filter.mp hj).2 with h | h
    · exact mem_insert.mpr (.inl (Fin.ext (by simpa using h)))
    · exact mem_insert_of_mem (mem_singleton.mpr (Fin.ext (by simpa using h)))
  col j := by
    have h : (univ.filter fun i => ⟪link D i, EuclideanSpace.basisFun (Fin (D + 3)) ℝ j⟫ ≠ 0).card ≤ ({(j : ℕ), (j : ℕ) - 1} : Finset ℕ).card := by
      refine card_le_card_of_injOn (fun i => (i : ℕ)) (fun i hi => ?_) (fun i _ i' _ h => Fin.ext h)
      rcases link_ne (mem_filter.mp hi).2 with h | h
      · exact mem_insert.mpr (.inl h.symm)
      · exact mem_insert_of_mem (mem_singleton.mpr (by change (i : ℕ) = j - 1; omega))
    exact h.trans card_le_two

/-- **A bound for every dimension.** The chain has `D + 3` parameters and `D + 2` comparisons of neighbours, with any labels `±1`, and the
function `f` depends on the parameter `j₀` and is `L`-Lipschitz. For every `lam > 0` and every `γ` with `γ² ≥ 4 lam + 2` the leading bias has a
bound that contains `L`, `lam` and the quotient `R` of the number of data and the size of the batch. The number of parameters does not
enter. -/
theorem chain (D : ℕ) {y : Fin (D + 2) → ℝ} (hy : ∀ i, |y i| = 1) {lam γ κ R : ℝ} (p0 : 0 < lam) (γ0 : 0 < γ) (hγ : 4 * lam + 2 ≤ γ ^ 2)
    (κ0 : 0 < κ) {J : Type*} [Fintype J] [DecidableEq J] (hN : 2 ≤ Fintype.card J) (hR : R = (D + 2) / (2 * Fintype.card J))
    [MeasurableSpace (J → Fin (D + 2))] [MeasurableSingletonClass ((J → Fin (D + 2)) × (J → Fin (D + 2)))] :
    ∃ ν : Measure ((J → Fin (D + 2)) × (J → Fin (D + 2))), IsProbabilityMeasure ν ∧
      (∀ b, ν.real {b} = pp (pr fun _ : Fin (D + 2) => (Fintype.card (Fin (D + 2)) : ℝ)⁻¹) b) ∧
    ∃ h₁, 0 < h₁ ∧ ∀ (f : EuclideanSpace ℝ (Fin (D + 3)) → ℝ) (L : ℝ) (j₀ : Fin (D + 3)),
      Test (fun z : EuclideanSpace ℝ (Fin (D + 3)) × EuclideanSpace ℝ (Fin (D + 3)) => ‖z‖ ^ 2) {0} (fun z => f z.1) → 0 ≤ L →
      (∀ x z, |f z - f x| ≤ L * |z j₀ - x j₀|) → ∃ b : ℝ,
        Order2 {0} (volume.tilted fun x => -(∑ i, log (1 + exp (-(y i * ⟪link D i, x⟫))) + lam / 2 * ‖x‖ ^ 2))
          (Pk (full (fun i => LogisticBias.score (link D i) (y i)) lam)
            (fun b x => nv (av fun i => err (fun i => LogisticBias.score (link D i) (y i)) i x) b) ν
            (Kx κ fun (b : J → Fin (D + 2)) x => Rb (fun i => err (fun i => LogisticBias.score (link D i) (y i)) i x) 1 b) γ) h₁ f b ∧
        |b| ≤ 4 * L * (1 + lam) / lam ^ 2 *
          ((lam + 1 + 8 * R) / 4 * √(lam + 1 / 2) + (1 / 10 + √2 / 30) + 64 * √2 / 3 * R ^ 2) := by
  obtain ⟨ν, hν, h, h₁, h10, -, F⟩ := sparse_logistic (J := J) (κ := κ) (γ := γ) (lam := lam) (R := R) (link_sparse D) hy p0 γ0 κ0 hN
    (by rw [hR]; simp)
  refine ⟨ν, hν, h, h₁, h10, fun f L j₀ hf L0 hL => ?_⟩
  let δ : Fin (D + 3) → ℕ := fun j => ((j : ℕ) - j₀) + ((j₀ : ℕ) - j)
  have hδ : ∀ i j l, ⟪link D i, EuclideanSpace.basisFun (Fin (D + 3)) ℝ j⟫ ≠ 0 →
      ⟪link D i, EuclideanSpace.basisFun (Fin (D + 3)) ℝ l⟫ ≠ 0 → δ j ≤ δ l + 1 := fun i j l h1 h2 => by
    have a1 := link_ne h1
    have a2 := link_ne h2
    simp only [δ]; omega
  have δ0 : ∀ j, δ j = 0 ↔ j = j₀ := fun j => by
    constructor
    · intro h; exact Fin.ext (by simp only [δ] at h; omega)
    · intro h; rw [h]; simp [δ]
  have loc := local_logistic (γ := γ) (L := L) (link_sparse D) hy p0 γ0 (by push_cast; linarith) hδ (θ := 1 / (1 + lam)) (by positivity)
    (by rw [div_le_one (by positivity)]; linarith) (by push_cast; field_simp; linarith) L0 hf fun x z => by
      refine (hL x z).trans_eq ?_
      have : (univ.filter fun j => δ j = 0) = {j₀} := by ext j; simp [δ0]
      rw [this, sum_singleton, sqrt_sq_eq_abs, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
      simp
  obtain ⟨-, b, -, o, -, i⟩ := F f _ hf loc
  refine ⟨b, o, i.trans ?_⟩
  have two : ∀ k, ((univ.filter fun j => δ j = k).card : ℝ) ≤ 2 := fun k => by
    have h : (univ.filter fun j => δ j = k).card ≤ ({(j₀ : ℕ) + k, (j₀ : ℕ) - k} : Finset ℕ).card := by
      refine card_le_card_of_injOn (fun j => (j : ℕ)) (fun j hj => ?_) (fun i _ i' _ h => Fin.ext h)
      have h := (mem_filter.mp hj).2
      simp only [δ] at h
      simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
      omega
    exact_mod_cast h.trans card_le_two
  have s := sum_const_dist two (q := 1 / (1 + lam)) (by positivity) (by rw [div_lt_one (by positivity)]; linarith)
  have R0 : 0 ≤ R := by rw [hR]; positivity
  have s' : ∑ j, 2 * L / lam * (1 / (1 + lam)) ^ δ j ≤ 4 * L * (1 + lam) / lam ^ 2 := by
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left s (by positivity)).trans_eq ?_
    have e : 1 - 1 / (1 + lam) = lam / (1 + lam) := by field_simp; ring
    rw [e]; field_simp; ring
  refine (mul_le_mul_of_nonneg_right s' (by positivity)).trans_eq ?_
  push_cast
  ring_nf

end RTS.BlkChain
