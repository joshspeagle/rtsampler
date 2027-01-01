import RTS.Accuracy.Blocks.SparseRegression

/-!
# Sparse logistic regression (paper: text after `thm:delocal`)

Logistic regression with a Gaussian prior of precision `λ`. Every datum contains at most `k` parameters, and every parameter occurs in at most
`q` data.
* `sparse_logistic`: the bias of Algorithm 2 for numbers `a j` that bound the velocity gradient. The bound contains `∑ a j`, `λ`, `k`, `q`
  and the quotient `n / B` of the number of data and the size of the batch.
* `weak_logistic`: for `λ > q (k - 1) / 4` such numbers exist with a sum that contains only `λ`, `k`, `q` and the constants of `f`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff

namespace RTS.BlkChain

open StepExpansion BiasFormula MinibatchBias BatchVar ExplAlgo NfxBias AlgoTwo TargetLaw BlkGeom BlkEntry BlkSparse BlkEx BlkOwn BlkDeloc
  BlkWeight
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

end RTS.BlkChain
