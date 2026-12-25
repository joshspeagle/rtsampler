import Mathlib

/-!
# Comparing two Markov chains through one step (tool for `thm:aniso`)

`Op ν Φ φ x = ∫ φ (Φ x ω) dν(ω)` is the averaged step. If the cost `V` grows by at most the factor `1 + κ` plus `ε`
in one step of two chains with common noise, then `compare` bounds the difference of the two `n`-step averages.
-/

open MeasureTheory

namespace RTS.AnisoCompare

variable {X Y Ω : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Ω]

/-- The averaged step of the chain `x ↦ Φ x ω`, `ω ∼ ν`. -/
noncomputable def Op (ν : Measure Ω) (Φ : X → Ω → X) (φ : X → ℝ) (x : X) : ℝ := ∫ ω, φ (Φ x ω) ∂ν

/-- Measurable functions with the bound `B`. -/
structure Bd (φ : X → ℝ) (B : ℝ) : Prop where
  meas : Measurable φ
  bd : ∀ x, |φ x| ≤ B

variable {ν : Measure Ω} [IsProbabilityMeasure ν] {Φ : X → Ω → X} {Ψ : Y → Ω → Y} {φ : X → ℝ} {ψ : Y → ℝ} {B B' : ℝ}

theorem Bd.nn (h : Bd φ B) (x : X) : 0 ≤ B := (abs_nonneg _).trans (h.bd x)

theorem Bd.int (h : Bd φ B) (hΦ : Measurable fun p : X × Ω => Φ p.1 p.2) (x : X) : Integrable (fun ω => φ (Φ x ω)) ν :=
  Integrable.of_bound (h.meas.comp (hΦ.comp measurable_prodMk_left)).aestronglyMeasurable B
    (.of_forall fun ω => by rw [Real.norm_eq_abs]; exact h.bd _)

theorem Bd.op (h : Bd φ B) (hΦ : Measurable fun p : X × Ω => Φ p.1 p.2) : Bd (Op ν Φ φ) B where
  meas := ((h.meas.comp hΦ).stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
  bd x := by
    have h1 := norm_integral_le_of_norm_le_const (μ := ν) (f := fun ω => φ (Φ x ω)) (C := B)
      (.of_forall fun ω => by rw [Real.norm_eq_abs]; exact h.bd _)
    rwa [probReal_univ, mul_one, Real.norm_eq_abs] at h1

theorem Bd.iter (h : Bd φ B) (hΦ : Measurable fun p : X × Ω => Φ p.1 p.2) (n : ℕ) : Bd ((Op ν Φ)^[n] φ) B := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.op hΦ

/-- One step of the comparison. -/
theorem op_sub_le (hΦ : Measurable fun p : X × Ω => Φ p.1 p.2) (hΨ : Measurable fun p : Y × Ω => Ψ p.1 p.2)
    (h1 : Bd φ B) (h2 : Bd ψ B') {x : X} {y : Y} {U : Ω → ℝ} (iU : Integrable U ν)
    (h : ∀ ω, |φ (Φ x ω) - ψ (Ψ y ω)| ≤ U ω) : |Op ν Φ φ x - Op ν Ψ ψ y| ≤ ∫ ω, U ω ∂ν := by
  rw [Op, Op, ← integral_sub (h1.int hΦ x) (h2.int hΨ y), ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le iU (.of_forall fun ω => by rw [Real.norm_eq_abs]; exact h ω)

/-- Comparison over `n` steps with a sequence of costs. The one-step estimate is needed on the sets `S n` only, which the
first chain leaves by at most one level in each step. -/
theorem compare_seq (hΦ : Measurable fun p : X × Ω => Φ p.1 p.2) (hΨ : Measurable fun p : Y × Ω => Ψ p.1 p.2)
    (h1 : Bd φ B) (h2 : Bd ψ B') {S : ℕ → Set X} (maps : ∀ n x ω, x ∈ S (n + 1) → Φ x ω ∈ S n) {W : ℕ → X → Y → ℝ}
    {α β : ℝ} (α0 : 0 ≤ α)
    (hW : ∀ n x y, x ∈ S (n + 1) →
      Integrable (fun ω => W n (Φ x ω) (Ψ y ω)) ν ∧ ∫ ω, W n (Φ x ω) (Ψ y ω) ∂ν ≤ W (n + 1) x y)
    (h0 : ∀ x ∈ S 0, ∀ y, |φ x - ψ y| ≤ α * W 0 x y + β) (n : ℕ) :
    ∀ x ∈ S n, ∀ y, |(Op ν Φ)^[n] φ x - (Op ν Ψ)^[n] ψ y| ≤ α * W n x y + β := by
  induction n with
  | zero => intro x hx y; simpa using h0 x hx y
  | succ n ih =>
    intro x hx y
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    obtain ⟨iV, bV⟩ := hW n x y hx
    have iU : Integrable (fun ω => α * W n (Φ x ω) (Ψ y ω) + β) ν := (iV.const_mul _).add (integrable_const _)
    refine (op_sub_le hΦ hΨ (h1.iter hΦ n) (h2.iter hΨ n) iU fun ω => ih _ (maps n x ω hx) _).trans ?_
    rw [integral_add (iV.const_mul _) (integrable_const _), integral_const_mul, integral_const, probReal_univ, one_smul]
    have := mul_le_mul_of_nonneg_left bV α0
    linarith

/-- Comparison over `n` steps. The one-step estimate is needed on the sets `S n` only, which the first chain
leaves by at most one level in each step. -/
theorem compare (hΦ : Measurable fun p : X × Ω => Φ p.1 p.2) (hΨ : Measurable fun p : Y × Ω => Ψ p.1 p.2)
    (h1 : Bd φ B) (h2 : Bd ψ B') {S : ℕ → Set X} (maps : ∀ n x ω, x ∈ S (n + 1) → Φ x ω ∈ S n) {V : X → Y → ℝ}
    (V0 : ∀ x y, 0 ≤ V x y) {κ ε α β : ℝ} (κ0 : 0 ≤ κ) (ε0 : 0 ≤ ε) (α0 : 0 ≤ α)
    (hV : ∀ n x y, x ∈ S (n + 1) →
      Integrable (fun ω => V (Φ x ω) (Ψ y ω)) ν ∧ ∫ ω, V (Φ x ω) (Ψ y ω) ∂ν ≤ (1 + κ) * V x y + ε)
    (h0 : ∀ x ∈ S 0, ∀ y, |φ x - ψ y| ≤ α * V x y + β) (n : ℕ) :
    ∀ x ∈ S n, ∀ y, |(Op ν Φ)^[n] φ x - (Op ν Ψ)^[n] ψ y| ≤ α * (1 + κ) ^ n * (V x y + n * ε) + β := by
  intro x hx y
  have key := compare_seq hΦ hΨ h1 h2 maps (W := fun n x y => (1 + κ) ^ n * (V x y + n * ε)) α0
    (fun n x y hx => by
      obtain ⟨iV, bV⟩ := hV n x y hx
      refine ⟨(iV.add (integrable_const _)).const_mul _, ?_⟩
      rw [integral_const_mul, integral_add iV (integrable_const _), integral_const, probReal_univ, one_smul]
      have v0 := V0 x y
      have n0 : (0 : ℝ) ≤ n * ε := by positivity
      have e2 : ∫ ω, V (Φ x ω) (Ψ y ω) ∂ν + n * ε ≤ (1 + κ) * (V x y + (n + 1) * ε) := by nlinarith
      have e3 := mul_le_mul_of_nonneg_left e2 (by positivity : 0 ≤ (1 + κ) ^ n)
      push_cast
      rw [pow_succ]
      linarith) (β := β) (fun x hx y => by simpa using h0 x hx y) n x hx y
  linarith

/-- Close functions stay close under the chain. -/
theorem iter_close {φ' : X → ℝ} (hΦ : Measurable fun p : X × Ω => Φ p.1 p.2) (h1 : Bd φ B) (h2 : Bd φ' B') {c : ℝ}
    (h : ∀ x, |φ x - φ' x| ≤ c) (n : ℕ) (x : X) : |(Op ν Φ)^[n] φ x - (Op ν Φ)^[n] φ' x| ≤ c := by
  induction n generalizing x with
  | zero => exact h x
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have := op_sub_le hΦ hΦ (h1.iter hΦ n) (h2.iter hΦ n) (integrable_const (μ := ν) c) (x := x) (y := x) fun ω => ih _
    simpa using this

/-- From mean squares to Lipschitz functions. -/
theorem lip_of_sq {L W Z : ℝ} (L0 : 0 ≤ L) (W0 : 0 ≤ W)
    (h : ∀ α β, 0 ≤ α → (∀ d, 0 ≤ d → L * d ≤ α * d ^ 2 + β) → Z ≤ α * W + β) : Z ≤ L * √W := by
  have key : ∀ η, 0 < η → Z ≤ L / (2 * η) * W + L * η / 2 := fun η hη => h _ _ (by positivity) fun d _ => by
    have e : L / (2 * η) * d ^ 2 + L * η / 2 - L * d = L / (2 * η) * (d - η) ^ 2 := by field_simp; ring
    have : 0 ≤ L / (2 * η) * (d - η) ^ 2 := by positivity
    linarith
  rcases W0.eq_or_lt with rfl | hW
  · rw [Real.sqrt_zero, mul_zero]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h1 := key (ε / (L + 1)) (by positivity)
    have h2 : L * (ε / (L + 1)) ≤ ε := by rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
    linarith
  · have h1 := key (√W) (Real.sqrt_pos.mpr hW)
    have e : L / (2 * √W) * W = L * √W / 2 := by
      have := Real.sq_sqrt W0
      field_simp
      nlinarith
    linarith

end RTS.AnisoCompare
