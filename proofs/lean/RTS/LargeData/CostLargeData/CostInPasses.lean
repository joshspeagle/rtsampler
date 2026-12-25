import RTS.LargeData.CostLargeData.CostLargeDataTheorem

/-!
# The cost of an effective sample in passes through the data (paper: `cor:ld-cost`)

Let `H` be the mean of the Hessians at the mode `m`, and let `F = N⁻¹ ∑ i, ∇L i (m) ∇L i (m)ᵀ` be the empirical Fisher information there. For many data the cost of the noise of single data is `N φ(w)` up to a multiple of `√N`, where
`φ(w) = w · H⁻¹ F H⁻¹ w / (w · H⁻¹ w)`. So one effective sample along `w` costs about `φ(w)` passes through the data, up to the factor of the cost law. If `F = H`, then `φ(w) = 1`.

* `passes`: the number `φ(w)`. `passes_size`: it is between `ς / κ` and `κ² / l`. `passes_one`: the case `F = H`.
* `noise_passes`: the cost of the noise in terms of `φ(w)`.
* `InPasses`, `of_bounds`, `main`: the cost of an effective sample in terms of `φ(w)`.
-/

open Finset Real MeasureTheory Measure ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.BigCostPass

open BigDefs BigDataBall BatchVar HalvesRule
open BigCost (IsCost Bounds Size noise)
open CutSharp (pp)
open CostHalves (Limit Within lam)
open CostLaw (unit)

section algebra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι]

/-- **The number of passes through the data that the noise of single data costs for one effective sample along `w`.** `K` is the inverse of the mean `H` of the Hessians at the mode `m`. The number is `w · H⁻¹ F H⁻¹ w / (w · H⁻¹ w)` with the
empirical Fisher information `F = N⁻¹ ∑ i, ∇L i (m) ∇L i (m)ᵀ`. -/
noncomputable def passes (g : ι → E → E) (m : E) (K : E →L[ℝ] E) (w : E) : ℝ := (Fintype.card ι : ℝ)⁻¹ * (∑ i, ⟪g i m, K w⟫ ^ 2) / ⟪w, K w⟫

variable {g : ι → E → E} {m q₀ : E} {H I K : E →L[ℝ] E} {κ l ς r C₀ : ℝ}

/-- The inverse of `H` is `N` times the inverse of `N H`. -/
theorem inv_scale (D : Data g m H κ l ς r) (HI : ∀ x, ((Fintype.card ι : ℝ) • H) (I x) = x) (HK : ∀ x, H (K x) = x) (x : E) : K x = (Fintype.card ι : ℝ) • I x := by
  by_contra k
  have p : 0 < ⟪H (K x - (Fintype.card ι : ℝ) • I x), K x - (Fintype.card ι : ℝ) • I x⟫ :=
    lt_of_lt_of_le (mul_pos D.l0 (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr k)) 2)) (D.low _)
  have e : H (K x - (Fintype.card ι : ℝ) • I x) = 0 := by
    have h : (Fintype.card ι : ℝ) • H (I x) = x := HI x
    rw [map_sub, map_smul, HK, h, sub_self]
  rw [e, inner_zero_left] at p
  exact lt_irrefl _ p

/-- **The size of the number of passes.** -/
theorem passes_size (D : Data g m H κ l ς r) (card0 : 0 < Fintype.card ι) (HK : ∀ x, H (K x) = x) {w : E} (hw : w ≠ 0) :
    ς / κ ≤ passes g m K w ∧ passes g m K w ≤ κ ^ 2 / l := by
  have N0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast card0
  have κ0 : 0 < κ := zero_lt_one.trans_le D.κ1
  have l0 := D.l0
  have ς0 := D.ς0
  obtain ⟨v, hv⟩ : ∃ v, v = K w := ⟨_, rfl⟩
  have v0 : 0 < ‖v‖ := norm_pos_iff.mpr fun k => hw (by rw [← HK w, ← hv, k, map_zero])
  have e : ⟪w, v⟫ = ⟪H v, v⟫ := by rw [hv, HK]
  have low : l * ‖v‖ ^ 2 ≤ ⟪w, v⟫ := by rw [e]; exact D.low v
  have up : ⟪w, v⟫ ≤ κ * ‖v‖ ^ 2 := by
    rw [e]
    calc ⟪H v, v⟫ ≤ ‖H v‖ * ‖v‖ := real_inner_le_norm _ _
      _ ≤ κ * ‖v‖ * ‖v‖ := by gcongr; exact D.top v
      _ = _ := by ring
  have p : 0 < ⟪w, v⟫ := lt_of_lt_of_le (by positivity) low
  have f1 : ς * ‖v‖ ^ 2 ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i, ⟪g i m, v⟫ ^ 2 := by
    rw [← div_eq_inv_mul, le_div_iff₀ N0, mul_comm]; exact D.fisher v
  have f2 : (Fintype.card ι : ℝ)⁻¹ * ∑ i, ⟪g i m, v⟫ ^ 2 ≤ κ ^ 2 * ‖v‖ ^ 2 := by
    rw [← div_eq_inv_mul, div_le_iff₀ N0]
    calc _ ≤ ∑ _i : ι, κ ^ 2 * ‖v‖ ^ 2 := sum_le_sum fun i _ => by
          rw [← mul_pow, ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (D.size i) (norm_nonneg _))) 2
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring
  rw [passes, ← hv]
  constructor
  · rw [div_le_div_iff₀ κ0 p]
    calc ς * ⟪w, v⟫ ≤ ς * (κ * ‖v‖ ^ 2) := by gcongr
      _ = ς * ‖v‖ ^ 2 * κ := by ring
      _ ≤ _ := by gcongr
  · rw [div_le_div_iff₀ p l0]
    calc _ ≤ κ ^ 2 * ‖v‖ ^ 2 * l := by gcongr
      _ = κ ^ 2 * (l * ‖v‖ ^ 2) := by ring
      _ ≤ _ := by gcongr

/-- **One pass.** If the empirical Fisher information is equal to the mean of the Hessians, the noise costs one pass through the data for one effective sample, along every direction. -/
theorem passes_one (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (HK : ∀ x, H (K x) = x) (F : ∀ u, (Fintype.card ι : ℝ)⁻¹ * ∑ i, ⟪g i m, u⟫ ^ 2 = ⟪H u, u⟫) {w : E} (hw : w ≠ 0) : passes g m K w = 1 := by
  have v0 : K w ≠ 0 := fun k => hw (by rw [← HK w, k, map_zero])
  have p := posH _ v0
  rw [HK] at p
  rw [passes, F, HK, div_self p.ne']

variable [FiniteDimensional ℝ E]

/-- **The cost of the noise is `N φ(w)`**, up to a multiple of `N |q₀ - m|`. -/
theorem noise_passes (D : Data g m H κ l ς r) (card0 : 0 < Fintype.card ι) (HI : ∀ x, ((Fintype.card ι : ℝ) • H) (I x) = x) (HK : ∀ x, H (K x) = x) (hr : ‖q₀ - m‖ ≤ r) {w : E} (hw : w ≠ 0) :
    |noise g q₀ I w - Fintype.card ι * passes g m K w| ≤ 8 * κ ^ 2 * (1 + r) / l * (Fintype.card ι * ‖q₀ - m‖) := by
  obtain ⟨-, low, -⟩ := BigCostSize.target_form D card0 HI hw
  have p := BigCostSize.target_pos D card0 HI hw
  have k0 := inv_scale D HI HK w
  have N0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast card0
  have κ0 : 0 < κ := zero_lt_one.trans_le D.κ1
  have l0 := D.l0
  have r0 := D.r0
  have hm : ‖m - m‖ ≤ r := by rw [sub_self, norm_zero]; exact r0.le
  obtain ⟨u, hu⟩ : ∃ u, u = I w := ⟨_, rfl⟩
  have e1 : noise g q₀ I w = (∑ i, unif ι i * ⟪err g i q₀, u⟫ ^ 2) / ⟪w, u⟫ := by
    change unit I (Cv (unif ι) fun i => err g i q₀) w = _
    rw [unit, Cv_form, hu]
  have a1 : ∑ i, ⟪g i m, (Fintype.card ι : ℝ) • u⟫ ^ 2 = (Fintype.card ι : ℝ) ^ 2 * ∑ i, ⟪g i m, u⟫ ^ 2 := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by rw [real_inner_smul_right]; ring
  have a2 : ∑ i, unif ι i * ⟪err g i m, u⟫ ^ 2 = Fintype.card ι * ∑ i, ⟪g i m, u⟫ ^ 2 := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by rw [err_mode D, real_inner_smul_left, unif]; field_simp
  rw [← hu] at p low k0
  have e2 : (Fintype.card ι : ℝ) * passes g m K w = (∑ i, unif ι i * ⟪err g i m, u⟫ ^ 2) / ⟪w, u⟫ := by
    rw [passes, k0, a1, a2, real_inner_smul_right]
    have := p.ne'
    field_simp
  obtain ⟨X, hX⟩ : ∃ X, X = 8 * (Fintype.card ι : ℝ) ^ 2 * κ ^ 2 * (1 + r) * ‖q₀ - m‖ * ‖u‖ ^ 2 := ⟨_, rfl⟩
  have t : ∀ i, |unif ι i * ⟪err g i q₀, u⟫ ^ 2 - unif ι i * ⟪err g i m, u⟫ ^ 2| ≤ unif ι i * X := fun i => by
    have b1 : |⟪err g i q₀, u⟫ - ⟪err g i m, u⟫| ≤ 2 * Fintype.card ι * κ * ‖q₀ - m‖ * ‖u‖ := by
      rw [← inner_sub_left]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (err_lip D i hr hm) (norm_nonneg _))
    have b2 : |⟪err g i q₀, u⟫| ≤ 2 * Fintype.card ι * (κ * (1 + r)) * ‖u‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (err_le D i hr) (norm_nonneg _))
    have b3 : |⟪err g i m, u⟫| ≤ 2 * Fintype.card ι * (κ * (1 + r)) * ‖u‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (err_le D i hm) (norm_nonneg _))
    have b4 : |⟪err g i q₀, u⟫ + ⟪err g i m, u⟫| ≤ 4 * Fintype.card ι * (κ * (1 + r)) * ‖u‖ := (abs_add_le _ _).trans (by linarith)
    rw [← mul_sub, abs_mul, abs_of_nonneg (unif_nonneg i), sq_sub_sq, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (unif_nonneg i)
    calc _ ≤ 4 * Fintype.card ι * (κ * (1 + r)) * ‖u‖ * (2 * Fintype.card ι * κ * ‖q₀ - m‖ * ‖u‖) := mul_le_mul b4 b1 (abs_nonneg _) (by positivity)
      _ = X := by rw [hX]; ring
  rw [e1, e2, ← sub_div, abs_div, abs_of_pos p, div_le_iff₀ p, ← sum_sub_distrib]
  calc _ ≤ ∑ i, unif ι i * X := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => t i)
    _ = X := by rw [← sum_mul, unif_sum card0, one_mul]
    _ = 8 * κ ^ 2 * (1 + r) / l * (Fintype.card ι * ‖q₀ - m‖) * (Fintype.card ι * l * ‖u‖ ^ 2) := by rw [hX]; field_simp
    _ ≤ _ := by gcongr

/-- **The cost of one effective sample in passes through the data.** `c` is a cost in gradients of single data, so `c / N` is a number of passes. It is between `φ(w)` and `f φ(w)`, up to the error `C / √N`. -/
def InPasses (g : ι → E → E) (m : E) (K : E →L[ℝ] E) (f C : ℝ) (c : Bool → E → ℝ) : Prop :=
  ∀ mid w, w ≠ 0 → passes g m K w - C / √(Fintype.card ι) ≤ c mid w / Fintype.card ι ∧ c mid w / Fintype.card ι ≤ f * passes g m K w + C / √(Fintype.card ι)

/-- From the bounds of the cost law to the number of passes. -/
theorem of_bounds {J : Type*} [Fintype J] [DecidableEq J] {h γ f l₀ C : ℝ} {c : Bool → E → ℝ} (D : Data g m H κ l ς r) (card0 : 0 < Fintype.card ι) (HI : ∀ x, ((Fintype.card ι : ℝ) • H) (I x) = x) (HK : ∀ x, H (K x) = x)
    (hr : ‖q₀ - m‖ ≤ r) (hq : √(Fintype.card ι) * ‖q₀ - m‖ ≤ C₀) (C0 : 0 ≤ C) (l0' : 0 ≤ l₀) (W : Bounds J g H q₀ h γ I f l₀ C c) (S : Size J g q₀ h γ I C) :
    InPasses g m K f (8 * κ ^ 2 * (1 + r) / l * C₀ * (1 + |f| + C) + C * (κ ^ 2 / l)) c := by
  intro mid w hw
  have N0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast card0
  have κ0 : 0 < κ := zero_lt_one.trans_le D.κ1
  have l0 := D.l0
  have r0 := D.r0
  have a := noise_passes D card0 HI HK hr hw
  obtain ⟨-, φ1⟩ := passes_size D card0 HK hw
  obtain ⟨W1, W2⟩ := W mid
  have W1 := (W1.1 w hw).1
  have W2 := W2 w hw
  have S0 := (S w hw).2.2.1
  have q0 : 0 ≤ C₀ := le_trans (by positivity) hq
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = passes g m K w := ⟨_, rfl⟩
  obtain ⟨ν, hν⟩ : ∃ ν, ν = noise g q₀ I w := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = c mid w := ⟨_, rfl⟩
  have x1 : ν ≤ x := by
    rw [hν, hx]
    refine le_trans ?_ W1
    rw [mul_assoc]
    exact le_add_of_nonneg_right (mul_nonneg l0' S0)
  rw [← hφ, ← hν] at a
  rw [← hx, ← hν] at W2
  rw [← hφ] at φ1
  rw [← hφ, ← hx]
  obtain ⟨s, hs⟩ : ∃ s, s = √(Fintype.card ι) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = Fintype.card ι := ⟨_, rfl⟩
  have N1 : 1 ≤ N := by rw [hN]; exact_mod_cast card0
  rw [← hs] at hq
  rw [← hN] at N0 hs a W2
  rw [← hN, ← hs]
  have s2 : s * s = N := by rw [hs, mul_self_sqrt N0.le]
  have s0 : 0 < s := by rw [hs]; exact sqrt_pos.mpr N0
  have s1 : 1 ≤ s := by rw [hs]; exact one_le_sqrt.mpr N1
  obtain ⟨A, hA⟩ : ∃ A, A = 8 * κ ^ 2 * (1 + r) / l * C₀ := ⟨_, rfl⟩
  have A0 : 0 ≤ A := by rw [hA]; positivity
  have b : |ν - N * φ| ≤ A * s := by
    have A1 : 0 ≤ 8 * κ ^ 2 * (1 + r) / l := by positivity
    have e1 : N * ‖q₀ - m‖ = s * ‖q₀ - m‖ * s := by rw [← s2]; ring
    calc _ ≤ 8 * κ ^ 2 * (1 + r) / l * (N * ‖q₀ - m‖) := a
      _ = 8 * κ ^ 2 * (1 + r) / l * (s * ‖q₀ - m‖) * s := by rw [e1]; ring
      _ ≤ 8 * κ ^ 2 * (1 + r) / l * C₀ * s := by gcongr
      _ = A * s := by rw [hA]
  rw [← hA]
  obtain ⟨b1, b2⟩ := abs_le.mp b
  have e : ∀ X, X / s * N = X * s := fun X => by rw [← s2]; field_simp
  have k0 : 0 ≤ κ ^ 2 / l := by positivity
  have f0 := abs_nonneg f
  constructor
  · rw [le_div_iff₀ N0, sub_mul, e]
    have : A * s ≤ (A * (1 + |f| + C) + C * (κ ^ 2 / l)) * s := by
      refine mul_le_mul_of_nonneg_right ?_ s0.le
      have := mul_nonneg A0 (add_nonneg f0 C0)
      have := mul_nonneg C0 k0
      nlinarith
    linarith
  · rw [div_le_iff₀ N0, add_mul, e]
    have f1 : f * ν ≤ f * φ * N + |f| * (A * s) := by
      have h1 : f * (ν - N * φ) ≤ |f| * (A * s) := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left b f0)
      linarith
    have f2 : C / N * ν ≤ (C * (κ ^ 2 / l) + C * A) * s := by
      have h2 : ν ≤ N * (κ ^ 2 / l + A) := by
        have h3 : N * φ ≤ N * (κ ^ 2 / l) := by gcongr
        have h4 : A * s ≤ A * N := by rw [← s2]; exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left s0.le s1) A0
        linarith
      calc C / N * ν ≤ C / N * (N * (κ ^ 2 / l + A)) := by gcongr
        _ = (C * (κ ^ 2 / l) + C * A) * 1 := by field_simp
        _ ≤ _ := by gcongr
    have := mul_nonneg A0 s0.le
    linarith

end algebra

universe u v w

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {J : Type w} [Fintype J] [DecidableEq J]

/-- **The cost of one effective sample in passes through the data.** For `N ≥ N₀` data the cost of the reference chain is between `φ(w)` and `f φ(w)` passes through the data, up to the error `C / √N`. The factor is `1.361` if the step satisfies
the rule of `thm:step-rule`, or this rule with both right sides multiplied by `4/3`. The numbers `f`, `C` and `N₀` do not depend on the data set. -/
theorem main (hJ : 2 ≤ Fintype.card J) {κ l ς r β₀ β₁ γ₀ γ₁ C₀ : ℝ} (β0 : 0 < β₀) (γ0 : 0 < γ₀) : ∃ f C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 0 < N₀ ∧
    ∀ {ι : Type u} [Fintype ι] [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))], N₀ ≤ Fintype.card ι → ∀ {g : ι → E → E} {m : E}
    {H : E →L[ℝ] E}, Data g m H κ l ς r → ∀ q₀, √(Fintype.card ι) * ‖q₀ - m‖ ≤ C₀ → ∀ (ν : Measure ((J → ι) × (J → ι))) [IsProbabilityMeasure ν],
    (∀ b, ν.real {b} = pp (pr (unif ι)) b) → ∀ h γ, β₀ ≤ Fintype.card ι * h → Fintype.card ι * h ≤ β₁ → γ₀ ≤ γ → γ ≤ γ₁ →
    ∀ (I : E →L[ℝ] E) (c : Bool → E → ℝ), IsCost J g m H q₀ h γ I c → ∀ K : E →L[ℝ] E, (∀ x, H (K x) = x) → InPasses g m K f C c ∧
      (Rule J (unif ι) (fun i => err g i q₀) γ h ∨ WarmRule.Relax (pr (unif ι)) (both (J := J) fun i => err g i q₀) (top fun i => err g i q₀) (1 / 4) γ h → InPasses g m K 1.361 C c) := by
  by_cases hc : 1 ≤ κ ∧ 0 < l ∧ 0 < ς ∧ 0 < r
  swap
  · refine ⟨0, 1, one_pos, 1, one_pos, ?_⟩
    intro ι _ _ _ _ g m H D
    exact absurd ⟨D.κ1, D.l0, D.ς0, D.r0⟩ hc
  obtain ⟨κ1, l0, ς0, r0⟩ := hc
  have κ0 : 0 < κ := zero_lt_one.trans_le κ1
  obtain ⟨f, C, C0, N₁, N1, k⟩ := BigCost.main.{u, v, w} (E := E) (J := J) (κ := κ) (l := l) (ς := ς) (r := r) (β₁ := β₁) (γ₁ := γ₁) (C₀ := C₀) hJ β0 γ0
  obtain ⟨ρ, ρr, -, N₂, N2, near⟩ := BigWinNoise.near_start κ1 ς0 r0 C₀
  obtain ⟨A, hA⟩ : ∃ A : ℝ → ℝ, A = fun f => 8 * κ ^ 2 * (1 + r) / l * C₀ * (1 + |f| + C) + C * (κ ^ 2 / l) := ⟨_, rfl⟩
  refine ⟨f, 1 + |A f| + |A 1.361|, by positivity, N₁ + N₂, by omega, ?_⟩
  intro ι _ _ _ hn g m H D q₀ hq ν _ hν h γ h1 h2 g1 g2 I c hc K HK
  have card0 : 0 < Fintype.card ι := by omega
  have hr := (near _ _ (by omega) (norm_nonneg _) hq).trans ρr
  obtain ⟨I', c', ⟨HI', lim'⟩, b1, b2, b3, -⟩ := k (by omega) D q₀ hq ν hν h γ h1 h2 g1 g2
  -- the constants may be increased
  have more : ∀ {f' C' : ℝ}, C' ≤ 1 + |A f| + |A 1.361| → InPasses g m K f' C' c' → InPasses g m K f' (1 + |A f| + |A 1.361|) c := fun hC P mid w hw => by
    rw [CostHalves.Limit.unique hc.2 (by
      have e := BigCostRef.inv_unique (BigWinNoise.pos_N D (by exact_mod_cast card0)) hc.1 HI'
      rw [← e]; exact lim') mid hw]
    obtain ⟨p1, p2⟩ := P mid w hw
    have s0 : 0 < √(Fintype.card ι : ℝ) := sqrt_pos.mpr (by exact_mod_cast card0)
    have d := div_le_div_of_nonneg_right hC s0.le
    exact ⟨(sub_le_sub_left d _).trans p1, p2.trans (add_le_add le_rfl d)⟩
  have a1 := le_abs_self (A f)
  have a2 := le_abs_self (A 1.361)
  have a3 := abs_nonneg (A f)
  have a4 := abs_nonneg (A 1.361)
  have a5 : A f ≤ 1 + |A f| + |A 1.361| := by linarith
  have a6 : A 1.361 ≤ 1 + |A f| + |A 1.361| := by linarith
  refine ⟨more a5 ?_, fun rule => more a6 ?_⟩
  · rw [hA]; exact of_bounds D card0 HI' HK hr hq C0.le (by norm_num) b1 b3
  · rw [hA]; exact of_bounds D card0 HI' HK hr hq C0.le (by norm_num) (b2 rule) b3

end RTS.BigCostPass
