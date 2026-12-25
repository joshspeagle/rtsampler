import RTS.Directional.StepRule.StepRuleStatement
import RTS.Dynamics.PolarGaussian.PowerIterationRandomStart

/-!
# The step rule with a curvature from power iteration (paper: `alg:directional`)

`alg:directional` bounds the step by `h ≤ 0.4 r^(-1/2)`, where `r` is the Rayleigh quotient after ten steps of power iteration. Since `r` can be below
`λ_max(H)`, this does not give `h² λ_max(H) ≤ 0.16`, which `thm:step-rule` assumes. It gives `h² λ_max(H) ≤ 1.3` when the start has a squared component
of at least `10⁻¹⁹` along the top eigenvector. Under the two conditions of the step rule every posterior variance is then between `0.556` and `1.405`
times its true value.
-/

open MeasureTheory ProbabilityTheory Finset Real
open RTS.CutSharp RTS.AlgoTwo RTS.BatchVar RTS.DampCov RTS.DampLimit RTS.NoiseLimit RTS.HalvesRule
open scoped RealInnerProductSpace

namespace RTS.RevAPower

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] {w : ι → ℝ} {ξ : ι → E} {H : E →L[ℝ] E} {m : E} {h γ : ℝ}

/-- **The step rule for `h² λ_max(H) ≤ g`.** The lower factor is `1 - q / 4` with `q = 0.475 + g`. Every number `a` that satisfies `e1` and `e2` is an
upper factor. `HalvesRule.step_rule` is the case `g = 0.16`, `a = 1.146`. -/
theorem rule_gen {g a : ℝ} (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∑ x, w x • ξ x = 0) (hN : 2 ≤ Fintype.card J)
    (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (h0 : 0 < h) (hγ : 0 < γ) (g0 : 0 ≤ g)
    (hH : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ g * ‖x‖ ^ 2) (q4 : 0.475 + g < 4) (a1 : 1 ≤ a)
    (e1 : 1 ≤ a * (1 - 3 / 16 * ((19 / 16) ^ 2 / (1 - (0.475 + g) / 4) - 1)))
    (e2 : 1 + 0.41 / (4 * (1 - (0.475 + g) / 4) ^ 2) ≤ a) (hr : Rule J w ξ γ h) :
    ∃ I : E →L[ℝ] E, (∀ x, H (I x) = x) ∧ ∃ S : E → ℝ,
      (∀ y, (1 - (0.475 + g) / 4) * ⟪y, I y⟫ ≤ S y ∧ S y ≤ a * ⟪y, I y⟫) ∧
      ∀ X : Measure (E × E), Fin2 m X → ∃ C ρ, 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ k y,
        |∫ x, ⟪y, x.1 - m⟫ ^ 2 ∂run J w ξ H m h γ X k - S y| ≤ C * ρ ^ k * ⟪y, I y⟫ := by
  have T := half_batch (J := J) (h := h) w0 w1 hξ hN
  have r1 : ∑ b, pp (pr w) b * (h ^ 2 * both (J := J) ξ b) ≤ 0.4 := (rule_iff.mp hr).1
  have hz : ∀ e, ∑ β : J → ι, pr w β * ⟪Rb ξ h β e, e⟫ ≤ 0.4 * ‖e‖ ^ 2 := fun e => by
    have a : ∑ b, pp (pr w) b * ⟪pool (fun β : J → ι => Rb ξ h β) b e, e⟫ = ∑ β : J → ι, pr w β * ⟪Rb ξ h β e, e⟫ := by
      have k : ∀ b : (J → ι) × (J → ι), pp (pr w) b * ⟪pool (fun β : J → ι => Rb ξ h β) b e, e⟫ =
          1 / 2 * (pr w b.2 * (pr w b.1 * ⟪Rb ξ h b.1 e, e⟫)) + 1 / 2 * (pr w b.1 * (pr w b.2 * ⟪Rb ξ h b.2 e, e⟫)) :=
        fun b => by rw [pool_form, pp]; ring
      simp only [k, sum_add_distrib, ← mul_sum, Fintype.sum_prod_type]
      rw [sum_comm]
      simp only [← mul_sum, ← sum_mul, T.p1, one_mul]; ring
    rw [← a]
    calc _ ≤ ∑ b, pp (pr w) b * (h ^ 2 * both ξ b * ‖e‖ ^ 2) := sum_le_sum fun b _ =>
          mul_le_mul_of_nonneg_left (pool_top w0 w1 hξ hN h b e) (mul_nonneg (pr_nonneg w0 b.1) (pr_nonneg w0 b.2))
      _ = (∑ b, pp (pr w) b * (h ^ 2 * both ξ b)) * ‖e‖ ^ 2 := by rw [sum_mul]; exact sum_congr rfl fun b _ => by ring
      _ ≤ _ := by gcongr
  have q0 : (1 + 3 / 2 / 8) * 0.4 + g = 0.475 + g := by norm_num
  have s0 : 0 < 1 - (0.475 + g) / 4 := by linarith
  obtain ⟨k₀, hk⟩ : ∃ k₀, k₀ = 1 / (4 * (1 - (0.475 + g) / 4) ^ 2) := ⟨_, rfl⟩
  have k0 : 0 ≤ k₀ := by rw [hk]; positivity
  have ex : ∀ (β : J → ι) (x : E), ⟪Rb ξ h β x, x⟫ ≤ (3 / 2 + max (h ^ 2 * top ξ β - 3 / 2) 0) * ‖x‖ ^ 2 := fun β x =>
    (half_top h β x).trans (by
      have := le_max_left (h ^ 2 * top ξ β - 3 / 2) 0
      gcongr; linarith)
  obtain ⟨I, hI, Γ, b1, l1⟩ := half_gen (m := m) (ω := 3 / 2) (z := 0.4) (g := g) (a₀ := a) (k₀ := k₀) (γ := γ) T (by norm_num) (by norm_num)
    (by linarith) (by linarith) a1 k0 (by rw [q0]; unfold Gu; convert e1 using 3 <;> norm_num) (by rw [q0, hk]; field_simp; exact le_rfl)
    sH posH h0 hγ hH (fun e => (T.below e).trans (hz e)) (l := fun β => max (h ^ 2 * top ξ β - 3 / 2) 0) (fun β => le_max_right _ _) ex
  refine ⟨I, hI, fun y => Γ (y, 0), fun y => ⟨le_trans (mul_le_mul_of_nonneg_right ?_ (inv_form posH hI y)) (b1 y).1,
    (b1 y).2.trans (mul_le_mul_of_nonneg_right (max_le le_rfl ?_) (inv_form posH hI y))⟩, fun X hX => ?_⟩
  · rw [q0]
    refine le_min le_rfl ?_
    have : (1 + 3 / 2 / 8 * Gl (3 / 2))⁻¹ = (4096 / 4357 : ℝ) := by unfold Gl; norm_num
    rw [this]; linarith
  · have c1 : exp (-γ * h) < 1 := by rw [exp_lt_one_iff]; nlinarith [mul_pos hγ h0]
    have c0 := exp_pos (-γ * h)
    have e : tanh (γ * h / 2) = (1 - exp (-γ * h)) / (1 + exp (-γ * h)) := by rw [← AlgoRule.tanh_eq, neg_mul]
    have r2 : ∑ β : J → ι, pr w β * max (h ^ 2 * top ξ β - 3 / 2) 0 ≤ 0.41 * tanh (γ * h / 2) := hr.2
    rw [e] at r2
    refine le_trans ?_ e2
    generalize exp (-γ * h) = c at c0 c1 r2 ⊢
    have d : 0 < 1 - c := by linarith
    calc 1 + k₀ * (∑ β : J → ι, pr w β * max (h ^ 2 * top ξ β - 3 / 2) 0) * ((1 + c) / (1 - c))
        ≤ 1 + k₀ * (0.41 * ((1 - c) / (1 + c))) * ((1 + c) / (1 - c)) := by gcongr
      _ = 1 + k₀ * 0.41 := by field_simp
      _ = _ := by rw [hk]; ring
  · obtain ⟨C, ρ, C0, ρ0, ρ1, k⟩ := l1 X hX
    exact ⟨C, ρ, C0, ρ0, ρ1, fun n y => by rw [run_eq hN]; exact k n y⟩

/-- **The step rule for `h² λ_max(H) ≤ 1.3`.** -/
theorem rule_far (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∑ x, w x • ξ x = 0) (hN : 2 ≤ Fintype.card J)
    (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (h0 : 0 < h) (hγ : 0 < γ)
    (hH : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ 1.3 * ‖x‖ ^ 2) (hr : Rule J w ξ γ h) :
    ∃ I : E →L[ℝ] E, (∀ x, H (I x) = x) ∧ ∃ S : E → ℝ, (∀ y, 0.556 * ⟪y, I y⟫ ≤ S y ∧ S y ≤ 1.405 * ⟪y, I y⟫) ∧
      ∀ X : Measure (E × E), Fin2 m X → ∃ C ρ, 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ k y,
        |∫ x, ⟪y, x.1 - m⟫ ^ 2 ∂run J w ξ H m h γ X k - S y| ≤ C * ρ ^ k * ⟪y, I y⟫ := by
  obtain ⟨I, hI, S, b, l⟩ := rule_gen (m := m) (g := 1.3) (a := 1.405) w0 w1 hξ hN sH posH h0 hγ (by norm_num) hH (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hr
  exact ⟨I, hI, S, fun y => ⟨(mul_le_mul_of_nonneg_right (by norm_num) (inv_form posH hI y)).trans (b y).1, (b y).2⟩, l⟩

omit [MeasurableSpace E] [BorelSpace E] in
/-- The form of a symmetric operator is at most its largest eigenvalue. -/
theorem form_le (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) {Λ : ℝ} (hΛ : ∀ μ x, x ≠ 0 → H x = μ • x → μ ≤ Λ) (x : E) : ⟪H x, x⟫ ≤ Λ * ‖x‖ ^ 2 := by
  by_cases h0 : x = 0
  · simp [h0]
  have ne : Nonempty (Fin (Module.finrank ℝ E)) :=
    Fin.pos_iff_nonempty.mp (Module.finrank_pos_iff.mpr ⟨x, 0, h0⟩)
  refine (lmax_le sH x).trans (mul_le_mul_of_nonneg_right (ciSup_le fun i => ?_) (sq_nonneg _))
  refine hΛ _ (eb H i) (fun k => ?_) (eig sH i)
  have := (eb H).orthonormal.1 i
  rw [k, norm_zero] at this
  exact zero_ne_one this

/-- **What `alg:directional` attains on a Gaussian target.** `r` is the Rayleigh quotient at `H¹⁰ u`, the squared component of the unit start `u` along
the top eigenvector `e` is at least `10⁻¹⁹`, `h ≤ 0.4 r^(-1/2)`, and the two conditions on the noise hold. -/
theorem power_rule (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∑ x, w x • ξ x = 0) (hN : 2 ≤ Fintype.card J)
    (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (h0 : 0 < h) (hγ : 0 < γ)
    {Λ r : ℝ} (hΛ : ∀ μ x, x ≠ 0 → H x = μ • x → μ ≤ Λ) {e u : E} (he : ‖e‖ = 1) (hHe : H e = Λ • e) (hu : ‖u‖ = 1)
    (hα : (10 : ℝ)⁻¹ ^ 19 ≤ ⟪u, e⟫ ^ 2)
    (hr : r = ⟪((H : E →ₗ[ℝ] E) ^ 10) u, H (((H : E →ₗ[ℝ] E) ^ 10) u)⟫ / ‖((H : E →ₗ[ℝ] E) ^ 10) u‖ ^ 2)
    (hs : h ^ 2 * r ≤ 0.16) (hR : Rule J w ξ γ h) :
    ∃ I : E →L[ℝ] E, (∀ x, H (I x) = x) ∧ ∃ S : E → ℝ, (∀ y, 0.556 * ⟪y, I y⟫ ≤ S y ∧ S y ≤ 1.405 * ⟪y, I y⟫) ∧
      ∀ X : Measure (E × E), Fin2 m X → ∃ C ρ, 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ k y,
        |∫ x, ⟪y, x.1 - m⟫ ^ 2 ∂run J w ξ H m h γ X k - S y| ≤ C * ρ ^ k * ⟪y, I y⟫ := by
  have inj : ∀ x : E, x ≠ 0 → (H : E →ₗ[ℝ] E) x ≠ 0 := fun x x0 k => by
    have := posH x x0
    rw [show H x = 0 from k, inner_zero_left] at this
    exact lt_irrefl _ this
  have nz : ∀ (n : ℕ) (x : E), x ≠ 0 → ((H : E →ₗ[ℝ] E) ^ n) x ≠ 0 := fun n => by
    induction n with
    | zero => intro x x0; simpa using x0
    | succ n ih => intro x x0; rw [pow_succ, Module.End.mul_apply]; exact ih _ (inj x x0)
  have u0 : u ≠ 0 := fun k => by rw [k, norm_zero] at hu; exact zero_ne_one hu
  have hk := nz 10 u u0
  obtain ⟨-, -, p⟩ := PowerStart.rayleigh_pow (H : E →ₗ[ℝ] E) (fun x y => sH x y)
    (fun x => by
      by_cases x0 : x = 0
      · simp [x0]
      · rw [real_inner_comm]; exact (posH x x0).le) hΛ he hHe hu 10 hk hr
  have rp : 0 < r := by
    rw [hr, real_inner_comm]
    exact div_pos (posH _ hk) (by positivity)
  have b := start_stable hα rp hs (by simpa using p)
  refine rule_far w0 w1 hξ hN sH posH h0 hγ (fun x => ?_) hR
  have := mul_le_mul_of_nonneg_left (form_le sH hΛ x) (sq_nonneg h)
  nlinarith [sq_nonneg ‖x‖]

/-- **The hypotheses of `power_rule` can hold together.** The line, `H = 1`, errors `± 1` with probability one half, and halves of two draws. -/
theorem power_rule_inst {γ : ℝ} (hγ : 0 < γ) : ∃ h, 0 < h ∧ ∃ S : ℝ → ℝ, (∀ y, 0.556 * ⟪y, y⟫ ≤ S y ∧ S y ≤ 1.405 * ⟪y, y⟫) ∧
    ∀ X : Measure (ℝ × ℝ), Fin2 0 X → ∃ C ρ, 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ k y,
      |∫ x, ⟪y, x.1 - 0⟫ ^ 2 ∂run (Fin 2) (fun _ : Fin 2 => (1 / 2 : ℝ)) (![1, -1] : Fin 2 → ℝ) (ContinuousLinearMap.id ℝ ℝ) 0 h γ X k - S y| ≤
        C * ρ ^ k * ⟪y, y⟫ := by
  have w1 : ∑ _i : Fin 2, (1 / 2 : ℝ) = 1 := by simp
  have hξ : ∑ x : Fin 2, (1 / 2 : ℝ) • (![1, -1] : Fin 2 → ℝ) x = 0 := by simp [Fin.sum_univ_two]
  have tp : 0 < tr (fun _ : Fin 2 => (1 / 2 : ℝ)) (![1, -1] : Fin 2 → ℝ) := by simp [tr, Fin.sum_univ_two]
  have posH : ∀ x : ℝ, x ≠ 0 → 0 < ⟪ContinuousLinearMap.id ℝ ℝ x, x⟫ := fun x x0 => by
    simpa using real_inner_self_pos.mpr x0
  obtain ⟨-, -, -, k⟩ := step_rule (J := Fin 2) (m := (0 : ℝ)) (H := ContinuousLinearMap.id ℝ ℝ) (γ := γ) (fun _ => by norm_num) w1 hξ (by simp)
    (fun x y => rfl) posH hγ
  obtain ⟨hmax, p, k⟩ := k tp
  have h0 : 0 < min hmax 0.4 := lt_min p (by norm_num)
  have h1 : (min hmax 0.4) ^ 2 ≤ 0.16 := by
    calc _ ≤ (0.4 : ℝ) ^ 2 := pow_le_pow_left₀ h0.le (min_le_right _ _) 2
      _ = _ := by norm_num
  have pw : ∀ n : ℕ, ((ContinuousLinearMap.id ℝ ℝ : ℝ →L[ℝ] ℝ) : ℝ →ₗ[ℝ] ℝ) ^ n = 1 := fun n => one_pow n
  obtain ⟨I, hI, S, b, l⟩ := power_rule (J := Fin 2) (m := (0 : ℝ)) (H := ContinuousLinearMap.id ℝ ℝ) (h := min hmax 0.4) (Λ := 1) (r := 1)
    (e := (1 : ℝ)) (u := (1 : ℝ)) (fun _ => by norm_num) w1 hξ (by simp) (fun x y => rfl) posH h0 hγ
    (fun μ x x0 hx => by
      have : x = μ * x := hx
      have : (μ - 1) * x = 0 := by linarith
      rcases mul_eq_zero.mp this with q | q
      · linarith
      · exact absurd q x0) (by simp) (by simp) (by simp) (by simp; norm_num) (by rw [pw]; simp) (by linarith) ((k _ h0).mpr (min_le_left _ _))
  have hI' : ∀ y, I y = y := hI
  exact ⟨_, h0, S, fun y => by simpa only [hI'] using b y, fun X hX => by simpa only [hI'] using l X hX⟩

end RTS.RevAPower
