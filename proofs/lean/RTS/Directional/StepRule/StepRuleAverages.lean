import RTS.Directional.StepRule.BatchCovarianceSpread
import RTS.Directional.StepRule.DampingWithCut
import RTS.Directional.StepRule.DampingWithCutCost

/-!
# The step rule and the cut (paper: `thm:step-rule`)

`average_limit`, `average_cost`: if the largest eigenvalue of the batch covariance averages at most `z`, the noise limit holds.
`cut_limit`, `cut_cost`: with the eigenvalues of the damping cut, the chain converges for every law of the batch noise. `share_max` and
`share_sq` bound the share of the noise that the cut removes.
-/

open Real Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace RTS.StepRule

open DampCov NoiseLimit CutRule BatchVar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

section average

variable {ι J : Type*} [Fintype ι] [Fintype J] [DecidableEq J]
variable {w : ι → ℝ} {ξ : ι → E} {H : E →L[ℝ] E} {m : E} {h c s κ z g : ℝ}

/-- The bound on the spread. -/
noncomputable def zeta (J : Type*) [Fintype J] (κ z : ℝ) : ℝ := (κ * (1 - 1 / Fintype.card J) + 1 / (Fintype.card J - 1)) * z

theorem zeta_nonneg (hN : 2 ≤ Fintype.card J) (κ0 : 0 ≤ κ) (z0 : 0 < z) : 0 ≤ zeta J κ z := by
  have N2 : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hN
  have a : 1 / (Fintype.card J : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have b : 0 ≤ 1 / ((Fintype.card J : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
  have : 0 ≤ 1 - 1 / (Fintype.card J : ℝ) := by linarith
  unfold zeta; positivity

/-- **The average rule.** Batches of independent draws, the plain damping, and a mean largest eigenvalue at most `z`. -/
theorem average_limit (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∑ x, w x • ξ x = 0) (hN : 2 ≤ Fintype.card J)
    (κ0 : 0 ≤ κ) (z0 : 0 < z) (g0 : 0 ≤ g) (l : (J → ι) → ℝ) (l0 : ∀ β, 0 ≤ l β) (hl : ∀ β x, ⟪Zh ξ h β x, x⟫ ≤ l β * ‖x‖ ^ 2)
    (hz : ∑ β : J → ι, pr w β * l β ≤ z) (hκ : ∀ e, ∑ x, w x * (‖ξ x‖ ^ 2 * ⟪ξ x, e⟫ ^ 2) ≤ κ * tr w ξ * ⟪Cv w ξ e, e⟫)
    (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (h0 : 0 < h) (hH : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ g * ‖x‖ ^ 2)
    (cs1 : c ^ 2 + s ^ 2 = 1) (s0 : 0 < s) (hq : z + g + zeta J κ z < 4) :
    ∃ I : E →L[ℝ] E, (∀ x, H (I x) = x) ∧ ∃ Γ : E × E → ℝ,
      (∀ u, (1 - (z + g) / 4) * ⟪u, I u⟫ ≤ Γ (u, 0) ∧ Γ (u, 0) ≤ (1 - zeta J κ z / (4 - (z + g)))⁻¹ * ⟪u, I u⟫) ∧
      ∀ X : Measure (E × E), Fin2 m X → ∃ C γ, 0 ≤ C ∧ 0 < γ ∧ γ < 1 ∧ ∀ k u,
        |∫ y, ⟪u, y.1 - m⟫ ^ 2 ∂law (pr w) (fun β : J → ι => ContinuousLinearMap.id ℝ E - (1 / 2 : ℝ) • Zh ξ h β) H (av ξ) m h c s X k - Γ (u, 0)| ≤
          C * γ ^ k * ⟪u, I u⟫ := by
  obtain ⟨r1, r2⟩ := rule (J := J) w0 w1 hξ hN κ0 z0 l l0 hl hz hκ
  exact noise_limit (Z := (h ^ 2 / Fintype.card J : ℝ) • Cv w ξ) (pr_nonneg w0) (pr_sum w1) sH posH h0 cs1 s0 (mean w1 hξ hN h) (Zh_sym h)
    (av_mean w1 hξ) (cov w1 hξ (by omega) h) (by linarith) (fun x => by rw [add_mul]; exact add_le_add (r1 x) (hH x))
    (zeta_nonneg hN κ0 z0) hq r2

/-- **Cost under the average rule**, without refresh. -/
theorem average_cost (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∑ x, w x • ξ x = 0) (hN : 2 ≤ Fintype.card J)
    (κ0 : 0 ≤ κ) (z0 : 0 < z) (g0 : 0 ≤ g) (l : (J → ι) → ℝ) (l0 : ∀ β, 0 ≤ l β) (hl : ∀ β x, ⟪Zh ξ h β x, x⟫ ≤ l β * ‖x‖ ^ 2)
    (hz : ∑ β : J → ι, pr w β * l β ≤ z) (hκ : ∀ e, ∑ x, w x * (‖ξ x‖ ^ 2 * ⟪ξ x, e⟫ ^ 2) ≤ κ * tr w ξ * ⟪Cv w ξ e, e⟫)
    (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (h0 : 0 < h) (hH : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ g * ‖x‖ ^ 2)
    (hq : z + g + zeta J κ z < 4) :
    ∃ I : E →L[ℝ] E, (∀ x, H (I x) = x) ∧ ∀ X : Measure (E × E), Fin2 m X → (∀ y, ∫ x, lin m y x ∂X = 0) →
      (∀ y, ∫ x, lin m y x ^ 2 ∂X ≤ ⟪y.1, I y.1⟫ + ‖y.2‖ ^ 2) → ∀ u, ∃ C, ∀ k : ℕ,
        k * ∑ β : J → ι, pr w β * ⟪I u, av ξ β⟫ ^ 2 - C * (√k + 1) ≤
          ∫ x, ⟪u, x.2⟫ ^ 2 ∂NoiseCost.law (pr w) (fun β : J → ι => ContinuousLinearMap.id ℝ E - (1 / 2 : ℝ) • Zh ξ h β) H (av ξ) m h
            (X.prod (Measure.dirac 0)) k ∧
        ∫ x, ⟪u, x.2⟫ ^ 2 ∂NoiseCost.law (pr w) (fun β : J → ι => ContinuousLinearMap.id ℝ E - (1 / 2 : ℝ) • Zh ξ h β) H (av ξ) m h
            (X.prod (Measure.dirac 0)) k ≤
          (1 - zeta J κ z / (4 - (z + g)))⁻¹ * (k * ∑ β : J → ι, pr w β * ⟪I u, av ξ β⟫ ^ 2) + C * (√k + 1) := by
  obtain ⟨r1, r2⟩ := rule (J := J) w0 w1 hξ hN κ0 z0 l l0 hl hz hκ
  exact NoiseCost.cost (Z := (h ^ 2 / Fintype.card J : ℝ) • Cv w ξ) (pr_nonneg w0) (pr_sum w1) sH posH h0 (mean w1 hξ hN h) (Zh_sym h)
    (av_mean w1 hξ) (cov w1 hξ (by omega) h) (by linarith) (fun x => by rw [add_mul]; exact add_le_add (r1 x) (hH x))
    (zeta_nonneg hN κ0 z0) hq r2

end average

section cut

variable {B ι : Type*} [Fintype B] [Fintype ι]
variable {p : B → ℝ} {H : E →L[ℝ] E} {n : B → E} {m : E} {h c s : ℝ}

/-- The batch data: the estimate has eigenvalues `z b i` in the basis `u b`, and the damping uses `x b i` between the cut value
`min (z b i) κ` and `min ω (ρ z b i)`. -/
structure Cut (p : B → ℝ) (n : B → E) (h : ℝ) (u : B → OrthonormalBasis ι ℝ E) (z x : B → ι → ℝ) (Z : E →L[ℝ] E) (κ ω ρ : ℝ) : Prop where
  p0 : ∀ b, 0 ≤ p b
  p1 : ∑ b, p b = 1
  hn : ∑ b, p b • n b = 0
  mean : ∀ e, ∑ b, p b • diag (u b) (z b) e = Z e
  cov : ∀ e, ⟪Z e, e⟫ = ∑ b, p b * (h * ⟪e, n b⟫) ^ 2
  z0 : ∀ b i, 0 ≤ z b i
  κ0 : 0 < κ
  ω0 : 0 < ω
  ρ1 : 1 ≤ ρ
  low : ∀ b i, min (z b i) κ ≤ x b i
  up : ∀ b i, x b i ≤ ω
  up' : ∀ b i, x b i ≤ ρ * z b i

variable {u : B → OrthonormalBasis ι ℝ E} {z x : B → ι → ℝ} {Z : E →L[ℝ] E} {κ ω ρ t g : ℝ}

/-- The mean damping. -/
noncomputable def mX (p : B → ℝ) (u : B → OrthonormalBasis ι ℝ E) (x : B → ι → ℝ) : E →L[ℝ] E := ∑ b, p b • diag (u b) (x b)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem mX_apply (e : E) : ∑ b, p b • diag (u b) (x b) e = mX p u x e := by simp [mX, sum_apply]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem mX_form (e : E) : ⟪mX p u x e, e⟫ = ∑ b, p b * ⟪diag (u b) (x b) e, e⟫ := by
  rw [← mX_apply, sum_inner]; exact sum_congr rfl fun b _ => by rw [inner_smul_left]; simp

section

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem Cut.Z_form (S : Cut p n h u z x Z κ ω ρ) (e : E) : ⟪Z e, e⟫ = ∑ b, p b * ⟪diag (u b) (z b) e, e⟫ := by
  rw [← S.mean, sum_inner]; exact sum_congr rfl fun b _ => by rw [inner_smul_left]; simp

theorem Cut.x0 (S : Cut p n h u z x Z κ ω ρ) (b : B) (i : ι) : 0 ≤ x b i := (le_min (S.z0 b i) S.κ0.le).trans (S.low b i)

theorem Cut.form0 (S : Cut p n h u z x Z κ ω ρ) (b : B) (e : E) : 0 ≤ ⟪diag (u b) (x b) e, e⟫ := by
  rw [diag_form]; exact sum_nonneg fun i _ => mul_nonneg (S.x0 b i) (sq_nonneg _)

theorem Cut.X_le (S : Cut p n h u z x Z κ ω ρ) (e : E) : ⟪mX p u x e, e⟫ ≤ ω * ‖e‖ ^ 2 := by
  rw [mX_form]
  calc _ ≤ ∑ b, p b * (ω * ‖e‖ ^ 2) := sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (diag_le _ (S.up b) e) (S.p0 b)
    _ = _ := by rw [← sum_mul, S.p1, one_mul]

theorem Cut.X_nonneg (S : Cut p n h u z x Z κ ω ρ) (e : E) : 0 ≤ ⟪mX p u x e, e⟫ := by
  rw [mX_form]; exact sum_nonneg fun b _ => mul_nonneg (S.p0 b) (S.form0 b e)

theorem Cut.hi (S : Cut p n h u z x Z κ ω ρ) (e : E) : ⟪mX p u x e, e⟫ ≤ ρ * ∑ b, p b * (h * ⟪e, n b⟫) ^ 2 := by
  rw [← S.cov, S.Z_form, mX_form, mul_sum]
  refine sum_le_sum fun b _ => ?_
  have : ⟪diag (u b) (x b) e, e⟫ ≤ ρ * ⟪diag (u b) (z b) e, e⟫ := by
    rw [diag_form, diag_form, mul_sum]
    exact sum_le_sum fun i _ => by have := mul_le_mul_of_nonneg_right (S.up' b i) (sq_nonneg ⟪u b i, e⟫); linarith
  have := mul_le_mul_of_nonneg_left this (S.p0 b)
  linarith

/-- With finitely many batches the cut never removes all of the noise. -/
theorem Cut.share_max (S : Cut p n h u z x Z κ ω ρ) {M : ℝ} (hM : ∀ b i, z b i ≤ M) (e : E) :
    ∑ b, p b * (h * ⟪e, n b⟫) ^ 2 ≤ max 1 (M / κ) * ⟪mX p u x e, e⟫ := by
  rw [← S.cov, S.Z_form, mX_form, mul_sum]
  have r1 : 1 ≤ max 1 (M / κ) := le_max_left _ _
  refine sum_le_sum fun b _ => ?_
  have : ⟪diag (u b) (z b) e, e⟫ ≤ max 1 (M / κ) * ⟪diag (u b) (x b) e, e⟫ := by
    rw [diag_form, diag_form, mul_sum]
    refine sum_le_sum fun i _ => ?_
    have k : z b i ≤ max 1 (M / κ) * x b i := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (S.low b i) (by linarith))
      rcases le_total (z b i) κ with a | a
      · rw [min_eq_left a]; exact le_mul_of_one_le_left (S.z0 b i) r1
      · rw [min_eq_right a]
        calc _ ≤ M := hM b i
          _ = M / κ * κ := (div_mul_cancel₀ _ S.κ0.ne').symm
          _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) S.κ0.le
    have := mul_le_mul_of_nonneg_right k (sq_nonneg ⟪u b i, e⟫)
    linarith
  have := mul_le_mul_of_nonneg_left this (S.p0 b)
  linarith

/-- If the mean square of the estimate is at most `σ Z`, the cut removes at most the share `σ / (4 κ)`. -/
theorem Cut.share_sq (S : Cut p n h u z x Z κ ω ρ) {σ : ℝ} (hσ : ∀ e, ∑ b, p b * ‖diag (u b) (z b) e‖ ^ 2 ≤ σ * ⟪Z e, e⟫) (lt : σ < 4 * κ) (e : E) :
    ∑ b, p b * (h * ⟪e, n b⟫) ^ 2 ≤ (1 - σ / (4 * κ))⁻¹ * ⟪mX p u x e, e⟫ := by
  have k4 : 0 < 4 * κ := by linarith [S.κ0]
  have r : 0 < 1 - σ / (4 * κ) := by rw [sub_pos, div_lt_one k4]; exact lt
  rw [← S.cov, inv_mul_eq_div, le_div_iff₀ r]
  have a : ⟪Z e, e⟫ - (∑ b, p b * ‖diag (u b) (z b) e‖ ^ 2) / (4 * κ) ≤ ⟪mX p u x e, e⟫ := by
    rw [S.Z_form, mX_form, sum_div, ← sum_sub_distrib]
    refine sum_le_sum fun b _ => ?_
    have := mul_le_mul_of_nonneg_left (lost (u b) S.κ0 (S.low b) e) (S.p0 b)
    calc _ = p b * (⟪diag (u b) (z b) e, e⟫ - ‖diag (u b) (z b) e‖ ^ 2 / (4 * κ)) := by ring
      _ ≤ _ := this
  have b := (div_le_div_iff_of_pos_right k4).mpr (hσ e)
  calc _ = ⟪Z e, e⟫ - σ * ⟪Z e, e⟫ / (4 * κ) := by ring
    _ ≤ _ := by linarith

end

/-- **The cut makes the step stable for every batch noise.** `t` is a bound on the share of the noise that the cut keeps. -/
theorem cut_limit (S : Cut p n h u z x Z κ ω ρ) (t1 : 1 ≤ t) (lo : ∀ e, ∑ b, p b * (h * ⟪e, n b⟫) ^ 2 ≤ t * ⟪mX p u x e, e⟫)
    (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (h0 : 0 < h) (hH : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ g * ‖x‖ ^ 2) (g0 : 0 ≤ g)
    (cs1 : c ^ 2 + s ^ 2 = 1) (s0 : 0 < s) (hq : 2 * ω + g < 4) :
    ∃ J : E →L[ℝ] E, (∀ x, H (J x) = x) ∧ ∃ Γ : E × E → ℝ,
      (∀ y, (1 - (ω + g) / 4) / ρ * ⟪y, J y⟫ ≤ Γ (y, 0) ∧ Γ (y, 0) ≤ t * (1 - ω / (4 - (ω + g)))⁻¹ * ⟪y, J y⟫) ∧
      ∀ L : Measure (E × E), Fin2 m L → ∃ C γ, 0 ≤ C ∧ 0 < γ ∧ γ < 1 ∧ ∀ k y,
        |∫ w, ⟪y, w.1 - m⟫ ^ 2 ∂law p (fun b => ContinuousLinearMap.id ℝ E - (1 / 2 : ℝ) • diag (u b) (x b)) H n m h c s L k - Γ (y, 0)| ≤
          C * γ ^ k * ⟪y, J y⟫ :=
  CutRule.cut_limit (X := mX p u x) S.p0 S.p1 sH posH h0 cs1 s0 mX_apply (fun b => diag_sym (u b) (x b)) S.hn S.X_nonneg t1 S.ρ1 lo S.hi
    (by linarith [S.ω0]) (fun x => by rw [add_mul]; exact add_le_add (S.X_le x) (hH x)) S.ω0.le (by linarith)
    (spread_of_max S.p0 S.p1 S.ω0 mX_apply (fun b => diag_sym (u b) (x b)) S.form0 fun b => diag_le (u b) (S.up b))

/-- **Cost with the cut**, without refresh. -/
theorem cut_cost (S : Cut p n h u z x Z κ ω ρ) (t1 : 1 ≤ t) (lo : ∀ e, ∑ b, p b * (h * ⟪e, n b⟫) ^ 2 ≤ t * ⟪mX p u x e, e⟫)
    (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (h0 : 0 < h) (hH : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ g * ‖x‖ ^ 2) (g0 : 0 ≤ g)
    (hq : 2 * ω + g < 4) :
    ∃ J : E →L[ℝ] E, (∀ x, H (J x) = x) ∧ ∀ X : Measure (E × E), Fin2 m X → (∀ y, ∫ w, lin m y w ∂X = 0) →
      (∀ y, ∫ w, lin m y w ^ 2 ∂X ≤ ⟪y.1, J y.1⟫ + ‖y.2‖ ^ 2) → ∀ y, ∃ C, ∀ k : ℕ,
        k * ∑ b, p b * ⟪J y, n b⟫ ^ 2 - C * (√k + 1) ≤
          ∫ w, ⟪y, w.2⟫ ^ 2 ∂NoiseCost.law p (fun b => ContinuousLinearMap.id ℝ E - (1 / 2 : ℝ) • diag (u b) (x b)) H n m h (X.prod (Measure.dirac 0)) k ∧
        ∫ w, ⟪y, w.2⟫ ^ 2 ∂NoiseCost.law p (fun b => ContinuousLinearMap.id ℝ E - (1 / 2 : ℝ) • diag (u b) (x b)) H n m h (X.prod (Measure.dirac 0)) k ≤
          t * (1 - ω / (4 - (ω + g)))⁻¹ * ρ * (k * ∑ b, p b * ⟪J y, n b⟫ ^ 2) + C * (√k + 1) :=
  CutCost.cost (Z := mX p u x) S.p0 S.p1 sH posH h0 mX_apply (fun b => diag_sym (u b) (x b)) S.hn t1 (by linarith [S.ρ1]) lo S.hi
    (by linarith [S.ω0]) (fun x => by rw [add_mul]; exact add_le_add (S.X_le x) (hH x)) S.ω0.le (by linarith)
    (spread_of_max S.p0 S.p1 S.ω0 mX_apply (fun b => diag_sym (u b) (x b)) S.form0 fun b => diag_le (u b) (S.up b))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The mean square of the estimate is the square of its mean plus the spread. It gives `σ = z + ζ` in `Cut.share_sq`. -/
theorem mean_sq {K : B → E →L[ℝ] E} {v ζ : ℝ} (p0 : ∀ b, 0 ≤ p b) (p1 : ∑ b, p b = 1) (hK : ∀ e, ∑ b, p b • K b e = Z e)
    (sK : ∀ b x y, ⟪K b x, y⟫ = ⟪x, K b y⟫) (Z0 : ∀ e, 0 ≤ ⟪Z e, e⟫) (v0 : 0 < v) (hv : ∀ e, ⟪Z e, e⟫ ≤ v * ‖e‖ ^ 2)
    (sp : ∀ e, ∑ b, p b * ‖K b e - Z e‖ ^ 2 ≤ ζ * ⟪Z e, e⟫) (e : E) : ∑ b, p b * ‖K b e‖ ^ 2 ≤ (v + ζ) * ⟪Z e, e⟫ := by
  have sZ : ∀ x y, ⟪Z x, y⟫ = ⟪x, Z y⟫ := fun x y => by
    rw [← hK, ← hK, sum_inner, inner_sum]
    exact sum_congr rfl fun b _ => by rw [inner_smul_left, inner_smul_right, sK]; simp
  have a := DampCov.cs sZ Z0 hv v0 e
  have i : ∑ b, p b * ⟪K b e, Z e⟫ = ‖Z e‖ ^ 2 := by
    have : ⟪∑ b, p b • K b e, Z e⟫ = ∑ b, p b * ⟪K b e, Z e⟫ := by
      rw [sum_inner]; exact sum_congr rfl fun b _ => by rw [inner_smul_left]; rfl
    rw [← this, hK, real_inner_self_eq_norm_sq]
  have e1 : ∑ b, p b * ‖K b e - Z e‖ ^ 2 = ∑ b, p b * ‖K b e‖ ^ 2 - ‖Z e‖ ^ 2 := by
    have : ∀ b, p b * ‖K b e - Z e‖ ^ 2 = p b * ‖K b e‖ ^ 2 - 2 * (p b * ⟪K b e, Z e⟫) + p b * ‖Z e‖ ^ 2 := fun b => by
      rw [norm_sub_sq_real]; ring
    simp only [this]
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, i, ← sum_mul, p1]; ring
  linarith [sp e]

end cut

end RTS.StepRule
