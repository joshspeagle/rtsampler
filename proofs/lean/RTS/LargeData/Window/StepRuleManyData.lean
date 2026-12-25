import RTS.LargeData.Window.AlgorithmToReferenceLaw

/-!
# The step rule for many data (paper: `thm:large-data`, `thm:step-rule`)

The second condition of the step rule bounds the mean excess over the cut by `0.41 tanh (γ h / 2)`. With `h = β / N` this is of the order `1 / N`. For many data the damping has a lower bound `α`
in every direction, and a bound `η` of the mean excess that does not depend on `N` is enough. The threshold of the first condition may be `8/15` in place of `0.4`, because the curvature
`h² N H` is close to zero. The numbers `0.841` and `1.146` of `thm:step-rule` stay the same.

* `Soft`: the rule with these thresholds.
* `soft_bounds`: the covariance of a stationary law under this rule.
* `soft_cov`: `η` comes before the data set.
* `soft_win`: the window theorem under this rule.
-/

open Finset Real MeasureTheory Measure ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.BigWinSoft

open BigDefs BigWin BigWinNoise BigWinRate BigWinRef BigDataBall CutSharp AlgoTwo BatchVar DampCov NoiseLimit HalvesRule GsrForm GsrStep GsrCore GsrMain

/-- **The step rule for many data.** The largest eigenvalue of the mean estimate averages at most `8/15`, and the mean excess over the cut is at most `η`. -/
def Soft (J : Type*) [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (w : ι → ℝ) (ξ : ι → E) (η h : ℝ) : Prop :=
  h ^ 2 * ∑ b : (J → ι) × (J → ι), pp (pr w) b * both ξ b ≤ 8 / 15 ∧ exc J w ξ h ≤ η

section bounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] {w : ι → ℝ} {ξ : ι → E} {H : E →L[ℝ] E} {m : E} {h γ l g α a η : ℝ}

/-- The first condition bounds the mean of the cut estimates. -/
theorem cut_top (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∑ x, w x • ξ x = 0) (hN : 2 ≤ Fintype.card J) {z : ℝ}
    (hz : h ^ 2 * ∑ b : (J → ι) × (J → ι), pp (pr w) b * both ξ b ≤ z) (e : E) :
    ⟪Cm (pr w) (fun β : J → ι => Rb ξ h β) (3 / 2) e, e⟫ ≤ z * ‖e‖ ^ 2 := by
  letI : MeasurableSpace E := borel E
  haveI : BorelSpace E := ⟨rfl⟩
  refine ((half_batch (J := J) (h := h) w0 w1 hξ hN).below e).trans ?_
  have a := (half_batch (J := J) (h := 1) w0 w1 hξ hN).rule_mean le_rfl e
  have b : ∑ β : J → ι, pr w β * ⟪Rb ξ h β e, e⟫ = h ^ 2 * ∑ β : J → ι, pr w β * ⟪Rb ξ 1 β e, e⟫ := by
    rw [mul_sum]
    refine sum_congr rfl fun β _ => ?_
    rw [← CutSharp.Rb_scale ξ h β]
    change pr w β * ⟪h ^ 2 • Rb ξ 1 β e, e⟫ = _
    rw [real_inner_smul_left]; ring
  rw [b]
  calc _ ≤ h ^ 2 * ((∑ b : (J → ι) × (J → ι), pp (pr w) b * both ξ b) * ‖e‖ ^ 2) := mul_le_mul_of_nonneg_left a (sq_nonneg h)
    _ = h ^ 2 * (∑ b : (J → ι) × (J → ι), pp (pr w) b * both ξ b) * ‖e‖ ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hz (sq_nonneg _)

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))]
variable {ν : Measure ((J → ι) × (J → ι))} [IsProbabilityMeasure ν]

/-- **The covariance of a stationary law under the rule for many data.** `α` is a lower bound of the mean cut estimate, and `g` bounds `h² H`. -/
theorem soft_bounds (hN : 2 ≤ Fintype.card J) (hν : ∀ b, ν.real {b} = pp (pr w) b) (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∑ x, w x • ξ x = 0)
    (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (l0 : 0 < l) (hl : ∀ x, l * ‖x‖ ^ 2 ≤ ⟪H x, x⟫) (h0 : 0 < h) (hγ : 0 < γ) (g0 : 0 < g) (g1 : g ≤ 0.16)
    (hH : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ g * ‖x‖ ^ 2) (α0 : 0 < α) (hα : ∀ e, α * ‖e‖ ^ 2 ≤ ⟪Cm (pr w) (fun β : J → ι => Rb ξ h β) (3 / 2) e, e⟫) (a1 : 1 ≤ a)
    (ha : 1 + η / α ≤ a * (1 - 3 / 16 * Gu (3 / 2) (19 / 16 * (8 / 15) + g))) (soft : Soft J w ξ η h) {μs : Measure (E × E)} (f2 : Fin2 m μs)
    (inv : Pg ν ξ H m h γ ∘ₘ μs = μs) :
    ∃ I : E →L[ℝ] E, (∀ x, H (I x) = x) ∧
      ∀ y, WarmBounds.lo (8 / 15) g * ⟪y, I y⟫ ≤ ∫ o, ⟪y, o.1 - m⟫ ^ 2 ∂μs ∧ ∫ o, ⟪y, o.1 - m⟫ ^ 2 ∂μs ≤ a * ⟪y, I y⟫ := by
  have hS : ∀ e, ⟪Cv w ξ e, e⟫ ≤ ‖Cv w ξ‖ * ‖e‖ ^ 2 := fun e => by
    refine (real_inner_le_norm _ _).trans ?_
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
  obtain ⟨I, V, dat, Γ, b1, lim⟩ := algo_full (m := m) (z := 8 / 15) (g := g) (a := a) w0 w1 hξ hN sH l0 hl h0 hγ (by norm_num) (by norm_num) g0 g1 hH hS (norm_nonneg _)
    (cut_top w0 w1 hξ hN soft.1) α0 hα a1 (le_trans (by have := soft.2; gcongr) ha)
  obtain ⟨μ', -, -, uni, -, cov, -⟩ := stat_core (n := nv (av ξ)) (m := m) (ν := ν) dat hν (half_batch (J := J) (h := h) w0 w1 hξ hN).noise_mean
    (zero_le_one.trans a1) b1 lim
  rw [← Pg_eq hN] at uni
  rw [uni μs f2.1 inv]
  exact ⟨I, dat.st.HJ, cov⟩

end bounds

universe u v

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {J : Type*} [Fintype J] [DecidableEq J]

/-- **The covariance under the rule for many data.** The bound `η` of the mean excess comes before the data set. -/
theorem soft_cov (hN : 2 ≤ Fintype.card J) {κ l ς r β₀ β₁ : ℝ} (κ1 : 1 ≤ κ) (ς0 : 0 < ς) (r0 : 0 < r) (β0 : 0 < β₀) (β01 : β₀ ≤ β₁) (C₀ : ℝ) :
    ∃ η : ℝ, 0 < η ∧ ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ {ι : Type u} [Fintype ι] [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))], N₀ ≤ Fintype.card ι →
      ∀ {g : ι → E → E} {m : E} {H : E →L[ℝ] E}, Data g m H κ l ς r → ∀ q₀, √(Fintype.card ι) * ‖q₀ - m‖ ≤ C₀ →
      ∀ (ν : Measure ((J → ι) × (J → ι))) [IsProbabilityMeasure ν], (∀ b, ν.real {b} = pp (pr (unif ι)) b) →
      ∀ h γ, β₀ ≤ Fintype.card ι * h → Fintype.card ι * h ≤ β₁ → 0 < γ → Soft J (unif ι) (fun i => err g i q₀) η h → ∀ μs : Measure (E × E), Fin2 m μs →
        Pg ν (fun i => err g i q₀) ((Fintype.card ι : ℝ) • H) m h γ ∘ₘ μs = μs →
        ∃ I : E →L[ℝ] E, (∀ x, H (I x) = x) ∧ ∀ y, 0.841 * ⟪y, I y⟫ ≤ Fintype.card ι * ∫ o, ⟪y, o.1 - m⟫ ^ 2 ∂μs ∧
          Fintype.card ι * ∫ o, ⟪y, o.1 - m⟫ ^ 2 ∂μs ≤ 1.146 * ⟪y, I y⟫ := by
  obtain ⟨α, L, α0, L0, N₁, N1, noise⟩ := noise_start.{u, v} (E := E) (l := l) hN κ1 ς0 r0 β0 β01 C₀
  refine ⟨α / 1600, by positivity, N₁ + ⌈κ * β₁ ^ 2 / 0.002⌉₊, by omega, ?_⟩
  intro ι _ _ _ hn g m H D q₀ hq ν _ hν h γ h1 h2 γp soft μs f2 inv
  have card0 : 0 < Fintype.card ι := by omega
  have N0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast card0
  have h0 : 0 < h := (mul_pos_iff_of_pos_left N0).mp (β0.trans_le h1)
  have big : κ * β₁ ^ 2 ≤ 0.002 * Fintype.card ι := by
    have : κ * β₁ ^ 2 / 0.002 ≤ Fintype.card ι := (Nat.le_ceil _).trans (by exact_mod_cast (by omega))
    rw [div_le_iff₀ (by norm_num)] at this; linarith
  obtain ⟨n1, -⟩ := noise (by omega) D q₀ hq h h1 h2
  obtain ⟨I, HI, b⟩ := soft_bounds hN hν unif_nonneg (unif_sum card0) (err_mean card0 g q₀) (symm_N D _) (mul_pos N0 D.l0) (low_N D N0.le) h0 γp (g := 0.002)
    (a := 1.146) (by norm_num) (by norm_num) (curv D N0 h0.le h2 big) α0 n1 (by norm_num) (by
      have e : α / 1600 / α = 1 / 1600 := by field_simp
      rw [e]; unfold Gu; norm_num) soft f2 inv
  refine cov_scale N0 ⟨I, HI, fun y => ⟨le_trans (mul_le_mul_of_nonneg_right ?_ ?_) (b y).1, (b y).2⟩⟩
  · unfold WarmBounds.lo WarmBounds.uu; norm_num
  · rcases eq_or_ne (I y) 0 with h | h
    · rw [h, inner_zero_right]
    · have := (pos_N D N0 _ h).le; rwa [HI] at this

variable {ι : Type*} [Fintype ι] [MeasurableSpace (J → ι)] {g : ι → E → E} {m q₀ : E} {H : E →L[ℝ] E} {ν : Measure ((J → ι) × (J → ι))} [IsProbabilityMeasure ν]

omit [DecidableEq J] in
/-- Other bounds of the covariance of the stationary law may replace those in `Win`. -/
theorem win_cov {h γ a' a b' b ε T₀ T : ℝ} {μ : Measure (E × E)} (W : Win g m H q₀ ν h γ μ a' a ε T₀ T)
    (cov : ∀ μs : Measure (E × E), Fin2 m μs → Pg ν (fun i => err g i q₀) ((Fintype.card ι : ℝ) • H) m h γ ∘ₘ μs = μs →
      ∃ I : E →L[ℝ] E, (∀ x, H (I x) = x) ∧ ∀ y, b' * ⟪y, I y⟫ ≤ Fintype.card ι * ∫ o, ⟪y, o.1 - m⟫ ^ 2 ∂μs ∧
        Fintype.card ι * ∫ o, ⟪y, o.1 - m⟫ ^ 2 ∂μs ≤ b * ⟪y, I y⟫) : Win g m H q₀ ν h γ μ b' b ε T₀ T := by
  obtain ⟨μs, f2, inv, uni, mean, -, cpl⟩ := W
  exact ⟨μs, f2, inv, uni, mean, cov μs f2 inv, cpl⟩

end RTS.BigWinSoft
