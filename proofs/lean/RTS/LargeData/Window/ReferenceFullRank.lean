import RTS.LargeData.GaussianRates.GaussianRate
import RTS.LargeData.WarmUp.WarmUpTheorem

/-!
# The Gaussian chain when the noise has full rank (paper: `thm:large-data`, `prop:gauss-rate`)

`thm:step-rule` bounds the covariance of the position by the excess of the noise over the cut, divided by `tanh (γ h / 2)`, because only the refresh removes this excess
in general. For many data `γ h` tends to zero. If the damping has a lower bound `α` in every direction, it removes the excess as well, and `tanh (γ h / 2)` can be
replaced by `α`.

* `stat_core`: what follows from the limits of the second moments: the stationary law, its mean and covariance, and the approach to it.
* `algo_full`: the limits for the algorithm with the damping bound `α`.
* `stat_limit`: the second moments of a stationary law are the limits of the second moments of the chain.
* `rule_bounds`, `relax_bounds`: the numbers of `thm:step-rule` and of `thm:warm-up` for a stationary law.
-/

open Finset Real MeasureTheory Measure ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.BigWinRate

open CutSharp AlgoTwo BatchVar DampCov DampLimit NoiseLimit HalvesRule RandomStep RateAlgo RateTransport GsrForm GsrPair GsrLaw GsrStep GsrCore GsrMain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

section general

variable {B : Type*} [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
variable {p : B → ℝ} {K : B → E →L[ℝ] E} {A H I V : E →L[ℝ] E} {n : B → E} {m : E} {h c s q α l : ℝ} {ν : Measure B} [IsProbabilityMeasure ν]

/-- **The stationary law and the approach to it**, from the limits `Γ` of the second moments. -/
theorem stat_core (D : Dat p K A H I V h c s q α l) (hν : ∀ b, ν.real {b} = p b) (hn : ∑ b, p b • n b = 0) {a' a : ℝ} (a0 : 0 ≤ a) {Γ : E × E → ℝ}
    (b1 : ∀ z, a' * Gs I V z ≤ Γ z ∧ Γ z ≤ a * Gs I V z)
    (lim : ∀ X : Measure (E × E), Fin2 m X → ∃ C γ, 0 ≤ C ∧ 0 < γ ∧ γ < 1 ∧ ∀ k z,
      |∫ w, lin m z w ^ 2 ∂law p K H n m h c s X k - Γ z| ≤ C * γ ^ k * Gs I V z) :
    ∃ μs : Measure (E × E), Fin2 m μs ∧ Pc ν K H n m h c s ∘ₘ μs = μs ∧
      (∀ μ' : Measure (E × E), IsProbabilityMeasure μ' → Pc ν K H n m h c s ∘ₘ μ' = μ' → μ' = μs) ∧ (∀ y, ∫ o, ⟪y, o.1⟫ ∂μs = ⟪y, m⟫) ∧
      (∀ y, a' * ⟪y, I y⟫ ≤ ∫ o, ⟪y, o.1 - m⟫ ^ 2 ∂μs ∧ ∫ o, ⟪y, o.1 - m⟫ ^ 2 ∂μs ≤ a * ⟪y, I y⟫) ∧
      ∀ (X : Measure (E × E)) (N : ℝ), Fin2 m X → 0 ≤ N →
        ∫⁻ o, ENNReal.ofReal (⟪H (o.1 - m), o.1 - m⟫ + 5 / 3 * ‖o.2‖ ^ 2) ∂X ≤ ENNReal.ofReal N → ∀ k : ℕ,
        ∃ Q ∈ Cpl μs ((Pc ν K H n m h c s ^ k : Kernel _ _) ∘ₘ X), ∀ u : E, ∫⁻ o, ENNReal.ofReal (⟪u, o.1.1 - o.2.1⟫ ^ 2) ∂Q ≤
          ENNReal.ofReal (kap h c α l * (1 - rg h c α l) ^ k * ⟪u, I u⟫ * (5 / 3 * a + N)) := by
  obtain ⟨μs, pμ, inv, f2, uni⟩ := law_exists (n := n) (m := m) D hν
  have mom := stat_moments hν lim f2 inv
  have top : ∀ z, ∫ w, lin m z w ^ 2 ∂μs ≤ a * Gs I V z := fun z => by rw [mom]; exact (b1 z).2
  have pos : ∀ y : E, ∫ o, ⟪y, o.1 - m⟫ ^ 2 ∂μs = Γ (y, 0) := fun y => by rw [← mom]; simp [lin]
  have gs : ∀ y : E, Gs I V (y, 0) = ⟪y, I y⟫ := fun y => by simp [Gs]
  have lx : ∀ u : E, (fun o : E × E => ⟪u, o.1 - m⟫) = lin m (u, 0) := fun u => funext fun o => by simp [lin]
  have mean : ∀ u, ∫ q, ⟪u, q.1⟫ ∂μs = ⟪u, m⟫ := fun u => by
    have k0 := stat_mean D hν hn a0 f2 inv top (u, 0)
    have i1 : Integrable (fun q : E × E => ⟪u, q.1 - m⟫) μs := by
      rw [lx]; exact (f2.2 (u, 0)).integrable one_le_two
    have e1 : ∫ q, ⟪u, q.1 - m⟫ ∂μs = 0 := by simpa [lin] using k0
    have e2 : ∀ q : E × E, ⟪u, q.1⟫ = ⟪u, q.1 - m⟫ + ⟪u, m⟫ := fun q => by rw [inner_sub_right]; ring
    simp only [e2]
    rw [integral_add i1 (integrable_const _), e1, integral_const, probReal_univ, one_smul, zero_add]
  exact ⟨μs, f2, inv, uni, mean, fun y => by rw [pos, ← gs]; exact b1 _, fun X N fX N0 hX k => couple D hν hn a0 f2 inv top fX N0 hX k⟩

end general

variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] {w : ι → ℝ} {ξ : ι → E} {H : E →L[ℝ] E} {m : E} {h γ l S2 : ℝ}

/-- **The algorithm with noise of full rank.** `z` bounds the mean of the cut estimates from above and `α` bounds it from below, and `g` bounds `h² H`. The upper
factor `a` contains the mean excess over the cut relative to `α`. -/
theorem algo_full (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∑ x, w x • ξ x = 0) (hN : 2 ≤ Fintype.card J)
    (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (l0 : 0 < l) (hl : ∀ x, l * ‖x‖ ^ 2 ≤ ⟪H x, x⟫) (h0 : 0 < h) (hγ : 0 < γ) {z g α a : ℝ} (z0 : 0 ≤ z)
    (z1 : z ≤ 3 / 2) (g0 : 0 < g) (g1 : g ≤ 0.16) (hH : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ g * ‖x‖ ^ 2) (hS : ∀ e, ⟪Cv w ξ e, e⟫ ≤ S2 * ‖e‖ ^ 2) (S0 : 0 ≤ S2)
    (hz : ∀ e, ⟪Cm (pr w) (fun β : J → ι => Rb ξ h β) (3 / 2) e, e⟫ ≤ z * ‖e‖ ^ 2) (α0 : 0 < α)
    (hα : ∀ e, α * ‖e‖ ^ 2 ≤ ⟪Cm (pr w) (fun β : J → ι => Rb ξ h β) (3 / 2) e, e⟫) (a1 : 1 ≤ a)
    (ha : 1 + exc J w ξ h / α ≤ a * (1 - 3 / 16 * Gu (3 / 2) (19 / 16 * z + g))) :
    ∃ I V : E →L[ℝ] E, Dat (pp (pr w)) (Kg J ξ h) (Ag J w ξ h) H I V h (exp (-γ * h)) √(1 - exp (-2 * γ * h)) (19 / 16 * z + g)
        (19 / 32 * min (h ^ 2 * S2 / (2 * Fintype.card J)) (3 / 2)) l ∧ ∃ Γ : E × E → ℝ,
      (∀ x, WarmBounds.lo z g * Gs I V x ≤ Γ x ∧ Γ x ≤ a * Gs I V x) ∧
      ∀ X : Measure (E × E), Fin2 m X → ∃ C' ρ, 0 ≤ C' ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ k x,
        |∫ y, lin m x y ^ 2 ∂law (pp (pr w)) (Kg J ξ h) H (nv (av ξ)) m h (exp (-γ * h)) √(1 - exp (-2 * γ * h)) X k - Γ x| ≤ C' * ρ ^ k * Gs I V x := by
  have T := half_batch (J := J) (h := h) w0 w1 hξ hN
  obtain ⟨r3, r4⟩ := refresh hγ h0
  have c0 := exp_pos (-γ * h)
  have c1 : exp (-γ * h) < 1 := by rw [exp_lt_one_iff]; nlinarith [mul_pos hγ h0]
  have ex : ∀ (β : J → ι) (x : E), ⟪Rb ξ h β x, x⟫ ≤ (3 / 2 + max (h ^ 2 * top ξ β - 3 / 2) 0) * ‖x‖ ^ 2 := fun β x =>
    (half_top h β x).trans (by
      have := le_max_left (h ^ 2 * top ξ β - 3 / 2) 0
      gcongr; linarith)
  obtain ⟨L, hL⟩ : ∃ L, L = exc J w ξ h := ⟨_, rfl⟩
  have L0 : 0 ≤ L := by rw [hL]; exact sum_nonneg fun β _ => mul_nonneg (T.p0 β) (le_max_right _ _)
  rw [← hL] at ha
  have Z0 : 0 ≤ 19 / 32 * min (h ^ 2 * S2 / (2 * Fintype.card J)) (3 / 2) := mul_nonneg (by norm_num) (le_min (by positivity) (by norm_num))
  obtain ⟨I, V, D, Γ, b1, l1⟩ := split_dat (m := m) (n := nv (av ξ)) (H := H) (ζ := 3 / 4) (q := 19 / 16 * z + g) (a := a) (t := 1 + L / α) (L := 0)
    (T.pair (ω := 3 / 2) (by norm_num)) (by norm_num) sH l0 hl h0 (fun x => (hH x).trans (by gcongr)) r3 r4 c0.le c1
    T.noise_mean (by norm_num) (fun e => by have := (T.pair (ω := 3 / 2) (by norm_num)).U_le e; norm_num at this ⊢; exact this)
    (by positivity) (by linarith) (fun x => by linarith [hz x, hH x]) Z0 (damp_top w0 w1 hξ hN hS) (fun e => by rw [T.noise_cov]; exact T.below e)
    (fun e => by
      rw [T.noise_cov]
      have k := T.missed (fun β => le_max_right (h ^ 2 * top ξ β - 3 / 2) 0) ex e
      have k2 : L * ‖e‖ ^ 2 ≤ L / α * ⟪Cm (pr w) (fun β : J → ι => Rb ξ h β) (3 / 2) e, e⟫ := by
        calc L * ‖e‖ ^ 2 = L / α * (α * ‖e‖ ^ 2) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left (hα e) (by positivity)
      have k3 : (∑ β : J → ι, pr w β * max (h ^ 2 * top ξ β - 3 / 2) 0) = L := by rw [hL]; rfl
      rw [k3] at k
      linarith) a1 (by positivity) le_rfl (by
      have e : (3 : ℝ) / 4 / 4 = 3 / 16 := by norm_num
      rw [e]; exact ha)
    (by
      have : 0 ≤ (1 - exp (-γ * h)) * (a - 1) := mul_nonneg (by linarith) (by linarith)
      have k : 0 ≤ 4 * (1 - (19 / 16 * z + g) / 4) ^ 2 := by positivity
      rw [zero_mul, mul_assoc]; exact mul_nonneg k this)
  have lw : WarmBounds.lo z g ≤ min (1 - (19 / 16 * z + g) / 4) (1 + 3 / 4 / 4 * Gl (3 / 2))⁻¹ :=
    le_min (min_le_left _ _) ((min_le_right _ _).trans (by unfold Gl; norm_num))
  refine ⟨I, V, D, Γ, fun x => ⟨(mul_le_mul_of_nonneg_right lw (D.st.Gs_nonneg x)).trans (b1 x).1, (b1 x).2⟩, l1⟩

variable [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))] {ν : Measure ((J → ι) × (J → ι))} [IsProbabilityMeasure ν]

/-- The kernel of the algorithm is the kernel of the chain. -/
theorem Pg_eq (hN : 2 ≤ Fintype.card J) : Pg ν ξ H m h γ = Pc ν (Kg J ξ h) H (nv (av ξ)) m h (exp (-γ * h)) √(1 - exp (-2 * γ * h)) := pa_eq hN

/-- **The second moments of a stationary law** are the limits of the second moments of the chain. -/
theorem stat_limit (hN : 2 ≤ Fintype.card J) (hν : ∀ b, ν.real {b} = pp (pr w) b) {μs : Measure (E × E)} [IsProbabilityMeasure μs]
    (inv : Pg ν ξ H m h γ ∘ₘ μs = μs) {f : E × E → ℝ} {S K : ℝ}
    (conv : ∃ C ρ, 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ k : ℕ, |∫ x, f x ∂run J w ξ H m h γ μs k - S| ≤ C * ρ ^ k * K) : ∫ x, f x ∂μs = S := by
  obtain ⟨C, ρ, C0, ρ0, ρ1, k⟩ := conv
  have fix : ∀ j : ℕ, run J w ξ H m h γ μs j = μs := fun j => by
    rw [run_pow hN hν]
    induction j with
    | zero => rw [pow_zero]; exact Measure.id_comp
    | succ j ih => rw [pow_succ_comp, ih]; exact inv
  simp only [fix] at k
  have t : Tendsto (fun j : ℕ => C * ρ ^ j * K) atTop (𝓝 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one ρ0.le ρ1).const_mul C).mul_const K
    simpa using this
  have : |∫ x, f x ∂μs - S| ≤ 0 := ge_of_tendsto' t k
  exact sub_eq_zero.mp (abs_nonpos_iff.mp this)

/-- The numbers of `thm:step-rule` for a stationary law. -/
theorem rule_bounds (hN : 2 ≤ Fintype.card J) (hν : ∀ b, ν.real {b} = pp (pr w) b) (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1)
    (hξ : ∑ x, w x • ξ x = 0) (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (hγ : 0 < γ) (h0 : 0 < h)
    (hH : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ 0.16 * ‖x‖ ^ 2) (rule : Rule J w ξ γ h) {μs : Measure (E × E)} (f2 : Fin2 m μs) (inv : Pg ν ξ H m h γ ∘ₘ μs = μs) :
    ∃ I : E →L[ℝ] E, (∀ x, H (I x) = x) ∧
      ∀ y, 0.841 * ⟪y, I y⟫ ≤ ∫ o, ⟪y, o.1 - m⟫ ^ 2 ∂μs ∧ ∫ o, ⟪y, o.1 - m⟫ ^ 2 ∂μs ≤ 1.146 * ⟪y, I y⟫ := by
  have := f2.1
  obtain ⟨I, HI, st, -⟩ := step_rule (m := m) (γ := γ) w0 w1 hξ hN sH posH hγ
  obtain ⟨S, conv, -, bd⟩ := st h h0 hH
  refine ⟨I, HI, fun y => ?_⟩
  obtain ⟨C, ρ, C0, ρ0, ρ1, k⟩ := conv μs f2
  rw [stat_limit hN hν inv ⟨C, ρ, C0, ρ0, ρ1, fun j => k j y⟩]
  exact bd rule y

/-- **The numbers of `thm:warm-up` for a stationary law**: a step that satisfies the rule with the thresholds divided by `1 - t`, and `h² H ≤ g`. -/
theorem relax_bounds (hN : 2 ≤ Fintype.card J) (hν : ∀ b, ν.real {b} = pp (pr w) b) (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1)
    (hξ : ∑ x, w x • ξ x = 0) (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (hγ : 0 < γ) (h0 : 0 < h) {t g : ℝ} (t1 : t < 1)
    (g0 : 0 < g) (q3 : 19 / 16 * (0.4 / (1 - t)) + g ≤ 3) (hH : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ g * ‖x‖ ^ 2)
    (rel : WarmRule.Relax (pr w) (both (J := J) ξ) (top ξ) t γ h) {μs : Measure (E × E)} (f2 : Fin2 m μs) (inv : Pg ν ξ H m h γ ∘ₘ μs = μs) :
    ∃ I : E →L[ℝ] E, (∀ x, H (I x) = x) ∧
      ∀ y, WarmBounds.lo (0.4 / (1 - t)) g * ⟪y, I y⟫ ≤ ∫ o, ⟪y, o.1 - m⟫ ^ 2 ∂μs ∧
        ∫ o, ⟪y, o.1 - m⟫ ^ 2 ∂μs ≤ WarmBounds.up (0.4 / (1 - t)) g (0.41 / (1 - t)) * ⟪y, I y⟫ := by
  have := f2.1
  obtain ⟨⟨I, S, HI, -, bd, conv⟩, -⟩ := WarmUp.good (m := m) (WarmUp.halves (J := J) w0 w1 hξ hN) sH posH hγ t1 g0 q3 h0 rel hH
  refine ⟨I, HI, fun y => ?_⟩
  obtain ⟨C, ρ, C0, ρ0, ρ1, k⟩ := conv μs f2
  have e : ∫ o, ⟪y, o.1 - m⟫ ^ 2 ∂μs = ⟪y, S y⟫ := stat_limit hN hν inv ⟨C, ρ, C0, ρ0, ρ1, fun j => by
    rw [WarmUp.run_chain hN]
    simpa only [sq] using k j y y⟩
  rw [e]; exact bd y

end RTS.BigWinRate
