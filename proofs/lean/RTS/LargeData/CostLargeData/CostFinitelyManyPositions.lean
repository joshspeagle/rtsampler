import RTS.LargeData.CostLargeData.CostFiniteAverages
import RTS.LargeData.GaussianRates.AlgorithmRateHypotheses
import RTS.Cost.CostLaw.CostUnderStepRule
import RTS.Accuracy.GrowingNoise.BayesianRegression
import RTS.LargeData.CostLargeData.CostReferenceUniform

/-!
# The cost of finitely many positions in the setting of the cost law (paper: `cor:ld-cost`, a sharper rate for `thm:cost-law`(i))

`thm:cost-law`(i) bounds the distance of the cost of the average of `k` positions to its limit by `C / √k`, where `C` depends on the direction. Here the bound is `C / k`, with one constant for all directions. This covers the recorded
positions. For the midpoints `CostRule.cost_law` has the rate `C / √k`.

* `energy_fin`: a start with finite second moments has a finite energy.
* `same_limit`: the two forms of the cost law have the same limit.
* `explicit`: the bound with the numbers of `prop:gauss-rate` and the energy of the start.
* `main`: the bound `C / k` for every Gaussian target, every noise and every start with finite second moments.
* `cost_law`: together with `CostRule.cost_law`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.BigCostSharp

open DampCov NoiseLimit
open BatchVar (pr pr_nonneg pr_sum Cv)
open CutSharp (pp)
open CostHalves (Limit Within lam)
open CostRule (Tends)
open HalvesRule (Rule exc)
open GsrForm (rg)
open GsrCore (kap)
open GsrStep (algo_dat run_law)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {ι J : Type*} [Fintype ι] [Fintype J] [DecidableEq J] {w : ι → ℝ} {ξ : ι → E} {H I : E →L[ℝ] E} {m : E} {h γ : ℝ}

/-- **A start with finite second moments has a finite energy.** -/
theorem energy_fin {X : Measure (E × E)} (fX : Fin2 m X) (H : E →L[ℝ] E) :
    ∃ N : ℝ, 0 ≤ N ∧ ∫⁻ o, ENNReal.ofReal (⟪H (o.1 - m), o.1 - m⟫ + 5 / 3 * ‖o.2‖ ^ 2) ∂X ≤ ENNReal.ofReal N := by
  have b := stdOrthonormalBasis ℝ E
  have i1 : Integrable (fun o : E × E => ‖o.1 - m‖ ^ 2) X := by
    have k : (fun o : E × E => ‖o.1 - m‖ ^ 2) = fun o => ∑ i, lin m (b i, 0) o ^ 2 := by
      funext o
      simp only [lin, inner_zero_left, add_zero]
      exact (b.sum_sq_inner_right (o.1 - m)).symm
    rw [k]
    exact integrable_finsetSum _ fun i _ => (fX.2 (b i, 0)).integrable_sq
  have i2 : Integrable (fun o : E × E => ‖o.2‖ ^ 2) X := by
    have k : (fun o : E × E => ‖o.2‖ ^ 2) = fun o => ∑ i, lin m (0, b i) o ^ 2 := by
      funext o
      simp only [lin, inner_zero_left, zero_add]
      exact (b.sum_sq_inner_right o.2).symm
    rw [k]
    exact integrable_finsetSum _ fun i _ => (fX.2 (0, b i)).integrable_sq
  have i3 : Integrable (fun o : E × E => ‖H‖ * ‖o.1 - m‖ ^ 2 + 5 / 3 * ‖o.2‖ ^ 2) X := (i1.const_mul _).add (i2.const_mul _)
  have p : ∀ o : E × E, 0 ≤ ‖H‖ * ‖o.1 - m‖ ^ 2 + 5 / 3 * ‖o.2‖ ^ 2 := fun o => by positivity
  refine ⟨∫ o, (‖H‖ * ‖o.1 - m‖ ^ 2 + 5 / 3 * ‖o.2‖ ^ 2) ∂X, integral_nonneg p, ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal i3 (.of_forall p)]
  refine lintegral_mono fun o => ENNReal.ofReal_le_ofReal ?_
  have := (real_inner_le_norm (H (o.1 - m)) (o.1 - m)).trans (mul_le_mul_of_nonneg_right (H.le_opNorm _) (norm_nonneg _))
  have e : ‖H‖ * ‖o.1 - m‖ * ‖o.1 - m‖ = ‖H‖ * ‖o.1 - m‖ ^ 2 := by ring
  rw [e] at this
  linarith

/-- A sequence with two rates has one limit. -/
theorem same_limit {f : ℕ → ℝ} {a b A B : ℝ} (h : ∀ k : ℕ, 0 < k → |f k - a| ≤ A / √k) (h' : ∀ k : ℕ, 0 < k → |f k - b| ≤ B / k) : a = b := by
  have t1 : Tendsto f atTop (𝓝 a) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ((eventually_gt_atTop 0).mono fun k hk => h k hk) ?_
    exact tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have t2 : Tendsto f atTop (𝓝 b) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ((eventually_gt_atTop 0).mono fun k hk => h' k hk) ?_
    exact tendsto_const_div_atTop_nhds_zero_nat B
  exact tendsto_nhds_unique t1 t2

/-- **The cost of the average of the first `k` positions, with an explicit constant.** The target is `N(m, H⁻¹)` with `h² H ≤ 0.16` and `H ≥ l`, and the errors of the scores have any law on a finite set, with a covariance of at most `S2`. The number
`κ false u` is the limit of the cost in `thm:cost-law`. The numbers `rg` and `kap` are `ρ` and `κ` of `prop:gauss-rate`, the maximum is the number `τ` there, and `N` bounds the energy of the start. -/
theorem explicit (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∑ x, w x • ξ x = 0) (hN : 2 ≤ Fintype.card J) (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) {l : ℝ} (l0 : 0 < l) (low : ∀ x, l * ‖x‖ ^ 2 ≤ ⟪H x, x⟫)
    (h0 : 0 < h) (γ0 : 0 < γ) (hH : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ 0.16 * ‖x‖ ^ 2) {S2 : ℝ} (hS : ∀ e, ⟪Cv w ξ e, e⟫ ≤ S2 * ‖e‖ ^ 2) (S20 : 0 ≤ S2) (HI : ∀ x, H (I x) = x) {κ : Bool → E → ℝ} (T : Tends J w ξ H I m h γ κ)
    {X : Measure (E × E)} (fX : Fin2 m X) {N : ℝ} (N0 : 0 ≤ N) (en : ∫⁻ o, ENNReal.ofReal (⟪H (o.1 - m), o.1 - m⟫ + 5 / 3 * ‖o.2‖ ^ 2) ∂X ≤ ENNReal.ofReal N) {u : E} (hu : u ≠ 0) {k : ℕ} (k0 : 0 < k) :
    |CostHalves.cost false J w ξ (3 / 2) H I m h γ (X.prod (dirac 0)) u k - κ false u| ≤
      2 * Fintype.card J * (48 * (kap h (exp (-γ * h)) (19 / 32 * min (h ^ 2 * S2 / (2 * Fintype.card J)) (3 / 2)) l * (10 / 3 * max 1.485 (1 + 0.944 * (exc J w ξ h / tanh (γ * h / 2))) + N)) /
        rg h (exp (-γ * h)) (19 / 32 * min (h ^ 2 * S2 / (2 * Fintype.card J)) (3 / 2)) l ^ 2) / k := by
  classical
  have posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫ := fun x hx => lt_of_lt_of_le (mul_pos l0 (pow_pos (norm_pos_iff.mpr hx) 2)) (low x)
  -- the law of a batch
  let _ : MeasurableSpace (J → ι) := ⊤
  have p1 : ∑ b : (J → ι) × (J → ι), pp (pr w) b = 1 := by simp only [pp, Fintype.sum_prod_type, ← mul_sum, pr_sum w1, mul_one]
  obtain ⟨ν, _, hν⟩ := CutSharp.law_batch (μ := pp (pr (J := J) w)) (fun b => mul_nonneg (pr_nonneg w0 _) (pr_nonneg w0 _)) p1
  -- the facts on the chain
  obtain ⟨I', V, D, Γ, b1, l1⟩ := algo_dat (m := m) w0 w1 hξ hN sH l0 low h0 γ0 hH hS S20
  have e₁ := BigCostRef.inv_unique posH HI D.st.HJ
  rw [e₁] at D b1 l1
  -- the limit of the cost law
  have ex : ∀ (β : J → ι) (x : E), ⟪CutSharp.Rb ξ h β x, x⟫ ≤ (3 / 2 + max (h ^ 2 * HalvesRule.top ξ β - 3 / 2) 0) * ‖x‖ ^ 2 := fun β x =>
    (HalvesRule.half_top h β x).trans (by
      have := le_max_left (h ^ 2 * HalvesRule.top ξ β - 3 / 2) 0
      gcongr; linarith)
  obtain ⟨I₂, HI₂, κ₂, L, -⟩ := CostHalves.algo2_every (m := m) (J := J) w0 w1 hξ hN sH posH h0 γ0 hH (l := fun β => max (h ^ 2 * HalvesRule.top ξ β - 3 / 2) 0) (fun β => le_max_right _ _) ex
  have e₂ := BigCostRef.inv_unique posH HI HI₂
  rw [e₂] at L
  obtain ⟨a, ha⟩ : ∃ a, a = max 1.485 (1 + 0.944 * (exc J w ξ h / tanh (γ * h / 2))) := ⟨_, rfl⟩
  have a0 : 0 ≤ a := by rw [ha]; exact le_trans (by norm_num) (le_max_left _ _)
  rw [← ha] at b1 ⊢
  have := fX.1
  have lim : ∀ X : Measure (E × E), Fin2 m X → ∃ C ρ, 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ k z,
      |∫ y, lin m z y ^ 2 ∂NoiseLimit.law (pp (pr w)) (GsrStep.Kg J ξ h) H (CutSharp.nv (BatchVar.av ξ)) m h (exp (-γ * h)) √(1 - exp (-2 * γ * h)) X k - Γ z| ≤ C * ρ ^ k * DampCov.Gs I V z := fun X fX => by
    obtain ⟨C, ρ, k1, k2, k3, k4⟩ := l1 X fX
    exact ⟨C, ρ, k1, k2, k3, fun k z => by rw [← run_law hN]; exact k4 k z⟩
  have key := fun u (hu : u ≠ 0) => (BigCostRate.cost_rate (m := m) hN hν w0 w1 hξ D a0 (fun z => (b1 z).2) lim L X fX N0 en hu).2
  -- the two limits agree
  have e : κ false u = κ₂ false u := by
    obtain ⟨C₁, -, h1⟩ := T false X fX u hu
    exact same_limit (fun k k0 => (h1 k k0).2) (key u hu)
  rw [e]
  exact key u hu k k0

/-- **The cost of the average of the first `k` positions converges at the rate `1 / k`.** The target is `N(m, H⁻¹)` with `h² H ≤ 0.16`, the errors of the scores have any law on a finite set, and the start has finite second moments. The number
`κ false u` is the limit of the cost in `thm:cost-law`. The constant does not depend on the direction `u`. -/
theorem main (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∑ x, w x • ξ x = 0) (hN : 2 ≤ Fintype.card J) (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫)
    (h0 : 0 < h) (γ0 : 0 < γ) (hH : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ 0.16 * ‖x‖ ^ 2) (HI : ∀ x, H (I x) = x) {κ : Bool → E → ℝ} (T : Tends J w ξ H I m h γ κ) {X : Measure (E × E)} (fX : Fin2 m X) :
    ∃ C, 0 ≤ C ∧ ∀ u, u ≠ 0 → ∀ k : ℕ, 0 < k → |CostHalves.cost false J w ξ (3 / 2) H I m h γ (X.prod (dirac 0)) u k - κ false u| ≤ C / k := by
  obtain ⟨l, l0, low⟩ := GrowRegression.low posH
  have hS : ∀ e, ⟪Cv w ξ e, e⟫ ≤ ‖Cv w ξ‖ * ‖e‖ ^ 2 := fun e => by
    refine (real_inner_le_norm _ _).trans ?_
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
  obtain ⟨N, N0, en⟩ := energy_fin fX H
  obtain ⟨C, hC⟩ : ∃ C, ∀ u, u ≠ 0 → ∀ k : ℕ, 0 < k → |CostHalves.cost false J w ξ (3 / 2) H I m h γ (X.prod (dirac 0)) u k - κ false u| ≤ C / k :=
    ⟨_, fun u hu k k0 => explicit w0 w1 hξ hN sH l0 low h0 γ0 hH hS (norm_nonneg _) HI T fX N0 en hu k0⟩
  exact ⟨max C 0, le_max_right _ _, fun u hu k k0 => (hC u hu k k0).trans (by gcongr; exact le_max_left _ _)⟩

/-- **`thm:cost-law` with the rate `1 / k`.** `κ` is the number of `CostRule.cost_law` with its bounds, for every step with `h² H ≤ 0.16`, and the cost of the average of the first `k` positions differs from `κ false u` by at most `C / k`, with a
constant that depends on the start and not on the direction. -/
theorem cost_law (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∑ x, w x • ξ x = 0) (hN : 2 ≤ Fintype.card J) (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (γ0 : 0 < γ) :
    ∃ I : E →L[ℝ] E, (∀ x, H (I x) = x) ∧ ∀ h, 0 < h → (∀ x, h ^ 2 * ⟪H x, x⟫ ≤ 0.16 * ‖x‖ ^ 2) → ∃ κ : Bool → E → ℝ, Tends J w ξ H I m h γ κ ∧
      (∀ mid, Within (Cv w ξ) H I (lam J h γ) (1 + 0.514 * max 1.485 (1 + 0.944 * (exc J w ξ h / tanh (γ * h / 2)))) 0.264 (κ mid) ∧ (Rule J w ξ γ h → Within (Cv w ξ) H I (lam J h γ) 1.361 0.707 (κ mid))) ∧
      ∀ X : Measure (E × E), Fin2 m X → ∃ C, 0 ≤ C ∧ ∀ u, u ≠ 0 → ∀ k : ℕ, 0 < k → |CostHalves.cost false J w ξ (3 / 2) H I m h γ (X.prod (dirac 0)) u k - κ false u| ≤ C / k := by
  obtain ⟨I, HI, all, -⟩ := CostRule.cost_law (m := m) w0 w1 hξ hN sH posH γ0
  refine ⟨I, HI, fun h h0 hH => ?_⟩
  obtain ⟨κ, T, W⟩ := all h h0 hH
  exact ⟨κ, T, fun mid => ⟨(W mid).1, (W mid).2.1⟩, fun X fX => main w0 w1 hξ hN sH posH h0 γ0 hH HI T fX⟩

end RTS.BigCostSharp
