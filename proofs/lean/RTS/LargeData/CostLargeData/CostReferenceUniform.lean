import RTS.LargeData.CostLargeData.CostFiniteAverages
import RTS.LargeData.CostLargeData.CostLargeDataFullRank
import RTS.LargeData.CostLargeData.CostSizeLargeData
import RTS.LargeData.Window.ReferenceApproachesLaw

/-!
# The cost law of the reference chain with constants that do not depend on the data set (paper: `cor:ld-cost`)

The reference chain of `thm:large-data` has the Gaussian target `N(m, (N H)⁻¹)` and the errors of the scores at one point near the mode, so `thm:cost-law` applies to it. Here all constants come before the data set.

* `inv_unique`: the inverse of a positive definite matrix is unique.
* `soft_of_relax`: the step rule with both right sides multiplied by `4/3` implies the rule for many data `BigWinSoft.Soft`, if `N` is large.
* `ref_cost`: the bounds of the cost, its size, and the cost of the average of the first `K` positions.
-/

open Finset Real MeasureTheory Measure ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.BigCostRef

open BigDefs BigDataBall BigWinNoise BigWinStart BigWinRate BigWinRef BigWinSoft CutSharp AlgoTwo BatchVar DampCov NoiseLimit HalvesRule GsrForm GsrStep GsrCore BigCostRate BigCostBound BigCostSize
open ChainStep (mid)
open CostHalves (Limit Within lam)
open CostLaw (unit)

section aux

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The inverse of a positive definite matrix is unique. -/
theorem inv_unique {H I I' : E →L[ℝ] E} (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (HI : ∀ x, H (I x) = x) (HI' : ∀ x, H (I' x) = x) : I' = I := by
  ext x
  by_contra k
  have := posH (I' x - I x) (sub_ne_zero.mpr k)
  rw [map_sub, HI, HI', sub_self, inner_zero_left] at this
  exact lt_irrefl _ this

variable [FiniteDimensional ℝ E] {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] {w : ι → ℝ} {ξ : ι → E} {h γ N β₁ γ₁ η : ℝ}

omit [DecidableEq J] in
/-- For many data the relaxed step rule implies the rule with a bound `η` of the mean excess that does not depend on `N`. -/
theorem soft_of_relax [DecidableEq J] (N0 : 0 < N) (h0 : 0 < h) (h2 : N * h ≤ β₁) (γ0 : 0 < γ) (g2 : γ ≤ γ₁) (big : γ₁ * β₁ ≤ 3 * η * N)
    (rel : WarmRule.Relax (pr w) (both (J := J) ξ) (top ξ) (1 / 4) γ h) : Soft J w ξ η h := by
  obtain ⟨r1, r2⟩ := rel
  refine ⟨r1.trans (by norm_num), ?_⟩
  have t := (KickStep.tanh_le (x := γ * h / 2) (by positivity)).2
  have b : γ * h ≤ 3 * η := by
    refine le_of_mul_le_mul_left ?_ N0
    calc N * (γ * h) = γ * (N * h) := by ring
      _ ≤ γ₁ * β₁ := by gcongr; exact γ0.le.trans g2
      _ ≤ N * (3 * η) := by linarith
  have r3 : exc J w ξ h ≤ 0.41 * tanh (γ * h / 2) / (1 - 1 / 4) := r2
  refine r3.trans ?_
  rw [div_le_iff₀ (by norm_num)]
  have := mul_pos γ0 h0
  linarith

end aux

universe u v

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {J : Type*} [Fintype J] [DecidableEq J]

/-- **The cost law of the reference chain, uniformly for all large data sets.** The factor `f`, the constant `C`, the bound `η` of the mean excess and the number `N₀` come before the data set. `c` is the number of `thm:cost-law` for the target
`N(m, (N H)⁻¹)` and the errors of the scores at `q₀`, and `I` is `(N H)⁻¹`. -/
theorem ref_cost (hN : 2 ≤ Fintype.card J) {κ l ς r β₀ β₁ γ₀ γ₁ C₀ : ℝ} (κ1 : 1 ≤ κ) (l0 : 0 < l) (ς0 : 0 < ς) (r0 : 0 < r) (β0 : 0 < β₀)
    (β01 : β₀ ≤ β₁) (γ0 : 0 < γ₀) (γ01 : γ₀ ≤ γ₁) : ∃ f C η : ℝ, 0 < C ∧ 0 < η ∧ ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ {ι : Type u} [Fintype ι]
    [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))], N₀ ≤ Fintype.card ι → ∀ {g : ι → E → E} {m : E} {H : E →L[ℝ] E}, Data g m H κ l ς r →
    ∀ q₀, √(Fintype.card ι) * ‖q₀ - m‖ ≤ C₀ → ∀ (ν : Measure ((J → ι) × (J → ι))) [IsProbabilityMeasure ν], (∀ b, ν.real {b} = pp (pr (unif ι)) b) →
    ∀ h γ, β₀ ≤ Fintype.card ι * h → Fintype.card ι * h ≤ β₁ → γ₀ ≤ γ → γ ≤ γ₁ →
      ∃ (I : E →L[ℝ] E) (c : Bool → E → ℝ), (∀ x, ((Fintype.card ι : ℝ) • H) (I x) = x) ∧ Limit J (unif ι) (fun i => err g i q₀) ((Fintype.card ι : ℝ) • H) I m h γ c ∧
        (∀ mid, Within (Cv (unif ι) fun i => err g i q₀) ((Fintype.card ι : ℝ) • H) I (lam J h γ) f 0.264 (c mid)) ∧
        (Soft J (unif ι) (fun i => err g i q₀) η h → ∀ mid, Within (Cv (unif ι) fun i => err g i q₀) ((Fintype.card ι : ℝ) • H) I (lam J h γ) 1.361 0.707 (c mid)) ∧
        (WarmRule.Relax (pr (unif ι)) (both (J := J) fun i => err g i q₀) (top fun i => err g i q₀) (1 / 4) γ h → Soft J (unif ι) (fun i => err g i q₀) η h) ∧
        (∀ w, w ≠ 0 → Fintype.card ι ≤ C * unit I (Cv (unif ι) fun i => err g i q₀) w ∧ unit I (Cv (unif ι) fun i => err g i q₀) w ≤ C * Fintype.card ι ∧
          0 ≤ lam J h γ * unit I (ContinuousLinearMap.id ℝ E) w ∧ lam J h γ * unit I (ContinuousLinearMap.id ℝ E) w ≤ C) ∧
        ∀ (μ : Measure (E × E)) [IsProbabilityMeasure μ], ∫⁻ z, ENNReal.ofReal ((√(Fintype.card ι) * ‖mid h z - m‖) ^ 4 + ‖z.2‖ ^ 4) ∂μ ≤ ENNReal.ofReal C₀ →
          ∀ w, w ≠ 0 → (∀ i : ℕ, MemLp (fun o : (E × E) × (ℕ → ((J → ι) × (J → ι)) × E) => ⟪w, (GrowRuns.run (ref g H m q₀ h γ) o.1 o.2 i).1 - m⟫) 2 (paths μ ν)) ∧
            ∀ K : ℕ, 0 < K → |CostHalves.cost false J (unif ι) (fun i => err g i q₀) (3 / 2) ((Fintype.card ι : ℝ) • H) I m h γ (μ.prod (dirac 0)) w K - c false w| ≤
            C * (Fintype.card ι / K) * c false w := by
  have κ0 : 0 < κ := zero_lt_one.trans_le κ1
  have β10 : 0 < β₁ := β0.trans_le β01
  have γ10 : 0 < γ₁ := γ0.trans_le γ01
  have J0 : (0 : ℝ) < Fintype.card J := by exact_mod_cast (show 0 < Fintype.card J by omega)
  obtain ⟨α, L, α0, L0, N₁, N1, noise⟩ := noise_start.{u, v} (E := E) (l := l) hN κ1 ς0 r0 β0 β01 C₀
  obtain ⟨ρ, ρr, ρς, N₂, N2, near⟩ := near_start κ1 ς0 r0 C₀
  -- the constants
  obtain ⟨a₁, ha₁⟩ : ∃ a₁, a₁ = 1.485 * (1 + L / α) := ⟨_, rfl⟩
  have a10 : 1 ≤ a₁ := by have : 0 ≤ L / α := by positivity
                          rw [ha₁]; linarith
  obtain ⟨Q₁, hQ₁⟩ : ∃ Q₁, Q₁ = 2 * γ₁ / (β₀ * l) := ⟨_, rfl⟩
  have Q10 : 0 < Q₁ := by rw [hQ₁]; positivity
  obtain ⟨R, hR⟩ : ∃ R, R = γ₀ * β₀ / (4.375 + 2.5 * Q₁) := ⟨_, rfl⟩
  have R0 : 0 < R := by rw [hR]; positivity
  obtain ⟨D₀, hD₀⟩ : ∃ D₀, D₀ = (2 * κ + κ * β₁ ^ 2 / 2 + 5 / 3) * (2 + max C₀ 0) := ⟨_, rfl⟩
  have D00 : 0 ≤ D₀ := by have := le_max_right C₀ 0
                          rw [hD₀]; positivity
  obtain ⟨M, hM⟩ : ∃ M, M = 2 * Fintype.card J * (48 * ((1.1 + 0.4 * Q₁) * (10 / 3 * a₁ + D₀)) / R ^ 2) := ⟨_, rfl⟩
  have M0 : 0 ≤ M := by rw [hM]; positivity
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = ς / (4 * κ) := ⟨_, rfl⟩
  have c10 : 0 < c₁ := by rw [hc₁]; positivity
  obtain ⟨c₂, hc₂⟩ : ∃ c₂, c₂ = 4 * (κ * (1 + r)) ^ 2 / l := ⟨_, rfl⟩
  have c20 : 0 < c₂ := by rw [hc₂]; positivity
  obtain ⟨c₃, hc₃⟩ : ∃ c₃, c₃ = 4 * Fintype.card J * γ₁ / (β₀ * l) := ⟨_, rfl⟩
  have c30 : 0 < c₃ := by rw [hc₃]; positivity
  obtain ⟨C, hC⟩ : ∃ C, C = M / c₁ + 1 / c₁ + c₂ + c₃ := ⟨_, rfl⟩
  have C1 : M / c₁ ≤ C := by have : 0 < 1 / c₁ := by positivity
                             rw [hC]; linarith
  have C2 : 1 / c₁ ≤ C := by have : 0 ≤ M / c₁ := by positivity
                             rw [hC]; linarith
  have C3 : c₂ ≤ C := by have : 0 ≤ M / c₁ := by positivity
                         have : 0 < 1 / c₁ := by positivity
                         rw [hC]; linarith
  have C4 : c₃ ≤ C := by have : 0 ≤ M / c₁ := by positivity
                         have : 0 < 1 / c₁ := by positivity
                         rw [hC]; linarith
  refine ⟨1 + 0.514 * a₁, C, α / 1600, lt_of_lt_of_le c20 C3, by positivity, N₁ + N₂ + ⌈2 * γ₁ * β₁ + κ * β₁ ^ 2 / (1 / 600) + γ₁ * β₁ / (3 * (α / 1600))⌉₊, by omega, ?_⟩
  intro ι _ _ _ hn g m H D q₀ hq ν _ hν h γ h1 h2 g1 g2
  have card0 : 0 < Fintype.card ι := by omega
  have hq' := near _ _ (by omega) (norm_nonneg _) hq
  obtain ⟨n1, n2⟩ := noise (by omega) D q₀ hq h h1 h2
  obtain ⟨N, hNN⟩ : ∃ N : ℝ, N = Fintype.card ι := ⟨_, rfl⟩
  have t2 : 0 ≤ 2 * γ₁ * β₁ := by positivity
  have t3 : 0 ≤ κ * β₁ ^ 2 / (1 / 600) := by positivity
  have t4 : 0 ≤ γ₁ * β₁ / (3 * (α / 1600)) := by positivity
  have N1' : 1 ≤ N := by rw [hNN]; exact_mod_cast card0
  have N0 : 0 < N := by linarith
  have big : 2 * γ₁ * β₁ + κ * β₁ ^ 2 / (1 / 600) + γ₁ * β₁ / (3 * (α / 1600)) ≤ N := (Nat.le_ceil _).trans (by rw [hNN]; exact_mod_cast (by omega))
  have size : ∀ (I : E →L[ℝ] E), (∀ x, ((Fintype.card ι : ℝ) • H) (I x) = x) → ∀ w : E, w ≠ 0 →
      (ς / (4 * κ) * Fintype.card ι ≤ unit I (Cv (unif ι) fun i => err g i q₀) w ∧ unit I (Cv (unif ι) fun i => err g i q₀) w ≤ 4 * (κ * (1 + r)) ^ 2 / l * Fintype.card ι) ∧
        0 ≤ lam J h γ * unit I (ContinuousLinearMap.id ℝ E) w ∧ lam J h γ * unit I (ContinuousLinearMap.id ℝ E) w ≤ 4 * Fintype.card J * γ₁ / (β₀ * l) := fun I HI w hw =>
    And.intro (unit_size D card0 ρr ρς hq' HI hw) (refresh_size J D card0 HI (γ₁ := γ₁) β0 h1 (γ0.le.trans g1) g2 hw)
  rw [← hNN] at hq h1 h2 size ⊢
  have h0 : 0 < h := (mul_pos_iff_of_pos_left N0).mp (β0.trans_le h1)
  have γp : 0 < γ := γ0.trans_le g1
  have w0 := unif_nonneg (ι := ι)
  have w1 := unif_sum (ι := ι) card0
  have hξ := err_mean card0 g q₀
  have cur6 : ∀ x, h ^ 2 * ⟪(N • H) x, x⟫ ≤ 1 / 600 * ‖x‖ ^ 2 := curv D N0 h0.le h2 (by
    have : κ * β₁ ^ 2 / (1 / 600) ≤ N := by linarith
    rw [div_le_iff₀ (by norm_num)] at this; linarith)
  have cur : ∀ x, h ^ 2 * ⟪(N • H) x, x⟫ ≤ 0.16 * ‖x‖ ^ 2 := fun x => (cur6 x).trans (by gcongr; norm_num)
  have sH := symm_N D N
  have low := low_N D N0.le
  have posH := pos_N D N0
  have T := half_batch (J := J) (h := h) w0 w1 hξ hN
  -- the cost law without a rule
  obtain ⟨I, HI, c, lim, W⟩ := law_full (m := m) (γ := γ) (a := a₁) w0 w1 hξ hN sH posH h0 γp cur α0 n1 n2 ha₁.ge
  have low1 : ∀ w, w ≠ 0 → c₁ * N ≤ c false w := fun w hw => by
    have a := (size I HI w hw).1.1
    have b := (size I HI w hw).2.1
    have k := ((W false).1 w hw).1
    rw [← hc₁] at a
    rw [mul_assoc] at k
    linarith
  refine ⟨I, c, HI, lim, W, fun soft mid => ?_, fun rel => ?_, fun w hw => ?_, fun μ _ mom w hw => ?_⟩
  · -- the rule for many data
    obtain ⟨I', HI', c', lim', W'⟩ := law_soft (m := m) (γ := γ) w0 w1 hξ hN sH posH h0 γp cur6 α0 n1 soft
    have e := inv_unique posH HI HI'
    subst e
    refine Within.of sH posH HI fun u hu => ?_
    rw [Limit.unique lim lim' mid hu]
    exact (W' mid).1 u hu
  · refine soft_of_relax N0 h0 h2 γp g2 ?_ rel
    have : γ₁ * β₁ / (3 * (α / 1600)) ≤ N := by linarith
    rw [div_le_iff₀ (by positivity)] at this; linarith
  · obtain ⟨⟨a, b⟩, a', b'⟩ := size I HI w hw
    rw [← hc₁] at a
    rw [← hc₂] at b
    rw [← hc₃] at b'
    have p : 0 ≤ unit I (Cv (unif ι) fun i => err g i q₀) w := (by positivity : 0 ≤ c₁ * N).trans a
    refine ⟨?_, b.trans (by gcongr), a', b'.trans C4⟩
    calc N = 1 / c₁ * (c₁ * N) := by field_simp
      _ ≤ C * _ := mul_le_mul C2 a (by positivity) (lt_of_lt_of_le c20 C3).le
  · -- finitely many steps
    have hS : ∀ e, ⟪Cv (unif ι) (fun i => err g i q₀) e, e⟫ ≤ ‖Cv (unif ι) (fun i => err g i q₀)‖ * ‖e‖ ^ 2 := fun e => by
      refine (real_inner_le_norm _ _).trans ?_
      rw [sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    obtain ⟨I', V, dat, Γ, b1, l1⟩ := algo_full (m := m) (z := 3 / 2) (g := 0.16) (a := a₁) w0 w1 hξ hN sH (mul_pos N0 l0) low h0 γp (by norm_num) le_rfl
      (by norm_num) le_rfl cur hS (norm_nonneg _) (Half.top T.p0 T.p1) α0 n1 a10 (by
        have e : 1 + exc J (unif ι) (fun i => err g i q₀) h / α ≤ 1 + L / α := by gcongr
        have k : 1 ≤ 1.485 * (1 - 3 / 16 * Gu (3 / 2) (19 / 16 * (3 / 2) + 0.16)) := by unfold Gu; norm_num
        have p : 0 ≤ 1 + L / α := by positivity
        rw [ha₁]; nlinarith)
    have e := inv_unique posH HI dat.st.HJ
    subst e
    have en := start_energy (m := m) (C₀ := C₀) N1' h0.le h2 κ0.le (top_form D) mom
    rw [← hD₀] at en
    obtain ⟨α', hα'⟩ : ∃ α', α' = 19 / 32 * min (h ^ 2 * ‖Cv (unif ι) (fun i => err g i q₀)‖ / (2 * Fintype.card J)) (3 / 2) := ⟨_, rfl⟩
    have α'0 : 0 ≤ α' := by rw [hα']; positivity
    have α'1 : α' ≤ 1 := by
      have := min_le_right (h ^ 2 * ‖Cv (unif ι) (fun i => err g i q₀)‖ / (2 * Fintype.card J)) (3 / 2)
      rw [hα']; linarith
    rw [← hα'] at dat
    obtain ⟨q0, q1, r1, -⟩ := rate_low (N := N) (h := h) (α := α') N0 l0 β0 γ0 h1 h2 g1 g2 α'0 α'1 (by linarith)
    rw [← hQ₁] at q1 r1
    rw [← hR] at r1
    obtain ⟨k1, k⟩ := cost_rate (m := m) hN hν w0 w1 hξ dat (zero_le_one.trans a10) (fun z => (b1 z).2) l1 lim μ (start_fin2 (mul_pos N0 l0) low en) D00 en hw
    refine ⟨by rw [hNN] at k1; exact k1, fun K K0 => (k K K0).trans ?_⟩
    have K1 : (0 : ℝ) < K := by exact_mod_cast K0
    have kp : kap h (exp (-γ * h)) α' (N * l) ≤ 1.1 + 0.4 * Q₁ := by unfold kap; linarith
    have kp0 : 0 ≤ kap h (exp (-γ * h)) α' (N * l) := by unfold kap; positivity
    have RN : 0 < R / N := by positivity
    calc _ ≤ 2 * Fintype.card J * (48 * ((1.1 + 0.4 * Q₁) * (10 / 3 * a₁ + D₀)) / (R / N) ^ 2) / K := by gcongr
      _ = M / c₁ * (N / K) * (c₁ * N) := by rw [hM]; field_simp
      _ ≤ C * (N / K) * c false w := by
          have := low1 w hw
          have : 0 ≤ C := (lt_of_lt_of_le c20 C3).le
          gcongr

end RTS.BigCostRef
