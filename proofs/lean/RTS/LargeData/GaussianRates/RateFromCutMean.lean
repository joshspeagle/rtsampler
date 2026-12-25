import RTS.LargeData.GaussianRates.GaussianRateExample
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# The rate on normal targets from the mean of the cut estimate (paper: `lem:s-rate` and `prop:f-memory` of the mini-batch paper)

The rate in `GsrMain.gauss_rate` uses the largest eigenvalue of the covariance of the errors. The lemma in the paper allows every number `z` with
`E X̂₁ ≤ z`, where `X̂₁` is the cut estimate from the first half of the batch. `rate` is this lemma: the quadratic form that contracts, two copies of the
algorithm, and the stationary law. `memory` is the bound for the autocorrelations when the second moments of the stationary law lie between `τ'` and `τ` times
the comparison form, for any two such numbers. `cut_mean_le` and `rule_factors` give numbers `z`, `τ'` and `τ` that can be used, and `plane` is an example.
-/

open Finset Real MeasureTheory Measure ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.RateFromCutMean

open CutSharp AlgoTwo BatchVar DampCov DampLimit NoiseLimit HalvesRule RandomStep RateAlgo RateTransport RateEss GsrForm GsrPair GsrLaw GsrStep GsrCore
  GsrMain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The form `𝒢` of the paper as a quadratic form on pairs of vectors. -/
noncomputable def form (A I V : E →L[ℝ] E) (h c : ℝ) : QuadraticForm ℝ (E × E) :=
  LinearMap.BilinMap.toQuadraticMap (LinearMap.mk₂ ℝ (fun y o : E × E => ⟪y.1, I o.1⟫ + ⟪y.2, V o.2⟫ +
      0.8 * ((1 - c) / h) * (1 / (2 * h) * ⟪I y.1, I o.1 - c • A (I o.1)⟫ - c * ⟪I y.1, o.2 - (h / 2) • o.1⟫))
    (fun y y' o => by simp only [Prod.fst_add, Prod.snd_add, map_add, inner_add_left]; ring)
    (fun t y o => by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, real_inner_smul_left, smul_eq_mul]; ring)
    (fun y o o' => by
      simp only [Prod.fst_add, Prod.snd_add, map_add, inner_add_right, inner_sub_right, real_inner_smul_right, smul_add]; ring)
    fun t y o => by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, inner_sub_right, real_inner_smul_right, smul_eq_mul]; ring)

theorem form_apply (A I V : E →L[ℝ] E) (h c : ℝ) (y : E × E) : form A I V h c y = Gt A I V h c y := by
  simp only [form, LinearMap.BilinMap.toQuadraticMap_apply, LinearMap.mk₂_apply, Gt, Gs, Cr]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] {w : ι → ℝ} {ξ : ι → E} {H : E →L[ℝ] E} {m : E} {h γ l z : ℝ}

omit [MeasurableSpace E] [BorelSpace E] in
/-- `E X̂ ≤ (19/16) z` for the estimate of the algorithm if `E X̂₁ ≤ z`. -/
theorem damp_mean (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∑ x, w x • ξ x = 0) (hN : 2 ≤ Fintype.card J)
    (hz : ∀ e, ⟪Cm (pr w) (fun β : J → ι => Rb ξ h β) (3 / 2) e, e⟫ ≤ z * ‖e‖ ^ 2) (e : E) :
    ⟪XM (pp (pr w)) (fun b : (J → ι) × (J → ι) => cutm (3 / 2) (Rb ξ h b.1)) (fun b => cutm (3 / 2) (Rb ξ h b.2)) e, e⟫ ≤
      2 * (19 / 32 * z) * ‖e‖ ^ 2 := by
  have S := (half_batch (J := J) (h := h) w0 w1 hξ hN).pair (ω := 3 / 2) (by norm_num)
  have u := S.U_le e
  have k := hz e
  rw [CutSharp.form S]
  linarith

/-- **A number `z` for the rate.** `S2` is the largest eigenvalue of the covariance of the errors, and the batch has `2 card J` data. -/
theorem cut_mean_le (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∑ x, w x • ξ x = 0) (hN : 2 ≤ Fintype.card J) {S2 : ℝ}
    (hS : ∀ e, ⟪Cv w ξ e, e⟫ ≤ S2 * ‖e‖ ^ 2) (e : E) :
    ⟪Cm (pr w) (fun β : J → ι => Rb ξ h β) (3 / 2) e, e⟫ ≤ min (h ^ 2 * S2 / (2 * Fintype.card J)) (3 / 2) * ‖e‖ ^ 2 := by
  have T := half_batch (J := J) (h := h) w0 w1 hξ hN
  rw [min_mul_of_nonneg _ _ (sq_nonneg _)]
  refine le_min ((T.below e).trans ?_) (Half.top T.p0 T.p1 e)
  rw [half_cov w0 w1 hξ hN, real_inner_smul_left]
  calc _ ≤ h ^ 2 / (2 * Fintype.card J) * (S2 * ‖e‖ ^ 2) := by gcongr; exact hS e
    _ = _ := by ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem cov_le (w : ι → ℝ) (ξ : ι → E) (e : E) : ⟪Cv w ξ e, e⟫ ≤ ‖Cv w ξ‖ * ‖e‖ ^ 2 := by
  refine (real_inner_le_norm _ _).trans ?_
  have := mul_le_mul_of_nonneg_right ((Cv w ξ).le_opNorm e) (norm_nonneg e)
  linarith

variable [Nontrivial E]

omit [MeasurableSpace E] [BorelSpace E] in
theorem z_nonneg (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∑ x, w x • ξ x = 0) (hN : 2 ≤ Fintype.card J)
    (hz : ∀ e, ⟪Cm (pr w) (fun β : J → ι => Rb ξ h β) (3 / 2) e, e⟫ ≤ z * ‖e‖ ^ 2) : 0 ≤ z := by
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  have S := (half_batch (J := J) (h := h) w0 w1 hξ hN).pair (ω := 3 / 2) (by norm_num)
  have a := (S.A_nonneg e).trans (hz e)
  exact (mul_nonneg_iff_of_pos_right (pow_pos (norm_pos_iff.mpr he) 2)).mp a

/-- The algorithm satisfies the hypotheses of the contraction with every bound `z` of the mean cut estimate. -/
theorem cut_dat (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∑ x, w x • ξ x = 0) (hN : 2 ≤ Fintype.card J)
    (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (l0 : 0 < l) (hl : ∀ x, l * ‖x‖ ^ 2 ≤ ⟪H x, x⟫) (h0 : 0 < h) (hγ : 0 < γ)
    (hH : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ 0.16 * ‖x‖ ^ 2) (hz : ∀ e, ⟪Cm (pr w) (fun β : J → ι => Rb ξ h β) (3 / 2) e, e⟫ ≤ z * ‖e‖ ^ 2) :
    ∃ I V : E →L[ℝ] E, Dat (pp (pr w)) (Kg J ξ h) (Ag J w ξ h) H I V h (exp (-γ * h)) √(1 - exp (-2 * γ * h)) 1.94125 (19 / 32 * z) l ∧
      ∃ Γ : E × E → ℝ, (∀ y, 0.514 * Gs I V y ≤ Γ y ∧ Γ y ≤ max 1.485 (1 + 0.944 * (exc J w ξ h / tanh (γ * h / 2))) * Gs I V y) ∧
        ∀ X : Measure (E × E), Fin2 m X → ∃ C' ρ, 0 ≤ C' ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ k y,
          |∫ x, lin m y x ^ 2 ∂run J w ξ H m h γ X k - Γ y| ≤ C' * ρ ^ k * Gs I V y := by
  obtain ⟨I, V, D, t⟩ := algo_dat (m := m) w0 w1 hξ hN sH l0 hl h0 hγ hH (cov_le w ξ) (norm_nonneg _)
  refine ⟨I, V, { st := D.st, chi := D.chi, c0 := D.c0, c1 := D.c1, A1 := D.A1, Aα := fun e => ?_, α0 := ?_, hH := D.hH, m0 := D.m0, hm := D.hm }, t⟩
  · have a := damp_mean w0 w1 hξ hN hz e
    rw [← dA] at a
    change ⟪e - (ContinuousLinearMap.id ℝ E - (1 / 2 : ℝ) • _) e, e⟫ ≤ _
    linarith
  · exact mul_nonneg (by norm_num) (z_nonneg w0 w1 hξ hN hz)

variable [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))] {ν : Measure ((J → ι) × (J → ι))} [IsProbabilityMeasure ν]

omit [Nontrivial E] [BorelSpace E] [MeasurableSingletonClass ((J → ι) × (J → ι))] [IsProbabilityMeasure ν] in
theorem two_eq (hN : 2 ≤ Fintype.card J) : Pg2 ν ξ H m h γ = P2 ν (Kg J ξ h) H (nv (av ξ)) m h (exp (-γ * h)) √(1 - exp (-2 * γ * h)) := by
  have : step (J := J) (fun y => -H (y - m)) (fun i (_ : E) => ξ i) h γ = Gm (Kg J ξ h) H (nv (av ξ)) m h (exp (-γ * h)) √(1 - exp (-2 * γ * h)) :=
    funext fun o => algo2_eq hN o.2.1 o.1.1 o.1.2 o.2.2
  rw [Pg2, this]

/-- **`lem:s-rate`.** The target is `N(m, H⁻¹)` with `l ≤ H` and `h² H ≤ 0.16`, the errors of the scores are `ξ i` at every position, and `z` is any number
with `E X̂₁ ≤ z` for the cut estimate from the first half of the batch. `Op` is the map `𝒫` of the paper, `Gs I V` is the comparison form `G`, and `dd P y` is
the second moment of the linear function `y` on the difference of two copies with the joint law `P`.

(i) There is a quadratic form `F` with `𝒫 F ≤ (1 - r) F`, and it satisfies the three bounds of the paper. (ii) One step of two copies with the same batches
and the same refresh vectors acts on the second moments of their difference by `𝒫`, and a bound by a multiple of `F` improves by `1 - r` in every step.
(iii) There is exactly one stationary law. Under this law `(x - m, v)` has the mean zero, and its second moments are the limits of the second moments of the
algorithm from every start with finite second moments. -/
theorem rate (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∑ x, w x • ξ x = 0) (hN : 2 ≤ Fintype.card J) (hν : ∀ b, ν.real {b} = pp (pr w) b)
    (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (l0 : 0 < l) (hl : ∀ x, l * ‖x‖ ^ 2 ≤ ⟪H x, x⟫) (h0 : 0 < h) (hγ : 0 < γ)
    (hH : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ 0.16 * ‖x‖ ^ 2) (hz : ∀ e, ⟪Cm (pr w) (fun β : J → ι => Rb ξ h β) (3 / 2) e, e⟫ ≤ z * ‖e‖ ^ 2) {c χ r : ℝ}
    (hc : c = exp (-γ * h)) (hχ : χ = (1 - c) * (1 - c + 19 / 32 * z) / (h ^ 2 * l)) (hr : r = (1 - c ^ 2) / (4.375 + 2.5 * χ)) :
    0 < r ∧ r < 1 ∧ ∃ I V : E →L[ℝ] E, (∀ x, H (I x) = x) ∧
      (∀ x, V x - (1 / 4 : ℝ) • ((2 : ℝ) • (V x - Ag J w ξ h (V x)) + h ^ 2 • H (V x)) = x) ∧
      (∃ F : QuadraticForm ℝ (E × E), (∀ y, Op (pp (pr w)) (Kg J ξ h) H h c F y ≤ (1 - r) * F y) ∧
        (∀ a b x v, (⟪a, x⟫ + ⟪b, v⟫) ^ 2 ≤ (⟪H x, x⟫ + 5 / 3 * ‖v‖ ^ 2) * F (a, b)) ∧ (∀ y, Gs I V y ≤ 5 / 3 * F y) ∧
        (∀ a, F (a, 0) ≤ (1.1 + 0.4 * χ) * ⟪a, I a⟫) ∧
        ∀ (P : Measure ((E × E) × (E × E))) (M : ℝ), 0 ≤ M → (∀ y, dd P y ≤ ENNReal.ofReal (M * F y)) → ∀ (k : ℕ) (y : E × E),
          dd ((Pg2 ν ξ H m h γ ^ k : Kernel _ _) ∘ₘ P) y ≤ ENNReal.ofReal (M * (1 - r) ^ k * F y)) ∧
      (∀ (P : Measure ((E × E) × (E × E))) (y : E × E), dd (Pg2 ν ξ H m h γ ∘ₘ P) y = ∑ b, ν {b} * dd P (T H h c (Kg J ξ h b) y)) ∧
      ∃ μs : Measure (E × E), IsProbabilityMeasure μs ∧ Pg ν ξ H m h γ ∘ₘ μs = μs ∧
        (∀ μ' : Measure (E × E), IsProbabilityMeasure μ' → Pg ν ξ H m h γ ∘ₘ μ' = μ' → μ' = μs) ∧ Fin2 m μs ∧ (∀ y, ∫ o, lin m y o ∂μs = 0) ∧
        ∀ X : Measure (E × E), Fin2 m X → ∀ y,
          Tendsto (fun k => ∫ o, lin m y o ^ 2 ∂run J w ξ H m h γ X k) atTop (𝓝 (∫ o, lin m y o ^ 2 ∂μs)) := by
  obtain ⟨I, V, D, Γ, b1, l1⟩ := cut_dat (m := m) w0 w1 hξ hN sH l0 hl h0 hγ hH hz
  have hn := (half_batch (J := J) (h := h) w0 w1 hξ hN).noise_mean
  have eP2 := two_eq (H := H) (m := m) (h := h) (γ := γ) (ν := ν) (ξ := ξ) hN
  have eP : Pg ν ξ H m h γ = Pc ν (Kg J ξ h) H (nv (av ξ)) m h (exp (-γ * h)) √(1 - exp (-2 * γ * h)) := pa_eq hN
  rw [← hc] at D eP eP2
  have eQ : Qh h c (19 / 32 * z) l = χ := by rw [hχ]; rfl
  have er : rg h c (19 / 32 * z) l = r := by rw [hr, rg, eQ]
  obtain ⟨r0, r1⟩ := D.rg_mem
  obtain ⟨μs, pμ, inv, f2, uni⟩ := law_exists (n := nv (av ξ)) (m := m) D hν
  have lim : ∀ X : Measure (E × E), Fin2 m X → ∃ C γ', 0 ≤ C ∧ 0 < γ' ∧ γ' < 1 ∧ ∀ k y,
      |∫ o, lin m y o ^ 2 ∂law (pp (pr w)) (Kg J ξ h) H (nv (av ξ)) m h c √(1 - exp (-2 * γ * h)) X k - Γ y| ≤ C * γ' ^ k * Gs I V y := fun X hX => by
    obtain ⟨C, ρ, h1, h2, h3, k⟩ := l1 X hX
    exact ⟨C, ρ, h1, h2, h3, fun j y => by rw [hc, ← run_law hN]; exact k j y⟩
  have mom := stat_moments hν lim f2 inv
  have top : ∀ y, ∫ o, lin m y o ^ 2 ∂μs ≤ max 1.485 (1 + 0.944 * (exc J w ξ h / tanh (γ * h / 2))) * Gs I V y := fun y => by rw [mom]; exact (b1 y).2
  refine ⟨er ▸ r0, er ▸ r1, I, V, D.st.HJ, D.st.hV, ⟨form (Ag J w ξ h) I V h c, fun y => ?_, fun a b x v => ?_, fun y => ?_, fun a => ?_,
    fun P M M0 hP k y => ?_⟩, fun P y => ?_, μs, pμ, by rw [eP]; exact inv, fun μ' p' i' => uni μ' p' (by rw [eP] at i'; exact i'), f2,
    fun y => stat_mean D hν hn (le_trans (by norm_num) (le_max_left _ _)) f2 inv top y, fun X hX y => ?_⟩
  · have e : (form (Ag J w ξ h) I V h c : E × E → ℝ) = Gt (Ag J w ξ h) I V h c := funext fun y => form_apply _ _ _ _ _ y
    rw [e, ← er]; exact D.contract y
  · rw [form_apply]; exact D.probe (a, b) x v
  · rw [form_apply]
    have := Gs_le D zero_le_one y
    linarith
  · rw [form_apply, ← eQ]; exact D.start a
  · simp only [form_apply] at hP ⊢
    rw [eP2, ← er]
    exact pair_pow (n := nv (av ξ)) (m := m) D hν M0 hP k y
  · rw [eP2]; exact pair_step D.st P y
  · obtain ⟨C, ρ, -, h2, h3, k⟩ := l1 X hX
    have t : Tendsto (fun k : ℕ => C * ρ ^ k * Gs I V y) atTop (𝓝 (C * 0 * Gs I V y)) :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one h2.le h3).const_mul C).mul_const _
    rw [mul_zero, zero_mul] at t
    rw [mom, ← tendsto_sub_nhds_zero_iff]
    exact squeeze_zero_norm (fun j => by rw [norm_eq_abs]; exact k j y) t

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
/-- The inverse of `H` and the matrix `V` are determined by their equations. -/
theorem same {A I V I' V' : E →L[ℝ] E} {B : Type*} [Fintype B] {p : B → ℝ} {K : B → E →L[ℝ] E} {c s q : ℝ} (S : Step p K A H I' V' h c s q)
    (hI : ∀ x, H (I x) = x) (hV : ∀ x, V x - (1 / 4 : ℝ) • ((2 : ℝ) • (V x - A (V x)) + h ^ 2 • H (V x)) = x) : I = I' ∧ V = V' := by
  constructor
  · ext x
    have := S.JH (I x)
    rw [hI] at this; exact this.symm
  · ext x
    have := S.hV' (V x)
    rw [hV] at this; exact this.symm

/-- **`prop:f-memory`.** The setting is that of `rate`, with any number `z` such that `E X̂₁ ≤ z`. `μs` is the stationary law, and `τ'` and `τ` are any
numbers such that its second moments lie between `τ' G` and `τ G`. The first bound is for the linear functions of the position, the second one for functions
with the Lipschitz constant one. `v` is the variance, and `acov` is the autocovariance at the lag `k + 1`. -/
theorem memory (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∑ x, w x • ξ x = 0) (hN : 2 ≤ Fintype.card J) (hν : ∀ b, ν.real {b} = pp (pr w) b)
    (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (l0 : 0 < l) (hl : ∀ x, l * ‖x‖ ^ 2 ≤ ⟪H x, x⟫) (h0 : 0 < h) (hγ : 0 < γ)
    (hH : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ 0.16 * ‖x‖ ^ 2) (hz : ∀ e, ⟪Cm (pr w) (fun β : J → ι => Rb ξ h β) (3 / 2) e, e⟫ ≤ z * ‖e‖ ^ 2) {c χ r : ℝ}
    (hc : c = exp (-γ * h)) (hχ : χ = (1 - c) * (1 - c + 19 / 32 * z) / (h ^ 2 * l)) (hr : r = (1 - c ^ 2) / (4.375 + 2.5 * χ))
    {I V : E →L[ℝ] E} (hI : ∀ x, H (I x) = x)
    (hV : ∀ x, V x - (1 / 4 : ℝ) • ((2 : ℝ) • (V x - Ag J w ξ h (V x)) + h ^ 2 • H (V x)) = x) {μs : Measure (E × E)} [IsProbabilityMeasure μs]
    (inv : Pg ν ξ H m h γ ∘ₘ μs = μs) {τ' τ : ℝ} (t0 : 0 < τ')
    (ht : ∀ y, τ' * Gs I V y ≤ ∫ o, lin m y o ^ 2 ∂μs ∧ ∫ o, lin m y o ^ 2 ∂μs ≤ τ * Gs I V y) :
    (∀ u : E, u ≠ 0 → ∀ v : ℝ, v = ∫ o, (⟪u, o.1⟫ - ∫ q, ⟪u, q.1⟫ ∂μs) ^ 2 ∂μs → ∀ n : ℕ,
        1 + 2 * ∑ k ∈ range n, |acov (Pg ν ξ H m h γ) μs (fun o => ⟪u, o.1⟫) (k + 1) / v| ≤
          3 + 4 / r + 2 / r * log (5 * τ * (1.1 + 0.4 * χ) / (3 * τ'))) ∧
      ∀ f : E → ℝ, (∀ x y, |f x - f y| ≤ ‖x - y‖) → ∀ v : ℝ, v = ∫ o, (f o.1 - ∫ q, f q.1 ∂μs) ^ 2 ∂μs → 0 < v → ∀ n : ℕ,
        1 + 2 * ∑ k ∈ range n, |acov (Pg ν ξ H m h γ) μs (fun o => f o.1) (k + 1) / v| ≤
          3 + 4 / r + 2 / r * max 0 (log (5 * τ * (1.1 + 0.4 * χ) * LinearMap.trace ℝ E (I : E →ₗ[ℝ] E) / (3 * v))) := by
  obtain ⟨I', V', D, -⟩ := cut_dat (m := m) w0 w1 hξ hN sH l0 hl h0 hγ hH hz
  obtain ⟨rfl, rfl⟩ := same D.st hI hV
  have hn := (half_batch (J := J) (h := h) w0 w1 hξ hN).noise_mean
  have eP : Pg ν ξ H m h γ = Pc ν (Kg J ξ h) H (nv (av ξ)) m h (exp (-γ * h)) √(1 - exp (-2 * γ * h)) := pa_eq hN
  rw [← hc] at D eP
  have eQ : Qh h c (19 / 32 * z) l = χ := by rw [hχ]; rfl
  have er : rg h c (19 / 32 * z) l = r := by rw [hr, rg, eQ]
  have eK : kap h c (19 / 32 * z) l = 1.1 + 0.4 * χ := by rw [kap, eQ]
  have Q0 := D.Qh0
  rw [eQ] at Q0
  have r0 : 0 < r := er ▸ D.rg_mem.1
  rw [eP] at inv
  have f2 : Fin2 m μs := by
    obtain ⟨μ₁, p₁, -, f₁, uni⟩ := law_exists (n := nv (av ξ)) (m := m) D hν
    rw [uni μs inferInstance inv]; exact f₁
  have top := fun y => (ht y).2
  have gs : ∀ y : E, Gs I V (y, 0) = ⟪y, I y⟫ := fun y => by simp [Gs]
  have pI : ∀ u : E, u ≠ 0 → 0 < ⟪u, I u⟫ := fun u hu => by
    have n0 : I u ≠ 0 := fun k0 => hu (by rw [← hI u, k0, map_zero])
    have := D.st.posH _ n0; rwa [hI] at this
  -- the two numbers are in the right order
  have tt : τ' ≤ τ := by
    obtain ⟨u, hu⟩ := exists_ne (0 : E)
    have a := (ht (u, 0)).1.trans (ht (u, 0)).2
    rw [gs] at a
    exact le_of_mul_le_mul_right a (pI u hu)
  have a1 : 0 ≤ τ := t0.le.trans tt
  have mean : ∀ u, ∫ q, ⟪u, q.1⟫ ∂μs = ⟪u, m⟫ := fun u => by
    have k0 := stat_mean D hν hn a1 f2 inv top (u, 0)
    have lx : (fun o : E × E => ⟪u, o.1 - m⟫) = lin m (u, 0) := funext fun o => by simp [lin]
    have i1 : Integrable (fun q : E × E => ⟪u, q.1 - m⟫) μs := by rw [lx]; exact (f2.2 (u, 0)).integrable one_le_two
    have e1 : ∫ q, ⟪u, q.1 - m⟫ ∂μs = 0 := by simpa [lin] using k0
    have e2 : ∀ q : E × E, ⟪u, q.1⟫ = ⟪u, q.1 - m⟫ + ⟪u, m⟫ := fun q => by rw [inner_sub_right]; ring
    simp only [e2]
    rw [integral_add i1 (integrable_const _), e1, integral_const, probReal_univ, one_smul, zero_add]
  refine ⟨fun u hu v hv n => ?_, fun f hf v hv v0 n => ?_⟩
  · have iu := pI u hu
    have ev : v = ∫ o, lin m (u, 0) o ^ 2 ∂μs := by
      rw [hv, mean u]; simp [lin, inner_sub_right]
    have v1 : τ' * ⟪u, I u⟫ ≤ v := by rw [ev, ← gs]; exact (ht _).1
    have v0 : 0 < v := lt_of_lt_of_le (mul_pos t0 iu) v1
    have := ess_core D hν hn a1 f2 inv top (fun _ : Unit => u) (f := fun x => ⟪u, x⟫) (by fun_prop : Continuous fun x : E => ⟪u, x⟫).measurable
      (fun x y => by simp [inner_sub_right]) hv v0 n
    rw [er, eK, ← eP] at this
    simp only [abs_div, abs_of_pos v0]
    refine this.trans ?_
    simp only [univ_unique, sum_singleton]
    have big : 1 ≤ 5 * τ * (1.1 + 0.4 * χ) / (3 * τ') := by rw [le_div_iff₀ (by positivity)]; nlinarith
    have le : 5 / 3 * τ * (1.1 + 0.4 * χ) * ⟪u, I u⟫ / v ≤ 5 * τ * (1.1 + 0.4 * χ) / (3 * τ') := by
      rw [div_le_iff₀ v0]
      calc 5 / 3 * τ * (1.1 + 0.4 * χ) * ⟪u, I u⟫ = 5 * τ * (1.1 + 0.4 * χ) / (3 * τ') * (τ' * ⟪u, I u⟫) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left v1 (by linarith)
    have lg : max 0 (log (5 / 3 * τ * (1.1 + 0.4 * χ) * ⟪u, I u⟫ / v)) ≤ log (5 * τ * (1.1 + 0.4 * χ) / (3 * τ')) :=
      max_le (log_nonneg big) (log_le_log (by have := t0.trans_le tt; positivity) le)
    gcongr
  · have cf : Continuous f := (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by simpa [dist_eq_norm] using hf x y).continuous
    have := ess_core D hν hn a1 f2 inv top (fun i => stdOrthonormalBasis ℝ E i) (f := f) cf.measurable (fun x y => by
      have e : ∑ i, ⟪stdOrthonormalBasis ℝ E i, x - y⟫ ^ 2 = ‖x - y‖ ^ 2 := by
        rw [← (stdOrthonormalBasis ℝ E).sum_sq_norm_inner_right (x - y)]
        exact sum_congr rfl fun i _ => by rw [norm_eq_abs, sq_abs]
      rw [e, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hf x y) 2) hv v0 n
    rw [er, eK, ← eP] at this
    simp only [abs_div, abs_of_pos v0]
    refine this.trans (le_of_eq ?_)
    rw [LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ E)]
    simp only [ContinuousLinearMap.coe_coe]
    congr 4
    field_simp

omit [Nontrivial E] in
/-- **The factors `0.841` and `1.146` under the step rule.** -/
theorem rule_factors (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∑ x, w x • ξ x = 0) (hN : 2 ≤ Fintype.card J)
    (hν : ∀ b, ν.real {b} = pp (pr w) b) (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (l0 : 0 < l) (hl : ∀ x, l * ‖x‖ ^ 2 ≤ ⟪H x, x⟫) (h0 : 0 < h) (hγ : 0 < γ)
    (hH : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ 0.16 * ‖x‖ ^ 2) (hR : Rule J w ξ γ h) {I V : E →L[ℝ] E} (hI : ∀ x, H (I x) = x)
    (hV : ∀ x, V x - (1 / 4 : ℝ) • ((2 : ℝ) • (V x - Ag J w ξ h (V x)) + h ^ 2 • H (V x)) = x) {μs : Measure (E × E)} [IsProbabilityMeasure μs]
    (inv : Pg ν ξ H m h γ ∘ₘ μs = μs) (y : E × E) :
    0.841 * Gs I V y ≤ ∫ o, lin m y o ^ 2 ∂μs ∧ ∫ o, lin m y o ^ 2 ∂μs ≤ 1.146 * Gs I V y := by
  obtain ⟨I', V', D, Γ, b1, l1⟩ := algo_rule (m := m) w0 w1 hξ hN sH l0 hl h0 hγ hH (cov_le w ξ) (norm_nonneg _) hR
  obtain ⟨rfl, rfl⟩ := same D.st hI hV
  have eP : Pg ν ξ H m h γ = Pc ν (Kg J ξ h) H (nv (av ξ)) m h (exp (-γ * h)) √(1 - exp (-2 * γ * h)) := pa_eq hN
  rw [eP] at inv
  have f2 : Fin2 m μs := by
    obtain ⟨μ₁, p₁, -, f₁, uni⟩ := law_exists (n := nv (av ξ)) (m := m) D hν
    rw [uni μs inferInstance inv]; exact f₁
  rw [stat_moments hν (Γ := Γ) (fun X hX => by
    obtain ⟨C, ρ, h1, h2, h3, k⟩ := l1 X hX
    exact ⟨C, ρ, h1, h2, h3, fun j y => by rw [← run_law hN]; exact k j y⟩) f2 inv]
  exact b1 y

open WarmEx in
/-- **An example.** In the plane let `H = diag(1, 4)`, and let the errors be `± e₀` and `± e₁` with equal probabilities. The batches have four data, `h = 0.2`
and `γ = 1`. All hypotheses of `rate` and `memory` hold with `z = 0.005`, `τ' = 0.841` and `τ = 1.146`. -/
theorem plane (m : Pl) : ∃ (ν : Measure ((Fin 2 → Fin 4) × (Fin 2 → Fin 4))) (_ : IsProbabilityMeasure ν) (I V : Pl →L[ℝ] Pl) (μs : Measure (Pl × Pl))
    (_ : IsProbabilityMeasure μs), (∀ b, ν.real {b} = pp (pr wt) b) ∧
    (∀ e, ⟪Cm (pr wt) (fun β : Fin 2 → Fin 4 => Rb err 0.2 β) (3 / 2) e, e⟫ ≤ 0.005 * ‖e‖ ^ 2) ∧ (∀ x, Hd (I x) = x) ∧ Pg ν err Hd m 0.2 1 ∘ₘ μs = μs ∧
    ∀ y, 0.841 * Gs I V y ≤ ∫ o, lin m y o ^ 2 ∂μs ∧ ∫ o, lin m y o ^ 2 ∂μs ≤ 1.146 * Gs I V y := by
  have p0 : ∀ β : Fin 2 → Fin 4, 0 ≤ pr wt β := pr_nonneg wt_nonneg
  have p1 : ∑ β : Fin 2 → Fin 4, pr wt β = 1 := pr_sum wt_sum
  obtain ⟨ν, hν, hb⟩ := law_batch (μ := pp (pr (J := Fin 2) wt)) (fun b => mul_nonneg (p0 _) (p0 _))
    (by simp only [pp, Fintype.sum_prod_type, ← mul_sum, p1, mul_one])
  have hz : ∀ e, ⟪Cm (pr wt) (fun β : Fin 2 → Fin 4 => Rb err 0.2 β) (3 / 2) e, e⟫ ≤ 0.005 * ‖e‖ ^ 2 := fun e => by
    refine (cut_mean_le wt_nonneg wt_sum err_mean (by simp) GsrEx.cov_le e).trans (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans ?_) (sq_nonneg _))
    norm_num
  have hH : ∀ x, (0.2 : ℝ) ^ 2 * ⟪Hd x, x⟫ ≤ 0.16 * ‖x‖ ^ 2 := fun x => by have := Hd_le x; norm_num; linarith
  obtain ⟨-, -, I, V, hI, hV, -, -, μs, pμ, inv, -⟩ := rate (m := m) (J := Fin 2) (ν := ν) (ξ := err) (H := Hd) (h := 0.2) (γ := 1) (l := 1)
    wt_nonneg wt_sum err_mean (by simp) hb Hd_sym one_pos GsrEx.Hd_ge (by norm_num) one_pos hH hz rfl rfl rfl
  exact ⟨ν, hν, I, V, μs, pμ, hb, hz, hI, inv, rule_factors wt_nonneg wt_sum err_mean (by simp) hb Hd_sym one_pos GsrEx.Hd_ge (by norm_num) one_pos hH
    GsrEx.rule_holds hI hV inv⟩

end RTS.RateFromCutMean
