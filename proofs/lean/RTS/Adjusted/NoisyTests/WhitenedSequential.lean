import RTS.Adjusted.NoisyTests.WhitenedInformation
import RTS.Adjusted.NoisyTests.WhitenedTests
import RTS.Adjusted.NoisyTests.SequentialExample

/-!
# Rules that choose their batch size on whitened targets (paper: `prop:penalty-white`, part (iv))

A sequential rule as in `prop:sequential`, on a target whose coordinates have variance one. An effective sample of the
coordinate that moves least costs at least `D σ₁² / 25` terms, for every mean number `E N` of terms per iteration.
`any_terms` has terms of any laws with at most the information of normal terms and noise of covariance `σ₁² diag c`,
`white_sequential` normal terms and isotropic noise. `applies` checks the hypotheses for the two-stage penalty test on a target
with two points.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset Real InformationTheory
open scoped RealInnerProductSpace ENNReal NNReal

namespace RTS.WhiteSeq

open TestChain AnyProposal TextCleanPenalty WhiteFloor SeqRule SeqPair SeqChain SeqGauss

variable {U Y : Type*} [MeasurableSpace U] [MeasurableSpace Y] {ν : Measure U} [IsProbabilityMeasure ν] {D : ℕ}

local notation "Eu" => EuclideanSpace ℝ (Fin D)

variable {q : Kernel (EuclideanSpace ℝ (Fin D)) (EuclideanSpace ℝ (Fin D))} [IsMarkovKernel q]
  {μ : Measure (EuclideanSpace ℝ (Fin D))} [IsProbabilityMeasure μ]
  {T : Set (EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D))} {Λ : EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D) → ℝ}

/-- **`prop:penalty-white`(iv) for terms of any law**, with noise of covariance `σ₁² diag c`, `∑ⱼ cⱼ = D`. The rule satisfies
detailed balance at every log ratio. If some directions carry no noise, this includes the pairs with `v = 0`. -/
theorem any_terms (hT : MeasurableSet T) (hTs : ∀ z, z.swap ∈ T ↔ z ∈ T)
    (hΛ : FlipSymmetric ((μ ⊗ₘ q).restrict T) Prod.swap Λ) {v : Eu × Eu → ℝ} (hvs : ∀ z, v z.swap = v z) {σ2 : ℝ} (σ0 : 0 < σ2)
    {c : Fin D → ℝ} (c0 : ∀ j, 0 ≤ c j) (cD : ∑ j, c j = D) (hv : ∀ j, c j ≠ 0 → Var[fun x : Eu => x j; μ] = 1)
    (hn : ∀ z, σ2 * len c z ≤ v z) {P : Eu × Eu → ℝ → Measure Y} [∀ z w, IsProbabilityMeasure (P z w)]
    (hPs : ∀ z, P z.swap = P z) (hP : ∀ z, v z ≠ 0 → ∀ w w', klDiv (P z w) (P z w') ≤ ENNReal.ofReal ((w - w') ^ 2 / (2 * v z)))
    {R : Eu × Eu → Rule U Y} (hRs : ∀ z, R z.swap = R z) (mA : Measurable fun z => (R z).prob ν (P z (Λ z)))
    (mN : Measurable fun z => (R z).terms ν (P z (Λ z)))
    (hb : ∀ z, (v z ≠ 0 ∨ ∃ j, c j = 0) → ∀ w, Balanced (R z) ν (P z) w) (iN : meanTerms μ q T ν R P Λ ≠ ∞) :
    (mh q (SeqChain.acc T ν R P Λ) (SeqChain.measurable_acc hT mA)).IsReversible μ ∧
    ∀ i, c i ≠ 0 → (∀ j, c j ≠ 0 → ejump (mh q (SeqChain.acc T ν R P Λ) (SeqChain.measurable_acc hT mA)) μ i ≤
      ejump (mh q (SeqChain.acc T ν R P Λ) (SeqChain.measurable_acc hT mA)) μ j) →
    ejump (mh q (SeqChain.acc T ν R P Λ) (SeqChain.measurable_acc hT mA)) μ i ≤
      ENNReal.ofReal (4 * (meanTerms μ q T ν R P Λ).toReal / (1 / 25 * (D * σ2) + (meanTerms μ q T ν R P Λ).toReal)) ∧
    ∀ {Ω : Type*} {m0 : MeasurableSpace Ω} {Q : Measure Ω} [IsProbabilityMeasure Q] {ℱ : Filtration ℕ m0} {x : ℕ → Ω → Eu}
      (_ : ReversibleChain.Chain Q ℱ (mh q (SeqChain.acc T ν R P Λ) (SeqChain.measurable_acc hT mA)) μ x) {avar : ℝ}
      (_ : Tendsto (fun n : ℕ => Var[fun ω => ∑ k ∈ range n, x k ω i; Q] / n) atTop (𝓝 avar)),
      1 / 25 * (D * σ2) ≤ avar * (meanTerms μ q T ν R P Λ).toReal := by
  have v0 : ∀ z, 0 ≤ v z := fun z => (mul_nonneg σ0.le (len_nonneg c0 z)).trans (hn z)
  have r1 : ∀ z, SeqChain.acc T ν R P Λ z ≤ 1 := fun z =>
    Set.indicator_le' (fun z _ => prob_le_one _ _) (fun _ _ => zero_le_one) z
  have bal : ∀ z, SeqChain.acc T ν R P Λ z.swap * ENNReal.ofReal (exp (-Λ z)) = SeqChain.acc T ν R P Λ z := fun z => by
    by_cases hz : z ∈ T
    · have e1 : (R z.swap).prob ν (P z.swap (Λ z.swap)) = (R z).prob ν (P z (-Λ z)) := by
        rw [hRs]; exact prob_congr _ (by rw [hPs, hΛ.odd])
      rw [SeqChain.acc, Set.indicator_of_mem hz, Set.indicator_of_mem ((hTs z).mpr hz), e1]
      by_cases h : v z ≠ 0 ∨ ∃ j, c j = 0
      · rw [hb z h (Λ z), mul_comm]
      · simp only [not_or, not_exists, not_not] at h
        have h0 := hn z
        rw [h.1] at h0
        have h3 := WhitePenalty.eq_of_len c0 h.2 (z := z) (by nlinarith)
        have h4 : Λ z = 0 := by
          have := hΛ.odd z
          rw [show z.swap = z from Prod.ext h3 h3.symm] at this; linarith
        rw [show (R z).prob ν (P z (-Λ z)) = (R z).prob ν (P z (Λ z)) from prob_congr _ (by rw [h4, neg_zero]),
          show ENNReal.ofReal (exp (-Λ z)) = 1 by rw [h4]; simp, mul_one]
    · rw [SeqChain.acc, Set.indicator_of_notMem hz, Set.indicator_of_notMem fun h => hz ((hTs z).mp h), zero_mul]
  have mA' := SeqChain.measurable_acc hT mA
  refine ⟨AnyProposal.reversible (hA := mA') hT hΛ r1 (fun z hz => Set.indicator_of_notMem hz _) bal, fun i hi hmin => ?_⟩
  have h := acc_of mA' hΛ r1 bal
  refine WhiteFloor.floor (hA := mA') hT hΛ r1 (fun z hz => Set.indicator_of_notMem hz _) bal c0 cD hv mN
    (by norm_num : (0 : ℝ) < 1 / 25) σ0 ENNReal.toReal_nonneg (le_of_eq (ENNReal.ofReal_toReal iN).symm)
    (fun z hz i1 i2 => ?_) hi hmin
  have e2 : (R z.swap).terms ν (P z.swap (Λ z.swap)) = (R z).terms ν (P z (-Λ z)) := by
    rw [hRs]; exact terms_congr _ (by rw [hPs, hΛ.odd])
  have a0 := h.nonneg z
  have a1 := h.le_one z
  have ae := h.le_exp z
  have p0 := exp_pos (-Λ z)
  have n1 : 0 ≤ ((R z).terms ν (P z (Λ z))).toReal := ENNReal.toReal_nonneg
  have n2 : 0 ≤ ((R z).terms ν (P z (-Λ z))).toReal := ENNReal.toReal_nonneg
  rw [e2] at i2 ⊢
  by_cases e : v z = 0
  · have s0 : σ2 * len c z ≤ 0 := e ▸ hn z
    have l0 : 1 / 25 * σ2 * len c z * (SeqChain.acc T ν R P Λ z).toReal * (1 + exp (-Λ z)) ≤ 0 := by
      have := mul_nonneg a0 (by positivity : 0 ≤ 1 + exp (-Λ z))
      nlinarith
    exact l0.trans (mul_nonneg (by positivity) (by linarith))
  · have ac : SeqChain.acc T ν R P Λ z = (R z).prob ν (P z (Λ z)) := Set.indicator_of_mem hz _
    have p := WhiteInfo.pair_white (ν := ν) (lt_of_le_of_ne (v0 z) (Ne.symm e)) (hP z e) (R z) (hb z (.inl e)) (Λ z) i1 i2
    rw [← ac] at p
    refine le_trans ?_ p
    have := mul_nonneg a0 (by positivity : 0 ≤ 1 + exp (-Λ z))
    nlinarith [mul_le_mul_of_nonneg_right (hn z) this]

/-- **`prop:penalty-white`(iv).** The setting of `prop:sequential` on a target whose coordinates have variance one. -/
theorem white_sequential (hT : MeasurableSet T) (hTs : ∀ z, z.swap ∈ T ↔ z ∈ T)
    (hΛ : FlipSymmetric ((μ ⊗ₘ q).restrict T) Prod.swap Λ) {v : Eu × Eu → ℝ≥0} (hvm : Measurable v) (hvs : ∀ z, v z.swap = v z)
    {σ2 : ℝ} (σ0 : 0 < σ2) (hv : ∀ j, Var[fun x : Eu => x j; μ] = 1) (hn : ∀ z, σ2 * ‖z.2 - z.1‖ ^ 2 ≤ v z)
    {R : Eu × Eu → Rule U ℝ} (hR : Joint R) (hRs : ∀ z, R z.swap = R z)
    (hb : ∀ z, v z ≠ 0 → ∀ w, Balanced (R z) ν (normal v z) w) (iN : meanTerms μ q T ν R (normal v) Λ ≠ ∞) :
    ∃ hA : Measurable (SeqChain.acc T ν R (normal v) Λ), (mh q _ hA).IsReversible μ ∧
    ∀ i, (∀ j, ejump (mh q _ hA) μ i ≤ ejump (mh q _ hA) μ j) →
    ejump (mh q _ hA) μ i ≤ ENNReal.ofReal (4 * (meanTerms μ q T ν R (normal v) Λ).toReal /
      (1 / 25 * (D * σ2) + (meanTerms μ q T ν R (normal v) Λ).toReal)) ∧
    ∀ {Ω : Type*} {m0 : MeasurableSpace Ω} {Q : Measure Ω} [IsProbabilityMeasure Q] {ℱ : Filtration ℕ m0} {x : ℕ → Ω → Eu}
      (_ : ReversibleChain.Chain Q ℱ (mh q _ hA) μ x) {avar : ℝ}
      (_ : Tendsto (fun n : ℕ => Var[fun ω => ∑ k ∈ range n, x k ω i; Q] / n) atTop (𝓝 avar)),
      1 / 25 * (D * σ2) ≤ avar * (meanTerms μ q T ν R (normal v) Λ).toReal := by
  obtain ⟨h1, h2⟩ := any_terms (c := fun _ => 1) hT hTs hΛ (v := fun z => (v z : ℝ)) (fun z => by rw [hvs]) σ0
    (fun _ => zero_le_one) (by simp) (fun j _ => hv j) (fun z => by rw [len_one]; exact hn z) (P := normal v)
    (fun z => by funext w; rw [normal, normal, hvs])
    (fun z h w w' => (klDiv_gaussian (by exact_mod_cast h) w w').le) hRs (hR.measurable_prob hΛ.measW hvm)
    (hR.measurable_terms hΛ.measW hvm)
    (fun z h w => hb z (by exact_mod_cast h.resolve_right fun ⟨_, h⟩ => one_ne_zero h) w) iN
  exact ⟨_, h1, fun i hmin => h2 i one_ne_zero fun j _ => hmin j⟩

/-! ### An example -/

open ExPenalty EssSharp SeqExample

/-- **The hypotheses hold together**, for the two-stage penalty test on the target with mass `1/2` at each of `±(1, …, 1)`. Its
acceptance probability is `ap` and its mean number of terms `mt`. -/
theorem applies {σ2 : ℝ} (hD : 0 < D) (σ0 : 0 < σ2) :
    4 * ap D σ2 ≤ 4 * SeqExample.mt D σ2 / (1 / 25 * (D * σ2) + SeqExample.mt D σ2) ∧
      1 / 25 * (D * σ2) ≤ (1 - ap D σ2) / ap D σ2 * SeqExample.mt D σ2 := by
  have D0 : (0 : ℝ) < D := by exact_mod_cast hD
  have a1 := acp_pos (D := D) (σ2 := σ2) (b := 1)
  have a2 := acp_pos (D := D) (σ2 := σ2) (b := 2)
  have b1 := acp_lt hD σ0 one_pos
  have b2 := acp_lt hD σ0 two_pos
  have p0 : 0 < ap D σ2 := by unfold ap; positivity
  have p1 : ap D σ2 < 1 := by unfold ap; linarith
  have m0 : 0 < SeqExample.mt D σ2 := by unfold SeqExample.mt; linarith
  have n1 : ‖(e1 : Eu)‖ ^ 2 = D := norm_e1
  have n2 : ‖(-e1 : Eu)‖ ^ 2 = D := by rw [norm_neg, norm_e1]
  have mv := measurable_var (D := D) σ2
  have hR := joint mv
  have mt' : Measurable fun z : Eu × Eu => (twoStage (var σ2 z)).terms volume (normal (var σ2) z 0) :=
    hR.measurable_terms (m := fun _ => 0) measurable_const mv
  have eN : meanTerms two refl Set.univ volume (fun z : Eu × Eu => twoStage (var σ2 z)) (normal (var σ2)) (fun _ => 0) =
      ENNReal.ofReal (SeqExample.mt D σ2) := by
    have t := terms_pair hD σ0 n2
    rw [neg_neg] at t
    rw [meanTerms, Measure.restrict_univ, lintegral_pair mt', terms_pair hD σ0 n1, t, ← two_mul, ← mul_assoc,
      ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  obtain ⟨hA, hr, H⟩ := white_sequential (μ := two) (q := (refl : Kernel Eu Eu)) MeasurableSet.univ (fun _ => Iff.rfl) flip mv
    (var_swap σ2) σ0 var_coord (fun z => (Real.coe_toNNReal _ (by positivity)).ge) hR (fun z => by rw [var_swap])
    (fun z _ w => balanced (var σ2 z) w) (by rw [eN]; exact ENNReal.ofReal_ne_top)
  have ac : ∀ z : Eu × Eu, SeqChain.acc Set.univ volume (fun z : Eu × Eu => twoStage (var σ2 z)) (normal (var σ2))
      (fun _ => 0) z = (twoStage (var σ2 z)).prob volume (normal (var σ2) z 0) := fun z => Set.indicator_of_mem (Set.mem_univ z) _
  have A1 : ∀ z : Eu × Eu, SeqChain.acc Set.univ volume (fun z : Eu × Eu => twoStage (var σ2 z)) (normal (var σ2))
      (fun _ => 0) z ≤ 1 := fun z => (ac z).trans_le (prob_le_one _ _)
  have q2 := prob_pair σ0 n2
  rw [neg_neg] at q2
  have := isMarkov_mh (q := (refl : Kernel Eu Eu)) (hA := hA) A1
  have J := flip_jump hA A1 p0 p1 ((ac _).trans (prob_pair σ0 n1)) ((ac _).trans q2) hr
  obtain ⟨h1, h2⟩ := H ⟨0, hD⟩ fun j => ((J _).1.trans (J j).1.symm).le
  have C := exists_chain (mh refl _ hA) two
  have h3 := h2 C ((J _).2 C)
  rw [(J _).1, eN, ENNReal.toReal_ofReal m0.le] at h1
  rw [eN, ENNReal.toReal_ofReal m0.le] at h3
  exact ⟨(ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1, h3⟩

end RTS.WhiteSeq
