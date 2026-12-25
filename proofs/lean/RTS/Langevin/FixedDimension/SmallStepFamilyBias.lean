import RTS.Bias.RadialTargets.BiasFromAdjoint
import RTS.Directional.MiniBatchBias.BiasFromOneStep
import RTS.Accuracy.Contraction.OneStationaryLawReached
/-!
# Bias of a family of chains with step size `h` (tool for `res:finiteD`(i))

A Markov kernel `P` with step size `h`. The kernel `P^N`, `N = ⌈T/h⌉`, has a drift with constants that do not depend on `h`, and
`P^j`, `j ≤ J/h`, has a minorization with a constant that does not depend on `h`. Then `P` has one stationary law `m`, and a law
`Λ` that `P` moves by at most `Δ` satisfies `|∫ f dm - ∫ f dΛ| ≤ (C/h) Δ` for `|f| ≤ V`, where `C` depends only on the constants
(`family`).
-/
open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped ENNReal

namespace RTS.FinDErg
open BiasHarris BiasAbstract StepBias

variable {X : Type*} [MeasurableSpace X]

theorem comp_mono (P : Kernel X X) {a b : Measure X} (h : a ≤ b) : P ∘ₘ a ≤ P ∘ₘ b := by
  refine Measure.le_iff.mpr fun s hs => ?_
  rw [Measure.bind_apply hs (Kernel.aemeasurable _), Measure.bind_apply hs (Kernel.aemeasurable _)]
  exact lintegral_mono' h le_rfl

theorem comp_univ (P : Kernel X X) [IsMarkovKernel P] (a : Measure X) : (P ∘ₘ a) Set.univ = a Set.univ := by
  rw [Measure.bind_apply MeasurableSet.univ (Kernel.aemeasurable _)]; simp

/-- The hypotheses on one chain. -/
structure Fam (P : Kernel X X) (V : X → ℝ) (h T J lam K R ε S : ℝ) (j : ℕ) : Prop where
  h0 : 0 < h
  h1 : h ≤ 1
  drift : Drift (P ^ ⌈T / h⌉₊) V lam K
  grow : ∀ r ≤ ⌈T / h⌉₊, ∀ z, ∫⁻ y, ENNReal.ofReal (V y) ∂(P ^ r) z ≤ ENNReal.ofReal (S * V z)
  hj : j ≤ J / h
  minor : ∃ ν : Measure X, ENNReal.ofReal ε ≤ ν Set.univ ∧ ∀ z, V z ≤ R → ν ≤ (P ^ j) z

/-- The bias of a chain whose power `P^N` has the decay `C ρ^q V`. -/
theorem bias_of {P : Kernel X X} [IsMarkovKernel P] {V : X → ℝ} {lam K C ρ M S : ℝ} {m : Measure X} {N : ℕ} (NP : 0 < N)
    (S0 : 0 ≤ S)
    (hD : Drift (P ^ N) V lam K) (grow : ∀ r ≤ N, ∀ z, ∫⁻ y, ENNReal.ofReal (V y) ∂(P ^ r) z ≤ ENNReal.ofReal (S * V z))
    (E : Erg (P ^ N) V C ρ M m) {Λ : Measure X} {Δ : ℝ} [IsProbabilityMeasure Λ] (iV : Integrable V Λ)
    (hΛ : ∀ F : X → ℝ, Measurable F → (∀ z, |F z| ≤ V z) → |∫ y, F y ∂(P ∘ₘ Λ) - ∫ z, F z ∂Λ| ≤ Δ)
    {f : X → ℝ} (mf : Measurable f) (hf : ∀ z, |f z| ≤ V z) :
    |∫ z, f z ∂m - ∫ z, f z ∂Λ| ≤ C * S * N / (1 - ρ) * Δ := by
  have pm := E.prob
  have V0 : ∀ z, 0 ≤ V z := fun z => zero_le_one.trans (hD.one z)
  have mV := hD.meas
  have moV : Measurable fun z => ENNReal.ofReal (V z) := ENNReal.measurable_ofReal.comp mV
  have C0 := E.C0
  have r0 := E.r0
  have r1 := E.r1
  -- integrability after a few steps
  have iVr : ∀ r ≤ N, ∀ z, Integrable V ((P ^ r) z) ∧ ∫ y, V y ∂(P ^ r) z ≤ S * V z := fun r hr z => by
    have g := grow r hr z
    refine ⟨⟨mV.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (.of_forall V0)).mpr (g.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall V0) mV.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg S0 (V0 z)) g
  set g : ℕ → X → ℝ := fun k z => ∫ y, f y ∂(P ^ k) z - ∫ y, f y ∂m with hg
  have mg : ∀ k, Measurable (g k) := fun k => (mf.stronglyMeasurable.integral_kernel (κ := P ^ k)).measurable.sub_const _
  have pw : ∀ q z, |∫ y, f y ∂(P ^ (N * q)) z - ∫ y, f y ∂m| ≤ C * ρ ^ q * V z := fun q z => by
    rw [pow_mul]; exact E.dec f mf hf q z
  have mgq : ∀ q, Measurable fun z => ∫ y, f y ∂(P ^ (N * q)) z - ∫ y, f y ∂m := fun q => mg (N * q)
  have ifk : ∀ q z, Integrable f ((P ^ (N * q)) z) := fun q z => by
    rw [pow_mul]
    exact ((hD.int q z).1).mono' mf.aestronglyMeasurable (.of_forall hf)
  have ifr : ∀ q r, r ≤ N → ∀ z, Integrable f ((P ^ (N * q + r)) z) := fun q r hr z => by
    refine Integrable.mono' (g := V) ⟨mV.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (.of_forall V0)).mpr ?_⟩
      mf.aestronglyMeasurable (.of_forall hf)
    rw [pow_add_apply, Measure.lintegral_bind (Kernel.aemeasurable _) moV.aemeasurable]
    calc _ ≤ ∫⁻ y, ENNReal.ofReal (V y + K / (1 - lam)) ∂(P ^ r) z := by
          refine lintegral_mono fun y => ?_
          have := hD.pow q y
          rw [← pow_mul] at this
          refine this.trans (ENNReal.ofReal_le_ofReal ?_)
          have : lam ^ q * V y ≤ V y := mul_le_of_le_one_left (V0 y) (pow_le_one₀ hD.lam0 hD.lam1.le)
          linarith
      _ < ∞ := by
          have i := (iVr r hr z).1.add (integrable_const (K / (1 - lam)))
          have k0 : 0 ≤ K / (1 - lam) := div_nonneg hD.K0.le (by linarith [hD.lam1])
          exact (hasFiniteIntegral_iff_ofReal (.of_forall fun y => add_nonneg (V0 y) k0)).mp i.2
  have gb : ∀ q r, r ≤ N → ∀ z, |g (N * q + r) z| ≤ C * ρ ^ q * S * V z := fun q r hr z => by
    have e : g (N * q + r) z = ∫ x, (∫ y, f y ∂(P ^ (N * q)) x - ∫ y, f y ∂m) ∂(P ^ r) z := by
      have ii := ifr q r hr z
      rw [pow_add_apply] at ii
      have i2 : Integrable (fun x => ∫ y, f y ∂(P ^ (N * q)) x - ∫ y, f y ∂m) ((P ^ r) z) :=
        ((iVr r hr z).1.const_mul (C * ρ ^ q)).mono' (mgq q).aestronglyMeasurable (.of_forall fun x =>
            by rw [norm_eq_abs]; exact pw q x)
      have i3 : Integrable (fun x => ∫ y, f y ∂(P ^ (N * q)) x) ((P ^ r) z) := by
        have := i2.add (integrable_const (∫ y, f y ∂m))
        refine this.congr (.of_forall fun x => ?_)
        simp
      rw [integral_sub i3 (integrable_const _), hg]
      simp only [integral_const, probReal_univ, one_smul]
      rw [pow_add_apply, RateStationary.int_comp _ _ ii]
    rw [e]
    have i := (iVr r hr z).1.const_mul (C * ρ ^ q)
    refine (norm_integral_le_of_norm_le i (.of_forall fun x => by rw [norm_eq_abs]; exact pw q x)).trans ?_
    rw [integral_const_mul, mul_assoc (C * ρ ^ q)]
    exact mul_le_mul_of_nonneg_left (iVr r hr z).2 (by positivity)
  have gi : ∀ k, ∀ z, |g k z| ≤ C * ρ ^ (k / N) * S * V z := fun k z => by
    have := gb (k / N) (k % N) (Nat.mod_lt _ NP).le z
    rwa [Nat.div_add_mod] at this
  set c : ℕ → ℝ := fun k => C * ρ ^ (k / N) * S with hc
  have c0 : ∀ k, 0 ≤ c k := fun k => by simp only [hc]; positivity
  set a : ℕ → ℝ := fun k => ∫ z, g k z ∂Λ with ha
  have ig : ∀ k, Integrable (g k) Λ := fun k => (iV.const_mul (c k)).mono' (mg k).aestronglyMeasurable (.of_forall fun x =>
      by rw [norm_eq_abs]; exact gi k x)
  have Δ0 : 0 ≤ Δ := (abs_nonneg _).trans (hΛ (fun _ => 0) measurable_const fun z => by simpa using V0 z)
  have ab : ∀ k, |a k| ≤ c k * ∫ z, V z ∂Λ := fun k => by
    refine (norm_integral_le_of_norm_le (iV.const_mul (c k)) (.of_forall fun x => by rw [norm_eq_abs]; exact gi k x)).trans ?_
    rw [integral_const_mul]
  -- integrability of `V` after one more step from `Λ`
  have iV1 : Integrable V (P ∘ₘ Λ) := by
    refine ⟨mV.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (.of_forall V0)).mpr ?_⟩
    rw [Measure.lintegral_bind (Kernel.aemeasurable _) moV.aemeasurable]
    calc _ ≤ ∫⁻ z, ENNReal.ofReal (S * V z) ∂Λ := by
          refine lintegral_mono fun z => ?_
          have := grow 1 NP z
          rwa [pow_one] at this
      _ < ∞ := (hasFiniteIntegral_iff_ofReal (.of_forall fun z => mul_nonneg S0 (V0 z))).mp (iV.const_mul S).2
  have step : ∀ k, |a (k + 1) - a k| ≤ c k * Δ := fun k => by
    have e : a (k + 1) = ∫ y, g k y ∂(P ∘ₘ Λ) := by
      have i1 : Integrable (g k) (P ∘ₘ Λ) := (iV1.const_mul (c k)).mono' (mg k).aestronglyMeasurable (.of_forall fun x =>
          by rw [norm_eq_abs]; exact gi k x)
      rw [RateStationary.int_comp _ _ i1]
      refine integral_congr_ae (.of_forall fun z => ?_)
      have ii : Integrable f ((P ^ (k + 1)) z) := by
        have := ifr ((k + 1) / N) ((k + 1) % N) (Nat.mod_lt _ NP).le z
        rwa [Nat.div_add_mod] at this
      rw [BiasHarris.pow_apply] at ii
      have iV1z : Integrable V (P z) := by simpa using (iVr 1 NP z).1
      have i2 : Integrable (g k) (P z) := (iV1z.const_mul (c k)).mono' (mg k).aestronglyMeasurable (.of_forall fun x =>
          by rw [norm_eq_abs]; exact gi k x)
      have i3 : Integrable (fun x => ∫ y, f y ∂(P ^ k) x) (P z) := by
        refine (i2.add (integrable_const (∫ y, f y ∂m))).congr (.of_forall fun x => ?_)
        simp [hg]
      simp only [hg]
      rw [integral_sub i3 (integrable_const _), BiasHarris.pow_apply, RateStationary.int_comp _ _ ii]
      simp
    rw [e]
    rcases eq_or_lt_of_le (c0 k) with h' | h'
    · have g0 : ∀ z, g k z = 0 := fun z => by
        have := gi k z
        have e0 : C * ρ ^ (k / N) * S = 0 := h'.symm
        rw [e0, zero_mul] at this
        exact abs_eq_zero.mp (le_antisymm this (abs_nonneg _))
      simp [ha, g0, ← h']
    · have := hΛ (fun z => (c k)⁻¹ * g k z) ((mg k).const_mul _) fun z => by
        rw [abs_mul, abs_of_pos (inv_pos.mpr h'), inv_mul_le_iff₀ h']; exact gi k z
      rw [integral_const_mul, integral_const_mul, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr h'), inv_mul_le_iff₀ h'] at this
      exact this
  have tel : ∀ M, |a 0| ≤ |a M| + (∑ k ∈ range M, c k) * Δ := by
    intro M; induction M with
    | zero => simp
    | succ M ih =>
      rw [sum_range_succ, add_mul]
      have h3 := step M
      have h4 : |a M| ≤ |a (M + 1)| + |a (M + 1) - a M| := by
        have := abs_sub_abs_le_abs_sub (a M) (a (M + 1))
        rw [abs_sub_comm (a M)] at this; linarith
      linarith
  have sumc : ∀ Q, ∑ k ∈ range (Q * N), c k ≤ C * S * N / (1 - ρ) := by
    intro Q
    have e : ∑ k ∈ range (Q * N), c k = C * S * N * ∑ q ∈ range Q, ρ ^ q := by
      induction Q with
      | zero => simp
      | succ Q ih =>
        rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ, mul_add]
        congr 1
        have : ∀ i ∈ range N, c (Q * N + i) = C * ρ ^ Q * S := fun i hi => by
          have : (Q * N + i) / N = Q := by
            rw [mul_comm, Nat.mul_add_div NP, Nat.div_eq_of_lt (mem_range.mp hi), add_zero]
          simp only [hc, this]
        rw [sum_congr rfl this, sum_const, card_range, nsmul_eq_mul]; ring
    have hg := (summable_geometric_of_lt_one r0.le r1).sum_le_tsum (range Q) fun i _ => pow_nonneg r0.le i
    rw [tsum_geometric_of_lt_one r0.le r1] at hg
    rw [e, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hg (by positivity)
  have fin : ∀ Q, |a 0| ≤ C * S * N / (1 - ρ) * Δ + C * S * (∫ z, V z ∂Λ) * ρ ^ Q := by
    intro Q
    have h3 := tel (Q * N)
    have h4 := ab (Q * N)
    have h5 : c (Q * N) = C * ρ ^ Q * S := by simp only [hc]; rw [Nat.mul_div_cancel _ NP]
    have h6 := mul_le_mul_of_nonneg_right (sumc Q) Δ0
    rw [h5] at h4
    have : C * ρ ^ Q * S * ∫ z, V z ∂Λ = C * S * (∫ z, V z ∂Λ) * ρ ^ Q := by ring
    linarith
  have lim : Tendsto (fun Q : ℕ => C * S * N / (1 - ρ) * Δ + C * S * (∫ z, V z ∂Λ) * ρ ^ Q) atTop
      (𝓝 (C * S * N / (1 - ρ) * Δ + C * S * (∫ z, V z ∂Λ) * 0)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one r0.le r1).const_mul _).const_add _
  rw [mul_zero, add_zero] at lim
  have h7 := ge_of_tendsto' lim fin
  have a00 : a 0 = ∫ z, f z ∂Λ - ∫ z, f z ∂m := by
    have i0 : Integrable f Λ := iV.mono' mf.aestronglyMeasurable (.of_forall hf)
    have : ∀ z, g 0 z = f z - ∫ y, f y ∂m := fun z => by
      have : (P ^ 0) z = dirac z := Kernel.id_apply z
      simp only [hg, this]
      rw [integral_dirac' _ _ mf.stronglyMeasurable]
    simp only [ha, this]
    rw [integral_sub i0 (integrable_const _)]; simp
  rwa [a00, abs_sub_comm] at h7

theorem pow_stat {P : Kernel X X} {m' : Measure X} (hm' : P ∘ₘ m' = m') (k : ℕ) : (P ^ k) ∘ₘ m' = m' := by
  induction k with
  | zero => exact Measure.id_comp
  | succ k ih =>
    have : P ^ (k + 1) = (P ^ k) ∘ₖ P := pow_succ P k
    rw [this, ← Measure.comp_assoc, hm', ih]

theorem pow_comm {P : Kernel X X} (N : ℕ) (a : Measure X) : (P ^ N) ∘ₘ (P ∘ₘ a) = P ∘ₘ ((P ^ N) ∘ₘ a) := by
  rw [Measure.comp_assoc, Measure.comp_assoc]
  congr 1
  have e1 : (P ^ N) ∘ₖ P = P ^ (N + 1) := (pow_succ P N).symm
  have e2 : P ∘ₖ (P ^ N) = P ^ (N + 1) := (pow_succ' P N).symm
  rw [e1, e2]

/-- Later steps keep a minorization. -/
theorem minor_later {P : Kernel X X} [IsMarkovKernel P] {V : X → ℝ} {R : ℝ} {ε : ℝ≥0∞} {j k : ℕ} (hjk : j ≤ k)
    (h : ∃ ν : Measure X, ε ≤ ν Set.univ ∧ ∀ z, V z ≤ R → ν ≤ (P ^ j) z) :
    ∃ ν : Measure X, ε ≤ ν Set.univ ∧ ∀ z, V z ≤ R → ν ≤ (P ^ k) z := by
  obtain ⟨ν, h1, h2⟩ := h
  obtain ⟨i, rfl⟩ : ∃ i, k = i + j := ⟨k - j, by omega⟩
  let Q : Kernel X X := P ^ i
  refine ⟨Q ∘ₘ ν, by rw [comp_univ]; exact h1, fun z hz => ?_⟩
  rw [pow_add_apply]
  exact comp_mono Q (h2 z hz)

theorem family [Nonempty X] {lam K R ε T J S : ℝ} (l0 : 0 ≤ lam) (l1 : lam < 1) (K0 : 0 < K) (ε0 : 0 < ε) (T0 : 0 < T)
    (J0 : 0 ≤ J)
    (S0 : 0 ≤ S) (hR : 4 * (K / (1 - lam)) / (1 - lam) + 1 ≤ R) : ∃ C, 0 ≤ C ∧
    ∀ (P : Kernel X X) [IsMarkovKernel P] (V : X → ℝ) (h : ℝ) (j : ℕ), Fam P V h T J lam K R ε S j →
      ∃ m : Measure X, IsProbabilityMeasure m ∧ P ∘ₘ m = m ∧ Integrable V m ∧ ∫ z, V z ∂m ≤ C ∧
        (∀ m' : Measure X, IsProbabilityMeasure m' → P ∘ₘ m' = m' → m' = m) ∧
        ∀ (Λ : Measure X) (Δ : ℝ), IsProbabilityMeasure Λ → Integrable V Λ →
          (∀ F : X → ℝ, Measurable F → (∀ z, |F z| ≤ V z) → |∫ y, F y ∂(P ∘ₘ Λ) - ∫ z, F z ∂Λ| ≤ Δ) →
          ∀ f : X → ℝ, Measurable f → (∀ z, |f z| ≤ V z) → |∫ z, f z ∂m - ∫ z, f z ∂Λ| ≤ C / h * Δ := by
  set n₀ := ⌈J / T⌉₊ + 1 with hn₀
  obtain ⟨C, ρ, H⟩ := erg_of (X := X) l0 l1 K0 ε0 (n₀ := n₀) (by omega) hR
  refine ⟨|C| * S * (T + 1) / (1 - ρ) ⊔ (K / (1 - lam)) ⊔ 0, le_max_right _ _, fun P _ V h j F => ?_⟩
  have h0 := F.h0
  set N := ⌈T / h⌉₊ with hN
  have NP : 0 < N := Nat.ceil_pos.mpr (by positivity)
  have N1 : T / h ≤ N := Nat.le_ceil _
  have N2 : (N : ℝ) ≤ (T + 1) / h := by
    have := Nat.ceil_lt_add_one (by positivity : 0 ≤ T / h)
    have h3 : 1 ≤ 1 / h := by rw [le_div_iff₀ h0]; linarith [F.h1]
    rw [add_div]; linarith
  have hj : j ≤ N * n₀ := by
    have a1 : J / T ≤ n₀ := (Nat.le_ceil _).trans (by rw [hn₀]; push_cast; linarith)
    have : (j : ℝ) ≤ N * n₀ := by
      refine F.hj.trans ?_
      calc J / h = T / h * (J / T) := by field_simp
        _ ≤ N * n₀ := mul_le_mul N1 a1 (by positivity) (by positivity)
    exact_mod_cast this
  have mi := minor_later hj F.minor
  simp only [pow_mul] at mi
  obtain ⟨m, E⟩ := H (P ^ N) V F.drift mi
  have pm := E.prob
  have st : P ∘ₘ m = m := by
    refine E.uniq _ inferInstance ?_
    rw [pow_comm, E.stat]
  refine ⟨m, pm, st, E.int, E.mom.trans ((le_max_right _ _).trans (le_max_left _ _)), fun m' pm' hm' =>
      E.uniq _ pm' (pow_stat hm' N),
    fun Λ Δ pΛ iV hΛ f mf hf => ?_⟩
  have h7 := bias_of NP S0 F.drift F.grow E iV hΛ mf hf
  have Δ0 : 0 ≤ Δ := (abs_nonneg _).trans (hΛ (fun _ => 0) measurable_const fun z => by
    simpa using zero_le_one.trans (F.drift.one z))
  have C0 := E.C0
  have r1 := E.r1
  refine h7.trans (mul_le_mul_of_nonneg_right ?_ Δ0)
  have h8 : C * S * N / (1 - ρ) ≤ |C| * S * (T + 1) / (1 - ρ) / h := by
    rw [abs_of_pos C0, div_div, mul_comm (1 - ρ) h, ← div_div, div_le_div_iff_of_pos_right (by linarith)]
    calc C * S * N ≤ C * S * ((T + 1) / h) := by gcongr
      _ = _ := by ring
  refine h8.trans (div_le_div_of_nonneg_right ?_ h0.le)
  exact (le_max_left _ _).trans (le_max_left _ _)

end RTS.FinDErg
