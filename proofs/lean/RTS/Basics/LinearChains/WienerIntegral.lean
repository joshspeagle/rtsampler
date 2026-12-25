import Mathlib

/-!
# Integrals of smooth functions against Brownian motion

For `G` with a continuous derivative and a continuous path `b` with `b 0 = 0`, integration by parts defines
`∫₀ᵗ G db = G(t) b(t) - ∫₀ᵗ G' b`. For a Brownian motion, finite sums of such integrals over different intervals are
centered Gaussian variables with covariances `∫₀^{min (s, t)} G H`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Real Finset
open scoped NNReal

namespace RTS.WienerIntegral

/-- A sum over a grid of mesh `1/n` tends to the function whose increments its terms approximate. -/
theorem telescope {F : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (hF : ContinuousOn F (Set.Icc 0 t)) (F0 : F 0 = 0)
    (h : ∀ ε > 0, ∃ δ > 0, ∀ s s', 0 ≤ s → s ≤ s' → s' ≤ t → s' - s ≤ δ → |F s' - F s - φ s s'| ≤ ε * (s' - s)) :
    Tendsto (fun n : ℕ => ∑ k ∈ range ⌊t * (n : ℝ)⌋₊, φ (k / n) ((k + 1) / n)) atTop (𝓝 (F t)) := by
  have fl : ∀ n : ℕ, 0 < n → ((⌊t * (n : ℝ)⌋₊ : ℝ) / n) ∈ Set.Icc 0 t := fun n hn => by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    exact ⟨by positivity, by rw [div_le_iff₀ hn']; exact Nat.floor_le (by positivity)⟩
  have l1 : Tendsto (fun n : ℕ => F ((⌊t * (n : ℝ)⌋₊ : ℝ) / n)) atTop (𝓝 (F t)) := by
    have a := (tendsto_nat_floor_mul_div_atTop ht).comp tendsto_natCast_atTop_atTop
    refine (hF t ⟨ht, le_rfl⟩).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨a, ?_⟩)
    filter_upwards [eventually_gt_atTop 0] with n hn using fl n hn
  have l2 : Tendsto (fun n : ℕ => ∑ k ∈ range ⌊t * (n : ℝ)⌋₊, φ (k / n) ((k + 1) / n) - F ((⌊t * (n : ℝ)⌋₊ : ℝ) / n)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, δ0, H⟩ := h (ε / (t + 1)) (by positivity)
    have ev : ∀ᶠ n : ℕ in atTop, (1 : ℝ) / n ≤ δ := by
      have := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
      filter_upwards [this.eventually (gt_mem_nhds δ0)] with n hn using hn.le
    filter_upwards [ev, eventually_gt_atTop 0] with n hn n0
    have hn' : (0 : ℝ) < n := by exact_mod_cast n0
    have e : F ((⌊t * (n : ℝ)⌋₊ : ℝ) / n) = ∑ k ∈ range ⌊t * (n : ℝ)⌋₊, (F ((k + 1) / n) - F (k / n)) := by
      have := sum_range_sub (fun k : ℕ => F ((k : ℝ) / n)) ⌊t * (n : ℝ)⌋₊
      simp only [Nat.cast_zero, zero_div, F0, sub_zero] at this
      rw [← this]; push_cast; rfl
    rw [dist_zero_right, Real.norm_eq_abs, abs_sub_comm, e, ← sum_sub_distrib]
    calc _ ≤ ∑ k ∈ range ⌊t * (n : ℝ)⌋₊, ε / (t + 1) * (1 / n) := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => by
            have d : ((k : ℝ) + 1) / n - k / n = 1 / n := by ring
            have := H (k / n) ((k + 1) / n) (by positivity) (by gcongr; linarith) (by
              refine le_trans ?_ (fl n n0).2
              have : ((k : ℝ) + 1) ≤ ⌊t * (n : ℝ)⌋₊ := by exact_mod_cast mem_range.mp hk
              gcongr) (by rw [d]; exact hn)
            rwa [d] at this)
      _ = ε / (t + 1) * ((⌊t * (n : ℝ)⌋₊ : ℝ) / n) := by rw [sum_const, card_range, nsmul_eq_mul]; ring
      _ ≤ ε / (t + 1) * t := mul_le_mul_of_nonneg_left (fl n n0).2 (by positivity)
      _ < ε := by rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
  simpa using l2.add l1

/-- `∫₀ᵗ G db` for a continuous path `b`, by parts. -/
noncomputable def wint (G G' : ℝ → ℝ) (t : ℝ) (b : ℝ → ℝ) : ℝ := G t * b t - ∫ s in (0 : ℝ)..t, G' s * b s

theorem wint_tendsto {G G' b : ℝ → ℝ} (hG : ∀ s, HasDerivAt G (G' s) s) (cG : Continuous G') (hb : Continuous b) (b0 : b 0 = 0)
    {t : ℝ} (ht : 0 ≤ t) : Tendsto (fun n : ℕ => ∑ k ∈ range ⌊t * (n : ℝ)⌋₊, G (k / n) * (b ((k + 1) / n) - b (k / n))) atTop
      (𝓝 (wint G G' t b)) := by
  have cG0 : Continuous G := continuous_iff_continuousAt.mpr fun s => (hG s).continuousAt
  have ii : ∀ p q, IntervalIntegrable (fun s => G' s * b s) volume p q := fun p q => (cG.mul hb).intervalIntegrable p q
  have iG : ∀ p q, IntervalIntegrable G' volume p q := fun p q => cG.intervalIntegrable p q
  refine telescope (F := fun s => wint G G' s b) (φ := fun s s' => G s * (b s' - b s)) ht ?_ (by simp [wint, b0]) fun ε hε => ?_
  · exact ((cG0.mul hb).sub (intervalIntegral.continuous_primitive ii 0)).continuousOn
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := G') (s := Set.Icc 0 t) cG.continuousOn
  have K0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 ⟨le_rfl, ht⟩)
  have uc := isCompact_Icc.uniformContinuousOn_of_continuous (s := Set.Icc 0 t) hb.continuousOn
  obtain ⟨δ, δ0, H⟩ := Metric.uniformContinuousOn_iff_le.mp uc (ε / (K + 1)) (by positivity)
  refine ⟨δ, δ0, fun s s' h0 hs h1 hd => ?_⟩
  have e : wint G G' s' b - wint G G' s b - G s * (b s' - b s) = ∫ r in s..s', G' r * (b s' - b r) := by
    have a1 : ∫ r in s..s', G' r = G s' - G s := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hG r) (iG _ _)
    have a2 := intervalIntegral.integral_interval_sub_left (ii 0 s') (ii 0 s)
    have a3 : ∫ r in s..s', G' r * (b s' - b r) = (∫ r in s..s', G' r) * b s' - ∫ r in s..s', G' r * b r := by
      rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_sub ((iG _ _).mul_const _) (ii _ _)]
      exact intervalIntegral.integral_congr fun r _ => by ring
    rw [a3, a1, ← a2, wint, wint]; ring
  rw [e, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε) fun r hr => ?_).trans (by rw [abs_of_nonneg (by linarith)])
  rw [Set.uIoc_of_le hs] at hr
  have r1 : r ∈ Set.Icc 0 t := ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have q1 := hK r r1
  have q2 := H s' ⟨by linarith, h1⟩ r r1 (by rw [Real.dist_eq, abs_of_nonneg (by linarith [hr.2])]; linarith [hr.1])
  rw [Real.dist_eq] at q2
  rw [norm_mul, Real.norm_eq_abs (b s' - b r)]
  calc _ ≤ K * (ε / (K + 1)) := mul_le_mul q1 q2 (abs_nonneg _) K0
    _ ≤ ε := by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith

theorem riemann {g : ℝ → ℝ} (cg : Continuous g) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ => ∑ k ∈ range ⌊t * (n : ℝ)⌋₊, g (k / n) * (1 / n)) atTop (𝓝 (∫ s in (0 : ℝ)..t, g s)) := by
  have iG : ∀ p q, IntervalIntegrable g volume p q := fun p q => cg.intervalIntegrable p q
  have := telescope (F := fun s => ∫ r in (0 : ℝ)..s, g r) (φ := fun s s' => g s * (s' - s)) ht
    (intervalIntegral.continuous_primitive iG 0).continuousOn (by simp) fun ε hε => by
      have uc := isCompact_Icc.uniformContinuousOn_of_continuous (s := Set.Icc 0 t) cg.continuousOn
      obtain ⟨δ, δ0, H⟩ := Metric.uniformContinuousOn_iff_le.mp uc ε hε
      refine ⟨δ, δ0, fun s s' h0 hs h1 hd => ?_⟩
      have e : (∫ r in (0 : ℝ)..s', g r) - (∫ r in (0 : ℝ)..s, g r) - g s * (s' - s) = ∫ r in s..s', (g r - g s) := by
        rw [intervalIntegral.integral_sub (iG _ _) (by simp), ← intervalIntegral.integral_interval_sub_left (iG 0 s') (iG 0 s),
          intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [e, ← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε) fun r hr => ?_).trans (by rw [abs_of_nonneg (by linarith)])
      rw [Set.uIoc_of_le hs] at hr
      have := H r ⟨by linarith [hr.1], by linarith [hr.2]⟩ s ⟨h0, by linarith⟩ (by
        rw [Real.dist_eq, abs_of_nonneg (by linarith [hr.1])]; linarith [hr.2])
      rwa [Real.dist_eq] at this
  refine this.congr fun n => sum_congr rfl fun k _ => ?_
  ring

/-! ### The law for a Brownian motion -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- A path of `B` as a function on the line. -/
noncomputable def path (B : ℝ≥0 → Ω → ℝ) (ω : Ω) (s : ℝ) : ℝ := B s.toNNReal ω

theorem aemeasurable_path (hB : IsPreBrownianReal B P) (s : ℝ) : AEMeasurable (fun ω => path B ω s) P := hB.aemeasurable _

theorem increment_law (hB : IsPreBrownianReal B P) {n : ℕ} (hn : 0 < n) (a : ℝ) (k : ℕ) :
    HasLaw (fun ω => a * (path B ω ((k + 1) / n) - path B ω (k / n))) (gaussianReal 0 (a ^ 2 * (1 / n)).toNNReal) P := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := gaussianReal_const_mul (hB.hasLaw_sub ((k + 1 : ℝ) / n).toNNReal ((k : ℝ) / n).toNNReal) a
  rw [mul_zero] at h
  have v : (a ^ 2 * (1 / n)).toNNReal = NNReal.mk (a ^ 2) (sq_nonneg a) *
      nnDist (((k + 1 : ℝ) / n).toNNReal : ℝ) (((k : ℝ) / n).toNNReal : ℝ) := by
    apply NNReal.coe_injective
    rw [NNReal.coe_mul, coe_nndist, Real.coe_toNNReal _ (by positivity), Real.dist_eq, Real.coe_toNNReal _ (by positivity),
      Real.coe_toNNReal _ (by positivity), show (k + 1 : ℝ) / n - k / n = 1 / n by ring, abs_of_pos (by positivity)]
    rfl
  rw [v]; exact h

/-- The characteristic function of a weighted sum of increments over a grid. -/
theorem cf_sum (hB : IsPreBrownianReal B P) {n : ℕ} (hn : 0 < n) (N : ℕ) (a : ℕ → ℝ) (u : ℝ) :
    ∫ ω, Complex.exp (((u * ∑ k ∈ range N, a k * (path B ω ((k + 1) / n) - path B ω (k / n)) : ℝ) : ℂ) * Complex.I) ∂P =
      Complex.exp ((-(u ^ 2 * ∑ k ∈ range N, a k ^ 2 * (1 / n)) / 2 : ℝ)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have mono : Monotone fun k : ℕ => ((k : ℝ) / n).toNNReal := fun k l h => Real.toNNReal_le_toNNReal (by gcongr)
  have ind := hB.hasIndepIncrements.nat mono
  have ind2 : iIndepFun (fun (k : ℕ) ω => a k * (path B ω ((k + 1) / n) - path B ω (k / n))) P := by
    have := ind.comp (fun k x => a k * x) (fun k => by fun_prop)
    simpa [Function.comp_def, path] using this
  have mX : ∀ k, AEMeasurable (fun ω => a k * (path B ω ((k + 1) / n) - path B ω (k / n))) P := fun k =>
    ((aemeasurable_path hB _).sub (aemeasurable_path hB _)).const_mul _
  have h := congrFun (iIndepFun.charFun_map_finsetSum_eq_prod (s := range N) (fun k _ => mX k) (ind2.restrict _)) u
  have ms : AEMeasurable (∑ k ∈ range N, fun ω => a k * (path B ω ((k + 1) / n) - path B ω (k / n))) P :=
    Finset.aemeasurable_sum _ fun k _ => mX k
  rw [charFun_apply, integral_map ms (by fun_prop)] at h
  have e : ∀ ω, Complex.exp (((u * ∑ k ∈ range N, a k * (path B ω ((k + 1) / n) - path B ω (k / n)) : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((inner ℝ ((∑ k ∈ range N, fun ω => a k * (path B ω ((k + 1) / n) - path B ω (k / n))) ω) u : ℂ) * Complex.I) := fun ω => by
    rw [Finset.sum_apply]; rfl
  simp only [e]
  refine h.trans ?_
  rw [Finset.prod_apply, Finset.prod_congr rfl fun k _ => by rw [(increment_law hB hn (a k) k).map_eq, charFun_gaussianReal],
    ← Complex.exp_sum]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_div, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have : (((a k ^ 2 * (1 / (n : ℝ))).toNNReal : ℝ) : ℂ) = ((a k ^ 2 * (1 / (n : ℝ)) : ℝ) : ℂ) := by
    rw [Real.coe_toNNReal _ (by positivity)]
  change (u : ℂ) * ((0 : ℝ) : ℂ) * Complex.I - (((a k ^ 2 * (1 / (n : ℝ))).toNNReal : ℝ) : ℂ) * u ^ 2 / 2 = _
  rw [this]; push_cast; ring

theorem aemeasurable_wint (hB : IsBrownianReal B P) {G G' : ℝ → ℝ} (hG : ∀ s, HasDerivAt G (G' s) s) (cG : Continuous G') {t : ℝ}
    (ht : 0 ≤ t) : AEMeasurable (fun ω => wint G G' t (path B ω)) P := by
  refine aemeasurable_of_tendsto_metrizable_ae' (f := fun (n : ℕ) ω => ∑ k ∈ range ⌊t * (n : ℝ)⌋₊,
    G (k / n) * (path B ω ((k + 1) / n) - path B ω (k / n))) (fun n => ?_) ?_
  · exact Finset.aemeasurable_fun_sum _ fun k _ => ((aemeasurable_path hB.toIsPreBrownianReal _).sub
      (aemeasurable_path hB.toIsPreBrownianReal _)).const_mul _
  · filter_upwards [hB.cont, hB.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hc h0
    exact wint_tendsto hG cG (hc.comp continuous_real_toNNReal) (by simp [path, h0]) ht

theorem sum_cut {M : Type*} [AddCommMonoid M] {a N : ℕ} (h : a ≤ N) (f : ℕ → M) :
    ∑ k ∈ range N, (if k < a then f k else 0) = ∑ k ∈ range a, f k := by
  rw [← Finset.sum_filter]
  congr 1; ext k; simp; omega

/-- **Sums of integrals against Brownian motion are centered Gaussian variables**, with the covariances
`∫₀^{min (tᵢ, tⱼ)} Gᵢ Gⱼ`. -/
theorem law [IsProbabilityMeasure P] (hB : IsBrownianReal B P) {ι : Type*} [Fintype ι] {G G' : ι → ℝ → ℝ} (hG : ∀ i s, HasDerivAt (G i) (G' i s) s)
    (cG : ∀ i, Continuous (G' i)) {t : ι → ℝ} (ht : ∀ i, 0 ≤ t i) (u : ℝ) :
    ∫ ω, Complex.exp (((u * ∑ i, wint (G i) (G' i) (t i) (path B ω) : ℝ) : ℂ) * Complex.I) ∂P =
      Complex.exp ((-(u ^ 2 * ∑ i, ∑ j, ∫ s in (0 : ℝ)..min (t i) (t j), G i s * G j s) / 2 : ℝ)) := by
  have cG0 : ∀ i, Continuous (G i) := fun i => continuous_iff_continuousAt.mpr fun s => (hG i s).continuousAt
  let Nn : ℕ → ι → ℕ := fun n i => ⌊t i * (n : ℝ)⌋₊
  let g : ℕ → ℕ → ℝ := fun n k => ∑ i, if k < Nn n i then G i (k / n) else 0
  let L : ℕ → Ω → ℝ := fun n ω => ∑ k ∈ range (∑ i, Nn n i), g n k * (path B ω ((k + 1) / n) - path B ω (k / n))
  have le : ∀ n i, Nn n i ≤ ∑ i, Nn n i := fun n i => Finset.single_le_sum (f := Nn n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have L1 : ∀ n ω, L n ω = ∑ i, ∑ k ∈ range (Nn n i), G i (k / n) * (path B ω ((k + 1) / n) - path B ω (k / n)) := fun n ω => by
    simp only [L, g, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← sum_cut (le n i)]
    exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
  have V1 : ∀ n, ∑ k ∈ range (∑ i, Nn n i), g n k ^ 2 * (1 / n) =
      ∑ i, ∑ j, ∑ k ∈ range ⌊min (t i) (t j) * (n : ℝ)⌋₊, (fun s => G i s * G j s) (k / n) * (1 / (n : ℝ)) := fun n => by
    have m : ∀ i j, ⌊min (t i) (t j) * (n : ℝ)⌋₊ = min (Nn n i) (Nn n j) := fun i j => by
      rw [min_mul_of_nonneg _ _ (Nat.cast_nonneg n)]
      exact Nat.floor_mono.map_min
    have e : ∀ k, g n k ^ 2 * (1 / (n : ℝ)) = ∑ i, ∑ j, (if k < Nn n i then G i (k / n) else 0) *
        (if k < Nn n j then G j (k / n) else 0) * (1 / n) := fun k => by
      simp only [g]; rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]
    simp only [m, e]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← sum_cut ((min_le_left _ _).trans (le n i))]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h1 : k < Nn n i <;> by_cases h2 : k < Nn n j <;> simp [h1, h2]
  have lim1 : Tendsto (fun n => ∫ ω, Complex.exp (((u * L n ω : ℝ) : ℂ) * Complex.I) ∂P) atTop
      (𝓝 (∫ ω, Complex.exp (((u * ∑ i, wint (G i) (G' i) (t i) (path B ω) : ℝ) : ℂ) * Complex.I) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun n => ?_) (integrable_const _) (fun n => ?_) ?_
    · have mL : AEMeasurable (L n) P := Finset.aemeasurable_fun_sum _ fun k _ =>
        ((aemeasurable_path hB.toIsPreBrownianReal _).sub (aemeasurable_path hB.toIsPreBrownianReal _)).const_mul _
      have : Continuous fun x : ℝ => Complex.exp (((u * x : ℝ) : ℂ) * Complex.I) := by fun_prop
      exact this.comp_aestronglyMeasurable mL.aestronglyMeasurable
    · exact .of_forall fun ω => by rw [Complex.norm_exp_ofReal_mul_I]
    · filter_upwards [hB.cont, hB.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hc h0
      have cb : Continuous (path B ω) := hc.comp continuous_real_toNNReal
      have b0 : path B ω 0 = 0 := by simp [path, h0]
      have : Tendsto (fun n => L n ω) atTop (𝓝 (∑ i, wint (G i) (G' i) (t i) (path B ω))) := by
        simp only [L1]
        exact tendsto_finsetSum _ fun i _ => wint_tendsto (hG i) (cG i) cb b0 (ht i)
      have c : Continuous fun x : ℝ => Complex.exp (((u * x : ℝ) : ℂ) * Complex.I) := by fun_prop
      exact (c.tendsto _).comp this
  have lim2 : Tendsto (fun n => ∫ ω, Complex.exp (((u * L n ω : ℝ) : ℂ) * Complex.I) ∂P) atTop
      (𝓝 (Complex.exp ((-(u ^ 2 * ∑ i, ∑ j, ∫ s in (0 : ℝ)..min (t i) (t j), G i s * G j s) / 2 : ℝ)))) := by
    have v : Tendsto (fun n : ℕ => ∑ k ∈ range (∑ i, Nn n i), g n k ^ 2 * (1 / (n : ℝ))) atTop
        (𝓝 (∑ i, ∑ j, ∫ s in (0 : ℝ)..min (t i) (t j), G i s * G j s)) := by
      simp only [V1]
      exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
        riemann ((cG0 i).mul (cG0 j)) (le_min (ht i) (ht j))
    have c : Continuous fun x : ℝ => Complex.exp ((-(u ^ 2 * x) / 2 : ℝ)) := by fun_prop
    refine ((c.tendsto _).comp v).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (cf_sum hB.toIsPreBrownianReal hn _ (g n) u).symm
  exact tendsto_nhds_unique lim1 lim2

end RTS.WienerIntegral
