import Mathlib

/-!
# A real Brownian motion exists

Mathlib defines `IsBrownianReal B P` (finite-dimensional laws of the Brownian motion and almost surely continuous paths) and has
the Kolmogorov extension theorem, but no process with this property. This module builds one, so that the theorems of this project
with a hypothesis `IsBrownianReal B P` apply to an actual process.

The coordinate process under the projective limit of the Gaussian laws is pre-Brownian. Its increments satisfy
`E (X_s - X_t)⁴ = |s - t|² E Z⁴`, so almost surely all increments between neighbouring dyadic points of level `n` in `[0, N]`
are at most `C (9/10)ⁿ`. Then `lim_n X_{⌊t 2ⁿ⌋ / 2ⁿ}` exists for all `t` at once and is continuous in `t`. For each fixed `t`
it equals `X_t` almost surely, so it has the same finite-dimensional laws.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace RTS.BrownianExists

/-! ### Dyadic chaining of one path -/

/-- The dyadic point `k / 2 ^ n`. -/
noncomputable def pt (n k : ℕ) : ℝ≥0 := k / 2 ^ n

/-- Index of the last dyadic point of level `n` that is at most `t`. -/
noncomputable def idx (n : ℕ) (t : ℝ≥0) : ℕ := ⌊t * 2 ^ n⌋₊

/-- On every `[0, N]` the increments of `x` between neighbouring dyadic points of level `n` are at most `C r ^ n`. -/
def Small (r : ℝ) (x : ℝ≥0 → ℝ) : Prop :=
  ∀ N : ℕ, ∃ C : ℝ, ∀ n k : ℕ, k < N * 2 ^ n → |x (pt n (k + 1)) - x (pt n k)| ≤ C * r ^ n

/-- Limit of `x` along the dyadic points that approach `t` from below. -/
noncomputable def lim (x : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ := limUnder atTop fun n => x (pt n (idx n t))

theorem pt_double (n k : ℕ) : pt (n + 1) (2 * k) = pt n k := by
  unfold pt; push_cast; rw [pow_succ]; field_simp

theorem dist_pt (n k : ℕ) : dist (pt n (k + 1)) (pt n k) = 1 / 2 ^ n := by
  rw [NNReal.dist_eq, pt, pt]; push_cast
  rw [← sub_div, add_sub_cancel_left, abs_of_pos (by positivity)]

theorem idx_succ (n : ℕ) (t : ℝ≥0) : idx (n + 1) t = 2 * idx n t ∨ idx (n + 1) t = 2 * idx n t + 1 := by
  have h1 : idx n t = idx (n + 1) t / 2 := by
    unfold idx
    rw [← Nat.floor_div_ofNat]
    congr 1; rw [pow_succ]; field_simp
  omega

theorem idx_lt {n N : ℕ} {t : ℝ≥0} (ht : t < N) : idx n t < N * 2 ^ n := by
  unfold idx
  rw [Nat.floor_lt zero_le]
  push_cast
  gcongr

theorem dist_idx (n : ℕ) (t : ℝ≥0) : dist (pt n (idx n t)) t ≤ 1 / 2 ^ n := by
  have p : (0 : ℝ) < 2 ^ n := by positivity
  have h1 : ((idx n t : ℕ) : ℝ) ≤ t * 2 ^ n := by
    have : ((idx n t : ℕ) : ℝ≥0) ≤ t * 2 ^ n := Nat.floor_le zero_le
    exact_mod_cast this
  have h2 : (t : ℝ) * 2 ^ n < (idx n t : ℕ) + 1 := by
    have : t * 2 ^ n < (idx n t : ℕ) + 1 := Nat.lt_floor_add_one _
    exact_mod_cast this
  rw [NNReal.dist_eq, pt]; push_cast
  rw [abs_le, ← sub_nonneg, ← sub_nonneg (a := 1 / (2 : ℝ) ^ n)]
  constructor
  · rw [show ((idx n t : ℕ) : ℝ) / 2 ^ n - t - -(1 / 2 ^ n) = ((idx n t : ℕ) + 1 - t * 2 ^ n) / 2 ^ n by field_simp; ring]
    exact div_nonneg (by linarith) p.le
  · rw [show 1 / (2 : ℝ) ^ n - (((idx n t : ℕ) : ℝ) / 2 ^ n - t) = (1 + (t * 2 ^ n - (idx n t : ℕ))) / 2 ^ n by field_simp; ring]
    exact div_nonneg (by linarith) p.le

section Chain
variable {r C : ℝ} {N : ℕ} {x : ℝ≥0 → ℝ}

theorem step (h : ∀ n k : ℕ, k < N * 2 ^ n → |x (pt n (k + 1)) - x (pt n k)| ≤ C * r ^ n) {t : ℝ≥0} (ht : t < N) (n : ℕ) :
    dist (x (pt n (idx n t))) (x (pt (n + 1) (idx (n + 1) t))) ≤ C * r * r ^ n := by
  have hk : 2 * idx n t < N * 2 ^ (n + 1) := by
    have := idx_lt (n := n) ht
    calc 2 * idx n t < 2 * (N * 2 ^ n) := by omega
      _ = N * 2 ^ (n + 1) := by ring
  have := h (n + 1) _ hk
  rw [pt_double] at this
  rw [dist_comm, Real.dist_eq, mul_assoc, ← pow_succ']
  rcases idx_succ n t with e | e <;> rw [e]
  · rw [pt_double, sub_self, abs_zero]; exact (abs_nonneg _).trans this
  · exact this

theorem adj (h : ∀ n k : ℕ, k < N * 2 ^ n → |x (pt n (k + 1)) - x (pt n k)| ≤ C * r ^ n) {s t : ℝ≥0} (hs : s < N) (ht : t < N)
    {n : ℕ} (hd : dist t s < 1 / 2 ^ n) : dist (x (pt n (idx n t))) (x (pt n (idx n s))) ≤ C * r ^ n := by
  wlog hst : s ≤ t generalizing s t
  · rw [dist_comm]; exact this ht hs (by rwa [dist_comm]) (le_of_not_ge hst)
  have h1 : idx n s ≤ idx n t := Nat.floor_le_floor (by gcongr)
  have h2 : idx n t ≤ idx n s + 1 := by
    have p : (0 : ℝ) < 2 ^ n := by positivity
    have : t * 2 ^ n ≤ s * 2 ^ n + 1 := by
      rw [NNReal.dist_eq, lt_div_iff₀ p] at hd
      have := (mul_le_mul_of_nonneg_right (le_abs_self ((t : ℝ) - s)) p.le).trans hd.le
      rw [← NNReal.coe_le_coe]; push_cast; linarith
    calc ⌊t * 2 ^ n⌋₊ ≤ ⌊s * 2 ^ n + 1⌋₊ := Nat.floor_le_floor this
      _ = idx n s + 1 := Nat.floor_add_one zero_le
  have h3 := h n _ (idx_lt hs)
  obtain e | e : idx n t = idx n s ∨ idx n t = idx n s + 1 := by omega
  · rw [e, dist_self]; exact (abs_nonneg _).trans h3
  · rw [e, Real.dist_eq]; exact h3

theorem tendsto_lim (r1 : r < 1) (hx : Small r x) (t : ℝ≥0) : Tendsto (fun n => x (pt n (idx n t))) atTop (𝓝 (lim x t)) := by
  obtain ⟨N, hN⟩ := exists_nat_gt t
  obtain ⟨C, hC⟩ := hx N
  exact (cauchySeq_of_le_geometric r (C * r) r1 (step hC hN)).tendsto_limUnder

/-- If the dyadic increments of level `n` are at most `C r ^ n` with `r < 1`, then the limit of `x` along dyadic points is a
continuous function. -/
theorem continuous_lim (r0 : 0 ≤ r) (r1 : r < 1) (hx : Small r x) : Continuous (lim x) := by
  refine continuous_iff_continuousAt.2 fun s => Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := exists_nat_gt s
  obtain ⟨C, hC⟩ := hx N
  have near : ∀ t < (N : ℝ≥0), ∀ n, dist (x (pt n (idx n t))) (lim x t) ≤ C * r * r ^ n / (1 - r) := fun t ht n =>
    dist_le_of_le_geometric_of_tendsto r (C * r) r1 (step hC ht) (tendsto_lim r1 hx t) n
  have lm : Tendsto (fun n : ℕ => C * r * r ^ n / (1 - r) + C * r ^ n + C * r * r ^ n / (1 - r)) atTop (𝓝 0) := by
    have p := tendsto_pow_atTop_nhds_zero_of_lt_one r0 r1
    have q := (p.const_mul (C * r)).div_const (1 - r)
    simpa using (q.add (p.const_mul C)).add q
  obtain ⟨n, hn⟩ := (lm.eventually (gt_mem_nhds hε)).exists
  filter_upwards [Iio_mem_nhds hN, Metric.ball_mem_nhds s (by positivity : (0 : ℝ) < 1 / 2 ^ n)] with t h1 h2
  calc dist (lim x t) (lim x s)
      ≤ dist (lim x t) (x (pt n (idx n t))) + dist (x (pt n (idx n t))) (x (pt n (idx n s))) +
          dist (x (pt n (idx n s))) (lim x s) := dist_triangle4 _ _ _ _
    _ ≤ _ := add_le_add (add_le_add (by rw [dist_comm]; exact near t h1 n) (adj hC hN h1 h2)) (near s hN n)
    _ < ε := hn

end Chain

/-! ### Fourth moments and almost sure bounds -/

/-- Fourth moment of the standard normal law. -/
noncomputable def m4 : ℝ≥0∞ := ∫⁻ z, ENNReal.ofReal (z ^ 4) ∂gaussianReal 0 1

theorem m4_ne_top : m4 ≠ ∞ := by
  have h : Integrable (fun z : ℝ => z ^ 4) (gaussianReal 0 1) := by
    have := (memLp_id_gaussianReal' (μ := 0) (v := 1) (4 : ℕ) (by simp)).integrable_norm_pow (by norm_num)
    refine this.congr (.of_forall fun z => ?_)
    simp only [id, Real.norm_eq_abs]
    exact Even.pow_abs (by decide) z
  exact h.lintegral_lt_top.ne

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}

theorem four (hX : IsPreBrownianReal X P) (s t : ℝ≥0) :
    ∫⁻ ω, ENNReal.ofReal ((X s ω - X t ω) ^ 4) ∂P = ENNReal.ofReal (dist s t ^ 2) * m4 := by
  have h := (hX.hasLaw_sub s t).lintegral_comp (f := fun y => ENNReal.ofReal (y ^ 4)) (by fun_prop)
  have g : gaussianReal 0 (nnDist s.val t.val) = (gaussianReal 0 1).map (√(dist s t) * ·) := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    ext
    exact (Real.sq_sqrt dist_nonneg).symm
  simp only [Pi.sub_apply] at h
  rw [h, g, lintegral_map (by fun_prop) (by fun_prop), m4, ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_congr fun z => ?_
  rw [← ENNReal.ofReal_mul (by positivity), mul_pow, show √(dist s t) ^ 4 = (√(dist s t) ^ 2) ^ 2 by ring,
    Real.sq_sqrt dist_nonneg]

theorem aemeasurable_four (hX : IsPreBrownianReal X P) (s t : ℝ≥0) :
    AEMeasurable (fun ω => ENNReal.ofReal ((X s ω - X t ω) ^ 4)) P :=
  (((hX.aemeasurable s).sub (hX.aemeasurable t)).pow_const 4).ennreal_ofReal

/-- Almost surely the increments between neighbouring dyadic points of level `n` are at most `C (9/10) ^ n` on every `[0, N]`. -/
theorem ae_small (hX : IsPreBrownianReal X P) : ∀ᵐ ω ∂P, Small (9 / 10) (X · ω) := by
  refine ae_all_iff.2 fun N => ?_
  let G : ℕ → ℕ → Ω → ℝ≥0∞ := fun n k ω =>
    ENNReal.ofReal ((10 / 9) ^ (4 * n)) * ENNReal.ofReal ((X (pt n (k + 1)) ω - X (pt n k) ω) ^ 4)
  have mG : ∀ n k, AEMeasurable (G n k) P := fun n k => (aemeasurable_four hX _ _).const_mul _
  have mF : ∀ n, AEMeasurable (fun ω => ∑ k ∈ Finset.range (N * 2 ^ n), G n k ω) P := fun n =>
    Finset.aemeasurable_fun_sum _ fun k _ => mG n k
  have iG : ∀ n k, ∫⁻ ω, G n k ω ∂P = ENNReal.ofReal ((10 / 9) ^ (4 * n) * (1 / 2 ^ n) ^ 2) * m4 := fun n k => by
    simp only [G]
    rw [lintegral_const_mul'' _ (aemeasurable_four hX _ _), four hX, dist_pt, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  have iF : ∀ n, ∫⁻ ω, ∑ k ∈ Finset.range (N * 2 ^ n), G n k ω ∂P =
      ENNReal.ofReal (((10 / 9) ^ 4 / 2) ^ n) * (N * m4) := fun n => by
    rw [lintegral_finsetSum' _ fun k _ => mG n k]
    simp only [iG, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have e : ((N * 2 ^ n : ℕ) : ℝ≥0∞) = N * ENNReal.ofReal (2 ^ n) := by
      rw [ENNReal.ofReal_pow (by norm_num)]; push_cast; simp
    have e2 : ((10 / 9 : ℝ) ^ 4 / 2) ^ n = 2 ^ n * ((10 / 9) ^ (4 * n) * (1 / 2 ^ n) ^ 2) := by
      rw [div_pow, ← pow_mul]; field_simp
    rw [e, e2, ENNReal.ofReal_mul (p := 2 ^ n) (by positivity)]
    ring
  have sF : ∫⁻ ω, ∑' n, ∑ k ∈ Finset.range (N * 2 ^ n), G n k ω ∂P ≠ ∞ := by
    rw [lintegral_tsum mF]
    simp only [iF]
    rw [ENNReal.tsum_mul_right]
    exact ENNReal.mul_ne_top (summable_geometric_of_lt_one (by norm_num) (by norm_num)).tsum_ofReal_ne_top
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top N) m4_ne_top)
  filter_upwards [ae_lt_top' (AEMeasurable.tsum mF) sF] with ω hω
  refine ⟨1 + (∑' n, ∑ k ∈ Finset.range (N * 2 ^ n), G n k ω).toReal, fun n k hk => ?_⟩
  have h1 : G n k ω ≤ ∑' n, ∑ k ∈ Finset.range (N * 2 ^ n), G n k ω :=
    (Finset.single_le_sum (f := fun k => G n k ω) (fun _ _ => zero_le) (Finset.mem_range.2 hk)).trans
      (ENNReal.le_tsum (f := fun n => ∑ k ∈ Finset.range (N * 2 ^ n), G n k ω) n)
  have S0 : 0 ≤ (∑' n, ∑ k ∈ Finset.range (N * 2 ^ n), G n k ω).toReal := ENNReal.toReal_nonneg
  simp only [G] at h1
  rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_iff_le_toReal hω.ne] at h1
  revert h1 S0
  generalize (∑' n, ∑ k ∈ Finset.range (N * 2 ^ n), G n k ω).toReal = S
  intro S0 h1
  refine (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) four_ne_zero).1 ?_
  rw [Even.pow_abs (by decide)]
  have h2 : S ≤ (1 + S) ^ 4 := by
    have := le_self_pow₀ (by linarith : 1 ≤ 1 + S) four_ne_zero
    linarith
  calc (X (pt n (k + 1)) ω - X (pt n k) ω) ^ 4
      = (9 / 10) ^ (4 * n) * ((10 / 9) ^ (4 * n) * (X (pt n (k + 1)) ω - X (pt n k) ω) ^ 4) := by
        rw [← mul_assoc, ← mul_pow]; norm_num
    _ ≤ (9 / 10) ^ (4 * n) * (1 + S) ^ 4 := by gcongr; exact h1.trans h2
    _ = ((1 + S) * (9 / 10) ^ n) ^ 4 := by rw [mul_pow, ← pow_mul, mul_comm n 4, mul_comm]

/-- For fixed `t` the values at the dyadic points below `t` converge to `X t` almost surely. -/
theorem ae_tendsto (hX : IsPreBrownianReal X P) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, Tendsto (fun n => X (pt n (idx n t)) ω) atTop (𝓝 (X t ω)) := by
  have m : ∀ n, AEMeasurable (fun ω => ENNReal.ofReal ((X (pt n (idx n t)) ω - X t ω) ^ 4)) P := fun n =>
    aemeasurable_four hX _ _
  have s : ∫⁻ ω, ∑' n, ENNReal.ofReal ((X (pt n (idx n t)) ω - X t ω) ^ 4) ∂P ≠ ∞ := by
    rw [lintegral_tsum m]
    simp only [four hX]
    rw [ENNReal.tsum_mul_right]
    refine ENNReal.mul_ne_top (ne_top_of_le_ne_top
      (summable_geometric_of_lt_one (r := 1 / 4) (by norm_num) (by norm_num)).tsum_ofReal_ne_top
      (ENNReal.tsum_le_tsum fun n => ENNReal.ofReal_le_ofReal ?_)) m4_ne_top
    calc dist (pt n (idx n t)) t ^ 2 ≤ (1 / 2 ^ n) ^ 2 := by gcongr; exact dist_idx n t
      _ = (1 / 4) ^ n := by rw [div_pow, div_pow, ← pow_mul, mul_comm n 2, pow_mul]; norm_num
  filter_upwards [ae_lt_top' (AEMeasurable.tsum m) s] with ω hω
  have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne)
  have h2 := ((Real.continuous_sqrt.comp Real.continuous_sqrt).tendsto 0).comp h
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [Function.comp_apply, Real.sqrt_zero] at h2
  refine h2.congr fun n => ?_
  simp only [Function.comp_apply]
  rw [ENNReal.toReal_ofReal (by positivity), pow_mul _ 2 2, Real.sqrt_sq (sq_nonneg _), Real.sqrt_sq_eq_abs, Real.dist_eq]

/-! ### The Brownian motion -/

/-- The limit along dyadic points of a pre-Brownian motion is a Brownian motion. -/
theorem isBrownian_lim (hX : IsPreBrownianReal X P) : IsBrownianReal (fun t ω => lim (X · ω) t) P where
  toIsPreBrownianReal := hX.congr fun t => by
    filter_upwards [ae_small hX, ae_tendsto hX t] with ω h1 h2
    exact tendsto_nhds_unique h2 (tendsto_lim (by norm_num) h1 t)
  cont := by
    filter_upwards [ae_small hX] with ω h using continuous_lim (by norm_num) (by norm_num) h

/-- A pre-Brownian motion with measurable coordinates has a modification that is a Brownian motion, has measurable coordinates,
and is continuous in `t` for every `ω`. -/
theorem exists_modification (hX : IsPreBrownianReal X P) (mX : ∀ t, Measurable (X t)) : ∃ B : ℝ≥0 → Ω → ℝ,
    IsBrownianReal B P ∧ (∀ t, B t =ᵐ[P] X t) ∧ (∀ ω, Continuous (B · ω)) ∧ ∀ t, Measurable (B t) := by
  classical
  let Z := toMeasurable P {ω | ¬ Small (9 / 10) (X · ω)}
  have mZ : MeasurableSet Z := measurableSet_toMeasurable _ _
  have Z0 : P Z = 0 := by rw [measure_toMeasurable]; exact ae_small hX
  have good : ∀ ω ∉ Z, Small (9 / 10) (X · ω) := fun ω h => by_contra fun h' => h (subset_toMeasurable _ _ h')
  let B : ℝ≥0 → Ω → ℝ := fun t => Zᶜ.indicator fun ω => lim (X · ω) t
  have cB : ∀ ω, Continuous (B · ω) := fun ω => by
    by_cases h : ω ∈ Z
    · simpa [B, h] using continuous_const
    · simpa [B, h] using continuous_lim (by norm_num) (by norm_num) (good ω h)
  have eB : ∀ t, B t =ᵐ[P] X t := fun t => by
    filter_upwards [ae_tendsto hX t, measure_eq_zero_iff_ae_notMem.1 Z0] with ω h1 h2
    have e : B t ω = lim (X · ω) t := Set.indicator_of_mem h2 _
    rw [e]; exact tendsto_nhds_unique (tendsto_lim (by norm_num) (good ω h2) t) h1
  refine ⟨B, ⟨hX.congr fun t => (eB t).symm, .of_forall cB⟩, eB, cB, fun t => ?_⟩
  refine measurable_of_tendsto_metrizable (f := fun n => Zᶜ.indicator (X (pt n (idx n t)))) (fun n => (mX _).indicator mZ.compl)
    (tendsto_pi_nhds.2 fun ω => ?_)
  by_cases h : ω ∈ Z
  · simp [B, h]
  · simpa [B, h] using tendsto_lim (by norm_num) (good ω h) t

/-- The law of the Brownian motion on the space of all functions, from the Kolmogorov extension theorem. -/
noncomputable def law : Measure (ℝ≥0 → ℝ) :=
  projectiveLimit BrownianReal.projectiveFamily BrownianReal.isProjectiveMeasureFamily_projectiveFamily

instance : IsProbabilityMeasure law := by unfold law; infer_instance

/-- The coordinate process has the finite-dimensional laws of the Brownian motion. -/
theorem isPreBrownian_coord : IsPreBrownianReal (fun t (x : ℝ≥0 → ℝ) => x t) law where
  hasLaw I := ⟨(Finset.measurable_restrict I).aemeasurable,
    isProjectiveLimit_projectiveLimit BrownianReal.isProjectiveMeasureFamily_projectiveFamily I⟩

/-- A real Brownian motion exists: `IsBrownianReal B P` holds for some process on some probability space. The space is
`ℝ≥0 → ℝ` with the measure `law`, and `B t` is the limit of the coordinates along the dyadic points below `t`. -/
theorem exists_brownian : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ),
    IsProbabilityMeasure P ∧ IsBrownianReal B P :=
  ⟨ℝ≥0 → ℝ, inferInstance, law, _, inferInstance, isBrownian_lim isPreBrownian_coord⟩

/-- A real Brownian motion exists whose coordinates are measurable and whose path is continuous for every `ω`. -/
theorem exists_brownian_continuous : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ),
    IsProbabilityMeasure P ∧ IsBrownianReal B P ∧ (∀ ω, Continuous (B · ω)) ∧ ∀ t, Measurable (B t) :=
  let ⟨B, h, _, c, m⟩ := exists_modification isPreBrownian_coord fun t => measurable_pi_apply t
  ⟨ℝ≥0 → ℝ, inferInstance, law, B, inferInstance, h, c, m⟩

end RTS.BrownianExists
