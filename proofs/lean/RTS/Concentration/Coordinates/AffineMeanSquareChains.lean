import RTS.Concentration.Coordinates.KrylovBogoliubov
import RTS.Concentration.Coordinates.ChainsWithRecords
import RTS.Concentration.Coordinates.AnisotropicConcentration

/-!
# Chains on a finite-dimensional space that contract in mean square (paper: `ass:F`)

* `exists_stat_sq`: a chain whose components satisfy `E (x'_a)² ≤ b + c x_a²` with `c < 1` has a stationary law, and every
  stationary law has `E x_a² ≤ 2 b / (1 - c)`.
* `unique`: a chain that forgets its start has at most one stationary law.
-/

open MeasureTheory Measure Filter Topology
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace RTS.CoordAffine

open CoordProb CoordPath CoordWeak CoordExist CoordConcentration

section drift

variable {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω] {Φ : S × Ω → S} {N : Measure Ω} [IsProbabilityMeasure N]

theorem iter_drift (mΦ : Measurable Φ) {V : S → ℝ≥0∞} {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hc1 : c < 1)
    (dr : ∀ s, Op Φ N V s ≤ ENNReal.ofReal b + ENNReal.ofReal c * V s) (m : ℕ) :
    ∀ s, (Op Φ N)^[m] V s ≤ ENNReal.ofReal (b / (1 - c)) + ENNReal.ofReal (c ^ m) * V s := by
  have c1 : 0 < 1 - c := by linarith
  induction m with
  | zero => intro s; simp
  | succ m ih =>
    intro s
    rw [Function.iterate_succ_apply]
    refine (Op_iter_mono (fun s => dr s) m s).trans ?_
    rw [Op_iter_affine mΦ ENNReal.ofReal_ne_top]
    beta_reduce
    refine (add_le_add_right (mul_le_mul_right (ih s) _) _).trans (le_of_eq ?_)
    have e : b / (1 - c) = b + c * (b / (1 - c)) := by field_simp; ring
    conv_rhs => rw [e]
    rw [ENNReal.ofReal_add hb (by positivity), ENNReal.ofReal_mul hc, pow_succ', ENNReal.ofReal_mul hc]
    ring

theorem exists_half {c : ℝ} (hc : 0 ≤ c) (hc1 : c < 1) : ∃ m : ℕ, m ≠ 0 ∧ ENNReal.ofReal (c ^ m) ≤ 2⁻¹ := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2) hc1
  refine ⟨n + 1, Nat.succ_ne_zero n, ?_⟩
  have h : c ^ (n + 1) ≤ 1 / 2 := by
    rw [pow_succ]
    exact (mul_le_of_le_one_right (by positivity) hc1.le).trans hn.le
  refine (ENNReal.ofReal_le_ofReal h).trans (le_of_eq ?_)
  rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; simp

/-- A bound for every stationary law. -/
theorem stat_bound (mΦ : Measurable Φ) {μ : Measure S} [IsProbabilityMeasure μ] (hμ : Stat Φ N μ) {V : S → ℝ≥0∞}
    (mV : Measurable V)
    (Vf : ∀ s, V s ≠ ∞) {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hc1 : c < 1)
    (dr : ∀ s, Op Φ N V s ≤ ENNReal.ofReal b + ENNReal.ofReal c * V s) : ∫⁻ s, V s ∂μ ≤ 2 * ENNReal.ofReal (b / (1 - c)) := by
  obtain ⟨m, -, hm⟩ := exists_half hc hc1
  exact stat_moment mΦ hμ mV Vf ENNReal.ofReal_ne_top m fun s =>
    (iter_drift mΦ hb hc hc1 dr m s).trans (add_le_add_right (mul_le_mul_left hm _) _)

end drift

section pi

variable {k : ℕ} {Θ : Type*} [MeasurableSpace Θ] {G : (Fin k → ℝ) × Θ → Fin k → ℝ} {κ : Measure Θ} [IsProbabilityMeasure κ]
    {Λ : ℝ}

/-- **Existence of a stationary law** from second moments. -/
theorem exists_stat_sq (mG : Measurable G) (hG : ∀ z z' t, ‖G (z, t) - G (z', t)‖ ≤ Λ * ‖z - z'‖) {b c : ℝ} (hb : 0 ≤ b)
    (hc : 0 ≤ c)
    (hc1 : c < 1) (dr : ∀ (a : Fin k) x, ∫⁻ t, ENNReal.ofReal ((G (x, t) a) ^ 2) ∂κ ≤ ENNReal.ofReal b +
      ENNReal.ofReal c * ENNReal.ofReal ((x a) ^ 2)) :
    (∃ ν : Measure (Fin k → ℝ), IsProbabilityMeasure ν ∧ Stat G κ ν) ∧ ∀ ν : Measure (Fin k → ℝ), IsProbabilityMeasure ν →
      Stat G κ ν →
      ∀ a, ∫⁻ x, ENNReal.ofReal ((x a) ^ 2) ∂ν ≤ 2 * ENNReal.ofReal (b / (1 - c)) := by
  have mc : ∀ a : Fin k, Measurable fun x : Fin k → ℝ => ENNReal.ofReal ((x a) ^ 2) := fun a => by fun_prop
  refine ⟨?_, fun ν _ hν a => stat_bound mG hν (mc a) (fun _ => ENNReal.ofReal_ne_top) hb hc hc1 (dr a)⟩
  obtain ⟨V, hV⟩ : ∃ V : (Fin k → ℝ) → ℝ≥0∞, V = fun x => ∑ a, ENNReal.ofReal ((x a) ^ 2) := ⟨_, rfl⟩
  have mV : Measurable V := by rw [hV]; exact Finset.measurable_fun_sum _ fun a _ => mc a
  have dV : ∀ x, Op G κ V x ≤ ENNReal.ofReal (k * b) + ENNReal.ofReal c * V x := fun x => by
    have m1 : ∀ a ∈ (Finset.univ : Finset (Fin k)), Measurable fun t => ENNReal.ofReal ((G (x, t) a) ^ 2) := fun a _ =>
      (mc a).comp (mG.comp (by fun_prop))
    rw [Op, hV]
    beta_reduce
    rw [lintegral_finsetSum _ m1, Finset.mul_sum]
    refine (Finset.sum_le_sum fun a _ => dr a x).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_natCast]
  obtain ⟨m, hm, hm2⟩ := exists_half hc hc1
  have it := iter_drift mG (by positivity : 0 ≤ (k : ℝ) * b) hc hc1 dV
  have V0 : V 0 = 0 := by rw [hV]; simp
  refine exists_stat mG (fun x => .of_forall fun t => ?_) mV (fun n => ⟨Metric.closedBall 0 √n, isCompact_closedBall _ _,
    fun x hx => ?_⟩) hm
    (b := ENNReal.ofReal (k * b / (1 - c))) ENNReal.ofReal_ne_top
    (fun x => (it m x).trans (add_le_add_right (mul_le_mul_left hm2 _) _)) 0 fun j _ => ?_
  · have L : LipschitzWith (Real.toNNReal Λ) fun z => G (z, t) := LipschitzWith.of_dist_le' fun z z' => by
      rw [dist_eq_norm, dist_eq_norm]; exact hG z z' t
    exact L.continuous.continuousAt
  · rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro a
    have h1 : ENNReal.ofReal ((x a) ^ 2) ≤ V x := by
      rw [hV]; exact Finset.single_le_sum (f := fun a => ENNReal.ofReal ((x a) ^ 2)) (fun _ _ => zero_le) (Finset.mem_univ a)
    have h2 := h1.trans hx.le
    rw [ENNReal.ofReal_le_natCast] at h2
    rw [Real.norm_eq_abs]
    exact Real.abs_le_sqrt h2
  · refine ne_top_of_le_ne_top ?_ (it j 0)
    rw [V0, mul_zero, add_zero]; exact ENNReal.ofReal_ne_top

end pi

/-- **Uniqueness.** -/
theorem unique {F Θ : Type*} [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    [MeasurableSpace Θ]
    {G : F × Θ → F} {Λ : ℝ} {κ : Measure Θ} [IsProbabilityMeasure κ] (mG : Measurable G)
    (hG : ∀ z z' t, ‖G (z, t) - G (z', t)‖ ≤ Λ * ‖z - z'‖) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (forget : ∀ z z' t m, ‖run G z t m - run G z' t m‖ ≤ r m * ‖z - z'‖) {ν ν' : Measure F} [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ν'] (hν : Stat G κ ν) (hν' : Stat G κ ν') : ν = ν' := by
  have L := CoordWeak.limit (l := (atTop : Filter ℕ)) (Φ := fun _ => G) (N := fun _ => κ) (μ := fun _ => ν) (a := fun _ => id)
    (θ := fun _ => id) (Λ := Λ) (fun _ => mG) (fun _ => hν) mG hG (fun _ => measurable_id) (fun _ => measurable_id)
    (fun _ => Measure.map_id) (by simpa using CoordProb.small_zero) (fun ε hε => by
      obtain ⟨M, M0, hM⟩ := tight_one ν (X := fun z : F => z) measurable_norm hε
      exact ⟨M, M0, .of_forall fun _ => hM⟩) hr forget hν' 0
  have e := tendsto_nhds_unique tendsto_const_nhds L
  have m0 : ∀ (ν : Measure F) [IsProbabilityMeasure ν],
      ((fdd mG measurable_id κ ν 0 : ProbabilityMeasure (Fin 1 → F)) : Measure (Fin 1 → F)).map (fun x => x 0) = ν :=
        fun ν _ => by
    change ((ν.prod (seqL κ)).map (path G id 0)).map (fun x : Fin 1 → F => x 0) = ν
    rw [Measure.map_map (measurable_pi_apply 0) (measurable_path mG measurable_id 0)]
    have e : (fun x : Fin 1 → F => x 0) ∘ path G id 0 = Prod.fst := rfl
    rw [e, Measure.map_fst_prod, measure_univ, one_smul]
  rw [← m0 ν, ← m0 ν', e]

end RTS.CoordAffine
