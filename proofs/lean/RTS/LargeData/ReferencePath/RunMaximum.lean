import RTS.LargeData.ReferencePath.TwoRunMeans

/-!
# The largest value of a function along a run (paper: `thm:large-data`)

`BigIter` bounds the mean of a nonnegative function `G` after `n` steps if one step multiplies the mean by at most `1 + a` and adds a small amount. Under the same
assumptions this module bounds the probability that `G` reaches the level `t` in one of the first `n` steps, by the bound of the mean divided by `t`.

* `stop`: the chain that stops when `G` reaches the level `t`;
* `stop_run`: the stopped run is the run of the chain until `G` reaches the level, and then it stays at a point with `t ≤ G`;
* `maxi`: the probability to reach the level within `n` steps;
* `maxi_pair`: the same for a function of two runs that use the same start and the same random numbers;
* `markov`, `union`: Markov's inequality for one step, and the sum over the steps.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped ENNReal

namespace RTS.BigAlgoMax

open GrowRuns
open CostSequential (draws)

/-- Markov's inequality for an event on which the function `f` is at least `t`. -/
theorem markov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → ℝ} (mf : Measurable f) {t D : ℝ} (t0 : 0 < t)
    (hD : ∫⁻ o, ENNReal.ofReal (f o) ∂P ≤ ENNReal.ofReal D) {s : Set Ω} (hs : ∀ o ∈ s, t ≤ f o) : P s ≤ ENNReal.ofReal (D / t) := by
  calc P s ≤ P {o | ENNReal.ofReal t ≤ ENNReal.ofReal (f o)} := measure_mono fun o ho => ENNReal.ofReal_le_ofReal (hs o ho)
    _ ≤ (∫⁻ o, ENNReal.ofReal (f o) ∂P) / ENNReal.ofReal t :=
        meas_ge_le_lintegral_div mf.ennreal_ofReal.aemeasurable (by simpa using t0) ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal D / ENNReal.ofReal t := by gcongr
    _ = _ := (ENNReal.ofReal_div_of_pos t0).symm

/-- Markov's inequality in each of the steps `0, …, n`, and the sum of the probabilities. -/
theorem union {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : ℕ → Ω → ℝ} (mf : ∀ k, Measurable (f k)) {t D : ℝ} (t0 : 0 < t) {n : ℕ}
    (hD : ∀ k ≤ n, ∫⁻ o, ENNReal.ofReal (f k o) ∂P ≤ ENNReal.ofReal D) {s : ℕ → Set Ω} (hs : ∀ k, ∀ o ∈ s k, t ≤ f k o) :
    P {o | ∃ k ≤ n, o ∈ s k} ≤ ENNReal.ofReal ((n + 1) * (D / t)) := by
  have sub : {o | ∃ k ≤ n, o ∈ s k} ⊆ ⋃ k ∈ range (n + 1), s k := fun o ⟨k, hk, ho⟩ => by
    simp only [Set.mem_iUnion]; exact ⟨k, mem_range.mpr (by omega), ho⟩
  calc _ ≤ ∑ k ∈ range (n + 1), P (s k) := (measure_mono sub).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ _k ∈ range (n + 1), ENNReal.ofReal (D / t) := sum_le_sum fun k hk => markov (mf k) t0 (hD k (by have := mem_range.mp hk; omega)) (hs k)
    _ = _ := by
        rw [sum_const, card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_add, Nat.cast_one]

variable {S Z Z' W : Type*}

/-- The chain that stops when `G` reaches the level `t`. -/
noncomputable def stop (G : Z → ℝ) (t : ℝ) (F : Z → W → Z) (z : Z) (w : W) : Z := open Classical in if t ≤ G z then z else F z w

/-- Either `G` has stayed below the level `t` for `n` steps, and the stopped run is the run of the chain, or `G` is at least `t` at the stopped run. -/
theorem stop_run (G : Z → ℝ) (t : ℝ) (F : Z → W → Z) (z : Z) (u : ℕ → W) (n : ℕ) :
    (∀ k ≤ n, G (run F z u k) < t ∧ run (stop G t F) z u k = run F z u k) ∨ t ≤ G (run (stop G t F) z u n) := by
  induction n with
  | zero =>
    rcases lt_or_ge (G z) t with h | h
    · refine Or.inl fun k hk => ?_
      obtain rfl := Nat.le_zero.mp hk
      exact ⟨h, rfl⟩
    · exact Or.inr h
  | succ n ih =>
    rcases ih with h | h
    · obtain ⟨a, b⟩ := h n le_rfl
      have e : run (stop G t F) z u (n + 1) = run F z u (n + 1) := by simp only [run, b, stop, if_neg (not_le.mpr a)]
      rcases lt_or_ge (G (run F z u (n + 1))) t with c | c
      · refine Or.inl fun k hk => ?_
        rcases Nat.lt_or_ge k (n + 1) with l | l
        · exact h k (by omega)
        · obtain rfl : k = n + 1 := le_antisymm hk l
          exact ⟨c, e⟩
      · exact Or.inr (e ▸ c)
    · refine Or.inr ?_
      have e : run (stop G t F) z u (n + 1) = run (stop G t F) z u n := by
        change stop G t F (run (stop G t F) z u n) (u n) = _
        rw [stop, if_pos h]
      rw [e]; exact h

variable [MeasurableSpace S] [MeasurableSpace Z] [MeasurableSpace Z'] [MeasurableSpace W]

theorem stop_meas {F : Z → W → Z} (mF : Measurable fun q : Z × W => F q.1 q.2) {G : Z → ℝ} (mG : Measurable G) (t : ℝ) :
    Measurable fun q : Z × W => stop G t F q.1 q.2 := by
  classical
  exact Measurable.ite (measurableSet_le measurable_const (mG.comp measurable_fst)) measurable_fst mF

variable {ρ : Measure W} [IsProbabilityMeasure ρ]

/-- **The largest value along a run.** One step multiplies the mean of `G` by at most `1 + a` and adds at most `b R`, and the means of `R` along the run are at most `M`.
Then `G` reaches the level `t` within `n` steps with probability at most `exp (a n) (G₀ + n b M) / t`. -/
theorem maxi {F : Z → W → Z} (mF : Measurable fun q : Z × W => F q.1 q.2) {i : S → Z} (mi : Measurable i) {μ : Measure S} [SFinite μ]
    {G R : Z → ℝ} (mG : Measurable G) (mR : Measurable R) (G0 : ∀ z, 0 ≤ G z) (R0 : ∀ z, 0 ≤ R z) {a b G₀ M t : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b)
    (g0 : 0 ≤ G₀) (M0 : 0 ≤ M) (t0 : 0 < t) (dr : ∀ z, ∫⁻ w, ENNReal.ofReal (G (F z w)) ∂ρ ≤ ENNReal.ofReal ((1 + a) * G z + b * R z))
    (h0 : ∫⁻ s, ENNReal.ofReal (G (i s)) ∂μ ≤ ENNReal.ofReal G₀) (n : ℕ)
    (hR : ∀ j < n, ∫⁻ o, ENNReal.ofReal (R (run F (i o.1) o.2 j)) ∂μ.prod (draws ρ) ≤ ENNReal.ofReal M) :
    μ.prod (draws ρ) {o | ∃ k ≤ n, t ≤ G (run F (i o.1) o.2 k)} ≤ ENNReal.ofReal (exp (a * n) * (G₀ + n * b * M) / t) := by
  classical
  have ms := stop_meas mF mG t
  -- the additional term of the stopped chain vanishes after the stop
  obtain ⟨R', hR'⟩ : ∃ R' : Z → ℝ, R' = fun z => if t ≤ G z then 0 else R z := ⟨_, rfl⟩
  have mR' : Measurable R' := hR' ▸ Measurable.ite (measurableSet_le measurable_const mG) measurable_const mR
  have R'0 : ∀ z, 0 ≤ R' z := fun z => by rw [hR']; dsimp only; split_ifs; exacts [le_rfl, R0 z]
  have dr' : ∀ z, ∫⁻ w, ENNReal.ofReal (G (stop G t F z w)) ∂ρ ≤ ENNReal.ofReal ((1 + a) * G z + b * R' z) := fun z => by
    by_cases c : t ≤ G z
    · simp only [stop, if_pos c, hR', lintegral_const, measure_univ, mul_one, mul_zero, add_zero]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [mul_nonneg a0 (G0 z)])
    · simp only [stop, if_neg c, hR']; exact dr z
  have hR'' : ∀ j < n, ∫⁻ o, ENNReal.ofReal (R' (run (stop G t F) (i o.1) o.2 j)) ∂μ.prod (draws ρ) ≤ ENNReal.ofReal M := fun j hj => by
    refine le_trans (lintegral_mono fun o => ENNReal.ofReal_le_ofReal ?_) (hR j hj)
    rcases stop_run G t F (i o.1) o.2 j with h | h
    · obtain ⟨c, e⟩ := h j le_rfl
      rw [e, hR']; simp only [if_neg (not_le.mpr c), le_refl]
    · rw [hR']; simp only [if_pos h]; exact R0 _
  have main := BigIter.mean ms mi mG mR' G0 R'0 (by linarith : 0 ≤ 1 + a) b0 g0 M0 dr' h0 n hR''
  have e : ∀ j ≤ n, (1 + a) ^ j ≤ exp (a * n) := fun j hj => by
    calc (1 + a) ^ j ≤ (1 + a) ^ n := pow_le_pow_right₀ (by linarith) hj
      _ ≤ exp a ^ n := pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp a]) n
      _ = _ := by rw [← exp_nat_mul]; congr 1; ring
  have s : ∑ j ∈ range n, (1 + a) ^ j ≤ n * exp (a * n) := by
    calc _ ≤ ∑ _j ∈ range n, exp (a * n) := sum_le_sum fun j hj => e j (mem_range.mp hj).le
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
  have bd : (1 + a) ^ n * G₀ + b * M * ∑ j ∈ range n, (1 + a) ^ j ≤ exp (a * n) * (G₀ + n * b * M) := by
    calc _ ≤ exp (a * n) * G₀ + b * M * (n * exp (a * n)) := by have := e n le_rfl; gcongr
      _ = _ := by ring
  refine markov (mG.comp (BigIter.run_meas2 ms mi n)) t0 (main.trans (ENNReal.ofReal_le_ofReal bd)) fun o ho => ?_
  obtain ⟨k, hk, hit⟩ := ho
  rcases stop_run G t F (i o.1) o.2 n with h | h
  · exact absurd hit (not_le.mpr (h k hk).1)
  · exact h

/-- **The largest value of a function of two runs** with the same start and the same random numbers. -/
theorem maxi_pair {F F' : Z → W → Z} (mF : Measurable fun q : Z × W => F q.1 q.2) (mF' : Measurable fun q : Z × W => F' q.1 q.2) {μ : Measure Z} [SFinite μ]
    {G R : Z × Z → ℝ} (mG : Measurable G) (mR : Measurable R) (G0 : ∀ q, 0 ≤ G q) (R0 : ∀ q, 0 ≤ R q) {a b G₀ M t : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b)
    (g0 : 0 ≤ G₀) (M0 : 0 ≤ M) (t0 : 0 < t)
    (dr : ∀ z z', ∫⁻ w, ENNReal.ofReal (G (F z w, F' z' w)) ∂ρ ≤ ENNReal.ofReal ((1 + a) * G (z, z') + b * R (z, z')))
    (h0 : ∫⁻ z, ENNReal.ofReal (G (z, z)) ∂μ ≤ ENNReal.ofReal G₀) (n : ℕ)
    (hR : ∀ j < n, ∫⁻ o, ENNReal.ofReal (R (run F o.1 o.2 j, run F' o.1 o.2 j)) ∂μ.prod (draws ρ) ≤ ENNReal.ofReal M) :
    μ.prod (draws ρ) {o | ∃ k ≤ n, t ≤ G (run F o.1 o.2 k, run F' o.1 o.2 k)} ≤ ENNReal.ofReal (exp (a * n) * (G₀ + n * b * M) / t) := by
  have m : Measurable fun q : (Z × Z) × W => ((F q.1.1 q.2, F' q.1.2 q.2) : Z × Z) :=
    (mF.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk (mF'.comp (measurable_fst.snd.prodMk measurable_snd))
  have := maxi (ρ := ρ) (F := fun (q : Z × Z) w => (F q.1 w, F' q.2 w)) m (i := fun z : Z => (z, z)) (measurable_id.prodMk measurable_id) (μ := μ) mG mR G0 R0
    a0 b0 g0 M0 t0 (fun q => dr q.1 q.2) h0 n
  simp only [BigIter.run_pair] at this
  exact this hR

end RTS.BigAlgoMax
