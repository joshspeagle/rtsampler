import RTS.LargeData.DataSets.DataToComparison
import RTS.LargeData.ReferencePath.ChainsCloseAlongPath

/-!
# Algorithm 2 on a large data set stays close to the reference chain (paper: `thm:large-data`, part (i))

The data set satisfies `BigDefs.Data` in a ball around the mode. `BigDataCmp.cmp` replaces the gradients by the gradients at the projection onto a smaller ball, for which
the comparison holds everywhere. The run of the algorithm and the run with the projected gradients agree until a midpoint leaves the ball. By `BigAlgoCore` this happens within
`T N` steps only with a probability of the order `1 / N`, and otherwise the two chains stay close along the whole path.

* `path`: all positions up to the time `T N` at once, and each velocity, with the order `1 / N` of the probability, for `N ≥ N₀`;
* `main`: the same for every `N`, with one number `M`, as in the paper;
* `close`: the same for a given precision `ε`, also for the averages of the positions.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal

namespace RTS.BigAlgo

open GrowRuns BigDefs BigDataCmp BigPairStep
open ChainStep (mid)
open BatchVar (pr)
open CutSharp (pp)

universe u v

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {J : Type v} [Fintype J]

/-- **A run of Algorithm 2 on a large data set stays close to the reference chain along the whole path.** The reference chain has the Gaussian target `N(m, (N H)⁻¹)` and the errors of
the scores at the point `q₀`. Both chains use the same start, the same batches and the same refresh vectors. The batch size is fixed, the step is between `β₀ / N` and `β₁ / N`, and
the number of steps is at most `T N`. The numbers `M` and `N₀` are fixed before the data set. The positions are measured in units of the width `N ^ (-1/2)` of the posterior. -/
theorem path (hN : 2 ≤ Fintype.card J) {κ l ς r β₀ β₁ γ₁ T C₀ : ℝ} (β0 : 0 < β₀) : ∃ (M : ℝ) (N₀ : ℕ), 0 ≤ M ∧ 0 < N₀ ∧ ∀ {ι : Type u} [Fintype ι]
    [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))], N₀ ≤ Fintype.card ι → ∀ {g : ι → E → E} {m : E} {H : E →L[ℝ] E}, Data g m H κ l ς r →
    ∀ q₀, √(Fintype.card ι) * ‖q₀ - m‖ ≤ C₀ → ∀ (ν : Measure ((J → ι) × (J → ι))) [IsProbabilityMeasure ν], (∀ b, ν.real {b} = pp (pr (unif ι)) b) →
    ∀ h γ, β₀ ≤ Fintype.card ι * h → Fintype.card ι * h ≤ β₁ → 0 < γ → γ ≤ γ₁ → ∀ (μ : Measure (E × E)) [IsProbabilityMeasure μ],
    ∫⁻ z, ENNReal.ofReal ((√(Fintype.card ι) * ‖mid h z - m‖) ^ 4 + ‖z.2‖ ^ 4) ∂μ ≤ ENNReal.ofReal C₀ → ∀ ε, 0 < ε → ε ≤ 1 →
      (paths μ ν).real {o | ∃ k : ℕ, k ≤ T * Fintype.card ι ∧
        ε ≤ √(Fintype.card ι) * ‖(run (alg g h γ) o.1 o.2 k).1 - (run (ref g H m q₀ h γ) o.1 o.2 k).1‖} ≤ M / (Fintype.card ι * ε ^ 4) ∧
      ∀ k : ℕ, k ≤ T * Fintype.card ι →
        (paths μ ν).real {o | ε ≤ ‖(run (alg g h γ) o.1 o.2 k).2 - (run (ref g H m q₀ h γ) o.1 o.2 k).2‖} ≤ M / (Fintype.card ι * ε ^ 2) := by
  classical
  by_cases c : 1 ≤ κ ∧ 0 < ς ∧ 0 < r ∧ β₀ ≤ β₁ ∧ 0 < γ₁ ∧ 0 ≤ C₀
  swap
  · refine ⟨0, 1, le_rfl, one_pos, ?_⟩
    intro ι _ _ _ _ g m H D q₀ hq ν _ _ h γ h0 h1 γ0 γ1
    exact absurd ⟨D.κ1, D.ς0, D.r0, h0.trans h1, γ0.trans_le γ1, le_trans (by positivity) hq⟩ c
  obtain ⟨κ1, ς0, r0, β01, γ10, C00⟩ := c
  obtain ⟨C, α, ρ, α0, ρ0, N₁, N10, main⟩ := cmp.{u} (E := E) (l := l) hN κ1 ς0 r0 β0 β01 γ10 C00
  obtain ⟨M₁, M₁0, who⟩ := BigAlgoCore.whole.{max u v} (E := E) (C := C) (T := |T|) (C₀ := C₀) α0
  obtain ⟨M₂, M₂0, rad⟩ := BigAlgoCore.radius.{max u v} (E := E) (C := C) (T := |T|) (C₀ := C₀) α0
  obtain ⟨M₃, M₃0, rat⟩ := BigPath.rate.{max u v} (E := E) (C := C) (T := |T|) (C₀ := C₀) α0
  refine ⟨M₁ * C ^ 4 + M₁ + M₂ * (2 / ρ) ^ 4 + M₃, max N₁ ⌈(2 / ρ) ^ 2⌉₊, by positivity, N10.trans_le (le_max_left _ _), ?_⟩
  intro ι _ _ _ hc g m H dat q₀ hq ν _ hν h γ h0 h1 γ0 γ1 μ _ hμ ε ε0 ε1
  obtain ⟨hqρ, Q⟩ := main ((le_max_left _ _).trans hc) dat q₀ hq h γ h0 h1 γ0 γ1
  have n0 : 0 < Fintype.card ι := N10.trans_le ((le_max_left _ _).trans hc)
  have n1 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast n0
  have big : (2 / ρ) ^ 2 ≤ Fintype.card ι := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hc)
  have eF := alg_F1 (J := J) hN (near g m ρ) h γ
  have eR := ref_F0 (J := J) hN (near g m ρ) H m q₀ h γ
  have eR' : ref (J := J) (near g m ρ) H m q₀ h γ = ref g H m q₀ h γ := by
    have : ∀ i, err (near g m ρ) i q₀ = err g i q₀ := fun i => by rw [err_near, BigDataBall.proj_eq ρ0 hqρ]
    unfold ref; simp only [this]
  rw [eR'] at eR
  -- the unit of length
  obtain ⟨e, he⟩ : ∃ e, e = (√(Fintype.card ι : ℝ))⁻¹ := ⟨_, rfl⟩
  rw [← he] at Q
  have e2 : e ^ 2 = (Fintype.card ι : ℝ)⁻¹ := by rw [he, inv_pow, Real.sq_sqrt n1.le]
  have dv : ∀ x : ℝ, √(Fintype.card ι : ℝ) * x = x / e := fun x => by rw [he, div_inv_eq_mul, mul_comm]
  have e0 := Q.e0
  have eρ : e ≤ ρ / 2 := by
    have a : 2 / ρ ≤ √(Fintype.card ι : ℝ) := Real.le_sqrt_of_sq_le big
    rw [he, inv_le_comm₀ (Real.sqrt_pos.mpr n1) (by positivity), inv_div]; exact a
  simp only [dv] at hμ ⊢
  obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℕ, n₀ = ⌊|T| * Fintype.card ι⌋₊ := ⟨_, rfl⟩
  have nT : (n₀ : ℝ) * e ^ 2 ≤ |T| := by
    rw [e2, ← div_eq_mul_inv, div_le_iff₀ n1, hn₀]; exact Nat.floor_le (by positivity)
  have time : ∀ k : ℕ, (k : ℝ) ≤ T * Fintype.card ι → k ≤ n₀ := fun k hk => by
    rw [hn₀]; exact Nat.le_floor (hk.trans (by gcongr; exact le_abs_self T))
  -- the three bounds for the projected gradients
  have w1 := who Q ν hν μ hμ n₀ nT
  have w2 := rad Q ν hν μ hμ n₀ nT (ρ / 2) (by positivity)
  have w3 := fun k (hk : k ≤ n₀) => rat Q ν hν μ hμ k (le_trans (by gcongr) nT)
  have mF : Measurable fun q : (E × E) × (((J → ι) × (J → ι)) × E) => alg (near g m ρ) h γ q.1 q.2 := by rw [eF]; exact BigCorr.F1_meas Q
  have mR : Measurable fun q : (E × E) × (((J → ι) × (J → ι)) × E) => ref g H m q₀ h γ q.1 q.2 := by rw [eR]; exact BigCorr.F0_meas
  simp only [← eF, ← eR] at w1 w2 w3
  -- the runs with the gradients and with the projected gradients agree while the midpoints stay in the ball
  have agree : ∀ o : (E × E) × (ℕ → ((J → ι) × (J → ι)) × E),
      (∀ k ≤ n₀, dd h e (run (alg (near g m ρ) h γ) o.1 o.2 k, run (ref g H m q₀ h γ) o.1 o.2 k) < 1) →
      (∀ k ≤ n₀, ‖mid h (run (ref g H m q₀ h γ) o.1 o.2 k) - m‖ < ρ / 2) → ∀ k ≤ n₀, run (alg g h γ) o.1 o.2 k = run (alg (near g m ρ) h γ) o.1 o.2 k := fun o h1 h2 k hk => by
    refine run_same (F := alg g h γ) (F' := alg (near g m ρ) h γ) (bad := {z | ρ < ‖mid h z - m‖})
      (fun z hz w => move_congr (fun i => by simp only [near_eq ρ0 i (not_lt.mp hz)]) w) o.1 o.2 k fun j hj hb => ?_
    have hb' : ρ < ‖mid h (run (alg (near g m ρ) h γ) o.1 o.2 j) - m‖ := hb
    have a := h1 j (by omega)
    have b := h2 j (by omega)
    have t := norm_add_le (mid h (run (alg (near g m ρ) h γ) o.1 o.2 j) - mid h (run (ref g H m q₀ h γ) o.1 o.2 j)) (mid h (run (ref g H m q₀ h γ) o.1 o.2 j) - m)
    rw [sub_add_sub_cancel] at t
    rw [dd, div_lt_one e0] at a
    linarith
  have C1 := Q.C1
  have C0 : 0 < C := by linarith
  have rρ : (ρ / 2) ^ 4 = ((2 / ρ) ^ 4)⁻¹ := by rw [← inv_pow, inv_div]
  constructor
  · refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    refine (measure_mono (t := {o : (E × E) × (ℕ → ((J → ι) × (J → ι)) × E) | ∃ k ≤ n₀, ε / C ≤ dd h e (run (alg (near g m ρ) h γ) o.1 o.2 k, run (ref g H m q₀ h γ) o.1 o.2 k) +
        e * ‖(run (alg (near g m ρ) h γ) o.1 o.2 k).2‖ + e * ‖(run (ref g H m q₀ h γ) o.1 o.2 k).2‖} ∪
      {o | ∃ k ≤ n₀, ρ / 2 ≤ ‖mid h (run (ref g H m q₀ h γ) o.1 o.2 k) - m‖ ∨ ρ / 2 ≤ e * ‖(run (alg (near g m ρ) h γ) o.1 o.2 k).2‖ ∨
        ρ / 2 ≤ e * ‖(run (ref g H m q₀ h γ) o.1 o.2 k).2‖}) ?_).trans
      ((measure_union_le _ _).trans ((add_le_add (w1 (ε / C) (by positivity) ((div_le_one C0).mpr (by linarith))) w2).trans ?_))
    · rintro o ⟨k, hk, ho⟩
      by_contra no
      rw [Set.mem_union, not_or] at no
      obtain ⟨no1, no2⟩ := no
      have a : ∀ j ≤ n₀, dd h e (run (alg (near g m ρ) h γ) o.1 o.2 j, run (ref g H m q₀ h γ) o.1 o.2 j) + e * ‖(run (alg (near g m ρ) h γ) o.1 o.2 j).2‖ +
          e * ‖(run (ref g H m q₀ h γ) o.1 o.2 j).2‖ < ε / C := fun j hj => by by_contra x; exact no1 ⟨j, hj, not_lt.mp x⟩
      have b : ∀ j ≤ n₀, ‖mid h (run (ref g H m q₀ h γ) o.1 o.2 j) - m‖ < ρ / 2 := fun j hj => by by_contra x; exact no2 ⟨j, hj, Or.inl (not_lt.mp x)⟩
      have d1 : ε / C ≤ 1 := (div_le_one C0).mpr (by linarith)
      have s := agree o (fun j hj => by
        have := a j hj
        have p1 : 0 ≤ e * ‖(run (alg (near g m ρ) h γ) o.1 o.2 j).2‖ := by positivity
        have p2 : 0 ≤ e * ‖(run (ref g H m q₀ h γ) o.1 o.2 j).2‖ := by positivity
        linarith) b k (time k hk)
      rw [s] at ho
      have q := BigAlgoCore.pos_le e0 C1 Q.h0.le Q.hh (run (alg (near g m ρ) h γ) o.1 o.2 k) (run (ref g H m q₀ h γ) o.1 o.2 k)
      have q' := mul_lt_mul_of_pos_left (a k (time k hk)) C0
      rw [mul_div_cancel₀ _ C0.ne'] at q'
      linarith
    · rw [← ENNReal.ofReal_add (by positivity) (by positivity), rρ, e2]
      refine ENNReal.ofReal_le_ofReal ?_
      have k1 : ε ^ 4 ≤ 1 := pow_le_one₀ ε0.le ε1
      have k2 : M₂ * (2 / ρ) ^ 4 ≤ M₂ * (2 / ρ) ^ 4 / ε ^ 4 := le_div_self (by positivity) (by positivity) k1
      calc _ = (M₁ * C ^ 4 / ε ^ 4 + M₂ * (2 / ρ) ^ 4) / Fintype.card ι := by
            generalize (2 / ρ) ^ 4 = X
            field_simp
        _ ≤ (M₁ * C ^ 4 / ε ^ 4 + M₂ * (2 / ρ) ^ 4 / ε ^ 4) / Fintype.card ι := by gcongr
        _ = (M₁ * C ^ 4 + M₂ * (2 / ρ) ^ 4) / (Fintype.card ι * ε ^ 4) := by field_simp
        _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (by positivity)
  · intro k hk
    have hk' := time k hk
    have m1 := BigIter.run_meas2 mF measurable_id k
    have m2 := BigIter.run_meas2 mR measurable_id k
    have w4 := BigAlgoMax.markov (P := paths μ ν) (t := ε ^ 2) (D := M₃ * e ^ 2)
      (f := fun o => (‖mid h (run (alg (near g m ρ) h γ) o.1 o.2 k) - mid h (run (ref g H m q₀ h γ) o.1 o.2 k)‖ / e) ^ 2 +
        ‖(run (alg (near g m ρ) h γ) o.1 o.2 k).2 - (run (ref g H m q₀ h γ) o.1 o.2 k).2‖ ^ 2)
      (s := {o | ε ≤ ‖(run (alg (near g m ρ) h γ) o.1 o.2 k).2 - (run (ref g H m q₀ h γ) o.1 o.2 k).2‖})
      (by
        have mm : Measurable (mid h : E × E → E) := by unfold mid; fun_prop
        exact ((((mm.comp m1).sub (mm.comp m2)).norm.div_const e).pow_const 2).add ((m1.snd.sub m2.snd).norm.pow_const 2))
      (by positivity) (w3 k hk') (fun o ho => (pow_le_pow_left₀ ε0.le ho 2).trans (le_add_of_nonneg_left (sq_nonneg _)))
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    refine (measure_mono (t := ({o : (E × E) × (ℕ → ((J → ι) × (J → ι)) × E) | ∃ k ≤ n₀, 1 ≤ dd h e (run (alg (near g m ρ) h γ) o.1 o.2 k, run (ref g H m q₀ h γ) o.1 o.2 k) +
        e * ‖(run (alg (near g m ρ) h γ) o.1 o.2 k).2‖ + e * ‖(run (ref g H m q₀ h γ) o.1 o.2 k).2‖} ∪
      {o | ∃ k ≤ n₀, ρ / 2 ≤ ‖mid h (run (ref g H m q₀ h γ) o.1 o.2 k) - m‖ ∨ ρ / 2 ≤ e * ‖(run (alg (near g m ρ) h γ) o.1 o.2 k).2‖ ∨
        ρ / 2 ≤ e * ‖(run (ref g H m q₀ h γ) o.1 o.2 k).2‖}) ∪
      {o | ε ≤ ‖(run (alg (near g m ρ) h γ) o.1 o.2 k).2 - (run (ref g H m q₀ h γ) o.1 o.2 k).2‖}) ?_).trans
      ((measure_union_le _ _).trans ((add_le_add ((measure_union_le _ _).trans (add_le_add (w1 1 one_pos le_rfl) w2)) w4).trans ?_))
    · intro o ho
      by_contra no
      rw [Set.mem_union, Set.mem_union, not_or, not_or] at no
      obtain ⟨⟨no1, no2⟩, no3⟩ := no
      have s := agree o (fun j hj => by
        by_contra x
        have p1 : 0 ≤ e * ‖(run (alg (near g m ρ) h γ) o.1 o.2 j).2‖ := by positivity
        have p2 : 0 ≤ e * ‖(run (ref g H m q₀ h γ) o.1 o.2 j).2‖ := by positivity
        exact no1 ⟨j, hj, by linarith [not_lt.mp x]⟩) (fun j hj => by by_contra x; exact no2 ⟨j, hj, Or.inl (not_lt.mp x)⟩) k hk'
      have ho' : ε ≤ ‖(run (alg g h γ) o.1 o.2 k).2 - (run (ref g H m q₀ h γ) o.1 o.2 k).2‖ := ho
      rw [s] at ho'
      exact no3 ho'
    · rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity), rρ, e2]
      refine ENNReal.ofReal_le_ofReal ?_
      have k1 : ε ^ 2 ≤ 1 := pow_le_one₀ ε0.le ε1
      have k2 : M₁ + M₂ * (2 / ρ) ^ 4 ≤ (M₁ + M₂ * (2 / ρ) ^ 4) / ε ^ 2 := le_div_self (by positivity) (by positivity) k1
      calc _ = (M₁ + M₂ * (2 / ρ) ^ 4 + M₃ / ε ^ 2) / Fintype.card ι := by
            generalize (2 / ρ) ^ 4 = X
            field_simp
        _ ≤ ((M₁ + M₂ * (2 / ρ) ^ 4) / ε ^ 2 + M₃ / ε ^ 2) / Fintype.card ι := by gcongr
        _ = (M₁ + M₂ * (2 / ρ) ^ 4 + M₃) / (Fintype.card ι * ε ^ 2) := by field_simp
        _ ≤ _ := div_le_div_of_nonneg_right (by linarith [show 0 ≤ M₁ * C ^ 4 by positivity]) (by positivity)

/-- **Algorithm 2 on `N` data stays close to the reference chain for `T N` steps.** Part (i) of the theorem in the paper: one number `M` serves for all data sets of every size `N ≥ 1`
that satisfy the assumptions with the same constants. For small `N` the bound is larger than one. -/
theorem main (hN : 2 ≤ Fintype.card J) {κ l ς r β₀ β₁ γ₁ T C₀ : ℝ} (β0 : 0 < β₀) : ∃ M : ℝ, 0 ≤ M ∧ ∀ {ι : Type u} [Fintype ι]
    [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))], 0 < Fintype.card ι → ∀ {g : ι → E → E} {m : E} {H : E →L[ℝ] E}, Data g m H κ l ς r →
    ∀ q₀, √(Fintype.card ι) * ‖q₀ - m‖ ≤ C₀ → ∀ (ν : Measure ((J → ι) × (J → ι))) [IsProbabilityMeasure ν], (∀ b, ν.real {b} = pp (pr (unif ι)) b) →
    ∀ h γ, β₀ ≤ Fintype.card ι * h → Fintype.card ι * h ≤ β₁ → 0 < γ → γ ≤ γ₁ → ∀ (μ : Measure (E × E)) [IsProbabilityMeasure μ],
    ∫⁻ z, ENNReal.ofReal ((√(Fintype.card ι) * ‖mid h z - m‖) ^ 4 + ‖z.2‖ ^ 4) ∂μ ≤ ENNReal.ofReal C₀ → ∀ ε, 0 < ε → ε ≤ 1 →
      (paths μ ν).real {o | ∃ k : ℕ, k ≤ T * Fintype.card ι ∧
        ε ≤ √(Fintype.card ι) * ‖(run (alg g h γ) o.1 o.2 k).1 - (run (ref g H m q₀ h γ) o.1 o.2 k).1‖} ≤ M / (Fintype.card ι * ε ^ 4) ∧
      ∀ k : ℕ, k ≤ T * Fintype.card ι →
        (paths μ ν).real {o | ε ≤ ‖(run (alg g h γ) o.1 o.2 k).2 - (run (ref g H m q₀ h γ) o.1 o.2 k).2‖} ≤ M / (Fintype.card ι * ε ^ 2) := by
  obtain ⟨M, N₀, M0, N₀0, h⟩ := path.{u} (E := E) (J := J) (κ := κ) (l := l) (ς := ς) (r := r) (β₁ := β₁) (γ₁ := γ₁) (T := T) (C₀ := C₀) hN β0
  refine ⟨M + N₀, by positivity, ?_⟩
  intro ι _ _ _ n0 g m H dat q₀ hq ν _ hν h' γ h0 h1 γ0 γ1 μ _ hμ ε ε0 ε1
  have n1 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast n0
  have N0 : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg _
  rcases le_or_gt N₀ (Fintype.card ι) with big | small
  · obtain ⟨a, b⟩ := h big dat q₀ hq ν hν h' γ h0 h1 γ0 γ1 μ hμ ε ε0 ε1
    exact ⟨a.trans (by gcongr; linarith), fun k hk => (b k hk).trans (by gcongr; linarith)⟩
  · have s : (Fintype.card ι : ℝ) ≤ N₀ := by exact_mod_cast small.le
    have p : ∀ j : ℕ, 1 ≤ (M + N₀) / (Fintype.card ι * ε ^ j) := fun j => by
      rw [one_le_div (by positivity)]
      calc (Fintype.card ι : ℝ) * ε ^ j ≤ Fintype.card ι * 1 := by gcongr; exact pow_le_one₀ ε0.le ε1
        _ ≤ _ := by linarith
    exact ⟨measureReal_le_one.trans (p 4), fun k _ => measureReal_le_one.trans (p 2)⟩

/-- **The same for a given precision `ε`**, and for the averages of the positions. The number `N₀` depends on `ε`, on `T` and on the constants in the assumptions, and not on the
data set. -/
theorem close (hN : 2 ≤ Fintype.card J) {κ l ς r β₀ β₁ γ₁ T C₀ ε : ℝ} (β0 : 0 < β₀) (ε0 : 0 < ε) : ∃ N₀ : ℕ, ∀ {ι : Type u} [Fintype ι]
    [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))], N₀ ≤ Fintype.card ι → ∀ {g : ι → E → E} {m : E} {H : E →L[ℝ] E}, Data g m H κ l ς r →
    ∀ q₀, √(Fintype.card ι) * ‖q₀ - m‖ ≤ C₀ → ∀ (ν : Measure ((J → ι) × (J → ι))) [IsProbabilityMeasure ν], (∀ b, ν.real {b} = pp (pr (unif ι)) b) →
    ∀ h γ, β₀ ≤ Fintype.card ι * h → Fintype.card ι * h ≤ β₁ → 0 < γ → γ ≤ γ₁ → ∀ (μ : Measure (E × E)) [IsProbabilityMeasure μ],
    ∫⁻ z, ENNReal.ofReal ((√(Fintype.card ι) * ‖mid h z - m‖) ^ 4 + ‖z.2‖ ^ 4) ∂μ ≤ ENNReal.ofReal C₀ → ∀ k : ℕ, k ≤ T * Fintype.card ι →
      (paths μ ν).real {o | ε ≤ √(Fintype.card ι) * ‖(run (alg g h γ) o.1 o.2 k).1 - (run (ref g H m q₀ h γ) o.1 o.2 k).1‖} ≤ ε ∧
      (paths μ ν).real {o | ε ≤ ‖(run (alg g h γ) o.1 o.2 k).2 - (run (ref g H m q₀ h γ) o.1 o.2 k).2‖} ≤ ε ∧
      (paths μ ν).real {o | ε ≤ √(Fintype.card ι) *
        ‖(k : ℝ)⁻¹ • ∑ j ∈ range k, ((run (alg g h γ) o.1 o.2 (j + 1)).1 - (run (ref g H m q₀ h γ) o.1 o.2 (j + 1)).1)‖} ≤ ε := by
  obtain ⟨M, N₀, M0, N₀0, main⟩ := path.{u} (E := E) (J := J) (κ := κ) (l := l) (ς := ς) (r := r) (β₁ := β₁) (γ₁ := γ₁) (T := T) (C₀ := C₀) hN β0
  obtain ⟨η, hη⟩ : ∃ η, η = min ε 1 := ⟨_, rfl⟩
  have η0 : 0 < η := by rw [hη]; positivity
  have η1 : η ≤ 1 := hη ▸ min_le_right _ _
  have ηε : η ≤ ε := hη ▸ min_le_left _ _
  refine ⟨max N₀ ⌈M / (ε * η ^ 4)⌉₊, ?_⟩
  intro ι _ _ _ hc g m H dat q₀ hq ν _ hν h γ h0 h1 γ0 γ1 μ _ hμ k hk
  obtain ⟨p1, p2⟩ := main ((le_max_left _ _).trans hc) dat q₀ hq ν hν h γ h0 h1 γ0 γ1 μ hμ η η0 η1
  have n0 : 0 < Fintype.card ι := N₀0.trans_le ((le_max_left _ _).trans hc)
  have n1 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast n0
  have big : M / (ε * η ^ 4) ≤ Fintype.card ι := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hc)
  rw [div_le_iff₀ (by positivity)] at big
  have s1 : M / (Fintype.card ι * η ^ 4) ≤ ε := by rw [div_le_iff₀ (by positivity)]; linarith
  have s2 : M / (Fintype.card ι * η ^ 2) ≤ ε := by
    refine le_trans (div_le_div_of_nonneg_left M0 (by positivity) ?_) s1
    gcongr ?_ * ?_
    exact pow_le_pow_of_le_one η0.le η1 (by norm_num)
  refine ⟨le_trans (measureReal_mono fun o ho => ?_) (p1.trans s1), le_trans (measureReal_mono fun o ho => ?_) ((p2 k hk).trans s2),
    le_trans (measureReal_mono fun o ho => ?_) (p1.trans s1)⟩
  · exact ⟨k, hk, ηε.trans ho⟩
  · exact ηε.trans ho
  -- an average is at most the largest distance
  have ho' : ε ≤ √(Fintype.card ι) * ‖(k : ℝ)⁻¹ • ∑ j ∈ range k, ((run (alg g h γ) o.1 o.2 (j + 1)).1 - (run (ref g H m q₀ h γ) o.1 o.2 (j + 1)).1)‖ := ho
  by_contra no
  have a : ∀ j ∈ range k, √(Fintype.card ι) * ‖(run (alg g h γ) o.1 o.2 (j + 1)).1 - (run (ref g H m q₀ h γ) o.1 o.2 (j + 1)).1‖ < η := fun j hj => by
    by_contra x
    refine no ⟨j + 1, le_trans ?_ hk, not_lt.mp x⟩
    exact_mod_cast mem_range.mp hj
  rcases Nat.eq_zero_or_pos k with k0 | k0
  · subst k0
    simp only [range_zero, sum_empty, smul_zero, norm_zero, mul_zero] at ho'
    linarith
  have k1 : (0 : ℝ) < k := by exact_mod_cast k0
  have b := sum_lt_sum_of_nonempty (nonempty_range_iff.mpr k0.ne') a
  rw [sum_const, card_range, nsmul_eq_mul, ← mul_sum] at b
  have d := norm_sum_le (range k) fun j => (run (alg g h γ) o.1 o.2 (j + 1)).1 - (run (ref g H m q₀ h γ) o.1 o.2 (j + 1)).1
  rw [norm_smul, norm_inv, norm_natCast, ← mul_assoc, mul_comm _ (k : ℝ)⁻¹, mul_assoc] at ho'
  have f := (mul_le_mul_of_nonneg_left d (Real.sqrt_nonneg (Fintype.card ι))).trans_lt b
  have f' := mul_lt_mul_of_pos_left f (inv_pos.mpr k1)
  rw [inv_mul_cancel_left₀ k1.ne'] at f'
  linarith

end RTS.BigAlgo
