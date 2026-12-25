import RTS.Optimality.LowerBound.NoisyScoreFamily
import RTS.Cost.Subsampling.FiniteDataReading

/-!
# The second moment of the score of a run (paper: `thm:info`)

With `S` the sum of the terms `⟪ζ_k, u_k⟫` and `J` the information of the first `n` answers, the likelihood ratio of these answers is
`exp (ε S - ε² J / 2)`. Its logarithm has the derivative `S - ε J`, and
`E_ε (c + d (S - ε J))² = c² + d² E_ε J` for all numbers `c` and `d` (`Method.second`). The proof integrates out one answer at a time.
It needs no bound on the information.
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology Finset
open scoped RealInnerProductSpace ENNReal NNReal

namespace RTS.InfoOracle

open CostSequential CostOracle CostGaussian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- One answer. -/
theorem gauss_step (a d ε : ℝ) (y : E) :
    ∫⁻ z, ENNReal.ofReal ((a + d * (⟪z, y⟫ - ε * ‖y‖ ^ 2)) ^ 2) * ENNReal.ofReal (lik (ε • y) z) ∂stdGaussian E =
      ENNReal.ofReal (a ^ 2) + ENNReal.ofReal (d ^ 2) * ENNReal.ofReal (‖y‖ ^ 2) := by
  rw [← lik_shift (ε • y) (f := fun z : E => ENNReal.ofReal ((a + d * (⟪z, y⟫ - ε * ‖y‖ ^ 2)) ^ 2)) (by fun_prop)]
  have e : ∀ z : E, a + d * (⟪z + ε • y, y⟫ - ε * ‖y‖ ^ 2) = a - ⟪-d • y, z⟫ := fun z => by
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_comm]; ring
  simp only [e]
  rw [CostFinite.gauss_sq, norm_smul, mul_pow, norm_neg, norm_eq_abs, sq_abs, ENNReal.ofReal_add (sq_nonneg _) (by positivity),
    ENNReal.ofReal_mul (sq_nonneg _)]

namespace Method
variable (M : Method E) (O : Family E)

/-- A question depends on the earlier draws only. -/
theorem past_ask (ε : ℝ) (w : M.W) {k n : ℕ} (h : k ≤ n) : Measurable[past E n] fun ζ : ℕ → E => M.ask O ε k (w, ζ) := by
  have h1 : Measurable[past E n] fun ζ : ℕ → E => run M.rule (O.ans ε) 0 w ζ k :=
    measurable_run (a₀ := (0 : E)) O.measurable_ans M.mr (m := past E n) (θ := fun _ => ε) (w := fun _ => w) (ζ := id)
      measurable_const measurable_const k fun j hj => measurable_draw (lt_of_lt_of_le hj h)
  exact (M.mr k).comp (measurable_const.prodMk h1)

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem ratio_nonneg (ε : ℝ) (n : ℕ) (ω : M.W × (ℕ → E)) : 0 ≤ M.ratio O ε n ω := (exp_pos _).le

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem ratio_succ (ε : ℝ) (n : ℕ) (ω : M.W × (ℕ → E)) :
    M.ratio O ε (n + 1) ω = M.ratio O ε n ω * lik (ε • O.shift 1 (M.ask O 0 n ω)) (ω.2 n) := by
  have h : ‖ε • O.shift 1 (M.ask O 0 n ω)‖ ^ 2 = ε ^ 2 * O.gain (M.ask O 0 n ω) := by
    rw [norm_smul, mul_pow, O.norm_shift, norm_eq_abs, sq_abs]; ring
  unfold ratio score gained lik
  rw [sum_range_succ, sum_range_succ, ← exp_add, h, real_inner_smul_right]
  congr 1; ring

/-- The second moment of the score for a fixed start. -/
theorem second_start (ε c d : ℝ) (w : M.W) (n : ℕ) :
    ∫⁻ ζ, ENNReal.ofReal ((c + d * (M.score O n (w, ζ) - ε * M.gained O 0 n (w, ζ))) ^ 2) * ENNReal.ofReal (M.ratio O ε n (w, ζ))
        ∂draws (stdGaussian E) =
      ENNReal.ofReal (c ^ 2) + ENNReal.ofReal (d ^ 2) *
        ∫⁻ ζ, ENNReal.ofReal (M.gained O 0 n (w, ζ)) * ENNReal.ofReal (M.ratio O ε n (w, ζ)) ∂draws (stdGaussian E) := by
  induction n with
  | zero => simp [score, gained, ratio]
  | succ n ih =>
    obtain ⟨y, hy⟩ : ∃ y : (ℕ → E) → E, y = fun ζ => O.shift 1 (M.ask O 0 n (w, ζ)) := ⟨_, rfl⟩
    have my : Measurable[past E n] y := by
      rw [hy]
      exact O.measurable_shift.comp (measurable_const.prodMk (M.past_ask O 0 w le_rfl))
    have mS : Measurable[past E n] fun ζ : ℕ → E => M.score O n (w, ζ) := by
      refine Finset.measurable_fun_sum _ fun k hk => ?_
      have hk := mem_range.mp hk
      have a1 : Measurable[past E n] fun ζ : ℕ → E => O.shift 1 (M.ask O 0 k (w, ζ)) :=
        O.measurable_shift.comp (measurable_const.prodMk (M.past_ask O 0 w hk.le))
      exact (measurable_draw hk).inner a1
    have mJ : Measurable[past E n] fun ζ : ℕ → E => M.gained O 0 n (w, ζ) :=
      Finset.measurable_fun_sum _ fun k hk => O.measurable_gain.comp (M.past_ask O 0 w (mem_range.mp hk).le)
    have mX : Measurable[past E n] fun ζ : ℕ → E => ((M.score O n (w, ζ), M.gained O 0 n (w, ζ)), y ζ) := (mS.prodMk mJ).prodMk my
    have nS : ∀ ζ, M.score O (n + 1) (w, ζ) = M.score O n (w, ζ) + ⟪ζ n, y ζ⟫ := fun ζ => by
      rw [score, sum_range_succ, hy]; rfl
    have ny : ∀ ζ, ‖y ζ‖ ^ 2 = O.gain (M.ask O 0 n (w, ζ)) := fun ζ => by rw [hy, O.norm_shift]; ring
    have nJ : ∀ ζ, M.gained O 0 (n + 1) (w, ζ) = M.gained O 0 n (w, ζ) + ‖y ζ‖ ^ 2 := fun ζ => by
      rw [gained, sum_range_succ, ny]; rfl
    have nL : ∀ ζ, M.ratio O ε (n + 1) (w, ζ) = M.ratio O ε n (w, ζ) * lik (ε • y ζ) (ζ n) := fun ζ => by rw [ratio_succ, hy]
    have e0 : ∀ ζ, M.ratio O ε n (w, ζ) = exp (ε * M.score O n (w, ζ) - ε ^ 2 / 2 * M.gained O 0 n (w, ζ)) := fun ζ => rfl
    have ml : Measurable fun p : ((ℝ × ℝ) × E) × E => lik (ε • p.1.2) p.2 := by unfold lik; fun_prop
    -- the left side
    have k1 := next (ν := stdGaussian E) mX (f := fun p : ((ℝ × ℝ) × E) × E =>
      ENNReal.ofReal (((c + d * (p.1.1.1 - ε * p.1.1.2)) + d * (⟪p.2, p.1.2⟫ - ε * ‖p.1.2‖ ^ 2)) ^ 2) *
        (ENNReal.ofReal (exp (ε * p.1.1.1 - ε ^ 2 / 2 * p.1.1.2)) * ENNReal.ofReal (lik (ε • p.1.2) p.2))) (by fun_prop)
    have k2 := next (ν := stdGaussian E) mX (f := fun p : ((ℝ × ℝ) × E) × E =>
      ENNReal.ofReal (p.1.1.2 + ‖p.1.2‖ ^ 2) *
        (ENNReal.ofReal (exp (ε * p.1.1.1 - ε ^ 2 / 2 * p.1.1.2)) * ENNReal.ofReal (lik (ε • p.1.2) p.2))) (by fun_prop)
    have mm : ∀ {f : (ℕ → E) → ℝ}, Measurable[past E n] f → Measurable f := fun h => h.mono (past_le n) le_rfl
    have mL : Measurable fun ζ : ℕ → E => M.ratio O ε n (w, ζ) := by
      simp only [e0]; have := mm mS; have := mm mJ; fun_prop
    have mny : Measurable fun ζ : ℕ → E => ‖y ζ‖ ^ 2 := by have : Measurable y := my.mono (past_le n) le_rfl; fun_prop
    have l1 : ∀ ζ, ∫⁻ z, ENNReal.ofReal (((c + d * (M.score O n (w, ζ) - ε * M.gained O 0 n (w, ζ))) +
          d * (⟪z, y ζ⟫ - ε * ‖y ζ‖ ^ 2)) ^ 2) * (ENNReal.ofReal (M.ratio O ε n (w, ζ)) * ENNReal.ofReal (lik (ε • y ζ) z))
          ∂stdGaussian E =
        ENNReal.ofReal ((c + d * (M.score O n (w, ζ) - ε * M.gained O 0 n (w, ζ))) ^ 2) * ENNReal.ofReal (M.ratio O ε n (w, ζ)) +
          ENNReal.ofReal (d ^ 2) * (ENNReal.ofReal (‖y ζ‖ ^ 2) * ENNReal.ofReal (M.ratio O ε n (w, ζ))) := fun ζ => by
      have ml' := measurable_lik (ε • y ζ)
      calc _ = ∫⁻ z, ENNReal.ofReal (M.ratio O ε n (w, ζ)) * (ENNReal.ofReal (((c + d * (M.score O n (w, ζ) -
              ε * M.gained O 0 n (w, ζ))) + d * (⟪z, y ζ⟫ - ε * ‖y ζ‖ ^ 2)) ^ 2) * ENNReal.ofReal (lik (ε • y ζ) z)) ∂stdGaussian E :=
            lintegral_congr fun z => by ring
        _ = _ := by
            rw [lintegral_const_mul _ (by fun_prop), gauss_step]; ring
    have l2 : ∀ ζ, ∫⁻ z, ENNReal.ofReal (M.gained O 0 n (w, ζ) + ‖y ζ‖ ^ 2) *
          (ENNReal.ofReal (M.ratio O ε n (w, ζ)) * ENNReal.ofReal (lik (ε • y ζ) z)) ∂stdGaussian E =
        ENNReal.ofReal (M.gained O 0 n (w, ζ)) * ENNReal.ofReal (M.ratio O ε n (w, ζ)) +
          ENNReal.ofReal (‖y ζ‖ ^ 2) * ENNReal.ofReal (M.ratio O ε n (w, ζ)) := fun ζ => by
      have ml' := measurable_lik (ε • y ζ)
      calc _ = ∫⁻ z, ENNReal.ofReal (M.gained O 0 n (w, ζ) + ‖y ζ‖ ^ 2) * ENNReal.ofReal (M.ratio O ε n (w, ζ)) *
              ENNReal.ofReal (lik (ε • y ζ) z) ∂stdGaussian E := lintegral_congr fun z => by ring
        _ = _ := by
            rw [lintegral_const_mul _ (by fun_prop), lik_one, mul_one, ENNReal.ofReal_add (M.gained_nonneg O 0 n _) (sq_nonneg _),
              add_mul]
    have mJ' := mm mJ
    have mS' := mm mS
    calc _ = ∫⁻ ζ, ENNReal.ofReal (((c + d * (M.score O n (w, ζ) - ε * M.gained O 0 n (w, ζ))) +
            d * (⟪ζ n, y ζ⟫ - ε * ‖y ζ‖ ^ 2)) ^ 2) * (ENNReal.ofReal (M.ratio O ε n (w, ζ)) * ENNReal.ofReal (lik (ε • y ζ) (ζ n)))
            ∂draws (stdGaussian E) := by
          refine lintegral_congr fun ζ => ?_
          rw [nS, nJ, nL, ENNReal.ofReal_mul (M.ratio_nonneg O ε n _)]
          congr 3; ring
      _ = ∫⁻ ζ, (ENNReal.ofReal ((c + d * (M.score O n (w, ζ) - ε * M.gained O 0 n (w, ζ))) ^ 2) * ENNReal.ofReal (M.ratio O ε n (w, ζ)) +
          ENNReal.ofReal (d ^ 2) * (ENNReal.ofReal (‖y ζ‖ ^ 2) * ENNReal.ofReal (M.ratio O ε n (w, ζ)))) ∂draws (stdGaussian E) := by
          refine k1.trans (lintegral_congr fun ζ => ?_)
          exact l1 ζ
      _ = ENNReal.ofReal (c ^ 2) + ENNReal.ofReal (d ^ 2) *
          (∫⁻ ζ, ENNReal.ofReal (M.gained O 0 n (w, ζ)) * ENNReal.ofReal (M.ratio O ε n (w, ζ)) ∂draws (stdGaussian E) +
            ∫⁻ ζ, ENNReal.ofReal (‖y ζ‖ ^ 2) * ENNReal.ofReal (M.ratio O ε n (w, ζ)) ∂draws (stdGaussian E)) := by
          rw [lintegral_add_left (by fun_prop), ih, lintegral_const_mul _ (by fun_prop)]; ring
      _ = _ := by
          congr 2
          rw [← lintegral_add_left (by fun_prop)]
          refine Eq.trans ?_ (k2.symm.trans (lintegral_congr fun ζ => ?_))
          · exact lintegral_congr fun ζ => (l2 ζ).symm
          · rw [nJ, nL, ENNReal.ofReal_mul (M.ratio_nonneg O ε n _)]; rfl

/-- The information as a function of the start and of the answers. -/
noncomputable def info (n : ℕ) (x : M.W × (ℕ → E)) : ℝ :=
  ∑ k ∈ range n, O.gain (M.rule k (x.1, fun j => if j < k then x.2 j else 0))

theorem measurable_info (n : ℕ) : Measurable (M.info O n) := by
  refine Finset.measurable_fun_sum _ fun k _ => O.measurable_gain.comp ((M.mr k).comp (measurable_fst.prodMk ?_))
  refine measurable_pi_iff.mpr fun j => ?_
  split_ifs
  · fun_prop
  · exact measurable_const

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem gained_eq (ε : ℝ) (n : ℕ) (ω : M.W × (ℕ → E)) : M.gained O ε n ω = M.info O n (ω.1, M.hist O ε n ω) := by
  refine sum_congr rfl fun k hk => ?_
  have hk := mem_range.mp hk
  rw [ask, hist_eq, hist_eq]
  congr 4
  ext j
  by_cases h : j < k
  · simp [h, h.trans hk]
  · simp [h]

/-- The mean information of the first `n` answers at the parameter `ε`, computed from the run at zero. -/
theorem gained_law (ε : ℝ) (n : ℕ) : ∫⁻ ω, ENNReal.ofReal (M.gained O ε n ω) ∂M.P =
    ∫⁻ ω, ENNReal.ofReal (M.gained O 0 n ω) * ENNReal.ofReal (M.ratio O ε n ω) ∂M.P := by
  simp only [M.gained_eq O]
  exact M.law O ε n (F := fun x => ENNReal.ofReal (M.info O n x)) (M.measurable_info O n).ennreal_ofReal

theorem measurable_ratio (n : ℕ) : Measurable fun p : ℝ × (M.W × (ℕ → E)) => M.ratio O p.1 n p.2 := by
  have h1 := M.measurable_score O n
  have h2 : Measurable fun ω : M.W × (ℕ → E) => M.gained O 0 n ω :=
    (M.measurable_gained O n).comp (f := fun ω : M.W × (ℕ → E) => ((0 : ℝ), ω)) (by fun_prop)
  unfold ratio; fun_prop

/-- **The second moment of the score.** The derivative `S - ε J` of the logarithm of the likelihood ratio satisfies
`E_ε (c + d (S - ε J))² = c² + d² E_ε J`. -/
theorem second (ε c d : ℝ) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal ((c + d * (M.score O n ω - ε * M.gained O 0 n ω)) ^ 2) * ENNReal.ofReal (M.ratio O ε n ω) ∂M.P =
      ENNReal.ofReal (c ^ 2) + ENNReal.ofReal (d ^ 2) * ∫⁻ ω, ENNReal.ofReal (M.gained O ε n ω) ∂M.P := by
  have h1 := M.measurable_score O n
  have h2 : Measurable fun ω : M.W × (ℕ → E) => M.gained O 0 n ω :=
    (M.measurable_gained O n).comp (f := fun ω : M.W × (ℕ → E) => ((0 : ℝ), ω)) (by fun_prop)
  have h3 : Measurable fun ω : M.W × (ℕ → E) => M.ratio O ε n ω :=
    (M.measurable_ratio O n).comp (f := fun ω : M.W × (ℕ → E) => (ε, ω)) (by fun_prop)
  rw [M.gained_law O, P, lintegral_prod _ (by fun_prop), lintegral_prod _ (by fun_prop)]
  have m1 : Measurable fun w : M.W => ∫⁻ ζ, ENNReal.ofReal (M.gained O 0 n (w, ζ)) * ENNReal.ofReal (M.ratio O ε n (w, ζ))
      ∂draws (stdGaussian E) :=
    Measurable.lintegral_prod_right' (f := fun ω : M.W × (ℕ → E) => ENNReal.ofReal (M.gained O 0 n ω) *
      ENNReal.ofReal (M.ratio O ε n ω)) (by fun_prop)
  simp only [M.second_start O]
  rw [lintegral_add_left measurable_const, lintegral_const_mul _ m1]
  simp

/-- The likelihood ratio has mean one. -/
theorem ratio_one (ε : ℝ) (n : ℕ) : ∫⁻ ω, ENNReal.ofReal (M.ratio O ε n ω) ∂M.P = 1 := by
  have h := M.law O ε n (F := fun _ => 1) measurable_const
  simpa using h.symm

end Method

end RTS.InfoOracle
