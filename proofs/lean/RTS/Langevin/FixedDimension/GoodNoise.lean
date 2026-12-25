import RTS.Langevin.FixedDimension.ShiftedNoisePath
import RTS.Langevin.FixedDimension.TwoParameterControls
import RTS.Bias.AveragedStep.NoisyKickMeanContinued
/-!
# The good noise (part of `res:finiteD`(i))

With probability at least `1/2` the noise satisfies `Σ_{i<N} |ω i|² ≤ 4 N D` and `|Σ_{i<k} ω i · n| ≤ 2 √N` for all `k ≤ N`
(`good_half`). The second bound is a maximal inequality, proved with a walk that stops when it leaves `[-2 √N, 2 √N]`. On this
event the density of the control shift has a lower bound that depends only on the size of the control divided by `θ` (`dens_low`).
-/
open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal

namespace RTS.FinDGood
open Sampler AvgKick AvgMean ShiftedNoise FinDCtrl FinDShift

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The sums of the noise along `n`. -/
noncomputable def Wk (n : Dir E) (k : ℕ) (ω : ℕ → E) : ℝ := ∑ i ∈ range k, ⟪ω i, (n : E)⟫
/-- The good noise. -/
def Good (n : Dir E) (N : ℕ) : Set (ℕ → E) :=
  {ω | ∑ i ∈ range N, ‖ω i‖ ^ 2 ≤ 4 * (N * Module.finrank ℝ E) ∧ ∀ k ≤ N, |Wk n k ω| ≤ 2 * √N}

/-- One step of the walk that stops outside `[-l, l]`. -/
noncomputable def sg (n : Dir E) (l : ℝ) (p : ℝ × E) : ℝ := p.1 + if |p.1| ≤ l then ⟪p.2, (n : E)⟫ else 0
/-- The stopped walk. -/
noncomputable def Zs (n : Dir E) (l : ℝ) : ℕ → (ℕ → E) → ℝ
  | 0, _ => 0
  | k + 1, ω => sg n l (Zs n l k ω, ω k)

variable {n : Dir E}

theorem measurable_sg (l : ℝ) : Measurable (sg n l) := by
  have h1 : MeasurableSet {p : ℝ × E | |p.1| ≤ l} := measurableSet_le (measurable_fst.norm) measurable_const
  have h2 : Measurable fun p : ℝ × E => ⟪p.2, (n : E)⟫ := measurable_snd.inner_const
  exact measurable_fst.add (h2.ite h1 measurable_const)

theorem past_Zs (l : ℝ) (k : ℕ) : Measurable[past E k] (Zs n l k) := by
  induction k with
  | zero => exact @measurable_const _ _ _ (past E 0) _
  | succ k ih =>
    have h1 := (ih.mono (past_mono k.le_succ) le_rfl).prodMk (measurable_noise (E := E) (Nat.lt_succ_self k))
    have h2 := (measurable_sg (n := n) l).comp h1
    exact h2

theorem mean_one (a : E) : HasMean (fun ζ : E => ⟪a, ζ⟫) 0 := by
  have i : Integrable (fun ζ : E => ⟪a, ζ⟫) (stdGaussian E) :=
    AvgGauss.integrable_poly (by fun_prop) (B := ‖a‖) (k := 1) fun ζ => by
      have := abs_real_inner_le_norm a ζ
      nlinarith [norm_nonneg ζ, norm_nonneg a]
  refine ⟨i, ?_⟩
  have h := AvgGauss.integral_neg fun ζ : E => ⟪a, ζ⟫
  simp only [inner_neg_right, MeasureTheory.integral_neg] at h
  linarith

theorem mean_sg (l z : ℝ) : ∫⁻ ζ, ENNReal.ofReal (sg n l (z, ζ) ^ 2) ∂stdGaussian E ≤ ENNReal.ofReal (z ^ 2) + 1 := by
  by_cases hz : |z| ≤ l
  · have m : HasMean (fun ζ : E => sg n l (z, ζ) ^ 2) (z ^ 2 + 1) := by
      have h1 : HasMean (fun _ : E => z ^ 2) (z ^ 2) := ⟨integrable_const _, by simp⟩
      have h2 := (mean_one (n : E)).mul (2 * z)
      have h3 := m_pair (n : E) (n : E)
      refine ((h1.add h2).add h3).congr (fun ζ => ?_) ?_
      · simp only [sg, if_pos hz]; rw [real_inner_comm (n : E) ζ]; ring
      · rw [real_inner_self_eq_norm_sq, norm_dir]; ring
    rw [← ofReal_integral_eq_lintegral_ofReal m.int (.of_forall fun _ => sq_nonneg _), m.eq,
        ENNReal.ofReal_add (sq_nonneg z) zero_le_one,
      ENNReal.ofReal_one]
  · simp only [sg, if_neg hz, add_zero, lintegral_const, measure_univ, mul_one]
    exact le_self_add

theorem second (l : ℝ) (k : ℕ) : ∫⁻ ω, ENNReal.ofReal (Zs n l k ω ^ 2) ∂PN E ≤ k := by
  induction k with
  | zero => simp [Zs]
  | succ k ih =>
    have mf : Measurable fun p : ℝ × E => ENNReal.ofReal (sg n l p ^ 2) := ((measurable_sg l).pow_const 2).ennreal_ofReal
    have key := lintegral_next (past_Zs (n := n) l k) mf
    have e : ∀ ω : ℕ → E, ENNReal.ofReal (Zs n l (k + 1) ω ^ 2) = ENNReal.ofReal (sg n l (Zs n l k ω, ω k) ^ 2) := fun _ => rfl
    simp only [e]
    rw [key]
    calc _ ≤ ∫⁻ ω, (ENNReal.ofReal (Zs n l k ω ^ 2) + 1) ∂PN E := lintegral_mono fun ω => mean_sg l _
      _ = ∫⁻ ω, ENNReal.ofReal (Zs n l k ω ^ 2) ∂PN E + 1 := by rw [lintegral_add_right _ measurable_const]; simp
      _ ≤ _ := by push_cast; gcongr

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- As long as the stopped walk is inside, it is the walk. -/
theorem stopped (l : ℝ) (ω : ℕ → E) (l0 : 0 ≤ l) (k : ℕ) : ((∀ j ≤ k, |Wk n j ω| ≤ l) ∧ Zs n l k ω = Wk n k ω) ∨
    l < |Zs n l k ω| := by
  induction k with
  | zero => left; refine ⟨fun j hj => ?_, by simp [Zs, Wk]⟩; rw [Nat.le_zero.mp hj]; simpa [Wk] using l0
  | succ k ih =>
    have e : Zs n l (k + 1) ω = sg n l (Zs n l k ω, ω k) := rfl
    rcases ih with ⟨h1, h2⟩ | h
    · have e2 : Zs n l (k + 1) ω = Wk n (k + 1) ω := by
        rw [e, sg, h2]; simp only [if_pos (h1 k le_rfl)]; rw [Wk, Wk, sum_range_succ]
      by_cases hc : |Wk n (k + 1) ω| ≤ l
      · left
        refine ⟨fun j hj => ?_, e2⟩
        rcases Nat.of_le_succ hj with h | h
        · exact h1 j h
        · rw [h]; exact hc
      · right; rw [e2]; exact not_le.mp hc
    · right
      rw [e, sg]; simp only [if_neg (not_le.mpr h), add_zero]; exact h

theorem measurable_Wk (k : ℕ) : Measurable (Wk n k : (ℕ → E) → ℝ) :=
  Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).inner_const

theorem measurableSet_Good (N : ℕ) : MeasurableSet (Good n N : Set (ℕ → E)) := by
  have h1 : MeasurableSet {ω : ℕ → E | ∑ i ∈ range N, ‖ω i‖ ^ 2 ≤ 4 * (N * Module.finrank ℝ E)} :=
    measurableSet_le (Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).norm.pow_const 2) measurable_const
  have h2 : MeasurableSet {ω : ℕ → E | ∀ k ≤ N, |Wk n k ω| ≤ 2 * √N} := by
    have : {ω : ℕ → E | ∀ k ≤ N, |Wk n k ω| ≤ 2 * √N} = ⋂ k, ⋂ (_ : k ≤ N), {ω | |Wk n k ω| ≤ 2 * √N} := by ext; simp
    rw [this]
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => measurableSet_le (measurable_Wk k).norm measurable_const
  exact h1.inter h2

theorem sum_sq (N : ℕ) : ∫⁻ ω, ENNReal.ofReal (∑ i ∈ range N, ‖ω i‖ ^ 2) ∂PN E = ENNReal.ofReal (N * Module.finrank ℝ E) := by
  have m : ∀ i : ℕ, Measurable fun ω : ℕ → E => ENNReal.ofReal (‖ω i‖ ^ 2) := fun i =>
      ((measurable_pi_apply i).norm.pow_const 2).ennreal_ofReal
  have one : ∀ i : ℕ, ∫⁻ ω, ENNReal.ofReal (‖ω i‖ ^ 2) ∂PN E = ENNReal.ofReal (Module.finrank ℝ E) := fun i => by
    have h1 : (PN E).map (fun ω => ω i) = stdGaussian E := infinitePi_map_eval (fun _ : ℕ => stdGaussian E) i
    have h2 : Measurable fun ζ : E => ENNReal.ofReal (‖ζ‖ ^ 2) := (measurable_norm.pow_const 2).ennreal_ofReal
    have h3 := lintegral_map (μ := PN E) h2 (measurable_pi_apply i)
    rw [h1] at h3
    rw [← h3, ← ofReal_integral_eq_lintegral_ofReal m_norm.int (.of_forall fun _ => sq_nonneg _), m_norm.eq]
  simp only [ENNReal.ofReal_sum_of_nonneg fun (i : ℕ) _ => sq_nonneg ‖_‖]
  rw [lintegral_finsetSum _ fun i _ => m i]
  simp only [one, sum_const, card_range, nsmul_eq_mul]
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  simp only [ENNReal.ofReal_natCast]

/-- **The good noise has probability at least one half.** -/
theorem good_half {N : ℕ} (hN : 0 < N) (hE : 0 < Module.finrank ℝ E) : 1 / 2 ≤ PN E (Good n N) := by
  have Nr : (0 : ℝ) < N := by positivity
  have Dr : (0 : ℝ) < Module.finrank ℝ E := by positivity
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = N * Module.finrank ℝ E := ⟨_, rfl⟩
  have V0 : 0 < V := by rw [hV]; positivity
  have mk : ∀ (f : (ℕ → E) → ℝ) (a : ℝ), Measurable f → 0 < a → ∫⁻ ω, ENNReal.ofReal (f ω) ∂PN E ≤ ENNReal.ofReal a →
      PN E {ω | 4 * a < f ω} ≤ ENNReal.ofReal (1 / 4) := fun f a mf a0 hf => by
    have h1 := mul_meas_ge_le_lintegral (μ := PN E) mf.ennreal_ofReal (ENNReal.ofReal (4 * a))
    have h2 : PN E {ω | 4 * a < f ω} ≤ PN E {ω | ENNReal.ofReal (4 * a) ≤ ENNReal.ofReal (f ω)} :=
      measure_mono fun ω hω => ENNReal.ofReal_le_ofReal (le_of_lt hω)
    have h3 : ENNReal.ofReal (4 * a) * PN E {ω | 4 * a < f ω} ≤ ENNReal.ofReal (4 * a) * ENNReal.ofReal (1 / 4) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine (mul_le_mul_right h2 _).trans (h1.trans (hf.trans (le_of_eq ?_)))
      congr 1; ring
    exact (ENNReal.mul_le_mul_iff_right (by simpa using a0) ENNReal.ofReal_ne_top).mp h3
  have b1 := mk (fun ω => ∑ i ∈ range N, ‖ω i‖ ^ 2) V (Finset.measurable_sum _ fun i _ =>
      (measurable_pi_apply i).norm.pow_const 2) V0
    (by rw [sum_sq, ← hV])
  have b2 := mk (fun ω => Zs n (2 * √N) N ω ^ 2) N (((past_Zs (2 * √N) N).mono (past_le N) le_rfl).pow_const 2) Nr
    (by rw [ENNReal.ofReal_natCast]; exact second (2 * √N) N)
  have cov : (Good n N : Set (ℕ → E))ᶜ ⊆ {ω | 4 * V < ∑ i ∈ range N, ‖ω i‖ ^ 2} ∪ {ω | 4 * (N : ℝ) < Zs n (2 * √N) N ω ^ 2} := by
    intro ω hω
    by_contra hc
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_lt] at hc
    refine hω ⟨by rw [← hV]; exact hc.1, ?_⟩
    rcases stopped (n := n) (2 * √N) ω (by positivity) N with h | h
    · exact h.1
    · exfalso
      have h1 := pow_lt_pow_left₀ h (by positivity) two_ne_zero
      rw [sq_abs, mul_pow, sq_sqrt Nr.le] at h1
      linarith [hc.2]
  have b3 : PN E (Good n N)ᶜ ≤ 1 / 2 := by
    refine (measure_mono cov).trans ((measure_union_le _ _).trans ((add_le_add b1 b2).trans (le_of_eq ?_)))
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), show (1 / 4 + 1 / 4 : ℝ) =
        1 / 2 by norm_num, ENNReal.ofReal_div_of_pos (by norm_num)]
    simp
  have tot := prob_add_prob_compl (μ := PN E) (measurableSet_Good (n := n) N)
  by_contra hc
  rw [not_le] at hc
  have := ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top (by simp) b3) hc b3
  rw [tot, ENNReal.add_halves] at this
  exact lt_irrefl _ this

/-! ### The density of a control -/

/-- The shift of the noise that produces the control. -/
noncomputable def shf (n : Dir E) (τ : ℝ) (N : ℕ) (x b : ℝ) (k : ℕ) : E := ((Bq N x b (k + 1) - Bq N x b k) / τ) • (n : E)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem abel {N : ℕ} (hN : 0 < N) (x b : ℝ) (ω : ℕ → E) (k : ℕ) :
    ∑ i ∈ range k, (Bq N x b (i + 1) - Bq N x b i) * ⟪ω i, (n : E)⟫ =
      (x + b * (1 - (2 * k + 1) / N)) / N * Wk n k ω + 2 * b / N ^ 2 * ∑ i ∈ range k, Wk n (i + 1) ω := by
  have N0 : (N : ℝ) ≠ 0 := by positivity
  have e : ∀ k : ℕ, Bq N x b (k + 1) - Bq N x b k = (x + b * (1 - (2 * k + 1) / N)) / N := fun k => by
    unfold Bq; push_cast; field_simp; ring
  induction k with
  | zero => simp [Wk]
  | succ k ih =>
    have w : Wk n (k + 1) ω = Wk n k ω + ⟪ω k, (n : E)⟫ := by rw [Wk, Wk, sum_range_succ]
    have w' : ⟪ω k, (n : E)⟫ = Wk n (k + 1) ω - Wk n k ω := by rw [w]; ring
    rw [sum_range_succ, ih, sum_range_succ, e, w']
    push_cast; field_simp; ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem dens_low {N : ℕ} (hN : 0 < N) {x b τ W g θ : ℝ} (g0 : 0 < g) (θ0 : 0 < θ) (τ0 : 0 < τ) (hτ : N * τ ^ 2 = g * θ ^ 2)
    (W0 : 0 ≤ W) (hW : |x| + |b| ≤ W * θ) {ω : ℕ → E} (hω : ∀ k ≤ N, |Wk n k ω| ≤ 2 * √N) :
    ENNReal.ofReal (exp (-(8 * W / √g + W ^ 2 / (2 * g)))) ≤ dp (shf n τ N x b) N ω := by
  have Nr : (0 : ℝ) < N := by positivity
  have N1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have sN := sqrt_pos.mpr Nr
  have sg0 := sqrt_pos.mpr g0
  have rt : √N * τ = √g * θ := by
    have h1 : (√N * τ) ^ 2 = (√g * θ) ^ 2 := by rw [mul_pow, mul_pow, sq_sqrt Nr.le, sq_sqrt g0.le, hτ]
    exact (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).mp h1
  have ax := abs_nonneg x
  have ab := abs_nonneg b
  -- the linear term
  have s1 : |∑ i ∈ range N, (Bq N x b (i + 1) - Bq N x b i) * ⟪ω i, (n : E)⟫| ≤ 8 * (W * θ) / √N := by
    rw [abel hN]
    have h1 : |x + b * (1 - (2 * N + 1) / N)| ≤ |x| + 2 * |b| := by
      have e : (1 : ℝ) - (2 * N + 1) / N = -(1 + 1 / N) := by field_simp; ring
      have h2 : (1 : ℝ) / N ≤ 1 := by rw [div_le_one Nr]; exact N1
      have h3 : (0 : ℝ) < 1 / N := by positivity
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [e, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 + 1 / N)]
      nlinarith
    have h4 : |∑ i ∈ range N, Wk n (i + 1) ω| ≤ N * (2 * √N) := by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i hi => hω (i + 1) (mem_range.mp hi)).trans (le_of_eq ?_))
      simp
    have h5 : |(x + b * (1 - (2 * N + 1) / N)) / N * Wk n N ω| ≤ (|x| + 2 * |b|) / N * (2 * √N) := by
      rw [abs_mul, abs_div, abs_of_pos Nr]
      gcongr; exact hω N le_rfl
    have h6 : |2 * b / N ^ 2 * ∑ i ∈ range N, Wk n (i + 1) ω| ≤ 2 * |b| / N ^ 2 * (N * (2 * √N)) := by
      rw [abs_mul, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < N ^ 2), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      gcongr
    refine (abs_add_le _ _).trans ((add_le_add h5 h6).trans ?_)
    have e : (|x| + 2 * |b|) / N * (2 * √N) + 2 * |b| / N ^ 2 * (N * (2 * √N)) = 2 * (|x| + 4 * |b|) / √N := by
      have : (N : ℝ) = √N * √N := (mul_self_sqrt Nr.le).symm
      field_simp
      rw [sq_sqrt Nr.le]; ring
    rw [e]
    exact div_le_div_of_nonneg_right (by linarith) sN.le
  -- the quadratic term
  have s2 : ∑ i ∈ range N, (Bq N x b (i + 1) - Bq N x b i) ^ 2 ≤ (W * θ) ^ 2 / N := by
    have h1 : ∀ i ∈ range N, (Bq N x b (i + 1) - Bq N x b i) ^ 2 ≤ (W * θ) ^ 2 / N ^ 2 := fun i hi => by
      have h2 := (Bq_step (x := x) (b := b) hN (mem_range.mp hi)).trans hW
      rw [le_div_iff₀ (by positivity)]
      have h3 := pow_le_pow_left₀ (by positivity) h2 2
      rw [mul_pow, sq_abs] at h3
      linarith
    refine (sum_le_sum h1).trans (le_of_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul]; field_simp
  have e1 : dp (shf n τ N x b) N ω =
      ENNReal.ofReal (exp (-(1 / τ * ∑ i ∈ range N, (Bq N x b (i + 1) - Bq N x b i) * ⟪ω i, (n : E)⟫) -
      1 / (2 * τ ^ 2) * ∑ i ∈ range N, (Bq N x b (i + 1) - Bq N x b i) ^ 2)) := by
    rw [dp]
    simp only [ShiftedNoise.dens]
    rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => (exp_pos _).le, ← exp_sum]
    congr 2
    rw [mul_sum, mul_sum, ← sum_neg_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [shf, inner_smul_right, norm_smul, norm_dir, mul_one, norm_eq_abs, sq_abs, div_pow]
    field_simp
  rw [e1]
  refine ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)
  have b1 : 1 / τ * ∑ i ∈ range N, (Bq N x b (i + 1) - Bq N x b i) * ⟪ω i, (n : E)⟫ ≤ 8 * W / √g := by
    calc _ ≤ 1 / τ * (8 * (W * θ) / √N) := by gcongr; exact (le_abs_self _).trans s1
      _ = 8 * (W * θ) / (√N * τ) := by field_simp
      _ = _ := by rw [rt]; field_simp
  have b2 : 1 / (2 * τ ^ 2) * ∑ i ∈ range N, (Bq N x b (i + 1) - Bq N x b i) ^ 2 ≤ W ^ 2 / (2 * g) := by
    calc _ ≤ 1 / (2 * τ ^ 2) * ((W * θ) ^ 2 / N) := by gcongr
      _ = (W * θ) ^ 2 / (2 * (N * τ ^ 2)) := by field_simp
      _ = _ := by rw [hτ]; field_simp
  linarith

end RTS.FinDGood
