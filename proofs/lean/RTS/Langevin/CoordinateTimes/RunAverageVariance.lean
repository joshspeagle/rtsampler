import RTS.Langevin.CoordinateTimes.GeneralStartStaysNear

/-!
# The variance of the average from a general start (paper: `thm:chain-times`(v))

* `double_close`: the double sum of a symmetric array whose columns `c_{nn} + 2 ∑_{i<n} c_{in}` are bounded, and close to `τ`
  for large `n`.
* `run_var`: from every start that is invariant under rotations and has `E exp(2|X|) ≤ A`, the coordinate `x·e` has mean zero
  at all times, and `n Var(mean of n records)` is within `ε + C/n` of `R` times the integrated autocorrelation time of the
  limit linear chain, uniformly in the dimension.
-/

open MeasureTheory Measure Real ProbabilityTheory Matrix Filter Topology Finset
open scoped RealInnerProductSpace ENNReal

set_option linter.unusedSectionVars false

namespace RTS.IatRun

open Sampler NoisyStep StepNoise StepMoments StepDrift Existence CoordPath LimitLinear CoordStep CoordMoment CoordNoisy
  LangevinLimit
  IatPath IatNear IatSpan IatDecay IatLag IatCorr IatStart IatFar

/-- **The double sum of a symmetric array.** -/
theorem double_close {c : ℕ → ℕ → ℝ} (sym : ∀ i j, c i j = c j i) {τ ε C₃ : ℝ} {N : ℕ} (hε : 0 ≤ ε) (hC : 0 ≤ C₃)
    (h1 : ∀ n, |c n n + 2 * ∑ i ∈ range n, c i n - τ| ≤ C₃)
    (h2 : ∀ n, N ≤ n → |c n n + 2 * ∑ i ∈ range n, c i n - τ| ≤ ε) (n : ℕ) :
    |∑ i ∈ range n, ∑ j ∈ range n, c i j - n * τ| ≤ ε * n + C₃ * N := by
  have key : ∀ n : ℕ, |∑ i ∈ range n, ∑ j ∈ range n, c i j - n * τ| ≤ ε * n + C₃ * min n N := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have e2 : ∑ j ∈ range n, c n j = ∑ i ∈ range n, c i n := sum_congr rfl fun j _ => sym _ _
      have e4 : ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), c i j =
          ∑ i ∈ range n, ∑ j ∈ range n, c i j + (c n n + 2 * ∑ i ∈ range n, c i n) := by
        rw [sum_range_succ, sum_range_succ (fun j => c n j), e2]
        simp only [sum_range_succ (fun j => c _ j), sum_add_distrib]
        ring
      obtain ⟨a, ha⟩ : ∃ a, a = c n n + 2 * ∑ i ∈ range n, c i n := ⟨_, rfl⟩
      obtain ⟨b, hb⟩ : ∃ b, b = ∑ i ∈ range n, ∑ j ∈ range n, c i j := ⟨_, rfl⟩
      have g1 := h1 n
      have g2 := h2 n
      rw [e4, ← ha, ← hb]
      rw [← ha] at g1 g2
      rw [← hb] at ih
      have t : |b + a - ((n + 1 : ℕ) : ℝ) * τ| ≤ |b - n * τ| + |a - τ| := by
        have : b + a - ((n + 1 : ℕ) : ℝ) * τ = (b - n * τ) + (a - τ) := by push_cast; ring
        rw [this]; exact abs_add_le _ _
      refine t.trans ?_
      push_cast at ih ⊢
      rcases Nat.lt_or_ge n N with l | l
      · have m1 : (min (n : ℝ) (N : ℝ)) = n := min_eq_left (by exact_mod_cast l.le)
        have m2 : (min ((n : ℝ) + 1) (N : ℝ)) = n + 1 := min_eq_left (by exact_mod_cast l)
        rw [m1] at ih
        rw [m2]
        nlinarith
      · have m1 : (min (n : ℝ) (N : ℝ)) = N := min_eq_right (by exact_mod_cast l)
        have m2 : (min ((n : ℝ) + 1) (N : ℝ)) = N := min_eq_right (by exact_mod_cast l.trans (Nat.le_succ n))
        rw [m1] at ih
        rw [m2]
        have := g2 l
        nlinarith
  refine (key n).trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ hC) _)
  exact_mod_cast min_le_right n N

variable {h σ T R : ℝ}

/-- **Covariances at a fixed lag** at later times. -/
theorem num_late (H : Setup h σ T R) {A : ℝ} (hA : 0 < A) (k : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ J : ℕ, ∃ D₀ δ : ℝ, 0 < δ ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (d κ ν : ℝ), Par E h σ T d κ ν → D₀ ≤ d → |ν ^ 2 * d ^ 2 - T| ≤ δ → ∀ μ : Measure (E × Dir E), IsProbabilityMeasure μ →
      ∫⁻ s, ENNReal.ofReal (exp (2 * ‖s.1‖)) ∂μ ≤ ENNReal.ofReal A → ∀ i, J ≤ i →
        |∫ s, ⟪s.1, cm h σ d κ ν k s⟫ ∂(law (Φ h σ d κ ν) (NL E))^[i] μ - (M h σ T R ^ k) 0 0 * R| ≤ ε := by
  obtain ⟨b, D1, b0, dr⟩ := drift_all H.h0 H.hσ H.hT two_pos
  obtain ⟨η, t, D2, δ2, η0, t0, δ20, L⟩ := lagG H (show 0 < b * A by positivity) k ε hε
  obtain ⟨J, D3, δ3, δ30, F⟩ := far H η0 hA t0
  refine ⟨J, max D1 (max D2 D3), min δ2 δ3, lt_min δ20 δ30, fun E _ _ _ _ _ d κ ν P hd hν μ pμ hμ i hi => ?_⟩
  simp only [max_le_iff] at hd
  simp only [le_min_iff] at hν
  have h0 := H.h0
  have d0 : 0 < d := by linarith [P.d4]
  haveI := prob_law' (h := h) (σ := σ) (d := d) (κ := κ) (ν := ν) (μ := μ) i
  have mex : Measurable fun s : E × Dir E => ENNReal.ofReal (exp (2 * ‖s.1‖)) :=
    (measurable_exp.comp ((measurable_norm.comp measurable_fst).const_mul 2)).ennreal_ofReal
  have ex2 : ∫⁻ s, ENNReal.ofReal (exp (2 * ‖s.1‖)) ∂(law (Φ h σ d κ ν) (NL E))^[i] μ ≤ ENNReal.ofReal (b * A) := by
    rw [lint_iter' mex i]
    refine (lintegral_mono fun s => (dr E d κ ν P hd.1 s i).trans_eq (ENNReal.ofReal_mul b0.le)).trans ?_
    rw [lintegral_const_mul _ mex, ENNReal.ofReal_mul b0.le]
    exact mul_le_mul_right hμ _
  have ex1 : ∫⁻ s, ENNReal.ofReal (exp ‖s.1‖) ∂(law (Φ h σ d κ ν) (NL E))^[i] μ ≤ ENNReal.ofReal (b * A) := by
    refine (lintegral_mono fun s => ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)).trans ex2
    linarith [norm_nonneg s.1]
  obtain ⟨ie, -⟩ := int_exp ex2
  obtain ⟨μ', hμ'⟩ : ∃ μ', μ' = (law (Φ h σ d κ ν) (NL E))^[i] μ := ⟨_, rfl⟩
  haveI : IsProbabilityMeasure μ' := by rw [hμ']; infer_instance
  have cl : ∀ j ≤ k, (law (Φ h σ d κ ν) (NL E))^[j] μ' {s | η ≤ dist (obs s) (R, 0)} ≤ ENNReal.ofReal t := fun j _ => by
    rw [hμ', ← Function.iterate_add_apply]
    exact F E d κ ν P hd.2.2 hν.2 μ pμ hμ (j + i) (by omega)
  rw [← hμ'] at ex1 ie ⊢
  have Lk := L E d κ ν P hd.2.1 hν.1 μ' inferInstance ex1 cl
  have kh : 0 ≤ (k : ℝ) * h := by positivity
  have ip : Integrable (fun p : (E × Dir E) × (ℕ → E × E) => ⟪p.1.1, (run (Φ h σ d κ ν) p.1 p.2 k).1⟫)
      (μ'.prod (seqL (NL E))) := by
    have i0 : Integrable (fun s : E × Dir E => (1 + k * h) * (1 + ‖s.1‖) ^ 2) μ' :=
      int_poly ie (by fun_prop) (1 + k * h) (fun s => by rw [Real.norm_of_nonneg (by positivity)]) (by positivity)
    refine (i0.comp_fst (seqL (NL E))).mono' ?_ (.of_forall fun p => ?_)
    · exact ((measurable_fst.comp measurable_fst).inner
        (measurable_fst.comp (measurable_run measurable_Φ k))).aestronglyMeasurable
    · refine (norm_inner_le_norm (𝕜 := ℝ) _ _).trans
        ((mul_le_mul_of_nonneg_left (run_radius h0 p.1 p.2 k) (norm_nonneg _)).trans ?_)
      have := norm_nonneg p.1.1
      nlinarith [mul_nonneg kh this, mul_nonneg kh (sq_nonneg ‖p.1.1‖)]
  have e : ∫ s, ⟪s.1, cm h σ d κ ν k s⟫ ∂μ' = ∫ p, ⟪p.1.1, (run (Φ h σ d κ ν) p.1 p.2 k).1⟫ ∂μ'.prod (seqL (NL E)) := by
    rw [integral_prod _ ip]
    refine integral_congr_ae (.of_forall fun s => ?_)
    exact (integral_inner (integrable_run h0 s k) s.1).symm
  have c : (M h σ T R ^ k) 0 0 * R = ∫ _, (M h σ T R ^ k) 0 0 * R ∂μ'.prod (seqL (NL E)) := by simp
  rw [e, c, ← integral_sub ip (integrable_const _), ← Real.norm_eq_abs]
  refine norm_int_le hε.le ((lintegral_mono fun p => ENNReal.ofReal_le_ofReal ?_).trans Lk)
  have t := norm_le_pi_norm (d⁻¹ • co d p.1.1 (run (Φ h σ d κ ν) p.1 p.2 k) - (M h σ T R ^ k) *ᵥ ![R, 0]) 0
  refine le_trans (le_of_eq ?_) t
  congr 1
  change _ = d⁻¹ * (d * ⟪p.1.1, (run (Φ h σ d κ ν) p.1 p.2 k).1⟫) - ((M h σ T R ^ k) *ᵥ ![R, 0]) 0
  rw [inv_mul_cancel_left₀ d0.ne']
  simp [mulVec, dotProduct, Fin.sum_univ_two]

/-- Finitely many lags at later times. -/
theorem num_lates (H : Setup h σ T R) {A : ℝ} (hA : 0 < A) (m : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ J : ℕ, ∃ D₀ δ : ℝ, 0 < δ ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (d κ ν : ℝ), Par E h σ T d κ ν → D₀ ≤ d → |ν ^ 2 * d ^ 2 - T| ≤ δ → ∀ μ : Measure (E × Dir E), IsProbabilityMeasure μ →
      ∫⁻ s, ENNReal.ofReal (exp (2 * ‖s.1‖)) ∂μ ≤ ENNReal.ofReal A → ∀ i, J ≤ i → ∀ k < m,
        |∫ s, ⟪s.1, cm h σ d κ ν k s⟫ ∂(law (Φ h σ d κ ν) (NL E))^[i] μ - (M h σ T R ^ k) 0 0 * R| ≤ ε := by
  induction m with
  | zero => exact ⟨0, 0, 1, one_pos, fun E _ _ _ _ _ d κ ν _ _ _ μ _ _ i _ k hk => absurd hk (Nat.not_lt_zero k)⟩
  | succ m ih =>
    obtain ⟨J1, D1, δ1, δ10, H1⟩ := ih
    obtain ⟨J2, D2, δ2, δ20, H2⟩ := num_late H hA m hε
    refine ⟨max J1 J2, max D1 D2, min δ1 δ2, lt_min δ10 δ20, fun E _ _ _ _ _ d κ ν P hd hν μ pμ hμ i hi k hk => ?_⟩
    simp only [max_le_iff] at hd hi
    simp only [le_min_iff] at hν
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with l | rfl
    · exact H1 E d κ ν P hd.1 hν.1 μ pμ hμ i hi.1 k l
    · exact H2 E d κ ν P hd.2 hν.2 μ pμ hμ i hi.2

set_option maxHeartbeats 1000000 in
/-- **`thm:chain-times`(v), the variance of the average from a general start.** -/
theorem run_var (H : Setup h σ T R) {A : ℝ} (hA : 0 < A) {ε : ℝ} (hε : 0 < ε) : ∃ D₀ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ (E : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (d κ ν : ℝ),
    Par E h σ T d κ ν → D₀ ≤ d → |ν ^ 2 * d ^ 2 - T| ≤ δ → ∀ μ : Measure (E × Dir E), IsProbabilityMeasure μ → Inv μ →
      ∫⁻ s, ENNReal.ofReal (exp (2 * ‖s.1‖)) ∂μ ≤ ENNReal.ofReal A → ∀ e : E, ‖e‖ = 1 →
        (∀ i, ∫ p, coord h σ d κ ν e i p ∂μ.prod (seqL (NL E)) = 0) ∧ ∀ n : ℕ, n ≠ 0 →
          |n * Var[fun p => (n : ℝ)⁻¹ * ∑ i ∈ range n, coord h σ d κ ν e i p; μ.prod (seqL (NL E))] -
            R * iat (fun k => (M h σ T R ^ k) 0 0)| ≤ ε + C / n := by
  have R0 := H.hR
  obtain ⟨D1, δ1, C, θ, δ10, C0, θ0, θ1, dec⟩ := decay H.h0 H.hσ H.hT H.hR H.fix H.half
  obtain ⟨b, D2, b0, dr⟩ := drift_all H.h0 H.hσ H.hT two_pos
  obtain ⟨r, r1, r0, C', HC'⟩ := LinChainCorr.entry_bound (CoordStable.stable H.h0 H.hR H.hσ H.hT H.fix)
  obtain ⟨q, hq⟩ : ∃ q, q = max θ r := ⟨_, rfl⟩
  have q1 : q < 1 := by rw [hq]; exact max_lt θ1 r1
  have q0 : 0 ≤ q := by rw [hq]; exact θ0.le.trans (le_max_left _ _)
  obtain ⟨C1, hC1⟩ : ∃ C1, C1 = max (C * (b * A)) (|C'| * R) := ⟨_, rfl⟩
  have C10 : 0 ≤ C1 := by rw [hC1]; exact le_max_of_le_left (by positivity)
  obtain ⟨m, δ', δ'0, cl⟩ := IatMean.tsum_close q1 q0 (mul_nonneg C10 q0) (show 0 < ε / 4 by positivity)
  obtain ⟨J, D3, δ3, δ30, L⟩ := num_lates H hA (m + 1) (show 0 < min δ' (ε / 2) from lt_min δ'0 (by positivity))
  have t1 : 0 < 1 - q := by linarith
  obtain ⟨C3, hC3⟩ : ∃ C3, C3 = 2 * C1 + 4 * (C1 / (1 - q)) := ⟨_, rfl⟩
  have C30 : 0 ≤ C3 := by rw [hC3]; positivity
  refine ⟨max D1 (max D2 D3), min δ1 δ3, C3 * (J + m + 1 : ℕ), lt_min δ10 δ30, by positivity,
    fun E _ _ _ _ _ d κ ν P hd hν μ pμ inv hμ e he => ⟨mean_run inv e, fun n hn => ?_⟩⟩
  simp only [max_le_iff] at hd
  simp only [le_min_iff] at hν
  have h0 := H.h0
  -- the covariances
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℕ → ℝ, a = fun i k => ∫ s, ⟪s.1, cm h σ d κ ν k s⟫ ∂(law (Φ h σ d κ ν) (NL E))^[i] μ := ⟨_, rfl⟩
  have mex : Measurable fun s : E × Dir E => ENNReal.ofReal (exp (2 * ‖s.1‖)) :=
    (measurable_exp.comp ((measurable_norm.comp measurable_fst).const_mul 2)).ennreal_ofReal
  have ex : ∀ i, Integrable (fun s : E × Dir E => exp (2 * ‖s.1‖)) ((law (Φ h σ d κ ν) (NL E))^[i] μ) ∧
      ∫ s, exp (2 * ‖s.1‖) ∂(law (Φ h σ d κ ν) (NL E))^[i] μ ≤ b * A := fun i => by
    haveI := prob_law' (h := h) (σ := σ) (d := d) (κ := κ) (ν := ν) (μ := μ) i
    have ex2 : ∫⁻ s, ENNReal.ofReal (exp (2 * ‖s.1‖)) ∂(law (Φ h σ d κ ν) (NL E))^[i] μ ≤ ENNReal.ofReal (b * A) := by
      rw [lint_iter' mex i]
      refine (lintegral_mono fun s => (dr E d κ ν P hd.2.1 s i).trans_eq (ENNReal.ofReal_mul b0.le)).trans ?_
      rw [lintegral_const_mul _ mex, ENNReal.ofReal_mul b0.le]
      exact mul_le_mul_right hμ _
    have := int_exp ex2
    rwa [abs_of_nonneg (by positivity)] at this
  have ab : ∀ i k, |a i k| ≤ C1 * q ^ k := fun i k => by
    haveI := prob_law' (h := h) (σ := σ) (d := d) (κ := κ) (ν := ν) (μ := μ) i
    have dc := dec E d κ ν P hd.1 hν.1 k
    have pt : ∀ s : E × Dir E, ‖⟪s.1, cm h σ d κ ν k s⟫‖ ≤ C * θ ^ k * exp (2 * ‖s.1‖) := fun s => by
      have a1 : ‖s.1‖ ≤ exp ‖s.1‖ := by linarith [add_one_le_exp ‖s.1‖]
      refine (norm_inner_le_norm (𝕜 := ℝ) _ _).trans ((mul_le_mul a1 (dc s) (norm_nonneg _) (exp_pos _).le).trans (le_of_eq ?_))
      rw [two_mul, exp_add]; ring
    rw [ha, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le ((ex i).1.const_mul _) (.of_forall pt)).trans ?_
    rw [integral_const_mul]
    calc C * θ ^ k * ∫ s, exp (2 * ‖s.1‖) ∂(law (Φ h σ d κ ν) (NL E))^[i] μ ≤ C * θ ^ k * (b * A) :=
          mul_le_mul_of_nonneg_left (ex i).2 (by positivity)
      _ = C * (b * A) * θ ^ k := by ring
      _ ≤ C1 * q ^ k := by
        refine mul_le_mul (by rw [hC1]; exact le_max_left _ _) (pow_le_pow_left₀ θ0.le (by rw [hq]; exact le_max_left _ _) k)
          (by positivity) C10
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℕ → ℝ, ρ = fun k => (M h σ T R ^ k) 0 0 * R := ⟨_, rfl⟩
  have ρb : ∀ k, |ρ k| ≤ C1 * q ^ k := fun k => by
    rw [hρ, abs_mul, abs_of_pos R0]
    calc |(M h σ T R ^ k) 0 0| * R ≤ C' * r ^ k * R := mul_le_mul_of_nonneg_right (HC' k 0 0) R0.le
      _ ≤ |C'| * r ^ k * R := by gcongr; exact le_abs_self _
      _ = |C'| * R * r ^ k := by ring
      _ ≤ C1 * q ^ k := by
        refine mul_le_mul (by rw [hC1]; exact le_max_right _ _) (pow_le_pow_left₀ r0.le (by rw [hq]; exact le_max_right _ _) k)
          (by positivity) C10
  have eτ : R * iat (fun k => (M h σ T R ^ k) 0 0) = R + 2 * ∑' k, ρ (k + 1) := by
    unfold iat
    rw [hρ, tsum_mul_right]; ring
  -- the columns of the array
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℕ → ℝ, c = fun i j => cov[coord h σ d κ ν e i, coord h σ d κ ν e j;
    μ.prod (seqL (NL E))] := ⟨_, rfl⟩
  have ca : ∀ i k, c i (i + k) = a i k := fun i k => by
    rw [hc, ha]; exact cov_run h0 P.hD inv i k (ex i).1 he
  have sym : ∀ i j, c i j = c j i := fun i j => by rw [hc]; exact covariance_comm _ _
  let g : ℕ → ℕ → ℝ := fun n k => if k < n then a (n - (k + 1)) (k + 1) else 0
  have gb : ∀ n k, |g n k| ≤ C1 * q * q ^ k := fun n k => by
    change |if k < n then a (n - (k + 1)) (k + 1) else 0| ≤ _
    split_ifs with hk
    · exact (ab _ _).trans_eq (by ring)
    · rw [abs_zero]; positivity
  have col : ∀ n, ∑ i ∈ range n, c i n = ∑' k, g n k := fun n => by
    rw [tsum_eq_sum (s := range n) fun k hk => if_neg fun hk' => hk (mem_range.mpr hk'), ← sum_range_reflect (fun k => g n k) n]
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    have l1 : n - 1 - i < n := by omega
    change _ = if n - 1 - i < n then a (n - (n - 1 - i + 1)) (n - 1 - i + 1) else 0
    rw [if_pos l1, show n - (n - 1 - i + 1) = i by omega, ← ca i (n - 1 - i + 1), show i + (n - 1 - i + 1) = n by omega]
  have geo : ∀ f : ℕ → ℝ, (∀ k, |f k| ≤ C1 * q * q ^ k) → |∑' k, f k| ≤ C1 / (1 - q) := fun f hf => by
    have := IatMean.rest q1 q0 hf 0
    simp only [range_zero, sum_empty, zero_sub, abs_neg, pow_zero, mul_one] at this
    refine this.trans (div_le_div_of_nonneg_right ?_ t1.le)
    exact mul_le_of_le_one_right C10 q1.le
  have dg : ∀ n, c n n = a n 0 := fun n => ca n 0
  have h1 : ∀ n, |c n n + 2 * ∑ i ∈ range n, c i n - R * iat (fun k => (M h σ T R ^ k) 0 0)| ≤ C3 := fun n => by
    rw [eτ, col, dg]
    have x1 := ab n 0
    have x2 := ρb 0
    have x3 := geo _ (gb n)
    have x4 := geo _ (IatMean.shift_bound ρb)
    have e0 : ρ 0 = R := by rw [hρ]; simp
    rw [e0, pow_zero, mul_one] at x2
    rw [pow_zero, mul_one] at x1
    rw [hC3]
    rw [abs_le] at x1 x2 x3 x4 ⊢
    constructor <;> linarith [x1.1, x1.2, x2.1, x2.2, x3.1, x3.2, x4.1, x4.2]
  have h2 : ∀ n, J + m + 1 ≤ n → |c n n + 2 * ∑ i ∈ range n, c i n -
      R * iat (fun k => (M h σ T R ^ k) 0 0)| ≤ ε := fun n hn => by
    rw [eτ, col, dg]
    have x1 : |a n 0 - R| ≤ ε / 2 := by
      have := (L E d κ ν P hd.2.2 hν.2 μ pμ hμ n (by omega) 0 (by omega)).trans (min_le_right _ _)
      rw [pow_zero, one_apply_eq, one_mul] at this
      rw [ha]; exact this
    have x2 : |∑' k, g n k - ∑' k, ρ (k + 1)| ≤ ε / 4 := by
      refine cl _ _ (gb n) (IatMean.shift_bound ρb) fun k hk => ?_
      have l1 : k < n := by omega
      change |(if k < n then a (n - (k + 1)) (k + 1) else 0) - ρ (k + 1)| ≤ δ'
      rw [if_pos l1, ha, hρ]
      exact (L E d κ ν P hd.2.2 hν.2 μ pμ hμ (n - (k + 1)) (by omega) (k + 1) (by omega)).trans (min_le_left _ _)
    rw [abs_le] at x1 x2 ⊢
    constructor <;> linarith [x1.1, x1.2, x2.1, x2.2]
  have dc := double_close sym hε.le C30 h1 h2 n
  -- the variance
  have n0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have ie0 : Integrable (fun s : E × Dir E => exp (2 * ‖s.1‖)) μ := (int_exp hμ).1
  have ev : n * Var[fun p => (n : ℝ)⁻¹ * ∑ i ∈ range n, coord h σ d κ ν e i p; μ.prod (seqL (NL E))] =
      (∑ i ∈ range n, ∑ j ∈ range n, c i j) / n := by
    have f : (fun p => ∑ i ∈ range n, coord h σ d κ ν e i p) = ∑ i ∈ range n, coord h σ d κ ν e i := by
      funext p; rw [Finset.sum_apply]
    rw [variance_const_mul, f, variance_sum' fun i _ => memLp_run h0 ie0 e i, hc]
    field_simp
  rw [ev]
  obtain ⟨Sn, hSn⟩ : ∃ Sn, Sn = ∑ i ∈ range n, ∑ j ∈ range n, c i j := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = R * iat (fun k => (M h σ T R ^ k) 0 0) := ⟨_, rfl⟩
  rw [← hSn, ← hτ] at dc ⊢
  rw [div_sub' n0.ne', abs_div, abs_of_pos n0, div_le_iff₀ n0]
  refine dc.trans (le_of_eq ?_)
  field_simp

end RTS.IatRun
