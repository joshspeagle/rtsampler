import RTS.LargeData.WarmUp.WarmUpStep
import RTS.LargeData.WarmUp.WarmUpRuleBounds
import RTS.LargeData.WarmUp.WarmUpCurvature
import RTS.Directional.StepRule.StepRuleStatement
import RTS.Directional.StepRule.BatchesWithoutReplacement

/-!
# From the random numbers of the warm-up to the posterior variances (paper: `thm:warm-up`)

The warm-up of `alg:directional` draws `N` batches and a Gaussian start of `K` steps of power iteration, and picks the largest
step `ĥ` with `ĥ ≤ 0.4 / √ρ`, `ĥ² ⟨λ̄⟩ ≤ 0.4` and `⟨max (ĥ² λ - 3/2) 0⟩ ≤ 0.41 tanh (γ ĥ / 2)`. Here `ρ` is the estimate of
the curvature from the power iteration (`WarmPower.est`), and `⟨⟩` is the average over the batches that were drawn. `general`
says that, except with a small probability over these random numbers, the algorithm with every step up to `ĥ` converges from
every start to a matrix of second moments between `lo` and `up` times `H⁻¹`, and that the second moments of the velocity stay
in a similar range. `not_small` bounds `ĥ` from below. `family` collects both with the numbers for ten steps of power
iteration. `main` is `thm:warm-up` for the algorithm, and `main_finite` is the same for halves without replacement.
-/

open MeasureTheory ProbabilityTheory Finset Real
open RTS.CutSharp RTS.AlgoTwo RTS.BatchVar RTS.NoiseLimit RTS.NfxForm RTS.WarmRule RTS.WarmBounds RTS.WarmPower
open scoped RealInnerProductSpace

namespace RTS.WarmUp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

section general

variable {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} {A : Ω → E →L[ℝ] E} {v : Ω → E} {H : E →L[ℝ] E} {m : E} {γ t g : ℝ}

theorem half_one (T : ∀ h, Half μ (fun a => h ^ 2 • A a) v h) : Half μ A v 1 := by
  have := T 1
  simp only [one_pow, one_smul] at this
  exact this

/-- A step that satisfies the relaxed rule and `h² H ≤ g` keeps the second moments in the bounds. -/
theorem good (T : ∀ h, Half μ (fun a => h ^ 2 • A a) v h) (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫)
    (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (hγ : 0 < γ) (t1 : t < 1) (g0 : 0 < g) (q3 : 19 / 16 * (0.4 / (1 - t)) + g ≤ 3) {h : ℝ}
    (h0 : 0 < h) (rel : Relax μ (fun c => lmax (pool A c)) (fun a => lmax (A a)) t γ h)
    (cur : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ g * ‖x‖ ^ 2) :
    Keeps m H (chain2 μ (fun a => h ^ 2 • A a) v (3 / 2) H m h (exp (-γ * h)) √(1 - exp (-2 * γ * h)))
      (lo (0.4 / (1 - t)) g) (up (0.4 / (1 - t)) g (0.41 / (1 - t)))
      (up (0.4 / (1 - t)) g (0.41 / (1 - t)) / uu (0.4 / (1 - t)) g) := by
  have d : 0 < 1 - t := by linarith
  have T1 := half_one T
  refine keeps (T h) sH posH h0 hγ (by positivity) g0 q3 cur (fun e => ?_) (l := fun a => ex h (lmax (A a)))
    (fun a => ex_nonneg _ _) (fun a x => ?_) ?_
  · have a := mul_le_mul_of_nonneg_left (T1.rule_mean le_rfl e) (sq_nonneg h)
    have b : ∑ a, μ a * ⟪(h ^ 2 • A a) e, e⟫ = h ^ 2 * ∑ a, μ a * ⟪A a e, e⟫ := by
      rw [mul_sum]
      refine sum_congr rfl fun a _ => ?_
      change μ a * ⟪h ^ 2 • A a e, e⟫ = _
      rw [real_inner_smul_left]; ring
    rw [b]
    refine a.trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right rel.1 (sq_nonneg _)
  · have k := mul_le_mul_of_nonneg_left (lmax_le (T1.sym a) x) (sq_nonneg h)
    have l : h ^ 2 * lmax (A a) - 3 / 2 ≤ ex h (lmax (A a)) := le_max_left _ _
    change ⟪h ^ 2 • A a x, x⟫ ≤ _
    rw [real_inner_smul_left]
    refine k.trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  · refine rel.2.trans (le_of_eq ?_)
    ring

variable {W : Type*} [MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P] {N : ℕ} [MeasurableSpace (Ω × Ω)]
  [MeasurableSingletonClass (Ω × Ω)] {b : Fin N → W → Ω × Ω} {z : W → E}

/-- **The warm-up in general form.** The halves `a` of a batch have the law `μ` and the estimates `h² A a`. The warm-up has
`N` independent batches `b` and the start `z` of `K` steps of power iteration, on any probability space. `ht` is the largest
step with the true means and with both thresholds divided by `1 - t`. Except with the stated probability the picked step
exists, it is the largest one that passes the measured rule, it is at most `ht`, and with every step up to it the second
moments of the position converge from every start to one matrix between `lo` and `up` times `H⁻¹`, and those of the velocity
stay between `lo` and `up / uu`. -/
theorem general (T : ∀ h, Half μ (fun a => h ^ 2 • A a) v h) (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫)
    (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (hγ : 0 < γ) (nt : Nontrivial E) (t0 : 0 < t) (t1 : t < 1) {ht : ℝ} (h0 : 0 < ht)
    (hm : ∀ h, 0 < h → (Relax μ (fun c => lmax (pool A c)) (fun a => lmax (A a)) t γ h ↔ h ≤ ht)) {κ : ℝ} (κ1 : 1 < κ)
    (hκ : (ht ^ 2 * ∑ c, pp μ c * lmax (pool A c) = 0.4 / (1 - t) ∧ Spread (pp μ) (fun c => lmax (pool A c)) κ) ∨
      (∑ a, μ a * ex ht (lmax (A a)) = 0.41 * tanh (γ * ht / 2) / (1 - t) ∧ Spread (pp μ) (ex2 (fun a => lmax (A a)) ht) κ))
    (N0 : 0 < N) (D : Draws (pp μ) b P) (hz : HasLaw z (stdGaussian E) P) {K : ℕ} (K1 : 1 ≤ K) (g1 : 1 / 4 ≤ g)
    (q3 : 19 / 16 * (0.4 / (1 - t)) + g ≤ 3) :
    P.real {ω | ¬ (0 < pick (fun c => lmax (pool A c)) (fun a => lmax (A a)) γ (est H K (z ω)) (fun r => b r ω) ∧
      (∀ h, 0 < h → (Meas (fun c => lmax (pool A c)) (fun a => lmax (A a)) γ (est H K (z ω)) (fun r => b r ω) h ↔
        h ≤ pick (fun c => lmax (pool A c)) (fun a => lmax (A a)) γ (est H K (z ω)) fun r => b r ω)) ∧
      pick (fun c => lmax (pool A c)) (fun a => lmax (A a)) γ (est H K (z ω)) (fun r => b r ω) ≤ ht ∧
      ∀ h, 0 < h → h ≤ pick (fun c => lmax (pool A c)) (fun a => lmax (A a)) γ (est H K (z ω)) (fun r => b r ω) →
        Keeps m H (chain2 μ (fun a => h ^ 2 • A a) v (3 / 2) H m h (exp (-γ * h)) √(1 - exp (-2 * γ * h)))
          (lo (0.4 / (1 - t)) g) (up (0.4 / (1 - t)) g (0.41 / (1 - t)))
          (up (0.4 / (1 - t)) g (0.41 / (1 - t)) / uu (0.4 / (1 - t)) g))} ≤
      exp (-(N * t ^ 2 / (2 * (κ - 1 + t / 3)))) + √((0.16 / g) ^ (2 * K + 2) * Module.finrank ℝ E) := by
  have g0 : 0 < g := by linarith
  have T1 := half_one T
  have s0 : ∀ c, 0 ≤ lmax (pool A c) := T1.pool_nonneg
  have l0 : ∀ a, 0 ≤ lmax (A a) := fun a => lmax_nonneg (T1.sym a) (T1.nn a)
  obtain ⟨Λ, e, he, hHe, hΛ⟩ := exists_top sH
  obtain ⟨n, hn⟩ : ∃ n, Module.finrank ℝ E = n + 1 := Nat.exists_eq_succ_of_ne_zero Module.finrank_pos.ne'
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = (0.16 / g) ^ (2 * K + 2) := ⟨_, rfl⟩
  have σ0 : 0 ≤ σ := by rw [hσ]; positivity
  have σ3 : σ ≤ 1 / 3 := by
    have a : 0.16 / g ≤ 0.64 := by rw [div_le_iff₀ g0]; norm_num at g1 ⊢; linarith
    calc σ ≤ 0.64 ^ (2 * K + 2) := by rw [hσ]; exact pow_le_pow_left₀ (by positivity) a _
      _ ≤ 0.64 ^ 4 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ ≤ _ := by norm_num
  have a := overshoot D N0 T1.p1 s0 l0 hγ t0 t1 κ1 h0 hκ fun ω => est H K (z ω)
  have B : P.real {ω | z ω = 0 ∨ ⟪z ω, e⟫ ^ 2 < σ * ‖z ω‖ ^ 2} ≤ √(σ * (n + 1)) := by
    have ms : MeasurableSet {x : E | x = 0 ∨ ⟪x, e⟫ ^ 2 < σ * ‖x‖ ^ 2} := by
      have a : MeasurableSet {x : E | ⟪x, e⟫ ^ 2 < σ * ‖x‖ ^ 2} := measurableSet_lt (by fun_prop) (by fun_prop)
      exact (measurableSet_singleton (0 : E)).union a
    have k := bad_start hn he σ0 σ3
    rw [← hz.map_eq, Measure.map_apply_of_aemeasurable hz.aemeasurable ms] at k
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top k
    rwa [ENNReal.toReal_ofReal (sqrt_nonneg _)] at this
  rw [hn, ← hσ]
  push_cast
  refine le_trans (measureReal_mono fun ω hω => ?_) ((measureReal_union_le _ _).trans (add_le_add a B))
  by_contra k
  rw [Set.mem_union, not_or, Set.mem_setOf_eq, Set.mem_setOf_eq, not_lt, not_or, not_lt] at k
  obtain ⟨k1, z0, k2⟩ := k
  refine hω ?_
  have ρ0 := (est_spec sH posH he hHe hΛ K z0).1
  obtain ⟨p, q⟩ := pick_spec (γ := γ) s0 l0 hγ ρ0 fun r => b r ω
  refine ⟨p, q, k1, fun h hh le => good T sH posH hγ t1 g0 q3 hh ((hm h hh).mpr (le.trans k1)) fun x => ?_⟩
  have c := curvature sH posH he hHe hΛ K z0 g0 hh ((q h hh).mpr le).1 (by rw [← hσ]; exact k2)
  calc _ ≤ h ^ 2 * (Λ * ‖x‖ ^ 2) := mul_le_mul_of_nonneg_left (hΛ x) (sq_nonneg _)
    _ = h ^ 2 * Λ * ‖x‖ ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right c (sq_nonneg _)

/-- **The picked step is rarely small.** `hm` is a step that satisfies the rule with the true means, and `Λ` bounds the
curvature. -/
theorem not_small (T1 : Half μ A v 1) (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (hγ : 0 < γ)
    (nt : Nontrivial E) (t0 : 0 < t) (pos : 0 < ∑ c, pp μ c * lmax (pool A c)) {hm : ℝ} (h0 : 0 < hm)
    (rule : Relax μ (fun c => lmax (pool A c)) (fun a => lmax (A a)) 0 γ hm) {κ : ℝ}
    (k1 : Spread (pp μ) (fun c => lmax (pool A c)) κ) (k2 : Spread (pp μ) (ex2 (fun a => lmax (A a)) (hm / (1 + t))) κ)
    (N0 : 0 < N) (D : Draws (pp μ) b P) (hz : HasLaw z (stdGaussian E) P) (K : ℕ) {Λ : ℝ} (Λ0 : 0 < Λ)
    (hΛ : ∀ x, ⟪H x, x⟫ ≤ Λ * ‖x‖ ^ 2) :
    P.real {ω | pick (fun c => lmax (pool A c)) (fun a => lmax (A a)) γ (est H K (z ω)) (fun r => b r ω) <
      min (hm / (1 + t)) (0.4 / √Λ)} ≤ 5 * (κ - 1) / (4 * N * t ^ 2) := by
  have s0 : ∀ c, 0 ≤ lmax (pool A c) := T1.pool_nonneg
  have l0 : ∀ a, 0 ≤ lmax (A a) := fun a => lmax_nonneg (T1.sym a) (T1.nn a)
  obtain ⟨Λ', e, he, hHe, hΛ'⟩ := exists_top sH
  have le : Λ' ≤ Λ := by
    have := hΛ e
    rwa [hHe, real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow, mul_one, mul_one] at this
  have u := undershoot D N0 T1.p0 T1.p1 s0 l0 hγ t0 pos h0 rule k1 k2 (ρ := fun ω => est H K (z ω)) Λ0
  have nul : P.real {ω | z ω = 0} = 0 := by
    have k : stdGaussian E {(0 : E)} = 0 := RadialFreq.absCont (measure_singleton (0 : E))
    rw [← hz.map_eq, Measure.map_apply_of_aemeasurable hz.aemeasurable (measurableSet_singleton 0)] at k
    rw [measureReal_def]
    exact (ENNReal.toReal_eq_zero_iff _).mpr (Or.inl k)
  refine le_trans (measureReal_mono fun ω hω => ?_) ((measureReal_union_le _ _).trans (add_le_add nul.le u) |>.trans (by simp))
  by_cases z0 : z ω = 0
  · exact Or.inl z0
  · obtain ⟨p, q, -⟩ := est_spec sH posH he hHe hΛ' K z0
    exact Or.inr ⟨p, q.trans le, hω⟩

/-! ### The random numbers of the warm-up -/

/-- The law of the random numbers of the warm-up, `N` independent batches with the law `Q` and a standard Gaussian start of
the power iteration. -/
noncomputable def draws {B : Type*} [MeasurableSpace B] (N : ℕ) (Q : Measure B) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] : Measure ((Fin N → B) × E) :=
  (Measure.pi fun _ : Fin N => Q).prod (stdGaussian E)

section space

variable {B : Type*} [MeasurableSpace B] {Q : Measure B} [IsProbabilityMeasure Q] {p : B → ℝ}

instance : IsProbabilityMeasure (draws N Q E) := by unfold draws; infer_instance

/-- The first component of `draws` consists of independent batches. -/
theorem draws_batches [MeasurableSingletonClass B] (hQ : ∀ c, Q.real {c} = p c) :
    Draws p (fun (r : Fin N) (ω : (Fin N → B) × E) => ω.1 r) (draws N Q E) := by
  have e : ∀ r, (draws N Q E).map (fun ω => ω.1 r) = Q := fun r => by
    have a : (draws N Q E).map Prod.fst = Measure.pi fun _ : Fin N => Q := by unfold draws; rw [Measure.map_fst_prod]; simp
    have b : (fun ω : (Fin N → B) × E => ω.1 r) = (fun x => x r) ∘ Prod.fst := rfl
    rw [b, ← Measure.map_map (measurable_pi_apply r) measurable_fst, a]
    exact (measurePreserving_eval (fun _ : Fin N => Q) r).map_eq
  have me : ∀ r : Fin N, Measurable fun ω : (Fin N → B) × E => ω.1 r := fun r => (measurable_pi_apply r).comp measurable_fst
  refine ⟨?_, me, fun r c => ?_⟩
  · refine (iIndepFun_iff_map_fun_eq_pi_map fun r => (me r).aemeasurable).mpr ?_
    simp only [e]
    unfold draws
    change Measure.map Prod.fst _ = _
    rw [Measure.map_fst_prod]; simp
  · have k := map_measureReal_apply (μ := draws N Q E) (me r) (measurableSet_singleton c)
    rw [e r, hQ c] at k
    exact k.symm

theorem draws_start : HasLaw (fun ω : (Fin N → B) × E => ω.2) (stdGaussian E) (draws N Q E) := by
  refine ⟨measurable_snd.aemeasurable, ?_⟩
  unfold draws
  change Measure.map Prod.snd _ = _
  rw [Measure.map_snd_prod]; simp

end space

/-! ### The numbers -/

/-- The number of batches for `t = 1/4`. -/
theorem num_batches {κ : ℝ} (κ1 : 1 < κ) (N : ℕ) :
    exp (-(N * (1 / 4) ^ 2 / (2 * (κ - 1 + 1 / 4 / 3)))) ≤ exp (-(N / (32 * κ - 29))) := by
  refine exp_le_exp.mpr (neg_le_neg ?_)
  have e : (N : ℝ) * (1 / 4) ^ 2 / (2 * (κ - 1 + 1 / 4 / 3)) = N / (32 * κ - 88 / 3) := by
    have a : 2 * (κ - 1 + 1 / 4 / 3) = (32 * κ - 88 / 3) / 16 := by ring
    rw [a]; field_simp; norm_num
  rw [e]
  have : 0 < 32 * κ - 88 / 3 := by linarith
  gcongr
  linarith

/-- Ten steps of power iteration give `h² H ≤ 1/2` except with this probability. -/
theorem num_start (n : ℕ) : √((0.16 / (1 / 2)) ^ (2 * 10 + 2) * (n : ℝ)) ≤ 3.7e-6 * √n := by
  rw [sqrt_mul (by positivity)]
  refine mul_le_mul_of_nonneg_right ?_ (sqrt_nonneg _)
  rw [sqrt_le_left (by norm_num)]
  norm_num

/-- Twenty steps of power iteration give `h² H ≤ 0.3` except with this probability. -/
theorem num_start_third (n : ℕ) : √((0.16 / 0.3) ^ (2 * 20 + 2) * (n : ℝ)) ≤ 1.9e-6 * √n := by
  rw [sqrt_mul (by positivity)]
  refine mul_le_mul_of_nonneg_right ?_ (sqrt_nonneg _)
  rw [sqrt_le_left (by norm_num)]
  norm_num

/-- With 128 batches the first term of the probability is at most `0.03` for `κ ≤ 2`. -/
theorem num_default {κ : ℝ} (κ1 : 1 < κ) (κ2 : κ ≤ 2) : exp (-(128 / (32 * κ - 29))) ≤ 0.03 := by
  have a : (3.6 : ℝ) ≤ 128 / (32 * κ - 29) := by rw [le_div_iff₀ (by linarith)]; linarith
  calc exp (-(128 / (32 * κ - 29))) ≤ exp (-3.6) := exp_le_exp.mpr (by linarith)
    _ = (exp 1.8 * exp 1.8)⁻¹ := by rw [← exp_add, ← exp_neg]; norm_num
    _ ≤ (5.86 * 5.86)⁻¹ := by
        have b : (5.86 : ℝ) ≤ exp 1.8 := by
          refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 6)
          norm_num [Finset.sum_range_succ, Nat.factorial]
        gcongr
    _ ≤ 0.03 := by norm_num

/-- The second term is at most `0.01` for `D ≤ 7 · 10⁶`. -/
theorem num_dim {n : ℕ} (hn : n ≤ 7000000) : 3.7e-6 * √(n : ℝ) ≤ 0.01 := by
  have a : (n : ℝ) ≤ 7000000 := by exact_mod_cast hn
  have b : √(n : ℝ) ≤ 2650 := by
    rw [sqrt_le_left (by norm_num)]
    linarith
  calc _ ≤ 3.7e-6 * (2650 : ℝ) := by gcongr
    _ ≤ _ := by norm_num

/-- **The warm-up for every pair of independent halves** whose estimates grow like `h²`, with ten steps of power iteration and
with the thresholds of the comparison multiplied by `4/3`. -/
theorem family (T : ∀ h, Half μ (fun a => h ^ 2 • A a) v h) (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫)
    (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (hγ : 0 < γ) (nt : Nontrivial E) (pos : 0 < ∑ c, pp μ c * lmax (pool A c))
    {Q : Measure (Ω × Ω)} [IsProbabilityMeasure Q] (hQ : ∀ c, Q.real {c} = pp μ c) :
    ∃ hmax hp, 0 < hmax ∧ (∀ h, 0 < h → (Relax μ (fun c => lmax (pool A c)) (fun a => lmax (A a)) 0 γ h ↔ h ≤ hmax)) ∧
      0 < hp ∧ (∀ h, 0 < h → (Relax μ (fun c => lmax (pool A c)) (fun a => lmax (A a)) (1 / 4) γ h ↔ h ≤ hp)) ∧
      hp ≤ 4 / 3 * hmax ∧
      (hp ^ 2 * ∑ c, pp μ c * lmax (pool A c) = 0.4 / (1 - 1 / 4) ∨
        ∑ a, μ a * ex hp (lmax (A a)) = 0.41 * tanh (γ * hp / 2) / (1 - 1 / 4)) ∧
      (∀ κ, 1 < κ →
        (hp ^ 2 * ∑ c, pp μ c * lmax (pool A c) = 0.4 / (1 - 1 / 4) ∧ Spread (pp μ) (fun c => lmax (pool A c)) κ ∨
          ∑ a, μ a * ex hp (lmax (A a)) = 0.41 * tanh (γ * hp / 2) / (1 - 1 / 4) ∧
            Spread (pp μ) (ex2 (fun a => lmax (A a)) hp) κ) → ∀ N : ℕ, 0 < N →
        (draws N Q E).real {ω | ¬ (0 < pick (fun c => lmax (pool A c)) (fun a => lmax (A a)) γ (est H 10 ω.2) ω.1 ∧
          (∀ h, 0 < h → (Meas (fun c => lmax (pool A c)) (fun a => lmax (A a)) γ (est H 10 ω.2) ω.1 h ↔
            h ≤ pick (fun c => lmax (pool A c)) (fun a => lmax (A a)) γ (est H 10 ω.2) ω.1)) ∧
          pick (fun c => lmax (pool A c)) (fun a => lmax (A a)) γ (est H 10 ω.2) ω.1 ≤ hp ∧
          ∀ h, 0 < h → h ≤ pick (fun c => lmax (pool A c)) (fun a => lmax (A a)) γ (est H 10 ω.2) ω.1 →
            Keeps m H (chain2 μ (fun a => h ^ 2 • A a) v (3 / 2) H m h (exp (-γ * h)) √(1 - exp (-2 * γ * h)))
              0.716 1.267 1.767)} ≤
          exp (-(N / (32 * κ - 29))) + 3.7e-6 * √(Module.finrank ℝ E)) ∧
      ∀ κ, Spread (pp μ) (fun c => lmax (pool A c)) κ → Spread (pp μ) (ex2 (fun a => lmax (A a)) (0.8 * hmax)) κ →
        ∀ Λ, 0 < Λ → (∀ x, ⟪H x, x⟫ ≤ Λ * ‖x‖ ^ 2) → ∀ N : ℕ, 0 < N →
          (draws N Q E).real {ω | pick (fun c => lmax (pool A c)) (fun a => lmax (A a)) γ (est H 10 ω.2) ω.1 <
            min (0.8 * hmax) (0.4 / √Λ)} ≤ 20 * (κ - 1) / N := by
  have T1 := half_one T
  have s0 : ∀ c, 0 ≤ lmax (pool A c) := T1.pool_nonneg
  have l0 : ∀ a, 0 ≤ lmax (A a) := fun a => lmax_nonneg (T1.sym a) (T1.nn a)
  obtain ⟨hmax, m0, m1, -⟩ := exists_relax (t := 0) (γ := γ) T1.p0 s0 l0 hγ zero_lt_one pos
  obtain ⟨hp, p0, p1, p2⟩ := exists_relax (t := 1 / 4) (γ := γ) T1.p0 s0 l0 hγ (by norm_num) pos
  refine ⟨hmax, hp, m0, m1, p0, p1, ?_, p2, fun κ κ1 hκ N N0 => ?_, fun κ k1 k2 Λ Λ0 hΛ N N0 => ?_⟩
  · have k := relax_le (t := 1 / 4) T1.p0 hγ (by norm_num) (by norm_num) p0 ((p1 hp p0).mpr le_rfl) m1
    have e : hmax / (1 - 1 / 4) = 4 / 3 * hmax := by ring
    rwa [e] at k
  · have k := general (m := m) (g := 1 / 2) T sH posH hγ nt (by norm_num) (by norm_num) p0 p1 κ1 hκ N0
      (draws_batches (N := N) (E := E) hQ) draws_start (K := 10) (by norm_num) (by norm_num) (by norm_num)
    refine le_trans (measureReal_mono fun ω hω => ?_) (k.trans (add_le_add (num_batches κ1 N) (num_start _)))
    exact fun ⟨a, b, c, d⟩ => hω ⟨a, b, c, fun h h0 le => keeps_mono posH num_half.1 num_half.2 num_speed (d h h0 le)⟩
  · have e : hmax / (1 + 1 / 4) = 0.8 * hmax := by ring
    have k := not_small (t := 1 / 4) (κ := κ) T1 sH posH hγ nt (by norm_num) pos m0 ((m1 hmax m0).mpr le_rfl) k1
      (by rw [e]; exact k2) N0 (draws_batches (N := N) (E := E) hQ) draws_start 10 Λ0 hΛ
    rw [e] at k
    refine k.trans (le_of_eq ?_)
    ring

end general

section algorithm

variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] {w : ι → ℝ} {ξ : ι → E} {H : E →L[ℝ] E} {m : E} {γ : ℝ}

/-- The law of one batch, two halves of `J` independent draws each from the law `q` on a finite set. -/
noncomputable def batch (J : Type*) [Fintype J] [MeasurableSpace ι] (q : Measure ι) : Measure ((J → ι) × (J → ι)) :=
  (Measure.pi fun _ : J => q).prod (Measure.pi fun _ : J => q)

/-- **The step that the warm-up of the algorithm picks**, as a function of its batches `ω.1` and of the start `ω.2` of ten
steps of power iteration. -/
noncomputable def step {N : ℕ} (ξ : ι → E) (H : E →L[ℝ] E) (γ : ℝ) (ω : (Fin N → (J → ι) × (J → ι)) × E) : ℝ :=
  pick (HalvesRule.both ξ) (HalvesRule.top ξ) γ (est H 10 ω.2) ω.1

/-- The measured rule at the step `h`. -/
def Passes {N : ℕ} (ξ : ι → E) (H : E →L[ℝ] E) (γ : ℝ) (ω : (Fin N → (J → ι) × (J → ι)) × E) (h : ℝ) : Prop :=
  Meas (HalvesRule.both ξ) (HalvesRule.top ξ) γ (est H 10 ω.2) ω.1 h

instance [MeasurableSpace ι] {q : Measure ι} [IsProbabilityMeasure q] : IsProbabilityMeasure (batch J q) := by
  unfold batch; infer_instance

omit [DecidableEq J] in
theorem batch_law [MeasurableSpace ι] {q : Measure ι} [IsProbabilityMeasure q] (hq : ∀ i, q.real {i} = w i)
    (c : (J → ι) × (J → ι)) : (batch J q).real {c} = pp (pr w) c := by
  have one : ∀ β : J → ι, (Measure.pi fun _ : J => q).real {β} = pr w β := fun β => by
    rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
    exact prod_congr rfl fun j _ => hq _
  obtain ⟨c1, c2⟩ := c
  unfold batch pp
  rw [← Set.singleton_prod_singleton, measureReal_prod_prod, one, one]

theorem scale (h : ℝ) : (fun β : J → ι => Rb ξ h β) = fun β : J → ι => h ^ 2 • Rb ξ 1 β := by
  funext β; ext x; exact HalvesRule.Rb_scale h β x

theorem halves (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∑ x, w x • ξ x = 0) (hN : 2 ≤ Fintype.card J) (h : ℝ) :
    Half (pr w) (fun β : J → ι => h ^ 2 • Rb ξ 1 β) (av ξ) h := by
  rw [← scale]; exact half_batch w0 w1 hξ hN

theorem run_chain (hN : 2 ≤ Fintype.card J) (h : ℝ) : HalvesRule.run J w ξ H m h γ =
    chain2 (pr w) (fun β : J → ι => h ^ 2 • Rb ξ 1 β) (av ξ) (3 / 2) H m h (exp (-γ * h)) √(1 - exp (-2 * γ * h)) := by
  funext X k
  rw [HalvesRule.run_eq hN]
  unfold law2
  rw [scale]

/-- `Relax` at `t = 0` is the rule of `thm:step-rule`. -/
theorem relax_zero (h : ℝ) :
    Relax (pr w) (HalvesRule.both (J := J) ξ) (HalvesRule.top ξ) 0 γ h ↔ HalvesRule.Rule J w ξ γ h := by
  unfold Relax HalvesRule.Rule HalvesRule.exc ex
  rw [sub_zero, div_one, div_one]

/-- **`thm:warm-up`.** A Gaussian target `N(m, H⁻¹)` and errors of the scores from a finite set with the law `q` that does not
depend on `x` and is not zero. `hmax` is the largest step that satisfies the step rule with the true means, and `hp ≤ 4/3
hmax` is the largest one if `0.4` and `0.41` are multiplied by `4/3`. At `hp` one of the two means is equal to its threshold.
The warm-up draws `N` batches and a Gaussian start of ten steps of power iteration, and picks the step `ĥ`.
(i) Let `κ > 1` bound the second moment of the contribution of one batch to this mean, relative to the square of the mean.
Except with probability `exp (-N / (32 κ - 29)) + 3.7e-6 √D`, `ĥ` is the largest step that passes the measured rule, it is at
most `hp`, and with every step `h ≤ ĥ` the second moments of the position converge geometrically from every start to one
matrix between `0.716` and `1.267` times `H⁻¹`, and the second moment of `b · v` to a number between `0.716 |b|²` and
`1.767 |b|²`.
(ii) If `κ` bounds the contributions to both means, the second one at `0.8 hmax`, then `ĥ < min (0.8 hmax) (0.4 / √λ_max(H))`
has probability at most `20 (κ - 1) / N`. -/
theorem main [MeasurableSpace ι] [MeasurableSingletonClass ι] {q : Measure ι} [IsProbabilityMeasure q] (w0 : ∀ i, 0 ≤ w i)
    (w1 : ∑ i, w i = 1) (hξ : ∑ x, w x • ξ x = 0) (hN : 2 ≤ Fintype.card J) (hq : ∀ i, q.real {i} = w i)
    (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (hγ : 0 < γ) (tp : 0 < tr w ξ) :
    ∃ hmax hp, 0 < hmax ∧ (∀ h, 0 < h → (HalvesRule.Rule J w ξ γ h ↔ h ≤ hmax)) ∧
      0 < hp ∧ (∀ h, 0 < h → (Relax (pr w) (HalvesRule.both (J := J) ξ) (HalvesRule.top ξ) (1 / 4) γ h ↔ h ≤ hp)) ∧
      hp ≤ 4 / 3 * hmax ∧
      (hp ^ 2 * ∑ c, pp (pr w) c * HalvesRule.both (J := J) ξ c = 0.4 / (1 - 1 / 4) ∨
        ∑ β : J → ι, pr w β * ex hp (HalvesRule.top ξ β) = 0.41 * tanh (γ * hp / 2) / (1 - 1 / 4)) ∧
      (∀ κ, 1 < κ →
        (hp ^ 2 * ∑ c, pp (pr w) c * HalvesRule.both (J := J) ξ c = 0.4 / (1 - 1 / 4) ∧
            Spread (pp (pr w)) (HalvesRule.both (J := J) ξ) κ ∨
          ∑ β : J → ι, pr w β * ex hp (HalvesRule.top ξ β) = 0.41 * tanh (γ * hp / 2) / (1 - 1 / 4) ∧
            Spread (pp (pr w)) (ex2 (HalvesRule.top (J := J) ξ) hp) κ) → ∀ N : ℕ, 0 < N →
        (draws N (batch J q) E).real {ω | ¬ (0 < step ξ H γ ω ∧ (∀ h, 0 < h → (Passes ξ H γ ω h ↔ h ≤ step ξ H γ ω)) ∧
          step ξ H γ ω ≤ hp ∧ ∀ h, 0 < h → h ≤ step ξ H γ ω → Keeps m H (HalvesRule.run J w ξ H m h γ) 0.716 1.267 1.767)} ≤
          exp (-(N / (32 * κ - 29))) + 3.7e-6 * √(Module.finrank ℝ E)) ∧
      ∀ κ, Spread (pp (pr w)) (HalvesRule.both (J := J) ξ) κ →
        Spread (pp (pr w)) (ex2 (HalvesRule.top (J := J) ξ) (0.8 * hmax)) κ →
        ∀ Λ, 0 < Λ → (∀ x, ⟪H x, x⟫ ≤ Λ * ‖x‖ ^ 2) → ∀ N : ℕ, 0 < N →
          (draws N (batch J q) E).real {ω | step ξ H γ ω < min (0.8 * hmax) (0.4 / √Λ)} ≤ 20 * (κ - 1) / N := by
  have nt : Nontrivial E := by
    by_contra k
    rw [not_nontrivial_iff_subsingleton] at k
    have : tr w ξ = 0 := sum_eq_zero fun x _ => by rw [Subsingleton.elim (ξ x) 0]; simp
    exact absurd tp (by rw [this]; exact lt_irrefl _)
  have k := family (m := m) (halves (J := J) w0 w1 hξ hN) sH posH hγ nt (HalvesRule.mean_pos w0 w1 hξ hN tp)
    (batch_law (J := J) hq)
  simp only [← run_chain hN] at k
  obtain ⟨hmax, hp, m0, m1, k⟩ := k
  exact ⟨hmax, hp, m0, fun h h0 => (relax_zero h).symm.trans (m1 h h0), k⟩

end algorithm

section finite

open BatchNoReplace

variable {J : Type*} [Fintype J] [DecidableEq J] {D : Type*} [Fintype D] [DecidableEq D] {ξ : D → E} {H : E →L[ℝ] E} {m : E}
  {γ : ℝ}

/-- **`thm:warm-up` for halves without replacement.** The errors `ξ` belong to finitely many data points, every half consists of
`card J` different points, all choices are equally likely, and the estimates have the factor `1 - card J / card D`. -/
theorem main_finite [MeasurableSpace ((J ↪ D) × (J ↪ D))] [MeasurableSingletonClass ((J ↪ D) × (J ↪ D))]
    {Q : Measure ((J ↪ D) × (J ↪ D))} [IsProbabilityMeasure Q] (hQ : ∀ c, Q.real {c} = pp pu c) (hN : 2 ≤ Fintype.card J)
    (hB : Fintype.card J < Fintype.card D) (hξ : ∑ x, ξ x = 0) (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫)
    (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (hγ : 0 < γ) (tp : 0 < tr (un D) ξ) :
    ∃ hmax hp, 0 < hmax ∧ (∀ h, 0 < h → (Rule pu (fun β : J ↪ D => Rw ξ 1 β) γ h ↔ h ≤ hmax)) ∧
      0 < hp ∧ (∀ h, 0 < h → (Relax pu (fun c => lmax (pool (fun β : J ↪ D => Rw ξ 1 β) c))
        (fun β : J ↪ D => lmax (Rw ξ 1 β)) (1 / 4) γ h ↔ h ≤ hp)) ∧ hp ≤ 4 / 3 * hmax ∧
      (hp ^ 2 * ∑ c, pp pu c * lmax (pool (fun β : J ↪ D => Rw ξ 1 β) c) = 0.4 / (1 - 1 / 4) ∨
        ∑ β : J ↪ D, pu β * ex hp (lmax (Rw ξ 1 β)) = 0.41 * tanh (γ * hp / 2) / (1 - 1 / 4)) ∧
      (∀ κ, 1 < κ →
        (hp ^ 2 * ∑ c, pp pu c * lmax (pool (fun β : J ↪ D => Rw ξ 1 β) c) = 0.4 / (1 - 1 / 4) ∧
            Spread (pp pu) (fun c => lmax (pool (fun β : J ↪ D => Rw ξ 1 β) c)) κ ∨
          ∑ β : J ↪ D, pu β * ex hp (lmax (Rw ξ 1 β)) = 0.41 * tanh (γ * hp / 2) / (1 - 1 / 4) ∧
            Spread (pp pu) (ex2 (fun β : J ↪ D => lmax (Rw ξ 1 β)) hp) κ) → ∀ N : ℕ, 0 < N →
        (draws N Q E).real {ω | ¬ (0 < pick (fun c => lmax (pool (fun β : J ↪ D => Rw ξ 1 β) c))
            (fun β : J ↪ D => lmax (Rw ξ 1 β)) γ (est H 10 ω.2) ω.1 ∧
          (∀ h, 0 < h → (Meas (fun c => lmax (pool (fun β : J ↪ D => Rw ξ 1 β) c)) (fun β : J ↪ D => lmax (Rw ξ 1 β)) γ
              (est H 10 ω.2) ω.1 h ↔
            h ≤ pick (fun c => lmax (pool (fun β : J ↪ D => Rw ξ 1 β) c)) (fun β : J ↪ D => lmax (Rw ξ 1 β)) γ
              (est H 10 ω.2) ω.1)) ∧
          pick (fun c => lmax (pool (fun β : J ↪ D => Rw ξ 1 β) c)) (fun β : J ↪ D => lmax (Rw ξ 1 β)) γ
            (est H 10 ω.2) ω.1 ≤ hp ∧
          ∀ h, 0 < h → h ≤ pick (fun c => lmax (pool (fun β : J ↪ D => Rw ξ 1 β) c)) (fun β : J ↪ D => lmax (Rw ξ 1 β)) γ
            (est H 10 ω.2) ω.1 → Keeps m H (BatchNoReplace.law J ξ (3 / 2) H m h γ) 0.716 1.267 1.767)} ≤
          exp (-(N / (32 * κ - 29))) + 3.7e-6 * √(Module.finrank ℝ E)) ∧
      ∀ κ, Spread (pp pu) (fun c => lmax (pool (fun β : J ↪ D => Rw ξ 1 β) c)) κ →
        Spread (pp pu) (ex2 (fun β : J ↪ D => lmax (Rw ξ 1 β)) (0.8 * hmax)) κ →
        ∀ Λ, 0 < Λ → (∀ x, ⟪H x, x⟫ ≤ Λ * ‖x‖ ^ 2) → ∀ N : ℕ, 0 < N →
          (draws N Q E).real {ω | pick (fun c => lmax (pool (fun β : J ↪ D => Rw ξ 1 β) c)) (fun β : J ↪ D => lmax (Rw ξ 1 β)) γ
            (est H 10 ω.2) ω.1 < min (0.8 * hmax) (0.4 / √Λ)} ≤ 20 * (κ - 1) / N := by
  have nt : Nontrivial E := by
    by_contra k
    rw [not_nontrivial_iff_subsingleton] at k
    have : tr (un D) ξ = 0 := sum_eq_zero fun x _ => by rw [Subsingleton.elim (ξ x) 0]; simp
    exact absurd tp (by rw [this]; exact lt_irrefl _)
  have sc : ∀ h : ℝ, (fun β : J ↪ D => Rw ξ h β) = fun β : J ↪ D => h ^ 2 • Rw ξ 1 β := fun h => by
    funext β; exact Rw_scale h _
  have T : ∀ h, Half (pu (J := J) (D := D)) (fun β : J ↪ D => h ^ 2 • Rw ξ 1 β) (fun β => av ξ β) h := fun h => by
    rw [← sc]; exact half hN hB.le hξ h
  have pos : 0 < ∑ c, pp pu c * lmax (pool (fun β : J ↪ D => Rw ξ 1 β) c) := by
    obtain ⟨i, -, hi⟩ : ∃ i ∈ univ, 0 < un D i * ‖ξ i‖ ^ 2 := by
      by_contra k
      push_neg at k
      exact absurd (sum_nonpos k) (not_le.mpr tp)
    have wi : 0 < un D i := by
      rcases (un_nonneg i).lt_or_eq with k | k
      · exact k
      · rw [← k, zero_mul] at hi; exact absurd hi (lt_irrefl _)
    have ni : 0 < ‖ξ i‖ ^ 2 := by
      by_contra k
      have := mul_nonpos_of_nonneg_of_nonpos wi.le (not_lt.mp k)
      linarith
    have c : 0 < ⟪Cv (un D) ξ (ξ i), ξ i⟫ := by
      rw [Cv_form]
      refine lt_of_lt_of_le ?_ (single_le_sum (f := fun x => un D x * ⟪ξ x, ξ i⟫ ^ 2)
        (fun x _ => mul_nonneg (un_nonneg x) (sq_nonneg _)) (mem_univ i))
      rw [real_inner_self_eq_norm_sq]
      positivity
    have he : 0 < ∑ β : J ↪ D, pu β * ⟪Rw ξ 1 β (ξ i), ξ i⟫ := by
      rw [half_cov hN hB.le hξ, Zc_apply, real_inner_smul_left]
      have J0 : (0 : ℝ) < Fintype.card J := by exact_mod_cast (by omega : 0 < Fintype.card J)
      have JD : (Fintype.card J : ℝ) < Fintype.card D := by exact_mod_cast hB
      have D1 : (0 : ℝ) < Fintype.card D - 1 := by
        have : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hN
        linarith
      have DJ : (0 : ℝ) < Fintype.card D - Fintype.card J := by linarith
      positivity
    have a := he.trans_le ((half_one T).rule_mean le_rfl (ξ i))
    by_contra k
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp k) (sq_nonneg ‖ξ i‖)
    linarith
  have k := family (m := m) T sH posH hγ nt pos hQ
  have run : ∀ h, chain2 (pu (J := J) (D := D)) (fun β : J ↪ D => h ^ 2 • Rw ξ 1 β) (fun β => av ξ β) (3 / 2) H m h
      (exp (-γ * h)) √(1 - exp (-2 * γ * h)) = BatchNoReplace.law J ξ (3 / 2) H m h γ := fun h => by
    funext X k
    unfold BatchNoReplace.law
    rw [sc]
  simp only [run] at k
  obtain ⟨hmax, hp, m0, m1, k⟩ := k
  refine ⟨hmax, hp, m0, fun h h0 => Iff.trans ?_ (m1 h h0), k⟩
  unfold Relax Rule BatchNoReplace.excess ex
  rw [sub_zero, div_one, div_one]

end finite

end RTS.WarmUp
