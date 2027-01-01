import RTS.LargeData.WarmUp.SafeStepCovariance

/-!
# How often the automatic step is too long or too short

This file belongs to `thm:automatic` of the paper on mini-batches and to parts (ii) to (iv) of `thm:s-automatic` in its first online appendix.

The step `ĥ` of `alg:step` is the largest one that satisfies three measured conditions. Let `h₊` be the largest step that satisfies the condition `Safe` for the true means. If `ĥ`
is longer than `h₊`, then the averages over the `R` batches satisfy the last two measured conditions at `h₊`. We say that the averages look safe there (`Looks`), and `failure` is the
probability `p₊` of this event.

* `looks_of_lt`: the averages look safe at every step below `ĥ`.
* `rarely_long`: part (ii), the step is at most `h₊` and `ĥ² H ≤ 1/2`, except with a probability of at most `p₊ + 3.7 · 10⁻⁶ √D`.
* `failure_power`: part (iii), one batch with a large excess is enough to violate the measured condition, so `p₊ ≤ (1 - q)^R`.
* `failure_exp`: part (iii), the bound `p₊ ≤ exp (-R / (32 χ - 29))` with the moment ratio `χ` of the number that is an equality at `h₊`.
* `rarely_short`: part (iv), a lower bound for the step.
* `automatic`: **all parts for the algorithm.**
-/

open MeasureTheory ProbabilityTheory Finset Real Filter Topology
open RTS.CutSharp RTS.AlgoTwo RTS.BatchVar RTS.NoiseLimit RTS.NfxForm RTS.WarmRule RTS.WarmBounds RTS.WarmPower
open RTS.WarmUp (draws draws_batches draws_start batch)
open scoped RealInnerProductSpace

namespace RTS.SafeStep

/-! ### The averages look safe -/

section looks

variable {Ω : Type*} {R : ℕ} {s : Ω × Ω → ℝ} {l : Ω → ℝ} {γ ρ h : ℝ}

/-- **The averages over the batches `b` look safe at the step `h`**: they satisfy the last two measured conditions. The numbers `s` and `l` are the largest eigenvalues of the mean
estimate of a batch and of the estimate from a half, at the step one. -/
def Looks (s : Ω × Ω → ℝ) (l : Ω → ℝ) (γ h : ℝ) (b : Fin R → Ω × Ω) : Prop :=
  h ^ 2 * mn s b ≤ 0.4 ∧ mn (ex2 l h) b ≤ 0.41 * tanh (γ * h / 2)

/-- The property passes to smaller steps (`eq:s-shrink`). -/
theorem Looks.shrink (s0 : ∀ c, 0 ≤ s c) (l0 : ∀ a, 0 ≤ l a) (hγ : 0 < γ) {h' : ℝ} (h0 : 0 < h') (le : h' ≤ h) {b : Fin R → Ω × Ω}
    (k : Looks s l γ h b) : Looks s l γ h' b := by
  have a : ∀ g : ℝ, 0 < g → (Looks s l γ g b ↔ AlgoRuleStep.Ok (fun _ : Fin R => (R : ℝ)⁻¹) (fun r => s (b r)) (fun _ : Fin R × Bool => (2 * R : ℝ)⁻¹)
      (fun x => l (bif x.2 then (b x.1).1 else (b x.1).2)) γ g) := fun g g0 => by
    have cap : g ≤ 0.4 / √((0.4 / g) ^ 2) := by rw [sqrt_sq (by positivity)]; apply le_of_eq; field_simp
    have q := meas_ok (s := s) (l := l) (γ := γ) (ρ := (0.4 / g) ^ 2) b g
    exact ⟨fun k => (q.mp ⟨cap, k⟩).2, fun k => (q.mpr ⟨cap, k⟩).2⟩
  exact (a h' h0).mpr (AlgoRuleStep.mono (fun _ => by positivity) (fun r => s0 _) (fun _ => by positivity) (fun x => l0 _) hγ h0 le
    ((a h (h0.trans_le le)).mp k))

/-- **If the picked step is longer than `h`, the averages look safe at `h`.** -/
theorem looks_of_lt (s0 : ∀ c, 0 ≤ s c) (l0 : ∀ a, 0 ≤ l a) (hγ : 0 < γ) (h0 : 0 < h) {b : Fin R → Ω × Ω} (lt : h < pick s l γ ρ b) :
    Looks s l γ h b := by
  have ne : {h | 0 < h ∧ Meas s l γ ρ b h}.Nonempty := by
    by_contra k
    rw [Set.not_nonempty_iff_eq_empty] at k
    rw [pick, k, Real.sSup_empty] at lt
    linarith
  obtain ⟨h', ⟨-, hm⟩, lt'⟩ := exists_lt_of_lt_csSup ne lt
  exact Looks.shrink s0 l0 hγ h0 lt'.le hm.2

variable [MeasurableSpace (Ω × Ω)]

/-- **The number `p₊`**: the probability that the averages over `R` independent batches with the law `Q` look safe at the step `h`. -/
noncomputable def failure (Q : Measure (Ω × Ω)) (s : Ω × Ω → ℝ) (l : Ω → ℝ) (γ : ℝ) (R : ℕ) (h : ℝ) : ℝ :=
  (Measure.pi fun _ : Fin R => Q).real {b | Looks s l γ h b}

/-- The direction of the power iteration does not matter for `p₊`. -/
theorem failure_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Q : Measure (Ω × Ω)) [IsProbabilityMeasure Q] : failure Q s l γ R h = (draws R Q E).real {ω | Looks s l γ h ω.1} := by
  have e : {ω : (Fin R → Ω × Ω) × E | Looks s l γ h ω.1} = {b | Looks s l γ h b} ×ˢ Set.univ := by ext ω; simp
  rw [failure, draws, e, measureReal_prod_prod, probReal_univ, mul_one]

/-- **`thm:s-automatic`(iii), first bound.** If an average of nonnegative numbers is at most `M`, each of them is at most `R M`. So one batch with a large excess is enough to
violate the measured condition, and `p₊` is at most the probability that no such batch occurs. -/
theorem failure_power [MeasurableSingletonClass (Ω × Ω)] [Finite Ω] (Q : Measure (Ω × Ω)) [IsProbabilityMeasure Q] (R : ℕ) :
    failure Q s l γ R h ≤ (1 - Q.real {c | 0.41 * R * tanh (γ * h / 2) < ex2 l h c}) ^ R := by
  have one : Q.real {c | ex2 l h c ≤ 0.41 * R * tanh (γ * h / 2)} = 1 - Q.real {c | 0.41 * R * tanh (γ * h / 2) < ex2 l h c} := by
    rw [← probReal_compl_eq_one_sub MeasurableSet.of_discrete]
    congr 1; ext c; simp
  have sub : {b : Fin R → Ω × Ω | Looks s l γ h b} ⊆ Set.univ.pi fun _ => {c | ex2 l h c ≤ 0.41 * R * tanh (γ * h / 2)} := fun b hb r _ => by
    have R0 : (0 : ℝ) < R := by exact_mod_cast r.pos
    have k : (∑ r, ex2 l h (b r)) / R ≤ 0.41 * tanh (γ * h / 2) := hb.2
    rw [div_le_iff₀ R0] at k
    have q := single_le_sum (f := fun r => ex2 l h (b r)) (fun r _ => ex2_nonneg l h _) (mem_univ r)
    change ex2 l h (b r) ≤ _
    linarith
  refine (measureReal_mono sub).trans (le_of_eq ?_)
  rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod, prod_const, card_univ, Fintype.card_fin, ← one]
  rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : E →L[ℝ] E} {hp : ℝ}
  {Q : Measure (Ω × Ω)} [IsProbabilityMeasure Q]

/-! ### The step is rarely too long -/

/-- **`thm:s-automatic`(ii).** Except with a probability of at most `p₊ + 3.7 · 10⁻⁶ √D` the picked step exists, it is the largest one that satisfies the measured conditions, it is
at most `h₊`, and `ĥ² H ≤ 1/2`. The numbers `s` and `l` of the batches are any functions that are not negative, and the batches have any law `Q`. -/
theorem rarely_long (s0 : ∀ c, 0 ≤ s c) (l0 : ∀ a, 0 ≤ l a) (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (hγ : 0 < γ) (nt : Nontrivial E) (p0 : 0 < hp) (R : ℕ) :
    (draws R Q E).real {ω | ¬ (0 < pick s l γ (est H 10 ω.2) ω.1 ∧
      (∀ h, 0 < h → (Meas s l γ (est H 10 ω.2) ω.1 h ↔
        h ≤ pick s l γ (est H 10 ω.2) ω.1)) ∧
      pick s l γ (est H 10 ω.2) ω.1 ≤ hp ∧
      ∀ x, pick s l γ (est H 10 ω.2) ω.1 ^ 2 * ⟪H x, x⟫ ≤ 1 / 2 * ‖x‖ ^ 2)} ≤
      failure Q s l γ R hp + 3.7e-6 * √(Module.finrank ℝ E) := by
  obtain ⟨Λ, e, he, hHe, hΛ⟩ := exists_top sH
  obtain ⟨n, hn⟩ : ∃ n, Module.finrank ℝ E = n + 1 := Nat.exists_eq_succ_of_ne_zero Module.finrank_pos.ne'
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = (0.16 / (1 / 2)) ^ (2 * 10 + 2) := ⟨_, rfl⟩
  have σ0 : 0 ≤ σ := by rw [hσ]; positivity
  have σ3 : σ ≤ 1 / 3 := by rw [hσ]; norm_num
  have hz : HasLaw (fun ω : (Fin R → Ω × Ω) × E => ω.2) (stdGaussian E) (draws R Q E) := draws_start
  have B : (draws R Q E).real {ω | ω.2 = 0 ∨ ⟪ω.2, e⟫ ^ 2 < σ * ‖ω.2‖ ^ 2} ≤ 3.7e-6 * √(Module.finrank ℝ E) := by
    have ms : MeasurableSet {x : E | x = 0 ∨ ⟪x, e⟫ ^ 2 < σ * ‖x‖ ^ 2} := by
      have a : MeasurableSet {x : E | ⟪x, e⟫ ^ 2 < σ * ‖x‖ ^ 2} := measurableSet_lt (by fun_prop) (by fun_prop)
      exact (measurableSet_singleton (0 : E)).union a
    have k := bad_start hn he σ0 σ3
    rw [← hz.map_eq, Measure.map_apply_of_aemeasurable hz.aemeasurable ms] at k
    have j := ENNReal.toReal_mono ENNReal.ofReal_ne_top k
    rw [ENNReal.toReal_ofReal (sqrt_nonneg _)] at j
    have i := WarmUp.num_start (n + 1)
    rw [← hσ] at i
    push_cast at i
    rw [hn]; push_cast
    exact le_trans j i
  rw [failure_eq (E := E)]
  refine le_trans (measureReal_mono fun ω hω => ?_) ((measureReal_union_le _ _).trans (add_le_add le_rfl B))
  by_contra k
  rw [Set.mem_union, not_or] at k
  obtain ⟨k1, k2⟩ := k
  have k3 : ω.2 ≠ 0 ∧ σ * ‖ω.2‖ ^ 2 ≤ ⟪ω.2, e⟫ ^ 2 := ⟨fun q => k2 (Or.inl q), not_lt.mp fun q => k2 (Or.inr q)⟩
  have ρ0 := (est_spec sH posH he hHe hΛ 10 k3.1).1
  obtain ⟨p, q⟩ := pick_spec (γ := γ) s0 l0 hγ ρ0 ω.1
  refine hω ⟨p, q, not_lt.mp fun c => k1 (looks_of_lt s0 l0 hγ p0 c), fun x => ?_⟩
  have c := curvature sH posH he hHe hΛ 10 k3.1 (by norm_num : (0 : ℝ) < 1 / 2) p ((q _ p).mpr le_rfl).1 (by rw [← hσ]; exact k3.2)
  calc _ ≤ _ ^ 2 * (Λ * ‖x‖ ^ 2) := mul_le_mul_of_nonneg_left (hΛ x) (sq_nonneg _)
    _ = _ ^ 2 * Λ * ‖x‖ ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right c (sq_nonneg _)

end looks

/-! ### The probability `p₊` -/

section general

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} {A : Ω → E →L[ℝ] E} {v : Ω → E} {H : E →L[ℝ] E} {γ hp hm χ : ℝ} {R : ℕ}

/-- The number `½ ∑ₐ w · (X_a - X̂_a) w` of the batch `c`, which is the excess in the direction `w`. -/
noncomputable def along (A : Ω → E →L[ℝ] E) (h : ℝ) (w : E) (c : Ω × Ω) : ℝ := (removed (A c.1) h w + removed (A c.2) h w) / 2

/-- The mean of the average over the two halves. -/
theorem mean_pair (p1 : ∑ a, μ a = 1) (f : Ω → ℝ) : ∑ c, pp μ c * ((f c.1 + f c.2) / 2) = ∑ a, μ a * f a := by
  have e : ∀ c : Ω × Ω, pp μ c * ((f c.1 + f c.2) / 2) = 1 / 2 * (μ c.2 * (μ c.1 * f c.1)) + 1 / 2 * (μ c.1 * (μ c.2 * f c.2)) := fun c => by
    unfold pp; ring
  have a : ∑ c : Ω × Ω, μ c.2 * (μ c.1 * f c.1) = ∑ a, μ a * f a := by
    rw [Fintype.sum_prod_type, sum_comm]
    simp only [← mul_sum, ← sum_mul, p1, one_mul]
  have b : ∑ c : Ω × Ω, μ c.1 * (μ c.2 * f c.2) = ∑ a, μ a * f a := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum, ← sum_mul, p1, one_mul]
  simp only [e, sum_add_distrib, ← mul_sum, a, b]
  ring

variable (T : Half μ A v 1)
include T

theorem mean_along (h : ℝ) (w : E) : ∑ c, pp μ c * along A h w c = lost μ A h w := mean_pair T.p1 fun a => removed (A a) h w

/-- In the direction of a unit vector the excess is at most the excess of the largest eigenvalue. -/
theorem along_le {w : E} (hw : ‖w‖ = 1) (h : ℝ) (c : Ω × Ω) : along A h w c ≤ ex2 (fun a => lmax (A a)) h c := by
  have a := removed_le (T.sym c.1) h w
  have b := removed_le (T.sym c.2) h w
  rw [hw, one_pow, mul_one] at a b
  unfold along ex2
  linarith

theorem along_nonneg (h : ℝ) (w : E) (c : Ω × Ω) : 0 ≤ along A h w c := by
  have a := removed_nonneg (T.sym c.1) h w
  have b := removed_nonneg (T.sym c.2) h w
  unfold along; linarith

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace (Ω × Ω)] [MeasurableSingletonClass (Ω × Ω)] {Q : Measure (Ω × Ω)} [IsProbabilityMeasure Q]

omit [MeasurableSpace E] [BorelSpace E] in
/-- **`thm:s-automatic`(iii), second bound.** At `h₊` one of the two conditions in `Safe` is an equality. Let `χ > 1` bound the second moment of the number of one batch in this
condition relative to the square of its mean. This number is `λ̄` in the first case, and the excess in the direction `w` in the second one. Then `p₊ ≤ exp (-R / (32 χ - 29))`. -/
theorem failure_exp (hγ : 0 < γ) (hQ : ∀ c, Q.real {c} = pp μ c) (p0 : 0 < hp) (χ1 : 1 < χ)
    (number : hp ^ 2 * ∑ c, pp μ c * lmax (pool A c) = 4 / 3 * 0.4 ∧ Spread (pp μ) (fun c => lmax (pool A c)) χ ∨
      ∃ w : E, ‖w‖ = 1 ∧ lost μ A hp w = 0.03 * kept μ A hp w + 4 / 3 * (0.41 * tanh (γ * hp / 2)) ∧ Spread (pp μ) (along A hp w) χ) (R : ℕ) :
    failure Q (fun c => lmax (pool A c)) (fun a => lmax (A a)) γ R hp ≤ exp (-(R / (32 * χ - 29))) := by
  rw [failure_eq (E := ℝ)]
  rcases Nat.eq_zero_or_pos R with r0 | r0
  · subst r0; simp
  have R0 : (0 : ℝ) < R := by exact_mod_cast r0
  have D := draws_batches (N := R) (E := ℝ) hQ
  have tp : 0 < tanh (γ * hp / 2) := tanh_pos (by positivity)
  refine le_trans ?_ (WarmUp.num_batches χ1 R)
  rcases number with ⟨eq, sp⟩ | ⟨w, w1, eq, sp⟩
  · have pos : 0 < ∑ c, pp μ c * lmax (pool A c) := by
      have : 0 < hp ^ 2 * ∑ c, pp μ c * lmax (pool A c) := by rw [eq]; norm_num
      exact (pos_iff_pos_of_mul_pos this).mp (by positivity)
    refine le_trans (measureReal_mono fun ω hω => ?_) (D.low T.pool_nonneg χ1 (t := 1 / 4) (by norm_num) pos sp)
    have k : hp ^ 2 * ((∑ r, lmax (pool A (ω.1 r))) / R) ≤ 0.4 := hω.1
    have e : hp ^ 2 * ((1 - 1 / 4) * ∑ c, pp μ c * lmax (pool A c)) = 0.4 := by rw [mul_left_comm, eq]; norm_num
    rw [← e] at k
    have := le_of_mul_le_mul_left k (by positivity)
    rwa [div_le_iff₀ R0, mul_comm] at this
  · have low : 4 / 3 * (0.41 * tanh (γ * hp / 2)) ≤ lost μ A hp w := by rw [eq]; linarith [kept_nonneg T hp w]
    have pos : 0 < ∑ c, pp μ c * along A hp w c := by rw [mean_along T]; exact lt_of_lt_of_le (by positivity) low
    refine le_trans (measureReal_mono fun ω hω => ?_) (D.low (along_nonneg T hp w) χ1 (t := 1 / 4) (by norm_num) pos sp)
    have k : (∑ r, ex2 (fun a => lmax (A a)) hp (ω.1 r)) / R ≤ 0.41 * tanh (γ * hp / 2) := hω.2
    rw [div_le_iff₀ R0] at k
    have j : ∑ r, along A hp w (ω.1 r) ≤ ∑ r, ex2 (fun a => lmax (A a)) hp (ω.1 r) := sum_le_sum fun r _ => along_le T w1 hp _
    change ∑ r, along A hp w (ω.1 r) ≤ R * ((1 - 1 / 4) * ∑ c, pp μ c * along A hp w c)
    rw [mean_along T]
    have i := mul_le_mul_of_nonneg_left low R0.le
    linarith

/-! ### The step is rarely too short -/

/-- **`thm:s-automatic`(iv).** The step `hm` satisfies the last two conditions of `thm:rule` for the true means, `χ` bounds the moment ratio of `λ̄`, and `Λ` bounds the curvature.
The picked step is shorter than `min (0.8 hm) (0.4 / √Λ)` with a probability of at most `4 (χ - 1) / R + R tanh (γ hm / 2)`. -/
theorem rarely_short (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (hγ : 0 < γ) (nt : Nontrivial E)
    (hQ : ∀ c, Q.real {c} = pp μ c) (pos : 0 < ∑ c, pp μ c * lmax (pool A c)) (m0 : 0 < hm)
    (rule : Relax μ (fun c => lmax (pool A c)) (fun a => lmax (A a)) 0 γ hm) (sp : Spread (pp μ) (fun c => lmax (pool A c)) χ) (hR : 0 < R)
    {Λ : ℝ} (Λ0 : 0 < Λ) (hΛ : ∀ x, ⟪H x, x⟫ ≤ Λ * ‖x‖ ^ 2) :
    (draws R Q E).real {ω | pick (fun c => lmax (pool A c)) (fun a => lmax (A a)) γ (est H 10 ω.2) ω.1 < min (0.8 * hm) (0.4 / √Λ)} ≤
      4 * (χ - 1) / R + R * tanh (γ * hm / 2) := by
  have s0 : ∀ c, 0 ≤ lmax (pool A c) := T.pool_nonneg
  have l0 : ∀ a, 0 ≤ lmax (A a) := fun a => lmax_nonneg (T.sym a) (T.nn a)
  have R0 : (0 : ℝ) < R := by exact_mod_cast hR
  have D := draws_batches (N := R) (E := E) hQ
  have χ0 : 0 ≤ χ - 1 := by
    have := spread_one (fun c => mul_nonneg (T.p0 _) (T.p0 _)) (pp_sum T.p1) pos sp
    linarith
  obtain ⟨r1, r2⟩ := rule
  simp only [sub_zero, div_one] at r1 r2
  obtain ⟨M, hM⟩ : ∃ M, M = ∑ c, pp μ c * lmax (pool A c) := ⟨_, rfl⟩
  obtain ⟨h', hh⟩ : ∃ h', h' = 0.8 * hm := ⟨_, rfl⟩
  have h'0 : 0 < h' := by rw [hh]; positivity
  rw [← hh]
  -- the power iteration
  have nul : (draws R Q E).real {ω | ω.2 = 0} = 0 := by
    have hz : HasLaw (fun ω : (Fin R → Ω × Ω) × E => ω.2) (stdGaussian E) (draws R Q E) := draws_start
    have k : stdGaussian E {(0 : E)} = 0 := RadialFreq.absCont (measure_singleton (0 : E))
    rw [← hz.map_eq, Measure.map_apply_of_aemeasurable hz.aemeasurable (measurableSet_singleton 0)] at k
    rw [measureReal_def]
    exact (ENNReal.toReal_eq_zero_iff _).mpr (Or.inl k)
  -- Chebyshev's inequality for the first condition
  obtain ⟨c1, hc1⟩ : ∃ c1, c1 = 0.4 / h' ^ 2 := ⟨_, rfl⟩
  have g1 : 25 / 16 * M ≤ c1 := by
    rw [hc1, le_div_iff₀ (by positivity), hh, hM]
    calc _ = hm ^ 2 * ∑ c, pp μ c * lmax (pool A c) := by ring
      _ ≤ _ := r1
  have M0 : 0 < M := by rw [hM]; exact pos
  have e1 := D.high hR (f := fun c => lmax (pool A c)) (c := c1) (V := (χ - 1) * M ^ 2) (by rw [← hM]; linarith)
    (by unfold Spread at sp; rw [← hM] at sp ⊢; linarith)
  rw [← hM] at e1
  have f1 : (χ - 1) * M ^ 2 / (R * (c1 - M) ^ 2) ≤ 4 * (χ - 1) / R := by
    have : (χ - 1) * M ^ 2 / (R * (c1 - M) ^ 2) ≤ (χ - 1) * M ^ 2 / (R * (1 / 2 * M) ^ 2) := by gcongr; linarith
    refine this.trans (le_of_eq ?_)
    field_simp; norm_num
  -- Markov's inequality for the excess of one batch at `hm`
  have e2 : ∀ r : Fin R, (draws R Q E).real {ω | 0.421875 ≤ ex2 (fun a => lmax (A a)) hm (ω.1 r)} ≤ tanh (γ * hm / 2) := fun r => by
    have k := mul_meas_ge_le_integral_of_nonneg (μ := draws R Q E) (f := fun ω => ex2 (fun a => lmax (A a)) hm (ω.1 r))
      (.of_forall fun ω => ex2_nonneg _ _ _) ((D.memLp (ex2 (fun a => lmax (A a)) hm) r).integrable (by norm_num)) 0.421875
    rw [D.mean (ex2 (fun a => lmax (A a)) hm) r, mean_half T.p1] at k
    have t0 : 0 < tanh (γ * hm / 2) := tanh_pos (by positivity)
    linarith
  have e3 : (draws R Q E).real (⋃ r : Fin R, {ω | 0.421875 ≤ ex2 (fun a => lmax (A a)) hm (ω.1 r)}) ≤ R * tanh (γ * hm / 2) := by
    refine (measureReal_iUnion_fintype_le _).trans ((sum_le_sum fun r _ => e2 r).trans (le_of_eq ?_))
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- if none of these events occurs, the measured conditions hold at the smaller step
  have sub : {ω : (Fin R → Ω × Ω) × E | pick (fun c => lmax (pool A c)) (fun a => lmax (A a)) γ (est H 10 ω.2) ω.1 < min h' (0.4 / √Λ)} ⊆
      ({ω | ω.2 = 0} ∪ {ω | R * c1 < ∑ r, lmax (pool A (ω.1 r))}) ∪ ⋃ r : Fin R, {ω | 0.421875 ≤ ex2 (fun a => lmax (A a)) hm (ω.1 r)} := fun ω lt => by
    by_contra k
    rw [Set.mem_union, Set.mem_union, not_or, not_or, Set.mem_iUnion, not_exists] at k
    obtain ⟨⟨z0, k1⟩, k2⟩ := k
    have z0 : ω.2 ≠ 0 := z0
    have k1 : ∑ r, lmax (pool A (ω.1 r)) ≤ R * c1 := not_lt.mp k1
    obtain ⟨Λ', e, he, hHe, hΛ'⟩ := exists_top sH
    have le : Λ' ≤ Λ := by
      have := hΛ e
      rwa [hHe, real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow, mul_one, mul_one] at this
    obtain ⟨p, q, -⟩ := est_spec sH posH he hHe hΛ' 10 z0
    have q0 : 0 < min h' (0.4 / √Λ) := lt_min h'0 (by positivity)
    have zero : ∀ r, ex2 (fun a => lmax (A a)) h' (ω.1 r) = 0 := fun r => by
      have j : ex2 (fun a => lmax (A a)) hm (ω.1 r) < 0.421875 := not_le.mp (k2 r)
      have n1 := ex_nonneg hm (lmax (A (ω.1 r).1))
      have n2 := ex_nonneg hm (lmax (A (ω.1 r).2))
      have small : ∀ x, ex hm x < 0.84375 → ex h' x = 0 := fun x hx => by
        have : hm ^ 2 * x - 3 / 2 ≤ ex hm x := le_max_left _ _
        unfold ex
        refine max_eq_right ?_
        rw [hh]
        nlinarith
      unfold ex2 at j ⊢
      rw [small _ (by linarith), small _ (by linarith)]; norm_num
    have looks : Looks (fun c => lmax (pool A c)) (fun a => lmax (A a)) γ h' ω.1 := by
      constructor
      · have j := (div_le_iff₀ R0).mpr (k1.trans (le_of_eq (mul_comm _ _)))
        calc _ ≤ h' ^ 2 * c1 := by unfold mn; gcongr
          _ = _ := by rw [hc1]; field_simp
      · have : 0 < tanh (γ * h' / 2) := tanh_pos (by positivity)
        unfold mn
        simp only [zero, sum_const_zero, zero_div]
        positivity
    have ok : Meas (fun c => lmax (pool A c)) (fun a => lmax (A a)) γ (est H 10 ω.2) ω.1 (min h' (0.4 / √Λ)) :=
      ⟨(min_le_right _ _).trans (by gcongr; exact q.trans le), looks.shrink s0 l0 hγ q0 (min_le_left _ _)⟩
    exact absurd (((pick_spec s0 l0 hγ p ω.1).2 _ q0).mp ok) (not_le.mpr lt)
  calc _ ≤ _ := measureReal_mono sub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := add_le_add ((measureReal_union_le _ _).trans (add_le_add nul.le (e1.trans f1))) e3
    _ = _ := by rw [zero_add]

end general

/-! ### The algorithm -/

section algorithm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] {w : ι → ℝ} {ξ : ι → E} {H : E →L[ℝ] E} {m : E} {γ : ℝ}

/-- **`thm:s-automatic`.** The target is `N(m, H⁻¹)`, and the errors `ξ i` of the scores have the probabilities `w i`, mean zero, and are not all zero. A half of a batch consists of
the draws `β : J → ι`, and `Rb ξ 1 β` is its estimate at the step one. The warm-up draws `R` batches and the direction of the power iteration, and picks the step
`ĥ = WarmUp.step ξ H γ ω`.

(i) The steps that satisfy `Safe` form an interval `(0, h₊]`. With every step `h ≤ h₊` and `h² H ≤ 1/2` the covariance matrices of the positions converge geometrically from every
start to one matrix between `0.716` and `1.267` times `H⁻¹` (`CovKeeps`). The same is true for their second moments around the mode, and those of `b · v` converge to a number between
`0.716 |b|²` and `1.767 |b|²` (`Keeps`).
(ii) Except with a probability of at most `p₊ + 3.7 · 10⁻⁶ √D` the step `ĥ` is the largest one that satisfies the measured conditions, `ĥ ≤ h₊` and `ĥ² H ≤ 1/2`.
(iii) `p₊ ≤ (1 - q)^R` with the probability `q` that the excess of one batch at `h₊` is larger than `0.41 R tanh (γ h₊ / 2)`. At `h₊` one of the two conditions is an equality, the
second one in the direction of a unit vector `e`. If `χ > 1` bounds the moment ratio of the number of one batch in this condition, then `p₊ ≤ exp (-R / (32 χ - 29))`.
(iv) The largest step `hmax` that satisfies the last two conditions of `thm:rule` is at most `h₊`. If `χ` bounds the moment ratio of `λ̄`, then
`ĥ < min (0.8 hmax) (0.4 λ_max(H)^{-1/2})` has a probability of at most `4 (χ - 1) / R + R tanh (γ hmax / 2)`. -/
theorem automatic [MeasurableSpace ι] [MeasurableSingletonClass ι] {q : Measure ι} [IsProbabilityMeasure q] (w0 : ∀ i, 0 ≤ w i)
    (w1 : ∑ i, w i = 1) (hξ : ∑ x, w x • ξ x = 0) (hN : 2 ≤ Fintype.card J) (hq : ∀ i, q.real {i} = w i)
    (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (hγ : 0 < γ) (tp : 0 < tr w ξ) :
    ∃ hmax hp, 0 < hmax ∧ (∀ h, 0 < h → (HalvesRule.Rule J w ξ γ h ↔ h ≤ hmax)) ∧ hmax ≤ hp ∧
      (∀ h, 0 < h → (Safe (pr w) (fun β : J → ι => Rb ξ 1 β) γ h ↔ h ≤ hp)) ∧
      (∀ h, 0 < h → h ≤ hp → (∀ x, h ^ 2 * ⟪H x, x⟫ ≤ 1 / 2 * ‖x‖ ^ 2) →
        CovKeeps m H (HalvesRule.run J w ξ H m h γ) 0.716 1.267 ∧ Keeps m H (HalvesRule.run J w ξ H m h γ) 0.716 1.267 1.767) ∧
      (∀ R : ℕ, (draws R (batch J q) E).real {ω | ¬ (0 < WarmUp.step ξ H γ ω ∧
          (∀ h, 0 < h → (WarmUp.Passes ξ H γ ω h ↔ h ≤ WarmUp.step ξ H γ ω)) ∧ WarmUp.step ξ H γ ω ≤ hp ∧
          ∀ x, WarmUp.step ξ H γ ω ^ 2 * ⟪H x, x⟫ ≤ 1 / 2 * ‖x‖ ^ 2)} ≤
        failure (batch J q) (HalvesRule.both ξ) (HalvesRule.top ξ) γ R hp + 3.7e-6 * √(Module.finrank ℝ E)) ∧
      (∀ R : ℕ, failure (batch J q) (HalvesRule.both ξ) (HalvesRule.top ξ) γ R hp ≤
        (1 - (batch J q).real {c | 0.41 * R * tanh (γ * hp / 2) < ex2 (HalvesRule.top ξ) hp c}) ^ R) ∧
      (hp ^ 2 * ∑ c, pp (pr w) c * HalvesRule.both (J := J) ξ c = 4 / 3 * 0.4 ∧
          (∀ χ, 1 < χ → Spread (pp (pr w)) (HalvesRule.both (J := J) ξ) χ → ∀ R : ℕ,
            failure (batch J q) (HalvesRule.both ξ) (HalvesRule.top ξ) γ R hp ≤ exp (-(R / (32 * χ - 29)))) ∨
        ∃ e : E, ‖e‖ = 1 ∧ lost (pr w) (fun β : J → ι => Rb ξ 1 β) hp e =
            0.03 * kept (pr w) (fun β : J → ι => Rb ξ 1 β) hp e + 4 / 3 * (0.41 * tanh (γ * hp / 2)) ∧
          ∀ χ, 1 < χ → Spread (pp (pr w)) (along (fun β : J → ι => Rb ξ 1 β) hp e) χ → ∀ R : ℕ,
            failure (batch J q) (HalvesRule.both ξ) (HalvesRule.top ξ) γ R hp ≤ exp (-(R / (32 * χ - 29)))) ∧
      ∀ χ, Spread (pp (pr w)) (HalvesRule.both (J := J) ξ) χ → ∀ Λ, 0 < Λ → (∀ x, ⟪H x, x⟫ ≤ Λ * ‖x‖ ^ 2) → ∀ R : ℕ, 0 < R →
        (draws R (batch J q) E).real {ω | WarmUp.step ξ H γ ω < min (0.8 * hmax) (0.4 / √Λ)} ≤ 4 * (χ - 1) / R + R * tanh (γ * hmax / 2) := by
  have nt : Nontrivial E := by
    by_contra k
    rw [not_nontrivial_iff_subsingleton] at k
    have : tr w ξ = 0 := sum_eq_zero fun x _ => by rw [Subsingleton.elim (ξ x) 0]; simp
    exact absurd tp (by rw [this]; exact lt_irrefl _)
  have T := WarmUp.halves (J := J) w0 w1 hξ hN
  have T1 : Half (pr w) (fun β : J → ι => Rb ξ 1 β) (av ξ) 1 := WarmUp.half_one T
  have hQ := WarmUp.batch_law (J := J) hq
  have pos : 0 < ∑ c, pp (pr w) c * HalvesRule.both (J := J) ξ c := HalvesRule.mean_pos w0 w1 hξ hN tp
  obtain ⟨hmax, m0, m1, -⟩ := exists_relax (t := 0) (γ := γ) T1.p0 T1.pool_nonneg (fun a => lmax_nonneg (T1.sym a) (T1.nn a)) hγ zero_lt_one pos
  obtain ⟨hp, p0, p1, p2⟩ := exists_largest T1 hγ pos
  refine ⟨hmax, hp, m0, fun h h0 => (WarmUp.relax_zero h).symm.trans (m1 h h0), (p1 hmax m0).mp (safe_of_rule T1 hγ m0 ((m1 hmax m0).mpr le_rfl)), p1,
    fun h h0 le cur => ?_, fun R => rarely_long T1.pool_nonneg (fun a => lmax_nonneg (T1.sym a) (T1.nn a)) sH posH hγ nt p0 R, fun R => failure_power (batch J q) R, ?_, fun χ sp Λ Λ0 hΛ R hR => ?_⟩
  · rw [WarmUp.run_chain hN]
    exact ⟨((p1 h h0).mpr le).covariance T sH posH hγ h0 cur, ((p1 h h0).mpr le).keeps T sH posH hγ h0 cur⟩
  · rcases p2 with eq | ⟨e, e1, eq⟩
    · exact Or.inl ⟨eq, fun χ χ1 sp R => failure_exp T1 hγ hQ p0 χ1 (Or.inl ⟨eq, sp⟩) R⟩
    · exact Or.inr ⟨e, e1, eq, fun χ χ1 sp R => failure_exp T1 hγ hQ p0 χ1 (Or.inr ⟨e, e1, eq, sp⟩) R⟩
  · exact rarely_short T1 sH posH hγ nt hQ pos m0 ((m1 hmax m0).mpr le_rfl) sp hR Λ0 hΛ

end algorithm

end RTS.SafeStep
