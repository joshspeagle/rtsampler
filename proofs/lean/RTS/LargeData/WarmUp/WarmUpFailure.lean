import RTS.LargeData.WarmUp.HeatAboveCap

/-!
# How often the automatic step is too long

This file belongs to `thm:automatic` of the thermostat paper and to part (ii) of `thm:s-automatic` in its Online Supplement.

The step `ĥ` of `alg:step` is the largest one that satisfies three measured conditions. Let `h₊` be the largest step that satisfies the
condition `eq:safe` for the true means. If `ĥ` is longer than `h₊`, then the averages over the `R` batches satisfy the last two measured
conditions at `h₊`. We say that the averages look safe there (`Looks`), and `failure` is the probability `p₊` of this event.

* `looks_of_lt`: the averages look safe at every step below `ĥ`.
* `rarely_long`: part (ii), the step is at most `h₊` and `ĥ² H ≤ 1/2`, except with a probability of at most `p₊ + 3.7 · 10⁻⁶ √D`.

Parts (iii) and (iv) are in `Paper/Thermostat/WarmUpRisk.lean`.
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

end RTS.SafeStep
