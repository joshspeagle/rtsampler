import Mathlib

/-!
# Rules that choose their batch size: the information bound (paper: `prop:f-batch-tests`)

A sequential rule sees independent terms one at a time. After `n` terms it accepts, rejects or draws the next term, as a function
of the terms so far and of an independent randomization `u`. The number of terms has no upper bound. For two laws `P`, `P'` of a
term with `KL(P | P') ≤ K` and every `c > 0`, the acceptance probabilities `f`, `f'` and the mean number `n` of terms under `P`
satisfy `f log c - (c - 1) f' ≤ K n`.
-/

open MeasureTheory ProbabilityTheory Real Finset InformationTheory
open scoped ENNReal NNReal

namespace RTS.SeqRule

/-- What a rule can do after it has seen some terms. -/
inductive Act
  | accept
  | reject
  | next

instance : MeasurableSpace Act := ⊤

variable {U Y : Type*} [MeasurableSpace U] [MeasurableSpace Y]

/-- The randomization and the first `n` terms of the run `ω = (u, y)`. -/
def hist (n : ℕ) (ω : U × (ℕ → Y)) : U × (Fin n → Y) := (ω.1, fun i => ω.2 i)

@[fun_prop] theorem measurable_hist (n : ℕ) : Measurable (hist n : U × (ℕ → Y) → U × (Fin n → Y)) := by unfold hist; fun_prop

/-- A sequential rule: its decision after `n` terms is a function of the randomization and of these terms. -/
structure Rule (U Y : Type*) [MeasurableSpace U] [MeasurableSpace Y] where
  act : (n : ℕ) → U × (Fin n → Y) → Act
  meas : ∀ n, Measurable (act n)

/-- The law of a run: the randomization has the law `ν`, the terms are independent of it and of each other and have the law
`P`. -/
noncomputable def run (ν : Measure U) (P : Measure Y) [IsProbabilityMeasure P] : Measure (U × (ℕ → Y)) :=
  ν.prod (Measure.infinitePi fun _ : ℕ => P)

instance (ν : Measure U) [IsProbabilityMeasure ν] (P : Measure Y) [IsProbabilityMeasure P] : IsProbabilityMeasure (run ν P) := by
  unfold run; infer_instance

namespace Rule

variable (R : Rule U Y)

/-- The number of terms that the rule draws: the first `n` after which it does not go on, `⊤` if it never stops. -/
noncomputable def N (ω : U × (ℕ → Y)) : ℕ∞ := ⨅ (n : ℕ) (_ : R.act n (hist n ω) ≠ .next), (n : ℕ∞)

/-- The runs that the rule accepts: it goes on until it accepts after some number `n` of terms. -/
def accepts : Set (U × (ℕ → Y)) := {ω | ∃ n, R.act n (hist n ω) = .accept ∧ ∀ k < n, R.act k (hist k ω) = .next}

/-- The acceptance probability when the terms have the law `P`. -/
noncomputable def prob (ν : Measure U) (P : Measure Y) [IsProbabilityMeasure P] : ℝ≥0∞ := run ν P R.accepts

/-- The mean number of terms when they have the law `P`. -/
noncomputable def terms (ν : Measure U) (P : Measure Y) [IsProbabilityMeasure P] : ℝ≥0∞ := ∫⁻ ω, (R.N ω : ℝ≥0∞) ∂run ν P

/-- The runs in which the rule draws at least `n` terms. -/
def reach (n : ℕ) : Set (U × (ℕ → Y)) := {ω | ∀ k < n, R.act k (hist k ω) = .next}

/-- The runs in which the rule draws exactly `n` terms and accepts. -/
def accAt (n : ℕ) : Set (U × (ℕ → Y)) := R.reach n ∩ {ω | R.act n (hist n ω) = .accept}

/-- The runs in which the rule draws exactly `n` terms and rejects. -/
def rejAt (n : ℕ) : Set (U × (ℕ → Y)) := R.reach n ∩ {ω | R.act n (hist n ω) = .reject}

theorem le_N (n : ℕ) (ω : U × (ℕ → Y)) : (n : ℕ∞) ≤ R.N ω ↔ ω ∈ R.reach n := by
  rw [N, le_iInf₂_iff]
  refine ⟨fun h k hk => ?_, fun h k hk => ?_⟩
  · by_contra hn
    exact absurd (Nat.cast_le.mp (h k hn)) (by omega)
  · by_contra hn
    exact hk (h k (by rw [Nat.cast_le] at hn; omega))

theorem accepts_eq : R.accepts = ⋃ n, R.accAt n := by
  ext ω; simp only [accepts, accAt, reach, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff, and_comm]

theorem reach_zero : R.reach 0 = Set.univ := by ext ω; simp [reach]

theorem reach_succ (n : ℕ) : R.reach (n + 1) = R.reach n ∩ {ω | R.act n (hist n ω) = .next} := by
  ext ω
  simp only [reach, Set.mem_setOf_eq, Set.mem_inter_iff]
  refine ⟨fun h => ⟨fun k hk => h k (by omega), h n (by omega)⟩, fun h k hk => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h' | rfl
  exacts [h.1 k h', h.2]

/-- After `n` terms the rule accepts, rejects or goes on. -/
theorem reach_split (n : ℕ) : R.reach n = (R.accAt n ∪ R.rejAt n) ∪ R.reach (n + 1) := by
  ext ω
  rw [reach_succ, accAt, rejAt]
  simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_setOf_eq]
  cases R.act n (hist n ω) <;> simp

theorem disj1 (n : ℕ) : Disjoint (R.accAt n) (R.rejAt n) := by
  rw [Set.disjoint_left]; rintro ω ⟨-, h1⟩ ⟨-, h2⟩
  simp only [Set.mem_setOf_eq] at h1 h2; rw [h1] at h2; cases h2

theorem disj2 (n : ℕ) : Disjoint (R.accAt n ∪ R.rejAt n) (R.reach (n + 1)) := by
  rw [Set.disjoint_left]; rintro ω h h3
  rw [reach_succ] at h3
  have h2 := h3.2
  rcases h with h1 | h1 <;> have h1 := h1.2 <;> simp only [Set.mem_setOf_eq] at h1 h2 <;> rw [h1] at h2 <;> cases h2

theorem accAt_disjoint : Pairwise (Function.onFun Disjoint R.accAt) := by
  have key : ∀ i j, i < j → Disjoint (R.accAt i) (R.accAt j) := fun i j h => by
    rw [Set.disjoint_left]; rintro ω ⟨-, h1⟩ ⟨h2, -⟩
    have := h2 i h
    simp only [Set.mem_setOf_eq] at h1; rw [h1] at this; cases this
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  exacts [key i j h, (key j i h).symm]

/-! ### What is known after `n` terms -/

end Rule

/-- The events that the randomization and the first `n` terms determine. -/
def past (n : ℕ) : MeasurableSpace (U × (ℕ → Y)) :=
  MeasurableSpace.comap (hist n) (inferInstanceAs (MeasurableSpace (U × (Fin n → Y))))

theorem past_le (n : ℕ) : (past n : MeasurableSpace (U × (ℕ → Y))) ≤ Prod.instMeasurableSpace := (measurable_hist n).comap_le

theorem past_mono {k n : ℕ} (h : k ≤ n) : (past k : MeasurableSpace (U × (ℕ → Y))) ≤ past n := by
  have e : (hist k : U × (ℕ → Y) → _) = (fun p : U × (Fin n → Y) => (p.1, fun i : Fin k => p.2 (Fin.castLE h i))) ∘ hist n := rfl
  rw [past, past, e, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (Measurable.comap_le (by fun_prop))

namespace Rule

variable (R : Rule U Y)

theorem past_act (n : ℕ) (a : Act) : MeasurableSet[past n] {ω : U × (ℕ → Y) | R.act n (hist n ω) = a} :=
  ⟨R.act n ⁻¹' {a}, R.meas n trivial, rfl⟩

theorem past_reach_succ (n : ℕ) : MeasurableSet[past n] (R.reach (n + 1)) := by
  induction n with
  | zero => rw [reach_succ, reach_zero, Set.univ_inter]; exact R.past_act 0 _
  | succ n ih => rw [reach_succ]; exact (past_mono n.le_succ _ ih).inter (R.past_act _ _)

theorem past_reach (n : ℕ) : MeasurableSet[past n] (R.reach n) := by
  cases n with
  | zero => rw [reach_zero]; exact MeasurableSet.univ
  | succ n => exact past_mono n.le_succ _ (R.past_reach_succ n)

theorem past_accAt (n : ℕ) : MeasurableSet[past n] (R.accAt n) := (R.past_reach n).inter (R.past_act n _)

theorem past_rejAt (n : ℕ) : MeasurableSet[past n] (R.rejAt n) := (R.past_reach n).inter (R.past_act n _)

theorem measurableSet_accepts : MeasurableSet R.accepts := by
  rw [accepts_eq]; exact MeasurableSet.iUnion fun n => past_le n _ (R.past_accAt n)

/-- The number of terms is the number of times that the rule goes on. -/
theorem N_eq_tsum (ω : U × (ℕ → Y)) : (R.N ω : ℝ≥0∞) = ∑' n, (R.reach (n + 1)).indicator 1 ω := by
  have h : ∀ n, (R.reach (n + 1)).indicator (1 : U × (ℕ → Y) → ℝ≥0∞) ω = if ((n + 1 : ℕ) : ℕ∞) ≤ R.N ω then 1 else 0 :=
      fun n => by
    by_cases hn : ω ∈ R.reach (n + 1)
    · rw [Set.indicator_of_mem hn, ite_eq_left ((R.le_N _ _).mpr hn)]; rfl
    · rw [Set.indicator_of_notMem hn, ite_eq_right fun h => hn ((R.le_N _ _).mp h)]
  rw [tsum_congr h]
  generalize R.N ω = m
  induction m using ENat.recTopCoe with
  | top =>
    have : ∀ n : ℕ, (if ((n + 1 : ℕ) : ℕ∞) ≤ ⊤ then (1 : ℝ≥0∞) else 0) = 1 := fun n => ite_eq_left le_top
    rw [tsum_congr this, ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero]; rfl
  | coe m =>
    have h1 : ∀ n : ℕ, n ∉ range m → (if ((n + 1 : ℕ) : ℕ∞) ≤ (m : ℕ∞) then (1 : ℝ≥0∞) else 0) = 0 := fun n hn =>
      ite_eq_right fun h => hn (mem_range.mpr (Nat.cast_le.mp h))
    have h2 : ∀ n ∈ range m, (if ((n + 1 : ℕ) : ℕ∞) ≤ (m : ℕ∞) then (1 : ℝ≥0∞) else 0) = 1 := fun n hn =>
      ite_eq_left (Nat.cast_le.mpr (mem_range.mp hn))
    rw [tsum_eq_sum h1, sum_congr rfl h2, sum_const, card_range, nsmul_one, ENat.toENNReal_coe]

theorem terms_eq (ν : Measure U) (P : Measure Y) [IsProbabilityMeasure P] : R.terms ν P = ∑' n, run ν P (R.reach (n + 1)) := by
  have m : ∀ n, MeasurableSet (R.reach (n + 1)) := fun n => past_le n _ (R.past_reach_succ n)
  simp only [terms, N_eq_tsum]
  rw [lintegral_tsum fun n => (measurable_one.indicator (m n)).aemeasurable]
  exact tsum_congr fun n => lintegral_indicator_one (m n)

end Rule

end RTS.SeqRule
