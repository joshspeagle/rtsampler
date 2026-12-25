import RTS.Concentration.FullRefreshes.CycleTrajectoryHighDim

/-!
# The refreshed chain in high dimension at a fixed step (paper: `ass:F`)

`limit_D`: the joint law of the endpoints and of the values inside `n + 1` consecutive trajectories of `r` coordinates of the
stationary refreshed chain converges, as `D → ∞`, to the law of a stationary chain on `ℝ^r` whose components move by the linear
chain `e:limitchain` from fresh standard normal velocities. The components share the numbers of steps.
-/

open MeasureTheory Measure Real ProbabilityTheory Matrix Filter Topology
open scoped RealInnerProductSpace ENNReal

set_option linter.unusedSectionVars false

namespace RTS.CoordRefreshLimit

open Sampler NoisyStep StepMoments StepDrift CoordNoise CoordProb CoordPath CoordWeak CoordInput CoordDrift LimitLinear
  CoordStable
  CoordStep CoordMoment CoordChain CoordCycleChain CoordRefreshEntry CoordRefreshStep CoordRefreshTraj CoordRecord

/-! ### The limit chain -/

/-- `r` independent standard normal variables. -/
noncomputable def γv (r : ℕ) : Measure (Fin r → ℝ) := Measure.pi fun _ => gaussianReal 0 1

instance (r : ℕ) : IsProbabilityMeasure (γv r) := by unfold γv; infer_instance

/-- The space of the endpoints and records of `n + 1` trajectories. -/
instance (r m n : ℕ) : OpensMeasurableSpace (Fin (n + 1) → (Fin r → ℝ) × (Fin r → Fin m → Fin 2 → ℝ)) := Pi.opensMeasurableSpace

section defs
variable {A : Type} {r m : ℕ}

/-- The inputs of one trajectory of the limit chain: the control, the fresh velocities and the kick noise. -/
noncomputable def inL [MeasurableSpace A] (Λ : Measure A) (r : ℕ) : Measure (A × ((Fin r → ℝ) × (ℕ → Fin r → ℝ))) :=
  Λ.prod ((γv r).prod (seqL (γv r)))

instance [MeasurableSpace A] {Λ : Measure A} [IsProbabilityMeasure Λ] : IsProbabilityMeasure (inL Λ r) :=
    by unfold inL; infer_instance

/-- Component `j` of the limit chain after `n` steps of a trajectory from the positions `p.1`. -/
noncomputable def tr (h σ R : ℝ) (s : Fin r → ℝ) (p : (Fin r → ℝ) × (A × ((Fin r → ℝ) × (ℕ → Fin r → ℝ)))) (j : Fin r) (n : ℕ) :
    Fin 2 → ℝ := run (n0 h σ R (s j)) ![p.1 j, p.2.2.1 j] (fun i => p.2.2.2 i j) n

/-- The endpoints of a trajectory of the limit chain. -/
noncomputable def Gh (h σ R : ℝ) (s : Fin r → ℝ) (k : A → ℕ) (p : (Fin r → ℝ) × (A × ((Fin r → ℝ) × (ℕ → Fin r → ℝ))))
    (j : Fin r) : ℝ :=
  tr h σ R s p j (k p.2.1) 0

/-- The values of the limit chain at the steps `nq`, stopped at the end of the trajectory. -/
noncomputable def gh (h σ R : ℝ) (s : Fin r → ℝ) (k : A → ℕ) (nq : Fin m → ℕ)
    (p : (Fin r → ℝ) × (A × ((Fin r → ℝ) × (ℕ → Fin r → ℝ)))) (j : Fin r) (q : Fin m) : Fin 2 → ℝ :=
  tr h σ R s p j (min (nq q) (k p.2.1))

/-- The coordinates of a position in the directions `e`. -/
noncomputable def pos {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : ℝ) (e : Fin r → E) (X : E)
    (j : Fin r) : ℝ :=
  d * ⟪e j, X⟫

/-- The coordinates `(√D x·e_j, √D u·e_j)` at the steps `nq` of a trajectory, stopped at its end. -/
noncomputable def recK {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (h σ d κ : ℝ) (K : E →L[ℝ] E) (k : A → ℕ)
    (e : Fin r → E) (nq : Fin m → ℕ) (p : E × (A × (Dir E × (ℕ → E × E)))) (j : Fin r) (q : Fin m) : Fin 2 → ℝ :=
  co d (e j) (run (stepK h σ d κ 0 K) (p.1, p.2.2.1) p.2.2.2 (min (nq q) (k p.2.1)))

variable {h σ R : ℝ} {s : Fin r → ℝ} {k : A → ℕ} {nq : Fin m → ℕ}

theorem tr_sub (z z' : Fin r → ℝ) (t : A × ((Fin r → ℝ) × (ℕ → Fin r → ℝ))) (j : Fin r) (n : ℕ) :
    tr h σ R s (z, t) j n - tr h σ R s (z', t) j n = (M h σ 0 R ^ n) *ᵥ ![z j - z' j, 0] := by
  have e : (![z j, t.2.1 j] : Fin 2 → ℝ) - ![z' j, t.2.1 j] = ![z j - z' j, 0] := by funext a; fin_cases a <;> simp
  rw [← e]
  exact run_n0_sub _ _ _ _

theorem Gh_sub (z z' : Fin r → ℝ) (t : A × ((Fin r → ℝ) × (ℕ → Fin r → ℝ))) (j : Fin r) :
    Gh h σ R s k (z, t) j - Gh h σ R s k (z', t) j = (M h σ 0 R ^ k t.1) 0 0 * (z j - z' j) := by
  have := congrFun (tr_sub (h := h) (σ := σ) (R := R) (s := s) z z' t j (k t.1)) 0
  rw [Pi.sub_apply] at this
  rw [Gh, Gh, this]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The endpoints depend on the start with a factor `q`. -/
theorem Gh_lip {q : ℝ} (q0 : 0 ≤ q) (hq : ∀ a, |(M h σ 0 R ^ k a) 0 0| ≤ q) (z z' : Fin r → ℝ)
    (t : A × ((Fin r → ℝ) × (ℕ → Fin r → ℝ))) : ‖Gh h σ R s k (z, t) - Gh h σ R s k (z', t)‖ ≤ q * ‖z - z'‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  rw [Pi.sub_apply, Gh_sub, norm_mul, Real.norm_eq_abs]
  exact mul_le_mul (hq _) (norm_le_pi_norm (z - z') j) (norm_nonneg _) q0

theorem gh_lip {J : ℕ} (kJ : ∀ a, k a ≤ J) (z z' : Fin r → ℝ) (t : A × ((Fin r → ℝ) × (ℕ → Fin r → ℝ))) :
    ‖gh h σ R s k nq (z, t) - gh h σ R s k nq (z', t)‖ ≤ (∑ n ∈ Finset.range (J + 1), CoordStable.rate (M h σ 0 R) n) * ‖z -
      z'‖ := by
  have r0 : 0 ≤ ∑ n ∈ Finset.range (J + 1), CoordStable.rate (M h σ 0 R) n := Finset.sum_nonneg fun n _ => rate_nonneg _ _
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun q => ?_
  change ‖tr h σ R s (z, t) j (min (nq q) (k t.1)) - tr h σ R s (z', t) j (min (nq q) (k t.1))‖ ≤ _
  rw [tr_sub]
  refine (mulVec_le _ _ _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) r0)
  · exact Finset.single_le_sum (f := fun n => CoordStable.rate (M h σ 0 R) n) (fun n _ => rate_nonneg _ _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le ((min_le_right _ _).trans (kJ _))))
  · rw [two_norm, abs_zero, max_eq_left (abs_nonneg _)]
    exact norm_le_pi_norm (z - z') j

theorem run_lip {F Θ : Type*} [SeminormedAddCommGroup F] {G : F × Θ → F} {q : ℝ} (q0 : 0 ≤ q)
    (hG : ∀ z z' t, ‖G (z, t) - G (z', t)‖ ≤ q * ‖z - z'‖) (z z' : F) (t : ℕ → Θ) (m : ℕ) :
    ‖run G z t m - run G z' t m‖ ≤ q ^ m * ‖z - z'‖ := by
  induction m with
  | zero => rw [pow_zero, one_mul]; exact le_rfl
  | succ m ih =>
    refine (hG _ _ _).trans ((mul_le_mul_of_nonneg_left ih q0).trans (le_of_eq ?_))
    rw [pow_succ']; ring

/-- The contraction factor for at most `J` steps. -/
theorem entry_unif (h0 : 0 < h) (hR : 0 < R) (hσ : 0 < σ) (fix : Fl h σ 0 (R, 0) = (R, 0)) (J : ℕ) :
    ∃ q, 0 ≤ q ∧ q < 1 ∧ ∀ n, n ≠ 0 → n ≤ J → |(M h σ 0 R ^ n) 0 0| ≤ q := by
  induction J with
  | zero => exact ⟨0, le_rfl, zero_lt_one, fun n h1 h2 => absurd (Nat.le_zero.mp h2) h1⟩
  | succ J ih =>
    obtain ⟨q, q0, q1, H⟩ := ih
    have l := (sq_lt_one_iff_abs_lt_one _).mp (entry_lt h0 hR hσ le_rfl fix (Nat.succ_ne_zero J))
    refine ⟨max q |(M h σ 0 R ^ (J + 1)) 0 0|, le_max_of_le_left q0, max_lt q1 l, fun n h1 h2 => ?_⟩
    rcases Nat.lt_or_ge n (J + 1) with h | h
    · exact (H n h1 (Nat.lt_succ_iff.mp h)).trans (le_max_left _ _)
    · rw [le_antisymm h2 h]; exact le_max_right _ _

variable [MeasurableSpace A]

theorem measurable_tr (j : Fin r) (n : ℕ) :
    Measurable fun p : (Fin r → ℝ) × (A × ((Fin r → ℝ) × (ℕ → Fin r → ℝ))) => tr h σ R s p j n := by
  have m1 : Measurable fun p : (Fin r → ℝ) × (A × ((Fin r → ℝ) × (ℕ → Fin r → ℝ))) =>
      ((![p.1 j, p.2.2.1 j] : Fin 2 → ℝ), fun i => p.2.2.2 i j) := by
    refine (vec_meas ((measurable_pi_apply j).comp measurable_fst)
      ((measurable_pi_apply j).comp (measurable_fst.comp (measurable_snd.comp measurable_snd)))).prodMk
        (measurable_pi_iff.mpr fun i => ?_)
    have m2 : Measurable fun p : (Fin r → ℝ) × (A × ((Fin r → ℝ) × (ℕ → Fin r → ℝ))) => p.2.2.2 i :=
      (measurable_pi_apply i).comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
    exact (measurable_pi_apply j).comp m2
  exact (measurable_run (Φ := n0 h σ R (s j)) measurable_n0 n).comp m1

/-- The same with a number of steps that depends on the input. -/
theorem measurable_tr' {ι : Type*} [MeasurableSpace ι] {n : ι → ℕ} (mn : Measurable n)
    {p : ι → (Fin r → ℝ) × (A × ((Fin r → ℝ) × (ℕ → Fin r → ℝ)))} (mp : Measurable p) (j : Fin r) :
    Measurable fun i => tr h σ R s (p i) j (n i) := by
  have m : Measurable fun q : ℕ × ((Fin r → ℝ) × (A × ((Fin r → ℝ) × (ℕ → Fin r → ℝ)))) => tr h σ R s q.2 j q.1 :=
    measurable_from_prod_countable_right fun n => measurable_tr j n
  exact m.comp (mn.prodMk mp)

theorem measurable_Gh (mk : Measurable k) : Measurable (Gh h σ R s k) := measurable_pi_iff.mpr fun j =>
  (measurable_pi_apply (0 : Fin 2)).comp (measurable_tr' (mk.comp (measurable_fst.comp measurable_snd)) measurable_id j)

theorem measurable_gh (mk : Measurable k) : Measurable (gh h σ R s k nq) := measurable_pi_iff.mpr fun j =>
    measurable_pi_iff.mpr fun q =>
  measurable_tr' (measurable_const.min (mk.comp (measurable_fst.comp measurable_snd))) measurable_id j

end defs

section chain

variable {A : Type} [MeasurableSpace A] {r m : ℕ} {k : A → ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {h σ d κ : ℝ} {K : E →L[ℝ] E}

theorem measurable_cyc (mk : Measurable k) : Measurable (cycK h σ d κ K k) := by
  have m1 : Measurable fun p : E × (A × (Dir E × (ℕ → E × E))) => (p.1, (k p.2.1, p.2.2)) := by
    have := mk; fun_prop
  exact (measurable_cycK (h := h) (σ := σ) (d := d) (κ := κ) (K := K) (k := (id : ℕ → ℕ))).comp m1

theorem measurable_recK (mk : Measurable k) (e : Fin r → E) (nq : Fin m → ℕ) : Measurable (recK h σ d κ K k e nq) := by
  refine measurable_pi_iff.mpr fun j => measurable_pi_iff.mpr fun q => measurable_co.comp ?_
  have m1 : Measurable fun q : ℕ × (E × (Dir E × (ℕ → E × E))) => run (stepK h σ d κ 0 K) (q.2.1, q.2.2.1) q.2.2.2 q.1 :=
    measurable_from_prod_countable_right fun n => (measurable_run measurable_stepK n).comp
      ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd))
  have m2 : Measurable fun p : E × (A × (Dir E × (ℕ → E × E))) => (min (nq q) (k p.2.1), (p.1, p.2.2)) :=
    (measurable_const.min (mk.comp (measurable_fst.comp measurable_snd))).prodMk (by fun_prop)
  exact m1.comp m2

theorem measurable_pos (e : Fin r → E) : Measurable (pos d e) := measurable_pi_iff.mpr fun j => by unfold pos; fun_prop

end chain

/-- The law of the records when the noise is a function of another noise. -/
theorem recLaw_of_map {S Ω Ω' F₁ F₂ : Type*} [MeasurableSpace S] [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace F₁]
    [MeasurableSpace F₂] {Φ : S × Ω → S} {N : Measure Ω} {N' : Measure Ω'} {μ : Measure S} [IsProbabilityMeasure N]
    [IsProbabilityMeasure N'] [IsProbabilityMeasure μ] {T : Ω' → Ω} (hΦ : Measurable Φ) (mT : Measurable T) (hN : N'.map T = N)
    {a : S → F₁} (ma : Measurable a) {b : S × Ω → F₂} (mb : Measurable b) (n : ℕ) :
    recLaw Φ a b N μ n = recLaw (fun p => Φ (p.1, T p.2)) a (fun p => b (p.1, T p.2)) N' μ n := by
  subst hN; exact recLaw_map hΦ mT ma mb n

section family

variable {h σ R c : ℝ} {E : ℕ → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  [∀ i, FiniteDimensional ℝ (E i)] [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] [∀ i, Nontrivial (E i)] {d κ : ℕ → ℝ}
  {K : ∀ i, E i →L[ℝ] E i} {μ : ∀ i, Measure (E i)} [∀ i, IsProbabilityMeasure (μ i)] {A : Type} [MeasurableSpace A]
  {Λ : Measure A} [IsProbabilityMeasure Λ] {r m : ℕ}

/-- The inputs of the limit chain as functions of the noise of a trajectory. -/
noncomputable def inp0 {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (e f : Fin r → E) (q : A × (E × (ℕ → E × E))) :
    A × ((Fin r → ℝ) × (ℕ → Fin r → ℝ)) := (q.1, (fun j => ⟪e j, q.2.1⟫, fun n j => ⟪f j, (q.2.2 n).1⟫))

theorem measurable_inp0 {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (e f : Fin r → E) : Measurable (inp0 (A := A) e f) := by
  refine measurable_fst.prodMk ((measurable_pi_iff.mpr fun j => by fun_prop).prodMk (measurable_pi_iff.mpr fun n =>
    measurable_pi_iff.mpr fun j => ?_))
  have m1 : Measurable fun q : A × (E × (ℕ → E × E)) => (q.2.2 n).1 := by fun_prop
  have m2 : Measurable fun x : E => ⟪f j, x⟫ := by fun_prop
  exact m2.comp m1

theorem inp0_law {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {e f : Fin r → E} (he : Orthonormal ℝ e) (hf : Orthonormal ℝ f) : (gN Λ E).map (inp0 e f) = inL Λ r := by
  have m1 : ∀ e : Fin r → E, Measurable fun (ζ : E) (j : Fin r) => ⟪e j, ζ⟫ := fun e => measurable_pi_iff.mpr fun j =>
    by fun_prop
  have m2 : Measurable fun (ω : E × E) (j : Fin r) => ⟪f j, ω.1⟫ := (m1 f).comp measurable_fst
  have m3 : Measurable fun (ω : ℕ → E × E) (n : ℕ) (j : Fin r) => ⟪f j, (ω n).1⟫ :=
    measurable_pi_iff.mpr fun n => m2.comp (measurable_pi_apply n)
  have l2 : (NL E).map (fun ω j => ⟪f j, ω.1⟫) = γv r := by
    have e1 : (fun (ω : E × E) (j : Fin r) => ⟪f j, ω.1⟫) = (fun (ζ : E) (j : Fin r) => ⟪f j, ζ⟫) ∘ Prod.fst := rfl
    rw [e1, ← Measure.map_map (m1 f) measurable_fst, NL, Measure.map_fst_prod, measure_univ, one_smul, gauss_coords hf]; rfl
  have l3 : (seqL (NL E)).map (fun ω n j => ⟪f j, (ω n).1⟫) = seqL (γv r) := input_law m2 l2
  have e0 : inp0 (A := A) e f = Prod.map id (Prod.map (fun ζ j => ⟪e j, ζ⟫) fun ω n j => ⟪f j, (ω n).1⟫) := rfl
  rw [e0, gN, ← Measure.map_prod_map _ _ measurable_id ((m1 e).prodMap m3), ← Measure.map_prod_map _ _ (m1 e) m3, Measure.map_id,
    gauss_coords he, l3]
  rfl

/-- **The refreshed chain in high dimension** at a fixed step size. -/
theorem limit_D (h0 : 0 < h) (hσ : 0 < σ) (hR : 0 < R) (fix : Fl h σ 0 (R, 0) = (R, 0)) {B C₆ B₂ : ℝ} (B0 : 0 ≤ B) (C60 : 0 ≤ C₆)
    (B20 : 0 ≤ B₂) (P : ∀ i, Par (E i) h σ 0 (d i) (κ i) 0) (hK : ∀ i, Nrm (K i) c) (hd : Tendsto d atTop atTop) {k : A → ℕ}
    (mk : Measurable k) (k1 : ∀ a, k a ≠ 0) {J : ℕ} (kJ : ∀ a, k a ≤ J)
    (hN : ∀ᶠ i in atTop, Near h σ R B C₆ (d i) (κ i) (K i) J ((μ i).prod (unif (E i)))) {e f : ∀ i, Fin r → E i}
    (he : ∀ i, Orthonormal ℝ (e i)) (hf : ∀ i, Orthonormal ℝ (f i)) {s : ℕ → Fin r → ℝ}
    (hs : ∀ i j, (K i).adjoint (e i j) = s i j • f i j) {s₀ : Fin r → ℝ} (hs₀ : ∀ j, Tendsto (fun i => s i j) atTop (𝓝 (s₀ j)))
    (h2 : ∀ j, ∀ᶠ i in atTop, ∫⁻ X, ENNReal.ofReal ((d i * ⟪e i j, X⟫) ^ 2) ∂μ i ≤ ENNReal.ofReal B₂)
    (hμ : ∀ i, Stat (cycK h σ (d i) (κ i) (K i) k) (cycN Λ (E i)) (μ i)) {ν : Measure (Fin r → ℝ)} [IsProbabilityMeasure ν]
    (hν : Stat (Gh h σ R s₀ k) (inL Λ r) ν) (nq : Fin m → ℕ) (n : ℕ) :
    Tendsto (fun i => recLaw (cycK h σ (d i) (κ i) (K i) k) (pos (d i) (e i)) (recK h σ (d i) (κ i) (K i) k (e i) nq)
      (cycN Λ (E i)) (μ i) n)
      atTop (𝓝 (recLaw (Gh h σ R s₀ k) id (gh h σ R s₀ k nq) (inL Λ r) ν n)) := by
  have ne : ∀ i, Nonempty (Dir (E i)) := fun i => SphereMoments.dir_nonempty
  choose x₀ _ using fun i => exists_true_iff_nonempty.mpr (ne i)
  obtain ⟨q, q0, q1, hq⟩ := entry_unif h0 hR hσ fix J
  have hq' : ∀ a, |(M h σ 0 R ^ k a) 0 0| ≤ q := fun a => hq _ (k1 a) (kJ a)
  have mΦ : ∀ i, Measurable (cycK h σ (d i) (κ i) (K i) k) := fun i => measurable_cyc mk
  have mT : ∀ i, Measurable (toDir (A := A) (x₀ i)) := fun i => measurable_toDir _
  have mP : ∀ i, Measurable fun p : E i × (A × (E i × (ℕ → E i × E i))) => (p.1, toDir (x₀ i) p.2) := fun i =>
    measurable_fst.prodMk ((mT i).comp measurable_snd)
  -- the errors of the coordinates at a fixed step
  let er : ∀ (j : Fin r) (n : ℕ) (i : ℕ), E i × (A × (E i × (ℕ → E i × E i))) → Fin 2 → ℝ := fun j n i p =>
    co (d i) (e i j) (run (stepK h σ (d i) (κ i) 0 (K i)) (p.1, ProductStart.dir (x₀ i) p.2.2.1) p.2.2.2 n) -
      run (n0 h σ R (s₀ j)) ![d i * ⟪e i j, p.1⟫, ⟪e i j, p.2.2.1⟫] (fun n => ⟪f i j, (p.2.2.2 n).1⟫) n
  have sm : ∀ j, Small atTop (fun i => (μ i).prod (gN Λ (E i))) fun i p => ∑ n ∈ Finset.range (J + 1), ‖er j n i p‖ := fun j =>
    small_sum _ fun n hn => small_norm.mpr (traj_small h0 hσ hR B0 C60 B20 P hK hd hN (fun i => (he i).1 j) (fun i => (hf i).1 j)
      (fun i => hs i j) (hs₀ j) (h2 j) x₀ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)))
  have le_er : ∀ j n i p, n ≤ J → ‖er j n i p‖ ≤ ‖∑ n ∈ Finset.range (J + 1), ‖er j n i p‖‖ := fun j n i p hn => by
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
    exact Finset.single_le_sum (f := fun n => ‖er j n i p‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  have L := limit_rec (l := atTop) (Φ := fun i p => cycK h σ (d i) (κ i) (K i) k (p.1, toDir (x₀ i) p.2))
    (N := fun i => gN Λ (E i))
    (μ := μ) (a := fun i => pos (d i) (e i)) (b := fun i p => recK h σ (d i) (κ i) (K i) k (e i) nq (p.1, toDir (x₀ i) p.2))
    (θ := fun i => inp0 (e i) (f i)) (G := Gh h σ R s₀ k) (g := gh h σ R s₀ k nq) (κ := inL Λ r) (ν := ν) (r := fun m => q ^ m)
    (fun i => (mΦ i).comp (mP i)) (fun i => ?_) (measurable_Gh mk) (measurable_gh mk) (Gh_lip q0 hq') (gh_lip kJ)
    (fun i => measurable_pos _) (fun i => (measurable_recK mk _ _).comp (mP i)) (fun i => measurable_inp0 _ _)
    (fun i => inp0_law (he i) (hf i)) ?_ ?_ ?_ (tendsto_pow_atTop_nhds_zero_of_lt_one q0 q1)
    (fun z z' t m => run_lip q0 (Gh_lip q0 hq') z z' t m) hν n
  · refine L.congr fun i => ?_
    exact (recLaw_of_map (mΦ i) (mT i) (toDir_law (x₀ i)) (measurable_pos _) (measurable_recK mk _ _) n).symm
  · have := (stat_map (N' := gN Λ (E i)) (μ := μ i) (mΦ i) (mT i)).mp (by rw [toDir_law]; exact hμ i)
    exact this
  · -- the endpoints
    refine small_pi fun j => (sm j).of_le (.of_forall fun i p => ?_)
    refine le_trans ?_ (le_er j (k p.2.1) i p (kJ _))
    exact norm_le_pi_norm (er j (k p.2.1) i p) 0
  · -- the records
    refine small_pi fun j => small_pi fun q => (sm j).of_le (.of_forall fun i p => ?_)
    exact le_er j (min (nq q) (k p.2.1)) i p ((min_le_right _ _).trans (kJ _))
  · refine tight_pi fun j => tight_of_lintegral (B := ENNReal.ofReal B₂) ENNReal.ofReal_ne_top
      (fun i => ((measurable_pi_apply j).comp (measurable_pos _)).norm.aemeasurable) ((h2 j).mono fun i hi => ?_)
    refine le_trans (le_of_eq ?_) hi
    refine lintegral_congr fun X => ?_
    rw [Real.norm_eq_abs, sq_abs]; rfl

end family

end RTS.CoordRefreshLimit
