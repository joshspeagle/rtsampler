import RTS.Basics.LinearChains.ObservableLimits

/-!
# Limits of stationary chains together with a record of each transition (paper: `ass:F`, `thm:records`)

One transition of the refreshed sampler is a whole trajectory. Its state is the endpoint, and the values of the coordinates
inside the trajectory are a function `b` of the old state and the noise. `recLaw` is the joint law of `n + 1` consecutive
endpoints and records of a stationary chain, and `limit_rec` is the limit theorem of `CoordWeak` for it.
-/

open MeasureTheory Measure Filter Topology
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace RTS.CoordRecord

open CoordProb CoordPath CoordWeak

section one

variable {S Ω R F₁ F₂ : Type*} [MeasurableSpace S] [MeasurableSpace Ω] [MeasurableSpace R] [MeasurableSpace F₁]
    [MeasurableSpace F₂]
  {Φ : S × Ω → S} {b : S × Ω → R} {N : Measure Ω} {μ : Measure S} [IsProbabilityMeasure N] [IsProbabilityMeasure μ]

/-- The chain that stores the record of its last transition. -/
def ext (Φ : S × Ω → S) (b : S × Ω → R) (p : (S × R) × Ω) : S × R := (Φ (p.1.1, p.2), b (p.1.1, p.2))

theorem measurable_ext (hΦ : Measurable Φ) (mb : Measurable b) : Measurable (ext Φ b) := by
  have m : Measurable fun p : (S × R) × Ω => (p.1.1, p.2) := by fun_prop
  exact (hΦ.comp m).prodMk (mb.comp m)

/-- The law of the state and the record after one transition from `μ`. -/
noncomputable def pairL (Φ : S × Ω → S) (b : S × Ω → R) (N : Measure Ω) (μ : Measure S) : Measure (S × R) :=
  (μ.prod N).map fun p => (Φ p, b p)

theorem prob_pairL (hΦ : Measurable Φ) (mb : Measurable b) : IsProbabilityMeasure (pairL Φ b N μ) :=
  (Measure.isProbabilityMeasure_map_iff (hΦ.prodMk mb).aemeasurable).mpr inferInstance

theorem fst_pairL (hΦ : Measurable Φ) (mb : Measurable b) (h : Stat Φ N μ) : (pairL Φ b N μ).map Prod.fst = μ := by
  rw [pairL, Measure.map_map measurable_fst (hΦ.prodMk mb)]; exact h

/-- The chain with records is stationary when the chain is. -/
theorem stat_ext (hΦ : Measurable Φ) (mb : Measurable b) (h : Stat Φ N μ) : Stat (ext Φ b) N (pairL Φ b N μ) := by
  have := prob_pairL (N := N) (μ := μ) hΦ mb
  have e1 : ((pairL Φ b N μ).prod N).map (Prod.map Prod.fst id) = μ.prod N := by
    rw [← Measure.map_prod_map _ _ measurable_fst measurable_id, Measure.map_id, fst_pairL hΦ mb h]
  have e2 : ext Φ b = (fun p => (Φ p, b p)) ∘ Prod.map (Prod.fst : S × R → S) (id : Ω → Ω) := rfl
  rw [Stat, law, e2, ← Measure.map_map (hΦ.prodMk mb) (measurable_fst.prodMap measurable_id), e1]
  rfl

/-- The joint law of the endpoints and records of `n + 1` consecutive transitions. -/
noncomputable def recLaw (Φ : S × Ω → S) (a : S → F₁) (b : S × Ω → F₂) (N : Measure Ω) (μ : Measure S) [IsProbabilityMeasure N]
    [IsProbabilityMeasure μ] (n : ℕ) : ProbabilityMeasure (Fin (n + 1) → F₁ × F₂) :=
  ⟨(μ.prod (seqL N)).map fun p m => (a (run Φ p.1 p.2 (m + 1)), b (run Φ p.1 p.2 m, p.2 m)), inferInstance⟩

theorem run_ext (s : S) (w : Ω) (ω : ℕ → Ω) (m : ℕ) : run (ext Φ b) (Φ (s, w), b (s, w)) ω m =
    (run Φ s (cons (w, ω)) (m + 1), b (run Φ s (cons (w, ω)) m, cons (w, ω) m)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change ext Φ b (run (ext Φ b) (Φ (s, w), b (s, w)) ω m, ω m) = _
    rw [ih]; rfl

theorem measurable_rec (hΦ : Measurable Φ) {a : S → F₁} (ma : Measurable a) {b : S × Ω → F₂} (mb : Measurable b) (n : ℕ) :
    Measurable fun (p : S × (ℕ → Ω)) (m : Fin (n + 1)) => (a (run Φ p.1 p.2 (m + 1)), b (run Φ p.1 p.2 m, p.2 m)) := by
  refine measurable_pi_iff.mpr fun m => (ma.comp (measurable_run hΦ (m + 1))).prodMk (mb.comp ?_)
  exact (measurable_run hΦ m).prodMk ((measurable_pi_apply (m : ℕ)).comp measurable_snd)

/-- The law of the records is a finite-dimensional law of the chain with records. -/
theorem recLaw_eq (hΦ : Measurable Φ) {a : S → F₁} (ma : Measurable a) {b : S × Ω → F₂} (mb : Measurable b) (n : ℕ)
    [IsProbabilityMeasure (pairL Φ b N μ)] :
    fdd (measurable_ext hΦ mb) (a := fun s : S × F₂ => (a s.1, s.2)) (by fun_prop) N (pairL Φ b N μ) n = recLaw Φ a b N μ n := by
  refine Subtype.ext ?_
  have ma' : Measurable fun s : S × F₂ => (a s.1, s.2) := by fun_prop
  have m1 : Measurable (Prod.map (id : S → S) (cons (Ω := Ω))) := measurable_id.prodMap measurable_cons
  have h1 : μ.prod (seqL N) = (μ.prod (N.prod (seqL N))).map (Prod.map id cons) := by
    rw [← Measure.map_prod_map _ _ measurable_id measurable_cons, Measure.map_id, cons_law]
  have h2 : (μ.prod (N.prod (seqL N))).map (MeasurableEquiv.prodAssoc.symm) = (μ.prod N).prod (seqL N) := by
    rw [← Measure.prodAssoc_prod, Measure.map_map (by fun_prop) (by fun_prop)]; simp
  have h3 : (pairL Φ b N μ).prod (seqL N) = ((μ.prod N).prod (seqL N)).map (Prod.map (fun p => (Φ p, b p)) id) := by
    rw [← Measure.map_prod_map _ _ (hΦ.prodMk mb) measurable_id, Measure.map_id]; rfl
  have mP := measurable_path (measurable_ext hΦ mb) ma' n
  change ((pairL Φ b N μ).prod (seqL N)).map (path (ext Φ b) (fun s : S × F₂ => (a s.1, s.2)) n) = (μ.prod (seqL N)).map _
  rw [h1, h3, ← h2, Measure.map_map (measurable_rec hΦ ma mb n) m1,
    Measure.map_map ((hΦ.prodMk mb).prodMap measurable_id) (by fun_prop), Measure.map_map mP
      (((hΦ.prodMk mb).prodMap measurable_id).comp (by fun_prop))]
  congr 1
  funext p
  funext m
  have r := run_ext (Φ := Φ) (b := b) p.1 p.2.1 p.2.2 m
  change (a (run (ext Φ b) (Φ (p.1, p.2.1), b (p.1, p.2.1)) p.2.2 m).1,
    (run (ext Φ b) (Φ (p.1, p.2.1), b (p.1, p.2.1)) p.2.2 m).2) = _
  rw [r]; rfl

end one

section pushforward

variable {S Ω Ω' F₁ F₂ : Type*} [MeasurableSpace S] [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace F₁]
    [MeasurableSpace F₂]
  {Φ : S × Ω → S} {N' : Measure Ω'} {μ : Measure S} [IsProbabilityMeasure N'] [IsProbabilityMeasure μ] {T : Ω' → Ω}

/-- The noise as a function of another noise. -/
theorem law_map (hΦ : Measurable Φ) (mT : Measurable T) : law Φ (N'.map T) μ = law (fun p => Φ (p.1, T p.2)) N' μ := by
  haveI : IsProbabilityMeasure (N'.map T) := (Measure.isProbabilityMeasure_map_iff mT.aemeasurable).mpr inferInstance
  have h : μ.prod (N'.map T) = (μ.prod N').map (Prod.map id T) := by
    rw [← Measure.map_prod_map _ _ measurable_id mT, Measure.map_id]
  rw [law, law, h, Measure.map_map hΦ (measurable_id.prodMap mT)]
  rfl

theorem stat_map (hΦ : Measurable Φ) (mT : Measurable T) : Stat Φ (N'.map T) μ ↔ Stat (fun p => Φ (p.1, T p.2)) N' μ := by
  rw [Stat, Stat, law_map hΦ mT]

theorem run_map (s : S) (ω : ℕ → Ω') (m : ℕ) : run (fun p => Φ (p.1, T p.2)) s ω m = run Φ s (fun n => T (ω n)) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change Φ (run (fun p => Φ (p.1, T p.2)) s ω m, T (ω m)) = Φ (run Φ s (fun n => T (ω n)) m, T (ω m))
    rw [ih]

theorem recLaw_map (hΦ : Measurable Φ) (mT : Measurable T) {a : S → F₁} (ma : Measurable a) {b : S × Ω → F₂} (mb : Measurable b)
    [IsProbabilityMeasure (N'.map T)] (n : ℕ) :
    recLaw Φ a b (N'.map T) μ n = recLaw (fun p => Φ (p.1, T p.2)) a (fun p => b (p.1, T p.2)) N' μ n := by
  refine Subtype.ext ?_
  have m2 : Measurable fun (ω : ℕ → Ω') n => T (ω n) := measurable_pi_iff.mpr fun n => mT.comp (measurable_pi_apply n)
  have h : μ.prod (seqL (N'.map T)) = (μ.prod (seqL N')).map (Prod.map id fun (ω : ℕ → Ω') n => T (ω n)) := by
    rw [← Measure.map_prod_map _ _ measurable_id m2, Measure.map_id, input_law mT rfl]
  change (μ.prod (seqL (N'.map T))).map _ = (μ.prod (seqL N')).map _
  rw [h, Measure.map_map (measurable_rec hΦ ma mb n) (measurable_id.prodMap m2)]
  congr 1
  funext p m
  simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id, run_map]

end pushforward

section limit

variable {ι : Type*} {l : Filter ι} {S Ω : ι → Type*} [∀ i, MeasurableSpace (S i)] [∀ i, MeasurableSpace (Ω i)]
  {Φ : ∀ i, S i × Ω i → S i} {N : ∀ i, Measure (Ω i)} {μ : ∀ i, Measure (S i)} [∀ i, IsProbabilityMeasure (N i)]
  [∀ i, IsProbabilityMeasure (μ i)] {F₁ F₂ Θ : Type*} [NormedAddCommGroup F₁] [MeasurableSpace F₁] [BorelSpace F₁]
  [SecondCountableTopology F₁] [NormedAddCommGroup F₂] [MeasurableSpace F₂] [BorelSpace F₂]
  [SecondCountableTopology F₂] [MeasurableSpace Θ] {a : ∀ i, S i → F₁} {b : ∀ i, S i × Ω i → F₂} {θ : ∀ i, Ω i → Θ}
  {G : F₁ × Θ → F₁} {g : F₁ × Θ → F₂} {Λ Λ' : ℝ} {κ : Measure Θ} [IsProbabilityMeasure κ] {ν : Measure F₁}
    [IsProbabilityMeasure ν]

/-- **The limit theorem for endpoints and records.** -/
theorem limit_rec [l.IsCountablyGenerated] (hΦ : ∀ i, Measurable (Φ i)) (hμ : ∀ i, Stat (Φ i) (N i) (μ i)) (mG : Measurable G)
    (mg : Measurable g) (hG : ∀ z z' t, ‖G (z, t) - G (z', t)‖ ≤ Λ * ‖z - z'‖) (hg : ∀ z z' t, ‖g (z, t) - g (z', t)‖ ≤
      Λ' * ‖z - z'‖)
    (ma : ∀ i, Measurable (a i)) (mb : ∀ i, Measurable (b i)) (mθ : ∀ i, Measurable (θ i)) (hθ : ∀ i, (N i).map (θ i) = κ)
    (one : Small l (fun i => (μ i).prod (N i)) fun i p => a i (Φ i p) - G (a i p.1, θ i p.2))
    (two : Small l (fun i => (μ i).prod (N i)) fun i p => b i p - g (a i p.1, θ i p.2))
    (ta : Tight l μ a) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (forget : ∀ z z' t m, ‖run G z t m - run G z' t m‖ ≤ r m * ‖z - z'‖) (hν : Stat G κ ν) (n : ℕ) :
    Tendsto (fun i => recLaw (Φ i) (a i) (b i) (N i) (μ i) n) l (𝓝 (recLaw G id g κ ν n)) := by
  have pr : ∀ i, IsProbabilityMeasure (pairL (Φ i) (b i) (N i) (μ i)) := fun i => prob_pairL (hΦ i) (mb i)
  have pν : IsProbabilityMeasure (pairL G g κ ν) := prob_pairL mG mg
  have ma' : ∀ i, Measurable fun s : S i × F₂ => (a i s.1, s.2) := fun i => by have := ma i; fun_prop
  -- the projection to the state before the transition
  have mπ : ∀ i, Measurable fun p : (S i × F₂) × Ω i => (p.1.1, p.2) := fun i => by fun_prop
  have hπ : ∀ i, ((pairL (Φ i) (b i) (N i) (μ i)).prod (N i)).map (fun p => (p.1.1, p.2)) = (μ i).prod (N i) := fun i => by
    have e : (fun p : (S i × F₂) × Ω i => (p.1.1, p.2)) = Prod.map Prod.fst id := rfl
    rw [e, ← Measure.map_prod_map _ _ measurable_fst measurable_id, Measure.map_id, fst_pairL (hΦ i) (mb i) (hμ i)]
  -- the records are bounded in probability
  have tθ : Tight l (fun i => (μ i).prod (N i)) fun i p => g (0, θ i p.2) := by
    have m0 : Measurable fun t : Θ => g (0, t) := mg.comp (by fun_prop)
    have t0 : Tight l (fun _ : ι => κ) fun _ t => g (0, t) := fun ε hε => by
      obtain ⟨M, M0, hM⟩ := tight_one κ (X := fun t => g (0, t)) m0.norm hε
      exact ⟨M, M0, .of_forall fun _ => hM⟩
    refine t0.comp (T := fun i (p : S i × Ω i) => θ i p.2) (fun i => (mθ i).comp measurable_snd) (.of_forall fun i => ?_)
    have e : (fun p : S i × Ω i => θ i p.2) = θ i ∘ Prod.snd := rfl
    rw [e, ← Measure.map_map (mθ i) measurable_snd, Measure.map_snd_prod, measure_univ, one_smul, hθ]
  have ta1 : Tight l (fun i => (μ i).prod (N i)) fun i p => a i p.1 :=
    ta.comp (T := fun i (p : S i × Ω i) => p.1) (fun i => measurable_fst) (.of_forall fun i => by
      rw [Measure.map_fst_prod, measure_univ, one_smul])
  have tb : Tight l (fun i => (μ i).prod (N i)) b := by
    have t1 : Tight l (fun i => (μ i).prod (N i)) fun i p => g (a i p.1, θ i p.2) - g (0, θ i p.2) := by
      refine (Tight.const_mul Λ' (tight_norm.mpr ta1)).of_le (.of_forall fun i p => ?_)
      have := hg (a i p.1) 0 (θ i p.2)
      rw [sub_zero] at this
      exact this.trans (le_abs_self _)
    refine (two.tight.add (t1.add tθ)).of_le (.of_forall fun i p => le_of_eq ?_)
    congr 1; abel
  have r0 : Tendsto (fun m : ℕ => match m with | 0 => (1 : ℝ) | m + 1 => max |r (m + 1)| (|Λ'| * |r m|)) atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    have h1 : Tendsto (fun m : ℕ => |r (m + 1)|) atTop (𝓝 |0|) := (hr.comp (tendsto_add_atTop_nat 1)).abs
    have h2 : Tendsto (fun m : ℕ => |Λ'| * |r m|) atTop (𝓝 (|Λ'| * |0|)) := hr.abs.const_mul _
    simpa using h1.max h2
  have L := CoordWeak.limit (l := l) (Φ := fun i => ext (Φ i) (b i)) (N := N) (μ := fun i => pairL (Φ i) (b i) (N i) (μ i))
    (a := fun i s => (a i s.1, s.2)) (θ := θ) (G := ext G g) (Λ := max |Λ| |Λ'|) (κ := κ) (ν := pairL G g κ ν)
    (fun i => measurable_ext (hΦ i) (mb i)) (fun i => stat_ext (hΦ i) (mb i) (hμ i))
      (measurable_ext mG mg) ?_ ma' mθ hθ ?_ ?_ r0 ?_
    (stat_ext mG mg hν) n
  · rw [show fdd (measurable_ext mG mg) measurable_id κ (pairL G g κ ν) n =
      recLaw G id g κ ν n from recLaw_eq mG measurable_id mg n] at L
    refine L.congr fun i => ?_
    exact recLaw_eq (hΦ i) (ma i) (mb i) n
  · -- Lipschitz in the state
    rintro ⟨z, x⟩ ⟨z', x'⟩ t
    have k : ‖z - z'‖ ≤ ‖(z, x) - (z', x')‖ := by rw [Prod.mk_sub_mk, Prod.norm_mk]; exact le_max_left _ _
    change ‖(G (z, t), g (z, t)) - (G (z', t), g (z', t))‖ ≤ _
    rw [Prod.mk_sub_mk, Prod.norm_mk]
    refine max_le ((hG z z' t).trans ?_) ((hg z z' t).trans ?_)
    · exact mul_le_mul ((le_abs_self _).trans (le_max_left _ _)) k (norm_nonneg _) (by positivity)
    · exact mul_le_mul ((le_abs_self _).trans (le_max_right _ _)) k (norm_nonneg _) (by positivity)
  · -- one transition
    have s1 := one.comp mπ (.of_forall hπ)
    have s2 := two.comp mπ (.of_forall hπ)
    refine ((small_norm.mpr s1).add (small_norm.mpr s2)).of_le (.of_forall fun i p => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    change ‖(a i (Φ i (p.1.1, p.2)), b i (p.1.1, p.2)) - (G (a i p.1.1, θ i p.2), g (a i p.1.1, θ i p.2))‖ ≤ _
    rw [Prod.mk_sub_mk, Prod.norm_mk]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  · -- tightness
    have t1 : Tight l (fun i => pairL (Φ i) (b i) (N i) (μ i)) fun i s => a i s.1 :=
      ta.comp (T := fun i (s : S i × F₂) => s.1) (fun i => measurable_fst) (.of_forall fun i => fst_pairL (hΦ i) (mb i) (hμ i))
    have t2 : Tight l (fun i => pairL (Φ i) (b i) (N i) (μ i)) fun i s => s.2 := fun ε hε => by
      obtain ⟨M, M0, hM⟩ := tb ε hε
      refine ⟨M, M0, hM.mono fun i hi => ?_⟩
      have ms : MeasurableSet {s : S i × F₂ | M ≤ ‖s.2‖} := measurableSet_le measurable_const measurable_snd.norm
      change ((μ i).prod (N i)).map (fun p => (Φ i p, b i p)) {s : S i × F₂ | M ≤ ‖s.2‖} ≤ ε
      rw [Measure.map_apply ((hΦ i).prodMk (mb i)) ms]
      exact hi
    refine ((tight_norm.mpr t1).add (tight_norm.mpr t2)).of_le (.of_forall fun i s => ?_)
    rw [Real.norm_of_nonneg (by positivity), Prod.norm_mk]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  · -- forgetting
    rintro ⟨z, x⟩ ⟨z', x'⟩ t m
    have k : ‖z - z'‖ ≤ ‖(z, x) - (z', x')‖ := by rw [Prod.mk_sub_mk, Prod.norm_mk]; exact le_max_left _ _
    have fs : ∀ (z : F₁) (x : F₂) m, (run (ext G g) (z, x) t m).1 = run G z t m := fun z x m => by
      induction m with
      | zero => rfl
      | succ m ih =>
        change G ((run (ext G g) (z, x) t m).1, t m) = G (run G z t m, t m)
        rw [ih]
    cases m with
    | zero => change ‖(z, x) - (z', x')‖ ≤ 1 * _; rw [one_mul]
    | succ m =>
      have e : ∀ (z : F₁) (x : F₂), run (ext G g) (z, x) t (m + 1) = (run G z t (m + 1), g (run G z t m, t m)) := fun z x => by
        change (G ((run (ext G g) (z, x) t m).1, t m), g ((run (ext G g) (z, x) t m).1, t m)) = _
        rw [fs]; rfl
      rw [e, e, Prod.mk_sub_mk, Prod.norm_mk]
      refine max_le ((forget z z' t (m + 1)).trans ?_) ((hg _ _ _).trans ?_)
      · exact mul_le_mul ((le_abs_self _).trans (le_max_left _ _)) k (norm_nonneg _) (by positivity)
      · calc Λ' * ‖run G z t m - run G z' t m‖ ≤ |Λ'| * (|r m| * ‖z - z'‖) := by
              refine mul_le_mul (le_abs_self _) ((forget z z' t m).trans ?_) (norm_nonneg _) (abs_nonneg _)
              exact mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)
          _ = |Λ'| * |r m| * ‖z - z'‖ := by ring
          _ ≤ _ := mul_le_mul (le_max_right _ _) k (norm_nonneg _) (by positivity)

end limit

end RTS.CoordRecord
