import RTS.Concentration.FullRefreshes.CycleHighDim
import RTS.Concentration.FullRefreshes.LangevinWithRefreshes

/-!
# First `D → ∞`, then `h → 0` with full refreshes (paper: `ass:F`)

`limit_h`: the stationary refreshed limit chain converges, as `h → 0` with `σ² h = 2 γₙ`, to the stationary chain of the Langevin
equation with full velocity refreshes, jointly at the refreshes and at fixed times inside the trajectories.
-/

open MeasureTheory Measure Real ProbabilityTheory Matrix Filter Topology
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace RTS.CoordRefreshed

open Langevin CoordProb CoordPath CoordMoment CoordStable CoordChain CoordCycleChain CoordRefreshTraj CoordRefreshLimit
  CoordRefreshSecond CoordRecord
  CoordBrownian CoordLangevinCycle LimitLinear

variable {A : Type} [MeasurableSpace A] {Λ : Measure A} [IsProbabilityMeasure Λ] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} {r m : ℕ}

/-! ### Increments as inputs -/

/-- The scaled increments of the Brownian motions as inputs of the limit chain. -/
noncomputable def toInc (h : ℝ) (B : ℝ≥0 → Ω → ℝ) (q : A × ((Fin r → ℝ) × (Fin r → Ω))) : A × ((Fin r → ℝ) × (ℕ → Fin r → ℝ)) :=
  (q.1, (q.2.1, fun n j => inc h B (q.2.2 j) n))

theorem measurable_incs (hB : Good B P) (h : ℝ) : Measurable fun (ω : Fin r → Ω) (n : ℕ) (j : Fin r) => inc h B (ω j) n :=
  measurable_pi_iff.mpr fun n => measurable_pi_iff.mpr fun j =>
    (measurable_pi_apply n).comp ((measurable_inc hB h).comp (measurable_pi_apply j))

theorem measurable_toInc (hB : Good B P) (h : ℝ) : Measurable (toInc (A := A) (r := r) h B) :=
  measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk ((measurable_incs hB h).comp
    (measurable_snd.comp measurable_snd)))

theorem toInc_law (hB : Good B P) {h : ℝ} (hh : 0 < h) : (inB Λ P r).map (toInc h B) = inL Λ r := by
  have mi := measurable_inc hB h
  have m1 : Measurable fun (x : Fin r → ℕ → ℝ) (n : ℕ) (j : Fin r) => x j n :=
    measurable_pi_iff.mpr fun n => measurable_pi_iff.mpr fun j => (measurable_pi_apply n).comp (measurable_pi_apply j)
  have m2 : Measurable fun (ω : Fin r → Ω) (j : Fin r) => inc h B (ω j) := measurable_pi_iff.mpr fun j => mi.comp
    (measurable_pi_apply j)
  have l1 : (Measure.pi fun _ : Fin r => P).map (fun ω j => inc h B (ω j)) = Measure.pi fun _ : Fin r =>
    seqL (gaussianReal 0 1) := by
    haveI : ∀ _ : Fin r, IsProbabilityMeasure (P.map (inc h B)) := fun _ =>
      (Measure.isProbabilityMeasure_map_iff mi.aemeasurable).mpr inferInstance
    rw [Measure.pi_map_pi (μ := fun _ : Fin r => P) (f := fun _ => inc h B) fun _ => mi.aemeasurable, inc_law hB hh]
  have l2 : (Measure.pi fun _ : Fin r => P).map (fun ω n j => inc h B (ω j) n) = seqL (γv r) := by
    have e : (fun (ω : Fin r → Ω) (n : ℕ) (j : Fin r) => inc h B (ω j) n) =
        (fun (x : Fin r → ℕ → ℝ) (n : ℕ) (j : Fin r) => x j n) ∘ fun ω j => inc h B (ω j) := rfl
    rw [e, ← Measure.map_map m1 m2, l1, ← CoordInput.swap_law, Measure.map_map m1 CoordInput.measurable_swap]
    exact Measure.map_id
  have e0 : toInc (A := A) h B = Prod.map id (Prod.map id fun (ω : Fin r → Ω) (n : ℕ) (j : Fin r) => inc h B (ω j) n) := rfl
  have m3 := measurable_incs (r := r) hB h
  rw [e0, inB, ← Measure.map_prod_map _ _ measurable_id (measurable_id.prodMap m3),
    ← Measure.map_prod_map _ _ measurable_id m3, Measure.map_id,
    Measure.map_id, l2]
  rfl

/-! ### Errors on a fixed probability space -/

theorem small_of_tendsto {Ω' F : Type*} [MeasurableSpace Ω'] [NormedAddCommGroup F] {Q : Measure Ω'} [IsFiniteMeasure Q]
    {X : ℕ → Ω' → F}
    (mX : ∀ i, AEStronglyMeasurable (X i) Q) (h : ∀ ω, Tendsto (fun i => X i ω) atTop (𝓝 0)) : Small atTop (fun _ => Q) X := by
  have k := tendstoInMeasure_iff_norm.mp (tendstoInMeasure_of_tendsto_ae (g := fun _ => (0 : F)) mX (.of_forall h))
  intro ε hε
  simpa using k ε hε

theorem floor_min {h x y : ℝ} (hh : 0 < h) : ⌊min x y / h⌋₊ = min ⌊x / h⌋₊ ⌊y / h⌋₊ := by
  rw [← min_div_div_right hh.le]
  exact Nat.floor_mono.map_min

variable {γn ϑ₀ : ℝ} {h σ R : ℕ → ℝ} {ang : A → ℝ} {τ : Fin m → ℝ} {s₀ : Fin r → ℝ}

/-- **The chain and the solution on one trajectory.** For stationary starts, which depend on `i`, and a time `t` that may depend
on the angle, the difference tends to zero in probability. -/
theorem err_small (hB : Good B P) (hγ : 0 < γn) (H : LimitLinear.Regime γn 0 h σ (fun _ => 0) R) {t : A → ℝ} (mt : Measurable t)
    (t0 : ∀ a, 0 ≤ t a) {ν : ℕ → Measure (Fin r → ℝ)} [∀ i, IsProbabilityMeasure (ν i)] (j : Fin r)
      (tν : Tight atTop ν fun _ x => x j) :
    Small atTop (fun i => (ν i).prod (inB Λ P r)) fun i p =>
      tr (h i) (σ i) (R i) s₀ (p.1, toInc (h i) B p.2) j ⌊t p.2.1 / h i⌋₊ - trL γn (fun j => √(2 * γn) * s₀ j) B p j
        (t p.2.1) := by
  -- the start `x = 0`
  have mv : Measurable fun q : A × ((Fin r → ℝ) × (Fin r → Ω)) => q.2.1 j := (measurable_pi_apply j).comp
    (measurable_fst.comp measurable_snd)
  have mw : Measurable fun q : A × ((Fin r → ℝ) × (Fin r → Ω)) => q.2.2 j := (measurable_pi_apply j).comp
    (measurable_snd.comp measurable_snd)
  have mt' : Measurable fun q : A × ((Fin r → ℝ) × (Fin r → Ω)) => t q.1 := mt.comp measurable_fst
  have mk : ∀ i, Measurable fun q : A × ((Fin r → ℝ) × (Fin r → Ω)) => ⌊t q.1 / h i⌋₊ := fun i =>
    Nat.measurable_floor.comp (mt'.div_const _)
  have E0 : Small atTop (fun _ : ℕ => inB Λ P r) fun i q => run (n0 (h i) (σ i) (R i) (s₀ j)) ![0, q.2.1 j]
    (inc (h i) B (q.2.2 j)) ⌊t q.1 / h i⌋₊ -
      sol γn (√(2 * γn) * s₀ j) B ![0, q.2.1 j] (q.2.2 j) (t q.1) := by
    refine small_of_tendsto (fun i => ?_) fun q => ?_
    · have m1 : Measurable fun p : ℕ × ((Fin 2 → ℝ) × (ℕ → ℝ)) => run (n0 (h i) (σ i) (R i) (s₀ j)) p.2.1 p.2.2 p.1 :=
        measurable_from_prod_countable_right fun n => measurable_run measurable_n0 n
      have m2 : Measurable fun q : A × ((Fin r → ℝ) × (Fin r → Ω)) =>
          (⌊t q.1 / h i⌋₊, ((![0, q.2.1 j] : Fin 2 → ℝ), inc (h i) B (q.2.2 j))) :=
        (mk i).prodMk ((CoordInput.vec_meas measurable_const mv).prodMk ((measurable_inc hB (h i)).comp mw))
      have m3 := m1.comp m2
      have m4 := meas_sol hB hγ (√(2 * γn) * s₀ j) mt' (measurable_const (a := (0 : ℝ))) mv mw
      exact (m3.sub m4).aestronglyMeasurable
    · have := (chain_tends hB H (s₀ j) ![0, q.2.1 j] (q.2.2 j) (t0 q.1)).sub_const (sol γn (√(2 * γn) * s₀ j) B ![0, q.2.1 j]
        (q.2.2 j) (t q.1))
      rwa [sub_self] at this
  -- the factor of the start
  have ml := matrix_limit H
  rw [add_zero] at ml
  have E1 : ∀ a : Fin 2, Small atTop (fun _ : ℕ => inB Λ P r) fun i q =>
      (M (h i) (σ i) 0 (R i) ^ ⌊t q.1 / h i⌋₊) a 0 - flow γn (t q.1) a 0 := fun a => by
    refine small_of_tendsto (fun i => ?_) fun q => ?_
    · have m1 : Measurable fun n : ℕ => (M (h i) (σ i) 0 (R i) ^ n) a 0 := measurable_of_countable _
      exact ((m1.comp (mk i)).sub ((continuous_flow γn a 0).measurable.comp mt')).aestronglyMeasurable
    · have fl := LinChainFdd.flow_limit H.h_pos H.h_lim ml (LinChainFdd.floor_time H.h_pos H.h_lim (t0 q.1))
      have := (((continuous_apply_apply a (0 : Fin 2)).tendsto _).comp fl).sub_const (flow γn (t q.1) a 0)
      rwa [sub_self] at this
  have snd : ∀ i, ((ν i).prod (inB Λ P r)).map Prod.snd = inB Λ P r := fun i => by
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have fst : ∀ i, ((ν i).prod (inB Λ P r)).map Prod.fst = ν i := fun i => by rw [Measure.map_fst_prod, measure_univ, one_smul]
  have E0' := E0.comp (P := fun i => (ν i).prod (inB Λ P r))
    (T := fun _ (p : (Fin r → ℝ) × (A × ((Fin r → ℝ) × (Fin r → Ω)))) => p.2)
    (fun _ => measurable_snd) (.of_forall snd)
  have tx := tν.comp (P := fun i => (ν i).prod (inB Λ P r))
    (T := fun _ (p : (Fin r → ℝ) × (A × ((Fin r → ℝ) × (Fin r → Ω)))) => p.1)
    (fun _ => measurable_fst) (.of_forall fst)
  have E1' : Small atTop (fun i => (ν i).prod (inB Λ P r)) fun i p => fun a : Fin 2 =>
      ((M (h i) (σ i) 0 (R i) ^ ⌊t p.2.1 / h i⌋₊) a 0 - flow γn (t p.2.1) a 0) * p.1 j := small_pi fun a =>
    ((E1 a).comp (P := fun i => (ν i).prod (inB Λ P r)) (T := fun _ (p : (Fin r → ℝ) × (A × ((Fin r → ℝ) × (Fin r → Ω)))) => p.2)
      (fun _ => measurable_snd) (.of_forall snd)).mul_tight tx
  refine (E0'.add E1').of_le (.of_forall fun i p => le_of_eq ?_)
  congr 1
  have e1 := run_n0_sub (h := h i) (σ := σ i) (R := R i) (s := s₀ j) ![p.1 j, p.2.2.1 j] ![0, p.2.2.1 j]
    (inc (h i) B (p.2.2.2 j)) ⌊t p.2.1 / h i⌋₊
  have e2 := sol_sub (B := B) γn (√(2 * γn) * s₀ j) ![p.1 j, p.2.2.1 j] ![0, p.2.2.1 j] (p.2.2.2 j) (t0 p.2.1)
  have e3 : (![p.1 j, p.2.2.1 j] : Fin 2 → ℝ) - ![0, p.2.2.1 j] = ![p.1 j, 0] := by funext a; fin_cases a <;> simp
  rw [e3] at e1 e2
  change run (n0 (h i) (σ i) (R i) (s₀ j)) ![p.1 j, p.2.2.1 j] (inc (h i) B (p.2.2.2 j)) ⌊t p.2.1 / h i⌋₊ -
    sol γn (√(2 * γn) * s₀ j) B ![p.1 j, p.2.2.1 j] (p.2.2.2 j) (t p.2.1) = _
  rw [sub_eq_iff_eq_add.mp e1, sub_eq_iff_eq_add.mp e2]
  generalize M (h i) (σ i) 0 (R i) ^ ⌊t p.2.1 / h i⌋₊ = X
  generalize flow γn (t p.2.1) = Y
  funext a
  simp only [Pi.sub_apply, Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, cons_val_zero, cons_val_one,
    cons_val_fin_one, mul_zero,
    add_zero]
  ring

/-- **The limit `h → 0` of the refreshed limit chain.** -/
theorem limit_h (hB : Good B P) (hγ : 0 < γn) (H : LimitLinear.Regime γn 0 h σ (fun _ => 0) R) (ma : Measurable ang)
    (h0 : 0 < ϑ₀)
    (ha : ∀ a, ϑ₀ ≤ ang a) {ν : ℕ → Measure (Fin r → ℝ)} [∀ i, IsProbabilityMeasure (ν i)]
    (hν : ∀ i, Stat (Gh (h i) (σ i) (R i) s₀ fun a => ⌊ang a / h i⌋₊) (inL Λ r) (ν i)) (tν : ∀ j, Tight atTop ν fun _ x => x j)
    {ν₀ : Measure (Fin r → ℝ)} [IsProbabilityMeasure ν₀] (hν₀ : Stat (Gc γn (fun j => √(2 * γn) * s₀ j) B ang) (inB Λ P r) ν₀)
    (hτ : ∀ q, 0 ≤ τ q) (n : ℕ) :
    Tendsto (fun i => recLaw (Gh (h i) (σ i) (R i) s₀ fun a => ⌊ang a / h i⌋₊) id
      (gh (h i) (σ i) (R i) s₀ (fun a => ⌊ang a / h i⌋₊) fun q => ⌊τ q / h i⌋₊) (inL Λ r) (ν i) n) atTop
      (𝓝 (recLaw (Gc γn (fun j => √(2 * γn) * s₀ j) B ang) id (gc γn (fun j => √(2 * γn) * s₀ j) B ang τ)
        (inB Λ P r) ν₀ n)) := by
  have mk : ∀ i, Measurable fun a => ⌊ang a / h i⌋₊ := fun i => Nat.measurable_floor.comp (ma.div_const _)
  have mT : ∀ i, Measurable (toInc (A := A) (r := r) (h i) B) := fun i => measurable_toInc hB (h i)
  have mP : ∀ i, Measurable fun p : (Fin r → ℝ) × (A × ((Fin r → ℝ) × (Fin r → Ω))) => (p.1, toInc (h i) B p.2) := fun i =>
    measurable_fst.prodMk ((mT i).comp measurable_snd)
  have hT : ∀ i, (inB Λ P r).map (toInc (h i) B) = inL Λ r := fun i => toInc_law hB (H.h_pos i)
  have q0 := Real.sqrt_nonneg (C γn ϑ₀ ^ 2 + S γn ϑ₀ ^ 2)
  have q1 : √(C γn ϑ₀ ^ 2 + S γn ϑ₀ ^ 2) < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by positivity) (norm_lt hγ h0)
  have L := limit_rec (l := atTop) (Φ := fun i p => Gh (h i) (σ i) (R i) s₀ (fun a => ⌊ang a / h i⌋₊) (p.1, toInc (h i) B p.2))
    (N := fun _ => inB Λ P r) (μ := ν) (a := fun _ => id)
    (b := fun i p => gh (h i) (σ i) (R i) s₀ (fun a => ⌊ang a / h i⌋₊) (fun q => ⌊τ q / h i⌋₊) (p.1, toInc (h i) B p.2))
      (θ := fun _ => id)
    (G := Gc γn (fun j => √(2 * γn) * s₀ j) B ang) (g := gc γn (fun j => √(2 * γn) * s₀ j) B ang τ) (κ := inB Λ P r) (ν := ν₀)
    (r := fun m => √(C γn ϑ₀ ^ 2 + S γn ϑ₀ ^ 2) ^ m) (fun i => (measurable_Gh (mk i)).comp (mP i)) (fun i => ?_)
      (measurable_Gc hB hγ ma)
    (measurable_gc hB hγ ma) (Gc_lip hγ.le h0 ha) (gc_lip hγ.le h0 ha hτ) (fun _ => measurable_id)
    (fun i => (measurable_gh (mk i)).comp (mP i)) (fun _ => measurable_id) (fun _ => Measure.map_id) ?_ ?_ (tight_pi tν)
    (tendsto_pow_atTop_nhds_zero_of_lt_one q0 q1) (fun z z' t m => run_lip q0 (Gc_lip hγ.le h0 ha) z z' t m) hν₀ n
  · refine L.congr fun i => ?_
    exact (recLaw_of_map (measurable_Gh (mk i)) (mT i) (hT i) measurable_id (measurable_gh (mk i)) n).symm
  · exact (stat_map (N' := inB Λ P r) (μ := ν i) (measurable_Gh (mk i)) (mT i)).mp (by rw [hT]; exact hν i)
  · refine small_pi fun j => (err_small (s₀ := s₀) hB hγ H ma (fun a => h0.le.trans (ha a)) j (tν j)).of_le
      (.of_forall fun i p => ?_)
    exact norm_le_pi_norm (tr (h i) (σ i) (R i) s₀ (p.1, toInc (h i) B p.2) j ⌊ang p.2.1 / h i⌋₊ -
      trL γn (fun j => √(2 * γn) * s₀ j) B p j (ang p.2.1)) 0
  · refine small_pi fun j => small_pi fun q => (err_small (s₀ := s₀) hB hγ H (t := fun a => min (τ q) (ang a))
      (measurable_const.min ma)
      (fun a => le_min (hτ q) (h0.le.trans (ha a))) j (tν j)).of_le (.of_forall fun i p => le_of_eq ?_)
    rw [floor_min (H.h_pos i)]; rfl

end RTS.CoordRefreshed
