import RTS.Langevin.GeneralTargets.LangevinEachCoordinate
import Mathlib.Probability.Independence.Process.Basic
import Mathlib.Probability.Process.FiniteDimensionalLaws
/-!
# The coordinates of the Langevin equation on a product target are independent copies (paper: `thm:langevin-general`)

In equilibrium the start `(x_i, |ζ₀| u_i)` and the Brownian motion `W_i` of one coordinate form a process, and these processes are independent for
different `i` and have the same law (`path_ind`, `path_law`). Both follow from `GelMany.copies_bm`, because finitely many times are part of an
increasing sequence (`enum`). The solution of the one-dimensional equation is a measurable function of the start and of the path, and it is
unique. So the coordinates of the solution are independent and have the same law (`copies_sol`).
-/
open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal

namespace RTS.GelIndep
open Sampler GelScore GelMain GelCoord GelOde GelBm GelMany
open CostSequential (draws)

/-- A finite set of times is part of an increasing sequence that starts at zero. -/
theorem enum (F : Finset ℝ≥0) : ∃ t : ℕ → ℝ, t 0 = 0 ∧ Monotone t ∧ ∀ r ∈ F, ∃ m, t m = r := by
  classical
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ≥0, g = fun n => (F.filter fun r => (F.filter (· < r)).card < n).sup id := ⟨_, rfl⟩
  refine ⟨fun n => g n, by simp [hg], fun a b ab => ?_, fun r hr => ⟨(F.filter (· < r)).card + 1, ?_⟩⟩
  · have : g a ≤ g b := by
      rw [hg]
      exact Finset.sup_mono fun r hr => by
        rw [Finset.mem_filter] at hr ⊢; exact ⟨hr.1, hr.2.trans_le ab⟩
    exact_mod_cast this
  · have : g ((F.filter (· < r)).card + 1) = r := by
      rw [hg]
      refine le_antisymm (Finset.sup_le fun r' h' => ?_) (Finset.le_sup (f := id) (by rw [Finset.mem_filter]; exact ⟨hr, Nat.lt_succ_self _⟩))
      rw [Finset.mem_filter] at h'
      by_contra c
      have c : r < r' := not_le.mp c
      have sub : insert r (F.filter (· < r)) ⊆ F.filter (· < r') := fun x hx => by
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact Finset.mem_filter.mpr ⟨hr, c⟩
        · rw [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.trans c⟩
      have := Finset.card_le_card sub
      rw [Finset.card_insert_of_notMem (by simp)] at this
      omega
    show ((g _ : ℝ≥0) : ℝ) = r
    rw [this]

variable {k : ℕ} {l s₁ : ℝ → ℝ} {M γ : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : Ω → ℝ → Rn k}

/-- The law of the start `((x, u), ζ₀)` in equilibrium and of the independent Brownian motion. -/
noncomputable abbrev Eq0 (l : ℝ → ℝ) (k : ℕ) (P : Measure Ω) : Measure ((Phase (Rn k) × Rn k) × Ω) :=
  (((law (sumU l : Rn k → ℝ)).prod (unif (Rn k))).prod (stdGaussian (Rn k))).prod P

/-- The start of the coordinate `i`. -/
noncomputable def st (i : Fin k) (p : (Phase (Rn k) × Rn k) × Ω) : ℝ × ℝ := (p.1.1.1 i, ‖p.1.2‖ * (p.1.1.2 : Rn k) i)

/-- The start of the coordinate `i` and its Brownian motion as one process. -/
noncomputable def X (W : Ω → ℝ → Rn k) (i : Fin k) (j : Option ℝ≥0) (p : (Phase (Rn k) × Rn k) × Ω) : ℝ × ℝ :=
  match j with
  | none => st i p
  | some r => (W p.2 r i, 0)

theorem st_meas (i : Fin k) : Measurable (st i : (Phase (Rn k) × Rn k) × Ω → ℝ × ℝ) := by
  have a1 : Measurable fun p : (Phase (Rn k) × Rn k) × Ω => p.1.1.1 i := (coord_meas i).comp measurable_fst.fst.fst
  have a2 : Measurable fun p : (Phase (Rn k) × Rn k) × Ω => (p.1.1.2 : Rn k) i :=
    (coord_meas i).comp (measurable_subtype_coe.comp measurable_fst.fst.snd)
  exact a1.prodMk (measurable_fst.snd.norm.mul a2)

theorem X_meas (H : BM W P) (i : Fin k) (j : Option ℝ≥0) : Measurable (X W i j) := by
  cases j with
  | none => exact st_meas i
  | some r => exact (((coord_meas i).comp (H.meas r)).comp measurable_snd).prodMk measurable_const

/-- The start of the coordinate `i` and the increments of its Brownian motion. -/
noncomputable def si (W : Ω → ℝ → Rn k) (t : ℕ → ℝ) (i : Fin k) (p : (Phase (Rn k) × Rn k) × Ω) : (ℝ × ℝ) × (ℕ → ℝ) :=
  (st i p, fun n => W p.2 (t (n + 1)) i - W p.2 (t n) i)

theorem si_meas (H : BM W P) (t : ℕ → ℝ) (i : Fin k) : Measurable (si W t i) :=
  (st_meas i).prodMk (measurable_pi_iff.mpr fun _ => (((coord_meas i).comp (H.meas _)).comp measurable_snd).sub
    (((coord_meas i).comp (H.meas _)).comp measurable_snd))

/-- Finitely many values of the process `X` are a function of the start and of the increments over a sequence of times. -/
theorem X_fac (H : BM W P) (F : Finset (Option ℝ≥0)) : ∃ t : ℕ → ℝ, 0 ≤ t 0 ∧ Monotone t ∧ ∃ G : (ℝ × ℝ) × (ℕ → ℝ) → Option ℝ≥0 → ℝ × ℝ,
    (∀ j, Measurable fun a => G a j) ∧ ∀ i, ∀ j ∈ F, ∀ p, X W i j p = G (si W t i p) j := by
  classical
  obtain ⟨t, t0, mo, ht⟩ := enum F.eraseNone
  have hm : ∀ r : ℝ≥0, ∃ m, r ∈ F.eraseNone → t m = r := fun r => by
    by_cases h : r ∈ F.eraseNone
    · obtain ⟨m, hm⟩ := ht r h; exact ⟨m, fun _ => hm⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose m hm using hm
  refine ⟨t, t0.ge, mo, fun a j => match j with
    | none => a.1
    | some r => (∑ n ∈ Finset.range (m r), a.2 n, 0), fun j => ?_, fun i j hj p => ?_⟩
  · cases j with
    | none => exact measurable_fst
    | some r => exact (Finset.measurable_sum _ fun n _ => (measurable_pi_apply n).comp measurable_snd).prodMk measurable_const
  · cases j with
    | none => rfl
    | some r =>
      have e := hm r (Finset.mem_eraseNone.mpr hj)
      simp only [X, si]
      rw [Finset.sum_range_sub (fun n => W p.2 (t n) i), e, t0, H.zero]
      simp

/-- The starts and the increments of different coordinates are independent and have the same law. -/
theorem inc_ind [IsProbabilityMeasure P] (T : Tar l s₁ M) (hk : 2 ≤ k) (H : BM W P) {t : ℕ → ℝ} (t0 : 0 ≤ t 0) (mo : Monotone t) :
    iIndepFun (fun i : Fin k => si W t i) (Eq0 l k P) ∧ ∀ i : Fin k, (Eq0 l k P).map (si W t i) =
      ((law l).prod (stdGaussian ℝ)).prod ((draws (stdGaussian ℝ)).map fun z n => √(t (n + 1) - t n) • z n) := by
  haveI := T.prob
  haveI := (prodTar (k := k) T).prob
  haveI : Nontrivial (Rn k) := Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have e : (Eq0 l k P).map (fun p (i : Fin k) => si W t i p) = Measure.pi fun _ : Fin k =>
      ((law l).prod (stdGaussian ℝ)).prod ((draws (stdGaussian ℝ)).map fun z n => √(t (n + 1) - t n) • z n) := copies_bm T hk H t0 mo
  have marg : ∀ i : Fin k, (Eq0 l k P).map (si W t i) =
      ((law l).prod (stdGaussian ℝ)).prod ((draws (stdGaussian ℝ)).map fun z n => √(t (n + 1) - t n) • z n) := fun i => by
    have h := congrArg (Measure.map fun x => x i) e
    rw [Measure.map_map (measurable_pi_apply i) (measurable_pi_iff.mpr fun i => si_meas H t i), (measurePreserving_eval _ i).map_eq] at h
    exact h
  refine ⟨(iIndepFun_iff_map_fun_eq_pi_map fun i => (si_meas H t i).aemeasurable).mpr ?_, marg⟩
  rw [e]; congr 1; funext i; exact (marg i).symm

/-- **The pairs of start and Brownian motion are independent** for different coordinates. -/
theorem path_ind [IsProbabilityMeasure P] (T : Tar l s₁ M) (hk : 2 ≤ k) (H : BM W P) :
    iIndepFun (fun (i : Fin k) p (j : Option ℝ≥0) => X W i j p) (Eq0 l k P) := by
  classical
  refine iIndepFun.iIndepFun_process (fun i j => X_meas H i j) fun I J => ?_
  obtain ⟨t, t0, mo, G, mG, hG⟩ := X_fac H (Finset.univ.biUnion J)
  have c := ((inc_ind T hk H t0 mo).1.precomp (g := fun i : I => (i : Fin k)) Subtype.val_injective).comp
    (fun i a (j : J i) => G a j) fun i => measurable_pi_iff.mpr fun j => mG j
  have e : (fun (i : I) p (j : J i) => X W i j p) = fun i : I => (fun a (j : J i) => G a j) ∘ si W t i := by
    funext i p j
    exact hG i j (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, j.2⟩) p
  rw [e]; exact c

/-- **These pairs have the same law.** -/
theorem path_law [IsProbabilityMeasure P] (T : Tar l s₁ M) (hk : 2 ≤ k) (H : BM W P) (i i' : Fin k) :
    (Eq0 l k P).map (fun p (j : Option ℝ≥0) => X W i j p) = (Eq0 l k P).map fun p j => X W i' j p := by
  haveI := T.prob
  haveI := (prodTar (k := k) T).prob
  haveI : Nontrivial (Rn k) := Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  refine (map_eq_iff_forall_finset_map_restrict_eq (measurable_pi_iff.mpr fun j => X_meas H i j).aemeasurable
    (measurable_pi_iff.mpr fun j => X_meas H i' j).aemeasurable).mpr fun I => ?_
  obtain ⟨t, t0, mo, G, mG, hG⟩ := X_fac H I
  have mI : Measurable fun a (j : I) => G a j := measurable_pi_iff.mpr fun j => mG j
  have e : ∀ i, (fun p => I.restrict fun j => X W i j p) = (fun a (j : I) => G a j) ∘ si W t i := fun i => by
    funext p j; exact hG i j j.2 p
  rw [e, e, ← Measure.map_map mI (si_meas H t i), ← Measure.map_map mI (si_meas H t i'), (inc_ind T hk H t0 mo).2, (inc_ind T hk H t0 mo).2]

/-! ### The solution as a function of the start and the path -/

/-- A start and a continuous path that starts at zero. -/
abbrev PathS := {a : (ℝ × ℝ) × (ℝ≥0 → ℝ) // Continuous a.2 ∧ a.2 0 = 0}

/-- The start of the coordinate `i` and its Brownian motion. -/
noncomputable def pt (H : BM W P) (i : Fin k) (p : (Phase (Rn k) × Rn k) × Ω) : PathS :=
  ⟨(st i p, fun r => W p.2 r i), ((by fun_prop : Continuous fun x : Rn k => x i).comp (H.cont p.2)).comp NNReal.continuous_coe, by simp [H.zero]⟩

theorem R_meas : Measurable fun x : Option ℝ≥0 → ℝ × ℝ => (x none, fun r : ℝ≥0 => (x (some r)).1) :=
  (measurable_pi_apply _).prodMk (measurable_pi_iff.mpr fun r => (measurable_pi_apply (some r)).fst)

theorem pt_val (H : BM W P) (i : Fin k) : (Subtype.val ∘ pt H i : (Phase (Rn k) × Rn k) × Ω → (ℝ × ℝ) × (ℝ≥0 → ℝ)) =
    (fun x : Option ℝ≥0 → ℝ × ℝ => (x none, fun r : ℝ≥0 => (x (some r)).1)) ∘ fun p j => X W i j p := rfl

/-- The start and the path are measurable with respect to the process `X`. -/
theorem pt_comap (H : BM W P) (i : Fin k) : MeasurableSpace.comap (pt H i) (MeasurableSpace.comap Subtype.val inferInstance) ≤
    MeasurableSpace.comap (fun p (j : Option ℝ≥0) => X W i j p) MeasurableSpace.pi := by
  rw [MeasurableSpace.comap_comp, pt_val, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono R_meas.comap_le

/-- The coordinate `i` of the solution of the Langevin equation as a process. -/
noncomputable def co (y : Phase (Rn k) × Rn k → Ω → ℝ → Rn k × Rn k) (i : Fin k) (p : (Phase (Rn k) × Rn k) × Ω) (t : ℝ≥0) : ℝ × ℝ :=
  ((y p.1 p.2 t).1 i, (y p.1 p.2 t).2 i)

/-- **The coordinates of the solution are the same function** of their starts and Brownian motions. -/
theorem co_fac (T : Tar l s₁ M) (H : BM W P) {y : Phase (Rn k) × Rn k → Ω → ℝ → Rn k × Rn k}
    (hy : ∀ q ω, Sol (lift s₁) γ √(2 * γ) (W ω) (fun t => (y q ω t).1) (fun t => (y q ω t).2) ∧ y q ω 0 = GelMain.start q) :
    ∃ Y : PathS → ℝ≥0 → ℝ × ℝ, Measurable Y ∧ ∀ i, co y i = Y ∘ pt H i := by
  obtain ⟨Y, hY, mY⟩ := exists_sol (E := ℝ) (γ := γ) (c := √(2 * γ)) T.M0.le T.lip (A := PathS) (z := fun a => a.1.1)
    (w := fun a t => a.1.2 t.toNNReal) (measurable_subtype_coe.fst) (fun a => a.2.1.comp continuous_real_toNNReal) (fun a => by simp [a.2.2])
    fun t => (measurable_pi_apply _).comp measurable_subtype_coe.snd
  refine ⟨fun a t => Y a t, measurable_pi_iff.mpr fun t => mY t, fun i => ?_⟩
  funext p t
  have S1 := sol_coord T.cont (hy p.1 p.2).1 i
  have S2 := (hY (pt H i p)).1
  have S3 : Sol s₁ γ √(2 * γ) (fun t => W p.2 t i) (fun t => (Y (pt H i p) t).1) (fun t => (Y (pt H i p) t).2) :=
    ⟨S2.cx, S2.cv, S2.hx, fun t t0 => by
      have := S2.hv t t0
      simpa only [pt, Real.coe_toNNReal t t0] using this⟩
  have z1 : y p.1 p.2 0 = GelMain.start p.1 := (hy p.1 p.2).2
  have z2 : Y (pt H i p) 0 = st i p := (hY (pt H i p)).2
  have u := sol_unique T.M0.le T.lip S1 S3 (by simp only [z1, z2]; rfl) (by simp only [z1, z2]; simp [st, GelMain.start]) t.2
  exact Prod.ext u.1 u.2

/-- **The coordinates of the solution are independent copies.** The target is the product `∏ e^{-l(x_i)}`, the start has the law
`π ⊗ Unif ⊗ N(0, I)`, and `y = (X, V)` solves the Langevin equation in `ℝ^k`. Then the processes `(X_i, V_i)` are independent for different `i`,
and they have the same law. By `GelMany.sol_coord` and `GelMany.bm_coord` each of them solves the one-dimensional Langevin equation with the
score `s₁`. -/
theorem copies_sol [IsProbabilityMeasure P] (T : Tar l s₁ M) (hk : 2 ≤ k) (H : BM W P) {y : Phase (Rn k) × Rn k → Ω → ℝ → Rn k × Rn k}
    (hy : ∀ q ω, Sol (lift s₁) γ √(2 * γ) (W ω) (fun t => (y q ω t).1) (fun t => (y q ω t).2) ∧ y q ω 0 = GelMain.start q) :
    iIndepFun (co y) (Eq0 l k P) ∧ ∀ i j, (Eq0 l k P).map (co y i) = (Eq0 l k P).map (co y j) := by
  obtain ⟨Y, mY, hY⟩ := co_fac T H hy
  have mX : ∀ i, Measurable fun p (j : Option ℝ≥0) => X W i j p := fun i => measurable_pi_iff.mpr fun j => X_meas H i j
  have mp : ∀ i, Measurable (pt H i) := fun i => measurable_iff_comap_le.mpr ((pt_comap H i).trans (mX i).comap_le)
  constructor
  · rw [iIndepFun_iff_iIndep]
    refine iIndep_of_iIndep_of_le ((iIndepFun_iff_iIndep _ _ _).mp (path_ind T hk H)) fun i => ?_
    rw [hY i, ← MeasurableSpace.comap_comp]
    exact (MeasurableSpace.comap_mono mY.comap_le).trans (pt_comap H i)
  · have q : ∀ i j, (Eq0 l k P).map (pt H i) = (Eq0 l k P).map (pt H j) := fun i j => by
      refine Measure.ext fun S hS => ?_
      obtain ⟨S', hS', rfl⟩ := hS
      have a : ∀ i, (Eq0 l k P).map (pt H i) (Subtype.val ⁻¹' S') = (Eq0 l k P).map (Subtype.val ∘ pt H i) S' := fun i => by
        rw [Measure.map_apply (mp i) (measurable_subtype_coe hS'), Measure.map_apply (measurable_subtype_coe.comp (mp i)) hS']; rfl
      rw [a, a, pt_val, pt_val, ← Measure.map_map R_meas (mX i), ← Measure.map_map R_meas (mX j), path_law T hk H i j]
    intro i j
    rw [hY, hY, ← Measure.map_map mY (mp i), ← Measure.map_map mY (mp j), q i j]

end RTS.GelIndep
