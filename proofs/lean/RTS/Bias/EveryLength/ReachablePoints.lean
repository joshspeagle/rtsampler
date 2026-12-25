import RTS.Dynamics.Flow.FlowMap
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn

/-!
# One class of points that reach each other (paper: `thm:every-length`, access)

A trajectory is a continuous map `φ` of phase space that retraces itself after a flip of the direction. From `x` it leads to `(φ (x, u)).1`, with any direction `u`.
`Hit φ k V` is the set of points from which `2 k` trajectories lead into `V`. If from every point an even number of trajectories leads to a point from which two
trajectories cover an open set, then every nonempty open set can be reached from every point (`access`), and from a compact set in a common number of steps
(`access_compact`).
-/

open Set Filter Topology Metric
open scoped RealInnerProductSpace NNReal

namespace RTS.ClasReach

open Sampler

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Two trajectories lead from `x` to `y`. -/
def Two (φ : Phase E → Phase E) (x y : E) : Prop := ∃ u v : Dir E, (φ ((φ (x, u)).1, v)).1 = y

/-- The points from which `2 k` trajectories lead into `V`. -/
def Hit (φ : Phase E → Phase E) (V : Set E) : ℕ → Set E
  | 0 => V
  | k + 1 => {x | ∃ y ∈ Hit φ V k, Two φ x y}

variable {φ : Phase E → Phase E}

/-- A trajectory can be run backwards. -/
theorem back (rev : ∀ z, φ (Sampler.flip (φ z)) = Sampler.flip z) (x : E) (u : Dir E) : (φ ((φ (x, u)).1, -(φ (x, u)).2)).1 = x := by
  exact congrArg Prod.fst (rev (x, u))

theorem Two.symm (rev : ∀ z, φ (Sampler.flip (φ z)) = Sampler.flip z) {x y : E} (h : Two φ x y) : Two φ y x := by
  obtain ⟨u, v, rfl⟩ := h
  refine ⟨-(φ ((φ (x, u)).1, v)).2, -(φ (x, u)).2, ?_⟩
  rw [back rev, back rev]

theorem Two.refl [Nonempty (Dir E)] (rev : ∀ z, φ (Sampler.flip (φ z)) = Sampler.flip z) (x : E) : Two φ x x := by
  obtain ⟨u⟩ := ‹Nonempty (Dir E)›
  exact ⟨u, -(φ (x, u)).2, back rev x u⟩

/-- The set `Hit φ V k` is open. -/
theorem hit_open (cφ : Continuous φ) {V : Set E} (oV : IsOpen V) : ∀ k, IsOpen (Hit φ V k)
  | 0 => oV
  | k + 1 => by
    have e : Hit φ V (k + 1) = Prod.fst '' ((fun p : E × (Dir E × Dir E) => (φ ((φ (p.1, p.2.1)).1, p.2.2)).1) ⁻¹' Hit φ V k) := by
      ext x
      simp only [Hit, Two, mem_setOf_eq, mem_image, mem_preimage, Prod.exists, exists_and_right, exists_eq_right]
      constructor
      · rintro ⟨y, hy, u, v, rfl⟩; exact ⟨u, v, hy⟩
      · rintro ⟨u, v, hy⟩; exact ⟨_, hy, u, v, rfl⟩
    rw [e]
    refine isOpenMap_fst _ ((hit_open cφ oV k).preimage ?_)
    fun_prop

theorem hit_mono [Nonempty (Dir E)] (rev : ∀ z, φ (Sampler.flip (φ z)) = Sampler.flip z) (V : Set E) : Monotone (Hit φ V) :=
  monotone_nat_of_le_succ fun _ x hx => ⟨x, hx, Two.refl rev x⟩

/-- A step along the relation keeps the union. -/
theorem hit_step (rev : ∀ z, φ (Sampler.flip (φ z)) = Sampler.flip z) {V : Set E} {x y : E} (h : Two φ x y) (hx : x ∈ ⋃ k, Hit φ V k) : y ∈ ⋃ k, Hit φ V k := by
  obtain ⟨k, hk⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨k + 1, x, hk, h.symm rev⟩

theorem hit_steps (rev : ∀ z, φ (Sampler.flip (φ z)) = Sampler.flip z) {V : Set E} {x y : E} (h : Relation.ReflTransGen (Two φ) x y) (hx : x ∈ ⋃ k, Hit φ V k) :
    y ∈ ⋃ k, Hit φ V k := by
  induction h with
  | refl => exact hx
  | tail _ h ih => exact hit_step rev h ih

theorem gen_symm (rev : ∀ z, φ (Sampler.flip (φ z)) = Sampler.flip z) {x y : E} (h : Relation.ReflTransGen (Two φ) x y) : Relation.ReflTransGen (Two φ) y x := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact .head (h.symm rev) ih

/-- **Every nonempty open set can be reached from every point**, if every point reaches a point from which two trajectories cover an open set. -/
theorem access (cφ : Continuous φ) (rev : ∀ z, φ (Sampler.flip (φ z)) = Sampler.flip z)
    (far : ∀ y, ∃ y', Relation.ReflTransGen (Two φ) y y' ∧ ∃ W : Set E, IsOpen W ∧ W.Nonempty ∧ ∀ w ∈ W, Two φ y' w)
    {V : Set E} (oV : IsOpen V) (nV : V.Nonempty) (x : E) : ∃ k, x ∈ Hit φ V k := by
  have key : (⋃ k, Hit φ V k) = univ := by
    refine IsClopen.eq_univ ⟨isOpen_compl_iff.mp ?_, isOpen_iUnion (hit_open cφ oV)⟩ (nV.mono fun v hv => mem_iUnion.mpr ⟨0, hv⟩)
    refine isOpen_iff_mem_nhds.mpr fun y hy => ?_
    obtain ⟨y', h1, W, oW, ⟨w, hw⟩, h2⟩ := far y
    have mem : y ∈ ⋃ k, Hit φ W k := hit_steps rev (gen_symm rev h1) (mem_iUnion.mpr ⟨1, w, hw, h2 w hw⟩)
    refine mem_of_superset ((isOpen_iUnion (hit_open cφ oW)).mem_nhds mem) fun z hz hzV => hy ?_
    -- a point of both unions would put `y` into the first one
    have ex : ∀ (k : ℕ) (z : E), z ∈ Hit φ W k → z ∈ ⋃ k, Hit φ V k → y ∈ ⋃ k, Hit φ V k := by
      intro k
      induction k with
      | zero =>
        intro z hz hzV
        exact hit_steps rev (gen_symm rev h1) (hit_step rev ((h2 z hz).symm rev) hzV)
      | succ k ih =>
        rintro z ⟨z', hz', hs⟩ hzV
        exact ih z' hz' (hit_step rev hs hzV)
    obtain ⟨k, hk⟩ := mem_iUnion.mp hz
    exact ex k z hk hzV
  exact mem_iUnion.mp (key ▸ mem_univ x)

/-- **From a compact set** a common number of trajectories is enough. -/
theorem access_compact [Nonempty (Dir E)] (cφ : Continuous φ) (rev : ∀ z, φ (Sampler.flip (φ z)) = Sampler.flip z)
    (far : ∀ y, ∃ y', Relation.ReflTransGen (Two φ) y y' ∧ ∃ W : Set E, IsOpen W ∧ W.Nonempty ∧ ∀ w ∈ W, Two φ y' w)
    {V : Set E} (oV : IsOpen V) (nV : V.Nonempty) {B : Set E} (hB : IsCompact B) : ∃ k, B ⊆ Hit φ V k :=
  hB.elim_directed_cover _ (hit_open cφ oV) (fun x _ => mem_iUnion.mpr (access cφ rev far oV nV x)) (hit_mono rev V).directed_le

end RTS.ClasReach
