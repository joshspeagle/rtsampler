import RTS.Bias.EveryLength.ReachablePoints
import RTS.Bias.RandomLength.RefreshAsReversal
import RTS.Bias.BiasRemarks.FlowRemarks

/-!
# Chains near a flow visit every open set (paper: `thm:every-length`, access)

If `k` trajectories of the map `φ` lead from every point of a compact set into the open set `V`, then a chain whose random maps are close to `φ` with a fixed positive probability
visits `V` after `k` steps with a probability that is bounded below, uniformly in the start and in the chain (`visit`).
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory Metric
open scoped ENNReal RealInnerProductSpace NNReal

namespace RTS.ClasVisit

open Sampler ClasReach BiasKernel GapNoiseDoeblin ZigRev

universe u

theorem fin_low {α : Type*} (t : Finset α) (f : α → ℝ) (h : ∀ x ∈ t, 0 < f x) : ∃ c, 0 < c ∧ ∀ x ∈ t, c ≤ f x := by
  classical
  induction t using Finset.induction with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a t _ ih =>
    obtain ⟨c, c0, hc⟩ := ih fun x hx => h x (Finset.mem_insert_of_mem hx)
    refine ⟨min c (f a), lt_min c0 (h a (Finset.mem_insert_self _ _)), fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hc x hx)

section go

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The points from which `k` trajectories lead into `V`. -/
def Go (φ : Phase E → Phase E) (V : Set E) : ℕ → Set E
  | 0 => V
  | k + 1 => {x | ∃ u : Dir E, (φ (x, u)).1 ∈ Go φ V k}

variable {φ : Phase E → Phase E}

theorem go_open (cφ : Continuous φ) {V : Set E} (oV : IsOpen V) : ∀ k, IsOpen (Go φ V k)
  | 0 => oV
  | k + 1 => by
    have e : Go φ V (k + 1) = Prod.fst '' ((fun p : E × Dir E => (φ p).1) ⁻¹' Go φ V k) := by
      ext x
      simp only [Go, mem_setOf_eq, mem_image, mem_preimage, Prod.exists, exists_and_right, exists_eq_right]
    rw [e]
    exact isOpenMap_fst _ ((go_open cφ oV k).preimage (continuous_fst.comp cφ))

theorem hit_go (V : Set E) : ∀ k, Hit φ V k = Go φ V (2 * k)
  | 0 => rfl
  | k + 1 => by
    have e : 2 * (k + 1) = 2 * k + 1 + 1 := by ring
    ext x
    rw [e]
    simp only [Hit, Go, Two, mem_setOf_eq, hit_go V k]
    constructor
    · rintro ⟨y, hy, u, v, rfl⟩; exact ⟨u, v, hy⟩
    · rintro ⟨u, v, hy⟩; exact ⟨_, hy, u, v, rfl⟩

end go

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → Phase E → Phase E}

/-- A lower bound for one step. -/
theorem kn_low (mY : Measurable fun p : Phase E × Ω => Y p.2 p.1) {x : E} {B : Set E} (mB : MeasurableSet B) {W : Set (Dir E)} {Gd : Set Ω}
    (H : ∀ ω ∈ Gd, ∀ u ∈ W, (Y ω (x, u)).1 ∈ B) : unif E W * P Gd ≤ kn P (fs Y) x B := by
  have mX := meas_fs mY
  have m1 : Measurable fun θ : Dir E × Ω => fs Y θ.2 x θ.1 := mX.comp (f := fun θ : Dir E × Ω => (x, θ)) measurable_prodMk_left
  rw [kn, ker_apply mX, Measure.map_apply m1 mB, ← Measure.prod_prod]
  exact measure_mono fun θ hθ => H θ.2 hθ.2 θ.1 hθ.1

/-- **Chains near `φ` visit `V`**: a lower bound of the probability that is uniform in the start and in the chain. -/
theorem visit {φ : Phase E → Phase E} (cφ : Continuous φ) {V : Set E} (oV : IsOpen V) : ∀ (k : ℕ) {B : Set E}, IsCompact B → B ⊆ Go φ V k →
    ∃ R δ : ℝ, 0 < δ ∧ ∀ g : ℝ, 0 < g → ∃ ε : ℝ, 0 < ε ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → Phase E → Phase E) (Gd : Set Ω),
      (Measurable fun p : Phase E × Ω => Y p.2 p.1) → ENNReal.ofReal g ≤ P Gd → (∀ ω ∈ Gd, ∀ z : Phase E, ‖z.1‖ ≤ R → ‖(Y ω z).1 - (φ z).1‖ ≤ δ) →
        ∀ x ∈ B, ENNReal.ofReal ε ≤ (kn P (fs Y) ^ k) x V := by
  classical
  intro k
  induction k with
  | zero =>
    intro B _ hV
    refine ⟨0, 1, one_pos, fun g _ => ⟨1, one_pos, fun Ω _ P _ Y Gd _ _ _ x hx => ?_⟩⟩
    rw [pow_zero, ENNReal.ofReal_one]
    change 1 ≤ (Kernel.id : Kernel E E) x V
    have hx' : x ∈ V := hV hx
    rw [Kernel.id_apply, Measure.dirac_apply' _ oV.measurableSet, indicator_of_mem hx']; rfl
  | succ k ih =>
    intro B hB hV
    have oO := go_open cφ oV k
    have cf : Continuous fun p : Phase E => (φ p).1 := continuous_fst.comp cφ
    have loc : ∀ x ∈ B, ∃ (N : Set E) (W : Set (Dir E)) (y : E) (r : ℝ), IsOpen N ∧ x ∈ N ∧ IsOpen W ∧ W.Nonempty ∧ 0 < r ∧ closedBall y (2 * r) ⊆ Go φ V k ∧
        ∀ x' ∈ N, ∀ u ∈ W, (φ (x', u)).1 ∈ ball y r := fun x hx => by
      obtain ⟨u, hu⟩ := hV hx
      obtain ⟨r, r0, hr⟩ := Metric.isOpen_iff.mp oO _ hu
      have pre : (fun p : Phase E => (φ p).1) ⁻¹' ball (φ (x, u)).1 (r / 4) ∈ 𝓝 ((x, u) : Phase E) := cf.continuousAt.preimage_mem_nhds (ball_mem_nhds _ (by positivity))
      obtain ⟨N, W, oN, xN, oW, uW, hs⟩ := mem_nhds_prod_iff'.mp pre
      exact ⟨N, W, (φ (x, u)).1, r / 4, oN, xN, oW, ⟨u, uW⟩, by positivity, (closedBall_subset_ball (by linarith)).trans hr, fun x' hx' u' hu' => hs ⟨hx', hu'⟩⟩
    choose! N W y r oN xN oW nW r0 hr hs using loc
    obtain ⟨t, tB, ht⟩ := hB.elim_nhds_subcover N fun x hx => (oN x hx).mem_nhds (xN x hx)
    obtain ⟨B', hB'⟩ : ∃ B', B' = ⋃ x ∈ t, closedBall (y x) (2 * r x) := ⟨_, rfl⟩
    have cB : IsCompact B' := by rw [hB']; exact t.isCompact_biUnion fun x _ => isCompact_closedBall _ _
    have sB : B' ⊆ Go φ V k := by rw [hB']; exact iUnion₂_subset fun x hx => hr x (tB x hx)
    obtain ⟨R', δ', δ0, H⟩ := ih cB sB
    obtain ⟨r₀, r00, hr₀⟩ := fin_low t r fun x hx => r0 x (tB x hx)
    haveI := TextCleanFlow.openPos_unif (E := E)
    obtain ⟨w₀, w00, hw₀⟩ := fin_low t (fun x => (unif E (W x)).toReal) fun x hx =>
      ENNReal.toReal_pos ((oW x (tB x hx)).measure_pos _ (nW x (tB x hx))).ne' (measure_ne_top _ _)
    obtain ⟨R₁, hR₁⟩ := hB.isBounded.exists_norm_le
    refine ⟨max R₁ R', min r₀ δ', lt_min r00 δ0, fun g g0 => ?_⟩
    obtain ⟨ε', ε0, H⟩ := H g g0
    refine ⟨w₀ * g * ε', by positivity, fun Ω _ P _ Y Gd mY hP hY x hx => ?_⟩
    haveI : IsMarkovKernel (kn P (fs Y)) := markov_ker (meas_fs mY)
    obtain ⟨i, it, hi⟩ := mem_iUnion₂.mp (ht hx)
    have low : unif E (W i) * P Gd ≤ kn P (fs Y) x B' := kn_low mY cB.measurableSet fun ω hω u hu => by
      have h1 := hs i (tB i it) x hi u hu
      have h2 := hY ω hω (x, u) ((hR₁ x hx).trans (le_max_left _ _))
      rw [hB']
      refine mem_iUnion₂.mpr ⟨i, it, ?_⟩
      rw [mem_closedBall, dist_eq_norm]
      rw [mem_ball, dist_eq_norm] at h1
      have h3 := hr₀ i it
      have h4 := min_le_left r₀ δ'
      have e : (Y ω (x, u)).1 - y i = ((Y ω (x, u)).1 - (φ (x, u)).1) + ((φ (x, u)).1 - y i) := by abel
      rw [e]
      exact (norm_add_le _ _).trans (by linarith)
    have rest : ∀ y ∈ B', ENNReal.ofReal ε' ≤ (kn P (fs Y) ^ k) y V :=
      H Ω P Y Gd mY hP fun ω hω z hz => (hY ω hω z (hz.trans (le_max_right _ _))).trans (min_le_right _ _)
    rw [add_comm k 1, Kernel.pow_add_apply_eq_lintegral _ 1 k x oV.measurableSet, pow_one]
    calc ENNReal.ofReal (w₀ * g * ε') = ENNReal.ofReal ε' * (ENNReal.ofReal w₀ * ENNReal.ofReal g) := by
          rw [← ENNReal.ofReal_mul w00.le, ← ENNReal.ofReal_mul ε0.le]; congr 1; ring
      _ ≤ ENNReal.ofReal ε' * (unif E (W i) * P Gd) := by
          refine mul_le_mul' le_rfl (mul_le_mul' ?_ hP)
          exact ENNReal.ofReal_le_of_le_toReal (hw₀ i it)
      _ ≤ ENNReal.ofReal ε' * kn P (fs Y) x B' := mul_le_mul' le_rfl low
      _ = ∫⁻ y in B', ENNReal.ofReal ε' ∂kn P (fs Y) x := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ y in B', (kn P (fs Y) ^ k) y V ∂kn P (fs Y) x := setLIntegral_mono' cB.measurableSet rest
      _ ≤ _ := setLIntegral_le_lintegral _ _

end RTS.ClasVisit
