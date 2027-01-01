import RTS.Basics.Metropolis.RefreshInsideTrajectory
import RTS.Basics.Metropolis.ReversalPairedMaps

/-!
# Elementary moves, and random segments in a tested path (paper: `thm:general`)

`Paired` (in `Batches`) collects the conditions on a random map `Ψ ω` with energy error `V ω`. This
file adds to `Batches` and `Refresh`:

* the conditions on elementary moves, with one batch per move (`Elem`), and palindromic words in them satisfy `Paired`
  (`word_paired`);
* a random segment is self-dual, so that a tested path may contain noisy segments
  (`selfDual_batch`).
-/

open MeasureTheory Real ProbabilityTheory
open scoped ENNReal

namespace RTS

/-! ### Elementary moves -/

section Word

variable {Z B σ : Type*} [MeasurableSpace Z] [MeasurableSpace B]

/-- Elementary moves `M s b` with energy errors `w s b`. Each is undone by itself after a flip. -/
structure Elem (ρ : Measure Z) (R : Z → Z) (M : σ → B → Z → Z) (w : σ → B → Z → ℝ) : Prop where
  measM : ∀ s, Measurable fun p : Z × B => M s p.2 p.1
  measw : ∀ s, Measurable fun p : Z × B => w s p.2 p.1
  flip : ∀ z, R (R z) = z
  flipρ : MeasurePreserving R ρ ρ
  pair : ∀ s b z, M s b (R (M s b z)) = R z
  odd : ∀ s b z, w s b (R (M s b z)) = -w s b z
  cov : ∀ s b, ∀ f : Z → ℝ≥0∞, Measurable f →
    ∫⁻ z, f (M s b z) * ENNReal.ofReal (exp (-w s b z)) ∂ρ = ∫⁻ z, f z ∂ρ

/-- The moves of the word in order. -/
def runW (M : σ → B → Z → Z) : List (σ × B) → Z → Z
  | [], z => z
  | m :: l, z => runW M l (M m.1 m.2 z)

/-- The sum of the energy errors along the word. -/
def totW (M : σ → B → Z → Z) (w : σ → B → Z → ℝ) : List (σ × B) → Z → ℝ
  | [], _ => 0
  | m :: l, z => w m.1 m.2 z + totW M w l (M m.1 m.2 z)

variable {ρ : Measure Z} {R : Z → Z} {M : σ → B → Z → Z} {w : σ → B → Z → ℝ}

omit [MeasurableSpace Z] [MeasurableSpace B] in
theorem runW_append (l l' : List (σ × B)) (z : Z) :
    runW M (l ++ l') z = runW M l' (runW M l z) := by
  induction l generalizing z with
  | nil => rfl
  | cons m l ih => exact ih _

omit [MeasurableSpace Z] [MeasurableSpace B] in
theorem totW_append (l l' : List (σ × B)) (z : Z) :
    totW M w (l ++ l') z = totW M w l z + totW M w l' (runW M l z) := by
  induction l generalizing z with
  | nil => simp [totW, runW]
  | cons m l ih => simp only [List.cons_append, totW, runW, ih]; ring

theorem runW_reverse (h : Elem ρ R M w) (l : List (σ × B)) (z : Z) :
    runW M l.reverse (R (runW M l z)) = R z := by
  induction l generalizing z with
  | nil => rfl
  | cons m l ih =>
    rw [List.reverse_cons, runW_append]
    change runW M [m] (runW M l.reverse (R (runW M l (M m.1 m.2 z)))) = _
    rw [ih]; exact h.pair _ _ z

theorem totW_reverse (h : Elem ρ R M w) (l : List (σ × B)) (z : Z) :
    totW M w l.reverse (R (runW M l z)) = -totW M w l z := by
  induction l generalizing z with
  | nil => simp [totW]
  | cons m l ih =>
    rw [List.reverse_cons, totW_append]
    change totW M w l.reverse (R (runW M l (M m.1 m.2 z))) +
      totW M w [m] (runW M l.reverse (R (runW M l (M m.1 m.2 z)))) = _
    rw [ih, runW_reverse h]
    simp only [totW, h.odd]; ring

theorem measurable_word (h : Elem ρ R M w) {n : ℕ} (s : Fin n → σ) :
    (Measurable fun p : Z × (Fin n → B) => runW M (List.ofFn fun i => (s i, p.2 i)) p.1) ∧
      Measurable fun p : Z × (Fin n → B) => totW M w (List.ofFn fun i => (s i, p.2 i)) p.1 := by
  induction n with
  | zero => simpa [runW, totW] using measurable_fst
  | succ n ih =>
    obtain ⟨a, b⟩ := ih fun i => s i.succ
    have m0 : Measurable fun p : Z × (Fin (n + 1) → B) => (p.1, p.2 0) := by fun_prop
    have m1 : Measurable fun p : Z × (Fin (n + 1) → B) =>
        (M (s 0) (p.2 0) p.1, fun i : Fin n => p.2 i.succ) :=
      ((h.measM (s 0)).comp m0).prodMk (by fun_prop)
    simp only [List.ofFn_succ, runW, totW]
    exact ⟨a.comp m1, ((h.measw (s 0)).comp m0).add (b.comp m1)⟩

theorem measurable_word' (h : Elem ρ R M w) (l : List (σ × B)) :
    Measurable (runW M l) ∧ Measurable (totW M w l) := by
  induction l with
  | nil => exact ⟨measurable_id, measurable_const⟩
  | cons m l ih =>
    have e : Measurable fun z : Z => (z, m.2) := measurable_id.prodMk measurable_const
    exact ⟨ih.1.comp ((h.measM m.1).comp e),
      ((h.measw m.1).comp e).add (ih.2.comp ((h.measM m.1).comp e))⟩

theorem lintegral_word (h : Elem ρ R M w) (l : List (σ × B)) {f : Z → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f (runW M l z) * ENNReal.ofReal (exp (-totW M w l z)) ∂ρ = ∫⁻ z, f z ∂ρ := by
  induction l with
  | nil => simp [runW, totW]
  | cons m l ih =>
    obtain ⟨a, b⟩ := measurable_word' h l
    have mF : Measurable fun z => f (runW M l z) * ENNReal.ofReal (exp (-totW M w l z)) :=
      (hf.comp a).mul (measurable_exp.comp b.neg).ennreal_ofReal
    rw [← ih, ← h.cov m.1 m.2 _ mF]
    refine lintegral_congr fun z => ?_
    simp only [runW, totW]
    rw [mul_assoc, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
    congr 3; ring

/-- `lem:words`: a palindromic word in elementary moves satisfies the conditions of the general
theorem. The batches `ω i`, one for each move, may have any joint law that reversal preserves. -/
theorem word_paired (h : Elem ρ R M w) {n : ℕ} {s : Fin n → σ} (hs : ∀ i, s (Fin.rev i) = s i)
    {Ξ : Measure (Fin n → B)} (hΞ : MeasurePreserving (fun ω : Fin n → B => ω ∘ Fin.rev) Ξ Ξ) :
    Paired ρ Ξ (fun ω => runW M (List.ofFn fun i => (s i, ω i))) R (fun ω => ω ∘ Fin.rev)
      (fun ω => totW M w (List.ofFn fun i => (s i, ω i))) := by
  have rev : ∀ ω : Fin n → B, (List.ofFn fun i => (s i, (ω ∘ Fin.rev) i)) =
      (List.ofFn fun i => (s i, ω i)).reverse := by
    intro ω
    have e : (fun i => (s i, (ω ∘ Fin.rev) i)) = (fun i => (s i, ω i)) ∘ Fin.rev := by
      funext i; simp [hs]
    rw [e]
    apply List.ext_getElem <;> simp [Fin.rev]
    intro i h1
    have : n - (i + 1) = n - 1 - i := by omega
    simp [this]
  exact
  { measΨ := (measurable_word h s).1
    measW := (measurable_word h s).2
    flip := h.flip
    flipρ := h.flipρ
    ι_invol := fun ω => by funext i; simp
    ιΞ := hΞ
    pair := fun ω z => by rw [rev, runW_reverse h]
    odd := fun ω z => by rw [rev, totW_reverse h]
    cov := fun ω _ hf => lintegral_word h _ hf }

end Word

/-! ### Random segments inside a tested path -/

section Segment

variable {Z B : Type*} [MeasurableSpace Z] [MeasurableSpace B] {ρ : Measure Z} {Ξ : Measure B}
  [IsProbabilityMeasure ρ] [IsProbabilityMeasure Ξ] {Ψ : B → Z → Z} {R : Z → Z} {ι : B → B}
  {V : B → Z → ℝ}

/-- Draw `ω` from `Ξ`, move by `Ψ ω` and add the energy error to `w`. -/
noncomputable def batchK (Ξ : Measure B) [IsProbabilityMeasure Ξ] (Ψ : B → Z → Z)
    (V : B → Z → ℝ) : Kernel (Z × ℝ) (Z × ℝ) :=
  (Kernel.id ×ₖ Kernel.const (Z × ℝ) Ξ).map
    fun q : (Z × ℝ) × B => (Ψ q.2 q.1.1, q.1.2 + V q.2 q.1.1)

theorem measurable_seg (hΨ : Measurable fun p : Z × B => Ψ p.2 p.1)
    (hV : Measurable fun p : Z × B => V p.2 p.1) :
    Measurable fun q : (Z × ℝ) × B => (Ψ q.2 q.1.1, q.1.2 + V q.2 q.1.1) := by
  have m : Measurable fun q : (Z × ℝ) × B => (q.1.1, q.2) := by fun_prop
  exact (hΨ.comp m).prodMk ((measurable_snd.comp measurable_fst).add (hV.comp m))

theorem lintegral_batchK (hΨ : Measurable fun p : Z × B => Ψ p.2 p.1)
    (hV : Measurable fun p : Z × B => V p.2 p.1) {G : Z × ℝ → ℝ≥0∞} (hG : Measurable G)
    (y : Z × ℝ) : ∫⁻ y', G y' ∂batchK Ξ Ψ V y = ∫⁻ ω, G (Ψ ω y.1, y.2 + V ω y.1) ∂Ξ := by
  have m := measurable_seg hΨ hV
  have mG : Measurable fun q : (Z × ℝ) × B => G (Ψ q.2 q.1.1, q.1.2 + V q.2 q.1.1) := hG.comp m
  unfold batchK
  rw [Kernel.map_apply _ m, lintegral_map hG m, Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, lintegral_prod _ mG.aemeasurable]
  exact lintegral_dirac' _ (Measurable.lintegral_prod_right' mG)

theorem isMarkov_batchK (hΨ : Measurable fun p : Z × B => Ψ p.2 p.1)
    (hV : Measurable fun p : Z × B => V p.2 p.1) : IsMarkovKernel (batchK Ξ Ψ V) := by
  unfold batchK
  exact Kernel.IsMarkovKernel.map _ (measurable_seg hΨ hV)

omit [IsProbabilityMeasure ρ] in
theorem lintegral_regroup [SFinite ρ] {H : (Z × ℝ) × B → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ y, ∫⁻ ω, H (y, ω) ∂Ξ ∂(ρ.prod expMeasure) =
      ∫⁻ q, H ((q.1.1, q.2), q.1.2) ∂((ρ.prod Ξ).prod expMeasure) := by
  have m : Measurable fun q : (Z × B) × ℝ => H ((q.1.1, q.2), q.1.2) := hH.comp (by fun_prop)
  rw [lintegral_prod_symm' _ (Measurable.lintegral_prod_right' hH), lintegral_prod_symm' _ m]
  refine lintegral_congr fun v => ?_
  have m' : Measurable fun p : Z × B => H ((p.1, v), p.2) := hH.comp (by fun_prop)
  rw [lintegral_prod _ m'.aemeasurable]

/-- A random segment is self-dual, because `(z, ω) ↦ (Ψ_ω z, ι ω)` is a deterministic one on the
extended space with the flip `(z, ω) ↦ (R z, ω)`. -/
theorem selfDual_batch (h : Paired ρ Ξ Ψ R ι V) : SelfDual ρ R (batchK Ξ Ψ V) := by
  intro F G hF hG
  have hRm := h.flipρ.measurable
  have hfm : Measurable (flipY R) := (hRm.comp measurable_fst).prodMk measurable_snd
  have hFR : Measurable fun y => F (flipY R y) := hF.comp hfm
  have m := measurable_seg h.measΨ h.measW
  have hm : Measurable fun p : Z × B => (Ψ p.2 p.1, ι p.2) :=
    h.measΨ.prodMk (h.ιΞ.measurable.comp measurable_snd)
  have hR' : MeasurePreserving (Prod.map R (id : B → B)) (ρ.prod Ξ) (ρ.prod Ξ) :=
    h.flipρ.prod (MeasurePreserving.id Ξ)
  have pr : Measurable fun y : (Z × B) × ℝ => (y.1.1, y.2) := by fun_prop
  have key := selfDual_move (ρ := ρ.prod Ξ) (R := Prod.map R (id : B → B)) hm h.measW
    (fun p => Prod.ext (h.flip _) rfl) hR' h.flipSymmetric
    (fun y => F (y.1.1, y.2)) (fun y => G (y.1.1, y.2)) (hF.comp pr) (hG.comp pr)
  have hfm' : Measurable (flipY (Prod.map R (id : B → B))) :=
    (hR'.measurable.comp measurable_fst).prodMk measurable_snd
  have g1 : Measurable fun y : (Z × B) × ℝ => G (y.1.1, y.2) := hG.comp pr
  have g2 : Measurable fun y : (Z × B) × ℝ =>
      F ((flipY (Prod.map R (id : B → B)) y).1.1, (flipY (Prod.map R (id : B → B)) y).2) :=
    (hF.comp pr).comp hfm'
  simp only [moveK, Kernel.lintegral_deterministic' _ g1,
    Kernel.lintegral_deterministic' _ g2] at key
  simp only [lintegral_batchK h.measΨ h.measW hG, lintegral_batchK h.measΨ h.measW hFR]
  have a1 : Measurable fun q : (Z × ℝ) × B => F q.1 * G (Ψ q.2 q.1.1, q.1.2 + V q.2 q.1.1) :=
    (hF.comp measurable_fst).mul (hG.comp m)
  have m2 : Measurable fun q : (Z × ℝ) × B => (flipY R q.1, q.2) :=
    (hfm.comp measurable_fst).prodMk measurable_snd
  have a2 : Measurable fun q : (Z × ℝ) × B =>
      F (flipY R (Ψ q.2 (flipY R q.1).1, (flipY R q.1).2 + V q.2 (flipY R q.1).1)) * G q.1 :=
    (hFR.comp (m.comp m2)).mul (hG.comp measurable_fst)
  have b1 : ∀ y : Z × ℝ, F y * ∫⁻ ω, G (Ψ ω y.1, y.2 + V ω y.1) ∂Ξ =
      ∫⁻ ω, F y * G (Ψ ω y.1, y.2 + V ω y.1) ∂Ξ := fun y =>
    (lintegral_const_mul _ (hG.comp (m.comp measurable_prodMk_left))).symm
  have b2 : ∀ y : Z × ℝ, (∫⁻ ω, F (flipY R (Ψ ω (flipY R y).1, (flipY R y).2 +
      V ω (flipY R y).1)) ∂Ξ) * G y = ∫⁻ ω, F (flipY R (Ψ ω (flipY R y).1, (flipY R y).2 +
      V ω (flipY R y).1)) * G y ∂Ξ := fun y =>
    (lintegral_mul_const _ (hFR.comp (m.comp measurable_prodMk_left))).symm
  simp only [b1, b2]
  rw [lintegral_regroup a1, lintegral_regroup a2]
  exact key

end Segment

end RTS
