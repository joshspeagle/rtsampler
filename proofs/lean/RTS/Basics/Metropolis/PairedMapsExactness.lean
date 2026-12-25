import RTS.Basics.Metropolis.RefreshInsideTrajectory
import RTS.Basics.Metropolis.ReversalPairedMaps

/-!
# Exactness for any reversible dynamics with a flip (paper: `thm:general`)

`Paired` (in `Batches`) collects the conditions on a random map `Ψ ω` with energy error `V ω`. This
file adds what the general theorem needs beyond `Batches`, `Refresh` and `Windows`:

* palindromic words in elementary moves satisfy `Paired`, with one batch per move (`word_paired`);
* a random segment is self-dual, so that a tested path may contain noisy segments
  (`selfDual_batch`);
* the reversible kernel that stays on rejection, the mean energy error, and its equality case.
-/

open MeasureTheory Real ProbabilityTheory
open scoped ENNReal

namespace RTS

/-! ### Words in elementary moves -/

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

/-! ### The reversible kernel and the mean energy error -/

section Mean

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {F : Ω → Ω} {W : Ω → ℝ}

/-- The kernel that moves to `F z = R Ψ z` with the acceptance probability and stays at `z`
otherwise is reversible. -/
theorem stay_reversible (h : FlipSymmetric P F W) {H : Ω × Ω → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ z, (acc W z * H (z, F z) + (1 - acc W z) * H (z, z)) ∂P =
      ∫⁻ z, (acc W z * H (F z, z) + (1 - acc W z) * H (z, z)) ∂P := by
  have ha := measurable_acc h.measW
  have m1 : Measurable fun z => acc W z * H (z, F z) :=
    ha.mul (hH.comp (measurable_id.prodMk h.measF))
  have m2 : Measurable fun z => acc W z * H (F z, z) :=
    ha.mul (hH.comp (h.measF.prodMk measurable_id))
  rw [lintegral_add_left m1, lintegral_add_left m2, lintegral_acc_pair h hH]

theorem batch_stay_reversible {Z B : Type*} [MeasurableSpace Z] [MeasurableSpace B]
    {ρ : Measure Z} {Ξ : Measure B} [IsProbabilityMeasure ρ] [IsProbabilityMeasure Ξ]
    {Ψ : B → Z → Z} {R : Z → Z} {ι : B → B} {V : B → Z → ℝ} (h : Paired ρ Ξ Ψ R ι V)
    {H : Z × Z → ℝ≥0∞} (hH : Measurable H) :
    let a := acc fun p : Z × B => V p.2 p.1
    ∫⁻ p, (a p * H (p.1, R (Ψ p.2 p.1)) + (1 - a p) * H (p.1, p.1)) ∂(ρ.prod Ξ) =
      ∫⁻ p, (a p * H (R (Ψ p.2 p.1), p.1) + (1 - a p) * H (p.1, p.1)) ∂(ρ.prod Ξ) :=
  stay_reversible h.flipSymmetric (H := fun q => H (q.1.1, q.2.1)) (hH.comp (by fun_prop))

/-- `F` carries `e^{-W} P` to `P`. -/
theorem map_withDensity (h : FlipSymmetric P F W) :
    (P.withDensity fun z => ENNReal.ofReal (exp (-W z))).map F = P := by
  have he : Measurable fun z => ENNReal.ofReal (exp (-W z)) :=
    (measurable_exp.comp h.measW.neg).ennreal_ofReal
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have mf : Measurable fun z => f (F z) := hf.comp h.measF
  rw [lintegral_map hf h.measF, lintegral_withDensity_eq_lintegral_mul _ he mf,
    ← h.cov f hf]
  exact lintegral_congr fun z => mul_comm _ _

/-- `E W = E[W (1 - e^{-W})] / 2`. -/
theorem mean_energy (h : FlipSymmetric P F W) (hW : Integrable W P) :
    ∫ z, W z ∂P = (∫ z, W z * (1 - exp (-W z)) ∂P) / 2 := by
  have he : Measurable fun z => exp (-W z) := measurable_exp.comp h.measW.neg
  have hi : Integrable (fun z => W z * exp (-W z)) P := by
    have h1 : Integrable W ((P.withDensity fun z => ENNReal.ofReal (exp (-W z))).map F) := by
      rw [map_withDensity h]; exact hW
    rw [integrable_map_measure h.measW.aestronglyMeasurable h.measF.aemeasurable,
      integrable_withDensity_iff_integrable_smul' he.ennreal_ofReal
        (.of_forall fun _ => ENNReal.ofReal_lt_top)] at h1
    refine h1.neg.congr (.of_forall fun z => ?_)
    simp [h.odd, ENNReal.toReal_ofReal (exp_pos _).le, mul_comm]
  have h2 : ∫ z, W z ∂P = -∫ z, W z * exp (-W z) ∂P := by
    conv_lhs => rw [← map_withDensity h]
    rw [integral_map h.measF.aemeasurable h.measW.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul he.ennreal_ofReal
        (.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_neg]
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp [h.odd, ENNReal.toReal_ofReal (exp_pos _).le, mul_comm]
  simp only [mul_sub, mul_one]
  rw [integral_sub hW hi]; linarith

/-- `E W ≥ 0`, with equality only when `W = 0` almost everywhere. Only `E e^{-W} = 1` is used, so no
flip is needed. -/
theorem mean_energy_nonneg [IsProbabilityMeasure P] (hm : Measurable W)
    (h1 : ∫⁻ z, ENNReal.ofReal (exp (-W z)) ∂P = 1) (hW : Integrable W P) :
    0 ≤ ∫ z, W z ∂P ∧ (∫ z, W z ∂P = 0 ↔ W =ᵐ[P] 0) := by
  have he : Measurable fun z => exp (-W z) := measurable_exp.comp hm.neg
  have hi : Integrable (fun z => exp (-W z)) P := by
    refine ⟨he.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ => (exp_pos _).le), h1]
    exact ENNReal.one_lt_top
  have e1 : ∫ z, exp (-W z) ∂P = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => (exp_pos _).le)
      he.aestronglyMeasurable, h1]; simp
  have h0 : ∀ z, 0 ≤ exp (-W z) - 1 + W z := fun z => by linarith [add_one_le_exp (-W z)]
  have hs : Integrable (fun z => exp (-W z) - 1 + W z) P := (hi.sub (integrable_const _)).add hW
  have e2 : ∫ z, (exp (-W z) - 1 + W z) ∂P = ∫ z, W z ∂P := by
    have hj : Integrable (fun z => exp (-W z) - 1) P := hi.sub (integrable_const _)
    rw [integral_add hj hW, integral_sub hi (integrable_const _), e1]
    simp
  refine ⟨e2 ▸ integral_nonneg h0, ?_⟩
  rw [← e2, integral_eq_zero_iff_of_nonneg h0 hs]
  constructor <;> intro h <;> filter_upwards [h] with z hz
  · by_contra hne
    have := add_one_lt_exp (neg_ne_zero.mpr hne)
    simp only [Pi.zero_apply] at hz
    linarith
  · simp only [Pi.zero_apply] at hz ⊢; simp [hz]

end Mean

end RTS
