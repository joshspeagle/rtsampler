import RTS.Basics.Metropolis.EnergyErrorSymmetry

/-!
# Tested trajectories with refreshes inside (paper: `thm:refresh`)

The state is `(z, w)`, with `w` the running energy error. The algorithm draws `U` uniform on
`(0, 1)`, starts at `w = log U`, runs the segments, each of which adds its energy error to `w`,
and accepts when the final `w` is negative, that is when `U < e^{-W}`. The law of `w = log U` is
`e^w dw` on `w < 0`. Each segment is self-dual up to the flip under `ρ(dz) e^w dw`, and the dual
of a product is the reversed product of the duals.
-/

open MeasureTheory Real ProbabilityTheory
open scoped ENNReal

namespace RTS

variable {Z : Type*} [MeasurableSpace Z] {ρ : Measure Z} [IsProbabilityMeasure ρ] {R : Z → Z}

/-- The measure `e^w dw`. -/
noncomputable def expMeasure : Measure ℝ := volume.withDensity fun w => ENNReal.ofReal (exp w)

theorem measurable_expd : Measurable fun w : ℝ => ENNReal.ofReal (exp w) :=
  measurable_exp.ennreal_ofReal

instance : SFinite expMeasure := by unfold expMeasure; infer_instance

/-- Runs the segments in order and averages `G` over the final state. -/
noncomputable def run : List (Kernel (Z × ℝ) (Z × ℝ)) → (Z × ℝ → ℝ≥0∞) → Z × ℝ → ℝ≥0∞
  | [], G => G
  | κ :: l, G => fun y => ∫⁻ y', run l G y' ∂κ y

theorem measurable_run (l : List (Kernel (Z × ℝ) (Z × ℝ))) {G : Z × ℝ → ℝ≥0∞}
    (hG : Measurable G) : Measurable (run l G) := by
  induction l with
  | nil => exact hG
  | cons κ l ih => exact ih.lintegral_kernel

theorem run_append (l l' : List (Kernel (Z × ℝ) (Z × ℝ))) (G : Z × ℝ → ℝ≥0∞) :
    run (l ++ l') G = run l (run l' G) := by
  induction l with
  | nil => rfl
  | cons κ l ih => simp only [List.cons_append, run, ih]

/-- The flip acts on `z` and leaves `w` alone. -/
def flipY (R : Z → Z) (y : Z × ℝ) : Z × ℝ := (R y.1, y.2)

/-- A segment equals its own adjoint after conjugation by the flip. -/
def SelfDual (ρ : Measure Z) (R : Z → Z) (κ : Kernel (Z × ℝ) (Z × ℝ)) : Prop :=
  ∀ F G : Z × ℝ → ℝ≥0∞, Measurable F → Measurable G →
    ∫⁻ y, F y * ∫⁻ y', G y' ∂κ y ∂(ρ.prod expMeasure) =
      ∫⁻ y, (∫⁻ y', F (flipY R y') ∂κ (flipY R y)) * G y ∂(ρ.prod expMeasure)

omit [IsProbabilityMeasure ρ] in
theorem run_dual (hR : ∀ z, R (R z) = z) (hRm : Measurable R)
    (l : List (Kernel (Z × ℝ) (Z × ℝ))) (hl : ∀ κ ∈ l, SelfDual ρ R κ)
    {F G : Z × ℝ → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G) :
    ∫⁻ y, F y * run l G y ∂(ρ.prod expMeasure) =
      ∫⁻ y, run l.reverse (fun y => F (flipY R y)) (flipY R y) * G y ∂(ρ.prod expMeasure) := by
  have hfm : Measurable (flipY R) := (hRm.comp measurable_fst).prodMk measurable_snd
  have hff : ∀ y, flipY R (flipY R y) = y := fun y => by simp [flipY, hR]
  induction l generalizing F with
  | nil => simp [run, hff]
  | cons κ l ih =>
    have hF' : Measurable fun y => ∫⁻ y', F (flipY R y') ∂κ (flipY R y) :=
      (Measurable.lintegral_kernel (κ := κ) (hF.comp hfm)).comp hfm
    simp only [run]
    rw [hl κ (by simp) F _ hF (measurable_run l hG),
      ih (fun κ' h => hl κ' (by simp [h])) hF']
    simp only [hff, List.reverse_cons, run_append, run]

/-- A deterministic trajectory with energy error `W`. -/
noncomputable def moveK (Ψ : Z → Z) (W : Z → ℝ) (hΨ : Measurable Ψ) (hW : Measurable W) :
    Kernel (Z × ℝ) (Z × ℝ) :=
  Kernel.deterministic (fun y => (Ψ y.1, y.2 + W y.1))
    ((hΨ.comp measurable_fst).prodMk (measurable_snd.add (hW.comp measurable_fst)))

theorem selfDual_move {Ψ : Z → Z} {W : Z → ℝ} (hΨ : Measurable Ψ) (hW : Measurable W)
    (hR : ∀ z, R (R z) = z) (hRρ : MeasurePreserving R ρ ρ)
    (h : FlipSymmetric ρ (fun z => R (Ψ z)) W) : SelfDual ρ R (moveK Ψ W hΨ hW) := by
  intro F G hF hG
  have hRm := hRρ.measurable
  have hT : Measurable fun y : Z × ℝ => (Ψ y.1, y.2 + W y.1) :=
    (hΨ.comp measurable_fst).prodMk (measurable_snd.add (hW.comp measurable_fst))
  have hfm : Measurable (flipY R) := (hRm.comp measurable_fst).prodMk measurable_snd
  have hFR : Measurable fun y => F (flipY R y) := hF.comp hfm
  simp only [moveK, Kernel.lintegral_deterministic' _ hG, Kernel.lintegral_deterministic' _ hFR]
  have m1 : Measurable fun y : Z × ℝ => F y * G (Ψ y.1, y.2 + W y.1) := hF.mul (hG.comp hT)
  have m2 : Measurable fun y : Z × ℝ =>
      F (flipY R (Ψ (flipY R y).1, (flipY R y).2 + W (flipY R y).1)) * G y :=
    (hF.comp (hfm.comp (hT.comp hfm))).mul hG
  rw [lintegral_prod _ m1.aemeasurable, lintegral_prod_symm' _ m2]
  -- shift `w` by the energy error
  have shift : ∀ z, ∫⁻ w, F (z, w) * G (Ψ z, w + W z) ∂expMeasure =
      ∫⁻ v, F (z, v - W z) * G (Ψ z, v) * ENNReal.ofReal (exp (-W z)) ∂expMeasure := by
    intro z
    have a1 : Measurable fun w => F (z, w) * G (Ψ z, w + W z) := m1.comp measurable_prodMk_left
    have a2 : Measurable fun v => F (z, v - W z) * G (Ψ z, v) * ENNReal.ofReal (exp (-W z)) :=
      ((hF.comp (measurable_const.prodMk (measurable_id.sub_const _))).mul
        (hG.comp (measurable_const.prodMk measurable_id))).mul_const _
    unfold expMeasure
    rw [lintegral_withDensity_eq_lintegral_mul _ measurable_expd a1,
      lintegral_withDensity_eq_lintegral_mul _ measurable_expd a2,
      ← lintegral_sub_right_eq_self _ (W z)]
    refine lintegral_congr fun v => ?_
    simp only [Pi.mul_apply, sub_add_cancel]
    rw [sub_eq_add_neg v, exp_add, ENNReal.ofReal_mul (exp_pos _).le]
    ring
  simp only [shift]
  have m3 : Measurable fun p : Z × ℝ =>
      F (p.1, p.2 - W p.1) * G (Ψ p.1, p.2) * ENNReal.ofReal (exp (-W p.1)) :=
    ((hF.comp (measurable_fst.prodMk (measurable_snd.sub (hW.comp measurable_fst)))).mul
      (hG.comp ((hΨ.comp measurable_fst).prodMk measurable_snd))).mul
      ((measurable_exp.comp (hW.comp measurable_fst).neg).ennreal_ofReal)
  rw [lintegral_lintegral_swap m3.aemeasurable]
  refine lintegral_congr fun v => ?_
  -- change variables by the involution, then flip
  have hf : Measurable fun x => F (R (Ψ x), v + W x) * G (R x, v) :=
    (hF.comp ((hRm.comp hΨ).prodMk (measurable_const.add hW))).mul
      (hG.comp (hRm.prodMk measurable_const))
  have c1 := h.cov _ hf
  have i1 : ∀ z, R (Ψ (R (Ψ z))) = z := h.invol
  have o1 : ∀ z, W (R (Ψ z)) = -W z := h.odd
  simp only [i1, o1, hR, ← sub_eq_add_neg] at c1
  rw [c1, ← hRρ.lintegral_comp hf]
  simp [flipY, hR]

/-- A refresh acts on `z` by the kernel `O` and leaves `w` alone. -/
noncomputable def refreshK (O : Kernel Z Z) : Kernel (Z × ℝ) (Z × ℝ) :=
  (O.comap Prod.fst measurable_fst) ×ₖ (Kernel.deterministic Prod.snd measurable_snd)

theorem lintegral_refreshK (O : Kernel Z Z) [IsMarkovKernel O] {G : Z × ℝ → ℝ≥0∞}
    (hG : Measurable G) (y : Z × ℝ) : ∫⁻ y', G y' ∂refreshK O y = ∫⁻ z, G (z, y.2) ∂O y.1 := by
  unfold refreshK
  rw [Kernel.lintegral_prod _ _ _ hG]
  refine lintegral_congr fun z => ?_
  have hs : Measurable fun w => G (z, w) := hG.comp measurable_prodMk_left
  exact Kernel.lintegral_deterministic' _ hs

/-- `hsym` says that `ρ(dz) O(z, dz')` is symmetric and `hflip` that `O(R z, R A) = O(z, A)`. -/
theorem selfDual_refresh {O : Kernel Z Z} [IsMarkovKernel O] (hRm : Measurable R)
    (hsym : (ρ ⊗ₘ O).map Prod.swap = ρ ⊗ₘ O)
    (hflip : ∀ z, (O (R z)).map R = O z) : SelfDual ρ R (refreshK O) := by
  intro F G hF hG
  have hfm : Measurable (flipY R) := (hRm.comp measurable_fst).prodMk measurable_snd
  have hFR : Measurable fun y => F (flipY R y) := hF.comp hfm
  simp only [lintegral_refreshK O hG, lintegral_refreshK O hFR]
  have e2 : ∀ y : Z × ℝ, ∫⁻ z, F (flipY R (z, (flipY R y).2)) ∂O (flipY R y).1 =
      ∫⁻ z, F (z, y.2) ∂O y.1 := by
    intro y
    have hs : Measurable fun z => F (z, y.2) := hF.comp (measurable_id.prodMk measurable_const)
    rw [← hflip y.1, lintegral_map hs hRm]
    rfl
  simp only [e2]
  have k1 : Measurable fun y : Z × ℝ => ∫⁻ z, G (z, y.2) ∂O y.1 := by
    have := Measurable.lintegral_kernel (κ := refreshK O) hG
    simpa only [lintegral_refreshK O hG] using this
  have k2 : Measurable fun y : Z × ℝ => ∫⁻ z, F (z, y.2) ∂O y.1 := by
    have := Measurable.lintegral_kernel (κ := refreshK O) hF
    simpa only [lintegral_refreshK O hF] using this
  have q1 : Measurable fun y : Z × ℝ => F y * ∫⁻ z, G (z, y.2) ∂O y.1 := hF.mul k1
  have q2 : Measurable fun y : Z × ℝ => (∫⁻ z, F (z, y.2) ∂O y.1) * G y := k2.mul hG
  rw [lintegral_prod_symm' _ q1, lintegral_prod_symm' _ q2]
  refine lintegral_congr fun w => ?_
  have f1 : Measurable fun z => F (z, w) := hF.comp (measurable_id.prodMk measurable_const)
  have g1 : Measurable fun z => G (z, w) := hG.comp (measurable_id.prodMk measurable_const)
  have p1 : Measurable fun p : Z × Z => F (p.1, w) * G (p.2, w) :=
    (f1.comp measurable_fst).mul (g1.comp measurable_snd)
  have p2 : Measurable fun p : Z × Z => F (p.2, w) * G (p.1, w) :=
    (f1.comp measurable_snd).mul (g1.comp measurable_fst)
  calc ∫⁻ z, F (z, w) * ∫⁻ z', G (z', w) ∂O z ∂ρ
      = ∫⁻ p, F (p.1, w) * G (p.2, w) ∂(ρ ⊗ₘ O) := by
        rw [Measure.lintegral_compProd p1]
        exact lintegral_congr fun z => (lintegral_const_mul _ g1).symm
    _ = ∫⁻ p, F (p.2, w) * G (p.1, w) ∂(ρ ⊗ₘ O) := by
        conv_lhs => rw [← hsym]
        rw [lintegral_map p1 measurable_swap]
        rfl
    _ = ∫⁻ z, (∫⁻ z', F (z', w) ∂O z) * G (z, w) ∂ρ := by
        rw [Measure.lintegral_compProd p2]
        exact lintegral_congr fun z => lintegral_mul_const (G (z, w)) f1

/-- Indicator of acceptance, `w < 0`. -/
noncomputable def neg01 (y : Z × ℝ) : ℝ≥0∞ := if y.2 < 0 then 1 else 0

theorem measurable_neg01 : Measurable (neg01 : Z × ℝ → ℝ≥0∞) :=
  Measurable.ite (measurable_snd measurableSet_Iio) measurable_const measurable_const

theorem lintegral_neg_exp : ∫⁻ w, (if w < 0 then 1 else 0) ∂expMeasure = 1 := by
  have h1 : Measurable fun w : ℝ => if w < 0 then (1:ℝ≥0∞) else 0 :=
    Measurable.ite measurableSet_Iio measurable_const measurable_const
  unfold expMeasure
  rw [lintegral_withDensity_eq_lintegral_mul _ measurable_expd h1]
  have : ∀ w : ℝ, ((fun w : ℝ => ENNReal.ofReal (exp w)) * fun w : ℝ => if w < 0 then (1:ℝ≥0∞) else 0) w =
      (Set.Iio 0).indicator (fun w => ENNReal.ofReal (exp w)) w := by
    intro w; by_cases hw : w < 0 <;> simp [Set.indicator, hw]
  simp only [this]
  rw [lintegral_indicator measurableSet_Iio, setLIntegral_congr Iio_ae_eq_Iic,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_Iic 0)
      (.of_forall fun _ => (exp_pos _).le), integral_exp_Iic]
  simp

theorem run_one (l : List (Kernel (Z × ℝ) (Z × ℝ))) (hl : ∀ κ ∈ l, IsMarkovKernel κ) :
    run l (fun _ => 1) = fun _ => 1 := by
  induction l with
  | nil => rfl
  | cons κ l ih =>
    have : IsMarkovKernel κ := hl κ (by simp)
    simp [run, ih fun κ' h => hl κ' (by simp [h])]

theorem run_add (l : List (Kernel (Z × ℝ) (Z × ℝ))) {G G' : Z × ℝ → ℝ≥0∞} (hG : Measurable G) :
    run l (fun y => G y + G' y) = fun y => run l G y + run l G' y := by
  induction l with
  | nil => rfl
  | cons κ l ih =>
    funext y
    simp only [run, ih]
    exact lintegral_add_left (measurable_run l hG) _

/-- `thm:refresh`(ii): a palindromic sequence of self-dual segments, tested once at its end,
preserves `ρ`. On acceptance the chain moves to the end point, on rejection to `R z`. -/
theorem tested_path_invariant (hR : ∀ z, R (R z) = z) (hRρ : MeasurePreserving R ρ ρ)
    {l : List (Kernel (Z × ℝ) (Z × ℝ))} (hpal : l.reverse = l) (hl : ∀ κ ∈ l, SelfDual ρ R κ)
    (hM : ∀ κ ∈ l, IsMarkovKernel κ) {g : Z → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y, neg01 y * (run l (fun y => neg01 y * g y.1) y +
      run l (fun y => if y.2 < 0 then 0 else 1) y * g (R y.1)) ∂(ρ.prod expMeasure) =
      ∫⁻ z, g z ∂ρ := by
  have hRm := hRρ.measurable
  have n0 := measurable_neg01 (Z := Z)
  have hn : Measurable fun y : Z × ℝ => if y.2 < 0 then (0:ℝ≥0∞) else 1 :=
    Measurable.ite (measurable_snd measurableSet_Iio) measurable_const measurable_const
  have hg1 : Measurable fun y : Z × ℝ => g y.1 := hg.comp measurable_fst
  have hgR : Measurable fun y : Z × ℝ => g (R y.1) := hg.comp (hRm.comp measurable_fst)
  have hfm : Measurable (flipY R) := (hRm.comp measurable_fst).prodMk measurable_snd
  have flipm : MeasurePreserving (flipY R) (ρ.prod expMeasure) (ρ.prod expMeasure) :=
    hRρ.prod (MeasurePreserving.id expMeasure)
  have a1 : Measurable fun y : Z × ℝ => neg01 y * g y.1 := n0.mul hg1
  have a2 : Measurable fun y : Z × ℝ => neg01 y * run l (fun y => neg01 y * g y.1) y :=
    n0.mul (measurable_run l a1)
  have a3 : Measurable fun y : Z × ℝ => neg01 y * (run l neg01 y * g (R y.1)) :=
    n0.mul ((measurable_run l n0).mul hgR)
  -- accepted moves
  have h1 : ∫⁻ y, neg01 y * run l (fun y => neg01 y * g y.1) y ∂(ρ.prod expMeasure) =
      ∫⁻ y, neg01 y * (run l neg01 y * g (R y.1)) ∂(ρ.prod expMeasure) := by
    rw [run_dual hR hRm l hl n0 a1, hpal,
      ← flipm.lintegral_comp a3]
    refine lintegral_congr fun y => ?_
    have e : (fun y : Z × ℝ => neg01 (flipY R y)) = (neg01 : Z × ℝ → ℝ≥0∞) := rfl
    have e' : neg01 (flipY R y) = neg01 y := rfl
    have e'' : R (flipY R y).1 = y.1 := hR _
    rw [e, e', e'']; ring
  simp only [mul_add]
  rw [lintegral_add_left a2, h1,
    ← lintegral_add_left a3]
  have hsum : ∀ y : Z × ℝ, run l neg01 y + run l (fun y => if y.2 < 0 then 0 else 1) y = 1 := by
    intro y
    have := congrFun (run_add l (G' := fun y => if y.2 < 0 then 0 else 1) n0) y
    rw [← this]
    have e : (fun y : Z × ℝ => neg01 y + if y.2 < 0 then (0:ℝ≥0∞) else 1) = fun _ => 1 := by
      funext y; by_cases h : y.2 < 0 <;> simp [neg01, h]
    rw [e, run_one l hM]
  have : ∀ y : Z × ℝ, neg01 y * (run l neg01 y * g (R y.1)) +
      neg01 y * (run l (fun y => if y.2 < 0 then 0 else 1) y * g (R y.1)) =
      g (R y.1) * (if y.2 < 0 then 1 else 0) := by
    intro y
    rw [← mul_add, ← add_mul, hsum, one_mul, mul_comm]; rfl
  simp only [this]
  have b1 : Measurable fun z => g (R z) := hg.comp hRm
  have b2 : Measurable fun w : ℝ => if w < 0 then (1:ℝ≥0∞) else 0 :=
    Measurable.ite measurableSet_Iio measurable_const measurable_const
  rw [lintegral_prod_mul b1.aemeasurable b2.aemeasurable, lintegral_neg_exp, mul_one]
  exact hRρ.lintegral_comp hg

/-- A refresh with `ρ(dz) O(z, dz')` symmetric preserves `ρ`. -/
theorem refresh_invariant {O : Kernel Z Z} [IsMarkovKernel O]
    (hsym : (ρ ⊗ₘ O).map Prod.swap = ρ ⊗ₘ O) : O.Invariant ρ := by
  have h1 : (ρ ⊗ₘ O).snd = O ∘ₘ ρ := Measure.snd_compProd ρ O
  have h2 : (ρ ⊗ₘ O).fst = ρ := Measure.fst_compProd ρ O
  have h3 : (ρ ⊗ₘ O).snd = (ρ ⊗ₘ O).fst := by
    conv_lhs => rw [← hsym]
    exact Measure.snd_map_swap
  unfold Kernel.Invariant
  rw [← h1, h3, h2]

omit [IsProbabilityMeasure ρ] in
/-- `thm:refresh`(i): a product of kernels that preserve `ρ` preserves `ρ`. -/
theorem product_invariant (l : List (Kernel Z Z)) (h : ∀ κ ∈ l, κ.Invariant ρ) :
    (l.foldr (fun κ η => κ ∘ₖ η) Kernel.id).Invariant ρ := by
  induction l with
  | nil => exact Measure.id_comp
  | cons κ l ih => exact (h κ (by simp)).comp (ih fun κ' h' => h κ' (by simp [h']))

end RTS
