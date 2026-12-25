import RTS.Basics.LinearChains.StationaryChainLimits
import RTS.Bias.RandomLength.MixedSchemeBias

/-!
# Words with independent noise at every kick (paper: `prop:noisy-scheme`)

A trajectory is a word of drifts and kicks. The sub-move number `i` gets the member `ω i` of a sequence of independent
standard Gaussian vectors, and a kick uses the score `s + σ ω i`. `rn` is the end of a trajectory, `wn` its energy error and
`Ew` the mean of a function of the end with the weight `e^{-W}`. The means of a word are the iterated means of its parts
(`Ew_append`), and their exponential moments have bounds that depend only on the path length (`mom`). The reversed word gives
the exchange of the ends (`rev_word`). The words of whole trajectories, in which kicks that meet are one kick, are in
`NmixMerge`.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal

set_option linter.unusedSectionVars false

namespace RTS.NmixWord

open Sampler Existence FlowMap FlowSteps ShadowThm ShadowDensity BiasKernel BiasMain BiasTame BiasSource BiasRun BiasDrift
open MixtWord BiasRadial
open CoordPath (seqL cons cons_law measurable_cons)
open BiasExp (em em_nonneg int_expn exp_convex Gr gr_one)

/-! ### Sequences of independent vectors -/

section stream

/-- A sequence without its first member. -/
def sh {Ω : Type*} (ω : ℕ → Ω) : ℕ → Ω := fun i => ω (i + 1)

/-- The first `n` members in reverse order. -/
def rv {Ω : Type*} (n : ℕ) (ω : ℕ → Ω) : ℕ → Ω := fun i => if i < n then ω (n - 1 - i) else ω i

/-- The permutation of the indices. -/
def rvE (n : ℕ) : ℕ ≃ ℕ where
  toFun i := if i < n then n - 1 - i else i
  invFun i := if i < n then n - 1 - i else i
  left_inv i := by dsimp only; split_ifs <;> omega
  right_inv i := by dsimp only; split_ifs <;> omega

variable {Ω : Type*} [MeasurableSpace Ω] {N : Measure Ω} [IsProbabilityMeasure N]

theorem meas_sh : Measurable (sh : (ℕ → Ω) → ℕ → Ω) := measurable_pi_iff.mpr fun i => measurable_pi_apply (i + 1)

theorem cons_mp : MeasurePreserving (cons (Ω := Ω)) (N.prod (seqL N)) (seqL N) := ⟨measurable_cons, cons_law⟩

/-- The first member and the rest. -/
theorem lint_cons {F : (ℕ → Ω) → ℝ≥0∞} (mF : Measurable F) :
    ∫⁻ ω, F ω ∂seqL N = ∫⁻ ζ, ∫⁻ ω, F (cons (ζ, ω)) ∂seqL N ∂N := by
  rw [← (cons_mp (N := N)).lintegral_comp mF]
  exact lintegral_prod (fun p => F (cons p)) (mF.comp measurable_cons).aemeasurable

theorem int_cons {F : (ℕ → Ω) → ℝ} (iF : Integrable F (seqL N)) :
    ∫ ω, F ω ∂seqL N = ∫ ζ, ∫ ω, F (cons (ζ, ω)) ∂seqL N ∂N := by
  have mp := cons_mp (N := N)
  have i' : Integrable (fun p => F (cons p)) (N.prod (seqL N)) := mp.integrable_comp_of_integrable iF
  have e : ∫ ω, F ω ∂seqL N = ∫ p, F (cons p) ∂N.prod (seqL N) := by
    have := integral_map (μ := N.prod (seqL N)) (φ := cons) mp.measurable.aemeasurable (f := F)
      (by rw [mp.map_eq]; exact iF.aestronglyMeasurable)
    rwa [mp.map_eq] at this
  rw [e, integral_prod _ i']

theorem rv_law (n : ℕ) : MeasurePreserving (rv (Ω := Ω) n) (seqL N) (seqL N) := by
  have h := Measure.infinitePi_map_piCongrLeft (X := fun _ : ℕ => Ω) (fun _ => N) (rvE n)
  have key : ∀ ω : ℕ → Ω, (MeasurableEquiv.piCongrLeft (fun _ : ℕ => Ω) (rvE n)) ω = rv n ω := fun ω => by
    funext i
    obtain ⟨j, rfl⟩ := (rvE n).surjective i
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
    by_cases hj : j < n
    · have h1 : (rvE n) j = n - 1 - j := by simp [rvE, hj]
      have h2 : n - 1 - j < n := by omega
      rw [h1]; simp only [rv, h2, if_true]; congr 1; omega
    · have h1 : (rvE n) j = j := by simp [rvE, hj]
      rw [h1]; simp [rv, hj]
  refine ⟨measurable_pi_iff.mpr fun i => ?_, ?_⟩
  · unfold rv; split_ifs <;> exact measurable_pi_apply _
  · have e : (rv n : (ℕ → Ω) → ℕ → Ω) = MeasurableEquiv.piCongrLeft (fun _ : ℕ => Ω) (rvE n) := funext fun ω => (key ω).symm
    rw [e]; exact h

/-- The sub-moves of a word with the members of the sequence. A drift does not use its member. -/
def pn {Ω : Type*} : List Sub → (ℕ → Ω) → List (Sub × Ω)
  | [], _ => []
  | m :: l, ω => (m, ω 0) :: pn l (sh ω)

omit [MeasurableSpace Ω] in
theorem pn_len (l : List Sub) (ω : ℕ → Ω) : (pn l ω).length = l.length := by
  induction l generalizing ω with
  | nil => rfl
  | cons m l ih => simp [pn, ih]

omit [MeasurableSpace Ω] in
theorem pn_get (l : List Sub) (ω : ℕ → Ω) (i : ℕ) (h : i < (pn l ω).length) :
    (pn l ω)[i] = (l[i]'(by rwa [pn_len] at h), ω i) := by
  induction l generalizing ω i with
  | nil => simp [pn] at h
  | cons m l ih =>
    cases i with
    | zero => rfl
    | succ i => simp only [pn, List.getElem_cons_succ]; exact ih (sh ω) i (by simpa [pn] using h)

omit [MeasurableSpace Ω] in
/-- The reversed list is the reversed word with the members in reverse order. -/
theorem pn_rev (l : List Sub) (ω : ℕ → Ω) : (pn l ω).reverse = pn l.reverse (rv l.length ω) := by
  refine List.ext_getElem (by simp [pn_len]) fun i h1 h2 => ?_
  have hi : i < l.length := by simpa [pn_len] using h1
  rw [List.getElem_reverse, pn_get, pn_get, List.getElem_reverse]
  simp only [rv, hi, if_true, pn_len]

end stream

/-! ### Path lengths -/

section arcs

theorem darc_cons (m : Sub) (l : List Sub) : darc (m :: l) = darc [m] + darc l := by cases m <;> simp [darc]

theorem karc_cons (m : Sub) (l : List Sub) : karc (m :: l) = karc [m] + karc l := by cases m <;> simp [karc]

/-- Words of path length at most `S` with kick arcs of at most one. -/
structure Ad (S : ℝ) (l : List Sub) : Prop where
  d : darc l ≤ S
  k : karc l ≤ S
  s : ∀ m ∈ l, karc [m] ≤ 1

variable {S : ℝ} {m : Sub} {l l' : List Sub}

theorem Ad.S0 (h : Ad S l) : 0 ≤ S := (darc_nonneg l).trans h.d

theorem Ad.tail (h : Ad S (m :: l)) : Ad S l :=
  ⟨by have := h.d; rw [darc_cons] at this; linarith [darc_nonneg [m]],
    by have := h.k; rw [karc_cons] at this; linarith [karc_nonneg [m]], fun m' hm => h.s m' (by simp [hm])⟩

theorem Ad.head (h : Ad S (m :: l)) : Ad S [m] :=
  ⟨by have := h.d; rw [darc_cons] at this; linarith [darc_nonneg l],
    by have := h.k; rw [karc_cons] at this; linarith [karc_nonneg l], fun m' hm => h.s m' (by simp at hm; simp [hm])⟩

theorem Ad.left (h : Ad S (l ++ l')) : Ad S l :=
  ⟨by have := h.d; rw [darc_append] at this; linarith [darc_nonneg l'],
    by have := h.k; rw [karc_append] at this; linarith [karc_nonneg l'], fun m' hm => h.s m' (by simp [hm])⟩

theorem Ad.right (h : Ad S (l ++ l')) : Ad S l' :=
  ⟨by have := h.d; rw [darc_append] at this; linarith [darc_nonneg l],
    by have := h.k; rw [karc_append] at this; linarith [karc_nonneg l], fun m' hm => h.s m' (by simp [hm])⟩

theorem Ad.nil (S0 : 0 ≤ S) : Ad S [] := ⟨by simpa [darc] using S0, by simpa [karc] using S0, by simp⟩

end arcs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### Trajectories -/

section defs

variable (L : E → ℝ) (σ : ℝ)

/-- The field of a kick with the noise vector `ζ` at the noise level `σ`. -/
noncomputable def nf (ζ x : E) : E := (cod E : ℝ)⁻¹ • (scr L x + σ • ζ)

/-- The end of a word. -/
noncomputable def rn (l : List Sub) (ω : ℕ → E) (z : Phase E) : Phase E := run (nf L σ) (pn l ω) z

/-- The energy error of a word. -/
noncomputable def wn (l : List Sub) (ω : ℕ → E) (z : Phase E) : ℝ := energy L (nf L σ) (pn l ω) z

/-- One sub-move. -/
noncomputable def am (m : Sub) (ζ : E) (z : Phase E) : Phase E := act (nf L σ) (m, ζ) z

/-- The energy error of one sub-move. -/
noncomputable def wm (m : Sub) (ζ : E) (z : Phase E) : ℝ := L (am L σ m ζ z).1 - L z.1 + cod E * lz (nf L σ) (m, ζ) z

/-- The sum of the noises of the kicks with their arcs as weights. -/
noncomputable def ns {E : Type*} [NormedAddCommGroup E] : List Sub → (ℕ → E) → ℝ
  | [], _ => 0
  | m :: l, ω => karc [m] * ‖ω 0‖ + ns l (sh ω)

end defs

variable {L : E → ℝ} {σ : ℝ}

theorem rn_nil (ω : ℕ → E) (z : Phase E) : rn L σ [] ω z = z := rfl

theorem wn_nil (ω : ℕ → E) (z : Phase E) : wn L σ [] ω z = 0 := by simp [wn, energy, pn, run, tot]

theorem rn_cons (m : Sub) (l : List Sub) (ω : ℕ → E) (z : Phase E) :
    rn L σ (m :: l) ω z = rn L σ l (sh ω) (am L σ m (ω 0) z) := rfl

theorem wn_cons (m : Sub) (l : List Sub) (ω : ℕ → E) (z : Phase E) :
    wn L σ (m :: l) ω z = wm L σ m (ω 0) z + wn L σ l (sh ω) (am L σ m (ω 0) z) := by
  simp only [wn, energy, pn, run, tot, wm, am]; ring

theorem am_move (m : Sub) (ζ : E) (z : Phase E) : ‖(am L σ m ζ z).1 - z.1‖ ≤ darc [m] := by
  cases m with
  | drift a => simp [am, act, darc, norm_smul, norm_dir]
  | kick a => simp [am, act, darc]

theorem rn_move (l : List Sub) (ω : ℕ → E) (z : Phase E) : ‖(rn L σ l ω z).1 - z.1‖ ≤ darc l := by
  induction l generalizing ω z with
  | nil => simp [rn_nil, darc]
  | cons m l ih =>
    rw [rn_cons, darc_cons]
    have e : (rn L σ l (sh ω) (am L σ m (ω 0) z)).1 - z.1 =
        ((am L σ m (ω 0) z).1 - z.1) + ((rn L σ l (sh ω) (am L σ m (ω 0) z)).1 - (am L σ m (ω 0) z).1) := by abel
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add (am_move _ _ _) (ih _ _))

theorem rn_norm {S : ℝ} {l : List Sub} (hl : darc l ≤ S) (ω : ℕ → E) (z : Phase E) : ‖(rn L σ l ω z).1‖ ≤ ‖z.1‖ + S := by
  have := norm_le_norm_add_norm_sub' (rn L σ l ω z).1 z.1
  linarith [rn_move (L := L) (σ := σ) l ω z]

theorem ns_nonneg {E : Type*} [NormedAddCommGroup E] (l : List Sub) (ω : ℕ → E) : 0 ≤ ns l ω := by
  induction l generalizing ω with
  | nil => exact le_rfl
  | cons m l ih => exact add_nonneg (mul_nonneg (karc_nonneg _) (norm_nonneg _)) (ih _)

variable [MeasurableSpace E] [BorelSpace E] {m b M Γ γ : ℝ}

/-! ### Measurability -/

theorem meas_nf (h : Tame L m b M Γ γ) (σ : ℝ) : Measurable fun p : E × E => nf L σ p.2 p.1 := by
  have ms := h.contScr.continuous.measurable
  exact ((ms.comp measurable_fst).add (measurable_snd.const_smul σ)).const_smul _

theorem meas_am (h : Tame L m b M Γ γ) (σ : ℝ) (s : Sub) :
    Measurable (fun p : Phase E × E => am L σ s p.2 p.1) ∧ Measurable (fun p : Phase E × E => wm L σ s p.2 p.1) := by
  have h1 := measurable_act (meas_nf h σ) s
  have h2 := measurable_lz (meas_nf h σ) s
  have mL := h.smooth.continuous.measurable
  exact ⟨h1, ((mL.comp (measurable_fst.comp h1)).sub (mL.comp (measurable_fst.comp measurable_fst))).add (h2.const_mul _)⟩

theorem meas_rn (h : Tame L m b M Γ γ) (σ : ℝ) (l : List Sub) :
    Measurable (fun p : Phase E × (ℕ → E) => rn L σ l p.2 p.1) ∧
        Measurable (fun p : Phase E × (ℕ → E) => wn L σ l p.2 p.1) := by
  induction l with
  | nil =>
    refine ⟨measurable_fst, ?_⟩
    simp only [wn_nil]; exact measurable_const
  | cons s l ih =>
    have m0 : Measurable fun p : Phase E × (ℕ → E) => (p.1, p.2 0) :=
      measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd)
    have a := (meas_am h σ s).1.comp m0
    have b := (meas_am h σ s).2.comp m0
    have c : Measurable fun p : Phase E × (ℕ → E) => (am L σ s (p.2 0) p.1, sh p.2) := a.prodMk (meas_sh.comp measurable_snd)
    refine ⟨ih.1.comp c, ?_⟩
    simp only [wn_cons]
    exact b.add (ih.2.comp c)

theorem meas_ns (l : List Sub) : Measurable (ns l : (ℕ → E) → ℝ) := by
  induction l with
  | nil => exact measurable_const
  | cons s l ih =>
    exact ((measurable_norm.comp (measurable_pi_apply 0)).const_mul _).add (ih.comp meas_sh)

/-! ### Bounds of the energy error -/

theorem drift_bd (h : Tame L m b M Γ γ) {x y : E} {B : ℝ} (hB : ∀ v, ‖v - x‖ ≤ ‖y - x‖ → ‖scr L v‖ ≤ B) :
    |L y - L x| ≤ B * ‖y - x‖ := by
  have hc := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := L)
      (f' := fun x => InnerProductSpace.toDual ℝ E (-(scr L x)))
    (s := Metric.closedBall x ‖y - x‖) (C := B) (fun v _ => (h.score.grad v).hasFDerivAt.hasFDerivWithinAt)
    (fun v hv => by
      rw [LinearIsometryEquiv.norm_map, norm_neg]
      exact hB v (by rwa [Metric.mem_closedBall, dist_eq_norm] at hv))
    (convex_closedBall _ _) (Metric.mem_closedBall_self (norm_nonneg _)) (by rw [Metric.mem_closedBall, dist_eq_norm])
  rwa [Real.norm_eq_abs] at hc

theorem wm_bd (h : Tame L m b M Γ γ) (σ : ℝ) (s : Sub) (ζ : E) (z : Phase E) {B : ℝ}
    (hB : ∀ v, ‖v - z.1‖ ≤ darc [s] → ‖scr L v‖ ≤ B) :
    |wm L σ s ζ z| ≤ B * (darc [s] + karc [s]) + |σ| * (karc [s] * ‖ζ‖) := by
  have B0 : 0 ≤ B := (norm_nonneg _).trans (hB z.1 (by simp [darc_nonneg]))
  cases s with
  | drift a =>
    have e : wm L σ (.drift a) ζ z = L (z.1 + a • (z.2 : E)) - L z.1 := by simp [wm, am, act, lz]
    have d : ‖z.1 + a • (z.2 : E) - z.1‖ = |a| := by rw [add_sub_cancel_left, norm_smul, norm_dir, mul_one, Real.norm_eq_abs]
    have := drift_bd h (x := z.1) (y := z.1 + a • (z.2 : E)) (B := B) fun v hv => hB v (by
      rw [d] at hv; simpa [darc] using hv)
    rw [e]; rw [d] at this
    simpa [darc, karc] using this
  | kick a =>
    have e : wm L σ (.kick a) ζ z = cod E * log (ZK (a • nf L σ ζ z.1) z.2) := by simp [wm, am, act, lz]
    rw [e, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have hs := hB z.1 (by simp [darc])
    have n1 : ‖a • nf L σ ζ z.1‖ ≤ |a| * ((cod E : ℝ)⁻¹ * (B + |σ| * ‖ζ‖)) := by
      rw [norm_smul, Real.norm_eq_abs, nf, norm_smul, Real.norm_of_nonneg (by positivity)]
      gcongr
      exact (norm_add_le _ _).trans (add_le_add hs (by rw [norm_smul, Real.norm_eq_abs]))
    have c1 : (cod E : ℝ) * (cod E : ℝ)⁻¹ ≤ 1 := mul_inv_le_one
    have := (AvgKick.abs_log_ZK (a • nf L σ ζ z.1) z.2).trans n1
    calc (cod E : ℝ) * |log (ZK (a • nf L σ ζ z.1) z.2)|
        ≤ cod E * (|a| * ((cod E : ℝ)⁻¹ * (B + |σ| * ‖ζ‖))) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = (cod E * (cod E : ℝ)⁻¹) * (|a| * (B + |σ| * ‖ζ‖)) := by ring
      _ ≤ 1 * (|a| * (B + |σ| * ‖ζ‖)) := mul_le_mul_of_nonneg_right c1 (by positivity)
      _ = _ := by simp only [darc, karc]; ring

/-- A pathwise bound of the energy error. -/
theorem wn_bd (h : Tame L m b M Γ γ) (σ : ℝ) {B : ℝ} (l : List Sub) : ∀ (ω : ℕ → E) (z : Phase E),
    (∀ v, ‖v - z.1‖ ≤ darc l → ‖scr L v‖ ≤ B) → |wn L σ l ω z| ≤ B * (darc l + karc l) + |σ| * ns l ω := by
  induction l with
  | nil => intro ω z _; simp [wn_nil, darc, karc, ns]
  | cons s l ih =>
    intro ω z hB
    have h1 := wm_bd h σ s (ω 0) z (B := B) fun v hv => hB v (by rw [darc_cons]; linarith [darc_nonneg l])
    have h2 := ih (sh ω) (am L σ s (ω 0) z) fun v hv => hB v (by
      rw [darc_cons]
      have e : v - z.1 = (v - (am L σ s (ω 0) z).1) + ((am L σ s (ω 0) z).1 - z.1) := by abel
      rw [e]; refine (norm_add_le _ _).trans ?_
      linarith [am_move (L := L) (σ := σ) s (ω 0) z])
    rw [wn_cons, darc_cons, karc_cons]
    refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
    simp only [ns]; ring

/-- The score on a trajectory. -/
theorem scr_ball (h : Tame L m b M Γ γ) {S : ℝ} (z : Phase E) {v : E} (hv : ‖v - z.1‖ ≤ S) :
    ‖scr L v‖ ≤ ‖scr L 0‖ + M * (‖z.1‖ + S) := by
  refine (h.growth v).trans ?_
  have : ‖v‖ ≤ ‖z.1‖ + S := by have := norm_le_norm_add_norm_sub' v z.1; linarith
  linarith [mul_le_mul_of_nonneg_left this h.M0.le]

/-! ### Exponential moments -/

theorem int_of {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : α → ℝ} (mg : Measurable g) (g0 : ∀ x, 0 ≤ g x) {C : ℝ}
    (C0 : 0 ≤ C) (H : ∫⁻ x, ENNReal.ofReal (g x) ∂μ ≤ ENNReal.ofReal C) : Integrable g μ ∧ ∫ x, g x ∂μ ≤ C := by
  have i : Integrable g μ := ⟨mg.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_ofReal (.of_forall g0)]; exact H.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨i, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall g0) mg.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal C0 H

theorem kick_mom (θ : ℝ) {k : ℝ} (k0 : 0 ≤ k) (k1 : k ≤ 1) :
    ∫⁻ ζ : E, ENNReal.ofReal (exp (k * (θ * ‖ζ‖))) ∂stdGaussian E ≤ ENNReal.ofReal (exp (k * em E θ)) := by
  have i1 := (int_expn (E := E) θ).const_mul k
  have i : Integrable (fun ζ : E => 1 + k * exp (θ * ‖ζ‖)) (stdGaussian E) := (integrable_const 1).add i1
  calc _ ≤ ∫⁻ ζ : E, ENNReal.ofReal (1 + k * exp (θ * ‖ζ‖)) ∂stdGaussian E :=
        lintegral_mono fun ζ => ENNReal.ofReal_le_ofReal (exp_convex k0 k1)
    _ = ENNReal.ofReal (∫ ζ : E, (1 + k * exp (θ * ‖ζ‖)) ∂stdGaussian E) :=
        (ofReal_integral_eq_lintegral_ofReal i (.of_forall fun ζ => by positivity)).symm
    _ = ENNReal.ofReal (1 + k * em E θ) := by
        rw [integral_add (integrable_const _) i1, integral_const, integral_const_mul, probReal_univ, one_smul]; rfl
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by have := add_one_le_exp (k * em E θ); linarith)

/-- The exponential moments of the weighted sum of the noises. -/
theorem ns_mom (θ : ℝ) (l : List Sub) (hl : ∀ s ∈ l, karc [s] ≤ 1) :
    ∫⁻ ω, ENNReal.ofReal (exp (θ * ns l ω)) ∂seqL (stdGaussian E) ≤ ENNReal.ofReal (exp (karc l * em E θ)) := by
  induction l with
  | nil => simp [ns, karc]
  | cons s l ih =>
    have mn := meas_ns (E := E) l
    have mf : Measurable fun ω : ℕ → E => ENNReal.ofReal (exp (θ * ns (s :: l) ω)) :=
      ((meas_ns (s :: l)).const_mul θ).exp.ennreal_ofReal
    have k0 := karc_nonneg [s]
    have k1 := hl s (by simp)
    rw [lint_cons mf]
    have e : ∀ ζ : E, ∫⁻ ω, ENNReal.ofReal (exp (θ * ns (s :: l) (cons (ζ, ω)))) ∂seqL (stdGaussian E) =
        ENNReal.ofReal (exp (karc [s] * (θ * ‖ζ‖))) * ∫⁻ ω, ENNReal.ofReal (exp (θ * ns l ω)) ∂seqL (stdGaussian E) :=
            fun ζ => by
      rw [← lintegral_const_mul _ (mn.const_mul θ).exp.ennreal_ofReal]
      refine lintegral_congr fun ω => ?_
      rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
      congr 2
      change θ * (karc [s] * ‖ζ‖ + ns l ω) = _; ring
    simp only [e]
    rw [lintegral_mul_const _ ((measurable_norm.const_mul θ).const_mul _).exp.ennreal_ofReal]
    calc _ ≤ ENNReal.ofReal (exp (karc [s] * em E θ)) * ENNReal.ofReal (exp (karc l * em E θ)) :=
          mul_le_mul' (kick_mom θ k0 k1) (ih fun s' hs' => hl s' (by simp [hs']))
      _ = _ := by rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, karc_cons s l]; congr 2; ring

/-- The energy error is bounded by a linear function of the start and the sum of the noises. -/
theorem wn_lin (h : Tame L m b M Γ γ) {S Sg : ℝ} (hσ : |σ| ≤ Sg) {l : List Sub} (hl : Ad S l) (ω : ℕ → E) (z : Phase E) :
    |wn L σ l ω z| ≤ (‖scr L 0‖ + M * (‖z.1‖ + S)) * (2 * S) + Sg * ns l ω := by
  have S0 := hl.S0
  have M0 := h.M0
  have h1 := wn_bd h σ l ω z fun v hv => scr_ball h z (hv.trans hl.d)
  refine h1.trans (add_le_add ?_ (mul_le_mul_of_nonneg_right hσ (ns_nonneg _ _)))
  exact mul_le_mul_of_nonneg_left (by linarith [hl.d, hl.k]) (by positivity)

/-- **Exponential moments of the energy error**, uniform in the word and the noise level. -/
theorem mom (h : Tame L m b M Γ γ) {S Sg p : ℝ} (S0 : 0 ≤ S) (p0 : 0 ≤ p) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ σ, |σ| ≤ Sg → ∀ l, Ad S l → ∀ z : Phase E,
      Integrable (fun ω => exp (p * |wn L σ l ω z|)) (seqL (stdGaussian E)) ∧
        ∫ ω, exp (p * |wn L σ l ω z|) ∂seqL (stdGaussian E) ≤ A * exp (B * ‖z.1‖) := by
  have M0 := h.M0
  refine ⟨exp (p * ((‖scr L 0‖ + M * S) * (2 * S))) * exp (S * em E (p * Sg)), p * (M * (2 * S)), by positivity, by positivity,
    fun σ hσ l hl z => ?_⟩
  have mw := ((meas_rn h σ l).2.comp (measurable_prodMk_left (x := z)))
  refine int_of (((continuous_abs.measurable.comp mw).const_mul p).exp) (fun ω => (exp_pos _).le) (by positivity) ?_
  obtain ⟨c, hc⟩ : ∃ c, c = exp (p * ((‖scr L 0‖ + M * (‖z.1‖ + S)) * (2 * S))) := ⟨_, rfl⟩
  have c0 : 0 ≤ c := by rw [hc]; positivity
  calc _ ≤ ∫⁻ ω, ENNReal.ofReal c * ENNReal.ofReal (exp (p * Sg * ns l ω)) ∂seqL (stdGaussian E) := by
        refine lintegral_mono fun ω => ?_
        rw [← ENNReal.ofReal_mul c0, hc, ← exp_add]
        refine ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)
        have := mul_le_mul_of_nonneg_left (wn_lin h hσ hl ω z) p0
        change p * |wn L σ l ω z| ≤ _
        linarith
    _ = ENNReal.ofReal c * ∫⁻ ω, ENNReal.ofReal (exp (p * Sg * ns l ω)) ∂seqL (stdGaussian E) :=
        lintegral_const_mul _ ((meas_ns l).const_mul _).exp.ennreal_ofReal
    _ ≤ ENNReal.ofReal c * ENNReal.ofReal (exp (karc l * em E (p * Sg))) := mul_le_mul' le_rfl (ns_mom _ l hl.s)
    _ ≤ ENNReal.ofReal c * ENNReal.ofReal (exp (S * em E (p * Sg))) := mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal
        (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hl.k (em_nonneg _))))
    _ = _ := by
        rw [← ENNReal.ofReal_mul c0, hc, ← exp_add, ← exp_add, ← exp_add]; congr 2; ring

/-! ### Weighted means -/

/-- The mean of `f` at the end of the word with the weight `e^{-W}`. -/
noncomputable def Ew (L : E → ℝ) (σ : ℝ) (l : List Sub) (f : Phase E → ℝ) (z : Phase E) : ℝ :=
  ∫ ω, exp (-wn L σ l ω z) * f (rn L σ l ω z) ∂seqL (stdGaussian E)

/-- Integrability and growth of the weighted means, uniform in the word and the noise level. -/
theorem Ew_bd (h : Tame L m b M Γ γ) {S Sg B : ℝ} (S0 : 0 ≤ S) (B0 : 0 ≤ B) :
    ∃ A' B' : ℝ, 0 ≤ A' ∧ 0 ≤ B' ∧ ∀ σ, |σ| ≤ Sg → ∀ l, Ad S l → ∀ f : Phase E → ℝ, Measurable f → ∀ A,
      (∀ z, |f z| ≤ A * exp (B * ‖z.1‖)) → ∀ z : Phase E,
        Integrable (fun ω => exp (-wn L σ l ω z) * f (rn L σ l ω z)) (seqL (stdGaussian E)) ∧
          |Ew L σ l f z| ≤ A * (A' * exp (B' * ‖z.1‖)) := by
  obtain ⟨A₁, B₁, A₁0, B₁0, H⟩ := mom h (Sg := Sg) S0 (zero_le_one' ℝ)
  refine ⟨exp (B * S) * A₁, B + B₁, by positivity, by positivity, fun σ hσ l hl f mf A hf z => ?_⟩
  obtain ⟨i1, b1⟩ := H σ hσ l hl z
  have A0 : 0 ≤ A := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hf z)) (exp_pos _)
  have p1 : Measurable fun ω => exp (-wn L σ l ω z) * f (rn L σ l ω z) :=
    ((meas_rn h σ l).2.comp (measurable_prodMk_left (x := z))).neg.exp.mul
      (mf.comp ((meas_rn h σ l).1.comp (measurable_prodMk_left (x := z))))
  have dom : ∀ ω, ‖exp (-wn L σ l ω z) * f (rn L σ l ω z)‖ ≤ A * exp (B * (‖z.1‖ + S)) * exp (1 * |wn L σ l ω z|) :=
      fun ω => by
    rw [norm_mul, Real.norm_of_nonneg (exp_pos _).le, Real.norm_eq_abs, one_mul]
    have e1 : exp (-wn L σ l ω z) ≤ exp |wn L σ l ω z| := exp_le_exp.mpr (neg_le_abs _)
    have e2 : |f (rn L σ l ω z)| ≤ A * exp (B * (‖z.1‖ + S)) := (hf _).trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (rn_norm hl.d ω z) B0)) A0)
    calc _ ≤ exp |wn L σ l ω z| * (A * exp (B * (‖z.1‖ + S))) := mul_le_mul e1 e2 (abs_nonneg _) (exp_pos _).le
      _ = _ := by ring
  have i2 := i1.const_mul (A * exp (B * (‖z.1‖ + S)))
  refine ⟨i2.mono' p1.aestronglyMeasurable (.of_forall dom), ?_⟩
  have := norm_integral_le_of_norm_le i2 (.of_forall dom)
  rw [Real.norm_eq_abs, integral_const_mul] at this
  refine this.trans ((mul_le_mul_of_nonneg_left b1 (by positivity)).trans (le_of_eq ?_))
  rw [mul_add, add_mul, exp_add, exp_add]; ring

theorem Ew_int (h : Tame L m b M Γ γ) (σ : ℝ) {S : ℝ} {l : List Sub} (hl : Ad S l) {f : Phase E → ℝ} (hf : Gr f)
    (z : Phase E) :
    Integrable (fun ω => exp (-wn L σ l ω z) * f (rn L σ l ω z)) (seqL (stdGaussian E)) := by
  obtain ⟨mf, A, B, A0, B0, b⟩ := hf
  obtain ⟨A', B', -, -, H⟩ := Ew_bd h (Sg := |σ|) hl.S0 B0
  exact (H σ le_rfl l hl f mf A b z).1

theorem Ew_gr (h : Tame L m b M Γ γ) (σ : ℝ) {S : ℝ} {l : List Sub} (hl : Ad S l) {f : Phase E → ℝ} (hf : Gr f) :
    Gr (Ew L σ l f) := by
  obtain ⟨mf, A, B, A0, B0, b⟩ := hf
  obtain ⟨A', B', A'0, B'0, H⟩ := Ew_bd h (Sg := |σ|) hl.S0 B0
  refine ⟨?_, A * A', B', by positivity, B'0, fun z => ((H σ le_rfl l hl f mf A b z).2).trans (le_of_eq (by ring))⟩
  have m1 : Measurable fun p : Phase E × (ℕ → E) => exp (-wn L σ l p.2 p.1) * f (rn L σ l p.2 p.1) :=
    (meas_rn h σ l).2.neg.exp.mul (mf.comp (meas_rn h σ l).1)
  exact (m1.stronglyMeasurable.integral_prod_right' (ν := seqL (stdGaussian E))).measurable

theorem Ew_nil (f : Phase E → ℝ) (z : Phase E) : Ew L σ [] f z = f z := by simp [Ew, wn_nil, rn_nil]

theorem Ew_sub (h : Tame L m b M Γ γ) (σ : ℝ) {S : ℝ} {l : List Sub} (hl : Ad S l) {f g : Phase E → ℝ} (hf : Gr f) (hg : Gr g)
    (z : Phase E) : Ew L σ l (fun y => f y - g y) z = Ew L σ l f z - Ew L σ l g z := by
  rw [Ew, Ew, Ew, ← integral_sub (Ew_int h σ hl hf z) (Ew_int h σ hl hg z)]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  ring

theorem Ew_smul (l : List Sub) (c : ℝ) (f : Phase E → ℝ) (z : Phase E) : Ew L σ l (fun y => c * f y) z = c * Ew L σ l f z := by
  rw [Ew, Ew, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  ring

theorem Ew_mono (h : Tame L m b M Γ γ) (σ : ℝ) {S : ℝ} {l : List Sub} (hl : Ad S l) {f g : Phase E → ℝ} (hf : Gr f) (hg : Gr g)
    (H : ∀ y, |f y| ≤ g y) (z : Phase E) : |Ew L σ l f z| ≤ Ew L σ l g z := by
  refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg (.of_forall fun ω => abs_nonneg _) (Ew_int h σ hl hg z)
    (.of_forall fun ω => ?_))
  dsimp only
  rw [abs_mul, abs_of_pos (exp_pos _)]
  exact mul_le_mul_of_nonneg_left (H _) (exp_pos _).le

/-- The first sub-move. -/
theorem Ew_cons (h : Tame L m b M Γ γ) (σ : ℝ) {S : ℝ} {s : Sub} {l : List Sub} (hl : Ad S (s :: l)) {f : Phase E → ℝ}
    (hf : Gr f) (z : Phase E) :
    Ew L σ (s :: l) f z = ∫ ζ, exp (-wm L σ s ζ z) * Ew L σ l f (am L σ s ζ z) ∂stdGaussian E := by
  rw [Ew, int_cons (Ew_int h σ hl hf z)]
  refine integral_congr_ae (.of_forall fun ζ => ?_)
  dsimp only
  rw [Ew, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  dsimp only
  rw [wn_cons, rn_cons, neg_add, exp_add]
  change exp (-wm L σ s ζ z) * exp (-wn L σ l ω (am L σ s ζ z)) * f (rn L σ l ω (am L σ s ζ z)) = _
  ring

/-- **The means along a word are the iterated means of its parts.** -/
theorem Ew_append (h : Tame L m b M Γ γ) (σ : ℝ) {S : ℝ} {l l' : List Sub} (hl : Ad S (l ++ l')) {f : Phase E → ℝ}
    (hf : Gr f) (z : Phase E) : Ew L σ (l ++ l') f z = Ew L σ l (Ew L σ l' f) z := by
  induction l generalizing z with
  | nil => rw [Ew_nil]; rfl
  | cons s l ih =>
    have hl' : Ad S (s :: (l ++ l')) := hl
    have a1 : Ad S (s :: l) := Ad.left hl
    rw [List.cons_append, Ew_cons h σ hl' hf, Ew_cons h σ a1 (Ew_gr h σ (Ad.right hl) hf)]
    refine integral_congr_ae (.of_forall fun ζ => ?_)
    dsimp only
    rw [ih hl'.tail]

/-! ### No noise -/

theorem am_clean (s : Sub) (ζ : E) (z : Phase E) : am L 0 s ζ z = act (fun _ : Unit => fld (scr L)) (s, ()) z := by
  cases s <;> simp [am, act, nf, fld]

theorem lz_clean (s : Sub) (ζ : E) (z : Phase E) : lz (nf L 0) (s, ζ) z = lz (fun _ : Unit => fld (scr L)) (s, ()) z := by
  cases s <;> simp [lz, nf, fld]

theorem rn_clean (l : List Sub) (ω : ℕ → E) (z : Phase E) :
    rn L 0 l ω z = st (fld (scr L)) l z ∧ tot (nf L 0) (pn l ω) z = lt (fld (scr L)) l z := by
  induction l generalizing ω z with
  | nil => exact ⟨rfl, rfl⟩
  | cons s l ih =>
    obtain ⟨a, b⟩ := ih (sh ω) (am L 0 s (ω 0) z)
    rw [am_clean] at a b
    constructor
    · rw [rn_cons, am_clean]; exact a
    · have : act (nf L 0) (s, ω 0) z = act (fun _ : Unit => fld (scr L)) (s, ()) z := am_clean s (ω 0) z
      simp only [pn, tot, lz_clean, this]
      rw [b]; rfl

theorem wn_clean (l : List Sub) (ω : ℕ → E) (z : Phase E) : wn L 0 l ω z = en L l z := by
  obtain ⟨a, b⟩ := rn_clean (L := L) l ω z
  unfold rn at a
  rw [wn, energy, a, b, en]

theorem Ew_clean (l : List Sub) (f : Phase E → ℝ) (z : Phase E) :
    Ew L 0 l f z = exp (-en L l z) * f (st (fld (scr L)) l z) := by
  simp only [Ew, wn_clean, (rn_clean l _ z).1]
  rw [integral_const, probReal_univ, one_smul]

/-! ### Reversal and rotations -/

/-- **Exchange of the ends.** The reversed word replaces the weight. -/
theorem rev_word (h : Tame L m b M Γ γ) [Nontrivial E] (σ : ℝ) (l : List Sub) {G : E × E → ℝ≥0∞} (mG : Measurable G) :
    ∫⁻ ω, ∫⁻ z, G (z.1, (rn L σ l ω z).1) * ENNReal.ofReal (exp (-wn L σ l ω z)) ∂rho L ∂seqL (stdGaussian E) =
      ∫⁻ ω, ∫⁻ z, G ((rn L σ l.reverse ω z).1, z.1) ∂rho L ∂seqL (stdGaussian E) := by
  haveI := h.prob
  have mL : Measurable L := h.smooth.continuous.measurable
  have mg := meas_nf h σ
  have mr := (meas_rn h σ l.reverse).1
  have mH : Measurable fun ω : ℕ → E => ∫⁻ z, G ((rn L σ l.reverse ω z).1, z.1) ∂rho L := by
    haveI : IsProbabilityMeasure (rho L) := by rw [rho_eq]; infer_instance
    exact (mG.comp ((measurable_fst.comp mr).prodMk (measurable_fst.comp measurable_fst))).lintegral_prod_left'
  rw [← (rv_law (N := stdGaussian E) l.length).lintegral_comp mH]
  refine lintegral_congr fun ω => ?_
  let f₂ : Phase E → ℝ≥0∞ := fun z => G ((rn L σ l.reverse (rv l.length ω) z).1, z.1)
  have mf₂ : Measurable f₂ := mG.comp ((measurable_fst.comp (mr.comp (measurable_prodMk_right (y := rv l.length ω)))).prodMk
    measurable_fst)
  have e := lintegral_energy (g := nf L σ) mg mL (pn l ω) (f := fun z => f₂ (Sampler.flip z)) (mf₂.comp measurable_flip)
  rw [(flip_rho (L := L)).lintegral_comp mf₂] at e
  rw [← e]
  refine lintegral_congr fun z => ?_
  have r : f₂ (Sampler.flip (run (nf L σ) (pn l ω) z)) = G (z.1, (rn L σ l ω z).1) := by
    simp only [f₂, rn]
    rw [← pn_rev, run_reverse]; rfl
  rw [r]; rfl

theorem nf_rot (g : E ≃ₗᵢ[ℝ] E) (hs : Rot (scr L)) (ζ x : E) : nf L σ (g ζ) (g x) = g (nf L σ ζ x) := by
  simp only [nf, hs g x, map_smul, map_add]

/-- A rotation of the start and of the noises rotates the trajectory. -/
theorem rn_rot (g : E ≃ₗᵢ[ℝ] E) (hs : Rot (scr L)) (l : List Sub) (ω : ℕ → E) (z : Phase E) :
    rn L σ l (fun i => g (ω i)) (rotS g z) = rotS g (rn L σ l ω z) := by
  induction l generalizing ω z with
  | nil => rfl
  | cons s l ih =>
    have e : am L σ s (g (ω 0)) (rotS g z) = rotS g (am L σ s (ω 0) z) := by
      cases s with
      | drift a =>
        refine Prod.ext ?_ rfl
        change g z.1 + a • g (z.2 : E) = g (z.1 + a • (z.2 : E))
        rw [map_add, map_smul]
      | kick a =>
        refine Prod.ext rfl ?_
        change KK (a • nf L σ (g (ω 0)) (g z.1)) (rotD g z.2) = rotD g (KK (a • nf L σ (ω 0) z.1) z.2)
        rw [nf_rot g hs, ← map_smul, KK_rot]
    rw [rn_cons, rn_cons, e]
    exact ih (sh ω) (am L σ s (ω 0) z)

/-- The law of the noises does not change under a rotation. -/
theorem noise_rot (g : E ≃ₗᵢ[ℝ] E) :
    MeasurePreserving (fun (ω : ℕ → E) i => g (ω i)) (seqL (stdGaussian E)) (seqL (stdGaussian E)) := by
  have mg : Measurable (g : E → E) := g.continuous.measurable
  refine ⟨measurable_pi_iff.mpr fun i => mg.comp (measurable_pi_apply i), ?_⟩
  rw [seqL, Measure.infinitePi_map_pi (fun _ : ℕ => stdGaussian E) (f := fun _ => (g : E → E)) fun _ => mg, stdGaussian_map]

end RTS.NmixWord
