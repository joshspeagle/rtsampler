import RTS.Paper.RayTracer.Lemmas
import RTS.Collapse.LimitProcess.FiniteDimensionalLaws

/-!
# Convergence of a chain to a process

Theorem 9 (`Collapse.lean`) and Proposition 10 (`NoiseByPosition.lean`) say that the chain converges in finite-dimensional distributions to a process in
continuous time when the step `h` goes to zero. This file contains the definitions for these two statements, and the proof that is common to both.

**Where to look.** `MarkovProcess` says what a process is here, and `ConvergesTo` says what convergence means. The time of the paper is `n h` after
`n` steps.

**Notation.** `Kernel S S` is Mathlib's type of transition probabilities: a kernel `κ` gives a distribution `κ z` on `S` for every state `z`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped RealInnerProductSpace NNReal ENNReal

namespace RTS.Paper.RayTracer

set_option linter.unusedSectionVars false

/-! ### Definitions for the statements -/

section Definitions

variable {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]

/-- **A Markov process in continuous time**, given by its transition probabilities. `P t z` is the distribution of the state at the time `r + t` if the state
at the time `r` is `z`. In no time nothing happens, and a move over the time `r + t` is a move over the time `r` and then a move over the time `t`. -/
structure MarkovProcess (P : ℝ≥0 → Kernel S S) : Prop where
  prob : ∀ t, IsMarkovKernel (P t)
  zero : P 0 = Kernel.id
  add : ∀ r t, P (r + t) = P t ∘ₖ P r

/-- **The mean of `φ₁(Z(t₁)) φ₂(Z(t₁ + t₂)) ⋯`** for the process `Z` with the transition probabilities `P` and the start `Z(0) = z`. The list contains
the time intervals `t₁, t₂, …` and the functions `φ₁, φ₂, …`. -/
noncomputable def processMean (P : ℝ≥0 → Kernel S S) : List (ℝ≥0 × (S → ℝ)) → S → ℝ
  | [] => fun _ => 1
  | a :: l => fun z => ∫ y, a.2 y * processMean P l y ∂P a.1 z

/-- **The product `φ₁(z (k + n₁)) φ₂(z (k + n₁ + n₂)) ⋯`** for the states `z 0, z 1, …` of a chain. The list contains the numbers of steps `n₁, n₂, …` and the
functions `φ₁, φ₂, …`. -/
def productAlong (z : ℕ → S) : ℕ → List (ℕ × (S → ℝ)) → ℝ
  | _, [] => 1
  | k, a :: l => a.2 (z (k + a.1)) * productAlong z (k + a.1) l

/-- **Convergence to a process in finite-dimensional distributions.** For every step `h` there is a chain with the map `F h`. The chains start with the
distribution `start`, and their random numbers have the distribution `ρ`. The process starts with the same distribution and has the transition probabilities `P`.
The joint distributions at finitely many times converge: if `h → 0` and `n₁ h → t₁, n₂ h → t₂, …`, the mean of `φ₁(z_{n₁}) φ₂(z_{n₁+n₂}) ⋯` for the chain
converges to the mean of `φ₁(Z(t₁)) φ₂(Z(t₁+t₂)) ⋯` for the process, for all bounded Lipschitz continuous functions `φ₁, φ₂, …`. -/
def ConvergesTo [PseudoMetricSpace S] (F : ℝ → S → Ω → S) (ρ : Measure Ω) [IsProbabilityMeasure ρ] (start : Measure S) (P : ℝ≥0 → Kernel S S) :
    Prop :=
  ∀ h : ℕ → ℝ, (∀ i, 0 < h i) → Tendsto h atTop (𝓝 0) →
    ∀ l : List ((ℕ → ℕ) × ℝ≥0 × (S → ℝ)),
      (∀ a ∈ l, Tendsto (fun i => a.1 i * h i) atTop (𝓝 a.2.1) ∧ (∃ C, ∀ z, |a.2.2 z| ≤ C) ∧ ∃ L, LipschitzWith L a.2.2) →
        Tendsto (fun i => ∫ q, productAlong (path (F (h i)) q.1 q.2) 0 (l.map fun a => (a.1 i, a.2.2)) ∂runLaw start ρ) atTop
          (𝓝 (∫ z, processMean P (l.map fun a => a.2) z ∂start))

end Definitions

/-! ### From the archive to these definitions -/

section Bridge

open Sampler (Phase KK measurable_KK)
open AnisoKick (shear_KK)
open AnisoGenerator (stepG)
open AnisoLimitLaw (lfst)
open AnisoFdd (procE along pth)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem speed_set : MeasurableSet {z : State E | ‖z.2‖ = √(dim E)} := measurableSet_eq_fun (by fun_prop) measurable_const

open Classical in
/-- A kernel of the archive on the states with the speed `√D`. All other states do not move. -/
noncomputable def lift (e : Dir E) (κ : Kernel (Phase E) (Phase E)) : Kernel (State E) (State E) :=
  Kernel.piecewise speed_set ((κ.map ofUnit).comap (toUnit e) (toUnit_meas e)) Kernel.id

theorem lift_ofUnit (hD : 2 ≤ Module.finrank ℝ E) (e : Dir E) (κ : Kernel (Phase E) (Phase E)) (w : Phase E) :
    lift e κ (ofUnit w) = (κ w).map ofUnit := by
  classical
  rw [lift, Kernel.piecewise_apply, ite_eq_left (show ofUnit w ∈ {z : State E | ‖z.2‖ = √(dim E)} from speed_ofUnit w), Kernel.comap_apply, Kernel.map_apply _ ofUnit_meas, toUnit_ofUnit hD]

theorem lift_off (e : Dir E) (κ : Kernel (Phase E) (Phase E)) {z : State E} (hz : ‖z.2‖ ≠ √(dim E)) : lift e κ z = Measure.dirac z := by
  classical
  rw [lift, Kernel.piecewise_apply, ite_eq_right (show z ∉ {z : State E | ‖z.2‖ = √(dim E)} from hz), Kernel.id_apply]

theorem lift_prob (hD : 2 ≤ Module.finrank ℝ E) (e : Dir E) (κ : Kernel (Phase E) (Phase E)) [IsMarkovKernel κ] : IsMarkovKernel (lift e κ) := by
  refine ⟨fun z => ?_⟩
  by_cases hz : ‖z.2‖ = √(dim E)
  · obtain ⟨w, rfl⟩ := range_ofUnit hD hz
    rw [lift_ofUnit hD]
    exact (Measure.isProbabilityMeasure_map_iff ofUnit_meas.aemeasurable).mpr inferInstance
  · rw [lift_off e κ hz]; infer_instance

theorem lift_id (hD : 2 ≤ Module.finrank ℝ E) (e : Dir E) : lift e (Kernel.id : Kernel (Phase E) (Phase E)) = Kernel.id := by
  refine Kernel.ext fun z => ?_
  by_cases hz : ‖z.2‖ = √(dim E)
  · obtain ⟨w, rfl⟩ := range_ofUnit hD hz
    rw [lift_ofUnit hD, Kernel.id_apply, Kernel.id_apply, Measure.map_dirac' ofUnit_meas]
  · rw [lift_off e _ hz, Kernel.id_apply]

theorem lift_comp (hD : 2 ≤ Module.finrank ℝ E) (e : Dir E) (κ₁ κ₂ : Kernel (Phase E) (Phase E)) :
    lift e (κ₂ ∘ₖ κ₁) = lift e κ₂ ∘ₖ lift e κ₁ := by
  refine Kernel.ext fun z => Measure.ext fun A hA => ?_
  rw [Kernel.comp_apply' _ _ _ hA]
  by_cases hz : ‖z.2‖ = √(dim E)
  · obtain ⟨w, rfl⟩ := range_ofUnit hD hz
    rw [lift_ofUnit hD, lift_ofUnit hD, Measure.map_apply ofUnit_meas hA, Kernel.comp_apply' _ _ _ (ofUnit_meas hA),
      lintegral_map (Kernel.measurable_coe _ hA) ofUnit_meas]
    refine lintegral_congr fun x => ?_
    rw [lift_ofUnit hD, Measure.map_apply ofUnit_meas hA]
  · rw [lift_off e _ hz, lift_off e _ hz, lintegral_dirac' _ (Kernel.measurable_coe _ hA), lift_off e _ hz]

theorem lift_invariant (hD : 2 ≤ Module.finrank ℝ E) (e : Dir E) {κ : Kernel (Phase E) (Phase E)} {μ : Measure (Phase E)} (h : κ.Invariant μ) :
    (lift e κ).Invariant (μ.map ofUnit) := by
  refine Measure.ext fun A hA => ?_
  rw [Measure.bind_apply hA (lift e κ).measurable.aemeasurable, lintegral_map (Kernel.measurable_coe _ hA) ofUnit_meas,
    Measure.map_apply ofUnit_meas hA]
  nth_rewrite 2 [← h.def]
  rw [Measure.bind_apply (ofUnit_meas hA) κ.measurable.aemeasurable]
  refine lintegral_congr fun x => ?_
  rw [lift_ofUnit hD, Measure.map_apply ofUnit_meas hA]

theorem ofUnit_lipschitz : ∃ K, LipschitzWith K (ofUnit : Phase E → State E) :=
  ⟨_, LipschitzWith.prod_fst.prodMk ((lipschitzWith_smul √(dim E)).comp ((LipschitzWith.subtypeVal _).comp LipschitzWith.prod_snd))⟩

/-- The number `√D`, by which the time of the archive differs from the time of the paper. -/
noncomputable def root (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : ℝ≥0 := ⟨√(dim E), sqrt_nonneg _⟩

theorem processMean_eq (hD : 2 ≤ Module.finrank ℝ E) (e : Dir E) (P : ℝ≥0 → Kernel (Phase E) (Phase E)) (l : List (ℝ≥0 × (State E → ℝ)))
    (w : Phase E) : processMean (fun t => lift e (P (t * root E))) l (ofUnit w) =
      procE P (l.map fun a => (a.1 * root E, fun z => a.2 (ofUnit z))) w := by
  induction l generalizing w with
  | nil => rfl
  | cons a l ih =>
    change ∫ y, a.2 y * processMean (fun t => lift e (P (t * root E))) l y ∂lift e (P (a.1 * root E)) (ofUnit w) =
      ∫ x, a.2 (ofUnit x) * procE P (l.map fun a => (a.1 * root E, fun z => a.2 (ofUnit z))) x ∂P (a.1 * root E) w
    rw [lift_ofUnit hD, (ofUnit_emb hD).integral_map]
    simp only [ih]

theorem productAlong_eq {X : Type*} [MeasurableSpace X] (J : X → State E) (s : ℕ → X) (l : List (ℕ × (State E → ℝ))) (k : ℕ) :
    productAlong (fun n => J (s n)) k l = along s k (l.map fun a => (a.1, fun z => a.2 (J z))) := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih => exact congrArg (fun x => a.2 (J (s (k + a.1))) * x) (ih (k + a.1))

/-- The step of the paper with the error `(τ/√(h√D)) K(y) ζ` is the step of the archive. -/
theorem pass_field (hD : 2 ≤ Module.finrank ℝ E) {h : ℝ} (h0 : 0 < h) (s : E → E) (K : E → E →L[ℝ] E) (τ : ℝ) (z : Phase E) (ω : E × E) :
    pass h 0 (fun ζ y => s y + (τ / √(h * √(dim E))) • K y ζ) (ofUnit z) ω =
      ofUnit (stepG KK (fun p => s p.1) (fun p => K p.1) (dim E - 1)⁻¹ τ (h * √(dim E)) z ω.1) := by
  have e := step_eq hD h0 (fun y => s y + (τ / √(h * √(dim E))) • K y ω.1) z
    (fun (ζ : E) (y : E) => (dim E - 1)⁻¹ • (s y + (τ / √(h * √(dim E))) • K y ζ)) ω.1 fun _ => rfl
  rw [pass, e, refresh_zero h _ _ (speed_ofUnit _), ← AnisoGenerator.step_eq_run]
  rfl

theorem path_field (hD : 2 ≤ Module.finrank ℝ E) {h : ℝ} (h0 : 0 < h) (s : E → E) (K : E → E →L[ℝ] E) (τ : ℝ) (z : Phase E) (ω : ℕ → E × E) (n : ℕ) :
    path (pass h 0 fun ζ y => s y + (τ / √(h * √(dim E))) • K y ζ) (ofUnit z) ω n =
      ofUnit (pth (stepG KK (fun p => s p.1) (fun p => K p.1) (dim E - 1)⁻¹ τ (h * √(dim E))) z (fun k => (ω k).1) n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [path, ih, pass_field hD h0]; rfl

theorem first_draws : (Measure.infinitePi fun _ : ℕ => normalDraws E).map (fun ω k => (ω k).1) = CoordPath.seqL (stdGaussian E) := by
  have h := Measure.infinitePi_map_pi (μ := fun _ : ℕ => normalDraws E) (f := fun _ => Prod.fst) fun _ => measurable_fst
  have m : (normalDraws E).map Prod.fst = stdGaussian E := (measurePreserving_fst (μ := stdGaussian E) (ν := stdGaussian E)).map_eq
  simp only [m] at h
  exact h

theorem productAlong_meas {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω] {F : S → Ω → S} (mF : Measurable fun q : S × Ω => F q.1 q.2)
    (l : List (ℕ × (S → ℝ))) (hl : ∀ a ∈ l, Measurable a.2) (k : ℕ) :
    Measurable fun q : S × (ℕ → Ω) => productAlong (path F q.1 q.2) k l := by
  induction l generalizing k with
  | nil => exact measurable_const
  | cons a l ih =>
    exact ((hl a List.mem_cons_self).comp (path_meas mF (k + a.1))).mul (ih (fun b hb => hl b (List.mem_cons_of_mem _ hb)) (k + a.1))

theorem productAlong_bd {S : Type*} (l : List (ℕ → ℕ × (S → ℝ))) (hl : ∀ a ∈ l, ∃ C, ∀ i z, |(a i).2 z| ≤ C) :
    ∃ C, ∀ i (s : ℕ → S) k, |productAlong s k (l.map fun a => a i)| ≤ C := by
  induction l with
  | nil => exact ⟨1, fun i s k => by simp [productAlong]⟩
  | cons a l ih =>
    obtain ⟨C₁, h1⟩ := hl a List.mem_cons_self
    obtain ⟨C₂, h2⟩ := ih fun b hb => hl b (List.mem_cons_of_mem _ hb)
    refine ⟨C₁ * C₂, fun i s k => ?_⟩
    change |(a i).2 (s (k + (a i).1)) * productAlong s (k + (a i).1) (l.map fun a => a i)| ≤ _
    rw [abs_mul]
    exact mul_le_mul (h1 _ _) (h2 _ _ _) (abs_nonneg _) ((abs_nonneg _).trans (h1 i (s 0)))

/-- **The limit process** for the score `s` and the errors `(τ/√(h√D)) K(y) ζ`, in the units of the paper. -/
noncomputable def limitProcess (e : Dir E) {s : E → E} {K : E → E →L[ℝ] E} (hs : LocallyLipschitz s) (hK : LocallyLipschitz K) (τ : ℝ) (t : ℝ≥0) :
    Kernel (State E) (State E) :=
  lift e (AnisoProcess.P measurable_KK shear_KK (dim E - 1)⁻¹ τ (hs.comp lfst) (hK.comp lfst) (t * root E))

theorem limitProcess_markov (hD : 2 ≤ Module.finrank ℝ E) (e : Dir E) {s : E → E} {K : E → E →L[ℝ] E} (hs : LocallyLipschitz s)
    (hK : LocallyLipschitz K) (τ : ℝ) : MarkovProcess (limitProcess e hs hK τ) where
  prob _ := lift_prob hD e _
  zero := by
    have H := AnisoProcess.plain_reg (measurable_KK (E := E)) shear_KK (dim E - 1)⁻¹ τ (hs.comp lfst) (hK.comp lfst)
    rw [limitProcess, zero_mul, AnisoProcess.P, AnisoKernel.ker_zero H, lift_id hD]
  add r t := by
    have H := AnisoProcess.plain_reg (measurable_KK (E := E)) shear_KK (dim E - 1)⁻¹ τ (hs.comp lfst) (hK.comp lfst)
    rw [limitProcess, limitProcess, limitProcess, add_mul, AnisoProcess.P, AnisoKernel.ker_add H, lift_comp hD]
    rfl

/-- **The chain converges to the limit process** in finite-dimensional distributions. -/
theorem converges (hD : 2 ≤ Module.finrank ℝ E) (e : Dir E) {s : E → E} {K : E → E →L[ℝ] E} (hs : LocallyLipschitz s) (hK : LocallyLipschitz K)
    (τ : ℝ) (start : Measure (State E)) [IsProbabilityMeasure start] (sp : ∀ᵐ z ∂start, ‖z.2‖ = √(dim E)) :
    ConvergesTo (fun h => pass h 0 fun ζ y => s y + (τ / √(h * √(dim E))) • K y ζ) (normalDraws E) start (limitProcess e hs hK τ) := by
  intro h h0 hh l hl
  have r0 := root_pos hD
  have mF : ∀ i, Measurable fun q : State E × (E × E) => pass (h i) 0 (fun ζ y => s y + (τ / √(h i * √(dim E))) • K y ζ) q.1 q.2 := fun i => by
    have c : Continuous fun p : E × E => s p.2 + (τ / √(h i * √(dim E))) • K p.2 p.1 :=
      (hs.continuous.comp continuous_snd).add (((hK.continuous.comp continuous_snd).clm_apply continuous_fst).const_smul _)
    exact pass_meas (h i) 0 c.measurable
  have mφ : ∀ i, ∀ a ∈ l.map (fun a => (a.1 i, a.2.2)), Measurable a.2 := fun i a ha => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    obtain ⟨L, hL⟩ := (hl b hb).2.2
    exact hL.continuous.measurable
  have mG := fun i => productAlong_meas (mF i) (l.map fun a => (a.1 i, a.2.2)) (mφ i) 0
  obtain ⟨C, hC⟩ : ∃ C, ∀ i (s : ℕ → State E) k, |productAlong s k (l.map fun a => (a.1 i, a.2.2))| ≤ C := by
    obtain ⟨C, hC⟩ := productAlong_bd (l.map fun a i => (a.1 i, a.2.2)) (fun a ha => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      obtain ⟨C, hC⟩ := (hl b hb).2.1
      exact ⟨C, fun _ => hC⟩)
    refine ⟨C, fun i s k => ?_⟩
    have := hC i s k
    rwa [List.map_map] at this
  -- The step of the archive is at most one.
  let h' : ℕ → ℝ := fun i => min (h i * √(dim E)) 1
  have h0' : ∀ i, 0 < h' i := fun i => lt_min (mul_pos (h0 i) r0) one_pos
  have h1' : ∀ i, h' i ≤ 1 := fun i => min_le_right _ _
  have hr : Tendsto (fun i => h i * √(dim E)) atTop (𝓝 0) := by simpa using hh.mul_const √(dim E)
  have ev : ∀ᶠ i in atTop, h' i = h i * √(dim E) := by
    filter_upwards [hr.eventually (gt_mem_nhds one_pos)] with i hi using min_eq_left hi.le
  have hh' : Tendsto h' atTop (𝓝 0) := hr.congr' (ev.mono fun _ e => e.symm)
  obtain ⟨M, hM⟩ := ofUnit_lipschitz (E := E)
  -- The convergence for a fixed start.
  have fixed : ∀ w : Phase E, Tendsto (fun i => ∫ ω, productAlong
      (path (pass (h i) 0 fun ζ y => s y + (τ / √(h i * √(dim E))) • K y ζ) (ofUnit w) ω) 0 (l.map fun a => (a.1 i, a.2.2))
        ∂Measure.infinitePi fun _ : ℕ => normalDraws E) atTop (𝓝 (processMean (limitProcess e hs hK τ) (l.map fun a => a.2) (ofUnit w))) := fun w => by
    have A := AnisoFdd.fdd_plain (measurable_KK (E := E)) shear_KK (dim E - 1)⁻¹ τ (hs.comp lfst) (hK.comp lfst) h0' h1' hh'
      (l.map fun a => (a.1, a.2.1 * root E, fun z => a.2.2 (ofUnit z))) (fun a ha => by
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
        obtain ⟨b1, ⟨C₁, b2⟩, L, b3⟩ := hl b hb
        refine ⟨?_, C₁, AnisoKernel.cls_of_lipschitz (b3.comp hM) fun z => b2 _⟩
        have t := b1.mul_const √(dim E)
        have e1 : ((b.2.1 * root E : ℝ≥0) : ℝ) = b.2.1 * √(dim E) := by rw [NNReal.coe_mul]; rfl
        change Tendsto (fun i => (b.1 i : ℝ) * h' i) atTop (𝓝 ((b.2.1 * root E : ℝ≥0) : ℝ))
        rw [e1]
        refine t.congr' (ev.mono fun i hi => ?_)
        change (b.1 i : ℝ) * h i * √(dim E) = b.1 i * h' i
        rw [hi]; ring) w
    have lim : processMean (limitProcess e hs hK τ) (l.map fun a => a.2) (ofUnit w) =
        procE (AnisoProcess.P measurable_KK shear_KK (dim E - 1)⁻¹ τ (hs.comp lfst) (hK.comp lfst))
          ((l.map fun a => (a.1, a.2.1 * root E, fun z => a.2.2 (ofUnit z))).map fun a => a.2) w := by
      have := processMean_eq hD e (AnisoProcess.P measurable_KK shear_KK (dim E - 1)⁻¹ τ (hs.comp lfst) (hK.comp lfst)) (l.map fun a => a.2) w
      rw [List.map_map] at this ⊢
      exact this
    rw [lim]
    refine A.congr' (ev.mono fun i hi => ?_)
    have m1 : Measurable fun (ω : ℕ → E × E) (k : ℕ) => (ω k).1 := by fun_prop
    rw [← first_draws, integral_map m1.aemeasurable]
    · refine integral_congr_ae (.of_forall fun ω => ?_)
      have p : path (pass (h i) 0 fun ζ y => s y + (τ / √(h i * √(dim E))) • K y ζ) (ofUnit w) ω = fun n =>
          ofUnit (pth (stepG KK (fun p => s p.1) (fun p => K p.1) (dim E - 1)⁻¹ τ (h i * √(dim E))) w (fun k => (ω k).1) n) :=
        funext fun n => path_field hD (h0 i) s K τ w ω n
      change along (pth (stepG KK _ _ _ τ (h' i)) w fun k => (ω k).1) 0 _ = productAlong _ 0 _
      rw [p, productAlong_eq, hi, List.map_map, List.map_map]
      rfl
    · have H := AnisoProcess.plain_reg (measurable_KK (E := E)) shear_KK (dim E - 1)⁻¹ τ (hs.comp lfst) (hK.comp lfst)
      refine (AnisoFdd.along_meas (H.sch.meas _ (h0' i) (h1' i)) _ (fun a ha => ?_) w 0).aestronglyMeasurable
      rw [List.map_map] at ha
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      obtain ⟨-, ⟨C₁, b2⟩, L, b3⟩ := hl b hb
      exact ⟨C₁, (AnisoKernel.cls_of_lipschitz (b3.comp hM) fun z => b2 _).toBd⟩
  -- The mean over the start.
  have split : ∀ i, ∫ q, productAlong (path (pass (h i) 0 fun ζ y => s y + (τ / √(h i * √(dim E))) • K y ζ) q.1 q.2) 0
      (l.map fun a => (a.1 i, a.2.2)) ∂runLaw start (normalDraws E) = ∫ z, ∫ ω, productAlong
        (path (pass (h i) 0 fun ζ y => s y + (τ / √(h i * √(dim E))) • K y ζ) z ω) 0 (l.map fun a => (a.1 i, a.2.2))
          ∂Measure.infinitePi (fun _ : ℕ => normalDraws E) ∂start := fun i =>
    integral_prod _ (Integrable.of_bound (mG i).aestronglyMeasurable C (.of_forall fun q => by rw [Real.norm_eq_abs]; exact hC i _ _))
  simp only [split]
  refine tendsto_integral_of_dominated_convergence (fun _ => C) (fun i => ?_) (integrable_const _) (fun i => .of_forall fun z => ?_) ?_
  · exact (mG i).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  · refine (norm_integral_le_of_norm_le_const (.of_forall fun ω => ?_)).trans (by rw [probReal_univ, mul_one])
    rw [Real.norm_eq_abs]; exact hC i _ _
  · filter_upwards [sp] with z hz
    obtain ⟨w, rfl⟩ := range_ofUnit hD hz
    exact fixed w

end Bridge

end RTS.Paper.RayTracer
