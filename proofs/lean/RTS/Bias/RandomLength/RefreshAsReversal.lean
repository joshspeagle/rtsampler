import RTS.Bias.ShortTrajectories.ShortNoisyDoeblin
import RTS.Concentration.FixedStep.NoisyStepMoments

/-!
# A fresh direction as a perturbed reversal (paper: `prop:random-length`)

* `cone`: for every direction `e` and `0 < δ`, the law of the normalized vector `e + δ v`, `v` uniform on the unit ball, is at most `((1 + δ)/δ)^D` times the uniform law on
  the sphere. The set of the `v` whose normalized vector lies in `A` is the part of a small ball in the cone over `A`, and this cone lies in the ball of radius `1 + δ`.
* `sq_low`: two steps of a random map with fresh directions dominate a multiple of the random map `Zg`, in which the second trajectory starts in the direction `-u' + δ v`,
  where `u'` is the direction at the end of the first one.
* `doeblin_zig`: if the maps `Zg` have the properties `Short` on an event of positive probability, then an even number of steps has a common part.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory Metric
open scoped ENNReal RealInnerProductSpace NNReal Pointwise

namespace RTS.ZigRev

open Sampler BiasKernel GapSteer GapNoiseDoeblin NoisyStep

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-! ### The law of a perturbed direction -/

variable (E) in
/-- The uniform law on the unit ball. -/
noncomputable def bal : Measure E := (volume (ball (0 : E) 1))⁻¹ • (volume : Measure E).restrict (ball 0 1)

theorem ball_ne : volume (ball (0 : E) 1) ≠ 0 := (measure_ball_pos _ _ one_pos).ne'

theorem ball_top : volume (ball (0 : E) 1) ≠ ∞ := measure_ball_lt_top.ne

instance : IsProbabilityMeasure (bal E) := by
  constructor
  rw [bal, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter, smul_eq_mul, ENNReal.inv_mul_cancel ball_ne ball_top]

theorem bal_one : bal E {v | ‖v‖ ≤ 1} = 1 := by
  refine le_antisymm prob_le_one ?_
  have h : ball (0 : E) 1 ⊆ {v | ‖v‖ ≤ 1} := fun v hv => by simpa using (mem_ball_zero_iff.mp hv).le
  refine le_trans (le_of_eq ?_) (measure_mono h)
  rw [bal, Measure.smul_apply, Measure.restrict_apply measurableSet_ball, inter_self, smul_eq_mul, ENNReal.inv_mul_cancel ball_ne ball_top]

/-- The uniform law on the sphere as the volume of a cone. -/
theorem unif_cone [Nontrivial E] {A : Set (Dir E)} (hA : MeasurableSet A) :
    unif E A = (volume (ball (0 : E) 1))⁻¹ * volume (Ioo (0 : ℝ) 1 • ((↑) '' A : Set E)) := by
  have D0 : (Module.finrank ℝ E : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℝ) (M := E)).ne'
  rw [unif, Measure.smul_apply, smul_eq_mul, toSphere_apply_univ, toSphere_apply' _ hA, ENNReal.mul_inv (Or.inl D0) (Or.inl (ENNReal.natCast_ne_top _))]
  rw [mul_mul_mul_comm, ENNReal.inv_mul_cancel D0 (ENNReal.natCast_ne_top _), one_mul]

theorem meas_pert (e : Dir E) (δ : ℝ) : Measurable fun v : E => nrm e ((e : E) + δ • v) :=
  StepMoments.measurable_nrm.comp (f := fun v : E => (e, (e : E) + δ • v)) (by fun_prop)

/-- **The law of the normalized vector `e + δ v`** is at most a multiple of the uniform law. -/
theorem cone [Nontrivial E] (e : Dir E) {δ : ℝ} (δ0 : 0 < δ) (δ1 : δ < 1) {A : Set (Dir E)} (hA : MeasurableSet A) :
    bal E {v | nrm e ((e : E) + δ • v) ∈ A} ≤ ENNReal.ofReal (((1 + δ) / δ) ^ Module.finrank ℝ E) * unif E A := by
  have mB : MeasurableSet {v : E | nrm e ((e : E) + δ • v) ∈ A} := meas_pert e δ hA
  obtain ⟨C, hC⟩ : ∃ C : Set E, C = Ioo (0 : ℝ) 1 • ((↑) '' A : Set E) := ⟨_, rfl⟩
  have sub : {v : E | nrm e ((e : E) + δ • v) ∈ A} ∩ ball 0 1 ⊆ (fun v : E => δ • v) ⁻¹' ((fun y : E => (e : E) + y) ⁻¹' ((1 + δ) • C)) := fun v hv => by
    obtain ⟨h1, h2⟩ := hv
    have nv : ‖δ • v‖ < δ := by
      rw [norm_smul, Real.norm_of_nonneg δ0.le]
      have := mem_ball_zero_iff.mp h2
      calc δ * ‖v‖ < δ * 1 := by gcongr
        _ = δ := mul_one _
    have ne := norm_dir e
    have n1 : ‖(e : E) + δ • v‖ < 1 + δ := (norm_add_le _ _).trans_lt (by linarith)
    have n2 : 0 < ‖(e : E) + δ • v‖ := by
      have := norm_sub_norm_le (e : E) (-(δ • v))
      rw [sub_neg_eq_add, norm_neg] at this; linarith
    have d1 : 0 < 1 + δ := by linarith
    change (e : E) + δ • v ∈ (1 + δ) • C
    rw [mem_smul_set_iff_inv_smul_mem₀ d1.ne', hC]
    refine ⟨(1 + δ)⁻¹ * ‖(e : E) + δ • v‖, ⟨by positivity, by rw [inv_mul_lt_iff₀ d1]; linarith⟩, (nrm e ((e : E) + δ • v) : E), ⟨_, h1, rfl⟩, ?_⟩
    change ((1 + δ)⁻¹ * ‖(e : E) + δ • v‖) • (nrm e ((e : E) + δ • v) : E) = (1 + δ)⁻¹ • ((e : E) + δ • v)
    rw [nrm_coe (norm_pos_iff.mp n2), smul_smul, mul_assoc, mul_inv_cancel₀ n2.ne', mul_one]
  have v1 : volume ({v : E | nrm e ((e : E) + δ • v) ∈ A} ∩ ball 0 1) ≤ ENNReal.ofReal (((1 + δ) / δ) ^ Module.finrank ℝ E) * volume C := by
    refine (measure_mono sub).trans (le_of_eq ?_)
    rw [Measure.addHaar_preimage_smul _ δ0.ne', measure_preimage_add, Measure.addHaar_smul, ← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul]
    congr 2
    rw [abs_of_nonneg (by positivity), div_pow]; ring
  rw [bal, Measure.smul_apply, Measure.restrict_apply mB, smul_eq_mul, unif_cone hA, ← hC]
  calc _ ≤ (volume (ball (0 : E) 1))⁻¹ * (ENNReal.ofReal (((1 + δ) / δ) ^ Module.finrank ℝ E) * volume C) := mul_le_mul' le_rfl v1
    _ = _ := by ring

/-- The normalized vector `-u + δ v`. -/
noncomputable def tw (δ : ℝ) (v : E) (u : Dir E) : Dir E := nrm (-u) (((-u : Dir E) : E) + δ • v)

theorem meas_tw (δ : ℝ) : Measurable fun p : E × Dir E => tw δ p.1 p.2 := by
  have mn : Measurable fun u : Dir E => -u := continuous_neg.measurable
  refine StepMoments.measurable_nrm.comp (f := fun p : E × Dir E => (-p.2, ((-p.2 : Dir E) : E) + δ • p.1)) ?_
  exact (mn.comp measurable_snd).prodMk ((measurable_subtype_coe.comp (mn.comp measurable_snd)).add (measurable_fst.const_smul δ))

theorem tw_low [Nontrivial E] (u : Dir E) {δ : ℝ} (δ0 : 0 < δ) (δ1 : δ < 1) {f : Dir E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ v, f (tw δ v u) ∂bal E ≤ ENNReal.ofReal (((1 + δ) / δ) ^ Module.finrank ℝ E) * ∫⁻ w, f w ∂unif E := by
  have m1 := meas_pert (-u) δ
  have le : (bal E).map (fun v => nrm (-u) (((-u : Dir E) : E) + δ • v)) ≤ ENNReal.ofReal (((1 + δ) / δ) ^ Module.finrank ℝ E) • unif E :=
    Measure.le_iff.mpr fun A hA => by
      rw [Measure.map_apply m1 hA, Measure.smul_apply, smul_eq_mul]
      exact cone (-u) δ0 δ1 hA
  calc ∫⁻ v, f (tw δ v u) ∂bal E = ∫⁻ w, f w ∂(bal E).map (fun v => nrm (-u) (((-u : Dir E) : E) + δ • v)) := (lintegral_map hf m1).symm
    _ ≤ ∫⁻ w, f w ∂(ENNReal.ofReal (((1 + δ) / δ) ^ Module.finrank ℝ E) • unif E) := lintegral_mono' le le_rfl
    _ = _ := by rw [lintegral_smul_measure, smul_eq_mul]

/-! ### Two steps of a random map -/

section kernel

variable [Nontrivial E] {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → Phase E → Phase E}

/-- The end position of a random map of phase space. -/
def fs (Y : Ω → Phase E → Phase E) (ω : Ω) (x : E) (u : Dir E) : E := (Y ω (x, u)).1

/-- Two trajectories, where the second one starts in the direction `-u' + δ v`, and `u'` is the direction at the end of the first one. -/
noncomputable def Zg (δ : ℝ) (Y : Ω → Phase E → Phase E) (ω : (Ω × Ω) × E) (x : E) (u : Dir E) : E :=
  (Y ω.1.2 ((Y ω.1.1 (x, u)).1, tw δ ω.2 (Y ω.1.1 (x, u)).2)).1

theorem meas_fs (mY : Measurable fun p : Phase E × Ω => Y p.2 p.1) : Measurable fun p : E × (Dir E × Ω) => fs Y p.2.2 p.1 p.2.1 :=
  measurable_fst.comp (mY.comp (f := fun p : E × (Dir E × Ω) => (((p.1, p.2.1) : Phase E), p.2.2)) (by fun_prop))

theorem meas_Zg (mY : Measurable fun p : Phase E × Ω => Y p.2 p.1) (δ : ℝ) :
    Measurable fun p : E × (Dir E × ((Ω × Ω) × E)) => Zg δ Y p.2.2 p.1 p.2.1 := by
  have m1 : Measurable fun p : E × (Dir E × ((Ω × Ω) × E)) => Y p.2.2.1.1 (p.1, p.2.1) :=
    mY.comp (f := fun p : E × (Dir E × ((Ω × Ω) × E)) => (((p.1, p.2.1) : Phase E), p.2.2.1.1)) (by fun_prop)
  have m2 : Measurable fun p : E × (Dir E × ((Ω × Ω) × E)) => tw δ p.2.2.2 (Y p.2.2.1.1 (p.1, p.2.1)).2 :=
    (meas_tw δ).comp (f := fun p : E × (Dir E × ((Ω × Ω) × E)) => (p.2.2.2, (Y p.2.2.1.1 (p.1, p.2.1)).2)) ((by fun_prop : Measurable fun p : E × (Dir E × ((Ω × Ω) × E)) => p.2.2.2).prodMk (measurable_snd.comp m1))
  exact measurable_fst.comp (mY.comp (f := fun p : E × (Dir E × ((Ω × Ω) × E)) => (((Y p.2.2.1.1 (p.1, p.2.1)).1, tw δ p.2.2.2 (Y p.2.2.1.1 (p.1, p.2.1)).2), p.2.2.1.2))
    (((measurable_fst.comp m1).prodMk m2).prodMk (by fun_prop)))

/-- **Two steps with fresh directions dominate a multiple of the perturbed reversal.** -/
theorem sq_low (mY : Measurable fun p : Phase E × Ω => Y p.2 p.1) {δ : ℝ} (δ0 : 0 < δ) (δ1 : δ < 1) (x : E) {f : E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂kn ((P.prod P).prod (bal E)) (Zg δ Y) x ≤ ENNReal.ofReal (((1 + δ) / δ) ^ Module.finrank ℝ E) * ∫⁻ y, f y ∂(kn P (fs Y) ^ 2) x := by
  have mX := meas_fs mY
  have mZ := meas_Zg mY δ
  haveI : IsMarkovKernel (kn P (fs Y)) := markov_ker mX
  obtain ⟨C, hC⟩ : ∃ C, C = ENNReal.ofReal (((1 + δ) / δ) ^ Module.finrank ℝ E) := ⟨_, rfl⟩
  rw [← hC]
  have m0 : Measurable fun p : (Ω × Dir E) × (Ω × Dir E) => f (Y p.2.1 ((Y p.1.1 (x, p.1.2)).1, p.2.2)).1 := by
    have m1 : Measurable fun p : (Ω × Dir E) × (Ω × Dir E) => (Y p.1.1 (x, p.1.2)).1 :=
      measurable_fst.comp (mY.comp (f := fun p : (Ω × Dir E) × (Ω × Dir E) => (((x, p.1.2) : Phase E), p.1.1)) (by fun_prop))
    exact hf.comp (measurable_fst.comp (mY.comp (f := fun p : (Ω × Dir E) × (Ω × Dir E) => (((Y p.1.1 (x, p.1.2)).1, p.2.2), p.2.1)) ((m1.prodMk (by fun_prop)).prodMk (by fun_prop))))
  have r : ∫⁻ y, f y ∂(kn P (fs Y) ^ 2) x = ∫⁻ ω, ∫⁻ u, ∫⁻ ω', ∫⁻ w, f (Y ω' ((Y ω (x, u)).1, w)).1 ∂unif E ∂P ∂unif E ∂P := by
    rw [pow_two]
    change ∫⁻ y, f y ∂(kn P (fs Y) ∘ₖ kn P (fs Y)) x = _
    rw [Kernel.lintegral_comp _ _ _ hf, kn_lint mX (by exact hf.lintegral_kernel)]
    simp only [kn_lint mX hf]; rfl
  have l : ∫⁻ y, f y ∂kn ((P.prod P).prod (bal E)) (Zg δ Y) x = ∫⁻ ω, ∫⁻ u, ∫⁻ ω', ∫⁻ v, f (Y ω' ((Y ω (x, u)).1, tw δ v (Y ω (x, u)).2)).1 ∂bal E ∂P ∂unif E ∂P := by
    have mg : Measurable fun q : (Dir E × Ω) × (Ω × E) => f (Y q.2.1 ((Y q.1.2 (x, q.1.1)).1, tw δ q.2.2 (Y q.1.2 (x, q.1.1)).2)).1 :=
      hf.comp (mZ.comp (f := fun q : (Dir E × Ω) × (Ω × E) => (x, (q.1.1, ((q.1.2, q.2.1), q.2.2)))) (by fun_prop))
    have mh : Measurable fun q : Dir E × ((Ω × Ω) × E) => f (Zg δ Y q.2 x q.1) := hf.comp (mZ.comp (f := fun q : Dir E × ((Ω × Ω) × E) => (x, q)) (by fun_prop))
    have mi : Measurable fun q : (Ω × Ω) × E => ∫⁻ u, f (Zg δ Y q x u) ∂unif E := mh.lintegral_prod_left'
    rw [kn_lint mZ hf, lintegral_prod _ mi.aemeasurable]
    have mj : Measurable fun q : Ω × Ω => ∫⁻ v, ∫⁻ u, f (Zg δ Y (q, v) x u) ∂unif E ∂bal E := mi.lintegral_prod_right'
    rw [lintegral_prod _ mj.aemeasurable]
    refine lintegral_congr fun ω => ?_
    have ma : Measurable fun q : Dir E × (Ω × E) => f (Y q.2.1 ((Y ω (x, q.1)).1, tw δ q.2.2 (Y ω (x, q.1)).2)).1 :=
      mg.comp (f := fun q : Dir E × (Ω × E) => ((q.1, ω), q.2)) (by fun_prop)
    have e1 : ∫⁻ ω', ∫⁻ v, ∫⁻ u, f (Zg δ Y ((ω, ω'), v) x u) ∂unif E ∂bal E ∂P =
        ∫⁻ q : Ω × E, ∫⁻ u, f (Y q.1 ((Y ω (x, u)).1, tw δ q.2 (Y ω (x, u)).2)).1 ∂unif E ∂(P.prod (bal E)) :=
      (lintegral_prod _ (ma.lintegral_prod_left' (μ := unif E)).aemeasurable).symm
    rw [e1, ← lintegral_lintegral_swap (f := fun u (q : Ω × E) => f (Y q.1 ((Y ω (x, u)).1, tw δ q.2 (Y ω (x, u)).2)).1) ma.aemeasurable]
    refine lintegral_congr fun u => ?_
    have mb : Measurable fun q : Ω × E => f (Y q.1 ((Y ω (x, u)).1, tw δ q.2 (Y ω (x, u)).2)).1 := ma.comp (f := fun q : Ω × E => (u, q)) (by fun_prop)
    exact lintegral_prod _ mb.aemeasurable
  have mw : ∀ ω u ω', Measurable fun w : Dir E => f (Y ω' ((Y ω (x, u)).1, w)).1 := fun ω u ω' => m0.comp (f := fun w : Dir E => ((ω, u), (ω', w))) (by fun_prop)
  have m4 : Measurable fun q : (Ω × Dir E) × Ω => ∫⁻ w, f (Y q.2 ((Y q.1.1 (x, q.1.2)).1, w)).1 ∂unif E :=
    (m0.comp (f := fun q : ((Ω × Dir E) × Ω) × Dir E => (q.1.1, (q.1.2, q.2))) (by fun_prop)).lintegral_prod_right'
  have m3 : Measurable fun q : Ω × Dir E => ∫⁻ ω', ∫⁻ w, f (Y ω' ((Y q.1 (x, q.2)).1, w)).1 ∂unif E ∂P := m4.lintegral_prod_right'
  have m2 : Measurable fun ω => ∫⁻ u, ∫⁻ ω', ∫⁻ w, f (Y ω' ((Y ω (x, u)).1, w)).1 ∂unif E ∂P ∂unif E := m3.lintegral_prod_right'
  rw [l, r, ← lintegral_const_mul _ m2]
  refine lintegral_mono fun ω => ?_
  have m3' : Measurable fun u : Dir E => ∫⁻ ω', ∫⁻ w, f (Y ω' ((Y ω (x, u)).1, w)).1 ∂unif E ∂P := m3.comp (f := fun u : Dir E => (ω, u)) (by fun_prop)
  rw [← lintegral_const_mul _ m3']
  refine lintegral_mono fun u => ?_
  have m4' : Measurable fun ω' : Ω => ∫⁻ w, f (Y ω' ((Y ω (x, u)).1, w)).1 ∂unif E := m4.comp (f := fun ω' : Ω => ((ω, u), ω')) (by fun_prop)
  rw [← lintegral_const_mul _ m4']
  refine lintegral_mono fun ω' => ?_
  rw [hC]
  exact tw_low _ δ0 δ1 (mw ω u ω')

end kernel

/-- A comparison of two kernels passes to their powers. -/
theorem pow_low {A B : Kernel E E} [IsMarkovKernel A] [IsMarkovKernel B] {c : ℝ≥0∞} (H : ∀ x, ∀ f : E → ℝ≥0∞, Measurable f → ∫⁻ y, f y ∂A x ≤ c * ∫⁻ y, f y ∂B x) :
    ∀ (n : ℕ) (x : E) (s : Set E), MeasurableSet s → (A ^ n) x s ≤ c ^ n * (B ^ n) x s := by
  intro n
  induction n with
  | zero => intro x s _; simp
  | succ n ih =>
    intro x s hs
    rw [add_comm n 1, Kernel.pow_add_apply_eq_lintegral A 1 n x hs, Kernel.pow_add_apply_eq_lintegral B 1 n x hs, pow_one, pow_one]
    have mB : Measurable fun y => (B ^ n) y s := (B ^ n).measurable_coe hs
    calc ∫⁻ y, (A ^ n) y s ∂A x ≤ ∫⁻ y, c ^ n * (B ^ n) y s ∂A x := lintegral_mono fun y => ih y s hs
      _ = c ^ n * ∫⁻ y, (B ^ n) y s ∂A x := lintegral_const_mul _ mB
      _ ≤ c ^ n * (c * ∫⁻ y, (B ^ n) y s ∂B x) := mul_le_mul' le_rfl (H x _ mB)
      _ = _ := by rw [pow_add, pow_one]; ring

/-- **A Doeblin condition for pairs of trajectories.** If the second of two trajectories starts almost in the direction from which the first one came, and the pair has the
properties `Short` on an event of probability at least `g`, then an even number of steps has a common part. The constants depend only on the listed numbers. -/
theorem doeblin_zig [Nontrivial E] (hD : 2 ≤ Module.finrank ℝ E) : ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 / 8 ∧ ∀ r η δ' g δ : ℝ, 0 ≤ r → 0 < η → 0 < δ' → 0 < g → 0 < δ → δ < 1 →
    ∃ (n₀ : ℕ) (ε : ℝ), 1 ≤ n₀ ∧ 0 < ε ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (T : ℝ) (Y : Ω → Phase E → Phase E)
      (Gd : Set (Ω × Ω)), 0 < T → 5 / 4 * T ≤ r → (Measurable fun p : Phase E × Ω => Y p.2 p.1) → MeasurableSet Gd → ENNReal.ofReal g ≤ (P.prod P) Gd →
        (∀ ω ∈ Gd, ∀ v : E, ‖v‖ ≤ 1 → Short (Zg δ Y (ω, v)) T κ r η δ') →
          ∃ ν : Measure E, ENNReal.ofReal ε ≤ ν univ ∧ ∀ x, ‖x‖ ≤ r → ν ≤ (kn P (fs Y) ^ (2 * n₀)) x := by
  obtain ⟨κ, κ0, κ8, H⟩ := doeblin_noise (E := E) hD
  refine ⟨κ, κ0, κ8, fun r η δ' g δ hr η0 δ'0 g0 δ0 δ1 => ?_⟩
  obtain ⟨n₀, ε, n1, ε0, H⟩ := H r η δ' g hr η0 δ'0 g0
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ((1 + δ) / δ) ^ Module.finrank ℝ E := ⟨_, rfl⟩
  have c0 : 0 < c := by rw [hc]; positivity
  refine ⟨n₀, (c ^ n₀)⁻¹ * ε, n1, by positivity, fun Ω _ P _ T Y Gd T0 hT mY mG hP hX => ?_⟩
  haveI : IsMarkovKernel (kn P (fs Y)) := markov_ker (meas_fs mY)
  haveI : IsMarkovKernel (kn ((P.prod P).prod (bal E)) (Zg δ Y)) := markov_ker (meas_Zg mY δ)
  have mb : MeasurableSet {v : E | ‖v‖ ≤ 1} := measurableSet_le measurable_norm measurable_const
  obtain ⟨ν, hν, H⟩ := H ((Ω × Ω) × E) ((P.prod P).prod (bal E)) T (Zg δ Y) (Gd ×ˢ {v : E | ‖v‖ ≤ 1}) T0 hT (meas_Zg mY δ) (mG.prod mb)
    (by rw [Measure.prod_prod, bal_one, mul_one]; exact hP) fun ω hω => hX ω.1 hω.1 ω.2 hω.2
  have cn : ENNReal.ofReal (c ^ n₀) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  refine ⟨(ENNReal.ofReal (c ^ n₀))⁻¹ • ν, ?_, fun x hx => Measure.le_iff.mpr fun s hs => ?_⟩
  · rw [Measure.smul_apply, smul_eq_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by positivity)]
    exact mul_le_mul' le_rfl hν
  · have k := pow_low (A := kn ((P.prod P).prod (bal E)) (Zg δ Y)) (B := kn P (fs Y) ^ 2) (c := ENNReal.ofReal c)
      (fun x f hf => by rw [hc]; exact sq_low mY δ0 δ1 x hf) n₀ x s hs
    rw [← pow_mul, ← ENNReal.ofReal_pow c0.le] at k
    rw [Measure.smul_apply, smul_eq_mul]
    calc (ENNReal.ofReal (c ^ n₀))⁻¹ * ν s ≤ (ENNReal.ofReal (c ^ n₀))⁻¹ * (ENNReal.ofReal (c ^ n₀) * (kn P (fs Y) ^ (2 * n₀)) x s) :=
          mul_le_mul' le_rfl ((H x hx s).trans k)
      _ = _ := by rw [← mul_assoc, ENNReal.inv_mul_cancel cn ENNReal.ofReal_ne_top, one_mul]

end RTS.ZigRev
