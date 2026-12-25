import RTS.Basics.Metropolis.RefreshInsideTrajectory
import RTS.Basics.Metropolis.PairedMapsExactness
import RTS.Dynamics.Step.RayTracer

/-!
# The full and the partial refresh (paper: `thm:refresh`)

A refresh changes the direction `u` at a fixed position by a kernel `O`. The theorem needs
`Unif(du) O(u, du')` symmetric and `O(-u, -A) = O(u, A)`. The full refresh draws `u'` uniformly. The
partial refresh takes the direction of `u + ν ξ` with `ξ` standard normal. In polar coordinates its
density at `u'` is `∫ exp(-|r u' - u|² / 2ν²) r^{D-1} dr`, which is symmetric in `(u, u')` because
`|r u' - u| = |r u - u'|`.
-/

open MeasureTheory Measure Real Set Metric ProbabilityTheory
open scoped RealInnerProductSpace ENNReal Pointwise

namespace RTS.Refreshes

open Sampler

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The two conditions on a refresh. -/
structure IsRefresh (O : Kernel (Dir E) (Dir E)) : Prop where
  symm : ((unif E) ⊗ₘ O).map Prod.swap = (unif E) ⊗ₘ O
  flip : ∀ u, (O (-u)).map (fun v => -v) = O u

/-- A kernel on directions acts at a fixed position. -/
noncomputable def lift (O : Kernel (Dir E) (Dir E)) : Kernel (Phase E) (Phase E) :=
  Kernel.id ∥ₖ O

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem lintegral_lift (O : Kernel (Dir E) (Dir E)) [IsMarkovKernel O] {f : Phase E → ℝ≥0∞}
    (hf : Measurable f) (z : Phase E) : ∫⁻ z', f z' ∂lift O z = ∫⁻ v, f (z.1, v) ∂O z.2 := by
  rw [lift, Kernel.parallelComp_apply, Kernel.id_apply, lintegral_prod _ hf.aemeasurable]
  exact lintegral_dirac' _ hf.lintegral_prod_right'

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem measurable_neg_dir : Measurable fun v : Dir E => -v := measurable_neg

variable {L : E → ℝ}

theorem lift_flip {O : Kernel (Dir E) (Dir E)} [IsMarkovKernel O] (h : IsRefresh O)
    (z : Phase E) : (lift O (Sampler.flip z)).map Sampler.flip = lift O z := by
  have mf : Measurable (Sampler.flip : Phase E → Phase E) :=
    measurable_fst.prodMk (measurable_neg_dir.comp measurable_snd)
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hs : Measurable fun v => f (z.1, v) := hf.comp measurable_prodMk_left
  have hff : Measurable fun z => f (Sampler.flip z) := hf.comp mf
  rw [lintegral_map hf mf, lintegral_lift O hff, lintegral_lift O hf, ← h.flip z.2,
    lintegral_map hs measurable_neg_dir]
  rfl

theorem lift_symm {O : Kernel (Dir E) (Dir E)} [IsMarkovKernel O] (h : IsRefresh O) :
    ((rho L) ⊗ₘ (lift O)).map Prod.swap = (rho L) ⊗ₘ (lift O) := by
  have : SFinite (rho L) := by unfold rho; infer_instance
  have : IsMarkovKernel (lift O) := by unfold lift; infer_instance
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hs : Measurable fun p : Phase E × Phase E => f p.swap := hf.comp measurable_swap
  have key : ∀ f' : Phase E × Phase E → ℝ≥0∞, Measurable f' →
      ∫⁻ p, f' p ∂((rho L) ⊗ₘ (lift O)) =
        ∫⁻ x, ∫⁻ q, f' ((x, q.1), (x, q.2)) ∂((unif E) ⊗ₘ O)
          ∂((volume : Measure E).withDensity fun x => ENNReal.ofReal (exp (-L x))) := by
    intro f' hf'
    rw [Measure.lintegral_compProd hf', rho,
      lintegral_prod _ (Measurable.lintegral_kernel_prod_right' hf').aemeasurable]
    refine lintegral_congr fun x => ?_
    have m : Measurable fun q : Dir E × Dir E => f' ((x, q.1), (x, q.2)) := hf'.comp (by fun_prop)
    rw [Measure.lintegral_compProd m]
    refine lintegral_congr fun u => ?_
    exact lintegral_lift O (hf'.comp measurable_prodMk_left) _
  rw [lintegral_map hf measurable_swap, key _ hs, key f hf]
  refine lintegral_congr fun x => ?_
  have m : Measurable fun q : Dir E × Dir E => f ((x, q.1), (x, q.2)) := hf.comp (by fun_prop)
  conv_rhs => rw [← h.symm, lintegral_map m measurable_swap]
  rfl

/-- A refresh preserves `ρ₀`. -/
theorem lift_invariant [IsProbabilityMeasure (rho L)] {O : Kernel (Dir E) (Dir E)}
    [IsMarkovKernel O] (h : IsRefresh O) : (lift O).Invariant (rho L) := by
  have : IsMarkovKernel (lift O) := by unfold lift; infer_instance
  exact refresh_invariant (lift_symm h)

/-- A refresh is a self-dual segment of a tested path. -/
theorem lift_selfDual [IsProbabilityMeasure (rho L)] {O : Kernel (Dir E) (Dir E)}
    [IsMarkovKernel O] (h : IsRefresh O) : SelfDual (rho L) Sampler.flip (refreshK (lift O)) := by
  have : IsMarkovKernel (lift O) := by unfold lift; infer_instance
  exact selfDual_refresh (measurable_fst.prodMk (measurable_neg_dir.comp measurable_snd))
    (lift_symm h) (lift_flip h)

/-! ### Full refresh -/

theorem full_isRefresh [Nontrivial E] : IsRefresh (Kernel.const (Dir E) (unif E)) where
  symm := by rw [Measure.compProd_const, Measure.prod_swap]
  flip u := by simpa using unif_neg.map_eq

/-! ### Partial refresh -/

variable (E) in
/-- Density of `u + ν ξ` at `y`, up to the constant. -/
noncomputable def gd (ν : ℝ) (u : Dir E) (y : E) : ℝ≥0∞ :=
  ENNReal.ofReal (exp (-(‖y - u‖ ^ 2 / (2 * ν ^ 2))))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem gd_symm (ν r : ℝ) (u v : Dir E) : gd E ν u (r • (v : E)) = gd E ν v (r • (u : E)) := by
  have : ‖r • (v : E) - u‖ ^ 2 = ‖r • (u : E) - v‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_left,
      real_inner_comm]
    simp
  rw [gd, gd, this]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem gd_neg (ν : ℝ) (u : Dir E) (y : E) : gd E ν (-u) (-y) = gd E ν u y := by
  have : ‖-y - ((-u : Dir E) : E)‖ = ‖y - u‖ := by
    rw [← norm_neg]; congr 1; simp; abel
  rw [gd, gd, this]

theorem measurable_gd (ν : ℝ) : Measurable fun p : Dir E × E => gd E ν p.1 p.2 := by
  unfold gd; fun_prop

variable [Nontrivial E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem dir_nonempty : Nonempty (Dir E) := (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype

open Classical in
/-- The direction of a nonzero vector. -/
noncomputable def toDir (x : E) : Dir E :=
  ⟨if x = 0 then (dir_nonempty (E := E)).some else ‖x‖⁻¹ • x, by
    split_ifs with h
    · exact (dir_nonempty (E := E)).some.2
    · simpa using (polar h).1⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem toDir_smul (v : Dir E) {r : ℝ} (hr : 0 < r) : toDir (r • (v : E)) = v := by
  have h0 : (v : E) ≠ 0 := norm_ne_zero_iff.mp (by rw [RTS.norm_dir]; norm_num)
  have h : r • (v : E) ≠ 0 := smul_ne_zero hr.ne' h0
  ext
  simp only [toDir, h, ite_false]
  rw [norm_smul, RTS.norm_dir, mul_one, Real.norm_of_nonneg hr.le, smul_smul,
    inv_mul_cancel₀ hr.ne', one_smul]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem toDir_neg {y : E} (h : y ≠ 0) : toDir (-y) = -toDir y := by
  ext
  simp [toDir, h]

open Classical in
theorem measurable_toDir : Measurable (toDir : E → Dir E) := by
  have hs : MeasurableSet {x : E | x = 0} := measurableSet_singleton 0
  exact Measurable.subtype_mk (Measurable.ite hs measurable_const (by fun_prop))

variable (E) in
/-- The normalizing constant of the normal law. -/
noncomputable def gc (ν : ℝ) : ℝ≥0∞ :=
  (∫⁻ y : E, ENNReal.ofReal (exp (-(‖y‖ ^ 2 / (2 * ν ^ 2)))))⁻¹

omit [Nontrivial E] in
theorem gc_mul {ν : ℝ} (hν : ν ≠ 0) (u : Dir E) : gc E ν * ∫⁻ y : E, gd E ν u y = 1 := by
  have e : ∫⁻ y : E, gd E ν u y = ∫⁻ y : E, ENNReal.ofReal (exp (-(‖y‖ ^ 2 / (2 * ν ^ 2)))) :=
    lintegral_sub_right_eq_self (fun y : E => ENNReal.ofReal (exp (-(‖y‖ ^ 2 / (2 * ν ^ 2))))) (u : E)
  have hb : 0 < 1 / (2 * ν ^ 2) := by positivity
  have hi := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := E) hb
  have ep : ∀ y : E, exp (-(1 / (2 * ν ^ 2)) * ‖y‖ ^ 2) = exp (-(‖y‖ ^ 2 / (2 * ν ^ 2))) := by
    intro y; congr 1; ring
  simp only [ep] at hi
  have hp : 0 < (π / (1 / (2 * ν ^ 2))) ^ ((Module.finrank ℝ E : ℝ) / 2) := by positivity
  have hI : Integrable fun y : E => exp (-(‖y‖ ^ 2 / (2 * ν ^ 2))) :=
    Integrable.of_integral_ne_zero (by rw [hi]; exact hp.ne')
  have hl := ofReal_integral_eq_lintegral_ofReal hI (.of_forall fun _ => (exp_pos _).le)
  rw [e, gc, ← hl, hi]
  exact ENNReal.inv_mul_cancel (by simpa using hp) ENNReal.ofReal_ne_top

attribute [irreducible] toDir gd gc

variable (E) in
/-- The partial refresh: the direction of a normal vector with mean `u` and covariance `ν² I`. -/
noncomputable def partialO (ν : ℝ) : Kernel (Dir E) (Dir E) :=
  ((Kernel.const (Dir E) (volume : Measure E)).withDensity fun u y => gc E ν * gd E ν u y).map toDir

theorem lintegral_partialO (ν : ℝ) {f : Dir E → ℝ≥0∞} (hf : Measurable f) (u : Dir E) :
    ∫⁻ v, f v ∂partialO E ν u = gc E ν * ∫⁻ y : E, gd E ν u y * f (toDir y) := by
  have m : Measurable (Function.uncurry fun (u : Dir E) (y : E) => gc E ν * gd E ν u y) :=
    (measurable_gd ν).const_mul _
  have mu : Measurable fun y : E => gd E ν u y := (measurable_gd ν).comp measurable_prodMk_left
  have mf : Measurable fun y : E => f (toDir y) := hf.comp measurable_toDir
  have mm : Measurable fun y : E => gd E ν u y * f (toDir y) := mu.mul mf
  rw [partialO, Kernel.map_apply _ measurable_toDir, lintegral_map hf measurable_toDir,
    Kernel.lintegral_withDensity _ m _ mf, Kernel.const_apply, ← lintegral_const_mul _ mm]
  refine lintegral_congr fun y => ?_
  simp only [mul_assoc]

theorem isMarkov_partialO {ν : ℝ} (hν : ν ≠ 0) : IsMarkovKernel (partialO E ν) := by
  refine ⟨fun u => ⟨?_⟩⟩
  have := lintegral_partialO ν (f := fun _ => 1) measurable_const u
  simp only [lintegral_one, mul_one, gc_mul hν] at this
  exact this

theorem ae_ne_zero : ∀ᵐ y : E, y ≠ 0 := compl_mem_ae_iff.mpr (measure_singleton 0)

/-- Density of the partial refresh with respect to the surface measure, in polar coordinates. -/
theorem lintegral_partialO_polar (ν : ℝ) {f : Dir E → ℝ≥0∞} (hf : Measurable f) (u : Dir E) :
    ∫⁻ v, f v ∂partialO E ν u = gc E ν * ∫⁻ v, (∫⁻ r, gd E ν u ((r : ℝ) • (v : E))
      ∂volumeIoiPow (Module.finrank ℝ E - 1)) * f v ∂(volume : Measure E).toSphere := by
  have mu : Measurable fun y : E => gd E ν u y := (measurable_gd ν).comp measurable_prodMk_left
  have mF : Measurable fun y : E => gd E ν u y * f (toDir y) := mu.mul (hf.comp measurable_toDir)
  have h0 : (volume : Measure E).restrict {0}ᶜ = volume :=
    Measure.restrict_eq_self_of_ae_mem ae_ne_zero
  rw [lintegral_partialO ν hf]
  congr 1
  conv_lhs => rw [← h0]
  rw [lintegral_polar _ mF]
  refine lintegral_congr fun v => ?_
  have mr : Measurable fun r : Ioi (0 : ℝ) => gd E ν u ((r : ℝ) • (v : E)) := by
    have e : Measurable fun r : Ioi (0 : ℝ) => (r : ℝ) • (v : E) := by fun_prop
    exact mu.comp e
  rw [← lintegral_mul_const _ mr]
  exact lintegral_congr fun r => by rw [toDir_smul v r.2]

/-- `thm:refresh`: the partial refresh satisfies both conditions. -/
theorem partial_isRefresh {ν : ℝ} (hν : ν ≠ 0) : IsRefresh (partialO E ν) where
  symm := by
    have := isMarkov_partialO (E := E) hν
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    have hs : Measurable fun p : Dir E × Dir E => f p.swap := hf.comp measurable_swap
    let S : Measure (Dir E) := (volume : Measure E).toSphere
    let K : Dir E × Dir E → ℝ≥0∞ := fun p =>
      ∫⁻ r, gd E ν p.1 ((r : ℝ) • (p.2 : E)) ∂volumeIoiPow (Module.finrank ℝ E - 1)
    have mK : Measurable K := by
      have m : Measurable fun q : (Dir E × Dir E) × Ioi (0 : ℝ) =>
          gd E ν q.1.1 ((q.2 : ℝ) • (q.1.2 : E)) := by
        have e : Measurable fun q : (Dir E × Dir E) × Ioi (0 : ℝ) =>
            (q.1.1, (q.2 : ℝ) • (q.1.2 : E)) := by fun_prop
        exact (measurable_gd ν).comp e
      exact m.lintegral_prod_right'
    have key : ∀ f' : Dir E × Dir E → ℝ≥0∞, Measurable f' →
        ∫⁻ p, f' p ∂((unif E) ⊗ₘ partialO E ν) =
          (S univ)⁻¹ * (gc E ν * ∫⁻ u, ∫⁻ v, K (u, v) * f' (u, v) ∂S ∂S) := by
      intro f' hf'
      have m2 : Measurable fun u => ∫⁻ v, K (u, v) * f' (u, v) ∂S :=
        (mK.mul hf').lintegral_prod_right'
      rw [Measure.lintegral_compProd hf', unif, lintegral_smul_measure, smul_eq_mul,
        ← lintegral_const_mul _ m2]
      congr 1
      refine lintegral_congr fun u => ?_
      exact lintegral_partialO_polar ν (hf'.comp measurable_prodMk_left) u
    rw [lintegral_map hf measurable_swap, key _ hs, key f hf]
    congr 2
    rw [lintegral_lintegral_swap (mK.mul hs).aemeasurable]
    refine lintegral_congr fun u => lintegral_congr fun v => ?_
    have : K (v, u) = K (u, v) := lintegral_congr fun r => gd_symm ν r v u
    rw [this]; rfl
  flip u := by
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    have hn : Measurable fun v : Dir E => f (-v) := hf.comp measurable_neg_dir
    rw [lintegral_map hf measurable_neg_dir, lintegral_partialO ν hn, lintegral_partialO ν hf,
      ← lintegral_neg_eq_self]
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [ae_ne_zero (E := E)] with y hy
    rw [gd_neg, toDir_neg hy, neg_neg]

/-! ### A noisy trajectory with refreshes inside -/

/-- `thm:refresh`(ii): `n` rounds of refresh, random segment, refresh, with one test at the end.
Each segment draws fresh batches. The adjusted Langevin samplers have this form. -/
theorem rounds_invariant [IsProbabilityMeasure (rho L)] {B : Type*} [MeasurableSpace B]
    {Ξ : Measure B} [IsProbabilityMeasure Ξ] {Ψ : B → Phase E → Phase E} {ι : B → B}
    {V : B → Phase E → ℝ} (h : Paired (rho L) Ξ Ψ Sampler.flip ι V) {O : Kernel (Dir E) (Dir E)}
    [IsMarkovKernel O] (hO : IsRefresh O) (n : ℕ) {f : Phase E → ℝ≥0∞} (hf : Measurable f) :
    let l := (List.replicate n [refreshK (lift O), batchK Ξ Ψ V, refreshK (lift O)]).flatten
    ∫⁻ y, neg01 y * (run l (fun y => neg01 y * f y.1) y +
      run l (fun y => if y.2 < 0 then 0 else 1) y * f (Sampler.flip y.1))
      ∂((rho L).prod expMeasure) = ∫⁻ z, f z ∂rho L := by
  intro l
  have m1 : IsMarkovKernel (lift O) := by unfold lift; infer_instance
  have m2 : IsMarkovKernel (refreshK (lift O)) := by unfold refreshK; infer_instance
  have m3 : IsMarkovKernel (batchK Ξ Ψ V) := isMarkov_batchK h.measΨ h.measW
  have mem : ∀ κ ∈ l, κ = refreshK (lift O) ∨ κ = batchK Ξ Ψ V := by
    intro κ hκ
    simp only [l, List.mem_flatten, List.mem_replicate] at hκ
    obtain ⟨a, ⟨-, rfl⟩, ha⟩ := hκ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    tauto
  refine tested_path_invariant Sampler.flip_flip flip_rho ?_ ?_ ?_ hf
  · simp [l, List.reverse_flatten]
  · intro κ hκ
    rcases mem κ hκ with rfl | rfl
    · exact lift_selfDual hO
    · exact selfDual_batch h
  · intro κ hκ
    rcases mem κ hκ with rfl | rfl <;> assumption

end RTS.Refreshes
