import RTS.Bias.ShortTrajectories.ShortNoisyChains

/-!
# Trajectories with a random number of steps (paper: `prop:random-length`)

`Trj E` contains the pairs of a number `k` of steps and `k` noise vectors. Under the law `tl p K` the number of steps is `k ≤ K` with the probability `p k`, and given `k`
the noise vectors are independent standard Gaussian vectors. A mean under `tl p K` is the weighted sum over `k` of the means over the noise of `k` steps (`lint_prod`,
`int_prod`), so the kernel of the trajectory ends is the mixture of the kernels of `k` steps (`Vk_apply`), its density and its adjoint are the weighted means
(`dn_mix`, `adj_mix`), and the exchange of the two ends of a trajectory holds for the mixture (`rev_mix`).
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal

namespace RTS.VaryMix

open Sampler FlowSteps ShadowThm BiasKernel BiasRun BiasPath GapNoiseDoeblin

universe u

section sigma

variable {A C : Type*} [MeasurableSpace A] [MeasurableSpace C] {Θ : ℕ → Type*} [∀ k, MeasurableSpace (Θ k)]

theorem meas_set {s : Set (Σ k, Θ k)} : MeasurableSet s ↔ ∀ k, MeasurableSet (Sigma.mk k ⁻¹' s) := MeasurableSpace.measurableSet_iInf

theorem meas_mk (k : ℕ) : Measurable (Sigma.mk k : Θ k → Σ k, Θ k) := fun _ hs => meas_set.mp hs k

theorem emb_mk (k : ℕ) : MeasurableEmbedding (Sigma.mk k : Θ k → Σ k, Θ k) := by
  refine ⟨sigma_mk_injective, meas_mk k, fun {s} hs => meas_set.mpr fun j => ?_⟩
  by_cases h : j = k
  · subst h
    rw [preimage_image_eq _ sigma_mk_injective]; exact hs
  · have e : (Sigma.mk j : Θ j → Σ k, Θ k) ⁻¹' (Sigma.mk k '' s) = ∅ := by
      refine eq_empty_of_forall_notMem fun θ hθ => ?_
      obtain ⟨θ', -, e⟩ := hθ
      exact h (congrArg Sigma.fst e).symm
    rw [e]; exact MeasurableSet.empty

/-- A function of a point and a trajectory is measurable if it is measurable for every number of steps. -/
theorem meas_sig {f : A × (Σ k, Θ k) → C} (h : ∀ k, Measurable fun q : A × Θ k => f (q.1, ⟨k, q.2⟩)) : Measurable f := by
  intro s hs
  have e : f ⁻¹' s = ⋃ k, (Prod.map id (Sigma.mk k)) '' ((fun q : A × Θ k => f (q.1, ⟨k, q.2⟩)) ⁻¹' s) := by
    ext ⟨a, k, θ⟩
    constructor
    · intro hf
      exact mem_iUnion.mpr ⟨k, (a, θ), hf, rfl⟩
    · intro hf
      obtain ⟨j, ⟨a', θ'⟩, hf, e⟩ := mem_iUnion.mp hf
      rw [← e]; exact hf
  rw [e]
  exact MeasurableSet.iUnion fun k => (MeasurableEmbedding.id.prodMap (emb_mk k)).measurableSet_image' (h k hs)

end sigma

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable (E) in
/-- A number of steps with one noise vector for each step. -/
abbrev Trj := Σ k : ℕ, (Fin k → E)

/-- The law of the number of steps and of the noise: `k ≤ K` steps with the probability `p k`, and independent standard Gaussian vectors. -/
noncomputable def tl (p : ℕ → ℝ) (K : ℕ) : Measure (Trj E) := ∑ k ∈ Finset.range (K + 1), ENNReal.ofReal (p k) • (noise E k).map (Sigma.mk k)

theorem lint_tl (p : ℕ → ℝ) (K : ℕ) {f : Trj E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f ω ∂tl p K = ∑ k ∈ Finset.range (K + 1), ENNReal.ofReal (p k) * ∫⁻ ω, f ⟨k, ω⟩ ∂noise E k := by
  rw [tl, lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [lintegral_smul_measure, lintegral_map hf (meas_mk k), smul_eq_mul]

theorem tl_univ (p : ℕ → ℝ) (K : ℕ) : tl (E := E) p K univ = ∑ k ∈ Finset.range (K + 1), ENNReal.ofReal (p k) := by
  rw [← lintegral_one, lint_tl p K measurable_const]
  simp

instance fin_tl (p : ℕ → ℝ) (K : ℕ) : IsFiniteMeasure (tl (E := E) p K) :=
  ⟨by rw [tl_univ]; exact ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.ofReal_lt_top⟩

/-- The weights of the numbers of steps. -/
structure Wts (p : ℕ → ℝ) (K : ℕ) : Prop where
  nn : ∀ k, 0 ≤ p k
  one : ∑ k ∈ Finset.range (K + 1), p k = 1

theorem prob_tl {p : ℕ → ℝ} {K : ℕ} (hp : Wts p K) : IsProbabilityMeasure (tl (E := E) p K) :=
  ⟨by rw [tl_univ, ← ENNReal.ofReal_sum_of_nonneg fun k _ => hp.nn k, hp.one, ENNReal.ofReal_one]⟩

section prod

variable {A : Type*} [MeasurableSpace A] {α : Measure A} [SFinite α]

theorem meas_pair (k : ℕ) : Measurable fun q : A × (Fin k → E) => (q.1, (⟨k, q.2⟩ : Trj E)) := measurable_fst.prodMk ((meas_mk k).comp measurable_snd)

/-- A mean over trajectories is the weighted sum of the means for `k` steps. -/
theorem lint_prod (p : ℕ → ℝ) (K : ℕ) {f : A × Trj E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ q, f q ∂α.prod (tl p K) = ∑ k ∈ Finset.range (K + 1), ENNReal.ofReal (p k) * ∫⁻ q : A × (Fin k → E), f (q.1, ⟨k, q.2⟩) ∂α.prod (noise E k) := by
  rw [lintegral_prod_symm _ hf.aemeasurable, lint_tl p K hf.lintegral_prod_left']
  refine Finset.sum_congr rfl fun k _ => ?_
  have mk : Measurable fun q : A × (Fin k → E) => f (q.1, ⟨k, q.2⟩) := hf.comp (meas_pair k)
  rw [lintegral_prod_symm _ mk.aemeasurable]

theorem prod_eq (p : ℕ → ℝ) (K : ℕ) : α.prod (tl (E := E) p K) =
    ∑ k ∈ Finset.range (K + 1), ENNReal.ofReal (p k) • (α.prod (noise E k)).map fun q => (q.1, (⟨k, q.2⟩ : Trj E)) := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lint_prod p K hf, lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [lintegral_smul_measure, lintegral_map hf (meas_pair k), smul_eq_mul]

theorem int_prod {p : ℕ → ℝ} (p0 : ∀ k, 0 ≤ p k) (K : ℕ) {f : A × Trj E → ℝ} (hf : Measurable f)
    (i : ∀ k ≤ K, Integrable (fun q : A × (Fin k → E) => f (q.1, ⟨k, q.2⟩)) (α.prod (noise E k))) :
    Integrable f (α.prod (tl p K)) ∧
      ∫ q, f q ∂α.prod (tl p K) = ∑ k ∈ Finset.range (K + 1), p k * ∫ q : A × (Fin k → E), f (q.1, ⟨k, q.2⟩) ∂α.prod (noise E k) := by
  have i1 : ∀ k ∈ Finset.range (K + 1), Integrable f (ENNReal.ofReal (p k) • (α.prod (noise E k)).map fun q => (q.1, (⟨k, q.2⟩ : Trj E))) := fun k hk =>
    ((integrable_map_measure hf.aestronglyMeasurable (meas_pair k).aemeasurable).mpr (i k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))).smul_measure ENNReal.ofReal_ne_top
  rw [prod_eq]
  refine ⟨integrable_finsetSum_measure.mpr i1, ?_⟩
  rw [integral_finsetSum_measure i1]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_smul_measure, integral_map (meas_pair k).aemeasurable hf.aestronglyMeasurable, ENNReal.toReal_ofReal (p0 k), smul_eq_mul]

end prod

/-! ### Densities, adjoints and the exchange of the two ends -/

section mix

variable [Nontrivial E] {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- A family of functions of a start, a direction and the noise of `k` steps as one function of a trajectory. -/
def mix {Z : Type*} (F : ∀ k : ℕ, X × (Dir E × (Fin k → E)) → Z) (q : X × (Dir E × Trj E)) : Z := F q.2.2.1 (q.1, (q.2.1, q.2.2.2))

theorem meas_mix {F : ∀ k : ℕ, X × (Dir E × (Fin k → E)) → Y} (hF : ∀ k, Measurable (F k)) : Measurable (mix F) := by
  have h : Measurable fun r : (X × Dir E) × Trj E => F r.2.1 (r.1.1, (r.1.2, r.2.2)) :=
    meas_sig (f := fun r : (X × Dir E) × Trj E => F r.2.1 (r.1.1, (r.1.2, r.2.2))) fun k =>
      (hF k).comp (f := fun q : (X × Dir E) × (Fin k → E) => (q.1.1, (q.1.2, q.2))) (by fun_prop)
  exact h.comp (g := fun r : (X × Dir E) × Trj E => F r.2.1 (r.1.1, (r.1.2, r.2.2))) (f := fun q : X × (Dir E × Trj E) => ((q.1, q.2.1), q.2.2)) (by fun_prop)

theorem dn_mix {p : ℕ → ℝ} (p0 : ∀ k, 0 ≤ p k) (K : ℕ) {W : ∀ k : ℕ, X × (Dir E × (Fin k → E)) → ℝ} (hW : ∀ k, Measurable (W k)) (x : X)
    (i : ∀ k ≤ K, Integrable (fun θ => exp (-W k (x, θ))) ((unif E).prod (noise E k))) :
    dn ((unif E).prod (tl p K)) (mix W) x = ∑ k ∈ Finset.range (K + 1), p k * dn ((unif E).prod (noise E k)) (W k) x :=
  (int_prod p0 K (f := fun θ : Dir E × Trj E => exp (-mix W (x, θ))) ((meas_mix hW).comp measurable_prodMk_left).neg.exp i).2

theorem adj_mix {p : ℕ → ℝ} (p0 : ∀ k, 0 ≤ p k) (K : ℕ) {F : ∀ k : ℕ, X × (Dir E × (Fin k → E)) → X} {W : ∀ k : ℕ, X × (Dir E × (Fin k → E)) → ℝ}
    (hF : ∀ k, Measurable (F k)) (hW : ∀ k, Measurable (W k)) {f : X → ℝ} (mf : Measurable f) (x : X)
    (i : ∀ k ≤ K, Integrable (fun θ => f (F k (x, θ)) * exp (-W k (x, θ))) ((unif E).prod (noise E k))) :
    adj ((unif E).prod (tl p K)) (mix F) (mix W) f x = ∑ k ∈ Finset.range (K + 1), p k * adj ((unif E).prod (noise E k)) (F k) (W k) f x :=
  (int_prod p0 K (f := fun θ : Dir E × Trj E => f (mix F (x, θ)) * exp (-mix W (x, θ)))
    ((mf.comp ((meas_mix hF).comp measurable_prodMk_left)).mul ((meas_mix hW).comp measurable_prodMk_left).neg.exp) i).2

theorem lint_ends {pr : Measure X} [SFinite pr] (p : ℕ → ℝ) (K : ℕ) {f : X × (Dir E × Trj E) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ q, f q ∂pr.prod ((unif E).prod (tl p K)) =
      ∑ k ∈ Finset.range (K + 1), ENNReal.ofReal (p k) * ∫⁻ q : X × (Dir E × (Fin k → E)), f (q.1, (q.2.1, ⟨k, q.2.2⟩)) ∂pr.prod ((unif E).prod (noise E k)) := by
  have mk : ∀ k, Measurable fun q : X × (Dir E × (Fin k → E)) => f (q.1, (q.2.1, ⟨k, q.2.2⟩)) := fun k =>
    hf.comp (measurable_fst.prodMk ((meas_pair k).comp measurable_snd))
  rw [lintegral_prod _ hf.aemeasurable]
  have e : ∀ x, ∫⁻ θ, f (x, θ) ∂(unif E).prod (tl p K) =
      ∑ k ∈ Finset.range (K + 1), ENNReal.ofReal (p k) * ∫⁻ θ : Dir E × (Fin k → E), f (x, (θ.1, ⟨k, θ.2⟩)) ∂(unif E).prod (noise E k) := fun x =>
    lint_prod p K (hf.comp measurable_prodMk_left)
  simp only [e]
  rw [lintegral_finsetSum _ fun k _ => ((mk k).lintegral_prod_right').const_mul _]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [lintegral_const_mul _ (mk k).lintegral_prod_right', lintegral_prod _ (mk k).aemeasurable]

/-- The exchange of the two ends of a trajectory for a random number of steps. -/
theorem rev_mix {pr : Measure X} [IsProbabilityMeasure pr] (p : ℕ → ℝ) (K : ℕ) {F : ∀ k : ℕ, X × (Dir E × (Fin k → E)) → X}
    {W : ∀ k : ℕ, X × (Dir E × (Fin k → E)) → ℝ} (h : ∀ k, Rev pr ((unif E).prod (noise E k)) (F k) (W k)) :
    Rev pr ((unif E).prod (tl p K)) (mix F) (mix W) := by
  have mF := meas_mix fun k => (h k).mF
  have mW := meas_mix fun k => (h k).mW
  refine ⟨mF, mW, fun G mG => ?_⟩
  have m1 : Measurable fun q : X × (Dir E × Trj E) => G (q.1, mix F q) * ENNReal.ofReal (exp (-mix W q)) :=
    (mG.comp (measurable_fst.prodMk mF)).mul mW.neg.exp.ennreal_ofReal
  have m2 : Measurable fun q : X × (Dir E × Trj E) => G (mix F q, q.1) := mG.comp (mF.prodMk measurable_fst)
  rw [lint_ends p K m1, lint_ends p K m2]
  exact Finset.sum_congr rfl fun k _ => congrArg _ ((h k).sym G mG)

end mix

/-! ### The kernel -/

section kernel

variable [Nontrivial E]

/-- The end of a trajectory of DKD steps of size `t` with the noise level `sg` and the factor `a` of the scores, as a random map. -/
noncomputable def Xt (L : E → ℝ) (sg : E → ℝ) (a t : ℝ) (ω : Trj E) (x : E) (u : Dir E) : E := endp (gn (scr L) sg a) (DKD t) ω.1 (x, (u, ω.2))

/-- The refreshed chain with a random number of steps: `k ≤ K` DKD steps of size `t` with the probability `p k`. -/
noncomputable def Vk (L : E → ℝ) (sg : E → ℝ) (a t : ℝ) (p : ℕ → ℝ) (K : ℕ) : Kernel E E := kn (tl p K) (Xt L sg a t)

/-- The kernel of `k` steps. -/
noncomputable def Sk (L : E → ℝ) (sg : E → ℝ) (a t : ℝ) (k : ℕ) : Kernel E E := ker ((unif E).prod (noise E k)) (endp (gn (scr L) sg a) (DKD t) k)

theorem meas_endp {L : E → ℝ} {sg : E → ℝ} (ms : Measurable (scr L)) (mg : Measurable sg) (a t : ℝ) (k : ℕ) : Measurable (endp (gn (scr L) sg a) (DKD t) k) :=
  (meas_run (L := fun _ => 0) measurable_const (meas_gn ms mg a) (DKD t) k).1

theorem meas_Xt {L : E → ℝ} {sg : E → ℝ} (ms : Measurable (scr L)) (mg : Measurable sg) (a t : ℝ) :
    Measurable fun q : E × (Dir E × Trj E) => Xt L sg a t q.2.2 q.1 q.2.1 := meas_mix (F := fun k => endp (gn (scr L) sg a) (DKD t) k) fun k => meas_endp ms mg a t k

/-- **The kernel is the mixture of the kernels of `k` steps.** -/
theorem lint_Vk {L : E → ℝ} {sg : E → ℝ} (ms : Measurable (scr L)) (mg : Measurable sg) (a t : ℝ) {p : ℕ → ℝ} {K : ℕ} (hp : Wts p K) {f : E → ℝ≥0∞} (hf : Measurable f)
    (x : E) : ∫⁻ y, f y ∂Vk L sg a t p K x = ∑ k ∈ Finset.range (K + 1), ENNReal.ofReal (p k) * ∫⁻ y, f y ∂Sk L sg a t k x := by
  haveI := prob_tl (E := E) hp
  have mX := meas_Xt ms mg a t
  have m1 : Measurable fun θ : Dir E × Trj E => f (Xt L sg a t θ.2 x θ.1) := hf.comp (mX.comp (f := fun θ : Dir E × Trj E => (x, θ)) measurable_prodMk_left)
  rw [Vk, kn, lintegral_ker mX hf]
  refine (lint_prod p K m1).trans ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Sk, lintegral_ker (meas_endp ms mg a t k) hf]
  rfl

theorem Vk_apply {L : E → ℝ} {sg : E → ℝ} (ms : Measurable (scr L)) (mg : Measurable sg) (a t : ℝ) {p : ℕ → ℝ} {K : ℕ} (hp : Wts p K) (x : E) :
    Vk L sg a t p K x = ∑ k ∈ Finset.range (K + 1), ENNReal.ofReal (p k) • Sk L sg a t k x := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lint_Vk ms mg a t hp hf, lintegral_finsetSum_measure]
  exact Finset.sum_congr rfl fun k _ => by rw [lintegral_smul_measure, smul_eq_mul]

theorem markov_Vk {L : E → ℝ} {sg : E → ℝ} (ms : Measurable (scr L)) (mg : Measurable sg) (a t : ℝ) {p : ℕ → ℝ} {K : ℕ} (hp : Wts p K) :
    IsMarkovKernel (Vk L sg a t p K) := by
  haveI := prob_tl (E := E) hp
  exact markov_ker (meas_Xt ms mg a t)

end kernel

end RTS.VaryMix
