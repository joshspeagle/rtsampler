import RTS.Basics.Metropolis.PairedMapsExactness
import RTS.Dynamics.Step.RayTracer

/-!
# Two instances of the general theorem (paper: `lem:words`, last claim of `thm:general`)

* The ray tracer, with one batch for every kick (`ray_elem`, `ray_paired`). A KDK step may then use
  different batches for its two kicks.
* Hybrid Monte Carlo with unit mass, whose kicks add any measurable field to the momentum
  (`hmc_elem`, `hmc_paired`). The energy error is the change of `L(x) + |p|² / 2`.
-/

open MeasureTheory Measure Real
open scoped ENNReal

namespace RTS

open Sampler

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {B : Type*} [MeasurableSpace B] {g : B → E → E}
  (hg : Measurable fun p : E × B => g p.2 p.1) {L : E → ℝ} (hL : Measurable L)

/-! ### The ray tracer -/

include hg hL in
theorem ray_elem : Elem (rho L) Sampler.flip (fun (s : Sub) (b : B) => act g (s, b))
    (fun s b z => energy L g [(s, b)] z) where
  measM s := measurable_act hg s
  measw s := by
    have a := measurable_act hg s
    have b := measurable_lz hg s
    simp only [energy, Sampler.run, tot, add_zero]
    exact ((hL.comp (measurable_fst.comp a)).sub
      (hL.comp (measurable_fst.comp measurable_fst))).add (b.const_mul _)
  flip := Sampler.flip_flip
  flipρ := flip_rho
  pair s b z := act_flip_act g (s, b) z
  odd s b z := by
    simp only [energy, Sampler.run, tot, add_zero, act_flip_act, lz_flip_act]
    simp only [Sampler.flip]; ring
  cov s b _ hf := lintegral_energy hg hL [(s, b)] hf

omit [MeasurableSpace B] [BorelSpace E] [MeasurableSpace E] [FiniteDimensional ℝ E] in
theorem ray_run (l : List (Sub × B)) (z : Phase E) :
    runW (fun (s : Sub) (b : B) => act g (s, b)) l z = Sampler.run g l z := by
  induction l generalizing z with
  | nil => rfl
  | cons m l ih => exact ih _

omit [MeasurableSpace B] [BorelSpace E] [MeasurableSpace E] [FiniteDimensional ℝ E] in
/-- The energy errors of the sub-moves add up to `eq:W`. -/
theorem ray_tot (l : List (Sub × B)) (z : Phase E) :
    totW (fun (s : Sub) (b : B) => act g (s, b)) (fun s b z => energy L g [(s, b)] z) l z =
      energy L g l z := by
  induction l generalizing z with
  | nil => simp [totW, energy, Sampler.run, tot]
  | cons m l ih =>
    rw [totW, ih]
    simp only [energy, Sampler.run, tot]; ring

include hg hL in
/-- `thm:exactness`: a palindromic list of drifts and kicks satisfies (M), (Pair) and (N), with one
batch for every sub-move and any reversal-invariant joint law of the batches. -/
theorem ray_paired {n : ℕ} {s : Fin n → Sub} (hs : ∀ i, s (Fin.rev i) = s i)
    {Ξ : Measure (Fin n → B)} (hΞ : MeasurePreserving (fun ω : Fin n → B => ω ∘ Fin.rev) Ξ Ξ) :
    Paired (rho L) Ξ (fun ω => Sampler.run g (List.ofFn fun i => (s i, ω i))) Sampler.flip
      (fun ω => ω ∘ Fin.rev) (fun ω => energy L g (List.ofFn fun i => (s i, ω i))) := by
  have h := word_paired (ray_elem hg hL) hs hΞ
  have e1 : (fun ω : Fin n → B => runW (fun (s : Sub) (b : B) => act g (s, b))
      (List.ofFn fun i => (s i, ω i))) = fun ω => Sampler.run g (List.ofFn fun i => (s i, ω i)) := by
    funext ω z; exact ray_run _ z
  have e2 : (fun ω : Fin n → B => totW (fun (s : Sub) (b : B) => act g (s, b))
      (fun s b z => energy L g [(s, b)] z) (List.ofFn fun i => (s i, ω i))) =
      fun ω => energy L g (List.ofFn fun i => (s i, ω i)) := by
    funext ω z; exact ray_tot _ z
  rwa [e1, e2] at h

/-! ### Hybrid Monte Carlo -/

/-- A drift `x + a p` or a kick `p + a g_b(x)`. -/
def hact (g : B → E → E) : Sub → B → E × E → E × E
  | .drift a, _, z => (z.1 + a • z.2, z.2)
  | .kick a, b, z => (z.1, z.2 + a • g b z.1)

/-- `H = L(x) + |p|² / 2`. -/
noncomputable def ham (L : E → ℝ) (z : E × E) : ℝ := L z.1 + ‖z.2‖ ^ 2 / 2

def pflip (z : E × E) : E × E := (z.1, -z.2)

/-- `e^{-H} dx dp`, up to normalization. -/
noncomputable def hrho (L : E → ℝ) : Measure (E × E) :=
  ((volume : Measure E).prod volume).withDensity fun z => ENNReal.ofReal (exp (-ham L z))

include hL in
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem measurable_ham : Measurable (ham L) := by unfold ham; fun_prop

include hg in
omit [FiniteDimensional ℝ E] in
theorem measurable_hact [SecondCountableTopology E] (s : Sub) :
    Measurable fun p : (E × E) × B => hact g s p.2 p.1 := by
  cases s with
  | drift a => simp only [hact]; fun_prop
  | kick a =>
    have h : Measurable fun p : (E × E) × B => g p.2 p.1.1 :=
      hg.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    simp only [hact]
    exact (measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).add (h.const_smul a))

include hg in
/-- Drifts and kicks are shears and preserve volume. -/
theorem lintegral_hact (s : Sub) (b : B) {f : E × E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f (hact g s b z) ∂((volume : Measure E).prod volume) =
      ∫⁻ z, f z ∂((volume : Measure E).prod volume) := by
  have m : Measurable fun z : E × E => f (hact g s b z) :=
    hf.comp ((measurable_hact hg s).comp (measurable_id.prodMk measurable_const))
  cases s with
  | drift a =>
    rw [lintegral_prod_symm' _ m, lintegral_prod_symm' _ hf]
    exact lintegral_congr fun p => lintegral_add_right_eq_self (fun x => f (x, p)) (a • p)
  | kick a =>
    rw [lintegral_prod _ m.aemeasurable, lintegral_prod _ hf.aemeasurable]
    exact lintegral_congr fun x => lintegral_add_right_eq_self (fun p => f (x, p)) (a • g b x)

include hg hL in
theorem hmc_elem : Elem (hrho L) pflip (hact g) (fun s b z => ham L (hact g s b z) - ham L z) where
  measM := measurable_hact hg
  measw s := ((measurable_ham hL).comp (measurable_hact hg s)).sub
    ((measurable_ham hL).comp measurable_fst)
  flip z := by simp [pflip]
  flipρ := by
    have m : Measurable (pflip : E × E → E × E) := by unfold pflip; fun_prop
    have hd : Measurable fun z => ENNReal.ofReal (exp (-ham L z)) :=
      (measurable_exp.comp (measurable_ham hL).neg).ennreal_ofReal
    have hv : MeasurePreserving (pflip : E × E → E × E) ((volume : Measure E).prod volume)
        ((volume : Measure E).prod volume) :=
      (MeasurePreserving.id _).prod (Measure.measurePreserving_neg _)
    refine ⟨m, Measure.ext_of_lintegral _ fun f hf => ?_⟩
    have mf : Measurable fun z => f (pflip z) := hf.comp m
    rw [lintegral_map hf m, hrho, lintegral_withDensity_eq_lintegral_mul _ hd mf,
      lintegral_withDensity_eq_lintegral_mul _ hd hf, ← hv.lintegral_comp (hd.mul hf)]
    refine lintegral_congr fun z => ?_
    simp [pflip, ham]
  pair s b z := by cases s <;> simp [hact, pflip]
  odd s b z := by
    cases s with
    | drift a => simp [hact, pflip, ham]
    | kick a =>
      have e : -(z.2 + a • g b z.1) + a • g b z.1 = -z.2 := by abel
      simp only [hact, pflip, ham, e, norm_neg]; ring
  cov s b f hf := by
    have mh := measurable_ham hL
    have hd : Measurable fun z => ENNReal.ofReal (exp (-ham L z)) :=
      (measurable_exp.comp mh.neg).ennreal_ofReal
    have ma : Measurable (hact g s b) :=
      (measurable_hact hg s).comp (measurable_id.prodMk measurable_const)
    have m1 : Measurable fun z => f (hact g s b z) *
        ENNReal.ofReal (exp (-(ham L (hact g s b z) - ham L z))) :=
      (hf.comp ma).mul (measurable_exp.comp ((mh.comp ma).sub mh).neg).ennreal_ofReal
    rw [hrho, lintegral_withDensity_eq_lintegral_mul _ hd m1,
      lintegral_withDensity_eq_lintegral_mul _ hd hf, ← lintegral_hact hg s b (hd.mul hf)]
    refine lintegral_congr fun z => ?_
    have : ENNReal.ofReal (exp (-ham L z)) *
        ENNReal.ofReal (exp (-(ham L (hact g s b z) - ham L z))) =
        ENNReal.ofReal (exp (-ham L (hact g s b z))) := by
      rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]; congr 2; ring
    simp only [Pi.mul_apply]
    rw [← this]; ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace B] in
theorem hmc_tot (l : List (Sub × B)) (z : E × E) :
    totW (hact g) (fun s b z => ham L (hact g s b z) - ham L z) l z =
      ham L (runW (hact g) l z) - ham L z := by
  induction l generalizing z with
  | nil => simp [totW, runW]
  | cons m l ih => simp only [totW, runW, ih]; ring

include hg hL in
/-- HMC with any measurable field in its kicks, one batch for every sub-move, and the energy error
`H(z_K) - H(z_0)`. -/
theorem hmc_paired {n : ℕ} {s : Fin n → Sub} (hs : ∀ i, s (Fin.rev i) = s i)
    {Ξ : Measure (Fin n → B)} (hΞ : MeasurePreserving (fun ω : Fin n → B => ω ∘ Fin.rev) Ξ Ξ) :
    Paired (hrho L) Ξ (fun ω => runW (hact g) (List.ofFn fun i => (s i, ω i))) pflip
      (fun ω => ω ∘ Fin.rev)
      (fun ω z => ham L (runW (hact g) (List.ofFn fun i => (s i, ω i)) z) - ham L z) := by
  have h := word_paired (hmc_elem hg hL) hs hΞ
  have e : (fun ω : Fin n → B => totW (hact g) (fun s b z => ham L (hact g s b z) - ham L z)
      (List.ofFn fun i => (s i, ω i))) = fun ω z =>
      ham L (runW (hact g) (List.ofFn fun i => (s i, ω i)) z) - ham L z := by
    funext ω z; exact hmc_tot _ z
  rwa [e] at h

end RTS
