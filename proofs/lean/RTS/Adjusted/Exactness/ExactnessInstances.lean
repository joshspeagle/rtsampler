import RTS.Basics.Metropolis.PairedMapsExactness
import RTS.Dynamics.Step.RayTracer

/-!
# An instance of the general theorem (paper: `lem:words`, last claim of `thm:general`)

The ray tracer, with one batch for every kick (`ray_elem`, `ray_paired`). A KDK step may then use different batches for its two kicks.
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

end RTS
