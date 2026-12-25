import RTS.Adjusted.Exactness.AdjustedKernel
import RTS.Dynamics.PolarGaussian.GaussianPolarStart

/-!
# Exactness for general random inputs (paper on constant-speed samplers, online appendix, `thm:s-test`(i))

One random element `ω` with the distribution `Ξ` drives a whole trajectory. The field of step `k` is `g k ω`, an arbitrary function of the position that depends
measurably on the position and on `ω`. A map `ι` that undoes itself and preserves `Ξ` reverses the order of the fields, `g k (ι ω) = g (K + 1 - k) ω`. The rest of the
archive has the case in which `ω` consists of one input for each step and `ι` reverses their order.

* `traj`, `err`: the trajectory and its energy error.
* `paired`: the trajectories are paired by the reversal of the velocity and `ι`.
* `test_exact`: the chain with the test leaves `ρ` invariant, and `E e^{-W} = 1`.
* `ray_tracer`: the same for the steps of the paper, with the arc `√D h` and the fields `g k ω / (D - 1)`.
* `shared_input`: an example in which the two steps of a trajectory share one random number.
-/

open MeasureTheory Measure Real ProbabilityTheory
open scoped ENNReal

namespace RTS.ReversedInputs

open Sampler ExactChain GaussianStart

section fields

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {B B' Ω : Type*}

/-- A trajectory depends on its random inputs only through the fields of its steps. -/
theorem run_congr (g : B → E → E) (g' : B' → E → E) : ∀ (l : List (Sub × B)) (l' : List (Sub × B')),
    l.map (fun m => (m.1, g m.2)) = l'.map (fun m => (m.1, g' m.2)) → ∀ z, Sampler.run g l z = Sampler.run g' l' z ∧ tot g l z = tot g' l' z
  | [], [], _, _ => ⟨rfl, rfl⟩
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | (m, b) :: l, (m', b') :: l', h, z => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, hb⟩, hl⟩ := h
    have a : act g (m, b) z = act g' (m, b') z := by cases m <;> simp [act, hb]
    have c : lz g (m, b) z = lz g' (m, b') z := by cases m <;> simp [lz, hb]
    obtain ⟨h1, h2⟩ := run_congr g g' l l' hl (act g (m, b) z)
    constructor
    · change Sampler.run g l (act g (m, b) z) = Sampler.run g' l' (act g' (m, b') z)
      rw [← a]; exact h1
    · change lz g (m, b) z + tot g l (act g (m, b) z) = lz g' (m, b') z + tot g' l' (act g' (m, b') z)
      rw [← a, ← c, h2]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- The fields of a trajectory of steps `T`. -/
theorem moves_map (T : List Sub) {K : ℕ} (w : Fin K → B) (g : B → E → E) :
    (moves T w).map (fun m => (m.1, g m.2)) = moves T (g ∘ w) := by
  have e : List.ofFn (g ∘ w) = (List.ofFn w).map g := by rw [List.map_ofFn]
  rw [moves, moves, e, List.map_flatMap, List.flatMap_map]
  congr 1
  funext b
  rw [List.map_map]; rfl

/-- The fields of all steps as one family, with the number of the step and `ω` as the random input. -/
def fields {K : ℕ} (g : Fin K → Ω → E → E) : Fin K × Ω → E → E := fun b => g b.1 b.2

/-- The random input of step `k` is `(k, ω)`. -/
def inputs (K : ℕ) (ω : Ω) : Fin K → Fin K × Ω := fun k => (k, ω)

/-- **The trajectory** with the steps `T` and the fields `g 0 ω, …, g (K - 1) ω`. -/
noncomputable def traj (T : List Sub) {K : ℕ} (g : Fin K → Ω → E → E) (ω : Ω) : Phase E → Phase E :=
  Sampler.run (fields g) (moves T (inputs K ω))

variable {K : ℕ} {g : Fin K → Ω → E → E} {ι : Ω → Ω} {T : List Sub}

/-- The fields of the input `ι ω` are those of `ω` in the reverse order. -/
theorem reversed (hT : T.reverse = T) (hg : ∀ k ω, g k (ι ω) = g (Fin.rev k) ω) (ω : Ω) (z : Phase E) :
    Sampler.run (fields g) (moves T (inputs K (ι ω))) z = Sampler.run (fields g) (moves T (inputs K ω)).reverse z ∧
      tot (fields g) (moves T (inputs K (ι ω))) z = tot (fields g) (moves T (inputs K ω)).reverse z := by
  refine run_congr _ _ _ _ ?_ z
  rw [← moves_rev hT, moves_map, moves_map]
  congr 1
  funext k
  exact hg k ω

end fields

section exactness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {Ω : Type*} [MeasurableSpace Ω] {L : E → ℝ} {T : List Sub} {K : ℕ} {g : Fin K → Ω → E → E} {ι : Ω → Ω} {Ξ : Measure Ω}

/-- **The energy error of the trajectory**, `L(x_K) - L(x_0) + (D - 1) ∑_k log Z_k`. -/
noncomputable def err (L : E → ℝ) (T : List Sub) (g : Fin K → Ω → E → E) (ω : Ω) : Phase E → ℝ :=
  energy L (fields g) (moves T (inputs K ω))

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem fields_meas (mg : ∀ k, Measurable fun p : E × Ω => g k p.2 p.1) :
    Measurable fun p : E × (Fin K × Ω) => fields g p.2 p.1 := by
  have m : Measurable fun q : (E × Ω) × Fin K => g q.2 q.1.2 q.1.1 := measurable_from_prod_countable_left fun k => mg k
  have r : Measurable fun p : E × (Fin K × Ω) => ((p.1, p.2.2), p.2.1) := by fun_prop
  exact m.comp r

/-- **The trajectories are paired** by the reversal of the velocity and `ι`. -/
theorem paired (hT : T.reverse = T) (mL : Measurable L) (mg : ∀ k, Measurable fun p : E × Ω => g k p.2 p.1)
    (hι : ∀ ω, ι (ι ω) = ω) (hΞ : MeasurePreserving ι Ξ Ξ) (hg : ∀ k ω, g k (ι ω) = g (Fin.rev k) ω) :
    Paired (rho L) Ξ (traj T g) Sampler.flip ι (err L T g) := by
  have mf := fields_meas mg
  have mi : Measurable fun p : Phase E × Ω => (p.1, inputs K p.2) :=
    measurable_fst.prodMk (measurable_pi_iff.mpr fun k => measurable_const.prodMk measurable_snd)
  have m1 := (measurable_moves mf T K).1.comp mi
  have m2 := (measurable_moves mf T K).2.comp mi
  exact
  { measΨ := m1
    measW := ((mL.comp (measurable_fst.comp m1)).sub (mL.comp (measurable_fst.comp measurable_fst))).add (m2.const_mul _)
    flip := flip_flip
    flipρ := flip_rho
    ι_invol := hι
    ιΞ := hΞ
    pair := fun ω z => by
      rw [traj, (reversed hT hg ω _).1]
      exact run_reverse (fields g) _ z
    odd := fun ω z => by
      have r := run_reverse (fields g) (moves T (inputs K ω)) z
      have t := tot_reverse (fields g) (moves T (inputs K ω)) z
      rw [err, err, traj, energy, energy, (reversed hT hg ω _).1, (reversed hT hg ω _).2, r, t]
      simp only [Sampler.flip]
      ring
    cov := fun ω f hf => lintegral_energy mf mL _ hf }

variable [IsProbabilityMeasure (rho L)] [IsProbabilityMeasure Ξ]

/-- **Exactness for general random inputs.** There is a Markov kernel that draws `ω` from `Ξ`, moves the state `z` to the end of the trajectory with the probability
`min {1, e^{-W}}` and reverses the velocity of `z` otherwise. It leaves `ρ` invariant, and the mean of `e^{-W}` is one if `z` has the distribution `ρ`. -/
theorem test_exact (hT : T.reverse = T) (mL : Measurable L) (mg : ∀ k, Measurable fun p : E × Ω => g k p.2 p.1)
    (hι : ∀ ω, ι (ι ω) = ω) (hΞ : MeasurePreserving ι Ξ Ξ) (hg : ∀ k ω, g k (ι ω) = g (Fin.rev k) ω) :
    (∃ Q : Kernel (Phase E) (Phase E), IsMarkovKernel Q ∧
      (∀ (z : Phase E) (G : Phase E → ℝ≥0∞), Measurable G → ∫⁻ z', G z' ∂Q z =
        ∫⁻ ω, (min 1 (ENNReal.ofReal (exp (-err L T g ω z))) * G (traj T g ω z) +
          (1 - min 1 (ENNReal.ofReal (exp (-err L T g ω z)))) * G (Sampler.flip z)) ∂Ξ) ∧ Q.Invariant (rho L)) ∧
      ∫⁻ p, ENNReal.ofReal (exp (-err L T g p.2 p.1)) ∂(rho L).prod Ξ = 1 := by
  have h := paired hT mL mg hι hΞ hg
  exact ⟨⟨adjusted h, markov_adjusted h, fun z G hG => lintegral_draw _ _ _ hG z, invariant h⟩, lintegral_exp_neg h.flipSymmetric⟩

/-- **The ray tracer with general random inputs.** The steps of the paper have the arc `√D h` and turn the direction by the field divided by `D - 1`. The fields `g k ω`
are arbitrary up to measurability. -/
theorem ray_tracer (h : ℝ) (mL : Measurable L) (mg : ∀ k, Measurable fun p : E × Ω => g k p.2 p.1)
    (hι : ∀ ω, ι (ι ω) = ω) (hΞ : MeasurePreserving ι Ξ Ξ) (hg : ∀ k ω, g k (ι ω) = g (Fin.rev k) ω) :
    let T := DKD (√(Module.finrank ℝ E) * h)
    let f : Fin K → Ω → E → E := fun k ω x => (cod E : ℝ)⁻¹ • g k ω x
    (∃ Q : Kernel (Phase E) (Phase E), IsMarkovKernel Q ∧
      (∀ (z : Phase E) (G : Phase E → ℝ≥0∞), Measurable G → ∫⁻ z', G z' ∂Q z =
        ∫⁻ ω, (min 1 (ENNReal.ofReal (exp (-err L T f ω z))) * G (traj T f ω z) +
          (1 - min 1 (ENNReal.ofReal (exp (-err L T f ω z)))) * G (Sampler.flip z)) ∂Ξ) ∧ Q.Invariant (rho L)) ∧
      ∫⁻ p, ENNReal.ofReal (exp (-err L T f p.2 p.1)) ∂(rho L).prod Ξ = 1 := by
  intro T f
  exact test_exact rfl mL (fun k => (mg k).const_smul _) hι hΞ fun k ω => by funext x; simp only [f, hg]

end exactness

/-- **The conditions can hold** with one input that all steps share. Here `ω` is a standard normal number, `ι` changes its sign, and the two steps of a trajectory use
the exact score of the normal target with the errors `ω x` and `-ω x`. The errors of the two steps depend on each other, and their order is reversed by `ι`. -/
theorem shared_input {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] (h : ℝ) :
    let g : Fin 2 → ℝ → E → E := fun k ω x => -x + (if k = 0 then ω else -ω) • x
    ∃ Q : Kernel (Phase E) (Phase E), IsMarkovKernel Q ∧
      (∀ (z : Phase E) (G : Phase E → ℝ≥0∞), Measurable G → ∫⁻ z', G z' ∂Q z =
        ∫⁻ ω, (min 1 (ENNReal.ofReal (exp (-err L0 (DKD (√(Module.finrank ℝ E) * h)) (fun k ω x => (cod E : ℝ)⁻¹ • g k ω x) ω z))) *
            G (traj (DKD (√(Module.finrank ℝ E) * h)) (fun k ω x => (cod E : ℝ)⁻¹ • g k ω x) ω z) +
          (1 - min 1 (ENNReal.ofReal (exp (-err L0 (DKD (√(Module.finrank ℝ E) * h)) (fun k ω x => (cod E : ℝ)⁻¹ • g k ω x) ω z)))) *
            G (Sampler.flip z)) ∂gaussianReal 0 1) ∧ Q.Invariant (rho L0) := by
  intro g
  have : IsProbabilityMeasure (rho (L0 : E → ℝ)) := by rw [rho_L0]; infer_instance
  have mg : ∀ k, Measurable fun p : E × ℝ => g k p.2 p.1 := fun k => by
    by_cases hk : k = 0
    · simp only [g, hk, ite_true]; fun_prop
    · simp only [g, hk, ite_false]; fun_prop
  have hΞ : MeasurePreserving (fun ω : ℝ => -ω) (gaussianReal 0 1) (gaussianReal 0 1) := ⟨measurable_neg, by rw [gaussianReal_map_neg]; simp⟩
  have hg : ∀ k ω, g k (-ω) = g (Fin.rev k) ω := by
    refine Fin.forall_fin_two.mpr ⟨fun ω => ?_, fun ω => ?_⟩
    · have r : Fin.rev (0 : Fin 2) = 1 := rfl
      funext x; simp [g, r]
    · have r : Fin.rev (1 : Fin 2) = 0 := rfl
      funext x; simp [g, r]
  exact (ray_tracer h measurable_L0 mg neg_neg hΞ hg).1

end RTS.ReversedInputs
