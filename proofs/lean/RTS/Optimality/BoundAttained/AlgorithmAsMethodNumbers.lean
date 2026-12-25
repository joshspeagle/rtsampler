import RTS.Optimality.BoundAttained.NearTargetsDefs
import RTS.Accuracy.ErrorOfAverages.AlgorithmAsChain

/-!
# The random numbers of the algorithm with normal errors (paper: `thm:optimal`)

Algorithm 2 asks for one score of a single datum at a time (`LamMeth`). The questions of step `i` have the numbers `pos i l`, where `l` runs through the
data `J ⊕ J` of the batch, one `J` for each half. `steps` collects the errors of these answers and the refresh noise in the random numbers of step `i`.
* `steps_law`: the random numbers of different steps are independent, and each step has the law `noise J E`.
* `runG_of_law`: every space with a start and such a sequence carries a run `RunG` of the algorithm.
* `all_law`: this holds for the probability space of a method that starts from a state and the refresh noise.
-/

open MeasureTheory Measure ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.LamMethRun

open LamDefs CoordPath TavgRun
open CostSequential (draws)

universe u v

/-- Two independent sequences of independent draws are one sequence of independent pairs. -/
theorem zip_law {ι X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : ((infinitePi fun _ : ι => μ).prod (infinitePi fun _ : ι => ν)).map (fun p i => (p.1 i, p.2 i)) =
      infinitePi fun _ : ι => μ.prod ν := by
  refine eq_infinitePi_generateFrom (C := fun _ => Set.image2 (· ×ˢ ·) {s : Set X | MeasurableSet s} {s : Set Y | MeasurableSet s})
    (fun _ => generateFrom_prod) (fun _ => isPiSystem_prod) fun s t ht => ?_
  choose! a ha b hb e using ht
  have h1 : Set.pi s t = Set.pi s fun i => a i ×ˢ b i := by grind
  have h2 : (fun (p : (ι → X) × (ι → Y)) i => (p.1 i, p.2 i)) ⁻¹' (Set.pi s fun i => a i ×ˢ b i) = Set.pi s a ×ˢ Set.pi s b := by grind
  rw [map_apply (by fun_prop), h1, h2, prod_prod, infinitePi_pi _ ha, infinitePi_pi _ hb, ← Finset.prod_mul_distrib]
  · refine Finset.prod_congr rfl fun i hi => ?_
    rw [← e i hi, ← prod_prod]
  · refine .pi s.countable_toSet fun i hi => ?_
    rw [← e i hi]
    exact (ha i hi).prod (hb i hi)

variable {J : Type v} [Fintype J]

/-- The number of the question for the datum `l` of the batch of step `i`. The data of a batch are numbered by `J ⊕ J`, one `J` for each half. -/
noncomputable def pos (i : ℕ) (l : J ⊕ J) : ℕ := i * Fintype.card (J ⊕ J) + Fintype.equivFin (J ⊕ J) l

theorem pos_ge (i : ℕ) (l : J ⊕ J) : i * Fintype.card (J ⊕ J) ≤ pos i l := Nat.le_add_right _ _

theorem pos_lt (i : ℕ) (l : J ⊕ J) : pos i l < (i + 1) * Fintype.card (J ⊕ J) := by
  have h := (Fintype.equivFin (J ⊕ J) l).isLt
  rw [pos, Nat.add_mul, Nat.one_mul]; omega

theorem pos_div (i : ℕ) (l : J ⊕ J) : pos i l / Fintype.card (J ⊕ J) = i := by
  have h := (Fintype.equivFin (J ⊕ J) l).isLt
  rw [pos, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt h, Nat.zero_add]

theorem pos_inj : Function.Injective fun q : ℕ × (J ⊕ J) => pos q.1 q.2 := by
  rintro ⟨i, l⟩ ⟨i', l'⟩ h
  have h : pos i l = pos i' l' := h
  have e : i = i' := by rw [← pos_div i l, ← pos_div i' l', h]
  subst e
  have k : (Fintype.equivFin (J ⊕ J) l : ℕ) = Fintype.equivFin (J ⊕ J) l' := Nat.add_left_cancel h
  rw [(Fintype.equivFin (J ⊕ J)).injective (Fin.ext k)]

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The random numbers of step `i`: the errors of the two halves of the batch are the draws `w` in the answers, and the refresh noise is `ζ i`. -/
noncomputable def steps (ζ w : ℕ → E) (i : ℕ) : ((J → E) × (J → E)) × E :=
  ((fun j => w (pos i (.inl j)), fun j => w (pos i (.inr j))), ζ i)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem steps_meas : Measurable fun q : (ℕ → E) × (ℕ → E) => steps (J := J) q.1 q.2 := by
  unfold steps; fun_prop

/-- **The random numbers of different steps are independent**, and each step has the law `noise J E`. -/
theorem steps_law : ((draws (stdGaussian E)).prod (draws (stdGaussian E))).map (fun q => steps (J := J) q.1 q.2) = seqL (noise J E) := by
  let sp : (J ⊕ J → E) → (J → E) × (J → E) := fun x => (fun j => x (.inl j), fun j => x (.inr j))
  have ms : Measurable sp := by fun_prop
  have hs : (infinitePi fun _ : J ⊕ J => stdGaussian E).map sp =
      (Measure.pi fun _ : J => stdGaussian E).prod (Measure.pi fun _ : J => stdGaussian E) := by
    rw [infinitePi_eq_pi]
    exact (measurePreserving_sumPiEquivProdPi (X := fun _ : J ⊕ J => E) fun _ => stdGaussian E).map_eq
  have e1 : (draws (stdGaussian E)).map (fun w (i : ℕ) (l : J ⊕ J) => w (pos i l)) =
      infinitePi fun _ : ℕ => infinitePi fun _ : J ⊕ J => stdGaussian E := by
    rw [← infinitePi_map_curry (fun (_ : ℕ) (_ : J ⊕ J) => stdGaussian E),
      ← map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => stdGaussian E) (pos_inj (J := J)), map_map (by fun_prop) (by fun_prop)]
    rfl
  have e2 : (draws (stdGaussian E)).map (fun w (i : ℕ) => sp fun l => w (pos i l)) =
      infinitePi fun _ : ℕ => (Measure.pi fun _ : J => stdGaussian E).prod (Measure.pi fun _ : J => stdGaussian E) := by
    have h := infinitePi_map_pi (μ := fun _ : ℕ => infinitePi fun _ : J ⊕ J => stdGaussian E) (f := fun _ => sp) fun _ => ms
    rw [hs, ← e1, map_map (by fun_prop) (by fun_prop)] at h
    exact h
  have h := zip_law (ι := ℕ) ((Measure.pi fun _ : J => stdGaussian E).prod (Measure.pi fun _ : J => stdGaussian E)) (stdGaussian E)
  have k := map_prod_map (draws (stdGaussian E)) (draws (stdGaussian E)) (f := fun w (i : ℕ) => sp fun l => w (pos i l)) (g := id)
    (by fun_prop) measurable_id
  rw [Measure.map_id, e2] at k
  have k' : (infinitePi fun _ : ℕ => (Measure.pi fun _ : J => stdGaussian E).prod (Measure.pi fun _ : J => stdGaussian E)).prod
      (infinitePi fun _ : ℕ => stdGaussian E) = _ := k
  rw [k', map_map (by fun_prop) (by fun_prop), ← prod_swap (μ := draws (stdGaussian E)) (ν := draws (stdGaussian E)),
    map_map (by fun_prop) (by fun_prop)] at h
  exact h

/-! ### Runs on other spaces -/

section space

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {Q : Measure Ω} {p₀ : Measure (E × E)} [IsProbabilityMeasure p₀]
  {Φ : Ω → (E × E) × (ℕ → ((J → E) × (J → E)) × E)}

/-- The past of step `k`: the start and the random numbers of the first `k` steps. -/
def pull (mΦ : Measurable Φ) : Filtration ℕ m0 where
  seq k := MeasurableSpace.comap Φ (pastF (E × E) (((J → E) × (J → E)) × E) k)
  mono' _ _ h := MeasurableSpace.comap_mono ((pastF _ _).mono h)
  le' k := (MeasurableSpace.comap_mono ((pastF _ _).le k)).trans mΦ.comap_le

/-- **Every space with a start and a sequence of independent random numbers carries a run** of the algorithm with normal errors. The states are given by the
recursion `gmove`. -/
theorem runG_of_law (mΦ : Measurable Φ) (hΦ : Q.map Φ = p₀.prod (seqL (noise J E))) (h γ κ σ : ℝ) (s p : E → E) (A : E → E →L[ℝ] E) (t : ℝ) :
    RunG Q (pull mΦ) h γ κ σ s p A t p₀ (fun k o => (Φ o).2 k) fun k o => run (fun q => gmove h γ κ σ s p A t q.1 q.2) (Φ o).1 (Φ o).2 k where
  start_meas := (past_start (X := E × E) (O := ((J → E) × (J → E)) × E)).comp (comap_measurable Φ)
  start := by
    have e : Q.map (fun o => (Φ o).1) = (Q.map Φ).map Prod.fst := by rw [map_map measurable_fst mΦ]; rfl
    change Q.map (fun o => (Φ o).1) = p₀
    rw [e, hΦ, map_fst_prod, measure_univ, one_smul]
  meas k := (past_adapted (X := E × E) (O := ((J → E) × (J → E)) × E) k).comp (comap_measurable Φ)
  law k := by
    have e : Q.map (fun o => (Φ o).2 k) = (Q.map Φ).map fun q => q.2 k := by rw [map_map (by fun_prop) mΦ]; rfl
    rw [e, hΦ, past_noise]
  fresh k := by
    have i := (Indep_iff _ _ _).mp (past_indep (N := noise J E) p₀ k)
    refine (Indep_iff _ _ _).mpr ?_
    rintro _ _ ⟨B, hB, rfl⟩ ⟨F, hF, rfl⟩
    have mB : MeasurableSet ((fun q : (E × E) × (ℕ → ((J → E) × (J → E)) × E) => q.2 k) ⁻¹' B) := (by fun_prop : Measurable _) hB
    have mF := (pastF (E × E) (((J → E) × (J → E)) × E)).le k F hF
    have h := i _ _ ⟨B, hB, rfl⟩ hF
    rw [← hΦ, map_apply mΦ (mB.inter mF), map_apply mΦ mB, map_apply mΦ mF] at h
    exact h
  step _ _ := rfl

end space

/-- The start and the random numbers of all steps have the law of the last theorem on the product of a law of starts, of the refresh noise, and of the
draws in the answers. -/
theorem all_law (p₀ : Measure (E × E)) [IsProbabilityMeasure p₀] :
    ((p₀.prod (draws (stdGaussian E))).prod (draws (stdGaussian E))).map (fun o => (o.1.1, steps (J := J) o.1.2 o.2)) =
      p₀.prod (seqL (noise J E)) := by
  have a := (measurePreserving_prodAssoc p₀ (draws (stdGaussian E)) (draws (stdGaussian E))).map_eq
  have b := map_prod_map p₀ ((draws (stdGaussian E)).prod (draws (stdGaussian E))) measurable_id (steps_meas (E := E) (J := J))
  rw [Measure.map_id, steps_law, ← a, map_map (measurable_id.prodMap steps_meas) (by fun_prop)] at b
  exact b.symm

theorem all_meas : Measurable fun o : ((E × E) × (ℕ → E)) × (ℕ → E) => (o.1.1, steps (J := J) o.1.2 o.2) := by
  unfold steps; fun_prop

end RTS.LamMethRun
