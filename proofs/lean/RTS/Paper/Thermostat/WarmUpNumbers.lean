import RTS.Paper.Thermostat.AutomaticStep
import RTS.LargeData.WarmUp.WarmUpFailure

/-!
# The numbers that Algorithm 2 measures on one batch (for `thm:s-automatic`, parts (iii) and (iv))

`meanExcess` is the number `r̂(h)` of one batch, `excessAlong` is its part in the direction of a unit vector, and `MomentRatio` says that the
second moment of a number is at most `χ` times the square of its mean. The errors may have any distribution, so the file shows that these
numbers and the mean largest eigenvalue `meanEigenvalue` depend measurably on the batch. `moment_draw` and `average_low` are about the average of
such a number over `R` independent batches.
-/

open MeasureTheory ProbabilityTheory Finset Real Filter Topology
open scoped RealInnerProductSpace
open RTS.WarmRule (ex ex2 mn pick)
open RTS.SafeStep (Looks)

namespace RTS.Paper.Thermostat

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {J ι : Type*} [Fintype J] {H Hinv : E →L[ℝ] E} {ζ : ι → E} {γ h hp χ : ℝ}

/-! ### The numbers of one batch -/

/-- The number `r̂(h) = ½ (max {λ₁ - 3/2, 0} + max {λ₂ - 3/2, 0})` of the batch `b`, at the step `h`. -/
noncomputable def meanExcess (h : ℝ) (ζ : ι → E) (b : (J → ι) × (J → ι)) : ℝ :=
  (excess h (fun j => ζ (b.1 j)) + excess h fun j => ζ (b.2 j)) / 2

/-- The number `½ ∑ₐ w · (X_a - X̂_a) w` of the batch `b`, at the step `h`. -/
noncomputable def excessAlong (h : ℝ) (ζ : ι → E) (w : E) (b : (J → ι) × (J → ι)) : ℝ :=
  (⟪(halfCov h (fun j => ζ (b.1 j)) - cut (halfCov h fun j => ζ (b.1 j))) w, w⟫ +
    ⟪(halfCov h (fun j => ζ (b.2 j)) - cut (halfCov h fun j => ζ (b.2 j))) w, w⟫) / 2

/-- **The moment ratio of `Y` is at most `χ`**: the second moment is finite, and `E Y² ≤ χ (E Y)²`. -/
def MomentRatio {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω → ℝ) (χ : ℝ) : Prop :=
  MemLp Y 2 P ∧ ∫ ω, Y ω ^ 2 ∂P ≤ χ * (∫ ω, Y ω ∂P) ^ 2

theorem excess_half (h : ℝ) (β : J → ι) : excess h (fun j => ζ (β j)) = ex h (halfEigenvalue ζ β) := by
  rw [excess, halfCov_scale h, largestEigenvalue_smul (halfCov_sym 1 _) (halfCov_nonneg 1 _) (sq_nonneg h)]; rfl

theorem meanExcess_eq (h : ℝ) (b : (J → ι) × (J → ι)) : meanExcess h ζ b = ex2 (halfEigenvalue ζ) h b := by
  rw [meanExcess, excess_half, excess_half]; rfl

theorem halfCov_cont (h : ℝ) : Continuous fun g : J → E => halfCov h g := by
  have hm : Continuous fun g : J → E => halfMean g := by unfold halfMean; fun_prop
  have k : Continuous fun g : J → E => ∑ j, outer (g j - halfMean g) := continuous_finsetSum _ fun j _ =>
    continuous_outer.comp ((continuous_apply j).sub hm)
  exact k.const_smul (2 * h ^ 2 / (2 * Fintype.card J * (2 * Fintype.card J - 2)) : ℝ)

/-- The largest eigenvalue is a continuous function of a symmetric matrix. -/
theorem largestEigenvalue_cont {S : Type*} [TopologicalSpace S] {A : S → E →L[ℝ] E} (hA : Continuous A)
    (sA : ∀ a x y, ⟪A a x, y⟫ = ⟪x, A a y⟫) : Continuous fun a => largestEigenvalue (A a) := by
  refine continuous_iff_continuousAt.mpr fun a => ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have t := tendsto_iff_norm_sub_tendsto_zero.mp (hA.tendsto a)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun b => ?_) t
  rw [Real.norm_eq_abs, abs_le]
  have k1 := largestEigenvalue_lip (sA a) (sA b)
  have k2 := largestEigenvalue_lip (sA b) (sA a)
  rw [norm_sub_rev] at k1
  constructor <;> linarith

variable [MeasurableSpace ι] [MeasurableSpace E] [BorelSpace E]

theorem draws_measurable (mζ : Measurable ζ) :
    Measurable (fun b : (J → ι) × (J → ι) => fun j => ζ (b.1 j)) ∧ Measurable fun b : (J → ι) × (J → ι) => fun j => ζ (b.2 j) := by
  constructor <;> fun_prop

theorem meanEigenvalue_measurable (mζ : Measurable ζ) (h : ℝ) : Measurable (meanEigenvalue (J := J) h ζ) := by
  have c1 : Continuous fun q : (J → E) × (J → E) => halfCov h q.1 := (halfCov_cont h).comp continuous_fst
  have c2 : Continuous fun q : (J → E) × (J → E) => halfCov h q.2 := (halfCov_cont h).comp continuous_snd
  have c3 : Continuous fun q : (J → E) × (J → E) => (1 / 2 : ℝ) • (halfCov h q.1 + halfCov h q.2) := (c1.add c2).const_smul (1 / 2 : ℝ)
  have c : Continuous fun q : (J → E) × (J → E) => largestEigenvalue ((1 / 2 : ℝ) • (halfCov h q.1 + halfCov h q.2)) := by
    refine largestEigenvalue_cont c3 fun q x y => ?_
    change ⟪(1 / 2 : ℝ) • (halfCov h q.1 x + halfCov h q.2 x), y⟫ = ⟪x, (1 / 2 : ℝ) • (halfCov h q.1 y + halfCov h q.2 y)⟫
    rw [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right, halfCov_sym, halfCov_sym]
  obtain ⟨m1, m2⟩ := draws_measurable (J := J) mζ
  obtain ⟨f, hf⟩ : ∃ f : (J → E) × (J → E) → ℝ, f = fun q => largestEigenvalue ((1 / 2 : ℝ) • (halfCov h q.1 + halfCov h q.2)) := ⟨_, rfl⟩
  have e : meanEigenvalue (J := J) h ζ = fun b => f (fun j => ζ (b.1 j), fun j => ζ (b.2 j)) := funext fun b => by rw [hf, meanEigenvalue]
  rw [← hf] at c
  rw [e]
  exact c.measurable.comp (m1.prodMk m2)

theorem meanExcess_measurable (mζ : Measurable ζ) (h : ℝ) : Measurable (meanExcess (J := J) h ζ) := by
  have c : Continuous fun g : J → E => excess h g := ((largestEigenvalue_cont (halfCov_cont h) (halfCov_sym h)).sub continuous_const).max
    continuous_const
  obtain ⟨m1, m2⟩ := draws_measurable (J := J) mζ
  exact ((c.measurable.comp m1).add (c.measurable.comp m2)).div_const 2

theorem excessAlong_measurable (mζ : Measurable ζ) (h : ℝ) (w : E) : Measurable (excessAlong (J := J) h ζ w) := by
  have c : Continuous fun g : J → E => ⟪(halfCov h g - cut (halfCov h g)) w, w⟫ :=
    (((halfCov_cont h).sub (cut_halfCov_cont h)).clm_apply continuous_const).inner continuous_const
  obtain ⟨m1, m2⟩ := draws_measurable (J := J) mζ
  exact ((c.measurable.comp m1).add (c.measurable.comp m2)).div_const 2

/-! ### Independent batches -/

section batches

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q] {Y : Ω → ℝ} {R : ℕ}

theorem moment_draw (mY : Measurable Y) (l2 : MemLp Y 2 Q) : iIndepFun (fun (r : Fin R) (b : Fin R → Ω) => Y (b r)) (Measure.pi fun _ => Q) ∧
    ∀ r : Fin R, MemLp (fun b : Fin R → Ω => Y (b r)) 2 (Measure.pi fun _ => Q) ∧
      ∫ b : Fin R → Ω, Y (b r) ∂(Measure.pi fun _ => Q) = ∫ c, Y c ∂Q ∧
      ∫ b : Fin R → Ω, Y (b r) ^ 2 ∂(Measure.pi fun _ => Q) = ∫ c, Y c ^ 2 ∂Q :=
  ⟨iIndepFun_pi (X := fun _ : Fin R => Y) fun _ => mY.aemeasurable, fun r =>
    ⟨l2.comp_measurePreserving (measurePreserving_eval (fun _ : Fin R => Q) r),
      integral_comp_eval (μ := fun _ : Fin R => Q) (i := r) mY.aestronglyMeasurable,
      integral_comp_eval (μ := fun _ : Fin R => Q) (i := r) (f := fun c => Y c ^ 2) (mY.pow_const 2).aestronglyMeasurable⟩⟩

/-- The average over `R` independent batches is at most three quarters of the mean with a probability of at most `exp (-R / (32 χ - 29))`. -/
theorem average_low (mY : Measurable Y) (Y0 : ∀ c, 0 ≤ Y c) (ratio : MomentRatio Q Y χ) (pos : 0 < ∫ c, Y c ∂Q) (χ1 : 1 < χ) (R : ℕ) :
    (Measure.pi fun _ : Fin R => Q).real {b | ∑ r, Y (b r) ≤ R * (3 / 4 * ∫ c, Y c ∂Q)} ≤ exp (-(R / (32 * χ - 29))) := by
  obtain ⟨ind, k⟩ := moment_draw (R := R) mY ratio.1
  have m : ∀ r : Fin R, Measurable fun b : Fin R → Ω => Y (b r) := fun r => by fun_prop
  have s2 : ∀ r : Fin R, ∫ b : Fin R → Ω, Y (b r) ^ 2 ∂(Measure.pi fun _ => Q) ≤ χ * (∫ c, Y c ∂Q) ^ 2 := fun r => by
    rw [(k r).2.2]; exact ratio.2
  have t := WarmTail.lower_tail (R := R) (X := fun r b => Y (b r)) (P := Measure.pi fun _ : Fin R => Q) (t := 1 / 4) (κ := χ)
    ind m (fun r b => Y0 _) (fun r => (k r).1) pos χ1 (by norm_num) (fun r => (k r).2.1) s2
  rw [show (1 - 1 / 4 : ℝ) = 3 / 4 by norm_num] at t
  exact t.trans (WarmUp.num_batches χ1 R)

end batches

end RTS.Paper.Thermostat
