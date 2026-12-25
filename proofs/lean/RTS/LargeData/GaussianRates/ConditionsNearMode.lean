import RTS.LargeData.GaussianRates.NearGaussianExplicit

/-!
# Scores that satisfy the conditions only near the mode (paper: `prop:near-gauss`, `alg:directional`)

The conditions of `GsrRule.near_gauss` are global. If the scores of a target satisfy them only in a ball around the mode, one changes the scores outside the
ball. `agree` compares two random maps that coincide on a set: the law of one of them after `k` steps, started from a stationary law of the other, differs from
that law by at most `k` times the probability of leaving the set. `local_law` applies this to the algorithm. The probability that a midpoint lies outside the
ball of radius `R` is at most `C tr(H⁻¹) / R²` with the constant `C` that `near_gauss` gives for the midpoints.
-/

open Finset Real MeasureTheory Measure ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.GsrLocal

open ChainStep (mid)
open RandomStep RateAlgo RateEnergy NoiseLimit

section general
variable {Z Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω] {N : Measure Ω} [IsProbabilityMeasure N] {F F' : Z × Ω → Z} {μ : Measure Z} {G : Set Z}

/-- **Two random maps that coincide on a set.** Test functions with values between zero and one. -/
theorem agree (mF : Measurable F) (mF' : Measurable F') (mG : MeasurableSet G) (eq : ∀ z ∈ G, ∀ o, F (z, o) = F' (z, o)) (inv : rk N F' ∘ₘ μ = μ) (k : ℕ) :
    ∀ f : Z → ℝ≥0∞, Measurable f → (∀ z, f z ≤ 1) → ∫⁻ z, f z ∂((rk N F ^ k : Kernel Z Z) ∘ₘ μ) ≤ ∫⁻ z, f z ∂μ + k * μ Gᶜ := by
  have mk := rk_markov (ν := N) mF
  have mk' := rk_markov (ν := N) mF'
  induction k with
  | zero =>
    intro f _ _
    have z0 : (rk N F ^ 0 : Kernel Z Z) ∘ₘ μ = μ := by rw [pow_zero]; exact Measure.id_comp
    rw [z0, Nat.cast_zero, zero_mul, add_zero]
  | succ k ih =>
    intro f mf f1
    have e := GsrPair.pow_succ_comp (rk N F) k μ
    have mg : Measurable fun z => ∫⁻ y, f y ∂rk N F z := mf.lintegral_kernel
    have g1 : ∀ z, ∫⁻ y, f y ∂rk N F z ≤ 1 := fun z => (lintegral_mono f1).trans (by rw [lintegral_const, measure_univ, mul_one])
    have p : ∀ z, ∫⁻ y, f y ∂rk N F z ≤ ∫⁻ y, f y ∂rk N F' z + Gᶜ.indicator 1 z := fun z => by
      by_cases hz : z ∈ G
      · rw [lint_rk mF mf, lint_rk mF' mf, lintegral_congr fun o => by rw [eq z hz o]]
        exact le_self_add
      · rw [Set.indicator_of_mem (show z ∈ Gᶜ from hz)]
        exact (g1 z).trans le_add_self
    have st : ∫⁻ z, ∫⁻ y, f y ∂rk N F z ∂μ ≤ ∫⁻ z, f z ∂μ + μ Gᶜ := by
      calc _ ≤ ∫⁻ z, (∫⁻ y, f y ∂rk N F' z + Gᶜ.indicator 1 z) ∂μ := lintegral_mono p
        _ = ∫⁻ z, ∫⁻ y, f y ∂rk N F' z ∂μ + μ Gᶜ := by
            rw [lintegral_add_right _ (measurable_one.indicator mG.compl), lintegral_indicator_one mG.compl]
        _ = _ := by rw [← Measure.lintegral_bind (Kernel.aemeasurable _) mf.aemeasurable, inv]
    rw [e, Measure.lintegral_bind (Kernel.aemeasurable _) mf.aemeasurable]
    refine (ih _ mg g1).trans ((add_le_add_left st _).trans (le_of_eq ?_))
    push_cast; ring

/-- The same statement for the probability of an event. -/
theorem agree_set [IsProbabilityMeasure μ] (mF : Measurable F) (mF' : Measurable F') (mG : MeasurableSet G) (eq : ∀ z ∈ G, ∀ o, F (z, o) = F' (z, o))
    (inv : rk N F' ∘ₘ μ = μ) (k : ℕ) {S : Set Z} (mS : MeasurableSet S) : |((rk N F ^ k : Kernel Z Z) ∘ₘ μ).real S - μ.real S| ≤ k * μ.real Gᶜ := by
  have mk := rk_markov (ν := N) mF
  have mp : IsMarkovKernel (rk N F ^ k : Kernel Z Z) := by
    induction k with
    | zero => exact inferInstanceAs (IsMarkovKernel (Kernel.id : Kernel Z Z))
    | succ k ih => rw [pow_succ]; exact inferInstanceAs (IsMarkovKernel ((rk N F ^ k : Kernel Z Z) ∘ₖ rk N F))
  have up : ∀ {S : Set Z}, MeasurableSet S → ((rk N F ^ k : Kernel Z Z) ∘ₘ μ).real S ≤ μ.real S + k * μ.real Gᶜ := fun {S} mS => by
    have a := agree mF mF' mG eq inv k (S.indicator 1) (measurable_one.indicator mS) fun z => Set.indicator_le' (fun _ _ => le_rfl) (fun _ _ => zero_le_one) z
    rw [lintegral_indicator_one mS, lintegral_indicator_one mS] at a
    have b := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ S, ENNReal.mul_ne_top (ENNReal.natCast_ne_top k) (measure_ne_top μ _)⟩) a
    rwa [ENNReal.toReal_add (measure_ne_top μ S) (ENNReal.mul_ne_top (ENNReal.natCast_ne_top k) (measure_ne_top μ _)), ENNReal.toReal_mul,
      ENNReal.toReal_natCast] at b
  have a := up mS
  have b := up mS.compl
  rw [probReal_compl_eq_one_sub mS, probReal_compl_eq_one_sub mS] at b
  rw [abs_le]; constructor <;> linarith

end general

section algorithm
open BatchVar CutSharp RateBatch RateCut GsrStat RatePair

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] {w : ι → ℝ} {ξ ξ' : ι → E → E} {s s' : E → E} {m : E} {h γ : ℝ}

/-- One step of the algorithm uses the scores at the midpoint only. -/
theorem step_congr [MeasurableSpace E] (hN : 2 ≤ Fintype.card J) (z : E × E) (hs : s (mid h z) = s' (mid h z)) (hξ : ∀ i, ξ i (mid h z) = ξ' i (mid h z))
    (o : ((J → ι) × (J → ι)) × E) : step s ξ h γ (z, o) = step s' ξ' h γ (z, o) := by
  have e : (fun i => ξ i (mid h z)) = fun i => ξ' i (mid h z) := funext hξ
  have v : vk s (nb ξ) (Kb ξ h) h o.1 (mid h z) z.2 = vk s' (nb ξ') (Kb ξ' h) h o.1 (mid h z) z.2 := by
    simp only [vk, nb, Kb, Kx, hs, e]
  rw [step_eq hN, step_eq hN]
  simp only [Fs, v]

variable [MeasurableSpace E] [BorelSpace E]
variable [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))] {ν : Measure ((J → ι) × (J → ι))} [IsProbabilityMeasure ν]

/-- **Scores that agree with changed scores in a ball.** The law `μ` is stationary for the algorithm with the changed scores `s' + ξ'`, and `C` bounds its
midpoints, as in `GsrRule.near_gauss`. The algorithm with the original scores `s + ξ`, started from `μ`, has after `k` steps a law whose total variation
distance to `μ` is at most `k C tr(H⁻¹) / R²`. The trace is written with an orthonormal basis `b`, and `I` is the inverse of `H`. -/
theorem local_law (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hN : 2 ≤ Fintype.card J) (m0 : ∀ y, ∑ i, w i • ξ i y = 0) (m0' : ∀ y, ∑ i, w i • ξ' i y = 0)
    (cs : Continuous s) (cs' : Continuous s') (cξ : ∀ i, Continuous (ξ i)) (cξ' : ∀ i, Continuous (ξ' i)) {R : ℝ} (R0 : 0 < R)
    (hs : ∀ y, ‖y - m‖ < R → s y = s' y) (hξ : ∀ i y, ‖y - m‖ < R → ξ i y = ξ' i y) {μ : Measure (E × E)} (f2 : Fin2 m μ) (inv : Pa ν s' ξ' h γ ∘ₘ μ = μ)
    {C : ℝ} {I : E →L[ℝ] E} (mb : ∀ u, ∫ o, ⟪u, mid h o - m⟫ ^ 2 ∂μ ≤ C * ⟪u, I u⟫) (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E) (k : ℕ)
    {S : Set (E × E)} (mS : MeasurableSet S) :
    |((Pa ν s ξ h γ ^ k : Kernel (E × E) (E × E)) ∘ₘ μ).real S - μ.real S| ≤ k * (C * (∑ i, ⟪b i, I (b i)⟫) / R ^ 2) := by
  have pμ := f2.1
  have meas : ∀ {s : E → E} {ξ : ι → E → E}, Continuous s → (∀ i, Continuous (ξ i)) → (∀ y, ∑ i, w i • ξ i y = 0) →
      Measurable (step (J := J) s ξ h γ) := fun {s ξ} cs cξ m0 => by
    rw [step_eq hN]
    exact RateKernel.Fs_meas cs (fun b => ((av_cont cξ b.1).add (av_cont cξ b.2)).const_smul (1 / 2 : ℝ))
      fun b => Kx_cont (halves (J := J) w0 w1 m0 hN) (by norm_num) (fun a => Rb_cont cξ a) h b
  have cm : Continuous fun z : E × E => ‖mid h z - m‖ := by unfold mid; fun_prop
  have mG : MeasurableSet {z : E × E | ‖mid h z - m‖ < R} := (isOpen_lt cm continuous_const).measurableSet
  have a := agree_set (N := ν.prod (stdGaussian E)) (meas cs cξ m0) (meas cs' cξ' m0') mG (fun z hz o => step_congr hN z (hs _ hz) (fun i => hξ i _ hz) o) inv k mS
  refine a.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg k))
  -- the probability of leaving the ball
  have ly : ∀ u : E, MemLp (fun z : E × E => ⟪u, mid h z - m⟫) 2 μ := fun u => by simp only [lin_mid]; exact f2.2 _
  have i2 : ∀ i, Integrable (fun z : E × E => ⟪b i, mid h z - m⟫ ^ 2) μ := fun i => (ly (b i)).integrable_sq
  have q : ∀ z : E × E, ‖mid h z - m‖ ^ 2 = ∑ i, ⟪b i, mid h z - m⟫ ^ 2 := fun z => (b.sum_sq_inner_right _).symm
  have int : Integrable (fun z : E × E => ‖mid h z - m‖ ^ 2) μ := by simp only [q]; exact integrable_finsetSum _ fun i _ => i2 i
  have ch := mul_meas_ge_le_integral_of_nonneg (.of_forall fun z : E × E => sq_nonneg ‖mid h z - m‖) int (R ^ 2)
  have e : {z : E × E | ‖mid h z - m‖ < R}ᶜ = {z | R ^ 2 ≤ ‖mid h z - m‖ ^ 2} := by
    ext z
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_lt]
    exact (pow_le_pow_iff_left₀ R0.le (norm_nonneg _) two_ne_zero).symm
  rw [e, le_div_iff₀ (by positivity), mul_comm]
  refine ch.trans ?_
  simp only [q]
  rw [integral_finsetSum _ fun i _ => i2 i, mul_sum]
  exact sum_le_sum fun i _ => mb (b i)

end algorithm

end RTS.GsrLocal
