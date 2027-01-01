import RTS.Optimality.StrongBatchNoise.StrongNoiseStepExpansion
import RTS.Accuracy.GrowingNoise.ScoresToConditions
import RTS.Accuracy.BiasSize.AlgorithmNoiseField

/-!
# The mean of the third-order term (paper: `thm:strong-general`)

For a batch of two halves of `N` independent draws from the errors `ξ i` with the weights `w i`, the mean of the third-order term
`StrnExpand.T3` over `π ⊗ N(0, I)` is `- c³ / (3 B²)` times the mean of `∑ i, w i (ξ i · ∇_v)³ φ`, with `B = 2 N`. The third moment of the
batch mean contributes `1 / 6`, and its correlation with the estimated covariance contributes `- 1 / 2`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.StrnThird

open StepExpansion StepSplitting ChainGenerator ChainBounds BiasFormula MinibatchTheorem KineticRefresh ExplGrad ExplNoise ExplThird
  ExplAlgo BatchVar GrowData CurveTaylor BiasTerm StrnStep
open StrnExpand (T3)
open CutSharp (BD Rb pp)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] {w : ι → ℝ} {ξ : ι → E → E} {s : E → E}

/-- The third derivative `∑ i, w i (ξ i · ∇_v)³ φ` in the velocity along the errors. -/
noncomputable def cub (w : ι → ℝ) (ξ : ι → E → E) (φ : E × E → ℝ) (z : E × E) : ℝ :=
  ∑ i, w i * along (nf ξ i) (along (nf ξ i) (along (nf ξ i) φ)) z

variable {V : E × E → ℝ} {Γ : Set E} {φ : E × E → ℝ}

omit [FiniteDimensional ℝ E] in
/-- A bounded smooth field with bounded derivatives, as a field for the velocity. -/
theorem SC_nf (V0 : ∀ z, 0 ≤ V z) (hξ : ∀ i, BD (ξ i)) (i : ι) : SC V (nf ξ i) := by
  choose C hC using (hξ i).2
  refine SC.up V0 (SC_pos V0 (hξ i).1 ((Slow.const V0 (C 0)).mono fun z => ?_) (M := C) fun k _ x => hC k x)
  have := hC 0 z.1
  rw [norm_iteratedFDeriv_zero] at this
  rw [abs_of_nonneg (norm_nonneg _)]
  exact this.trans (le_abs_self _)

theorem SC_cub (V0 : ∀ z, 0 ≤ V z) (hξ : ∀ i, BD (ξ i)) (h : SC V φ) : SC V (cub w ξ φ) :=
  SC.sum _ V0 fun i _ => (((h.along (SC_nf V0 hξ i)).along (SC_nf V0 hξ i)).along (SC_nf V0 hξ i)).smul (w i)

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))]
  {ν : Measure ((J → ι) × (J → ι))} [IsProbabilityMeasure ν] {Kh : ℝ → (J → ι) × (J → ι) → E → E →L[ℝ] E} {h₀ R c Cq : ℝ}

/-- **The mean over the velocity** at a fixed position. -/
theorem fiber (Q : Quad V Cq) (H : Noise V Γ s (nB (J := J) ξ) (SB ξ) ν Kh h₀ R) (hξ : ∀ i, BD (ξ i)) (w1 : ∑ i, w i = 1)
    (m0 : ∀ x, ∑ i, w i • ξ i x = 0) (hN : 2 ≤ Fintype.card J) (hν : ∀ b, ν.real {b} = pp (pr w) b) (h : SC V φ) (x : E) :
    ∫ v, T3 s (nB (J := J) ξ) (SB ξ) ν c φ (x, v) ∂stdGaussian E =
      -(c ^ 3 / (3 * (2 * Fintype.card J) ^ 2)) * ∫ v, cub w ξ φ (x, v) ∂stdGaussian E := by
  have V0 := Q.nonneg
  have N0 : (Fintype.card J : ℝ) ≠ 0 := by have : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hN
                                           linarith
  have m : ∀ v, mv (x, 0) 0 1 v = (x, v) := fun v => by simp [mv]
  have fi : ∀ {g : E × E → ℝ}, SC V g → Integrable (fun v => g (x, v)) (stdGaussian E) := fun {g} hg => by
    have := Um_int Q hg.1.continuous hg.slow' (x, 0) le_rfl zero_le_one zero_le_one le_rfl
    simpa only [m] using this
  let ψ : ι → E × E → ℝ := fun i => dir (0, ξ i x) φ
  have sψ : ∀ i, SC V (ψ i) := fun i => SC_dir V0 _ h
  have sn : ∀ i, SC V (nf ξ i) := fun i => SC_nf V0 hξ i
  have f1 : ∀ i v, along (nf ξ i) φ (x, v) = ψ i (x, v) := fun i v => rfl
  have f2 : ∀ i v, along (nf ξ i) (along (nf ξ i) φ) (x, v) = dir (0, ξ i x) (ψ i) (x, v) := fun i v =>
    fiber_deriv (h.along (sn i)).1 (sψ i).1 (f1 i) v (ξ i x)
  have f3 : ∀ i v, along (nf ξ i) (along (nf ξ i) (along (nf ξ i) φ)) (x, v) = dir (0, ξ i x) (dir (0, ξ i x) (ψ i)) (x, v) :=
    fun i v => fiber_deriv ((h.along (sn i)).along (sn i)).1 (SC_dir V0 _ (sψ i)).1 (f2 i) v (ξ i x)
  have k2 := fun i => two_ibp (.of_quad Q) (sψ i) x (ξ i x)
  -- the right-hand side after two integrations by parts
  have R1 : ∫ v, cub w ξ φ (x, v) ∂stdGaussian E = ∫ v, ∑ i, w i * ((⟪ξ i x, v⟫ ^ 2 - ‖ξ i x‖ ^ 2) * ψ i (x, v)) ∂stdGaussian E := by
    simp only [cub, f3]
    rw [integral_finsetSum _ fun i _ => (k2 i).2.1.const_mul _, integral_finsetSum _ fun i _ => (k2 i).1.const_mul _]
    exact sum_congr rfl fun i _ => by rw [integral_const_mul, integral_const_mul, (k2 i).2.2]
  -- the part from the force
  obtain ⟨F, hF⟩ : ∃ F : E → ℝ, F = fun v => ∑ b, ν.real {b} * (1 / 4 * fderiv ℝ φ (x, v) (0, SB (J := J) ξ b x (s x))) := ⟨_, rfl⟩
  have iF : Integrable F (stdGaussian E) := by
    rw [hF]
    exact integrable_finsetSum _ fun b _ => ((fi (SC_dir V0 (0, SB (J := J) ξ b x (s x)) h)).const_mul _).const_mul _
  have iX := fi (SC_inner V0 (SC_gv V0 h) (SC_X (.of_quad Q) H.alg))
  have pt : ∀ v, ⟪gv φ (x, v), X s (nB (J := J) ξ) (SB ξ) ν (x, v)⟫ - F v =
      -(3 * (2 * Fintype.card J : ℝ) ^ 2)⁻¹ * ∑ i, w i * ((⟪ξ i x, v⟫ ^ 2 - ‖ξ i x‖ ^ 2) * ψ i (x, v)) := fun v => by
    obtain ⟨u, hu⟩ : ∃ u, u = gv φ (x, v) := ⟨_, rfl⟩
    have a := X_in (J := J) (s := s) (ν := ν) w1 m0 hN hν x v u
    have b : F v = ⟪(4 * (2 * Fintype.card J : ℝ))⁻¹ • Cv w (fun i => ξ i x) (s x), u⟫ := by
      have e := halves_mean (J := J) w1 (m0 x) hN (s x) u
      rw [hF]; simp only [hν]
      have : ∀ b : (J → ι) × (J → ι), fderiv ℝ φ (x, v) (0, SB (J := J) ξ b x (s x)) =
          ⟪((1 / 2 : ℝ) • (Rb (fun i => ξ i x) 1 b.1 + Rb (fun i => ξ i x) 1 b.2)) (s x), u⟫ := fun b => by
        rw [← gv_inner, ← hu, real_inner_comm]; rfl
      simp only [this]
      calc _ = 1 / 4 * ∑ b : (J → ι) × (J → ι), pp (pr w) b *
            ⟪((1 / 2 : ℝ) • (Rb (fun i => ξ i x) 1 b.1 + Rb (fun i => ξ i x) 1 b.2)) (s x), u⟫ := by
            rw [mul_sum]; exact sum_congr rfl fun b _ => by ring
        _ = _ := by rw [e, real_inner_smul_left]; field_simp
    have q : qf (Tk w (fun i => ξ i x) u) v = ∑ i, w i * ((⟪ξ i x, v⟫ ^ 2 - ‖ξ i x‖ ^ 2) * ψ i (x, v)) := by
      have p : ∀ i, ψ i (x, v) = ⟪ξ i x, u⟫ := fun i => by rw [hu, real_inner_comm, gv_inner]; rfl
      rw [qf_Tk]
      simp only [tri, p]
      rw [Finset.sum_comm, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← mul_sum, ← sum_mul, ← normsq_sum]; ring
    rw [real_inner_comm, ← hu, b]
    have a' : ⟪X s (nB (J := J) ξ) (SB ξ) ν (x, v), u⟫ = _ := a
    rw [a', qf_smul, q]; ring
  have L1 : ∀ v, T3 s (nB (J := J) ξ) (SB ξ) ν c φ (x, v) = c ^ 3 * (noiseTerm s (nB (J := J) ξ) (SB ξ) ν φ (x, v) - F v) := fun v => by
    rw [T3_eq V0 H h, hF]
  simp only [L1]
  rw [integral_const_mul, integral_sub (fi (SC_noiseTerm (.of_quad Q) H.alg h)) iF, noise_fiber (.of_quad Q) H.alg h, ← integral_sub iX iF, R1]
  simp only [pt]
  rw [integral_const_mul]; ring

/-- **The mean of the third-order term.** -/
theorem third_mean {pr' : Measure E} (Q : Quad V Cq) (P : Prd V Γ s pr') (H : Noise V Γ s (nB (J := J) ξ) (SB ξ) ν Kh h₀ R)
    (hξ : ∀ i, BD (ξ i)) (w1 : ∑ i, w i = 1) (m0 : ∀ x, ∑ i, w i • ξ i x = 0) (hN : 2 ≤ Fintype.card J)
    (hν : ∀ b, ν.real {b} = pp (pr w) b) (h : SC V φ) (hT : SC V (T3 s (nB (J := J) ξ) (SB ξ) ν c φ)) :
    ∫ z, T3 s (nB (J := J) ξ) (SB ξ) ν c φ z ∂pr'.prod (stdGaussian E) =
      -(c ^ 3 / (3 * (2 * Fintype.card J) ^ 2)) * ∫ z, cub w ξ φ z ∂pr'.prod (stdGaussian E) := by
  have := P.prob
  rw [integral_prod _ (P.int _ hT), integral_prod _ (P.int _ (SC_cub Q.nonneg hξ h)), ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun x => fiber Q H hξ w1 m0 hN hν h x)

end RTS.StrnThird
