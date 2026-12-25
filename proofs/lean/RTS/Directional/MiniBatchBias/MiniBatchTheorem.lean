import RTS.Directional.MiniBatchStep.MiniBatchStationaryLaw
import RTS.Directional.MiniBatchBias.TargetIntegrationByParts

/-!
# The mini-batch bias (paper: `thm:minibatch`)

The chain with half a drift, the kick with a random batch, half a drift and a full refresh has, for every
small step, a stationary law that is unique up to the translations of the target. Its position averages
differ from those of the target by `h² b_f + O(h³)`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.MinibatchTheorem

open StepLyap ChainLyap ChainStep StepSplitting SplitStep KineticRefresh StepExpansion StepBias ChainDecay ChainBounds
  ChainPoisson ChainGenerator Schedules StationaryLaw TargetLaw BiasFormula MinibatchBias DerivNorm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The target `e^{-U}` with score `s` over a base measure `m`, with an energy that decreases along the flow. -/
structure Space (Γ : Set E) (r : E → E) (m : Measure E) (U : E → ℝ) (s g : E → E) (W : E → ℝ) (S : ℕ → ℝ)
    (γ a κ K L C : ℝ) : Prop where
  conf : Conf s g W γ a κ K L C
  force : Force s S
  ps : InvF Γ s
  pV : Inv Γ (Vq a W)
  recur : Rec Γ (Vq a W)
  red : Red Γ r
  base : Base Γ m
  smooth : ContDiff ℝ ∞ U
  grad : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫
  pU : ∀ g ∈ Γ, ∀ x, U (x + g) = U x
  iU : Integrable (fun x => exp (-U x)) m
  iV : ∃ θ, 0 < θ ∧ Integrable (fun z => exp (θ * Vq a W z)) ((m.tilted fun x => -U x).prod (stdGaussian E))

/-- The batch noise `n`, its estimated covariance `Sh`, and the damping `Kh`. -/
structure Batch {β : Type*} [Fintype β] [MeasurableSpace β] (Γ : Set E) (n : β → E → E)
    (Sh : β → E → E →L[ℝ] E) (ν : Measure β) (Kh : ℝ → β → E → E →L[ℝ] E) (M : ℕ → ℝ) (h₀ R : ℝ) : Prop where
  h0 : 0 < h₀
  R0 : 0 ≤ R
  sn : ∀ b, ContDiff ℝ ∞ (n b)
  sS : ∀ b, ContDiff ℝ ∞ (Sh b)
  dn : ∀ b k x, ‖iteratedFDeriv ℝ k (n b) x‖ ≤ M k
  dS : ∀ b k x, ‖iteratedFDeriv ℝ k (Sh b) x‖ ≤ M k
  pn : ∀ b, ∀ g ∈ Γ, ∀ x, n b (x + g) = n b x
  pS : ∀ b, ∀ g ∈ Γ, ∀ x, Sh b (x + g) = Sh b x
  pK : ∀ h b, ∀ g ∈ Γ, ∀ x, Kh h b (x + g) = Kh h b x
  mean : ∀ x, ∑ b, ν.real {b} • n b x = 0
  cov : ∀ x w, ∑ b, ν.real {b} • Sh b x w = ∑ b, ν.real {b} • ⟪n b x, w⟫ • n b x
  damp : ∀ h, 0 < h → h ≤ h₀ → ∀ b x, ‖Kh h b x - (1 - (h ^ 2 / 2) • Sh b x)‖ ≤ R * h ^ 4
  lipK : ∀ h b x y, ‖Kh h b x - Kh h b y‖ ≤ R * h * ‖x - y‖

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Functions of the position with bounded derivatives. -/
theorem SC_pos {V : E × E → ℝ} (hV : ∀ z, 0 ≤ V z) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → G}
    (hf : ContDiff ℝ ∞ f) (h0 : Slow V fun z => ‖f z.1‖) {M : ℕ → ℝ}
    (hM : ∀ i, 1 ≤ i → ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ M i) : SC V fun z : E × E => f z.1 := by
  refine ⟨hf.comp contDiff_fst, fun k => ?_⟩
  refine (h0.add (Slow.const hV (∑ i ∈ range k, |M (i + 1)|))).mono fun z => ?_
  rw [abs_of_nonneg (dn_nonneg _ _ _), abs_of_nonneg (by positivity)]
  rw [DerivNorm.dn, sum_range_succ', add_comm]
  refine add_le_add (by simp) (sum_le_sum fun i _ => ?_)
  have e := ContinuousLinearMap.iteratedFDeriv_comp_right (ContinuousLinearMap.fst ℝ E E) hf z
    (i := i + 1) (by exact_mod_cast le_top)
  have e' : iteratedFDeriv ℝ (i + 1) (fun z : E × E => f z.1) z =
      (iteratedFDeriv ℝ (i + 1) f z.1).compContinuousLinearMap fun _ => ContinuousLinearMap.fst ℝ E E := e
  rw [e']
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [prod_const, card_univ, Fintype.card_fin]
  calc _ ≤ M (i + 1) * 1 := by
        gcongr
        · exact (norm_nonneg _).trans (hM (i + 1) (by omega) z.1)
        · exact hM _ (by omega) _
        · exact pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ℝ E E)
    _ ≤ _ := by rw [mul_one]; exact le_abs_self _

theorem lip_of {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → G} (hf : ContDiff ℝ ∞ f) {M : ℝ}
    (hM : ∀ x, ‖iteratedFDeriv ℝ 1 f x‖ ≤ M) (x y : E) : ‖f x - f y‖ ≤ M * ‖x - y‖ := by
  refine (convex_univ).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun z _ => (hf.differentiable (by simp)).differentiableAt) (fun z _ => ?_) (Set.mem_univ y) (Set.mem_univ x)
  have := hM z
  rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero] at this

variable {β : Type*} [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] {Γ : Set E} {r : E → E}
  {m : Measure E} {U : E → ℝ} {s g : E → E} {W : E → ℝ} {S : ℕ → ℝ} {γ a κ K L C : ℝ} {n : β → E → E}
  {Sh : β → E → E →L[ℝ] E} {ν : Measure β} [IsProbabilityMeasure ν] {Kh : ℝ → β → E → E →L[ℝ] E} {M : ℕ → ℝ}
  {h₀ R : ℝ}

theorem scs (T : Space Γ r m U s g W S γ a κ K L C) : SC (Vq a W) fun z : E × E => s z.1 :=
  SC_pos (Vq_nonneg T.conf) T.force.smooth (GaussIBP.slow_sq (Vq_nonneg T.conf) T.conf.C0 T.conf.bs) T.force.bound

theorem sys (T : Space Γ r m U s g W S γ a κ K L C) :
    ∃ (κ' K' θ₀ Cv : ℝ) (n₀ : ℕ), Sys s S γ (Vq a W) κ' K' θ₀ Cv n₀ Γ := by
  obtain ⟨κ', K', θ₀, Cv, n₀, L⟩ := lyap_stp T.conf
  have C0 := T.conf.C0
  have V0 := Vq_nonneg T.conf
  have c0 := L.Cv0
  refine ⟨κ', K', θ₀, Cv + 2 * C, n₀, T.force, T.conf.γ0, ⟨L.cont, L.nonneg, L.κ0, L.κ1, L.K0, L.θ0, by positivity,
    L.n2, fun z w => (L.slow z w).trans ?_, L.drift⟩, T.ps, T.recur, fun z => ?_⟩
  · have : 0 ≤ 2 * C * (1 + ‖w‖ ^ 2) := by positivity
    linarith
  · have a1 := T.conf.bv z
    have a2 := T.conf.bs z
    have := mul_nonneg c0 (by linarith [V0 z] : 0 ≤ 1 + Vq a W z)
    linarith

theorem noise (T : Space Γ r m U s g W S γ a κ K L C) (B : Batch Γ n Sh ν Kh M h₀ R) :
    ∃ R' l, Noise (Vq a W) Γ s n Sh ν Kh (min h₀ 1) R' ∧ Lip s n Kh (min h₀ 1) R' l ∧
      ∀ x y, ‖s x - s y‖ ≤ l * ‖x - y‖ := by
  have V0 := Vq_nonneg T.conf
  have C0 := T.conf.C0
  have R0 := B.R0
  have S1 : 0 ≤ S 1 := (norm_nonneg _).trans (T.force.bound 1 le_rfl 0)
  have b1 : ∀ b x, ‖n b x‖ ≤ |M 0| := fun b x => by
    have := B.dn b 0 x; rw [norm_iteratedFDeriv_zero] at this; exact this.trans (le_abs_self _)
  have b2 : ∀ b x, ‖Sh b x‖ ≤ |M 0| := fun b x => by
    have := B.dS b 0 x; rw [norm_iteratedFDeriv_zero] at this; exact this.trans (le_abs_self _)
  have M0 := abs_nonneg (M 0)
  have M1 := abs_nonneg (M 1)
  have cn : ∀ {G : Type _} [NormedAddCommGroup G] {f : E → G}, (∀ x, ‖f x‖ ≤ |M 0|) →
      Slow (Vq a W) fun z : E × E => ‖f z.1‖ := fun {G _ f} hf =>
    (Slow.const V0 |M 0|).mono fun z => by rw [abs_norm, abs_abs]; exact hf _
  refine ⟨C + R + |M 0|, S 1 + |M 1|, ⟨by positivity, scs T, fun b => ?_, fun b => ?_, T.ps, B.pn, B.pS, fun z => ?_,
    fun b x => ?_, fun b x => ?_, B.mean, B.cov, fun h h0 h1 b x => ?_, fun h b => ?_⟩, ⟨by positivity, fun b x y => ?_,
    fun h h0 _ b x y => ?_⟩, fun x y => ?_⟩
  · exact SC_pos V0 (B.sn b) (cn (b1 b)) fun i _ => B.dn b i
  · exact SC_pos V0 (B.sS b) (cn (b2 b)) fun i _ => B.dS b i
  · refine (T.conf.bs z).trans ?_
    have := V0 z
    gcongr; linarith
  · linarith [b1 b x]
  · linarith [b2 b x]
  · refine (B.damp h h0 (h1.trans (min_le_left _ _)) b x).trans ?_
    gcongr; linarith
  · have : LipschitzWith (Real.toNNReal (R * |h|)) (Kh h b) := LipschitzWith.of_dist_le_mul fun x y => by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
      refine (B.lipK h b x y).trans ?_
      gcongr; exact le_abs_self _
    exact this.continuous
  · have e : (s x + n b x) - (s y + n b y) = (s x - s y) + (n b x - n b y) := by abel
    rw [e, add_mul]
    refine (norm_add_le _ _).trans (add_le_add (lip_of T.force.smooth (T.force.bound 1 le_rfl) x y) ?_)
    exact lip_of (B.sn b) (fun x => (B.dn b 1 x).trans (le_abs_self _)) x y
  · refine (B.lipK h b x y).trans ?_
    gcongr; linarith
  · refine (lip_of T.force.smooth (T.force.bound 1 le_rfl) x y).trans ?_
    gcongr; linarith

/-- **Bias of the mini-batch chain.** -/
theorem minibatch (T : Space Γ r m U s g W S γ a κ K L C) (B : Batch Γ n Sh ν Kh M h₀ R) :
    ∃ h₁, 0 < h₁ ∧
      (∀ h, 0 < h → h ≤ h₁ → (∃ μ : Measure (E × E), IsProbabilityMeasure μ ∧ Stat Γ (Pk s n ν Kh γ h) μ) ∧
        ∀ μ μ' : Measure (E × E), IsProbabilityMeasure μ → IsProbabilityMeasure μ' → Stat Γ (Pk s n ν Kh γ h) μ →
          Stat Γ (Pk s n ν Kh γ h) μ' → ∀ f : E × E → ℝ≥0∞, Measurable f → InvE Γ f →
            ∫⁻ z, f z ∂μ = ∫⁻ z, f z ∂μ') ∧
      ∀ f : E → ℝ, Test (Vq a W) Γ (fun z : E × E => f z.1) → ∃ φ, Test (Vq a W) Γ φ ∧
        (∀ z, gen s γ φ z = f z.1 - ∫ x, f x ∂m.tilted fun x => -U x) ∧
        ∃ D, 0 ≤ D ∧ ∀ h, 0 < h → h ≤ h₁ → ∀ μ : Measure (E × E), IsProbabilityMeasure μ →
          Stat Γ (Pk s n ν Kh γ h) μ → Integrable (fun z => f z.1) μ ∧
          |∫ z, f z.1 ∂μ - (∫ x, f x ∂(m.tilted fun x => -U x) +
            h ^ 2 * (-∫ z, T0 s γ φ z ∂(m.tilted fun x => -U x).prod (stdGaussian E) -
              ∫ z, noiseTerm s n Sh ν φ z ∂(m.tilted fun x => -U x).prod (stdGaussian E)))| ≤ D * h ^ 3 := by
  obtain ⟨κ', K', θ₀, Cv, n₀, Y⟩ := sys T
  obtain ⟨R', l, N, Li, hl⟩ := noise T B
  have hh : 0 < min h₀ 1 := lt_min B.h0 one_pos
  obtain ⟨h₁, θ, A, h10, h11, θ0, A0, F⟩ := law T.conf N hh (min_le_right _ _) Li hl B.pK T.pV T.recur T.red
  obtain ⟨θ', θ'0, iV⟩ := T.iV
  have P : Prd (Vq a W) Γ s (m.tilted fun x => -U x) :=
    prd (quad_of_sys Y) T.base T.smooth T.grad T.pU T.iU (scs T) θ'0 iV
  have pp := P.prob
  have mV := (Vq_cont T.conf).measurable
  refine ⟨h₁, h10, fun h h0 h1 => ⟨(F h h0 h1).1, (F h h0 h1).2.1⟩, fun f hf => ?_⟩
  obtain ⟨φ, t, e, D, D0, hD⟩ := minibatch_bias Y P N (min_le_right _ _) θ0 A0 hf
  have mf : Measurable f := by
    have := hf.1.1.continuous.measurable.comp (measurable_prodMk_right (y := (0 : E)))
    exact this
  have ef : ∫ z : E × E, f z.1 ∂(m.tilted fun x => -U x).prod (stdGaussian E) = ∫ x, f x ∂m.tilted fun x => -U x := by
    rw [integral_fun_fst (μ := m.tilted fun x => -U x) (ν := stdGaussian E) f]; simp
  rw [ef] at e hD
  refine ⟨φ, t, e, D, D0, fun h h0 h1 μ hμ sμ => ?_⟩
  obtain ⟨bμ, μ', hμ', sμ', bμ', eq⟩ := (F h h0 h1).2.2 μ hμ sμ
  have i1 : Integrable (fun z : E × E => f z.1) μ := slow_int (mf.comp measurable_fst) mV hf.1.slow' θ0
    ENNReal.ofReal_ne_top bμ
  have i2 : Integrable (fun z : E × E => f z.1) μ' := slow_int (mf.comp measurable_fst) mV hf.1.slow' θ0
    ENNReal.ofReal_ne_top bμ'
  have pf : ∀ g ∈ Γ, ∀ x, f (x + g) = f x := fun g hg x => by simpa using hf.2 g hg (x, 0)
  have : ∫ z, f z.1 ∂μ = ∫ z, f z.1 ∂μ' := by
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part i1, integral_eq_lintegral_pos_part_sub_lintegral_neg_part i2]
    rw [eq (fun x => ENNReal.ofReal (f x)) (by fun_prop) fun g hg x => by simp only [pf g hg x],
      eq (fun x => ENNReal.ofReal (-f x)) (by fun_prop) fun g hg x => by simp only [pf g hg x]]
  refine ⟨i1, ?_⟩
  rw [this]
  exact hD h h0 (h1.trans h11) μ' hμ' sμ' bμ'

end RTS.MinibatchTheorem
