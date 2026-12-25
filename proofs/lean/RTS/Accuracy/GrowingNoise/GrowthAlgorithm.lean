import RTS.Accuracy.GrowingNoise.ScoresToConditions

/-!
# The algorithm with score noise of linear growth (paper: `thm:minibatch`)

`trans` is the law of one step of the algorithm with two halves of a batch, drawn with replacement, and the damping from two
cut estimates. `batch` is the bias theorem for scores that may be modified far out, and `large` the bias theorem without any
modification, for large batches.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.GrowMain

open AlgoTwo BatchVar CutSharp GrowCut GrowBatch GrowScores GrowData GrowEnergy GrowKernel GrowMinor GrowLaw GrowExpand GrowTerm
  StepExpansion StepSplitting ChainBounds MinibatchTheorem MinibatchInstances
open ChainStep (Pk)

universe u v

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

section step

variable {J : Type*} [Fintype J] {ι : Type*} [Fintype ι] [MeasurableSpace (J → ι)]

/-- **The law of one step of the algorithm** from `z = (x, v)`: `g i` is the score computed from the data point `i`, the law
`ν` draws the two halves of the batch, and the refresh is Gaussian. -/
noncomputable def trans (h γ κ : ℝ) (g : ι → E → E) (ν : Measure ((J → ι) × (J → ι))) (z : E × E) : Measure (E × E) :=
  (ν.prod (stdGaussian E)).map fun p => algo2 h γ κ (fun y j => g (p.1.1 j) y) (fun y j => g (p.1.2 j) y) z.1 z.2 p.2

variable [DecidableEq J] [MeasurableSingletonClass ((J → ι) × (J → ι))] {ν : Measure ((J → ι) × (J → ι))}
    [IsProbabilityMeasure ν]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The step uses the damping at the step size `h` only. -/
theorem GG_congr {β : Type*} {s : E → E} {n : β → E → E} {K K' : ℝ → β → E → E →L[ℝ] E} {h : ℝ} (e : K h = K' h) (b : β)
    (z : E × E) :
    ChainStep.GG s n K h b z = ChainStep.GG s n K' h b z := by
  unfold ChainStep.GG ChainStep.nv; rw [e]

/-- The algorithm is the chain of the bias theorem. -/
theorem trans_eq (hN : 2 ≤ Fintype.card J) {h γ κ : ℝ} {s : E → E} {ξ : ℝ → ι → E → E}
    (M : Msr s (nB (J := J) (ξ h)) (KB κ ξ h)) :
    trans h γ κ (fun i y => s y + ξ h i y) ν = Pk s (nB (ξ h)) ν (KB κ ξ) γ h := by
  have ne : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  funext z
  have e : ∀ p : ((J → ι) × (J → ι)) × E,
      algo2 h γ κ (fun y j => s y + ξ h (p.1.1 j) y) (fun y j => s y + ξ h (p.1.2 j) y) z.1 z.2 p.2 =
        KineticRefresh.mv (ChainStep.GG s (nB (ξ h)) (KB κ ξ) h p.1 z) (RefreshExpansion.ca γ h) (RefreshExpansion.cs γ h)
            p.2 := fun p =>
    by
      rw [algo2_step (κ := κ) (ξ := ξ h) hN s h γ p.1 z.1 z.2 p.2,
        GG_congr (n := nB (ξ h)) (K := KB κ ξ) (K' := Kx κ fun a x => Rb (fun i => ξ h i x) 1 a) (by unfold KB; rfl) p.1 z]
      unfold nB; rfl
  have m : Measurable fun p : ((J → ι) × (J → ι)) × E =>
      KineticRefresh.mv (ChainStep.GG s (nB (ξ h)) (KB κ ξ) h p.1 z) (RefreshExpansion.ca γ h) (RefreshExpansion.cs γ h) p.2 :=
    measurable_from_prod_countable_right fun b =>
      KineticRefresh.mv_meas (ChainStep.GG s (nB (ξ h)) (KB κ ξ) h b z) (RefreshExpansion.ca γ h) (RefreshExpansion.cs γ h)
  refine Measure.ext_of_lintegral _ fun f mf => ?_
  rw [lint_Pk M γ mf, trans]
  simp only [e]
  have m' : AEMeasurable (fun p : ((J → ι) × (J → ι)) × E => f (KineticRefresh.mv (ChainStep.GG s (nB (ξ h)) (KB κ ξ) h p.1 z)
      (RefreshExpansion.ca γ h) (RefreshExpansion.cs γ h) p.2)) (ν.prod (stdGaussian E)) := (mf.comp m).aemeasurable
  rw [lintegral_map mf m, lintegral_prod _ m', lintegral_fintype]

end step

/-- **The bias theorem for the algorithm with score noise of linear growth.** The scores of the data points are
`s h y + ξ h i y`. They agree with the smooth fields `s₀ + ξ₀ i` near the origin, and the noise far out is bounded in terms of
`ρ₀`, which depends on the drift of the force, the cut and the growth of the noise only. -/
theorem batch {κ α Λ cU Cn γ : ℝ} (κ0 : 0 < κ) (κ1 : κ + κ ^ 2 / 16 < 2) (α0 : 0 < α) (Λ0 : 0 ≤ Λ) (cU0 : 0 < cU) (Cn0 : 0 ≤ Cn)
    (hγ : 0 < γ) : ∃ ρ₀, 0 < ρ₀ ∧ ∀ {J : Type u} [Fintype J] [DecidableEq J] {ι : Type v} [Fintype ι] [MeasurableSpace (J → ι)]
      [MeasurableSingletonClass ((J → ι) × (J → ι))] (w : ι → ℝ) (ν : Measure ((J → ι) × (J → ι))) [IsProbabilityMeasure ν],
      2 ≤ Fintype.card J → (∀ i, 0 ≤ w i) → ∑ i, w i = 1 → (∀ b, ν.real {b} = pp (pr w) b) →
      ∀ (U : ℝ → E → ℝ) (s : ℝ → E → E) (ξ : ℝ → ι → E → E) (s₀ : E → E) (ξ₀ : ι → E → E) (h₀ r ζ CU Cs : ℝ),
        0 < h₀ → 0 < r → 0 ≤ ζ → 0 ≤ CU → 0 ≤ Cs → Scores w U s ξ s₀ ξ₀ h₀ r α ζ Λ cU CU Cs Cn →
        (∀ h, 0 < h → h ≤ h₀ → ∀ y, h ^ 2 * (1 / (2 * Fintype.card J) * ∑ i, w i * ‖ξ h i y‖ ^ 2) ≤ ρ₀ * (1 + h ^ 2 * ‖y‖ ^ 2))
            →
        ∀ (U₀ : E → ℝ) (S₀ : ℕ → ℝ) (Sx : ι → ℕ → ℝ), ContDiff ℝ ∞ U₀ → (∀ x w, fderiv ℝ U₀ x w = -⟪s₀ x, w⟫) → Force s₀ S₀ →
          (∀ i, Force (ξ₀ i) (Sx i)) →
          GrowTheorem.Bias (fun h => trans h γ κ (fun i y => s h y + ξ h i y) ν) (volume.tilted fun x => -U₀ x) s₀ (nB ξ₀)
              (SB ξ₀) ν γ := by
  have δ0 : 0 < 1 - (κ + κ ^ 2 / 16) / 2 := by linarith
  have δ1 : 1 - (κ + κ ^ 2 / 16) / 2 < 1 := by have : 0 < κ + κ ^ 2 / 16 := by positivity
                                               linarith
  obtain ⟨ρ₀, ρ0, L⟩ := GrowTheorem.main.{max u v} (E := E) (CY := (1 + κ / 16) / 2 * Cn ^ 2) δ0 δ1 α0 Λ0 cU0 (by positivity) hγ
  refine ⟨ρ₀, ρ0, fun {J} _ _ {ι} _ _ _ w ν _ hN w0 w1 hν U s ξ s₀ ξ₀ h₀ r ζ CU Cs h00 r0 z0 CU0 Cs0 H small U₀ S₀ Sx hU gr hs
      hx => ?_⟩
  obtain ⟨h₁, h10, h1, R, r', N⟩ := near (J := J) H h00 r0 κ0 κ1 Cs0 Cn0 hN
  have H' := H.mono h1 le_rfl
  have F := fam (J := J) (ν := ν) H' h10 κ0 κ1 Cs0 Cn0 hN w0 w1 hν fun h h0 hh => small h h0 (hh.trans h1)
  have inw : ∀ x, ⟪x, s₀ x⟫ ≤ -α * ‖x‖ ^ 2 + ζ := fun x => by
    obtain ⟨h, h0, hh, e, -⟩ := H.reach h00 r0 x
    rw [← e]; exact H.inw h h0 hh x
  have m0 : ∀ y, ∑ i, w i • ξ₀ i y = 0 := fun y => by
    obtain ⟨h, h0, hh, -, e⟩ := H.reach h00 r0 y
    simp only [← e]; exact H.mean h h0 hh y
  have A := alg (E := E) (J := J) (ν := ν) hN w0 w1 hν hs hx m0
  have B := L ν ζ CU Cn h₁ R r' z0 CU0 Cn0 h10 U s (fun h => nB (ξ h)) (KB κ ξ) F U₀ s₀ (nB ξ₀) (SB ξ₀) S₀ α ζ hU gr hs α0 inw
      A N
  exact B.congr one_pos fun h _ _ => trans_eq hN (msr H h)

theorem force_sub {f g : E → E} {M N : ℕ → ℝ} (hf : Force f M) (hg : Force g N) :
    Force (fun x => f x - g x) fun i => M i + N i where
  smooth := hf.smooth.sub hg.smooth
  bound := fun i hi x => by
    have a : ContDiffAt ℝ i f x := (hf.smooth.of_le (by exact_mod_cast le_top)).contDiffAt
    have b : ContDiffAt ℝ i g x := (hg.smooth.of_le (by exact_mod_cast le_top)).contDiffAt
    have : iteratedFDeriv ℝ i (fun x => f x - g x) x = iteratedFDeriv ℝ i f x - iteratedFDeriv ℝ i g x :=
      iteratedFDeriv_sub_apply a b
    rw [this]
    exact (norm_sub_le _ _).trans (add_le_add (hf.bound i hi x) (hg.bound i hi x))

theorem force_grow {f : E → E} {M : ℕ → ℝ} (hf : Force f M) (y : E) : ‖f y‖ ≤ (‖f 0‖ + M 1) * (1 + ‖y‖) := by
  have a := lip_of hf.smooth (hf.bound 1 le_rfl) y 0
  rw [sub_zero] at a
  have b := norm_sub_norm_le (f y) (f 0)
  have c := norm_nonneg y
  have M0 : 0 ≤ M 1 := (norm_nonneg _).trans (hf.bound 1 le_rfl 0)
  nlinarith [mul_nonneg (norm_nonneg (f 0)) c]

/-- A smooth potential with an inward score, up to a constant. -/
theorem pot {U₀ : E → ℝ} {s₀ : E → E} {S₀ : ℕ → ℝ} (hU : ContDiff ℝ ∞ U₀) (gr : ∀ x w, fderiv ℝ U₀ x w = -⟪s₀ x, w⟫)
    (hs : Force s₀ S₀)
    {α ζ : ℝ} (α0 : 0 < α) (inw : ∀ x, ⟪x, s₀ x⟫ ≤ -α * ‖x‖ ^ 2 + ζ) :
    ∃ c CU, 0 ≤ CU ∧ ∀ y, 3 / 8 * α * ‖y‖ ^ 2 ≤ U₀ y + c ∧ U₀ y + c ≤ CU * (1 + ‖y‖ ^ 2) := by
  have z0 : 0 ≤ ζ := by simpa using inw 0
  obtain ⟨c, hc⟩ := below hU gr α0 z0 inw
  have M0 : 0 ≤ S₀ 1 := (norm_nonneg _).trans (hs.bound 1 le_rfl 0)
  have l := lip_of hs.smooth (hs.bound 1 le_rfl)
  refine ⟨-c + ζ, |U₀ 0 - c + ζ| + ‖s₀ 0‖ + S₀ 1, by positivity, fun y => ⟨?_, ?_⟩⟩
  · have := grows (U := fun x => U₀ x + -c) (hU.add contDiff_const) (fun x w => by rw [fderiv_add_const, gr])
      (fun x => by linarith [hc x]) z0 inw y
    linarith
  · have a := descent hU gr M0 l 0 y
    rw [zero_add] at a
    have b : -⟪y, s₀ 0⟫ ≤ ‖y‖ * ‖s₀ 0‖ := (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
    have n : ‖y‖ ≤ 1 + ‖y‖ ^ 2 := by nlinarith [sq_nonneg (‖y‖ - 1)]
    have d : ‖y‖ * ‖s₀ 0‖ ≤ (1 + ‖y‖ ^ 2) * ‖s₀ 0‖ := by gcongr
    have e := le_abs_self (U₀ 0 - c + ζ)
    have f : |U₀ 0 - c + ζ| * 1 ≤ |U₀ 0 - c + ζ| * (1 + ‖y‖ ^ 2) := by gcongr; nlinarith [sq_nonneg ‖y‖]
    nlinarith

/-- **Large batches need no modification of the scores.** The scores `g i` of the data points are smooth with bounded
derivatives, so they grow at most linearly, and their weighted mean is the score `s₀` of the target. -/
theorem large {ι : Type v} [Fintype ι] {κ α ζ γ : ℝ} {w : ι → ℝ} {U₀ : E → ℝ} {s₀ : E → E} {g : ι → E → E} {S₀ : ℕ → ℝ}
    {Sg : ι → ℕ → ℝ}
    (κ0 : 0 < κ) (κ1 : κ + κ ^ 2 / 16 < 2) (hγ : 0 < γ) (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1)
    (hU : ContDiff ℝ ∞ U₀) (gr : ∀ x w, fderiv ℝ U₀ x w = -⟪s₀ x, w⟫) (hs : Force s₀ S₀) (α0 : 0 < α)
    (inw : ∀ x, ⟪x, s₀ x⟫ ≤ -α * ‖x‖ ^ 2 + ζ) (hg : ∀ i, Force (g i) (Sg i)) (mean : ∀ y, ∑ i, w i • g i y = s₀ y) :
    ∃ J₀ : ℕ, ∀ {J : Type u} [Fintype J] [DecidableEq J] [MeasurableSpace (J → ι)]
        [MeasurableSingletonClass ((J → ι) × (J → ι))]
      (ν : Measure ((J → ι) × (J → ι))) [IsProbabilityMeasure ν], J₀ ≤ Fintype.card J → 2 ≤ Fintype.card J →
          (∀ b, ν.real {b} = pp (pr w) b) →
      GrowTheorem.Bias (fun h => trans h γ κ g ν) (volume.tilted fun x => -U₀ x) s₀ (nB fun i y => g i y - s₀ y)
          (SB fun i y => g i y - s₀ y)
        ν γ := by
  have z0 : 0 ≤ ζ := by simpa using inw 0
  have M0 : 0 ≤ S₀ 1 := (norm_nonneg _).trans (hs.bound 1 le_rfl 0)
  have F := fun i => force_sub (hg i) hs
  obtain ⟨Cn, Cn0, hCn⟩ : ∃ C, 0 ≤ C ∧ ∀ i y, ‖g i y - s₀ y‖ ≤ C * (1 + ‖y‖) :=
    unif (P := fun i C => ∀ y, ‖g i y - s₀ y‖ ≤ C * (1 + ‖y‖)) (fun _ c c' hc h y => (h y).trans (by gcongr))
      fun i => ⟨‖g i 0 - s₀ 0‖ + (Sg i 1 + S₀ 1), by
        have := (norm_nonneg _).trans ((hg i).bound 1 le_rfl 0)
        positivity, fun y => force_grow (F i) y⟩
  obtain ⟨l, l0, hl⟩ : ∃ C, 0 ≤ C ∧ ∀ i y y', ‖(g i y - s₀ y) - (g i y' - s₀ y')‖ ≤ C * ‖y - y'‖ :=
    unif (P := fun i C => ∀ y y', ‖(g i y - s₀ y) - (g i y' - s₀ y')‖ ≤ C * ‖y - y'‖)
        (fun _ c c' hc h y y' => (h y y').trans (by gcongr))
      fun i => ⟨Sg i 1 + S₀ 1, by
        have := (norm_nonneg _).trans ((hg i).bound 1 le_rfl 0)
        positivity, fun y y' => lip_of (F i).smooth ((F i).bound 1 le_rfl) y y'⟩
  obtain ⟨c, CU, CU0, hc⟩ := pot hU gr hs α0 inw
  obtain ⟨ρ₀, ρ0, B⟩ := batch.{u, v} (E := E) (cU := 3 / 8 * α) κ0 κ1 α0 M0 (by positivity) Cn0 hγ
  obtain ⟨J₀, hJ⟩ := exists_nat_ge (Cn ^ 2 / ρ₀)
  refine ⟨J₀, fun {J} _ _ _ _ ν _ h1 hN hν => ?_⟩
  have N2 : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hN
  have H : Scores w (fun _ y => U₀ y + c) (fun _ => s₀) (fun _ i y => g i y - s₀ y) s₀ (fun i y => g i y - s₀ y) 1 1 α ζ (S₀ 1)
      (3 / 8 * α) CU
      (‖s₀ 0‖ + S₀ 1) Cn :=
    { cont := fun _ _ _ => hU.continuous.add continuous_const
      cs := fun _ => hs.smooth.continuous
      cx := fun _ i => (F i).smooth.continuous
      lo := fun _ _ _ y => (hc y).1
      up := fun _ _ _ y => (hc y).2
      desc := fun _ _ _ y d => by
        have := descent hU gr M0 (lip_of hs.smooth (hs.bound 1 le_rfl)) y d
        rw [real_inner_comm]; linarith
      inw := fun _ _ _ => inw
      mean := fun _ _ _ y => by simp only [smul_sub, sum_sub_distrib, mean]; rw [← sum_smul, w1, one_smul, sub_self]
      gs := fun _ _ _ => force_grow hs
      gx := fun _ _ _ => hCn
      lip := fun _ => ⟨l + S₀ 1, by positivity, fun _ _ _ y y' _ _ =>
        ⟨(lip_of hs.smooth (hs.bound 1 le_rfl) y y').trans (by gcongr; linarith), fun i =>
            (hl i y y').trans (by gcongr; linarith)⟩⟩
      eqs := fun _ _ _ _ _ => ⟨rfl, fun _ => rfl⟩ }
  have := B w ν hN w0 w1 hν _ _ _ s₀ (fun i y => g i y - s₀ y) 1 1 ζ CU _ one_pos one_pos z0 CU0 (by positivity) H
      (fun h h0 hh y => ?_)
    U₀ S₀ _ hU gr hs F
  · simpa only [add_sub_cancel] using this
  · have a : ∑ i, w i * ‖g i y - s₀ y‖ ^ 2 ≤ 2 * Cn ^ 2 * (1 + ‖y‖ ^ 2) := by
      calc _ ≤ ∑ i, w i * (2 * Cn ^ 2 * (1 + ‖y‖ ^ 2)) := sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (sq_grow (hCn i y)) (w0 i)
        _ = _ := by rw [← sum_mul, w1, one_mul]
    have b : Cn ^ 2 / Fintype.card J ≤ ρ₀ := by
      rw [div_le_iff₀ (by linarith)]
      have : Cn ^ 2 / ρ₀ ≤ Fintype.card J := hJ.trans (by exact_mod_cast h1)
      rw [div_le_iff₀ ρ0] at this; linarith
    have h2 : h ^ 2 ≤ 1 := pow_le_one₀ h0.le hh
    calc _ ≤ h ^ 2 * (1 / (2 * Fintype.card J) * (2 * Cn ^ 2 * (1 + ‖y‖ ^ 2))) := by gcongr
      _ = Cn ^ 2 / Fintype.card J * (h ^ 2 * (1 + ‖y‖ ^ 2)) := by field_simp
      _ ≤ ρ₀ * (h ^ 2 * (1 + ‖y‖ ^ 2)) := by gcongr
      _ ≤ _ := by gcongr; linarith

end RTS.GrowMain
