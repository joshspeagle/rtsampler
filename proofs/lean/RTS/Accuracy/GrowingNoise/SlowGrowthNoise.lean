import RTS.Accuracy.GrowingNoise.CutClipRare

/-!
# Score noise that grows more slowly than the force (paper: `thm:minibatch`)

`tail` is the bias theorem without a clip under one condition on the noise: its mean square in a batch is at most
`ρ₀ |y|² + C`. The number `ρ₀` depends neither on the batch nor on `C`. By `cond_large` every large batch satisfies the
condition. By `cond_slow` every batch satisfies it if the errors of the single scores grow more slowly than `|y|`. This gives
`slow`, and `bounded` is the case of bounded errors.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.GrowSlow

open CutSharp GrowBatch GrowData GrowMain StepExpansion ChainBounds MinibatchTheorem MinibatchInstances GrowExpand
open BatchVar (pr)

universe u v

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {ι : Type v} [Fintype ι] {κ α ζ γ : ℝ} {w : ι → ℝ} {U₀ : E → ℝ} {s₀ : E → E} {g : ι → E → E} {S₀ : ℕ → ℝ}
  {Sg : ι → ℕ → ℝ}

/-- **The bias theorem without a clip.** The scores `g i` of the data points are smooth with bounded derivatives, their weighted
mean is the score `s₀` of the target, and the mean square of the error of a batch is at most `ρ₀ |y|² + C`. The number `ρ₀`
depends on the target, the scores of the data points, the cut and the refresh only. -/
theorem tail (κ0 : 0 < κ) (κ1 : κ + κ ^ 2 / 16 < 2) (hγ : 0 < γ) (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1)
    (hU : ContDiff ℝ ∞ U₀) (gr : ∀ x w, fderiv ℝ U₀ x w = -⟪s₀ x, w⟫) (hs : Force s₀ S₀) (α0 : 0 < α)
    (inw : ∀ x, ⟪x, s₀ x⟫ ≤ -α * ‖x‖ ^ 2 + ζ) (hg : ∀ i, Force (g i) (Sg i)) (mean : ∀ y, ∑ i, w i • g i y = s₀ y) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ {J : Type u} [Fintype J] [DecidableEq J] [MeasurableSpace (J → ι)]
        [MeasurableSingletonClass ((J → ι) × (J → ι))] (ν : Measure ((J → ι) × (J → ι))) [IsProbabilityMeasure ν],
      2 ≤ Fintype.card J → (∀ b, ν.real {b} = pp (pr w) b) →
      (∃ C, ∀ y, ∑ b, ν.real {b} * ‖nB (fun i y => g i y - s₀ y) b y‖ ^ 2 ≤ ρ₀ * ‖y‖ ^ 2 + C) →
      GrowTheorem.Bias (fun h => trans h γ κ g ν) (volume.tilted fun x => -U₀ x) s₀ (nB fun i y => g i y - s₀ y)
        (SB fun i y => g i y - s₀ y) ν γ := by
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
  have m0 : ∀ y, ∑ i, w i • (g i y - s₀ y) = 0 := fun y => by
    simp only [smul_sub, sum_sub_distrib, mean]; rw [← sum_smul, w1, one_smul, sub_self]
  obtain ⟨ρ₀, ρ0, B⟩ := batch.{u, v} (E := E) (cU := 3 / 8 * α) κ0 κ1 α0 M0 (by positivity) Cn0 hγ
  refine ⟨ρ₀, ρ0, fun {J} _ _ _ _ ν _ hN hν ⟨C, hC⟩ => ?_⟩
  have H : Scores w (fun _ y => U₀ y + c) (fun _ => s₀) (fun _ i y => g i y - s₀ y) s₀ (fun i y => g i y - s₀ y) 1 1 α ζ (S₀ 1)
      (3 / 8 * α) CU (‖s₀ 0‖ + S₀ 1) Cn :=
    { cont := fun _ _ _ => hU.continuous.add continuous_const
      cs := fun _ => hs.smooth.continuous
      cx := fun _ i => (F i).smooth.continuous
      lo := fun _ _ _ y => (hc y).1
      up := fun _ _ _ y => (hc y).2
      desc := fun _ _ _ y d => by
        have := descent hU gr M0 (lip_of hs.smooth (hs.bound 1 le_rfl)) y d
        rw [real_inner_comm]; linarith
      inw := fun _ _ _ => inw
      mean := fun _ _ _ => m0
      gs := fun _ _ _ => force_grow hs
      gx := fun _ _ _ => hCn
      lip := fun _ => ⟨l + S₀ 1, by positivity, fun _ _ _ y y' _ _ =>
        ⟨(lip_of hs.smooth (hs.bound 1 le_rfl) y y').trans (by gcongr; linarith), fun i =>
            (hl i y y').trans (by gcongr; linarith)⟩⟩
      eqs := fun _ _ _ _ _ => ⟨rfl, fun _ => rfl⟩ }
  -- small steps make the constant part of the noise small
  have p : 0 < |C| + 1 := by positivity
  have := B w ν hN w0 w1 hν _ _ _ s₀ (fun i y => g i y - s₀ y) (min 1 (ρ₀ / (|C| + 1))) 1 ζ CU _ (by positivity) one_pos z0 CU0
    (by positivity) (H.mono (min_le_left _ _) le_rfl) (fun h h0 hh y => ?_) U₀ S₀ _ hU gr hs F
  · simpa only [add_sub_cancel] using this
  · have e := nv_sq (J := J) (ξ := fun i => g i y - s₀ y) w0 w1 (m0 y) hN
    have k := hC y
    simp only [hν, nB] at k
    rw [e] at k
    have h1 : h ≤ 1 := hh.trans (min_le_left _ _)
    have h2 : h * (|C| + 1) ≤ ρ₀ := (le_div_iff₀ p).mp (hh.trans (min_le_right _ _))
    have h3 : h ^ 2 * C ≤ ρ₀ := by
      calc h ^ 2 * C ≤ h ^ 2 * |C| := by gcongr; exact le_abs_self C
        _ = h * (h * |C|) := by ring
        _ ≤ 1 * (h * |C|) := by gcongr
        _ ≤ ρ₀ := by linarith
    calc _ ≤ h ^ 2 * (ρ₀ * ‖y‖ ^ 2 + C) := by gcongr
      _ = ρ₀ * (h ^ 2 * ‖y‖ ^ 2) + h ^ 2 * C := by ring
      _ ≤ _ := by linarith

variable {J : Type u} [Fintype J] [DecidableEq J] [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))]
  {ν : Measure ((J → ι) × (J → ι))} [IsProbabilityMeasure ν]

section condition

omit [MeasurableSpace E] [BorelSpace E]
variable {ξ : ι → E → E} {ρ₀ C : ℝ}

/-- The mean square of the error of a batch, for any errors `ξ i` with mean zero. -/
theorem second (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (m0 : ∀ y, ∑ i, w i • ξ i y = 0) (hN : 2 ≤ Fintype.card J)
    (hν : ∀ b, ν.real {b} = pp (pr w) b) (y : E) :
    ∑ b, ν.real {b} * ‖nB ξ b y‖ ^ 2 = 1 / (2 * Fintype.card J) * ∑ i, w i * ‖ξ i y‖ ^ 2 := by
  have e := nv_sq (J := J) (ξ := fun i => ξ i y) w0 w1 (m0 y) hN
  simp only [hν, nB]; exact e

/-- **Every large batch satisfies the condition of `tail`.** -/
theorem cond_large (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (m0 : ∀ y, ∑ i, w i • ξ i y = 0) (hN : 2 ≤ Fintype.card J)
    (hν : ∀ b, ν.real {b} = pp (pr w) b) (ρ0 : 0 < ρ₀) (hC : ∀ i y, ‖ξ i y‖ ≤ C * (1 + ‖y‖))
    (hJ : C ^ 2 / ρ₀ ≤ Fintype.card J) (y : E) : ∑ b, ν.real {b} * ‖nB ξ b y‖ ^ 2 ≤ ρ₀ * ‖y‖ ^ 2 + ρ₀ := by
  rw [second w0 w1 m0 hN hν]
  have N2 : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hN
  have a : ∑ i, w i * ‖ξ i y‖ ^ 2 ≤ 2 * C ^ 2 * (1 + ‖y‖ ^ 2) := by
    calc _ ≤ ∑ i, w i * (2 * C ^ 2 * (1 + ‖y‖ ^ 2)) := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (by
            calc ‖ξ i y‖ ^ 2 ≤ (C * (1 + ‖y‖)) ^ 2 := by gcongr; exact hC i y
              _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg C) (sq_nonneg (‖y‖ - 1))]) (w0 i)
      _ = _ := by rw [← sum_mul, w1, one_mul]
  have b : C ^ 2 / Fintype.card J ≤ ρ₀ := by
    rw [div_le_iff₀ (by linarith)]
    rw [div_le_iff₀ ρ0] at hJ; linarith
  calc _ ≤ 1 / (2 * (Fintype.card J : ℝ)) * (2 * C ^ 2 * (1 + ‖y‖ ^ 2)) := by gcongr
    _ = C ^ 2 / Fintype.card J * (1 + ‖y‖ ^ 2) := by field_simp
    _ ≤ ρ₀ * (1 + ‖y‖ ^ 2) := by gcongr
    _ = _ := by ring

/-- **Every batch satisfies the condition of `tail`** if the slope of the errors of the single scores is at most `√ρ₀`. -/
theorem cond_slow (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (m0 : ∀ y, ∑ i, w i • ξ i y = 0) (hN : 2 ≤ Fintype.card J)
    (hν : ∀ b, ν.real {b} = pp (pr w) b) (ρ0 : 0 ≤ ρ₀) (hC : ∀ i y, ‖ξ i y‖ ≤ √ρ₀ * ‖y‖ + C) (y : E) :
    ∑ b, ν.real {b} * ‖nB ξ b y‖ ^ 2 ≤ ρ₀ * ‖y‖ ^ 2 + C ^ 2 := by
  rw [second w0 w1 m0 hN hν]
  have N2 : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hN
  have a : ∑ i, w i * ‖ξ i y‖ ^ 2 ≤ 2 * ρ₀ * ‖y‖ ^ 2 + 2 * C ^ 2 := by
    calc _ ≤ ∑ i, w i * (2 * ρ₀ * ‖y‖ ^ 2 + 2 * C ^ 2) := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (by
            calc ‖ξ i y‖ ^ 2 ≤ (√ρ₀ * ‖y‖ + C) ^ 2 := by gcongr; exact hC i y
              _ ≤ 2 * (√ρ₀ ^ 2 * ‖y‖ ^ 2) + 2 * C ^ 2 := by nlinarith [sq_nonneg (√ρ₀ * ‖y‖ - C)]
              _ = _ := by rw [Real.sq_sqrt ρ0]; ring) (w0 i)
      _ = _ := by rw [← sum_mul, w1, one_mul]
  have b : 1 / (2 * (Fintype.card J : ℝ)) ≤ 1 / 4 := by gcongr; linarith
  have c : 0 ≤ ρ₀ * ‖y‖ ^ 2 := by positivity
  calc _ ≤ 1 / 4 * (2 * ρ₀ * ‖y‖ ^ 2 + 2 * C ^ 2) :=
        mul_le_mul b a (sum_nonneg fun i _ => mul_nonneg (w0 i) (sq_nonneg _)) (by norm_num)
    _ ≤ _ := by linarith [sq_nonneg C]

end condition

/-- **Every batch size without a clip**, if the errors of the single scores grow more slowly than `|y|`. -/
theorem slow (κ0 : 0 < κ) (κ1 : κ + κ ^ 2 / 16 < 2) (hγ : 0 < γ) (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1)
    (hU : ContDiff ℝ ∞ U₀) (gr : ∀ x w, fderiv ℝ U₀ x w = -⟪s₀ x, w⟫) (hs : Force s₀ S₀) (α0 : 0 < α)
    (inw : ∀ x, ⟪x, s₀ x⟫ ≤ -α * ‖x‖ ^ 2 + ζ) (hg : ∀ i, Force (g i) (Sg i)) (mean : ∀ y, ∑ i, w i • g i y = s₀ y)
    (sl : ∀ ε : ℝ, 0 < ε → ∃ C, ∀ i y, ‖g i y - s₀ y‖ ≤ ε * ‖y‖ + C) (hN : 2 ≤ Fintype.card J)
    (hν : ∀ b, ν.real {b} = pp (pr w) b) :
    GrowTheorem.Bias (fun h => trans h γ κ g ν) (volume.tilted fun x => -U₀ x) s₀ (nB fun i y => g i y - s₀ y)
      (SB fun i y => g i y - s₀ y) ν γ := by
  obtain ⟨ρ₀, ρ0, B⟩ := tail.{u, v} κ0 κ1 hγ w0 w1 hU gr hs α0 inw hg mean
  obtain ⟨C, hC⟩ := sl (√ρ₀) (sqrt_pos.mpr ρ0)
  refine B ν hN hν ⟨C ^ 2, cond_slow w0 w1 (fun y => ?_) hN hν ρ0.le hC⟩
  simp only [smul_sub, sum_sub_distrib, mean]; rw [← sum_smul, w1, one_smul, sub_self]

/-- **Bounded errors**, as in logistic regression with a Gaussian prior: every batch size, without a clip. -/
theorem bounded (κ0 : 0 < κ) (κ1 : κ + κ ^ 2 / 16 < 2) (hγ : 0 < γ) (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1)
    (hU : ContDiff ℝ ∞ U₀) (gr : ∀ x w, fderiv ℝ U₀ x w = -⟪s₀ x, w⟫) (hs : Force s₀ S₀) (α0 : 0 < α)
    (inw : ∀ x, ⟪x, s₀ x⟫ ≤ -α * ‖x‖ ^ 2 + ζ) (hg : ∀ i, Force (g i) (Sg i)) (mean : ∀ y, ∑ i, w i • g i y = s₀ y) {C : ℝ}
    (hC : ∀ i y, ‖g i y - s₀ y‖ ≤ C) (hN : 2 ≤ Fintype.card J) (hν : ∀ b, ν.real {b} = pp (pr w) b) :
    GrowTheorem.Bias (fun h => trans h γ κ g ν) (volume.tilted fun x => -U₀ x) s₀ (nB fun i y => g i y - s₀ y)
      (SB fun i y => g i y - s₀ y) ν γ :=
  slow κ0 κ1 hγ w0 w1 hU gr hs α0 inw hg mean (fun ε ε0 => ⟨C, fun i y => (hC i y).trans (by
    have : 0 ≤ ε * ‖y‖ := by positivity
    linarith)⟩) hN hν

end RTS.GrowSlow
