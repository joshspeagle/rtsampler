import RTS.Accuracy.GrowingNoise.CutEstimatesEnergy

/-!
# From the scores of the single data points to the conditions of the bias theorem (paper: `thm:minibatch`)

`Scores` collects the conditions on the scores `s h y + ξ h i y` of the data points `i` at the step `h`. They grow at most
linearly, and they agree with smooth fields `s₀ y + ξ₀ i y` where `h (1 + |y|²) ≤ r`. `fam`, `near` and `alg` derive the
conditions of `GrowTheorem.main` for the batch noise `nB` and the damping `KB` of the algorithm.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.GrowData

open AlgoTwo BatchVar CutSharp GrowCut GrowBatch GrowScores GrowEnergy GrowKernel GrowMinor GrowLaw GrowExpand GrowTerm
    StepExpansion
  StepSplitting ChainBounds MinibatchTheorem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι]

omit [DecidableEq J] [Fintype ι] in
/-- The error of the mean score of the batch `b`. -/
noncomputable def nB (ξ : ι → E → E) (b : (J → ι) × (J → ι)) (y : E) : E := CutSharp.nv (av fun i => ξ i y) b

omit [DecidableEq J] [Fintype ι] in
/-- The estimate of the covariance of the score noise from the two halves. -/
noncomputable def SB (ξ : ι → E → E) (b : (J → ι) × (J → ι)) (y : E) : E →L[ℝ] E :=
  (1 / 2 : ℝ) • (Rb (fun i => ξ i y) 1 b.1 + Rb (fun i => ξ i y) 1 b.2)

/-- The damping of the algorithm for the errors `ξ h i` of the scores at the step `h`. -/
noncomputable def KB [FiniteDimensional ℝ E] (κ : ℝ) (ξ : ℝ → ι → E → E) (h : ℝ) : (J → ι) × (J → ι) → E → E →L[ℝ] E :=
  Kx κ (fun a y => Rb (fun i => ξ h i y) 1 a) h

/-- The scores `s h y + ξ h i y` of the data points `i` with weights `w`, at the step `h ≤ h₀`. The mean force `s h` has the
potential `U h`. All constants are uniform in the step, and the scores agree with `s₀ + ξ₀ i` where `h (1 + |y|²) ≤ r`. -/
structure Scores (w : ι → ℝ) (U : ℝ → E → ℝ) (s : ℝ → E → E) (ξ : ℝ → ι → E → E) (s₀ : E → E) (ξ₀ : ι → E → E)
    (h₀ r α ζ Λ cU CU Cs Cn : ℝ) : Prop where
  cont : ∀ h, 0 < h → h ≤ h₀ → Continuous (U h)
  cs : ∀ h, Continuous (s h)
  cx : ∀ h i, Continuous (ξ h i)
  lo : ∀ h, 0 < h → h ≤ h₀ → ∀ y, cU * ‖y‖ ^ 2 ≤ U h y
  up : ∀ h, 0 < h → h ≤ h₀ → ∀ y, U h y ≤ CU * (1 + ‖y‖ ^ 2)
  desc : ∀ h, 0 < h → h ≤ h₀ → ∀ y d, U h (y + d) ≤ U h y - ⟪s h y, d⟫ + Λ * ‖d‖ ^ 2
  inw : ∀ h, 0 < h → h ≤ h₀ → ∀ y, ⟪y, s h y⟫ ≤ -α * ‖y‖ ^ 2 + ζ
  mean : ∀ h, 0 < h → h ≤ h₀ → ∀ y, ∑ i, w i • ξ h i y = 0
  gs : ∀ h, 0 < h → h ≤ h₀ → ∀ y, ‖s h y‖ ≤ Cs * (1 + ‖y‖)
  gx : ∀ h, 0 < h → h ≤ h₀ → ∀ i y, ‖ξ h i y‖ ≤ Cn * (1 + ‖y‖)
  lip : ∀ ρ, ∃ l, 0 ≤ l ∧ ∀ h, 0 < h → h ≤ h₀ → ∀ y y', ‖y‖ ≤ ρ → ‖y'‖ ≤ ρ →
    ‖s h y - s h y'‖ ≤ l * ‖y - y'‖ ∧ ∀ i, ‖ξ h i y - ξ h i y'‖ ≤ l * ‖y - y'‖
  eqs : ∀ h, 0 < h → h ≤ h₀ → ∀ y, h * (1 + ‖y‖ ^ 2) ≤ r → s h y = s₀ y ∧ ∀ i, ξ h i y = ξ₀ i y

variable {w : ι → ℝ} {U : ℝ → E → ℝ} {s : ℝ → E → E} {ξ : ℝ → ι → E → E} {s₀ : E → E} {ξ₀ : ι → E → E}
  {h₀ r α ζ Λ cU CU Cs Cn κ : ℝ}

omit [DecidableEq J] in
theorem Scores.mono (H : Scores w U s ξ s₀ ξ₀ h₀ r α ζ Λ cU CU Cs Cn) {h₁ r₁ : ℝ} (a : h₁ ≤ h₀) (b : r₁ ≤ r) :
    Scores w U s ξ s₀ ξ₀ h₁ r₁ α ζ Λ cU CU Cs Cn where
  cont := fun h h0 hh => H.cont h h0 (hh.trans a)
  cs := H.cs
  cx := H.cx
  lo := fun h h0 hh => H.lo h h0 (hh.trans a)
  up := fun h h0 hh => H.up h h0 (hh.trans a)
  desc := fun h h0 hh => H.desc h h0 (hh.trans a)
  inw := fun h h0 hh => H.inw h h0 (hh.trans a)
  mean := fun h h0 hh => H.mean h h0 (hh.trans a)
  gs := fun h h0 hh => H.gs h h0 (hh.trans a)
  gx := fun h h0 hh => H.gx h h0 (hh.trans a)
  lip := fun ρ => by
    obtain ⟨l, l0, k⟩ := H.lip ρ
    exact ⟨l, l0, fun h h0 hh => k h h0 (hh.trans a)⟩
  eqs := fun h h0 hh y hy => H.eqs h h0 (hh.trans a) y (hy.trans b)

/-- For every point there is a step at which the modified scores are the smooth ones. -/
theorem Scores.reach (H : Scores w U s ξ s₀ ξ₀ h₀ r α ζ Λ cU CU Cs Cn) (h00 : 0 < h₀) (r0 : 0 < r) (y : E) :
    ∃ h, 0 < h ∧ h ≤ h₀ ∧ s h y = s₀ y ∧ ∀ i, ξ h i y = ξ₀ i y := by
  have p : 0 < 1 + ‖y‖ ^ 2 := by positivity
  refine ⟨min h₀ (r / (1 + ‖y‖ ^ 2)), by positivity, min_le_left _ _, H.eqs _ (by positivity) (min_le_left _ _) y ?_⟩
  calc _ ≤ r / (1 + ‖y‖ ^ 2) * (1 + ‖y‖ ^ 2) := by gcongr; exact min_le_right _ _
    _ = r := by field_simp

section space

variable [FiniteDimensional ℝ E]

theorem KB_equal (κ0 : 0 ≤ κ) (h : ℝ) (i : ι) (y : E) : KB κ ξ h ((fun _ => i, fun _ => i) : (J → ι) × (J → ι)) y = 1 := by
  have c : cutm κ (0 : E →L[ℝ] E) = 0 := cutm_eq (fun x z => by simp) fun x => by simp; positivity
  have z : GrowCut.Y (0 : E →L[ℝ] E) 0 = 0 := by simp [GrowCut.Y, Xm]
  rw [KB, Kx_eq]
  simp only [Rb_equal, smul_zero, c, z, sub_zero]

omit [FiniteDimensional ℝ E] in
theorem nB_equal (hN : 2 ≤ Fintype.card J) (ξ : ι → E → E) (i : ι) (y : E) :
    nB ξ ((fun _ => i, fun _ => i) : (J → ι) × (J → ι)) y = ξ i y := by
  have N0 : (Fintype.card J : ℝ) ≠ 0 := by have : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hN
                                           linarith
  have a : av (fun i => ξ i y) (fun _ : J => i) = ξ i y := by
    rw [av, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ N0, one_smul]
  rw [nB, CutSharp.nv]
  simp only [a]
  module

theorem sq_grow {C : ℝ} {y v : E} (h : ‖v‖ ≤ C * (1 + ‖y‖)) : ‖v‖ ^ 2 ≤ 2 * C ^ 2 * (1 + ‖y‖ ^ 2) := by
  calc _ ≤ (C * (1 + ‖y‖)) ^ 2 := by gcongr
    _ = C ^ 2 * (1 + ‖y‖) ^ 2 := by ring
    _ ≤ C ^ 2 * (2 * (1 + ‖y‖ ^ 2)) := by gcongr; nlinarith [sq_nonneg (‖y‖ - 1)]
    _ = _ := by ring

variable [MeasurableSpace E] [BorelSpace E]

theorem msr (H : Scores w U s ξ s₀ ξ₀ h₀ r α ζ Λ cU CU Cs Cn) (h : ℝ) :
    Msr (s h) (nB (J := J) (ξ h)) (KB κ ξ h) where
  s := (H.cs h).measurable
  n := fun b => by
    have a : ∀ a : J → ι, Continuous fun y => av (fun i => ξ h i y) a := fun a =>
      (continuous_finsetSum _ fun j _ => H.cx h (a j)).const_smul _
    exact (((a b.1).add (a b.2)).const_smul (1 / 2 : ℝ)).measurable
  K := fun b => by
    have c : Continuous (KB κ ξ h b) := Kx_cont (fun a => Rb_cont (H.cx h) a) fun a y => Rb_sy
    exact ((c.comp continuous_fst).clm_apply continuous_snd).measurable

variable [MeasurableSpace (J → ι)] {ν : Measure ((J → ι) × (J → ι))}

/-- The estimates at the point `y`. -/
theorem est_top (hN : 2 ≤ Fintype.card J) {ξ : ι → E → E} {y : E} (g : ∀ i, ‖ξ i y‖ ≤ Cn * (1 + ‖y‖)) (a : J → ι) (x : E) :
    ⟪Rb (fun i => ξ i y) 1 a x, x⟫ ≤ Cn ^ 2 * (1 + ‖y‖ ^ 2) * ‖x‖ ^ 2 := by
  refine (Rb_top hN g x).trans ?_
  gcongr
  nlinarith [mul_nonneg (sq_nonneg Cn) (sq_nonneg (‖y‖ - 1))]

/-- **The energy conditions.** -/
theorem fam (H : Scores w U s ξ s₀ ξ₀ h₀ r α ζ Λ cU CU Cs Cn) (h00 : 0 < h₀) (κ0 : 0 < κ) (κ1 : κ + κ ^ 2 / 16 < 2)
    (Cs0 : 0 ≤ Cs)
    (Cn0 : 0 ≤ Cn) (hN : 2 ≤ Fintype.card J) (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hν : ∀ b, ν.real {b} = pp (pr w) b)
        {ρ₀ : ℝ}
    (small : ∀ h, 0 < h → h ≤ h₀ → ∀ y, h ^ 2 * (1 / (2 * Fintype.card J) * ∑ i, w i * ‖ξ h i y‖ ^ 2) ≤ ρ₀ *
        (1 + h ^ 2 * ‖y‖ ^ 2)) :
    Fam U s (fun h => nB (J := J) (ξ h)) (KB κ ξ) ν h₀ (1 - (κ + κ ^ 2 / 16) / 2) α ζ Λ cU CU ((1 + κ / 16) / 2 * Cn ^ 2) Cn ρ₀
        where
  cont := H.cont
  msr := fun h _ _ => msr H h
  mod := fun h h0 hh => by
    have D := fun (b : (J → ι) × (J → ι)) (y v : E) => Kx_diss (S := fun a y => Rb (fun i => ξ h i y) 1 a) (h := h) (b := b)
        (y := y)
      (A := Cn ^ 2 * (1 + ‖y‖ ^ 2)) (fun a => Rb_sy) (fun a => Rb_nn hN) (fun a x => est_top hN (fun i => H.gx h h0 hh i y) a x)
      (by positivity) κ0 κ1 v
    exact
      { lo := H.lo h h0 hh
        up := H.up h h0 hh
        desc := H.desc h h0 hh
        inw := H.inw h h0 hh
        k1 := fun b y v => by rw [sub_sub_cancel]; exact (D b y v).1
        k2 := fun b y v => (D b y v).2.1.trans (le_of_eq (by rw [KB]; ring))
        mean := fun y => by
          simp only [hν]
          exact (half_batch (J := J) (h := 1) w0 w1 (H.mean h h0 hh y) hN).noise_mean
        grow := fun b y => nv_le hN (fun i => H.gx h h0 hh i y) b
        small := fun y => by
          simp only [hν]
          have := nv_sq (J := J) w0 w1 (H.mean h h0 hh y) hN
          simp only [nB]
          rw [this]; exact small h h0 hh y }
  loc := by
    obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
      by_contra k
      push Not at k
      simp [k] at w1
    refine ⟨(fun _ => i, fun _ => i), fun h => ?_, Cs + Cn, by positivity, fun ρ => ?_⟩
    · have := hν ((fun _ => i, fun _ => i) : (J → ι) × (J → ι))
      rw [Measure.real, h, ENNReal.toReal_zero] at this
      simp only [pp, pr, prod_const, zero_eq_mul, pow_eq_zero_iff', ne_eq] at this
      tauto
    · obtain ⟨l, l0, k⟩ := H.lip ρ
      refine ⟨2 * l, by positivity, h₀, h00, fun h h0 hh => ⟨fun y y' a b => ?_, fun y a => ?_, fun y y' a b => ?_, fun y =>
          ?_, fun y v => ?_⟩⟩
      · rw [nB_equal hN, nB_equal hN]
        obtain ⟨k1, k2⟩ := k h h0 hh y y' a b
        have e : (s h y + ξ h i y) - (s h y' + ξ h i y') = (s h y - s h y') + (ξ h i y - ξ h i y') := by abel
        rw [e]
        refine (norm_add_le _ _).trans ?_
        linarith [k2 i]
      · rw [KB_equal κ0.le, sub_self, norm_zero]; positivity
      · rw [KB_equal κ0.le, KB_equal κ0.le, sub_self, norm_zero]; positivity
      · rw [nB_equal hN, add_mul]
        exact (norm_add_le _ _).trans (add_le_add (H.gs h h0 hh y) (H.gx h h0 hh i y))
      · rw [KB_equal κ0.le]; exact le_rfl

/-- **The scores near the origin.** The fields agree with smooth ones where `h (1 + |y|²)` is small, and the cut does not act
there. -/
theorem near (H : Scores w U s ξ s₀ ξ₀ h₀ r α ζ Λ cU CU Cs Cn) (h00 : 0 < h₀) (r0 : 0 < r) (κ0 : 0 < κ)
    (κ1 : κ + κ ^ 2 / 16 < 2)
    (Cs0 : 0 ≤ Cs) (Cn0 : 0 ≤ Cn) (hN : 2 ≤ Fintype.card J) :
    ∃ h₁, 0 < h₁ ∧ h₁ ≤ h₀ ∧ ∃ R r', Near s₀ (nB (J := J) ξ₀) (SB ξ₀) s (fun h => nB (ξ h)) (KB κ ξ) h₁ R r' := by
  have g₀ : ∀ y, ‖s₀ y‖ ≤ Cs * (1 + ‖y‖) ∧ ∀ i, ‖ξ₀ i y‖ ≤ Cn * (1 + ‖y‖) := fun y => by
    obtain ⟨h, h0, hh, e1, e2⟩ := H.reach h00 r0 y
    exact ⟨by rw [← e1]; exact H.gs h h0 hh y, fun i => by rw [← e2 i]; exact H.gx h h0 hh i y⟩
  obtain ⟨r', hr⟩ : ∃ r', r' = min (min r 1) (κ / (Cn ^ 2 + 1)) := ⟨_, rfl⟩
  have r'0 : 0 < r' := by rw [hr]; positivity
  have r1 : r' ≤ r := by rw [hr]; exact (min_le_left _ _).trans (min_le_left _ _)
  have r2 : r' ≤ 1 := by rw [hr]; exact (min_le_left _ _).trans (min_le_right _ _)
  have r3 : Cn ^ 2 * r' ≤ κ := by
    have : r' * (Cn ^ 2 + 1) ≤ κ := by rw [← le_div_iff₀ (by positivity), hr]; exact min_le_right _ _
    linarith
  obtain ⟨R, hR⟩ : ∃ R, R = 2 * (Cs + Cn) ^ 2 + Cn ^ 2 + (Cn ^ 2) ^ 2 := ⟨_, rfl⟩
  have R1 : 2 * (Cs + Cn) ^ 2 ≤ R := by rw [hR]; have : 0 ≤ Cn ^ 2 + (Cn ^ 2) ^ 2 := by positivity
                                        linarith
  have R2 : Cn ^ 2 ≤ R := by rw [hR]; have : 0 ≤ 2 * (Cs + Cn) ^ 2 + (Cn ^ 2) ^ 2 := by positivity
                             linarith
  have R3 : (Cn ^ 2) ^ 2 ≤ R := by rw [hR]; have : 0 ≤ 2 * (Cs + Cn) ^ 2 + Cn ^ 2 := by positivity
                                   linarith
  have R0 : 0 ≤ R := (sq_nonneg _).trans R2
  have gr : ∀ {y u v : E}, ‖u‖ ≤ Cs * (1 + ‖y‖) → ‖v‖ ≤ Cn * (1 + ‖y‖) → ‖u + v‖ ^ 2 ≤ R * (1 + ‖y‖ ^ 2) := fun {y u v} a b =>
      by
    refine (sq_grow (C := Cs + Cn) (y := y) ?_).trans (by gcongr)
    rw [add_mul]; exact (norm_add_le _ _).trans (add_le_add a b)
  have D := fun (h : ℝ) (h0 : 0 < h) (hh : h ≤ h₀) (b : (J → ι) × (J → ι)) (y v : E) =>
    Kx_diss (S := fun a y => Rb (fun i => ξ h i y) 1 a) (h := h) (b := b) (y := y) (A := Cn ^ 2 * (1 + ‖y‖ ^ 2))
        (fun a => Rb_sy)
      (fun a => Rb_nn hN) (fun a x => est_top hN (fun i => H.gx h h0 hh i y) a x) (by positivity) κ0 κ1 v
  refine ⟨min h₀ 1, by positivity, min_le_left _ _, R, r', R0, min_le_right _ _, r'0, r2, fun h => msr H h, fun h h0 hh y hy =>
      ?_,
    fun h h0 hh b y hy => ?_, fun h h0 hh b y hy => ?_, fun h h0 hh b y => ?_, fun h h0 hh b y v => ?_, fun b y => ?_,
        fun b y => ?_⟩
  · exact (H.eqs h h0 (hh.trans (min_le_left _ _)) y (hy.trans r1)).1
  · have := (H.eqs h h0 (hh.trans (min_le_left _ _)) y (hy.trans r1)).2
    simp only [nB, this]
  · have e := (H.eqs h h0 (hh.trans (min_le_left _ _)) y (hy.trans r1)).2
    have hA : h ^ 2 * (Cn ^ 2 * (1 + ‖y‖ ^ 2)) ≤ κ := by
      have h1 : h ≤ 1 := hh.trans (min_le_right _ _)
      calc _ = h * (Cn ^ 2 * (h * (1 + ‖y‖ ^ 2))) := by ring
        _ ≤ 1 * (Cn ^ 2 * r') := by gcongr
        _ ≤ κ := by linarith
    have k := Kx_near (S := fun a y => Rb (fun i => ξ h i y) 1 a) (h := h) (b := b) (y := y) (A := Cn ^ 2 * (1 + ‖y‖ ^ 2))
        (by positivity)
      (fun a => Rb_sy) (fun a => Rb_nn hN) (fun a x => est_top hN (fun i => H.gx h h0 (hh.trans (min_le_left _ _)) i y) a x) hA
    have e' : SB ξ₀ b y = (1 / 2 : ℝ) • (Rb (fun i => ξ h i y) 1 b.1 + Rb (fun i => ξ h i y) 1 b.2) := by simp only [SB, e]
    rw [e']
    refine k.trans ?_
    calc _ = (Cn ^ 2) ^ 2 * h ^ 4 * (1 + ‖y‖ ^ 2) ^ 2 := by ring
      _ ≤ _ := by gcongr
  · exact gr (H.gs h h0 (hh.trans (min_le_left _ _)) y) (nv_le hN (fun i => H.gx h h0 (hh.trans (min_le_left _ _)) i y) b)
  · exact (D h h0 (hh.trans (min_le_left _ _)) b y v).2.2
  · exact gr (g₀ y).1 (nv_le hN (g₀ y).2 b)
  · have n : ∀ a : J → ι, ‖Rb (fun i => ξ₀ i y) 1 a‖ ≤ Cn ^ 2 * (1 + ‖y‖ ^ 2) := fun a =>
      nn_norm (by positivity) Rb_sy (Rb_nn hN) (est_top hN (g₀ y).2 a)
    rw [SB, norm_smul, norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have k := (norm_add_le (Rb (fun i => ξ₀ i y) 1 b.1) (Rb (fun i => ξ₀ i y) 1 b.2)).trans (add_le_add (n b.1) (n b.2))
    have : Cn ^ 2 * (1 + ‖y‖ ^ 2) ≤ R * (1 + ‖y‖ ^ 2) := by gcongr
    linarith

/-- A field with bounded derivatives is slow. -/
theorem force_sc {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → G} (sm : ContDiff ℝ ∞ f) {M : ℕ → ℝ}
    (hM : ∀ i, 1 ≤ i → ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ M i) : SC (Nz : E × E → ℝ) fun z => f z.1 := by
  have V0 : ∀ z : E × E, 0 ≤ Nz z := quadN.nonneg
  refine SC_pos V0 sm (GaussIBP.slow_sq V0 (C := 2 * ‖f 0‖ ^ 2 + 2 * M 1 ^ 2) (by positivity) fun z => ?_) hM
  have a : ‖f z.1‖ ≤ ‖f 0‖ + M 1 * ‖z.1‖ := by
    have := lip_of sm (hM 1 le_rfl) z.1 0
    rw [sub_zero] at this
    linarith [norm_sub_norm_le (f z.1) (f 0)]
  have b := fst_le z
  have c := V0 z
  have m : (M 1 * ‖z.1‖) ^ 2 ≤ M 1 ^ 2 * Nz z := by rw [mul_pow]; gcongr
  calc _ ≤ (‖f 0‖ + M 1 * ‖z.1‖) ^ 2 := by gcongr
    _ ≤ 2 * ‖f 0‖ ^ 2 + 2 * (M 1 * ‖z.1‖) ^ 2 := by nlinarith [sq_nonneg (‖f 0‖ - M 1 * ‖z.1‖)]
    _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg ‖f 0‖) c, sq_nonneg (M 1)]

/-- **The smooth fields** satisfy the conditions of the expansion. -/
theorem alg [MeasurableSpace (J → ι)] {ν : Measure ((J → ι) × (J → ι))} (hN : 2 ≤ Fintype.card J) (w0 : ∀ i, 0 ≤ w i)
    (w1 : ∑ i, w i = 1) (hν : ∀ b, ν.real {b} = pp (pr w) b) {S₀ : ℕ → ℝ} {Sx : ι → ℕ → ℝ} (hs : Force s₀ S₀)
    (hx : ∀ i, Force (ξ₀ i) (Sx i)) (m0 : ∀ y, ∑ i, w i • ξ₀ i y = 0) :
    Alg Nz {0} s₀ (nB (J := J) ξ₀) (SB ξ₀) ν := by
  have V0 : ∀ z : E × E, 0 ≤ Nz z := quadN.nonneg
  have x : ∀ i, SC (Nz : E × E → ℝ) fun z => ξ₀ i z.1 := fun i => force_sc (hx i).smooth (hx i).bound
  have a : ∀ a : J → ι, SC (Nz : E × E → ℝ) fun z => av (fun i => ξ₀ i z.1) a := fun a =>
      (SC.sum univ V0 fun j _ => x (a j)).smul _
  have d : ∀ (a' : J → ι) j, SC (Nz : E × E → ℝ) fun z => ξ₀ (a' j) z.1 - av (fun i => ξ₀ i z.1) a' := fun a' j => by
    have := (x (a' j)).add ((a a').smul (-1))
    simpa only [neg_smul, one_smul, ← sub_eq_add_neg] using this
  have q : ∀ (a' : J → ι) j, SC (Nz : E × E → ℝ) fun z => (innerSL ℝ (ξ₀ (a' j) z.1 - av (fun i => ξ₀ i z.1) a')).smulRight
      (ξ₀ (a' j) z.1 - av (fun i => ξ₀ i z.1) a') := fun a' j =>
    SC.app (SC.clm V0 (StrongDual.smulRightL ℝ E E) (SC.clm V0 (innerSL ℝ) (d a' j))) (d a' j)
  have b : ∀ a' : J → ι, SC (Nz : E × E → ℝ) fun z => Rb (fun i => ξ₀ i z.1) 1 a' := fun a' =>
    ((SC.sum univ V0 fun j _ => q a' j).smul (1 ^ 2 / (Fintype.card J * (Fintype.card J - 1)))).smul (1 / 2)
  have B := fun y => batch_ok (E := E) (Γ := (∅ : Set E)) (S := fun (a : J → ι) _ => Rb (fun i => ξ₀ i y) 1 a)
      (v := fun a _ => av (fun i => ξ₀ i y) a)
    (fun _ => half_batch (h := 1) w0 w1 (m0 y) hN) one_pos (fun _ => BD.const _) (fun _ => BD.const _)
        (fun _ g hg => absurd hg (Set.notMem_empty g))
    (fun _ g hg => absurd hg (Set.notMem_empty g)) hν
  refine ⟨force_sc hs.smooth hs.bound, fun b' => ((a b'.1).add (a b'.2)).smul _, fun b' => ((b b'.1).add (b b'.2)).smul _,
    fun g hg y => by rw [Set.mem_singleton_iff.mp hg, add_zero], fun _ g hg y => by rw [Set.mem_singleton_iff.mp hg, add_zero],
    fun _ g hg y => by rw [Set.mem_singleton_iff.mp hg, add_zero], fun y => ?_, fun y v => ?_⟩
  · obtain ⟨M, h₀, R, k⟩ := B y
    exact k.mean 0
  · obtain ⟨M, h₀, R, k⟩ := B y
    exact k.cov 0 v

end space

end RTS.GrowData
