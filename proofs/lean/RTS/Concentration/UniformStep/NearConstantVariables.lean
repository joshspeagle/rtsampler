import Mathlib

/-!
# Random variables that stay close to a number (`lem:unif-step`, used for `thm:uniform`)

`Near P ε K f a` says that the bounded random variable `f` has mean `a + O(ε)` and centred moments `E (f - a)^{2j} = O(ε^j)`. The
class is stable under functions with a second-order expansion and under conditioning.
-/

open MeasureTheory Real

namespace RTS.DstarNear

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}

structure Near (P : Measure Ω) (ε : ℝ) (K : ℕ → ℝ) (f : Ω → ℝ) (a : ℝ) : Prop where
  meas : Measurable f
  bdd : ∃ B, ∀ ω, |f ω| ≤ B
  mean : |∫ ω, f ω ∂P - a| ≤ K 0 * ε
  mom : ∀ j, j ≠ 0 → ∫ ω, (f ω - a) ^ (2 * j) ∂P ≤ K j * ε ^ j

theorem integrable_bdd [IsFiniteMeasure P] {f : Ω → ℝ} (mf : Measurable f) (h : ∃ B, ∀ ω, |f ω| ≤ B) : Integrable f P := by
  obtain ⟨B, hB⟩ := h
  exact (integrable_const B).mono' mf.aestronglyMeasurable (.of_forall hB)

theorem Near.integrable [IsFiniteMeasure P] {ε a : ℝ} {K : ℕ → ℝ} {f : Ω → ℝ} (h : Near P ε K f a) : Integrable f P :=
  integrable_bdd h.meas h.bdd

theorem bdd_pow {f : Ω → ℝ} {a : ℝ} (h : ∃ B, ∀ ω, |f ω| ≤ B) (j : ℕ) : ∃ B, ∀ ω, |(f ω - a) ^ j| ≤ B := by
  obtain ⟨B, hB⟩ := h
  refine ⟨(B + |a|) ^ j, fun ω => ?_⟩
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add (hB ω) le_rfl)) j

theorem Near.integrable_pow [IsFiniteMeasure P] {ε a : ℝ} {K : ℕ → ℝ} {f : Ω → ℝ} (h : Near P ε K f a) (j : ℕ) :
    Integrable (fun ω => (f ω - a) ^ j) P :=
  integrable_bdd ((h.meas.sub_const a).pow_const j) (bdd_pow h.bdd j)

theorem Near.mean_le {ε a : ℝ} {K : ℕ → ℝ} {f : Ω → ℝ} (h : Near P ε K f a) : ∫ ω, f ω ∂P ≤ a + K 0 * ε := by
  linarith [(abs_le.mp h.mean).2]

theorem Near.sq_le {ε a : ℝ} {K : ℕ → ℝ} {f : Ω → ℝ} (h : Near P ε K f a) : ∫ ω, (f ω - a) ^ 2 ∂P ≤ K 1 * ε := by
  simpa using h.mom 1 one_ne_zero

/-- A larger scale. -/
def Ks (C : ℝ) (K : ℕ → ℝ) (j : ℕ) : ℝ := if j = 0 then C * |K 0| else C ^ j * |K j|

theorem Ks_nonneg {C : ℝ} (C0 : 0 ≤ C) (K : ℕ → ℝ) (j : ℕ) : 0 ≤ Ks C K j := by unfold Ks; split_ifs <;> positivity

theorem Near.scale {ε ε' a C : ℝ} {K : ℕ → ℝ} {f : Ω → ℝ} (h : Near P ε K f a) (e0 : 0 ≤ ε) (he : ε ≤ C * ε') :
    Near P ε' (Ks C K) f a := by
  refine ⟨h.meas, h.bdd, h.mean.trans ?_, fun j hj => (h.mom j hj).trans ?_⟩
  · calc K 0 * ε ≤ |K 0| * (C * ε') := mul_le_mul (le_abs_self _) he e0 (abs_nonneg _)
      _ = _ := by simp only [Ks, ↓reduceIte]; ring
  · calc K j * ε ^ j ≤ |K j| * (C * ε') ^ j :=
          mul_le_mul (le_abs_self _) (pow_le_pow_left₀ e0 he j) (pow_nonneg e0 j) (abs_nonneg _)
      _ = _ := by simp only [Ks, if_neg hj, mul_pow]; ring

/-! ### Stability -/

noncomputable def Kb (C : ℝ) (M : ℕ → ℝ) (j : ℕ) : ℝ := if j = 0 then C * M 1 else C ^ j * M j

/-- A linear term of mean zero and a remainder of the size of a square. -/
theorem near_of_expand [IsProbabilityMeasure P] {f L G : Ω → ℝ} {a ε C : ℝ} {M : ℕ → ℝ} (mf : Measurable f)
    (bf : ∃ B, ∀ ω, |f ω| ≤ B) (iG : ∀ j, Integrable (fun ω => G ω ^ j) P) (hG : ∀ j, ∫ ω, G ω ^ j ∂P ≤ M j)
    (iL : Integrable L P) (L0 : ∫ ω, L ω ∂P = 0) (ε0 : 0 ≤ ε) (C0 : 0 ≤ C) (h1 : ∀ ω, |f ω - a - L ω| ≤ C * ε * G ω)
    (h2 : ∀ ω, (f ω - a) ^ 2 ≤ C * ε * G ω) : Near P ε (Kb C M) f a := by
  have i1 : Integrable G P := by simpa using iG 1
  have m1 : ∫ ω, G ω ∂P ≤ M 1 := by simpa using hG 1
  have fi := integrable_bdd (P := P) mf bf
  refine ⟨mf, bf, ?_, fun j hj => ?_⟩
  · have e : ∫ ω, f ω ∂P - a = ∫ ω, (f ω - a - L ω) ∂P := by
      have ia : Integrable (fun ω => f ω - a) P := fi.sub (integrable_const a)
      rw [integral_sub ia iL, L0, integral_sub fi (integrable_const a)]; simp
    rw [e]
    calc |∫ ω, (f ω - a - L ω) ∂P| ≤ ∫ ω, |f ω - a - L ω| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ ω, C * ε * G ω ∂P := integral_mono_of_nonneg (.of_forall fun ω => abs_nonneg _) (i1.const_mul _) (.of_forall h1)
      _ = C * ε * ∫ ω, G ω ∂P := integral_const_mul _ _
      _ ≤ C * ε * M 1 := by gcongr
      _ = _ := by simp only [Kb, ↓reduceIte]; ring
  · calc ∫ ω, (f ω - a) ^ (2 * j) ∂P ≤ ∫ ω, (C * ε) ^ j * G ω ^ j ∂P := by
          refine integral_mono_of_nonneg (.of_forall fun ω => ?_) ((iG j).const_mul _) (.of_forall fun ω => ?_)
          · simp only [Pi.zero_apply, pow_mul]; positivity
          · simp only [pow_mul]; rw [← mul_pow]; exact pow_le_pow_left₀ (sq_nonneg _) (h2 ω) j
      _ = (C * ε) ^ j * ∫ ω, G ω ^ j ∂P := integral_const_mul _ _
      _ ≤ (C * ε) ^ j * M j := by gcongr; exact hG j
      _ = _ := by simp only [Kb, if_neg hj, mul_pow]; ring

noncomputable def Kc (C : ℝ) (K : ℕ → ℝ) (j : ℕ) : ℝ := if j = 0 then C * (K 0 + K 1) else C ^ (2 * j) * K j

/-- A function with a second-order expansion. -/
theorem Near.comp [IsProbabilityMeasure P] {f g : Ω → ℝ} {a b ε C m : ℝ} {K : ℕ → ℝ} (h : Near P ε K f a) (mg : Measurable g)
    (hm : |m| ≤ C) (h1 : ∀ ω, |g ω - b - m * (f ω - a)| ≤ C * (f ω - a) ^ 2)
    (h2 : ∀ ω, |g ω - b| ≤ C * |f ω - a|) : Near P ε (Kc C K) g b := by
  have C0 : 0 ≤ C := (abs_nonneg _).trans hm
  have bg : ∃ B, ∀ ω, |g ω| ≤ B := by
    obtain ⟨B, hB⟩ := bdd_pow (a := a) h.bdd 1
    refine ⟨C * B + |b|, fun ω => ?_⟩
    have a1 := h2 ω
    have a2 := hB ω
    rw [pow_one] at a2
    have a3 := abs_add_le (g ω - b) b
    rw [sub_add_cancel] at a3
    have := mul_le_mul_of_nonneg_left a2 C0
    linarith
  have fi := h.integrable
  have gi := integrable_bdd (P := P) mg bg
  have qi := h.integrable_pow 2
  refine ⟨mg, bg, ?_, fun j hj => ?_⟩
  · have fa : Integrable (fun ω => m * (f ω - a)) P := (fi.sub (integrable_const a)).const_mul m
    have ga : Integrable (fun ω => g ω - b) P := gi.sub (integrable_const b)
    have e : ∫ ω, g ω ∂P - b = ∫ ω, (g ω - b - m * (f ω - a)) ∂P + m * (∫ ω, f ω ∂P - a) := by
      rw [integral_sub ga fa, integral_sub gi (integrable_const b), integral_const_mul, integral_sub fi (integrable_const a)]
      simp
    rw [e]
    have t1 : |∫ ω, (g ω - b - m * (f ω - a)) ∂P| ≤ C * (K 1 * ε) := by
      calc _ ≤ ∫ ω, |g ω - b - m * (f ω - a)| ∂P := abs_integral_le_integral_abs
        _ ≤ ∫ ω, C * (f ω - a) ^ 2 ∂P :=
            integral_mono_of_nonneg (.of_forall fun ω => abs_nonneg _) (qi.const_mul _) (.of_forall h1)
        _ = C * ∫ ω, (f ω - a) ^ 2 ∂P := integral_const_mul _ _
        _ ≤ _ := by gcongr; exact h.sq_le
    have t2 : |m * (∫ ω, f ω ∂P - a)| ≤ C * (K 0 * ε) := by
      rw [abs_mul]; exact mul_le_mul hm h.mean (abs_nonneg _) C0
    refine (abs_add_le _ _).trans ((add_le_add t1 t2).trans (le_of_eq ?_))
    simp only [Kc, ↓reduceIte]; ring
  · calc ∫ ω, (g ω - b) ^ (2 * j) ∂P ≤ ∫ ω, C ^ (2 * j) * (f ω - a) ^ (2 * j) ∂P := by
          refine integral_mono_of_nonneg (.of_forall fun ω => ?_) ((h.integrable_pow _).const_mul _) (.of_forall fun ω => ?_)
          · simp only [Pi.zero_apply, pow_mul]; positivity
          · have k := pow_le_pow_left₀ (abs_nonneg _) (h2 ω) (2 * j)
            rw [mul_pow, pow_mul |g ω - b|, pow_mul |f ω - a|, sq_abs, sq_abs, ← pow_mul, ← pow_mul] at k
            exact k
      _ = C ^ (2 * j) * ∫ ω, (f ω - a) ^ (2 * j) ∂P := integral_const_mul _ _
      _ ≤ C ^ (2 * j) * (K j * ε ^ j) := by gcongr; exact h.mom j hj
      _ = _ := by simp only [Kc, if_neg hj]; ring

noncomputable def Kp (K K' : ℕ → ℝ) (j : ℕ) : ℝ := if j = 0 then K 0 + K' 0 else 4 ^ j * (K j + K' j)

theorem pow_two_mul_add (x y : ℝ) (j : ℕ) : (x + y) ^ (2 * j) ≤ 4 ^ j * (x ^ (2 * j) + y ^ (2 * j)) := by
  have x0 : 0 ≤ x ^ (2 * j) := by rw [pow_mul]; positivity
  have y0 : 0 ≤ y ^ (2 * j) := by rw [pow_mul]; positivity
  have k : ∀ z : ℝ, x ^ 2 ≤ z ^ 2 → y ^ 2 ≤ z ^ 2 → (x + y) ^ (2 * j) ≤ 4 ^ j * z ^ (2 * j) := fun z h1 h2 => by
    rw [pow_mul, pow_mul z, ← mul_pow]
    exact pow_le_pow_left₀ (sq_nonneg _) (by nlinarith [sq_nonneg (x - y)]) j
  rcases le_total (x ^ 2) (y ^ 2) with h | h
  · exact (k y h le_rfl).trans (by gcongr; linarith)
  · exact (k x le_rfl h).trans (by gcongr; linarith)

/-- Two stages: `F` is near `a ω` given the first variable, and `a` is near `a₀`. -/
theorem Near.prod [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {F : Ω × Ω' → ℝ} {a : Ω → ℝ} {a₀ ε : ℝ}
    {K K' : ℕ → ℝ} (mF : Measurable F) (bF : ∃ B, ∀ p, |F p| ≤ B) (h : ∀ ω, Near P' ε K (fun ω' => F (ω, ω')) (a ω))
    (h' : Near P ε K' a a₀) : Near (P.prod P') ε (Kp K K') F a₀ := by
  have iF := integrable_bdd (P := P.prod P') mF bF
  refine ⟨mF, bF, ?_, fun j hj => ?_⟩
  · rw [integral_prod _ iF]
    have i1 : Integrable (fun ω => ∫ ω', F (ω, ω') ∂P') P := iF.integral_prod_left
    have ia := h'.integrable
    have e : ∫ ω, ∫ ω', F (ω, ω') ∂P' ∂P - a₀ = ∫ ω, (∫ ω', F (ω, ω') ∂P' - a ω) ∂P + (∫ ω, a ω ∂P - a₀) := by
      rw [integral_sub i1 ia]; ring
    rw [e]
    have t1 : |∫ ω, (∫ ω', F (ω, ω') ∂P' - a ω) ∂P| ≤ K 0 * ε := by
      calc _ ≤ ∫ ω, |∫ ω', F (ω, ω') ∂P' - a ω| ∂P := abs_integral_le_integral_abs
        _ ≤ ∫ _ω, K 0 * ε ∂P :=
            integral_mono_of_nonneg (.of_forall fun ω => abs_nonneg _) (integrable_const _) (.of_forall fun ω => (h ω).mean)
        _ = _ := by simp
    refine (abs_add_le _ _).trans ((add_le_add t1 h'.mean).trans (le_of_eq ?_))
    simp only [Kp, ↓reduceIte]; ring
  · have iq := integrable_bdd (P := P.prod P') ((mF.sub_const a₀).pow_const (2 * j)) (bdd_pow bF (2 * j))
    rw [integral_prod _ iq]
    have i1 : Integrable (fun ω => ∫ ω', (F (ω, ω') - a₀) ^ (2 * j) ∂P') P := iq.integral_prod_left
    have i2 := h'.integrable_pow (2 * j)
    calc ∫ ω, ∫ ω', (F (ω, ω') - a₀) ^ (2 * j) ∂P' ∂P ≤ ∫ ω, 4 ^ j * (K j * ε ^ j + (a ω - a₀) ^ (2 * j)) ∂P := by
          refine integral_mono i1 (((integrable_const _).add i2).const_mul _) fun ω => ?_
          have i3 := (h ω).integrable_pow (2 * j)
          calc ∫ ω', (F (ω, ω') - a₀) ^ (2 * j) ∂P' ≤
                ∫ ω', 4 ^ j * ((F (ω, ω') - a ω) ^ (2 * j) + (a ω - a₀) ^ (2 * j)) ∂P' := by
                refine integral_mono (integrable_bdd ((mF.comp measurable_prodMk_left).sub_const a₀ |>.pow_const _)
                  (bdd_pow (by obtain ⟨B, hB⟩ := bF; exact ⟨B, fun ω' => hB (ω, ω')⟩) _))
                  ((i3.add (integrable_const _)).const_mul _) fun ω' => ?_
                have := pow_two_mul_add (F (ω, ω') - a ω) (a ω - a₀) j
                rwa [sub_add_sub_cancel] at this
            _ = 4 ^ j * (∫ ω', (F (ω, ω') - a ω) ^ (2 * j) ∂P' + (a ω - a₀) ^ (2 * j)) := by
                rw [integral_const_mul, integral_add i3 (integrable_const _)]; simp
            _ ≤ _ := by gcongr; exact (h ω).mom j hj
      _ = 4 ^ j * (K j * ε ^ j + ∫ ω, (a ω - a₀) ^ (2 * j) ∂P) := by
          rw [integral_const_mul, integral_add (integrable_const _) i2]; simp
      _ ≤ 4 ^ j * (K j * ε ^ j + K' j * ε ^ j) := by gcongr; exact h'.mom j hj
      _ = _ := by simp only [Kp, if_neg hj]; ring

/-- A variable that does not depend on the second stage. -/
theorem Near.fst [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {f : Ω → ℝ} {a ε : ℝ} {K : ℕ → ℝ} (h : Near P ε K f a) :
    Near (P.prod P') ε K (fun p => f p.1) a := by
  obtain ⟨B, hB⟩ := h.bdd
  refine ⟨h.meas.comp measurable_fst, ⟨B, fun p => hB p.1⟩, ?_, fun j hj => ?_⟩
  · have := integral_fun_fst (μ := P) (ν := P') f
    rw [this]; simpa using h.mean
  · have := integral_fun_fst (μ := P) (ν := P') fun ω => (f ω - a) ^ (2 * j)
    rw [this]; simpa using h.mom j hj

end RTS.DstarNear
