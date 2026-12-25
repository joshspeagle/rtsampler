import RTS.Concentration.GeneralCovariance.CovNoiseMoments
import RTS.Concentration.UniformStep.FarDriftCosh

/-!
# The Lyapunov function at large radius with a small weight in the middle range
(`ass:C`, constants that do not depend on the step)

`LL Φ = |Y| + Φ(t)`, where `Y` is the position in the middle of the drift and `t` the cosine between `Y` and the direction. The
function `Ph C₂ C₃ t = C₂ ((t - 1/4)₊)² + C₃ ((t + 1/2)₊)²` with a small `C₃` lets a full refresh raise `LL` only a little.
-/

open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace

namespace RTS.StepURadial

open Sampler NoisyStep DstarNear DstarTurn DstarRadial DstarIncr

/-- What the estimates of one step use about the function of the cosine. -/
structure Rd (Φ : ℝ → ℝ) (L : ℝ) : Prop where
  mono : Monotone Φ
  nn : ∀ t, 0 ≤ Φ t
  le : ∀ t ≤ 1, Φ t ≤ L
  lip : ∀ x ≤ 1, ∀ y ≤ 1, |Φ y - Φ x| ≤ L * |y - x|
  ex : ∀ x ≤ 1, ∃ s, |s| ≤ L ∧ ∀ y, Φ y - Φ x ≤ s * (y - x) + L * (y - x) ^ 2

theorem Rd.L0 {Φ : ℝ → ℝ} {L : ℝ} (h : Rd Φ L) : 0 ≤ L := (h.nn 0).trans (h.le 0 zero_le_one)

noncomputable def Ph (C₂ C₃ t : ℝ) : ℝ := C₂ * ph (t - 3 / 4) + C₃ * ph t

theorem rd_Ph {C₂ C₃ : ℝ} (h2 : 0 ≤ C₂) (h3 : 0 ≤ C₃) : Rd (Ph C₂ C₃) (3 * (C₂ + C₃)) := by
  refine ⟨fun a b hab => ?_, fun t => ?_, fun t ht => ?_, fun x hx y hy => ?_, fun x hx => ?_⟩
  · unfold Ph
    have k1 := mul_le_mul_of_nonneg_left (ph_mono (by linarith : a - 3 / 4 ≤ b - 3 / 4)) h2
    have k2 := mul_le_mul_of_nonneg_left (ph_mono hab) h3
    linarith
  · unfold Ph; have := ph_nonneg (t - 3 / 4); have := ph_nonneg t; positivity
  · unfold Ph
    have k1 := mul_le_mul_of_nonneg_left (ph_le (by linarith : t - 3 / 4 ≤ 1)) h2
    have k2 := mul_le_mul_of_nonneg_left (ph_le ht) h3
    linarith
  · have k1 := ph_lip (by linarith : x - 3 / 4 ≤ 1) (by linarith : y - 3 / 4 ≤ 1)
    have k2 := ph_lip hx hy
    rw [show y - 3 / 4 - (x - 3 / 4) = y - x by ring] at k1
    rw [show Ph C₂ C₃ y - Ph C₂ C₃ x = C₂ * (ph (y - 3 / 4) - ph (x - 3 / 4)) + C₃ * (ph y - ph x) by unfold Ph; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg h2, abs_of_nonneg h3]
    have k3 := mul_le_mul_of_nonneg_left k1 h2
    have k4 := mul_le_mul_of_nonneg_left k2 h3
    linarith
  · obtain ⟨a1, a2⟩ := ph_slope (by linarith : x - 3 / 4 ≤ 1)
    obtain ⟨b1, b2⟩ := ph_slope hx
    refine ⟨C₂ * (2 * max (x - 3 / 4 + 1 / 2) 0) + C₃ * (2 * max (x + 1 / 2) 0), ?_, fun y => ?_⟩
    · rw [abs_of_nonneg (by positivity)]
      have k3 := mul_le_mul_of_nonneg_left a2 h2
      have k4 := mul_le_mul_of_nonneg_left b2 h3
      linarith
    · have k1 := (abs_le.mp (ph_expand (x - 3 / 4) (y - 3 / 4))).2
      have k2 := (abs_le.mp (ph_expand x y)).2
      rw [show y - 3 / 4 - (x - 3 / 4) = y - x by ring] at k1
      have k3 := mul_le_mul_of_nonneg_left k1 h2
      have k4 := mul_le_mul_of_nonneg_left k2 h3
      have k5 : 0 ≤ (C₂ + C₃) * (y - x) ^ 2 := by positivity
      unfold Ph; linarith

/-! ### One step of the radius and of the cosine -/

section geom
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Φ : ℝ → ℝ} {L : ℝ}

noncomputable def LL (Φ : ℝ → ℝ) (Y : E) (u : Dir E) : ℝ := ‖Y‖ + Φ (⟪Y, (u : E)⟫ / ‖Y‖)

theorem LL_ge (hΦ : Rd Φ L) (Y : E) (u : Dir E) : ‖Y‖ ≤ LL Φ Y u := le_add_of_nonneg_right (hΦ.nn _)

theorem LL_le (hΦ : Rd Φ L) (Y : E) (u : Dir E) : LL Φ Y u ≤ ‖Y‖ + L :=
  add_le_add le_rfl (hΦ.le _ ((le_abs_self _).trans (cos_le Y u)))

theorem LL_step (hΦ : Rd Φ L) {Y : E} {e₁ e₂ : Dir E} {h : ℝ} (hY : 4 ≤ ‖Y‖) (h0 : 0 < h) (h1 : h ≤ 1) :
    LL Φ (Y + (h / 2) • (e₁ : E) + (h / 2) • (e₂ : E)) e₂ ≤
      ‖Y‖ + h / 2 * (⟪‖Y‖⁻¹ • Y, (e₁ : E)⟫ + ⟪‖Y‖⁻¹ • Y, (e₂ : E)⟫) + Φ ⟪‖Y‖⁻¹ • Y, (e₂ : E)⟫ +
        (2 * L + 1) * (h / ‖Y‖) := by
  obtain ⟨g1, g2⟩ := geom (e₁ := e₁) (e₂ := e₂) hY h0 h1
  have c1 := cos_le (Y + (h / 2) • (e₁ : E) + (h / 2) • (e₂ : E)) e₂
  have c2 : ⟪‖Y‖⁻¹ • Y, (e₂ : E)⟫ ≤ 1 := by
    have := cos_le Y e₂
    rw [real_inner_smul_left, ← div_eq_inv_mul]; exact (le_abs_self _).trans this
  have h3 := (le_abs_self _).trans (hΦ.lip _ c2 _ ((le_abs_self _).trans c1))
  have h5 := mul_le_mul_of_nonneg_left g2 hΦ.L0
  have e : L * (2 * h / ‖Y‖) = 2 * L * (h / ‖Y‖) := by ring
  unfold LL; linarith

end geom

/-! ### The increment without noise -/

/-- The increment of `LL` when the cosine after the kick is `τ` and the refresh multiplies it by `ρ₀`. -/
noncomputable def Bv (h ρ₀ : ℝ) (Φ : ℝ → ℝ) (t q τ : ℝ) : ℝ := h / 2 * (1 + ρ₀) * τ + (Φ (ρ₀ * τ) - Φ t) + q

section Bv
variable {h ρ₀ C₂ C₃ t q τ m : ℝ}

/-- Unless the cosine grows beyond `1/4`, the first part of `Ph` does not raise the increment. -/
theorem Bv_low (r0 : 0 < ρ₀) (r1 : ρ₀ ≤ 1) (hC : 0 ≤ C₂) (hτ : τ ≤ t ∨ τ ≤ 1 / 4) :
    Bv h ρ₀ (Ph C₂ C₃) t q τ ≤ Bf h ρ₀ C₃ t q τ := by
  have key : ph (ρ₀ * τ - 3 / 4) ≤ ph (t - 3 / 4) := by
    have A : τ ≤ 1 / 4 → ph (ρ₀ * τ - 3 / 4) ≤ ph (t - 3 / 4) := fun h => by
      have : ρ₀ * τ ≤ 1 / 4 := by
        rcases le_total 0 τ with h' | h'
        · nlinarith
        · have := mul_nonpos_of_nonneg_of_nonpos r0.le h'; linarith
      rw [ph_zero (by linarith)]; exact ph_nonneg _
    rcases hτ with h | h
    · rcases le_total τ (1 / 4) with h1 | h1
      · exact A h1
      · refine ph_mono ?_
        nlinarith
    · exact A h
  have := mul_le_mul_of_nonneg_left key hC
  unfold Bv Bf Ph; linarith

theorem Bv_up (h0 : 0 < h) (r0 : 0 < ρ₀) (r1 : ρ₀ ≤ 1) (hC : 0 ≤ C₂) (hC3 : 0 ≤ C₃) (hq : q ≤ h / 16) (t1 : 1 / 2 ≤ t)
    (τ1 : τ ≤ 1) (hm : 0 ≤ m) (m1 : m ≤ 1 / 4) (hτ : τ ≤ t - m) (hCm : 5 * h ≤ C₂ * m) :
    Bv h ρ₀ (Ph C₂ C₃) t q τ ≤ -(h / 8) := by
  have a1 : ρ₀ * τ ≤ t - m := by
    rcases le_total 0 τ with h | h
    · have : ρ₀ * τ ≤ 1 * τ := by gcongr
      linarith
    · have := mul_nonpos_of_nonneg_of_nonpos r0.le h; linarith
  have a2 : ph (ρ₀ * τ - 3 / 4) - ph (t - 3 / 4) ≤ -(m / 4) := by
    have h2 := ph_mono (by linarith : ρ₀ * τ - 3 / 4 ≤ t - m - 3 / 4)
    rw [ph_of_nonneg (by linarith : -(1 / 2) ≤ t - m - 3 / 4)] at h2
    rw [ph_of_nonneg (by linarith : -(1 / 2) ≤ t - 3 / 4)]
    nlinarith [mul_nonneg hm (by linarith : 0 ≤ t - 1 / 2), mul_nonneg hm (by linarith : 0 ≤ 1 / 4 - m)]
  have a3 : h / 2 * (1 + ρ₀) * τ ≤ h := by
    have : (1 + ρ₀) * τ ≤ 2 := by nlinarith
    nlinarith
  have a4 := mul_le_mul_of_nonneg_left a2 hC
  have a5 := mul_le_mul_of_nonneg_left (ph_mono (by linarith : ρ₀ * τ ≤ t)) hC3
  unfold Bv Ph; linarith

theorem Bv_le {Φ : ℝ → ℝ} {L : ℝ} (hΦ : Rd Φ L) (h0 : 0 < h) (r0 : 0 < ρ₀) (r1 : ρ₀ ≤ 1) (hq : q ≤ h / 16) (τ1 : τ ≤ 1) :
    Bv h ρ₀ Φ t q τ ≤ 2 * h + L := by
  have a1 : ρ₀ * τ ≤ 1 := by nlinarith
  have a2 := hΦ.le _ a1
  have a4 := hΦ.nn t
  have a3 : (1 + ρ₀) * τ ≤ 2 := by nlinarith
  have a5 := mul_le_mul_of_nonneg_left a3 (by linarith : 0 ≤ h / 2)
  unfold Bv; linarith

/-- The increment after a large kick when the direction points away from the origin. -/
theorem Bv_big {n g N : ℝ} (h0 : 0 < h) (r0 : 0 < ρ₀) (r1 : ρ₀ ≤ 1) (hC : 0 ≤ C₂) (hC3 : 0 ≤ C₃) (hq : q ≤ h / 16)
    (t1 : 1 / 2 ≤ t) (t2 : t ≤ 1) (τ1 : τ ≤ 1) (hn : 0 ≤ n) (hn1 : n ≤ 1 / 1024) (hg : 0 ≤ g) (gN : g ≤ N) (nN : n ≤ N)
    (hτ : τ ≤ t - n / 16 + 5000 * g) :
    Bv h ρ₀ (Ph C₂ C₃) t q τ ≤ 2 * h - C₂ / 32 * n + 15000 * (C₂ + C₃) * g + (C₂ + C₃) * (6 * 10 ^ 7) * N ^ 2 := by
  obtain ⟨e, he⟩ : ∃ e, e = -(n / 16) + 5000 * g := ⟨_, rfl⟩
  have a1 : ρ₀ * τ ≤ t + e := by
    rw [he]
    rcases le_total 0 τ with h | h
    · have : ρ₀ * τ ≤ 1 * τ := by gcongr
      linarith
    · have := mul_nonpos_of_nonneg_of_nonpos r0.le h; linarith
  have g2 : g ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ hg gN 2
  have n2 : n ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ hn nN 2
  have k3 : e ^ 2 ≤ 6 * 10 ^ 7 * N ^ 2 := by rw [he]; nlinarith [sq_nonneg (n / 16 + 5000 * g)]
  have lo : -(1 / 32) ≤ e := by rw [he]; linarith
  have a2 : ph (ρ₀ * τ - 3 / 4) - ph (t - 3 / 4) ≤ -(n / 32) + 15000 * g + 6 * 10 ^ 7 * N ^ 2 := by
    have h2 := ph_mono (by linarith : ρ₀ * τ - 3 / 4 ≤ t + e - 3 / 4)
    rw [ph_of_nonneg (by linarith : -(1 / 2) ≤ t + e - 3 / 4)] at h2
    rw [ph_of_nonneg (by linarith : -(1 / 2) ≤ t - 3 / 4)]
    have e1 : (t + e - 3 / 4 + 1 / 2) ^ 2 - (t - 3 / 4 + 1 / 2) ^ 2 =
        (2 * t - 1 / 2) * (-(n / 16)) + (2 * t - 1 / 2) * (5000 * g) + e ^ 2 := by rw [he]; ring
    have k1 : (2 * t - 1 / 2) * (-(n / 16)) ≤ -(n / 32) := by nlinarith
    have k2 : (2 * t - 1 / 2) * (5000 * g) ≤ 15000 * g := by nlinarith
    linarith
  have a2' : ph (ρ₀ * τ) - ph t ≤ 15000 * g + 6 * 10 ^ 7 * N ^ 2 := by
    have h2 := ph_mono a1
    rw [ph_of_nonneg (by linarith : -(1 / 2) ≤ t + e)] at h2
    rw [ph_of_nonneg (by linarith : -(1 / 2) ≤ t)]
    have e1 : (t + e + 1 / 2) ^ 2 - (t + 1 / 2) ^ 2 =
        (2 * t + 1) * (-(n / 16)) + (2 * t + 1) * (5000 * g) + e ^ 2 := by rw [he]; ring
    have k1 : (2 * t + 1) * (-(n / 16)) ≤ 0 := by nlinarith
    have k2 : (2 * t + 1) * (5000 * g) ≤ 15000 * g := by nlinarith
    linarith
  have a3 : (1 + ρ₀) * τ ≤ 2 := by nlinarith
  have a4 := mul_le_mul_of_nonneg_left a2 hC
  have a4' := mul_le_mul_of_nonneg_left a2' hC3
  have a5 := mul_le_mul_of_nonneg_left a3 (by linarith : 0 ≤ h / 2)
  unfold Bv Ph; linarith

end Bv

/-! ### Variables that are near a number -/

noncomputable def Cl (L : ℝ) (K : ℕ → ℝ) : ℝ := (1 + L) * |K 0| + L * |K 1| + 2 * (1 + L ^ 2) * |K 1|

theorem Cl_nonneg {L : ℝ} (hL : 0 ≤ L) (K : ℕ → ℝ) : 0 ≤ Cl L K := by unfold Cl; positivity

/-- The linear part and the change of `Φ` for a variable that is near a number. -/
theorem near_incr {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ} {a ε α L c : ℝ}
    {Φ : ℝ → ℝ} (hΦ : Rd Φ L) {K : ℕ → ℝ} (h : Near P ε K f a) (ε0 : 0 ≤ ε) (f1 : ∀ ω, f ω ≤ 1) (a1 : a ≤ 1) (c0 : 0 ≤ c)
    (c1 : c ≤ 1) (hα : |α| ≤ 1) :
    Bd P (fun ω => α * (f ω - a) + (Φ (c * f ω) - Φ (c * a))) (Cl L K * ε) (Cl L K * ε) := by
  have hL := hΦ.L0
  have ca : ∀ x : ℝ, x ≤ 1 → c * x ≤ 1 := fun x hx => by nlinarith
  have q := h.integrable_pow 2
  have i0 : Integrable (fun ω => f ω - a) P := h.integrable.sub (integrable_const _)
  have mX : Measurable fun ω => α * (f ω - a) + (Φ (c * f ω) - Φ (c * a)) :=
    ((h.meas.sub_const a).const_mul α).add ((hΦ.mono.measurable.comp (h.meas.const_mul c)).sub_const _)
  have lip : ∀ ω, |Φ (c * f ω) - Φ (c * a)| ≤ L * |f ω - a| := fun ω => by
    refine (hΦ.lip _ (ca a a1) _ (ca _ (f1 ω))).trans (mul_le_mul_of_nonneg_left ?_ hL)
    rw [← mul_sub, abs_mul, abs_of_nonneg c0]
    exact mul_le_of_le_one_left (abs_nonneg _) c1
  have sq : ∀ ω, (α * (f ω - a) + (Φ (c * f ω) - Φ (c * a))) ^ 2 ≤ 2 * (1 + L ^ 2) * (f ω - a) ^ 2 := fun ω => by
    have h1 : (α * (f ω - a)) ^ 2 ≤ (f ω - a) ^ 2 := by
      rw [mul_pow]; refine mul_le_of_le_one_left (sq_nonneg _) ?_
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hα
    have h2 : (Φ (c * f ω) - Φ (c * a)) ^ 2 ≤ L ^ 2 * (f ω - a) ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) (lip ω) 2
      rwa [mul_pow, sq_abs, sq_abs] at this
    calc _ ≤ 2 * ((α * (f ω - a)) ^ 2 + (Φ (c * f ω) - Φ (c * a)) ^ 2) := by
            nlinarith [sq_nonneg (α * (f ω - a) - (Φ (c * f ω) - Φ (c * a)))]
      _ ≤ _ := by linarith
  have i2 : Integrable (fun ω => (α * (f ω - a) + (Φ (c * f ω) - Φ (c * a))) ^ 2) P := by
    refine (q.const_mul (2 * (1 + L ^ 2))).mono' (mX.pow_const 2).aestronglyMeasurable (.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact sq ω
  have i1 : Integrable (fun ω => α * (f ω - a) + (Φ (c * f ω) - Φ (c * a))) P := by
    refine ((integrable_const 1).add i2).mono' mX.aestronglyMeasurable (.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]
    have := sq_abs (α * (f ω - a) + (Φ (c * f ω) - Φ (c * a)))
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (|α * (f ω - a) + (Φ (c * f ω) - Φ (c * a))| - 1)]
  obtain ⟨s, sL, hs⟩ := hΦ.ex _ (ca a a1)
  have hm := h.mean.trans (mul_le_mul_of_nonneg_right (le_abs_self _) ε0)
  have hq := h.sq_le.trans (mul_le_mul_of_nonneg_right (le_abs_self _) ε0)
  have k0 : 0 ≤ |K 0| * ε := by positivity
  have k1 : 0 ≤ |K 1| * ε := by positivity
  refine ⟨i1, i2, ?_, ?_⟩
  · have il : Integrable (fun ω => (α + s * c) * (f ω - a)) P := i0.const_mul _
    have iq : Integrable (fun ω => L * (f ω - a) ^ 2) P := q.const_mul _
    have pt : ∀ ω, α * (f ω - a) + (Φ (c * f ω) - Φ (c * a)) ≤ (α + s * c) * (f ω - a) + L * (f ω - a) ^ 2 :=
      fun ω => by
        have h1 := hs (c * f ω)
        have h2 : (c * f ω - c * a) ^ 2 ≤ (f ω - a) ^ 2 := by
          rw [← mul_sub, mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ c0 c1)
        have h3 := mul_le_mul_of_nonneg_left h2 hL
        have e : s * (c * f ω - c * a) = s * c * (f ω - a) := by ring
        rw [e] at h1; linarith
    calc _ ≤ ∫ ω, ((α + s * c) * (f ω - a) + L * (f ω - a) ^ 2) ∂P := integral_mono i1 (il.add iq) pt
      _ = (α + s * c) * (∫ ω, f ω ∂P - a) + L * ∫ ω, (f ω - a) ^ 2 ∂P := by
          rw [integral_add il iq, integral_const_mul, integral_const_mul, integral_sub h.integrable (integrable_const _)]; simp
      _ ≤ (1 + L) * (|K 0| * ε) + L * (|K 1| * ε) := by
          have b1 : |α + s * c| ≤ 1 + L := by
            refine (abs_add_le _ _).trans (add_le_add hα ?_)
            rw [abs_mul, abs_of_nonneg c0]
            exact (mul_le_of_le_one_right (abs_nonneg _) c1).trans sL
          have b2 := mul_le_mul b1 hm (abs_nonneg _) (by positivity)
          rw [← abs_mul] at b2
          have b3 := mul_le_mul_of_nonneg_left hq hL
          linarith [le_abs_self ((α + s * c) * (∫ ω, f ω ∂P - a))]
      _ ≤ _ := by
          have : 0 ≤ 2 * (1 + L ^ 2) * (|K 1| * ε) := by positivity
          unfold Cl; linarith
  · calc _ ≤ ∫ ω, 2 * (1 + L ^ 2) * (f ω - a) ^ 2 ∂P := integral_mono i2 (q.const_mul _) sq
      _ = 2 * (1 + L ^ 2) * ∫ ω, (f ω - a) ^ 2 ∂P := integral_const_mul _ _
      _ ≤ 2 * (1 + L ^ 2) * (|K 1| * ε) := by gcongr
      _ ≤ _ := by
          have : 0 ≤ (1 + L) * (|K 0| * ε) + L * (|K 1| * ε) := by positivity
          unfold Cl; linarith

end RTS.StepURadial
