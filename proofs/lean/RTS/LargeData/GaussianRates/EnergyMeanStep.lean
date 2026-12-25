import RTS.LargeData.GaussianRates.EnergyOneStep

/-!
# The mean energy after one step (paper: `prop:near-gauss`)

`work` averages `GsrWork.step_en` over the refresh vector (`GsrPhi.gau`) and the batch (`GsrPhi.one`): the mean of the cut square of the energy decreases by a
multiple of `min En R · |v|²` and increases by at most `Υ En + 1.5 n₁² Z + Υ² / 45`.
-/

open Finset Real MeasureTheory Measure ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.GsrMean

open RateEnergy RatePair ChainStep GsrPhi GsrWork

/-- The numerical part. `N = |v|²`, `u` is the potential, `q` the mean loss of the damping. -/
theorem fin_work {R u N κ k σ2 a Z n₁ d C₀ Υ q w : ℝ} (R0 : 0 ≤ R) (u0 : 0 ≤ u) (N0 : 0 ≤ N) (hk : k = κ * (1 + σ2 / 4)) (k1 : 3 / 8 ≤ κ) (k2 : κ ≤ 1 / 2)
    (s0 : 0 ≤ σ2) (s1 : σ2 ≤ 3 / 4) (a0 : 0 ≤ a) (d1 : 1 ≤ d) (C0 : 0 ≤ C₀) (C1 : C₀ ≤ 0.5625 * σ2) (hΥ : Υ = 49 * Z + 11.4 * σ2 * d)
    (hq : 0.6 * a * N ≤ q) (w0 : 0 ≤ w) (hw : w ≤ Z) :
    ph R (u + κ * N) - 1 / 2 * κ * min (u + κ * N) R * q + (98 * κ * (u + κ * N) + 6 * κ ^ 2 * n₁ ^ 2 + 20.4 * σ2 * κ) * w +
        2 * (u + κ * N) * (C₀ * d) + 10.2 * σ2 * (u + κ * N) + 3 * C₀ ^ 2 * (d * (d + 2)) ≤
      ph R (u + k * N) - 3 / 32 * (σ2 + a) * (min (u + k * N) R * N) + Υ * (u + k * N) + (1.5 * n₁ ^ 2 * Z + Υ ^ 2 / 45) := by
  have Z0 := w0.trans hw
  have κ0 : 0 ≤ κ := by linarith
  obtain ⟨T, hT⟩ : ∃ T, T = u + κ * N := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = u + k * N := ⟨_, rfl⟩
  have FT : F - T = κ * σ2 / 4 * N := by rw [hF, hT, hk]; ring
  have T0 : 0 ≤ T := by rw [hT]; positivity
  have TF : T ≤ F := by have : 0 ≤ κ * σ2 / 4 * N := by positivity
                        linarith
  have F0 := T0.trans TF
  have F1 : F ≤ 19 / 16 * T := by
    have a1 : κ * σ2 / 4 * N ≤ 3 / 16 * (κ * N) := by
      have : κ * N * σ2 ≤ κ * N * (3 / 4) := by gcongr
      linarith
    have : κ * N ≤ T := by rw [hT]; linarith
    linarith
  rw [← hT, ← hF]
  have cut := ph_cut R0 T0 TF
  have ps := ps_cut R0 T0 TF
  obtain ⟨f, hf⟩ : ∃ f, f = min F R := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = min T R := ⟨_, rfl⟩
  have f0 : 0 ≤ f := by rw [hf]; exact le_min F0 R0
  have τ0 : 0 ≤ τ := by rw [hτ]; exact le_min T0 R0
  rw [← hf] at cut
  rw [← hf, ← hτ] at ps
  rw [← hf, ← hτ]
  have fτ : f ≤ 19 / 16 * τ := by
    rcases T0.eq_or_lt with t | t
    · have : F = 0 := le_antisymm (by linarith) F0
      have : f ≤ 0 := by rw [hf, this]; exact min_le_left _ _
      linarith
    · refine le_of_mul_le_mul_left ?_ t
      have := mul_le_mul_of_nonneg_right F1 τ0
      linarith
  -- the loss
  have l1 : 3 / 32 * σ2 * (f * N) ≤ f * (F - T) := by
    rw [FT]
    have : 0 ≤ σ2 * (f * N) := by positivity
    have := mul_le_mul_of_nonneg_right k1 this
    linarith
  have l2 : 3 / 32 * a * (f * N) ≤ 1 / 2 * κ * τ * q := by
    have j0 : 0 ≤ a * N := by positivity
    calc 3 / 32 * a * (f * N) = 3 / 32 * f * (a * N) := by ring
      _ ≤ 3 / 32 * (19 / 16 * τ) * (a * N) := by gcongr
      _ ≤ 1 / 2 * (3 / 8) * τ * (0.6 * (a * N)) := by have : 0 ≤ τ * (a * N) := by positivity
                                                      linarith
      _ ≤ 1 / 2 * κ * τ * q := by gcongr; linarith
  -- the gain
  have g1 : 98 * κ * T * w ≤ 49 * Z * T := by
    have : κ * (T * w) ≤ 1 / 2 * (T * Z) := by gcongr
    linarith
  have g2 : 2 * T * (C₀ * d) ≤ 1.125 * σ2 * d * T := by
    have : C₀ * (d * T) ≤ 0.5625 * σ2 * (d * T) := by gcongr
    linarith
  have g3 : 10.2 * σ2 * T ≤ 10.2 * σ2 * d * T := by
    have : σ2 * T * 1 ≤ σ2 * T * d := by gcongr
    linarith
  have g4 : 6 * κ ^ 2 * n₁ ^ 2 * w ≤ 1.5 * n₁ ^ 2 * Z := by
    have : κ ^ 2 ≤ 1 / 4 := by nlinarith
    calc _ = 6 * (κ ^ 2 * (n₁ ^ 2 * w)) := by ring
      _ ≤ 6 * (1 / 4 * (n₁ ^ 2 * Z)) := by gcongr
      _ = _ := by ring
  have sd : 0 ≤ σ2 * d * T := by positivity
  have g5 : 20.4 * σ2 * κ * w + 3 * C₀ ^ 2 * (d * (d + 2)) ≤ Υ ^ 2 / 45 := by
    have e1 : 20.4 * σ2 * κ * w ≤ 10.2 * (σ2 * d * Z) := by
      calc _ = 20.4 * (κ * (σ2 * 1 * w)) := by ring
        _ ≤ 20.4 * (1 / 2 * (σ2 * d * Z)) := by gcongr
        _ = _ := by ring
    have e2 : 3 * C₀ ^ 2 * (d * (d + 2)) ≤ 2.85 * (σ2 * d) ^ 2 := by
      have : d * (d + 2) ≤ 3 * d ^ 2 := by nlinarith
      calc _ ≤ 3 * (0.5625 * σ2) ^ 2 * (3 * d ^ 2) := by gcongr
        _ = 2.84765625 * (σ2 * d) ^ 2 := by ring
        _ ≤ _ := by have := sq_nonneg (σ2 * d); linarith
    rw [hΥ]
    have : 0 ≤ σ2 * d * Z := by positivity
    nlinarith [sq_nonneg (σ2 * d), sq_nonneg Z]
  have g6 : Υ * T ≤ Υ * F := by
    have : 0 ≤ Υ := by rw [hΥ]; positivity
    gcongr
  have g7 : Υ * T = 49 * Z * T + 11.4 * σ2 * d * T := by rw [hΥ]; ring
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {U : E → ℝ} {s : E → E} {H : E →L[ℝ] E} {m : E} {M h c σ : ℝ}
variable {B : Type*} [Fintype B] {n : B → E → E} {K : B → E → E →L[ℝ] E}

/-- **The mean of the cut square of the energy after a step.** -/
theorem work (P : Pot U s H m M h c) (c2 : 1 / 2 ≤ c) (c1 : c ≤ 1) (hσ : σ ^ 2 = 1 - c ^ 2) {p : B → ℝ} (p0 : ∀ b, 0 ≤ p b) (p1 : ∑ b, p b = 1)
    (mean : ∀ y, ∑ b, p b • n b y = 0) (firm : ∀ b y v, ‖K b y v‖ ^ 2 ≤ ⟪K b y v, v⟫) {Z n₁ a : ℝ} (hZ : ∀ y, ∑ b, p b * ‖h • n b y‖ ^ 2 ≤ Z)
    (hn : ∀ b y, ‖h • n b y‖ ≤ n₁) (ha : ∀ y v, 0.6 * a * ‖v‖ ^ 2 ≤ ∑ b, p b * ⟪v - K b y v, v⟫) (a0 : 0 ≤ a)
    (d1 : (1 : ℝ) ≤ Module.finrank ℝ E) {Υ : ℝ} (hΥ : Υ = 49 * Z + 11.4 * σ ^ 2 * Module.finrank ℝ E) {R : ℝ} (R0 : 0 ≤ R) (z : E × E) :
    ∑ b, p b * ∫ ζ, ph R (En U (kc c) h (Fs s n K h c σ (z, (b, ζ)))) ∂stdGaussian E ≤
      ph R (En U (kc c) h z) - 3 / 32 * (σ ^ 2 + a) * (min (En U (kc c) h z) R * ‖z.2‖ ^ 2) + Υ * En U (kc c) h z +
        (1.5 * n₁ ^ 2 * Z + Υ ^ 2 / 45) := by
  obtain ⟨k1, k2, k3, k4, k5⟩ := kc_num c2 c1 hσ
  have M0 := P.M0
  have hM := P.hM
  have w0 : 0 ≤ M * h ^ 2 := by positivity
  obtain ⟨y, hy⟩ : ∃ y, y = mid h z := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = z.2 := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = (1 + c) / 4 := ⟨_, rfl⟩
  obtain ⟨C₀, hC⟩ : ∃ C₀, C₀ = σ ^ 2 * (kc c + M * h ^ 2 / 8) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = Module.finrank ℝ E := ⟨_, rfl⟩
  rw [← hκ] at k1 k2 k3 k4
  rw [← hd] at d1 hΥ
  have κ0 : 0 ≤ κ := by linarith
  have C0 : 0 ≤ C₀ := by rw [hC]; have : 0 ≤ kc c := by linarith
                         positivity
  have C1 : C₀ ≤ 0.5625 * σ ^ 2 := by
    rw [hC]
    have : kc c + M * h ^ 2 / 8 ≤ 0.5625 := by linarith
    calc _ ≤ σ ^ 2 * 0.5625 := by gcongr
      _ = _ := by ring
  have u0 := P.U0 y
  obtain ⟨T, hT⟩ : ∃ T, T = U y + κ * ‖v‖ ^ 2 := ⟨_, rfl⟩
  have one_b : ∀ b, ∫ ζ, ph R (En U (kc c) h (Fs s n K h c σ (z, (b, ζ)))) ∂stdGaussian E ≤
      (ph R T + 2 * T * (C₀ * d) + 10.2 * σ ^ 2 * T + 3 * C₀ ^ 2 * (d * (d + 2))) - 1 / 2 * κ * min T R * ⟪v - K b y v, v⟫ +
        (4 * κ * min T R + 20.4 * σ ^ 2 * κ) * ⟪v, h • n b y⟫ + (98 * κ * T + 6 * κ ^ 2 * n₁ ^ 2 + 20.4 * σ ^ 2 * κ) * ‖h • n b y‖ ^ 2 := fun b => by
    have st := fun ζ => step_en (n := n) (K := K) P (by linarith : 0 ≤ c) c1 hσ z b ζ
    rw [← hy, ← hv, ← hκ, ← hC] at st
    have nx : ‖K b y v + h • n b y‖ ^ 2 = ‖K b y v‖ ^ 2 + (2 * ⟪K b y v, h • n b y⟫ + ‖h • n b y‖ ^ 2) := by rw [norm_add_sq_real]; ring
    have g := gau (C₀ := C₀) (S₀ := U y + κ * ‖K b y v‖ ^ 2) (X := κ * (2 * ⟪K b y v, h • n b y⟫ + ‖h • n b y‖ ^ 2)) R0
      (Bv s M h c σ y ((K b y v + h • n b y) + h • s y)) (fun ζ => (st ζ).1) (fun ζ => (st ζ).2.trans (le_of_eq (by rw [nx]; ring)))
    have o := one R0 u0 κ0 (mul_nonneg C0 (by linarith : 0 ≤ d)) (firm b y v) (hn b y)
    have Bb := Bv_le P c2 c1 hσ y (K b y v + h • n b y)
    rw [← hκ] at Bb
    have n2 : ‖K b y v + h • n b y‖ ^ 2 ≤ ‖v‖ ^ 2 + 2 * ‖h • n b y‖ ^ 2 + 2 * ⟪v, h • n b y⟫ := by
      have f := firm b y v
      have e := norm_add_sq_real (K b y v - v) (h • n b y)
      have e2 := norm_sub_sq_real (K b y v - v) (h • n b y)
      have e3 := norm_sub_sq_real (K b y v) v
      have e4 : ⟪K b y v - v, h • n b y⟫ = ⟪K b y v, h • n b y⟫ - ⟪v, h • n b y⟫ := inner_sub_left _ _ _
      have e5 := sq_nonneg ‖K b y v - v - h • n b y‖
      rw [nx]
      nlinarith
    have Bc : 3 * ‖Bv s M h c σ y ((K b y v + h • n b y) + h • s y)‖ ^ 2 ≤
        10.2 * σ ^ 2 * T + 20.4 * σ ^ 2 * κ * ‖h • n b y‖ ^ 2 + 20.4 * σ ^ 2 * κ * ⟪v, h • n b y⟫ := by
      calc _ ≤ 3 * (3.4 * σ ^ 2 * (U y + κ * ‖K b y v + h • n b y‖ ^ 2)) := by gcongr
        _ ≤ 3 * (3.4 * σ ^ 2 * (U y + κ * (‖v‖ ^ 2 + 2 * ‖h • n b y‖ ^ 2 + 2 * ⟪v, h • n b y⟫))) := by gcongr
        _ = _ := by rw [hT]; ring
    rw [← hd] at g
    rw [← hT] at o
    linarith
  have m0 : ∑ b, p b * ⟪v, h • n b y⟫ = 0 := by
    have : ∑ b, p b * ⟪v, h • n b y⟫ = h * ⟪v, ∑ b, p b • n b y⟫ := by
      rw [inner_sum, mul_sum]; exact sum_congr rfl fun b _ => by rw [inner_smul_right, inner_smul_right]; ring
    rw [this, mean, inner_zero_right, mul_zero]
  have sum : ∀ x₀ x₁ x₂ x₃ : ℝ, ∑ b, p b * (x₀ - x₁ * ⟪v - K b y v, v⟫ + x₂ * ⟪v, h • n b y⟫ + x₃ * ‖h • n b y‖ ^ 2) =
      x₀ - x₁ * (∑ b, p b * ⟪v - K b y v, v⟫) + x₃ * ∑ b, p b * ‖h • n b y‖ ^ 2 := fun x₀ x₁ x₂ x₃ => by
    have e : ∀ b, p b * (x₀ - x₁ * ⟪v - K b y v, v⟫ + x₂ * ⟪v, h • n b y⟫ + x₃ * ‖h • n b y‖ ^ 2) =
        x₀ * p b - x₁ * (p b * ⟪v - K b y v, v⟫) + x₂ * (p b * ⟪v, h • n b y⟫) + x₃ * (p b * ‖h • n b y‖ ^ 2) := fun b => by ring
    simp only [e]
    rw [sum_add_distrib, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum, p1, m0]; ring
  refine (sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (one_b b) (p0 b)).trans ?_
  rw [sum]
  have s1 : σ ^ 2 ≤ 3 / 4 := by rw [hσ]; nlinarith
  have f := fin_work (n₁ := n₁) R0 u0 (sq_nonneg ‖v‖) k1 k2 k3 (sq_nonneg σ) s1 a0 d1 C0 C1 hΥ (ha y v)
    (sum_nonneg fun b _ => mul_nonneg (p0 b) (sq_nonneg _)) (hZ y)
  rw [← hT] at f
  have En_eq : En U (kc c) h z = U y + kc c * ‖v‖ ^ 2 := by rw [En, hy, hv]
  rw [En_eq, ← hv]
  linarith

end RTS.GsrMean
