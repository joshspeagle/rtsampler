import RTS.LargeData.ReferencePath.TwoRunMeans
import RTS.LargeData.ReferencePath.CorrectedPosition

/-!
# Fourth moments in one step (paper: `thm:large-data`)

* `quart`, `quart_move`: the fourth power of the norm of a sum;
* `vel`, `vel1`, `vel0`: the fourth moment of the velocity after one step of the chain and of the reference chain. The damping shrinks it by the factor `1 - α / 4`;
* `pos`: the fourth moment of the corrected position of the reference chain. It grows by a multiple of `e ^ 2`.

`BigMom` iterates these bounds.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal

namespace RTS.BigMomStep

open BigDefs BigCorr RateEnergy
open RatePair (vk)
open ChainStep (mid)

/-! ### Fourth powers -/

theorem quad (x y : ℝ) {η : ℝ} (η0 : 0 < η) : (x + y) ^ 2 ≤ (1 + η) * x ^ 2 + (1 + 1 / η) * y ^ 2 := by
  have k : (1 + η) * x ^ 2 + (1 + 1 / η) * y ^ 2 - (x + y) ^ 2 = (η * x - y) ^ 2 / η := by field_simp; ring
  have : 0 ≤ (η * x - y) ^ 2 / η := by positivity
  linarith

/-- The fourth power of a sum. The first term gets a factor close to one. -/
theorem quart (x y : ℝ) {η : ℝ} (η0 : 0 < η) : (x + y) ^ 4 ≤ (1 + η) ^ 3 * x ^ 4 + (1 + 1 / η) ^ 3 * y ^ 4 := by
  have a := quad x y η0
  have b := quad ((1 + η) * x ^ 2) ((1 + 1 / η) * y ^ 2) η0
  calc (x + y) ^ 4 = ((x + y) ^ 2) ^ 2 := by ring
    _ ≤ ((1 + η) * x ^ 2 + (1 + 1 / η) * y ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) a 2
    _ ≤ _ := b.trans (le_of_eq (by ring))

theorem quart8 (x y : ℝ) : (x + y) ^ 4 ≤ 8 * (x ^ 4 + y ^ 4) := by
  have := quart x y one_pos
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The fourth power of the norm after a small move** `X` and a smaller move `-d`. The term linear in `X` is kept. -/
theorem quart_move {P X d : E} {e κ v a t : ℝ} (e0 : 0 < e) (e1 : e ≤ 1) (κ1 : 1 ≤ κ) (v0 : 0 ≤ v) (t0 : 0 ≤ t)
    (hX : ‖X‖ ≤ κ * e * (1 + v + t)) (hd : ‖d‖ ≤ κ * e ^ 2 * a) :
    ‖P + X - d‖ ^ 4 ≤ (1 + 1600 * κ ^ 4 * e ^ 2) * ‖P‖ ^ 4 + 4 * (1 + e ^ 2) ^ 3 * ‖P‖ ^ 2 * ⟪P, X⟫ +
      1600 * κ ^ 4 * e ^ 2 * (1 + v ^ 4 + a ^ 4 + t ^ 4) := by
  obtain ⟨q, hq⟩ : ∃ q, q = ‖P‖ := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = ‖X‖ := ⟨_, rfl⟩
  obtain ⟨i, hi⟩ : ∃ i, i = ⟪P, X⟫ := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = e ^ 2 := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = 1 + v ^ 4 + t ^ 4 := ⟨_, rfl⟩
  have q0 : 0 ≤ q := hq ▸ norm_nonneg _
  have x0 : 0 ≤ x := hx ▸ norm_nonneg _
  have g0 : 0 < g := by rw [hg]; positivity
  have g1 : g ≤ 1 := by rw [hg]; exact pow_le_one₀ e0.le e1
  have W1 : 1 ≤ W := by rw [hW]; have := pow_nonneg v0 4; have := pow_nonneg t0 4; linarith
  have ix : |i| ≤ q * x := by rw [hi, hq, hx]; exact abs_real_inner_le_norm P X
  obtain ⟨i1, i2⟩ := abs_le.mp ix
  have κ2 : 1 ≤ κ ^ 2 := one_le_pow₀ κ1
  have κ4 : κ ^ 2 ≤ κ ^ 4 := pow_le_pow_right₀ κ1 (by norm_num)
  -- the square of the move
  obtain ⟨w, hw⟩ : ∃ w, w = (1 + v + t) ^ 2 := ⟨_, rfl⟩
  have w0 : 0 ≤ w := by rw [hw]; positivity
  have ww : w ^ 2 ≤ 27 * W := by
    have h1 : w ≤ 3 * (1 + v ^ 2 + t ^ 2) := by rw [hw]; nlinarith [sq_nonneg (1 - v), sq_nonneg (1 - t), sq_nonneg (v - t)]
    have h2 : (1 + v ^ 2 + t ^ 2) ^ 2 ≤ 3 * W := by
      rw [hW]; nlinarith [sq_nonneg (1 - v ^ 2), sq_nonneg (1 - t ^ 2), sq_nonneg (v ^ 2 - t ^ 2)]
    calc w ^ 2 ≤ (3 * (1 + v ^ 2 + t ^ 2)) ^ 2 := pow_le_pow_left₀ w0 h1 2
      _ = 9 * (1 + v ^ 2 + t ^ 2) ^ 2 := by ring
      _ ≤ _ := by linarith
  have xx : x ^ 2 ≤ κ ^ 2 * g * w := by
    calc x ^ 2 ≤ (κ * e * (1 + v + t)) ^ 2 := pow_le_pow_left₀ x0 (hx ▸ hX) 2
      _ = _ := by rw [hg, hw]; ring
  -- the first move
  have m1 : ‖P + X‖ ^ 4 ≤ (1 + 4 * κ ^ 2 * g) * q ^ 4 + 4 * q ^ 2 * i + 189 * κ ^ 4 * g * W := by
    have k0 : ‖P + X‖ ^ 2 = q ^ 2 + 2 * i + x ^ 2 := by rw [hq, hx, hi]; exact norm_add_sq_real P X
    have k1 : ‖P + X‖ ^ 4 ≤ q ^ 4 + 4 * q ^ 2 * i + 8 * (q ^ 2 * x ^ 2) + 3 * (x ^ 2) ^ 2 := by
      have r1 : i ^ 2 ≤ q ^ 2 * x ^ 2 := by rw [← mul_pow]; exact sq_le_sq' i1 i2
      have r2 : 4 * (i * x ^ 2) ≤ 2 * (q ^ 2 * x ^ 2) + 2 * (x ^ 2) ^ 2 := by
        have := mul_le_mul_of_nonneg_right i2 (sq_nonneg x)
        nlinarith [mul_nonneg (sq_nonneg x) (sq_nonneg (q - x))]
      calc ‖P + X‖ ^ 4 = (‖P + X‖ ^ 2) ^ 2 := by ring
        _ = q ^ 4 + 4 * q ^ 2 * i + 4 * i ^ 2 + 2 * (q ^ 2 * x ^ 2) + 4 * (i * x ^ 2) + (x ^ 2) ^ 2 := by rw [k0]; ring
        _ ≤ _ := by linarith
    have k2 : q ^ 2 * x ^ 2 ≤ κ ^ 2 * g * (q ^ 4 / 2 + 27 * W / 2) := by
      calc q ^ 2 * x ^ 2 ≤ q ^ 2 * (κ ^ 2 * g * w) := by gcongr
        _ = κ ^ 2 * g * (q ^ 2 * w) := by ring
        _ ≤ _ := by gcongr; nlinarith [sq_nonneg (q ^ 2 - w)]
    have k3 : (x ^ 2) ^ 2 ≤ κ ^ 4 * g * (27 * W) := by
      calc (x ^ 2) ^ 2 ≤ (κ ^ 2 * g * w) ^ 2 := pow_le_pow_left₀ (sq_nonneg x) xx 2
        _ = κ ^ 4 * (g * g) * w ^ 2 := by ring
        _ ≤ κ ^ 4 * (g * 1) * (27 * W) := by gcongr
        _ = _ := by ring
    have k4 : κ ^ 2 * g * W ≤ κ ^ 4 * g * W := by gcongr
    nlinarith
  -- the second move
  have m2 : ‖P + X - d‖ ^ 4 ≤ (1 + g) ^ 3 * ‖P + X‖ ^ 4 + 8 * κ ^ 4 * g * a ^ 4 := by
    have k1 : ‖P + X - d‖ ^ 4 ≤ (‖P + X‖ + ‖d‖) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 4
    have k2 : (1 + 1 / g) ^ 3 * ‖d‖ ^ 4 ≤ 8 * κ ^ 4 * g * a ^ 4 := by
      have : 1 + 1 / g ≤ 2 / g := by rw [le_div_iff₀ g0]; field_simp; linarith
      calc _ ≤ (2 / g) ^ 3 * (κ * e ^ 2 * a) ^ 4 := by gcongr
        _ = _ := by rw [← hg]; field_simp; ring
    exact k1.trans ((quart ‖P + X‖ ‖d‖ g0).trans (by linarith))
  have g3 : (1 + g) ^ 3 ≤ 1 + 7 * g := by nlinarith [mul_nonneg g0.le (sub_nonneg.2 g1), mul_nonneg (mul_nonneg g0.le g0.le) (sub_nonneg.2 g1)]
  have m3 := mul_le_mul_of_nonneg_left m1 (show 0 ≤ (1 + g) ^ 3 by positivity)
  have q4 : 0 ≤ q ^ 4 := by positivity
  have r1 : (1 + g) ^ 3 * ((1 + 4 * κ ^ 2 * g) * q ^ 4) ≤ (1 + 1600 * κ ^ 4 * g) * q ^ 4 := by
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ q4
    calc (1 + g) ^ 3 * (1 + 4 * κ ^ 2 * g) ≤ (1 + 7 * g) * (1 + 4 * κ ^ 2 * g) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg (sq_nonneg κ) g0.le) (sub_nonneg.2 g1), mul_nonneg g0.le (sub_nonneg.2 κ2), mul_nonneg g0.le (sub_nonneg.2 κ4)]
  have r2 : (1 + g) ^ 3 * (189 * κ ^ 4 * g * W) ≤ 1600 * κ ^ 4 * g * W := by
    have : (1 + g) ^ 3 ≤ 8 := by linarith
    calc _ ≤ 8 * (189 * κ ^ 4 * g * W) := by gcongr
      _ ≤ _ := by
        have : 0 ≤ κ ^ 4 * g * W := by positivity
        linarith
  have r3 : 8 * κ ^ 4 * g * a ^ 4 ≤ 1600 * κ ^ 4 * g * a ^ 4 := by
    have : 0 ≤ κ ^ 4 * g * a ^ 4 := by positivity
    linarith
  rw [← hg, ← hq, ← hi]
  have e4 : 1 + v ^ 4 + a ^ 4 + t ^ 4 = W + a ^ 4 := by rw [hW]; ring
  rw [e4]
  calc _ ≤ _ := m2
    _ ≤ _ := by linarith

/-! ### The velocity -/

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {B : Type*} [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
variable {p : B → ℝ} {H : E →L[ℝ] E} {s : E → E} {n : B → E → E} {K : B → E → E →L[ℝ] E} {m q₀ : E} {h c σ e C α : ℝ}
variable {ν : Measure B} [IsProbabilityMeasure ν]

/-- **The fourth moment of the velocity after one step**, for a kick `K_b v + r_b` with `‖r_b‖ ≤ ρ`. The dimension is `D`, and `E ‖ζ‖ ^ 4 = D (D + 2)`. -/
theorem vel (D : Cmp p H s n K m q₀ h c σ e C α) (hν : ∀ b, ν.real {b} = p b) (y v : E) {r : B → E} {ρ : ℝ} (hr : ∀ b, ‖r b‖ ≤ ρ) :
    ∫⁻ o : B × E, ENNReal.ofReal (‖c • (K o.1 y v + r o.1) + σ • o.2‖ ^ 4) ∂ν.prod (stdGaussian E) ≤
      ENNReal.ofReal ((1 - α / 4) * ‖v‖ ^ 4 + 8 * (1 + 6 / α) ^ 3 * (ρ ^ 4 + Module.finrank ℝ E * (Module.finrank ℝ E + 2))) := by
  have a0 := D.α0
  have a1 := D.α1
  have c0 := D.c0
  have c1 := D.c1
  have s0 := D.σ0
  have s1 := (σ_le D).1
  obtain ⟨L, hL⟩ : ∃ L, L = 8 * (1 + 6 / α) ^ 3 := ⟨_, rfl⟩
  have L0 : 0 ≤ L := by rw [hL]; positivity
  have pt : ∀ b (ζ : E), ‖c • (K b y v + r b) + σ • ζ‖ ^ 4 ≤ ((1 + α / 6) ^ 3 * ‖K b y v‖ ^ 4 + L * ρ ^ 4) + ⟪(0 : E), ζ⟫ + 0 * ‖ζ‖ ^ 2 + L * ‖ζ‖ ^ 4 := fun b ζ => by
    have ρ0 : 0 ≤ ρ := (norm_nonneg _).trans (hr b)
    have k1 : ‖c • (K b y v + r b) + σ • ζ‖ ≤ ‖K b y v‖ + (ρ + ‖ζ‖) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, norm_eq_abs, norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ c), abs_of_nonneg s0]
      have h1 : c * ‖K b y v + r b‖ ≤ ‖K b y v‖ + ρ :=
        (mul_le_of_le_one_left (norm_nonneg _) c1).trans ((norm_add_le _ _).trans (by linarith [hr b]))
      have h2 : σ * ‖ζ‖ ≤ ‖ζ‖ := mul_le_of_le_one_left (norm_nonneg _) s1
      linarith
    have k2 := quart ‖K b y v‖ (ρ + ‖ζ‖) (show 0 < α / 6 by positivity)
    have k3 := quart8 ρ ‖ζ‖
    have k4 : 1 / (α / 6) = 6 / α := by field_simp
    rw [k4] at k2
    have k5 : (1 + 6 / α) ^ 3 * (ρ + ‖ζ‖) ^ 4 ≤ (1 + 6 / α) ^ 3 * (8 * (ρ ^ 4 + ‖ζ‖ ^ 4)) := by gcongr
    refine (pow_le_pow_left₀ (norm_nonneg _) k1 4).trans (k2.trans ?_)
    rw [inner_zero_left, hL]; linarith
  refine (BigIter.one hν (f := fun o => ‖c • (K o.1 y v + r o.1) + σ • o.2‖ ^ 4) (fun o => by positivity) pt).trans (ENNReal.ofReal_le_ofReal ?_)
  have k1 : ∑ b, p b * ‖K b y v‖ ^ 4 ≤ (1 - α) * ‖v‖ ^ 4 := by
    calc _ ≤ ∑ b, ‖v‖ ^ 2 * (p b * ‖K b y v‖ ^ 2) := sum_le_sum fun b _ => by
          have q := pow_le_pow_left₀ (norm_nonneg _) (K_le D b y v) 2
          have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right q (sq_nonneg ‖K b y v‖)) (D.p0 b)
          calc _ = p b * (‖K b y v‖ ^ 2 * ‖K b y v‖ ^ 2) := by ring
            _ ≤ _ := this
            _ = _ := by ring
      _ ≤ ‖v‖ ^ 2 * ((1 - α) * ‖v‖ ^ 2) := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (K_sq D y v) (sq_nonneg _)
      _ = _ := by ring
  have k2 : ∑ b, p b * ((1 + α / 6) ^ 3 * ‖K b y v‖ ^ 4 + L * ρ ^ 4) = (1 + α / 6) ^ 3 * ∑ b, p b * ‖K b y v‖ ^ 4 + L * ρ ^ 4 := by
    simp only [mul_add, sum_add_distrib]
    rw [← sum_mul, D.p1, one_mul, mul_sum]
    congr 1
    exact sum_congr rfl fun b _ => by ring
  have k3 : (1 + α / 6) ^ 3 * (1 - α) ≤ 1 - α / 4 := by
    have j : (1 + α / 6) ^ 3 ≤ 1 + 3 / 5 * α := by nlinarith [mul_nonneg a0.le (sub_nonneg.2 a1), mul_nonneg (mul_nonneg a0.le a0.le) (sub_nonneg.2 a1)]
    calc _ ≤ (1 + 3 / 5 * α) * (1 - α) := mul_le_mul_of_nonneg_right j (by linarith)
      _ ≤ _ := by nlinarith
  have k4 := mul_le_mul_of_nonneg_left k1 (show 0 ≤ (1 + α / 6) ^ 3 by positivity)
  have k5 := mul_le_mul_of_nonneg_right k3 (show 0 ≤ ‖v‖ ^ 4 by positivity)
  rw [k2, ← hL]
  linarith

/-- The velocity of the chain. -/
theorem vel1 (D : Cmp p H s n K m q₀ h c σ e C α) (hν : ∀ b, ν.real {b} = p b) (z : E × E) :
    ∫⁻ w, ENNReal.ofReal (‖(F1 s n K h c σ z w).2‖ ^ 4) ∂ν.prod (stdGaussian E) ≤
      ENNReal.ofReal ((1 - α / 4) * ‖z.2‖ ^ 4 + 8 * (1 + 6 / α) ^ 3 * ((2 * C) ^ 4 + Module.finrank ℝ E * (Module.finrank ℝ E + 2))) := by
  refine vel D hν (mid h z) z.2 (r := fun b => h • (s (mid h z) + n b (mid h z))) fun b => ?_
  rw [norm_smul, norm_eq_abs, abs_of_pos D.h0]
  have := mul_le_mul_of_nonneg_left (norm_add_le (s (mid h z)) (n b (mid h z))) D.h0.le
  linarith [D.bds (mid h z), D.bdn b (mid h z)]

/-- The velocity of the reference chain. -/
theorem vel0 (D : Cmp p H s n K m q₀ h c σ e C α) (hν : ∀ b, ν.real {b} = p b) (z : E × E) :
    ∫⁻ w, ENNReal.ofReal (‖(F0 H n K m q₀ h c σ z w).2‖ ^ 4) ∂ν.prod (stdGaussian E) ≤
      ENNReal.ofReal ((1 - α / 4) * ‖z.2‖ ^ 4 +
        8 * (1 + 6 / α) ^ 3 * ((C * (‖mid h z - m‖ + 1)) ^ 4 + Module.finrank ℝ E * (Module.finrank ℝ E + 2))) := by
  refine vel D hν q₀ z.2 (r := fun b => h • (-H (mid h z - m) + n b q₀)) fun b => ?_
  rw [norm_smul, norm_eq_abs, abs_of_pos D.h0]
  have := mul_le_mul_of_nonneg_left (norm_add_le (-H (mid h z - m)) (n b q₀)) D.h0.le
  rw [norm_neg] at this
  linarith [D.nH (mid h z - m), D.bdn b q₀]

/-! ### The corrected position -/

/-- **The fourth moment of the corrected position after one step of the reference chain** grows by a multiple of `e ^ 2`. -/
theorem pos (D : Cmp p H s n K m q₀ h c σ e C α) (hν : ∀ b, ν.real {b} = p b) (z : E × E) {κ : ℝ} (hκ : κ = 2 * C ^ 2 / α) :
    ∫⁻ w, ENNReal.ofReal (‖P0 p K m q₀ h c e (F0 H n K m q₀ h c σ z w)‖ ^ 4) ∂ν.prod (stdGaussian E) ≤
      ENNReal.ofReal ((1 + 1600 * κ ^ 4 * e ^ 2) * ‖P0 p K m q₀ h c e z‖ ^ 4 +
        1600 * κ ^ 4 * e ^ 2 * (1 + ‖z.2‖ ^ 4 + (‖mid h z - m‖ / e) ^ 4 + Module.finrank ℝ E * (Module.finrank ℝ E + 2))) := by
  have a0 := D.α0
  have a1 := D.α1
  have e0 := D.e0
  have C1 := D.C1
  have h0 := D.h0
  have s0 := D.σ0
  have s1 := (σ_le D).1
  obtain ⟨g0, g1⟩ := gs_le D
  have Cκ : C / α ≤ κ / 2 := by
    rw [hκ, show 2 * C ^ 2 / α / 2 = C ^ 2 / α by ring]
    exact div_le_div_of_nonneg_right (by nlinarith) a0.le
  have Ca : C ≤ C / α := by rw [le_div_iff₀ a0]; exact mul_le_of_le_one_right (by linarith) a1
  have κ1 : 1 ≤ κ := by linarith
  obtain ⟨P, hP⟩ : ∃ P, P = P0 p K m q₀ h c e z := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = mid h z := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = z.2 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = ‖y - m‖ / e := ⟨_, rfl⟩
  -- the moves
  obtain ⟨X, hX⟩ : ∃ X : B → E, X = fun b => gs h c e • Yi p K c q₀ ((K b q₀ v - Am p K q₀ v) + h • n b q₀) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = gs h c e • Yi p K c q₀ (h • H (y - m)) := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : E →L[ℝ] E, L = gs h c e • σ • Psi p K c q₀ + (h * σ / (2 * e)) • ContinuousLinearMap.id ℝ E := ⟨_, rfl⟩
  have eL : ∀ ζ, L ζ = gs h c e • (σ • Psi p K c q₀ ζ) + (h * σ / (2 * e)) • ζ := fun ζ => by rw [hL]; rfl
  have st : ∀ b ζ, P0 p K m q₀ h c e (F0 H n K m q₀ h c σ z (b, ζ)) = P + (X b + L ζ) - d := fun b ζ => by
    rw [P0_step D, ← hP, ← hy, ← hv, eL, hX, hd]
    simp only [map_add, map_smul, smul_add, map_neg, smul_neg]
    abel
  have nX : ∀ b, ‖X b‖ ≤ κ * e * (1 + ‖v‖) := fun b => by
    have k1 : ‖(K b q₀ v - Am p K q₀ v) + h • n b q₀‖ ≤ 2 * C * (1 + ‖v‖) := by
      have j1 := norm_add_le (K b q₀ v - Am p K q₀ v) (h • n b q₀)
      have j2 := norm_sub_le (K b q₀ v) (Am p K q₀ v)
      have j3 : ‖h • n b q₀‖ ≤ C := by rw [norm_smul, norm_eq_abs, abs_of_pos h0]; exact D.bdn b q₀
      have j4 := K_le D b q₀ v
      have j5 := Am_le D q₀ v
      nlinarith [norm_nonneg v]
    rw [hX]; simp only
    rw [norm_smul, norm_eq_abs, abs_of_pos g0]
    calc _ ≤ (C * e) * (2 * C * (1 + ‖v‖) / α) := mul_le_mul g1 ((Yi_le D q₀ _).trans (div_le_div_of_nonneg_right k1 a0.le)) (norm_nonneg _) (g0.le.trans g1)
      _ = _ := by rw [hκ]; ring
  have nL : ∀ ζ, ‖L ζ‖ ≤ κ * e * ‖ζ‖ := fun ζ => by
    have k1 := corr_le D q₀ (σ • ζ)
    rw [map_smul] at k1
    have k2 : ‖σ • ζ‖ ≤ ‖ζ‖ := by rw [norm_smul, norm_eq_abs, abs_of_nonneg s0]; exact mul_le_of_le_one_left (norm_nonneg _) s1
    have k3 : ‖(h * σ / (2 * e)) • ζ‖ ≤ C / α * e * ‖ζ‖ := by
      rw [norm_smul, norm_eq_abs, abs_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [div_le_iff₀ (by positivity)]
      calc h * σ ≤ h * 1 := by gcongr
        _ ≤ C * e ^ 2 := by linarith [D.hh]
        _ ≤ C / α * e ^ 2 := by gcongr
        _ ≤ _ := by
          have : 0 ≤ C / α * e ^ 2 := by positivity
          linarith
    rw [eL]
    refine (norm_add_le _ _).trans ?_
    calc _ ≤ C / α * e * ‖ζ‖ + C / α * e * ‖ζ‖ := by
          refine add_le_add (k1.trans ?_) k3
          gcongr
      _ = 2 * (C / α) * e * ‖ζ‖ := by ring
      _ ≤ _ := by gcongr; linarith
  have nd : ‖d‖ ≤ κ * e ^ 2 * a := by
    have k1 : ‖h • H (y - m)‖ ≤ C * ‖y - m‖ := by rw [norm_smul, norm_eq_abs, abs_of_pos h0]; exact D.nH _
    have k2 : ‖y - m‖ = e * a := by rw [ha]; field_simp
    have k3 : 0 ≤ e * a := by rw [← k2]; exact norm_nonneg _
    rw [hd, norm_smul, norm_eq_abs, abs_of_pos g0]
    calc _ ≤ (C * e) * (C * ‖y - m‖ / α) := mul_le_mul g1 ((Yi_le D q₀ _).trans (div_le_div_of_nonneg_right k1 a0.le)) (norm_nonneg _) (g0.le.trans g1)
      _ = κ * e * (e * a) / 2 := by rw [hκ, k2]; ring
      _ ≤ κ * e * (e * a) := by
        have : 0 ≤ κ * e * (e * a) := by positivity
        linarith
      _ = _ := by ring
  have mX : ∑ b, p b • X b = 0 := by
    have k1 : ∑ b, p b • X b = gs h c e • Yi p K c q₀ (∑ b, p b • ((K b q₀ v - Am p K q₀ v) + h • n b q₀)) := by
      rw [_root_.map_sum, smul_sum]
      refine sum_congr rfl fun b _ => ?_
      rw [hX, map_smul, smul_comm]
    have k2 : ∑ b, p b • ((K b q₀ v - Am p K q₀ v) + h • n b q₀) = 0 := by
      simp only [smul_add, smul_sub, sum_add_distrib, sum_sub_distrib, smul_comm (p _) h]
      rw [← Am_apply, ← sum_smul, D.p1, one_smul, sub_self, ← smul_sum, D.mean, smul_zero, add_zero]
    rw [k1, k2, map_zero, smul_zero]
  -- the mean
  obtain ⟨R, hR⟩ : ∃ R, R = 1600 * κ ^ 4 * e ^ 2 := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = 4 * (1 + e ^ 2) ^ 3 * ‖P‖ ^ 2 := ⟨_, rfl⟩
  have pt : ∀ b ζ, ‖P0 p K m q₀ h c e (F0 H n K m q₀ h c σ z (b, ζ))‖ ^ 4 ≤
      ((1 + R) * ‖P‖ ^ 4 + G * ⟪P, X b⟫ + R * (1 + ‖v‖ ^ 4 + a ^ 4)) + ⟪G • ContinuousLinearMap.adjoint L P, ζ⟫ + 0 * ‖ζ‖ ^ 2 + R * ‖ζ‖ ^ 4 := fun b ζ => by
    have k := quart_move (P := P) (X := X b + L ζ) (d := d) (a := a) (v := ‖v‖) (t := ‖ζ‖) e0 D.e1 κ1 (norm_nonneg _) (norm_nonneg _)
      ((norm_add_le _ _).trans ((add_le_add (nX b) (nL ζ)).trans (le_of_eq (by ring)))) nd
    rw [st, real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left]
    refine k.trans (le_of_eq ?_)
    rw [inner_add_right, ← hR, ← hG]; ring
  refine (BigIter.one hν (f := fun w => ‖P0 p K m q₀ h c e (F0 H n K m q₀ h c σ z w)‖ ^ 4) (fun o => by positivity) pt).trans (le_of_eq ?_)
  have zero : ∑ b, p b * ⟪P, X b⟫ = 0 := by
    have : ∑ b, p b * ⟪P, X b⟫ = ⟪P, ∑ b, p b • X b⟫ := by rw [inner_sum]; exact sum_congr rfl fun b _ => (real_inner_smul_right _ _ _).symm
    rw [this, mX, inner_zero_right]
  have mean : ∑ b, p b * ((1 + R) * ‖P‖ ^ 4 + G * ⟪P, X b⟫ + R * (1 + ‖v‖ ^ 4 + a ^ 4)) = (1 + R) * ‖P‖ ^ 4 + R * (1 + ‖v‖ ^ 4 + a ^ 4) := by
    have : ∀ b, p b * ((1 + R) * ‖P‖ ^ 4 + G * ⟪P, X b⟫ + R * (1 + ‖v‖ ^ 4 + a ^ 4)) =
        p b * ((1 + R) * ‖P‖ ^ 4 + R * (1 + ‖v‖ ^ 4 + a ^ 4)) + G * (p b * ⟪P, X b⟫) := fun b => by ring
    simp only [this, sum_add_distrib]
    rw [← mul_sum, zero, ← sum_mul, D.p1]; ring
  rw [mean, ← hP, ← hy, ← hv, ← ha, ← hR]
  congr 1; ring

end RTS.BigMomStep
