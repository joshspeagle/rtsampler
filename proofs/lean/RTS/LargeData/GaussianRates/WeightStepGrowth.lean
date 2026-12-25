import RTS.LargeData.GaussianRates.ModeDistanceWeight
import RTS.LargeData.GaussianRates.NearGaussianExplicit
import RTS.LargeData.GaussianRates.NearGaussianExistence

/-!
# The weight grows by a multiple of `h²` in one step

Supplement to the main theorem of Part B (`GsrRule.near_gauss`), last part of the statement. The weight `GsrLyap.Wy` of the chain changes in one step from a
state with `|y - m| ≤ R` by an amount whose mean is at most
`640 (h²/a³) (Z + σ² d) + 8 M (δ R h/a)² + δ⁴ R²`. Terms of order `h` cancel: the drift of the corrected position is `h Y (R(y) v + h s(y))`, and the part with
`R(y) v` is compensated by the second term of the weight. The remaining terms are squares of `h v`, `h² s`, `h² n` and `h σ ζ` (`one`), and they are paid by
the loss of energy (`avg`). `drift` takes the mean over the refresh vector and the batch.
-/

open Finset Real MeasureTheory Measure ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.GsrHop

open ChainStep RandomStep RateEnergy RatePair RateKernel GsrStat GsrDef GsrCorr GsrWork GsrFour GsrDrift GsrRule GsrLyap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {B : Type*} [Fintype B] {p : B → ℝ} {A H Y : E →L[ℝ] E} {s : E → E} {n : B → E → E} {K : B → E → E →L[ℝ] E} {m : E} {U : E → ℝ}
variable {h c σ δ L ε θ a M : ℝ}

omit [Fintype B] in
/-- The increment of the corrected position. -/
theorem hop (I : Inv A Y c a) (y v w ζ : E) :
    Pc A Y m h c (y + (h / 2) • w + (h / 2) • (c • w + σ • ζ)) (c • w + σ • ζ) =
      Pc A Y m h c y v + ((h * (1 + c) / 2) • Y (w - A v) + σ • ((h / 2) • ζ + (h * (1 + c) / 2) • Y (A ζ))) := by
  have e := I.YA w
  simp only [Pc, _root_.map_add, _root_.map_sub, _root_.map_smul]
  rw [e]
  module

/-- The part of the bound of the weight that depends on the batch. -/
noncomputable def Ab (U : E → ℝ) (s : E → E) (p : B → ℝ) (n : B → E → E) (K : B → E → E →L[ℝ] E) (A Y : E →L[ℝ] E) (m : E) (h c a : ℝ) (y v : E) (b : B) : ℝ :=
  ⟪Pc A Y m h c y v, Pc A Y m h c y v - c • A (Pc A Y m h c y v)⟫ + h * (1 + c) * ⟪Pc A Y m h c y v, vk s n K h b y v - A v⟫ +
    h * (1 + c) * c * ⟪Pc A Y m h c y v, Rb p K m y (Y (vk s n K h b y v))⟫ +
    37 * (h ^ 2 / a ^ 2) * (‖v‖ ^ 2 + h ^ 2 * ‖s y‖ ^ 2 + ‖h • n b y‖ ^ 2) + 400 * (h ^ 2 / a ^ 3) * (U y + (1 + c) / 4 * ‖K b y v + h • n b y‖ ^ 2)

theorem sq4 (a b c d : ℝ) : (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  have e : 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) - (a + b + c + d) ^ 2 =
      (a - b) ^ 2 + (a - c) ^ 2 + (a - d) ^ 2 + (b - c) ^ 2 + (b - d) ^ 2 + (c - d) ^ 2 := by ring
  have : 0 ≤ (a - b) ^ 2 + (a - c) ^ 2 + (a - d) ^ 2 + (b - c) ^ 2 + (b - d) ^ 2 + (c - d) ^ 2 := by positivity
  linarith

/-- The terms of the bound in `one`, collected. -/
theorem num {q0 X1 X2 Z1 Z2 Z3 ZB RD R2 R3 u u' n' N2 v2 S2 O2 z2 t c σ h g2 G3 k k' : ℝ}
    (en : 400 * G3 * (u' + k * n') ≤ 400 * G3 * (u + (1 + c) / 4 * N2 + ZB + σ ^ 2 * k' * z2))
    (r : RD + 2 * t * R2 + 2 * t * R3 ≤ 37 * (g2 * (v2 + S2 + O2 + σ ^ 2 * z2))) :
    q0 + 2 * (t * X1 + (σ * h / 2 * Z1 + σ * t * Z2)) + RD + 2 * t * (c * X2 + σ * Z3 + R2 + R3) + 400 * G3 * (u' + k * n') ≤
      q0 + 2 * t * X1 + 2 * t * c * X2 + 37 * g2 * (v2 + S2 + O2) + 400 * G3 * (u + (1 + c) / 4 * N2) +
        (2 * (σ * h / 2) * Z1 + 2 * (σ * t) * Z2 + 2 * t * σ * Z3 + 400 * G3 * ZB) + σ ^ 2 * (37 * g2 + 400 * G3 * k') * z2 := by
  have e : q0 + 2 * t * X1 + 2 * t * c * X2 + 37 * g2 * (v2 + S2 + O2) + 400 * G3 * (u + (1 + c) / 4 * N2) +
        (2 * (σ * h / 2) * Z1 + 2 * (σ * t) * Z2 + 2 * t * σ * Z3 + 400 * G3 * ZB) + σ ^ 2 * (37 * g2 + 400 * G3 * k') * z2 -
      (q0 + 2 * (t * X1 + (σ * h / 2 * Z1 + σ * t * Z2)) + RD + 2 * t * (c * X2 + σ * Z3 + R2 + R3) + 400 * G3 * (u' + k * n')) =
      (37 * (g2 * (v2 + S2 + O2 + σ ^ 2 * z2)) - (RD + 2 * t * R2 + 2 * t * R3)) +
        (400 * G3 * (u + (1 + c) / 4 * N2 + ZB + σ ^ 2 * k' * z2) - 400 * G3 * (u' + k * n')) := by ring
  linarith

/-- The size of the increment of the corrected position. -/
theorem size_D (I : Inv A Y c a) (h0 : 0 < h) {t g S O X : ℝ} (t0 : 0 ≤ t) (th : t ≤ h) (hg : g = h / a) (S0 : 0 ≤ S) (O0 : 0 ≤ O) {v w ζ : E}
    (hX : X = ‖σ • ζ‖) (b1 : ‖w‖ ≤ ‖v‖ + S + O) :
    ‖t • Y (w - A v) + σ • ((h / 2) • ζ + t • Y (A ζ))‖ ≤ 2 * (g * (‖v‖ + S + O + X)) := by
  have a0 := I.a0
  have g0 : 0 < g := by rw [hg]; positivity
  have ga : g * a = h := by rw [hg]; field_simp
  have hgg : h ≤ g := by rw [← ga]; exact mul_le_of_le_one_right g0.le I.a1
  have X0 : 0 ≤ X := by rw [hX]; positivity
  have e : t • Y (w - A v) + σ • ((h / 2) • ζ + t • Y (A ζ)) = t • Y (w - A v) + (h / 2) • (σ • ζ) + t • Y (A (σ • ζ)) := by
    simp only [_root_.map_smul]; module
  have i1 : ‖t • Y (w - A v)‖ ≤ g * (‖w‖ + ‖v‖) := by
    rw [norm_smul, norm_eq_abs, abs_of_nonneg t0]
    have : ‖w - A v‖ ≤ ‖w‖ + ‖v‖ := (norm_sub_le w (A v)).trans (by linarith [I.nA v])
    calc _ ≤ h * ((‖w‖ + ‖v‖) / a) := mul_le_mul th ((I.nY _).trans (div_le_div_of_nonneg_right this a0.le)) (norm_nonneg _) h0.le
      _ = _ := by rw [hg]; ring
  have i2 : ‖(h / 2) • (σ • ζ)‖ ≤ g / 2 * X := by
    rw [norm_smul, norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ h / 2), ← hX]
    exact mul_le_mul_of_nonneg_right (by linarith) X0
  have i3 : ‖t • Y (A (σ • ζ))‖ ≤ g * X := by
    rw [norm_smul, norm_eq_abs, abs_of_nonneg t0]
    calc _ ≤ h * (X / a) := mul_le_mul th ((I.nY _).trans (div_le_div_of_nonneg_right ((I.nA _).trans hX.ge) a0.le)) (norm_nonneg _) h0.le
      _ = _ := by rw [hg]; ring
  rw [e]
  refine norm_add₃_le.trans ((add_le_add (add_le_add i1 i2) i3).trans ?_)
  have j : g * (‖w‖ + ‖v‖) ≤ g * (‖v‖ + S + O + ‖v‖) := mul_le_mul_of_nonneg_left (by linarith) g0.le
  linarith [mul_nonneg g0.le S0, mul_nonneg g0.le O0, mul_nonneg g0.le X0]

/-- The quadratic remainders. -/
theorem rest (I : Inv A Y c a) (N : Near p H s n K m h δ L ε θ) (p0 : ∀ b, 0 ≤ p b) (p1 : ∑ b, p b = 1) (c0 : 0 ≤ c) (c1 : c ≤ 1) (h0 : 0 < h)
    (δa : δ ≤ 0.4 * a) {R t g T : ℝ} (RL : R * L ≤ 1) (t0 : 0 ≤ t) (th : t ≤ h) (hg : g = h / a) {y y' v v' D q : E} (hz : ‖y - m‖ ≤ R)
    (vT : ‖v‖ ≤ T) (b2 : ‖v'‖ ≤ T) (b3 : ‖y' - y‖ ≤ h * T) (b5 : ‖D‖ ≤ 2 * (g * T)) (hq : q = (y - m) + t • Y (A v)) :
    ⟪D, D - c • A D⟫ + 2 * t * ⟪q, Rb p K m y' (Y v') - Rb p K m y (Y v')⟫ + 2 * t * ⟪D, Rb p K m y' (Y v')⟫ ≤ 9.2 * (g * T) ^ 2 := by
  have a0 := I.a0
  have L0 := N.L0
  have T0 : 0 ≤ T := (norm_nonneg v).trans vT
  have R0 : 0 ≤ R := (norm_nonneg _).trans hz
  have g0 : 0 < g := by rw [hg]; positivity
  have ga : g * a = h := by rw [hg]; field_simp
  have hgg : h ≤ g := by rw [← ga]; exact mul_le_of_le_one_right g0.le I.a1
  have gT : 0 ≤ g * T := by positivity
  have b4 : ‖t • Y (A v)‖ ≤ g * T := by
    rw [norm_smul, norm_eq_abs, abs_of_nonneg t0]
    calc _ ≤ h * (T / a) := mul_le_mul th ((I.nY _).trans (div_le_div_of_nonneg_right ((I.nA v).trans vT) a0.le)) (norm_nonneg _) h0.le
      _ = _ := by rw [hg]; ring
  have b6 : ‖Rb p K m y' (Y v')‖ ≤ 0.4 * T := (RY_nn I N p0 p1 δa y' v').trans (by linarith)
  have b7 : ‖Rb p K m y (Y v')‖ ≤ 0.4 * T := (RY_nn I N p0 p1 δa y v').trans (by linarith)
  have b8 : ‖Rb p K m y' (Y v') - Rb p K m y (Y v')‖ ≤ L * (T / a) * (h * T) := (Rb_lip N p0 p1 y' y (Y v')).trans (by
    have := (I.nY v').trans (div_le_div_of_nonneg_right b2 a0.le)
    gcongr)
  have r1 : ⟪D, D - c • A D⟫ ≤ 4 * (g * T) ^ 2 := ((I.quad c0 c1 D).2).trans (by
    have := pow_le_pow_left₀ (norm_nonneg _) b5 2
    linarith [(by ring : (2 * (g * T)) ^ 2 = 4 * (g * T) ^ 2)])
  have r2 : ⟪q, Rb p K m y' (Y v') - Rb p K m y (Y v')⟫ ≤ 1.8 * (g * T ^ 2) := by
    rw [hq, inner_add_left]
    have i1 : ⟪y - m, Rb p K m y' (Y v') - Rb p K m y (Y v')⟫ ≤ g * T ^ 2 := by
      refine (real_inner_le_norm _ _).trans ?_
      calc _ ≤ R * (L * (T / a) * (h * T)) := mul_le_mul hz b8 (norm_nonneg _) R0
        _ = (R * L) * (g * T ^ 2) := by rw [hg]; ring
        _ ≤ 1 * (g * T ^ 2) := mul_le_mul_of_nonneg_right RL (by positivity)
        _ = _ := one_mul _
    have i2 : ⟪t • Y (A v), Rb p K m y' (Y v') - Rb p K m y (Y v')⟫ ≤ 0.8 * (g * T ^ 2) := by
      refine (real_inner_le_norm _ _).trans ?_
      have := (norm_sub_le (Rb p K m y' (Y v')) (Rb p K m y (Y v'))).trans (add_le_add b6 b7)
      calc _ ≤ (g * T) * (0.4 * T + 0.4 * T) := mul_le_mul b4 this (norm_nonneg _) gT
        _ = _ := by ring
    linarith
  have r3 : ⟪D, Rb p K m y' (Y v')⟫ ≤ 0.8 * (g * T ^ 2) := by
    refine (real_inner_le_norm _ _).trans ?_
    calc _ ≤ (2 * (g * T)) * (0.4 * T) := mul_le_mul b5 b6 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have i1 : 2 * t * (⟪q, Rb p K m y' (Y v') - Rb p K m y (Y v')⟫ + ⟪D, Rb p K m y' (Y v')⟫) ≤ 2 * t * (2.6 * (g * T ^ 2)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have i2 : 2 * t * (2.6 * (g * T ^ 2)) ≤ 2 * g * (2.6 * (g * T ^ 2)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  rw [mul_add] at i1
  linarith [(by ring : 2 * g * (2.6 * (g * T ^ 2)) = 5.2 * (g * T) ^ 2)]

/-- **One step** with the batch `b` and the refresh vector `ζ`. -/
theorem one [FiniteDimensional ℝ E] (I : Inv A Y c a) (N : Near p H s n K m h δ L ε θ) (p0 : ∀ b, 0 ≤ p b) (p1 : ∑ b, p b = 1) (P : Pot U s H m M h c)
    (c2 : 1 / 2 ≤ c) (c1 : c ≤ 1) (hσ : σ ^ 2 = 1 - c ^ 2) (h0 : 0 < h) (δa : δ ≤ 0.4 * a) (nK : ∀ b y v, ‖K b y v‖ ≤ ‖v‖) {R : ℝ} (RL : R * L ≤ 1)
    (z : E × E) (hz : ‖mid h z - m‖ ≤ R) (b : B) : ∃ G : E, ∀ ζ : E,
      Wy U p K A Y m h c a (mid h (Fs s n K h c σ (z, (b, ζ)))) (Fs s n K h c σ (z, (b, ζ))).2 ≤ Ab U s p n K A Y m h c a (mid h z) z.2 b + ⟪ζ, G⟫ +
        σ ^ 2 * (37 * (h ^ 2 / a ^ 2) + 400 * (h ^ 2 / a ^ 3) * (kc c + M * h ^ 2 / 8)) * ‖ζ‖ ^ 2 := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have a0 := I.a0
  have a1 := I.a1
  have L0 := N.L0
  obtain ⟨y, hy⟩ : ∃ y, y = mid h z := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = z.2 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = vk s n K h b y v := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = Pc A Y m h c y v := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = h * (1 + c) / 2 := ⟨_, rfl⟩
  obtain ⟨t0, th⟩ : 0 ≤ t ∧ t ≤ h := by rw [ht]; constructor <;> nlinarith
  have h2t : h * (1 + c) = 2 * t := by rw [ht]; ring
  obtain ⟨g, hg⟩ : ∃ g, g = h / a := ⟨_, rfl⟩
  have g0 : 0 < g := by rw [hg]; positivity
  have ga : g * a = h := by rw [hg]; field_simp
  have hgg : h ≤ g := by rw [← ga]; exact mul_le_of_le_one_right g0.le a1
  have g2 : h ^ 2 / a ^ 2 = g ^ 2 := by rw [hg, div_pow]
  obtain ⟨G3, hG3⟩ : ∃ G3, G3 = h ^ 2 / a ^ 3 := ⟨_, rfl⟩
  have G30 : 0 ≤ G3 := by rw [hG3]; positivity
  rw [← hy] at hz
  rw [← hy, ← hv, g2, ← hG3]
  refine ⟨(2 * (σ * h / 2)) • (q - c • A q) + (2 * (σ * t)) • A q + (2 * t * σ) • ContinuousLinearMap.adjoint ((Rb p K m y).comp Y) q +
    (400 * G3) • Bv s M h c σ y (K b y v + h • n b y + h • s y), fun ζ => ?_⟩
  obtain ⟨v', hv'⟩ : ∃ v', v' = c • w + σ • ζ := ⟨_, rfl⟩
  obtain ⟨y', hy'⟩ : ∃ y', y' = y + (h / 2) • w + (h / 2) • v' := ⟨_, rfl⟩
  have f1 : (Fs s n K h c σ (z, (b, ζ))).2 = v' := by rw [hv', hw, hy, hv]; rfl
  have f2 : mid h (Fs s n K h c σ (z, (b, ζ))) = y' := by rw [hy', hv', hw, hy, hv]; rfl
  obtain ⟨D, hD⟩ : ∃ D, D = t • Y (w - A v) + σ • ((h / 2) • ζ + t • Y (A ζ)) := ⟨_, rfl⟩
  have g1 : Pc A Y m h c y' v' = q + D := by rw [hy', hv', hq, hD, ht]; exact hop I y v w ζ
  have en := (step_en (n := n) (K := K) P (by linarith) c1 hσ z b ζ).2
  rw [En, f2, f1, ← hy, ← hv] at en
  have en' := mul_le_mul_of_nonneg_left en (by positivity : 0 ≤ 400 * G3)
  -- sizes
  obtain ⟨S, hS⟩ : ∃ S, S = h * ‖s y‖ := ⟨_, rfl⟩
  obtain ⟨O, hO⟩ : ∃ O, O = ‖h • n b y‖ := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = ‖σ • ζ‖ := ⟨_, rfl⟩
  have v0 := norm_nonneg v
  have S0 : 0 ≤ S := by rw [hS]; positivity
  have O0 : 0 ≤ O := by rw [hO]; positivity
  have X0 : 0 ≤ X := by rw [hX]; positivity
  obtain ⟨T, hT⟩ : ∃ T, T = ‖v‖ + S + O + X := ⟨_, rfl⟩
  have T0 : 0 ≤ T := by rw [hT]; positivity
  have b1 : ‖w‖ ≤ ‖v‖ + S + O := by
    have e : w = K b y v + h • s y + h • n b y := by rw [hw]; unfold vk; module
    rw [e, hS, hO]
    refine norm_add₃_le.trans ?_
    rw [norm_smul h (s y), norm_eq_abs, abs_of_pos h0]
    linarith [nK b y v]
  have b2 : ‖v'‖ ≤ T := by
    rw [hv', hT, hX]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul c w, norm_eq_abs, abs_of_nonneg (by linarith : (0 : ℝ) ≤ c)]
    have : c * ‖w‖ ≤ ‖w‖ := mul_le_of_le_one_left (norm_nonneg _) c1
    linarith
  have b3 : ‖y' - y‖ ≤ h * T := by
    have e : y' - y = (h / 2) • (w + v') := by rw [hy']; module
    rw [e, norm_smul, norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ h / 2)]
    have i := norm_add_le w v'
    have wT : ‖w‖ ≤ T := by rw [hT]; linarith
    calc h / 2 * ‖w + v'‖ ≤ h / 2 * (T + T) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  have b5 : ‖D‖ ≤ 2 * (g * T) := by rw [hD, hT]; exact size_D I h0 t0 th hg S0 O0 hX b1
  have X2 : X ^ 2 = σ ^ 2 * ‖ζ‖ ^ 2 := by rw [hX, norm_smul, mul_pow, norm_eq_abs, sq_abs]
  have S2 : S ^ 2 = h ^ 2 * ‖s y‖ ^ 2 := by rw [hS, mul_pow]
  have r : ⟪D, D - c • A D⟫ + 2 * t * ⟪q, Rb p K m y' (Y v') - Rb p K m y (Y v')⟫ + 2 * t * ⟪D, Rb p K m y' (Y v')⟫ ≤
      37 * (g ^ 2 * (‖v‖ ^ 2 + S ^ 2 + O ^ 2 + σ ^ 2 * ‖ζ‖ ^ 2)) := by
    refine (rest (v := v) I N p0 p1 (by linarith) c1 h0 δa RL t0 th hg hz (by rw [hT]; linarith) b2 b3 b5 (by rw [hq, Pc, ht])).trans ?_
    have i := mul_le_mul_of_nonneg_left (sq4 ‖v‖ S O X) (sq_nonneg g)
    rw [← hT, X2] at i
    have j : 0 ≤ g ^ 2 * (‖v‖ ^ 2 + S ^ 2 + O ^ 2 + σ ^ 2 * ‖ζ‖ ^ 2) := by positivity
    rw [mul_pow]
    linarith
  -- the terms that are linear in the increments
  have j1 : ⟪q + D, q + D - c • A (q + D)⟫ = ⟪q, q - c • A q⟫ + 2 * ⟪q - c • A q, D⟫ + ⟪D, D - c • A D⟫ := by
    have k1 : ⟪D, q⟫ = ⟪q, D⟫ := real_inner_comm _ _
    have k2 : ⟪q, A D⟫ = ⟪A q, D⟫ := (I.sA q D).symm
    have k3 : ⟪D, A q⟫ = ⟪A q, D⟫ := real_inner_comm _ _
    simp only [_root_.map_add, smul_add, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, k1, k2, k3]
    ring
  have j2 : ⟪q - c • A q, D⟫ = t * ⟪q, w - A v⟫ + (σ * h / 2 * ⟪ζ, q - c • A q⟫ + σ * t * ⟪ζ, A q⟫) := by
    have k1 := I.SY q (w - A v)
    have k2 := I.SY q (A ζ)
    have k3 : ⟪q, A ζ⟫ = ⟪ζ, A q⟫ := (I.sA q ζ).symm.trans (real_inner_comm _ _)
    have k4 : ⟪q - c • A q, ζ⟫ = ⟪ζ, q - c • A q⟫ := real_inner_comm _ _
    simp only [hD, inner_add_right, real_inner_smul_right, k1, k2, k3, k4]
    ring
  have j3 : ⟪q + D, Rb p K m y' (Y v')⟫ = c * ⟪q, Rb p K m y (Y w)⟫ + σ * ⟪ζ, ContinuousLinearMap.adjoint ((Rb p K m y).comp Y) q⟫ +
      ⟪q, Rb p K m y' (Y v') - Rb p K m y (Y v')⟫ + ⟪D, Rb p K m y' (Y v')⟫ := by
    have k1 : ⟪ζ, ContinuousLinearMap.adjoint ((Rb p K m y).comp Y) q⟫ = ⟪q, Rb p K m y (Y ζ)⟫ := by
      rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]; rfl
    have k2 : ⟪q, Rb p K m y (Y v')⟫ = c * ⟪q, Rb p K m y (Y w)⟫ + σ * ⟪q, Rb p K m y (Y ζ)⟫ := by
      simp only [hv', _root_.map_add, _root_.map_smul, inner_add_right, real_inner_smul_right]
    rw [k1, inner_add_left, inner_sub_right, k2]; ring
  have jG : ⟪ζ, (2 * (σ * h / 2)) • (q - c • A q) + (2 * (σ * t)) • A q + (2 * t * σ) • ContinuousLinearMap.adjoint ((Rb p K m y).comp Y) q +
      (400 * G3) • Bv s M h c σ y (K b y v + h • n b y + h • s y)⟫ = 2 * (σ * h / 2) * ⟪ζ, q - c • A q⟫ + 2 * (σ * t) * ⟪ζ, A q⟫ +
        2 * t * σ * ⟪ζ, ContinuousLinearMap.adjoint ((Rb p K m y).comp Y) q⟫ + 400 * G3 * ⟪ζ, Bv s M h c σ y (K b y v + h • n b y + h • s y)⟫ := by
    simp only [inner_add_right, real_inner_smul_right]
  rw [f1, f2, Wy, Ab, g1, ← hq, ← hw, j1, j2, j3, jG, h2t, g2, ← hG3, ← hO, ← S2]
  exact num en' r

end RTS.GsrHop
