import RTS.LargeData.ReferencePath.CorrectedPosition
import RTS.LargeData.ReferencePath.TwoRunMeans

/-!
# Powers of sums, and moments of every order in one step (paper: `prop:long-runs`)

* `step`: a power of `x + 2 s + τ`, where `s ^ 2 ≤ x τ`. The term linear in `s` is kept;
* `mix`, `add_pow`: Young's inequality for products and for sums of powers;
* `one`: the mean over the batch and the refresh vector of a function that grows at most like a power of the refresh vector;
* `vel`: the moments of the velocity after one step. The damping shrinks them by the factor `1 - α / 4`.

`BigLongDrift` uses this module for the moments of the position.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal

namespace RTS.BigLongPow

open BigDefs BigCorr RateEnergy
open RatePair (vk)
open ChainStep (mid)

/-! ### Powers -/

/-- **A power of a number after a small change** `2 s + τ` with `s ^ 2 ≤ x τ`. The term linear in `s` is kept, because its mean is small. -/
theorem step (q : ℕ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ x s τ : ℝ, 0 ≤ x → 0 ≤ τ → s ^ 2 ≤ x * τ →
    (x + 2 * s + τ) ^ (q + 1) ≤ x ^ (q + 1) + 2 * (q + 1) * x ^ q * s + c * (τ * (x + τ) ^ q) := by
  induction q with
  | zero => exact ⟨1, zero_le_one, fun x s τ _ _ _ => by simp⟩
  | succ q ih =>
    obtain ⟨c, c0, ih⟩ := ih
    refine ⟨1 + 5 * ((q : ℝ) + 1) + 2 * c, by positivity, fun x s τ x0 τ0 hs => ?_⟩
    have i := ih x s τ x0 τ0 hs
    obtain ⟨s1, s2⟩ := abs_le_of_sq_le_sq' (show (2 * s) ^ 2 ≤ (x + τ) ^ 2 by nlinarith [sq_nonneg (x - τ)]) (by linarith)
    obtain ⟨a, ha⟩ : ∃ a, a = x ^ q := ⟨_, rfl⟩
    obtain ⟨A, hA⟩ : ∃ A, A = (x + τ) ^ q := ⟨_, rfl⟩
    have a0 : 0 ≤ a := by rw [ha]; positivity
    have aA : a ≤ A := by rw [ha, hA]; exact pow_le_pow_left₀ x0 (by linarith) q
    have A0 : 0 ≤ A := a0.trans aA
    obtain ⟨W, hW⟩ : ∃ W, W = τ * ((x + τ) * A) := ⟨_, rfl⟩
    have w0 : a * (τ * (x + τ)) ≤ W := by
      calc _ ≤ A * (τ * (x + τ)) := by gcongr
        _ = _ := by rw [hW]; ring
    have w1 : τ * x * a ≤ W := le_trans (by nlinarith [mul_nonneg a0 (mul_nonneg τ0 τ0)]) w0
    have w2 : a * s ^ 2 ≤ W := by
      have := mul_le_mul_of_nonneg_left hs a0
      nlinarith [mul_nonneg a0 (mul_nonneg τ0 τ0)]
    have w3 : 2 * s * (a * τ) ≤ W := by
      have := mul_le_mul_of_nonneg_right s2 (mul_nonneg a0 τ0)
      nlinarith
    have w4 : (x + 2 * s + τ) * (c * (τ * A)) ≤ 2 * c * W := by
      calc _ ≤ (2 * (x + τ)) * (c * (τ * A)) := by gcongr; linarith
        _ = _ := by rw [hW]; ring
    have q0 : (0 : ℝ) ≤ q + 1 := by positivity
    have w2' := mul_le_mul_of_nonneg_left w2 (show 0 ≤ 4 * ((q : ℝ) + 1) by positivity)
    have w3' := mul_le_mul_of_nonneg_left w3 q0
    have e1 : x ^ (q + 1) = x * a := by rw [ha]; ring
    have e2 : (x + τ) ^ (q + 1) = (x + τ) * A := by rw [hA]; ring
    rw [e1, ← ha, ← hA] at i
    calc (x + 2 * s + τ) ^ (q + 1 + 1) = (x + 2 * s + τ) * (x + 2 * s + τ) ^ (q + 1) := by ring
      _ ≤ (x + 2 * s + τ) * (x * a + 2 * (q + 1) * a * s + c * (τ * A)) := mul_le_mul_of_nonneg_left i (by linarith)
      _ = x * (x * a) + 2 * (q + 2) * (x * a) * s + τ * x * a + 4 * (q + 1) * (a * s ^ 2) + (q + 1) * (2 * s * (a * τ)) + (x + 2 * s + τ) * (c * (τ * A)) := by ring
      _ ≤ x * (x * a) + 2 * (q + 2) * (x * a) * s + W + 4 * (q + 1) * W + (q + 1) * W + 2 * c * W := by linarith
      _ = _ := by rw [e2, ← hW, pow_succ' x (q + 1), e1]; push_cast; ring

/-- **Young's inequality** for `y (x + y) ^ q`. The power of `x` gets a small factor. -/
theorem mix (q : ℕ) {δ : ℝ} (δ0 : 0 < δ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → y * (x + y) ^ q ≤ δ * x ^ (q + 1) + c * y ^ (q + 1) := by
  obtain ⟨η, hη⟩ : ∃ η, η = min 1 (δ / 2 ^ q) := ⟨_, rfl⟩
  have η0 : 0 < η := by rw [hη]; exact lt_min one_pos (by positivity)
  have η1 : η ≤ 1 := by rw [hη]; exact min_le_left _ _
  have η2 : η * 2 ^ q ≤ δ := by rw [← le_div_iff₀ (by positivity), hη]; exact min_le_right _ _
  refine ⟨(1 / η + 1) ^ q, by positivity, fun x y x0 y0 => ?_⟩
  rcases le_total y (η * x) with h | h
  · have h' : x + y ≤ 2 * x := by nlinarith
    calc y * (x + y) ^ q ≤ (η * x) * (2 * x) ^ q := by gcongr
      _ = (η * 2 ^ q) * x ^ (q + 1) := by rw [mul_pow]; ring
      _ ≤ δ * x ^ (q + 1) := by gcongr
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · have h' : x + y ≤ (1 / η + 1) * y := by
      have : x ≤ 1 / η * y := by rw [one_div, inv_mul_eq_div, le_div_iff₀ η0]; linarith
      linarith
    calc y * (x + y) ^ q ≤ y * ((1 / η + 1) * y) ^ q := by gcongr
      _ = (1 / η + 1) ^ q * y ^ (q + 1) := by rw [mul_pow]; ring
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

theorem mean_value (q : ℕ) {x y : ℝ} (x0 : 0 ≤ x) (y0 : 0 ≤ y) : (x + y) ^ (q + 1) ≤ x ^ (q + 1) + (q + 1) * (y * (x + y) ^ q) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have k : x ^ (q + 1) ≤ (x + y) ^ (q + 1) := pow_le_pow_left₀ x0 (by linarith) _
    calc (x + y) ^ (q + 1 + 1) = (x + y) * (x + y) ^ (q + 1) := by ring
      _ ≤ (x + y) * (x ^ (q + 1) + (q + 1) * (y * (x + y) ^ q)) := by gcongr
      _ = x ^ (q + 1 + 1) + y * x ^ (q + 1) + (q + 1) * (y * (x + y) ^ (q + 1)) := by ring
      _ ≤ x ^ (q + 1 + 1) + y * (x + y) ^ (q + 1) + (q + 1) * (y * (x + y) ^ (q + 1)) := by gcongr
      _ = _ := by push_cast; ring

/-- A power of a sum. The first term gets a factor close to one. -/
theorem add_pow (q : ℕ) {δ : ℝ} (δ0 : 0 < δ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x + y) ^ (q + 1) ≤ (1 + δ) * x ^ (q + 1) + c * y ^ (q + 1) := by
  have q0 : (0 : ℝ) < q + 1 := by positivity
  obtain ⟨c, c0, hc⟩ := mix q (div_pos δ0 q0)
  refine ⟨(q + 1) * c, by positivity, fun x y x0 y0 => (mean_value q x0 y0).trans ?_⟩
  have := mul_le_mul_of_nonneg_left (hc x y x0 y0) q0.le
  calc _ ≤ x ^ (q + 1) + (q + 1) * (δ / (q + 1) * x ^ (q + 1) + c * y ^ (q + 1)) := by linarith
    _ = _ := by field_simp; ring

/-! ### The mean over one step -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable (E) in
/-- The moment of order `j` of the norm of a standard normal vector. -/
noncomputable def gm (j : ℕ) : ℝ := ∫ ζ : E, ‖ζ‖ ^ j ∂stdGaussian E

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem gm_nonneg [FiniteDimensional ℝ E] [BorelSpace E] (j : ℕ) : 0 ≤ gm E j := integral_nonneg fun _ => by positivity

section

variable {B : Type*} [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B] {p : B → ℝ} {ν : Measure B} [IsProbabilityMeasure ν]

/-- **The mean over the batch and the refresh vector** `ζ` of a function that is at most a linear function of `ζ` plus a multiple of `‖ζ‖ ^ j`. The linear term has mean
zero. -/
theorem one (hν : ∀ b, ν.real {b} = p b) {f : B × E → ℝ} (f0 : ∀ o, 0 ≤ f o) {u : B → ℝ} {w : B → E} {r : ℝ} (j : ℕ)
    (hf : ∀ b ζ, f (b, ζ) ≤ u b + ⟪w b, ζ⟫ + r * ‖ζ‖ ^ j) :
    ∫⁻ o, ENNReal.ofReal (f o) ∂ν.prod (stdGaussian E) ≤ ENNReal.ofReal (∑ b, p b * u b + r * gm E j) := by
  obtain ⟨c, hc⟩ : ∃ c, c = r * gm E j := ⟨_, rfl⟩
  have p0 : ∀ b, 0 ≤ p b := fun b => by rw [← hν]; exact measureReal_nonneg
  have p1 : ∑ b, p b = 1 := by simp only [← hν]; rw [sum_measureReal_singleton]; simp
  have i0 : ∀ b, Integrable (fun ζ : E => ⟪w b, ζ⟫) (stdGaussian E) := fun b =>
    (RadiusHmc.inner_int (w b) 1).congr (.of_forall fun ζ => pow_one _)
  have i1 : ∀ b, Integrable (fun ζ : E => u b + ⟪w b, ζ⟫) (stdGaussian E) := fun b => (integrable_const _).add (i0 b)
  have i2 : Integrable (fun ζ : E => r * ‖ζ‖ ^ j) (stdGaussian E) := (RadiusHmc.norm_int j).const_mul r
  have ig : ∀ b, Integrable (fun ζ : E => u b + ⟪w b, ζ⟫ + r * ‖ζ‖ ^ j) (stdGaussian E) := fun b => (i1 b).add i2
  have g0 : ∀ b (ζ : E), 0 ≤ u b + ⟪w b, ζ⟫ + r * ‖ζ‖ ^ j := fun b ζ => (f0 (b, ζ)).trans (hf b ζ)
  have val : ∀ b, ∫ ζ, (u b + ⟪w b, ζ⟫ + r * ‖ζ‖ ^ j) ∂stdGaussian E = u b + c := fun b => by
    rw [integral_add (i1 b) i2, integral_add (integrable_const _) (i0 b), integral_const_mul, (RadiusHmc.inner_moments (w b)).1, hc, gm]
    simp
  have v0 : ∀ b, 0 ≤ u b + c := fun b => by rw [← val b]; exact integral_nonneg (g0 b)
  have mb : ∀ b, ν {b} = ENNReal.ofReal (p b) := fun b => by rw [← hν, ofReal_measureReal]
  have mg : Measurable fun o : B × E => ENNReal.ofReal (u o.1 + ⟪w o.1, o.2⟫ + r * ‖o.2‖ ^ j) :=
    measurable_from_prod_countable_right fun b => by fun_prop
  calc ∫⁻ o, ENNReal.ofReal (f o) ∂ν.prod (stdGaussian E)
      ≤ ∫⁻ o, ENNReal.ofReal (u o.1 + ⟪w o.1, o.2⟫ + r * ‖o.2‖ ^ j) ∂ν.prod (stdGaussian E) :=
        lintegral_mono fun o => ENNReal.ofReal_le_ofReal (hf o.1 o.2)
    _ = ∑ b, ENNReal.ofReal (u b + c) * ENNReal.ofReal (p b) := by
        rw [lintegral_prod _ mg.aemeasurable, lintegral_fintype]
        refine sum_congr rfl fun b _ => ?_
        rw [mb, ← ofReal_integral_eq_lintegral_ofReal (ig b) (.of_forall (g0 b)), val]
    _ = ENNReal.ofReal (∑ b, (u b + c) * p b) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun b _ => mul_nonneg (v0 b) (p0 b)]
        exact sum_congr rfl fun b _ => (ENNReal.ofReal_mul (v0 b)).symm
    _ = _ := by
        congr 1
        simp only [add_mul, sum_add_distrib]
        rw [← mul_sum, p1, mul_one, hc]
        congr 1
        exact sum_congr rfl fun b _ => mul_comm _ _

end

/-- **The moments of the velocity after one step** shrink by the factor `1 - α / 4`, up to a constant. The constant `L` depends on the order `j + 2`, on the constants of
the comparison and on the dimension. -/
theorem vel (j : ℕ) {C α : ℝ} (α0 : 0 < α) : ∃ L : ℝ, 0 ≤ L ∧ ∀ {B : Type*} [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    {p : B → ℝ} {H : E →L[ℝ] E} {s : E → E} {n : B → E → E} {K : B → E → E →L[ℝ] E} {m q₀ : E} {h c σ e : ℝ}, Cmp p H s n K m q₀ h c σ e C α →
    ∀ (ν : Measure B) [IsProbabilityMeasure ν], (∀ b, ν.real {b} = p b) → ∀ z : E × E,
    ∫⁻ w, ENNReal.ofReal (‖(F1 s n K h c σ z w).2‖ ^ (j + 2)) ∂ν.prod (stdGaussian E) ≤ ENNReal.ofReal ((1 - α / 4) * ‖z.2‖ ^ (j + 2) + L) := by
  by_cases C1 : 1 ≤ C
  swap
  · exact ⟨0, le_rfl, fun D => absurd D.C1 C1⟩
  obtain ⟨c₀, c00, sum⟩ := add_pow (j + 1) (δ := α / 2) (by positivity)
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = c₀ * 2 ^ (j + 1) := ⟨_, rfl⟩
  have L0 : 0 ≤ L := by rw [hL]; positivity
  refine ⟨L * (2 * C) ^ (j + 2) + L * gm E (j + 2), by have := gm_nonneg (E := E) (j + 2); positivity, ?_⟩
  intro B _ _ _ p H s n K m q₀ h c σ e D ν _ hν z
  have a1 := D.α1
  have c1 := D.c1
  have c0 := D.c0
  have s0 := D.σ0
  have s1 := (σ_le D).1
  obtain ⟨y, hy⟩ : ∃ y, y = mid h z := ⟨_, rfl⟩
  have pt : ∀ b (ζ : E), ‖(F1 s n K h c σ z (b, ζ)).2‖ ^ (j + 2) ≤
      ((1 + α / 2) * ‖K b y z.2‖ ^ (j + 2) + L * (2 * C) ^ (j + 2)) + ⟪(0 : E), ζ⟫ + L * ‖ζ‖ ^ (j + 2) := fun b ζ => by
    have v1 : (F1 s n K h c σ z (b, ζ)).2 = c • (K b y z.2 + h • (s y + n b y)) + σ • ζ := by rw [hy]; rfl
    have hr : ‖h • (s y + n b y)‖ ≤ 2 * C := by
      rw [norm_smul, norm_eq_abs, abs_of_pos D.h0]
      have := mul_le_mul_of_nonneg_left (norm_add_le (s y) (n b y)) D.h0.le
      linarith [D.bds y, D.bdn b y]
    have k1 : ‖(F1 s n K h c σ z (b, ζ)).2‖ ≤ ‖K b y z.2‖ + (2 * C + ‖ζ‖) := by
      rw [v1]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, norm_eq_abs, norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ c), abs_of_nonneg s0]
      have h1 : c * ‖K b y z.2 + h • (s y + n b y)‖ ≤ ‖K b y z.2‖ + 2 * C :=
        (mul_le_of_le_one_left (norm_nonneg _) c1).trans ((norm_add_le _ _).trans (by linarith))
      have h2 : σ * ‖ζ‖ ≤ ‖ζ‖ := mul_le_of_le_one_left (norm_nonneg _) s1
      linarith
    have k2 := sum ‖K b y z.2‖ (2 * C + ‖ζ‖) (norm_nonneg _) (by positivity)
    have k3 : (2 * C + ‖ζ‖) ^ (j + 2) ≤ 2 ^ (j + 1) * ((2 * C) ^ (j + 2) + ‖ζ‖ ^ (j + 2)) := add_pow_le (by positivity) (norm_nonneg _) (j + 2)
    have k4 := mul_le_mul_of_nonneg_left k3 c00
    refine (pow_le_pow_left₀ (norm_nonneg _) k1 _).trans (k2.trans ?_)
    rw [inner_zero_left, hL]
    linarith
  refine (one hν (f := fun w => ‖(F1 s n K h c σ z w).2‖ ^ (j + 2)) (fun o => by positivity) (j + 2) pt).trans (ENNReal.ofReal_le_ofReal ?_)
  have k1 : ∑ b, p b * ‖K b y z.2‖ ^ (j + 2) ≤ (1 - α) * ‖z.2‖ ^ (j + 2) := by
    calc _ ≤ ∑ b, ‖z.2‖ ^ j * (p b * ‖K b y z.2‖ ^ 2) := sum_le_sum fun b _ => by
          have k := pow_le_pow_left₀ (norm_nonneg _) (K_le D b y z.2) j
          have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right k (sq_nonneg ‖K b y z.2‖)) (D.p0 b)
          calc _ = p b * (‖K b y z.2‖ ^ j * ‖K b y z.2‖ ^ 2) := by rw [pow_add]
            _ ≤ _ := this
            _ = _ := by ring
      _ ≤ ‖z.2‖ ^ j * ((1 - α) * ‖z.2‖ ^ 2) := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (K_sq D y z.2) (by positivity)
      _ = _ := by rw [pow_add]; ring
  have k2 : ∑ b, p b * ((1 + α / 2) * ‖K b y z.2‖ ^ (j + 2) + L * (2 * C) ^ (j + 2)) = (1 + α / 2) * ∑ b, p b * ‖K b y z.2‖ ^ (j + 2) + L * (2 * C) ^ (j + 2) := by
    simp only [mul_add, sum_add_distrib]
    rw [← sum_mul, D.p1, one_mul, mul_sum]
    congr 1
    exact sum_congr rfl fun b _ => by ring
  have k3 : (1 + α / 2) * (1 - α) ≤ 1 - α / 4 := by nlinarith
  have k4 := mul_le_mul_of_nonneg_left k1 (show 0 ≤ 1 + α / 2 by positivity)
  have k5 := mul_le_mul_of_nonneg_right k3 (show 0 ≤ ‖z.2‖ ^ (j + 2) by positivity)
  rw [k2]
  linarith

end RTS.BigLongPow
