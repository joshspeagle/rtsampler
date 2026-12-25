import RTS.Dynamics.Flow.FlowReversalGaussian
import RTS.Dynamics.PolarGaussian.SphereMoments

/-!
# The flow on the Gaussian in high dimension (paper: `prop:uturn-shift`)

In the orbital angle `θ = t/√N`, with `V = √N u` and `N = D`, a ray solves `X' = V`,
`V' = -(N/(N-1)) (X - (X·V/N) V)`. With `r = |X|²/N - 1` and `Q = X·V/N` the function
`r²/2 + Q²` satisfies a Gronwall inequality, so the ray stays close to the rotation
`(cos θ X₀ + sin θ V₀, cos θ V₀ - sin θ X₀)`. All bounds hold for every start, and their right-hand
sides have bounded means under `ρ₀`.
-/

open MeasureTheory Measure Real Set Metric ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.LargeFlow

open Sampler FlowMap FlowVarW GaussianStart

/-! ### One ray against a rotation -/

section ray

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A ray of the flow of `N(0, I_N)` in the orbital angle, with the velocity `V = √N u`. -/
structure Scaled (N : ℝ) (X V : ℝ → E) : Prop where
  dX : ∀ θ, HasDerivAt X (V θ) θ
  dV : ∀ θ, HasDerivAt V (-(N / (N - 1)) • (X θ - (⟪X θ, V θ⟫ / N) • V θ)) θ
  nV : ∀ θ, ‖V θ‖ ^ 2 = N

/-- `r²/2 + Q²` with `r = |x|²/N - 1` and `Q = x·v/N`. -/
noncomputable def en (N : ℝ) (x v : E) : ℝ := (‖x‖ ^ 2 / N - 1) ^ 2 / 2 + (⟪x, v⟫ / N) ^ 2

theorem en_nonneg (N : ℝ) (x v : E) : 0 ≤ en N x v := by unfold en; positivity

variable {N : ℝ} {X V : ℝ → E}

theorem Scaled.norm_V (h : Scaled N X V) (θ : ℝ) : ‖V θ‖ = √N := by
  rw [← h.nV θ, sqrt_sq (norm_nonneg _)]

theorem Scaled.norm_X (h : Scaled N X V) {θ : ℝ} (h0 : 0 ≤ θ) : ‖X θ - X 0‖ ≤ √N * θ := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := univ) (C := √N) (f := X)
    (fun x _ => (h.dX x).hasDerivWithinAt) (fun x _ => (h.norm_V x).le) convex_univ
    (mem_univ 0) (mem_univ θ)
  simpa [abs_of_nonneg h0] using this

theorem Scaled.en_deriv (h : Scaled N X V) (hN : 1 < N) (θ : ℝ) :
    HasDerivAt (fun θ => en N (X θ) (V θ)) (2 * (⟪X θ, V θ⟫ / N) * ((⟪X θ, V θ⟫ / N) ^ 2 -
      (‖X θ‖ ^ 2 / N - (⟪X θ, V θ⟫ / N) ^ 2) / (N - 1))) θ := by
  have n0 : N ≠ 0 := by linarith
  have n1 : N - 1 ≠ 0 := by linarith
  have hR := (((h.dX θ).norm_sq.div_const N).sub_const 1).fun_pow 2
  have hQ := (((h.dX θ).inner ℝ (h.dV θ)).div_const N).fun_pow 2
  refine ((hR.div_const 2).fun_add hQ).congr_deriv ?_
  have hv := h.nV θ
  simp only [inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq, hv]
  norm_num
  field_simp
  ring

/-- Gronwall: `r²/2 + Q²` grows at most like `e^{2Bθ}`, where `B` bounds `|X|/√N`. -/
theorem Scaled.en_le (h : Scaled N X V) (hN : 2 ≤ N) {B Θ : ℝ} (hB : 0 < B)
    (hX : ∀ θ ∈ Icc 0 Θ, ‖X θ‖ ≤ B * √N) :
    ∀ θ ∈ Icc 0 Θ, en N (X θ) (V θ) ≤ (en N (X 0) (V 0) + B ^ 2 / (N - 1)) * exp (2 * B * θ) := by
  have n0 : 0 < N := by linarith
  have n1 : 0 < N - 1 := by linarith
  have G := norm_le_gronwallBound_of_norm_deriv_right_le (f := fun θ => en N (X θ) (V θ))
    (a := 0) (b := Θ) (δ := en N (X 0) (V 0)) (K := 2 * B) (ε := 2 * B ^ 3 / (N - 1))
    (fun θ _ => (h.en_deriv (by linarith) θ).continuousAt.continuousWithinAt)
    (fun θ _ => (h.en_deriv (by linarith) θ).hasDerivWithinAt)
    (by rw [Real.norm_of_nonneg (en_nonneg _ _ _)]) (fun θ hθ => by
      have b := hX θ ⟨hθ.1, hθ.2.le⟩
      set R := ‖X θ‖ ^ 2 / N with hR
      set Q := ⟪X θ, V θ⟫ / N with hQ
      have R1 : R ≤ B ^ 2 := by
        rw [hR, div_le_iff₀ n0]
        calc ‖X θ‖ ^ 2 ≤ (B * √N) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) b 2
          _ = B ^ 2 * N := by rw [mul_pow, sq_sqrt n0.le]
      have R2 : Q ^ 2 ≤ R := by
        have c := abs_real_inner_le_norm (X θ) (V θ)
        have c2 : ⟪X θ, V θ⟫ ^ 2 ≤ ‖X θ‖ ^ 2 * N := by
          rw [← sq_abs, ← h.nV θ, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) c 2
        rw [hQ, hR, div_pow, div_le_div_iff₀ (by positivity) n0]
        nlinarith
      have Q1 : |Q| ≤ B := by
        have := R2.trans R1
        exact abs_le_of_sq_le_sq this hB.le
      rw [Real.norm_of_nonneg (en_nonneg _ _ _), norm_eq_abs, abs_mul, abs_mul, abs_two]
      have e1 : |Q ^ 2 - (R - Q ^ 2) / (N - 1)| ≤ Q ^ 2 + B ^ 2 / (N - 1) := by
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg (sq_nonneg Q), abs_of_nonneg (div_nonneg (by linarith) n1.le)]
        gcongr
        linarith [sq_nonneg Q]
      have e2 : Q ^ 2 ≤ en N (X θ) (V θ) := by
        unfold en; linarith [sq_nonneg (‖X θ‖ ^ 2 / N - 1)]
      calc 2 * |Q| * |Q ^ 2 - (R - Q ^ 2) / (N - 1)| ≤ 2 * B * (en N (X θ) (V θ) + B ^ 2 / (N - 1)) := by
            gcongr; exact e1.trans (by linarith)
        _ = _ := by ring)
  intro θ hθ
  have g := G θ hθ
  rw [Real.norm_of_nonneg (en_nonneg _ _ _), sub_zero, gronwallBound_of_K_ne_0 (by positivity)] at g
  refine g.trans ?_
  have e : 2 * B ^ 3 / (N - 1) / (2 * B) = B ^ 2 / (N - 1) := by field_simp
  have p : 0 ≤ B ^ 2 / (N - 1) := by positivity
  simp only [e]; nlinarith

/-- In the rotating frame the ray moves by at most `L θ`. -/
theorem Scaled.frame (h : Scaled N X V) {L Θ : ℝ}
    (hL : ∀ θ ∈ Icc 0 Θ, ‖X θ + -(N / (N - 1)) • (X θ - (⟪X θ, V θ⟫ / N) • V θ)‖ ≤ L) :
    ∀ θ ∈ Icc 0 Θ, ‖(cos θ • X θ - sin θ • V θ) - X 0‖ ≤ L * θ ∧
      ‖(sin θ • X θ + cos θ • V θ) - V 0‖ ≤ L * θ := by
  intro θ hθ
  have z0 : (0 : ℝ) ∈ Icc 0 Θ := ⟨le_rfl, hθ.1.trans hθ.2⟩
  constructor
  · have hd : ∀ x, HasDerivAt (fun θ => cos θ • X θ - sin θ • V θ)
        (-sin x • (X x + -(N / (N - 1)) • (X x - (⟪X x, V x⟫ / N) • V x))) x := fun x =>
      (((hasDerivAt_cos x).fun_smul (h.dX x)).fun_sub ((hasDerivAt_sin x).fun_smul (h.dV x))).congr_deriv
        (by module)
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := L)
      (fun x _ => (hd x).hasDerivWithinAt) (fun x hx => by
        rw [norm_smul, norm_neg, norm_eq_abs]
        exact (mul_le_of_le_one_left (norm_nonneg _) (abs_sin_le_one x)).trans (hL x hx))
      (convex_Icc 0 Θ) z0 hθ
    simpa [abs_of_nonneg hθ.1] using this
  · have hd : ∀ x, HasDerivAt (fun θ => sin θ • X θ + cos θ • V θ)
        (cos x • (X x + -(N / (N - 1)) • (X x - (⟪X x, V x⟫ / N) • V x))) x := fun x =>
      (((hasDerivAt_sin x).fun_smul (h.dX x)).fun_add ((hasDerivAt_cos x).fun_smul (h.dV x))).congr_deriv
        (by module)
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := L)
      (fun x _ => (hd x).hasDerivWithinAt) (fun x hx => by
        rw [norm_smul, norm_eq_abs]
        exact (mul_le_of_le_one_left (norm_nonneg _) (abs_cos_le_one x)).trans (hL x hx))
      (convex_Icc 0 Θ) z0 hθ
    simpa [abs_of_nonneg hθ.1] using this

theorem rot_sq (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) (a b : E) :
    ‖c • a + s • b‖ ^ 2 + ‖c • b - s • a‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, norm_smul, norm_smul,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm a b, norm_eq_abs, norm_eq_abs, mul_pow, mul_pow, mul_pow, mul_pow, sq_abs, sq_abs]
  linear_combination (‖a‖ ^ 2 + ‖b‖ ^ 2) * h

/-- The constant of `near`. -/
noncomputable def CC (Θ : ℝ) : ℝ :=
  40 * Θ ^ 2 * (2 + Θ) ^ 2 * exp (2 * (2 + Θ) * Θ) + 11 + (1 + Θ) ^ 2

theorem CC_pos {Θ : ℝ} (h : 0 ≤ Θ) : 0 < CC Θ := by unfold CC; positivity

/-- The squared distance `|X - X̂|² + |V - V̂|²` to the rotation, for every start. -/
noncomputable def dev (X V : ℝ → E) (θ : ℝ) : ℝ :=
  ‖X θ - (cos θ • X 0 + sin θ • V 0)‖ ^ 2 + ‖V θ - (cos θ • V 0 - sin θ • X 0)‖ ^ 2

set_option maxHeartbeats 1000000 in
theorem Scaled.near (h : Scaled N X V) (hN : 2 ≤ N) {Θ : ℝ} (hΘ : 0 ≤ Θ) {θ : ℝ} (hθ : θ ∈ Icc 0 Θ) :
    dev X V θ ≤ CC Θ * (1 + N * en N (X 0) (V 0)) := by
  have n0 : 0 < N := by linarith
  have n1 : 0 < N - 1 := by linarith
  have s0 : 0 < √N := sqrt_pos.mpr n0
  have ss : √N ^ 2 = N := sq_sqrt n0.le
  have c1 : 1 / (N - 1) ≤ 2 / N := by rw [div_le_div_iff₀ n1 n0]; linarith
  have c2 : N / (N - 1) ≤ 2 := by rw [div_le_iff₀ n1]; linarith
  have e0 := en_nonneg N (X 0) (V 0)
  obtain ⟨B, hB⟩ : ∃ B, B = 2 + Θ := ⟨_, rfl⟩
  have B0 : 0 < B := by linarith
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = exp (2 * B * Θ) := ⟨_, rfl⟩
  have Z1 : 1 ≤ Z := by rw [hZ]; exact one_le_exp (by positivity)
  have nX : ∀ θ ∈ Icc 0 Θ, ‖X θ‖ ≤ ‖X 0‖ + √N * Θ := fun θ hθ => by
    have a := h.norm_X hθ.1
    have b := norm_add_le (X θ - X 0) (X 0)
    rw [sub_add_cancel] at b
    nlinarith [hθ.2]
  have hsq : cos θ ^ 2 + sin θ ^ 2 = 1 := by rw [add_comm]; exact sin_sq_add_cos_sq θ
  rcases le_or_gt ‖X 0‖ (2 * √N) with hx | hx
  · -- concentrated starts
    have hX : ∀ θ ∈ Icc 0 Θ, ‖X θ‖ ≤ B * √N := fun θ hθ => (nX θ hθ).trans (by rw [hB]; linarith)
    have hE := h.en_le hN B0 hX
    obtain ⟨q, hq⟩ : ∃ q, q = √((en N (X 0) (V 0) + 2 * B ^ 2 / N) * Z) := ⟨_, rfl⟩
    have q0 : 0 ≤ q := hq ▸ sqrt_nonneg _
    have q2 : q ^ 2 = (en N (X 0) (V 0) + 2 * B ^ 2 / N) * Z := by rw [hq, sq_sqrt (by positivity)]
    have hQ : ∀ θ ∈ Icc 0 Θ, |⟪X θ, V θ⟫ / N| ≤ q := fun θ hθ => by
      have a := hE θ hθ
      have b : B ^ 2 / (N - 1) ≤ 2 * B ^ 2 / N := by
        have := mul_le_mul_of_nonneg_left c1 (sq_nonneg B)
        calc B ^ 2 / (N - 1) = B ^ 2 * (1 / (N - 1)) := by ring
          _ ≤ B ^ 2 * (2 / N) := this
          _ = _ := by ring
      have c : exp (2 * B * θ) ≤ Z := by
        rw [hZ]; exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left hθ.2 (by positivity))
      have d : (⟪X θ, V θ⟫ / N) ^ 2 ≤ q ^ 2 := by
        rw [q2]
        have : (⟪X θ, V θ⟫ / N) ^ 2 ≤ en N (X θ) (V θ) := by
          unfold en; linarith [sq_nonneg (‖X θ‖ ^ 2 / N - 1)]
        refine this.trans (a.trans ?_)
        have : 0 ≤ B ^ 2 / (N - 1) := by positivity
        gcongr
      exact abs_le_of_sq_le_sq d q0
    obtain ⟨L, hL⟩ : ∃ L, L = 2 * B / √N + 2 * q * √N := ⟨_, rfl⟩
    have L0 : 0 ≤ L := by rw [hL]; positivity
    have F := h.frame (L := L) (Θ := Θ) (fun θ hθ => by
      have e : X θ + -(N / (N - 1)) • (X θ - (⟪X θ, V θ⟫ / N) • V θ) =
          (N / (N - 1) * (⟪X θ, V θ⟫ / N)) • V θ - (1 / (N - 1)) • X θ := by
        have : N / (N - 1) = 1 + 1 / (N - 1) := by field_simp; ring
        rw [this]; module
      rw [e]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, norm_smul, h.norm_V, norm_eq_abs, norm_eq_abs, abs_mul,
        abs_of_pos (by positivity : 0 < N / (N - 1)), abs_of_pos (by positivity : 0 < 1 / (N - 1))]
      have a1 : 1 / (N - 1) * ‖X θ‖ ≤ 2 * B / √N := by
        calc 1 / (N - 1) * ‖X θ‖ ≤ 2 / N * (B * √N) := by gcongr; exact hX θ hθ
          _ = 2 * B * √N / √N ^ 2 := by rw [ss]; ring
          _ = 2 * B / √N := by field_simp
      have a2 : N / (N - 1) * |⟪X θ, V θ⟫ / N| * √N ≤ 2 * q * √N := by gcongr; exact hQ θ hθ
      rw [hL]; linarith) θ hθ
    obtain ⟨f1, f2⟩ := F
    have L2 : L ^ 2 ≤ 4 * B ^ 2 + 8 * (N * en N (X 0) (V 0) + 2 * B ^ 2) * Z := by
      have a : L ^ 2 ≤ 2 * ((2 * B / √N) ^ 2 + (2 * q * √N) ^ 2) := by
        rw [hL]; nlinarith [sq_nonneg (2 * B / √N - 2 * q * √N)]
      have b : (2 * B / √N) ^ 2 ≤ 2 * B ^ 2 := by
        rw [div_pow, ss, div_le_iff₀ n0]; nlinarith [sq_nonneg B]
      have c : (2 * q * √N) ^ 2 = 4 * (N * en N (X 0) (V 0) + 2 * B ^ 2) * Z := by
        rw [mul_pow, mul_pow, ss, q2]; field_simp; ring
      rw [c] at a; linarith
    have eX : X θ - (cos θ • X 0 + sin θ • V 0) =
        cos θ • ((cos θ • X θ - sin θ • V θ) - X 0) + sin θ • ((sin θ • X θ + cos θ • V θ) - V 0) := by
      have : X θ = (cos θ ^ 2 + sin θ ^ 2) • X θ := by rw [hsq, one_smul]
      nth_rewrite 1 [this]; module
    have eV : V θ - (cos θ • V 0 - sin θ • X 0) =
        cos θ • ((sin θ • X θ + cos θ • V θ) - V 0) - sin θ • ((cos θ • X θ - sin θ • V θ) - X 0) := by
      have : V θ = (cos θ ^ 2 + sin θ ^ 2) • V θ := by rw [hsq, one_smul]
      nth_rewrite 1 [this]; module
    rw [dev, eX, eV, rot_sq _ _ hsq]
    have g1 := pow_le_pow_left₀ (norm_nonneg _) f1 2
    have g2 := pow_le_pow_left₀ (norm_nonneg _) f2 2
    have t2 : θ ^ 2 ≤ Θ ^ 2 := pow_le_pow_left₀ hθ.1 hθ.2 2
    have g3 : (L * θ) ^ 2 ≤ (4 * B ^ 2 + 8 * (N * en N (X 0) (V 0) + 2 * B ^ 2) * Z) * Θ ^ 2 := by
      rw [mul_pow]; exact mul_le_mul L2 t2 (sq_nonneg _) (by positivity)
    have Ne : 0 ≤ N * en N (X 0) (V 0) := by positivity
    have B2 : 4 ≤ B ^ 2 := by rw [hB]; nlinarith
    have fin : 2 * ((4 * B ^ 2 + 8 * (N * en N (X 0) (V 0) + 2 * B ^ 2) * Z) * Θ ^ 2) ≤
        40 * Θ ^ 2 * B ^ 2 * Z * (1 + N * en N (X 0) (V 0)) := by
      have a1 : B ^ 2 * Θ ^ 2 ≤ B ^ 2 * Θ ^ 2 * Z := le_mul_of_one_le_right (by positivity) Z1
      have a2 : N * en N (X 0) (V 0) * Z * Θ ^ 2 * 4 ≤ N * en N (X 0) (V 0) * Z * Θ ^ 2 * B ^ 2 :=
        mul_le_mul_of_nonneg_left B2 (by positivity)
      nlinarith
    have : 40 * Θ ^ 2 * B ^ 2 * Z * (1 + N * en N (X 0) (V 0)) ≤ CC Θ * (1 + N * en N (X 0) (V 0)) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [CC, hZ, hB]; nlinarith [sq_nonneg (1 + Θ)]
    linarith
  · -- the other starts
    obtain ⟨R, hR⟩ : ∃ R, R = ‖X 0‖ ^ 2 / N := ⟨_, rfl⟩
    have xR : ‖X 0‖ ^ 2 = N * R := by rw [hR]; field_simp
    have R4 : 4 < R := by
      rw [hR, lt_div_iff₀ n0, ← ss]; nlinarith
    have v0 := h.norm_V 0
    have x0 := norm_nonneg (X 0)
    have d1 : ‖X θ - (cos θ • X 0 + sin θ • V 0)‖ ≤ 2 * ‖X 0‖ + √N * (1 + Θ) := by
      have a := norm_sub_le (X θ) (cos θ • X 0 + sin θ • V 0)
      have b := norm_add_le (cos θ • X 0) (sin θ • V 0)
      rw [norm_smul, norm_smul, v0, norm_eq_abs, norm_eq_abs] at b
      have c := mul_le_mul_of_nonneg_right (abs_cos_le_one θ) x0
      have d := mul_le_mul_of_nonneg_right (abs_sin_le_one θ) s0.le
      linarith [nX θ hθ]
    have d2 : ‖V θ - (cos θ • V 0 - sin θ • X 0)‖ ≤ ‖X 0‖ + 2 * √N := by
      have a := norm_sub_le (V θ) (cos θ • V 0 - sin θ • X 0)
      have b := norm_sub_le (cos θ • V 0) (sin θ • X 0)
      rw [norm_smul, norm_smul, v0, norm_eq_abs, norm_eq_abs] at b
      have c := mul_le_mul_of_nonneg_right (abs_sin_le_one θ) x0
      have d := mul_le_mul_of_nonneg_right (abs_cos_le_one θ) s0.le
      linarith [h.norm_V θ]
    have g1 := pow_le_pow_left₀ (norm_nonneg _) d1 2
    have g2 := pow_le_pow_left₀ (norm_nonneg _) d2 2
    have g3 : (2 * ‖X 0‖ + √N * (1 + Θ)) ^ 2 ≤ N * (8 * R + 2 * (1 + Θ) ^ 2) := by
      have : (√N * (1 + Θ)) ^ 2 = N * (1 + Θ) ^ 2 := by rw [mul_pow, ss]
      nlinarith [sq_nonneg (2 * ‖X 0‖ - √N * (1 + Θ))]
    have g4 : (‖X 0‖ + 2 * √N) ^ 2 ≤ N * (2 * R + 8) := by
      have : (2 * √N) ^ 2 = 4 * N := by rw [mul_pow, ss]; ring
      nlinarith [sq_nonneg (‖X 0‖ - 2 * √N)]
    have hen : (R - 1) ^ 2 / 2 ≤ en N (X 0) (V 0) := by
      rw [en, ← hR]; linarith [sq_nonneg (⟪X 0, V 0⟫ / N)]
    have s1 : 10 * R + 8 ≤ 11 * ((R - 1) ^ 2 / 2) := by nlinarith
    have s2 : 2 * (1 + Θ) ^ 2 ≤ (1 + Θ) ^ 2 * ((R - 1) ^ 2 / 2) := by
      have : 4 ≤ (R - 1) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (1 + Θ)]
    have s3 : dev X V θ ≤ N * ((11 + (1 + Θ) ^ 2) * ((R - 1) ^ 2 / 2)) := by
      rw [dev]
      have : N * (8 * R + 2 * (1 + Θ) ^ 2) + N * (2 * R + 8) ≤
          N * ((11 + (1 + Θ) ^ 2) * ((R - 1) ^ 2 / 2)) := by
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by linarith) n0.le
      linarith
    have s4 : N * ((11 + (1 + Θ) ^ 2) * ((R - 1) ^ 2 / 2)) ≤ CC Θ * (N * en N (X 0) (V 0)) := by
      have a : 11 + (1 + Θ) ^ 2 ≤ CC Θ := by
        have : 0 ≤ 40 * Θ ^ 2 * (2 + Θ) ^ 2 * exp (2 * (2 + Θ) * Θ) := by positivity
        unfold CC; linarith
      calc N * ((11 + (1 + Θ) ^ 2) * ((R - 1) ^ 2 / 2)) ≤ N * (CC Θ * en N (X 0) (V 0)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul a hen (by positivity) (CC_pos hΘ).le) n0.le
        _ = _ := by ring
    have := CC_pos hΘ
    linarith

end ray

/-! ### The flow in the orbital angle -/

section flow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

variable (E) in
/-- The dimension as a real number. -/
noncomputable def dm : ℝ := Module.finrank ℝ E

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem cod_eq (hD : 2 ≤ Module.finrank ℝ E) : (cod E : ℝ) = dm E - 1 := by
  rw [cod, dm, Nat.cast_sub (by omega), Nat.cast_one]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem two_le_dm (hD : 2 ≤ Module.finrank ℝ E) : 2 ≤ dm E := by rw [dm]; exact_mod_cast hD

/-- Position and velocity `V = √D u` at the orbital angle `θ`, that is at the arc `√D θ`. -/
noncomputable def pos (z : Phase E) (θ : ℝ) : E := (flow (G E) (√(dm E) * θ) z).1
noncomputable def vel (z : Phase E) (θ : ℝ) : E := √(dm E) • ((flow (G E) (√(dm E) * θ) z).2 : E)

omit [MeasurableSpace E] [BorelSpace E] in
theorem start_eq (z : Phase E) : pos z 0 = z.1 ∧ vel z 0 = √(dm E) • (z.2 : E) := by
  simp [pos, vel, flow_zero lip_G]

omit [MeasurableSpace E] [BorelSpace E] in
theorem scaled (hD : 2 ≤ Module.finrank ℝ E) (z : Phase E) : Scaled (dm E) (pos z) (vel z) := by
  have N2 := two_le_dm hD
  have n0 : 0 < dm E := by linarith
  have n1 : dm E - 1 ≠ 0 := by linarith
  have ss : √(dm E) * √(dm E) = dm E := mul_self_sqrt n0.le
  have hl : ∀ θ : ℝ, HasDerivAt (fun θ : ℝ => √(dm E) * θ) (√(dm E)) θ := fun θ => by
    simpa using (hasDerivAt_id' θ).const_mul (√(dm E))
  refine ⟨fun θ => ?_, fun θ => ?_, fun θ => ?_⟩
  · exact ((isRay_flow lip_G z (√(dm E) * θ)).1).scomp θ (hl θ)
  · have h := (((isRay_flow lip_G z (√(dm E) * θ)).2).scomp θ (hl θ)).const_smul (√(dm E))
    refine h.congr_deriv ?_
    simp only [pos, vel, tang, G, cod_eq hD, inner_smul_right, inner_neg_right, real_inner_comm]
    set x := (flow (G E) (√(dm E) * θ) z).1
    set u := ((flow (G E) (√(dm E) * θ) z).2 : E)
    rw [smul_smul, ss]
    have e : ∀ a : ℝ, (√(dm E) * a / dm E) • √(dm E) • u = a • u := fun a => by
      rw [smul_smul]; congr 1
      calc √(dm E) * a / dm E * √(dm E) = a * (√(dm E) * √(dm E)) / dm E := by ring
        _ = a := by rw [ss]; field_simp
    rw [e]
    match_scalars <;> field_simp
  · rw [vel, norm_smul, norm_dir, mul_one, Real.norm_of_nonneg (sqrt_nonneg _), sq_sqrt n0.le]

variable [Nontrivial E]

instance prob_rho : IsProbabilityMeasure (rho (L0 : E → ℝ)) := by rw [rho_L0]; infer_instance

/-- `D (r₀²/2 + Q₀²) = (|x₀|² - D)²/(2D) + (x₀·u₀)²`. -/
noncomputable def st (z : Phase E) : ℝ := (‖z.1‖ ^ 2 - dm E) ^ 2 / (2 * dm E) + ⟪z.1, (z.2 : E)⟫ ^ 2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
theorem st_nonneg (z : Phase E) : 0 ≤ st z := by unfold st dm; positivity

omit [MeasurableSpace E] [BorelSpace E] in
theorem st_eq (z : Phase E) : dm E * en (dm E) (pos z 0) (vel z 0) = st z := by
  have n0 : 0 < dm E := by unfold dm; exact_mod_cast Module.finrank_pos
  obtain ⟨a, b⟩ := start_eq z
  have ss : √(dm E) ^ 2 = dm E := sq_sqrt n0.le
  rw [en, a, b, st, real_inner_smul_right, div_pow, mul_pow, ss]
  field_simp

/-- The start has `E[D (r₀²/2 + Q₀²)] = 2`. -/
theorem mean_st : Integrable (st : Phase E → ℝ) (rho L0) ∧ ∫ z, st z ∂rho (L0 : E → ℝ) = 2 := by
  have n0 : 0 < dm E := by unfold dm; exact_mod_cast Module.finrank_pos
  obtain ⟨m2, m4⟩ := SphereMoments.norm_moments (E := E)
  have i2 := ChiMoments.integrable_norm (E := E) 2
  have i4 := ChiMoments.integrable_norm (E := E) 4
  have j : Integrable (fun x : E => (‖x‖ ^ 2 - dm E) ^ 2 / (2 * dm E)) (stdGaussian E) := by
    have : Integrable (fun x : E => 1 / (2 * dm E) * ‖x‖ ^ 4 - ‖x‖ ^ 2 + dm E / 2) (stdGaussian E) :=
      ((i4.const_mul _).sub i2).add (integrable_const _)
    refine this.congr (.of_forall fun x => ?_)
    beta_reduce; field_simp; ring
  have e1 : ∫ x : E, (‖x‖ ^ 2 - dm E) ^ 2 / (2 * dm E) ∂stdGaussian E = 1 := by
    have : ∀ x : E, (‖x‖ ^ 2 - dm E) ^ 2 / (2 * dm E) =
        (1 / (2 * dm E) * ‖x‖ ^ 4 - ‖x‖ ^ 2) + dm E / 2 := fun x => by field_simp; ring
    simp only [this]
    have s1 := integral_add ((i4.const_mul (1 / (2 * dm E))).sub i2)
      (integrable_const (μ := stdGaussian E) (dm E / 2))
    simp only [Pi.sub_apply] at s1
    rw [s1, integral_sub (i4.const_mul _) i2,
      integral_const_mul, m2, m4, integral_const, probReal_univ, one_smul]
    change 1 / (2 * dm E) * (dm E * (dm E + 2)) - dm E + dm E / 2 = 1
    field_simp; ring
  have k : ∀ u : Dir E, Integrable (fun x : E => ⟪x, (u : E)⟫ ^ 2) (stdGaussian E) := fun u =>
    ChiMoments.integrable_inner_sq _
  have ms : Measurable (st : Phase E → ℝ) := by unfold st; fun_prop
  have sec : ∀ u : Dir E, ∫ x : E, st (x, u) ∂stdGaussian E = 2 := fun u => by
    simp only [st]
    rw [integral_add j (k u), e1, SphereMoments.gauss_sq, norm_dir]; norm_num
  have i : Integrable (st : Phase E → ℝ) (rho L0) := by
    rw [rho_L0, integrable_prod_iff' ms.aestronglyMeasurable]
    refine ⟨.of_forall fun u => j.add (k u), ?_⟩
    have : (fun u : Dir E => ∫ x : E, ‖st (x, u)‖ ∂stdGaussian E) = fun _ => 2 := by
      funext u
      simp only [Real.norm_of_nonneg (st_nonneg _)]; exact sec u
    rw [this]; exact integrable_const _
  refine ⟨i, ?_⟩
  rw [rho_L0] at i ⊢
  rw [integral_prod_symm _ i]
  simp [sec]

end flow

end RTS.LargeFlow
