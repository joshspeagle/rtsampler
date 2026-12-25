import RTS.Optimality.BoundAttained.RandomKickConditions
import RTS.Bias.AveragedStep.GaussianSecondDifferences
import RTS.Directional.PoissonEquation.KineticOneStep
import RTS.Accuracy.BiasSize.PoissonUniqueGaussian

/-!
# An instance of `LamGo.kit`: the step with the exact score and normal noise (paper: `thm:optimal`)

The hypotheses of `LamGo.kit` can hold together. The step of this module uses the exact score at the midpoint, `kick = h (s - t p - G v) + √(2 h) A ζ` with a standard
normal vector `ζ` and `G = A Aᵀ`, and `r₁ = 0`.
* `aff_two`, `aff_three`: the mean of a product of two or three affine functions of a standard normal vector. Only the even part contributes (`even_part`).
* `kicks`: the kicks satisfy `LamDefs.KickM`.
* `plain`: the conclusion of `LamGo.kit` for this step, for every target of class (b) and every smooth `A` with bounded derivatives and `A Aᵀ ≥ g₀ > 0`.
* `normal`: a case without any hypothesis left, a normal target with the shift by a constant vector.
The modules `LamNorm*` prove `KickM` for the algorithm itself, which uses noisy gradients.
-/

open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.LamGoEx

open LamDefs LamStep LamStepMean DuoMatrix AvgGauss
open ChainStep (mid)
open CutSharp (BD)
open ContinuousLinearMap (adjoint)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-! ### Affine functions of a standard normal vector -/

/-- The mean of a function is the mean of its even part, because the law is symmetric. -/
theorem even_part {f g : E → ℝ} (i : Integrable f (stdGaussian E)) (h : ∀ ζ, f ζ + f (-ζ) = 2 * g ζ) :
    ∫ ζ, f ζ ∂stdGaussian E = ∫ ζ, g ζ ∂stdGaussian E := by
  have mp : MeasurePreserving (fun ζ : E => -ζ) (stdGaussian E) (stdGaussian E) := ⟨measurable_neg, map_neg⟩
  have j : Integrable (fun ζ => f (-ζ)) (stdGaussian E) := (mp.integrable_comp i.aestronglyMeasurable).mpr i
  have a : ∫ ζ, (f ζ + f (-ζ)) ∂stdGaussian E = 2 * ∫ ζ, g ζ ∂stdGaussian E := by simp only [h]; rw [integral_const_mul]
  rw [integral_add i j, AvgGauss.integral_neg f] at a
  linarith

theorem aff_le (α : ℝ) (u ζ : E) : |α + ⟪ζ, u⟫| ≤ (|α| + ‖u‖) * (1 + ‖ζ‖) := by
  have a := abs_real_inner_le_norm ζ u
  have b := abs_add_le α ⟪ζ, u⟫
  nlinarith [mul_nonneg (abs_nonneg α) (norm_nonneg ζ), norm_nonneg u]

theorem pair_int (u v : E) : Integrable (fun ζ : E => ⟪ζ, u⟫ * ⟪ζ, v⟫) (stdGaussian E) :=
  integrable_poly (by fun_prop) (B := (|0| + ‖u‖) * (|0| + ‖v‖)) (k := 2) fun ζ => by
    have a := aff_le 0 u ζ
    have b := aff_le 0 v ζ
    rw [zero_add] at a b
    rw [abs_mul]
    exact (mul_le_mul a b (abs_nonneg _) ((abs_nonneg _).trans a)).trans (le_of_eq (by ring))

/-- The mean of a product of two affine functions. -/
theorem aff_two (α β : ℝ) (u v : E) : ∫ ζ, (α + ⟪ζ, u⟫) * (β + ⟪ζ, v⟫) ∂stdGaussian E = α * β + ⟪u, v⟫ := by
  have i : Integrable (fun ζ : E => (α + ⟪ζ, u⟫) * (β + ⟪ζ, v⟫)) (stdGaussian E) :=
    integrable_poly (by fun_prop) (B := (|α| + ‖u‖) * (|β| + ‖v‖)) (k := 2) fun ζ => by
      rw [abs_mul]
      exact (mul_le_mul (aff_le α u ζ) (aff_le β v ζ) (abs_nonneg _) ((abs_nonneg _).trans (aff_le α u ζ))).trans (le_of_eq (by ring))
  rw [even_part (g := fun ζ => α * β + ⟪ζ, u⟫ * ⟪ζ, v⟫) i fun ζ => by rw [inner_neg_left, inner_neg_left]; ring,
    integral_add (integrable_const _) (pair_int u v), mean_pair, integral_const, probReal_univ, one_smul]

/-- The mean of a product of three affine functions. -/
theorem aff_three (α β δ : ℝ) (u v w : E) : ∫ ζ, (α + ⟪ζ, u⟫) * (β + ⟪ζ, v⟫) * (δ + ⟪ζ, w⟫) ∂stdGaussian E =
    α * β * δ + (α * ⟪v, w⟫ + β * ⟪u, w⟫ + δ * ⟪u, v⟫) := by
  have i : Integrable (fun ζ : E => (α + ⟪ζ, u⟫) * (β + ⟪ζ, v⟫) * (δ + ⟪ζ, w⟫)) (stdGaussian E) :=
    integrable_poly (by fun_prop) (B := (|α| + ‖u‖) * (|β| + ‖v‖) * (|δ| + ‖w‖)) (k := 3) fun ζ => by
      have a := aff_le α u ζ
      have b := aff_le β v ζ
      have a0 := (abs_nonneg _).trans a
      rw [abs_mul, abs_mul]
      exact (mul_le_mul (mul_le_mul a b (abs_nonneg _) a0) (aff_le δ w ζ) (abs_nonneg _) (mul_nonneg a0 ((abs_nonneg _).trans b))).trans
        (le_of_eq (by ring))
  have j₁ := (pair_int v w).const_mul α
  have j₂ := (pair_int u w).const_mul β
  have j₃ := (pair_int u v).const_mul δ
  have k₀ := integral_add (integrable_const (α * β * δ)) ((j₁.add j₂).add j₃)
  have k₁ := integral_add (j₁.add j₂) j₃
  have k₂ := integral_add j₁ j₂
  simp only [Pi.add_apply, integral_const_mul, mean_pair, integral_const, probReal_univ, one_smul] at k₀ k₁ k₂
  rw [even_part (g := fun ζ => α * β * δ + (α * (⟪ζ, v⟫ * ⟪ζ, w⟫) + β * (⟪ζ, u⟫ * ⟪ζ, w⟫) + δ * (⟪ζ, u⟫ * ⟪ζ, v⟫))) i fun ζ => by
    rw [inner_neg_left, inner_neg_left, inner_neg_left]; ring, k₀, k₁, k₂]

/-! ### The step -/

variable {s p : E → E} {G A : E → E →L[ℝ] E} {U : E → ℝ} {L t e g₀ : ℝ}

/-- **The kick of the plain step**: `h` times the drift at the midpoint, and normal noise with the covariance `2 h G`. -/
noncomputable def kick (s p : E → E) (G A : E → E →L[ℝ] E) (t e : ℝ) (z : E × E) (ζ : E) : E :=
  e ^ 2 • (s (mid (e ^ 2) z) - t • p (mid (e ^ 2) z) - G (mid (e ^ 2) z) z.2) + (e * √2) • A (mid (e ^ 2) z) ζ

theorem kick_le (C : Coef s p G L) (bA : ∀ x, ‖A x‖ ≤ L) (ht : |t| ≤ 1) (e0 : 0 < e) (e1 : e ≤ 1) (z : E × E) (ζ : E) :
    ‖kick s p G A t e z ζ‖ ≤ 5 * L * (e * ‖ζ‖ + e ^ 2 * nz z) := by
  have L0 := C.L0
  have a := drift_le C ht e0 e1 z
  have b : ‖A (mid (e ^ 2) z) ζ‖ ≤ L * ‖ζ‖ := ((A _).le_opNorm ζ).trans (by gcongr; exact bA _)
  have r : √2 ≤ 2 := by rw [sqrt_le_left (by norm_num)]; norm_num
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ e ^ 2), abs_of_nonneg (by positivity : 0 ≤ e * √2)]
  calc _ ≤ e ^ 2 * (5 * L * nz z) + e * 2 * (L * ‖ζ‖) := by gcongr
    _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg e0.le L0) (norm_nonneg ζ)]

omit [MeasurableSpace E] [BorelSpace E] in
/-- A coordinate of the kick is an affine function of the noise. -/
theorem kick_inner (t e : ℝ) (z : E × E) (ζ a : E) : ⟪kick s p G A t e z ζ, a⟫ =
    e ^ 2 * ⟪s (mid (e ^ 2) z) - t • p (mid (e ^ 2) z) - G (mid (e ^ 2) z) z.2, a⟫ + ⟪ζ, (e * √2) • adjoint (A (mid (e ^ 2) z)) a⟫ := by
  rw [kick, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, ContinuousLinearMap.adjoint_inner_right]

omit [MeasurableSpace E] [BorelSpace E] in
theorem noise_cov (hA : ∀ x a, A x (adjoint (A x) a) = G x a) (e : ℝ) (x a b : E) :
    ⟪(e * √2) • adjoint (A x) a, (e * √2) • adjoint (A x) b⟫ = 2 * e ^ 2 * ⟪a, G x b⟫ := by
  rw [real_inner_smul_left, real_inner_smul_right, ContinuousLinearMap.adjoint_inner_left, hA]
  linear_combination e ^ 2 * ⟪a, G x b⟫ * mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)

/-- **The kicks of the plain step satisfy `KickM`.** -/
theorem kicks (C : Coef s p G L) (cs : Continuous s) (cp : Continuous p) (cG : Continuous G) (cA : Continuous A) (bA : ∀ x, ‖A x‖ ≤ L)
    (hA : ∀ x a, A x (adjoint (A x) a) = G x a) :
    KickM (stdGaussian E) (fun ζ => ‖ζ‖) (fun _ _ _ _ => 0) (kick s p G A) s p G 1 (5 * L + 55 * L ^ 2 + 125 * L ^ 3) (1 / 4) := by
  have L0 := C.L0
  obtain ⟨R, hR⟩ : ∃ R, R = 5 * L + 55 * L ^ 2 + 125 * L ^ 3 := ⟨_, rfl⟩
  have R5 : 5 * L ≤ R := by rw [hR]; nlinarith [pow_nonneg L0 2, pow_nonneg L0 3]
  have R0 : 0 ≤ R := by rw [hR]; positivity
  rw [← hR]
  -- the drift, in one coordinate
  have dr : ∀ t : ℝ, |t| ≤ 1 → ∀ e : ℝ, 0 < e → e ≤ 1 → ∀ (z : E × E) (a : E),
      |e ^ 2 * ⟪s (mid (e ^ 2) z) - t • p (mid (e ^ 2) z) - G (mid (e ^ 2) z) z.2, a⟫| ≤ e ^ 2 * (5 * L * nz z) * ‖a‖ := fun t ht e e0 e1 z a => by
    have q : |⟪s (mid (e ^ 2) z) - t • p (mid (e ^ 2) z) - G (mid (e ^ 2) z) z.2, a⟫| ≤ 5 * L * nz z * ‖a‖ :=
      (abs_real_inner_le_norm _ _).trans (by gcongr; exact drift_le C ht e0 e1 z)
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ e ^ 2)]
    calc _ ≤ e ^ 2 * (5 * L * nz z * ‖a‖) := by gcongr
      _ = _ := by ring
  refine ⟨inferInstance, one_pos, le_rfl, R0, by norm_num, fun t e => measurable_const, fun t e => ?_, measurable_norm, fun ζ => norm_nonneg ζ, ?_,
    fun t ht e e0 e1 z ζ => ?_, fun t ht e e0 e1 z ζ => ?_, fun t ht e e0 e1 z ζ => ?_, fun t ht e e0 e1 z ζ => ?_, fun t ht e e0 e1 z => ?_,
    fun t ht e e0 e1 z => ?_, fun t ht e e0 e1 z a b => ?_, fun t ht e e0 e1 z a b c => ?_⟩
  · have cm : Continuous fun q : (E × E) × E => mid (e ^ 2) q.1 := by unfold mid; fun_prop
    unfold kick
    exact Continuous.measurable (by fun_prop)
  · exact ChainGenerator.exp_sq_int.lintegral_lt_top
  · rw [norm_zero]; have := norm_nonneg ζ; positivity
  · refine (kick_le C bA ht e0 e1 z ζ).trans (mul_le_mul R5 ?_ (by have := one_le_nz z; positivity) R0)
    have n0 : 0 ≤ nz z := by have := one_le_nz z; linarith
    change _ ≤ e * ‖ζ‖ + e ^ 2 * (1 + ‖ζ‖ ^ 2) * nz z
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg e) (sq_nonneg ‖ζ‖)) n0]
  · rw [norm_zero]; have := norm_nonneg ζ; positivity
  · refine (kick_le C bA ht e0 e1 z ζ).trans (mul_le_mul R5 ?_ (by have := one_le_nz z; positivity) R0)
    have n0 : 0 ≤ nz z := by have := one_le_nz z; linarith
    change _ ≤ e * ‖ζ‖ + nz z
    have : e ^ 2 * nz z ≤ 1 * nz z := by gcongr; exact pow_le_one₀ e0.le e1
    linarith
  · rw [integral_zero, norm_zero]; positivity
  · -- the mean of the noise vanishes
    have i : Integrable (fun ζ : E => ζ) (stdGaussian E) := IsGaussian.integrable_id
    have j : Integrable (fun ζ : E => (e * √2) • A (mid (e ^ 2) z) ζ) (stdGaussian E) := ((A _).integrable_comp i).smul _
    simp only [kick]
    rw [integral_add (integrable_const _) j, integral_const, probReal_univ, one_smul, add_sub_cancel_left, integral_smul,
      (A _).integral_comp_comm i, integral_id_stdGaussian, map_zero, smul_zero, norm_zero]
    positivity
  · simp only [kick_inner]
    rw [aff_two, noise_cov hA, add_sub_cancel_right, abs_mul, ← nz_sq]
    refine (mul_le_mul (dr t ht e e0 e1 z a) (dr t ht e e0 e1 z b) (abs_nonneg _) ((abs_nonneg _).trans (dr t ht e e0 e1 z a))).trans ?_
    have : 25 * L ^ 2 ≤ R := by rw [hR]; nlinarith [pow_nonneg L0 2, pow_nonneg L0 3]
    calc _ = 25 * L ^ 2 * e ^ 4 * nz z ^ 2 * (‖a‖ * ‖b‖) := by ring
      _ ≤ _ := by gcongr
  · simp only [kick_inner]
    rw [aff_three, noise_cov hA, noise_cov hA, noise_cov hA]
    have n1 := one_le_nz z
    have da := dr t ht e e0 e1 z a
    have db := dr t ht e e0 e1 z b
    have dc := dr t ht e e0 e1 z c
    -- the matrix, in two coordinates
    have gg : ∀ x y : E, |2 * e ^ 2 * ⟪x, G (mid (e ^ 2) z) y⟫| ≤ 2 * e ^ 2 * L * (‖x‖ * ‖y‖) := fun x y => by
      have q : |⟪x, G (mid (e ^ 2) z) y⟫| ≤ ‖x‖ * (L * ‖y‖) :=
        (abs_real_inner_le_norm _ _).trans (by gcongr; exact ((G _).le_opNorm y).trans (by gcongr; exact C.bG _))
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * e ^ 2)]
      calc _ ≤ 2 * e ^ 2 * (‖x‖ * (L * ‖y‖)) := by gcongr
        _ = _ := by ring
    obtain ⟨α, hα⟩ : ∃ α, α = e ^ 2 * ⟪s (mid (e ^ 2) z) - t • p (mid (e ^ 2) z) - G (mid (e ^ 2) z) z.2, a⟫ := ⟨_, rfl⟩
    obtain ⟨β, hβ⟩ : ∃ β, β = e ^ 2 * ⟪s (mid (e ^ 2) z) - t • p (mid (e ^ 2) z) - G (mid (e ^ 2) z) z.2, b⟫ := ⟨_, rfl⟩
    obtain ⟨δ, hδ⟩ : ∃ δ, δ = e ^ 2 * ⟪s (mid (e ^ 2) z) - t • p (mid (e ^ 2) z) - G (mid (e ^ 2) z) z.2, c⟫ := ⟨_, rfl⟩
    rw [← hα] at da ⊢
    rw [← hβ] at db ⊢
    rw [← hδ] at dc ⊢
    have m := mul_le_mul da (gg b c) (abs_nonneg _) ((abs_nonneg _).trans da)
    have m' := mul_le_mul db (gg a c) (abs_nonneg _) ((abs_nonneg _).trans db)
    have m'' := mul_le_mul dc (gg a b) (abs_nonneg _) ((abs_nonneg _).trans dc)
    have k := mul_le_mul (mul_le_mul da db (abs_nonneg _) ((abs_nonneg _).trans da)) dc (abs_nonneg _)
      (mul_nonneg ((abs_nonneg _).trans da) ((abs_nonneg _).trans db))
    rw [← abs_mul] at m m' m''
    rw [← abs_mul, ← abs_mul] at k
    have y₁ := abs_add_le (α * β * δ) (α * (2 * e ^ 2 * ⟪b, G (mid (e ^ 2) z) c⟫) + β * (2 * e ^ 2 * ⟪a, G (mid (e ^ 2) z) c⟫) +
      δ * (2 * e ^ 2 * ⟪a, G (mid (e ^ 2) z) b⟫))
    have y₂ := abs_add_le (α * (2 * e ^ 2 * ⟪b, G (mid (e ^ 2) z) c⟫) + β * (2 * e ^ 2 * ⟪a, G (mid (e ^ 2) z) c⟫))
      (δ * (2 * e ^ 2 * ⟪a, G (mid (e ^ 2) z) b⟫))
    have y₃ := abs_add_le (α * (2 * e ^ 2 * ⟪b, G (mid (e ^ 2) z) c⟫)) (β * (2 * e ^ 2 * ⟪a, G (mid (e ^ 2) z) c⟫))
    have e2 : e ^ 2 ≤ 1 := pow_le_one₀ e0.le e1
    have n3 : nz z ≤ nz z ^ 3 := le_self_pow₀ n1 (by norm_num)
    have RR : 125 * L ^ 3 + 30 * L ^ 2 ≤ R := by rw [hR]; nlinarith [pow_nonneg L0 2]
    change _ ≤ R * e ^ 4 * nz z ^ 3 * (‖a‖ * ‖b‖ * ‖c‖)
    calc _ ≤ e ^ 2 * (5 * L * nz z) * ‖a‖ * (e ^ 2 * (5 * L * nz z) * ‖b‖) * (e ^ 2 * (5 * L * nz z) * ‖c‖) +
          (e ^ 2 * (5 * L * nz z) * ‖a‖ * (2 * e ^ 2 * L * (‖b‖ * ‖c‖)) + e ^ 2 * (5 * L * nz z) * ‖b‖ * (2 * e ^ 2 * L * (‖a‖ * ‖c‖)) +
            e ^ 2 * (5 * L * nz z) * ‖c‖ * (2 * e ^ 2 * L * (‖a‖ * ‖b‖))) := by linarith
      _ = (125 * L ^ 3 * nz z ^ 3 * e ^ 2 + 30 * L ^ 2 * nz z) * e ^ 4 * (‖a‖ * ‖b‖ * ‖c‖) := by ring
      _ ≤ (125 * L ^ 3 * nz z ^ 3 * 1 + 30 * L ^ 2 * nz z ^ 3) * e ^ 4 * (‖a‖ * ‖b‖ * ‖c‖) := by gcongr
      _ = (125 * L ^ 3 + 30 * L ^ 2) * e ^ 4 * nz z ^ 3 * (‖a‖ * ‖b‖ * ‖c‖) := by ring
      _ ≤ _ := by gcongr

/-- **The conditions of the averages theorem hold for the plain step**, for every target of class (b) and every friction matrix `G = A Aᵀ` with bounded derivatives and a
positive lower bound. -/
theorem plain (T : InfoValue.Target U s) (bp : BD p) (bG : BD G) (bA : BD A) (hA : ∀ x a, A x (adjoint (A x) a) = G x a) (g0 : 0 < g₀)
    (lo : ∀ x b, g₀ * ‖b‖ ^ 2 ≤ ⟪b, G x b⟫) :
    ∃ V : E × E → ℝ, ∃ d, 0 < d ∧ (∀ z, V z ≤ d * (1 + ‖z‖ ^ 2)) ∧ (∀ z, ‖z‖ ^ 2 ≤ d * (1 + V z)) ∧ ∃ e₁,
      KitP V ((volume.tilted fun x => -U x).prod (stdGaussian E)) (fun t e => kern (stdGaussian E) e (fun _ _ => 0) (kick s p G A t e))
        (genM s G) p e₁ 2 := by
  obtain ⟨S, hs⟩ := T.force
  obtain ⟨L, C⟩ := coef (MinibatchTheorem.lip_of hs.smooth (hs.bound 1 le_rfl)) bp bG
  obtain ⟨a, a0, ha⟩ := bA.bound
  have L0 := C.L0
  have up : ∀ {x y : E} {u : ℝ}, u ≤ L * ‖x - y‖ → u ≤ (L + a) * ‖x - y‖ := fun h => h.trans (by gcongr; linarith)
  have C' : Coef s p G (L + a) := ⟨by positivity, fun x y => up (C.ls x y), fun x y => up (C.lp x y), fun x y => up (C.lG x y), C.s0.trans (by linarith),
    fun x => (C.bp x).trans (by linarith), fun x => (C.bG x).trans (by linarith)⟩
  have sG : ∀ x a b, ⟪G x a, b⟫ = ⟪a, G x b⟫ := fun x a b => by
    rw [← hA, ← hA, ← ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_left]
  exact LamGo.kit T bp bG sG g0 lo
    (kicks C' hs.smooth.continuous bp.1.continuous bG.1.continuous bA.1.continuous (fun x => (ha x).trans (by linarith)) hA)

/-- **All hypotheses hold together**: the standard normal target, the shifted targets with the scores `-x - t c`, and the friction matrix one. -/
theorem normal (c : E) : ∃ V : E × E → ℝ, ∃ e₁,
    KitP V ((volume.tilted fun x : E => -(1 / 2 * ‖x‖ ^ 2)).prod (stdGaussian E))
      (fun t e => kern (stdGaussian E) e (fun _ _ => 0)
        (kick (fun x => -((1 : ℝ) • x)) (fun _ => c) (fun _ => ContinuousLinearMap.id ℝ E) (fun _ => ContinuousLinearMap.id ℝ E) t e))
      (genM (fun x => -((1 : ℝ) • x)) fun _ => ContinuousLinearMap.id ℝ E) (fun _ => c) e₁ 2 := by
  obtain ⟨V, -, -, -, -, e₁, K⟩ := plain (InfoValue.of_size (HypoEq.gauss_target (E := E) one_pos)) (BD.const c) (BD.const (ContinuousLinearMap.id ℝ E))
    (BD.const (ContinuousLinearMap.id ℝ E)) (fun x a => by simp) one_pos (fun x b => by simp [real_inner_self_eq_norm_sq])
  exact ⟨V, e₁, K⟩

end RTS.LamGoEx
