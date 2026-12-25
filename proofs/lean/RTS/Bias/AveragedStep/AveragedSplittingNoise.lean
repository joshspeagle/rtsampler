import RTS.Bias.AveragedStep.AveragedStepLaw
import RTS.Bias.Shadow.ShadowStatements

/-!
# Averaged noise in a splitting step (paper: `thm:averaged`(ii), `res:schemes`, `prop:detemper`(i))

`s = -∇L`, `c = 1/(D-1)`, `π = e^{-L}`. A word of drifts and kicks with arcs `h a` starts from `ρ₀ = π ⊗ Unif(S)`.
Every kick multiplies the noisy score by `1 + η`. The averaged density differs from the clean density by
`-(c κ σ² h³ / 12) (u·s) π + O(σ² h³ (h + |η|))` on compact sets, where `κ` is the sum of
`12 ν² (λ/3 - Δ/2)` over the kicks: kick arc `λ`, noise arc `ν`, and `Δ` the drift arc minus the kick arc before
the kick.
-/

open Real MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace ENNReal Nat ContDiff

namespace RTS.AvgWord

open Sampler AvgKick AvgTaylor AvgGauss AvgExpand AvgRay AvgMean AvgKickMean AvgNoise AvgStep
open ShadowThm FlowSteps

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "nn" => (cod E : ℝ)

/-! ### Leading noise parts of `1` and of `σ·u` -/

section lead
variable [MeasurableSpace E] [BorelSpace E]

theorem nz_abs (t : ℝ) (W : E) (u : Dir E) (f : E → ℝ) : nz |t| W u f = nz t W u f := by
  rcases abs_choice t with h | h <;> rw [h]
  exact nz_neg t W u f

variable [Nontrivial E]

theorem nz_one (R T : ℝ) : ∃ C, 0 ≤ C ∧ ∀ (u : Dir E) (W : E) (t : ℝ), ‖W‖ ≤ R → |t| ≤ T →
    |nz t W u (fun _ => 1) - t ^ 2 * (nn ^ 2 / 3 * ⟪(u : E), W⟫)| ≤ C * t ^ 2 * (‖W‖ + |t|) ^ 2 := by
  obtain ⟨C, C0, hC⟩ := mean_Q (E := E) R T
  have n0 : (0 : ℝ) ≤ cod E := Nat.cast_nonneg _
  refine ⟨C * (|R| + |T|) + nn * (2 * nn + 1) * (nn + 2), by positivity, fun u W t hW ht => ?_⟩
  have h := hC u W |t| hW (abs_nonneg t) ht
  have e : nz t W u (fun _ => 1) = ∫ ζ, jac (W + |t| • ζ) u ∂stdGaussian E - jac W u := by
    rw [← nz_abs, nz, AvgNoise.mk]; simp only [one_mul]
  rw [← e, sq_abs] at h
  set a := ⟪(u : E), W⟫
  have a1 : a ^ 2 ≤ ‖W‖ ^ 2 := by
    have := abs_real_inner_le_norm (u : E) W
    rw [norm_dir, one_mul] at this
    rw [← sq_abs a]; gcongr
  have w0 := norm_nonneg W; have t0 := abs_nonneg t
  have k1 : C * t ^ 2 * (‖W‖ + |t|) ^ 3 ≤ C * (|R| + |T|) * t ^ 2 * (‖W‖ + |t|) ^ 2 := by
    have : ‖W‖ + |t| ≤ |R| + |T| := add_le_add (hW.trans (le_abs_self R)) (ht.trans (le_abs_self T))
    calc _ = C * t ^ 2 * (‖W‖ + |t|) ^ 2 * (‖W‖ + |t|) := by ring
      _ ≤ C * t ^ 2 * (‖W‖ + |t|) ^ 2 * (|R| + |T|) := by gcongr
      _ = _ := by ring
  have k2 : |1 / 2 * (t ^ 2 * (nn * (2 * nn + 1) / 3 * (‖W‖ ^ 2 - (nn + 1) * a ^ 2)))| ≤
      nn * (2 * nn + 1) * (nn + 2) * t ^ 2 * (‖W‖ + |t|) ^ 2 := by
    have b1 : |‖W‖ ^ 2 - (nn + 1) * a ^ 2| ≤ (nn + 2) * (‖W‖ + |t|) ^ 2 := by
      have : ‖W‖ ^ 2 ≤ (‖W‖ + |t|) ^ 2 := by gcongr; linarith
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg a, sq_nonneg ‖W‖]
    rw [show 1 / 2 * (t ^ 2 * (nn * (2 * nn + 1) / 3 * (‖W‖ ^ 2 - (nn + 1) * a ^ 2))) =
      (t ^ 2 * (nn * (2 * nn + 1) / 6)) * (‖W‖ ^ 2 - (nn + 1) * a ^ 2) by ring, abs_mul,
      abs_of_nonneg (by positivity)]
    calc _ ≤ t ^ 2 * (nn * (2 * nn + 1) / 6) * ((nn + 2) * (‖W‖ + |t|) ^ 2) := by gcongr
      _ ≤ t ^ 2 * (nn * (2 * nn + 1)) * ((nn + 2) * (‖W‖ + |t|) ^ 2) := by
        gcongr; linarith [mul_nonneg n0 (by positivity : (0 : ℝ) ≤ 2 * nn + 1)]
      _ = _ := by ring
  rw [show nz t W u (fun _ => 1) - t ^ 2 * (nn ^ 2 / 3 * a) = (nz t W u (fun _ => 1) -
    1 / 2 * (t ^ 2 * (2 * nn ^ 2 / 3 * a + nn * (2 * nn + 1) / 3 * (‖W‖ ^ 2 - (nn + 1) * a ^ 2)))) +
    1 / 2 * (t ^ 2 * (nn * (2 * nn + 1) / 3 * (‖W‖ ^ 2 - (nn + 1) * a ^ 2))) by ring]
  refine (abs_add_le _ _).trans ((add_le_add (h.trans k1) k2).trans (le_of_eq (by ring)))

theorem nz_lin (B R T : ℝ) : ∃ C, 0 ≤ C ∧ ∀ (v : E) (u : Dir E) (W : E) (t : ℝ), ‖v‖ ≤ B → ‖W‖ ≤ R → |t| ≤ T →
    |nz t W u (fun U => ⟪v, U⟫) + t ^ 2 * (nn / 2 * ⟪v, (u : E)⟫)| ≤ C * t ^ 2 * (‖W‖ + |t|) := by
  obtain ⟨C, C0, hC⟩ := mean_V (E := E) B R T
  have n0 : (0 : ℝ) ≤ cod E := Nat.cast_nonneg _
  refine ⟨C * (|R| + |T|) + (5 * nn + 3) * (nn + 2) * |B|, by positivity, fun v u W t hv hW ht => ?_⟩
  have h := hC v u W |t| hv hW (abs_nonneg t) ht
  have e : nz t W u (fun U => ⟪v, U⟫) = ∫ ζ, ⟪v, (KK (W + |t| • ζ) u : E)⟫ * jac (W + |t| • ζ) u ∂stdGaussian E -
      ⟪v, (KK W u : E)⟫ * jac W u := by rw [← nz_abs, nz, AvgNoise.mk]
  rw [← e, sq_abs] at h
  set a := ⟪(u : E), W⟫
  set β := ⟪v, (u : E)⟫
  set m := ⟪v, W⟫
  have w0 := norm_nonneg W; have t0 := abs_nonneg t
  have hB : ‖v‖ ≤ |B| := hv.trans (le_abs_self B)
  have a1 : |a| ≤ ‖W‖ := by
    have := abs_real_inner_le_norm (u : E) W; rwa [norm_dir, one_mul] at this
  have a2 : |β| ≤ |B| := by
    have := abs_real_inner_le_norm v (u : E); rw [norm_dir, mul_one] at this; exact this.trans hB
  have a3 : |m| ≤ |B| * ‖W‖ := (abs_real_inner_le_norm v W).trans (by gcongr)
  have k1 : C * t ^ 2 * (‖W‖ + |t|) ^ 2 ≤ C * (|R| + |T|) * t ^ 2 * (‖W‖ + |t|) := by
    have : ‖W‖ + |t| ≤ |R| + |T| := add_le_add (hW.trans (le_abs_self R)) (ht.trans (le_abs_self T))
    calc _ = C * t ^ 2 * (‖W‖ + |t|) * (‖W‖ + |t|) := by ring
      _ ≤ C * t ^ 2 * (‖W‖ + |t|) * (|R| + |T|) := by gcongr
      _ = _ := by ring
  have k2 : |1 / 2 * (t ^ 2 * ((5 * nn + 3) / 3 * (m - (nn + 1) * a * β)))| ≤
      (5 * nn + 3) * (nn + 2) * |B| * t ^ 2 * (‖W‖ + |t|) := by
    have b1 : |m - (nn + 1) * a * β| ≤ (nn + 2) * |B| * (‖W‖ + |t|) := by
      calc _ ≤ |m| + |(nn + 1) * a * β| := abs_sub _ _
        _ ≤ |B| * ‖W‖ + (nn + 1) * ‖W‖ * |B| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ nn + 1)]
          gcongr
        _ = (nn + 2) * |B| * ‖W‖ := by ring
        _ ≤ _ := by gcongr; linarith
    rw [show 1 / 2 * (t ^ 2 * ((5 * nn + 3) / 3 * (m - (nn + 1) * a * β))) =
      (t ^ 2 * ((5 * nn + 3) / 6)) * (m - (nn + 1) * a * β) by ring, abs_mul,
      abs_of_nonneg (by positivity)]
    calc _ ≤ t ^ 2 * ((5 * nn + 3) / 6) * ((nn + 2) * |B| * (‖W‖ + |t|)) := by gcongr
      _ ≤ t ^ 2 * (5 * nn + 3) * ((nn + 2) * |B| * (‖W‖ + |t|)) := by gcongr; linarith
      _ = _ := by ring
  rw [show nz t W u (fun U => ⟪v, U⟫) + t ^ 2 * (nn / 2 * β) = (nz t W u (fun U => ⟪v, U⟫) -
    1 / 2 * (t ^ 2 * (-(nn * β) - (5 * nn + 3) / 3 * (m - (nn + 1) * a * β)))) -
    1 / 2 * (t ^ 2 * ((5 * nn + 3) / 3 * (m - (nn + 1) * a * β))) by ring]
  refine (abs_sub _ _).trans ((add_le_add (h.trans k1) k2).trans (le_of_eq (by ring)))

end lead

/-! ### Families of densities with a step size -/

/-- The function `(u·s) π`. -/
noncomputable def src (L : E → ℝ) (x U : E) : ℝ := ⟪scr L x, U⟫ * exp (-L x)

variable {L : E → ℝ}

theorem cd_scr (hL : ContDiff ℝ 5 L) : ContDiff ℝ 4 (scr L) :=
  ShadowDensity.contDiff_score hL (by norm_num)

theorem cd_src (hL : ContDiff ℝ 5 L) : ContDiff ℝ 4 fun p : E × E => src L p.1 p.2 := by
  have h1 : ContDiff ℝ 4 fun p : E × E => scr L p.1 := (cd_scr hL).comp contDiff_fst
  have h2 : ContDiff ℝ 4 fun p : E × E => L p.1 := (hL.of_le (by norm_num)).comp contDiff_fst
  exact (h1.inner ℝ contDiff_snd).mul h2.neg.exp

/-- A smooth family of densities `D ((x, u), (h, η))` that equals `π` for `h = 0` and has the first derivative
`-(A - (1+η) b) (u·s) π` in `h`. -/
structure Fam (L : E → ℝ) (D : (E × E) × (ℝ × ℝ) → ℝ) (A b : ℝ) : Prop where
  smooth : ContDiff ℝ 4 D
  zero : ∀ x (u : Dir E) η, D ((x, (u : E)), (0, η)) = exp (-L x)
  der : ∀ x (u : Dir E) η,
    HasDerivAt (fun h => D ((x, (u : E)), (h, η))) (-(A - (1 + η) * b) * src L x u) 0

theorem pi_bound (hL : Continuous L) (R : ℝ) : ∃ P, 0 ≤ P ∧ ∀ x, ‖x‖ ≤ R → exp (-L x) ≤ P := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn
    (f := fun x => exp (-L x)) (by fun_prop)
  exact ⟨|B|, abs_nonneg _, fun x hx => (le_abs_self _).trans ((hB x (by simpa using hx)).trans (le_abs_self B))⟩

section noise
variable [MeasurableSpace E] [BorelSpace E]

theorem nz_const (t : ℝ) (W : E) (u : Dir E) (a : ℝ) :
    nz t W u (fun _ => a) = a * nz t W u fun _ => 1 := by
  rw [← nz_smul]; simp only [mul_one]

/-- The noise part of a family, expanded in the step size. -/
theorem fam_noise {D : (E × E) × (ℝ × ℝ) → ℝ} {A b : ℝ} (hF : Fam L D A b) (R T : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ x (u : Dir E) (W : E) (t h η : ℝ), ‖x‖ ≤ R → ‖W‖ ≤ T → |t| ≤ T → |h| ≤ 1 → |η| ≤ 1 →
      |nz t W u (fun U => D ((x, U), (h, η))) - (exp (-L x) * nz t W u (fun _ => 1) -
        h * (A - (1 + η) * b) * exp (-L x) * nz t W u fun U => ⟪scr L x, U⟫)| ≤ C * t ^ 2 * h ^ 2 := by
  let ρ : ((E × ℝ) × E) × ℝ → ℝ := fun q => D ((q.1.1.1, q.1.2), (q.2, q.1.1.2))
  have hρ : ContDiff ℝ (2 + 2 : ℕ) ρ := by
    have h1 : ContDiff ℝ 4 fun q : ((E × ℝ) × E) × ℝ => ((q.1.1.1, q.1.2), (q.2, q.1.1.2)) := by fun_prop
    exact_mod_cast hF.smooth.comp h1
  obtain ⟨C, C0, hC⟩ := nz_taylor 2 hρ (max R 1) T T 1
  refine ⟨C, C0, fun x u W t h η hx hW ht hh hη => ?_⟩
  have k := hC (x, η) (by rw [Prod.norm_def]; exact max_le_max hx hη) u W |t| h hW (abs_nonneg t) ht hh
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Function.iterate_zero, id_eq, Function.iterate_one,
    nz_abs, sq_abs, zero_add, pow_zero, pow_one, Nat.factorial, Nat.cast_one, div_one, one_mul, mul_one] at k
  have e0 : nz t W u (fun U => ρ (((x, η), U), 0)) = exp (-L x) * nz t W u fun _ => 1 := by
    rw [← nz_const]; exact nz_congr t W u fun v => hF.zero x v η
  have e1 : nz t W u (fun U => dh ρ (((x, η), U), 0)) =
      -(A - (1 + η) * b) * exp (-L x) * nz t W u fun U => ⟪scr L x, U⟫ := by
    rw [← nz_smul]
    refine nz_congr t W u fun v => ?_
    have h1 := hasDerivAt_dh (hρ.differentiable (by norm_num)) ((x, η), (v : E)) 0
    have h2 := h1.unique (hF.der x v η)
    rw [h2, src]; ring
  rw [e0, e1] at k
  refine le_trans (le_of_eq ?_) k
  congr 1
  change _ - _ = nz t W u (fun U => D ((x, U), (h, η))) - _
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem arith_key {X N1 NV P β c n a r A b σ h η m t w : ℝ} (hnc : n * c = 1) (hm : m = a * (c * (1 + η)))
    (ht : t = h * m * (σ * r)) (hw : w = -(h * m) * β) :
    X + c * σ ^ 2 * h ^ 3 * ((a * r) ^ 2 * (a / 3 - (A - b) / 2)) * (β * P) =
      (X - (P * N1 - h * (A - (1 + η) * b) * P * NV)) + P * (N1 - t ^ 2 * (n ^ 2 / 3 * w)) -
      h * (A - (1 + η) * b) * P * (NV + t ^ 2 * (n / 2 * β)) +
      c * P * β * σ ^ 2 * h ^ 3 * (a * r) ^ 2 * (η * (-(a / 3) * (3 + 3 * η + η ^ 2) + A / 2 * (2 + η) -
        b / 2 * (3 + 3 * η + η ^ 2))) := by
  have k1 : t ^ 2 * (n ^ 2 / 3 * w) = -(h ^ 3 * σ ^ 2 * r ^ 2 * β / 3 * (a ^ 3 * c * (1 + η) ^ 3)) := by
    rw [ht, hw, hm]
    linear_combination (-(h ^ 3 * σ ^ 2 * r ^ 2 * β / 3 * (a ^ 3 * c * (1 + η) ^ 3))) * (n * c + 1) * hnc
  have k2 : t ^ 2 * (n / 2 * β) = h ^ 2 * σ ^ 2 * r ^ 2 * β / 2 * (a ^ 2 * c * (1 + η) ^ 2) := by
    rw [ht, hm]
    linear_combination (h ^ 2 * σ ^ 2 * r ^ 2 * β / 2 * (a ^ 2 * c * (1 + η) ^ 2)) * hnc
  rw [k1, k2]; ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem arith_t {c a r σ h η m t : ℝ} (hm : m = a * (c * (1 + η))) (ht : t = h * m * (σ * r)) (c0 : 0 ≤ c)
    (c1 : c ≤ 1) (hη : |η| ≤ 1) : t ^ 2 ≤ 4 * (a * r) ^ 2 * (σ ^ 2 * h ^ 2) := by
  have e1 := abs_le.mp hη
  have h1 : 0 ≤ c * (1 + η) := mul_nonneg c0 (by linarith)
  have h2 : c * (1 + η) ≤ 2 := by nlinarith
  have h3 : (c * (1 + η)) ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ h1 h2 2
  rw [ht, hm]
  calc _ = (c * (1 + η)) ^ 2 * ((a * r) ^ 2 * (σ ^ 2 * h ^ 2)) := by ring
    _ ≤ 2 ^ 2 * ((a * r) ^ 2 * (σ ^ 2 * h ^ 2)) := by gcongr
    _ = _ := by ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem arith_poly {a A b η : ℝ} (hη : |η| ≤ 1) :
    |-(a / 3) * (3 + 3 * η + η ^ 2) + A / 2 * (2 + η) - b / 2 * (3 + 3 * η + η ^ 2)| ≤
      3 * |a| + 2 * |A| + 4 * |b| := by
  have e1 := abs_le.mp hη
  have p1 : 0 ≤ 3 + 3 * η + η ^ 2 := by nlinarith
  have p2 : 3 + 3 * η + η ^ 2 ≤ 7 := by nlinarith
  have q1 : |-(a / 3) * (3 + 3 * η + η ^ 2)| ≤ 3 * |a| := by
    rw [abs_mul, abs_of_nonneg p1, abs_neg, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
    nlinarith [abs_nonneg a]
  have q2 : |A / 2 * (2 + η)| ≤ 2 * |A| := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 2 + η), abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith [abs_nonneg A]
  have q3 : |b / 2 * (3 + 3 * η + η ^ 2)| ≤ 4 * |b| := by
    rw [abs_mul, abs_of_nonneg p1, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith [abs_nonneg b]
  exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add q1 q2)) q3)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem arith_rest {P β c a r A b σ h η Q B : ℝ} (c0 : 0 ≤ c) (c1 : c ≤ 1) (h0 : 0 ≤ h) (hη : |η| ≤ 1)
    (P0 : 0 ≤ P) (hP : P ≤ Q) (hβ : |β| ≤ B) :
    |c * P * β * σ ^ 2 * h ^ 3 * (a * r) ^ 2 * (η * (-(a / 3) * (3 + 3 * η + η ^ 2) + A / 2 * (2 + η) -
        b / 2 * (3 + 3 * η + η ^ 2)))| ≤ Q * B * (a * r) ^ 2 * (3 * |a| + 2 * |A| + 4 * |b|) * σ ^ 2 * h ^ 3 * |η| := by
  have Q0 : 0 ≤ Q := P0.trans hP
  have B0 : 0 ≤ B := (abs_nonneg _).trans hβ
  have q := arith_poly (a := a) (A := A) (b := b) hη
  set Y := -(a / 3) * (3 + 3 * η + η ^ 2) + A / 2 * (2 + η) - b / 2 * (3 + 3 * η + η ^ 2)
  set Z := 3 * |a| + 2 * |A| + 4 * |b|
  have h1 : |c * P * β| ≤ Q * B := by
    rw [abs_mul, abs_mul, abs_of_nonneg c0, abs_of_nonneg P0]
    calc _ ≤ 1 * Q * B := by gcongr
      _ = _ := by ring
  have h2 : 0 ≤ σ ^ 2 * h ^ 3 * (a * r) ^ 2 := by positivity
  rw [show c * P * β * σ ^ 2 * h ^ 3 * (a * r) ^ 2 * (η * Y) =
    (c * P * β) * ((σ ^ 2 * h ^ 3 * (a * r) ^ 2) * (η * Y)) by ring, abs_mul (c * P * β),
    abs_mul (σ ^ 2 * h ^ 3 * (a * r) ^ 2), abs_mul η, abs_of_nonneg h2]
  calc _ ≤ (Q * B) * ((σ ^ 2 * h ^ 3 * (a * r) ^ 2) * (|η| * Z)) := by gcongr
    _ = _ := by ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem arith_sum {A b h η P Q C₁ C₂ C₃ T t σ q M K V1 V2 V3 V4 : ℝ} (h0 : 0 ≤ h) (hη : |η| ≤ 1) (P0 : 0 ≤ P)
    (hP : P ≤ Q) (C20 : 0 ≤ C₂) (C30 : 0 ≤ C₃) (T0 : 0 ≤ T) (K0 : 0 ≤ K) (M0 : 0 ≤ M) (q0 : 0 ≤ q)
    (hK : K = C₁ + Q * C₂ * T ^ 2 + (|A| + 2 * |b|) * Q * C₃ * T) (t2 : t ^ 2 ≤ q * (σ ^ 2 * h ^ 2))
    (h1 : |V1| ≤ C₁ * t ^ 2 * h ^ 2) (h2 : |V2| ≤ C₂ * t ^ 2 * (T * h) ^ 2) (h3 : |V3| ≤ C₃ * t ^ 2 * (T * h))
    (h4 : |V4| ≤ M * σ ^ 2 * h ^ 3 * |η|) :
    |V1 + P * V2 - h * (A - (1 + η) * b) * P * V3 + V4| ≤ (q * K + M) * σ ^ 2 * h ^ 3 * (h + |η|) := by
  have e1 := abs_le.mp hη
  have Q0 : 0 ≤ Q := P0.trans hP
  have b1 : |P * V2| ≤ Q * (C₂ * t ^ 2 * (T * h) ^ 2) := by
    rw [abs_mul, abs_of_nonneg P0]; gcongr
  have b2 : |h * (A - (1 + η) * b) * P * V3| ≤ h * (|A| + 2 * |b|) * Q * (C₃ * t ^ 2 * (T * h)) := by
    have : |A - (1 + η) * b| ≤ |A| + 2 * |b| := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 + η)]
      nlinarith [abs_nonneg b]
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg P0]
    gcongr
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 b1)) b2)) h4).trans ?_
  have s1 : C₁ * t ^ 2 * h ^ 2 + Q * (C₂ * t ^ 2 * (T * h) ^ 2) + h * (|A| + 2 * |b|) * Q * (C₃ * t ^ 2 * (T * h)) =
      t ^ 2 * h ^ 2 * K := by rw [hK]; ring
  rw [s1]
  have n1 := abs_nonneg η
  calc _ ≤ q * (σ ^ 2 * h ^ 2) * h ^ 2 * K + M * σ ^ 2 * h ^ 3 * |η| := by gcongr
    _ = (q * K) * (σ ^ 2 * h ^ 3 * h) + M * (σ ^ 2 * h ^ 3 * |η|) := by ring
    _ ≤ (q * K + M) * (σ ^ 2 * h ^ 3 * h) + (q * K + M) * (σ ^ 2 * h ^ 3 * |η|) := by
      gcongr
      · linarith
      · have : 0 ≤ q * K := by positivity
        linarith
    _ = _ := by ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- Bounds for the terms of `kick_noise`. -/
theorem arith {X N1 NV P β c n a r A b σ h η m t w C₁ C₂ C₃ T Q B : ℝ} (hnc : n * c = 1) (hm : m = a * (c * (1 + η)))
    (ht : t = h * m * (σ * r)) (hw : w = -(h * m) * β) (c0 : 0 ≤ c) (c1 : c ≤ 1) (h0 : 0 ≤ h) (hη : |η| ≤ 1)
    (P0 : 0 ≤ P) (hP : P ≤ Q) (hβ : |β| ≤ B) (C10 : 0 ≤ C₁) (C20 : 0 ≤ C₂) (C30 : 0 ≤ C₃) (T0 : 0 ≤ T)
    (h1 : |X - (P * N1 - h * (A - (1 + η) * b) * P * NV)| ≤ C₁ * t ^ 2 * h ^ 2)
    (h2 : |N1 - t ^ 2 * (n ^ 2 / 3 * w)| ≤ C₂ * t ^ 2 * (T * h) ^ 2)
    (h3 : |NV + t ^ 2 * (n / 2 * β)| ≤ C₃ * t ^ 2 * (T * h)) :
    |X + c * σ ^ 2 * h ^ 3 * ((a * r) ^ 2 * (a / 3 - (A - b) / 2)) * (β * P)| ≤
      ((4 * (a * r) ^ 2) * (C₁ + Q * C₂ * T ^ 2 + (|A| + 2 * |b|) * Q * C₃ * T) +
        Q * B * (a * r) ^ 2 * (3 * |a| + 2 * |A| + 4 * |b|)) * σ ^ 2 * h ^ 3 * (h + |η|) := by
  have Q0 : 0 ≤ Q := P0.trans hP
  have B0 : 0 ≤ B := (abs_nonneg _).trans hβ
  rw [arith_key (N1 := N1) (NV := NV) hnc hm ht hw]
  exact arith_sum h0 hη P0 hP C20 C30 T0 (by positivity) (by positivity) (by positivity) rfl
    (arith_t hm ht c0 c1 hη) h1 h2 h3 (arith_rest c0 c1 h0 hη P0 hP hβ)

variable [Nontrivial E]

/-- **The noise part of one kick.** The kick has arc `h a (1+η)`, noise arc `h a r (1+η)`, and it acts on a family with
drift arc `A` and kick arc `b` before it. -/
theorem kick_noise (hL : ContDiff ℝ 5 L) (hD : 2 ≤ Module.finrank ℝ E) {D : (E × E) × (ℝ × ℝ) → ℝ} {A b : ℝ}
    (hF : Fam L D A b) (a r R Sg : ℝ) : ∃ C, 0 ≤ C ∧ ∀ x (u : Dir E) (h η σ : ℝ), ‖x‖ ≤ R → 0 ≤ h → h ≤ 1 →
      |η| ≤ 1 → 0 ≤ σ → σ ≤ Sg →
      |nz (h * a * (nn⁻¹ * (1 + η)) * (σ * r)) (-(h * a * (nn⁻¹ * (1 + η))) • scr L x) u
          (fun U => D ((x, U), (h, η))) +
        nn⁻¹ * σ ^ 2 * h ^ 3 * ((a * r) ^ 2 * (a / 3 - (A - b) / 2)) * src L x u| ≤
        C * σ ^ 2 * h ^ 3 * (h + |η|) := by
  obtain ⟨S, S0, hS⟩ := bdd_field (cd_scr hL).continuous R
  obtain ⟨Q, Q0, hQ⟩ := pi_bound hL.continuous R
  have n1 : (1 : ℝ) ≤ cod E := by
    have : 1 ≤ cod E := by unfold cod; omega
    exact_mod_cast this
  have c0 : 0 ≤ nn⁻¹ := by positivity
  have c1 : nn⁻¹ ≤ 1 := inv_le_one_of_one_le₀ n1
  set T := 2 * |a| * (|Sg| * |r| + S) with hT
  have T0 : 0 ≤ T := by positivity
  obtain ⟨C₁, C10, h1⟩ := fam_noise hF R T
  obtain ⟨C₂, C20, h2⟩ := nz_one (E := E) T T
  obtain ⟨C₃, C30, h3⟩ := nz_lin (E := E) S T T
  refine ⟨(4 * (a * r) ^ 2) * (C₁ + Q * C₂ * T ^ 2 + (|A| + 2 * |b|) * Q * C₃ * T) +
        Q * S * (a * r) ^ 2 * (3 * |a| + 2 * |A| + 4 * |b|), by positivity, fun x u h η σ hx h0 h1' hη σ0 σ1 => ?_⟩
  · set m := a * (nn⁻¹ * (1 + η)) with hm
    have e1 := abs_le.mp hη
    have mb : |m| ≤ 2 * |a| := by
      rw [hm, abs_mul, abs_mul, abs_of_nonneg c0, abs_of_nonneg (by linarith : 0 ≤ 1 + η)]
      have : nn⁻¹ * (1 + η) ≤ 2 := by nlinarith
      nlinarith [abs_nonneg a]
    have et : h * a * (nn⁻¹ * (1 + η)) * (σ * r) = h * m * (σ * r) := by rw [hm]; ring
    have eW : -(h * a * (nn⁻¹ * (1 + η))) • scr L x = (-(h * m)) • scr L x := by rw [hm]; congr 1; ring
    rw [et, eW]
    set t := h * m * (σ * r) with ht
    set W := (-(h * m)) • scr L x with hW
    have tb : |t| ≤ 2 * |a| * (|Sg| * |r|) * h := by
      rw [ht, abs_mul (h * m), abs_mul h, abs_mul σ, abs_of_nonneg h0, abs_of_nonneg σ0]
      have := le_abs_self Sg
      calc _ ≤ h * (2 * |a|) * (|Sg| * |r|) := by gcongr; linarith
        _ = _ := by ring
    have wb : ‖W‖ ≤ 2 * |a| * S * h := by
      rw [hW, norm_smul, norm_neg, Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
      calc _ ≤ h * (2 * |a|) * S := by gcongr; exact hS x hx
        _ = _ := by ring
    have twb : ‖W‖ + |t| ≤ T * h := (add_le_add wb tb).trans (le_of_eq (by rw [hT]; ring))
    have tT : |t| ≤ T := by
      have := norm_nonneg W; nlinarith
    have wT : ‖W‖ ≤ T := by
      have := abs_nonneg t; nlinarith
    have k1 := h1 x u W t h η hx wT tT (by rwa [abs_of_nonneg h0]) hη
    have k2 := (h2 u W t wT tT).trans (by gcongr : C₂ * t ^ 2 * (‖W‖ + |t|) ^ 2 ≤ C₂ * t ^ 2 * (T * h) ^ 2)
    have k3 := (h3 (scr L x) u W t (hS x hx) wT tT).trans
      (by gcongr : C₃ * t ^ 2 * (‖W‖ + |t|) ≤ C₃ * t ^ 2 * (T * h))
    have hβ : |⟪scr L x, (u : E)⟫| ≤ S := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [norm_dir, mul_one]; exact hS x hx
    exact arith (mul_inv_cancel₀ (by positivity)) hm ht (by
      rw [hW, real_inner_smul_right, real_inner_comm]) c0 c1 h0 hη (exp_pos _).le (hQ x hx) hβ C10 C20 C30 T0
      k1 k2 k3

end noise

/-! ### The clean family after one sub-move -/

section calculus
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The derivative in the step size along a curve of positions and directions. -/
theorem der_curve {D : X × (ℝ × ℝ) → ℝ} (hD : Differentiable ℝ D) {p : ℝ → X} {p' : X} (hp : HasDerivAt p p' 0)
    {η : ℝ} {f : ℝ → ℝ} {f' d : ℝ} (h0 : ∀ h, D (p h, (0, η)) = f h) (hf : HasDerivAt f f' 0)
    (h1 : HasDerivAt (fun h => D (p 0, (h, η))) d 0) : HasDerivAt (fun h => D (p h, (h, η))) (f' + d) 0 := by
  have F := (hD (p 0, ((0 : ℝ), η))).hasFDerivAt
  have c1 : HasDerivAt (fun h : ℝ => (p h, ((0 : ℝ), η))) (p', ((0 : ℝ), (0 : ℝ))) 0 :=
    hp.prodMk (hasDerivAt_const _ _)
  have c2 : HasDerivAt (fun h : ℝ => (p 0, (h, η))) ((0 : X), ((1 : ℝ), (0 : ℝ))) 0 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))
  have c3 : HasDerivAt (fun h : ℝ => (p h, (h, η))) (p', ((1 : ℝ), (0 : ℝ))) 0 :=
    hp.prodMk ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))
  have g1 : HasDerivAt (fun h => D (p h, ((0 : ℝ), η))) f' 0 := by simpa only [h0] using hf
  have e1 := (F.comp_hasDerivAt 0 c1).unique g1
  have e2 := (F.comp_hasDerivAt 0 c2).unique h1
  have e3 := F.comp_hasDerivAt 0 c3
  have : (p', ((1 : ℝ), (0 : ℝ))) = (p', ((0 : ℝ), (0 : ℝ))) + ((0 : X), ((1 : ℝ), (0 : ℝ))) := by simp
  rw [this, map_add, e1, e2] at e3
  exact e3

/-- A `C¹` family changes by `O(h)`, uniformly on bounded sets. -/
theorem lip_h [FiniteDimensional ℝ X] {F : X × (ℝ × ℝ) → ℝ} (hF : ContDiff ℝ 1 F) (R : ℝ) : ∃ C, 0 ≤ C ∧
    ∀ x h η, ‖x‖ ≤ R → |h| ≤ 1 → |η| ≤ 1 → |F (x, (h, η)) - F (x, (0, η))| ≤ C * |h| := by
  obtain ⟨C, C0, hC⟩ := line (k := 1) (by exact_mod_cast hF) (max R 1) 1
  have d1 : ‖((0 : X), ((1 : ℝ), (0 : ℝ)))‖ = 1 := by simp [Prod.norm_def]
  refine ⟨C, C0, fun x h η hx hh hη => ?_⟩
  have k := hC (x, ((0 : ℝ), η)) ((0 : X), ((1 : ℝ), (0 : ℝ))) (by
    rw [Prod.norm_def, Prod.norm_def]
    exact max_le (hx.trans (le_max_left _ _)) (max_le (by simp) (hη.trans (le_max_right _ _)))) h (by
    rw [d1, mul_one]; exact hh)
  rw [d1] at k
  simpa [der_zero] using k

end calculus

theorem der_pi (hL : Differentiable ℝ L) {p : ℝ → E} {p' : E} (hp : HasDerivAt p p' 0) :
    HasDerivAt (fun h => exp (-L (p h))) (src L (p 0) p') 0 := by
  have h1 := (hL (p 0)).hasGradientAt.hasFDerivAt.comp_hasDerivAt 0 hp
  have h2 := h1.neg.exp
  refine h2.congr_deriv ?_
  change exp (-L (p 0)) * -(InnerProductSpace.toDual ℝ E (gradient L (p 0)) p') = _
  simp only [src, scr, inner_neg_left, InnerProductSpace.toDual_apply_apply]
  ring

/-- The kick vector of the inverse kick. -/
noncomputable def fw (L : E → ℝ) (a : ℝ) (x : E) (h η : ℝ) : E := -(h * a * (nn⁻¹ * (1 + η))) • scr L x

/-- The clean density after a drift with arc `h a`. -/
noncomputable def clD (a : ℝ) (D : (E × E) × (ℝ × ℝ) → ℝ) (q : (E × E) × (ℝ × ℝ)) : ℝ :=
  D ((q.1.1 - (q.2.1 * a) • q.1.2, q.1.2), q.2)

/-- The clean density after a kick with arc `h a (1+η)`. -/
noncomputable def clK (L : E → ℝ) (a : ℝ) (D : (E × E) × (ℝ × ℝ) → ℝ) (q : (E × E) × (ℝ × ℝ)) : ℝ :=
  D ((q.1.1, Ut (fw L a q.1.1 q.2.1 q.2.2) q.1.2), q.2) * Jt (fw L a q.1.1 q.2.1 q.2.2) q.1.2

theorem fam_drift (hL : ContDiff ℝ 5 L) {D : (E × E) × (ℝ × ℝ) → ℝ} {A b : ℝ} (hF : Fam L D A b) (a : ℝ) :
    Fam L (clD a D) (A + a) b where
  smooth := by
    have h1 : ContDiff ℝ 4 fun q : (E × E) × (ℝ × ℝ) => ((q.1.1 - (q.2.1 * a) • q.1.2, q.1.2), q.2) := by fun_prop
    exact hF.smooth.comp h1
  zero x u η := by simp [clD, hF.zero]
  der x u η := by
    have hp : HasDerivAt (fun h : ℝ => (x - (h * a) • (u : E), (u : E))) (-(a • (u : E)), (0 : E)) 0 := by
      have h1 : HasDerivAt (fun h : ℝ => (h * a) • (u : E)) ((1 * a) • (u : E)) 0 :=
        ((hasDerivAt_id (0 : ℝ)).mul_const a).smul_const _
      have h2 := (h1.const_sub x).prodMk (hasDerivAt_const (0 : ℝ) (u : E))
      simpa using h2
    have hq := der_pi (hL.differentiable (by norm_num)) hp.fst
    have k := der_curve (hF.smooth.differentiable (by norm_num)) hp (η := η)
      (f := fun h => exp (-L (x - (h * a) • (u : E)))) (fun h => hF.zero _ u η) hq
      (d := -(A - (1 + η) * b) * src L x u) (by simpa using hF.der x u η)
    refine k.congr_deriv ?_
    simp only [src, zero_mul, zero_smul, sub_zero, inner_neg_right, real_inner_smul_right]
    ring

theorem cd_fw (hL : ContDiff ℝ 5 L) (a : ℝ) :
    ContDiff ℝ 4 fun q : (E × E) × (ℝ × ℝ) => fw L a q.1.1 q.2.1 q.2.2 := by
  have h1 : ContDiff ℝ 4 fun q : (E × E) × (ℝ × ℝ) => scr L q.1.1 := (cd_scr hL).comp contDiff_fst.fst
  have h2 : ContDiff ℝ 4 fun q : (E × E) × (ℝ × ℝ) => -(q.2.1 * a * (nn⁻¹ * (1 + q.2.2))) := by fun_prop
  exact h2.smul h1

theorem fw_zero (a : ℝ) (x : E) (η : ℝ) : fw L a x 0 η = 0 := by simp [fw]

theorem fam_kick (hL : ContDiff ℝ 5 L) (hD : 2 ≤ Module.finrank ℝ E) {D : (E × E) × (ℝ × ℝ) → ℝ} {A b : ℝ}
    (hF : Fam L D A b) (a : ℝ) : Fam L (clK L a D) A (b + a) where
  smooth := by
    have h1 := cd_Ut (cd_fw hL a) (contDiff_fst.snd : ContDiff ℝ 4 fun q : (E × E) × (ℝ × ℝ) => q.1.2)
    have h2 := cd_Jt (cd_fw hL a) (contDiff_fst.snd : ContDiff ℝ 4 fun q : (E × E) × (ℝ × ℝ) => q.1.2)
    have h3 : ContDiff ℝ 4 fun q : (E × E) × (ℝ × ℝ) => q.1.1 := contDiff_fst.fst
    exact (hF.smooth.comp ((h3.prodMk h1).prodMk contDiff_snd)).mul h2
  zero x u η := by simp [clK, fw_zero, Ut_dir, Jt_dir, KK_zero, jac_zero, hF.zero]
  der x u η := by
    set w := -(a * (nn⁻¹ * (1 + η))) • scr L x with hw
    have ew : ∀ h, fw L a x h η = h • w := fun h => by rw [fw, hw, smul_smul]; congr 1; ring
    have h1 := (hasDerivAt_KK w u 0)
    have hp : HasDerivAt (fun h : ℝ => (x, (KK (h • w) u : E))) ((0 : E), _) 0 := (hasDerivAt_const (0 : ℝ) x).prodMk h1
    have k := der_curve (hF.smooth.differentiable (by norm_num)) hp (η := η)
      (f := fun h => exp (-L x)) (fun h => hF.zero x _ η) (hasDerivAt_const _ _)
      (d := -(A - (1 + η) * b) * src L x u) (by simpa [KK_zero] using hF.der x u η)
    have j := d_jac w u 0
    have kj := k.mul j
    have e : (fun h => clK L a D ((x, (u : E)), (h, η))) =
        (fun h => D ((x, (KK (h • w) u : E)), (h, η))) * fun h => jac (h • w) u := by
      funext h
      simp only [clK, ew, Ut_dir, Jt_dir, Pi.mul_apply]
    rw [e]
    refine kj.congr_deriv ?_
    have n1 : nn * nn⁻¹ = 1 := mul_inv_cancel₀ (cod_ne hD)
    simp only [zero_smul, jac_zero, KK_zero, hF.zero, sr0, src]
    rw [hw, real_inner_smul_right, real_inner_comm (scr L x) (u : E)]
    linear_combination (a * (1 + η) * ⟪scr L x, (u : E)⟫ * exp (-L x)) * n1

/-! ### The averaged density after one sub-move -/

section inv
variable [MeasurableSpace E] [BorelSpace E]

/-- The averaged densities `N h η σ` differ from the clean family `D` by `-(c κ σ² h³ / 12) (u·s) π` up to
`O(σ² h³ (h + |η|))` on bounded sets. -/
structure Inv (L : E → ℝ) (D : (E × E) × (ℝ × ℝ) → ℝ) (N : ℝ → ℝ → ℝ → Phase E → ℝ) (κ A b : ℝ) : Prop where
  fam : Fam L D A b
  good : ∀ h η σ, Good (N h η σ)
  near : ∀ R Sg, ∃ C, 0 ≤ C ∧ ∀ (z : Phase E) (h η σ : ℝ), ‖z.1‖ ≤ R → 0 ≤ h → h ≤ 1 → |η| ≤ 1 → 0 ≤ σ → σ ≤ Sg →
    |N h η σ z - D ((z.1, (z.2 : E)), (h, η)) + nn⁻¹ * σ ^ 2 * h ^ 3 * (κ / 12) * src L z.1 z.2| ≤
      C * σ ^ 2 * h ^ 3 * (h + |η|)

/-- The averaged density after one sub-move with arc `h a` and kicks multiplied by `1 + η`. -/
noncomputable def av (L : E → ℝ) (m : Sub × ℝ) (N : ℝ → ℝ → ℝ → Phase E → ℝ) (h η σ : ℝ) : Phase E → ℝ :=
  trf (nn⁻¹ * (1 + η)) σ (scr L) (scale h m.1, m.2) (N h η σ)

theorem inv_drift (hL : ContDiff ℝ 5 L) {D : (E × E) × (ℝ × ℝ) → ℝ} {N : ℝ → ℝ → ℝ → Phase E → ℝ} {κ A b : ℝ}
    (H : Inv L D N κ A b) (a r : ℝ) : Inv L (clD a D) (av L (.drift a, r) N) κ (A + a) b where
  fam := fam_drift hL H.fam a
  good h η σ := good_trf _ _ (cd_scr hL).continuous _ (H.good h η σ)
  near R Sg := by
    obtain ⟨C, C0, hC⟩ := H.near (R + |a|) Sg
    have h1 : ContDiff ℝ 1 fun q : (E × E) × (ℝ × ℝ) => src L (q.1.1 - (q.2.1 * a) • q.1.2) q.1.2 :=
      comp2 (F := src L) ((cd_src hL).of_le (by norm_num)) (by fun_prop) (by fun_prop)
    obtain ⟨C', C0', hC'⟩ := lip_h h1 (max R 1)
    have n0 : (0 : ℝ) ≤ nn⁻¹ := by positivity
    refine ⟨C + nn⁻¹ * (|κ| / 12) * C', by positivity, fun z h η σ hz h0 h1 hη σ0 σ1 => ?_⟩
    have hz' : ‖z.1 - (h * a) • (z.2 : E)‖ ≤ R + |a| := by
      refine (norm_sub_le _ _).trans (add_le_add hz ?_)
      rw [norm_smul, norm_dir, mul_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
      exact mul_le_of_le_one_left (abs_nonneg a) h1
    have k1 := hC (z.1 - (h * a) • (z.2 : E), z.2) h η σ hz' h0 h1 hη σ0 σ1
    have k2 := hC' (z.1, (z.2 : E)) h η (by rw [Prod.norm_def, norm_dir]; exact max_le_max hz le_rfl)
      (by rwa [abs_of_nonneg h0]) hη
    simp only [zero_mul, zero_smul, sub_zero] at k2
    rw [abs_of_nonneg h0] at k2
    set y := z.1 - (h * a) • (z.2 : E) with hy
    have e : av L (.drift a, r) N h η σ z - clD a D ((z.1, (z.2 : E)), (h, η)) +
        nn⁻¹ * σ ^ 2 * h ^ 3 * (κ / 12) * src L z.1 z.2 =
        (N h η σ (y, z.2) - D ((y, (z.2 : E)), (h, η)) + nn⁻¹ * σ ^ 2 * h ^ 3 * (κ / 12) * src L y z.2) -
          nn⁻¹ * σ ^ 2 * h ^ 3 * (κ / 12) * (src L y z.2 - src L z.1 z.2) := by
      have : av L (.drift a, r) N h η σ z = N h η σ (y, z.2) := rfl
      rw [this, clD]; ring
    rw [e]
    refine (abs_sub _ _).trans ((add_le_add k1 ?_).trans (?_ : C * σ ^ 2 * h ^ 3 * (h + |η|) +
      nn⁻¹ * σ ^ 2 * h ^ 3 * (|κ| / 12) * (C' * h) ≤ _))
    · rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ nn⁻¹ * σ ^ 2 * h ^ 3), abs_div,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 12)]
      gcongr
    · have := abs_nonneg η
      calc _ = C * σ ^ 2 * h ^ 3 * (h + |η|) + nn⁻¹ * (|κ| / 12) * C' * σ ^ 2 * h ^ 3 * h := by ring
        _ ≤ C * σ ^ 2 * h ^ 3 * (h + |η|) + nn⁻¹ * (|κ| / 12) * C' * σ ^ 2 * h ^ 3 * (h + |η|) := by
          gcongr; linarith
        _ = _ := by ring

theorem inv_base (hL : ContDiff ℝ 5 L) :
    Inv L (fun q => exp (-L q.1.1)) (fun _ _ _ z => exp (-L z.1)) 0 0 0 where
  fam :=
    { smooth := ((hL.of_le (by norm_num)).comp contDiff_fst.fst).neg.exp
      zero := fun _ _ _ => rfl
      der := fun x u η => by simpa using hasDerivAt_const (0 : ℝ) (exp (-L x)) }
  good _ _ _ :=
    { meas := by have := hL.continuous.measurable; fun_prop
      nonneg := fun _ => (exp_pos _).le
      bdd := fun R => by
        obtain ⟨P, -, hP⟩ := pi_bound hL.continuous R
        exact ⟨P, fun z hz => hP _ hz⟩ }
  near R Sg := ⟨0, le_rfl, fun z h η σ _ _ _ _ _ _ => by simp⟩

end inv

end RTS.AvgWord
