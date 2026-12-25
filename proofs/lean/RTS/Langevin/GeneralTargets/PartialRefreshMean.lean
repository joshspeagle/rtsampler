import RTS.Langevin.GeneralTargets.PartialRefreshOne
/-!
# The mean over the normal vector of a partial refresh (paper: `thm:langevin-general`)

`pr_mean` compares the refreshed velocity, the direction of `u + ν ξ`, with `q + α ξ` for an arbitrary vector `q`. The first part of the bound
contains the friction `ν² (D-1)/2` of the refresh. The other part is of the order `h (1/D + h²)` if `ν² D ≤ 2 Λ h` and `(ν - α)² D ≤ 2 Λ³ h³`.
-/
open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal Nat

namespace RTS.GelPrMean
open Sampler AnisoKick GelKick GelNoise GelVel GelOne NoisyStep GelPrKick
open ConstFrictionMoments (HI)

theorem num_P {D Λ h ν m : ℝ} (hD : 2 ≤ D) (L1 : 1 ≤ Λ) (h0 : 0 < h) (h1 : h ≤ 1) (hν : ν ^ 2 * D ≤ 2 * (Λ * h)) (hm : m ≤ 2 * (Λ ^ 3 * h ^ 3)) :
    2 * (4 * (2 * m * 4 + 2 * ν ^ 2 * 1 + ν ^ 4 * (7 * D) + ν ^ 4 / 4 * (D + 2) + 36 * (ν ^ 2 * D) ^ 3 * 96)) +
      3 / h * (800 ^ 2 * (ν ^ 2 * D) ^ 4 * 768) ≤ 3 * 10 ^ 10 * (Λ ^ 4 * h * (1 / D + h ^ 2)) := by
  have d0 : 0 < D := by linarith
  have L0 : 0 ≤ Λ := by linarith
  have N0 : 0 ≤ ν ^ 2 * D := by positivity
  have p3 : Λ ^ 3 ≤ Λ ^ 4 := pow_le_pow_right₀ L1 (by norm_num)
  have p2 : Λ ^ 2 ≤ Λ ^ 4 := pow_le_pow_right₀ L1 (by norm_num)
  have p1 : Λ ≤ Λ ^ 4 := by simpa using pow_le_pow_right₀ L1 (by norm_num : 1 ≤ 4)
  have hh : h ^ 2 ≤ h := by nlinarith
  have l3 : Λ ^ 3 * h ^ 3 ≤ Λ ^ 4 * h * h ^ 2 := by
    calc Λ ^ 3 * h ^ 3 ≤ Λ ^ 4 * h ^ 3 := by gcongr
      _ = _ := by ring
  have a1 : ν ^ 2 ≤ 2 * (Λ ^ 4 * h * (1 / D)) := by
    calc ν ^ 2 = ν ^ 2 * D * (1 / D) := by field_simp
      _ ≤ 2 * (Λ ^ 4 * h) * (1 / D) := by
          have : ν ^ 2 * D ≤ 2 * (Λ ^ 4 * h) := hν.trans (by gcongr)
          gcongr
      _ = _ := by ring
  have a2 : ν ^ 4 * D ≤ 4 * (Λ ^ 4 * h * (1 / D)) := by
    calc ν ^ 4 * D = (ν ^ 2 * D) ^ 2 * (1 / D) := by field_simp
      _ ≤ (2 * (Λ * h)) ^ 2 * (1 / D) := by gcongr
      _ = 4 * (Λ ^ 2 * h ^ 2 * (1 / D)) := by ring
      _ ≤ _ := by gcongr
  have a3 : ν ^ 4 * (D + 2) ≤ 2 * (ν ^ 4 * D) := by nlinarith [mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ ν ^ 4)]
  have a4 : (ν ^ 2 * D) ^ 3 ≤ 8 * (Λ ^ 4 * h * h ^ 2) := by
    calc _ ≤ (2 * (Λ * h)) ^ 3 := by gcongr
      _ = 8 * (Λ ^ 3 * h ^ 3) := by ring
      _ ≤ _ := by gcongr
  have a5 : 3 / h * (800 ^ 2 * (ν ^ 2 * D) ^ 4 * 768) ≤ 3 * 800 ^ 2 * 768 * 16 * (Λ ^ 4 * h * h ^ 2) := by
    calc _ ≤ 3 / h * (800 ^ 2 * (2 * (Λ * h)) ^ 4 * 768) := by gcongr
      _ = _ := by field_simp; ring
  have b1 : 0 ≤ Λ ^ 4 * h * (1 / D) := by positivity
  have b2 : 0 ≤ Λ ^ 4 * h * h ^ 2 := by positivity
  have e : 3 * 10 ^ 10 * (Λ ^ 4 * h * (1 / D + h ^ 2)) = 3 * 10 ^ 10 * (Λ ^ 4 * h * (1 / D)) + 3 * 10 ^ 10 * (Λ ^ 4 * h * h ^ 2) := by ring
  have e2 : ν ^ 4 * (7 * D) = 7 * (ν ^ 4 * D) := by ring
  have e3 : ν ^ 4 / 4 * (D + 2) = ν ^ 4 * (D + 2) / 4 := by ring
  rw [e, e2, e3]
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "dd" => (Module.finrank ℝ E : ℝ)

/-- The part of the refresh that has mean zero, compared with `α ξ`. -/
noncomputable def flp (ν α : ℝ) (u ξ : E) : E :=
  ((ν - α) • ξ - (ν * ⟪ξ, u⟫) • u) + ν ^ 2 • qc u ξ + (-(ν ^ 2 * ⟪ξ, u⟫ / 2)) • proj u ξ + ν ^ 3 • cpr u ξ

theorem pr_change (ν α : ℝ) (u q ξ k : E) : k - (q + α • ξ) = ((1 - ν ^ 2 * ((dd - 1) / 2)) • u - q) + flp ν α u ξ +
    (k - (u + proj u (ν • ξ) + qpr u (ν • ξ) + cpr u (ν • ξ))) := by
  have nb : ‖ν • ξ‖ ^ 2 = ν ^ 2 * ‖ξ‖ ^ 2 := by rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [flp, qc, qua]
  simp only [proj, qpr, cpr, real_inner_smul_right, nb, real_inner_comm u ξ]
  module

theorem proj_le {u : E} (hu : ‖u‖ = 1) (w : E) : ‖proj u w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
  rw [proj, norm_sub_sq_real, real_inner_smul_right, norm_smul, hu, real_inner_comm w u, Real.norm_eq_abs, mul_one, sq_abs]
  nlinarith [sq_nonneg ⟪u, w⟫]

theorem flp_le {D ν α : ℝ} (D0 : 0 < D) (u : Dir E) (ξ : E) :
    ‖flp ν α (u : E) ξ‖ ^ 2 ≤ 4 * (2 * ((ν - α) ^ 2 * D) * (‖ξ‖ ^ 2 / D) + 2 * ν ^ 2 * ⟪ξ, (u : E)⟫ ^ 2 + ν ^ 4 * hq (u : E) ξ +
      ν ^ 4 / 4 * (⟪ξ, (u : E)⟫ ^ 2 * ‖ξ‖ ^ 2) + 36 * (ν ^ 2 * D) ^ 3 * (‖ξ‖ ^ 2 / D) ^ 3) := by
  have hu := norm_dir u
  have ns : ∀ (c : ℝ) (x : E), ‖c • x‖ ^ 2 = c ^ 2 * ‖x‖ ^ 2 := fun c x => by rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have t1 : ‖(ν - α) • ξ - (ν * ⟪ξ, (u : E)⟫) • (u : E)‖ ^ 2 ≤ 2 * (ν - α) ^ 2 * ‖ξ‖ ^ 2 + 2 * ν ^ 2 * ⟪ξ, (u : E)⟫ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le ((ν - α) • ξ) ((ν * ⟪ξ, (u : E)⟫) • (u : E))) 2
    have k1 := ns (ν - α) ξ
    have k2 := ns (ν * ⟪ξ, (u : E)⟫) (u : E)
    rw [hu] at k2
    nlinarith [sq_nonneg (‖(ν - α) • ξ‖ - ‖(ν * ⟪ξ, (u : E)⟫) • (u : E)‖)]
  have t2 : ‖ν ^ 2 • qc (u : E) ξ‖ ^ 2 ≤ ν ^ 4 * hq (u : E) ξ := by
    rw [ns]
    calc _ ≤ (ν ^ 2) ^ 2 * hq (u : E) ξ := by gcongr; exact qc_le u ξ
      _ = _ := by ring
  have t3 : ‖(-(ν ^ 2 * ⟪ξ, (u : E)⟫ / 2)) • proj (u : E) ξ‖ ^ 2 ≤ ν ^ 4 / 4 * (⟪ξ, (u : E)⟫ ^ 2 * ‖ξ‖ ^ 2) := by
    rw [ns]
    calc _ ≤ (-(ν ^ 2 * ⟪ξ, (u : E)⟫ / 2)) ^ 2 * ‖ξ‖ ^ 2 := mul_le_mul_of_nonneg_left (proj_le hu ξ) (sq_nonneg _)
      _ = _ := by ring
  have t4 : ‖ν ^ 3 • cpr (u : E) ξ‖ ^ 2 ≤ 36 * (ν ^ 2) ^ 3 * (‖ξ‖ ^ 2) ^ 3 := by
    rw [ns]
    have := pow_le_pow_left₀ (norm_nonneg _) (cpr_le hu ξ) 2
    calc _ ≤ (ν ^ 3) ^ 2 * (6 * ‖ξ‖ ^ 3) ^ 2 := by gcongr
      _ = _ := by ring
  have s1 : ((ν - α) ^ 2 * D) * (‖ξ‖ ^ 2 / D) = (ν - α) ^ 2 * ‖ξ‖ ^ 2 := by field_simp
  have s2 : (ν ^ 2 * D) * (‖ξ‖ ^ 2 / D) = ν ^ 2 * ‖ξ‖ ^ 2 := by field_simp
  have s3 : (ν ^ 2 * D) ^ 3 * (‖ξ‖ ^ 2 / D) ^ 3 = (ν ^ 2) ^ 3 * (‖ξ‖ ^ 2) ^ 3 := by rw [← mul_pow, s2, mul_pow]
  refine (norm_four _ _ _ _).trans ?_
  nlinarith

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem fb_int (hD : 2 ≤ Module.finrank ℝ E) (u : Dir E) {ν m n : ℝ} (m0 : 0 ≤ m) (n0 : 0 ≤ n) :
    HB (fun ξ : E => 4 * (2 * m * (‖ξ‖ ^ 2 / dd) + 2 * ν ^ 2 * ⟪ξ, (u : E)⟫ ^ 2 + ν ^ 4 * hq (u : E) ξ +
      ν ^ 4 / 4 * (⟪ξ, (u : E)⟫ ^ 2 * ‖ξ‖ ^ 2) + 36 * n ^ 3 * (‖ξ‖ ^ 2 / dd) ^ 3))
      (4 * (2 * m * 4 + 2 * ν ^ 2 * 1 + ν ^ 4 * (7 * dd) + ν ^ 4 / 4 * (dd + 2) + 36 * n ^ 3 * 96)) := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  exact .mul (.add (.add (.add (.add ((z_one hD).mul (by positivity)) (.mul (.of (hi_two u)) (by positivity))) (.mul (hq_int hD u) (by positivity)))
    (.mul (.of (hi_mix u)) (by positivity))) ((z_three hD).mul (by positivity))) (by norm_num)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem flp_cont (ν α : ℝ) (u : E) : Continuous (flp ν α u) := by unfold flp cpr qc qua proj; fun_prop

/-- `flp` has mean zero. -/
theorem flp_mean (hD : 2 ≤ Module.finrank ℝ E) (u : Dir E) (w : E) (ν α : ℝ) : HI (stdGaussian E) (fun ξ => ⟪w, flp ν α (u : E) ξ⟫) 0 := by
  have d0 : (0 : ℝ) < dd := by exact_mod_cast (by omega : 0 < Module.finrank ℝ E)
  have i := (fb_int hD u (ν := ν) (m := (ν - α) ^ 2 * dd) (n := ν ^ 2 * dd) (by positivity) (by positivity)).1
  have I : Integrable (fun ξ => ⟪w, flp ν α (u : E) ξ⟫) (stdGaussian E) := by
    have c := flp_cont ν α (u : E)
    refine ((i.const_mul (1 / 2)).add (integrable_const (‖w‖ ^ 2 / 2))).mono' (by fun_prop) (.of_forall fun ξ => ?_)
    have m := flp_le d0 (ν := ν) (α := α) u ξ
    have h := abs_real_inner_le_norm w (flp ν α (u : E) ξ)
    rw [Real.norm_eq_abs]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (‖w‖ - ‖flp ν α (u : E) ξ‖)]
  have q := (((qc_mean u w).mul (ν ^ 2)).add (((hi_pair (u : E) w).add ((hi_two u).mul (-⟪(u : E), w⟫))).mul (-(ν ^ 2 / 2)))).congr
    (g := fun ξ => ν ^ 2 * ⟪w, qc (u : E) ξ⟫ + -(ν ^ 2 / 2) * (⟪ξ, (u : E)⟫ * ⟪ξ, w⟫ + -⟪(u : E), w⟫ * ⟪ξ, (u : E)⟫ ^ 2)) (w := 0)
    (fun ξ => rfl) (by ring)
  have o : ∫ ξ, (⟪w, flp ν α (u : E) ξ⟫ - (ν ^ 2 * ⟪w, qc (u : E) ξ⟫ +
      -(ν ^ 2 / 2) * (⟪ξ, (u : E)⟫ * ⟪ξ, w⟫ + -⟪(u : E), w⟫ * ⟪ξ, (u : E)⟫ ^ 2))) ∂stdGaussian E = 0 := odd_mean fun ξ => by
    simp only [flp, cpr, proj, inner_neg_left, inner_neg_right, norm_neg, inner_add_right, inner_sub_right, real_inner_smul_right,
      real_inner_comm (u : E) ξ, real_inner_comm ξ w, real_inner_comm (u : E) w]
    ring
  rw [integral_sub I q.1, q.2, sub_zero] at o
  exact ⟨I, o⟩

/-- **One partial refresh** against a vector `q + α ξ` with the same normal vector: the mean of the squared difference. -/
theorem pr_mean (hD : 2 ≤ Module.finrank ℝ E) {Λ h ν α : ℝ} (L1 : 1 ≤ Λ) (h0 : 0 < h) (h1 : h ≤ 1) (hν : ν ^ 2 * dd ≤ 2 * (Λ * h))
    (hα : (ν - α) ^ 2 * dd ≤ 2 * (Λ ^ 3 * h ^ 3)) (u : Dir E) (q : E) :
    ∃ f : E → ℝ, (∀ ξ, ‖(nrm u ((u : E) + ν • ξ) : E) - (q + α • ξ)‖ ^ 2 ≤ f ξ) ∧
      HB f ((1 + h) * ‖(1 - ν ^ 2 * ((dd - 1) / 2)) • (u : E) - q‖ ^ 2 + 3 * 10 ^ 10 * (Λ ^ 4 * h * (1 / dd + h ^ 2))) := by
  have d2 : (2 : ℝ) ≤ dd := by exact_mod_cast hD
  have d0 : (0 : ℝ) < dd := by linarith
  obtain ⟨w, hw⟩ : ∃ w, w = (1 - ν ^ 2 * ((dd - 1) / 2)) • (u : E) - q := ⟨_, rfl⟩
  have B := fb_int hD u (ν := ν) (m := (ν - α) ^ 2 * dd) (n := ν ^ 2 * dd) (by positivity) (by positivity)
  have G := HB.add (HB.add (HB.add (HB.const ((1 + h) * ‖w‖ ^ 2)) (HB.mul (.of (flp_mean hD u w ν α)) zero_le_two)) (HB.mul B zero_le_two))
    (HB.mul (HB.mul (z_four hD) (by positivity : 0 ≤ 800 ^ 2 * (ν ^ 2 * dd) ^ 4)) (by positivity : 0 ≤ 3 / h))
  refine ⟨_, fun ξ => ?_, G.1, G.2.trans ?_⟩
  · rw [pr_change ν α (u : E) q ξ, ← hw]
    refine (young h0 h1 _ _ _).trans ?_
    have r := pow_le_pow_left₀ (norm_nonneg _) (pr_four u (ν • ξ)) 2
    have e : (800 * ‖ν • ξ‖ ^ 4) ^ 2 = 800 ^ 2 * (ν ^ 2 * dd) ^ 4 * (‖ξ‖ ^ 2 / dd) ^ 4 := by
      rw [norm_smul, Real.norm_eq_abs]
      have : (|ν| * ‖ξ‖) ^ 4 = (ν ^ 2 * ‖ξ‖ ^ 2) ^ 2 := by rw [← sq_abs ν]; ring
      rw [this]; field_simp
    rw [e] at r
    have m := mul_le_mul_of_nonneg_left (flp_le d0 (ν := ν) (α := α) u ξ) zero_le_two
    have n := mul_le_mul_of_nonneg_left r (by positivity : 0 ≤ 3 / h)
    beta_reduce
    linarith
  · have N := num_P d2 L1 h0 h1 hν hα
    rw [← hw]
    linarith

end RTS.GelPrMean
