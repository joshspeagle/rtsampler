import RTS.HighDim.ExactGradients.CleanRadiusConcentration

/-!
# Radius concentration with exact gradients (paper: `hyp:L`, `ass:C`(i))

`concentration`: for `0 < ϑ₀ ≤ ϑ₁ < π/√2` there is a step `h₀` such that every stationary law of the refreshed DKD chain on
`N(0, I_D)` with `h ≤ h₀` and `ϑ₀ ≤ K h ≤ ϑ₁` satisfies `E | |x|²/D - R_c |^p ≤ C_p D^{-p/2}`. The constants depend on `ϑ₀`, `ϑ₁`
and `p` only. The two statements of `hyp:L` (in probability and in mean) are in `RadiusMean.hypL`.
-/

open MeasureTheory Measure Real ProbabilityTheory Set
open scoped RealInnerProductSpace ENNReal

namespace RTS.RadiusHyp

open Sampler RadialChain RadiusStep RadiusMap RadiusAttract RadiusRate RadiusCos RadiusSeries RadiusChain RadiusExact
  AdaptedDistance

set_option maxHeartbeats 2000000 in
/-- Parameters of the chain for which the estimates of `attract` hold, with the drift constants. -/
theorem setup {ϑ₀ ϑ₁ : ℝ} (hϑ : 0 < ϑ₀) (h01 : ϑ₀ ≤ ϑ₁) (hϑ₁ : ϑ₁ * √2 < π) :
    ∃ ϑ M₀ M M₁ Λ θ : ℝ, ∃ N : ℕ, ∃ Rs : ℝ → ℝ → ℝ, 0 < ϑ ∧ 1 ≤ M₀ ∧ √M = √M₀ + ϑ + 1 ∧ 0 ≤ M ∧ M ≤ M₁ ∧ (√M + ϑ) ^ 2 ≤ M₁ ∧
      0 ≤ Λ ∧ 0 < θ ∧ N ≠ 0 ∧ ∃ h₀, 0 < h₀ ∧ h₀ ≤ 1 / 8 ∧ ∀ p : ℕ, ∃ D₀ : ℕ, 480 ≤ D₀ ∧ ∀ D : ℝ, D₀ ≤ D → ∀ (h : ℝ) (K : ℕ),
          0 < h →
        h ≤ h₀ → ϑ₀ ≤ K * h → K * h ≤ ϑ₁ →
          (0 < √D * h / √(D - 1) ∧ √D * h / √(D - 1) ≤ 1 / 4 ∧ K * (√D * h / √(D - 1)) ≤ ϑ ∧
            |(√D * h / √(D - 1)) ^ 2 - h ^ 2| ≤ 1 / (8 * D) ∧
            Att M₀ M₁ (ϑ₀ / 8) Λ N (√D * h / √(D - 1)) 0 K (Rs (√D * h / √(D - 1)) 0)) ∧
          p ≤ θ * D ∧ exp (-(θ * D * (ϑ₀ / 8))) ≤ 1 / 4 ∧ 4 * exp (θ * D * ϑ - D / 16) ≤ 1 / 4 := by
  have ϑ0 : 0 < ϑ₁ := hϑ.trans_le h01
  have s2 : 0 < √2 := by positivity
  obtain ⟨ϑ, a1, a2⟩ : ∃ ϑ, ϑ₁ < ϑ ∧ ϑ * √2 < π := by
    obtain ⟨ϑ, a, b⟩ := exists_between ((lt_div_iff₀ s2).mpr hϑ₁)
    exact ⟨ϑ, a, (lt_div_iff₀ s2).mp b⟩
  have ϑp : 0 < ϑ := ϑ0.trans a1
  obtain ⟨M₀, hM₀, C, C0, Rs, H⟩ := attract (vb := 0) hϑ a2 (h01.trans a1.le) le_rfl
  obtain ⟨M, hM⟩ : ∃ M, M = (√M₀ + ϑ + 1) ^ 2 := ⟨_, rfl⟩
  have sM : √M = √M₀ + ϑ + 1 := by rw [hM, sqrt_sq (by positivity)]
  have M0 : 0 ≤ M := by rw [hM]; positivity
  obtain ⟨M₁, b1, b2, b3, h₁, b4, b5, Λ, Λ0, N, hN, hA⟩ := H ((√M + ϑ) ^ 2)
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = 1 / (32 * (ϑ + 1)) := ⟨_, rfl⟩
  have θ0 : 0 < θ := by rw [hθ]; positivity
  have θ1 : θ * ϑ ≤ 1 / 32 := by
    rw [hθ, one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  refine ⟨ϑ, M₀, M, M₁, Λ, θ, N, Rs, ϑp, hM₀, sM, M0, ?_, b1, Λ0, θ0, hN, min (h₁ / 2) (1 / 8), by positivity, min_le_right _ _,
    fun p => ?_⟩
  · refine le_trans ?_ b1
    nlinarith [sq_sqrt M0, sqrt_nonneg M]
  obtain ⟨a, ha⟩ : ∃ a, a = ϑ / ϑ₁ - 1 := ⟨_, rfl⟩
  have a0 : 0 < a := by rw [ha, sub_pos, lt_div_iff₀ ϑ0]; linarith
  obtain ⟨n, hn⟩ := exists_nat_ge (480 + p / θ + 3 / (θ * (ϑ₀ / 8)) + (1 + 1 / a))
  have p1 : (0 : ℝ) ≤ p / θ := by positivity
  have p2 : 0 ≤ 3 / (θ * (ϑ₀ / 8)) := by positivity
  have p3 : 0 ≤ 1 / a := by positivity
  refine ⟨n, by exact_mod_cast (by linarith : (480 : ℝ) ≤ n), fun D hD h K h0 h1 k0 k1 => ?_⟩
  have D480 : 480 ≤ D := by linarith
  have s0 : 0 < D - 1 := by linarith
  have w0 : 0 < √(D - 1) := sqrt_pos.mpr s0
  have w1 : √(D - 1) ≤ √D := sqrt_le_sqrt (by linarith)
  have sq1 : √(D - 1) ^ 2 = D - 1 := sq_sqrt s0.le
  have sq2 : √D ^ 2 = D := sq_sqrt (by linarith)
  -- the ratio of the two scalings
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = √D / √(D - 1) := ⟨_, rfl⟩
  have eρ : √D * h / √(D - 1) = ρ * h := by rw [hρ]; ring
  have ρ1 : 1 ≤ ρ := by rw [hρ, one_le_div w0]; exact w1
  have ρ2 : ρ ^ 2 = 1 + 1 / (D - 1) := by rw [hρ, div_pow, sq1, sq2]; field_simp; ring
  have ρ3 : ρ ≤ ϑ / ϑ₁ := by
    have : 1 / (D - 1) ≤ a := by
      rw [div_le_iff₀ s0]
      have : 1 / a ≤ D - 1 := by linarith
      rw [div_le_iff₀ a0] at this; linarith
    have e : ϑ / ϑ₁ = 1 + a := by rw [ha]; ring
    rw [e]; nlinarith
  have ρ4 : ρ ≤ 2 := by
    have : 1 / (D - 1) ≤ 1 := by rw [div_le_one s0]; linarith
    nlinarith
  rw [eρ]
  have h2 : h ≤ 1 / 8 := h1.trans (min_le_right _ _)
  have h3 : ρ * h ≤ h₁ := by
    have : h ≤ h₁ / 2 := h1.trans (min_le_left _ _)
    nlinarith
  have k2 : K * (ρ * h) ≤ ϑ := by
    calc K * (ρ * h) = ρ * (K * h) := by ring
      _ ≤ ϑ / ϑ₁ * ϑ₁ := by gcongr
      _ = ϑ := by field_simp
  have k3 : ϑ₀ ≤ K * (ρ * h) := by
    calc ϑ₀ ≤ K * h := k0
      _ ≤ ρ * (K * h) := le_mul_of_one_le_left (by positivity) ρ1
      _ = _ := by ring
  refine ⟨⟨by positivity, by nlinarith, k2, ?_, (hA _ 0 K (by positivity) h3 le_rfl le_rfl k3 k2).1⟩, ?_, ?_, ?_⟩
  · rw [mul_pow, ρ2, show (1 + 1 / (D - 1)) * h ^ 2 - h ^ 2 = h ^ 2 / (D - 1) by ring, abs_of_nonneg (by positivity),
      div_le_div_iff₀ s0 (by positivity)]
    have t1 : h ^ 2 ≤ 1 / 64 := by nlinarith
    have t2 := mul_le_mul_of_nonneg_right t1 (by linarith : 0 ≤ 8 * D)
    linarith
  · have : p / θ ≤ D := by linarith
    rw [div_le_iff₀ θ0] at this; linarith
  · have : 3 / (θ * (ϑ₀ / 8)) ≤ D := by linarith
    rw [div_le_iff₀ (by positivity)] at this
    have e3 := add_one_le_exp (θ * D * (ϑ₀ / 8))
    rw [exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by nlinarith)
  · have e1 : θ * D * ϑ - D / 16 ≤ -(D / 32) := by nlinarith [mul_le_mul_of_nonneg_right θ1 (by linarith : 0 ≤ D)]
    have e3 := add_one_le_exp (D / 32)
    have : exp (-(D / 32)) ≤ 1 / 16 := by
      rw [exp_neg, one_div]; exact inv_anti₀ (by norm_num) (by linarith)
    linarith [exp_le_exp.mpr e1]

set_option maxHeartbeats 1000000 in
/-- **Radius concentration with exact gradients** (`hyp:L` with a rate). -/
theorem concentration {ϑ₀ ϑ₁ : ℝ} (hϑ : 0 < ϑ₀) (h01 : ϑ₀ ≤ ϑ₁) (hϑ₁ : ϑ₁ * √2 < π) :
    ∃ h₀, 0 < h₀ ∧ h₀ ≤ 1 / 8 ∧ ∀ p : ℕ, ∃ C, 0 ≤ C ∧ ∃ D₀ : ℕ, 480 ≤ D₀ ∧
        ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E], D₀ ≤ Module.finrank ℝ E → ∀ (h : ℝ) (K : ℕ), 0 < h → h ≤ h₀ →
      ϑ₀ ≤ K * h → K * h ≤ ϑ₁ → ∀ (μ : Measure E) [IsProbabilityMeasure μ],
      (ends (ray E (√(Module.finrank ℝ E) * h) K)).Invariant μ → ∀ δ, 0 < δ → 2 * δ * tanh (δ / 2) = h ^ 2 →
      ∫⁻ x, ENNReal.ofReal (|‖x‖ ^ 2 / Module.finrank ℝ E - δ / sinh δ| ^ p) ∂μ ≤
        ENNReal.ofReal (C * (1 / √(Module.finrank ℝ E)) ^ p) := by
  obtain ⟨ϑ, M₀, M, M₁, Λ, θ, N, Rs, ϑp, hM₀, sM, M0, hM, hM₁, Λ0, θ0, hN, h₀, h00, h08, H⟩ := setup hϑ h01 hϑ₁
  refine ⟨h₀, h00, h08, fun p => ?_⟩
  have M₁0 : 0 ≤ M₁ := M0.trans hM
  obtain ⟨C₂, C₂0, rate⟩ := abstract_rate (C₁ := (Λ * √M₁) ^ p * √(mN p)) M₁0 Λ0 (by positivity) hN p
  obtain ⟨D₀, h480, hD⟩ := H p
  obtain ⟨A, hA⟩ : ∃ A, A = 2 ^ p * exp (p * √M) * 2 * (p.factorial / θ ^ p) := ⟨_, rfl⟩
  have A0 : 0 ≤ A := by rw [hA]; positivity
  refine ⟨2 ^ p * (C₂ * (1 + A)) + 2 ^ p * 5 ^ p, by positivity, D₀, h480, ?_⟩
  intro E _ _ _ _ _ hE h K h0 hh k0 k1 μ _ inv δ d0 hd
  obtain ⟨D, eD⟩ : ∃ D : ℝ, D = Module.finrank ℝ E := ⟨_, rfl⟩
  have D480 : 480 ≤ D := by rw [eD]; exact_mod_cast h480.trans hE
  have hfin : 480 ≤ Module.finrank ℝ E := h480.trans hE
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨⟨q1, q2, q3, q4, At⟩, r1, r2, r3⟩ := hD D (by rw [eD]; exact_mod_cast hE) h K h0 hh k0 k1
  rw [← eD] at inv ⊢
  obtain ⟨h', eh⟩ : ∃ h', h' = √D * h / √(D - 1) := ⟨_, rfl⟩
  rw [← eh] at q1 q2 q3 q4 At
  have s0 : 0 < D - 1 := by linarith
  have w0 : 0 < √(D - 1) := sqrt_pos.mpr s0
  have d0' : 0 < √D := sqrt_pos.mpr (by linarith)
  have sq2 : √D ^ 2 = D := sq_sqrt (by linarith)
  have d1 : 1 ≤ √D := by rw [one_le_sqrt]; linarith
  have eε : √D * h = √(D - 1) * h' := by rw [eh]; field_simp
  rw [eε] at inv
  have es : D - 1 = (Module.finrank ℝ E : ℝ) - 1 := by rw [eD]
  have mk : IsMarkovKernel (ends (ray E (√(D - 1) * h') K)) := ends_markov (ray_measurable _ _)
  obtain ⟨c, hc⟩ : ∃ c, c = Rs h' 0 := ⟨_, rfl⟩
  rw [← hc] at At
  have c1 := abs_le.mp At.near
  have M₁5 : c ≤ M₁ := by
    have : (2 : ℝ) ≤ √M := by rw [sM]; linarith [one_le_sqrt.mpr hM₀]
    nlinarith [c1.2, sq_sqrt M0]
  -- the exponential moment
  have ex : ∫⁻ x, ENNReal.ofReal (exp (θ * D * √(rad (D - 1) x))) ∂μ ≤ ENNReal.ofReal (2 * exp (θ * D * (√M₀ + ϑ))) := by
    have m := rad_measurable (E := E) (D - 1)
    refine drift_exp inv (g := fun x => θ * D * √(rad (D - 1) x)) (by fun_prop) (exp_pos _).le fun x => ?_
    refine drift_step At hM₀ es s0 q1 (by omega) q3 (by positivity) r2 ?_ x
    rw [← eD]; exact r3
  have tail := exp_tail (rad_nonneg s0) (rad_measurable (E := E) (D - 1)) (M := M) r1 ex
  have tail2 : ∫⁻ x in {x | M < rad (D - 1) x}, ENNReal.ofReal ((1 + rad (D - 1) x) ^ p) ∂μ ≤
      ENNReal.ofReal (A * (1 / √D) ^ p) := by
    refine tail.trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : 2 ^ p * exp (p * √M) * exp (-(θ * D * √M)) * (2 * exp (θ * D * (√M₀ + ϑ))) =
        2 ^ p * exp (p * √M) * 2 * exp (-(θ * D)) := by
      have : exp (-(θ * D * √M)) * exp (θ * D * (√M₀ + ϑ)) = exp (-(θ * D)) := by rw [← exp_add, sM]; congr 1; ring
      rw [← this]; ring
    have e2 : exp (-(θ * D)) ≤ p.factorial / θ ^ p * (1 / √D) ^ p := by
      refine (exp_neg_le (by positivity) p).trans ?_
      rw [mul_pow, one_div, inv_pow, ← div_eq_mul_inv, div_div]
      have : √D ≤ D := by nlinarith
      gcongr
    rw [e1, hA, mul_assoc (2 ^ p * exp (p * √M) * 2)]
    gcongr
  -- the rate for the scaled radius
  have main := rate (G h' 0 K) c (G_measurable _ _ _) (by linarith) M₁5 (fun R hR => G_nonneg q1 le_rfl K hR) At.inv
    (fun R R' R0 R1 R0' R1' => by
      have a := At.lip (R, 0) (R', 0) ⟨by simpa using R0, R1⟩ ⟨by simpa using R0', R1'⟩
      have b := (norm_fst_le ((FF h' 0)^[K] (R, 0) - (FF h' 0)^[K] (R', 0))).trans a
      rwa [Prod.fst_sub, Real.norm_eq_abs, Prod.mk_sub_mk, sub_zero, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _),
        Real.norm_eq_abs] at b)
    At.halve E (ends (ray E (√(D - 1) * h') K)) μ (rad (D - 1)) M (1 / √D) (rad_measurable _) (rad_nonneg s0) inv hM
        (by positivity)
    (fun x hx => by
      have m : Measurable fun u : Dir E => (ray E (√(D - 1) * h') K (x, u)).1 :=
        measurable_fst.comp ((ray_measurable _ _).comp measurable_prodMk_left)
      rw [ends_apply (ray_measurable _ _), ae_map_iff m.aemeasurable (measurableSet_le (rad_measurable _) measurable_const)]
      refine ae_of_all _ fun u => ?_
      have R0 := rad_nonneg s0 x
      have j := (iter_mem q1 le_rfl (z := (rad (D - 1) x, √(rad (D - 1) x) * ⟪(u : E), ax x⟫)) (start_mem R0 (cos_le x u)) K).2.1
      rw [← rad_ray es s0 q1] at j
      simp only at j
      have j2 : √(rad (D - 1) x) ≤ √M := sqrt_le_sqrt hx
      have j3 := sq_sqrt (rad_nonneg s0 (ray E (√(D - 1) * h') K (x, u)).1)
      refine le_trans ?_ hM₁
      rw [← j3]
      exact pow_le_pow_left₀ (sqrt_nonneg _) (by linarith) 2)
    (fun x hx => close_step At Λ0 M₁0 es s0 q1 d0' (by rw [sq2, eD]) p (hx.trans hM))
  have main2 : ∫⁻ x, ENNReal.ofReal (|rad (D - 1) x - c| ^ p) ∂μ ≤ ENNReal.ofReal (C₂ * (1 + A) * (1 / √D) ^ p) := by
    refine main.trans ((mul_le_mul_right (add_le_add le_rfl tail2) _).trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul C₂0]
    congr 1; ring
  -- back to `|x|²/D` and `R_c(h)`
  obtain ⟨f1, f2⟩ := Rc_fix h0 (hh.trans (by linarith)) d0 hd
  have f3 := fix_lip q1 q2 h0 (hh.trans (by linarith)) At.near f1 At.fix f2
  have pt : ∀ x : E, |‖x‖ ^ 2 / D - δ / sinh δ| ≤ |rad (D - 1) x - c| + 5 * (1 / √D) := fun x => by
    have D0 : 0 < D := by linarith
    have g1 : ‖x‖ ^ 2 / D - δ / sinh δ = (rad (D - 1) x - c) * ((D - 1) / D) - c / D + (c - δ / sinh δ) := by
      rw [rad]; field_simp; ring
    have g2 : |(rad (D - 1) x - c) * ((D - 1) / D)| ≤ |rad (D - 1) x - c| := by
      rw [abs_mul, abs_of_pos (div_pos s0 D0)]
      exact mul_le_of_le_one_right (abs_nonneg _) (by rw [div_le_one D0]; linarith)
    have g3 : |c / D| ≤ 5 / 4 * (1 / D) := by
      rw [abs_div, abs_of_pos D0, div_eq_mul_one_div]
      gcongr
      rw [abs_le]; constructor <;> linarith
    have g4 : 1 / D ≤ 1 / √D := one_div_le_one_div_of_le d0' (by nlinarith)
    have g5 : |c - δ / sinh δ| ≤ 3 * (1 / D) := by
      refine f3.trans ((mul_le_mul_of_nonneg_left q4 (by norm_num)).trans (le_of_eq ?_)); field_simp; norm_num
    rw [g1]
    refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
    have g6 : 0 ≤ 1 / √D := by positivity
    linarith
  have mr := rad_measurable (E := E) (D - 1)
  calc _ ≤ ∫⁻ x, (ENNReal.ofReal (2 ^ p) * ENNReal.ofReal (|rad (D - 1) x - c| ^ p) + ENNReal.ofReal
      (2 ^ p * (5 * (1 / √D)) ^ p)) ∂μ := by
        refine lintegral_mono fun x => ?_
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (abs_nonneg _) (pt x) p).trans ?_)
        refine (add_pow_le (abs_nonneg _) (by positivity) p).trans ?_
        rw [← mul_add]
        have : (2 : ℝ) ^ (p - 1) ≤ 2 ^ p := pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
        gcongr
    _ = ENNReal.ofReal (2 ^ p) * ∫⁻ x, ENNReal.ofReal (|rad (D - 1) x - c| ^ p) ∂μ + ENNReal.ofReal
        (2 ^ p * (5 * (1 / √D)) ^ p) := by
        rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ (by fun_prop)]; simp
    _ ≤ ENNReal.ofReal (2 ^ p) * ENNReal.ofReal (C₂ * (1 + A) * (1 / √D) ^ p) + ENNReal.ofReal (2 ^ p * (5 * (1 / √D)) ^ p) :=
        by gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; rw [mul_pow]; ring

end RTS.RadiusHyp
