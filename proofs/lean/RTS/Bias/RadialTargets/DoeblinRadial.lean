import RTS.Bias.RadialTargets.DoeblinFromShape

/-!
# The Doeblin condition for radial targets (paper: `lem:gc-tv`, `prop:gc-ergodic`)

* `rad`: the law of the length after one step from a shell inside `|x| < S` dominates the uniform law on an interval around `S`. For a fixed azimuth and
  a fixed noise the length is a Lipschitz function of the cosine that covers the interval, by the intermediate value theorem.
* `doeblin`: a Doeblin condition for all kernels that commute with rotations and stay close to trajectories with the properties `Shoot`. The constants
  depend on the length `S`, the Lipschitz constant and the ball only.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal

namespace RTS.BiasDoeblin

open Sampler Existence LargeSquare RadialLaw ProductStart BiasIso BiasEqui BiasMinor BiasKernel BiasShoot

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

section oned

/-- A Lipschitz function that covers an interval. -/
theorem lip_cover {φ : ℝ → ℝ} (mφ : Measurable φ) {t₀ α β : ℝ} (t0 : 0 ≤ t₀) {K : ℝ≥0} (hl : LipschitzOnWith K φ (Icc (-t₀) t₀)) (h1 : φ (-t₀) ≤ α)
    (h2 : β ≤ φ t₀) {H : ℝ → ℝ≥0∞} (hH : Measurable H) : ∫⁻ r in Icc α β, H r ≤ K * ∫⁻ t in Icc (-t₀) t₀, H (φ t) := by
  have key : volume.restrict (Icc α β) ≤ (K : ℝ≥0∞) • (volume.restrict (Icc (-t₀) t₀)).map φ := by
    refine Measure.le_iff.mpr fun A hA => ?_
    rw [Measure.restrict_apply hA, Measure.smul_apply, smul_eq_mul, Measure.map_apply mφ hA, Measure.restrict_apply (mφ hA)]
    have sub : A ∩ Icc α β ⊆ φ '' (φ ⁻¹' A ∩ Icc (-t₀) t₀) := by
      rintro r ⟨rA, r1, r2⟩
      obtain ⟨t, ht, e⟩ := intermediate_value_Icc (by linarith) hl.continuousOn ⟨h1.trans r1, r2.trans h2⟩
      exact ⟨t, ⟨by rw [mem_preimage, e]; exact rA, ht⟩, e⟩
    have := (hl.mono (inter_subset_right (s := φ ⁻¹' A))).hausdorffMeasure_image_le (d := 1) zero_le_one
    rw [hausdorffMeasure_real, ENNReal.rpow_one] at this
    exact (measure_mono sub).trans this
  calc ∫⁻ r in Icc α β, H r ≤ ∫⁻ r, H r ∂((K : ℝ≥0∞) • (volume.restrict (Icc (-t₀) t₀)).map φ) := lintegral_mono' key le_rfl
    _ = _ := by rw [lintegral_smul_measure, lintegral_map hH mφ, smul_eq_mul]

/-- The law of the cosine dominates the uniform law on `[-t₀, t₀]`. -/
theorem cos_low {D : ℕ} (hD : 2 ≤ D) {t₀ : ℝ} (t0 : 0 ≤ t₀) (t1 : t₀ < 1) : ∃ c : ℝ, 0 < c ∧ ∀ f : ℝ → ℝ≥0∞, Measurable f →
    ENNReal.ofReal c * ∫⁻ t in Icc (-t₀) t₀, f t ≤ ∫⁻ t, f t ∂cosLaw D := by
  obtain ⟨a0, a1⟩ := weight_mass hD
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 1 - t₀ ^ 2 := ⟨_, rfl⟩
  have q0 : 0 < q := by rw [hq]; nlinarith
  have q1 : q ≤ 1 := by rw [hq]; linarith [sq_nonneg t₀]
  obtain ⟨M, hM⟩ : ∃ M, M = (weight D univ).toReal := ⟨_, rfl⟩
  have M0 : 0 < M := by rw [hM]; exact ENNReal.toReal_pos a0 a1
  have eM : weight D univ = ENNReal.ofReal M := by rw [hM, ENNReal.ofReal_toReal a1]
  have k0 : 0 < q ^ |((D : ℝ) - 3) / 2| := rpow_pos_of_pos q0 _
  refine ⟨M⁻¹ * q ^ |((D : ℝ) - 3) / 2|, by positivity, fun f hf => ?_⟩
  have low : ∀ t ∈ Icc (-t₀) t₀, q ^ |((D : ℝ) - 3) / 2| ≤ (1 - t ^ 2) ^ (((D : ℝ) - 3) / 2) := fun t ht => by
    have t2 : t ^ 2 ≤ t₀ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ht) 2
    have b1 : q ≤ 1 - t ^ 2 := by rw [hq]; linarith
    have b2 : 1 - t ^ 2 ≤ 1 := by linarith [sq_nonneg t]
    rcases le_total 0 (((D : ℝ) - 3) / 2) with hp | hp
    · rw [abs_of_nonneg hp]; exact rpow_le_rpow q0.le b1 hp
    · exact (rpow_le_one q0.le q1 (abs_nonneg _)).trans (one_le_rpow_of_pos_of_le_one_of_nonpos (by linarith) b2 hp)
  rw [cosLaw, lintegral_smul_measure, smul_eq_mul, lintegral_weight D hf, eM, ← ENNReal.ofReal_inv_of_pos M0, ENNReal.ofReal_mul (by positivity), mul_assoc]
  refine mul_le_mul' le_rfl ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc ∫⁻ t in Icc (-t₀) t₀, ENNReal.ofReal (q ^ |((D : ℝ) - 3) / 2|) * f t
      ≤ ∫⁻ t in Icc (-t₀) t₀, f t * ENNReal.ofReal ((1 - t ^ 2) ^ (((D : ℝ) - 3) / 2)) := setLIntegral_mono' measurableSet_Icc fun t ht => by
        rw [mul_comm]; exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (low t ht))
    _ ≤ _ := lintegral_mono_set (show Icc (-t₀) t₀ ⊆ Ioo (-1 : ℝ) 1 from fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)

theorem swap3 {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] {α : Measure A} {β : Measure B} {γ : Measure C} [SFinite α] [SFinite β]
    [SFinite γ] {g : A → B → C → ℝ≥0∞} (hg : Measurable fun p : A × B × C => g p.1 p.2.1 p.2.2) :
    ∫⁻ c, ∫⁻ b, ∫⁻ a, g a b c ∂α ∂β ∂γ = ∫⁻ a, ∫⁻ c, ∫⁻ b, g a b c ∂β ∂γ ∂α := by
  have h1 : ∀ c, ∫⁻ b, ∫⁻ a, g a b c ∂α ∂β = ∫⁻ a, ∫⁻ b, g a b c ∂β ∂α := fun c => by
    have : Measurable fun p : B × A => g p.2 p.1 c := hg.comp (f := fun p : B × A => (p.2, p.1, c)) (by fun_prop)
    exact lintegral_lintegral_swap (f := fun b a => g a b c) this.aemeasurable
  simp only [h1]
  have h2 : Measurable fun p : (C × A) × B => g p.1.2 p.2 p.1.1 := hg.comp (f := fun p : (C × A) × B => (p.1.2, p.2, p.1.1)) (by fun_prop)
  have h3 : Measurable fun p : C × A => ∫⁻ b, g p.2 b p.1 ∂β := h2.lintegral_prod_right'
  exact lintegral_lintegral_swap (f := fun c a => ∫⁻ b, g a b c ∂β) h3.aemeasurable

end oned

section curve

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem dir_coe (e u : Dir E) : dir e (u : E) = u := by
  have : (u : E) ≠ 0 := by intro h; have := norm_dir u; rw [h, norm_zero] at this; exact zero_ne_one this
  exact Subtype.ext (by rw [dir_of e this, norm_dir, inv_one, one_smul])

/-- The direction with cosine `t` and azimuth `w`. -/
noncomputable def cw (e : Dir E) (w : Dir (hyp (e : E))) (t : ℝ) : Dir E := dir e (t • (e : E) + √(1 - t ^ 2) • ((w : hyp (e : E)) : E))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem cw_coe (e : Dir E) (w : Dir (hyp (e : E))) {t : ℝ} (ht : t ^ 2 ≤ 1) :
    ((cw e w t : Dir E) : E) = t • (e : E) + √(1 - t ^ 2) • ((w : hyp (e : E)) : E) := by
  have nw : ‖((w : hyp (e : E)) : E)‖ = 1 := norm_dir w
  have n : ‖t • (e : E) + √(1 - t ^ 2) • ((w : hyp (e : E)) : E)‖ ^ 2 = 1 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, norm_dir, nw, inner_smul_right, real_inner_smul_left, inner_hyp, mul_one, mul_one, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs, Real.sq_sqrt (by linarith)]
    ring
  have n1 : ‖t • (e : E) + √(1 - t ^ 2) • ((w : hyp (e : E)) : E)‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp n
  unfold cw
  rw [dir_of e (norm_pos_iff.mp (by rw [n1]; exact one_pos)), n1, inv_one, one_smul]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The distance of the curve from its ends. -/
theorem cw_end (e : Dir E) (w : Dir (hyp (e : E))) {t : ℝ} (t0 : 0 ≤ t) (ht : t ≤ 1) :
    ‖((cw e w t : Dir E) : E) - e‖ ^ 2 = 2 - 2 * t ∧ ‖((cw e w (-t) : Dir E) : E) - (-e : Dir E)‖ ^ 2 = 2 - 2 * t := by
  have nw : ‖((w : hyp (e : E)) : E)‖ = 1 := norm_dir w
  have iw : ⟪(e : E), ((w : hyp (e : E)) : E)⟫ = 0 := inner_hyp _ _
  have t2 : t ^ 2 ≤ 1 := by nlinarith
  have hc : ((-e : Dir E) : E) = -(e : E) := rfl
  have ee : ⟪(e : E), (e : E)⟫ = 1 := by rw [real_inner_self_eq_norm_sq, norm_dir, one_pow]
  constructor
  · rw [norm_sub_sq_real, norm_dir, norm_dir, cw_coe e w t2, inner_add_left, real_inner_smul_left, real_inner_smul_left, ee, real_inner_comm, iw]; ring
  · rw [norm_sub_sq_real, norm_dir, norm_dir, cw_coe e w (by rw [neg_sq]; exact t2), hc, inner_neg_right, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, ee, real_inner_comm, iw]; ring

theorem sqrt_lip {t₀ : ℝ} (t0 : 0 ≤ t₀) (t1 : t₀ < 1) {t s : ℝ} (ht : t ∈ Icc (-t₀) t₀) (hs : s ∈ Icc (-t₀) t₀) :
    |√(1 - t ^ 2) - √(1 - s ^ 2)| ≤ (√(1 - t₀ ^ 2))⁻¹ * |t - s| := by
  have b : ∀ r ∈ Icc (-t₀) t₀, 1 - t₀ ^ 2 ≤ 1 - r ^ 2 := fun r hr => by
    have : r ^ 2 ≤ t₀ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hr) 2
    linarith
  have q0 : 0 < 1 - t₀ ^ 2 := by nlinarith
  obtain ⟨c, hc⟩ : ∃ c, c = √(1 - t₀ ^ 2) := ⟨_, rfl⟩
  have c0 : 0 < c := by rw [hc]; exact Real.sqrt_pos.mpr q0
  have a1 : c ≤ √(1 - t ^ 2) := by rw [hc]; exact Real.sqrt_le_sqrt (b t ht)
  have a2 : c ≤ √(1 - s ^ 2) := by rw [hc]; exact Real.sqrt_le_sqrt (b s hs)
  have s1 := Real.sq_sqrt (show 0 ≤ 1 - t ^ 2 by linarith [b t ht])
  have s2 := Real.sq_sqrt (show 0 ≤ 1 - s ^ 2 by linarith [b s hs])
  have e : (√(1 - t ^ 2) - √(1 - s ^ 2)) * (√(1 - t ^ 2) + √(1 - s ^ 2)) = (s + t) * (s - t) := by nlinarith
  have e2 := congrArg abs e
  rw [abs_mul, abs_mul, abs_of_pos (show 0 < √(1 - t ^ 2) + √(1 - s ^ 2) by linarith), abs_sub_comm s t] at e2
  have st : |s + t| ≤ 2 := abs_le.mpr ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
  rw [← hc, inv_mul_eq_div, le_div_iff₀ c0]
  have h3 : |√(1 - t ^ 2) - √(1 - s ^ 2)| * (2 * c) ≤ 2 * |t - s| := by
    calc |√(1 - t ^ 2) - √(1 - s ^ 2)| * (2 * c) ≤ |√(1 - t ^ 2) - √(1 - s ^ 2)| * (√(1 - t ^ 2) + √(1 - s ^ 2)) := by gcongr; linarith
      _ = |s + t| * |t - s| := e2
      _ ≤ 2 * |t - s| := by gcongr
  linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem cw_lip (e : Dir E) (w : Dir (hyp (e : E))) {t₀ : ℝ} (t0 : 0 ≤ t₀) (t1 : t₀ < 1) {t s : ℝ} (ht : t ∈ Icc (-t₀) t₀) (hs : s ∈ Icc (-t₀) t₀) :
    ‖((cw e w t : Dir E) : E) - cw e w s‖ ≤ (1 + (√(1 - t₀ ^ 2))⁻¹) * |t - s| := by
  have nw : ‖((w : hyp (e : E)) : E)‖ = 1 := norm_dir w
  have b : ∀ r ∈ Icc (-t₀) t₀, r ^ 2 ≤ 1 := fun r hr => by
    have : r ^ 2 ≤ t₀ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hr) 2
    nlinarith
  rw [cw_coe e w (b t ht), cw_coe e w (b s hs)]
  have e1 : t • (e : E) + √(1 - t ^ 2) • ((w : hyp (e : E)) : E) - (s • (e : E) + √(1 - s ^ 2) • ((w : hyp (e : E)) : E)) =
      (t - s) • (e : E) + (√(1 - t ^ 2) - √(1 - s ^ 2)) • ((w : hyp (e : E)) : E) := by module
  rw [e1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_dir, nw, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, add_mul, one_mul]
  exact add_le_add le_rfl (sqrt_lip t0 t1 ht hs)

theorem meas_cw (e : Dir E) : Measurable fun p : Dir (hyp (e : E)) × ℝ => cw e p.1 p.2 := (dir_meas e).comp (by fun_prop)

end curve

section rad

variable {Ω : Type u} [MeasurableSpace Ω] {X : E → Dir E × Ω → E} {Y : E → Dir E → E} {Q : Measure Ω} [IsProbabilityMeasure Q] {S Λ B ϵ : ℝ}

/-- One step in the coordinates azimuth, noise and cosine. -/
theorem coords [Nontrivial E] (hD : 2 ≤ Module.finrank ℝ E) (h : Near X Y Q ϵ Λ B) {H : ℝ → ℝ≥0∞} (hH : Measurable H) (x : E) (e : Dir E) :
    ∫⁻ y, H ‖y‖ ∂kr X Q x = ∫⁻ w, ∫⁻ ω, ∫⁻ t, H ‖X x (cw e w t, ω)‖ ∂cosLaw (Module.finrank ℝ E) ∂Q ∂unif (hyp (e : E)) := by
  haveI := cosLaw_prob hD
  haveI := (nontrivial_hyp hD (norm_dir e)).2
  have mX : Measurable fun q : Dir E × Ω => X x q := h.meas.comp measurable_prodMk_left
  have mHX : Measurable fun q : Dir E × Ω => H ‖X x q‖ := hH.comp mX.norm
  have mHn : Measurable fun y : E => H ‖y‖ := hH.comp measurable_norm
  have mg : Measurable fun p : Dir (hyp (e : E)) × ℝ × Ω => H ‖X x (cw e p.1 p.2.1, p.2.2)‖ := by
    have : Measurable fun p : Dir (hyp (e : E)) × ℝ × Ω => (cw e p.1 p.2.1, p.2.2) :=
      ((meas_cw e).comp (f := fun p : Dir (hyp (e : E)) × ℝ × Ω => (p.1, p.2.1)) (by fun_prop)).prodMk (by fun_prop)
    exact mHX.comp this
  rw [kr, lintegral_ker h.meas mHn, lintegral_prod_symm' _ mHX, ← swap3 (g := fun w t ω => H ‖X x (cw e w t, ω)‖) mg]
  refine lintegral_congr fun ω => ?_
  have mF : Measurable fun y : E => H ‖X x (dir e y, ω)‖ := mHX.comp ((dir_meas e).prodMk measurable_const)
  have := pol_unif hD (norm_dir e) mF 1 (k := fun _ => 1) measurable_const
  simp only [one_smul, mul_one, dir_coe] at this
  rw [this]
  unfold pol cw
  simp only [one_smul]

/-- The law of the length after one step from a shell inside the ball of radius `S`. -/
theorem rad [Nontrivial E] (hD : 2 ≤ Module.finrank ℝ E) {S Λ B a : ℝ} (S0 : 0 < S) (L1 : 1 ≤ Λ) (a0 : 0 < a) (hB : S ≤ B) :
    ∃ κ ε : ℝ, 0 < κ ∧ 0 < ε ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q] {X : E → Dir E × Ω → E}
      {Y : E → Dir E → E} {ϵ : ℝ}, Shoot Y S Λ B → Near X Y Q ϵ Λ B → ϵ ≤ κ →
      Rad (kr X Q) a S (Icc (S - a / 2) (S + a / 2)) (ENNReal.ofReal ε) := by
  have L0 : 0 < Λ := by linarith
  obtain ⟨η, hη⟩ : ∃ η, η = min (a / (4 * Λ)) 1 := ⟨_, rfl⟩
  have η0 : 0 < η := by rw [hη]; exact lt_min (by positivity) one_pos
  have η1 : η ≤ 1 := by rw [hη]; exact min_le_right _ _
  have ηa : Λ * η ≤ a / 4 := by
    have : η ≤ a / (4 * Λ) := by rw [hη]; exact min_le_left _ _
    calc Λ * η ≤ Λ * (a / (4 * Λ)) := by gcongr
      _ = a / 4 := by field_simp
  obtain ⟨t₀, ht⟩ : ∃ t₀, t₀ = 1 - η ^ 2 / 2 := ⟨_, rfl⟩
  have t0 : 0 ≤ t₀ := by rw [ht]; nlinarith
  have t1 : t₀ < 1 := by rw [ht]; have : 0 < η ^ 2 := by positivity
                         linarith
  obtain ⟨c, c0, hc⟩ := cos_low hD t0 t1
  obtain ⟨K, hK⟩ : ∃ K, K = Λ * (1 + (√(1 - t₀ ^ 2))⁻¹) := ⟨_, rfl⟩
  have K0 : 0 < K := by rw [hK]; positivity
  refine ⟨a / 4, c / K / 2, by positivity, by positivity, ?_⟩
  intro Ω _ Q _ X Y ϵ hY h hϵ x x1 x2 H hH
  obtain ⟨e, he⟩ := direction x
  obtain ⟨e1, e2⟩ := hY.ends he
  have xB : ‖x‖ ≤ B := x2.trans hB
  haveI := (nontrivial_hyp hD (norm_dir e)).2
  haveI := cosLaw_prob hD
  have mX : Measurable fun q : Dir E × Ω => X x q := h.meas.comp measurable_prodMk_left
  have mHX : Measurable fun q : Dir E × Ω => H ‖X x q‖ := hH.comp mX.norm
  rw [coords hD h hH x e]
  obtain ⟨m, hm⟩ : ∃ m, m = ENNReal.ofReal (c / K) * ∫⁻ r in Icc (S - a / 2) (S + a / 2), H r := ⟨_, rfl⟩
  have em : ENNReal.ofReal (c / K / 2) * ∫⁻ r in Icc (S - a / 2) (S + a / 2), H r = m * ENNReal.ofReal (1 / 2) := by
    rw [hm, show c / K / 2 = c / K * (1 / 2) by ring, ENNReal.ofReal_mul (by positivity)]; ring
  rw [em]
  have low : ∀ w : Dir (hyp (e : E)), m * ENNReal.ofReal (1 / 2) ≤ ∫⁻ ω, ∫⁻ t, H ‖X x (cw e w t, ω)‖ ∂cosLaw (Module.finrank ℝ E) ∂Q := fun w => by
    obtain ⟨G, hG, lG⟩ := h.good
    have mcw : Measurable fun t => cw e w t := (meas_cw e).comp (f := fun t : ℝ => (w, t)) (by fun_prop)
    have mI : Measurable fun ω => ∫⁻ t, H ‖X x (cw e w t, ω)‖ ∂cosLaw (Module.finrank ℝ E) := by
      have : Measurable fun p : Ω × ℝ => H ‖X x (cw e w p.2, p.1)‖ := mHX.comp ((mcw.comp measurable_snd).prodMk measurable_fst)
      exact this.lintegral_prod_right'
    obtain ⟨A1, hA1⟩ : ∃ A1 : Set Ω, A1 = {ω | ϵ < ‖X x (cw e w t₀, ω) - Y x (cw e w t₀)‖} := ⟨_, rfl⟩
    obtain ⟨A2, hA2⟩ : ∃ A2 : Set Ω, A2 = {ω | ϵ < ‖X x (cw e w (-t₀), ω) - Y x (cw e w (-t₀))‖} := ⟨_, rfl⟩
    have good : ∀ ω, ω ∈ G → ω ∉ A1 → ω ∉ A2 → m ≤ ∫⁻ t, H ‖X x (cw e w t, ω)‖ ∂cosLaw (Module.finrank ℝ E) := fun ω h1 h2 h3 => by
      rw [hA1, mem_setOf_eq, not_lt] at h2
      rw [hA2, mem_setOf_eq, not_lt] at h3
      obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℝ, φ = fun t => ‖X x (cw e w t, ω)‖ := ⟨_, rfl⟩
      have φe : ∀ t, ‖X x (cw e w t, ω)‖ = φ t := fun t => by rw [hφ]
      have mφ : Measurable φ := by rw [hφ]; exact (mX.comp (mcw.prodMk measurable_const)).norm
      have lφ : LipschitzOnWith (Real.toNNReal K) φ (Icc (-t₀) t₀) := LipschitzOnWith.of_dist_le_mul fun t ht s hs => by
        rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal K K0.le, ← φe, ← φe]
        calc |‖X x (cw e w t, ω)‖ - ‖X x (cw e w s, ω)‖| ≤ ‖X x (cw e w t, ω) - X x (cw e w s, ω)‖ := abs_norm_sub_norm_le _ _
          _ ≤ Λ * ‖((cw e w t : Dir E) : E) - cw e w s‖ := lG ω h1 x _ _ xB
          _ ≤ Λ * ((1 + (√(1 - t₀ ^ 2))⁻¹) * |t - s|) := by gcongr; exact cw_lip e w t0 t1 ht hs
          _ = K * |t - s| := by rw [hK]; ring
      obtain ⟨d1, d2⟩ := cw_end e w t0 t1.le
      have eη : 2 - 2 * t₀ = η ^ 2 := by rw [ht]; ring
      have d1' : ‖((cw e w t₀ : Dir E) : E) - e‖ = η := (pow_left_inj₀ (norm_nonneg _) η0.le two_ne_zero).mp (d1.trans eη)
      have d2' : ‖((cw e w (-t₀) : Dir E) : E) - (-e : Dir E)‖ = η := (pow_left_inj₀ (norm_nonneg _) η0.le two_ne_zero).mp (d2.trans eη)
      have l1 := hY.lip x x (cw e w t₀) e xB xB
      have l2 := hY.lip x x (cw e w (-t₀)) (-e) xB xB
      rw [sub_self, norm_zero, zero_add, d1'] at l1
      rw [sub_self, norm_zero, zero_add, d2'] at l2
      have g1 : S + a / 2 ≤ φ t₀ := by
        rw [← φe]
        have n1 : ‖Y x e‖ = ‖x‖ + S := by rw [e1, norm_smul, norm_dir, mul_one, Real.norm_of_nonneg (by positivity)]
        have n2 := norm_sub_norm_le (Y x e) (Y x (cw e w t₀))
        have n3 := norm_sub_norm_le (Y x (cw e w t₀)) (X x (cw e w t₀, ω))
        rw [norm_sub_rev] at n2 n3
        linarith
      have g2 : φ (-t₀) ≤ S - a / 2 := by
        rw [← φe]
        have n1 : ‖Y x (-e)‖ = S - ‖x‖ := by rw [e2, norm_smul, norm_dir, mul_one, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (by linarith)]
        have n2 := norm_sub_norm_le (Y x (cw e w (-t₀))) (Y x (-e))
        have n3 := norm_sub_norm_le (X x (cw e w (-t₀), ω)) (Y x (cw e w (-t₀)))
        linarith
      simp only [φe]
      refine le_trans ?_ (hc _ (hH.comp mφ))
      rw [hm]
      have cov := lip_cover mφ t0 lφ g2 g1 hH
      calc ENNReal.ofReal (c / K) * ∫⁻ r in Icc (S - a / 2) (S + a / 2), H r ≤
          ENNReal.ofReal (c / K) * ((Real.toNNReal K : ℝ≥0∞) * ∫⁻ t in Icc (-t₀) t₀, H (φ t)) := mul_le_mul' le_rfl cov
        _ = ENNReal.ofReal c * ∫⁻ t in Icc (-t₀) t₀, H (φ t) := by
            rw [← mul_assoc]
            congr 1
            change ENNReal.ofReal (c / K) * ENNReal.ofReal K = _
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp
    have pr : ENNReal.ofReal (1 / 2) ≤ Q {ω | m ≤ ∫⁻ t, H ‖X x (cw e w t, ω)‖ ∂cosLaw (Module.finrank ℝ E)} := by
      have cv : (univ : Set Ω) ⊆ {ω | m ≤ ∫⁻ t, H ‖X x (cw e w t, ω)‖ ∂cosLaw (Module.finrank ℝ E)} ∪ (Gᶜ ∪ (A1 ∪ A2)) := fun ω _ => by
        by_cases h1 : ω ∈ G
        · by_cases h2 : ω ∈ A1
          · exact Or.inr (Or.inr (Or.inl h2))
          · by_cases h3 : ω ∈ A2
            · exact Or.inr (Or.inr (Or.inr h3))
            · exact Or.inl (good ω h1 h2 h3)
        · exact Or.inr (Or.inl h1)
      have b1 : Q A1 ≤ ENNReal.ofReal (1 / 8) := by rw [hA1]; exact h.close x _ xB
      have b2 : Q A2 ≤ ENNReal.ofReal (1 / 8) := by rw [hA2]; exact h.close x _ xB
      have b3 : Q (Gᶜ ∪ (A1 ∪ A2)) ≤ ENNReal.ofReal (1 / 2) := by
        refine (measure_union_le _ _).trans ((add_le_add hG ((measure_union_le _ _).trans (add_le_add b1 b2))).trans ?_)
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (by norm_num)
      have b4 : (1 : ℝ≥0∞) ≤ Q {ω | m ≤ ∫⁻ t, H ‖X x (cw e w t, ω)‖ ∂cosLaw (Module.finrank ℝ E)} + ENNReal.ofReal (1 / 2) := by
        rw [← measure_univ (μ := Q)]
        exact (measure_mono cv).trans ((measure_union_le _ _).trans (add_le_add le_rfl b3))
      have : (1 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
      rw [this] at b4
      exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp b4
    calc m * ENNReal.ofReal (1 / 2) ≤ m * Q {ω | m ≤ ∫⁻ t, H ‖X x (cw e w t, ω)‖ ∂cosLaw (Module.finrank ℝ E)} := mul_le_mul' le_rfl pr
      _ ≤ _ := mul_meas_ge_le_lintegral₀ mI.aemeasurable m
  calc m * ENNReal.ofReal (1 / 2) = ∫⁻ _ : Dir (hyp (e : E)), m * ENNReal.ofReal (1 / 2) ∂unif (hyp (e : E)) := by
        rw [lintegral_const, measure_univ, mul_one]
    _ ≤ _ := lintegral_mono low

end rad

section chain

variable {T : Kernel E E} [IsMarkovKernel T]

/-- One more step. -/
theorem step_low {A B C : Set E} {q P : ℝ≥0∞} {n : ℕ} (mB : MeasurableSet B) (mC : MeasurableSet C) (h1 : ∀ x ∈ A, q ≤ (T ^ n) x B)
    (h2 : ∀ y ∈ B, P ≤ T y C) : ∀ x ∈ A, q * P ≤ (T ^ (n + 1)) x C := fun x hx => by
  rw [BiasHarris.pow_apply', Measure.bind_apply mC T.measurable.aemeasurable]
  calc q * P ≤ (T ^ n) x B * P := mul_le_mul' (h1 x hx) le_rfl
    _ = ∫⁻ _ in B, P ∂(T ^ n) x := by rw [setLIntegral_const, mul_comm]
    _ ≤ ∫⁻ y in B, T y C ∂(T ^ n) x := setLIntegral_mono' mB fun y hy => h2 y hy
    _ ≤ _ := setLIntegral_le_lintegral _ _

/-- A chain of steps. -/
theorem chain {P : ℝ≥0∞} {A : ℕ → Set E} (mA : ∀ k, MeasurableSet (A k)) (h : ∀ k, ∀ x ∈ A k, P ≤ T x (A (k + 1))) (n : ℕ) :
    ∀ x ∈ A 0, P ^ n ≤ (T ^ n) x (A n) := by
  induction n with
  | zero =>
    intro x hx
    rw [pow_zero, pow_zero]
    change 1 ≤ (Kernel.id x) (A 0)
    rw [Kernel.id_apply, Measure.dirac_apply' _ (mA 0), indicator_of_mem hx]; rfl
  | succ n ih => intro x hx; rw [pow_succ]; exact step_low (mA n) (mA (n + 1)) ih (h n) x hx

end chain

/-- From every point of a ball the kernel reaches the shell `S/4 ≤ |x| ≤ 3S/4` in a fixed number of steps. -/
theorem to_shell [Nontrivial E] (hD : 2 ≤ Module.finrank ℝ E) {S Λ B R : ℝ} (S0 : 0 < S) (L1 : 1 ≤ Λ) (R0 : 0 ≤ R) (hB : R + 5 * S ≤ B) :
    ∃ n : ℕ, ∀ {Ω : Type u} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q] {X : E → Dir E × Ω → E}
      {Y : E → Dir E → E} {ϵ δ p : ℝ}, Shoot Y S Λ B → Near X Y Q ϵ Λ B → 0 ≤ p →
      (∀ u₀ : Dir E, ENNReal.ofReal p ≤ unif E {u : Dir E | ‖(u : E) - u₀‖ ≤ δ}) → Λ * δ + ϵ ≤ S / 4 → ∀ x : E, ‖x‖ ≤ R →
      ENNReal.ofReal (p * (7 / 8)) ^ n * ENNReal.ofReal (p * (7 / 8)) * ENNReal.ofReal (p * (7 / 8)) ≤
        (kr X Q ^ (n + 1 + 1)) x {y | S / 4 ≤ ‖y‖ ∧ ‖y‖ ≤ 3 * S / 4} := by
  obtain ⟨n, hn⟩ := exists_nat_ge (4 * R / S)
  refine ⟨n, ?_⟩
  intro Ω _ Q _ X Y ϵ δ p hY h p0 hp hκ x hx
  haveI := markov_kr h
  have L0 : 0 ≤ Λ := by linarith
  have mS : ∀ a b : ℝ, MeasurableSet {y : E | a ≤ ‖y‖ ∧ ‖y‖ ≤ b} := fun a b =>
    (measurableSet_le measurable_const measurable_norm).inter (measurableSet_le measurable_norm measurable_const)
  obtain ⟨A, hA⟩ : ∃ A : ℕ → Set E, A = fun k : ℕ => {y : E | ‖y‖ ≤ max (5 * S / 4) (R - (k : ℝ) * (S / 4))} := ⟨_, rfl⟩
  have mA : ∀ k, MeasurableSet (A k) := fun k => by rw [hA]; exact measurableSet_le measurable_norm measurable_const
  have st : ∀ k, ∀ y ∈ A k, ENNReal.ofReal (p * (7 / 8)) ≤ kr X Q y (A (k + 1)) := fun k y hy => by
    rw [hA] at hy ⊢
    have hy1 : ‖y‖ ≤ max (5 * S / 4) (R - k * (S / 4)) := hy
    have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have yB : ‖y‖ ≤ B := by
      refine hy1.trans (max_le (by linarith) ?_)
      have : 0 ≤ (k : ℝ) * (S / 4) := by positivity
      linarith
    have ny := norm_nonneg y
    rcases le_total ‖y‖ S with hs | hs
    · refine (reach hD hY h S0 L0 p0 hp hκ yB (τ := S) (abs_le.mpr ⟨by linarith, by linarith⟩) (by linarith)).trans (measure_mono fun z hz => ?_)
      have h3 : ‖z‖ ≤ 5 * S / 4 := by linarith [hz.2]
      exact le_max_of_le_left h3
    · refine (reach hD hY h S0 L0 p0 hp hκ yB (τ := ‖y‖ - S / 2) (abs_le.mpr ⟨by linarith, by linarith⟩) (by linarith)).trans (measure_mono fun z hz => ?_)
      have h3 : ‖z‖ ≤ ‖y‖ - S / 4 := by linarith [hz.2]
      change ‖z‖ ≤ max (5 * S / 4) (R - ((k + 1 : ℕ) : ℝ) * (S / 4))
      push_cast
      rcases max_choice (5 * S / 4) (R - k * (S / 4)) with hm | hm
      · rw [hm] at hy1; exact le_max_of_le_left (by linarith)
      · rw [hm] at hy1; exact le_max_of_le_right (by linarith)
  have c0 := chain mA st n
  have A0 : ∀ y : E, ‖y‖ ≤ R → y ∈ A 0 := fun y hy => by
    rw [hA]
    change ‖y‖ ≤ max (5 * S / 4) (R - ((0 : ℕ) : ℝ) * (S / 4))
    rw [Nat.cast_zero, zero_mul, sub_zero]
    exact le_max_of_le_right hy
  have An : A n ⊆ {y | ‖y‖ ≤ 5 * S / 4} := fun y hy => by
    rw [hA] at hy
    have h1 : ‖y‖ ≤ max (5 * S / 4) (R - n * (S / 4)) := hy
    refine h1.trans (max_le le_rfl ?_)
    have : 4 * R ≤ n * S := by rwa [div_le_iff₀ S0] at hn
    linarith
  have c1 := step_low (T := kr X Q) (P := ENNReal.ofReal (p * (7 / 8))) (mA n) (mS (3 * S / 4) (5 * S / 4)) c0 fun y hy => by
    have ny := norm_nonneg y
    have y1 : ‖y‖ ≤ 5 * S / 4 := An hy
    refine (reach hD hY h S0 L0 p0 hp hκ (show ‖y‖ ≤ B by linarith) (τ := S) (abs_le.mpr ⟨by linarith, by linarith⟩) (by linarith)).trans
      (measure_mono fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩)
  have c2 := step_low (T := kr X Q) (P := ENNReal.ofReal (p * (7 / 8))) (mS (3 * S / 4) (5 * S / 4)) (mS (S / 4) (3 * S / 4)) c1 fun y hy => by
    have y1 : 3 * S / 4 ≤ ‖y‖ := hy.1
    have y2 : ‖y‖ ≤ 5 * S / 4 := hy.2
    refine (reach hD hY h S0 L0 p0 hp hκ (show ‖y‖ ≤ B by linarith) (τ := S / 2) (abs_le.mpr ⟨by linarith, by linarith⟩) (by linarith)).trans
      (measure_mono fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩)
  exact c2 x (A0 x hx)

/-- A Doeblin condition for all kernels that commute with rotations and stay close to trajectories with the properties `Shoot`. -/
theorem doeblin (hD : 3 ≤ Module.finrank ℝ E) {S Λ B R : ℝ} (S0 : 0 < S) (L1 : 1 ≤ Λ) (R0 : 0 ≤ R) (hB : R + 5 * S ≤ B) :
    ∃ ϵ : ℝ, 0 < ϵ ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∃ η : Measure E, η univ ≠ 0 ∧ η univ ≠ ⊤ ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q] {X : E → Dir E × Ω → E} {Y : E → Dir E → E},
        Shoot Y S Λ B → Near X Y Q ϵ Λ B → Equi (kr X Q) → ∀ x : E, ‖x‖ ≤ R → η ≤ (kr X Q ^ n₀) x := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hD2 : 2 ≤ Module.finrank ℝ E := by omega
  have L0 : 0 < Λ := by linarith
  have B2 : 2 * S ≤ B := by linarith
  obtain ⟨c, c0, ct, hc⟩ := one_dim (n := Module.finrank ℝ E - 1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ Module.finrank ℝ E)] at hc
  obtain ⟨n, reachn⟩ := to_shell (E := E) hD2 S0 L1 R0 hB
  obtain ⟨a₁, b₁, κ₁, a1, b1, k1, A1⟩ := ang (E := E) hD2 S0 L1 B2 (a := S / 4) (b := 3 * S / 4) (by positivity) (by linarith)
  obtain ⟨a₂, b₂, κ₂, a2, b2, k2, A2⟩ := ang (E := E) hD2 S0 L1 B2 a1 b1
  obtain ⟨a₃, b₃, κ₃, a3, b3, k3, A3⟩ := ang (E := E) hD2 S0 L1 B2 a2 b2
  obtain ⟨a₄, b₄, κ₄, a4, b4, k4, A4⟩ := ang (E := E) hD2 S0 L1 B2 a3 b3
  obtain ⟨κ₅, ε, k5, ε0, A5⟩ := rad (E := E) (B := B) (Λ := Λ) hD2 S0 L1 a4 (by linarith)
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = min (S / 4) (min κ₁ (min κ₂ (min κ₃ (min κ₄ κ₅)))) := ⟨_, rfl⟩
  have κ0 : 0 < κ := by rw [hκ]; exact lt_min (by positivity) (lt_min k1 (lt_min k2 (lt_min k3 (lt_min k4 k5))))
  have h0 : κ ≤ S / 4 := by rw [hκ]; exact min_le_left _ _
  have r0 : κ ≤ min κ₁ (min κ₂ (min κ₃ (min κ₄ κ₅))) := by rw [hκ]; exact min_le_right _ _
  have h1 : κ ≤ κ₁ := r0.trans (min_le_left _ _)
  have r1 := r0.trans (min_le_right _ _)
  have h2 : κ ≤ κ₂ := r1.trans (min_le_left _ _)
  have r2 := r1.trans (min_le_right _ _)
  have h3 : κ ≤ κ₃ := r2.trans (min_le_left _ _)
  have r3 := r2.trans (min_le_right _ _)
  have h4 : κ ≤ κ₄ := r3.trans (min_le_left _ _)
  have h5 : κ ≤ κ₅ := r3.trans (min_le_right _ _)
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = κ / (2 * Λ) := ⟨_, rfl⟩
  have δ0 : 0 < δ := by rw [hδ]; positivity
  obtain ⟨p, p0, hp⟩ := cap (E := E) δ0
  have tot : Λ * δ + κ / 2 = κ := by rw [hδ]; field_simp; ring
  obtain ⟨P, hP⟩ : ∃ P, P = ENNReal.ofReal (p * (7 / 8)) := ⟨_, rfl⟩
  have P0 : P ≠ 0 := by rw [hP]; exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have Pt : P ≠ ⊤ := by rw [hP]; exact ENNReal.ofReal_ne_top
  have ε0' : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.mpr ε0).ne'
  have t0 : ENNReal.ofReal (1 / 10) ≠ 0 := (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  obtain ⟨I, hI⟩ : ∃ I : Set ℝ, I = Icc (S - a₄ / 2) (S + a₄ / 2) := ⟨_, rfl⟩
  have sh : shell E I univ = ENNReal.ofReal a₄ := by
    have := lint_shell (E := E) I (F := fun _ => 1) measurable_const
    rw [lintegral_one] at this
    rw [this]
    simp only [Fm, lintegral_one, measure_univ]
    rw [Measure.restrict_apply_univ, hI, Real.volume_Icc]; congr 1; ring
  obtain ⟨C, hC⟩ : ∃ C, C = P ^ n * P * P * (c * (P * (P * (c * (ENNReal.ofReal (1 / 10) * (P * (P * ENNReal.ofReal ε))))))) := ⟨_, rfl⟩
  refine ⟨κ / 2, by positivity, 5 + (n + 1 + 1), by omega, C • shell E I, ?_, ?_, ?_⟩
  · rw [Measure.smul_apply, smul_eq_mul, sh, hC]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ P0) P0) P0) (mul_ne_zero c0 (mul_ne_zero P0 (mul_ne_zero P0
      (mul_ne_zero c0 (mul_ne_zero t0 (mul_ne_zero P0 (mul_ne_zero P0 ε0')))))))) (ENNReal.ofReal_pos.mpr a4).ne'
  · rw [Measure.smul_apply, smul_eq_mul, sh, hC]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top Pt) Pt) Pt) (ENNReal.mul_ne_top ct
      (ENNReal.mul_ne_top Pt (ENNReal.mul_ne_top Pt (ENNReal.mul_ne_top ct (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top Pt
      (ENNReal.mul_ne_top Pt ENNReal.ofReal_ne_top)))))))) ENNReal.ofReal_ne_top
  intro Ω _ Q _ X Y hY h hT x hx
  haveI := markov_kr h
  have q0 := reachn hY h p0.le hp (tot.le.trans h0)
  have q1 := A1 hY h p0.le hp (tot.le.trans h1)
  have q2 := A2 hY h p0.le hp (tot.le.trans h2)
  have q3 := A3 hY h p0.le hp (tot.le.trans h3)
  have q4 := A4 hY h p0.le hp (tot.le.trans h4)
  have q5 : Rad (kr X Q) a₄ b₄ I (ENNReal.ofReal ε) := fun y y1 y2 => by
    rw [hI]; exact A5 hY h (by linarith) y y1 (y2.trans b4.le)
  rw [← hP] at q0 q1 q2 q3 q4
  have fin := minor (T := kr X Q) (n := n + 1 + 1) (R := R) q0
    (fun y y1 y2 => minor5 hD hT ct hc (show 0 < S / 4 by positivity) a1 a2 a3 a4 q1 q2 q3 q4 q5 y1 y2) x hx
  rw [hC, mul_smul]
  exact fin

end RTS.BiasDoeblin
