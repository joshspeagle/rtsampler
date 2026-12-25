import RTS.LargeData.GaussianRates.ContractingDistance
import RTS.Accuracy.LowFriction.SquaredDistanceMixing

/-!
# The stationary law on a Gaussian target (paper: `prop:gauss-rate`)

`law_exists`: the chain has exactly one stationary law, and its second moments are finite. `stat_moments`: the bounds of the second moments of the chain in
the limit hold for this law. `approach`: from every start with finite second moments the chain approaches the stationary law at the rate `rg`.
-/

open Finset Real MeasureTheory Measure ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.GsrLaw

open DampCov DampLimit NoiseLimit RandomStep RateTransport RateStationary GsrForm GsrPair GsrWeight

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {B : Type*} [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
variable {p : B → ℝ} {K : B → E →L[ℝ] E} {A H J V : E →L[ℝ] E} {n : B → E} {m : E} {h c s q α l : ℝ} {ν : Measure B} [IsProbabilityMeasure ν]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B] in
/-- The refresh vector shifts the velocity. -/
theorem Gm_shift (z : E × E) (b : B) (x : E) : Gm K H n m h c s (z, (b, x)) = Gm K H n m h c s (z, (b, 0)) + (0, s • x) := by
  simp [Gm, stp]

theorem prod_norm (d : E × E) : ‖d‖ ^ 2 ≤ ‖d.1‖ ^ 2 + ‖d.2‖ ^ 2 := by
  rw [Prod.norm_def]
  rcases le_total ‖d.1‖ ‖d.2‖ with a | a
  · rw [max_eq_right a]; linarith [sq_nonneg ‖d.1‖]
  · rw [max_eq_left a]; linarith [sq_nonneg ‖d.2‖]

theorem norm_fin (C : ℝ) : ∫⁻ x : E, ENNReal.ofReal (C * ‖x‖ ^ 2) ∂stdGaussian E < ⊤ :=
  ((MeanStep.norm_moment (E := E)).1.const_mul C).lintegral_lt_top

/-- **The mean of the squared distance to the mode after one step.** -/
theorem drift (D : Dat p K A H J V h c s q α l) (hν : ∀ b, ν.real {b} = p b) {W : E × E → ℝ} {ρ : ℝ} (QW : Qd W) (ρ0 : 0 < ρ) (ρ1 : ρ < 1)
    (con : ∀ (D' : B → E × E) (d : E × E), (∀ b z, lin 0 z (D' b) = lin 0 (T H h c (K b) z) d) → ∑ b, p b * W (D' b) ≤ ρ * W d) (z₀ : E × E) :
    ∃ r C, ρ ≤ r ∧ r < 1 ∧ 0 ≤ C ∧ ∀ z, ∫⁻ w, ENNReal.ofReal (W (w - z₀)) ∂rk (ν.prod (stdGaussian E)) (Gm K H n m h c s) z ≤
      ENNReal.ofReal (r * W (z - z₀) + C) := by
  have p0 := D.st.p0
  have mG := Gm_meas (K := K) (H := H) (n := n) (m := m) (h := h) (c := c) (s := s)
  obtain ⟨M, M0, hM⟩ := QW.big
  obtain ⟨t, ht⟩ : ∃ t, t = (1 - ρ) / (2 * ρ) := ⟨_, rfl⟩
  have t0 : 0 < t := by rw [ht]; exact div_pos (by linarith) (by linarith)
  have tr : (1 + t) * ρ = (1 + ρ) / 2 := by rw [ht]; field_simp; ring
  -- the step from the mode
  let a : B → E × E := fun b => Gm K H n m h c s (z₀, (b, 0)) - z₀
  let R : B → E → ℝ := fun b x => 2 * W (a b) + 2 * (M * s ^ 2 * ‖x‖ ^ 2)
  have R0 : ∀ b x, 0 ≤ R b x := fun b x => by have := QW.g0 (a b); positivity
  have hR : ∀ b x, W (Gm K H n m h c s (z₀, (b, x)) - z₀) ≤ R b x := fun b x => by
    have e : Gm K H n m h c s (z₀, (b, x)) - z₀ = a b + (0, s • x) := by rw [Gm_shift]; simp only [a]; abel
    rw [e]
    have k1 := QW.am 1 one_pos (a b) (0, s • x)
    have k2 := hM (0, s • x)
    simp only [norm_zero, norm_smul, norm_eq_abs, mul_pow, sq_abs] at k2
    simp only [R]
    norm_num at k1 k2 ⊢
    nlinarith
  have fin : ∀ b, ∫⁻ x, ENNReal.ofReal ((1 + t⁻¹) * R b x) ∂stdGaussian E ≠ ⊤ := fun b => by
    have e : ∀ x : E, (1 + t⁻¹) * R b x = (1 + t⁻¹) * (2 * W (a b)) + (1 + t⁻¹) * (2 * (M * s ^ 2)) * ‖x‖ ^ 2 := fun x => by
      simp only [R]; ring
    simp only [e]
    refine ne_top_of_le_ne_top ?_ (lintegral_mono fun x => ENNReal.ofReal_add_le)
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, (norm_fin _).ne⟩
  obtain ⟨C, hC⟩ : ∃ C, C = ∑ b, ν {b} * ∫⁻ x, ENNReal.ofReal ((1 + t⁻¹) * R b x) ∂stdGaussian E := ⟨_, rfl⟩
  have Cf : C ≠ ⊤ := by
    rw [hC]; exact ENNReal.sum_ne_top.mpr fun b _ => ENNReal.mul_ne_top (measure_ne_top _ _) (fin b)
  refine ⟨(1 + ρ) / 2, C.toReal, by linarith, by linarith, ENNReal.toReal_nonneg, fun z => ?_⟩
  have mW : Measurable fun w : E × E => ENNReal.ofReal (W (w - z₀)) := (QW.cg.comp (continuous_id.sub continuous_const)).measurable.ennreal_ofReal
  rw [lint_rk mG mW]
  refine (lint_batch (f := fun o => ENNReal.ofReal (W (Gm K H n m h c s (z, o) - z₀))) (mW.comp (mG.comp measurable_prodMk_left))).trans_le ?_
  let D' : B → E × E := fun b => Gm K H n m h c s (z, (b, 0)) - Gm K H n m h c s (z₀, (b, 0))
  have hD : ∀ b w, lin 0 w (D' b) = lin 0 (T H h c (K b) w) (z - z₀) := fun b w => diff_step D.st b w z z₀ 0
  have pt : ∀ b x, ENNReal.ofReal (W (Gm K H n m h c s (z, (b, x)) - z₀)) ≤
      ENNReal.ofReal ((1 + t) * W (D' b)) + ENNReal.ofReal ((1 + t⁻¹) * R b x) := fun b x => by
    rw [← ENNReal.ofReal_add (mul_nonneg (by linarith) (QW.g0 _)) (mul_nonneg (by positivity) (R0 b x))]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : Gm K H n m h c s (z, (b, x)) - z₀ = D' b + (Gm K H n m h c s (z₀, (b, x)) - z₀) := by
      rw [Gm_shift z, Gm_shift z₀]; simp only [D']; abel
    rw [e]
    refine (QW.am t t0 _ _).trans ?_
    have := mul_le_mul_of_nonneg_left (hR b x) (by positivity : 0 ≤ 1 + t⁻¹)
    linarith
  have mR : ∀ b, Measurable fun x : E => ENNReal.ofReal ((1 + t⁻¹) * R b x) := fun b =>
    (by simp only [R]; fun_prop : Continuous fun x : E => (1 + t⁻¹) * R b x).measurable.ennreal_ofReal
  calc ∑ b, ν {b} * ∫⁻ x, ENNReal.ofReal (W (Gm K H n m h c s (z, (b, x)) - z₀)) ∂stdGaussian E
      ≤ ∑ b, (ν {b} * ENNReal.ofReal ((1 + t) * W (D' b)) + ν {b} * ∫⁻ x, ENNReal.ofReal ((1 + t⁻¹) * R b x) ∂stdGaussian E) :=
        sum_le_sum fun b _ => by
          rw [← mul_add]
          gcongr
          refine (lintegral_mono (pt b)).trans (le_of_eq ?_)
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    _ = ∑ b, ENNReal.ofReal (p b * ((1 + t) * W (D' b))) + C := by
        rw [sum_add_distrib, hC]
        congr 1
        exact sum_congr rfl fun b _ => by rw [mass hν, ENNReal.ofReal_mul (p0 b)]
    _ = ENNReal.ofReal ((1 + t) * ∑ b, p b * W (D' b)) + C := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun b _ => mul_nonneg (p0 b) (mul_nonneg (by linarith) (QW.g0 _)), mul_sum]
        congr 2; exact sum_congr rfl fun b _ => by ring
    _ ≤ ENNReal.ofReal ((1 + ρ) / 2 * W (z - z₀)) + C := by
        refine add_le_add (ENNReal.ofReal_le_ofReal ?_) le_rfl
        calc (1 + t) * ∑ b, p b * W (D' b) ≤ (1 + t) * (ρ * W (z - z₀)) := mul_le_mul_of_nonneg_left (con D' _ hD) (by linarith)
          _ = (1 + ρ) / 2 * W (z - z₀) := by rw [← tr]; ring
    _ = _ := by
        rw [ENNReal.ofReal_add (mul_nonneg (by linarith) (QW.g0 _)) ENNReal.toReal_nonneg, ENNReal.ofReal_toReal Cf]

/-- Two copies come closer in mean square in every step. -/
theorem closer (D : Dat p K A H J V h c s q α l) (hν : ∀ b, ν.real {b} = p b) {W : E × E → ℝ} {ρ : ℝ} (QW : Qd W) (ρ0 : 0 < ρ)
    (con : ∀ (D' : B → E × E) (d : E × E), (∀ b z, lin 0 z (D' b) = lin 0 (T H h c (K b) z) d) → ∑ b, p b * W (D' b) ≤ ρ * W d)
    (o : (E × E) × (E × E)) :
    ∫⁻ y, ENNReal.ofReal (W (y.1 - y.2)) ∂rk (ν.prod (stdGaussian E)) (twin (Gm K H n m h c s)) o ≤ ENNReal.ofReal ρ * ENNReal.ofReal (W (o.1 - o.2)) := by
  have p0 := D.st.p0
  have mG := twin_meas (Gm_meas (K := K) (H := H) (n := n) (m := m) (h := h) (c := c) (s := s))
  have mW : Measurable fun y : (E × E) × (E × E) => ENNReal.ofReal (W (y.1 - y.2)) :=
    (QW.cg.comp (continuous_fst.sub continuous_snd)).measurable.ennreal_ofReal
  let D' : B → E × E := fun b => Gm K H n m h c s (o.1, (b, 0)) - Gm K H n m h c s (o.2, (b, 0))
  have hD : ∀ b w, lin 0 w (D' b) = lin 0 (T H h c (K b) w) (o.1 - o.2) := fun b w => diff_step D.st b w o.1 o.2 0
  rw [lint_rk mG mW]
  refine (lint_batch (f := fun a => ENNReal.ofReal (W ((twin (Gm K H n m h c s) (o, a)).1 - (twin (Gm K H n m h c s) (o, a)).2)))
    (mW.comp (mG.comp measurable_prodMk_left))).trans_le ?_
  have e : ∀ b x, (twin (Gm K H n m h c s) (o, (b, x))).1 - (twin (Gm K H n m h c s) (o, (b, x))).2 = D' b := fun b x => by
    simp only [twin, D']
    rw [Gm_shift o.1, Gm_shift o.2]; abel
  simp only [e, lintegral_const, measure_univ, mul_one, mass hν]
  rw [← ENNReal.ofReal_mul ρ0.le]
  calc ∑ b, ENNReal.ofReal (p b) * ENNReal.ofReal (W (D' b)) = ENNReal.ofReal (∑ b, p b * W (D' b)) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun b _ => mul_nonneg (p0 b) (QW.g0 _)]
        exact sum_congr rfl fun b _ => (ENNReal.ofReal_mul (p0 b)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (con D' _ hD)

/-- **The stationary law.** -/
theorem law_exists (D : Dat p K A H J V h c s q α l) (hν : ∀ b, ν.real {b} = p b) :
    ∃ μs : Measure (E × E), IsProbabilityMeasure μs ∧ rk (ν.prod (stdGaussian E)) (Gm K H n m h c s) ∘ₘ μs = μs ∧ Fin2 m μs ∧
      ∀ μ' : Measure (E × E), IsProbabilityMeasure μ' → rk (ν.prod (stdGaussian E)) (Gm K H n m h c s) ∘ₘ μ' = μ' → μ' = μs := by
  obtain ⟨W, ρ, QW, ρ0, ρ1, low, con⟩ := weight D
  obtain ⟨r, C, hr, r1, C0, dr⟩ := drift (n := n) (m := m) D hν QW ρ0 ρ1 con (m, 0)
  have S : ExplMix.Sq W 1 :=
    { cV := QW.cg
      V0 := QW.g0
      two := fun a b => by
        have := QW.am 1 one_pos a (-b)
        rw [QW.ev, ← sub_eq_add_neg] at this
        norm_num at this ⊢; exact this
      A0 := one_pos
      low := fun z => by rw [one_mul]; exact (prod_norm z).trans (low z) }
  obtain ⟨μs, pμ, inv, mom, uni, -⟩ := ExplMix.mix S Gm_meas Gm_cont (r := r) (by linarith) r1 C0 dr fun o =>
    (closer (n := n) (m := m) D hν QW ρ0 con o).trans (by gcongr)
  refine ⟨μs, pμ, inv, ⟨pμ, fun z => ?_⟩, uni⟩
  refine RateEss.memLp_of_lint (lin_meas z) (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top mom))
    (b := ENNReal.ofReal ((Qd.lin z).big.choose) * ∫⁻ w, ENNReal.ofReal (W (w - (m, 0))) ∂μs) ?_)
  have hc := (Qd.lin z).big.choose_spec
  have mW : Measurable fun w : E × E => ENNReal.ofReal (W (w - (m, 0))) := (QW.cg.comp (continuous_id.sub continuous_const)).measurable.ennreal_ofReal
  rw [← lintegral_const_mul _ mW]
  refine lintegral_mono fun w => ?_
  rw [← ENNReal.ofReal_mul hc.1]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : lin m z w = lin 0 z (w - (m, 0)) := by simp [lin]
  rw [e]
  exact (hc.2 _).trans (mul_le_mul_of_nonneg_left (low _) hc.1)

/-- **The second moments of the stationary law** satisfy the bounds that hold in the limit. -/
theorem stat_moments {Γ : E × E → ℝ} (hν : ∀ b, ν.real {b} = p b)
    (lim : ∀ X : Measure (E × E), Fin2 m X → ∃ C γ, 0 ≤ C ∧ 0 < γ ∧ γ < 1 ∧ ∀ k z,
      |∫ w, lin m z w ^ 2 ∂law p K H n m h c s X k - Γ z| ≤ C * γ ^ k * Gs J V z) {μs : Measure (E × E)} (f2 : Fin2 m μs)
    (inv : rk (ν.prod (stdGaussian E)) (Gm K H n m h c s) ∘ₘ μs = μs) (z : E × E) : ∫ w, lin m z w ^ 2 ∂μs = Γ z := by
  have pμ := f2.1
  obtain ⟨C, γ, C0, γ0, γ1, hC⟩ := lim μs f2
  have t : Tendsto (fun k : ℕ => C * γ ^ k * Gs J V z) atTop (𝓝 (C * 0 * Gs J V z)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one γ0.le γ1).const_mul C).mul_const _
  rw [mul_zero, zero_mul] at t
  have k : ∀ k, |∫ w, lin m z w ^ 2 ∂μs - Γ z| ≤ C * γ ^ k * Gs J V z := fun k => by
    have := hC k z
    rwa [law_eq hν, inv_pow inv] at this
  have := ge_of_tendsto' t k
  exact sub_eq_zero.mp (abs_nonpos_iff.mp this)

end RTS.GsrLaw
