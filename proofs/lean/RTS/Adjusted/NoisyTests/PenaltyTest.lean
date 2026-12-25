import RTS.Basics.Metropolis.AcceptanceOfSum
import RTS.Dynamics.GaussianEnergy.OptimalAcceptance

/-!
# Penalty tests (paper: `prop:penalty`)

`W` is the log ratio `Λ` of a proposed pair and `F` the swap. The squared distance, the batch size
and the noise level are functions on pairs that the swap leaves unchanged.
-/

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal

namespace RTS.Penalty

open Acceptance

noncomputable def m (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (min 1 (exp (-x)))
noncomputable def e (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (exp (-x))

@[fun_prop] theorem measurable_m : Measurable m := by unfold m; fun_prop
@[fun_prop] theorem measurable_e : Measurable e := by unfold e; fun_prop

theorem e_mul_e_neg (x : ℝ) : e x * e (-x) = 1 := by
  rw [e, e, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]; simp

/-- `lem:fluct` for the two-point law on `{w, -w}`: the bound holds after pairing `w` with `-w`. -/
theorem two_point {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : Fluct ν) (w : ℝ) :
    ∫⁻ y, m (w + y) ∂ν + e w * ∫⁻ y, m (-w + y) ∂ν ≤ (1 + e w) * meanAcc ν := by
  have t0 : 1 + e w ≠ 0 := by simp
  have t1 : 1 + e w ≠ ∞ := by simp [e]
  let p := (1 + e w)⁻¹
  let μ : Measure ℝ := p • (Measure.dirac w + e w • Measure.dirac (-w))
  have hint : ∀ f : ℝ → ℝ≥0∞, Measurable f → ∫⁻ x, f x ∂μ = p * (f w + e w * f (-w)) := fun f hf => by
    simp only [μ, lintegral_smul_measure, lintegral_add_measure, lintegral_dirac, smul_eq_mul]
  have : IsProbabilityMeasure μ := ⟨by
    have := hint (fun _ => 1) measurable_const
    rw [lintegral_one] at this
    rw [this, mul_one, ENNReal.inv_mul_cancel t0 t1]⟩
  have hμ : Fluct μ := fun f hf => by
    have h1 : Measurable fun x : ℝ => f (-x) * ENNReal.ofReal (exp (-x)) := by fun_prop
    rw [hint _ h1, hint _ hf]
    change p * (f (-w) * e w + e w * (f (- -w) * e (-w))) = _
    rw [neg_neg, show e w * (f w * e (-w)) = f w * (e w * e (-w)) by ring, e_mul_e_neg]
    ring
  have h := meanAcc_add_le_right hμ hν
  have hA : meanAcc ((μ.prod ν).map fun p => p.1 + p.2) =
      p * (∫⁻ y, m (w + y) ∂ν + e w * ∫⁻ y, m (-w + y) ∂ν) := by
    unfold meanAcc
    change ∫⁻ x, m x ∂_ = _
    rw [lintegral_map measurable_m (by fun_prop), lintegral_prod _ (by fun_prop),
      hint _ (Measurable.lintegral_prod_right' (f := fun p : ℝ × ℝ => m (p.1 + p.2)) (by fun_prop))]
  rw [hA] at h
  calc _ = (1 + e w) * (p * (∫⁻ y, m (w + y) ∂ν + e w * ∫⁻ y, m (-w + y) ∂ν)) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel t0 t1, one_mul]
    _ ≤ _ := by gcongr

/-- The acceptance probability of a penalty test with noise level `s` at log ratio `w`. -/
noncomputable def accN (s w : ℝ) : ℝ≥0∞ :=
  ∫⁻ ξ, m (w + (s ^ 2 / 2 + s * ξ)) ∂gaussianReal 0 1

theorem accN_eq (s : NNReal) (w : ℝ) :
    accN s w = ∫⁻ y, m (w + y) ∂gaussianReal ((s : ℝ) ^ 2 / 2) (s ^ 2) := by
  have : gaussianReal ((s : ℝ) ^ 2 / 2) (s ^ 2) =
      (gaussianReal 0 1).map fun x => (s : ℝ) ^ 2 / 2 + s * x := by
    rw [show (fun x : ℝ => (s : ℝ) ^ 2 / 2 + s * x) = ((s : ℝ) ^ 2 / 2 + ·) ∘ ((s : ℝ) * ·) from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      gaussianReal_map_const_add]
    congr 1
    · simp
    · ext; simp
  rw [this, lintegral_map (by fun_prop) (by fun_prop)]
  rfl

theorem meanAcc_gaussian_le {s : NNReal} (hs : s ≠ 0) :
    meanAcc (gaussianReal ((s : ℝ) ^ 2 / 2) (s ^ 2)) ≤
      2 * gaussianReal 0 1 (Set.Iic (-(s : ℝ) / 2)) := by
  have hd : Fluct (Measure.dirac (0 : ℝ)) := fun f hf => by simp
  have := meanAcc_add_gaussian_le hd hs
  rwa [Measure.dirac_prod, Measure.map_map (by fun_prop) (by fun_prop),
    show ((fun p : ℝ × ℝ => p.1 + p.2) ∘ Prod.mk 0) = id by funext x; simp, Measure.map_id] at this

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {F : Ω → Ω} {W : Ω → ℝ}

/-- To compare two means it is enough to compare the integrands after pairing `ω` with `F ω`. -/
theorem lintegral_le_of_paired (hF : FlipSymmetric P F W) {f g : Ω → ℝ≥0∞} (hf : Measurable f)
    (hg : Measurable g) (h : ∀ ω, f ω + f (F ω) * e (W ω) ≤ g ω + g (F ω) * e (W ω)) :
    ∫⁻ ω, f ω ∂P ≤ ∫⁻ ω, g ω ∂P := by
  have hs : ∀ k : Ω → ℝ≥0∞, Measurable k →
      2 * ∫⁻ ω, k ω ∂P = ∫⁻ ω, (k ω + k (F ω) * e (W ω)) ∂P := fun k hk => by
    have c : ∫⁻ ω, k (F ω) * e (W ω) ∂P = ∫⁻ ω, k ω ∂P := hF.cov k hk
    rw [lintegral_add_left hk, c, two_mul]
  have t : 2 * ∫⁻ ω, f ω ∂P ≤ 2 * ∫⁻ ω, g ω ∂P := by
    rw [hs f hf, hs g hg]; exact lintegral_mono h
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).mp t

/-- `2 Φ(-s/2)`. -/
noncomputable def cap (s : ℝ) : ℝ≥0∞ := 2 * gaussianReal 0 1 (Set.Iic (-s / 2))

theorem measurable_cap : Measurable cap := by
  have h1 : Measurable fun t : ℝ => gaussianReal 0 1 (Set.Iic t) :=
    Monotone.measurable fun a b hab => measure_mono (Set.Iic_subset_Iic.mpr hab)
  have h2 : Measurable fun s : ℝ => -s / 2 := by fun_prop
  exact (h1.comp h2).const_mul 2

theorem measurable_accN : Measurable fun p : ℝ × ℝ => accN p.1 p.2 :=
  Measurable.lintegral_prod_right' (ν := gaussianReal 0 1)
    (f := fun q : (ℝ × ℝ) × ℝ => m (q.1.2 + (q.1.1 ^ 2 / 2 + q.1.1 * q.2))) (by fun_prop)

theorem accN_pair {s : NNReal} (hs : s ≠ 0) (w : ℝ) :
    accN s w + accN s (-w) * e w ≤ cap s + cap s * e w := by
  have b := (two_point (fluct_gaussian hs) w).trans (mul_le_mul' le_rfl (meanAcc_gaussian_le hs))
  rw [← accN_eq, ← accN_eq] at b
  calc _ = accN s w + e w * accN s (-w) := by rw [mul_comm (accN s (-w))]
    _ ≤ (1 + e w) * cap s := b
    _ = _ := by ring

attribute [local irreducible] accN cap in
/-- The conditional bound `E[α | r, B, σ_d] ≤ 2 Φ(-σ_d/2)`, tested against swap-invariant
weights `h`. -/
theorem acceptance_le (hF : FlipSymmetric P F W) {s : Ω → NNReal} (hs : Measurable s)
    (hsF : ∀ ω, s (F ω) = s ω) {h : Ω → ℝ≥0∞} (hh : Measurable h) (hhF : ∀ ω, h (F ω) = h ω)
    (h0 : ∀ ω, s ω = 0 → h ω = 0) :
    ∫⁻ ω, h ω * accN (s ω) (W ω) ∂P ≤ ∫⁻ ω, h ω * cap (s ω) ∂P := by
  have ms : Measurable fun ω => ((s ω : ℝ), W ω) := hs.coe_nnreal_real.prodMk hF.measW
  have m0 : Measurable fun ω => accN (s ω) (W ω) := measurable_accN.comp ms
  have m1 : Measurable fun ω => cap (s ω) := measurable_cap.comp hs.coe_nnreal_real
  have m2 : Measurable fun ω => h ω * accN (s ω) (W ω) := hh.mul m0
  have m3 : Measurable fun ω => h ω * cap (s ω) := hh.mul m1
  refine lintegral_le_of_paired (f := fun ω => h ω * accN (s ω) (W ω))
    (g := fun ω => h ω * cap (s ω)) hF m2 m3 fun ω => ?_
  rw [hhF, hsF, hF.odd]
  by_cases hω : s ω = 0
  · rw [h0 ω hω]; simp
  · calc _ = h ω * (accN (s ω) (W ω) + accN (s ω) (-W ω) * e (W ω)) := by ring
      _ ≤ h ω * (cap (s ω) + cap (s ω) * e (W ω)) := mul_le_mul' le_rfl (accN_pair hω _)
      _ = _ := by ring

/-- `prop:penalty`: with noise `σ_d² ≥ σ₁² |x' - x|² / B`, the total expected squared jump is at
most `κ E B / σ₁²`, where `κ` bounds `2 t² Φ(-t/2)`. -/
theorem total_jump_le (hF : FlipSymmetric P F W) {s : Ω → NNReal} (hs : Measurable s)
    (hsF : ∀ ω, s (F ω) = s ω) {r2 B : Ω → ℝ≥0∞} (hr : Measurable r2) (hrF : ∀ ω, r2 (F ω) = r2 ω)
    (hB : Measurable B) {σ2 : ℝ≥0∞} (hσ : σ2 ≠ 0) (hσ' : σ2 ≠ ∞)
    (hnoise : ∀ ω, σ2 * r2 ω ≤ (s ω : ℝ≥0∞) ^ 2 * B ω) {κ : ℝ≥0∞}
    (hκ : ∀ t : NNReal, (t : ℝ≥0∞) ^ 2 * cap t ≤ κ) :
    σ2 * ∫⁻ ω, r2 ω * accN (s ω) (W ω) ∂P ≤ κ * ∫⁻ ω, B ω ∂P := by
  have h0 : ∀ ω, s ω = 0 → r2 ω = 0 := fun ω hω => by
    have := hnoise ω
    simp only [hω, ENNReal.coe_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_mul, nonpos_iff_eq_zero, mul_eq_zero] at this
    exact this.resolve_left hσ
  calc _ ≤ σ2 * ∫⁻ ω, r2 ω * cap (s ω) ∂P := by
        exact mul_le_mul' le_rfl (acceptance_le hF hs hsF hr hrF h0)
    _ = ∫⁻ ω, σ2 * (r2 ω * cap (s ω)) ∂P :=
        (lintegral_const_mul' _ _ hσ').symm
    _ ≤ ∫⁻ ω, κ * B ω ∂P := by
        refine lintegral_mono fun ω => ?_
        calc _ = σ2 * r2 ω * cap (s ω) := by ring
          _ ≤ (s ω : ℝ≥0∞) ^ 2 * B ω * cap (s ω) := by
              exact mul_le_mul' (hnoise ω) le_rfl
          _ = (s ω : ℝ≥0∞) ^ 2 * cap (s ω) * B ω := by ring
          _ ≤ _ := mul_le_mul' (hκ _) le_rfl
    _ = _ := lintegral_const_mul _ hB

/-- The constant: `κ = 2 w² Φ(-w/2)` at the unique root of `4 Φ(-w/2) = w Φ'(w/2)`. -/
theorem kappa : ∃ w : ℝ, 0 < w ∧ 4 * Tuning.Phi (-w / 2) = w * Tuning.phi (w / 2) ∧
    ∀ t : NNReal, (t : ℝ≥0∞) ^ 2 * cap t ≤
      ENNReal.ofReal (2 * w ^ 2 * Tuning.Phi (-w / 2)) := by
  obtain ⟨w, w0, hw, hmax⟩ := Tuning.exists_unique_max (p := 2) two_pos
  refine ⟨w, w0, by linarith, fun t => ?_⟩
  have h1 : gaussianReal 0 1 (Set.Iic (-(t : ℝ) / 2)) =
      ENNReal.ofReal (Tuning.Phi (-(t : ℝ) / 2)) := (ofReal_cdf _ _).symm
  have h2 : (t : ℝ≥0∞) = ENNReal.ofReal t := (ENNReal.ofReal_coe_nnreal).symm
  rw [cap, h1, h2, ← ENNReal.ofReal_pow t.coe_nonneg, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul two_pos.le,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  by_cases h : (t : ℝ) = w
  · rw [h]; linarith
  · have := hmax t t.2 h
    rw [rpow_two, rpow_two] at this
    linarith

/-- The coordinate with the smallest jump has at most a share `1/D` of the total. -/
theorem exists_small_coordinate {D : ℕ} (hD : 0 < D) (J : Fin D → ℝ) :
    ∃ i, (∀ j, J i ≤ J j) ∧ D * J i ≤ ∑ j, J j := by
  have : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ J Finset.univ_nonempty
  refine ⟨i, fun j => hi j (Finset.mem_univ j), ?_⟩
  simpa using Finset.card_nsmul_le_sum Finset.univ J (J i) hi

/-- `prop:penalty`, cost per effective sample: `lem:ess` gives at least `(4 - J)/J` iterations of
mean cost `b`, and `J ≤ κ b / (D σ₁²)`. -/
theorem cost_ge {J b κ Dσ : ℝ} (hJ : 0 < J) (hJ4 : J ≤ 4) (hκ : 0 < κ) (hD : 0 < Dσ)
    (h : J ≤ κ * b / Dσ) :
    (4 - J) * Dσ / κ ≤ (4 - J) / J * b ∧ 4 / κ * Dσ - b ≤ (4 - J) * Dσ / κ := by
  rw [le_div_iff₀ hD] at h
  constructor
  · rw [div_mul_eq_mul_div, div_le_div_iff₀ hκ hJ]
    nlinarith [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hJ4)]
  · rw [sub_le_iff_le_add, div_mul_eq_mul_div, div_add' _ _ _ hκ.ne', div_le_div_iff_of_pos_right hκ]
    linarith

end RTS.Penalty
