import RTS.Accuracy.Contraction.VisitedCurvatureExamples
import RTS.Accuracy.Contraction.SegmentCurvature

/-!
# How long the chain stays in a region (paper: `prop:visited`)

The bounds of `RateVisited` in the units of the relaxation time `1 / ρ`. `radius2` is `R²`, the bound on the mean square of the distance from
the mode after a long time, and `first` is `A₀`, what the start adds to it.

* `stay`, `leave`: part (ii) in this form.
* `radius2_ge`, `wide`: the bound on the probability of an exit is small only for sets that are much wider than `√(D / m)`.
* `quartic_stay`: on the target `|x|²/2 + |x|⁴/4` the bound is as small as we like for a wide ball and a step chosen for it.
* `energy_all`: part (i) for a potential whose curvature is at most `M` everywhere. It need not be convex.
* `s3_grad`, `apart_vec`: the target of part (iii), and part (iii) for the difference of the states, hence for every norm.
-/

open Finset Real MeasureTheory Measure ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.RateStay

open AlgoTwo BatchVar RateForm RateTarget RatePair RateEnergy RateKernel RateCut RateBatch RateAlgo RateVisited RateQuartic RateSegment
  RefreshExpansion CoordPath
open ChainStep (mid)

/-- `R²`, with `D` the dimension and `V` the mean square of the noise of a batch. -/
noncomputable def radius2 (h γ m z D V : ℝ) : ℝ :=
  20 * (γ * h + 19 / 32 * z) * (11 * D + 72 * h ^ 2 * V / (1 - exp (-γ * h))) / (3 * (1 - exp (-γ * h)) * m)

theorem gap {γ h : ℝ} (γ0 : 0 < γ) (h0 : 0 < h) : 0 < 1 - exp (-γ * h) ∧ 1 - exp (-γ * h) ≤ γ * h :=
  ⟨by have := (ca_lt γ0 h0).2; unfold ca at this; linarith, one_sub_ca γ h⟩

/-- `R²` is at least `73 D / m`. -/
theorem radius2_ge {h γ m z D V : ℝ} (h0 : 0 < h) (γ0 : 0 < γ) (m0 : 0 < m) (z0 : 0 ≤ z) (D0 : 0 ≤ D) (V0 : 0 ≤ V) :
    220 / 3 * (D / m) ≤ radius2 h γ m z D V := by
  obtain ⟨c0, c1⟩ := gap γ0 h0
  obtain ⟨g, hg⟩ : ∃ g, g = 1 - exp (-γ * h) := ⟨_, rfl⟩
  rw [radius2, ← hg]
  rw [← hg] at c0 c1
  rw [le_div_iff₀ (by positivity)]
  have a : g ≤ γ * h + 19 / 32 * z := by linarith
  have b : 11 * D ≤ 11 * D + 72 * h ^ 2 * V / g := le_add_of_nonneg_right (by positivity)
  calc 220 / 3 * (D / m) * (3 * g * m) = 20 * g * (11 * D) := by field_simp; ring
    _ ≤ _ := by gcongr

/-- If the bound on the probability of an exit is at most `ε`, then the set has a radius of at least `√(73 n ρ D / (m ε))`. -/
theorem wide {h γ m z D V A q r ε : ℝ} (h0 : 0 < h) (γ0 : 0 < γ) (m0 : 0 < m) (z0 : 0 ≤ z) (D0 : 0 ≤ D) (V0 : 0 ≤ V) (A0 : 0 ≤ A) (q0 : 0 ≤ q)
    (r0 : 0 < r) (b : (A + q * radius2 h γ m z D V) / r ^ 2 ≤ ε) : 220 / 3 * (q * D / m) ≤ ε * r ^ 2 := by
  rw [div_le_iff₀ (by positivity)] at b
  have := mul_le_mul_of_nonneg_left (radius2_ge (V := V) h0 γ0 m0 z0 D0 V0) q0
  calc _ = q * (220 / 3 * (D / m)) := by ring
    _ ≤ _ := by linarith

section additive

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `A₀`, what the start `(x, v)` adds to the bounds. -/
noncomputable def first (h γ z : ℝ) (x₀ x v : E) : ℝ :=
  3 * (γ * h + 19 / 32 * z) / (2 * (1 - exp (-γ * h))) * ‖x + (h / 2) • v - x₀‖ ^ 2 + 16 * h ^ 2 / (1 - exp (-γ * h)) ^ 2 * ‖v‖ ^ 2

theorem first_eq {h γ : ℝ} (h0 : 0 < h) (γ0 : 0 < γ) (z : ℝ) (x₀ x v : E) :
    4 / (3 * (1 - exp (-γ * h))) * start h γ z x₀ x v = first h γ z x₀ x v := by
  have c0 := (gap γ0 h0).1.ne'
  unfold start first
  obtain ⟨g, hg⟩ : ∃ g, g = 1 - exp (-γ * h) := ⟨_, rfl⟩
  rw [← hg] at c0 ⊢
  field_simp; ring

theorem bound_eq {h γ m z : ℝ} (h0 : 0 < h) (γ0 : 0 < γ) (m0 : 0 < m) (z0 : 0 ≤ z) (x₀ x v : E) (D V q r : ℝ) (r0 : 0 < r) :
    (start h γ z x₀ x v + q * (h ^ 2 * (11 * D + 72 * h ^ 2 * V / (1 - exp (-γ * h))))) / (3 / 4 * (1 - exp (-γ * h)) * r ^ 2) =
      (first h γ z x₀ x v + q * rho h γ m z * radius2 h γ m z D V) / r ^ 2 := by
  have c0 := (gap γ0 h0).1.ne'
  have d0 : γ * h + 19 / 32 * z ≠ 0 := by positivity
  rw [← first_eq h0 γ0]
  obtain ⟨W, hW⟩ : ∃ W, W = 11 * D + 72 * h ^ 2 * V / (1 - exp (-γ * h)) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = 1 - exp (-γ * h) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = γ * h + 19 / 32 * z := ⟨_, rfl⟩
  have e : rho h γ m z * radius2 h γ m z D V = 4 / (3 * g) * (h ^ 2 * W) := by
    unfold rho radius2
    rw [← hW, ← hg, ← hd]
    rw [← hg] at c0; rw [← hd] at d0
    field_simp; ring
  rw [mul_assoc q, e, ← hW, ← hg]
  rw [← hg] at c0
  field_simp

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] {w : ι → ℝ} {s : E → E} {h γ : ℝ}
  [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))] {ν : Measure ((J → ι) × (J → ι))} [IsProbabilityMeasure ν]
  {m M : ℝ} {x₀ : E} {ζ : ι → E}

/-- **The distance from the mode** as long as the midpoints stay in `A`. -/
theorem stay (cs' : Continuous s) (m1 : 0 < m) (mM : m ≤ M) (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (mz : ∑ i, w i • ζ i = 0)
    (hN : 2 ≤ Fintype.card J) (hν : ∀ b, ν.real {b} = CutSharp.pp (pr w) b) (h0 : 0 < h) (γ0 : 0 < γ)
    (geo : 25 * (h ^ 2 * M) ≤ (1 - exp (-γ * h)) ^ 2) {S2 z V : ℝ} (hS : ∀ e, ⟪Cv w ζ e, e⟫ ≤ S2 * ‖e‖ ^ 2)
    (hz : z = min (h ^ 2 * S2 / (2 * Fintype.card J)) (3 / 2)) (S0 : 0 ≤ S2) (hV : V = (∑ i, w i * ‖ζ i‖ ^ 2) / (2 * Fintype.card J))
    {A : Set E} (mA : MeasurableSet A) (lo : ∀ y ∈ A, m * ‖y - x₀‖ ^ 2 ≤ -⟪y - x₀, s y⟫) (hi : ∀ y ∈ A, ‖s y‖ ^ 2 ≤ M * -⟪y - x₀, s y⟫)
    (x v : E) (n : ℕ) :
    ∫⁻ ω in {ω | ∀ k < n, mids (J := J) s (fun i _ => ζ i) h γ (x, v) ω k ∈ A},
        ENNReal.ofReal (‖mids (J := J) s (fun i _ => ζ i) h γ (x, v) ω n - x₀‖ ^ 2) ∂seqL (ν.prod (stdGaussian E)) ≤
      ENNReal.ofReal ((1 - rho h γ m z) ^ n * first h γ z x₀ x v + radius2 h γ m z (Module.finrank ℝ E) V) := by
  refine (visited (x₀ := x₀) cs' m1 mM w0 w1 mz hN hν h0 γ0 geo hS hz S0 hV mA lo hi x v n).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  have c0 := (gap γ0 h0).1.ne'
  rw [← first_eq h0 γ0, radius2]
  obtain ⟨W, hW⟩ : ∃ W, W = 11 * (Module.finrank ℝ E : ℝ) + 72 * h ^ 2 * V / (1 - exp (-γ * h)) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = 1 - exp (-γ * h) := ⟨_, rfl⟩
  rw [← hW, ← hg]
  rw [← hg] at c0
  field_simp; ring

/-- **The probability of an exit** in the units of the relaxation time. -/
theorem leave (cs' : Continuous s) (m1 : 0 < m) (mM : m ≤ M) (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (mz : ∑ i, w i • ζ i = 0)
    (hN : 2 ≤ Fintype.card J) (hν : ∀ b, ν.real {b} = CutSharp.pp (pr w) b) (h0 : 0 < h) (γ0 : 0 < γ)
    (geo : 25 * (h ^ 2 * M) ≤ (1 - exp (-γ * h)) ^ 2) {S2 z V : ℝ} (hS : ∀ e, ⟪Cv w ζ e, e⟫ ≤ S2 * ‖e‖ ^ 2)
    (hz : z = min (h ^ 2 * S2 / (2 * Fintype.card J)) (3 / 2)) (S0 : 0 ≤ S2) (hV : V = (∑ i, w i * ‖ζ i‖ ^ 2) / (2 * Fintype.card J))
    {A : Set E} (mA : MeasurableSet A) (lo : ∀ y ∈ A, m * ‖y - x₀‖ ^ 2 ≤ -⟪y - x₀, s y⟫) (hi : ∀ y ∈ A, ‖s y‖ ^ 2 ≤ M * -⟪y - x₀, s y⟫)
    {r : ℝ} (r0 : 0 < r) (hr : ∀ y ∉ A, r ≤ ‖y - x₀‖) (x v : E) (n : ℕ) :
    (seqL (ν.prod (stdGaussian E))).real {ω | ∃ k < n, mids (J := J) s (fun i _ => ζ i) h γ (x, v) ω k ∉ A} ≤
      (first h γ z x₀ x v + n * rho h γ m z * radius2 h γ m z (Module.finrank ℝ E) V) / r ^ 2 := by
  have z0 : 0 ≤ z := by rw [hz]; exact le_min (by positivity) (by norm_num)
  rw [← bound_eq h0 γ0 m1 z0 x₀ x v _ V n r r0]
  exact leaves (x₀ := x₀) cs' m1 mM w0 w1 mz hN hν h0 γ0 geo hS hz S0 hV mA lo hi r0 hr x v n

/-- **A target with unbounded curvature.** For every number `T` of relaxation times and every `ε > 0` there are a ball, a step and a friction
such that the chain stays in the ball for the time `T` with a probability of at least `1 - ε`. -/
theorem quartic_stay (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (mz : ∑ i, w i • ζ i = 0) (hN : 2 ≤ Fintype.card J)
    (hν : ∀ b, ν.real {b} = CutSharp.pp (pr w) b) {S2 : ℝ} (hS : ∀ e, ⟪Cv w ζ e, e⟫ ≤ S2 * ‖e‖ ^ 2) (S0 : 0 ≤ S2) (x v : E) {T ε : ℝ}
    (T0 : 0 < T) (ε0 : 0 < ε) :
    ∃ r h γ : ℝ, 0 < r ∧ 0 < h ∧ 0 < γ ∧ 25 * (h ^ 2 * (1 + r ^ 2)) ≤ (1 - exp (-γ * h)) ^ 2 ∧
      ∀ n : ℕ, n * rho h γ 1 (min (h ^ 2 * S2 / (2 * Fintype.card J)) (3 / 2)) ≤ T →
        (seqL (ν.prod (stdGaussian E))).real {ω | ∃ k < n, r < ‖mids (J := J) s4 (fun i _ => ζ i) h γ (x, v) ω k‖} ≤ ε := by
  obtain ⟨V, hV⟩ : ∃ V, V = (∑ i, w i * ‖ζ i‖ ^ 2) / (2 * Fintype.card J) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = Module.finrank ℝ E := ⟨_, rfl⟩
  have D0 : 0 ≤ D := by rw [hD]; positivity
  have V0 : 0 ≤ V := by rw [hV]; exact div_nonneg (sum_nonneg fun i _ => mul_nonneg (w0 i) (sq_nonneg _)) (by positivity)
  obtain ⟨C, hC⟩ : ∃ C, C = 5 * (‖x‖ + ‖v‖) ^ 2 + ‖v‖ ^ 2 + T * (23 * (11 * D + 2 * V)) := ⟨_, rfl⟩
  have C0 : 0 ≤ C := by rw [hC]; positivity
  obtain ⟨r, hr⟩ : ∃ r, r = √(C / ε) + 1 := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr]; positivity
  have r2 : C ≤ ε * r ^ 2 := by
    have a : √(C / ε) ^ 2 = C / ε := sq_sqrt (by positivity)
    have b : C / ε ≤ r ^ 2 := by rw [← a, hr]; have := sqrt_nonneg (C / ε); gcongr; linarith
    rwa [div_le_iff₀ ε0, mul_comm] at b
  obtain ⟨R, hR⟩ : ∃ R, R = √(1 + r ^ 2) := ⟨_, rfl⟩
  have R2 : R ^ 2 = 1 + r ^ 2 := by rw [hR]; exact sq_sqrt (by positivity)
  have R0 : 0 < R := by rw [hR]; positivity
  have R1 : 1 ≤ R := by nlinarith [sq_nonneg r]
  have h0 : (0 : ℝ) < 1 / (10 * R) := by positivity
  have h1 : 1 / (10 * R) ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have γ0 : (0 : ℝ) < 10 * R := by positivity
  have e1 : -(10 * R) * (1 / (10 * R)) = -1 := by field_simp
  have e2 : 10 * R * (1 / (10 * R)) = 1 := by field_simp
  have c1 : exp (-1) < 0.4 := lt_trans exp_neg_one_lt_d9 (by norm_num)
  have c2 : 0 < exp (-1 : ℝ) := exp_pos _
  have geo : 25 * ((1 / (10 * R)) ^ 2 * (1 + r ^ 2)) ≤ (1 - exp (-(10 * R) * (1 / (10 * R)))) ^ 2 := by
    rw [e1, ← R2]
    have : (1 / (10 * R)) ^ 2 * R ^ 2 = 1 / 100 := by field_simp; norm_num
    rw [this]; nlinarith
  refine ⟨r, 1 / (10 * R), 10 * R, r0, h0, γ0, geo, fun n hn => ?_⟩
  obtain ⟨z, hz⟩ : ∃ z, z = min ((1 / (10 * R)) ^ 2 * S2 / (2 * Fintype.card J)) (3 / 2) := ⟨_, rfl⟩
  have z0 : 0 ≤ z := by rw [hz]; exact le_min (by positivity) (by norm_num)
  have z1 : z ≤ 3 / 2 := by rw [hz]; exact min_le_right _ _
  rw [← hz] at hn
  refine (quartic_leaves w0 w1 mz hN hν h0 γ0 r0 geo hS hz S0 hV x v n).trans ?_
  rw [bound_eq h0 γ0 one_pos z0 (0 : E) x v _ V n r r0, div_le_iff₀ (by positivity), ← hD]
  refine le_trans ?_ r2
  obtain ⟨u, hu⟩ : ∃ u, u = 1 / (10 * R) := ⟨_, rfl⟩
  rw [← hu] at h0 h1 e1 e2 hn ⊢
  have g1 : 0.6 ≤ 1 - exp (-1 : ℝ) := by linarith
  have u2 : u ^ 2 ≤ 1 / 100 := by nlinarith
  have a1 : first u (10 * R) z (0 : E) x v ≤ 5 * (‖x‖ + ‖v‖) ^ 2 + ‖v‖ ^ 2 := by
    unfold first
    rw [e1, e2, sub_zero]
    have n1 : ‖x + (u / 2) • v‖ ≤ ‖x‖ + ‖v‖ := by
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      nlinarith [norm_nonneg v]
    have k1 : 3 * (1 + 19 / 32 * z) / (2 * (1 - exp (-1 : ℝ))) ≤ 5 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have k2 : 16 * u ^ 2 / (1 - exp (-1 : ℝ)) ^ 2 ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have k3 : 0 ≤ 3 * (1 + 19 / 32 * z) / (2 * (1 - exp (-1 : ℝ))) := div_nonneg (by positivity) (by linarith)
    calc _ ≤ 5 * (‖x‖ + ‖v‖) ^ 2 + 1 * ‖v‖ ^ 2 := by gcongr
      _ = _ := by ring
  have a2 : radius2 u (10 * R) 1 z D V ≤ 23 * (11 * D + 2 * V) := by
    unfold radius2
    rw [e1, e2, mul_one]
    have k1 : 72 * u ^ 2 * V / (1 - exp (-1 : ℝ)) ≤ 2 * V := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [mul_le_mul_of_nonneg_right u2 V0, mul_le_mul_of_nonneg_left g1 V0]
    rw [div_le_iff₀ (by linarith)]
    have k2 : 20 * (1 + 19 / 32 * z) ≤ 38 := by linarith
    calc _ ≤ 38 * (11 * D + 2 * V) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg (show (0 : ℝ) ≤ 11 * D + 2 * V by positivity) (sub_nonneg.mpr g1)]
  have a3 : 0 ≤ radius2 u (10 * R) 1 z D V := le_trans (by positivity) (radius2_ge (V := V) h0 γ0 one_pos z0 D0 V0)
  rw [hC]
  calc _ ≤ 5 * (‖x‖ + ‖v‖) ^ 2 + ‖v‖ ^ 2 + T * radius2 u (10 * R) 1 z D V := by gcongr
    _ ≤ _ := by gcongr

end additive

section energy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι] {w : ι → ℝ} {ξ : ι → E → E} {s : E → E}
  {U : E → ℝ} {H : E → E →L[ℝ] E} {M V : ℝ}

/-- If the curvature is at most `M` everywhere, then every pair of midpoints satisfies the conditions of the energy bound. -/
theorem good_all [CompleteSpace E] {B : ℝ} (M0 : 0 < M) (U0 : ∀ x, 0 ≤ U x) (gr : ∀ x, HasGradientAt U (-(s x)) x)
    (hs : ∀ x, HasFDerivAt s (-(H x)) x) (hi : ∀ x v, ⟪H x v, v⟫ ≤ M * ‖v‖ ^ 2) (hn : ∀ x, (∑ i, w i * ‖ξ i x‖ ^ 2) / B ≤ V) (p : E × E) :
    p ∈ Good U s w ξ B M V := by
  refine ⟨?_, seg_score M0 U0 (fun t _ => gr _) (fun t _ => hs _) (fun t _ => hi _ _), hn _⟩
  have := seg_model (y := p.1) (d := p.2 - p.1) (fun t _ => gr _) (fun t _ => hs _) (fun t _ => hi _ _)
  rwa [add_sub_cancel] at this

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {J : Type*} [Fintype J] [DecidableEq J] {h γ : ℝ}
  [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))] {ν : Measure ((J → ι) × (J → ι))} [IsProbabilityMeasure ν]

/-- **The mean energy** on a target whose curvature is at most `M`. The potential need not be convex. -/
theorem energy_all (M0 : 0 < M) (U0 : ∀ x, 0 ≤ U x) (gr : ∀ x, HasGradientAt U (-(s x)) x) (hs : ∀ x, HasFDerivAt s (-(H x)) x)
    (hi : ∀ x v, ⟪H x v, v⟫ ≤ M * ‖v‖ ^ 2) (cξ : ∀ i, Continuous (ξ i)) (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (mz : ∀ x, ∑ i, w i • ξ i x = 0)
    (hn : ∀ x, (∑ i, w i * ‖ξ i x‖ ^ 2) / (2 * Fintype.card J) ≤ V) (hN : 2 ≤ Fintype.card J) (hν : ∀ b, ν.real {b} = CutSharp.pp (pr w) b)
    (h0 : 0 < h) (γ0 : 0 < γ) (hM : M * h ^ 2 ≤ 1 - exp (-γ * h)) (z : E × E) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (U (mids (J := J) s ξ h γ z ω n) + 1 / 4 * ‖(run (step (J := J) s ξ h γ) z ω n).2‖ ^ 2) ∂seqL (ν.prod (stdGaussian E)) ≤
      ENNReal.ofReal (U (mid h z) + 5 / 8 * ‖z.2‖ ^ 2 +
        n * (3 / 4 * (1 - exp (-γ * h) ^ 2) * Module.finrank ℝ E + (1 / 2 + 1 / (1 - exp (-γ * h))) * (h ^ 2 * V))) := by
  have cU : Continuous U := continuous_iff_continuousAt.mpr fun x => (gr x).continuousAt
  have cs' : Continuous s := continuous_iff_continuousAt.mpr fun x => (hs x).continuousAt
  have V0 : 0 ≤ V := le_trans (div_nonneg (sum_nonneg fun i _ => mul_nonneg (w0 i) (sq_nonneg _)) (by positivity)) (hn 0)
  have k := energy_path (N₂ := V) cU U0 cs' cξ w0 w1 mz hN hν h0 γ0 M0 hM z n
  have e : {ω : ℕ → ((J → ι) × (J → ι)) × E | ∀ k < n, (mids (J := J) s ξ h γ z ω k, mids (J := J) s ξ h γ z ω (k + 1)) ∈
      Good U s w ξ (2 * Fintype.card J) M V} = Set.univ := Set.eq_univ_of_forall fun ω k _ => good_all M0 U0 gr hs hi hn _
  rw [e, Measure.restrict_univ, abs_of_nonneg V0] at k
  exact k

end energy

/-- A function with a quadratic remainder is differentiable. -/
theorem quad_deriv {f : ℝ → ℝ} {f' y C : ℝ} (h : ∀ x, |f x - f y - (x - y) * f'| ≤ C * (x - y) ^ 2) : HasDerivAt f f' y := by
  rw [hasDerivAt_iff_isLittleO]
  have a : (fun x => f x - f y - (x - y) • f') =O[nhds y] fun x => (x - y) ^ 2 :=
    Asymptotics.IsBigO.of_bound C (.of_forall fun x => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (x - y)), smul_eq_mul]; exact h x)
  have t : Filter.Tendsto (fun x => x - y) (nhds y) (nhds 0) := by
    have c : Continuous fun x : ℝ => x - y := by fun_prop
    simpa using c.tendsto y
  exact a.trans_isLittleO ((Asymptotics.isLittleO_pow_id (𝕜 := ℝ) one_lt_two).comp_tendsto t)

theorem piece (a b : ℝ) : 0 ≤ max a 0 ^ 2 - max b 0 ^ 2 - 2 * (a - b) * max b 0 ∧
    max a 0 ^ 2 - max b 0 ^ 2 - 2 * (a - b) * max b 0 ≤ (a - b) ^ 2 := by
  rcases le_total a 0 with p | p <;> rcases le_total b 0 with q | q <;> simp only [max_eq_left, max_eq_right, p, q] <;>
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr p) (sub_nonneg.mpr q), sq_nonneg a, sq_nonneg b, sq_nonneg (a - b)]

theorem s3_split (y : ℝ) : max (|y| - 1) 0 ^ 2 = max (y - 1) 0 ^ 2 + max (-y - 1) 0 ^ 2 := by
  rcases le_total 0 y with a | a
  · rw [abs_of_nonneg a, max_eq_right (show -y - 1 ≤ 0 by linarith)]; ring
  · rw [abs_of_nonpos a, max_eq_right (show y - 1 ≤ 0 by linarith)]; ring

/-- `s3` is the score of `(3/2) max(|y| - 1, 0)²`. -/
theorem s3_grad (y : ℝ) : HasDerivAt (fun y => 3 / 2 * max (|y| - 1) 0 ^ 2) (-(s3 y)) y := by
  refine quad_deriv (C := 3) fun x => ?_
  have e : min (y + 1) 0 = -max (-y - 1) 0 := by rw [← min_neg_neg]; congr 1 <;> ring
  obtain ⟨a1, a2⟩ := piece (x - 1) (y - 1)
  obtain ⟨b1, b2⟩ := piece (-x - 1) (-y - 1)
  simp only [s3_split]
  rw [s3, e, abs_le]
  constructor <;> nlinarith

/-- **Two paths that separate.** The difference of the states after `2 k` steps is `(-1)^k (2 + √3)^k` times the first difference. -/
theorem apart_vec (n : ℕ) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ z z' : ℝ × ℝ, z ≠ z' ∧ ‖z - z'‖ ≤ ε ∧ ∀ k ≤ n, F3^[2 * k] z - F3^[2 * k] z' = ((-1) ^ k * (2 + √3) ^ k) • (z - z') := by
  have q0 : 0 ≤ √3 := sqrt_nonneg 3
  have p0 : 0 < (2 + √3) ^ n := by positivity
  obtain ⟨t, ht⟩ : ∃ t, t = min (1 / 11 / (2 + √3) ^ n) (ε / (6 + 4 * √3)) := ⟨_, rfl⟩
  have t0 : 0 < t := by rw [ht]; exact lt_min (by positivity) (by positivity)
  have t1 : (2 + √3) ^ n * t ≤ 1 / 11 := by
    have : t ≤ 1 / 11 / (2 + √3) ^ n := by rw [ht]; exact min_le_left _ _
    rwa [le_div_iff₀ p0, mul_comm] at this
  have t2 : (6 + 4 * √3) * t ≤ ε := by
    have : t ≤ ε / (6 + 4 * √3) := by rw [ht]; exact min_le_right _ _
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  have d0 : ‖Gl t - Gl 0‖ = (6 + 4 * √3) * t := by
    have := Gl_dist 1 t 0 abs_one
    rwa [one_smul, one_smul, sub_zero, abs_of_pos t0] at this
  refine ⟨Gl t, Gl 0, fun h => ?_, by rw [d0]; exact t2, fun k hk => ?_⟩
  · rw [h, sub_self, norm_zero] at d0
    have : 0 < (6 + 4 * √3) * t := by positivity
    linarith
  · have k1 : (2 + √3) ^ k ≤ (2 + √3) ^ n := pow_le_pow_right₀ (by linarith) hk
    have a1 : (2 + √3) ^ k * |t| ≤ 1 / 11 := by rw [abs_of_pos t0]; exact (mul_le_mul_of_nonneg_right k1 t0.le).trans t1
    have a2 : (2 + √3) ^ k * |(0 : ℝ)| ≤ 1 / 11 := by simp
    rw [even_steps k a1, even_steps k a2]
    refine Prod.ext ?_ ?_ <;> simp only [Gl, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

end RTS.RateStay
