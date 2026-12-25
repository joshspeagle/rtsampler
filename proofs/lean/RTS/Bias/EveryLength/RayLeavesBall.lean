import RTS.Bias.EveryLength.LeastEnergyPolygons
import RTS.Bias.EveryLength.PolygonEdgeAgainstFlow
import RTS.Bias.RadialTargets.CleanBiasGaussian

/-!
# From every point and for every ball some ray leaves the ball

The rays are the solutions of `x' = u`, `u' = P_u F(x)`, `|u| = 1`, with a locally Lipschitz field `F = ∇V`. For `F = -c ∇L` the potential is `V = -c L`. There is no condition on the
growth of `L`. The direction may depend on the radius `R`.

* `leave_pot`, `leave`: for every `x` and every `R` there is a direction `u` such that the ray from `(x, u)` reaches a point of norm at least `R`.
* `leave_ray`: the same in terms of solutions of the differential equation.
* `leave_fl`: the same for the flow `fl L` of a target with `Tame L`.
* `leave_multiple`: the ray is at a point of norm at least `R` also after an even number of trajectories of the length `T`.

The proof takes polygons of least energy for the weight `a = exp(2 V)` (`LeavPoly.polygon`), which follow rays (`LeavStep.chain`).
-/

open Real Set Metric Filter Topology
open scoped RealInnerProductSpace

namespace RTS.LeavMain

open Sampler FlowMap ShadowThm ShadowDensity BiasTame BiasSource

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section
variable [Nontrivial E]

/-- For a locally Lipschitz gradient field `F = ∇V` some ray from `x` reaches a point of norm at least `R`. -/
theorem leave_pot {F : E → E} {V : E → ℝ} (hF : LocallyLipschitz F) (hV : ∀ y, HasGradientAt V (F y) y) (x : E) (R : ℝ) :
    ∃ u : Dir E, ∃ t, 0 ≤ t ∧ R ≤ ‖(flow F t (x, u)).1‖ := by
  -- the weight
  have ha : ∀ y, HasGradientAt (fun y => exp (2 * V y)) ((2 * exp (2 * V y)) • F y) y := fun y => by
    have h := ((hV y).hasFDerivAt.const_mul 2).exp
    rw [hasGradientAt_iff_hasFDerivAt]
    convert h using 1
    rw [map_smul, smul_smul, mul_comm]
  -- the ball
  obtain ⟨R₁, hR₁⟩ : ∃ R₁, R₁ = max R ‖x‖ + 1 := ⟨_, rfl⟩
  have hx : ‖x‖ < R₁ := by rw [hR₁]; linarith [le_max_right R ‖x‖]
  have hR : R + 1 ≤ R₁ := by rw [hR₁]; linarith [le_max_left R ‖x‖]
  obtain ⟨B, B0, hB⟩ := LeavPoly.polygon (fun y => exp_pos _) ha hx
  obtain ⟨A, δ, A0, δ0, hA⟩ := LeavStep.chain hF R₁ √B
  -- the number of edges
  obtain ⟨N, hN⟩ := exists_nat_gt (max (B / δ ^ 2) (A * B))
  have N1 : B / δ ^ 2 < N := (le_max_left _ _).trans_lt hN
  have N2 : A * B < N := (le_max_right _ _).trans_lt hN
  have N0 : (0 : ℝ) < N := (by positivity : (0 : ℝ) < B / δ ^ 2).trans N1
  obtain ⟨m, p, hm, p0, pm, hp, hin, hs, heq⟩ := hB N (by exact_mod_cast N0)
  have hB' : B / N ≤ δ ^ 2 := by
    rw [div_lt_iff₀ (by positivity)] at N1
    rw [div_le_iff₀ N0]; linarith
  have hd : ∀ k ≤ m, ‖p (k + 1) - p k‖ ≤ δ := fun k hk => by
    have h1 : ‖p (k + 1) - p k‖ ^ 2 ≤ ∑ k ∈ Finset.range (m + 1), ‖p (k + 1) - p k‖ ^ 2 :=
      Finset.single_le_sum (f := fun k => ‖p (k + 1) - p k‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr (by omega))
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) δ0.le two_ne_zero).mp (h1.trans (hs.trans hB'))
  have hT : ∑ k ∈ Finset.range (m + 1), ‖p (k + 1) - p k‖ ≤ √B := by
    refine le_sqrt_of_sq_le ((sq_sum_le_card_mul_sum_sq (s := Finset.range (m + 1)) (f := fun k => ‖p (k + 1) - p k‖)).trans ?_)
    rw [Finset.card_range]
    have h1 : ((m + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hm
    calc ((m + 1 : ℕ) : ℝ) * ∑ k ∈ Finset.range (m + 1), ‖p (k + 1) - p k‖ ^ 2 ≤ N * (B / N) :=
          mul_le_mul h1 hs (Finset.sum_nonneg fun _ _ => sq_nonneg _) N0.le
      _ = B := by field_simp
  have hl : p (m + 1) ≠ p m := fun h => (hin m le_rfl).ne (h ▸ pm)
  obtain ⟨u, hu⟩ := hA (fun k => exp (2 * V (p k))) p m (fun _ => exp_pos _) hp hl hd hT heq
  refine ⟨u, ∑ k ∈ Finset.range (m + 1), ‖p (k + 1) - p k‖, Finset.sum_nonneg fun k _ => norm_nonneg _, ?_⟩
  rw [p0] at hu
  have h1 : A * ∑ k ∈ Finset.range (m + 1), ‖p (k + 1) - p k‖ ^ 2 ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left hs A0).trans ?_
    rw [← mul_div_assoc, div_le_one N0]; exact N2.le
  have h2 := norm_sub_norm_le (p (m + 1)) (flow F (∑ k ∈ Finset.range (m + 1), ‖p (k + 1) - p k‖) (x, u)).1
  rw [norm_sub_rev, pm] at h2
  linarith

omit [Nontrivial E] in
/-- For `L` in `C²` the field `-c ∇L` is locally Lipschitz and has the potential `-c L`. -/
theorem grad_field {L : E → ℝ} (hL : ContDiff ℝ 2 L) (c : ℝ) :
    LocallyLipschitz (fun y => -(c • gradient L y)) ∧ ∀ y, HasGradientAt (fun y => -c * L y) (-(c • gradient L y)) y := by
  have h1 : ContDiff ℝ 1 fun y => -(gradient L y) := contDiff_score hL (by norm_num)
  have h2 : (fun y => -(c • gradient L y)) = fun y => c • -(gradient L y) := by funext y; rw [smul_neg]
  refine ⟨by rw [h2]; exact (h1.const_smul c).locallyLipschitz, fun y => ?_⟩
  have h := ((hL.differentiable (by norm_num)) y).hasGradientAt.hasFDerivAt.const_mul (-c)
  rw [hasGradientAt_iff_hasFDerivAt]
  convert h using 1
  rw [← neg_smul, map_smul]

/-- **For every ball some ray leaves it.** Let `L` be twice continuously differentiable and `F = -c ∇L`. For every `x` and every `R` there is a direction `u` such that the ray from `(x, u)` reaches a
point of norm at least `R`. -/
theorem leave {L : E → ℝ} (hL : ContDiff ℝ 2 L) (c : ℝ) :
    ∀ (x : E) (R : ℝ), ∃ u : Dir E, ∃ t, 0 ≤ t ∧ R ≤ ‖(flow (fun y => -(c • gradient L y)) t (x, u)).1‖ :=
  leave_pot (grad_field hL c).1 (grad_field hL c).2

/-- The same in terms of solutions of `x' = u`, `u' = P_u F(x)`. -/
theorem leave_ray {L : E → ℝ} (hL : ContDiff ℝ 2 L) (c : ℝ) (x : E) (R : ℝ) :
    ∃ γ : ℝ → Phase E, IsRay (fun y => -(c • gradient L y)) γ ∧ (γ 0).1 = x ∧ ∃ t, 0 ≤ t ∧ R ≤ ‖(γ t).1‖ := by
  obtain ⟨u, t, t0, ht⟩ := leave hL c x R
  have hF := (grad_field hL c).1
  exact ⟨fun t => flow (fun y => -(c • gradient L y)) t (x, u), isRay_flow hF _, congrArg Prod.fst (flow_zero hF (x, u)), t, t0, ht⟩

variable [MeasurableSpace E] [BorelSpace E] {L : E → ℝ} {m b M Γ γ : ℝ}

/-- The same for the flow of a regular target. -/
theorem leave_fl (h : Tame L m b M Γ γ) : ∀ (x : E) (R : ℝ), ∃ u : Dir E, ∃ t, 0 ≤ t ∧ R ≤ ‖(fl L t (x, u)).1‖ := by
  have e : (fun y => -((cod E : ℝ)⁻¹ • gradient L y)) = fld (scr L) := by funext y; rw [fld, scr, smul_neg]
  have := leave (h.smooth.of_le (by norm_num)) (cod E : ℝ)⁻¹
  rwa [e] at this

/-- The ray is at a point of norm at least `R` also after an even number of trajectories of the length `T`. -/
theorem leave_multiple (h : Tame L m b M Γ γ) {T : ℝ} (hT : 0 < T) (x : E) (R : ℝ) :
    ∃ u : Dir E, ∃ k : ℕ, Even k ∧ R ≤ ‖(fl L (k * T) (x, u)).1‖ := by
  obtain ⟨u, t, t0, ht⟩ := leave_fl h x (R + 2 * T)
  have T2 : 0 < 2 * T := by positivity
  refine ⟨u, 2 * ⌊t / (2 * T)⌋₊, even_two_mul _, ?_⟩
  have f1 : ⌊t / (2 * T)⌋₊ * (2 * T) ≤ t := (le_div_iff₀ T2).mp (Nat.floor_le (by positivity))
  have f2 : t < (⌊t / (2 * T)⌋₊ + 1) * (2 * T) := (div_lt_iff₀ T2).mp (Nat.lt_floor_add_one _)
  obtain ⟨s, hs⟩ : ∃ s, s = ((2 * ⌊t / (2 * T)⌋₊ : ℕ) : ℝ) * T := ⟨_, rfl⟩
  have hs' : s = ⌊t / (2 * T)⌋₊ * (2 * T) := by rw [hs]; push_cast; ring
  rw [← hs]
  have h1 := disp_flow (fld_lip h) (t - s) (fl L s (x, u))
  rw [fl, ← flow_add (fld_lip h), add_sub_cancel, abs_of_nonneg (by rw [hs']; linarith)] at h1
  have h2 := norm_sub_norm_le (flow (fld (scr L)) t (x, u)).1 (flow (fld (scr L)) s (x, u)).1
  rw [fl] at ht ⊢
  rw [hs'] at h1
  rw [hs'] at h2 ⊢
  linarith

end

/-! ### The conditions can hold -/

example : ∀ (x : EuclideanSpace ℝ (Fin 3)) (R : ℝ), ∃ u : Dir (EuclideanSpace ℝ (Fin 3)), ∃ t, 0 ≤ t ∧
    R ≤ ‖(flow (fun y => -((1 / 2 : ℝ) • gradient (fun y : EuclideanSpace ℝ (Fin 3) => ‖y‖ ^ 2) y)) t (x, u)).1‖ :=
  leave (contDiff_norm_sq ℝ) _

example (x : EuclideanSpace ℝ (Fin 3)) (R : ℝ) :
    ∃ u : Dir (EuclideanSpace ℝ (Fin 3)), ∃ k : ℕ, Even k ∧ R ≤ ‖(fl GaussianStart.L0 (k * 1) (x, u)).1‖ :=
  leave_multiple BiasGauss.tame_L0 one_pos x R

end RTS.LeavMain
