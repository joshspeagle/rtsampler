import RTS.Bias.NoisyChain.NoRefreshChain
import RTS.Dynamics.PolarGaussian.GaussianPolarStart
/-!
# Null sets of the kicked direction (part of `res:finiteD`(i))

For every start `u` the new direction `K(w, u)` with `w` Gaussian charges every set of directions of positive measure
(`ae_noise`). The proof uses the vector `fld u w`, a positive multiple of `K(w, u)`: every `a` that is no multiple of `u` has the
form `fld u w` (`onto`), and the image of a null set under a differentiable map of `ℝ^D` is a null set.
-/
open MeasureTheory Measure Real ProbabilityTheory Metric
open scoped RealInnerProductSpace ENNReal

namespace RTS.FinDNull
open Sampler NoisyStep

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The kick before normalization. -/
noncomputable def fld (u w : E) : E := u + (sinh ‖w‖ + (cosh ‖w‖ - 1) * ⟪u, ‖w‖⁻¹ • w⟫) • (‖w‖⁻¹ • w)

theorem fld_smul {u e : E} (e1 : ‖e‖ = 1) {δ : ℝ} (δ0 : δ ≠ 0) : fld u (δ • e) = u + (sinh δ + (cosh δ - 1) * ⟪u, e⟫) • e := by
  rw [fld, norm_smul, e1, mul_one, Real.norm_eq_abs]
  rcases lt_or_gt_of_ne δ0 with h | h
  · have k : (-δ)⁻¹ • δ • e = -e := by
      have : (-δ)⁻¹ * δ = -1 := by field_simp
      rw [smul_smul, this, neg_one_smul]
    rw [abs_of_neg h, k, inner_neg_right, sinh_neg, cosh_neg, smul_neg, ← neg_smul]
    congr 2; ring
  · have k : δ⁻¹ • δ • e = e := by rw [smul_smul, inv_mul_cancel₀ δ0, one_smul]
    rw [abs_of_pos h, k]

/-- **Every vector that is no multiple of `u` is reached.** -/
theorem onto {u a : E} (hu : ‖u‖ = 1) (ha : ∀ t : ℝ, a ≠ t • u) : ∃ w, w ≠ 0 ∧ fld u w = a := by
  obtain ⟨d, hd⟩ : ∃ d, d = a - u := ⟨_, rfl⟩
  have d0 : d ≠ 0 := by
    intro h; refine ha 1 ?_; rw [one_smul]; exact sub_eq_zero.mp (hd ▸ h)
  have n0 : 0 < ‖d‖ := norm_pos_iff.mpr d0
  obtain ⟨e, he⟩ : ∃ e, e = ‖d‖⁻¹ • d := ⟨_, rfl⟩
  have e1 : ‖e‖ = 1 := by rw [he, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n0.ne']
  have de : d = ‖d‖ • e := by rw [he, smul_smul, mul_inv_cancel₀ n0.ne', one_smul]
  have ea : a = u + ‖d‖ • e := by rw [← de, hd]; abel
  obtain ⟨m, hm⟩ : ∃ m, m = ‖d‖ := ⟨_, rfl⟩
  rw [← hm] at ea n0
  obtain ⟨c, hc⟩ : ∃ c, c = ⟪u, e⟫ := ⟨_, rfl⟩
  have c2 : c ^ 2 < 1 := by
    have h1 : |c| ≤ 1 := by rw [hc]; simpa [hu, e1] using abs_real_inner_le_norm u e
    by_contra hn
    push Not at hn
    have h2 : |c| = 1 := le_antisymm h1 (by nlinarith [abs_nonneg c, sq_abs c])
    rcases eq_or_eq_neg_of_abs_eq h2 with h2 | h2
    · have h3 : u = e := (inner_eq_one_iff_of_norm_eq_one hu e1).mp (hc ▸ h2)
      exact ha (1 + m) (by rw [ea, ← h3, add_smul, one_smul])
    · have h3 : u = -e := (inner_eq_neg_one_iff_of_norm_eq_one hu e1).mp (hc ▸ h2)
      have h4 : e = -u := by rw [h3, neg_neg]
      exact ha (1 - m) (by rw [ea, h4, sub_smul, one_smul, smul_neg, sub_eq_add_neg])
  have s0 : 0 < 1 - c ^ 2 := by linarith
  have rp : 0 < 1 + 2 * c * m + m ^ 2 := by nlinarith [sq_nonneg (m + c)]
  obtain ⟨r, hr⟩ : ∃ r, r = √(1 + 2 * c * m + m ^ 2) := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr]; exact sqrt_pos.mpr rp
  have r2 : r ^ 2 = 1 + 2 * c * m + m ^ 2 := by rw [hr, sq_sqrt rp.le]
  obtain ⟨S, hS⟩ : ∃ S, S = ((c + m) - c * r) / (1 - c ^ 2) := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = (r - c * (c + m)) / (1 - c ^ 2) := ⟨_, rfl⟩
  have CS : C ^ 2 = 1 + S ^ 2 := by
    rw [hC, hS]; field_simp
    linear_combination (1 - c ^ 2) * r2
  have C0 : 0 < C := by
    rw [hC]
    refine div_pos ?_ s0
    have : c * (c + m) < r := by
      refine lt_of_pow_lt_pow_left₀ 2 r0.le ?_
      rw [r2]
      nlinarith [sq_nonneg (c + m), mul_nonneg s0.le (sq_nonneg (c + m))]
    linarith
  have key : S + (C - 1) * c = m := by rw [hC, hS]; field_simp; ring
  have e3 : sinh (arsinh S) = S := sinh_arsinh S
  have e4 : cosh (arsinh S) = C := by rw [cosh_arsinh, ← CS, sqrt_sq C0.le]
  have δ0 : arsinh S ≠ 0 := by
    intro h
    rw [h, sinh_zero] at e3
    rw [h, cosh_zero] at e4
    rw [← e3, ← e4] at key
    linarith
  refine ⟨arsinh S • e, smul_ne_zero δ0 (norm_ne_zero_iff.mp (by rw [e1]; exact one_ne_zero)), ?_⟩
  rw [fld_smul e1 δ0, e3, e4, ← hc, key, ea]

theorem nrm_fld (u₀ u : Dir E) (w : E) : nrm u₀ (fld (u : E) w) = KK w u := by
  have h : (KK w u : E) = (ZK w u)⁻¹ • fld (u : E) w := rfl
  have z := ZK_pos w u
  have n1 : ‖(KK w u : E)‖ = 1 := unit_dir _
  have hf : fld (u : E) w ≠ 0 := by
    intro h0; rw [h, h0, smul_zero, norm_zero] at n1; exact zero_ne_one n1
  have n2 : ‖fld (u : E) w‖ = ZK w u := by
    rw [h, norm_smul, norm_inv, Real.norm_of_nonneg z.le] at n1
    field_simp at n1; exact n1
  apply Subtype.ext
  rw [nrm_coe hf, n2, h]

theorem diff_fld (u : E) : DifferentiableOn ℝ (fld u) {w | w ≠ 0} := by
  intro w hw
  have hw : w ≠ 0 := hw
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  have h1 : DifferentiableAt ℝ (fun w : E => ‖w‖) w := differentiableAt_id.norm ℝ hw
  have h2 : DifferentiableAt ℝ (fun w : E => ‖w‖⁻¹ • w) w := (h1.inv hn).smul differentiableAt_id
  have h3 : DifferentiableAt ℝ (fun w : E => ⟪u, ‖w‖⁻¹ • w⟫) w := (differentiableAt_const u).inner ℝ h2
  exact ((differentiableAt_const u).add ((h1.sinh.add ((h1.cosh.sub_const 1).mul h3)).smul h2)).differentiableWithinAt

end

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem ac : (volume : Measure E) ≪ stdGaussian E := by
  rw [← GaussianStart.withDensity_L0]
  exact withDensity_absolutelyContinuous' (GaussianStart.measurable_L0.neg.exp.ennreal_ofReal.aemeasurable)
    (.of_forall fun x => by simpa using exp_pos _)

/-- A property of almost all values of a differentiable map holds almost everywhere on its image. -/
theorem ae_image {f : E → E} {S : Set E} (hf : DifferentiableOn ℝ f S) {p : E → Prop} (h : ∀ᵐ w ∂(volume : Measure E), p (f w)) :
    volume (f '' S ∩ {a | ¬p a}) = 0 := by
  have h1 : volume (S ∩ {w | ¬p (f w)}) = 0 := measure_mono_null Set.inter_subset_right h
  have h2 := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume (hf.mono Set.inter_subset_left) h1
  refine measure_mono_null ?_ h2
  rintro _ ⟨⟨w, hw, rfl⟩, hp⟩
  exact ⟨w, ⟨hw, hp⟩, rfl⟩

theorem ae_dir (hE : 2 ≤ Module.finrank ℝ E) (u₀ u : Dir E) {p : Dir E → Prop} (h : ∀ᵐ w ∂(volume : Measure E), p (KK w u)) :
    ∀ᵐ a ∂(volume : Measure E), p (nrm u₀ a) := by
  have h1 := ae_image (diff_fld (u : E)) (p := fun a => p (nrm u₀ a)) (h.mono fun w hw => by rw [nrm_fld]; exact hw)
  have u0 : (u : E) ≠ 0 := norm_ne_zero_iff.mp (by rw [unit_dir]; exact one_ne_zero)
  have h2 : volume ((Submodule.span ℝ {(u : E)} : Submodule ℝ E) : Set E) = 0 := by
    refine addHaar_submodule volume _ fun ht => ?_
    have := finrank_span_singleton (K := ℝ) u0
    rw [ht, finrank_top] at this; omega
  refine measure_mono_null ?_ (measure_union_null h1 h2)
  intro a ha
  by_cases hs : a ∈ Submodule.span ℝ {(u : E)}
  · exact Or.inr hs
  · obtain ⟨w, hw, e⟩ := onto (unit_dir u) fun t (ht : a = t • (u : E)) =>
      hs (by rw [ht]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
    exact Or.inl ⟨⟨w, hw, e⟩, ha⟩

/-- **The kicked direction charges every set of directions of positive measure.** -/
theorem ae_noise (hE : 2 ≤ Module.finrank ℝ E) {τ : ℝ} (τ0 : τ ≠ 0) (c : E) (u₀ u : Dir E) {p : Dir E → Prop}
    (h : ∀ᵐ ζ ∂stdGaussian E, p (KK (c + τ • ζ) u)) : ∀ᵐ a ∂(volume : Measure E), p (nrm u₀ a) := by
  refine ae_dir hE u₀ u ?_
  have h1 : ∀ᵐ ζ ∂(volume : Measure E), p (KK (c + τ • ζ) u) := ac.ae_le h
  have df : DifferentiableOn ℝ (fun ζ : E => c + τ • ζ) Set.univ := by fun_prop
  have h2 := ae_image df (p := fun w => p (KK w u)) h1
  refine measure_mono_null ?_ h2
  intro w hw
  exact ⟨⟨τ⁻¹ • (w - c), trivial, by simp only; rw [smul_smul, mul_inv_cancel₀ τ0, one_smul]; abel⟩, hw⟩

end RTS.FinDNull
