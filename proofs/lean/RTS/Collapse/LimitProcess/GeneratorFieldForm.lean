import RTS.Collapse.IsotropicNoise.DensityUniqueness

/-!
# The noise operator in the words `V_i V_j` and `u_i V_j` (paper: `thm:aniso`, `prop:directional`)

`V_a = (P_u a)·∇_u`, `V_i = V_{e_i}`, `C = K Kᵀ`, `γ' = c² τ² / 2`.

* `gen_words`: the generator of the limit is `u·∇_x + c P_u s·∇_u + γ' ∑ C_ij (V_i V_j + (1 - 2 λ) u_i V_j)`.
* `gen_half`: for the exact kick, `λ = 1/2`, it is `u·∇_x + c P_u s·∇_u + γ' ∑ C_ij V_i V_j`.
* `word_ibp`: `E[φ V_a V_b ψ] = -E[V_a φ V_b ψ] + (D - 1) E[(u·a) φ V_b ψ]` under the uniform law.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace RTS.ExAnisoForm

open Sampler AnisoKick AnisoGenerator AnisoStationary AnisoInvariance AnisoForm AnisoDirectional

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The first-order words add up to the derivative along `P_u C u`. -/
theorem first_word (K : E →L[ℝ] E) (g : E → ℝ) (u : E) :
    ∑ i, ∑ j, ⟪stdOrthonormalBasis ℝ E i, cov K (stdOrthonormalBasis ℝ E j)⟫ *
      (⟪u, stdOrthonormalBasis ℝ E i⟫ * tang (stdOrthonormalBasis ℝ E j) g u) = tang (cov K u) g u := by
  let b := stdOrthonormalBasis ℝ E
  have h1 : ∀ j, ⟪b j, cov K u⟫ = ∑ i, ⟪b i, cov K (b j)⟫ * ⟪u, b i⟫ := fun j => by
    have h2 : ⟪b j, cov K u⟫ = ⟪cov K (b j), u⟫ := (cov_symm K (b j) u).symm
    rw [h2, ← b.sum_inner_mul_inner]
    exact sum_congr rfl fun i _ => by rw [real_inner_comm (b i) (cov K (b j)), real_inner_comm u (b i)]
  have h3 : tang (cov K u) g u = ∑ j, ⟪b j, cov K u⟫ * tang (b j) g u := by
    conv_lhs => rw [← b.sum_repr' (cov K u)]
    rw [tang_sum]
    exact sum_congr rfl fun j _ => tang_smul _ _ _ _
  rw [h3, Finset.sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [h1, sum_mul]
  exact sum_congr rfl fun i _ => by ring

/-- The same derivative in terms of the columns `K e_l`. -/
theorem first_columns (K : E →L[ℝ] E) (g : E → ℝ) (u : E) :
    ∑ l, ⟪u, K (stdOrthonormalBasis ℝ E l)⟫ * tang (K (stdOrthonormalBasis ℝ E l)) g u = tang (cov K u) g u := by
  have e2 : cov K u = ∑ j, ⟪u, K (stdOrthonormalBasis ℝ E j)⟫ • K (stdOrthonormalBasis ℝ E j) := by
    change K (ContinuousLinearMap.adjoint K u) = _
    conv_lhs => rw [← (stdOrthonormalBasis ℝ E).sum_repr' (ContinuousLinearMap.adjoint K u)]
    rw [_root_.map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_smul, ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
  rw [e2, tang_sum]
  exact (sum_congr rfl fun j _ => tang_smul _ _ _ _).symm

/-- The second-order words in terms of the columns `K e_l`. -/
theorem second_word (K : E →L[ℝ] E) {g : E → ℝ} (hg : ContDiff ℝ 2 g) (u : E) :
    ∑ l, tang (K (stdOrthonormalBasis ℝ E l)) (tang (K (stdOrthonormalBasis ℝ E l)) g) u =
      ∑ i, ∑ j, ⟪stdOrthonormalBasis ℝ E i, cov K (stdOrthonormalBasis ℝ E j)⟫ *
        tang (stdOrthonormalBasis ℝ E i) (tang (stdOrthonormalBasis ℝ E j) g) u := by
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = ((Module.finrank ℝ E - 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  have h := dirGen_cov K hg 1 u
  have h1 : 2 * 1 * dirGen (fun j => K (stdOrthonormalBasis ℝ E j)) g u =
      ∑ l, tang (K (stdOrthonormalBasis ℝ E l)) (tang (K (stdOrthonormalBasis ℝ E l)) g) u - n * tang (cov K u) g u := by
    rw [← first_columns, dirGen, ← hn, mul_sum, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun l _ => by ring
  have h2 : noiseDir 1 (cov K) g u =
      ∑ i, ∑ j, ⟪stdOrthonormalBasis ℝ E i, cov K (stdOrthonormalBasis ℝ E j)⟫ *
        tang (stdOrthonormalBasis ℝ E i) (tang (stdOrthonormalBasis ℝ E j) g) u - n * tang (cov K u) g u := by
    rw [← first_word, noiseDir, ← hn, one_mul, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [h1, h2] at h
  linarith

/-- `thm:aniso`: the generator of the limit in the words of the paper. -/
theorem gen_words (lam c τ : ℝ) (s : E → E) (K : E → E →L[ℝ] E) {f : E × E → ℝ} (hf : ContDiff ℝ 2 f) (z : Phase E) :
    gen lam c τ s K f (up z) =
      fderiv ℝ f (up z) ((z.2 : E), 0) + c * fderiv ℝ f (up z) (0, proj (z.2 : E) (s z.1)) +
        (c * τ) ^ 2 / 2 * ∑ i, ∑ j, ⟪stdOrthonormalBasis ℝ E i, cov (K z.1) (stdOrthonormalBasis ℝ E j)⟫ *
          (tang (stdOrthonormalBasis ℝ E i) (tang (stdOrthonormalBasis ℝ E j) fun v => f (z.1, v)) (z.2 : E) +
            (1 - 2 * lam) * (⟪(z.2 : E), stdOrthonormalBasis ℝ E i⟫ *
              tang (stdOrthonormalBasis ℝ E j) (fun v => f (z.1, v)) (z.2 : E))) := by
  have hu := norm_dir z.2
  have c1 : ContDiff ℝ 1 f := hf.of_le one_le_two
  have cg : ContDiff ℝ 2 fun v => f (z.1, v) := hf.comp (contDiff_const.prodMk contDiff_id)
  have h1 : gen lam c τ s K f (up z) = fderiv ℝ f (up z) ((z.2 : E), 0) + c * fderiv ℝ f (up z) (0, proj (z.2 : E) (s z.1)) +
      noise lam c τ (K z.1) f (up z) := genF_split _ _ _ _ _ _ _
  rw [h1, noise]
  congr 2
  have h2 : ∀ a : E, 2 * fderiv ℝ f (up z) (0, quad lam (z.2 : E) a) +
      fderiv ℝ (fderiv ℝ f) (up z) (0, proj (z.2 : E) a) (0, proj (z.2 : E) a) =
      tang a (tang a fun v => f (z.1, v)) (z.2 : E) + (1 - 2 * lam) * (⟪(z.2 : E), a⟫ * tang a (fun v => f (z.1, v)) (z.2 : E)) :=
    fun a => by
      have e1 : ((0 : E), quad lam (z.2 : E) a) = (-(‖proj (z.2 : E) a‖ ^ 2 / 2)) • ((0 : E), (z.2 : E)) -
          (lam * ⟪(z.2 : E), a⟫) • ((0 : E), proj (z.2 : E) a) := Prod.ext (by simp) (by simp [quad])
      have e2 : tang a (fun v => f (z.1, v)) (z.2 : E) = fderiv ℝ f (up z) (0, proj (z.2 : E) a) := slice_fderiv c1 _ _ _
      rw [tang_tang cg _ hu, slice_second hf, slice_fderiv c1, slice_fderiv c1, e2]
      simp only [up]
      rw [e1, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      ring
  simp only [up] at h2 ⊢
  simp only [h2]
  rw [sum_add_distrib, second_word _ cg, ← mul_sum, first_columns, ← first_word, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by ring

/-- The generator for the exact kick. -/
theorem gen_half (c τ : ℝ) (s : E → E) (K : E → E →L[ℝ] E) {f : E × E → ℝ} (hf : ContDiff ℝ 2 f) (z : Phase E) :
    gen (1 / 2) c τ s K f (up z) =
      fderiv ℝ f (up z) ((z.2 : E), 0) + c * fderiv ℝ f (up z) (0, proj (z.2 : E) (s z.1)) +
        (c * τ) ^ 2 / 2 * ∑ i, ∑ j, ⟪stdOrthonormalBasis ℝ E i, cov (K z.1) (stdOrthonormalBasis ℝ E j)⟫ *
          tang (stdOrthonormalBasis ℝ E i) (tang (stdOrthonormalBasis ℝ E j) fun v => f (z.1, v)) (z.2 : E) := by
  rw [gen_words _ _ _ _ _ hf]
  simp only [show (1 : ℝ) - 2 * (1 / 2) = 0 by norm_num, zero_mul, add_zero]

variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- `prop:directional`(i): integration by parts of one word. -/
theorem word_ibp (a b : E) {φ ψ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (hψ : ContDiff ℝ 2 ψ) :
    ∫ u : Dir E, φ u * tang a (tang b ψ) u ∂unif E = -∫ u : Dir E, tang a φ u * tang b ψ u ∂unif E +
      ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * ∫ u : Dir E, ⟪(u : E), a⟫ * φ u * tang b ψ u ∂unif E := by
  have t1 : ContDiff ℝ 1 (tang b ψ) := contDiff_tang (n := 1) _ (by rw [one_add_one_eq_two]; exact hψ)
  have c0 := hφ.continuous
  have c1 := t1.continuous
  have c2 : Continuous (tang a φ) := (contDiff_tang (n := 0) _ (by simpa using hφ)).continuous
  have c3 : Continuous (tang a (tang b ψ)) := (contDiff_tang (n := 0) _ (by simpa using t1)).continuous
  have h1 := ibp a (hφ.mul t1)
  have e : ∀ u : Dir E, tang a (fun v => φ v * tang b ψ v) u = φ u * tang a (tang b ψ) u + tang a φ u * tang b ψ u := fun u => by
    rw [AnisoDensity.tang_mul _ hφ t1]; ring
  have j1 : Integrable (fun u : Dir E => φ u * tang a (tang b ψ) u) (unif E) := int_unif (c0.mul c3)
  have j2 : Integrable (fun u : Dir E => tang a φ u * tang b ψ u) (unif E) := int_unif (c2.mul c1)
  simp only [e] at h1
  rw [integral_add j1 j2] at h1
  have e2 : ∀ u : Dir E, ⟪(u : E), a⟫ * (φ u * tang b ψ u) = ⟪(u : E), a⟫ * φ u * tang b ψ u := fun u => by ring
  simp only [e2] at h1
  linarith

end RTS.ExAnisoForm
