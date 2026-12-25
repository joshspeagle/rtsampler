import Mathlib

/-!
# The sum of the norms of the first `k` derivatives at a point (paper: `lem:poisson`)
-/

open Finset
open scoped ContDiff

namespace RTS.DerivNorm

variable {Z F G H : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- `∑_{i ≤ k} ‖Dⁱ f(w)‖`. -/
noncomputable def dn (k : ℕ) (f : Z → F) (w : Z) : ℝ :=
  ∑ i ∈ range (k + 1), ‖iteratedFDeriv ℝ i f w‖

theorem dn_nonneg (k : ℕ) (f : Z → F) (w : Z) : 0 ≤ dn k f w := sum_nonneg fun _ _ => norm_nonneg _

theorem le_dn {i k : ℕ} (h : i ≤ k) (f : Z → F) (w : Z) : ‖iteratedFDeriv ℝ i f w‖ ≤ dn k f w :=
  single_le_sum (f := fun i => ‖iteratedFDeriv ℝ i f w‖) (fun _ _ => norm_nonneg _)
    (mem_range.mpr (Nat.lt_succ_of_le h))

theorem norm_le_dn (k : ℕ) (f : Z → F) (w : Z) : ‖f w‖ ≤ dn k f w := by
  simpa using le_dn (Nat.zero_le k) f w

theorem dn_mono {k l : ℕ} (h : k ≤ l) (f : Z → F) (w : Z) : dn k f w ≤ dn l f w :=
  sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ h)) fun _ _ _ => norm_nonneg _

theorem dn_le {k : ℕ} {f : Z → F} {w : Z} {B : ℝ} (h : ∀ i ≤ k, ‖iteratedFDeriv ℝ i f w‖ ≤ B) :
    dn k f w ≤ (k + 1) * B := by
  have := sum_le_card_nsmul (range (k + 1)) _ B fun i hi =>
    h i (Nat.lt_succ_iff.mp (mem_range.mp hi))
  simpa [dn] using this

theorem ca {f : Z → F} (hf : ContDiff ℝ ∞ f) (i : ℕ) (w : Z) : ContDiffAt ℝ i f w :=
  hf.contDiffAt.of_le (by exact_mod_cast le_top)

theorem dn_add {f g : Z → F} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (k : ℕ) (w : Z) :
    dn k (fun x => f x + g x) w ≤ dn k f w + dn k g w := by
  rw [dn, dn, dn, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have := iteratedFDeriv_add_apply (ca hf i w) (ca hg i w)
  change ‖iteratedFDeriv ℝ i (f + g) w‖ ≤ _
  rw [this]; exact norm_add_le _ _

theorem dn_smul {f : Z → F} (hf : ContDiff ℝ ∞ f) (r : ℝ) (k : ℕ) (w : Z) :
    dn k (fun x => r • f x) w = |r| * dn k f w := by
  rw [dn, dn, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_const_smul_apply' (ca hf i w), norm_smul, Real.norm_eq_abs]

theorem dn_neg {f : Z → F} (hf : ContDiff ℝ ∞ f) (k : ℕ) (w : Z) :
    dn k (fun x => -f x) w = dn k f w := by
  have := dn_smul hf (-1) k w
  simpa using this

theorem dn_sub {f g : Z → F} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (k : ℕ) (w : Z) :
    dn k (fun x => f x - g x) w ≤ dn k f w + dn k g w := by
  simp only [sub_eq_add_neg]
  exact (dn_add hf hg.neg k w).trans (by rw [dn_neg hg])

theorem dn_sum {ι : Type*} (u : Finset ι) {f : ι → Z → F} (hf : ∀ j ∈ u, ContDiff ℝ ∞ (f j)) (k : ℕ)
    (w : Z) : dn k (fun x => ∑ j ∈ u, f j x) w ≤ ∑ j ∈ u, dn k (f j) w := by
  simp only [dn]
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [iteratedFDeriv_sum fun j hj => (hf j hj).of_le (by exact_mod_cast le_top), Finset.sum_apply]
  exact norm_sum_le _ _

theorem dn_bilinear (B : F →L[ℝ] G →L[ℝ] H) (hB : ‖B‖ ≤ 1) {f : Z → F} {g : Z → G}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (k : ℕ) (w : Z) :
    dn k (fun x => B (f x) (g x)) w ≤ (k + 1) * 2 ^ k * (dn k f w * dn k g w) := by
  rw [mul_assoc]
  refine dn_le fun i hi => ?_
  refine (B.norm_iteratedFDeriv_le_of_bilinear_of_le_one hf hg w (n := i)
    (by exact_mod_cast le_top) hB).trans ?_
  have hp := mul_nonneg (dn_nonneg k f w) (dn_nonneg k g w)
  calc _ ≤ ∑ j ∈ range (i + 1), (i.choose j : ℝ) * (dn k f w * dn k g w) := by
        refine sum_le_sum fun j hj => ?_
        rw [mul_assoc]
        have hj := Nat.lt_succ_iff.mp (mem_range.mp hj)
        gcongr
        · exact dn_nonneg k f w
        · exact le_dn (hj.trans hi) f w
        · exact le_dn ((Nat.sub_le _ _).trans hi) g w
    _ = 2 ^ i * (dn k f w * dn k g w) := by
        rw [← sum_mul]; congr 1; exact_mod_cast Nat.sum_range_choose i
    _ ≤ _ := by gcongr; norm_num

theorem dn_mul {f g : Z → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (k : ℕ) (w : Z) :
    dn k (fun x => f x * g x) w ≤ (k + 1) * 2 ^ k * (dn k f w * dn k g w) :=
  dn_bilinear (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.opNorm_mul_le ℝ ℝ) hf hg k w

theorem dn_exp {f : Z → ℝ} (hf : ContDiff ℝ ∞ f) (k : ℕ) (w : Z) :
    dn k (fun x => Real.exp (f x)) w ≤ (k + 1) * k.factorial * (Real.exp (f w) * (1 + dn k f w) ^ k) := by
  rw [mul_assoc]
  refine dn_le fun i hi => ?_
  have h1 : 1 ≤ 1 + dn k f w := by linarith [dn_nonneg k f w]
  have := norm_iteratedFDeriv_comp_le (g := Real.exp) (f := f) (n := i) (N := ∞) (𝕜 := ℝ)
    Real.contDiff_exp hf (by exact_mod_cast le_top) w (C := Real.exp (f w)) (D := 1 + dn k f w)
    (fun j _ => by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, Real.iter_deriv_exp,
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)])
    (fun j hj hj' => (le_dn (hj'.trans hi) f w).trans ((by linarith : dn k f w ≤ 1 + dn k f w).trans
      (le_self_pow₀ h1 (by omega))))
  refine this.trans ?_
  rw [mul_assoc]
  gcongr

theorem dn_linear (L : Z →L[ℝ] F) (k : ℕ) (w : Z) : dn k (fun x => L x) w ≤ ‖L‖ * (1 + ‖w‖) := by
  have h2 : ∀ i, ‖iteratedFDeriv ℝ (i + 2) (fun x => L x) w‖ = 0 := fun i => by
    rw [← norm_iteratedFDeriv_fderiv]
    have : fderiv ℝ (fun x => L x) = fun _ => L := funext fun x => L.fderiv
    rw [this, iteratedFDeriv_succ_const]; simp
  have h1 : ‖iteratedFDeriv ℝ 1 (fun x => L x) w‖ = ‖L‖ := by
    rw [norm_iteratedFDeriv_one]; exact congrArg norm L.fderiv
  have h0 : ‖iteratedFDeriv ℝ 0 (fun x => L x) w‖ ≤ ‖L‖ * ‖w‖ := by
    rw [norm_iteratedFDeriv_zero]; exact L.le_opNorm w
  rcases k with _ | k
  · simp only [dn, zero_add, sum_range_one]
    nlinarith [norm_nonneg L]
  · rw [dn, sum_range_succ', sum_range_succ', sum_eq_zero fun i _ => h2 i]
    simp only [zero_add, h1]; linarith

/-- Increments of a map whose derivatives of order one and higher are bounded. -/
theorem dn_increment {s : F → G} (hs : ContDiff ℝ ∞ s) {S : ℕ → ℝ}
    (hS : ∀ i, 1 ≤ i → ∀ x, ‖iteratedFDeriv ℝ i s x‖ ≤ S i) (A : Z →L[ℝ] F) {M : ℝ} (hA : ‖A‖ ≤ M)
    (x : F) (k : ℕ) (w : Z) :
    dn k (fun w => s (x + A w) - s x) w ≤ (∑ i ∈ range (k + 1), S (i + 1) * M ^ (i + 1)) * (1 + ‖w‖) := by
  have M0 := (norm_nonneg A).trans hA
  have S0 : ∀ i, 0 ≤ S (i + 1) := fun i => (norm_nonneg _).trans (hS (i + 1) (by omega) 0)
  have c1 : ContDiff ℝ ∞ fun y => s (x + y) := hs.comp (contDiff_const.add contDiff_id)
  have cf : ContDiff ℝ ∞ fun w => s (x + A w) := c1.comp A.contDiff
  have h0 : ‖s (x + A w) - s x‖ ≤ S 1 * M * ‖w‖ := by
    have := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := s) (C := S 1)
      (fun y _ => hs.differentiable (by simp) y) (fun y _ => by
        rw [← norm_iteratedFDeriv_one]; exact hS 1 le_rfl y) (Set.mem_univ x) (Set.mem_univ (x + A w))
    rw [add_sub_cancel_left] at this
    refine this.trans ?_
    rw [mul_assoc]
    have := S0 0
    gcongr
    exact (A.le_opNorm w).trans (by gcongr)
  have h1 : ∀ i, ‖iteratedFDeriv ℝ (i + 1) (fun w => s (x + A w) - s x) w‖ ≤ S (i + 1) * M ^ (i + 1) := by
    intro i
    have e1 := iteratedFDeriv_sub_apply (𝕜 := ℝ) (i := i + 1) (x := w) (ca cf (i + 1) w)
      (ca (contDiff_const (c := s x)) (i + 1) w)
    have e2 : iteratedFDeriv ℝ (i + 1) (fun w => s (x + A w) - s x) w =
        iteratedFDeriv ℝ (i + 1) (fun w => s (x + A w)) w := by
      refine Eq.trans e1 ?_
      rw [iteratedFDeriv_succ_const]; simp
    have e3 := A.iteratedFDeriv_comp_right c1 w (i := i + 1) (by exact_mod_cast le_top)
    rw [e2]
    change ‖iteratedFDeriv ℝ (i + 1) ((fun y => s (x + y)) ∘ A) w‖ ≤ _
    rw [e3, iteratedFDeriv_comp_add_left]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [prod_const, card_univ, Fintype.card_fin]
    have := S0 i
    gcongr
    exact hS (i + 1) (by omega) _
  have w0 := norm_nonneg w
  have T0 : ∀ i, 0 ≤ S (i + 1) * M ^ (i + 1) := fun i => mul_nonneg (S0 i) (by positivity)
  rw [dn, sum_range_succ']
  have a1 : ∑ i ∈ range k, ‖iteratedFDeriv ℝ (i + 1) (fun w => s (x + A w) - s x) w‖ ≤
      ∑ i ∈ range (k + 1), S (i + 1) * M ^ (i + 1) :=
    (sum_le_sum fun i _ => h1 i).trans (sum_le_sum_of_subset_of_nonneg
      (range_mono k.le_succ) fun i _ _ => T0 i)
  have a2 : S 1 * M ≤ ∑ i ∈ range (k + 1), S (i + 1) * M ^ (i + 1) := by
    have := single_le_sum (f := fun i => S (i + 1) * M ^ (i + 1)) (fun i _ => T0 i)
      (mem_range.mpr k.succ_pos)
    simpa using this
  rw [norm_iteratedFDeriv_zero, mul_add, mul_one]
  exact add_le_add a1 (h0.trans (by gcongr))

/-- In finite dimension, the size of a multilinear form is controlled by its values on a basis. -/
theorem multilinear_basis [FiniteDimensional ℝ Z] (k : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ A : Z [×k]→L[ℝ] ℝ, ‖A‖ ≤ C * ∑ r : Fin k → Fin (Module.finrank ℝ Z),
      |A fun i => Module.finBasis ℝ Z (r i)| := by
  let b := Module.finBasis ℝ Z
  let Φ : (Z [×k]→L[ℝ] ℝ) →ₗ[ℝ] ((Fin k → Fin (Module.finrank ℝ Z)) → ℝ) :=
    { toFun := fun A r => A fun i => b (r i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have ker : LinearMap.ker Φ = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro A hA
    apply ContinuousMultilinearMap.toMultilinearMap_injective
    exact Module.Basis.ext_multilinear (fun _ => b) fun r => congrFun hA r
  have : FiniteDimensional ℝ (Z [×k]→L[ℝ] ℝ) := by
    let T : (Z [×k]→L[ℝ] ℝ) →ₗ[ℝ] MultilinearMap (RingHom.id ℝ) (fun _ : Fin k => Z) ℝ :=
      { toFun := fun A => A.toMultilinearMap
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact FiniteDimensional.of_injective T ContinuousMultilinearMap.toMultilinearMap_injective
  obtain ⟨K, hK, anti⟩ := Φ.exists_antilipschitzWith ker
  refine ⟨K, hK, fun A => ?_⟩
  have h := anti.le_mul_dist A 0
  rw [map_zero, dist_zero_right, dist_zero_right] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ K.2)
  refine (pi_norm_le_iff_of_nonneg (sum_nonneg fun _ _ => abs_nonneg _)).mpr fun r => ?_
  exact single_le_sum (f := fun r : Fin k → Fin (Module.finrank ℝ Z) => |A fun i => b (r i)|)
    (fun _ _ => abs_nonneg _) (mem_univ r)

end RTS.DerivNorm
