import RTS.Models.PoissonModels.FamilyPathMoments

/-!
# The shift of the noise at `w = 0` (paper: `lem:poisson`)

Second module for `MdlDrv`. A start moved by `w` is followed by a shift `eta` of the noise. At `w = 0` the derivatives of `eta` are
controlled by the derivatives of the force *at the points of the path*, and no global bound of the force is used:

* `eta_zero`: `∑_{i ≤ k} ‖Dⁱ eta_j(0)‖ ≤ √h C g`, if `g ≥ 1` bounds the derivatives of the force at `x_j` up to the order `k`.
* `Qua_zero`: the same for the quadratic part of the log-density `Lam`.
* `Mar_entry`: an entry of a derivative of the martingale part is a sum `∑ ⟪ζ_j, ξ_j⟫` with adapted `ξ_j` of size `√h`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal ContDiff

namespace RTS.MdlDrvEta

open ShiftedNoise KineticChain ChainBounds DerivNorm SmoothTools

/-- Derivatives at `0` of an increment of `s` along a linear map. -/
theorem increment_zero {Z F G : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {s : F → G} (hs : ContDiff ℝ ∞ s) (A : Z →L[ℝ] F) {M : ℝ} (hA : ‖A‖ ≤ M)
    (x : F) (k : ℕ) :
    dn k (fun w => s (x + A w) - s x) 0 ≤ ∑ i ∈ range k, ‖iteratedFDeriv ℝ (i + 1) s x‖ * M ^ (i + 1) := by
  have c1 : ContDiff ℝ ∞ fun y => s (x + y) := hs.comp (contDiff_const.add contDiff_id)
  have cf : ContDiff ℝ ∞ fun w => s (x + A w) := c1.comp A.contDiff
  rw [dn, sum_range_succ', norm_iteratedFDeriv_zero, map_zero, add_zero, sub_self, norm_zero, add_zero]
  refine sum_le_sum fun i _ => ?_
  have e1 := iteratedFDeriv_sub_apply (𝕜 := ℝ) (i := i + 1) (x := (0 : Z)) (ca cf (i + 1) 0)
    (ca (contDiff_const (c := s x)) (i + 1) 0)
  have e2 : iteratedFDeriv ℝ (i + 1) (fun w => s (x + A w) - s x) 0 =
      iteratedFDeriv ℝ (i + 1) (fun w => s (x + A w)) 0 := by
    refine Eq.trans e1 ?_
    rw [iteratedFDeriv_succ_const]; simp
  have e3 := A.iteratedFDeriv_comp_right c1 0 (i := i + 1) (by exact_mod_cast le_top)
  rw [e2]
  change ‖iteratedFDeriv ℝ (i + 1) ((fun y => s (x + y)) ∘ A) 0‖ ≤ _
  rw [e3, iteratedFDeriv_comp_add_left, map_zero, add_zero]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [prod_const, card_univ, Fintype.card_fin]
  gcongr

/-- The constant of `eta_zero`. It depends on the schedule and on the friction only. -/
noncomputable def Cz (γ M : ℝ) (k : ℕ) : ℝ := (√(2 * γ))⁻¹ * (M * (1 + γ) + ∑ i ∈ range k, M ^ (i + 1))

theorem Cz_nonneg {γ M : ℝ} (hγ : 0 < γ) (hM : 0 ≤ M) (k : ℕ) : 0 ≤ Cz γ M k := by
  have : 0 ≤ ∑ i ∈ range k, M ^ (i + 1) := sum_nonneg fun i _ => by positivity
  unfold Cz; positivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {s : E → E} {S : ℕ → ℝ} {γ : ℝ}

/-- **The shift at `w = 0`.** Its derivatives are of size `√h` times the derivatives of the force at the current position. -/
theorem eta_zero (hs : ContDiff ℝ ∞ s) (hγ : 0 < γ) {n : ℕ} {h M : ℝ} (h0 : 0 < h) {a c : ℕ → (E × E) →L[ℝ] E}
    (hG : Good n h M a c) {j : ℕ} (hj : j < n) (x : E) (k : ℕ) {g : ℝ} (g1 : 1 ≤ g)
    (hg : ∀ i, 1 ≤ i → i ≤ k → ‖iteratedFDeriv ℝ i s x‖ ≤ g) :
    dn k (fun w => eta s γ h a c j x w) 0 ≤ √h * (Cz γ M k * g) := by
  have M0 : 0 ≤ M := (norm_nonneg (a j)).trans (hG.ha j hj.le)
  let L : (E × E) →L[ℝ] E := (c (j + 1) - c j) + (γ * h) • c j
  have hL : ‖L‖ ≤ M * (1 + γ) * h := by
    refine (norm_add_le (c (j + 1) - c j) ((γ * h) • c j)).trans ?_
    have hsm : ‖(γ * h) • c j‖ ≤ ‖γ * h‖ * ‖c j‖ := ContinuousLinearMap.opNorm_smul_le _ _
    rw [Real.norm_eq_abs, abs_of_pos (by positivity : 0 < γ * h)] at hsm
    have := hG.hd j hj
    have := mul_le_mul_of_nonneg_left (hG.hc j hj.le) (by positivity : 0 ≤ γ * h)
    linarith
  have e : (fun w => eta s γ h a c j x w) = fun w =>
      (√(2 * γ * h))⁻¹ • (L w - h • (s (x + a j w) - s x)) := by
    funext w
    have hLw : L w = c (j + 1) w - c j w + (γ * h) • c j w := rfl
    rw [eta, hLw]
    congr 1; module
  have c1 : ContDiff ℝ ∞ fun w => s (x + a j w) - s x := by fun_prop
  have c2 : ContDiff ℝ ∞ fun w => L w - h • (s (x + a j w) - s x) := by fun_prop
  rw [e, dn_smul c2, abs_of_nonneg (by positivity)]
  have b1 := dn_sub L.contDiff (c1.const_smul h) k 0
  have b2 := dn_linear L k 0
  rw [norm_zero, add_zero, mul_one] at b2
  have b3 := increment_zero hs (a j) (hG.ha j hj.le) x k
  rw [dn_smul c1, abs_of_pos h0] at b1
  have b4 : ∑ i ∈ range k, ‖iteratedFDeriv ℝ (i + 1) s x‖ * M ^ (i + 1) ≤ g * ∑ i ∈ range k, M ^ (i + 1) := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact hg (i + 1) (by omega) (by have := mem_range.mp hi; omega)
  have sq : (√(2 * γ * h))⁻¹ * h = (√(2 * γ))⁻¹ * √h := by
    rw [sqrt_mul (by positivity), mul_inv, mul_assoc]
    congr 1
    rw [inv_mul_eq_div, div_eq_iff (sqrt_pos.mpr h0).ne', mul_self_sqrt h0.le]
  calc _ ≤ (√(2 * γ * h))⁻¹ * (M * (1 + γ) * h * g + h * (g * ∑ i ∈ range k, M ^ (i + 1))) := by
        refine mul_le_mul_of_nonneg_left (b1.trans (add_le_add ((b2.trans hL).trans ?_) ?_)) (by positivity)
        · exact le_mul_of_one_le_right (by positivity) g1
        · exact mul_le_mul_of_nonneg_left (b3.trans b4) h0.le
    _ = ((√(2 * γ * h))⁻¹ * h) * ((M * (1 + γ) + ∑ i ∈ range k, M ^ (i + 1)) * g) := by ring
    _ = _ := by rw [sq, Cz]; ring

/-- **The quadratic part at `w = 0`.** -/
theorem Qua_zero (hs : Force s S) (hγ : 0 < γ) {n : ℕ} {h M : ℝ} (h0 : 0 < h) (hM : 0 ≤ M) {a c : ℕ → (E × E) →L[ℝ] E}
    (hG : Good n h M a c) (z : E × E) (o : ℕ → E) (k : ℕ) {g : E × E → ℝ} (g1 : ∀ z', 1 ≤ g z')
    (hg : ∀ i, 1 ≤ i → i ≤ k → ∀ z' : E × E, ‖iteratedFDeriv ℝ i s z'.1‖ ≤ g z') :
    dn k (Qua s γ h a c z n o) 0 ≤
      (k + 1) * 2 ^ k * Cz γ M k ^ 2 * (h * ∑ j ∈ range n, g (pth s γ h z j o) ^ 2) := by
  have C0 := Cz_nonneg hγ hM k
  have ce := fun j x => contDiff_eta hs γ h a c j x
  refine (dn_sum _ (fun j _ => contDiff_const.mul ((ce j _).inner ℝ (ce j _))) k 0).trans ?_
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun j hj => ?_
  obtain ⟨x, hx⟩ : ∃ x, x = pth s γ h z j o := ⟨_, rfl⟩
  rw [← hx]
  have b := eta_zero hs.smooth hγ h0 hG (mem_range.mp hj) x.1 k (g1 x) fun i i1 i2 => hg i i1 i2 x
  have d : dn k (fun w => 2⁻¹ * ⟪eta s γ h a c j x.1 w, eta s γ h a c j x.1 w⟫) 0 =
      |(2⁻¹ : ℝ)| * dn k (fun w => ⟪eta s γ h a c j x.1 w, eta s γ h a c j x.1 w⟫) 0 :=
    dn_smul ((ce j x.1).inner ℝ (ce j x.1)) 2⁻¹ k 0
  have q : dn k (fun w => ⟪eta s γ h a c j x.1 w, eta s γ h a c j x.1 w⟫) 0 ≤ (k + 1) * 2 ^ k *
      (dn k (fun w => eta s γ h a c j x.1 w) 0 * dn k (fun w => eta s γ h a c j x.1 w) 0) :=
    dn_bilinear (innerSL ℝ (E := E)) (norm_innerSL_le ℝ) (ce j x.1) (ce j x.1) k 0
  have n0 := dn_nonneg k (fun w => eta s γ h a c j x.1 w) 0
  have g0 : 0 ≤ g x := zero_le_one.trans (g1 x)
  rw [d, abs_of_pos (by norm_num)]
  calc _ ≤ 1 * ((k + 1) * 2 ^ k * (dn k (fun w => eta s γ h a c j x.1 w) 0 *
        dn k (fun w => eta s γ h a c j x.1 w) 0)) := mul_le_mul (by norm_num) q (dn_nonneg _ _ _) zero_le_one
    _ ≤ 1 * ((k + 1) * 2 ^ k * ((√h * (Cz γ M k * g x)) * (√h * (Cz γ M k * g x)))) := by gcongr
    _ = (√h * √h) * ((k + 1) * 2 ^ k * Cz γ M k ^ 2 * g x ^ 2) := by ring
    _ = _ := by rw [mul_self_sqrt h0.le]; ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **The martingale part at `w = 0`.** An entry of a derivative is a sum over the steps, with coefficients that depend on the earlier
noise only. -/
theorem Mar_entry (hs : Force s S) (hγ : 0 < γ) {n : ℕ} {h M : ℝ} (h0 : 0 < h) (hM : 0 ≤ M) {a c : ℕ → (E × E) →L[ℝ] E}
    (hG : Good n h M a c) (z : E × E) {k i : ℕ} (hi : i ≤ k) (b : Fin i → E × E) {g : E × E → ℝ} (g1 : ∀ z', 1 ≤ g z')
    (hg : ∀ i, 1 ≤ i → i ≤ k → ∀ z' : E × E, ‖iteratedFDeriv ℝ i s z'.1‖ ≤ g z') :
    ∃ ξ : ℕ → (ℕ → E) → E, (∀ j, Measurable[past E j] (ξ j)) ∧
      (∀ o, iteratedFDeriv ℝ i (Mar s γ h a c z n o) 0 b = ∑ j ∈ range n, ⟪o j, ξ j o⟫) ∧
      ∀ j < n, ∀ o, ‖ξ j o‖ ≤ √h * (Cz γ M k * (∏ l, ‖b l‖) * g (pth s γ h z j o)) := by
  have ce := fun j x => contDiff_eta hs γ h a c j x
  obtain ⟨G, hGd⟩ : ∃ G : ℕ → E → E, G = fun j x =>
    iteratedFDeriv ℝ i (fun w => eta s γ h a c j x w) 0 b := ⟨_, rfl⟩
  have mg : ∀ j, Measurable (G j) := fun j => by
    rw [hGd]
    have := stronglyMeasurable_iteratedFDeriv (F := fun x w => eta s γ h a c j x w)
      (fun w => (continuous_eta hs.smooth.continuous j w).stronglyMeasurable) (fun x => ce j x) i 0
    exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin i => E × E) E b).continuous.comp_stronglyMeasurable
      this).measurable
  refine ⟨fun j o => G j (pth s γ h z j o).1, fun j => ((mg j).comp measurable_fst).comp
    (measurable_pth hs.smooth.continuous z j), fun o => ?_, fun j hj o => ?_⟩
  · have q := iteratedFDeriv_sum (𝕜 := ℝ) (i := i) (u := range n)
      (f := fun j w => ⟪o j, eta s γ h a c j (pth s γ h z j o).1 w⟫)
      (fun j _ => (contDiff_const.inner ℝ (ce j _)).of_le (by exact_mod_cast le_top))
    have q' : iteratedFDeriv ℝ i (Mar s γ h a c z n o) 0 = ∑ j ∈ range n, iteratedFDeriv ℝ i
        (fun w => ⟪o j, eta s γ h a c j (pth s γ h z j o).1 w⟫) 0 := by
      have := congrFun q 0
      rw [Finset.sum_apply] at this; exact this
    rw [q', _root_.sum_apply]
    refine sum_congr rfl fun j _ => ?_
    have r := (innerSL ℝ (o j)).iteratedFDeriv_comp_left (ca (ce j (pth s γ h z j o).1) i 0) le_rfl
    have := congrArg (fun A : (E × E) [×i]→L[ℝ] ℝ => A b) r
    rw [hGd]; exact this
  · have b' := (le_dn hi _ 0).trans (eta_zero hs.smooth hγ h0 hG hj (pth s γ h z j o).1 k (g1 _)
      fun i i1 i2 => hg i i1 i2 (pth s γ h z j o))
    have P0 : 0 ≤ ∏ l, ‖b l‖ := prod_nonneg fun _ _ => norm_nonneg _
    rw [hGd]
    calc _ ≤ ‖iteratedFDeriv ℝ i (fun w => eta s γ h a c j (pth s γ h z j o).1 w) 0‖ * ∏ l, ‖b l‖ :=
          ContinuousMultilinearMap.le_opNorm _ b
      _ ≤ (√h * (Cz γ M k * g (pth s γ h z j o))) * ∏ l, ‖b l‖ := by gcongr
      _ = _ := by ring

end RTS.MdlDrvEta
