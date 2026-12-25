import RTS.Directional.PoissonEquation.KineticLangevinChain
import RTS.Basics.Analysis.SmoothIntegrals
import RTS.Basics.Analysis.DerivativeNorms

/-!
# Uniform bounds for the density of a moved start (paper: `lem:poisson`)

The step is `h` with `n h ≤ 1`. All constants depend on the bounds of the schedule and of the
derivatives of `s`, and not on `n` or `h`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal ContDiff

namespace RTS.ChainBounds

open ShiftedNoise KineticChain DerivNorm SmoothTools

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A schedule with bounds. -/
structure Good (n : ℕ) (h M : ℝ) (a c : ℕ → (E × E) →L[ℝ] E) : Prop where
  sched : Sched h a c
  ha : ∀ j ≤ n, ‖a j‖ ≤ M
  hc : ∀ j ≤ n, ‖c j‖ ≤ M
  hd : ∀ j < n, ‖c (j + 1) - c j‖ ≤ M * h

/-- The force `s` is smooth, and its derivatives of order one and higher are bounded. -/
structure Force (s : E → E) (S : ℕ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ s
  bound : ∀ i, 1 ≤ i → ∀ x, ‖iteratedFDeriv ℝ i s x‖ ≤ S i

variable {s : E → E} {S : ℕ → ℝ} {γ : ℝ}

theorem contDiff_eta (hs : Force s S) (γ h : ℝ) (a c : ℕ → (E × E) →L[ℝ] E) (j : ℕ) (x : E) :
    ContDiff ℝ ∞ fun w => eta s γ h a c j x w := by
  have := hs.smooth
  unfold eta; fun_prop

/-- The constant of `eta_bound`. -/
noncomputable def Ce (S : ℕ → ℝ) (γ M : ℝ) (k : ℕ) : ℝ :=
  (√(2 * γ))⁻¹ * (M * (1 + γ) + ∑ i ∈ range (k + 1), S (i + 1) * M ^ (i + 1))

theorem eta_bound (hs : Force s S) (hγ : 0 < γ) {n : ℕ} {h M : ℝ} (h0 : 0 < h)
    {a c : ℕ → (E × E) →L[ℝ] E} (hG : Good n h M a c) {j : ℕ} (hj : j < n) (x : E) (k : ℕ)
    (w : E × E) : dn k (fun w => eta s γ h a c j x w) w ≤ Ce S γ M k * √h * (1 + ‖w‖) := by
  have M0 : 0 ≤ M := (norm_nonneg (a j)).trans (hG.ha j hj.le)
  have w0 := norm_nonneg w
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
  have cs := hs.smooth
  have c1 : ContDiff ℝ ∞ fun w => s (x + a j w) - s x := by fun_prop
  have c2 : ContDiff ℝ ∞ fun w => L w - h • (s (x + a j w) - s x) := by fun_prop
  rw [e, dn_smul c2, abs_of_nonneg (by positivity)]
  have b1 := dn_sub L.contDiff (c1.const_smul h) k w
  have b2 := dn_linear L k w
  have b3 := dn_increment cs hs.bound (a j) (hG.ha j hj.le) x k w
  rw [dn_smul c1, abs_of_pos h0] at b1
  have sq : (√(2 * γ * h))⁻¹ * h = (√(2 * γ))⁻¹ * √h := by
    rw [sqrt_mul (by positivity), mul_inv, mul_assoc]
    congr 1
    rw [inv_mul_eq_div, div_eq_iff (sqrt_pos.mpr h0).ne', mul_self_sqrt h0.le]
  calc _ ≤ (√(2 * γ * h))⁻¹ * (M * (1 + γ) * h * (1 + ‖w‖) +
        h * ((∑ i ∈ range (k + 1), S (i + 1) * M ^ (i + 1)) * (1 + ‖w‖))) := by
        refine mul_le_mul_of_nonneg_left (b1.trans (add_le_add (b2.trans ?_) ?_)) (by positivity)
        · gcongr
        · gcongr
    _ = ((√(2 * γ * h))⁻¹ * h) * ((M * (1 + γ) + ∑ i ∈ range (k + 1), S (i + 1) * M ^ (i + 1)) *
          (1 + ‖w‖)) := by ring
    _ = _ := by rw [sq, Ce]; ring

theorem Ce_nonneg (hs : Force s S) (hγ : 0 < γ) {M : ℝ} (hM : 0 ≤ M) (k : ℕ) : 0 ≤ Ce S γ M k := by
  have : 0 ≤ ∑ i ∈ range (k + 1), S (i + 1) * M ^ (i + 1) := sum_nonneg fun i _ =>
    mul_nonneg ((norm_nonneg _).trans (hs.bound (i + 1) (by omega) 0)) (by positivity)
  unfold Ce; positivity

/-- The martingale part of `Lam`, up to its sign. -/
noncomputable def Mar (s : E → E) (γ h : ℝ) (a c : ℕ → (E × E) →L[ℝ] E) (z : E × E) (n : ℕ)
    (o : ℕ → E) (w : E × E) : ℝ :=
  ∑ j ∈ range n, ⟪o j, eta s γ h a c j (pth s γ h z j o).1 w⟫

/-- The quadratic part of `Lam`, up to its sign. -/
noncomputable def Qua (s : E → E) (γ h : ℝ) (a c : ℕ → (E × E) →L[ℝ] E) (z : E × E) (n : ℕ)
    (o : ℕ → E) (w : E × E) : ℝ :=
  ∑ j ∈ range n, 2⁻¹ * ⟪eta s γ h a c j (pth s γ h z j o).1 w, eta s γ h a c j (pth s γ h z j o).1 w⟫

theorem Lam_eq (h : ℝ) (a c : ℕ → (E × E) →L[ℝ] E) (z : E × E) (n : ℕ) (o : ℕ → E) (w : E × E) :
    Lam s γ h a c z w n o = -Mar s γ h a c z n o w - Qua s γ h a c z n o w := by
  rw [Lam, Mar, Qua, ← sum_neg_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [real_inner_self_eq_norm_sq]; ring

theorem contDiff_Mar (hs : Force s S) (h : ℝ) (a c : ℕ → (E × E) →L[ℝ] E) (z : E × E) (n : ℕ)
    (o : ℕ → E) : ContDiff ℝ ∞ (Mar s γ h a c z n o) :=
  ContDiff.sum fun j _ => contDiff_const.inner ℝ (contDiff_eta hs γ h a c j _)

theorem contDiff_Qua (hs : Force s S) (h : ℝ) (a c : ℕ → (E × E) →L[ℝ] E) (z : E × E) (n : ℕ)
    (o : ℕ → E) : ContDiff ℝ ∞ (Qua s γ h a c z n o) :=
  ContDiff.sum fun j _ => contDiff_const.mul
    ((contDiff_eta hs γ h a c j _).inner ℝ (contDiff_eta hs γ h a c j _))

theorem contDiff_Lam (hs : Force s S) (h : ℝ) (a c : ℕ → (E × E) →L[ℝ] E) (z : E × E) (n : ℕ)
    (o : ℕ → E) : ContDiff ℝ ∞ fun w => Lam s γ h a c z w n o := by
  simp only [Lam_eq]
  exact (contDiff_Mar hs h a c z n o).neg.sub (contDiff_Qua hs h a c z n o)

theorem dn_Lam (hs : Force s S) (h : ℝ) (a c : ℕ → (E × E) →L[ℝ] E) (z : E × E) (n : ℕ)
    (o : ℕ → E) (k : ℕ) (w : E × E) : dn k (fun w => Lam s γ h a c z w n o) w ≤
      dn k (Mar s γ h a c z n o) w + dn k (Qua s γ h a c z n o) w := by
  simp only [Lam_eq]
  have := dn_sub (contDiff_Mar (γ := γ) hs h a c z n o).neg (contDiff_Qua (γ := γ) hs h a c z n o) k w
  rwa [dn_neg (contDiff_Mar hs h a c z n o)] at this

/-- The constant of `Qua_bound`. -/
noncomputable def Cq (S : ℕ → ℝ) (γ M : ℝ) (k : ℕ) : ℝ := (k + 1) * 2 ^ k * Ce S γ M k ^ 2

theorem Qua_bound (hs : Force s S) (hγ : 0 < γ) {n : ℕ} {h M : ℝ} (h0 : 0 < h) (hn : n * h ≤ 1)
    (hM : 0 ≤ M) {a c : ℕ → (E × E) →L[ℝ] E} (hG : Good n h M a c) (z : E × E) (o : ℕ → E) (k : ℕ)
    (w : E × E) : dn k (Qua s γ h a c z n o) w ≤ Cq S γ M k * (1 + ‖w‖) ^ 2 := by
  have C0 := Ce_nonneg (γ := γ) hs hγ hM k
  have w0 := norm_nonneg w
  have ce := fun j x => contDiff_eta hs γ h a c j x
  refine (dn_sum _ (fun j _ => contDiff_const.mul ((ce j _).inner ℝ (ce j _))) k w).trans ?_
  calc _ ≤ ∑ _j ∈ range n, Cq S γ M k * (1 + ‖w‖) ^ 2 * h := by
        refine sum_le_sum fun j hj => ?_
        have hj := mem_range.mp hj
        have b := eta_bound hs hγ h0 hG hj (pth s γ h z j o).1 k w
        have d : dn k (fun w => 2⁻¹ * ⟪eta s γ h a c j (pth s γ h z j o).1 w,
            eta s γ h a c j (pth s γ h z j o).1 w⟫) w = |(2⁻¹ : ℝ)| * dn k (fun w =>
              ⟪eta s γ h a c j (pth s γ h z j o).1 w, eta s γ h a c j (pth s γ h z j o).1 w⟫) w :=
          dn_smul ((ce j (pth s γ h z j o).1).inner ℝ (ce j (pth s γ h z j o).1)) 2⁻¹ k w
        rw [d, abs_of_pos (by norm_num)]
        have q : dn k (fun w => ⟪eta s γ h a c j (pth s γ h z j o).1 w,
            eta s γ h a c j (pth s γ h z j o).1 w⟫) w ≤ (k + 1) * 2 ^ k *
              (dn k (fun w => eta s γ h a c j (pth s γ h z j o).1 w) w *
              dn k (fun w => eta s γ h a c j (pth s γ h z j o).1 w) w) := dn_bilinear (innerSL ℝ (E := E)) (norm_innerSL_le ℝ) (ce j (pth s γ h z j o).1)
          (ce j (pth s γ h z j o).1) k w
        have n0 := dn_nonneg k (fun w => eta s γ h a c j (pth s γ h z j o).1 w) w
        calc _ ≤ 1 * ((k + 1) * 2 ^ k * (dn k (fun w => eta s γ h a c j (pth s γ h z j o).1 w) w *
              dn k (fun w => eta s γ h a c j (pth s γ h z j o).1 w) w)) := by
              refine mul_le_mul (by norm_num) q (dn_nonneg _ _ _) zero_le_one
          _ ≤ 1 * ((k + 1) * 2 ^ k * ((Ce S γ M k * √h * (1 + ‖w‖)) * (Ce S γ M k * √h * (1 + ‖w‖)))) := by
              gcongr
          _ = Cq S γ M k * (1 + ‖w‖) ^ 2 * (√h * √h) := by rw [Cq]; ring
          _ = _ := by rw [mul_self_sqrt h0.le]
    _ = Cq S γ M k * (1 + ‖w‖) ^ 2 * (n * h) := by simp; ring
    _ ≤ _ := by
        refine mul_le_of_le_one_right ?_ hn
        unfold Cq; positivity

/-- A crude bound for the martingale part. -/
theorem Mar_crude (hs : Force s S) (hγ : 0 < γ) {n : ℕ} {h M : ℝ} (h0 : 0 < h) (h1 : h ≤ 1)
    (hM : 0 ≤ M) {a c : ℕ → (E × E) →L[ℝ] E} (hG : Good n h M a c) (z : E × E) (o : ℕ → E) (k : ℕ)
    (w : E × E) : dn k (Mar s γ h a c z n o) w ≤
      (k + 1) * Ce S γ M k * (1 + ‖w‖) * ∑ j ∈ range n, ‖o j‖ := by
  have C0 := Ce_nonneg (γ := γ) hs hγ hM k
  have w0 := norm_nonneg w
  have ce := fun j x => contDiff_eta hs γ h a c j x
  refine (dn_sum _ (fun j _ => contDiff_const.inner ℝ (ce j _)) k w).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hj := mem_range.mp hj
  have b := eta_bound hs hγ h0 hG hj (pth s γ h z j o).1 k w
  rw [mul_assoc, mul_assoc]
  refine dn_le fun i hi => ?_
  have := (innerSL ℝ (o j)).norm_iteratedFDeriv_comp_left (ca (ce j (pth s γ h z j o).1) i w) le_rfl
  rw [innerSL_apply_norm] at this
  refine this.trans ?_
  have b' := (le_dn hi _ w).trans b
  have hh : √h ≤ 1 := Real.sqrt_le_one.mpr h1
  calc _ ≤ ‖o j‖ * (Ce S γ M k * √h * (1 + ‖w‖)) := by gcongr
    _ ≤ ‖o j‖ * (Ce S γ M k * 1 * (1 + ‖w‖)) := by gcongr
    _ = _ := by ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem exp_sum_le {ι : Type*} (u : Finset ι) (y : ι → ℝ) :
    exp (∑ i ∈ u, y i) ≤ 1 + ∑ i ∈ u, exp (u.card * y i) := by
  rcases u.eq_empty_or_nonempty with rfl | hu
  · simp
  obtain ⟨m, hm, hmax⟩ := u.exists_max_image y hu
  have h1 : ∑ i ∈ u, y i ≤ u.card * y m := by
    have := sum_le_card_nsmul u y (y m) hmax
    simpa using this
  have h2 := single_le_sum (f := fun i => exp (u.card * y i)) (fun i _ => (exp_pos _).le) hm
  exact (exp_le_exp.mpr h1).trans (by linarith)

/-- One entry of a derivative of the martingale part. -/
theorem entry_exp (hs : Force s S) (hγ : 0 < γ) {n : ℕ} {h M : ℝ} (h0 : 0 < h) (hn : n * h ≤ 1)
    (hM : 0 ≤ M) {a c : ℕ → (E × E) →L[ℝ] E} (hG : Good n h M a c) (z : E × E) (i : ℕ)
    (m : Fin i → E × E) (t : ℝ) :
    ∫⁻ o, ENNReal.ofReal (exp (t * |iteratedFDeriv ℝ i (Mar s γ h a c z n o) 0 m|)) ∂PN E ≤
      ENNReal.ofReal (2 * exp ((|t| * Ce S γ M i * ∏ l, ‖m l‖) ^ 2)) := by
  have C0 := Ce_nonneg (γ := γ) hs hγ hM i
  have P0 : 0 ≤ ∏ l, ‖m l‖ := prod_nonneg fun _ _ => norm_nonneg _
  have ce := fun j x => contDiff_eta hs γ h a c j x
  obtain ⟨g, hg⟩ : ∃ g : ℕ → E → E, g = fun j x =>
    iteratedFDeriv ℝ i (fun w => eta s γ h a c j x w) 0 m := ⟨_, rfl⟩
  have mg : ∀ j, Measurable (g j) := fun j => by
    rw [hg]
    have := stronglyMeasurable_iteratedFDeriv (F := fun x w => eta s γ h a c j x w)
      (fun w => (continuous_eta hs.smooth.continuous j w).stronglyMeasurable) (fun x => ce j x) i 0
    exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin i => E × E) E m).continuous.comp_stronglyMeasurable
      this).measurable
  have hgb : ∀ j < n, ∀ x, ‖g j x‖ ≤ Ce S γ M i * √h * ∏ l, ‖m l‖ := fun j hj x => by
    have b := (le_dn le_rfl _ 0).trans (eta_bound hs hγ h0 hG hj x i 0)
    rw [norm_zero, add_zero, mul_one] at b
    rw [hg]
    exact (ContinuousMultilinearMap.le_opNorm _ m).trans (by gcongr)
  have e : ∀ o, iteratedFDeriv ℝ i (Mar s γ h a c z n o) 0 m =
      ∑ j ∈ range n, ⟪o j, g j (pth s γ h z j o).1⟫ := fun o => by
    have k := iteratedFDeriv_sum (𝕜 := ℝ) (i := i) (u := range n)
      (f := fun j w => ⟪o j, eta s γ h a c j (pth s γ h z j o).1 w⟫)
      (fun j _ => (contDiff_const.inner ℝ (ce j _)).of_le (by exact_mod_cast le_top))
    have k' : iteratedFDeriv ℝ i (Mar s γ h a c z n o) 0 = ∑ j ∈ range n, iteratedFDeriv ℝ i
        (fun w => ⟪o j, eta s γ h a c j (pth s γ h z j o).1 w⟫) 0 := by
      have := congrFun k 0
      rw [Finset.sum_apply] at this; exact this
    rw [k', _root_.sum_apply]
    refine sum_congr rfl fun j _ => ?_
    have q := (innerSL ℝ (o j)).iteratedFDeriv_comp_left (ca (ce j (pth s γ h z j o).1) i 0) le_rfl
    have := congrArg (fun A : (E × E) [×i]→L[ℝ] ℝ => A m) q
    rw [hg]; exact this
  have mm : ∀ j, Measurable[past E j] fun o => g j (pth s γ h z j o).1 := fun j =>
    ((mg j).comp measurable_fst).comp (measurable_pth hs.smooth.continuous z j)
  have main : ∀ τ : ℝ, |τ| = |t| → ∫⁻ o, ENNReal.ofReal (exp (τ *
      ∑ j ∈ range n, ⟪o j, g j (pth s γ h z j o).1⟫)) ∂PN E ≤
        ENNReal.ofReal (exp ((|t| * Ce S γ M i * ∏ l, ‖m l‖) ^ 2)) := by
    intro τ hτ
    have q := exp_martingale (E := E) (e := fun j o => τ • g j (pth s γ h z j o).1)
      (fun j => (mm j).const_smul τ) (c := |t| * (Ce S γ M i * √h * ∏ l, ‖m l‖)) n
      (fun j hj o => by
        rw [norm_smul, Real.norm_eq_abs, hτ]
        exact mul_le_mul_of_nonneg_left (hgb j hj _) (abs_nonneg _))
    simp only [inner_smul_right] at q
    simp only [mul_sum]
    refine q.trans (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_))
    have hs2 := mul_self_sqrt h0.le
    calc _ = (n * (√h * √h)) * ((|t| * Ce S γ M i * ∏ l, ‖m l‖) ^ 2 / 2) := by ring
      _ ≤ 1 * ((|t| * Ce S γ M i * ∏ l, ‖m l‖) ^ 2 / 2) := by rw [hs2]; gcongr
      _ ≤ _ := by linarith [sq_nonneg (|t| * Ce S γ M i * ∏ l, ‖m l‖)]
  have ms : Measurable fun o : ℕ → E => ∑ j ∈ range n, ⟪o j, g j (pth s γ h z j o).1⟫ :=
    Finset.measurable_fun_sum _ fun j _ =>
      (measurable_pi_apply j).inner ((mm j).mono (past_le j) le_rfl)
  calc _ ≤ ∫⁻ o, (ENNReal.ofReal (exp (t * ∑ j ∈ range n, ⟪o j, g j (pth s γ h z j o).1⟫)) +
        ENNReal.ofReal (exp (-t * ∑ j ∈ range n, ⟪o j, g j (pth s γ h z j o).1⟫))) ∂PN E := by
        refine lintegral_mono fun o => ?_
        rw [e, ← ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le]
        refine ENNReal.ofReal_le_ofReal ?_
        have p1 := exp_pos (t * ∑ j ∈ range n, ⟪o j, g j (pth s γ h z j o).1⟫)
        have p2 := exp_pos (-t * ∑ j ∈ range n, ⟪o j, g j (pth s γ h z j o).1⟫)
        rcases abs_cases (∑ j ∈ range n, ⟪o j, g j (pth s γ h z j o).1⟫) with ⟨q, _⟩ | ⟨q, _⟩
        · rw [q]; linarith
        · rw [q, mul_neg, ← neg_mul]; linarith
    _ ≤ ENNReal.ofReal (exp ((|t| * Ce S γ M i * ∏ l, ‖m l‖) ^ 2)) +
        ENNReal.ofReal (exp ((|t| * Ce S γ M i * ∏ l, ‖m l‖) ^ 2)) := by
        rw [lintegral_add_left (by fun_prop)]
        exact add_le_add (main t rfl) (main (-t) (abs_neg t))
    _ = _ := by rw [← ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le]; congr 1; ring

end RTS.ChainBounds
