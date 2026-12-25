import RTS.Bias.Overdamped.OverdampedEulerChain
import RTS.Directional.PoissonEquation.KineticStartDerivatives

/-!
# Uniform bounds for the density of a moved start (paper: `prop:langevin-poisson`)

The step is `h` with `n h ≤ 1`. All constants depend on the bounds of the derivatives of `s`, and not on `n` or `h`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal ContDiff

namespace RTS.OverBounds

open ShiftedNoise OverChain DerivNorm SmoothTools
open ChainBounds (Force exp_sum_le)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A schedule for the shift. -/
structure Good (n : ℕ) (h : ℝ) (a : ℕ → ℝ) : Prop where
  a0 : a 0 = 1
  ha : ∀ j ≤ n, |a j| ≤ 1
  hd : ∀ j < n, |a (j + 1) - a j| ≤ h

variable {s : E → E} {S : ℕ → ℝ}

theorem contDiff_eta (hs : Force s S) (h : ℝ) (a : ℕ → ℝ) (j : ℕ) (x : E) :
    ContDiff ℝ ∞ fun w => eta s h a j x w := by
  have := hs.smooth
  unfold eta; fun_prop

/-- The constant of `eta_bound`. -/
noncomputable def Ce (S : ℕ → ℝ) (k : ℕ) : ℝ := (√2)⁻¹ * (1 + ∑ i ∈ range (k + 1), S (i + 1))

theorem eta_bound (hs : Force s S) {n : ℕ} {h : ℝ} (h0 : 0 < h) {a : ℕ → ℝ} (hG : Good n h a) {j : ℕ} (hj : j < n) (x : E) (k : ℕ)
    (w : E) : dn k (fun w => eta s h a j x w) w ≤ Ce S k * √h * (1 + ‖w‖) := by
  have w0 := norm_nonneg w
  let I : E →L[ℝ] E := ContinuousLinearMap.id ℝ E
  have nI : ∀ (r R : ℝ), |r| ≤ R → ‖r • I‖ ≤ R := fun r R hr => by
    refine ContinuousLinearMap.opNorm_le_bound _ ((abs_nonneg r).trans hr) fun v => ?_
    change ‖r • v‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs]; gcongr
  have hL := nI _ _ (hG.hd j hj)
  have hA := nI _ _ (hG.ha j hj.le)
  have e : (fun w => eta s h a j x w) = fun w =>
      (√(2 * h))⁻¹ • (((a (j + 1) - a j) • I) w - h • (s (x + (a j • I) w) - s x)) := rfl
  have cs := hs.smooth
  have c1 : ContDiff ℝ ∞ fun w => s (x + (a j • I) w) - s x := by fun_prop
  have c2 : ContDiff ℝ ∞ fun w => ((a (j + 1) - a j) • I) w - h • (s (x + (a j • I) w) - s x) := by fun_prop
  rw [e, dn_smul c2, abs_of_nonneg (by positivity)]
  have b1 := dn_sub ((a (j + 1) - a j) • I).contDiff (c1.const_smul h) k w
  have b2 := dn_linear ((a (j + 1) - a j) • I) k w
  have b3 := dn_increment cs hs.bound (a j • I) hA x k w
  simp only [one_pow, mul_one] at b3
  rw [dn_smul c1, abs_of_pos h0] at b1
  have sq : (√(2 * h))⁻¹ * h = (√2)⁻¹ * √h := by
    rw [sqrt_mul (by positivity), mul_inv, mul_assoc]
    congr 1
    rw [inv_mul_eq_div, div_eq_iff (sqrt_pos.mpr h0).ne', mul_self_sqrt h0.le]
  calc _ ≤ (√(2 * h))⁻¹ * (h * (1 + ‖w‖) + h * ((∑ i ∈ range (k + 1), S (i + 1)) * (1 + ‖w‖))) := by
        refine mul_le_mul_of_nonneg_left (b1.trans (add_le_add (b2.trans ?_) ?_)) (by positivity)
        · gcongr
        · gcongr
    _ = ((√(2 * h))⁻¹ * h) * ((1 + ∑ i ∈ range (k + 1), S (i + 1)) * (1 + ‖w‖)) := by ring
    _ = _ := by rw [sq, Ce]; ring

theorem Ce_nonneg (hs : Force s S) (k : ℕ) : 0 ≤ Ce S k := by
  have : 0 ≤ ∑ i ∈ range (k + 1), S (i + 1) := sum_nonneg fun i _ => (norm_nonneg _).trans (hs.bound (i + 1) (by omega) 0)
  unfold Ce; positivity

/-- The martingale part of `Lam`, up to its sign. -/
noncomputable def Mar (s : E → E) (h : ℝ) (a : ℕ → ℝ) (z : E) (n : ℕ)
    (o : ℕ → E) (w : E) : ℝ :=
  ∑ j ∈ range n, ⟪o j, eta s h a j (pth s h z j o) w⟫

/-- The quadratic part of `Lam`, up to its sign. -/
noncomputable def Qua (s : E → E) (h : ℝ) (a : ℕ → ℝ) (z : E) (n : ℕ)
    (o : ℕ → E) (w : E) : ℝ :=
  ∑ j ∈ range n, 2⁻¹ * ⟪eta s h a j (pth s h z j o) w, eta s h a j (pth s h z j o) w⟫

theorem Lam_eq (h : ℝ) (a : ℕ → ℝ) (z : E) (n : ℕ) (o : ℕ → E) (w : E) :
    Lam s h a z w n o = -Mar s h a z n o w - Qua s h a z n o w := by
  rw [Lam, Mar, Qua, ← sum_neg_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [real_inner_self_eq_norm_sq]; ring

theorem contDiff_Mar (hs : Force s S) (h : ℝ) (a : ℕ → ℝ) (z : E) (n : ℕ)
    (o : ℕ → E) : ContDiff ℝ ∞ (Mar s h a z n o) :=
  ContDiff.sum fun j _ => contDiff_const.inner ℝ (contDiff_eta hs h a j _)

theorem contDiff_Qua (hs : Force s S) (h : ℝ) (a : ℕ → ℝ) (z : E) (n : ℕ)
    (o : ℕ → E) : ContDiff ℝ ∞ (Qua s h a z n o) :=
  ContDiff.sum fun j _ => contDiff_const.mul
    ((contDiff_eta hs h a j _).inner ℝ (contDiff_eta hs h a j _))

theorem contDiff_Lam (hs : Force s S) (h : ℝ) (a : ℕ → ℝ) (z : E) (n : ℕ)
    (o : ℕ → E) : ContDiff ℝ ∞ fun w => Lam s h a z w n o := by
  simp only [Lam_eq]
  exact (contDiff_Mar hs h a z n o).neg.sub (contDiff_Qua hs h a z n o)

theorem dn_Lam (hs : Force s S) (h : ℝ) (a : ℕ → ℝ) (z : E) (n : ℕ)
    (o : ℕ → E) (k : ℕ) (w : E) : dn k (fun w => Lam s h a z w n o) w ≤
      dn k (Mar s h a z n o) w + dn k (Qua s h a z n o) w := by
  simp only [Lam_eq]
  have := dn_sub (contDiff_Mar hs h a z n o).neg (contDiff_Qua hs h a z n o) k w
  rwa [dn_neg (contDiff_Mar hs h a z n o)] at this

/-- The constant of `Qua_bound`. -/
noncomputable def Cq (S : ℕ → ℝ) (k : ℕ) : ℝ := (k + 1) * 2 ^ k * Ce S k ^ 2

theorem Qua_bound (hs : Force s S) {n : ℕ} {h : ℝ} (h0 : 0 < h) (hn : n * h ≤ 1)
    {a : ℕ → ℝ} (hG : Good n h a) (z : E) (o : ℕ → E) (k : ℕ)
    (w : E) : dn k (Qua s h a z n o) w ≤ Cq S k * (1 + ‖w‖) ^ 2 := by
  have C0 := Ce_nonneg hs k
  have w0 := norm_nonneg w
  have ce := fun j x => contDiff_eta hs h a j x
  refine (dn_sum _ (fun j _ => contDiff_const.mul ((ce j _).inner ℝ (ce j _))) k w).trans ?_
  calc _ ≤ ∑ _j ∈ range n, Cq S k * (1 + ‖w‖) ^ 2 * h := by
        refine sum_le_sum fun j hj => ?_
        have hj := mem_range.mp hj
        have b := eta_bound hs h0 hG hj (pth s h z j o) k w
        have d : dn k (fun w => 2⁻¹ * ⟪eta s h a j (pth s h z j o) w,
            eta s h a j (pth s h z j o) w⟫) w = |(2⁻¹ : ℝ)| * dn k (fun w =>
              ⟪eta s h a j (pth s h z j o) w, eta s h a j (pth s h z j o) w⟫) w :=
          dn_smul ((ce j (pth s h z j o)).inner ℝ (ce j (pth s h z j o))) 2⁻¹ k w
        rw [d, abs_of_pos (by norm_num)]
        have q : dn k (fun w => ⟪eta s h a j (pth s h z j o) w,
            eta s h a j (pth s h z j o) w⟫) w ≤ (k + 1) * 2 ^ k *
              (dn k (fun w => eta s h a j (pth s h z j o) w) w *
              dn k (fun w => eta s h a j (pth s h z j o) w) w) := dn_bilinear (innerSL ℝ (E := E)) (norm_innerSL_le ℝ) (ce j (pth s h z j o))
          (ce j (pth s h z j o)) k w
        have n0 := dn_nonneg k (fun w => eta s h a j (pth s h z j o) w) w
        calc _ ≤ 1 * ((k + 1) * 2 ^ k * (dn k (fun w => eta s h a j (pth s h z j o) w) w *
              dn k (fun w => eta s h a j (pth s h z j o) w) w)) := by
              refine mul_le_mul (by norm_num) q (dn_nonneg _ _ _) zero_le_one
          _ ≤ 1 * ((k + 1) * 2 ^ k * ((Ce S k * √h * (1 + ‖w‖)) * (Ce S k * √h * (1 + ‖w‖)))) := by
              gcongr
          _ = Cq S k * (1 + ‖w‖) ^ 2 * (√h * √h) := by rw [Cq]; ring
          _ = _ := by rw [mul_self_sqrt h0.le]
    _ = Cq S k * (1 + ‖w‖) ^ 2 * (n * h) := by simp; ring
    _ ≤ _ := by
        refine mul_le_of_le_one_right ?_ hn
        unfold Cq; positivity

/-- A crude bound for the martingale part. -/
theorem Mar_crude (hs : Force s S) {n : ℕ} {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1)
    {a : ℕ → ℝ} (hG : Good n h a) (z : E) (o : ℕ → E) (k : ℕ)
    (w : E) : dn k (Mar s h a z n o) w ≤
      (k + 1) * Ce S k * (1 + ‖w‖) * ∑ j ∈ range n, ‖o j‖ := by
  have C0 := Ce_nonneg hs k
  have w0 := norm_nonneg w
  have ce := fun j x => contDiff_eta hs h a j x
  refine (dn_sum _ (fun j _ => contDiff_const.inner ℝ (ce j _)) k w).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hj := mem_range.mp hj
  have b := eta_bound hs h0 hG hj (pth s h z j o) k w
  rw [mul_assoc, mul_assoc]
  refine dn_le fun i hi => ?_
  have := (innerSL ℝ (o j)).norm_iteratedFDeriv_comp_left (ca (ce j (pth s h z j o)) i w) le_rfl
  rw [innerSL_apply_norm] at this
  refine this.trans ?_
  have b' := (le_dn hi _ w).trans b
  have hh : √h ≤ 1 := Real.sqrt_le_one.mpr h1
  calc _ ≤ ‖o j‖ * (Ce S k * √h * (1 + ‖w‖)) := by gcongr
    _ ≤ ‖o j‖ * (Ce S k * 1 * (1 + ‖w‖)) := by gcongr
    _ = _ := by ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- One entry of a derivative of the martingale part. -/
theorem entry_exp (hs : Force s S) {n : ℕ} {h : ℝ} (h0 : 0 < h) (hn : n * h ≤ 1)
    {a : ℕ → ℝ} (hG : Good n h a) (z : E) (i : ℕ)
    (m : Fin i → E) (t : ℝ) :
    ∫⁻ o, ENNReal.ofReal (exp (t * |iteratedFDeriv ℝ i (Mar s h a z n o) 0 m|)) ∂PN E ≤
      ENNReal.ofReal (2 * exp ((|t| * Ce S i * ∏ l, ‖m l‖) ^ 2)) := by
  have C0 := Ce_nonneg hs i
  have P0 : 0 ≤ ∏ l, ‖m l‖ := prod_nonneg fun _ _ => norm_nonneg _
  have ce := fun j x => contDiff_eta hs h a j x
  obtain ⟨g, hg⟩ : ∃ g : ℕ → E → E, g = fun j x =>
    iteratedFDeriv ℝ i (fun w => eta s h a j x w) 0 m := ⟨_, rfl⟩
  have mg : ∀ j, Measurable (g j) := fun j => by
    rw [hg]
    have := stronglyMeasurable_iteratedFDeriv (F := fun x w => eta s h a j x w)
      (fun w => (continuous_eta hs.smooth.continuous j w).stronglyMeasurable) (fun x => ce j x) i 0
    exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin i => E) E m).continuous.comp_stronglyMeasurable
      this).measurable
  have hgb : ∀ j < n, ∀ x, ‖g j x‖ ≤ Ce S i * √h * ∏ l, ‖m l‖ := fun j hj x => by
    have b := (le_dn le_rfl _ 0).trans (eta_bound hs h0 hG hj x i 0)
    rw [norm_zero, add_zero, mul_one] at b
    rw [hg]
    exact (ContinuousMultilinearMap.le_opNorm _ m).trans (by gcongr)
  have e : ∀ o, iteratedFDeriv ℝ i (Mar s h a z n o) 0 m =
      ∑ j ∈ range n, ⟪o j, g j (pth s h z j o)⟫ := fun o => by
    have k := iteratedFDeriv_sum (𝕜 := ℝ) (i := i) (u := range n)
      (f := fun j w => ⟪o j, eta s h a j (pth s h z j o) w⟫)
      (fun j _ => (contDiff_const.inner ℝ (ce j _)).of_le (by exact_mod_cast le_top))
    have k' : iteratedFDeriv ℝ i (Mar s h a z n o) 0 = ∑ j ∈ range n, iteratedFDeriv ℝ i
        (fun w => ⟪o j, eta s h a j (pth s h z j o) w⟫) 0 := by
      have := congrFun k 0
      rw [Finset.sum_apply] at this; exact this
    rw [k', _root_.sum_apply]
    refine sum_congr rfl fun j _ => ?_
    have q := (innerSL ℝ (o j)).iteratedFDeriv_comp_left (ca (ce j (pth s h z j o)) i 0) le_rfl
    have := congrArg (fun A : E [×i]→L[ℝ] ℝ => A m) q
    rw [hg]; exact this
  have mm : ∀ j, Measurable[past E j] fun o => g j (pth s h z j o) := fun j =>
    (mg j).comp (measurable_pth hs.smooth.continuous z j)
  have main : ∀ τ : ℝ, |τ| = |t| → ∫⁻ o, ENNReal.ofReal (exp (τ *
      ∑ j ∈ range n, ⟪o j, g j (pth s h z j o)⟫)) ∂PN E ≤
        ENNReal.ofReal (exp ((|t| * Ce S i * ∏ l, ‖m l‖) ^ 2)) := by
    intro τ hτ
    have q := exp_martingale (E := E) (e := fun j o => τ • g j (pth s h z j o))
      (fun j => (mm j).const_smul τ) (c := |t| * (Ce S i * √h * ∏ l, ‖m l‖)) n
      (fun j hj o => by
        rw [norm_smul, Real.norm_eq_abs, hτ]
        exact mul_le_mul_of_nonneg_left (hgb j hj _) (abs_nonneg _))
    simp only [inner_smul_right] at q
    simp only [mul_sum]
    refine q.trans (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_))
    have hs2 := mul_self_sqrt h0.le
    calc _ = (n * (√h * √h)) * ((|t| * Ce S i * ∏ l, ‖m l‖) ^ 2 / 2) := by ring
      _ ≤ 1 * ((|t| * Ce S i * ∏ l, ‖m l‖) ^ 2 / 2) := by rw [hs2]; gcongr
      _ ≤ _ := by linarith [sq_nonneg (|t| * Ce S i * ∏ l, ‖m l‖)]
  have ms : Measurable fun o : ℕ → E => ∑ j ∈ range n, ⟪o j, g j (pth s h z j o)⟫ :=
    Finset.measurable_fun_sum _ fun j _ =>
      (measurable_pi_apply j).inner ((mm j).mono (past_le j) le_rfl)
  calc _ ≤ ∫⁻ o, (ENNReal.ofReal (exp (t * ∑ j ∈ range n, ⟪o j, g j (pth s h z j o)⟫)) +
        ENNReal.ofReal (exp (-t * ∑ j ∈ range n, ⟪o j, g j (pth s h z j o)⟫))) ∂PN E := by
        refine lintegral_mono fun o => ?_
        rw [e, ← ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le]
        refine ENNReal.ofReal_le_ofReal ?_
        have p1 := exp_pos (t * ∑ j ∈ range n, ⟪o j, g j (pth s h z j o)⟫)
        have p2 := exp_pos (-t * ∑ j ∈ range n, ⟪o j, g j (pth s h z j o)⟫)
        rcases abs_cases (∑ j ∈ range n, ⟪o j, g j (pth s h z j o)⟫) with ⟨q, _⟩ | ⟨q, _⟩
        · rw [q]; linarith
        · rw [q, mul_neg, ← neg_mul]; linarith
    _ ≤ ENNReal.ofReal (exp ((|t| * Ce S i * ∏ l, ‖m l‖) ^ 2)) +
        ENNReal.ofReal (exp ((|t| * Ce S i * ∏ l, ‖m l‖) ^ 2)) := by
        rw [lintegral_add_left (by fun_prop)]
        exact add_le_add (main t rfl) (main (-t) (abs_neg t))
    _ = _ := by rw [← ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le]; congr 1; ring

end RTS.OverBounds