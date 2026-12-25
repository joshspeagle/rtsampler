import RTS.Optimality.BoundAttained.NearTargetsDefs
import RTS.Optimality.PositionCovariance.FrictionMatricesEnergy

/-!
# The energy at all targets near a given one (paper: `thm:optimal`)

The energy of `CovaEnergy` is `V (x, v) = |v + a x|² + 2 U x - a² |x|² + const` with a small `a > 0`. Here it is brought into the form `LamDefs.En`.
* `deriv`: its derivative.
* `taylor`: Taylor's formula of second order, with a remainder below a multiple of `|d|²`. It needs only the Lipschitz constant of the score.
* `energy`: for every target of class (b), every bounded shift `p` of the score and all friction matrices between two bounds there is one energy that
  decreases along the drift. The shift `t p y` is bounded, so it costs at most a multiple of `|v + a x|`, which the dissipation absorbs.
-/

open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.LamEn

open StepLyap ChainBounds MinibatchTheorem MinibatchInstances CovaEnergy LamDefs CutSharp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {U : E → ℝ} {s p : E → E} {G : E → E →L[ℝ] E}

/-- The energy is smooth. -/
theorem smooth (hU : ContDiff ℝ ∞ U) (a ζ : ℝ) : ContDiff ℝ ∞ (Vq a (Wc U a ζ) : E × E → ℝ) := by
  have h1 : ContDiff ℝ ∞ fun z : E × E => ‖z.2 + a • z.1‖ ^ 2 := (contDiff_snd.add (contDiff_fst.const_smul a)).norm_sq ℝ
  have h2 : ContDiff ℝ ∞ fun z : E × E => U z.1 := hU.comp contDiff_fst
  have h3 : ContDiff ℝ ∞ fun z : E × E => ‖z.1‖ ^ 2 := contDiff_fst.norm_sq ℝ
  exact h1.add (((contDiff_const.mul h2).sub (contDiff_const.mul h3)).add contDiff_const)

/-- **The derivative of the energy.** -/
theorem deriv (hU : ContDiff ℝ ∞ U) (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫) (a ζ : ℝ) (z d : E × E) :
    fderiv ℝ (Vq a (Wc U a ζ)) z d = 2 * ⟪z.2 + a • z.1, d.2 + a • d.1⟫ + ⟪d.1, gc s a z.1⟫ := by
  have h1 : HasFDerivAt (fun z : E × E => z.2 + a • z.1) (ContinuousLinearMap.snd ℝ E E + a • ContinuousLinearMap.fst ℝ E E) z :=
    hasFDerivAt_snd.add (hasFDerivAt_fst.const_smul a)
  have h2 : HasFDerivAt (fun z : E × E => U z.1) ((fderiv ℝ U z.1).comp (ContinuousLinearMap.fst ℝ E E)) z :=
    ((hU.differentiable (by simp)) z.1).hasFDerivAt.comp z hasFDerivAt_fst
  have h3 : HasFDerivAt (fun z : E × E => z.1) (ContinuousLinearMap.fst ℝ E E) z := hasFDerivAt_fst
  have h : HasFDerivAt (Vq a (Wc U a ζ)) _ z := h1.norm_sq.add (((h2.const_mul 2).sub (h3.norm_sq.const_mul (a ^ 2))).add_const (2 * ζ))
  rw [h.fderiv]
  simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, gr, gc, inner_sub_right, inner_smul_right,
    real_inner_comm d.1]
  ring

/-- The potential along a step, from both sides. -/
theorem potential (hU : ContDiff ℝ ∞ U) (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫) {l : ℝ} (l0 : 0 ≤ l)
    (hl : ∀ x y, ‖s x - s y‖ ≤ l * ‖x - y‖) (x d : E) : |U (x + d) - U x + ⟪d, s x⟫| ≤ l * ‖d‖ ^ 2 := by
  have a1 := descent hU gr l0 hl x d
  have a2 := descent (U := fun x => -U x) (s := fun x => -s x) hU.neg (fun x w => by rw [fderiv_fun_neg]; simp [gr]) l0
    (fun x y => by rw [neg_sub_neg, norm_sub_rev]; exact hl x y) x d
  rw [inner_neg_right] at a2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Taylor's formula for the energy.** -/
theorem taylor (hU : ContDiff ℝ ∞ U) (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫) {l : ℝ} (l0 : 0 ≤ l)
    (hl : ∀ x y, ‖s x - s y‖ ≤ l * ‖x - y‖) {a : ℝ} (a0 : 0 ≤ a) (ζ : ℝ) (z d : E × E) :
    |Vq a (Wc U a ζ) (z + d) - Vq a (Wc U a ζ) z - fderiv ℝ (Vq a (Wc U a ζ)) z d| ≤ ((1 + a) ^ 2 + 2 * l + a ^ 2) * ‖d‖ ^ 2 := by
  have n1 := norm_fst_le d
  have n2 := norm_snd_le d
  have e : Vq a (Wc U a ζ) (z + d) - Vq a (Wc U a ζ) z - fderiv ℝ (Vq a (Wc U a ζ)) z d =
      ‖d.2 + a • d.1‖ ^ 2 + 2 * (U (z.1 + d.1) - U z.1 + ⟪d.1, s z.1⟫) - a ^ 2 * ‖d.1‖ ^ 2 := by
    have e1 : (z + d).2 + a • (z + d).1 = (z.2 + a • z.1) + (d.2 + a • d.1) := by
      simp only [Prod.fst_add, Prod.snd_add]; module
    rw [deriv hU gr]
    simp only [Vq, Wc]
    rw [e1, norm_add_sq_real, Prod.fst_add, norm_add_sq_real z.1, gc, inner_sub_right, inner_smul_right, inner_smul_right, real_inner_comm z.1 d.1]
    ring
  have b1 : ‖d.2 + a • d.1‖ ^ 2 ≤ (1 + a) ^ 2 * ‖d‖ ^ 2 := by
    rw [← mul_pow]
    gcongr
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg a0]
    linarith [mul_le_mul_of_nonneg_left n1 a0]
  have b2 : ‖d.1‖ ^ 2 ≤ ‖d‖ ^ 2 := by gcongr
  have b3 := abs_le.mp (potential hU gr l0 hl z.1 d.1)
  have b4 := mul_le_mul_of_nonneg_left b2 l0
  have b5 := mul_le_mul_of_nonneg_left b2 (sq_nonneg a)
  have b6 : 0 ≤ a ^ 2 * ‖d.1‖ ^ 2 := by positivity
  have b7 := sq_nonneg ‖d.2 + a • d.1‖
  have b8 : 0 ≤ (1 + a) ^ 2 * ‖d‖ ^ 2 := by positivity
  rw [e]
  exact abs_le.mpr ⟨by linarith [b3.1], by linarith [b3.2]⟩

/-- A shift of the force by a bounded vector is absorbed by the dissipation. -/
theorem shift {κ K B V : ℝ} (κ0 : 0 < κ) {t : ℝ} (ht : |t| ≤ 1) {b u r : E} (hu : ‖u‖ ≤ B) (hb : ‖b‖ ^ 2 ≤ V)
    (h : 2 * ⟪b, r⟫ ≤ -κ * V + K) : 2 * ⟪b, r - t • u⟫ ≤ -(κ / 2) * V + (K + 2 * B ^ 2 / κ) := by
  have B0 : 0 ≤ B := (norm_nonneg _).trans hu
  have h1 : -(t * ⟪b, u⟫) ≤ ‖b‖ * B := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    calc _ ≤ 1 * (‖b‖ * ‖u‖) := by gcongr; exact abs_real_inner_le_norm _ _
      _ ≤ _ := by rw [one_mul]; gcongr
  have h2 : 2 * (‖b‖ * B) ≤ κ / 2 * ‖b‖ ^ 2 + 2 * B ^ 2 / κ := by
    have : κ / 2 * ‖b‖ ^ 2 + 2 * B ^ 2 / κ - 2 * (‖b‖ * B) = (κ * ‖b‖ - 2 * B) ^ 2 / (2 * κ) := by field_simp; ring
    have := this ▸ (by positivity : 0 ≤ (κ * ‖b‖ - 2 * B) ^ 2 / (2 * κ))
    linarith
  have h3 := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ κ / 2)
  rw [inner_sub_right, inner_smul_right]
  linarith

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **The energy.** For every target of class (b), every bounded smooth `p` and all friction matrices `G y` between two positive bounds there is one energy
that is comparable to `1 + |z|²`, has bounded second derivatives, and decreases along the drift at infinity, uniformly in `|t| ≤ 1` and in the point `y` where
the friction matrix and the shift are evaluated. -/
theorem energy {g₀ Gm : ℝ} (T : InfoValue.Target U s) (bp : BD p) (g0 : 0 < g₀) (lo : ∀ x b, g₀ * ‖b‖ ^ 2 ≤ ⟪b, G x b⟫) (hi : ∀ x, ‖G x‖ ≤ Gm) :
    ∃ V c₀ C₀, En V s p G c₀ C₀ := by
  obtain ⟨S, hs⟩ := T.force
  obtain ⟨α, ζ, α0, inw⟩ := T.inward
  obtain ⟨c, hc⟩ := below T.smooth T.grad α0 (by simpa using inw 0) inw
  have sU : ContDiff ℝ ∞ fun x => U x + -c := T.smooth.add contDiff_const
  have gU : ∀ x w, fderiv ℝ (fun x => U x + -c) x w = -⟪s x, w⟫ := fun x w => by rw [fderiv_add_const, T.grad]
  obtain ⟨a, κ, K, L, C, d, Sp, d0, top, low, ds⟩ := energy_nonneg sU (fun x => by linarith [hc x]) gU hs α0 inw g0 (le_max_left g₀ Gm)
  obtain ⟨B, B0, hB⟩ := bp.bound
  obtain ⟨l, hl'⟩ : ∃ l, l = S 1 := ⟨_, rfl⟩
  have l0 : 0 ≤ l := hl' ▸ (norm_nonneg _).trans (hs.bound 1 le_rfl 0)
  have hl : ∀ x y, ‖s x - s y‖ ≤ l * ‖x - y‖ := hl' ▸ lip_of hs.smooth (hs.bound 1 le_rfl)
  have H := Sp.conf
  have a0 := H.a0
  have κ0 := H.κ0
  have K0 := H.K0
  obtain ⟨V, hV⟩ : ∃ V, V = Vq a (Wc (fun x => U x + -c) a ζ) := ⟨_, rfl⟩
  have V0 : ∀ z, 0 ≤ V z := fun z => by rw [hV]; exact Vq_nonneg H z
  obtain ⟨c₁, h₁⟩ : ∃ c₁, c₁ = 2 * (1 + a) ^ 2 + 2 * ‖s 0‖ + 2 * l + 2 * a ^ 2 := ⟨_, rfl⟩
  obtain ⟨c₂, h₂⟩ : ∃ c₂, c₂ = (1 + a) ^ 2 + 2 * l + a ^ 2 := ⟨_, rfl⟩
  obtain ⟨c₃, h₃⟩ : ∃ c₃, c₃ = K + 2 * B ^ 2 / κ := ⟨_, rfl⟩
  have c10 : 0 ≤ c₁ := by rw [h₁]; positivity
  have c20 : 0 ≤ c₂ := by rw [h₂]; positivity
  have c30 : 0 ≤ c₃ := by rw [h₃]; positivity
  refine ⟨V, κ / 2, d + c₁ + c₂ + c₃, by positivity, by rw [hV]; exact smooth sU a ζ, V0, fun z => ?_, fun z => ?_, fun z => ?_, fun z w => ?_,
    fun t ht z y => ?_⟩
  · have := V0 z
    rw [hV] at this ⊢
    refine (low z).trans ?_
    gcongr; linarith
  · rw [hV]
    refine (top z).trans ?_
    gcongr; linarith
  · obtain ⟨N, hN⟩ : ∃ N, N = √(1 + ‖z‖ ^ 2) := ⟨_, rfl⟩
    have N0 : 0 ≤ N := by rw [hN]; exact sqrt_nonneg _
    have N1 : 1 ≤ N := by rw [hN]; exact one_le_sqrt.mpr (by linarith [sq_nonneg ‖z‖])
    have zN : ‖z‖ ≤ N := by rw [hN]; exact le_sqrt_of_sq_le (by linarith)
    have xN := (norm_fst_le z).trans zN
    have vN := (norm_snd_le z).trans zN
    rw [← hN]
    refine le_trans (ContinuousLinearMap.opNorm_le_bound _ (by positivity : 0 ≤ c₁ * N) fun w => ?_) (by gcongr; linarith)
    have n1 := norm_fst_le w
    have n2 := norm_snd_le w
    rw [hV, deriv sU gU, Real.norm_eq_abs]
    have b1 : ‖z.2 + a • z.1‖ ≤ (1 + a) * N := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg a0]
      linarith [mul_le_mul_of_nonneg_left xN a0]
    have b2 : ‖w.2 + a • w.1‖ ≤ (1 + a) * ‖w‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg a0]
      linarith [mul_le_mul_of_nonneg_left n1 a0]
    have b3 : ‖s z.1‖ ≤ (‖s 0‖ + l) * N := by
      have := hl z.1 0
      rw [sub_zero] at this
      have h1 := norm_sub_norm_le (s z.1) (s 0)
      have h2 := mul_le_mul_of_nonneg_left xN l0
      have h3 := mul_le_mul_of_nonneg_left N1 (norm_nonneg (s 0))
      linarith
    have b4 : ‖gc s a z.1‖ ≤ (2 * ‖s 0‖ + 2 * l + 2 * a ^ 2) * N := by
      rw [gc]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 2 * a ^ 2)]
      norm_num
      linarith [mul_le_mul_of_nonneg_left xN (by positivity : 0 ≤ 2 * a ^ 2)]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_two]
    calc _ ≤ 2 * (((1 + a) * N) * ((1 + a) * ‖w‖)) + ‖w‖ * ((2 * ‖s 0‖ + 2 * l + 2 * a ^ 2) * N) := by
          gcongr
          · exact (abs_real_inner_le_norm _ _).trans (by gcongr)
          · exact (abs_real_inner_le_norm _ _).trans (by gcongr)
      _ = _ := by rw [h₁]; ring
  · rw [hV]
    refine (taylor sU gU l0 hl a0 ζ z w).trans ?_
    rw [← h₂]
    gcongr; linarith
  · have g := ds (G y) (lo y) ((hi y).trans (le_max_right _ _)) z
    have hb : ‖z.2 + a • z.1‖ ^ 2 ≤ V z := by rw [hV, Vq]; linarith [H.W0 z.1]
    have e : fderiv ℝ V z (z.2, s z.1 - t • p y - G y z.2) =
        2 * ⟪z.2 + a • z.1, (s z.1 - G y z.2 + a • z.2) - t • p y⟫ + ⟪z.2, gc s a z.1⟫ := by
      rw [hV, deriv sU gU]
      congr 3
      simp only
      abel
    rw [e]
    rw [← hV] at g
    have := shift (K := K - ⟪z.2, gc s a z.1⟫) κ0 ht (hB y) hb (r := s z.1 - G y z.2 + a • z.2) (by linarith)
    have k : c₃ ≤ d + c₁ + c₂ + c₃ := by linarith
    rw [h₃] at k ⊢
    linarith

end RTS.LamEn
