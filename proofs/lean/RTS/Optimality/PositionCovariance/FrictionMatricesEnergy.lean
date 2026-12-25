import RTS.Directional.MiniBatchBias.MiniBatchTorusSpace

/-!
# One energy for all friction matrices between two bounds (paper: `thm:strong-general`)

The energy is `|v + a x|² + W x` with `W = 2 U - a² |x|² + const` and a small `a > 0`. `energy`: it satisfies the hypotheses of
`MinibatchTheorem.Space` with the scalar friction `g₀`, so that all results for the constant friction can be used for the sizes and the
moments. The dissipation inequality holds with the same constants for every matrix `M` with `g₀ |b|² ≤ b · M b` and `|M| ≤ Gm`. The matrix is not
related to the position. The mixed term `2 a x · M v` is absorbed by `2 v · M v` and by the inward force.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.CovaEnergy

open StepLyap ChainBounds MinibatchTheorem MinibatchInstances

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {U : E → ℝ} {s : E → E}

/-- The part of the energy that depends on the position. -/
noncomputable def Wc (U : E → ℝ) (a ζ : ℝ) (x : E) : ℝ := 2 * U x - a ^ 2 * ‖x‖ ^ 2 + 2 * ζ

/-- Its gradient. -/
noncomputable def gc (s : E → E) (a : ℝ) (x : E) : E := (-2 : ℝ) • s x - (2 * a ^ 2) • x

/-- The part of first order in the step, for every friction matrix `M`. -/
theorem first (s : E → E) (a : ℝ) (M : E →L[ℝ] E) (z : E × E) :
    2 * ⟪z.2 + a • z.1, s z.1 - M z.2 + a • z.2⟫ + ⟪z.2, gc s a z.1⟫ =
      -2 * ⟪z.2, M z.2⟫ + 2 * a * ‖z.2‖ ^ 2 + 2 * a * ⟪z.1, s z.1⟫ - 2 * a * ⟪z.1, M z.2⟫ := by
  simp only [gc, inner_add_left, inner_add_right, inner_sub_right, inner_smul_left, inner_smul_right, conj_trivial,
    real_inner_self_eq_norm_sq, real_inner_comm z.1 z.2]
  ring

/-- **The first-order part is negative where the state is large**, for every friction matrix between the bounds. -/
theorem diss {g₀ Gm a α ζ : ℝ} (α0 : 0 < α) (inw : ∀ x, ⟪x, s x⟫ ≤ -α * ‖x‖ ^ 2 + ζ) (a0 : 0 < a) (ha : a * (2 + Gm ^ 2 / α) ≤ g₀)
    {M : E →L[ℝ] E} (lo : ∀ b, g₀ * ‖b‖ ^ 2 ≤ ⟪b, M b⟫) (hi : ‖M‖ ≤ Gm) (z : E × E) :
    2 * ⟪z.2 + a • z.1, s z.1 - M z.2 + a • z.2⟫ + ⟪z.2, gc s a z.1⟫ ≤ -g₀ * ‖z.2‖ ^ 2 - a * α * ‖z.1‖ ^ 2 + 2 * a * ζ := by
  obtain ⟨x, v⟩ := z
  rw [first]
  simp only
  have i := mul_le_mul_of_nonneg_left (inw x) a0.le
  have m : -⟪x, M v⟫ ≤ ‖x‖ * (Gm * ‖v‖) := by
    have h1 := neg_abs_le ⟪x, M v⟫
    have h2 := abs_real_inner_le_norm x (M v)
    have h3 : ‖x‖ * ‖M v‖ ≤ ‖x‖ * (Gm * ‖v‖) := by gcongr; exact (M.le_opNorm v).trans (by gcongr)
    linarith
  have y : 2 * (‖x‖ * (Gm * ‖v‖)) ≤ α * ‖x‖ ^ 2 + Gm ^ 2 / α * ‖v‖ ^ 2 := by
    have e : α * ‖x‖ ^ 2 + Gm ^ 2 / α * ‖v‖ ^ 2 - 2 * (‖x‖ * (Gm * ‖v‖)) = (α * ‖x‖ - Gm * ‖v‖) ^ 2 / α := by
      field_simp; ring
    have : 0 ≤ (α * ‖x‖ - Gm * ‖v‖) ^ 2 / α := by positivity
    linarith
  have m' := mul_le_mul_of_nonneg_left (m.trans (by linarith : _ ≤ (α * ‖x‖ ^ 2 + Gm ^ 2 / α * ‖v‖ ^ 2) / 2)) a0.le
  have h := mul_le_mul_of_nonneg_right ha (sq_nonneg ‖v‖)
  have l := lo v
  linarith

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

set_option maxHeartbeats 1000000 in
/-- The energy for a nonnegative potential. -/
theorem energy_nonneg (hU : ContDiff ℝ ∞ U) (U0 : ∀ x, 0 ≤ U x) (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫)
    {S : ℕ → ℝ} (hs : Force s S) {α ζ g₀ Gm : ℝ} (α0 : 0 < α) (inw : ∀ x, ⟪x, s x⟫ ≤ -α * ‖x‖ ^ 2 + ζ) (g0 : 0 < g₀)
    (gm : g₀ ≤ Gm) : ∃ a κ K L C d : ℝ, Space ({0} : Set E) id volume U s (gc s a) (Wc U a ζ) S g₀ a κ K L C ∧ 0 < d ∧
      (∀ z : E × E, Vq a (Wc U a ζ) z ≤ d * (1 + ‖z‖ ^ 2)) ∧ (∀ z : E × E, ‖z‖ ^ 2 ≤ d * (1 + Vq a (Wc U a ζ) z)) ∧
      ∀ M : E →L[ℝ] E, (∀ b, g₀ * ‖b‖ ^ 2 ≤ ⟪b, M b⟫) → ‖M‖ ≤ Gm → ∀ z : E × E,
        2 * ⟪z.2 + a • z.1, s z.1 - M z.2 + a • z.2⟫ + ⟪z.2, gc s a z.1⟫ ≤ -κ * Vq a (Wc U a ζ) z + K := by
  have z0 : 0 ≤ ζ := by simpa using inw 0
  obtain ⟨l, hl'⟩ : ∃ l, l = S 1 := ⟨_, rfl⟩
  have l0 : 0 ≤ l := hl' ▸ (norm_nonneg _).trans (hs.bound 1 le_rfl 0)
  have hl : ∀ x y, ‖s x - s y‖ ≤ l * ‖x - y‖ := hl' ▸ lip_of hs.smooth (hs.bound 1 le_rfl)
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = ‖s 0‖ := ⟨_, rfl⟩
  have σ0 : 0 ≤ σ := hσ ▸ norm_nonneg _
  have low := grows hU gr U0 z0 inw
  -- the number `a`
  obtain ⟨a, ha⟩ : ∃ a, a = min (√α / 2) (g₀ / (2 + Gm ^ 2 / α)) := ⟨_, rfl⟩
  have a0 : 0 < a := by rw [ha]; positivity
  have a2 : a ^ 2 ≤ α / 4 := by
    have : a ≤ √α / 2 := by rw [ha]; exact min_le_left _ _
    calc a ^ 2 ≤ (√α / 2) ^ 2 := by gcongr
      _ = α / 4 := by rw [div_pow, sq_sqrt α0.le]; norm_num
  have a3 : a * (2 + Gm ^ 2 / α) ≤ g₀ := (le_div_iff₀ (by positivity)).mp (by rw [ha]; exact min_le_right _ _)
  suffices H : ∃ κ K L C d : ℝ, Space ({0} : Set E) id volume U s (gc s a) (Wc U a ζ) S g₀ a κ K L C ∧ 0 < d ∧
      (∀ z : E × E, Vq a (Wc U a ζ) z ≤ d * (1 + ‖z‖ ^ 2)) ∧ (∀ z : E × E, ‖z‖ ^ 2 ≤ d * (1 + Vq a (Wc U a ζ) z)) ∧
      ∀ M : E →L[ℝ] E, (∀ b, g₀ * ‖b‖ ^ 2 ≤ ⟪b, M b⟫) → ‖M‖ ≤ Gm → ∀ z : E × E,
        2 * ⟪z.2 + a • z.1, s z.1 - M z.2 + a • z.2⟫ + ⟪z.2, gc s a z.1⟫ ≤ -κ * Vq a (Wc U a ζ) z + K by
    obtain ⟨κ, K, L, C, d, H⟩ := H
    exact ⟨a, κ, K, L, C, d, H⟩
  obtain ⟨W, hW⟩ : ∃ W, W = Wc U a ζ := ⟨_, rfl⟩
  have eW : ∀ x, W x = 2 * U x - a ^ 2 * ‖x‖ ^ 2 + 2 * ζ := fun x => by rw [hW, Wc]
  have cW : Continuous W := by
    have := hU.continuous
    rw [hW]; unfold Wc; fun_prop
  rw [← hW]
  have ax : ∀ x : E, a ^ 2 * ‖x‖ ^ 2 ≤ α / 4 * ‖x‖ ^ 2 := fun x => by gcongr
  have W1 : ∀ x, α / 2 * ‖x‖ ^ 2 ≤ W x := fun x => by rw [eW]; linarith [low x, ax x]
  have W0 : ∀ x, 0 ≤ W x := fun x => le_trans (by positivity) (W1 x)
  -- lower bounds for the energy
  have lx : ∀ z : E × E, α / 2 * ‖z.1‖ ^ 2 ≤ Vq a W z := fun z => by
    rw [Vq]; linarith [sq_nonneg ‖z.2 + a • z.1‖, W1 z.1]
  have V0 : ∀ z : E × E, 0 ≤ Vq a W z := fun z => le_trans (by positivity) (lx z)
  have lv : ∀ z : E × E, ‖z.2‖ ^ 2 ≤ 2 * Vq a W z := fun z => by
    have b1 : ‖z.2‖ ≤ ‖z.2 + a • z.1‖ + a * ‖z.1‖ := by
      have e : z.2 = (z.2 + a • z.1) - a • z.1 := by abel
      conv_lhs => rw [e]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul a, Real.norm_eq_abs, abs_of_pos a0]
    have b2 : ‖z.2‖ ^ 2 ≤ (‖z.2 + a • z.1‖ + a * ‖z.1‖) ^ 2 := by gcongr
    rw [Vq]
    linarith [sq_nonneg (‖z.2 + a • z.1‖ - a * ‖z.1‖), ax z.1, W1 z.1, W0 z.1]
  have l1 : ∀ z : E × E, ‖z.1‖ ^ 2 ≤ 2 / α * Vq a W z := fun z => by
    rw [div_mul_eq_mul_div, le_div_iff₀ α0]; linarith [lx z]
  have ns : ∀ x, ‖s x‖ ^ 2 ≤ 2 * σ ^ 2 + 2 * l ^ 2 * ‖x‖ ^ 2 := fun x => by
    have b1 : ‖s x‖ ≤ σ + l * ‖x‖ := by
      have := hl x 0
      rw [sub_zero] at this
      rw [hσ]; linarith [norm_sub_norm_le (s x) (s 0)]
    calc _ ≤ (σ + l * ‖x‖) ^ 2 := by gcongr
      _ ≤ _ := by nlinarith [sq_nonneg (σ - l * ‖x‖)]
  obtain ⟨c₂, hc₂⟩ : ∃ c₂, c₂ = 2 * σ ^ 2 + 2 * l ^ 2 * (2 / α) := ⟨_, rfl⟩
  have c20 : 0 ≤ c₂ := by rw [hc₂]; positivity
  have nsV : ∀ z : E × E, ‖s z.1‖ ^ 2 ≤ c₂ * (1 + Vq a W z) := fun z => by
    have b := mul_le_mul_of_nonneg_left (l1 z) (by positivity : 0 ≤ 2 * l ^ 2)
    have b1 : 0 ≤ 2 * l ^ 2 * (2 / α) := by positivity
    have b2 : 0 ≤ 2 * σ ^ 2 * Vq a W z := mul_nonneg (by positivity) (V0 z)
    rw [hc₂]; linarith [ns z.1]
  -- an upper bound for the energy
  have hUu : ∀ x, U x ≤ U 0 + σ ^ 2 + (1 + l) * ‖x‖ ^ 2 := fun x => by
    have := descent hU gr l0 hl 0 x
    rw [zero_add] at this
    have i := neg_le_of_abs_le (abs_real_inner_le_norm x (s 0))
    rw [← hσ] at i
    nlinarith [sq_nonneg (‖x‖ - σ), sq_nonneg ‖x‖, sq_nonneg σ]
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = α / 4 + 2 * (1 + l) := ⟨_, rfl⟩
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ = 2 * U 0 + 2 * σ ^ 2 + 2 * ζ := ⟨_, rfl⟩
  have c10 : 0 < c₁ := by rw [hc₁]; positivity
  have c00 : 0 ≤ c₀ := by rw [hc₀]; have := U0 0; positivity
  have uV : ∀ z : E × E, Vq a W z ≤ 2 * ‖z.2‖ ^ 2 + c₁ * ‖z.1‖ ^ 2 + c₀ := fun z => by
    have b1 : ‖z.2 + a • z.1‖ ^ 2 ≤ (‖z.2‖ + a * ‖z.1‖) ^ 2 := by
      gcongr
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos a0]
    have b2 := hUu z.1
    rw [Vq, eW, hc₁, hc₀]
    linarith [sq_nonneg (‖z.2‖ - a * ‖z.1‖), ax z.1]
  have iU : Integrable (fun x => exp (-U x)) (volume : Measure E) := by
    refine ((gauss_int (E := E) (by positivity : 0 < 3 / 8 * α)).const_mul (exp ζ)).mono'
      (by have := hU.continuous; fun_prop) (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), ← exp_add]
    exact exp_le_exp.mpr (by linarith [low x])
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = min (g₀ / 2) (a * α / c₁) := ⟨_, rfl⟩
  have κ0 : 0 < κ := by rw [hκ]; positivity
  have κ1 : κ ≤ g₀ / 2 := by rw [hκ]; exact min_le_left _ _
  have κ2 : κ * c₁ ≤ a * α := (le_div_iff₀ c10).mp (by rw [hκ]; exact min_le_right _ _)
  have key : ∀ M : E →L[ℝ] E, (∀ b, g₀ * ‖b‖ ^ 2 ≤ ⟪b, M b⟫) → ‖M‖ ≤ Gm → ∀ z : E × E,
      2 * ⟪z.2 + a • z.1, s z.1 - M z.2 + a • z.2⟫ + ⟪z.2, gc s a z.1⟫ ≤ -κ * Vq a W z + (2 * a * ζ + κ * c₀) :=
    fun M lo hi z => by
      refine (diss α0 inw a0 a3 lo hi z).trans ?_
      have b2 := mul_le_mul_of_nonneg_left (uV z) κ0.le
      have b3 := mul_le_mul_of_nonneg_right κ1 (sq_nonneg ‖z.2‖)
      have b4 := mul_le_mul_of_nonneg_right κ2 (sq_nonneg ‖z.1‖)
      linarith
  have T : Space ({0} : Set E) id volume U s (gc s a) W S g₀ a κ (2 * a * ζ + κ * c₀) (2 * l) (2 + 9 * c₂ + α) := by
    have big : ∀ z : E × E, 0 ≤ 1 + Vq a W z := fun z => by linarith [V0 z]
    refine ⟨⟨g0, a0.le, κ0, by positivity, by positivity, by positivity, W0, cW, fun x d => ?_, fun z => ?_,
      fun z => ?_, fun z => ?_, fun z => ?_⟩, hs, fun g hg x => ?_, fun g hg z => ?_, fun Q => ?_,
      ⟨measurable_id, fun x => by simp, fun g hg x => ?_⟩, TargetLaw.base_space, hU, gr, fun g hg x => ?_, iU, ?_⟩
    · have b1 := descent hU gr l0 hl x d
      have b2 : 0 ≤ a ^ 2 * ‖d‖ ^ 2 := by positivity
      rw [eW, eW, gc, norm_add_sq_real, inner_sub_right, inner_smul_right, inner_smul_right, real_inner_comm d x]
      linarith
    · have := lv z
      have b1 : 0 ≤ (9 * c₂ + α) * (1 + Vq a W z) := mul_nonneg (by positivity) (big z)
      linarith
    · have := nsV z
      have b1 : 0 ≤ (2 + 8 * c₂ + α) * (1 + Vq a W z) := mul_nonneg (by positivity) (big z)
      linarith
    · have b1 : ‖gc s a z.1‖ ^ 2 ≤ (2 * ‖s z.1‖ + 2 * a ^ 2 * ‖z.1‖) ^ 2 := by
        gcongr
        rw [gc]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * a ^ 2)]
        norm_num
      have b2 : (2 * ‖s z.1‖ + 2 * a ^ 2 * ‖z.1‖) ^ 2 ≤ 8 * ‖s z.1‖ ^ 2 + 8 * (a ^ 2 * (a ^ 2 * ‖z.1‖ ^ 2)) := by
        linarith [sq_nonneg (2 * ‖s z.1‖ - 2 * a ^ 2 * ‖z.1‖)]
      have b3 : a ^ 2 * (a ^ 2 * ‖z.1‖ ^ 2) ≤ α / 4 * (α / 4 * ‖z.1‖ ^ 2) := by gcongr
      have b4 := mul_le_mul_of_nonneg_left (lx z) α0.le
      have b5 : 0 ≤ (2 + c₂) * (1 + Vq a W z) := mul_nonneg (by positivity) (big z)
      linarith [nsV z]
    · have := key (g₀ • ContinuousLinearMap.id ℝ E) (fun b => by
        simp [inner_smul_right, real_inner_self_eq_norm_sq]) (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos g0]
        exact (mul_le_of_le_one_right g0.le ContinuousLinearMap.norm_id_le).trans gm) z
      simpa using this
    · rw [Set.mem_singleton_iff.mp hg, add_zero]
    · rw [Set.mem_singleton_iff.mp hg]
      have : z + ((0 : E), (0 : E)) = z := add_zero z
      rw [this]
    · have fin : ∀ z : E × E, Vq a W z ≤ Q → ‖z‖ ≤ 1 + 2 / α * |Q| + 2 * |Q| := fun z hz => by
        have q := hz.trans (le_abs_self Q)
        have b1 := (l1 z).trans (mul_le_mul_of_nonneg_left q (by positivity))
        have b2 := lv z
        have b3 : 0 ≤ 2 / α * |Q| := by positivity
        have b4 := abs_nonneg Q
        rw [Prod.norm_def]
        refine max_le ?_ ?_
        · nlinarith [sq_nonneg (‖z.1‖ - 1), norm_nonneg z.1]
        · nlinarith [sq_nonneg (‖z.2‖ - 1), norm_nonneg z.2]
      refine ⟨2 * (1 + 2 / α * |Q| + 2 * |Q|), fun z z' hz hz' => ⟨0, rfl, ?_⟩⟩
      have : z' + ((0 : E), (0 : E)) - z = z' - z := by
        rw [show ((0 : E), (0 : E)) = 0 from rfl, add_zero]
      rw [this]
      exact (norm_sub_le _ _).trans (by linarith [fin z hz, fin z' hz'])
    · rw [Set.mem_singleton_iff.mp hg, add_zero]
    · rw [Set.mem_singleton_iff.mp hg, add_zero]
    · obtain ⟨θ, hθ⟩ : ∃ θ, θ = min (1 / 8) (α / (8 * c₁)) := ⟨_, rfl⟩
      have θ0 : 0 < θ := by rw [hθ]; positivity
      have θ1 : θ ≤ 1 / 8 := by rw [hθ]; exact min_le_left _ _
      have θ2 : θ * c₁ ≤ α / 8 := by
        have := (le_div_iff₀ (by positivity)).mp (hθ ▸ min_le_right (1 / 8) (α / (8 * c₁))); linarith
      refine ⟨θ, θ0, ?_⟩
      have := isProbabilityMeasure_tilted iU
      have g1 : Integrable (fun v : E => exp (2 * θ * ‖v‖ ^ 2)) (stdGaussian E) :=
        ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal (.of_forall fun _ => (exp_pos _).le)).mpr (by
          rw [NoiseMoments.lintegral_exp_sq (by linarith)]; exact ENNReal.ofReal_lt_top)⟩
      have g2 : Integrable (fun x : E => exp (θ * c₁ * ‖x‖ ^ 2)) (volume.tilted fun x => -U x) := by
        rw [integrable_tilted_iff iU]
        refine ((gauss_int (E := E) (by positivity : 0 < α / 4)).const_mul (exp ζ)).mono'
          (by have := hU.continuous; fun_prop) (.of_forall fun x => ?_)
        rw [smul_eq_mul, ← exp_add, Real.norm_eq_abs, abs_of_pos (exp_pos _), ← exp_add]
        have := mul_le_mul_of_nonneg_right θ2 (sq_nonneg ‖x‖)
        exact exp_le_exp.mpr (by linarith [low x])
      refine ((g2.mul_prod g1).const_mul (exp (θ * c₀))).mono' ?_ (.of_forall fun z => ?_)
      · have : Continuous (Vq a W : E × E → ℝ) := by unfold Vq; fun_prop
        fun_prop
      · rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), ← exp_add, ← exp_add]
        exact exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left (uV z) θ0.le])
  have n1 : ∀ z : E × E, ‖z.1‖ ^ 2 ≤ ‖z‖ ^ 2 := fun z => by gcongr; exact norm_fst_le z
  have n2 : ∀ z : E × E, ‖z.2‖ ^ 2 ≤ ‖z‖ ^ 2 := fun z => by gcongr; exact norm_snd_le z
  refine ⟨κ, _, _, _, 2 + c₁ + c₀ + 2 / α + 2, T, by positivity, fun z => ?_, fun z => ?_, key⟩
  · refine (uV z).trans ?_
    have b1 := mul_le_mul_of_nonneg_left (n1 z) c10.le
    have b2 := n2 z
    have p := sq_nonneg ‖z‖
    have q : 0 ≤ (2 / α + 2) * (1 + ‖z‖ ^ 2) := by positivity
    have q' : 0 ≤ c₀ * ‖z‖ ^ 2 := by positivity
    linarith
  · have b1 := l1 z
    have b2 := lv z
    have v := V0 z
    have p1 : 0 ≤ 2 / α * Vq a W z := by positivity
    have q : 0 ≤ (2 + c₁ + c₀) * (1 + Vq a W z) := by positivity
    have q' : 0 ≤ 2 / α := by positivity
    have : ‖z‖ ^ 2 ≤ 2 / α * Vq a W z + 2 * Vq a W z := by
      rw [Prod.norm_def]
      rcases max_cases ‖z.1‖ ‖z.2‖ with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> linarith
    linarith

/-- **The energy.** For every target with an inward force and all bounds `0 < g₀ ≤ Gm` there is one energy that satisfies the
hypotheses of the constant friction `g₀`, is comparable with `|z|²`, and decreases for every friction matrix between the bounds. -/
theorem energy (hU : ContDiff ℝ ∞ U) (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫) {S : ℕ → ℝ} (hs : Force s S) {α ζ g₀ Gm : ℝ}
    (α0 : 0 < α) (inw : ∀ x, ⟪x, s x⟫ ≤ -α * ‖x‖ ^ 2 + ζ) (g0 : 0 < g₀) (gm : g₀ ≤ Gm) :
    ∃ (u : ℝ) (g : E → E) (W : E → ℝ) (a κ K L C d : ℝ),
      Space ({0} : Set E) id volume (fun x => U x + u) s g W S g₀ a κ K L C ∧ 0 < d ∧
      (∀ z : E × E, Vq a W z ≤ d * (1 + ‖z‖ ^ 2)) ∧ (∀ z : E × E, ‖z‖ ^ 2 ≤ d * (1 + Vq a W z)) ∧
      ∀ M : E →L[ℝ] E, (∀ b, g₀ * ‖b‖ ^ 2 ≤ ⟪b, M b⟫) → ‖M‖ ≤ Gm → ∀ z : E × E,
        2 * ⟪z.2 + a • z.1, s z.1 - M z.2 + a • z.2⟫ + ⟪z.2, g z.1⟫ ≤ -κ * Vq a W z + K := by
  obtain ⟨c, hc⟩ := below hU gr α0 (by simpa using inw 0) inw
  obtain ⟨a, κ, K, L, C, d, H⟩ := energy_nonneg (hU.add contDiff_const) (fun x => by linarith [hc x])
    (fun x w => by rw [fderiv_add_const, gr]) hs α0 inw g0 gm (U := fun x => U x + -c)
  exact ⟨-c, _, _, a, κ, K, L, C, d, H⟩

end RTS.CovaEnergy
