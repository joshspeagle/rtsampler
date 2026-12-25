import RTS.Collapse.RankTwoThree.RankTwoTestFunction
import RTS.Collapse.RankTwoThree.VanishingErrorTests
import RTS.Collapse.LowRankNoise.CollapseLimitSemigroup

/-!
# Collapse for noise of rank two, weak noise and a small data score (paper: `res:collapse-two`)

Let `dim V = 2`, let the null factor be Gaussian with precision `m`, and put `ω = √(c m)`. If `γ_𝓜 ≤ ω / 10` and
`c sup |s_data| ≤ γ_𝓜 / 25`, then every finite law that the generator annihilates is carried by `𝓜` (`collapse`), and so is every weak limit of
stationary laws of the chain (`collapse_limit`).
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace RTS.RankTwoCollapse

open Sampler AnisoKick AnisoGenerator AnisoStationary AnisoInvariance AnisoForm AnisoCollapse AnisoIso AnisoModes
  AnisoTransverse AnisoCarried RankThree RankCollapse RankTwoReal RankTwoTest RankFamily

/-! ### Real inequalities -/

section real
variable {p ε b η ξ w R ν : ℝ}

/-- The arguments of `gp` lie in `[-1, 1]`. -/
theorem args (hw : w = exp (-(η / 2))) (η0 : 0 ≤ η) (b0 : 0 ≤ b) (b1 : b ≤ 1) (hξ : ξ ^ 2 ≤ b * η) (hR : (1 - w ^ 2) + w ^ 2 * b ≤ R)
    (R0 : 0 < R) : |w ^ 2 * b / R| ≤ 1 ∧ |w * (b - η) / R| ≤ 1 ∧ |(w ^ 2 * b - (1 - w ^ 2)) / R| ≤ 1 ∧ |w * ξ / R| ≤ 1 ∧ |w| ≤ 1 := by
  have w0 : 0 < w := by rw [hw]; exact exp_pos _
  have w1 : w ≤ 1 := by rw [hw, exp_le_one_iff]; linarith
  have we : w * η ≤ 1 - w ^ 2 := by rw [hw]; exact weight_eta η0
  have w2 : 0 ≤ 1 - w ^ 2 := by nlinarith
  have A0 : 0 ≤ w ^ 2 * b := by positivity
  have wb : w * b ≤ R := by
    have h1 : 0 ≤ (1 - w) * (1 + w * (1 - b)) := mul_nonneg (by linarith) (by have := mul_nonneg w0.le (sub_nonneg.mpr b1); linarith)
    linarith
  have wb0 : 0 ≤ w * b := by positivity
  have we0 : 0 ≤ w * η := by positivity
  have q : ∀ x, |x| ≤ R → |x / R| ≤ 1 := fun x hx => by rw [abs_div, abs_of_pos R0, div_le_one R0]; exact hx
  refine ⟨q _ (abs_le.mpr ⟨by linarith, by linarith⟩), q _ (abs_le.mpr ⟨by linarith, by linarith⟩),
    q _ (abs_le.mpr ⟨by linarith, by linarith⟩), q _ ?_, by rw [abs_of_pos w0]; exact w1⟩
  have h1 : |ξ| ≤ (b + η) / 2 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (b - η)]) (by positivity)
  rw [abs_mul, abs_of_pos w0]
  have := mul_le_mul_of_nonneg_left h1 w0.le
  linarith

/-- A bound for the logarithm on `[δ, 2]`. -/
theorem abs_log {δ t : ℝ} (δ0 : 0 < δ) (h1 : δ ≤ t) (h2 : t ≤ 2) : |log t| ≤ |log δ| + 1 := by
  have a1 := log_le_log δ0 h1
  have a2 := log_le_sub_one_of_pos (δ0.trans_le h1)
  have a3 := neg_abs_le (log δ)
  exact abs_le.mpr ⟨by linarith, by linarith [abs_nonneg (log δ)]⟩

section atoms
attribute [local irreducible] gp

theorem continuous_val {X : Type*} [TopologicalSpace X] {p b η ξ w R ν : X → ℝ} (ε : ℝ) (cp : Continuous p) (cb : Continuous b)
    (cη : Continuous η) (cξ : Continuous ξ) (cw : Continuous w) (cR : Continuous R) (R0 : ∀ x, R x ≠ 0) (cν : Continuous ν) :
    Continuous fun x => gp (p x) ε (b x) (w x ^ 2 * b x / R x) (w x * (b x - η x) / R x) ((w x ^ 2 * b x - (1 - w x ^ 2)) / R x)
      (w x * ξ x / R x) (w x) (ν x) := by
  have cJ : Continuous fun x => (R x)⁻¹ := cR.fun_inv₀ R0
  have h1 : Continuous fun x => w x ^ 2 * b x / R x := by
    simpa only [div_eq_mul_inv] using ((cw.fun_pow 2).fun_mul cb).fun_mul cJ
  have h2 : Continuous fun x => w x * (b x - η x) / R x := by
    simpa only [div_eq_mul_inv] using (cw.fun_mul (cb.fun_sub cη)).fun_mul cJ
  have h3 : Continuous fun x => (w x ^ 2 * b x - (1 - w x ^ 2)) / R x := by
    simpa only [div_eq_mul_inv] using (((cw.fun_pow 2).fun_mul cb).fun_sub (continuous_const.fun_sub (cw.fun_pow 2))).fun_mul cJ
  have h4 : Continuous fun x => w x * ξ x / R x := by
    simpa only [div_eq_mul_inv] using (cw.fun_mul cξ).fun_mul cJ
  have t : Continuous fun x => (![p x, ε, b x, w x ^ 2 * b x / R x, w x * (b x - η x) / R x, (w x ^ 2 * b x - (1 - w x ^ 2)) / R x,
      w x * ξ x / R x, w x, ν x] : Fin 9 → ℝ) := by
    refine continuous_pi fun j => ?_
    fin_cases j
    · exact cp
    · exact continuous_const
    · exact cb
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact cw
    · exact cν
  exact continuous_gp.comp t

theorem tendsto_val {ι : Type*} {l : Filter ι} {Ri νi : ι → ℝ} (p ε b η ξ w : ℝ) (hR : Tendsto Ri l (𝓝 R)) (R0 : R ≠ 0)
    (hν : Tendsto νi l (𝓝 ν)) : Tendsto (fun i => gp p ε b (w ^ 2 * b / Ri i) (w * (b - η) / Ri i) ((w ^ 2 * b - (1 - w ^ 2)) / Ri i)
      (w * ξ / Ri i) w (νi i)) l (𝓝 (gp p ε b (w ^ 2 * b / R) (w * (b - η) / R) ((w ^ 2 * b - (1 - w ^ 2)) / R) (w * ξ / R) w ν)) := by
  have d : ∀ x : ℝ, Tendsto (fun i => x / Ri i) l (𝓝 (x / R)) := fun x => tendsto_const_nhds.div hR R0
  have c : Continuous fun v : Fin 5 → ℝ => gp p ε b (v 0) (v 1) (v 2) (v 3) w (v 4) := by unfold gp x1 x2; fun_prop
  have t : Tendsto (fun i => (![w ^ 2 * b / Ri i, w * (b - η) / Ri i, (w ^ 2 * b - (1 - w ^ 2)) / Ri i, w * ξ / Ri i, νi i] : Fin 5 → ℝ)) l
      (𝓝 ![w ^ 2 * b / R, w * (b - η) / R, (w ^ 2 * b - (1 - w ^ 2)) / R, w * ξ / R, ν]) := by
    refine tendsto_pi_nhds.mpr fun j => ?_
    fin_cases j
    · exact d _
    · exact d _
    · exact d _
    · exact d _
    · exact hν
  exact (c.tendsto _).comp t

end atoms

end real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {V : Submodule ℝ E}

/-! ### The test function is smooth and bounded -/

section smooth
variable {c m : ℝ} (x₀ : Vᗮ)

theorem cs (μ : ℝ) (μ0 : 0 ≤ μ) (v x : E) : μ * ⟪v, disp x₀ x⟫ ^ 2 ≤ qd Vᗮ v * et μ x₀ x := by
  have h1 : ⟪v, disp x₀ x⟫ = ⟪Vᗮ.starProjection v, disp x₀ x⟫ := by
    rw [symm_proj, Vᗮ.starProjection_eq_self_iff.mpr (disp_mem x₀ x)]
  have h2 := abs_real_inner_le_norm (Vᗮ.starProjection v) (disp x₀ x)
  have h3 : ⟪v, disp x₀ x⟫ ^ 2 ≤ ‖Vᗮ.starProjection v‖ ^ 2 * ‖disp x₀ x‖ ^ 2 := by
    rw [h1, ← mul_pow, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  rw [qd_eq, et]
  have := mul_le_mul_of_nonneg_left h3 μ0
  linarith

theorem et_nonneg {μ : ℝ} (μ0 : 0 ≤ μ) (x : E) : 0 ≤ et μ x₀ x := by rw [et]; positivity

theorem wt_le (h : 0 ≤ c * m) (x : E) : wt V (c / 2) (gpot m x₀) x ≤ 1 := by
  rw [wt_gpot, exp_le_one_iff]; linarith [et_nonneg x₀ h x]

theorem la_lower (h : 0 ≤ c * m) (δ : ℝ) (z : E × E) : δ ≤ la c m δ x₀ z := by
  have h1 := cs x₀ (c * m) h z.2 z.1
  have h2 := mul_nonneg (mul_self_nonneg (wt V (c / 2) (gpot m x₀) z.1)) (sub_nonneg.mpr h1)
  rw [la]; linarith

theorem contDiff_tf2 (h : 0 ≤ c * m) (γ : ℝ) {δ : ℝ} (δ0 : 0 < δ) : ContDiff ℝ 3 (tf2 c m γ δ x₀) := by
  have c1 : ContDiff ℝ 3 fun z : E × E => wt V (c / 2) (gpot m x₀) z.1 := (contDiff_wt (c / 2) (contDiff_gpot m x₀)).comp contDiff_fst
  have c2 : ContDiff ℝ 3 fun z : E × E => qd Vᗮ z.2 := contDiff_qd.comp contDiff_snd
  have c3 : ContDiff ℝ 3 fun z : E × E => ⟪z.2, disp x₀ z.1⟫ := contDiff_snd.inner ℝ ((contDiff_disp x₀).comp contDiff_fst)
  have c4 : ContDiff ℝ 3 fun z : E × E => et (c * m) x₀ z.1 := (contDiff_et (c * m) x₀).comp contDiff_fst
  have p : ∀ z, dd V c δ (gpot m x₀) z ≠ 0 := fun z => (δ0.trans_le (dd_lower (wt_le x₀ h) z)).ne'
  have c5 : ContDiff ℝ 3 (dd V c δ (gpot m x₀)) :=
    contDiff_const.add (contDiff_const.mul ((c1.mul c1).mul (contDiff_const.add (contDiff_const.mul c2))))
  have c6 : ContDiff ℝ 3 (cg c m γ δ x₀) := (contDiff_const.mul (c1.mul c3)).mul (c5.inv p)
  have c7 : ContDiff ℝ 3 (ch c m δ x₀) := (contDiff_const.add ((c1.mul c1).mul (contDiff_const.add c2))).mul (c5.inv p)
  have c8 : ContDiff ℝ 3 (la c m δ x₀) :=
    contDiff_const.add ((c1.mul c1).mul ((c2.mul c4).add (contDiff_const.mul (c3.mul c3))))
  exact contDiff_const.mul ((((c5.log p).add c6).add (contDiff_const.mul (c6.mul c7))).add
    (contDiff_const.mul (c8.log fun z => (δ0.trans_le (la_lower x₀ h δ z)).ne')))

end smooth

/-! ### The main theorem -/

section main
variable {c τ r m : ℝ} {sd : V → V} {x₀ : Vᗮ}

/-- The quantities at a point. -/
theorem facts (hc : 0 < c) (hγ : 0 < rate c τ r) (m0 : 0 < m) (hb : ∀ x, c * ‖sd x‖ ≤ rate c τ r / 25) (z : Phase E) :
    wt V (c / 2) (gpot m x₀) z.1 = exp (-(et (c * m) x₀ z.1 / 2)) ∧ 0 ≤ et (c * m) x₀ z.1 ∧ 0 ≤ qd Vᗮ (z.2 : E) ∧ qd Vᗮ (z.2 : E) ≤ 1 ∧
      (√(c * m) * ⟪(z.2 : E), disp x₀ z.1⟫) ^ 2 ≤ qd Vᗮ (z.2 : E) * et (c * m) x₀ z.1 ∧
      |c / rate c τ r * ⟪(z.2 : E), (sd (V.orthogonalProjectionOnto z.1) : E)⟫| ≤ 1 / 25 := by
  have cm : 0 ≤ c * m := by positivity
  refine ⟨wt_gpot c m x₀ z.1, et_nonneg x₀ cm _, qd_nonneg _, ?_, ?_, ?_⟩
  · have h1 := one_sub_qd (V := V) (norm_dir z.2)
    rw [← qd_eq] at h1
    linarith [qd_nonneg (V := V) (z.2 : E)]
  · rw [mul_pow, Real.sq_sqrt cm]; exact cs x₀ (c * m) cm _ _
  · have h1 := abs_real_inner_le_norm (z.2 : E) (sd (V.orthogonalProjectionOnto z.1) : E)
    rw [norm_dir, one_mul] at h1
    have h2 := (mul_le_mul_of_nonneg_left h1 hc.le).trans (hb (V.orthogonalProjectionOnto z.1))
    rw [abs_mul, abs_div, abs_of_pos hc, abs_of_pos hγ, div_mul_eq_mul_div, div_le_iff₀ hγ]
    linarith

variable [MeasurableSpace E] [BorelSpace E]

/-- **`res:collapse-two`: rank two, weak noise.** -/
theorem collapse (hc : 0 < c) (hγ : 0 < rate c τ r) (hk : Module.finrank ℝ V = 2) (hs : Continuous sd) (m0 : 0 < m)
    (hom : rate c τ r ≤ √(c * m) / 10) (hb : ∀ x, c * ‖sd x‖ ≤ rate c τ r / 25)
    {μ : Measure (Phase E)} [IsFiniteMeasure μ] (h : ∀ f : E × E → ℝ, ContDiff ℝ 3 f → HasCompactSupport f →
      ∫ z, gen (1 / 2) c τ (score V sd (gsc m x₀)) (fun _ => r • V.starProjection) f (up z) ∂μ = 0) :
    ∀ᵐ z ∂μ, z ∈ man V (gsc m x₀) := by
  have cm : 0 < c * m := by positivity
  obtain ⟨om, eom⟩ : ∃ om, om = √(c * m) := ⟨_, rfl⟩
  have om0 : 0 < om := by rw [eom]; exact Real.sqrt_pos.mpr cm
  have om2 : om ^ 2 = c * m := by rw [eom]; exact Real.sq_sqrt cm.le
  obtain ⟨γ, eγ⟩ : ∃ γ, γ = rate c τ r := ⟨_, rfl⟩
  have γ0 : 0 < γ := by rw [eγ]; exact hγ
  obtain ⟨ε, eε⟩ : ∃ ε, ε = γ / om := ⟨_, rfl⟩
  have ε0 : 0 ≤ ε := by rw [eε]; positivity
  have ε1 : ε ≤ 1 / 10 := by
    rw [eε, div_le_iff₀ om0]; rw [← eγ, ← eom] at hom; linarith
  -- the quantities as functions on the phase space
  obtain ⟨w, ew⟩ : ∃ w : Phase E → ℝ, w = fun z => wt V (c / 2) (gpot m x₀) z.1 := ⟨_, rfl⟩
  obtain ⟨b, eb⟩ : ∃ b : Phase E → ℝ, b = fun z => qd Vᗮ (z.2 : E) := ⟨_, rfl⟩
  obtain ⟨η, eη⟩ : ∃ η : Phase E → ℝ, η = fun z => et (c * m) x₀ z.1 := ⟨_, rfl⟩
  obtain ⟨ξ, eξ⟩ : ∃ ξ : Phase E → ℝ, ξ = fun z => om * ⟪(z.2 : E), disp x₀ z.1⟫ := ⟨_, rfl⟩
  obtain ⟨p, ep⟩ : ∃ p : Phase E → ℝ, p = fun z => c / rate c τ r * ⟪(z.2 : E), (sd (V.orthogonalProjectionOnto z.1) : E)⟫ := ⟨_, rfl⟩
  obtain ⟨Λ, eΛ⟩ : ∃ Λ : Phase E → ℝ, Λ = fun z => w z ^ 2 * (b z * η z - ξ z ^ 2) := ⟨_, rfl⟩
  have fa : ∀ z, w z = exp (-(η z / 2)) ∧ 0 ≤ η z ∧ 0 ≤ b z ∧ b z ≤ 1 ∧ ξ z ^ 2 ≤ b z * η z ∧ |p z| ≤ 1 / 25 := fun z => by
    rw [ew, eb, eη, eξ, ep, eom]; exact facts hc hγ m0 hb z
  have cd : Continuous fun z : Phase E => disp x₀ z.1 := (contDiff_disp (n := 0) x₀).continuous.comp continuous_fst
  have cw : Continuous w := by rw [ew]; exact (contDiff_wt (n := 0) (c / 2) (contDiff_gpot m x₀)).continuous.comp continuous_fst
  have cb : Continuous b := by
    rw [eb]; exact (contDiff_qd (n := 0)).continuous.comp (continuous_subtype_val.comp continuous_snd)
  have cη : Continuous η := by rw [eη]; exact (contDiff_et (n := 0) (c * m) x₀).continuous.comp continuous_fst
  have cu : Continuous fun z : Phase E => (z.2 : E) := continuous_subtype_val.comp continuous_snd
  have cξ : Continuous ξ := by rw [eξ]; exact continuous_const.mul (cu.inner cd)
  have cp : Continuous p := by
    rw [ep]
    exact continuous_const.mul (cu.inner (continuous_subtype_val.comp (hs.comp
      (V.orthogonalProjectionOnto.continuous.comp continuous_fst))))
  have cΛ : Continuous Λ := by rw [eΛ]; fun_prop
  have w0 : ∀ z, 0 < w z := fun z => by rw [(fa z).1]; exact exp_pos _
  have w1 : ∀ z, w z ≤ 1 := fun z => by rw [(fa z).1, exp_le_one_iff]; linarith [(fa z).2.1]
  have w2 : ∀ z, 0 ≤ 1 - w z ^ 2 := fun z => by nlinarith [w0 z, w1 z]
  have Λ0 : ∀ z, 0 ≤ Λ z := fun z => by
    rw [eΛ]; exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (fa z).2.2.2.2.1)
  have A0 : ∀ z, 0 ≤ w z ^ 2 * b z := fun z => mul_nonneg (sq_nonneg _) (fa z).2.2.1
  obtain ⟨d, ed⟩ : ∃ d : ℕ → ℝ, d = fun i : ℕ => 1 / ((i : ℝ) + 1) := ⟨_, rfl⟩
  have d0 : ∀ i, 0 < d i := fun i => by rw [ed]; positivity
  have d1 : ∀ i, d i ≤ 1 := fun i => by
    rw [ed]; exact (div_le_one (by positivity)).mpr (by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])
  have dl : Tendsto d atTop (𝓝 0) := by rw [ed]; exact tendsto_one_div_add_atTop_nhds_zero_nat
  have Rp : ∀ i z, 0 < (1 - w z ^ 2) + w z ^ 2 * b z + d i := fun i z => by linarith [w2 z, A0 z, d0 i]
  have Lp : ∀ i z, 0 < d i + Λ z := fun i z => by linarith [Λ0 z, d0 i]
  -- the value of the generator
  obtain ⟨G, eG⟩ : ∃ G : ℕ → Phase E → ℝ, G = fun i z => gp (p z) ε (b z) (w z ^ 2 * b z / ((1 - w z ^ 2) + w z ^ 2 * b z + d i))
      (w z * (b z - η z) / ((1 - w z ^ 2) + w z ^ 2 * b z + d i)) ((w z ^ 2 * b z - (1 - w z ^ 2)) / ((1 - w z ^ 2) + w z ^ 2 * b z + d i))
      (w z * ξ z / ((1 - w z ^ 2) + w z ^ 2 * b z + d i)) (w z) (Λ z / (d i + Λ z)) := ⟨_, rfl⟩
  have cG : ∀ i, Continuous (G i) := fun i => by
    rw [eG]
    refine continuous_val ε cp cb cη cξ cw (by fun_prop) (fun z => (Rp i z).ne') ?_
    exact cΛ.div (continuous_const.add cΛ) fun z => (Lp i z).ne'
  have ν1 : ∀ i z, |Λ z / (d i + Λ z)| ≤ 1 := fun i z => by
    rw [abs_of_nonneg (div_nonneg (Λ0 z) (Lp i z).le), div_le_one (Lp i z)]; linarith [d0 i]
  obtain ⟨D, D0, hD⟩ := gp_bound
  have bG : ∀ i z, |G i z| ≤ D := fun i z => by
    obtain ⟨f1, f2, f3, f4, f5, f6⟩ := fa z
    obtain ⟨a1, a2, a3, a4, a5⟩ := args f1 f2 f3 f4 f5 (by linarith [d0 i]) (Rp i z)
    have := hD ![p z, ε, b z, w z ^ 2 * b z / ((1 - w z ^ 2) + w z ^ 2 * b z + d i),
      w z * (b z - η z) / ((1 - w z ^ 2) + w z ^ 2 * b z + d i), (w z ^ 2 * b z - (1 - w z ^ 2)) / ((1 - w z ^ 2) + w z ^ 2 * b z + d i),
      w z * ξ z / ((1 - w z ^ 2) + w z ^ 2 * b z + d i), w z, Λ z / (d i + Λ z)] fun j => by
        fin_cases j
        · exact f6.trans (by norm_num)
        · change |ε| ≤ 1
          rw [abs_of_nonneg ε0]; linarith
        · change |b z| ≤ 1
          rw [abs_of_nonneg f3]; exact f4
        · exact a1
        · exact a2
        · exact a3
        · exact a4
        · exact a5
        · exact ν1 i z
    rw [eG]; exact this
  obtain ⟨W, eW⟩ : ∃ W : Phase E → ℝ, W = fun z => w z * (b z + η z) / 100 := ⟨_, rfl⟩
  have cW : Continuous W := by rw [eW]; fun_prop
  have W0 : ∀ z, 0 ≤ W z := fun z => by
    have := w0 z; have := (fa z).2.1; have := (fa z).2.2.1
    rw [eW]; positivity
  have W1 : ∀ z, W z ≤ 1 := fun z => by
    obtain ⟨f1, f2, f3, f4, -, -⟩ := fa z
    have h1 : w z * η z ≤ 1 - w z ^ 2 := by rw [f1]; exact weight_eta f2
    have h2 : w z * b z ≤ 1 := by have := mul_le_mul (w1 z) f4 f3 zero_le_one; linarith
    have h3 : W z = (w z * b z + w z * η z) / 100 := by rw [eW]; ring
    have h4 := sq_nonneg (w z)
    rw [h3]; linarith
  have key := null_of_family (lam := 1 / 2) (c := c) (τ := τ) (s := score V sd (gsc m x₀)) (by
      have : Continuous (gsc m x₀) := by unfold gsc; fun_prop
      unfold score; fun_prop) (continuous_const (y := r • V.starProjection)) h
    (W := fun z => γ * W z) (continuous_const.mul cW) (fun z => mul_nonneg γ0.le (W0 z))
    (e := fun i z => max 0 (γ * W z - γ * G i z)) (fun i => continuous_const.max ((continuous_const.mul cW).sub (continuous_const.mul (cG i))))
    (fun i z => le_max_left _ _) (D := γ * 1 + γ * D)
    (fun i z => max_le (by positivity) (by
      have h1 := mul_le_mul_of_nonneg_left (W1 z) γ0.le
      have h2 := mul_le_mul_of_nonneg_left (neg_le_of_abs_le (bG i z)) γ0.le
      linarith))
    (fun z => by
      obtain ⟨f1, f2, f3, f4, f5, f6⟩ := fa z
      have we : w z * η z ≤ 1 - w z ^ 2 := by rw [f1]; exact weight_eta f2
      rcases (add_nonneg (w2 z) (A0 z)).eq_or_lt with h0 | h0
      · -- the points of the manifold
        have h1 : 1 - w z ^ 2 = 0 := by linarith [w2 z, A0 z]
        have h2 : b z = 0 := by
          have : w z ^ 2 * b z = 0 := by linarith [w2 z, A0 z]
          exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 (w0 z).ne')
        have h3 : η z = 0 := by
          have : w z * η z = 0 := le_antisymm (by linarith) (mul_nonneg (w0 z).le f2)
          exact (mul_eq_zero.mp this).resolve_left (w0 z).ne'
        have h4 : ξ z = 0 := by
          rw [h2, zero_mul] at f5
          exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm f5 (sq_nonneg _))
        have h5 : Λ z = 0 := by rw [eΛ]; simp only [h2, h4]; ring
        have h6 : ∀ i, max 0 (γ * W z - γ * G i z) = 0 := fun i => by
          have g1 : W z = 0 := by rw [eW]; simp only [h2, h3]; ring
          have g2 : G i z = 0 := by rw [eG]; simp only [h1, h2, h3, h4, h5, gp]; ring
          rw [g1, g2]; simp
        simp only [h6]; exact tendsto_const_nhds
      · have t1 : Tendsto (fun i => (1 - w z ^ 2) + w z ^ 2 * b z + d i) atTop (𝓝 ((1 - w z ^ 2) + w z ^ 2 * b z)) := by
          simpa using dl.const_add ((1 - w z ^ 2) + w z ^ 2 * b z)
        obtain ⟨ν, t2, hν⟩ : ∃ ν, Tendsto (fun i => Λ z / (d i + Λ z)) atTop (𝓝 ν) ∧ (b z * η z - ξ z ^ 2 = 0 ∧ ν = 0 ∨ ν = 1) := by
          rcases (Λ0 z).eq_or_lt with g0 | g0
          · refine ⟨0, ?_, Or.inl ⟨?_, rfl⟩⟩
            · rw [← g0]; simp
            · have g1 : w z ^ 2 * (b z * η z - ξ z ^ 2) = 0 := by rw [eΛ] at g0; exact g0.symm
              exact (mul_eq_zero.mp g1).resolve_left (pow_ne_zero 2 (w0 z).ne')
          · refine ⟨1, ?_, Or.inr rfl⟩
            have g1 : Tendsto (fun i => d i + Λ z) atTop (𝓝 (0 + Λ z)) := dl.add_const _
            have g2 := (tendsto_const_nhds (x := Λ z)).div g1 (by rw [zero_add]; exact g0.ne')
            rwa [zero_add, div_self g0.ne'] at g2
        have t3 := tendsto_val (p z) ε (b z) (η z) (ξ z) (w z) t1 h0.ne' t2
        have t3 : Tendsto (fun i => G i z) atTop (𝓝 (gp (p z) ε (b z) (w z ^ 2 * b z / ((1 - w z ^ 2) + w z ^ 2 * b z))
            (w z * (b z - η z) / ((1 - w z ^ 2) + w z ^ 2 * b z)) ((w z ^ 2 * b z - (1 - w z ^ 2)) / ((1 - w z ^ 2) + w z ^ 2 * b z))
            (w z * ξ z / ((1 - w z ^ 2) + w z ^ 2 * b z)) (w z) ν)) := by
          rw [eG]; exact t3
        have low := gp_lower f1 f2 f3 f4 f5 f6 ε0 ε1 rfl h0 hν
        have t4 := (tendsto_const_nhds (x := (0 : ℝ))).max ((tendsto_const_nhds (x := γ * W z)).sub (t3.const_mul γ))
        rwa [max_eq_left] at t4
        have : W z ≤ _ := le_trans (le_of_eq (by rw [eW])) low
        have := mul_le_mul_of_nonneg_left this γ0.le
        linarith)
    fun i => ⟨tf2 c m (rate c τ r) (d i) x₀, contDiff_tf2 x₀ cm.le _ (d0 i), ?_, fun z => ?_⟩
  · filter_upwards [key] with z hz
    obtain ⟨-, f2, f3, -, -, -⟩ := fa z
    have h1 : W z = 0 := (mul_eq_zero.mp hz).resolve_left γ0.ne'
    have h2 : w z * (b z + η z) = 0 := by rw [eW] at h1; linarith
    have h3 : b z + η z = 0 := (mul_eq_zero.mp h2).resolve_left (w0 z).ne'
    have h4 : qd Vᗮ (z.2 : E) = 0 := by have : b z = 0 := by linarith
                                        rwa [eb] at this
    have h5 : et (c * m) x₀ z.1 = 0 := by have : η z = 0 := by linarith
                                          rwa [eη] at this
    constructor
    · rw [qd_eq] at h4
      have h5 : Vᗮ.starProjection (z.2 : E) = 0 := norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h4)
      have h6 := Submodule.starProjection_add_starProjection_orthogonal (K := V) (z.2 : E)
      rw [h5, add_zero] at h6
      rw [← h6]; exact (V.orthogonalProjectionOnto _).2
    · rw [et] at h5
      have h6 := norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp ((mul_eq_zero.mp h5).resolve_left cm.ne'))
      rw [disp_eq] at h6
      have h7 : Vᗮ.orthogonalProjectionOnto z.1 - x₀ = 0 := Subtype.ext h6
      change gsc m x₀ (Vᗮ.orthogonalProjectionOnto z.1) = 0
      rw [gsc, h7, smul_zero, neg_zero]
  · -- the test function is bounded
    refine ⟨(|log (d i)| + 1) + 1 + 1 / 2 * (1 * 1) + 1 / 2 * (|log (d i)| + 1), fun z => ?_⟩
    obtain ⟨f1, f2, f3, f4, f5, -⟩ := fa z
    obtain ⟨a1, a2, a3, a4, a5⟩ := args f1 f2 f3 f4 f5 (by linarith [d0 i]) (Rp i z)
    have we : w z * η z ≤ 1 - w z ^ 2 := by rw [f1]; exact weight_eta f2
    have r1 : dd V c (d i) (gpot m x₀) (up z) = (1 - w z ^ 2) + w z ^ 2 * b z + d i := by
      have q1 : wt V (c / 2) (gpot m x₀) (up z).1 = w z := by rw [ew]; rfl
      have q2 : qd Vᗮ (up z).2 = b z := by rw [eb]; rfl
      rw [dd_eq, q1, q2]; ring
    have r2 : cg c m (rate c τ r) (d i) x₀ (up z) = ε * (w z * ξ z / ((1 - w z ^ 2) + w z ^ 2 * b z + d i)) := by
      rw [cg, r1, eε, ew, eξ, ← eγ]
      change γ * (wt V (c / 2) (gpot m x₀) z.1 * ⟪(z.2 : E), disp x₀ z.1⟫) * _ = _
      field_simp
    have r3 : ch c m (d i) x₀ (up z) = (w z ^ 2 * b z - (1 - w z ^ 2)) / ((1 - w z ^ 2) + w z ^ 2 * b z + d i) := by
      rw [ch, r1, ew, eb]
      change (-1 + wt V (c / 2) (gpot m x₀) z.1 * wt V (c / 2) (gpot m x₀) z.1 * (1 + qd Vᗮ (z.2 : E))) * _ = _
      ring
    have r4 : la c m (d i) x₀ (up z) = d i + Λ z := by
      rw [la, eΛ, ew, eb, eη, eξ]
      change d i + wt V (c / 2) (gpot m x₀) z.1 * wt V (c / 2) (gpot m x₀) z.1 * (qd Vᗮ (z.2 : E) * et (c * m) x₀ z.1 +
        -(c * m) * (⟪(z.2 : E), disp x₀ z.1⟫ * ⟪(z.2 : E), disp x₀ z.1⟫)) = _
      rw [← om2]; ring
    have L1 : Λ z ≤ 1 := by
      have h1 : w z * b z ≤ 1 := by have := mul_le_mul (w1 z) f4 f3 zero_le_one; linarith
      have h2 : (w z * b z) * (w z * η z) ≤ 1 * 1 :=
        mul_le_mul h1 (by linarith [sq_nonneg (w z)]) (mul_nonneg (w0 z).le f2) zero_le_one
      have h3 : 0 ≤ w z ^ 2 * ξ z ^ 2 := by positivity
      have h4 : Λ z = (w z * b z) * (w z * η z) - w z ^ 2 * ξ z ^ 2 := by rw [eΛ]; ring
      rw [h4]; linarith
    have R1 : (1 - w z ^ 2) + w z ^ 2 * b z ≤ 1 := by nlinarith [mul_nonneg (sq_nonneg (w z)) (sub_nonneg.mpr f4)]
    have b1 := abs_log (d0 i) (t := (1 - w z ^ 2) + w z ^ 2 * b z + d i) (by linarith [w2 z, A0 z]) (by linarith [d1 i])
    have b2 := abs_log (d0 i) (t := d i + Λ z) (by linarith [Λ0 z]) (by linarith [d1 i])
    have b3 : |ε * (w z * ξ z / ((1 - w z ^ 2) + w z ^ 2 * b z + d i))| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg ε0]
      calc _ ≤ 1 * 1 := mul_le_mul (by linarith) a4 (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    rw [tf2, r1, r2, r3, r4, abs_mul, abs_neg, abs_one, one_mul]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add b1 b3)) ?_)) ?_)
    · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul b3 a3 (abs_nonneg _) zero_le_one) (by norm_num)
    · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact mul_le_mul_of_nonneg_left b2 (by norm_num)
  · -- the value of the generator
    have g := tf2_gen (r := r) (δ := d i) hγ hk sd x₀ z (w := w z) (b := b z) (η := η z) (p := p z) (ε := ε) (ξ := ξ z)
      (R := (1 - w z ^ 2) + w z ^ 2 * b z + d i) (Λ := Λ z) (by rw [ew]) (by rw [eb]) (by rw [eη]) rfl (by rw [ep])
      (by rw [eξ, ← om2]; ring) (by rw [eε, eξ, ← eγ]; field_simp) (by ring) (Rp i z) (by rw [eΛ]) (Lp i z)
    have h1 := le_max_right 0 (γ * W z - γ * G i z)
    have h2 : G i z = gp (p z) ε (b z) (w z ^ 2 * b z / ((1 - w z ^ 2) + w z ^ 2 * b z + d i))
      (w z * (b z - η z) / ((1 - w z ^ 2) + w z ^ 2 * b z + d i)) ((w z ^ 2 * b z - (1 - w z ^ 2)) / ((1 - w z ^ 2) + w z ^ 2 * b z + d i))
      (w z * ξ z / ((1 - w z ^ 2) + w z ^ 2 * b z + d i)) (w z) (Λ z / (d i + Λ z)) := by rw [eG]
    rw [g, ← eγ, ← h2]
    linarith

/-- The same for weak limits of stationary laws of the chain as the step size tends to zero. -/
theorem collapse_limit (hc : 0 < c) (hγ : 0 < rate c τ r) (hk : Module.finrank ℝ V = 2) (hs : Continuous sd) (m0 : 0 < m)
    (hom : rate c τ r ≤ √(c * m) / 10) (hb : ∀ x, c * ‖sd x‖ ≤ rate c τ r / 25)
    {ι : Type*} {l : Filter ι} [NeBot l] {h : ι → ℝ} (h0 : ∀ᶠ i in l, 0 < h i) (hl : Tendsto h l (𝓝 0))
    {μ : ι → ProbabilityMeasure (Phase E)} {ν : ProbabilityMeasure (Phase E)}
    (st : ∀ᶠ i in l, Stat (step KK (score V sd (gsc m x₀)) (fun _ => r • V.starProjection) c τ (h i))
      (μ i : Measure (Phase E))) (lim : Tendsto μ l (𝓝 ν)) :
    ∀ᵐ z ∂(ν : Measure (Phase E)), z ∈ man V (gsc m x₀) := by
  have cs : Continuous (score V sd (gsc m x₀)) := by
    have : Continuous (gsc m x₀) := by unfold gsc; fun_prop
    unfold score; fun_prop
  exact collapse hc hγ hk hs m0 hom hb fun f hf kf => weak_limit measurable_KK shear_KK cs continuous_const c τ h0 hl st lim hf kf

end main

end RTS.RankTwoCollapse
