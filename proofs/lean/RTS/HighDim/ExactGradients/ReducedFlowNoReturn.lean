import RTS.Dynamics.GaussianPlane.RadiusCosineChain

/-!
# The reduced flow does not return to `Q = 0` up to time `π/√2` (paper: `hyp:L`, first step)

In the limit `D → ∞` the exact Gaussian flow moves `R = |x|²/D` and `Q = x·u/√D` by `R' = 2Q`, `Q' = 1 - (R - Q²)`
(`SturmFlow.field 1`). A trajectory that starts from a full refresh has `Q = 0`. If it has `Q = 0` again at a time
`T ≤ π/√2`, then it is the fixed point `R = 1` (`no_return`). With the conserved quantity `(R - Q²) e^{-R}` this gives a strict
increase of `W(R) = R e^{-R}` over every trajectory of orbital angle at most `π/√2` (`drop`), uniformly on compact
sets (`uniform_drop`).
-/

open Real Set Filter Topology

namespace RTS.RadiusFlow

open SturmFlow RadialChain

/-- `f² k / g` is continuous at a common simple zero of `f` and `g`. -/
theorem continuousAt_sq_mul_div {f g k : ℝ → ℝ} {f' g' a : ℝ} (hf : HasDerivAt f f' a) (hg : HasDerivAt g g' a)
    (f0 : f a = 0) (g0 : g a = 0) (g1 : g' ≠ 0) (hk : ContinuousAt k a) : ContinuousAt (fun t => f t ^ 2 * (k t / g t)) a := by
  rw [continuousAt_iff_punctured_nhds, f0]
  have L := ((hasDerivAt_iff_tendsto_slope.mp hf).div (hasDerivAt_iff_tendsto_slope.mp hg) g1).mul
    ((hf.continuousAt.mul hk).tendsto.mono_left (nhdsWithin_le_nhds (s := {a}ᶜ)))
  rw [Pi.mul_apply, f0, zero_mul, mul_zero] at L
  rw [zero_pow two_ne_zero, zero_mul]
  refine L.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have : t - a ≠ 0 := sub_ne_zero.mpr ht
  simp only [Pi.div_apply, Pi.mul_apply, slope_def_field, f0, g0, sub_zero]
  rw [div_div_div_cancel_right₀ this]
  ring

/-- **No return.** A solution from `Q = 0` that is at `Q = 0` again at a time `T ∈ (0, π/√2]` starts at `R = 1`. -/
theorem no_return {z : ℝ → ℝ × ℝ} (hz : ∀ t, HasDerivAt z (field 1 (z t)) t) {T : ℝ} (T0 : 0 < T) (hT : T * √2 ≤ π)
    (h0 : (z 0).2 = 0) (h1 : (z T).2 = 0) : (z 0).1 = 1 := by
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = π / T := ⟨_, rfl⟩
  have μT : μ * T = π := by rw [hμ]; field_simp
  have μ0 : 0 < μ := by rw [hμ]; positivity
  have μ2 : 2 ≤ μ ^ 2 := by
    have : √2 ≤ μ := by rwa [hμ, le_div_iff₀ T0, mul_comm]
    nlinarith [sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), sqrt_nonneg (2 : ℝ)]
  have ls : ∀ t, HasDerivAt (fun t => sin (μ * t)) (cos (μ * t) * μ) t := fun t => by
    simpa using ((hasDerivAt_id t).const_mul μ).sin
  let Y : ℝ → ℝ := fun t => 1 - ((z t).1 - (z t).2 ^ 2)
  have dQ : ∀ t, HasDerivAt (fun t => (z t).2) (Y t) t := fun t => by simpa using snd_deriv hz t
  have dY : ∀ t, HasDerivAt Y (-2 * (z t).2 + 2 * (z t).2 * Y t) t := fun t =>
    (((fst_deriv hz t).fun_sub ((dQ t).fun_pow 2)).const_sub 1).congr_deriv (by push_cast; ring)
  let c : ℝ → ℝ := fun t => μ * cos (μ * t) / sin (μ * t)
  have hc : ∀ t ∈ Ioo 0 T, HasDerivAt c (-μ ^ 2 - c t ^ 2) t := fun t ht => by
    have s : sin (μ * t) ≠ 0 := (sin_pos_of_pos_of_lt_pi (mul_pos μ0 ht.1) (μT ▸ mul_lt_mul_of_pos_left ht.2 μ0)).ne'
    refine ((((hasDerivAt_id t).const_mul μ).cos.const_mul μ).fun_div (ls t) s).congr_deriv ?_
    simp only [c, id]
    field_simp
  let N : ℝ → ℝ := fun t => (z t).2 ^ 2 * c t - (z t).2 * Y t + 2 / 3 * (z t).2 ^ 3
  have hN : ∀ t ∈ Ioo 0 T, HasDerivAt N ((2 - μ ^ 2) * (z t).2 ^ 2 - (Y t - (z t).2 * c t) ^ 2) t := fun t ht =>
    (((((dQ t).fun_pow 2).fun_mul (hc t ht)).fun_sub ((dQ t).fun_mul (dY t))).fun_add
      (((dQ t).fun_pow 3).const_mul (2 / 3))).congr_deriv (by push_cast; ring)
  -- at both ends `Q` and the sine have a simple zero
  have cN : ∀ t, (z t).2 = 0 → sin (μ * t) = 0 → ContinuousAt N t := fun t q s => by
    have c1 : cos (μ * t) * μ ≠ 0 := mul_ne_zero (fun h => by have := sin_sq_add_cos_sq (μ * t); simp [s, h] at this) μ0.ne'
    exact ((continuousAt_sq_mul_div (dQ t) (ls t) q s c1 (by fun_prop)).sub ((dQ t).continuousAt.mul (dY t).continuousAt)).add
      (((dQ t).continuousAt.pow 3).const_mul _)
  have an : AntitoneOn N (Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun t ht => ContinuousAt.continuousWithinAt ?_)
      (fun t ht => ?_) fun t ht => ?_
    · rcases eq_or_lt_of_le ht.1 with rfl | a
      · exact cN 0 h0 (by simp)
      rcases eq_or_lt_of_le ht.2 with rfl | b
      · exact cN t h1 (by rw [μT, sin_pi])
      exact (hN t ⟨a, b⟩).continuousAt
    all_goals rw [interior_Icc] at ht
    · exact (hN t ht).differentiableAt.differentiableWithinAt
    · rw [(hN t ht).deriv]; nlinarith [sq_nonneg (z t).2, sq_nonneg (Y t - (z t).2 * c t)]
  have N0 : N 0 = 0 := by simp [N, h0]
  have NT : N T = 0 := by simp [N, h1]
  have Nz : ∀ t ∈ Ioo 0 T, N t = 0 := fun t ht => le_antisymm (N0 ▸ an ⟨le_rfl, T0.le⟩ (Ioo_subset_Icc_self ht) ht.1.le)
    (NT ▸ an (Ioo_subset_Icc_self ht) ⟨T0.le, le_rfl⟩ ht.2.le)
  have loc : ∀ {f g : ℝ → ℝ} {a b : ℝ}, (∀ t ∈ Ioo a b, f t = g t) → ∀ t ∈ Ioo a b, f =ᶠ[𝓝 t] g := fun H t ht => by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs using H s hs
  -- so `N' = 0`, which gives `Q' = c Q`
  have Nd : ∀ t ∈ Ioo 0 T, (μ ^ 2 - 2) * (z t).2 ^ 2 = 0 ∧ Y t = (z t).2 * c t := fun t ht => by
    have d := (hN t ht).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (loc Nz t ht))
    have a := mul_nonneg (sub_nonneg.mpr μ2) (sq_nonneg (z t).2)
    have b := sq_nonneg (Y t - (z t).2 * c t)
    exact ⟨by linarith, sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (by linarith))⟩
  -- the derivative of this equation leaves `Q = 0` in the first half
  have Qz : ∀ t ∈ Ioo 0 (T / 2), (z t).2 = 0 := fun t ht => by
    have ht' : t ∈ Ioo 0 T := ⟨ht.1, by linarith [ht.2]⟩
    obtain ⟨a, b⟩ := Nd t ht'
    have d := (dY t).unique (((dQ t).fun_mul (hc t ht')).congr_of_eventuallyEq (loc (fun s hs => (Nd s hs).2) t ht'))
    have half : μ * t < π / 2 := by nlinarith [ht.2]
    have p := mul_pos μ0 ht.1
    have c0 : 0 < c t := div_pos (mul_pos μ0 (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], half⟩))
      (sin_pos_of_pos_of_lt_pi p (by linarith [pi_pos]))
    have : (z t).2 ^ 3 * c t = 0 := by rw [b] at d; linear_combination (z t).2 / 2 * d - a / 2
    exact pow_eq_zero_iff three_ne_zero |>.mp ((mul_eq_zero.mp this).resolve_right c0.ne')
  have m : T / 4 ∈ Ioo 0 (T / 2) := ⟨by linarith, by linarith⟩
  have Rm : (z (T / 4)).1 = 1 := by
    have d := (dQ (T / 4)).unique ((hasDerivAt_const _ (0 : ℝ)).congr_of_eventuallyEq (loc Qz _ m))
    simp only [Y, Qz _ m] at d
    linarith
  have u := flow_unique (c := 1) (y := fun t => z (t + T / 4)) (z := fun _ => (1, 0))
    (fun t => (hz (t + T / 4)).comp_add_const t (T / 4)) (fun t => by
      refine (hasDerivAt_const t ((1 : ℝ), (0 : ℝ))).congr_deriv ?_
      ext <;> simp [field]) (by ext <;> simp [Rm, Qz _ m])
  have := congrFun u (-(T / 4))
  simp only [neg_add_cancel] at this
  rw [this]

/-- The bounded Lyapunov function `W(R) = R e^{-R}`. -/
noncomputable def W (R : ℝ) : ℝ := R * exp (-R)

theorem W_continuous : Continuous W := by unfold W; fun_prop

theorem W_le_one {R : ℝ} (h : 0 ≤ R) : W R ≤ 1 := by
  have h1 := add_one_le_exp R
  have h2 : exp R * exp (-R) = 1 := by rw [← exp_add]; simp
  have h3 := exp_pos (-R)
  unfold W; nlinarith

theorem W_nonneg {R : ℝ} (h : 0 ≤ R) : 0 ≤ W R := mul_nonneg h (exp_pos _).le

/-- `(R - Q²) e^{-R}` is conserved, so from `Q = 0` the function `W` changes by `Q² e^{-R}`. -/
theorem W_flow {z : ℝ → ℝ × ℝ} (hz : ∀ t, HasDerivAt z (field 1 (z t)) t) (h0 : (z 0).2 = 0) (t : ℝ) :
    W (z t).1 = W (z 0).1 + (z t).2 ^ 2 * exp (-(z t).1) := by
  have hd : ∀ t, HasDerivAt (fun t => ((z t).1 - (z t).2 ^ 2) * exp (-(z t).1)) 0 t := fun t => by
    have d2 := snd_deriv hz t
    simp only [one_mul] at d2
    refine (((fst_deriv hz t).fun_sub (d2.fun_pow 2)).fun_mul (fst_deriv hz t).fun_neg.exp).congr_deriv ?_
    norm_num; ring
  have k := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t 0
  simp only [h0] at k
  unfold W; linarith

/-- The limit flow from a full refresh: `R` after the orbital angle `ϑ` from `(R, 0)`. -/
noncomputable def Phi (ϑ R : ℝ) : ℝ × ℝ := flowR 1 ϑ (R, 0)

theorem Phi_spec {R : ℝ} (h : 0 ≤ R) :
    Phi 0 R = (R, 0) ∧ ∀ t, HasDerivAt (fun t => Phi t R) (field 1 (Phi t R)) t :=
  flowR_spec 1 (p := (R, 0)) (by simpa using h)

theorem Phi_mem {R : ℝ} (h : 0 ≤ R) (t : ℝ) :
    (Phi t R).2 ^ 2 ≤ (Phi t R).1 ∧ (Phi t R).1 + 1 ≤ (R + 1) * exp |t| := by
  obtain ⟨z0, hz⟩ := Phi_spec h
  have := flow_bound hz (by rw [z0]; simpa using h) t
  rwa [z0] at this

/-- **Strict increase of `W`** over a trajectory of orbital angle in `(0, π/√2]`, unless `R = 1`. -/
theorem drop {R ϑ : ℝ} (h : 0 ≤ R) (h1 : R ≠ 1) (ϑ0 : 0 < ϑ) (hϑ : ϑ * √2 ≤ π) : W R < W (Phi ϑ R).1 := by
  obtain ⟨z0, hz⟩ := Phi_spec h
  have q0 : (Phi 0 R).2 = 0 := by rw [z0]
  have e := W_flow hz q0 ϑ
  rw [z0] at e
  have : (Phi ϑ R).2 ≠ 0 := fun hq => h1 (by have := no_return hz ϑ0 hϑ q0 hq; rwa [z0] at this)
  have := mul_pos (pow_pos (abs_pos.mpr this) 2) (exp_pos (-(Phi ϑ R).1))
  rw [sq_abs] at this
  simp only at e
  linarith

/-- `Phi` is jointly continuous in the angle and the start, down to `R = 0`. -/
theorem Phi_continuous : ContinuousOn (fun p : ℝ × ℝ => Phi p.1 p.2) (univ ×ˢ Ici 0) := by
  let e1 : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let e2 : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  have n2 : ‖e2‖ = 1 := by simp [e2, EuclideanSpace.norm_eq]
  have n1 : ‖e1‖ = 1 := by simp [e1, EuclideanSpace.norm_eq]
  have i12 : inner ℝ e1 e2 = 0 := by simp [e1, e2, PiLp.inner_apply]
  let u : Dir (EuclideanSpace ℝ (Fin 2)) := ⟨e2, by simp [n2]⟩
  have c1 : Continuous fun p : ℝ × ℝ => red (FlowMap.flow (pull 1) p.1 ((√p.2 • e1, u) : Sampler.Phase _)) := by
    have := FlowMap.continuous_flow (pull_lip (E := EuclideanSpace ℝ (Fin 2)) 1)
    have h2 : Continuous fun p : ℝ × ℝ => (p.1, ((√p.2 • e1, u) : Sampler.Phase (EuclideanSpace ℝ (Fin 2)))) := by
      fun_prop
    have h3 : Continuous (red : Sampler.Phase (EuclideanSpace ℝ (Fin 2)) → ℝ × ℝ) := by unfold red; fun_prop
    exact h3.comp (this.comp h2)
  refine c1.continuousOn.congr fun p hp => ?_
  have p0 : 0 ≤ p.2 := hp.2
  simp only
  rw [red_flow]
  have : red ((√p.2 • e1, u) : Sampler.Phase (EuclideanSpace ℝ (Fin 2))) = (p.2, 0) := by
    simp only [red, u]
    rw [norm_smul, n1, inner_smul_left, i12, mul_one, Real.norm_eq_abs, sq_abs, sq_sqrt p0, mul_zero]
  rw [this]; rfl

/-- **Uniform increase of `W`** on compact ranges of the angle and of `R` away from `1`. -/
theorem uniform_drop {ϑ₀ ϑ₁ r : ℝ} (M : ℝ) (h0 : 0 < ϑ₀) (h1 : ϑ₁ * √2 ≤ π) (hr : 0 < r) :
    ∃ δ, 0 < δ ∧ ∀ ϑ R, ϑ₀ ≤ ϑ → ϑ ≤ ϑ₁ → 0 ≤ R → R ≤ M → r ≤ |R - 1| → W R + δ ≤ W (Phi ϑ R).1 := by
  let K : Set (ℝ × ℝ) := (Icc ϑ₀ ϑ₁ ×ˢ Icc 0 M) ∩ {p | r ≤ |p.2 - 1|}
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le continuous_const (by fun_prop))
  have cont : ContinuousOn (fun p : ℝ × ℝ => W (Phi p.1 p.2).1 - W p.2) K := by
    have := (W_continuous.comp continuous_fst).comp_continuousOn (Phi_continuous.mono (t := K)
      fun p (hp : p ∈ K) => ⟨mem_univ _, hp.1.2.1⟩)
    exact this.sub (W_continuous.comp continuous_snd).continuousOn
  rcases K.eq_empty_or_nonempty with hE | hE
  · refine ⟨1, one_pos, fun ϑ R a b c d e => ?_⟩
    have : (ϑ, R) ∈ K := ⟨⟨⟨a, b⟩, c, d⟩, e⟩
    rw [hE] at this; exact absurd this (notMem_empty _)
  · obtain ⟨p, hp, hmin⟩ := hK.exists_isMinOn hE cont
    refine ⟨W (Phi p.1 p.2).1 - W p.2, sub_pos.mpr (drop hp.1.2.1 (fun h => ?_) (h0.trans_le hp.1.1.1) ?_),
      fun ϑ R a b c d e => ?_⟩
    · have := hp.2
      simp only [mem_setOf_eq, h, sub_self, abs_zero] at this
      linarith
    · exact le_trans (mul_le_mul_of_nonneg_right hp.1.1.2 (sqrt_nonneg _)) h1
    · have := hmin (show (ϑ, R) ∈ K from ⟨⟨⟨a, b⟩, c, d⟩, e⟩)
      simp only [mem_setOf_eq] at this
      linarith

end RTS.RadiusFlow
