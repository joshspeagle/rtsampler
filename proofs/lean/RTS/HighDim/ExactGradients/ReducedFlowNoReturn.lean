import RTS.Dynamics.GaussianPlane.RadiusCosineChain

/-!
# The reduced flow does not return to `Q = 0` before time `π/√2` (paper: `hyp:L`, first step)

In the limit `D → ∞` the exact Gaussian flow moves `R = |x|²/D` and `Q = x·u/√D` by `R' = 2Q`, `Q' = 1 - (R - Q²)`
(`SturmFlow.field 1`). A trajectory that starts from a full refresh has `Q = 0`. If it has `Q = 0` again at a time
`T < π/√2`, then it is the fixed point `R = 1` (`no_return`). With the conserved quantity `(R - Q²) e^{-R}` this gives a strict
increase of `W(R) = R e^{-R}` over every trajectory of orbital angle below `π/√2` (`drop`), uniformly on compact sets
(`uniform_drop`).
-/

open Real Set Filter Topology

namespace RTS.RadiusFlow

open SturmFlow RadialChain

/-- **No return.** A solution from `Q = 0` that is at `Q = 0` again at a time `T ∈ (0, π/√2)` starts at `R = 1`. -/
theorem no_return {z : ℝ → ℝ × ℝ} (hz : ∀ t, HasDerivAt z (field 1 (z t)) t) {T : ℝ} (T0 : 0 < T) (hT : T * √2 < π)
    (h0 : (z 0).2 = 0) (h1 : (z T).2 = 0) : (z 0).1 = 1 := by
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = (√2 + π / T) / 2 := ⟨_, rfl⟩
  have s2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have s0 : 0 < √2 := by positivity
  have k : √2 < π / T := by rwa [lt_div_iff₀ T0, mul_comm]
  have μ1 : √2 < μ := by rw [hμ]; linarith
  have μT : μ * T < π := by
    have : π / T * T = π := by field_simp
    rw [hμ]; nlinarith
  have μ0 : 0 < μ := s0.trans μ1
  have μ2 : 2 < μ ^ 2 := by nlinarith
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = (π - μ * T) / 2 := ⟨_, rfl⟩
  have sp : ∀ t ∈ Icc 0 T, 0 < sin (μ * t + φ) := fun t ht => by
    have a1 := mul_nonneg μ0.le ht.1
    have a2 := mul_le_mul_of_nonneg_left ht.2 μ0.le
    exact sin_pos_of_pos_of_lt_pi (by rw [hφ]; linarith) (by rw [hφ]; linarith)
  let c : ℝ → ℝ := fun t => μ * cos (μ * t + φ) / sin (μ * t + φ)
  have hc : ∀ t ∈ Icc 0 T, HasDerivAt c (-μ ^ 2 - c t ^ 2) t := fun t ht => by
    have l : HasDerivAt (fun t => μ * t + φ) μ t := by simpa using ((hasDerivAt_id t).const_mul μ).add_const φ
    have s := (sp t ht).ne'
    refine (((l.cos).const_mul μ).fun_div l.sin s).congr_deriv ?_
    have := sin_sq_add_cos_sq (μ * t + φ)
    have e : -μ ^ 2 - (μ * cos (μ * t + φ) / sin (μ * t + φ)) ^ 2 =
        -μ ^ 2 * (sin (μ * t + φ) ^ 2 + cos (μ * t + φ) ^ 2) / sin (μ * t + φ) ^ 2 := by field_simp; ring
    simp only [c]
    rw [e]
    congr 1; ring
  let N : ℝ → ℝ := fun t => (z t).2 ^ 2 * c t - (z t).2 * (1 - ((z t).1 - (z t).2 ^ 2)) + 2 / 3 * (z t).2 ^ 3
  have hN : ∀ t ∈ Icc 0 T, HasDerivAt N ((2 - μ ^ 2) * (z t).2 ^ 2 -
      ((1 - ((z t).1 - (z t).2 ^ 2)) - (z t).2 * c t) ^ 2) t := fun t ht => by
    have d1 := fst_deriv hz t
    have d2 := snd_deriv hz t
    simp only [one_mul] at d2
    refine ((((d2.fun_pow 2).fun_mul (hc t ht)).fun_sub (d2.fun_mul ((d1.fun_sub (d2.fun_pow 2)).const_sub 1))).fun_add
      ((d2.fun_pow 3).const_mul (2 / 3))).congr_deriv ?_
    push_cast; ring
  have np : ∀ t, (2 - μ ^ 2) * (z t).2 ^ 2 - ((1 - ((z t).1 - (z t).2 ^ 2)) - (z t).2 * c t) ^ 2 ≤ 0 := fun t => by
    nlinarith [sq_nonneg (z t).2, sq_nonneg ((1 - ((z t).1 - (z t).2 ^ 2)) - (z t).2 * c t)]
  have an : AntitoneOn N (Icc 0 T) := antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    (fun t ht => (hN t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hN t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    fun t ht => by rw [(hN t (interior_subset ht)).deriv]; exact np t
  have N0 : N 0 = 0 := by simp [N, h0]
  have NT : N T = 0 := by simp [N, h1]
  have Nz : ∀ t ∈ Icc 0 T, N t = 0 := fun t ht => le_antisymm (N0 ▸ an ⟨le_rfl, T0.le⟩ ht ht.1)
    (NT ▸ an ht ⟨T0.le, le_rfl⟩ ht.2)
  have Qz : ∀ t ∈ Ioo 0 T, (z t).2 = 0 := fun t ht => by
    have e : N =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs using Nz s (Ioo_subset_Icc_self hs)
    have d := (hN t (Ioo_subset_Icc_self ht)).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq e)
    have : (z t).2 ^ 2 ≤ 0 := by nlinarith [sq_nonneg ((1 - ((z t).1 - (z t).2 ^ 2)) - (z t).2 * c t)]
    exact pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm this (sq_nonneg _))
  have m : T / 2 ∈ Ioo 0 T := ⟨by linarith, by linarith⟩
  have Rm : (z (T / 2)).1 = 1 := by
    have e : (fun t => (z t).2) =ᶠ[𝓝 (T / 2)] fun _ => 0 := by
      filter_upwards [Ioo_mem_nhds m.1 m.2] with s hs using Qz s hs
    have d := (snd_deriv hz (T / 2)).unique ((hasDerivAt_const _ (0 : ℝ)).congr_of_eventuallyEq e)
    rw [Qz _ m] at d
    linarith
  have u := flow_unique (c := 1) (y := fun t => z (t + T / 2)) (z := fun _ => (1, 0))
    (fun t => (hz (t + T / 2)).comp_add_const t (T / 2)) (fun t => by
      refine (hasDerivAt_const t ((1 : ℝ), (0 : ℝ))).congr_deriv ?_
      ext <;> simp [field]) (by ext <;> simp [Rm, Qz _ m])
  have := congrFun u (-(T / 2))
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

/-- **Strict increase of `W`** over a trajectory of orbital angle in `(0, π/√2)`, unless `R = 1`. -/
theorem drop {R ϑ : ℝ} (h : 0 ≤ R) (h1 : R ≠ 1) (ϑ0 : 0 < ϑ) (hϑ : ϑ * √2 < π) : W R < W (Phi ϑ R).1 := by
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
theorem uniform_drop {ϑ₀ ϑ₁ r : ℝ} (M : ℝ) (h0 : 0 < ϑ₀) (h1 : ϑ₁ * √2 < π) (hr : 0 < r) :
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
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hp.1.1.2 (sqrt_nonneg _)) h1
    · have := hmin (show (ϑ, R) ∈ K from ⟨⟨⟨a, b⟩, c, d⟩, e⟩)
      simp only [mem_setOf_eq] at this
      linarith

end RTS.RadiusFlow
