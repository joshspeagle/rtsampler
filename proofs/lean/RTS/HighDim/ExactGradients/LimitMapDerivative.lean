import RTS.HighDim.ExactGradients.LimitScalars
import RTS.HighDim.ExactGradients.CleanLimitStability

/-!
# The derivative of the limit map, jointly in the step and the state (paper: `thm:limit-chain`(i), `thm:unadjusted`)

`iter_deriv`: the derivative of `j` steps at the fixed point `(R_c, 0)`, where the step may vary as well. Its part in the state
is `J^j`, and `pow_apply` writes this power as a rotation by `j α`, up to a scaling of the second component, with
`cos α = 1 + κ(δ)`. The angle satisfies `α = √2 h + o(h)` (`angle_limit`).
-/

open Real Filter Topology

namespace RTS.RadiusJac

open LimitOrbit RadiusStep RadiusExact RadiusLimit

variable {h δ : ℝ}

/-- The derivative in the state at the fixed point. -/
noncomputable def Jc (h δ : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (J h δ 0 0 • ContinuousLinearMap.fst ℝ ℝ ℝ + J h δ 0 1 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (J h δ 1 0 • ContinuousLinearMap.fst ℝ ℝ ℝ + J h δ 1 1 • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem Jc_apply (h δ x y : ℝ) : Jc h δ (x, y) = (J h δ 0 0 * x + J h δ 0 1 * y, J h δ 1 0 * x + J h δ 1 1 * y) := by
  simp [Jc]

/-- The linear map `(s, z) ↦ s c + A z`. -/
noncomputable def lift (c : ℝ × ℝ) (A : ℝ × ℝ →L[ℝ] ℝ × ℝ) : ℝ × (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.toSpanSingleton ℝ c).comp (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) + A.comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

theorem lift_apply (c : ℝ × ℝ) (A : ℝ × ℝ →L[ℝ] ℝ × ℝ) (p : ℝ × (ℝ × ℝ)) : lift c A p = p.1 • c + A p.2 := by
  simp [lift]

theorem F_state (h0 : 0 < h) (d0 : 0 < δ) (hd : 2 * δ * tanh (δ / 2) = h ^ 2) : HasFDerivAt (F h) (Jc h δ) (δ / sinh δ, 0) := by
  obtain ⟨a, b⟩ := deriv h0 d0 hd
  exact HasFDerivAt.prodMk a b

theorem F_diff (h0 : 0 < h) (d0 : 0 < δ) (hd : 2 * δ * tanh (δ / 2) = h ^ 2) :
    DifferentiableAt ℝ (fun p : ℝ × (ℝ × ℝ) => F p.1 p.2) (h, (δ / sinh δ, 0)) := by
  have hr : rr h (δ / sinh δ) 0 = (δ / h) ^ 2 := by rw [← mid_eq h0 d0 hd, rr]; ring
  have q0 : 0 < δ / h := by positivity
  have dr : DifferentiableAt ℝ (fun p : ℝ × (ℝ × ℝ) => rr p.1 p.2.1 p.2.2) (h, (δ / sinh δ, 0)) := by unfold rr; fun_prop
  have dp : DifferentiableAt ℝ (fun p : ℝ × (ℝ × ℝ) => pp p.1 p.2.2) (h, (δ / sinh δ, 0)) := by unfold pp; fun_prop
  have r0 : rr h (δ / sinh δ) 0 ≠ 0 := by rw [hr]; positivity
  have ds : DifferentiableAt ℝ (fun p : ℝ × (ℝ × ℝ) => √(rr p.1 p.2.1 p.2.2)) (h, (δ / sinh δ, 0)) := dr.sqrt r0
  have s0 : √(rr h (δ / sinh δ) 0) ≠ 0 := by rw [hr, sqrt_sq q0.le]; exact q0.ne'
  have dt : DifferentiableAt ℝ (fun p : ℝ × (ℝ × ℝ) => p.1 * √(rr p.1 p.2.1 p.2.2)) (h, (δ / sinh δ, 0)) := by fun_prop
  have dch : DifferentiableAt ℝ (fun p : ℝ × (ℝ × ℝ) => cosh (p.1 * √(rr p.1 p.2.1 p.2.2))) (h, (δ / sinh δ, 0)) := dt.cosh
  have dsh : DifferentiableAt ℝ (fun p : ℝ × (ℝ × ℝ) => sinh (p.1 * √(rr p.1 p.2.1 p.2.2))) (h, (δ / sinh δ, 0)) := dt.sinh
  have dq : DifferentiableAt ℝ (fun p : ℝ × (ℝ × ℝ) => pp p.1 p.2.2 / √(rr p.1 p.2.1 p.2.2)) (h, (δ / sinh δ, 0)) := by
    have di : DifferentiableAt ℝ (fun p : ℝ × (ℝ × ℝ) => (√(rr p.1 p.2.1 p.2.2))⁻¹) (h, (δ / sinh δ, 0)) := by
      refine DifferentiableAt.fun_inv ds ?_
      exact s0
    simp only [div_eq_mul_inv] at di dp ⊢
    exact dp.fun_mul di
  have n0 : cosh (h * √(rr h (δ / sinh δ) 0)) - pp h 0 / √(rr h (δ / sinh δ) 0) * sinh (h * √(rr h (δ / sinh δ) 0)) ≠ 0 := by
    rw [hr, sqrt_sq q0.le, normalizer h0 d0 hd]; exact one_ne_zero
  have de : DifferentiableAt ℝ (fun p : ℝ × (ℝ × ℝ) => ee p.1 (rr p.1 p.2.1 p.2.2) (pp p.1 p.2.2)) (h, (δ / sinh δ, 0)) := by
    unfold ee
    have di := DifferentiableAt.fun_inv (dch.fun_sub (dq.fun_mul dsh)) (by exact n0)
    have dm := ((dp.fun_mul dch).fun_sub (ds.fun_mul dsh)).fun_mul di
    simp only [div_eq_mul_inv] at dm ⊢
    exact dm
  unfold F
  refine DifferentiableAt.prodMk ?_ ?_
  · exact (dr.fun_add (differentiableAt_fst.fun_mul de)).fun_add (by fun_prop)
  · exact de.fun_add (by fun_prop)

/-- The joint derivative of one step. -/
theorem F_joint (h0 : 0 < h) (d0 : 0 < δ) (hd : 2 * δ * tanh (δ / 2) = h ^ 2) :
    ∃ c, HasFDerivAt (fun p : ℝ × (ℝ × ℝ) => F p.1 p.2) (lift c (Jc h δ)) (h, (δ / sinh δ, 0)) := by
  have D := (F_diff h0 d0 hd).hasFDerivAt
  obtain ⟨A, hA⟩ : ∃ A, A = fderiv ℝ (fun p : ℝ × (ℝ × ℝ) => F p.1 p.2) (h, (δ / sinh δ, 0)) := ⟨_, rfl⟩
  rw [← hA] at D
  have i2 : HasFDerivAt (fun z : ℝ × ℝ => (h, z)) (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) (δ / sinh δ, 0) :=
      hasFDerivAt_prodMk_right h _
  have e := (HasFDerivAt.comp (g := fun p : ℝ × (ℝ × ℝ) => F p.1 p.2) (f := fun z : ℝ × ℝ => (h, z)) _ D i2).unique
      (F_state h0 d0 hd)
  refine ⟨A (1, 0), ?_⟩
  have eA : A = lift (A (1, 0)) (Jc h δ) := by
    refine ContinuousLinearMap.ext fun p => ?_
    rw [lift_apply, ← e]
    have : p = p.1 • ((1, 0) : ℝ × (ℝ × ℝ)) + (0, p.2) := by ext <;> simp
    conv_lhs => rw [this, map_add, map_smul]
    rfl
  rw [← eA]; exact D

/-- The joint derivative of one step of `FF`. -/
theorem FF_joint (h0 : 0 < h) (d0 : 0 < δ) (hd : 2 * δ * tanh (δ / 2) = h ^ 2) :
    ∃ c, HasFDerivAt (fun p : ℝ × (ℝ × ℝ) => FF p.1 0 p.2) (lift c (Jc h δ)) (h, (δ / sinh δ, 0)) := by
  obtain ⟨c, hc⟩ := F_joint h0 d0 hd
  refine ⟨c, hc.congr_of_eventuallyEq ?_⟩
  have R0 : 0 < δ / sinh δ := div_pos d0 (sinh_pos_iff.mpr d0)
  have c1 : ContinuousAt (fun p : ℝ × (ℝ × ℝ) => p.1) (h, (δ / sinh δ, 0)) := by fun_prop
  have c2 : ContinuousAt (fun p : ℝ × (ℝ × ℝ) => p.2.1 - p.2.2 ^ 2) (h, (δ / sinh δ, 0)) := by fun_prop
  filter_upwards [c1.eventually (lt_mem_nhds h0), c2.eventually (lt_mem_nhds (a := 0) (by simpa using R0))] with p h1 h2
  exact FF_orbit h1 (by linarith)

/-- **The joint derivative of `j` steps.** -/
theorem iter_deriv (h0 : 0 < h) (d0 : 0 < δ) (hd : 2 * δ * tanh (δ / 2) = h ^ 2) (j : ℕ) :
    ∃ c, HasFDerivAt (fun p : ℝ × (ℝ × ℝ) => (FF p.1 0)^[j] p.2) (lift c (Jc h δ ^ j)) (h, (δ / sinh δ, 0)) := by
  have fix := fix_Rc h0 d0 hd
  induction j with
  | zero =>
    refine ⟨0, ?_⟩
    have e : lift 0 (Jc h δ ^ 0) = ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ) := by
      refine ContinuousLinearMap.ext fun p => ?_
      rw [lift_apply, smul_zero, zero_add, pow_zero]; rfl
    rw [e]
    simpa using (hasFDerivAt_snd : HasFDerivAt (Prod.snd : ℝ × (ℝ × ℝ) → ℝ × ℝ) _ (h, (δ / sinh δ, 0)))
  | succ j ih =>
    obtain ⟨c, hc⟩ := ih
    obtain ⟨c', hc'⟩ := FF_joint h0 d0 hd
    have P : HasFDerivAt (fun p : ℝ × (ℝ × ℝ) => (p.1, (FF p.1 0)^[j] p.2))
        ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod (lift c (Jc h δ ^ j))) (h, (δ / sinh δ, 0)) := hasFDerivAt_fst.prodMk hc
    have fj : (FF h 0)^[j] (δ / sinh δ, 0) = (δ / sinh δ, 0) := Function.iterate_fixed fix j
    have hc2 : HasFDerivAt (fun p : ℝ × (ℝ × ℝ) => FF p.1 0 p.2) (lift c' (Jc h δ)) (h, (FF h 0)^[j] (δ / sinh δ, 0)) := by
      rw [fj]; exact hc'
    have H := HasFDerivAt.comp (g := fun p : ℝ × (ℝ × ℝ) => FF p.1 0 p.2) (f := fun p : ℝ × (ℝ × ℝ) => (p.1, (FF p.1 0)^[j] p.2))
      (h, (δ / sinh δ, 0)) hc2 P
    refine ⟨c' + Jc h δ c, ?_⟩
    have e : lift (c' + Jc h δ c) (Jc h δ ^ (j + 1)) =
        (lift c' (Jc h δ)).comp ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod (lift c (Jc h δ ^ j))) := by
      refine ContinuousLinearMap.ext fun p => ?_
      rw [lift_apply, pow_succ']
      change p.1 • (c' + Jc h δ c) + Jc h δ ((Jc h δ ^ j) p.2) = lift c' (Jc h δ) (p.1, lift c (Jc h δ ^ j) p)
      rw [lift_apply, lift_apply, map_add, map_smul, smul_add, add_assoc]
    rw [e]
    refine H.congr_of_eventuallyEq (.of_forall fun p => ?_)
    simp only [Function.comp_apply, Function.iterate_succ_apply']

/-! ### The radial angle -/

/-- The rotation angle of the radius: `cos α = 1 + κ(δ)`. -/
noncomputable def ra (δ : ℝ) : ℝ := arccos (1 + kap δ)

/-- The scale of the second component. -/
noncomputable def sb (h δ : ℝ) : ℝ := h * (2 + kap δ) / sin (ra δ)

theorem kap_mem (h0 : 0 < h) (d0 : 0 < δ) (hd : 2 * δ * tanh (δ / 2) = h ^ 2) (h2 : h < 2) : -2 < kap δ ∧ kap δ < 0 := by
  have a := (stable_iff h0 d0 hd).1.mpr h2
  rw [LimitStability.trace_eq, abs_lt] at a
  exact ⟨by linarith [a.1], LimitStability.kap_neg d0⟩

theorem cos_ra (h0 : 0 < h) (d0 : 0 < δ) (hd : 2 * δ * tanh (δ / 2) = h ^ 2) (h2 : h < 2) : cos (ra δ) = 1 + kap δ := by
  have a := kap_mem h0 d0 hd h2
  exact cos_arccos (by linarith [a.1]) (by linarith [a.2])

theorem ra_mem (h0 : 0 < h) (d0 : 0 < δ) (hd : 2 * δ * tanh (δ / 2) = h ^ 2) (h2 : h < 2) : 0 < ra δ ∧ ra δ < π := by
  have a := kap_mem h0 d0 hd h2
  exact ⟨arccos_pos.mpr (by linarith [a.2]), by
    rw [ra, ← arccos_neg_one]
    exact arccos_lt_arccos le_rfl (by linarith [a.1]) (by linarith [a.2])⟩

theorem sin_ra_pos (h0 : 0 < h) (d0 : 0 < δ) (hd : 2 * δ * tanh (δ / 2) = h ^ 2) (h2 : h < 2) : 0 < sin (ra δ) :=
  sin_pos_of_pos_of_lt_pi (ra_mem h0 d0 hd h2).1 (ra_mem h0 d0 hd h2).2

theorem sb_pos (h0 : 0 < h) (d0 : 0 < δ) (hd : 2 * δ * tanh (δ / 2) = h ^ 2) (h2 : h < 2) : 0 < sb h δ :=
  div_pos (mul_pos h0 (by linarith [(kap_mem h0 d0 hd h2).1])) (sin_ra_pos h0 d0 hd h2)

/-- `β̂² = -h² (2 + κ) / κ`. -/
theorem sb_sq (h0 : 0 < h) (d0 : 0 < δ) (hd : 2 * δ * tanh (δ / 2) = h ^ 2) (h2 : h < 2) :
    sb h δ ^ 2 = h ^ 2 * (2 + kap δ) / -kap δ := by
  have a := kap_mem h0 d0 hd h2
  have s := sin_ra_pos h0 d0 hd h2
  have e : sin (ra δ) ^ 2 = -kap δ * (2 + kap δ) := by
    have := sin_sq_add_cos_sq (ra δ); rw [cos_ra h0 d0 hd h2] at this; linarith
  have k1 : -kap δ ≠ 0 := by linarith [a.2]
  have k2 : 2 + kap δ ≠ 0 := by linarith [a.1]
  rw [sb, div_pow, e]; field_simp

/-- **The powers of the derivative.** -/
theorem pow_apply (h0 : 0 < h) (d0 : 0 < δ) (hd : 2 * δ * tanh (δ / 2) = h ^ 2) (h2 : h < 2) (j : ℕ) (x y : ℝ) :
    (Jc h δ ^ j) (x, y) = (cos (j * ra δ) * x + sb h δ * sin (j * ra δ) * y,
        -(sin (j * ra δ) / sb h δ) * x + cos (j * ra δ) * y) := by
  have s := sin_ra_pos h0 d0 hd h2
  have b := sb_pos h0 d0 hd h2
  have c := cos_ra h0 d0 hd h2
  have k := (kap_mem h0 d0 hd h2).1
  have e1 : J h δ 0 0 = cos (ra δ) := by rw [c]; rfl
  have e2 : J h δ 1 1 = cos (ra δ) := by rw [c]; rfl
  have e3 : J h δ 0 1 = sb h δ * sin (ra δ) := by
    rw [sb, div_mul_cancel₀ _ s.ne']; rfl
  have e4 : J h δ 1 0 = -(sin (ra δ) / sb h δ) := by
    have q : sin (ra δ) ^ 2 = -kap δ * (2 + kap δ) := by
      have := sin_sq_add_cos_sq (ra δ); rw [c] at this; linarith
    have : J h δ 1 0 = kap δ / h := rfl
    rw [this, sb, div_div_eq_mul_div, ← sq, q]
    have : 2 + kap δ ≠ 0 := by linarith
    field_simp
  induction j generalizing x y with
  | zero => simp
  | succ j ih =>
    rw [pow_succ]
    change (Jc h δ ^ j) (Jc h δ (x, y)) = _
    rw [Jc_apply, ih, e1, e2, e3, e4]
    have a : ((j + 1 : ℕ) : ℝ) * ra δ = j * ra δ + ra δ := by push_cast; ring
    rw [a, cos_add, sin_add]
    refine Prod.ext ?_ ?_
    · simp only; field_simp; ring
    · simp only; field_simp; ring

/-- `κ(δ)/h² → -1`. -/
theorem kap_limit {ι : Type*} {l : Filter ι} {h δ : ι → ℝ} (h0 : ∀ i, 0 < h i) (d0 : ∀ i, 0 < δ i)
    (hd : ∀ i, 2 * δ i * tanh (δ i / 2) = h i ^ 2) (hδ : Tendsto δ l (𝓝 0)) :
    Tendsto (fun i => kap (δ i) / h i ^ 2) l (𝓝 (-1)) := by
  have hw : Tendsto δ l (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hδ, .of_forall d0⟩
  have hw2 : Tendsto (fun i => δ i / 2) l (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using hδ.div_const 2, .of_forall fun i => ?_⟩
    have := d0 i
    exact Set.mem_Ioi.mpr (by linarith)
  have t0 : HasDerivAt tanh 1 0 := by simpa [EnergyIdentity.p1] using EnergyIdentity.hasDerivAt_tanh 0
  have t1 : Tendsto (fun i => tanh (δ i / 2) / (δ i / 2)) l (𝓝 1) := (slope_one tanh_zero t0).comp hw2
  have t2 : Tendsto (fun i => tanh (δ i / 2) / δ i) l (𝓝 (1 / 2)) := by
    refine (t1.const_mul (1 / 2)).congr_dist ?_ |>.trans (le_of_eq (by rw [mul_one]))
    refine tendsto_const_nhds.congr fun i => ?_
    have := (d0 i).ne'
    rw [eq_comm, dist_eq_zero]; field_simp
  have t3 : Tendsto (fun i => tanh (δ i / 2)) l (𝓝 0) := by
    have := t2.mul hδ
    rw [mul_zero] at this
    exact this.congr fun i => div_mul_cancel₀ _ (d0 i).ne'
  have lim := (t2.add ((tendsto_const_nhds (x := (1 : ℝ) / 2)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub (t3.pow 2)))).neg
  have e0 : -((1 : ℝ) / 2 + 1 / 2 * (1 - 0 ^ 2)) = -1 := by norm_num
  rw [e0] at lim
  refine lim.congr fun i => ?_
  have p : tanh (δ i / 2) ≠ 0 := by
    intro q
    have := hd i
    rw [q, mul_zero] at this
    exact (pow_pos (h0 i) 2).ne this
  have := (d0 i).ne'
  rw [← hd i, kap]; field_simp

/-- The rapidity tends to zero with the step. -/
theorem delta_lim {ι : Type*} {l : Filter ι} {h δ : ι → ℝ} (d0 : ∀ i, 0 < δ i)
    (hd : ∀ i, 2 * δ i * tanh (δ i / 2) = h i ^ 2) (hh : Tendsto h l (𝓝 0)) : Tendsto δ l (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => .of_forall fun i => ha.trans (d0 i), fun ε hε => ?_⟩
  have hp : 0 < 2 * ε * tanh (ε / 2) := mul_pos (by linarith) (tanh_pos (by linarith))
  have h2 : Tendsto (fun i => h i ^ 2) l (𝓝 0) := by simpa using hh.pow 2
  filter_upwards [h2.eventually (gt_mem_nhds hp)] with i hi
  by_contra hc
  rw [not_lt] at hc
  rw [← hd i] at hi
  have t : tanh (ε / 2) ≤ tanh (δ i / 2) := tanh_strictMono.monotone (by linarith)
  have : 2 * ε * tanh (ε / 2) ≤ 2 * δ i * tanh (δ i / 2) :=
    mul_le_mul (by linarith) t (tanh_pos (by linarith)).le (by linarith)
  linarith

/-- `α/h → √2`. -/
theorem ra_slope {ι : Type*} {l : Filter ι} {h δ : ι → ℝ} (h0 : ∀ i, 0 < h i) (d0 : ∀ i, 0 < δ i)
    (hd : ∀ i, 2 * δ i * tanh (δ i / 2) = h i ^ 2) (hh : Tendsto h l (𝓝 0)) : Tendsto (fun i => ra (δ i) / h i) l (𝓝 √2) := by
  have k := kap_limit h0 d0 hd (delta_lim d0 hd hh)
  have h2 : ∀ᶠ i in l, h i < 2 := (tendsto_order.mp hh).2 2 (by norm_num)
  -- `sin (α/2) = √(-κ/2)`
  have s1 : ∀ᶠ i in l, sin (ra (δ i) / 2) = √(-(kap (δ i) / h i ^ 2) / 2) * h i := h2.mono fun i hi => by
    have m := ra_mem (h0 i) (d0 i) (hd i) hi
    have s : 0 ≤ sin (ra (δ i) / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith [m.1]) (by linarith [m.2, pi_pos])
    have c := cos_ra (h0 i) (d0 i) (hd i) hi
    have e : sin (ra (δ i) / 2) ^ 2 = -(kap (δ i) / h i ^ 2) / 2 * h i ^ 2 := by
      rw [sin_sq_eq_half_sub, mul_div_cancel₀ _ (two_ne_zero), c]
      have := (h0 i).ne'
      field_simp; ring
    rw [← sqrt_sq s, e, sqrt_mul' _ (sq_nonneg _), sqrt_sq (h0 i).le]
  have s2 : Tendsto (fun i => √(-(kap (δ i) / h i ^ 2) / 2)) l (𝓝 √(1 / 2)) := by
    have := (continuous_sqrt.tendsto (-(-1 : ℝ) / 2)).comp ((k.neg).div_const 2)
    rw [neg_neg] at this
    exact this
  have s3 : Tendsto (fun i => sin (ra (δ i) / 2)) l (𝓝 0) := by
    have := s2.mul hh
    rw [mul_zero] at this
    exact this.congr' (s1.mono fun i hi => hi.symm)
  have a1 : ∀ᶠ i in l, ra (δ i) / 2 = arcsin (sin (ra (δ i) / 2)) := h2.mono fun i hi => by
    have m := ra_mem (h0 i) (d0 i) (hd i) hi
    exact (arcsin_sin (by linarith [m.1, pi_pos]) (by linarith [m.2])).symm
  have a0 : ∀ᶠ i in l, 0 < sin (ra (δ i) / 2) := h2.mono fun i hi => by
    have m := ra_mem (h0 i) (d0 i) (hd i) hi
    exact sin_pos_of_pos_of_lt_pi (by linarith [m.1]) (by linarith [m.2, pi_pos])
  have q : Tendsto (fun x : ℝ => arcsin x / x) (𝓝[>] 0) (𝓝 1) := by
    refine slope_one arcsin_zero ?_
    have := hasDerivAt_arcsin (x := 0) (by norm_num) (by norm_num)
    simpa using this
  have q1 : Tendsto (fun i => arcsin (sin (ra (δ i) / 2)) / sin (ra (δ i) / 2)) l (𝓝 1) :=
    q.comp (tendsto_nhdsWithin_iff.mpr ⟨s3, a0⟩)
  have fin := (q1.mul s2).const_mul 2
  have e0 : 2 * (1 * √(1 / 2)) = √2 := by
    rw [one_mul, one_div, sqrt_inv, ← div_eq_mul_inv, div_sqrt]
  rw [e0] at fin
  refine fin.congr' ?_
  filter_upwards [s1, a1, a0] with i e1 e2 e3
  have e4 : arcsin (sin (ra (δ i) / 2)) / sin (ra (δ i) / 2) * sin (ra (δ i) / 2) = ra (δ i) / 2 := by
    rw [div_mul_cancel₀ _ e3.ne', ← e2]
  rw [eq_div_iff (h0 i).ne']
  calc 2 * (arcsin (sin (ra (δ i) / 2)) / sin (ra (δ i) / 2) * √(-(kap (δ i) / h i ^ 2) / 2)) * h i
      = 2 * (arcsin (sin (ra (δ i) / 2)) / sin (ra (δ i) / 2) * (√(-(kap (δ i) / h i ^ 2) / 2) * h i)) := by ring
    _ = ra (δ i) := by rw [← e1, e4]; ring

/-- **The radial frequency**: `K α → √2 ϑ`. -/
theorem ra_limit {ι : Type*} {l : Filter ι} {h δ : ι → ℝ} {K : ι → ℕ} {ϑ : ℝ} (h0 : ∀ i, 0 < h i) (d0 : ∀ i, 0 < δ i)
    (hd : ∀ i, 2 * δ i * tanh (δ i / 2) = h i ^ 2) (hh : Tendsto h l (𝓝 0))
    (hK : Tendsto (fun i => K i * h i) l (𝓝 ϑ)) : Tendsto (fun i => K i * ra (δ i)) l (𝓝 (√2 * ϑ)) := by
  have := (ra_slope h0 d0 hd hh).mul hK
  refine this.congr fun i => ?_
  have := (h0 i).ne'
  field_simp

/-- For small steps and `K h ≤ ϑ₁ < π/√2` the angle `K α` of the radius lies in `(0, π)`. -/
theorem angle_range {ϑ₁ : ℝ} (h1 : 0 < ϑ₁) (hϑ₁ : ϑ₁ * √2 < π) : ∃ h₁, 0 < h₁ ∧ ∀ (h δ : ℝ) (K : ℕ), 0 < h → h ≤ h₁ → 0 < δ →
    2 * δ * tanh (δ / 2) = h ^ 2 → 0 < K → K * h ≤ ϑ₁ → 0 < K * ra δ ∧ K * ra δ < π := by
  let ι := {p : ℝ × ℝ // 0 < p.1 ∧ 0 < p.2 ∧ 2 * p.2 * tanh (p.2 / 2) = p.1 ^ 2}
  let l : Filter ι := comap (fun p => p.1.1) (𝓝 0)
  have hh : Tendsto (fun p : ι => p.1.1) l (𝓝 0) := tendsto_comap
  have sl := ra_slope (fun p : ι => p.2.1) (fun p => p.2.2.1) (fun p => p.2.2.2) hh
  have c1 : √2 < π / ϑ₁ := by rw [lt_div_iff₀ h1]; linarith
  obtain ⟨t, ht, ht'⟩ := eventually_comap.mp (sl.eventually (gt_mem_nhds c1)) |>.exists_mem
  obtain ⟨ε, ε0, hε⟩ := Metric.mem_nhds_iff.mp ht
  refine ⟨min (ε / 2) 1, by positivity, fun h δ K h0 hh1 d0 hd K0 hK => ?_⟩
  have h2 : h < 2 := by linarith [hh1.trans (min_le_right _ _)]
  have m := ra_mem h0 d0 hd h2
  have K1 : (0 : ℝ) < K := by exact_mod_cast K0
  refine ⟨mul_pos K1 m.1, ?_⟩
  have hb : h ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, dist_zero_right, norm_of_nonneg h0.le]; linarith [hh1.trans (min_le_left _ _)]
  have r := ht' h (hε hb) ⟨(h, δ), h0, d0, hd⟩ rfl
  simp only at r
  rw [div_lt_iff₀ h0] at r
  calc K * ra δ < K * (π / ϑ₁ * h) := mul_lt_mul_of_pos_left r K1
    _ = π / ϑ₁ * (K * h) := by ring
    _ ≤ π / ϑ₁ * ϑ₁ := mul_le_mul_of_nonneg_left hK (by positivity)
    _ = π := by field_simp

/-- `β̂² → 2`. -/
theorem sb_limit {ι : Type*} {l : Filter ι} {h δ : ι → ℝ} (h0 : ∀ i, 0 < h i) (d0 : ∀ i, 0 < δ i)
    (hd : ∀ i, 2 * δ i * tanh (δ i / 2) = h i ^ 2) (hh : Tendsto h l (𝓝 0)) (hδ : Tendsto δ l (𝓝 0)) :
    Tendsto (fun i => sb (h i) (δ i) ^ 2) l (𝓝 2) := by
  have k := kap_limit h0 d0 hd hδ
  have h2 : ∀ᶠ i in l, h i < 2 := (tendsto_order.mp hh).2 2 (by norm_num)
  have k0 : Tendsto (fun i => kap (δ i)) l (𝓝 0) := by
    have := k.mul (hh.pow 2)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at this
    exact this.congr fun i => div_mul_cancel₀ _ (pow_ne_zero 2 (h0 i).ne')
  have lim : Tendsto (fun i => (2 + kap (δ i)) / -(kap (δ i) / h i ^ 2)) l (𝓝 ((2 + 0) / -(-1))) :=
    ((tendsto_const_nhds (x := (2 : ℝ))).add k0).div k.neg (by norm_num)
  have e0 : ((2 : ℝ) + 0) / -(-1) = 2 := by norm_num
  rw [e0] at lim
  refine lim.congr' (h2.mono fun i hi => ?_)
  simp only
  rw [sb_sq (h0 i) (d0 i) (hd i) hi]
  have := (h0 i).ne'
  have k1 : -kap (δ i) ≠ 0 := by linarith [(kap_mem (h0 i) (d0 i) (hd i) hi).2]
  field_simp

end RTS.RadiusJac
