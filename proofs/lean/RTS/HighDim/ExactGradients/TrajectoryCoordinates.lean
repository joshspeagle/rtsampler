import RTS.HighDim.ExactGradients.CleanRadiusConcentration
import RTS.Concentration.LimitMap.CleanFixedOrbit

/-!
# The coordinates along a trajectory (paper: `thm:limit-chain`(iii))

With exact gradients on `N(0, I_D)` a trajectory moves the pair `(x, √(D-1) u)` by a linear map whose coefficients depend on the
start only through `(|x|²/(D-1), x·u/√(D-1))` (`ray_lin`). The coefficients are continuous in the step and in the start at the
fixed point `(R_c, 0)` (`cf_continuousAt`), where they are the rotation of `thm:limit-chain`(i) (`cf_fixed`).
-/

open Real Set Filter Topology
open scoped RealInnerProductSpace

namespace RTS.RadiusTraj

open Sampler RadialChain RadiusStep RadiusChain RadiusExact

/-! ### The coefficients -/

/-- The coefficients of the kick: `v' = α v - β y`. -/
noncomputable def al (h : ℝ) (z : ℝ × ℝ) : ℝ := (Zv h 0 z)⁻¹
noncomputable def be (h : ℝ) (z : ℝ × ℝ) : ℝ :=
  (Zv h 0 z)⁻¹ * (h * b1 (xv h 0 z) - h ^ 2 * b2 (xv h 0 z) * LyapunovStep.pp h z.2)

section linear

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- One step on a pair (position, velocity) at the scalars `z`. -/
noncomputable def lin (h : ℝ) (z : ℝ × ℝ) (p : V × V) : V × V :=
  (p.1 + (h / 2) • p.2 + (h / 2) • (al h z • p.2 - be h z • (p.1 + (h / 2) • p.2)),
      al h z • p.2 - be h z • (p.1 + (h / 2) • p.2))

/-- `j` steps, with the scalars moved by the limit map. -/
noncomputable def traj (h : ℝ) (z : ℝ × ℝ) (p : V × V) : ℕ → V × V
  | 0 => p
  | j + 1 => lin h ((FF h 0)^[j] z) (traj h z p j)

theorem lin_map (L : V →ₗ[ℝ] W) (h : ℝ) (z : ℝ × ℝ) (p : V × V) : lin h z (L p.1, L p.2) =
    (L (lin h z p).1, L (lin h z p).2) := by
  simp only [lin, map_add, map_sub, map_smul]

theorem traj_map (L : V →ₗ[ℝ] W) (h : ℝ) (z : ℝ × ℝ) (p : V × V) (j : ℕ) :
    traj h z (L p.1, L p.2) j = (L (traj h z p j).1, L (traj h z p j).2) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [traj, ih, lin_map]; rfl

/-- The coefficients of `j` steps: position and velocity in terms of the start. -/
noncomputable def cf (h : ℝ) (z : ℝ × ℝ) (j : ℕ) : (ℝ × ℝ) × (ℝ × ℝ) := traj h z ((1, 0), (0, 1)) j

theorem traj_cf (h : ℝ) (z : ℝ × ℝ) (x v : V) (j : ℕ) :
    traj h z (x, v) j = ((cf h z j).1.1 • x + (cf h z j).1.2 • v, (cf h z j).2.1 • x + (cf h z j).2.2 • v) := by
  let L : ℝ × ℝ →ₗ[ℝ] V := (LinearMap.fst ℝ ℝ ℝ).smulRight x + (LinearMap.snd ℝ ℝ ℝ).smulRight v
  have := traj_map L h z ((1, 0), (0, 1)) j
  simpa [L, cf] using this

end linear

/-! ### Continuity -/

theorem FF_cont {h : ℝ} {z : ℝ × ℝ} (hz : z.2 ^ 2 ≤ z.1) : ContinuousAt (fun p : ℝ × (ℝ × ℝ) => FF p.1 0 p.2) (h, z) ∧
    ContinuousAt (fun p : ℝ × (ℝ × ℝ) => al p.1 p.2) (h, z) ∧ ContinuousAt (fun p : ℝ × (ℝ × ℝ) => be p.1 p.2) (h, z) := by
  have hZ : Zv h 0 z ≠ 0 := (Zv_pos le_rfl hz).ne'
  have cx : Continuous fun p : ℝ × (ℝ × ℝ) => xv p.1 0 p.2 := by unfold xv LyapunovStep.rr; fun_prop
  have c1 : Continuous fun p : ℝ × (ℝ × ℝ) => b1 (xv p.1 0 p.2) := b1_continuous.comp cx
  have c2 : Continuous fun p : ℝ × (ℝ × ℝ) => b2 (xv p.1 0 p.2) := b2_continuous.comp cx
  have cZ : Continuous fun p : ℝ × (ℝ × ℝ) => Zv p.1 0 p.2 := by unfold Zv LyapunovStep.pp; fun_prop
  have cK : ContinuousAt (fun p : ℝ × (ℝ × ℝ) => Kv p.1 0 p.2) (h, z) := by
    have cN : Continuous fun p : ℝ × (ℝ × ℝ) =>
      (p.2.1 - p.2.2 ^ 2) * b1 (xv p.1 0 p.2) + 0 * p.1 * b2 (xv p.1 0 p.2) * LyapunovStep.pp p.1 p.2.2 := by
      unfold LyapunovStep.pp; fun_prop
    exact cN.continuousAt.div cZ.continuousAt hZ
  have ca : ContinuousAt (fun p : ℝ × (ℝ × ℝ) => al p.1 p.2) (h, z) := cZ.continuousAt.inv₀ hZ
  refine ⟨by unfold FF; fun_prop, ca, ?_⟩
  have cM : Continuous fun p : ℝ × (ℝ × ℝ) => p.1 * b1 (xv p.1 0 p.2) - p.1 ^ 2 * b2 (xv p.1 0 p.2) * LyapunovStep.pp p.1
      p.2.2 := by
    unfold LyapunovStep.pp; fun_prop
  exact ca.mul cM.continuousAt

theorem iter_cont {h c : ℝ} (hc : 0 ≤ c) (fix : FF h 0 (c, 0) = (c, 0)) (j : ℕ) :
    ContinuousAt (fun p : ℝ × (ℝ × ℝ) => (FF p.1 0)^[j] p.2) (h, (c, 0)) := by
  induction j with
  | zero => exact continuousAt_snd
  | succ j ih =>
    have e : (fun p : ℝ × (ℝ × ℝ) => (FF p.1 0)^[j + 1] p.2) =
        (fun p : ℝ × (ℝ × ℝ) => FF p.1 0 p.2) ∘ fun p : ℝ × (ℝ × ℝ) => (p.1, (FF p.1 0)^[j] p.2) := by
      funext p; simp only [Function.comp_apply, Function.iterate_succ_apply']
    rw [e]
    refine ContinuousAt.comp ?_ (continuousAt_fst.prodMk ih)
    simp only [Function.iterate_fixed fix]
    exact (FF_cont (by simpa using hc)).1

theorem cf_continuousAt {h c : ℝ} (hc : 0 ≤ c) (fix : FF h 0 (c, 0) = (c, 0)) (j : ℕ) :
    ContinuousAt (fun p : ℝ × (ℝ × ℝ) => cf p.1 p.2 j) (h, (c, 0)) := by
  induction j with
  | zero => exact continuousAt_const
  | succ j ih =>
    have it : ContinuousAt (fun p : ℝ × (ℝ × ℝ) => (p.1, (FF p.1 0)^[j] p.2)) (h, (c, 0)) :=
      continuousAt_fst.prodMk (iter_cont hc fix j)
    obtain ⟨-, a1, a2⟩ := FF_cont (h := h) (z := (c, 0)) (by simpa using hc)
    have A : ContinuousAt (fun p : ℝ × (ℝ × ℝ) => al p.1 ((FF p.1 0)^[j] p.2)) (h, (c, 0)) := by
      refine ContinuousAt.comp (g := fun p : ℝ × (ℝ × ℝ) => al p.1 p.2) (f := fun p : ℝ × (ℝ × ℝ) => (p.1, (FF p.1 0)^[j] p.2))
          ?_ it
      simp only [Function.iterate_fixed fix]; exact a1
    have B : ContinuousAt (fun p : ℝ × (ℝ × ℝ) => be p.1 ((FF p.1 0)^[j] p.2)) (h, (c, 0)) := by
      refine ContinuousAt.comp (g := fun p : ℝ × (ℝ × ℝ) => be p.1 p.2) (f := fun p : ℝ × (ℝ × ℝ) => (p.1, (FF p.1 0)^[j] p.2))
          ?_ it
      simp only [Function.iterate_fixed fix]; exact a2
    have C1 := ih.fst
    have C2 := ih.snd
    change ContinuousAt (fun p : ℝ × (ℝ × ℝ) => lin p.1 ((FF p.1 0)^[j] p.2) (cf p.1 p.2 j)) (h, (c, 0))
    unfold lin
    fun_prop

/-! ### The fixed point -/

theorem coef_fixed {h δ : ℝ} (h0 : 0 < h) (d0 : 0 < δ) (hd : 2 * δ * tanh (δ / 2) = h ^ 2) :
    al h (δ / sinh δ, 0) = 1 ∧ be h (δ / sinh δ, 0) = 2 * tanh (δ / 2) * h / δ := by
  have hm := LimitOrbit.mid_eq h0 d0 hd
  have ex : xv h 0 (δ / sinh δ, 0) = δ ^ 2 := by
    unfold xv LyapunovStep.rr
    simp only [mul_zero, add_zero]
    rw [hm, div_pow]; field_simp
  have sx : √(δ ^ 2) = δ := sqrt_sq d0.le
  have p2 : 0 < δ ^ 2 := by positivity
  have e1 : b1 (δ ^ 2) = sinh δ / δ := by rw [b1_of_pos p2, LyapunovStep.a1, sx]
  have e2 : b2 (δ ^ 2) = (cosh δ - 1) / δ ^ 2 := by rw [b2_of_pos p2, LyapunovStep.a2, sx]
  have h2 : 0 < 1 - tanh (δ / 2) ^ 2 := by linarith [tanh_sq_lt_one (δ / 2)]
  have k1 := cosh_of_half δ
  have k2 := sinh_of_half δ
  have hZ : Zv h 0 (δ / sinh δ, 0) = 1 := by
    rw [Zv, ex, sx, e1, LyapunovStep.pp]
    simp only [zero_add]
    have : cosh δ - h * (h / 2) * (sinh δ / δ) = cosh δ - tanh (δ / 2) * sinh δ := by
      have : h * (h / 2) = δ * tanh (δ / 2) := by linarith
      rw [this]; field_simp
    rw [this]
    refine mul_right_cancel₀ h2.ne' ?_
    linear_combination k1 - tanh (δ / 2) * k2
  refine ⟨by rw [al, hZ, inv_one], ?_⟩
  rw [be, hZ, ex, e1, e2, inv_one, one_mul, LyapunovStep.pp]
  simp only [zero_add]
  have e3 : sinh δ - (cosh δ - 1) * tanh (δ / 2) = 2 * tanh (δ / 2) := by
    refine mul_right_cancel₀ h2.ne' ?_
    linear_combination k2 - tanh (δ / 2) * k1
  have e4 : h ^ 2 * ((cosh δ - 1) / δ ^ 2) * (h / 2) = h * ((cosh δ - 1) * tanh (δ / 2)) / δ := by
    rw [← hd]; field_simp
  rw [e4]
  calc h * (sinh δ / δ) - h * ((cosh δ - 1) * tanh (δ / 2)) / δ = h * (sinh δ - (cosh δ - 1) * tanh (δ / 2)) / δ := by ring
    _ = _ := by rw [e3]; ring

/-- One step at the fixed point is a rotation. -/
theorem lin_fixed {h δ : ℝ} (h0 : 0 < h) (d0 : 0 < δ) (hd : 2 * δ * tanh (δ / 2) = h ^ 2) (p : (ℝ × ℝ) × (ℝ × ℝ)) :
    lin h (δ / sinh δ, 0) p =
      (cos (LimitOrbit.angle δ) • p.1 + (√(δ / sinh δ) * sin (LimitOrbit.angle δ)) • p.2,
        -(sin (LimitOrbit.angle δ) / √(δ / sinh δ)) • p.1 + cos (LimitOrbit.angle δ) • p.2) := by
  obtain ⟨a, b⟩ := coef_fixed h0 d0 hd
  have ht : 0 < tanh (δ / 2) := tanh_pos (by linarith)
  have h2 : 0 < 1 - tanh (δ / 2) ^ 2 := by linarith [tanh_sq_lt_one (δ / 2)]
  have e2 := sinh_of_half δ
  have hR : √(δ / sinh δ) = h * √(1 - tanh (δ / 2) ^ 2) / (2 * tanh (δ / 2)) := by
    have : δ / sinh δ = (h * √(1 - tanh (δ / 2) ^ 2) / (2 * tanh (δ / 2))) ^ 2 := by
      have e4 : sinh δ = 2 * tanh (δ / 2) / (1 - tanh (δ / 2) ^ 2) := by rw [eq_div_iff h2.ne', e2]
      rw [div_pow, mul_pow, sq_sqrt h2.le, ← hd, e4]; field_simp
    rw [this]; exact sqrt_sq (by positivity)
  have hs := sq_sqrt h2.le
  have hs0 : √(1 - tanh (δ / 2) ^ 2) ≠ 0 := (sqrt_pos.mpr h2).ne'
  have r1 : √(δ / sinh δ) * sin (LimitOrbit.angle δ) = h * (1 - tanh (δ / 2) ^ 2) := by
    rw [hR, LimitOrbit.sin_angle]; field_simp; rw [hs]
  have r2 : sin (LimitOrbit.angle δ) / √(δ / sinh δ) = 2 * tanh (δ / 2) * h / δ := by
    rw [hR, LimitOrbit.sin_angle]; field_simp; linarith [hd]
  have e5 : 2 * tanh (δ / 2) * h / δ * (h / 2) = 2 * tanh (δ / 2) ^ 2 := by
    field_simp; linear_combination (-1 : ℝ) * hd
  rw [lin, a, b, r1, r2, LimitOrbit.cos_angle]
  generalize 2 * tanh (δ / 2) * h / δ = q at e5 ⊢
  generalize tanh (δ / 2) = T at e5 ⊢
  refine Prod.ext ?_ ?_ <;> simp only
  · match_scalars
    · linear_combination (-1 : ℝ) * e5
    · linear_combination (-h / 2) * e5
  · match_scalars
    · linear_combination (-1 : ℝ) * e5
    · ring

/-- **`K` steps at the fixed point rotate by `Θ = 2 K gd (δ/2)`.** -/
theorem cf_fixed {h δ : ℝ} (h0 : 0 < h) (d0 : 0 < δ) (hd : 2 * δ * tanh (δ / 2) = h ^ 2)
    (fix : FF h 0 (δ / sinh δ, 0) = (δ / sinh δ, 0))
    (K : ℕ) : cf h (δ / sinh δ, 0) K =
      ((cos (K * LimitOrbit.angle δ), √(δ / sinh δ) * sin (K * LimitOrbit.angle δ)),
        (-(sin (K * LimitOrbit.angle δ) / √(δ / sinh δ)), cos (K * LimitOrbit.angle δ))) := by
  have hr : 0 < δ / sinh δ := div_pos d0 (sinh_pos_iff.mpr d0)
  have hs0 := (sqrt_pos.mpr hr).ne'
  induction K with
  | zero => simp [cf, traj]
  | succ K ih =>
    have e : cf h (δ / sinh δ, 0) (K + 1) = lin h ((FF h 0)^[K] (δ / sinh δ, 0)) (cf h (δ / sinh δ, 0) K) := rfl
    rw [e, Function.iterate_fixed fix, ih, lin_fixed h0 d0 hd]
    push_cast
    rw [add_mul, one_mul, cos_add, sin_add]
    ext <;> simp <;> field_simp <;> ring

/-! ### The sampler -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The scaled scalars of a state. -/
noncomputable def sc (s : ℝ) (z : Phase E) : ℝ × ℝ := (‖z.1‖ ^ 2 / s, ⟪z.1, (z.2 : E)⟫ / √s)

theorem ray_succ (ε : ℝ) (K : ℕ) (z : Phase E) : ray E ε (K + 1) z = ray E ε 1 (ray E ε K z) := by
  have e : ∀ (K : ℕ) (z : Phase E), ray E ε K z = (ray E ε 1)^[K] z := fun K => by
    induction K with
    | zero => intro z; rfl
    | succ K ih =>
      intro z
      rw [Function.iterate_succ_apply, ← ih, ray, moves_succ, Sampler.run_append, ray, ray, moves_succ, Sampler.run_append]
      rfl
  rw [e (K + 1), Function.iterate_succ_apply', ← e K]

theorem sc_ray {s h : ℝ} (es : s = (Module.finrank ℝ E : ℝ) - 1) (hs : 0 < s) (h0 : 0 < h) (K : ℕ) (z : Phase E) :
    sc s (ray E (√s * h) K z) = (FF h 0)^[K] (sc s z) := by
  have w0 : 0 < √s := sqrt_pos.mpr hs
  have := red_ray es hs h0 K z
  have e1 := congrArg Prod.fst this
  have e2 := congrArg Prod.snd this
  simp only [red] at e1 e2
  refine Prod.ext ?_ ?_
  · simp only [sc]; rw [e1, mul_div_cancel_left₀ _ hs.ne']
  · simp only [sc]; rw [e2, mul_div_cancel_left₀ _ w0.ne']

/-- One step of the sampler on the pair `(x, √(D-1) u)`. -/
theorem one_lin {s h : ℝ} (es : s = (Module.finrank ℝ E : ℝ) - 1) (hs : 0 < s) (h0 : 0 < h) (z : Phase E) :
    ((ray E (√s * h) 1 z).1, √s • ((ray E (√s * h) 1 z).2 : E)) = lin h (sc s z) (z.1, √s • (z.2 : E)) := by
  obtain ⟨x, u⟩ := z
  obtain ⟨w, hw⟩ : ∃ w, w = √s := ⟨_, rfl⟩
  have w0 : 0 < w := by rw [hw]; exact sqrt_pos.mpr hs
  have ws : s = w ^ 2 := by rw [hw, sq_sqrt hs.le]
  obtain ⟨y, hy⟩ : ∃ y : E, y = x + (w * h / 2) • (u : E) := ⟨_, rfl⟩
  obtain ⟨u', hu'⟩ : ∃ u' : Dir E, u' = KK ((w * h) • pull (1 / s) y) u := ⟨_, rfl⟩
  have e : ray E (√s * h) 1 (x, u) = (y + (w * h / 2) • (u' : E), u') := by
    rw [hu', hy, ray, ← es, ← hw]; rfl
  have uu : ⟪(u : E), u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, norm_dir]; norm_num
  -- the scalars at the midpoint
  have yn : ‖y‖ ^ 2 = ‖x‖ ^ 2 + w * h * ⟪x, (u : E)⟫ + w ^ 2 * h ^ 2 / 4 := by
    rw [hy, norm_add_sq_real, norm_smul, norm_dir, mul_one, real_inner_smul_right, Real.norm_eq_abs, sq_abs]; ring
  have yu : ⟪y, (u : E)⟫ = ⟪x, (u : E)⟫ + w * h / 2 := by rw [hy, inner_add_left, real_inner_smul_left, uu, mul_one]
  have r1 : LyapunovStep.rr h (sc s (x, u)).1 (sc s (x, u)).2 = ‖y‖ ^ 2 / w ^ 2 := by
    simp only [sc, LyapunovStep.rr]; rw [yn, ← hw, ws]; field_simp
  have p1 : LyapunovStep.pp h (sc s (x, u)).2 = ⟪y, (u : E)⟫ / w := by
    simp only [sc, LyapunovStep.pp]; rw [yu, ← hw]; field_simp
  have ex : xv h 0 (sc s (x, u)) = (h * (‖y‖ / w)) ^ 2 := by unfold xv; rw [r1]; ring
  have key : w • (u' : E) = al h (sc s (x, u)) • (w • (u : E)) - be h (sc s (x, u)) • y := by
    rcases eq_or_ne y 0 with y0 | y0
    · have : u' = u := by rw [hu', y0, pull, smul_zero, smul_zero, KK_zero]
      have hZ : Zv h 0 (sc s (x, u)) = 1 := by rw [Zv, ex, p1, y0]; simp [b1_zero]
      rw [this, al, hZ, y0]; simp
    · have n0 : 0 < ‖y‖ := norm_pos_iff.mpr y0
      obtain ⟨δ, hδ⟩ : ∃ δ, δ = h * (‖y‖ / w) := ⟨_, rfl⟩
      have δ0 : 0 < δ := by rw [hδ]; positivity
      have ew : (w * h) • pull (1 / s) y = (-(h / w)) • y := by
        rw [pull, smul_smul, ws]; congr 1; field_simp
      have nw : ‖(-(h / w)) • y‖ = δ := by
        rw [norm_smul, norm_neg, Real.norm_of_nonneg (by positivity), hδ]; ring
      have uk : (u' : E) = kick δ (δ⁻¹ • (-(h / w)) • y) (u : E) := by rw [hu', ew, ← nw]; rfl
      have ee : δ⁻¹ • (-(h / w)) • y = (-‖y‖⁻¹) • y := by
        rw [smul_smul, hδ]; congr 1; field_simp
      have ue : ⟪(u : E), (-‖y‖⁻¹) • y⟫ = -(⟪y, (u : E)⟫ / ‖y‖) := by
        rw [real_inner_smul_right, real_inner_comm]; ring
      have p2 : 0 < δ ^ 2 := by positivity
      have sx : √(δ ^ 2) = δ := sqrt_sq δ0.le
      have q1 : b1 (δ ^ 2) = sinh δ / δ := by rw [b1_of_pos p2, LyapunovStep.a1, sx]
      have q2 : b2 (δ ^ 2) = (cosh δ - 1) / δ ^ 2 := by rw [b2_of_pos p2, LyapunovStep.a2, sx]
      rw [← hδ] at ex
      have hδ' : δ * w = h * ‖y‖ := by rw [hδ]; field_simp
      have hZ : Zv h 0 (sc s (x, u)) = Z δ ((-‖y‖⁻¹) • y) (u : E) := by
        rw [Zv, ex, sx, q1, p1, Z, ue]
        have : h * (⟪y, (u : E)⟫ / w) * (sinh δ / δ) = ⟪y, (u : E)⟫ / ‖y‖ * sinh δ := by
          rw [hδ]; field_simp
        rw [this]; ring
      rw [uk, ee, kick, ue, al, be, hZ, ex, q1, q2, p1]
      have t1 : h * (sinh δ / δ) = w / ‖y‖ * sinh δ := by rw [hδ]; field_simp
      have t2 : h ^ 2 * ((cosh δ - 1) / δ ^ 2) * (⟪y, (u : E)⟫ / w) = w / ‖y‖ * ((cosh δ - 1) * (⟪y, (u : E)⟫ / ‖y‖)) := by
        rw [hδ]; field_simp
      rw [t1, t2]
      generalize (Z δ ((-‖y‖⁻¹) • y) (u : E))⁻¹ = q
      generalize ⟪y, (u : E)⟫ / ‖y‖ = a
      match_scalars
      · ring
      · field_simp; ring
  rw [e]
  simp only
  rw [← hw]
  have hy2 : y = x + (h / 2) • w • (u : E) := by rw [hy, smul_smul]; congr 2; ring
  rw [lin]
  simp only
  rw [← hy2, ← key]
  refine Prod.ext ?_ rfl
  simp only
  rw [smul_smul]; congr 2; ring

/-- **A trajectory of the sampler on the pair `(x, √(D-1) u)`.** -/
theorem ray_lin {s h : ℝ} (es : s = (Module.finrank ℝ E : ℝ) - 1) (hs : 0 < s) (h0 : 0 < h) (z : Phase E) (K : ℕ) :
    ((ray E (√s * h) K z).1, √s • ((ray E (√s * h) K z).2 : E)) = traj h (sc s z) (z.1, √s • (z.2 : E)) K := by
  induction K with
  | zero => rfl
  | succ K ih => rw [ray_succ, one_lin es hs h0, ih, sc_ray es hs h0, traj]

theorem ray_cf {s h : ℝ} (es : s = (Module.finrank ℝ E : ℝ) - 1) (hs : 0 < s) (h0 : 0 < h) (z : Phase E) (K : ℕ) :
    (ray E (√s * h) K z).1 = (cf h (sc s z) K).1.1 • z.1 + (cf h (sc s z) K).1.2 • √s • (z.2 : E) := by
  have := congrArg Prod.fst (ray_lin es hs h0 z K)
  rw [traj_cf] at this
  exact this

end RTS.RadiusTraj
