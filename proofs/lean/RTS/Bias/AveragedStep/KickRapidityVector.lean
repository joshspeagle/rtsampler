import RTS.Concentration.FixedStep.RotationInvariantStationary

/-!
# The kick as a smooth function of the rapidity vector (paper: `thm:averaged`, `lem:onestep-reg`)

`gen w (u, τ) = (τ w, w·u)` generates the Lorentz boosts, and `exp (gen w) (u, 1) = (Z K, Z)` with the
kick `K` and the normalizer `Z` of rapidity vector `w`. The kick is therefore smooth in `(w, u)`, also
at `w = 0`. `Ut`, `Zt` are smooth on all of `E × E` and agree with `K`, `Z` on the unit sphere.
Along a ray `t w` the kick solves `u' = w - (u·w) u`, and `(log Z)' = w·u`.
-/

open Real MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace RTS.AvgKick

open Sampler

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Exponentials of linear maps -/

section general
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- `exp M v`. -/
noncomputable def ev (M : V →L[ℝ] V) (v : V) : V := NormedSpace.exp M v

theorem contDiff_ev {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {n : WithTop ℕ∞}
    {A : G → V →L[ℝ] V} {v : G → V} (hA : ContDiff ℝ n A) (hv : ContDiff ℝ n v) :
    ContDiff ℝ n fun p => ev (A p) (v p) := by
  have h : ContDiff ℝ n (NormedSpace.exp : (V →L[ℝ] V) → (V →L[ℝ] V)) :=
    AnalyticOnNhd.contDiff (𝕜 := ℝ) fun x _ => NormedSpace.exp_analytic (𝕂 := ℝ) x
  exact (h.comp hA).clm_apply hv

theorem hasDerivAt_ev (M : V →L[ℝ] V) (v : V) (t : ℝ) :
    HasDerivAt (fun t : ℝ => ev (t • M) v) (M (ev (t • M) v)) t := by
  have h := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) M t).clm_apply (hasDerivAt_const t v)
  simp only [map_zero, add_zero] at h
  exact h

theorem ev_zero (v : V) : ev (0 : V →L[ℝ] V) v = v := by simp [ev]

/-- A solution of `n' = M n` is `exp M (n 0)` at time one. -/
theorem ev_unique (M : V →L[ℝ] V) {n : ℝ → V} (hn : ∀ t, HasDerivAt n (M (n t)) t) :
    n 1 = ev M (n 0) := by
  have c : ∀ t, HasDerivAt (fun t : ℝ => NormedSpace.exp (t • (-M)) (n t)) 0 t := fun t => by
    have h := (hasDerivAt_exp_smul_const (𝕂 := ℝ) (-M) t).clm_apply (hn t)
    refine h.congr_deriv ?_
    simp
  have c1 := is_const_of_deriv_eq_zero (fun t => (c t).differentiableAt) (fun t => (c t).deriv) 1 0
  simp only [one_smul, zero_smul, NormedSpace.exp_zero] at c1
  letI : NormedAlgebra ℚ (V →L[ℝ] V) := NormedAlgebra.restrictScalars ℚ ℝ _
  have inv : NormedSpace.exp M * NormedSpace.exp (-M) = 1 := by
    rw [← NormedSpace.exp_add_of_commute (Commute.neg_right (Commute.refl M)), add_neg_cancel,
      NormedSpace.exp_zero]
  have h1 := congrArg (fun v => NormedSpace.exp M v) c1
  have h2 : NormedSpace.exp M (NormedSpace.exp (-M) (n 1)) = n 1 := by
    change (NormedSpace.exp M * NormedSpace.exp (-M)) (n 1) = n 1
    rw [inv]; rfl
  exact h2.symm.trans h1

/-- A finite sum of coordinates times constants is smooth. -/
theorem contDiff_sum_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*} [Fintype ι]
    (b : ι → E) (A : ι → F) {n : WithTop ℕ∞} : ContDiff ℝ n fun w : E => ∑ i, ⟪b i, w⟫ • A i :=
  ContDiff.sum fun i _ => (contDiff_const.inner ℝ contDiff_id).smul contDiff_const

end general

/-- The generator of the boosts, `(u, τ) ↦ (τ w, w·u)`. -/
noncomputable def gen (w : E) : (E × ℝ) →L[ℝ] (E × ℝ) :=
  ((ContinuousLinearMap.snd ℝ E ℝ).smulRight w).prod
    ((innerSL ℝ w).comp (ContinuousLinearMap.fst ℝ E ℝ))

theorem gen_apply (w : E) (p : E × ℝ) : gen w p = (p.2 • w, ⟪w, p.1⟫) := rfl

theorem gen_smul (t : ℝ) (w : E) : gen (t • w) = t • gen w := by
  ext p <;> simp [gen, smul_smul, mul_comm]

variable [FiniteDimensional ℝ E]

theorem contDiff_gen {n : WithTop ℕ∞} : ContDiff ℝ n (gen : E → (E × ℝ) →L[ℝ] (E × ℝ)) := by
  obtain ⟨b⟩ : Nonempty (OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E) := ⟨stdOrthonormalBasis ℝ E⟩
  let L : E →ₗ[ℝ] ((E × ℝ) →L[ℝ] (E × ℝ)) :=
    { toFun := gen
      map_add' := fun a b => by ext p <;> simp [gen]
      map_smul' := fun t w => gen_smul t w }
  have e : (gen : E → (E × ℝ) →L[ℝ] (E × ℝ)) = fun w => ∑ i, ⟪b i, w⟫ • gen (b i) := by
    funext w
    change L w = ∑ i, ⟪b i, w⟫ • L (b i)
    conv_lhs => rw [← b.sum_repr' w]
    simp only [map_sum, map_smul]
  rw [e]
  exact contDiff_sum_smul b fun i => gen (b i)

/-- The boost applied to `(u, 1)`. -/
noncomputable def bst (w u : E) : E × ℝ := ev (gen w) (u, 1)

theorem contDiff_bst {n : WithTop ℕ∞} : ContDiff ℝ n fun p : E × E => bst p.1 p.2 :=
  contDiff_ev (contDiff_gen.comp contDiff_fst) (contDiff_snd.prodMk contDiff_const)

/-- Along a ray the boost solves a linear equation. -/
theorem hasDerivAt_bst (w u : E) (t : ℝ) :
    HasDerivAt (fun t : ℝ => bst (t • w) u) (gen w (bst (t • w) u)) t := by
  have h := hasDerivAt_ev (gen w) (u, 1) t
  simpa only [bst, gen_smul] using h

theorem bst_zero (u : E) : bst 0 u = (u, 1) := by
  have : gen (0 : E) = 0 := by ext p <;> simp [gen]
  rw [bst, this, ev_zero]

/-- The boost is `(Z K, Z)`. -/
theorem bst_kick (w : E) (u : Dir E) : bst w u = (ZK w u • (KK w u : E), ZK w u) := by
  rcases eq_or_ne w 0 with rfl | hw
  · rw [bst_zero, KK_zero]; simp [ZK, Z]
  obtain ⟨he, hwe⟩ := polar hw
  set e : E := ‖w‖⁻¹ • w with hedef
  set a : ℝ := ‖w‖ with ha
  let n : ℝ → E × ℝ := fun t => ((u : E) + (sinh (t * a) + (cosh (t * a) - 1) * ⟪(u : E), e⟫) • e,
    cosh (t * a) + ⟪(u : E), e⟫ * sinh (t * a))
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have hn : ∀ t, HasDerivAt n (gen w (n t)) t := fun t => by
    have hm : HasDerivAt (fun t : ℝ => t * a) a t := by simpa using (hasDerivAt_id t).mul_const a
    have h1 := ((hm.sinh.add ((hm.cosh.sub_const 1).mul_const ⟪(u : E), e⟫)).smul_const e).const_add
      (u : E)
    have h2 := hm.cosh.add (hm.sinh.const_mul ⟪(u : E), e⟫)
    refine (h1.prodMk h2).congr_deriv ?_
    rw [gen_apply, ← hwe]
    simp only [n]
    refine Prod.ext ?_ ?_
    · simp only [smul_smul]; congr 1; ring
    · simp only [real_inner_smul_left, inner_add_right, inner_smul_right, hee, real_inner_comm]
      ring
  have n0 : n 0 = ((u : E), 1) := by simp [n]
  have n1 : n 1 = (ZK w u • (KK w u : E), ZK w u) := by
    have hZ := (ZK_pos w u).ne'
    refine Prod.ext ?_ ?_
    · change _ = ZK w u • kick ‖w‖ (‖w‖⁻¹ • w) (u : E)
      rw [kick, smul_smul]
      change _ = (ZK w u * (ZK w u)⁻¹) • _
      rw [mul_inv_cancel₀ hZ, one_smul]
      simp [n, hedef, ha]
    · simp [n, ZK, Z, hedef, ha]
  rw [bst, ← n0, ← n1]
  exact (ev_unique (gen w) hn).symm

/-! ### The smooth extension -/

/-- A positive smooth function on `E × E` that equals the normalizer on the unit sphere. -/
noncomputable def Zt (w u : E) : ℝ := √((bst w u).2 ^ 2 + (1 - ‖u‖ ^ 2) ^ 2)

theorem Zt_dir (w : E) (u : Dir E) : Zt w u = ZK w u := by
  rw [Zt, bst_kick, norm_dir]
  simp [sqrt_sq (ZK_pos w u).le]

theorem radicand_pos (w u : E) : 0 < (bst w u).2 ^ 2 + (1 - ‖u‖ ^ 2) ^ 2 := by
  by_cases h : ‖u‖ = 1
  · have := bst_kick w (⟨u, by simpa using h⟩ : Dir E)
    change bst w u = _ at this
    rw [this]
    have := ZK_pos w (⟨u, by simpa using h⟩ : Dir E)
    positivity
  · have : 1 - ‖u‖ ^ 2 ≠ 0 := fun h' => h (by
      have : ‖u‖ ^ 2 = 1 := by linarith
      nlinarith [norm_nonneg u])
    positivity

theorem Zt_pos (w u : E) : 0 < Zt w u := sqrt_pos.mpr (radicand_pos w u)

/-- The kick, extended to all vectors. -/
noncomputable def Ut (w u : E) : E := (Zt w u)⁻¹ • (bst w u).1

theorem Ut_dir (w : E) (u : Dir E) : Ut w u = KK w u := by
  rw [Ut, Zt_dir, bst_kick, smul_smul, inv_mul_cancel₀ (ZK_pos w u).ne', one_smul]

theorem contDiff_Zt {n : WithTop ℕ∞} : ContDiff ℝ n fun p : E × E => Zt p.1 p.2 := by
  refine ContDiff.sqrt ?_ fun p => (radicand_pos p.1 p.2).ne'
  exact (contDiff_bst.snd.pow 2).add ((contDiff_const.sub (contDiff_snd.norm_sq ℝ)).pow 2)

theorem contDiff_Ut {n : WithTop ℕ∞} : ContDiff ℝ n fun p : E × E => Ut p.1 p.2 :=
  (contDiff_Zt.inv fun p => (Zt_pos p.1 p.2).ne').smul contDiff_bst.fst

/-! ### The kick along a ray -/

theorem hasDerivAt_KK (w : E) (u : Dir E) (t : ℝ) : HasDerivAt (fun t : ℝ => (KK (t • w) u : E))
    (w - ⟪(KK (t • w) u : E), w⟫ • (KK (t • w) u : E)) t := by
  have h := hasDerivAt_bst w (u : E) t
  have h1 : HasDerivAt (fun t : ℝ => (bst (t • w) (u : E)).1) (ZK (t • w) u • w) t := by
    have := (ContinuousLinearMap.fst ℝ E ℝ).hasFDerivAt.comp_hasDerivAt t h
    refine this.congr_deriv ?_
    rw [gen_apply, bst_kick]; rfl
  have h2 : HasDerivAt (fun t : ℝ => (bst (t • w) (u : E)).2) (ZK (t • w) u * ⟪(KK (t • w) u : E), w⟫) t := by
    have := (ContinuousLinearMap.snd ℝ E ℝ).hasFDerivAt.comp_hasDerivAt t h
    refine this.congr_deriv ?_
    rw [gen_apply, bst_kick]
    change ⟪w, ZK (t • w) u • (KK (t • w) u : E)⟫ = _
    rw [inner_smul_right, real_inner_comm]
  have hZ := (ZK_pos (t • w) u).ne'
  have z : (bst (t • w) (u : E)).2 = ZK (t • w) u := by rw [bst_kick]
  have h3 := (h2.inv (by rw [z]; exact hZ)).smul h1
  have e : (fun t : ℝ => (KK (t • w) u : E)) =
      (fun t : ℝ => (bst (t • w) (u : E)).2)⁻¹ • fun t : ℝ => (bst (t • w) (u : E)).1 := by
    funext s
    simp only [Pi.smul_apply', Pi.inv_apply, bst_kick]
    rw [smul_smul, inv_mul_cancel₀ (ZK_pos (s • w) u).ne', one_smul]
  rw [e]
  refine h3.congr_deriv ?_
  simp only [Pi.inv_apply, bst_kick, smul_smul]
  match_scalars <;> field_simp

theorem hasDerivAt_log_ZK (w : E) (u : Dir E) (t : ℝ) :
    HasDerivAt (fun t : ℝ => log (ZK (t • w) u)) ⟪(KK (t • w) u : E), w⟫ t := by
  have h := hasDerivAt_bst w (u : E) t
  have h2 : HasDerivAt (fun t : ℝ => (bst (t • w) (u : E)).2) (ZK (t • w) u * ⟪(KK (t • w) u : E), w⟫) t := by
    have := (ContinuousLinearMap.snd ℝ E ℝ).hasFDerivAt.comp_hasDerivAt t h
    refine this.congr_deriv ?_
    rw [gen_apply, bst_kick]
    change ⟪w, ZK (t • w) u • (KK (t • w) u : E)⟫ = _
    rw [inner_smul_right, real_inner_comm]
  have hZ := (ZK_pos (t • w) u).ne'
  have e : (fun t : ℝ => (bst (t • w) (u : E)).2) = fun t : ℝ => ZK (t • w) u := by
    funext s; rw [bst_kick]
  rw [e] at h2
  refine (h2.log hZ).congr_deriv ?_
  field_simp

/-- The normalizer grows at most like `e^{|w|}` in both directions. -/
theorem abs_log_ZK (w : E) (u : Dir E) : |log (ZK w u)| ≤ ‖w‖ := by
  have h := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t : ℝ => log (ZK (t • w) u)) (C := ‖w‖)
    (fun t _ => (hasDerivAt_log_ZK w u t).hasDerivWithinAt) (fun t _ => by
      have := abs_real_inner_le_norm (KK (t • w) u : E) w
      rwa [norm_dir, one_mul] at this) (Set.mem_univ 0) (Set.mem_univ 1)
  have z : ZK (0 : E) u = 1 := by simp [ZK, Z]
  simpa [z] using h

end RTS.AvgKick
