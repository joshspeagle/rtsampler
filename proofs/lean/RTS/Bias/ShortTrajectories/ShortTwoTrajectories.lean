import RTS.Directional.MiniBatchStep.MiniBatchChain
import RTS.Bias.RadialTargets.DoeblinFromShape

/-!
# Two short trajectories spread the mass (paper: `thm:clean-general`, regular targets)

`X x u` is close to `x + u`, and the differences of `X` are close to the differences of `x + u`. Then the law after two steps with independent uniform
directions dominates a fixed multiple of the uniform law on a ball, uniformly over all such `X` and over all starts near the origin (`two`).

The two directions are written as `ξ/|ξ|` and `Q_{|ξ|} w` with a Gaussian `ξ`, a uniform `w` and a reflection `Q_r` that depends on `r` (`rep`). For `w`
near a fixed direction the sum `ξ/|ξ| + Q_{|ξ|} w` is a map of `ξ` whose derivative at one point is the identity (`near_id`).
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal

namespace RTS.GapTwo

open Sampler Existence ProductStart

section refl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The axis of the reflection. -/
noncomputable def ax (a b : E) (r : ℝ) : E := cos ((r - 1) / 2) • b + sin ((r - 1) / 2) • a

/-- The reflection of `w` along the axis. -/
noncomputable def Qr (a b : E) (r : ℝ) (w : E) : E := w - (2 * ⟪ax a b r, w⟫) • ax a b r

/-- Two orthonormal vectors. -/
structure Two (a b : E) : Prop where
  ha : ‖a‖ = 1
  hb : ‖b‖ = 1
  hab : ⟪a, b⟫ = 0

variable {a b : E}

theorem norm_ax (h : Two a b) (r : ℝ) : ‖ax a b r‖ = 1 := by
  have e : ‖ax a b r‖ ^ 2 = 1 := by
    rw [ax, norm_add_sq_real, norm_smul, norm_smul, h.ha, h.hb, inner_smul_left, inner_smul_right, real_inner_comm, h.hab]
    simp only [Real.norm_eq_abs, mul_one, sq_abs, mul_zero, add_zero]
    exact cos_sq_add_sin_sq _
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp e

/-- The reflection as an isometry. -/
theorem refl_iso (h : Two a b) (r : ℝ) : ∃ g : E ≃ₗᵢ[ℝ] E, ∀ w, g w = Qr a b r w :=
  ⟨(ℝ ∙ ax a b r)ᗮ.reflection, fun w => by
    rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, norm_ax h, Qr]
    simp only [RCLike.ofReal_real_eq_id, id_eq, one_pow, div_one, smul_smul, two_smul, two_mul, add_smul]; abel⟩

theorem norm_Qr (h : Two a b) (r : ℝ) (w : E) : ‖Qr a b r w‖ = ‖w‖ := by
  obtain ⟨g, hg⟩ := refl_iso h r
  rw [← hg, g.norm_map]

/-- The reflection of a direction. -/
noncomputable def Qd (h : Two a b) (r : ℝ) (w : Dir E) : Dir E := ⟨Qr a b r w, by simp [norm_Qr h]⟩

theorem Qd_dist (h : Two a b) (r : ℝ) (w w' : E) : ‖Qr a b r w - Qr a b r w'‖ = ‖w - w'‖ := by
  obtain ⟨g, hg⟩ := refl_iso h r
  rw [← hg, ← hg, ← map_sub, g.norm_map]

theorem Qr_one (h : Two a b) : Qr a b 1 (-b) = b := by
  simp only [Qr, ax, sub_self, zero_div, cos_zero, one_smul, sin_zero, zero_smul, add_zero, inner_neg_right, real_inner_self_eq_norm_sq, h.hb]
  module

/-- The two parts of the sum of the two directions. -/
noncomputable def P1 (p : E × E) : E := ‖p.1‖⁻¹ • p.1
noncomputable def P2 (a b : E) (p : E × E) : E := Qr a b ‖p.1‖ p.2

theorem smooth1 (h : Two a b) : ContDiffAt ℝ 1 (P1 : E × E → E) (a, -b) := by
  have a0 : a ≠ 0 := norm_ne_zero_iff.mp (by rw [h.ha]; exact one_ne_zero)
  have n : ContDiffAt ℝ 1 (fun p : E × E => ‖p.1‖) (a, -b) := contDiffAt_fst.norm ℝ a0
  exact (n.inv (by simp [h.ha])).smul contDiffAt_fst

theorem smooth2 (h : Two a b) : ContDiffAt ℝ 1 (P2 a b) (a, -b) := by
  have a0 : a ≠ 0 := norm_ne_zero_iff.mp (by rw [h.ha]; exact one_ne_zero)
  have n : ContDiffAt ℝ 1 (fun p : E × E => ‖p.1‖) (a, -b) := contDiffAt_fst.norm ℝ a0
  have t : ContDiffAt ℝ 1 (fun p : E × E => (‖p.1‖ - 1) / 2) (a, -b) := (n.sub contDiffAt_const).div_const _
  have c : ContDiffAt ℝ 1 (fun p : E × E => ax a b ‖p.1‖) (a, -b) := (t.cos.smul contDiffAt_const).add (t.sin.smul contDiffAt_const)
  exact contDiffAt_snd.sub (((contDiffAt_const (c := (2:ℝ))).mul (c.inner ℝ contDiffAt_snd)).smul c)

/-- The derivative of the sum of the two directions at the base point is the identity in the first variable. -/
theorem deriv_id (h : Two a b) (y : E) : fderiv ℝ (fun p : E × E => P1 p + P2 a b p) (a, -b) (y, 0) = y := by
  have a0 : a ≠ 0 := norm_ne_zero_iff.mp (by rw [h.ha]; exact one_ne_zero)
  have D : DifferentiableAt ℝ (fun p : E × E => P1 p + P2 a b p) (a, -b) := ((smooth1 h).add (smooth2 h)).differentiableAt (by norm_num)
  have line : HasDerivAt (fun t : ℝ => ((a + t • y, -b) : E × E)) (y, 0) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => a + t • y) y 0 := by simpa using ((hasDerivAt_id (0:ℝ)).smul_const y).const_add a
    exact h1.prodMk (hasDerivAt_const _ _)
  have e0 : ((a + (0:ℝ) • y, -b) : E × E) = (a, -b) := by simp
  have c1 : HasDerivAt (fun t : ℝ => P1 ((a + t • y, -b) : E × E) + P2 a b (a + t • y, -b)) (fderiv ℝ (fun p : E × E => P1 p + P2 a b p) (a, -b) (y, 0)) 0 := by
    have d : HasFDerivAt (fun p : E × E => P1 p + P2 a b p) (fderiv ℝ (fun p : E × E => P1 p + P2 a b p) (a, -b)) (a + (0:ℝ) • y, -b) := by
      rw [e0]; exact D.hasFDerivAt
    exact d.comp_hasDerivAt (0:ℝ) line
  refine c1.unique ?_
  -- the direct computation
  have hx : HasDerivAt (fun t : ℝ => a + t • y) y 0 := by simpa using ((hasDerivAt_id (0:ℝ)).smul_const y).const_add a
  have n2 : HasDerivAt (fun t : ℝ => ‖a + t • y‖ ^ 2) (2 * ⟪a, y⟫) 0 := by
    have := hx.norm_sq
    simpa using this
  have n1 : HasDerivAt (fun t : ℝ => ‖a + t • y‖) ⟪a, y⟫ 0 := by
    have s := n2.sqrt (by simp [h.ha])
    have ef : (fun t : ℝ => √(‖a + t • y‖ ^ 2)) = fun t => ‖a + t • y‖ := by funext t; exact sqrt_sq (norm_nonneg _)
    rw [ef] at s
    refine s.congr_deriv ?_
    simp [h.ha]
  have i1 : HasDerivAt (fun t : ℝ => ‖a + t • y‖⁻¹) (-⟪a, y⟫) 0 := by
    have := n1.inv (by simp [h.ha])
    refine this.congr_deriv (by simp [h.ha])
  have p1 : HasDerivAt (fun t : ℝ => P1 ((a + t • y, -b) : E × E)) (y - ⟪a, y⟫ • a) 0 := by
    have := i1.smul hx
    refine this.congr_deriv ?_
    simp only [zero_smul, add_zero, h.ha]; module
  have t1 : HasDerivAt (fun t : ℝ => (‖a + t • y‖ - 1) / 2) (⟪a, y⟫ / 2) 0 := (n1.sub_const 1).div_const 2
  have v0 : (‖a + (0:ℝ) • y‖ - 1) / 2 = 0 := by simp [h.ha]
  have x1 : HasDerivAt (fun t : ℝ => ax a b ‖a + t • y‖) ((⟪a, y⟫ / 2) • a) 0 := by
    have := (t1.cos.smul_const b).add (t1.sin.smul_const a)
    refine this.congr_deriv ?_
    rw [v0]; simp
  have ax0 : ax a b ‖a + (0:ℝ) • y‖ = b := by simp [ax, h.ha]
  have p2 : HasDerivAt (fun t : ℝ => P2 a b ((a + t • y, -b) : E × E)) (⟪a, y⟫ • a) 0 := by
    have i : HasDerivAt (fun t : ℝ => ⟪ax a b ‖a + t • y‖, -b⟫) (⟪(⟪a, y⟫ / 2) • a, -b⟫) 0 := by
      have := x1.inner ℝ (hasDerivAt_const (0:ℝ) (-b))
      refine this.congr_deriv (by simp)
    have := ((i.const_mul 2).smul x1).const_sub (-b)
    refine this.congr_deriv ?_
    rw [ax0]
    simp only [inner_neg_right, inner_smul_left, h.hab, real_inner_self_eq_norm_sq, h.hb]
    simp only [RCLike.conj_to_real]
    module
  refine (p1.add p2).congr_deriv ?_
  module

/-- Near the base point the sum of the two directions is close to the identity in `ξ`, and the two parts are Lipschitz. -/
theorem near_id (h : Two a b) {δ : ℝ} (δ0 : 0 < δ) : ∃ η Λ : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧ 0 ≤ Λ ∧ ∀ ξ ξ' w : E, ‖ξ - a‖ ≤ η → ‖ξ' - a‖ ≤ η → ‖w + b‖ ≤ η →
    ‖P1 (ξ, w) - P1 (ξ', w) + (P2 a b (ξ, w) - P2 a b (ξ', w)) - (ξ - ξ')‖ ≤ δ * ‖ξ - ξ'‖ ∧
    ‖P1 (ξ, w) - P1 (ξ', w)‖ ≤ Λ * ‖ξ - ξ'‖ ∧ ‖P2 a b (ξ, w) - P2 a b (ξ', w)‖ ≤ Λ * ‖ξ - ξ'‖ := by
  have s := ((smooth1 h).add (smooth2 h)).hasStrictFDerivAt_fderiv (by norm_num)
  have s1 := s.isLittleO.def δ0
  obtain ⟨K₁, t₁, ht₁, l₁⟩ := (smooth1 h).exists_lipschitzOnWith
  obtain ⟨K₂, t₂, ht₂, l₂⟩ := (smooth2 h).exists_lipschitzOnWith
  obtain ⟨r, r0, hr⟩ := Metric.eventually_nhds_iff_ball.mp s1
  obtain ⟨r₁, r10, hr₁⟩ := Metric.mem_nhds_iff.mp ht₁
  obtain ⟨r₂, r20, hr₂⟩ := Metric.mem_nhds_iff.mp ht₂
  obtain ⟨η, hη⟩ : ∃ η, η = min (min (r / 2) (min (r₁ / 2) (r₂ / 2))) (1 / 2) := ⟨_, rfl⟩
  have η0 : 0 < η := by rw [hη]; positivity
  have b1 : η ≤ r / 2 := by rw [hη]; exact (min_le_left _ _).trans (min_le_left _ _)
  have b2 : η ≤ r₁ / 2 := by rw [hη]; exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have b3 : η ≤ r₂ / 2 := by rw [hη]; exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨η, max K₁ K₂, η0, by rw [hη]; exact min_le_right _ _, by positivity, fun ξ ξ' w h1 h2 h3 => ?_⟩
  have dp : ∀ {x : E}, ‖x - a‖ ≤ η → dist ((x, w) : E × E) (a, -b) ≤ η := fun {x} hx => by
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm, sub_neg_eq_add]; exact max_le hx h3
  have nd : ‖((ξ, w) : E × E) - (ξ', w)‖ = ‖ξ - ξ'‖ := by
    rw [Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]
  refine ⟨?_, ?_, ?_⟩
  · have := hr ((ξ, w), (ξ', w)) (by
      rw [Metric.mem_ball, Prod.dist_eq]
      exact lt_of_le_of_lt (max_le (dp h1) (dp h2)) (by linarith))
    simp only [Pi.add_apply] at this
    rw [nd, Prod.mk_sub_mk, sub_self] at this
    have e := deriv_id h (ξ - ξ')
    change ‖P1 (ξ, w) + P2 a b (ξ, w) - (P1 (ξ', w) + P2 a b (ξ', w)) - fderiv ℝ (fun p : E × E => P1 p + P2 a b p) (a, -b) (ξ - ξ', 0)‖ ≤ _ at this
    rw [e] at this
    refine le_of_eq_of_le ?_ this
    congr 1; abel
  · have := l₁.norm_sub_le (hr₁ (Metric.mem_ball.mpr (lt_of_le_of_lt (dp h1) (by linarith)))) (hr₁ (Metric.mem_ball.mpr (lt_of_le_of_lt (dp h2) (by linarith))))
    rw [nd] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · have := l₂.norm_sub_le (hr₂ (Metric.mem_ball.mpr (lt_of_le_of_lt (dp h1) (by linarith)))) (hr₂ (Metric.mem_ball.mpr (lt_of_le_of_lt (dp h2) (by linarith))))
    rw [nd] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

end refl

section law

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem exists_two (hD : 2 ≤ Module.finrank ℝ E) : ∃ a b : E, Two a b := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  let B := stdOrthonormalBasis ℝ E
  let i : Fin (Module.finrank ℝ E) := ⟨0, by omega⟩
  let j : Fin (Module.finrank ℝ E) := ⟨1, by omega⟩
  exact ⟨B i, B j, B.norm_eq_one _, B.norm_eq_one _, B.inner_eq_zero (by simp [i, j, Fin.ext_iff])⟩

variable [Nontrivial E] {a b : E}

theorem meas_Qd (h : Two a b) : Measurable fun p : ℝ × Dir E => Qd h p.1 p.2 := by
  refine Measurable.subtype_mk ?_
  unfold Qr ax
  fun_prop

/-- Two independent uniform directions, written with a Gaussian vector. -/
theorem rep (e : Dir E) (h : Two a b) {G : Dir E × Dir E → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ u, ∫⁻ u', G (u, u') ∂unif E ∂unif E = ∫⁻ ξ, ∫⁻ w, G (dir e ξ, Qd h ‖ξ‖ w) ∂unif E ∂stdGaussian E := by
  have h1 : ∀ ξ : E, ∫⁻ w, G (dir e ξ, Qd h ‖ξ‖ w) ∂unif E = ∫⁻ w, G (dir e ξ, w) ∂unif E := fun ξ => by
    obtain ⟨g, hg⟩ := refl_iso h ‖ξ‖
    have mr : Measurable (rotD g : Dir E → Dir E) := (g.continuous.comp continuous_subtype_val).measurable.subtype_mk
    have eq : ∀ w, Qd h ‖ξ‖ w = rotD g w := fun w => Subtype.ext (hg w).symm
    simp only [eq]
    have mG : Measurable fun w => G (dir e ξ, w) := hG.comp measurable_prodMk_left
    conv_rhs => rw [← LargeSquare.unif_rot g]
    rw [lintegral_map mG mr]
  simp only [h1]
  have m2 : Measurable fun u => ∫⁻ w, G (u, w) ∂unif E := hG.lintegral_prod_right'
  have k := lintegral_map (μ := stdGaussian E) m2 (dir_meas e)
  rw [dir_law e] at k
  exact k

/-- The conditions on one trajectory of length one: it is close to a straight line, and its differences are too. -/
structure Str (X : E → Dir E → E) (κ : ℝ) : Prop where
  meas : Measurable fun p : E × Dir E => X p.1 p.2
  pos : ∀ (x : E) (u : Dir E), ‖x‖ ≤ 4 → ‖X x u - x - u‖ ≤ κ
  dif : ∀ (x x' : E) (u u' : Dir E), ‖x‖ ≤ 4 → ‖x'‖ ≤ 4 → ‖X x u - X x' u' - (x - x') - ((u : E) - u')‖ ≤ κ * (‖x - x'‖ + ‖(u : E) - u'‖)

/-- **Two trajectories dominate a multiple of the uniform law on a ball**, uniformly over all almost straight trajectories. The two maps may differ. -/
theorem two_maps (hD : 2 ≤ Module.finrank ℝ E) : ∃ κ r : ℝ, 0 < κ ∧ κ ≤ 1 / 8 ∧ 0 < r ∧ r ≤ 1 ∧ ∃ ν : Measure E, ν univ ≠ 0 ∧ ν univ ≠ ⊤ ∧
    ∀ X X' : E → Dir E → E, Str X κ → Str X' κ → ∀ x, ‖x‖ ≤ r → ∀ A, MeasurableSet A →
      ν A ≤ ∫⁻ u, ∫⁻ u', A.indicator 1 (X' (X x u) u') ∂unif E ∂unif E := by
  obtain ⟨a, b, h⟩ := exists_two hD
  let e : Dir E := ⟨a, by simp [h.ha]⟩
  let nb : Dir E := ⟨-b, by simp [h.hb]⟩
  obtain ⟨δ, δ0, δ1, m, m0, mt, cov⟩ := ChainStep.cover (E := E)
  obtain ⟨η, Λ, η0, η1, Λ0, near⟩ := near_id h (show 0 < δ / 4 by positivity)
  obtain ⟨cg, cg0, gm⟩ := ChainStep.gauss_minor (E := E) (show 0 < 2 / η by positivity) (2 / η) 2
  obtain ⟨p, p0, cap⟩ := BiasShoot.cap (E := E) (show 0 < η / 16 by positivity)
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = min (min (1 / 8) (η / 32)) (δ / (4 * (4 * Λ + 1))) := ⟨_, rfl⟩
  have κ0 : 0 < κ := by rw [hκ]; positivity
  have k1 : κ ≤ 1 / 8 := by rw [hκ]; exact (min_le_left _ _).trans (min_le_left _ _)
  have k2 : κ ≤ η / 32 := by rw [hκ]; exact (min_le_left _ _).trans (min_le_right _ _)
  have k3 : κ * (4 * Λ) ≤ δ / 4 := by
    have : κ ≤ δ / (4 * (4 * Λ + 1)) := by rw [hκ]; exact min_le_right _ _
    calc κ * (4 * Λ) ≤ δ / (4 * (4 * Λ + 1)) * (4 * Λ + 1) := by gcongr; linarith
      _ = δ / 4 := by field_simp
  let sh : E → E := fun v => a + b + (η / 4) • v
  have msh : Measurable sh := by fun_prop
  let ν₀ : Measure E := (volume.restrict (Metric.closedBall (0 : E) 1)).map sh
  have ν0u : ν₀ univ = volume (Metric.closedBall (0 : E) 1) := by
    rw [Measure.map_apply msh MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ]
  have v0 : volume (Metric.closedBall (0 : E) 1) ≠ 0 := (Metric.measure_closedBall_pos volume 0 one_pos).ne'
  have vt : volume (Metric.closedBall (0 : E) 1) ≠ ⊤ := measure_closedBall_lt_top.ne
  obtain ⟨c, c0, ct, hc⟩ : ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ c ≤ ENNReal.ofReal p * (cg * m⁻¹) := by
    have : 0 < ENNReal.ofReal p * (cg * m⁻¹) :=
      pos_iff_ne_zero.mpr (mul_ne_zero (by simpa using p0) (mul_ne_zero cg0 (ENNReal.inv_ne_zero.mpr mt)))
    obtain ⟨c, hc0, hc⟩ := exists_between this
    exact ⟨c, hc0.ne', hc.ne_top, hc.le⟩
  refine ⟨κ, η / 16, κ0, k1, by positivity, by linarith, c • ν₀, ?_, ?_, fun X X' hX hX' x hx A hA => ?_⟩
  · rw [Measure.smul_apply, smul_eq_mul, ν0u]; exact mul_ne_zero c0 v0
  · rw [Measure.smul_apply, smul_eq_mul, ν0u]; exact ENNReal.mul_ne_top ct vt
  let F : E → Dir E → E := fun ξ w => X' (X x (dir e ξ)) (Qd h ‖ξ‖ w)
  have mX2 : Measurable fun q : Dir E × Dir E => X' (X x q.1) q.2 :=
    hX'.meas.comp ((hX.meas.comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd)
  have mF : Measurable fun q : E × Dir E => F q.1 q.2 :=
    mX2.comp (((dir_meas e).comp measurable_fst).prodMk ((meas_Qd h).comp ((measurable_norm.comp measurable_fst).prodMk measurable_snd)))
  have mI : Measurable (A.indicator (1 : E → ℝ≥0∞)) := measurable_one.indicator hA
  rw [rep e h (G := fun q => A.indicator 1 (X' (X x q.1) q.2)) (mI.comp mX2)]
  have sw : ∫⁻ ξ, ∫⁻ w, A.indicator (1 : E → ℝ≥0∞) (F ξ w) ∂unif E ∂stdGaussian E = ∫⁻ w, ∫⁻ ξ, A.indicator (1 : E → ℝ≥0∞) (F ξ w) ∂stdGaussian E ∂unif E :=
    lintegral_lintegral_swap (f := fun ξ w => A.indicator (1 : E → ℝ≥0∞) (F ξ w)) (mI.comp mF).aemeasurable
  refine le_of_le_of_eq ?_ sw.symm
  have mcap : MeasurableSet {w : Dir E | ‖(w : E) - nb‖ ≤ η / 16} := measurableSet_le (by fun_prop) measurable_const
  -- the bound for one direction `w`
  have key : ∀ w : Dir E, ‖(w : E) - nb‖ ≤ η / 16 → cg * m⁻¹ * ν₀ A ≤ ∫⁻ ξ, A.indicator 1 (F ξ w) ∂stdGaussian E := fun w hw => by
    have hw' : ‖(w : E) + b‖ ≤ η / 16 := by
      have : (w : E) - nb = w + b := by change (w : E) - (-b) = _; abel
      rwa [this] at hw
    have xb : ‖x‖ ≤ 4 := by linarith
    have yb : ∀ u, ‖X x u‖ ≤ 4 := fun u => by
      have := hX.pos x u xb
      have n : ‖X x u‖ ≤ ‖X x u - x - u‖ + ‖x‖ + ‖(u : E)‖ := by
        calc ‖X x u‖ = ‖(X x u - x - u) + x + u‖ := by congr 1; abel
          _ ≤ _ := norm_add₃_le
      rw [norm_dir] at n; linarith
    have ne : ∀ ξ : E, ‖ξ - a‖ ≤ η → ξ ≠ 0 := fun ξ hξ h0 => by
      rw [h0, zero_sub, norm_neg, h.ha] at hξ; linarith
    have eP1 : ∀ ξ : E, ‖ξ - a‖ ≤ η → (dir e ξ : E) = P1 (ξ, (w : E)) := fun ξ hξ => dir_of e (ne ξ hξ)
    have eP2 : ∀ ξ : E, (Qd h ‖ξ‖ w : E) = P2 a b (ξ, (w : E)) := fun ξ => rfl
    -- differences
    have dF : ∀ ξ ξ' : E, ‖ξ - a‖ ≤ η → ‖ξ' - a‖ ≤ η → ‖F ξ w - F ξ' w - (ξ - ξ')‖ ≤ δ / 2 * ‖ξ - ξ'‖ := fun ξ ξ' h1 h2 => by
      obtain ⟨n1, n2, n3⟩ := near ξ ξ' w h1 h2 (hw'.trans (by linarith))
      rw [← eP1 ξ h1, ← eP1 ξ' h2] at n1 n2
      rw [← eP2 ξ, ← eP2 ξ'] at n1 n3
      have d1 := hX.dif x x (dir e ξ) (dir e ξ') xb xb
      rw [sub_self, sub_zero, norm_zero, zero_add] at d1
      have d2 := hX'.dif (X x (dir e ξ)) (X x (dir e ξ')) (Qd h ‖ξ‖ w) (Qd h ‖ξ'‖ w) (yb _) (yb _)
      have d3 : ‖X x (dir e ξ) - X x (dir e ξ')‖ ≤ 2 * ‖(dir e ξ : E) - dir e ξ'‖ := by
        have := norm_le_norm_add_norm_sub ((dir e ξ : E) - dir e ξ') (X x (dir e ξ) - X x (dir e ξ'))
        have q : κ * ‖(dir e ξ : E) - dir e ξ'‖ ≤ 1 * ‖(dir e ξ : E) - dir e ξ'‖ := by gcongr; linarith
        rw [norm_sub_rev ((dir e ξ : E) - dir e ξ')] at this
        linarith
      have split : F ξ w - F ξ' w - (ξ - ξ') =
          (F ξ w - F ξ' w - (X x (dir e ξ) - X x (dir e ξ')) - ((Qd h ‖ξ‖ w : E) - Qd h ‖ξ'‖ w)) +
          (X x (dir e ξ) - X x (dir e ξ') - ((dir e ξ : E) - dir e ξ')) +
          ((dir e ξ : E) - dir e ξ' + ((Qd h ‖ξ‖ w : E) - Qd h ‖ξ'‖ w) - (ξ - ξ')) := by abel
      rw [split]
      refine norm_add₃_le.trans ?_
      have g1 : κ * (‖X x (dir e ξ) - X x (dir e ξ')‖ + ‖(Qd h ‖ξ‖ w : E) - Qd h ‖ξ'‖ w‖) ≤ κ * (2 * (Λ * ‖ξ - ξ'‖) + Λ * ‖ξ - ξ'‖) := by
        gcongr
        exact d3.trans (by linarith)
      have g2 : κ * ‖(dir e ξ : E) - dir e ξ'‖ ≤ κ * (Λ * ‖ξ - ξ'‖) := by gcongr
      have g3 : κ * (4 * Λ) * ‖ξ - ξ'‖ ≤ δ / 4 * ‖ξ - ξ'‖ := by gcongr
      calc _ ≤ κ * (2 * (Λ * ‖ξ - ξ'‖) + Λ * ‖ξ - ξ'‖) + κ * (Λ * ‖ξ - ξ'‖) + δ / 4 * ‖ξ - ξ'‖ := add_le_add (add_le_add (d2.trans g1) (d1.trans g2)) n1
        _ = κ * (4 * Λ) * ‖ξ - ξ'‖ + δ / 4 * ‖ξ - ξ'‖ := by ring
        _ ≤ δ / 4 * ‖ξ - ξ'‖ + δ / 4 * ‖ξ - ξ'‖ := by linarith
        _ = _ := by ring
    -- the value at the base point
    have F0 : ‖F a w - (a + b)‖ ≤ η / 4 := by
      have q0 : (dir e a : E) = a := by rw [dir_of e (ne a (by simp [η0.le])), h.ha]; simp
      have q1 : ‖(Qd h ‖a‖ w : E) - b‖ ≤ η / 16 := by
        have : (Qd h ‖a‖ w : E) - b = Qr a b 1 w - Qr a b 1 (-b) := by rw [Qr_one h, h.ha]; rfl
        rw [this, Qd_dist h, sub_neg_eq_add]; exact hw'
      have p1 := hX.pos x (dir e a) xb
      have p2 := hX'.pos (X x (dir e a)) (Qd h ‖a‖ w) (yb _)
      rw [q0] at p1
      have split : F a w - (a + b) = (F a w - X x (dir e a) - (Qd h ‖a‖ w : E)) + (X x (dir e a) - x - a) + (((Qd h ‖a‖ w : E) - b) + x) := by abel
      rw [split]
      refine norm_add₃_le.trans ?_
      have := norm_add_le ((Qd h ‖a‖ w : E) - b) x
      calc _ ≤ κ + κ + (η / 16 + η / 16) := add_le_add (add_le_add p2 p1) (by linarith)
        _ ≤ _ := by linarith
    -- the rescaled map
    let G : E → E := fun y => (4 / η) • (F (a + (η / 2) • y) w - (a + b))
    have ball : ∀ y ∈ Metric.closedBall (0 : E) 2, ‖a + (η / 2) • y - a‖ ≤ η := fun y hy => by
      rw [mem_closedBall_zero_iff] at hy
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]; nlinarith
    have cG := cov G 2 (by norm_num) (fun y hy y' hy' => by
      have d := dF _ _ (ball y hy) (ball y' hy')
      have e1 : a + (η / 2) • y - (a + (η / 2) • y') = (η / 2) • (y - y') := by module
      rw [e1] at d
      have e2 : G y - G y' - (2:ℝ) • (y - y') = (4 / η) • (F (a + (η / 2) • y) w - F (a + (η / 2) • y') w - (η / 2) • (y - y')) := by
        have : (2:ℝ) • (y - y') = (4 / η) • ((η / 2) • (y - y')) := by rw [smul_smul]; congr 1; field_simp; norm_num
        rw [this]; simp only [G]; module
      rw [e2, norm_smul, Real.norm_of_nonneg (by positivity)]
      calc 4 / η * _ ≤ 4 / η * (δ / 2 * ‖(η / 2) • (y - y')‖) := by gcongr
        _ = δ * ‖y - y'‖ := by rw [norm_smul, Real.norm_of_nonneg (by positivity)]; field_simp; norm_num) (by
      have : G 0 = (4 / η) • (F a w - (a + b)) := by simp only [G, smul_zero, add_zero]
      rw [this, norm_smul, Real.norm_of_nonneg (by positivity)]
      have : 4 / η * ‖F a w - (a + b)‖ ≤ 4 / η * (η / 4) := by gcongr
      have e3 : 4 / η * (η / 4) = 1 := by field_simp
      linarith) (sh ⁻¹' A)
    have eG : ∀ y, G y ∈ sh ⁻¹' A ↔ F (a + (η / 2) • y) w ∈ A := fun y => by
      have : sh (G y) = F (a + (η / 2) • y) w := by
        simp only [sh, G, smul_smul]
        have : η / 4 * (4 / η) = 1 := by field_simp
        rw [this, one_smul]; abel
      rw [mem_preimage, this]
    have mFw : Measurable fun ξ => F ξ w := mF.comp (measurable_id.prodMk measurable_const)
    have mGA : MeasurableSet (G ⁻¹' (sh ⁻¹' A)) := by
      have : G ⁻¹' (sh ⁻¹' A) = (fun y => F (a + (η / 2) • y) w) ⁻¹' A := by ext y; exact eG y
      rw [this]; exact (mFw.comp (by fun_prop)) hA
    have g := gm (-((2 / η) • a)) (by rw [norm_neg, norm_smul, h.ha, mul_one, Real.norm_of_nonneg (by positivity)])
      ((G ⁻¹' (sh ⁻¹' A)).indicator 1) (measurable_one.indicator mGA)
    have e4 : ∀ ξ : E, (G ⁻¹' (sh ⁻¹' A)).indicator (1 : E → ℝ≥0∞) (-((2 / η) • a) + (2 / η) • ξ) = A.indicator 1 (F ξ w) := fun ξ => by
      have : a + (η / 2) • (-((2 / η) • a) + (2 / η) • ξ) = ξ := by
        rw [smul_add, smul_neg, smul_smul, smul_smul]
        have : η / 2 * (2 / η) = 1 := by field_simp
        rw [this]; module
      have k := eG (-((2 / η) • a) + (2 / η) • ξ)
      rw [this] at k
      by_cases hm : F ξ w ∈ A
      · rw [indicator_of_mem hm, indicator_of_mem (show _ ∈ G ⁻¹' _ from k.mpr hm)]; rfl
      · rw [indicator_of_notMem hm, indicator_of_notMem (show _ ∉ G ⁻¹' (sh ⁻¹' A) from fun h' => hm (k.mp h'))]
    simp only [e4] at g
    refine le_trans ?_ g
    have e5 : ν₀ A = volume (sh ⁻¹' A ∩ Metric.closedBall 0 1) := by rw [Measure.map_apply msh hA, Measure.restrict_apply (msh hA)]
    rw [e5, lintegral_indicator_one₀ mGA.nullMeasurableSet, Measure.restrict_apply mGA, mul_assoc]
    refine mul_le_mul' le_rfl ?_
    calc m⁻¹ * volume (sh ⁻¹' A ∩ Metric.closedBall 0 1) ≤ m⁻¹ * (m * volume (G ⁻¹' (sh ⁻¹' A) ∩ Metric.closedBall 0 2)) := mul_le_mul' le_rfl cG
      _ = _ := by rw [← mul_assoc, ENNReal.inv_mul_cancel m0 mt, one_mul]
  calc (c • ν₀) A = c * ν₀ A := by rw [Measure.smul_apply, smul_eq_mul]
    _ ≤ ENNReal.ofReal p * (cg * m⁻¹) * ν₀ A := mul_le_mul' hc le_rfl
    _ ≤ unif E {w : Dir E | ‖(w : E) - nb‖ ≤ η / 16} * (cg * m⁻¹) * ν₀ A := by gcongr; exact cap nb
    _ = ∫⁻ _ in {w : Dir E | ‖(w : E) - nb‖ ≤ η / 16}, cg * m⁻¹ * ν₀ A ∂unif E := by rw [setLIntegral_const]; ring
    _ ≤ ∫⁻ w in {w : Dir E | ‖(w : E) - nb‖ ≤ η / 16}, ∫⁻ ξ, A.indicator 1 (F ξ w) ∂stdGaussian E ∂unif E := setLIntegral_mono' mcap fun w hw => key w hw
    _ ≤ _ := setLIntegral_le_lintegral _ _

/-- The case of one map. -/
theorem two (hD : 2 ≤ Module.finrank ℝ E) : ∃ κ r : ℝ, 0 < κ ∧ κ ≤ 1 / 8 ∧ 0 < r ∧ r ≤ 1 ∧ ∃ ν : Measure E, ν univ ≠ 0 ∧ ν univ ≠ ⊤ ∧
    ∀ X : E → Dir E → E, Str X κ → ∀ x, ‖x‖ ≤ r → ∀ A, MeasurableSet A → ν A ≤ ∫⁻ u, ∫⁻ u', A.indicator 1 (X (X x u) u') ∂unif E ∂unif E := by
  obtain ⟨κ, r, κ0, κ1, r0, r1, ν, ν0, νt, H⟩ := two_maps (E := E) hD
  exact ⟨κ, r, κ0, κ1, r0, r1, ν, ν0, νt, fun X hX => H X X hX hX⟩

end law

end RTS.GapTwo
