import RTS.LargeData.GaussianRates.VelocityBeforeRefresh

/-!
# The mean forcing of the damping (paper: `prop:near-gauss`)

The mean damping at the position `y` differs from the one at the mode by `R(y) = Rb`. The forcing `R(y) v` is of the order of the change of the damping and is
not small compared with the step size. Its correlation with a linear function `g` of the position is much smaller, because the velocity forgets its past
quickly. The proof uses the stationary law with the test function `g(y) e·R(y) Y v`, where `Y = (1 - c A)⁻¹` (`balance`). What is left are products of two small
factors and the drift that a position dependent friction causes (`corr`).
-/

open Finset Real MeasureTheory Measure ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.GsrCorr

open RatePair RateEnergy RateKernel ChainStep RandomStep NoiseLimit DampCov DampLimit RateEss GsrStat GsrDef GsrVel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The inverse of `1 - c A`. -/
theorem inv_ex {A : E →L[ℝ] E} {c a : ℝ} (c0 : 0 ≤ c) (c1 : c < 1) (a0 : 0 < a) (a1 : a ≤ 1) (hA : ∀ e, a * ‖e‖ ^ 2 ≤ ⟪e - A e, e⟫) :
    ∃ Y : E →L[ℝ] E, (∀ x, Y (x - c • A x) = x) ∧ ∀ x, ‖Y x‖ ≤ ‖x‖ / a := by
  obtain ⟨W, hW⟩ : ∃ W : E →ₗ[ℝ] E, W = LinearMap.id - c • (A : E →ₗ[ℝ] E) := ⟨_, rfl⟩
  have eW : ∀ x, W x = x - c • A x := fun x => by rw [hW]; simp
  have low : ∀ x, a * ‖x‖ ≤ ‖W x‖ := fun x => by
    rcases (norm_nonneg x).eq_or_lt with h | h
    · rw [← h, mul_zero]; exact norm_nonneg _
    · have k1 : ⟪W x, x⟫ = (1 - c) * ‖x‖ ^ 2 + c * ⟪x - A x, x⟫ := by
        rw [eW, inner_sub_left, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq]; simp; ring
      have k2 := mul_le_mul_of_nonneg_left (hA x) c0
      have k3 := real_inner_le_norm (W x) x
      have k4 : a * ‖x‖ ^ 2 ≤ ‖W x‖ * ‖x‖ := by
        nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 c1.le) (sub_nonneg.2 a1)) (sq_nonneg ‖x‖)]
      have k5 : (a * ‖x‖) * ‖x‖ ≤ ‖W x‖ * ‖x‖ := by linarith [k4, (by ring : a * ‖x‖ ^ 2 = (a * ‖x‖) * ‖x‖)]
      exact le_of_mul_le_mul_right k5 h
  have inj : Function.Injective W := (injective_iff_map_eq_zero W).mpr fun x hx => by
    have := low x
    rw [hx, norm_zero] at this
    exact norm_le_zero_iff.mp (by nlinarith [norm_nonneg x])
  obtain ⟨G, hG⟩ : ∃ G : E ≃ₗ[ℝ] E, ∀ x, G x = W x := ⟨LinearEquiv.ofInjectiveEndo W inj, fun x => rfl⟩
  refine ⟨LinearMap.toContinuousLinearMap (G.symm : E →ₗ[ℝ] E), fun x => ?_, fun x => ?_⟩
  · change G.symm (x - c • A x) = x
    rw [← eW, ← hG, G.symm_apply_apply]
  · change ‖G.symm x‖ ≤ _
    have := low (G.symm x)
    rw [← hG, G.apply_symm_apply] at this
    rw [le_div_iff₀ a0]; linarith

variable [MeasurableSpace E] [BorelSpace E]
variable {B : Type*} [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
variable {ν : Measure B} [IsProbabilityMeasure ν] {μ : Measure (E × E)} [IsProbabilityMeasure μ]
variable {p : B → ℝ} {A H J V : E →L[ℝ] E} {s : E → E} {n : B → E → E} {K : B → E → E →L[ℝ] E} {m : E} {h c σ q δ L ε θ : ℝ}

/-- The direction `e` of the changed damping, applied to `Y x`. -/
noncomputable def RY (p : B → ℝ) (K : B → E → E →L[ℝ] E) (m : E) (Y : E →L[ℝ] E) (e y x : E) : ℝ := ⟪e, Rb p K m y (Y x)⟫

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace B] [MeasurableSingletonClass B] in
theorem RY_add (Y : E →L[ℝ] E) (e y a b : E) : RY p K m Y e y (a + b) = RY p K m Y e y a + RY p K m Y e y b := by
  simp only [RY, map_add, inner_add_right]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace B] [MeasurableSingletonClass B] in
theorem RY_smul (Y : E →L[ℝ] E) (e y a : E) (t : ℝ) : RY p K m Y e y (t • a) = t * RY p K m Y e y a := by
  simp only [RY, _root_.map_smul, inner_smul_right]

theorem mid_meas : Measurable (mid h : E × E → E) := by unfold mid; fun_prop

theorem ym_meas (N : Near p H s n K m h δ L ε θ) : Measurable (ym s n K h c σ) := mid_meas.comp (Fs_meas N.cs N.cn N.cK)

section bounds

variable (N : Near p H s n K m h δ L ε θ) (p0 : ∀ b, 0 ≤ p b) (p1 : ∑ b, p b = 1) {Y : E →L[ℝ] E} {a : ℝ} (a0 : 0 < a) (nY : ∀ x, ‖Y x‖ ≤ ‖x‖ / a)
include N p0 p1 a0 nY

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace B] [MeasurableSingletonClass B] in
theorem RY_le (e y x : E) : |RY p K m Y e y x| ≤ ‖e‖ * (δ / a) * ‖x‖ := by
  refine (abs_real_inner_le_norm _ _).trans ?_
  have k := (Rb_le N p0 p1 y (Y x)).trans (mul_le_mul_of_nonneg_left (nY x) N.δ0)
  calc ‖e‖ * ‖Rb p K m y (Y x)‖ ≤ ‖e‖ * (δ * (‖x‖ / a)) := mul_le_mul_of_nonneg_left k (norm_nonneg _)
    _ = _ := by ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace B] [MeasurableSingletonClass B] in
theorem RY_lip (e y y' x : E) : |RY p K m Y e y x - RY p K m Y e y' x| ≤ ‖e‖ * (L / a) * (‖x‖ * ‖y - y'‖) := by
  rw [RY, RY, ← inner_sub_right]
  refine (abs_real_inner_le_norm _ _).trans ?_
  have k := (Rb_lip N p0 p1 y y' (Y x)).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (nY x) N.L0) (norm_nonneg _))
  calc _ ≤ ‖e‖ * (L * (‖x‖ / a) * ‖y - y'‖) := mul_le_mul_of_nonneg_left k (norm_nonneg _)
    _ = _ := by ring

omit p0 p1 a0 nY [FiniteDimensional ℝ E] [MeasurableSpace B] [MeasurableSingletonClass B] in
theorem RY_meas [FiniteDimensional ℝ E] (e : E) {Z : Type*} [MeasurableSpace Z] {y x : Z → E} (my : Measurable y) (mx : Measurable x) :
    Measurable fun z => RY p K m Y e (y z) (x z) := by
  have c1 : Continuous fun q : E × E => RY p K m Y e q.1 q.2 := by
    have := Rb_cont N
    unfold RY; fun_prop
  have c2 : Measurable ((fun q : E × E => RY p K m Y e q.1 q.2) ∘ fun z => (y z, x z)) := c1.measurable.comp (my.prodMk mx)
  exact c2

omit [MeasurableSpace B] [MeasurableSingletonClass B] in
/-- The changed damping of a square integrable vector. -/
theorem RY_l2 (e : E) {Z : Type*} [MeasurableSpace Z] {P : Measure Z} {y x : Z → E} (my : Measurable y) (mx : Measurable x)
    (lx : MemLp (fun z => ‖x z‖) 2 P) : MemLp (fun z => RY p K m Y e (y z) (x z)) 2 P ∧
      ∀ t, ∫ z, ‖x z‖ ^ 2 ∂P ≤ t ^ 2 → ∫ z, RY p K m Y e (y z) (x z) ^ 2 ∂P ≤ (‖e‖ * (δ / a) * t) ^ 2 :=
  dom (RY_meas N e my mx) lx fun z => RY_le N p0 p1 a0 nY e _ _

end bounds

variable (N : Near p H s n K m h δ L ε θ) (S : Step p (fun b => K b m) A H J V h c σ q) (f2 : Fin2 m μ)
  (inv : rk (ν.prod (stdGaussian E)) (Fs s n K h c σ) ∘ₘ μ = μ)
include N S f2 inv

omit inv [IsProbabilityMeasure ν] in
/-- The norms that occur. -/
theorem l2_norms : MemLp (fun w : E × E => ‖w.2‖) 2 μ ∧ (∀ u, MemLp (fun w : E × E => ⟪u, mid h w - m⟫) 2 μ) ∧
    MemLp (fun w : E × E => ‖H (mid h w - m)‖) 2 μ := by
  have a : ∀ u, MemLp (fun w : E × E => ⟪u, mid h w - m⟫) 2 μ := fun u => by simp only [lin_mid]; exact f2.2 _
  refine ⟨(nrm (by fun_prop) fun u => ?_).1, a, (nrm (by have := mid_meas (E := E) (h := h); fun_prop) fun u => ?_).1⟩
  · have := f2.2 (0, u)
    have e : (fun w : E × E => ⟪u, w.2⟫) = lin m (0, u) := by funext w; simp [lin]
    rw [e]; exact this
  · have : (fun w : E × E => ⟪u, H (mid h w - m)⟫) = fun w => ⟪H u, mid h w - m⟫ := by funext w; rw [S.sH]
    rw [this]; exact a _

omit inv [IsProbabilityMeasure ν] in
/-- The vectors to which the changed damping is applied. -/
theorem l2_vecs : MemLp (fun w : E × E => ‖A w.2‖) 2 μ ∧ (MemLp (fun w : E × E => ‖Rb p K m (mid h w) w.2‖) 2 μ ∧
      ∀ t, ∫ w, ‖w.2‖ ^ 2 ∂μ ≤ t ^ 2 → ∫ w, ‖Rb p K m (mid h w) w.2‖ ^ 2 ∂μ ≤ (δ * t) ^ 2) ∧
    MemLp (fun w : E × E => ‖s (mid h w)‖) 2 μ ∧
      ∀ t, ∫ w, ‖H (mid h w - m)‖ ^ 2 ∂μ ≤ t ^ 2 → ∫ w, ‖s (mid h w)‖ ^ 2 ∂μ ≤ ((1 + ε) * t) ^ 2 := by
  obtain ⟨lv, -, lH⟩ := l2_norms N S f2
  have mm : Measurable (mid h : E × E → E) := mid_meas
  have cR := Rb_cont N
  have cR2 : Continuous fun w : E × E => Rb p K m (mid h w) w.2 := by unfold mid; fun_prop
  have ms : Measurable fun w : E × E => s (mid h w) := N.cs.measurable.comp mm
  refine ⟨(dom (C := ‖A‖) (by fun_prop) lv fun w => ?_).1, dom cR2.norm.measurable lv fun w => ?_, dom ms.norm lH fun w => ?_⟩
  · rw [abs_of_nonneg (norm_nonneg _)]; exact A.le_opNorm _
  · rw [abs_of_nonneg (norm_nonneg _)]; exact Rb_le N S.p0 S.p1 _ _
  · rw [abs_of_nonneg (norm_nonneg _)]
    have a := N.score (mid h w)
    have b : s (mid h w) = (s (mid h w) + H (mid h w - m)) - H (mid h w - m) := by abel
    rw [b]; refine (norm_sub_le _ _).trans ?_; linarith

/-- **The balance of the test function** `g(y) e·R(y) Y v`. -/
theorem balance (hν : ∀ b, ν.real {b} = p b) {Y : E →L[ℝ] E} {a : ℝ} (a0 : 0 < a) (hY : ∀ x, Y (x - c • A x) = x) (nY : ∀ x, ‖Y x‖ ≤ ‖x‖ / a)
    (u e : E) : ∫ w, ⟪u, mid h w - m⟫ * ⟪e, Rb p K m (mid h w) w.2⟫ ∂μ =
      c * ∫ w, ⟪u, mid h w - m⟫ * RY p K m Y e (mid h w) (Rb p K m (mid h w) w.2) ∂μ +
      c * h * ∫ w, ⟪u, mid h w - m⟫ * RY p K m Y e (mid h w) (s (mid h w)) ∂μ +
      (∫ o, ⟪u, ym s n K h c σ o - mid h o.1⟫ * RY p K m Y e (ym s n K h c σ o) (Fs s n K h c σ o).2 ∂PP μ ν +
      ∫ o, ⟪u, mid h o.1 - m⟫ * (RY p K m Y e (ym s n K h c σ o) (Fs s n K h c σ o).2 - RY p K m Y e (mid h o.1) (Fs s n K h c σ o).2) ∂PP μ ν) := by
  have mF := Fs_meas (h := h) (c := c) (σ := σ) N.cs N.cn N.cK
  have F := mp mF inv
  have mm : Measurable (mid h : E × E → E) := mid_meas
  have my := ym_meas (h := h) (c := c) (σ := σ) N
  have p0 := S.p0
  have p1 := S.p1
  obtain ⟨lv, lg, -⟩ := l2_norms N S f2
  obtain ⟨lA, ⟨lR, -⟩, ls, -⟩ := l2_vecs N S f2
  have cR := Rb_cont N
  have mR : Measurable fun w : E × E => Rb p K m (mid h w) w.2 := by
    have : Continuous fun w : E × E => Rb p K m (mid h w) w.2 := by unfold mid; fun_prop
    exact this.measurable
  have ms : Measurable fun w : E × E => s (mid h w) := N.cs.measurable.comp mm
  have mg : Measurable fun w : E × E => ⟪u, mid h w - m⟫ := by fun_prop
  have lg0 : MemLp (fun o : (E × E) × (B × E) => ⟪u, mid h o.1 - m⟫) 2 (PP μ ν) := (lg u).comp_measurePreserving mp_fst
  have lg1 : MemLp (fun o => ⟪u, ym s n K h c σ o - m⟫) 2 (PP μ ν) := (lg u).comp_measurePreserving F
  have lg2 : MemLp (fun o => ⟪u, ym s n K h c σ o - mid h o.1⟫) 2 (PP μ ν) := by
    have : (fun o => ⟪u, ym s n K h c σ o - mid h o.1⟫) = fun o => ⟪u, ym s n K h c σ o - m⟫ - ⟪u, mid h o.1 - m⟫ := by
      funext o; rw [← inner_sub_right]; congr 1; abel
    rw [this]; exact lg1.sub lg0
  have lv1 : MemLp (fun o => ‖(Fs s n K h c σ o).2‖) 2 (PP μ ν) := lv.comp_measurePreserving F
  have r1 : MemLp (fun o : (E × E) × (B × E) => RY p K m Y e (mid h o.1) (Fs s n K h c σ o).2) 2 (PP μ ν) :=
    (RY_l2 N p0 p1 a0 nY e (mm.comp measurable_fst) mF.snd lv1).1
  have r2 : MemLp (fun o => RY p K m Y e (ym s n K h c σ o) (Fs s n K h c σ o).2) 2 (PP μ ν) := (RY_l2 N p0 p1 a0 nY e my mF.snd lv1).1
  have r3 : MemLp (fun o => RY p K m Y e (ym s n K h c σ o) (Fs s n K h c σ o).2 - RY p K m Y e (mid h o.1) (Fs s n K h c σ o).2) 2 (PP μ ν) :=
    r2.sub r1
  have mu := fun {x : E × E → E} (mx : Measurable x) (lx : MemLp (fun w => ‖x w‖) 2 μ) => mulI (lg u) (RY_l2 N p0 p1 a0 nY e mm mx lx).1
  -- stationarity
  have e1 := ch F (g := fun w => ⟪u, mid h w - m⟫ * RY p K m Y e (mid h w) w.2) (mg.mul (RY_meas N e mm measurable_snd))
  have e2 : ∀ o, ⟪u, mid h (Fs s n K h c σ o) - m⟫ * RY p K m Y e (mid h (Fs s n K h c σ o)) (Fs s n K h c σ o).2 =
      ⟪u, mid h o.1 - m⟫ * RY p K m Y e (mid h o.1) (Fs s n K h c σ o).2 +
      ⟪u, ym s n K h c σ o - mid h o.1⟫ * RY p K m Y e (ym s n K h c σ o) (Fs s n K h c σ o).2 +
      ⟪u, mid h o.1 - m⟫ * (RY p K m Y e (ym s n K h c σ o) (Fs s n K h c σ o).2 - RY p K m Y e (mid h o.1) (Fs s n K h c σ o).2) := fun o => by
    have : ⟪u, ym s n K h c σ o - mid h o.1⟫ = ⟪u, ym s n K h c σ o - m⟫ - ⟪u, mid h o.1 - m⟫ := by
      rw [← inner_sub_right]; congr 1; abel
    rw [this, ym]; ring
  simp only [e2] at e1
  rw [int3 (mulI lg0 r1) (mulI lg2 r2) (mulI lg0 r3)] at e1
  -- the mean over the refresh vector and the batch
  have e3 : ∫ o, ⟪u, mid h o.1 - m⟫ * RY p K m Y e (mid h o.1) (Fs s n K h c σ o).2 ∂PP μ ν =
      ∫ w, ⟪u, mid h w - m⟫ * RY p K m Y e (mid h w) (c • (A w.2 + Rb p K m (mid h w) w.2 + h • s (mid h w))) ∂μ := by
    have pt : ∀ o : (E × E) × (B × E), ⟪u, mid h o.1 - m⟫ * RY p K m Y e (mid h o.1) (Fs s n K h c σ o).2 =
        ⟪u, mid h o.1 - m⟫ * RY p K m Y e (mid h o.1) (c • vk s n K h o.2.1 (mid h o.1) o.1.2) +
        ⟪(⟪u, mid h o.1 - m⟫ * σ) • ContinuousLinearMap.adjoint ((Rb p K m (mid h o.1)).comp Y) e, o.2.2⟫ := fun o => by
      rw [real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left, Fs_eq]
      change _ * RY p K m Y e (mid h o.1) (c • vk s n K h o.2.1 (mid h o.1) o.1.2 + σ • o.2.2) = _
      rw [RY_add, RY_smul _ _ _ o.2.2]
      simp only [RY, ContinuousLinearMap.comp_apply]; ring
    have i := mulI lg0 r1
    simp only [Function.comp_apply, pt] at i
    simp only [pt]
    rw [linA hν (G := fun w b => ⟪u, mid h w - m⟫ * RY p K m Y e (mid h w) (c • vk s n K h b (mid h w) w.2))
      (a := fun w _ => (⟪u, mid h w - m⟫ * σ) • ContinuousLinearMap.adjoint ((Rb p K m (mid h w)).comp Y) e) i]
    refine integral_congr_ae (.of_forall fun w => ?_)
    have k1 : ∑ b, p b • vk s n K h b (mid h w) w.2 = A w.2 + Rb p K m (mid h w) w.2 + h • s (mid h w) := by
      have k2 : ∀ b, p b • vk s n K h b (mid h w) w.2 = p b • K b m w.2 + p b • (K b (mid h w) w.2 - K b m w.2) + p b • (h • s (mid h w)) +
          h • (p b • n b (mid h w)) := fun b => by unfold vk; module
      simp only [k2]
      rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, S.mean, ← Rb_apply, ← sum_smul, p1, one_smul, ← smul_sum, N.mean, smul_zero, add_zero]
    have k3 : RY p K m Y e (mid h w) (∑ b, p b • vk s n K h b (mid h w) w.2) = ∑ b, p b * RY p K m Y e (mid h w) (vk s n K h b (mid h w) w.2) := by
      simp only [RY, _root_.map_sum, inner_sum, _root_.map_smul, inner_smul_right]
    simp only [RY_smul _ _ _ (vk _ _ _ _ _ _ _)]
    change ∑ b, p b * (⟪u, mid h w - m⟫ * (c * RY p K m Y e (mid h w) (vk s n K h b (mid h w) w.2))) = _
    rw [← k1, RY_smul, k3, mul_sum, mul_sum]
    exact sum_congr rfl fun b _ => by ring
  -- the resolvent
  have i1 := mu mR lR
  have i2 := mu ms ls
  have i3 : Integrable (fun w => ⟪u, mid h w - m⟫ * RY p K m Y e (mid h w) (A w.2)) μ := mu (by fun_prop) lA
  have i4 : Integrable (fun w => ⟪u, mid h w - m⟫ * RY p K m Y e (mid h w) w.2) μ := mu measurable_snd lv
  have e4 : ∫ w, ⟪u, mid h w - m⟫ * RY p K m Y e (mid h w) (c • (A w.2 + Rb p K m (mid h w) w.2 + h • s (mid h w))) ∂μ =
      c * ∫ w, ⟪u, mid h w - m⟫ * RY p K m Y e (mid h w) (A w.2) ∂μ +
      c * ∫ w, ⟪u, mid h w - m⟫ * RY p K m Y e (mid h w) (Rb p K m (mid h w) w.2) ∂μ +
      c * h * ∫ w, ⟪u, mid h w - m⟫ * RY p K m Y e (mid h w) (s (mid h w)) ∂μ := by
    have : ∀ w : E × E, ⟪u, mid h w - m⟫ * RY p K m Y e (mid h w) (c • (A w.2 + Rb p K m (mid h w) w.2 + h • s (mid h w))) =
        c * (⟪u, mid h w - m⟫ * RY p K m Y e (mid h w) (A w.2)) + c * (⟪u, mid h w - m⟫ * RY p K m Y e (mid h w) (Rb p K m (mid h w) w.2)) +
          c * h * (⟪u, mid h w - m⟫ * RY p K m Y e (mid h w) (s (mid h w))) := fun w => by
      rw [RY_smul, RY_add, RY_add, RY_smul]; ring
    simp only [this]
    rw [int3 (i3.const_mul _) (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul, integral_const_mul]
  have e5 : ∫ w, ⟪u, mid h w - m⟫ * ⟪e, Rb p K m (mid h w) w.2⟫ ∂μ = ∫ w, ⟪u, mid h w - m⟫ * RY p K m Y e (mid h w) w.2 ∂μ -
      c * ∫ w, ⟪u, mid h w - m⟫ * RY p K m Y e (mid h w) (A w.2) ∂μ := by
    rw [← integral_const_mul, ← integral_sub i4 (i3.const_mul _)]
    refine integral_congr_ae (.of_forall fun w => ?_)
    have : ⟪e, Rb p K m (mid h w) w.2⟫ = RY p K m Y e (mid h w) w.2 - c * RY p K m Y e (mid h w) (A w.2) := by
      conv_lhs => rw [← hY w.2]
      rw [← RY_smul]; simp only [RY, map_sub, inner_sub_right]
    simp only [this]; ring
  rw [e5, ← e1, e3, e4]; ring

/-- **The correlation of a linear function of the position with the forcing by the changed damping.** The first two terms are products of two small factors.
The third one comes from the move of the linear function in one step and the last one from the change of the damping in one step. -/
theorem corr (hν : ∀ b, ν.real {b} = p b) (hc : 1 / 2 ≤ c) (c1 : c < 1) {a : ℝ} (a0 : 0 < a) (a1 : a ≤ 1)
    (hA : ∀ e, a * ‖e‖ ^ 2 ≤ ⟪e - A e, e⟫) (u e : E) {sg su sv sy S4 : ℝ} (g0 : 0 ≤ sg) (u0 : 0 ≤ su) (v0 : 0 ≤ sv) (y0 : 0 ≤ sy) (x0 : 0 ≤ S4)
    (hg : ∫ w, ⟪u, mid h w - m⟫ ^ 2 ∂μ ≤ sg ^ 2) (hu : ∫ w, ⟪u, w.2⟫ ^ 2 ∂μ ≤ su ^ 2) (hv : ∫ w, ‖w.2‖ ^ 2 ∂μ ≤ sv ^ 2)
    (hy : ∫ w, ‖H (mid h w - m)‖ ^ 2 ∂μ ≤ sy ^ 2) (h4 : ∫⁻ w, ENNReal.ofReal (‖w.2‖ ^ 4) ∂μ ≤ ENNReal.ofReal (S4 ^ 2)) :
    |∫ w, ⟪u, mid h w - m⟫ * ⟪e, Rb p K m (mid h w) w.2⟫ ∂μ| ≤
      ‖e‖ / a * (sg * δ * (δ * sv) + h * sg * δ * ((1 + ε) * sy) + 1.6 * h * su * δ * sv + 1.6 * h * sg * L * S4) := by
  have c0 : 0 ≤ c := by linarith
  have h0 := S.h0
  have p0 := S.p0
  have p1 := S.p1
  have δ0 := N.δ0
  have L0 := N.L0
  have ε0 := N.ε0
  obtain ⟨Y, hY, nY⟩ := inv_ex c0 c1 a0 a1 hA
  have mF := Fs_meas (h := h) (c := c) (σ := σ) N.cs N.cn N.cK
  have F := mp mF inv
  have mm : Measurable (mid h : E × E → E) := mid_meas
  have my := ym_meas (h := h) (c := c) (σ := σ) N
  obtain ⟨lv, lg, lH⟩ := l2_norms N S f2
  obtain ⟨-, ⟨lR, bR⟩, ls, bs⟩ := l2_vecs N S f2
  have mR : Measurable fun w : E × E => Rb p K m (mid h w) w.2 := by
    have cR := Rb_cont N
    have : Continuous fun w : E × E => Rb p K m (mid h w) w.2 := by unfold mid; fun_prop
    exact this.measurable
  have ms : Measurable fun w : E × E => s (mid h w) := N.cs.measurable.comp mm
  have n0 := norm_nonneg e
  have da : 0 ≤ δ / a := div_nonneg δ0 a0.le
  have La : 0 ≤ L / a := div_nonneg L0 a0.le
  -- the four integrals
  obtain ⟨q1, b1⟩ := RY_l2 N p0 p1 a0 nY e mm mR lR
  have i1 := csb (lg u) q1 g0 (by positivity) hg (b1 _ (bR _ hv))
  obtain ⟨q2, b2⟩ := RY_l2 N p0 p1 a0 nY e mm ms ls
  have i2 := csb (lg u) q2 g0 (by positivity) hg (b2 _ (bs _ hy))
  have lv1 : MemLp (fun o => ‖(Fs s n K h c σ o).2‖) 2 (PP μ ν) := lv.comp_measurePreserving F
  have hv1 : ∫ o, ‖(Fs s n K h c σ o).2‖ ^ 2 ∂PP μ ν ≤ sv ^ 2 := (ch F (g := fun w => ‖w.2‖ ^ 2) (by fun_prop)).le.trans hv
  obtain ⟨q3, b3⟩ := RY_l2 N p0 p1 a0 nY e my mF.snd lv1
  obtain ⟨l3, k3⟩ := move N f2 inv hν p1 h0.ne' hc u hu
  have i3 := csb l3 q3 (x := 1.6 * h * su) (by positivity) (by positivity) (k3.trans (by nlinarith [sq_nonneg (h * su)])) (b3 _ hv1)
  obtain ⟨l4, k4⟩ := prod_sq N inv hc h4
  have m4 : Measurable fun o => RY p K m Y e (ym s n K h c σ o) (Fs s n K h c σ o).2 - RY p K m Y e (mid h o.1) (Fs s n K h c σ o).2 :=
    (RY_meas N e my mF.snd).sub (RY_meas N e (mm.comp measurable_fst) mF.snd)
  obtain ⟨q4, b4⟩ := dom m4 l4 fun o => RY_lip N p0 p1 a0 nY e (ym s n K h c σ o) (mid h o.1) (Fs s n K h c σ o).2
  have lg0 : MemLp (fun o : (E × E) × (B × E) => ⟪u, mid h o.1 - m⟫) 2 (PP μ ν) := (lg u).comp_measurePreserving mp_fst
  have hg0 : ∫ o : (E × E) × (B × E), ⟪u, mid h o.1 - m⟫ ^ 2 ∂PP μ ν ≤ sg ^ 2 :=
    (ch mp_fst (g := fun w => ⟪u, mid h w - m⟫ ^ 2) (by fun_prop)).le.trans hg
  have i4 := csb lg0 q4 g0 (by positivity) hg0 (b4 (1.6 * h * S4) (k4.trans (by nlinarith [sq_nonneg (h * S4)])))
  rw [balance N S f2 inv hν a0 hY nY u e]
  have ch0 : 0 ≤ c * h := by positivity
  have j1 : |c * ∫ w, ⟪u, mid h w - m⟫ * RY p K m Y e (mid h w) (Rb p K m (mid h w) w.2) ∂μ| ≤ sg * (‖e‖ * (δ / a) * (δ * sv)) := by
    rw [abs_mul, abs_of_nonneg c0]
    calc _ ≤ 1 * (sg * (‖e‖ * (δ / a) * (δ * sv))) := by gcongr
      _ = _ := one_mul _
  have j2 : |c * h * ∫ w, ⟪u, mid h w - m⟫ * RY p K m Y e (mid h w) (s (mid h w)) ∂μ| ≤ h * (sg * (‖e‖ * (δ / a) * ((1 + ε) * sy))) := by
    rw [abs_mul, abs_of_nonneg ch0]
    calc _ ≤ 1 * h * (sg * (‖e‖ * (δ / a) * ((1 + ε) * sy))) := by gcongr
      _ = _ := by ring
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add j1 j2)) ((abs_add_le _ _).trans (add_le_add i3 i4))).trans (le_of_eq ?_))
  ring

end RTS.GsrCorr
