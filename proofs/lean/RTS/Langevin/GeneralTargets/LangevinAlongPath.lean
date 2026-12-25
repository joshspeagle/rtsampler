import RTS.Langevin.GeneralTargets.RayTracerFollowsReference
/-!
# The Langevin equation along a continuous path (paper: `thm:langevin-general`)

The noise of the Langevin equation `x' = v`, `v' = s(x) - γ v + c w'` is additive, so the equation makes sense for every continuous path `w` as a
pair of integral equations (`Sol`). For a Lipschitz score the Picard iteration (`pic`) converges on every bounded interval. The limit solves
the equation for all times. It is a measurable function of the start and the path, because every iterate is one (`exists_sol`). Two
solutions with the same start agree (`sol_unique`).
-/
open MeasureTheory Measure Real ProbabilityTheory Filter Topology Set
open scoped RealInnerProductSpace ENNReal NNReal Nat

namespace RTS.GelOde

section picard
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : V → V} {g : ℝ → V} {K : ℝ≥0}

/-- The Picard iteration for `y' = F y + g t`, `y 0 = z`. -/
noncomputable def pic (F : V → V) (g : ℝ → V) (z : V) : ℕ → ℝ → V
  | 0, _ => z
  | m + 1, t => z + ∫ r in (0 : ℝ)..t, (F (pic F g z m r) + g r)

theorem pic_cont (hF : LipschitzWith K F) (cg : Continuous g) (z : V) (m : ℕ) : Continuous (pic F g z m) := by
  induction m with
  | zero => exact continuous_const
  | succ m ih =>
    have c : Continuous fun r => F (pic F g z m r) + g r := (hF.continuous.comp ih).add cg
    exact continuous_const.add (intervalIntegral.continuous_primitive (fun a b => c.intervalIntegrable a b) 0)

/-- **The iterates converge faster than a geometric series.** -/
theorem pic_step (hF : LipschitzWith K F) (cg : Continuous g) (z : V) {T : ℝ} (m : ℕ) {t : ℝ} (t0 : 0 ≤ t) (tT : t ≤ T) :
    ‖pic F g z (m + 1) t - pic F g z m t‖ ≤ (∫ r in (0 : ℝ)..T, ‖F z + g r‖) * ((K * t) ^ m / m !) := by
  have ca : Continuous fun r => ‖F z + g r‖ := (continuous_const.add cg).norm
  induction m generalizing t with
  | zero =>
    have e : pic F g z 1 t - pic F g z 0 t = ∫ r in (0 : ℝ)..t, (F z + g r) := by simp [pic]
    rw [zero_add, e, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
    exact (intervalIntegral.norm_integral_le_integral_norm t0).trans (intervalIntegral.integral_mono_interval le_rfl t0 tT
      (.of_forall fun r => norm_nonneg _) (ca.intervalIntegrable _ _))
  | succ m ih =>
    have c : ∀ m, Continuous fun r => F (pic F g z m r) + g r := fun m => (hF.continuous.comp (pic_cont hF cg z m)).add cg
    have e : pic F g z (m + 1 + 1) t - pic F g z (m + 1) t = ∫ r in (0 : ℝ)..t, (F (pic F g z (m + 1) r) - F (pic F g z m r)) := by
      change (z + ∫ r in (0 : ℝ)..t, (F (pic F g z (m + 1) r) + g r)) - (z + ∫ r in (0 : ℝ)..t, (F (pic F g z m r) + g r)) = _
      rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub ((c _).intervalIntegrable _ _) ((c _).intervalIntegrable _ _)]
      exact intervalIntegral.integral_congr fun r _ => by abel
    rw [e]
    have b : ∀ r ∈ Set.Ioc 0 t, ‖F (pic F g z (m + 1) r) - F (pic F g z m r)‖ ≤
        K * ((∫ r in (0 : ℝ)..T, ‖F z + g r‖) * ((K * r) ^ m / m !)) := fun r hr => by
      have h1 := hF.dist_le_mul (pic F g z (m + 1) r) (pic F g z m r)
      rw [dist_eq_norm, dist_eq_norm] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (ih hr.1.le (hr.2.trans tT)) K.2)
    refine (intervalIntegral.norm_integral_le_of_norm_le t0 (.of_forall b) (Continuous.intervalIntegrable (by fun_prop) _ _)).trans (le_of_eq ?_)
    have e2 : ∀ r : ℝ, K * ((∫ r in (0 : ℝ)..T, ‖F z + g r‖) * ((K * r) ^ m / m !)) =
        (K * (∫ r in (0 : ℝ)..T, ‖F z + g r‖) * K ^ m / m !) * r ^ m := fun r => by rw [mul_pow]; ring
    simp only [e2]
    rw [intervalIntegral.integral_const_mul, integral_pow, Nat.factorial_succ]
    push_cast
    have f0 : (m ! : ℝ) ≠ 0 := by positivity
    field_simp
    ring

variable [CompleteSpace V]

/-- The limit of the iteration. -/
noncomputable def lim (F : V → V) (g : ℝ → V) (z : V) (t : ℝ) : V := z + ∑' m, (pic F g z (m + 1) t - pic F g z m t)

theorem pic_unif (hF : LipschitzWith K F) (cg : Continuous g) (z : V) (T : ℝ) :
    TendstoUniformlyOn (fun m t => pic F g z m t) (lim F g z) atTop (Icc 0 T) := by
  by_cases hT : 0 ≤ T
  swap
  · rw [Icc_eq_empty hT]; exact tendstoUniformlyOn_empty
  have su : Summable fun m : ℕ => (∫ r in (0 : ℝ)..T, ‖F z + g r‖) * ((K * T) ^ m / m !) := (Real.summable_pow_div_factorial _).mul_left _
  have A0 : 0 ≤ ∫ r in (0 : ℝ)..T, ‖F z + g r‖ := intervalIntegral.integral_nonneg hT fun _ _ => norm_nonneg _
  have h := tendstoUniformlyOn_tsum_nat (f := fun m t => pic F g z (m + 1) t - pic F g z m t) (s := Icc 0 T) su fun m t ht => by
    refine (pic_step hF cg z m ht.1 ht.2).trans (mul_le_mul_of_nonneg_left ?_ A0)
    have := ht.1; have := ht.2; have := K.2
    gcongr
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε ε0
  filter_upwards [h ε ε0] with m hm t ht
  have := hm t ht
  rw [Finset.sum_range_sub (fun m => pic F g z m t) m] at this
  rw [dist_eq_norm] at this ⊢
  convert this using 2
  simp only [lim, pic]; abel

theorem lim_cont (hF : LipschitzWith K F) (cg : Continuous g) (z : V) : ContinuousOn (lim F g z) (Ici 0) := fun t ht => by
  have h := (pic_unif hF cg z (t + 1)).continuousOn (.of_forall fun m => (pic_cont hF cg z m).continuousOn)
  refine (h t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin ?_
  exact mem_nhdsWithin.mpr ⟨Iio (t + 1), isOpen_Iio, by simp, fun r hr => ⟨hr.2, hr.1.le⟩⟩

theorem lim_eq (hF : LipschitzWith K F) (cg : Continuous g) (z : V) {t : ℝ} (t0 : 0 ≤ t) :
    lim F g z t = z + ∫ r in (0 : ℝ)..t, (F (lim F g z r) + g r) := by
  have u := pic_unif hF cg z t
  have p1 : Tendsto (fun m => pic F g z (m + 1) t) atTop (𝓝 (lim F g z t)) :=
    (u.tendsto_at ⟨t0, le_rfl⟩).comp (tendsto_add_atTop_nat 1)
  refine tendsto_nhds_unique p1 (Metric.tendsto_atTop.mpr fun ε ε0 => ?_)
  have K0 := K.2
  obtain ⟨m, hm⟩ := eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp u) (ε / (K * t + 1)) (by positivity))
  refine ⟨m, fun m' h' => ?_⟩
  have cl : ContinuousOn (fun r => F (lim F g z r) + g r) (Set.uIcc 0 t) := by
    rw [uIcc_of_le t0]
    exact (hF.continuous.comp_continuousOn ((lim_cont hF cg z).mono Icc_subset_Ici_self)).add cg.continuousOn
  have cp : Continuous fun r => F (pic F g z m' r) + g r := (hF.continuous.comp (pic_cont hF cg z m')).add cg
  rw [dist_eq_norm]
  change ‖z + (∫ r in (0 : ℝ)..t, (F (pic F g z m' r) + g r)) - _‖ < ε
  rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub (cp.intervalIntegrable _ _) cl.intervalIntegrable]
  have b : ∀ r ∈ Set.uIoc 0 t, ‖F (pic F g z m' r) + g r - (F (lim F g z r) + g r)‖ ≤ K * (ε / (K * t + 1)) := fun r hr => by
    rw [uIoc_of_le t0] at hr
    have h1 := hF.dist_le_mul (pic F g z m' r) (lim F g z r)
    rw [add_sub_add_right_eq_sub, ← dist_eq_norm]
    exact h1.trans (mul_le_mul_of_nonneg_left (by rw [dist_comm]; exact (hm m' h' r ⟨hr.1.le, hr.2⟩).le) K0)
  refine (intervalIntegral.norm_integral_le_of_norm_le_const b).trans_lt ?_
  rw [sub_zero, abs_of_nonneg t0]
  have p : (0 : ℝ) < K * t + 1 := by positivity
  calc _ = ε * ((K * t) / (K * t + 1)) := by ring
    _ < ε * 1 := by gcongr; rw [div_lt_one p]; linarith
    _ = ε := mul_one ε

omit [CompleteSpace V] in
theorem pic_meas [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] {A : Type*} [MeasurableSpace A] {z : A → V} {G : A → ℝ → V}
    (hF : LipschitzWith K F) (mz : Measurable z) (cG : ∀ a, Continuous (G a)) (mG : ∀ t, Measurable fun a => G a t) (m : ℕ) (t : ℝ) :
    Measurable fun a => pic F (G a) (z a) m t := by
  induction m generalizing t with
  | zero => exact mz
  | succ m ih =>
    have j : Measurable (Function.uncurry fun (r : ℝ) (a : A) => F (pic F (G a) (z a) m r) + G a r) :=
      measurable_uncurry_of_continuous_of_measurable (fun a => (hF.continuous.comp (pic_cont hF (cG a) (z a) m)).add (cG a))
        fun r => (hF.continuous.measurable.comp (ih r)).add (mG r)
    have i : ∀ S : Set ℝ, Measurable fun a => ∫ r in S, (F (pic F (G a) (z a) m r) + G a r) := fun S =>
      (StronglyMeasurable.integral_prod_left' (μ := volume.restrict S) (f := Function.uncurry fun (r : ℝ) (a : A) =>
        F (pic F (G a) (z a) m r) + G a r) j.stronglyMeasurable).measurable
    exact mz.add ((i _).sub (i _))

theorem lim_meas [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] {A : Type*} [MeasurableSpace A] {z : A → V} {G : A → ℝ → V}
    (hF : LipschitzWith K F) (mz : Measurable z) (cG : ∀ a, Continuous (G a)) (mG : ∀ t, Measurable fun a => G a t) {t : ℝ} (t0 : 0 ≤ t) :
    Measurable fun a => lim F (G a) (z a) t :=
  measurable_of_tendsto_metrizable (fun m => pic_meas hF mz cG mG m t)
    (tendsto_pi_nhds.mpr fun a => (pic_unif hF (cG a) (z a) t).tendsto_at ⟨t0, le_rfl⟩)

end picard

section langevin
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {s : E → E} {M γ c : ℝ}

/-- **The Langevin equation** `x' = v`, `v' = s(x) - γ v + c w'` along a path `w`, as a pair of integral equations. -/
structure Sol (s : E → E) (γ c : ℝ) (w x v : ℝ → E) : Prop where
  cx : Continuous x
  cv : Continuous v
  hx : ∀ t, 0 ≤ t → x t = x 0 + ∫ r in (0 : ℝ)..t, v r
  hv : ∀ t, 0 ≤ t → v t = v 0 + (∫ r in (0 : ℝ)..t, (s (x r) - γ • v r)) + c • w t

/-- The vector field for the pair `(x, v - c w)`. -/
def fr (s : E → E) (γ : ℝ) (y : E × E) : E × E := (y.2, s y.1 - γ • y.2)

theorem fr_lip (M0 : 0 ≤ M) (hs : ∀ x y, ‖s x - s y‖ ≤ M * ‖x - y‖) : LipschitzWith (1 + M + |γ|).toNNReal (fr s γ) := by
  refine LipschitzWith.of_dist_le_mul fun y z => ?_
  have g0 := abs_nonneg γ
  rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm]
  have h1 : ‖y.1 - z.1‖ ≤ ‖y - z‖ := norm_fst_le (y - z)
  have h2 : ‖y.2 - z.2‖ ≤ ‖y - z‖ := norm_snd_le (y - z)
  have n := norm_nonneg (y - z)
  refine max_le (h2.trans ?_) ?_
  · nlinarith [mul_nonneg M0 n, mul_nonneg g0 n]
  · have e : (fr s γ y - fr s γ z).2 = (s y.1 - s z.1) - γ • (y.2 - z.2) := by simp only [fr, Prod.snd_sub]; module
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    have a := (hs y.1 z.1).trans (mul_le_mul_of_nonneg_left h1 M0)
    have b := mul_le_mul_of_nonneg_left h2 g0
    nlinarith

variable [CompleteSpace E]

/-- The solution from `z` along the path `w`. -/
noncomputable def lx (s : E → E) (γ c : ℝ) (w : ℝ → E) (z : E × E) (t : ℝ) : E × E :=
  lim (fr s γ) (fun r => (c • w r, -(γ * c) • w r)) z (max t 0) + (0, c • w (max t 0))

theorem lx_sol (M0 : 0 ≤ M) (hs : ∀ x y, ‖s x - s y‖ ≤ M * ‖x - y‖) {w : ℝ → E} (cw : Continuous w) (w0 : w 0 = 0) (z : E × E) :
    Sol s γ c w (fun t => (lx s γ c w z t).1) (fun t => (lx s γ c w z t).2) ∧ lx s γ c w z 0 = z := by
  have hF := fr_lip (γ := γ) M0 hs
  have cg : Continuous fun r => ((c • w r, -(γ * c) • w r) : E × E) := by fun_prop
  have c0 : Continuous fun t : ℝ => lim (fr s γ) (fun r => (c • w r, -(γ * c) • w r)) z (max t 0) :=
    (lim_cont hF cg z).comp_continuous (by fun_prop) fun t => Set.mem_Ici.mpr (le_max_right _ _)
  have cl : Continuous (lx s γ c w z) := c0.add (by fun_prop)
  have z0 : lx s γ c w z 0 = z := by
    have := lim_eq hF cg z le_rfl
    rw [intervalIntegral.integral_same, add_zero] at this
    rw [lx, max_self, this, w0, smul_zero]; simp
  have e : ∀ t, 0 ≤ t → lx s γ c w z t = z + (∫ r in (0 : ℝ)..t, ((lx s γ c w z r).2, s (lx s γ c w z r).1 - γ • (lx s γ c w z r).2)) +
      (0, c • w t) := fun t t0 => by
    rw [lx, max_eq_left t0, lim_eq hF cg z t0]
    congr 2
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le t0] at hr
    simp only [lx, max_eq_left hr.1, fr, Prod.mk_add_mk, Prod.fst_add, Prod.snd_add, add_zero]
    congr 1; module
  have ci : Continuous fun r => ((lx s γ c w z r).2, s (lx s γ c w z r).1 - γ • (lx s γ c w z r).2) := by
    have : Continuous s := (LipschitzWith.of_dist_le_mul (K := M.toNNReal) fun x y => by
      rw [Real.coe_toNNReal _ M0, dist_eq_norm, dist_eq_norm]; exact hs x y).continuous
    fun_prop
  have pi : ∀ t, (∫ r in (0 : ℝ)..t, ((lx s γ c w z r).2, s (lx s γ c w z r).1 - γ • (lx s γ c w z r).2)) =
      (∫ r in (0 : ℝ)..t, (lx s γ c w z r).2, ∫ r in (0 : ℝ)..t, (s (lx s γ c w z r).1 - γ • (lx s γ c w z r).2)) := fun t => by
    have I := ci.intervalIntegrable (μ := volume) 0 t
    refine Prod.ext ?_ ?_
    · exact ((ContinuousLinearMap.fst ℝ E E).intervalIntegral_comp_comm I).symm
    · exact ((ContinuousLinearMap.snd ℝ E E).intervalIntegral_comp_comm I).symm
  refine ⟨⟨by fun_prop, by fun_prop, fun t t0 => ?_, fun t t0 => ?_⟩, z0⟩
  · have := congrArg Prod.fst (e t t0)
    rw [pi] at this
    simpa [z0] using this
  · have := congrArg Prod.snd (e t t0)
    rw [pi] at this
    simpa [z0] using this

/-- A solution as a pair of differentiable functions on the line. -/
theorem Sol.rep {w x v : ℝ → E} (h : Sol s γ c w x v) (cs : Continuous s) : ∃ X Y : ℝ → E, (∀ t, HasDerivAt X (v t) t) ∧
    (∀ t, HasDerivAt Y (s (x t) - γ • v t) t) ∧ ∀ t, 0 ≤ t → X t = x t ∧ Y t = v t - c • w t := by
  have cx := h.cx
  have cv := h.cv
  have cf : Continuous fun t => s (x t) - γ • v t := by fun_prop
  refine ⟨fun t => x 0 + ∫ r in (0 : ℝ)..t, v r, fun t => v 0 + ∫ r in (0 : ℝ)..t, (s (x r) - γ • v r), fun t => ?_, fun t => ?_, fun t t0 => ⟨?_, ?_⟩⟩
  · exact (cv.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add _
  · exact (cf.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add _
  · exact (h.hx t t0).symm
  · rw [h.hv t t0]; abel

/-- **Two solutions with the same start agree.** -/
theorem sol_unique (M0 : 0 ≤ M) (hs : ∀ x y, ‖s x - s y‖ ≤ M * ‖x - y‖) {w x₁ v₁ x₂ v₂ : ℝ → E} (h1 : Sol s γ c w x₁ v₁) (h2 : Sol s γ c w x₂ v₂)
    (hx : x₁ 0 = x₂ 0) (hv : v₁ 0 = v₂ 0) {t : ℝ} (t0 : 0 ≤ t) : x₁ t = x₂ t ∧ v₁ t = v₂ t := by
  have cs : Continuous s := (LipschitzWith.of_dist_le_mul (K := M.toNNReal) fun x y => by
    rw [Real.coe_toNNReal _ M0, dist_eq_norm, dist_eq_norm]; exact hs x y).continuous
  obtain ⟨X₁, Y₁, a1, b1, e1⟩ := h1.rep cs
  obtain ⟨X₂, Y₂, a2, b2, e2⟩ := h2.rep cs
  have d : ∀ t, HasDerivAt (fun t => ((X₁ t - X₂ t, Y₁ t - Y₂ t) : E × E)) (v₁ t - v₂ t, (s (x₁ t) - γ • v₁ t) - (s (x₂ t) - γ • v₂ t)) t :=
    fun t => ((a1 t).sub (a2 t)).prodMk ((b1 t).sub (b2 t))
  have g := norm_le_gronwallBound_of_norm_deriv_right_le (f := fun t => ((X₁ t - X₂ t, Y₁ t - Y₂ t) : E × E)) (δ := 0) (K := 1 + M + |γ|)
    (ε := 0) (a := 0) (b := t) (fun r _ => (d r).continuousAt.continuousWithinAt) (fun r _ => (d r).hasDerivWithinAt) (by
      rw [(e1 0 le_rfl).1, (e2 0 le_rfl).1, (e1 0 le_rfl).2, (e2 0 le_rfl).2, hx, hv]; simp) (fun r hr => by
      have l := (fr_lip (γ := γ) M0 hs).dist_le_mul (x₁ r, v₁ r) (x₂ r, v₂ r)
      rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm] at l
      rw [(e1 r hr.1).1, (e2 r hr.1).1, (e1 r hr.1).2, (e2 r hr.1).2, sub_sub_sub_cancel_right, add_zero]
      exact l) t ⟨t0, le_rfl⟩
  rw [gronwallBound_ε0, zero_mul] at g
  have z := norm_le_zero_iff.mp g
  rw [(e1 t t0).1, (e2 t t0).1, (e1 t t0).2, (e2 t t0).2, sub_sub_sub_cancel_right, Prod.mk_eq_zero] at z
  exact ⟨sub_eq_zero.mp z.1, sub_eq_zero.mp z.2⟩

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- **The Langevin equation has a solution for all times** from every start along every continuous path. If the start and the path depend
measurably on a parameter, then so does the solution at every time. -/
theorem exists_sol (M0 : 0 ≤ M) (hs : ∀ x y, ‖s x - s y‖ ≤ M * ‖x - y‖) {A : Type*} [MeasurableSpace A] {z : A → E × E} {w : A → ℝ → E}
    (mz : Measurable z) (cw : ∀ a, Continuous (w a)) (w0 : ∀ a, w a 0 = 0) (mw : ∀ t, Measurable fun a => w a t) :
    ∃ y : A → ℝ → E × E, (∀ a, Sol s γ c (w a) (fun t => (y a t).1) (fun t => (y a t).2) ∧ y a 0 = z a) ∧
      ∀ t, Measurable fun a => y a t := by
  refine ⟨fun a => lx s γ c (w a) (z a), fun a => lx_sol M0 hs (cw a) (w0 a) (z a), fun t => ?_⟩
  have := cw
  exact (lim_meas (G := fun a r => ((c • w a r, -(γ * c) • w a r) : E × E)) (fr_lip (γ := γ) M0 hs) mz (fun a => by fun_prop)
    (fun t => ((mw t).const_smul c).prodMk ((mw t).const_smul _)) (le_max_right t 0)).add (measurable_const.prodMk ((mw _).const_smul c))

end langevin

end RTS.GelOde
