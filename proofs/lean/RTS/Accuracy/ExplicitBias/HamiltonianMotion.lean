import RTS.HighDim.MeanField.FreeCoordinateMotion

/-!
# The motion `x' = v, v' = s(x)` (paper: `thm:explicit-bias`)

`fl s t z` is the state at time `t` of the motion that starts from `z = (x, v)`. For a field `s` with a continuous derivative and a
Lipschitz bound it exists for all times (`exists_sol`), it is a group (`fl_add`), it is Lipschitz in the start (`fl_lip`) and it keeps the
energy (`fl_energy`).
-/

open Set Filter Topology Metric Real
open scoped NNReal RealInnerProductSpace

namespace RTS.NearFlow

section general

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A solution of an equation with linear growth is bounded on an interval by a number that does not depend on the solution. -/
theorem apriori {y y' : ℝ → V} {T K C : ℝ} (hT : 0 ≤ T) (K0 : 0 ≤ K) (C0 : 0 ≤ C)
    (hy : ∀ t ∈ Icc (-T) T, HasDerivWithinAt y (y' t) (Icc (-T) T) t) (hb : ∀ t ∈ Icc (-T) T, ‖y' t‖ ≤ K * ‖y t‖ + C) :
    ∀ t ∈ Icc (-T) T, ‖y t‖ ≤ gronwallBound ‖y 0‖ K C T := by
  have main : ∀ (g g' : ℝ → V), (∀ t ∈ Icc 0 T, HasDerivWithinAt g (g' t) (Icc 0 T) t) → (∀ t ∈ Icc 0 T, ‖g' t‖ ≤ K * ‖g t‖ + C) →
      ∀ t ∈ Icc 0 T, ‖g t‖ ≤ gronwallBound ‖g 0‖ K C T := fun g g' hg hb t ht => by
    have h := norm_le_gronwallBound_of_norm_deriv_right_le (f := g) (f' := g') (δ := ‖g 0‖) (K := K) (ε := C) (a := 0) (b := T)
      (fun s hs => (hg s hs).continuousWithinAt) (fun s hs => FlowDiff.right_deriv (hg s ⟨hs.1, hs.2.le⟩) hs) le_rfl
      (fun s hs => hb s ⟨hs.1, hs.2.le⟩) t ht
    exact h.trans (gronwallBound_mono (norm_nonneg _) C0 K0 (by rw [sub_zero]; exact ht.2))
  intro t ht
  rcases le_total 0 t with h | h
  · refine main y y' (fun s hs => ?_) (fun s hs => hb s ⟨by linarith [hs.1], hs.2⟩) t ⟨h, ht.2⟩
    exact (hy s ⟨by linarith [hs.1], hs.2⟩).mono (Icc_subset_Icc (by linarith) le_rfl)
  · have k := main (fun s => y (-s)) (fun s => -y' (-s)) (fun s hs => ?_) (fun s hs => ?_) (-t) ⟨by linarith, by linarith [ht.1]⟩
    · simpa using k
    · have hs' : -s ∈ Icc (-T) T := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      have := (hy (-s) hs').scomp s ((hasDerivAt_neg s).hasDerivWithinAt (s := Icc 0 T)) fun r hr =>
        ⟨by linarith [hr.2], by linarith [hr.1]⟩
      simpa [Function.comp_def] using this
    · rw [norm_neg]; exact hb (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩

/-- **Global solutions** for a continuously differentiable field with linear growth. -/
theorem global [FiniteDimensional ℝ V] {G : V → V} (cG : ContDiff ℝ 1 G) {K C : ℝ} (K0 : 0 ≤ K) (C0 : 0 ≤ C)
    (hG : ∀ z, ‖G z‖ ≤ K * ‖z‖ + C) (z : V) : ∃ y : ℝ → V, y 0 = z ∧ ∀ t, HasDerivAt y (G (y t)) t := by
  refine FlowDiff.glue (MeanFree.lip_ball cG) fun T hT => ?_
  have g0 : 0 ≤ gronwallBound ‖z‖ K C T := by
    have := gronwallBound_mono (norm_nonneg z) C0 K0 hT.le
    rw [gronwallBound_x0] at this
    exact (norm_nonneg z).trans this
  obtain ⟨χ, h1, h01, -, K', M, hK, hM⟩ := FlowDiff.cutoff cG (r := gronwallBound ‖z‖ K C T + 1) (by positivity)
  obtain ⟨y, y0, hy⟩ := FlowDiff.exists_bounded hK hM z (t₀ := -T) (t₁ := T) (by linarith) hT.le
  have b := apriori hT.le K0 C0 hy fun t _ => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (h01 (y t)).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (h01 (y t)).2).trans (hG _)
  refine ⟨y, y0, fun t ht => ?_⟩
  have ht' := Ioo_subset_Icc_self ht
  have k := (hy t ht').hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  rwa [h1 (y t) (by have := b t ht'; rw [y0] at this; linarith), one_smul] at k

end general

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The field `(x, v) ↦ (v, s x)`. -/
def ham (s : E → E) (z : E × E) : E × E := (z.2, s z.1)

open Classical in
/-- The motion `x' = v, v' = s(x)`. -/
noncomputable def fl (s : E → E) (t : ℝ) (z : E × E) : E × E :=
  if h : ∃ y : ℝ → E × E, y 0 = z ∧ ∀ t, HasDerivAt y (ham s (y t)) t then h.choose t else z

/-- The conditions on the field: a continuous derivative and a Lipschitz bound. -/
structure Fld (s : E → E) (M : ℝ) : Prop where
  C1 : ContDiff ℝ 1 s
  M0 : 0 ≤ M
  lip : ∀ x y, ‖s x - s y‖ ≤ M * ‖x - y‖

variable {s : E → E} {M : ℝ}

theorem ham_lip (H : Fld s M) (z w : E × E) : ‖ham s z - ham s w‖ ≤ (1 + M) * ‖z - w‖ := by
  have a1 : ‖(z - w).1‖ ≤ ‖z - w‖ := norm_fst_le _
  have a2 : ‖(z - w).2‖ ≤ ‖z - w‖ := norm_snd_le _
  have n0 := norm_nonneg (z - w)
  have M0 := H.M0
  refine max_le ?_ ?_
  · change ‖(z - w).2‖ ≤ _; nlinarith
  · change ‖s z.1 - s w.1‖ ≤ _
    refine (H.lip _ _).trans ?_
    change M * ‖(z - w).1‖ ≤ _
    nlinarith [mul_le_mul_of_nonneg_left a1 M0]

variable [FiniteDimensional ℝ E]

theorem exists_sol (H : Fld s M) (z : E × E) : ∃ y : ℝ → E × E, y 0 = z ∧ ∀ t, HasDerivAt y (ham s (y t)) t := by
  have c : ContDiff ℝ 1 (ham s) := contDiff_snd.prodMk (H.C1.comp contDiff_fst)
  refine global c (K := 1 + M) (C := ‖ham s 0‖) (by linarith [H.M0]) (norm_nonneg _) (fun w => ?_) z
  have := ham_lip H w 0
  rw [sub_zero] at this
  have k := norm_sub_norm_le (ham s w) (ham s 0)
  linarith

theorem fl_spec (H : Fld s M) (z : E × E) : fl s 0 z = z ∧ ∀ t, HasDerivAt (fun t => fl s t z) (ham s (fl s t z)) t := by
  have h := exists_sol H z
  have e : (fun t => fl s t z) = h.choose := by funext t; simp only [fl, dif_pos h]
  have e0 : fl s 0 z = h.choose 0 := congrFun e 0
  refine ⟨e0.trans h.choose_spec.1, fun t => ?_⟩
  have := h.choose_spec.2 t
  rwa [← e] at this

theorem fl_zero (H : Fld s M) (z : E × E) : fl s 0 z = z := (fl_spec H z).1

theorem fl_pos (H : Fld s M) (z : E × E) (t : ℝ) : HasDerivAt (fun t => (fl s t z).1) (fl s t z).2 t :=
  ((ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt t ((fl_spec H z).2 t))

theorem fl_vel (H : Fld s M) (z : E × E) (t : ℝ) : HasDerivAt (fun t => (fl s t z).2) (s (fl s t z).1) t :=
  ((ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt t ((fl_spec H z).2 t))

/-- Two solutions separate at most exponentially. -/
theorem sep (H : Fld s M) {y₁ y₂ : ℝ → E × E} (h1 : ∀ t, HasDerivAt y₁ (ham s (y₁ t)) t) (h2 : ∀ t, HasDerivAt y₂ (ham s (y₂ t)) t) (t : ℝ) :
    ‖y₁ t - y₂ t‖ ≤ ‖y₁ 0 - y₂ 0‖ * exp ((1 + M) * |t|) :=
  MeanFree.gron (f := fun t => y₁ t - y₂ t) (f' := fun t => ham s (y₁ t) - ham s (y₂ t)) (K := 1 + M) (T := |t|)
    (fun r _ => (h1 r).fun_sub (h2 r)) (fun _ _ => ham_lip H _ _) le_rfl

theorem fl_lip (H : Fld s M) (t : ℝ) (z w : E × E) : ‖fl s t z - fl s t w‖ ≤ ‖z - w‖ * exp ((1 + M) * |t|) := by
  have := sep H (fl_spec H z).2 (fl_spec H w).2 t
  rwa [fl_zero H, fl_zero H] at this

theorem fl_cont (H : Fld s M) (t : ℝ) : Continuous (fl s t) := by
  refine (LipschitzWith.of_dist_le_mul (K := (exp ((1 + M) * |t|)).toNNReal) fun z w => ?_).continuous
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (exp_pos _).le, mul_comm]
  exact fl_lip H t z w

/-- A solution is the motion from its start. -/
theorem fl_unique (H : Fld s M) {y : ℝ → E × E} (h : ∀ t, HasDerivAt y (ham s (y t)) t) (t : ℝ) : y t = fl s t (y 0) := by
  have := sep H h (fl_spec H (y 0)).2 t
  rw [fl_zero H, sub_self, norm_zero, zero_mul] at this
  exact sub_eq_zero.mp (norm_le_zero_iff.mp this)

/-- The motion is a group. -/
theorem fl_add (H : Fld s M) (r t : ℝ) (z : E × E) : fl s t (fl s r z) = fl s (r + t) z := by
  have h : ∀ t, HasDerivAt (fun t => fl s (r + t) z) (ham s (fl s (r + t) z)) t := fun t =>
    ((fl_spec H z).2 (r + t)).comp_const_add r t
  have := fl_unique H h t
  simp only [add_zero] at this
  exact this.symm

theorem fl_inv (H : Fld s M) (t : ℝ) (z : E × E) : fl s t (fl s (-t) z) = z := by
  rw [fl_add H, neg_add_cancel, fl_zero H]

theorem fl_inv' (H : Fld s M) (t : ℝ) (z : E × E) : fl s (-t) (fl s t z) = z := by
  rw [fl_add H, add_neg_cancel, fl_zero H]

/-- **The energy** `U(x) + |v|²/2` is constant when `s = -∇U`. -/
theorem fl_energy (H : Fld s M) {U : E → ℝ} (hU : ∀ x, HasGradientAt U (-(s x)) x) (t : ℝ) (z : E × E) :
    U (fl s t z).1 + ‖(fl s t z).2‖ ^ 2 / 2 = U z.1 + ‖z.2‖ ^ 2 / 2 := by
  have d : ∀ t, HasDerivAt (fun t => U (fl s t z).1 + ‖(fl s t z).2‖ ^ 2 / 2) 0 t := fun t => by
    have a1 := (hU (fl s t z).1).hasFDerivAt.comp_hasDerivAt t (fl_pos H z t)
    have a2 := ((fl_vel H z t).norm_sq).div_const 2
    refine (a1.add a2).congr_deriv ?_
    simp only [InnerProductSpace.toDual_apply_apply, inner_neg_left]
    rw [real_inner_comm]; ring
  have k := is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) t 0
  simpa only [fl_zero H] using k

end RTS.NearFlow
