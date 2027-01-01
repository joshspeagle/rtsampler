import RTS.Bias.RadialTargets.CleanBiasGaussian

/-!
# Trajectories whose steps use different schemes (paper: `prop:random-scheme`)

`mw l h w` is the list of the sub-moves of the steps of size `h` with the schemes `l j`, `j ∈ w`. A trajectory of `K` steps,
in which step `k` uses the scheme `ω k`, is one pass through `mw l (S/K) (List.ofFn ω)`. For every
word the trajectory follows the flow up to `O(h)` (`conv_mix`), its energy error `en` grows at most linearly in the start
(`en_crude`), and it is reversible up to the reversal of the word (`mw_rev`, `st_flip`).
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal

namespace RTS.MixtWord

open Sampler Existence FlowMap FlowSteps ShadowThm ShadowDensity BiasKernel BiasMain BiasTame BiasSource BiasRun BiasDrift
    BiasPath BiasEqui BiasRadial
  BiasGauss AvgKick

section word

variable {J : Type*}

/-- The sub-moves of the steps of size `h` with the schemes `l j`, `j ∈ w`. -/
def mw (l : J → List Sub) (h : ℝ) (w : List J) : List Sub := w.flatMap fun j => (l j).map (scale h)

variable {l : J → List Sub} {h : ℝ}

theorem mw_nil : mw l h [] = [] := rfl

theorem mw_cons (j : J) (w : List J) : mw l h (j :: w) = (l j).map (scale h) ++ mw l h w := by simp [mw]

theorem mw_append (w w' : List J) : mw l h (w ++ w') = mw l h w ++ mw l h w' := by simp [mw]

theorem mw_one (j : J) : mw l h [j] = (l j).map (scale h) := by simp [mw]

theorem mw_rev (hl : ∀ j, (l j).reverse = l j) (w : List J) : (mw l h w).reverse = mw l h w.reverse := by
  rw [mw, mw, List.reverse_flatMap]
  congr 1
  funext j
  simp only [Function.comp_apply]
  rw [← List.map_reverse, hl]

theorem ofFn_rev {K : ℕ} (ω : Fin K → J) : List.ofFn (ω ∘ Fin.rev) = (List.ofFn ω).reverse := by
  apply List.ext_getElem <;> simp [Fin.rev]
  intro i h1; congr 1; ext; simp; omega

theorem scale_one (T : List Sub) : T.map (scale 1) = T := by
  induction T with
  | nil => rfl
  | cons m T ih => cases m <;> simp [scale, ih]

theorem darc_append (T T' : List Sub) : darc (T ++ T') = darc T + darc T' := by
  induction T with
  | nil => simp [darc]
  | cons m T ih => cases m <;> simp only [List.cons_append, darc, ih] <;> ring

theorem karc_append (T T' : List Sub) : karc (T ++ T') = karc T + karc T' := by
  induction T with
  | nil => simp [karc]
  | cons m T ih => cases m <;> simp only [List.cons_append, karc, ih] <;> ring

theorem darc_scale (h0 : 0 ≤ h) (T : List Sub) : darc (T.map (scale h)) = h * darc T := by
  induction T with
  | nil => simp [darc]
  | cons m T ih => cases m <;> simp only [List.map_cons, scale, darc, ih, abs_mul, abs_of_nonneg h0] <;> ring

theorem karc_scale (h0 : 0 ≤ h) (T : List Sub) : karc (T.map (scale h)) = h * karc T := by
  induction T with
  | nil => simp [karc]
  | cons m T ih => cases m <;> simp only [List.map_cons, scale, karc, ih, abs_mul, abs_of_nonneg h0] <;> ring

theorem darc_mw (h0 : 0 ≤ h) (hd : ∀ j, darc (l j) = 1) (w : List J) : darc (mw l h w) = w.length * h := by
  induction w with
  | nil => simp [mw_nil, darc]
  | cons j w ih => rw [mw_cons, darc_append, darc_scale h0, hd, ih, List.length_cons]; push_cast; ring

theorem karc_mw (h0 : 0 ≤ h) (hd : ∀ j, karc (l j) = 1) (w : List J) : karc (mw l h w) = w.length * h := by
  induction w with
  | nil => simp [mw_nil, karc]
  | cons j w ih => rw [mw_cons, karc_append, karc_scale h0, hd, ih, List.length_cons]; push_cast; ring

/-- The kicks of a list with nonnegative arcs. -/
theorem karc_pos {T : List Sub} (hT : Pos T) : karc T = ksum T := by
  induction T with
  | nil => rfl
  | cons m T ih => cases m <;> simp only [karc, FlowSteps.ksum] <;> [exact ih hT.2; rw [ih hT.2, abs_of_nonneg hT.1]]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem st_append (F : E → E) (T T' : List Sub) (z : Phase E) : st F (T ++ T') z = st F T' (st F T z) := by
  rw [st, List.map_append, run_append]; rfl

theorem lt_append (F : E → E) (T T' : List Sub) (z : Phase E) : lt F (T ++ T') z = lt F T z + lt F T' (st F T z) := by
  rw [lt, List.map_append, tot_append]; rfl

theorem st_move (F : E → E) (T : List Sub) (z : Phase E) : ‖(st F T z).1 - z.1‖ ≤ darc T := by
  have := st_disp (F := F) T zero_le_one z
  rwa [scale_one, one_mul] at this

theorem st_flip (F : E → E) (T : List Sub) (z : Phase E) : st F T.reverse (Sampler.flip (st F T z)) = Sampler.flip z := by
  have := run_reverse (g := fun _ : Unit => F) (T.map fun m => (m, ())) z
  rw [← List.map_reverse] at this
  exact this

end word

section flow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {F : E → E} {J : Type*} [Fintype J]
    {l : J → List Sub}

/-- The trajectories follow the flow up to `O(h)`, with a constant that does not depend on the word. -/
theorem conv_mix (hF : LocallyLipschitz F) (hd : ∀ j, dsum (l j) = 1) (hk : ∀ j, ksum (l j) = 1) (ha : ∀ j, darc (l j) = 1)
    (R : ℝ) {S : ℝ}
    (hS : 0 ≤ S) : ∃ C, 0 ≤ C ∧ ∀ h, 0 ≤ h → h ≤ 1 → ∀ w : List J, w.length * h ≤ S → ∀ z : Phase E, ‖z.1‖ ≤ R →
      dist (st F (mw l h w) z) (flow F (w.length * h) z) ≤ C * h := by
  choose C C0 hC using fun j => one_step hF (hd j) (hk j) (R + S)
  obtain ⟨Λ, hΛ⟩ := lipschitz_flow hF (R + S) 1
  have CC : 0 ≤ ∑ j, C j := Finset.sum_nonneg fun j _ => C0 j
  refine ⟨S * (∑ j, C j) * exp (Λ * S), by positivity, fun h h0 h1 w hw z hz => ?_⟩
  have key : ∀ w : List J, w.length * h ≤ S → dist (st F (mw l h w) z) (flow F (w.length * h) z) ≤
      w.length * ((∑ j, C j) * h ^ 2) * exp (Λ * (w.length * h)) := by
    intro w
    induction w using List.reverseRecOn with
    | nil => intro _; simp [mw_nil, st, run, flow_zero hF]
    | append_singleton w j ih =>
      intro hw'
      rw [List.length_append, List.length_singleton] at hw' ⊢
      push_cast at hw' ⊢
      have n0 : 0 ≤ (w.length : ℝ) * h := by positivity
      have hw2 : (w.length : ℝ) * h ≤ S := by linarith
      have ih := ih hw2
      have b1 : ‖(st F (mw l h w) z).1‖ ≤ R + S := by
        have h2 := st_move F (mw l h w) z
        rw [darc_mw h0 ha] at h2
        have := norm_sub_norm_le (st F (mw l h w) z).1 z.1
        linarith
      have b2 : ‖(flow F (w.length * h) z).1‖ ≤ R + S := by
        have := norm_flow_le hF (w.length * h) z
        rw [abs_of_nonneg n0] at this
        linarith
      rw [mw_append, mw_one, st_append, show ((w.length : ℝ) + 1) * h = w.length * h + h by ring, flow_add hF]
      refine (dist_triangle _ (flow F h (st F (mw l h w) z)) _).trans ?_
      have t1 := hC j h h0 h1 _ b1
      have t1' : C j * h ^ 2 ≤ (∑ j, C j) * h ^ 2 :=
        mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun j _ => C0 j) (Finset.mem_univ j)) (sq_nonneg h)
      have t2 := hΛ h (by rwa [abs_of_nonneg h0]) _ _ b1 b2
      rw [abs_of_nonneg h0] at t2
      have t3 : exp (Λ * h) * dist (st F (mw l h w) z) (flow F (w.length * h) z) ≤
          w.length * ((∑ j, C j) * h ^ 2) * exp (Λ * (w.length * h + h)) := by
        refine (mul_le_mul_of_nonneg_left ih (exp_pos _).le).trans (le_of_eq ?_)
        rw [mul_add, exp_add]; ring
      have t4 : (∑ j, C j) * h ^ 2 ≤ (∑ j, C j) * h ^ 2 * exp (Λ * (w.length * h + h)) :=
        le_mul_of_one_le_right (by positivity) (one_le_exp (by positivity))
      nlinarith
  refine (key w hw).trans ?_
  calc (w.length : ℝ) * ((∑ j, C j) * h ^ 2) * exp (Λ * (w.length * h))
        = (w.length * h) * ((∑ j, C j) * h) * exp (Λ * (w.length * h)) := by ring
    _ ≤ S * ((∑ j, C j) * h) * exp (Λ * S) := by gcongr
    _ = S * (∑ j, C j) * exp (Λ * S) * h := by ring

end flow

section energy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The energy error of a pass. -/
noncomputable def en (L : E → ℝ) (T : List Sub) (z : Phase E) : ℝ :=
  L (st (fld (scr L)) T z).1 - L z.1 + cod E * lt (fld (scr L)) T z

variable {L : E → ℝ}

theorem en_append (T T' : List Sub) (z : Phase E) : en L (T ++ T') z = en L T z + en L T' (st (fld (scr L)) T z) := by
  simp only [en, st_append, lt_append]; ring

theorem en_nil (z : Phase E) : en L [] z = 0 := by simp [en, st, lt, run, tot]

variable [MeasurableSpace E] [BorelSpace E] {m b M Γ γ : ℝ}

/-- The energy error of a pass grows at most linearly in the start. -/
theorem en_crude (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {S : ℝ} (S0 : 0 ≤ S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : List Sub, darc T ≤ S → karc T ≤ S → ∀ z : Phase E, |en L T z| ≤ C * (1 + ‖z.1‖) := by
  have M0 := h.M0
  have s0 := norm_nonneg (scr L 0)
  have cn := cod_ne hD
  have c0 : (0 : ℝ) < cod E := by positivity
  obtain ⟨A, hA⟩ : ∃ A, A = ‖scr L 0‖ + M * (S + 1) := ⟨_, rfl⟩
  have A0 : 0 ≤ A := by rw [hA]; positivity
  refine ⟨2 * S * A, by positivity, fun T hd hk z => ?_⟩
  have z0 := norm_nonneg z.1
  have bs : ∀ y : E, ‖y - z.1‖ ≤ S → ‖scr L y‖ ≤ A * (1 + ‖z.1‖) := fun y hy => by
    refine (h.growth y).trans ?_
    have hy' : ‖y‖ ≤ ‖z.1‖ + S := by have := norm_le_norm_add_norm_sub' y z.1; linarith
    have := mul_le_mul_of_nonneg_left hy' M0.le
    rw [hA]
    have p1 : 0 ≤ ‖scr L 0‖ * ‖z.1‖ := by positivity
    have p2 : 0 ≤ M * S * ‖z.1‖ := by positivity
    nlinarith
  have disp : ‖(st (fld (scr L)) T z).1 - z.1‖ ≤ S := (st_move _ T z).trans hd
  have e1 : |L (st (fld (scr L)) T z).1 - L z.1| ≤ A * (1 + ‖z.1‖) * S := by
    have hc := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := L)
        (f' := fun x => InnerProductSpace.toDual ℝ E (-(scr L x)))
      (s := Metric.closedBall z.1 S) (C := A * (1 + ‖z.1‖)) (fun y _ => (h.score.grad y).hasFDerivAt.hasFDerivWithinAt)
      (fun y hy => by
        rw [LinearIsometryEquiv.norm_map, norm_neg]
        exact bs y (by rwa [Metric.mem_closedBall, dist_eq_norm] at hy))
      (convex_closedBall _ _) (Metric.mem_closedBall_self S0) (by rw [Metric.mem_closedBall, dist_eq_norm]; exact disp)
    exact hc.trans (mul_le_mul_of_nonneg_left disp (by positivity))
  have e2 : |lt (fld (scr L)) T z| ≤ S * ((cod E : ℝ)⁻¹ * (A * (1 + ‖z.1‖))) := by
    have := lt_crude (F := fld (scr L)) (B := (cod E : ℝ)⁻¹ * (A * (1 + ‖z.1‖))) (by positivity) zero_le_one T z fun y hy => by
      rw [fld, norm_smul, norm_inv, Real.norm_of_nonneg c0.le]
      exact mul_le_mul_of_nonneg_left (bs y (by linarith)) (by positivity)
    rw [scale_one, one_mul] at this
    exact this.trans (mul_le_mul_of_nonneg_right hk (by positivity))
  unfold en
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos c0]
  have e3 := mul_le_mul_of_nonneg_left e2 c0.le
  have e4 : (cod E : ℝ) * (S * ((cod E : ℝ)⁻¹ * (A * (1 + ‖z.1‖)))) = S * (A * (1 + ‖z.1‖)) := by field_simp
  rw [e4] at e3
  refine (add_le_add e1 e3).trans (le_of_eq (by ring))

theorem meas_word (h : Tame L m b M Γ γ) (T : List Sub) : Measurable (st (fld (scr L)) T) ∧ Measurable (en L T) := by
  have mg : Measurable fun p : E × Unit => (fun _ : Unit => fld (scr L)) p.2 p.1 :=
      (fld_lip h).continuous.measurable.comp measurable_fst
  obtain ⟨a, b⟩ := measurable_run' (g := fun _ : Unit => fld (scr L)) mg (T.map fun m => (m, ()))
  have mL : Measurable L := h.smooth.continuous.measurable
  exact ⟨a, ((mL.comp (measurable_fst.comp a)).sub (mL.comp measurable_fst)).add (b.const_mul _)⟩

end energy

end RTS.MixtWord
