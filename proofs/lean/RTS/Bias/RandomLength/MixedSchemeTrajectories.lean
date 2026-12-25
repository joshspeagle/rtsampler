import RTS.Bias.RadialTargets.CleanBiasGaussian

/-!
# Trajectories whose steps use different schemes (paper: `prop:random-scheme`)

`mw l h w` is the list of the sub-moves of the steps of size `h` with the schemes `l j`, `j ∈ w`. A trajectory of `K` steps,
in which step `k` uses the scheme `ω k`, is one pass through `mw l (S/K) (List.ofFn ω)`. Its end is `mF` and its energy error
is `mW`. For every word the trajectory follows the flow up to `O(h)` (`conv_mix`), its energy error is `O(h²)` with at most
exponential growth in the start (`en_dom`), and it is reversible up to the reversal of the word. The law of independent
choices does not change under this reversal, which gives `rev_mix`.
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

/-- The energy error of a trajectory is `O(h²)` with at most exponential growth in the start, uniformly in the word. -/
theorem en_dom {J : Type*} [Fintype J] {l : J → List Sub} (hb : ∀ j, StepBound L (l j)) (ha : ∀ j, darc (l j) = 1) {S : ℝ}
    (S0 : 0 ≤ S) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ h, 0 ≤ h → h ≤ 1 → ∀ w : List J, w.length * h ≤ S → ∀ z : Phase E,
      |en L (mw l h w) z| ≤ h ^ 2 * (A * exp (B * ‖z.1‖)) := by
  choose A B A0 B0 hA using hb
  have AA : 0 ≤ ∑ j, A j := Finset.sum_nonneg fun j _ => A0 j
  have BB : 0 ≤ ∑ j, B j := Finset.sum_nonneg fun j _ => B0 j
  refine ⟨S * ((∑ j, A j) * exp ((∑ j, B j) * S)), ∑ j, B j, by positivity, BB, fun h h0 h1 w hw z => ?_⟩
  have key : ∀ (w : List J) (z : Phase E),
      |en L (mw l h w) z| ≤ w.length * (h ^ 3 * ((∑ j, A j) * exp ((∑ j, B j) * (‖z.1‖ + w.length * h)))) := by
    intro w
    induction w with
    | nil => intro z; simp [mw_nil, en_nil]
    | cons j w ih =>
      intro z
      rw [mw_cons, en_append, List.length_cons]
      push_cast
      have n0 : 0 ≤ (w.length : ℝ) * h := by positivity
      have h1' : |en L ((l j).map (scale h)) z| ≤ h ^ 3 * ((∑ j, A j) * exp ((∑ j, B j) * (‖z.1‖ + (w.length + 1) * h))) := by
        refine (hA j h h0 h1 z).trans ?_
        have a1 : A j ≤ ∑ j, A j := Finset.single_le_sum (fun j _ => A0 j) (Finset.mem_univ j)
        have b1 : B j ≤ ∑ j, B j := Finset.single_le_sum (fun j _ => B0 j) (Finset.mem_univ j)
        have b2 : B j * ‖z.1‖ ≤ (∑ j, B j) * (‖z.1‖ + (w.length + 1) * h) :=
          mul_le_mul b1 (by nlinarith) (norm_nonneg _) BB
        gcongr
      have h2' := ih (st (fld (scr L)) ((l j).map (scale h)) z)
      have h3' : ‖(st (fld (scr L)) ((l j).map (scale h)) z).1‖ + w.length * h ≤ ‖z.1‖ + (w.length + 1) * h := by
        have d := st_disp (F := fld (scr L)) (l j) h0 z
        rw [ha, mul_one] at d
        have := norm_sub_norm_le (st (fld (scr L)) ((l j).map (scale h)) z).1 z.1
        linarith
      have h4' :
          (w.length : ℝ) *
              (h ^ 3 * ((∑ j, A j) * exp ((∑ j, B j) * (‖(st (fld (scr L)) ((l j).map (scale h)) z).1‖ + w.length * h)))) ≤
          w.length * (h ^ 3 * ((∑ j, A j) * exp ((∑ j, B j) * (‖z.1‖ + (w.length + 1) * h)))) := by gcongr
      refine (abs_add_le _ _).trans ?_
      linarith
  refine (key w z).trans ?_
  have e1 : exp ((∑ j, B j) * (‖z.1‖ + w.length * h)) ≤ exp ((∑ j, B j) * S) * exp ((∑ j, B j) * ‖z.1‖) := by
    rw [← exp_add]
    refine exp_le_exp.mpr ?_
    have := mul_le_mul_of_nonneg_left hw BB
    linarith
  calc (w.length : ℝ) * (h ^ 3 * ((∑ j, A j) * exp ((∑ j, B j) * (‖z.1‖ + w.length * h))))
      = (w.length * h) * (h ^ 2 * ((∑ j, A j) * exp ((∑ j, B j) * (‖z.1‖ + w.length * h)))) := by ring
    _ ≤ S * (h ^ 2 * ((∑ j, A j) * (exp ((∑ j, B j) * S) * exp ((∑ j, B j) * ‖z.1‖)))) := by gcongr
    _ = _ := by ring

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

/-- The passes depend on the start in a Lipschitz way, with a constant that depends only on the path length. -/
theorem st_lip (h : Tame L m b M Γ γ) {B S : ℝ} (B0 : 0 ≤ B) (S0 : 0 ≤ S) : ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ T : List Sub,
    darc T ≤ S → karc T ≤ S →
    ∀ z z' : Phase E, ‖z.1‖ ≤ B → ‖z'.1‖ ≤ B →
      ‖(st (fld (scr L)) T z).1 - (st (fld (scr L)) T z').1‖ ≤ Λ * (‖z.1 - z'.1‖ + ‖(z.2 : E) - z'.2‖) := by
  obtain ⟨N, N0, hN, hN'⟩ := ball_bounds (fld_lip h) (B + S)
  refine ⟨exp (S + S * (2 * N + N)), one_le_exp (by positivity), fun T hd hk z z' hz hz' => ?_⟩
  obtain ⟨j1, j2, -⟩ := word_ex (B := Unit) (fun _ => N) (fun _ => N) T zero_le_one ()
  rw [scale_one, one_mul] at j1 j2
  obtain ⟨r1, -, -⟩ := run_dev (g := fun _ : Unit => fld (scr L)) (G := fun _ => N) (Λ := fun _ => N) (fun _ => N0)
      (fun _ => N0) (x₀ := 0) (ρ := B + S)
    (fun _ y hy => hN y (by simpa using hy)) (fun _ y y' hy hy' => hN' y y' (by simpa using hy) (by simpa using hy'))
    (T.map fun m => (m, ())) z z' (by rw [j2, sub_zero]; linarith) (by rw [j2, sub_zero]; linarith)
  refine (le_trans (le_add_of_nonneg_right (norm_nonneg _)) r1).trans
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (by positivity))
  rw [j1]
  have := mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ 2 * N + N)
  linarith

theorem meas_word (h : Tame L m b M Γ γ) (T : List Sub) : Measurable (st (fld (scr L)) T) ∧ Measurable (en L T) := by
  have mg : Measurable fun p : E × Unit => (fun _ : Unit => fld (scr L)) p.2 p.1 :=
      (fld_lip h).continuous.measurable.comp measurable_fst
  obtain ⟨a, b⟩ := measurable_run' (g := fun _ : Unit => fld (scr L)) mg (T.map fun m => (m, ()))
  have mL : Measurable L := h.smooth.continuous.measurable
  exact ⟨a, ((mL.comp (measurable_fst.comp a)).sub (mL.comp measurable_fst)).add (b.const_mul _)⟩

/-- Reversal of a pass. -/
theorem key_word (h : Tame L m b M Γ γ) (T : List Sub) {G : E × E → ℝ≥0∞} (mG : Measurable G) :
    ∫⁻ z : Phase E, G (z.1, (st (fld (scr L)) T z).1) * ENNReal.ofReal (exp (-en L T z)) ∂rho L =
      ∫⁻ z : Phase E, G ((st (fld (scr L)) T.reverse z).1, z.1) ∂rho L := by
  have mL : Measurable L := h.smooth.continuous.measurable
  have mg : Measurable fun p : E × Unit => (fun _ : Unit => fld (scr L)) p.2 p.1 :=
      (fld_lip h).continuous.measurable.comp measurable_fst
  have mr := (meas_word h T.reverse).1
  let f₂ : Phase E → ℝ≥0∞ := fun z => G ((st (fld (scr L)) T.reverse z).1, z.1)
  have mf₂ : Measurable f₂ := mG.comp ((measurable_fst.comp mr).prodMk measurable_fst)
  have e := lintegral_energy (g := fun _ : Unit => fld (scr L)) mg mL (T.map fun m => (m, ()))
      (f := fun z => f₂ (Sampler.flip z)) (mf₂.comp measurable_flip)
  rw [(flip_rho (L := L)).lintegral_comp mf₂] at e
  rw [← e]
  refine lintegral_congr fun z => ?_
  have r : f₂ (Sampler.flip (run (fun _ : Unit => fld (scr L)) (T.map fun m => (m, ())) z)) = G
      (z.1, (st (fld (scr L)) T z).1) := by
    simp only [f₂]
    have := st_flip (fld (scr L)) T z
    unfold st at this ⊢
    rw [this]; rfl
  rw [r]; rfl

end energy

/-! ### Random words -/

section random

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {J : Type*}

/-- The end of a trajectory of length `S` with `K` steps, in which step `k` uses the scheme `ω k`, from `x` with the velocity
`u`. Here `p = (x, (u, ω))`. -/
noncomputable def mF (L : E → ℝ) (l : J → List Sub) (S : ℝ) (K : ℕ) (p : E × (Dir E × (Fin K → J))) : E :=
  (st (fld (scr L)) (mw l (S / K) (List.ofFn p.2.2)) (p.1, p.2.1)).1

/-- The energy error of this trajectory. -/
noncomputable def mW (L : E → ℝ) (l : J → List Sub) (S : ℝ) (K : ℕ) (p : E × (Dir E × (Fin K → J))) : ℝ :=
  en L (mw l (S / K) (List.ofFn p.2.2)) (p.1, p.2.1)

variable {L : E → ℝ} {l : J → List Sub} {m b M Γ γ : ℝ}

theorem len_mul {S : ℝ} (S0 : 0 ≤ S) {K : ℕ} (ω : Fin K → J) : ((List.ofFn ω).length : ℝ) * (S / K) ≤ S := by
  rw [List.length_ofFn]
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simpa using S0
  · have : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
    exact le_of_eq (by field_simp)

theorem path_mix (ha : ∀ j, darc (l j) = 1) {S : ℝ} (S0 : 0 ≤ S) (K : ℕ) (p : E × (Dir E × (Fin K → J))) :
    ‖mF L l S K p - p.1‖ ≤ S ∧ ‖mF L l S K p‖ ≤ ‖p.1‖ + S := by
  have h1 := st_move (fld (scr L)) (mw l (S / K) (List.ofFn p.2.2)) (p.1, p.2.1)
  rw [darc_mw (by positivity) ha] at h1
  have h2 : ‖mF L l S K p - p.1‖ ≤ S := h1.trans (len_mul S0 _)
  exact ⟨h2, by have := norm_le_norm_add_norm_sub' (mF L l S K p) p.1; linarith⟩

variable [MeasurableSpace E] [BorelSpace E]

theorem meas_fam {K : ℕ} [Finite J] [MeasurableSpace J] [MeasurableSingletonClass J] {Y : Type*} [MeasurableSpace Y]
    {f : (Fin K → J) → Phase E → Y}
    (hf : ∀ ω, Measurable (f ω)) : Measurable fun p : E × (Dir E × (Fin K → J)) => f p.2.2 (p.1, p.2.1) := by
  have h1 : Measurable fun q : Phase E × (Fin K → J) => f q.2 q.1 := measurable_from_prod_countable_left hf
  exact h1.comp (f := fun p : E × (Dir E × (Fin K → J)) => ((p.1, p.2.1), p.2.2)) (by fun_prop)

variable [Finite J] [MeasurableSpace J] [MeasurableSingletonClass J]

theorem meas_mix (h : Tame L m b M Γ γ) (l : J → List Sub) (S : ℝ) (K : ℕ) : Measurable (mF L l S K) ∧
    Measurable (mW L l S K) :=
  ⟨meas_fam (f := fun ω z => (st (fld (scr L)) (mw l (S / K) (List.ofFn ω)) z).1) fun ω =>
      measurable_fst.comp (meas_word h _).1,
    meas_fam (f := fun ω z => en L (mw l (S / K) (List.ofFn ω)) z) fun ω => (meas_word h _).2⟩

variable [Nontrivial E] (P : Measure J) [IsProbabilityMeasure P]

/-- The trajectories with independent choices of the scheme are reversible with respect to the target, with the energy error
as the density. -/
theorem rev_mix (h : Tame L m b M Γ γ) (hl : ∀ j, (l j).reverse = l j) (S : ℝ) (K : ℕ) :
    Rev (pos L) ((unif E).prod (Measure.pi fun _ : Fin K => P)) (mF L l S K) (mW L l S K) := by
  haveI := h.prob
  obtain ⟨m1, m2⟩ := meas_mix h l S K
  refine ⟨m1, m2, fun G mG => ?_⟩
  have h1 : Measurable fun p : E × (Dir E × (Fin K → J)) => G (p.1, mF L l S K p) * ENNReal.ofReal (exp (-mW L l S K p)) :=
    (mG.comp (measurable_fst.prodMk m1)).mul m2.neg.exp.ennreal_ofReal
  have h2 : Measurable fun p : E × (Dir E × (Fin K → J)) => G (mF L l S K p, p.1) := mG.comp (m1.prodMk measurable_fst)
  rw [lint_assoc _ _ _ h1, lint_assoc _ _ _ h2, ← rho_eq]
  have hm : Measurable fun ω : Fin K → J => ∫⁻ z : Phase E, G ((st (fld (scr L)) (mw l (S / K) (List.ofFn ω)) z).1, z.1) ∂rho
      L := measurable_of_countable _
  have e := (iid_rev K P).lintegral_comp hm
  refine Eq.trans ?_ e
  refine lintegral_congr fun ω => ?_
  have := key_word h (mw l (S / K) (List.ofFn ω)) mG
  rw [mw_rev hl, ← ofFn_rev] at this
  exact this

/-- The kernel commutes with rotations. -/
theorem equi_mix (h : Tame L m b M Γ γ) (hs : Rot (scr L)) (l : J → List Sub) (S : ℝ) (K : ℕ) :
    Equi (ker ((unif E).prod (Measure.pi fun _ : Fin K => P)) (mF L l S K)) := fun g x => by
  have mm := (meas_mix h l S K).1
  have mr : Measurable (rotD g : Dir E → Dir E) := (g.continuous.comp continuous_subtype_val).measurable.subtype_mk
  have mp : MeasurePreserving (Prod.map (rotD g : Dir E → Dir E) (id : (Fin K → J) → Fin K → J))
      ((unif E).prod (Measure.pi fun _ : Fin K => P))
    ((unif E).prod (Measure.pi fun _ : Fin K => P)) :=
      (⟨mr, LargeSquare.unif_rot g⟩ : MeasurePreserving (rotD g) (unif E) (unif E)).prod (MeasurePreserving.id _)
  have mx : ∀ x : E, Measurable fun θ : Dir E × (Fin K → J) => mF L l S K (x, θ) := fun x => mm.comp measurable_prodMk_left
  rw [ker_apply mm, ker_apply mm, Measure.map_map g.continuous.measurable (mx x)]
  conv_rhs => rw [← mp.map_eq]
  rw [Measure.map_map (mx (g x)) mp.measurable]
  congr 1
  funext θ
  change g (st (fld (scr L)) (mw l (S / K) (List.ofFn θ.2)) (x, θ.1)).1 =
      (st (fld (scr L)) (mw l (S / K) (List.ofFn θ.2)) (rotS g (x, θ.1))).1
  rw [st_rot g (G := fld (scr L)) (fun y => by unfold fld; rw [hs, map_smul])]; rfl

end random

end RTS.MixtWord
