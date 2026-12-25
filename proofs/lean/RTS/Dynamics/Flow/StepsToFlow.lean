import RTS.Dynamics.Flow.FlowMap

/-!
# Splitting steps converge to the flow (paper: `prop:step`, `thm:invariance`)

`l` is a list of drifts and kicks whose drifts add up to `1` and whose kicks add up to `1`, such as
DKD and KDK. With all arcs multiplied by `S / K`, the `K`-fold iterate converges to the flow at time
`S`, uniformly for `|x| ≤ R`, at the rate `1 / K`. If `∇V = -(D-1) F`, the energy error of the `K`
steps tends to `0` at the same rate.
-/

open MeasureTheory Real Set Metric Filter Topology
open scoped RealInnerProductSpace NNReal

namespace RTS.FlowSteps

open RTS.Sampler RTS.FlowMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {F : E → E}

/-- One pass through the sub-moves `l` with the field `F`. -/
noncomputable def st (F : E → E) (l : List Sub) (z : Phase E) : Phase E :=
  run (fun _ : Unit => F) (l.map fun m => (m, ())) z

/-- The sum of `log Z` over the pass. -/
noncomputable def lt (F : E → E) (l : List Sub) (z : Phase E) : ℝ :=
  tot (fun _ : Unit => F) (l.map fun m => (m, ())) z

/-- All arcs times `h`. -/
def scale (h : ℝ) : Sub → Sub
  | .drift a => .drift (h * a)
  | .kick a => .kick (h * a)

/-- The sum of the drifts. -/
def dsum : List Sub → ℝ
  | [] => 0
  | .drift a :: l => a + dsum l
  | .kick _ :: l => dsum l

/-- The sum of the kicks. -/
def ksum : List Sub → ℝ
  | [] => 0
  | .drift _ :: l => ksum l
  | .kick a :: l => a + ksum l

/-- The path length of the drifts. -/
def darc : List Sub → ℝ
  | [] => 0
  | .drift a :: l => |a| + darc l
  | .kick _ :: l => darc l

theorem darc_nonneg (l : List Sub) : 0 ≤ darc l := by
  induction l with
  | nil => exact le_rfl
  | cons m l ih => cases m with
    | drift a => exact add_nonneg (abs_nonneg _) ih
    | kick a => exact ih

theorem DKD_scale (h : ℝ) : DKD h = (DKD 1).map (scale h) := by
  simp only [DKD, List.map, scale]
  congr 1
  · ring_nf
  · congr 1
    · ring_nf
    · congr 1
      ring_nf

theorem KDK_scale (h : ℝ) : KDK h = (KDK 1).map (scale h) := by
  simp only [KDK, List.map, scale]
  congr 1
  · ring_nf
  · congr 1
    · ring_nf
    · congr 1
      ring_nf

theorem DKD_sums : dsum (DKD 1) = 1 ∧ ksum (DKD 1) = 1 := by
  constructor <;> simp only [DKD, dsum, ksum] <;> norm_num

theorem KDK_sums : dsum (KDK 1) = 1 ∧ ksum (KDK 1) = 1 := by
  constructor <;> simp only [KDK, dsum, ksum] <;> norm_num

/-- `K` equal steps as an iterate. -/
theorem run_moves (T : List Sub) (K : ℕ) (z : Phase E) :
    run (fun _ : Unit => F) (moves T fun _ : Fin K => ()) z = (st F T)^[K] z ∧
      tot (fun _ : Unit => F) (moves T fun _ : Fin K => ()) z =
        ∑ k ∈ Finset.range K, lt F T ((st F T)^[k] z) := by
  induction K generalizing z with
  | zero => simp [moves, run, tot]
  | succ K ih =>
    have e : moves T (fun _ : Fin (K + 1) => ()) =
        (T.map fun m => (m, ())) ++ moves T fun _ : Fin K => () := by
      simp [moves, List.ofFn_succ]
    rw [e, run_append, tot_append]
    obtain ⟨a, b⟩ := ih (run (fun _ : Unit => F) (T.map fun m => (m, ())) z)
    refine ⟨a, ?_⟩
    rw [b, Finset.sum_range_succ', add_comm]
    rfl

/-! ### Elementary estimates -/

theorem taylor_one {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {γ g : ℝ → V} {h C : ℝ}
    (h0 : 0 ≤ h) (hγ : ∀ t ∈ Icc 0 h, HasDerivAt γ (g t) t)
    (hb : ∀ t ∈ Icc 0 h, ‖g t - g 0‖ ≤ C) : ‖γ h - γ 0 - h • g 0‖ ≤ C * h := by
  have hd : ∀ t ∈ Icc 0 h, HasDerivWithinAt (fun t => γ t - t • g 0) (g t - g 0) (Icc 0 h) t := by
    intro t ht
    have h1 : HasDerivAt (fun t : ℝ => t • g 0) (g 0) t := by
      simpa using (hasDerivAt_id t).smul_const (g 0)
    exact ((hγ t ht).fun_sub h1).hasDerivWithinAt
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (convex_Icc _ _)
    ⟨le_rfl, h0⟩ ⟨h0, le_rfl⟩
  simpa [abs_of_nonneg h0, sub_right_comm] using this

theorem tang_sub_field (w w' u : E) : tang w u - tang w' u = tang (w - w') u := by
  simp only [tang, inner_sub_right]; module

theorem tang_smul (a : ℝ) (w u : E) : tang (a • w) u = a • tang w u := by
  simp only [tang, inner_smul_right]; module

theorem tang_sub_dir (w : E) {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖tang w v - tang w u‖ ≤ 2 * ‖w‖ * ‖v - u‖ := by
  have e : tang w v - tang w u = ⟪u - v, w⟫ • u + ⟪v, w⟫ • (u - v) := by
    simp only [tang, inner_sub_left]; module
  rw [e, norm_sub_rev v u]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, hu]
  have h1 := norm_inner_le_norm (𝕜 := ℝ) (u - v) w
  have h2 := norm_inner_le_norm (𝕜 := ℝ) v w
  rw [hv, one_mul] at h2
  nlinarith [mul_le_mul_of_nonneg_right h2 (norm_nonneg (u - v))]

/-- One kick to second order in the arc. -/
theorem kick_est (w : E) (u : Dir E) :
    ‖(KK w u : E) - u‖ ≤ ‖w‖ ∧ ‖(KK w u : E) - u - tang w u‖ ≤ 2 * ‖w‖ ^ 2 ∧
      |log (ZK w u) - ⟪w, (u : E)⟫| ≤ ‖w‖ ^ 2 := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [KK_zero, tang, ZK, Z]
  have he := (polar hw).1
  have ha := (polar hw).2
  have hu := norm_dir u
  set e := ‖w‖⁻¹ • w with e_def
  set U : ℝ → E := fun t => kick (t * ‖w‖) e u with U_def
  have hd : ∀ t, HasDerivAt U (tang w (U t)) t := by
    intro t
    have := hasDerivAt_kick ‖w‖ t he hu
    rwa [ha] at this
  have nU : ∀ t, ‖U t‖ = 1 := fun t => norm_kick _ he hu
  have U0 : U 0 = u := by simp [U_def]
  have U1 : U 1 = KK w u := by simp [U_def, KK, e_def]
  have h1 : ∀ t ∈ Icc (0 : ℝ) 1, ‖U t - U 0‖ ≤ ‖w‖ := by
    intro t ht
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.univ) (C := ‖w‖)
      (fun r _ => (hd r).hasDerivWithinAt) (fun r _ => norm_tang_le w (nU r)) convex_univ
      (Set.mem_univ 0) (Set.mem_univ t)
    refine this.trans ?_
    rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_right (norm_nonneg _) ht.2
  refine ⟨?_, ?_, ?_⟩
  · have := h1 1 ⟨zero_le_one, le_rfl⟩
    rwa [U0, U1] at this
  · have := taylor_one (zero_le_one) (fun t _ => hd t) (C := 2 * ‖w‖ ^ 2) fun t ht => by
      refine (tang_sub_dir w (nU 0) (nU t)).trans ?_
      nlinarith [h1 t ht, norm_nonneg w]
    rwa [U0, U1, one_smul, mul_one] at this
  · have hl : ∀ t, HasDerivAt (fun t => log (Z (t * ‖w‖) e u)) ⟪w, U t⟫ t := by
      intro t
      have := hasDerivAt_log_Z ‖w‖ t he hu
      rwa [ha] at this
    have := taylor_one (zero_le_one) (fun t _ => hl t) (C := ‖w‖ ^ 2) fun t ht => by
      rw [← inner_sub_right]
      refine (norm_inner_le_norm _ _).trans ?_
      nlinarith [h1 t ht, norm_nonneg w]
    simpa [U0, ZK, Z, e_def] using this

variable [FiniteDimensional ℝ E]

/-- A bound and a Lipschitz constant of the field on a ball. -/
theorem ball_bounds (hF : LocallyLipschitz F) (R : ℝ) :
    ∃ M, 0 ≤ M ∧ (∀ x, ‖x‖ ≤ R → ‖F x‖ ≤ M) ∧
      ∀ x y, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖F x - F y‖ ≤ M * ‖x - y‖ := by
  obtain ⟨K, hK⟩ := (hF.locallyLipschitzOn (s := closedBall 0
    R)).exists_lipschitzOnWith_of_compact (isCompact_closedBall _ _)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn
    hF.continuous.continuousOn
  refine ⟨max (max M K) 0, le_max_right _ _, fun x hx => ?_, fun x y hx hy => ?_⟩
  · exact (hM x (by simpa using hx)).trans ((le_max_left _ _).trans (le_max_left _ _))
  · refine (hK.norm_sub_le (by simpa using hx) (by simpa using hy)).trans ?_
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) (norm_nonneg _)

/-- One pass to second order in the step size. -/
theorem local_err (hF : LocallyLipschitz F) (l : List Sub) (R : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ h, 0 ≤ h → h ≤ 1 → ∀ z : Phase E, ‖z.1‖ ≤ R →
      ‖(st F (l.map (scale h)) z).1 - z.1 - (h * dsum l) • (z.2 : E)‖ ≤ C * h ^ 2 ∧
      ‖((st F (l.map (scale h)) z).2 : E) - z.2 - (h * ksum l) • tang (F z.1) z.2‖ ≤ C * h ^ 2 ∧
      |lt F (l.map (scale h)) z - h * ksum l * ⟪F z.1, (z.2 : E)⟫| ≤ C * h ^ 2 := by
  induction l generalizing R with
  | nil => exact ⟨0, le_rfl, fun h _ _ z _ => by simp [st, lt, run, tot, dsum, ksum]⟩
  | cons m l ih =>
    cases m with
    | drift a =>
      obtain ⟨C, C0, hC⟩ := ih (R + |a|)
      obtain ⟨M, M0, -, hM⟩ := ball_bounds hF (R + |a|)
      refine ⟨C + |ksum l| * (M * |a|), by positivity, fun h h0 h1 z hz => ?_⟩
      set z1 : Phase E := (z.1 + (h * a) • (z.2 : E), z.2) with z1_def
      have e1 : st F ((Sub.drift a :: l).map (scale h)) z = st F (l.map (scale h)) z1 := rfl
      have e2 : lt F ((Sub.drift a :: l).map (scale h)) z = lt F (l.map (scale h)) z1 := zero_add _
      have d1 : ‖z1.1 - z.1‖ = h * |a| := by
        simp [z1_def, norm_smul, abs_of_nonneg h0]
      have hz1 : ‖z1.1‖ ≤ R + |a| := by
        have := norm_sub_norm_le z1.1 z.1
        nlinarith [abs_nonneg a]
      obtain ⟨a1, a2, a3⟩ := hC h h0 h1 z1 hz1
      have dF : ‖F z1.1 - F z.1‖ ≤ M * (h * |a|) := d1 ▸ hM _ _ hz1 (by linarith [abs_nonneg a])
      have hk : |h * ksum l| = h * |ksum l| := by rw [abs_mul, abs_of_nonneg h0]
      rw [e1, e2]
      refine ⟨?_, ?_, ?_⟩
      · have : (st F (l.map (scale h)) z1).1 - z.1 - (h * dsum (Sub.drift a :: l)) • (z.2 : E) =
            (st F (l.map (scale h)) z1).1 - z1.1 - (h * dsum l) • (z1.2 : E) := by
          simp only [z1_def, dsum]; module
        rw [this]
        refine a1.trans ?_
        have : 0 ≤ |ksum l| * (M * |a|) := by positivity
        nlinarith [sq_nonneg h]
      · have : ((st F (l.map (scale h)) z1).2 : E) - z.2 -
              (h * ksum (Sub.drift a :: l)) • tang (F z.1) z.2 =
            (((st F (l.map (scale h)) z1).2 : E) - z1.2 - (h * ksum l) • tang (F z1.1) z1.2) +
              (h * ksum l) • tang (F z1.1 - F z.1) z.2 := by
          rw [← tang_sub_field]; simp only [z1_def, ksum]; module
        rw [this]
        have t2 : ‖(h * ksum l) • tang (F z1.1 - F z.1) (z.2 : E)‖ ≤ h * |ksum l| * (M * (h * |a|)) := by
          rw [norm_smul, Real.norm_eq_abs, hk]
          exact mul_le_mul_of_nonneg_left ((norm_tang_le _ (norm_dir _)).trans dF) (by positivity)
        refine (norm_add_le _ _).trans ((add_le_add a2 t2).trans (le_of_eq ?_))
        ring
      · have : lt F (l.map (scale h)) z1 - h * ksum (Sub.drift a :: l) * ⟪F z.1, (z.2 : E)⟫ =
            (lt F (l.map (scale h)) z1 - h * ksum l * ⟪F z1.1, (z1.2 : E)⟫) +
              h * ksum l * ⟪F z1.1 - F z.1, (z.2 : E)⟫ := by
          rw [inner_sub_left]; simp only [z1_def, ksum]; ring
        rw [this]
        have t3 : |h * ksum l * ⟪F z1.1 - F z.1, (z.2 : E)⟫| ≤ h * |ksum l| * (M * (h * |a|)) := by
          rw [abs_mul, hk]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have := norm_inner_le_norm (𝕜 := ℝ) (F z1.1 - F z.1) (z.2 : E)
          rw [norm_dir, mul_one] at this
          exact this.trans dF
        refine (abs_add_le _ _).trans ((add_le_add a3 t3).trans (le_of_eq ?_))
        ring
    | kick b =>
      obtain ⟨C, C0, hC⟩ := ih R
      obtain ⟨M, M0, hM, -⟩ := ball_bounds hF R
      refine ⟨C + |dsum l| * (|b| * M) + 2 * (|b| * M) ^ 2 + 2 * |ksum l| * M * (|b| * M), by positivity,
        fun h h0 h1 z hz => ?_⟩
      set w : E := (h * b) • F z.1 with w_def
      set z1 : Phase E := (z.1, KK w z.2) with z1_def
      have e1 : st F ((Sub.kick b :: l).map (scale h)) z = st F (l.map (scale h)) z1 := rfl
      have e2 : lt F ((Sub.kick b :: l).map (scale h)) z =
          log (ZK w z.2) + lt F (l.map (scale h)) z1 := rfl
      have nF := hM z.1 hz
      have nw : ‖w‖ ≤ h * (|b| * M) := by
        rw [w_def, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg h0, mul_assoc]
        gcongr
      have nw2 : ‖w‖ ^ 2 ≤ (h * (|b| * M)) ^ 2 := by gcongr
      obtain ⟨k1, k2, k3⟩ := kick_est w z.2
      have ht : tang w (z.2 : E) = (h * b) • tang (F z.1) z.2 := tang_smul _ _ _
      have hi : ⟪w, (z.2 : E)⟫ = h * b * ⟪F z.1, (z.2 : E)⟫ := by
        rw [w_def, real_inner_smul_left]
      obtain ⟨a1, a2, a3⟩ := hC h h0 h1 z1 hz
      have hk : |h * ksum l| = h * |ksum l| := by rw [abs_mul, abs_of_nonneg h0]
      have hds : |h * dsum l| = h * |dsum l| := by rw [abs_mul, abs_of_nonneg h0]
      have p1 : 0 ≤ |dsum l| * (|b| * M) := by positivity
      have p2 : 0 ≤ (|b| * M) ^ 2 := by positivity
      have p3 : 0 ≤ |ksum l| * M * (|b| * M) := by positivity
      rw [e1, e2]
      refine ⟨?_, ?_, ?_⟩
      · have : (st F (l.map (scale h)) z1).1 - z.1 - (h * dsum (Sub.kick b :: l)) • (z.2 : E) =
            ((st F (l.map (scale h)) z1).1 - z1.1 - (h * dsum l) • (z1.2 : E)) +
              (h * dsum l) • ((KK w z.2 : E) - z.2) := by
          simp only [z1_def, dsum]; module
        rw [this]
        have t2 : ‖(h * dsum l) • ((KK w z.2 : E) - z.2)‖ ≤ h * |dsum l| * (h * (|b| * M)) := by
          rw [norm_smul, Real.norm_eq_abs, hds]
          exact mul_le_mul_of_nonneg_left (k1.trans nw) (by positivity)
        refine (norm_add_le _ _).trans ((add_le_add a1 t2).trans ?_)
        nlinarith [sq_nonneg h, mul_nonneg p2 (sq_nonneg h), mul_nonneg p3 (sq_nonneg h)]
      · have : ((st F (l.map (scale h)) z1).2 : E) - z.2 -
              (h * ksum (Sub.kick b :: l)) • tang (F z.1) z.2 =
            (((st F (l.map (scale h)) z1).2 : E) - z1.2 - (h * ksum l) • tang (F z1.1) z1.2) +
              (((KK w z.2 : E) - z.2 - tang w z.2) +
              (h * ksum l) • (tang (F z.1) (KK w z.2) - tang (F z.1) z.2)) := by
          rw [ht]; simp only [z1_def, ksum]; module
        rw [this]
        have t3 : ‖(h * ksum l) • (tang (F z.1) (KK w z.2) - tang (F z.1) z.2)‖ ≤
            h * |ksum l| * (2 * M * (h * (|b| * M))) := by
          rw [norm_smul, Real.norm_eq_abs, hk]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine (tang_sub_dir _ (norm_dir _) (norm_dir _)).trans ?_
          gcongr
          exact k1.trans nw
        refine (norm_add_le _ _).trans ((add_le_add a2
          ((norm_add_le _ _).trans (add_le_add (k2.trans (mul_le_mul_of_nonneg_left nw2 zero_le_two))
            t3))).trans ?_)
        nlinarith [sq_nonneg h, mul_nonneg p1 (sq_nonneg h)]
      · have : log (ZK w z.2) + lt F (l.map (scale h)) z1 -
              h * ksum (Sub.kick b :: l) * ⟪F z.1, (z.2 : E)⟫ =
            (lt F (l.map (scale h)) z1 - h * ksum l * ⟪F z1.1, (z1.2 : E)⟫) +
              ((log (ZK w z.2) - ⟪w, (z.2 : E)⟫) +
              h * ksum l * ⟪F z.1, (KK w z.2 : E) - z.2⟫) := by
          rw [hi, inner_sub_right]; simp only [z1_def, ksum]; ring
        rw [this]
        have t3 : |h * ksum l * ⟪F z.1, (KK w z.2 : E) - z.2⟫| ≤
            h * |ksum l| * (M * (h * (|b| * M))) := by
          rw [abs_mul, hk]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine (norm_inner_le_norm (𝕜 := ℝ) _ _).trans ?_
          gcongr
          exact k1.trans nw
        refine (abs_add_le _ _).trans ((add_le_add a3
          ((abs_add_le _ _).trans (add_le_add (k3.trans nw2) t3))).trans ?_)
        nlinarith [sq_nonneg h, mul_nonneg p1 (sq_nonneg h), mul_nonneg p2 (sq_nonneg h),
          mul_nonneg p3 (sq_nonneg h)]

/-- The flow to second order in the time. -/
theorem flow_local (hF : LocallyLipschitz F) (R : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ h, 0 ≤ h → h ≤ 1 → ∀ z : Phase E, ‖z.1‖ ≤ R →
      ‖(flow F h z).1 - z.1 - h • (z.2 : E)‖ ≤ C * h ^ 2 ∧
      ‖((flow F h z).2 : E) - z.2 - h • tang (F z.1) z.2‖ ≤ C * h ^ 2 := by
  obtain ⟨K, hK⟩ := lipschitzOn_box hF 0 (R + 1)
  obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : E) (R + 1)).prod
    (isCompact_closedBall (0 : E) 1)).exists_bound_of_continuousOn
    (locallyLipschitz_field hF).continuous.continuousOn
  refine ⟨K * max M 0, by positivity, fun h h0 h1 z hz => ?_⟩
  have box : ∀ t ∈ Icc 0 h, emb (flow F t z) ∈ closedBall (0 : E) (R + 1) ×ˢ closedBall (0 : E) 1 := by
    intro t ht
    have := norm_flow_le hF t z
    rw [abs_of_nonneg ht.1] at this
    exact ⟨by rw [mem_closedBall_zero_iff]; change ‖(flow F t z).1‖ ≤ _; linarith [ht.2],
      by rw [mem_closedBall_zero_iff]; exact (norm_dir _).le⟩
  have hd := (isRay_flow hF z).emb
  have b0 := box 0 ⟨le_rfl, h0⟩
  have near : ∀ t ∈ Icc 0 h, ‖emb (flow F t z) - emb (flow F 0 z)‖ ≤ max M 0 * h := by
    intro t ht
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Icc 0 h) (C := max M 0)
      (fun r _ => (hd r).hasDerivWithinAt) (fun r hr => (hM _ (box r hr)).trans (le_max_left _ _))
      (convex_Icc _ _) ⟨le_rfl, h0⟩ ht
    refine this.trans ?_
    rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact mul_le_mul_of_nonneg_left ht.2 (le_max_right _ _)
  have := taylor_one h0 (fun t _ => hd t) (C := K * (max M 0 * h)) fun t ht =>
    (hK.norm_sub_le (box t ht) b0).trans (mul_le_mul_of_nonneg_left (near t ht) K.2)
  rw [flow_zero hF, show (K : ℝ) * (max M 0 * h) * h = K * max M 0 * h ^ 2 by ring] at this
  exact ⟨(norm_fst_le _).trans this, (norm_snd_le _).trans this⟩

/-- One pass against the flow. -/
theorem one_step (hF : LocallyLipschitz F) {l : List Sub} (hd : dsum l = 1) (hk : ksum l = 1) (R : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ h, 0 ≤ h → h ≤ 1 → ∀ z : Phase E, ‖z.1‖ ≤ R →
      dist (st F (l.map (scale h)) z) (flow F h z) ≤ C * h ^ 2 := by
  obtain ⟨C, C0, hC⟩ := local_err hF l R
  obtain ⟨C', C0', hC'⟩ := flow_local hF R
  refine ⟨C + C', by positivity, fun h h0 h1 z hz => ?_⟩
  obtain ⟨a1, a2, -⟩ := hC h h0 h1 z hz
  obtain ⟨b1, b2⟩ := hC' h h0 h1 z hz
  rw [hd, mul_one] at a1
  rw [hk, mul_one] at a2
  rw [Prod.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
  refine max_le ?_ ?_
  · refine (le_of_eq ?_).trans ((norm_sub_le _ _).trans ((add_le_add a1 b1).trans (le_of_eq ?_)))
    · congr 1; abel
    · ring
  · refine (le_of_eq ?_).trans ((norm_sub_le _ _).trans ((add_le_add a2 b2).trans (le_of_eq ?_)))
    · congr 1; abel
    · ring

omit [FiniteDimensional ℝ E] in
theorem st_disp (l : List Sub) {h : ℝ} (h0 : 0 ≤ h) (z : Phase E) :
    ‖(st F (l.map (scale h)) z).1 - z.1‖ ≤ h * darc l := by
  induction l generalizing z with
  | nil => simp [st, run, darc]
  | cons m l ih =>
    cases m with
    | drift a =>
      have := ih (z.1 + (h * a) • (z.2 : E), z.2)
      refine (norm_sub_le_norm_sub_add_norm_sub _ (z.1 + (h * a) • (z.2 : E)) _).trans ?_
      have e : ‖z.1 + (h * a) • (z.2 : E) - z.1‖ = h * |a| := by
        simp [norm_smul, abs_of_nonneg h0]
      rw [e, darc, mul_add, add_comm]
      exact add_le_add le_rfl this
    | kick b => exact ih (z.1, KK ((h * b) • F z.1) z.2)

omit [FiniteDimensional ℝ E] in
theorem iter_disp (l : List Sub) {h : ℝ} (h0 : 0 ≤ h) (z : Phase E) (k : ℕ) :
    ‖((st F (l.map (scale h)))^[k] z).1‖ ≤ ‖z.1‖ + k * (h * darc l) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have := st_disp (F := F) l h0 ((st F (l.map (scale h)))^[k] z)
    have h2 := norm_sub_norm_le (st F (l.map (scale h)) ((st F (l.map (scale h)))^[k] z)).1
      ((st F (l.map (scale h)))^[k] z).1
    push_cast; linarith

/-- `K` steps of arc `S/K` follow the flow, at the rate `1/K`, uniformly for `|x| ≤ R`. -/
theorem conv (hF : LocallyLipschitz F) {l : List Sub} (hd : dsum l = 1) (hk : ksum l = 1) (R : ℝ) {S : ℝ}
    (hS : 0 ≤ S) : ∃ C, 0 ≤ C ∧ ∀ K : ℕ, 0 < K → S ≤ K → ∀ z : Phase E, ‖z.1‖ ≤ R → ∀ k ≤ K,
      dist ((st F (l.map (scale (S / K))))^[k] z) (flow F (k * (S / K)) z) ≤ C * (S / K) := by
  have A0 := darc_nonneg l
  obtain ⟨C, C0, hC⟩ := one_step hF hd hk (R + S * (darc l + 1))
  obtain ⟨Λ, hΛ⟩ := lipschitz_flow hF (R + S * (darc l + 1)) 1
  refine ⟨S * C * exp (Λ * S), by positivity, fun K K0 hK z hz k hkK => ?_⟩
  have K0' : (0 : ℝ) < K := by exact_mod_cast K0
  set h : ℝ := S / K with h_def
  have h0 : 0 ≤ h := by positivity
  have h1 : h ≤ 1 := by rw [h_def, div_le_one K0']; exact hK
  have hKh : (K : ℝ) * h = S := by rw [h_def]; field_simp
  have key : ∀ k : ℕ, k ≤ K → dist ((st F (l.map (scale h)))^[k] z) (flow F (k * h) z) ≤
      k * (C * h ^ 2) * exp (Λ * (k * h)) := by
    intro k
    induction k with
    | zero => intro _; simp [flow_zero hF]
    | succ k ih =>
      intro hk'
      have ih := ih (by omega)
      have kK : (k : ℝ) * h ≤ S := by
        rw [← hKh]; gcongr; exact_mod_cast (by omega : k ≤ K)
      have b1 : ‖((st F (l.map (scale h)))^[k] z).1‖ ≤ R + S * (darc l + 1) := by
        have := iter_disp (F := F) l h0 z k
        nlinarith [mul_le_mul_of_nonneg_right kK A0]
      have b2 : ‖(flow F (k * h) z).1‖ ≤ R + S * (darc l + 1) := by
        have := norm_flow_le hF (k * h) z
        rw [abs_of_nonneg (by positivity)] at this
        nlinarith
      rw [Function.iterate_succ_apply', show ((k + 1 : ℕ) : ℝ) * h = k * h + h by push_cast; ring,
        flow_add hF]
      refine (dist_triangle _ (flow F h ((st F (l.map (scale h)))^[k] z)) _).trans ?_
      have t1 := hC h h0 h1 _ b1
      have t2 := hΛ h (by rwa [abs_of_nonneg h0]) _ _ b1 b2
      rw [abs_of_nonneg h0] at t2
      have t3 : exp (Λ * h) * dist ((st F (l.map (scale h)))^[k] z) (flow F (k * h) z) ≤
          k * (C * h ^ 2) * exp (Λ * (k * h + h)) := by
        refine (mul_le_mul_of_nonneg_left ih (exp_pos _).le).trans (le_of_eq ?_)
        rw [mul_add, exp_add]; ring
      have t4 : C * h ^ 2 ≤ C * h ^ 2 * exp (Λ * (k * h + h)) :=
        le_mul_of_one_le_right (by positivity) (one_le_exp (by positivity))
      push_cast
      nlinarith
  refine (key k hkK).trans ?_
  have kK : (k : ℝ) * h ≤ S := by rw [← hKh]; gcongr
  calc (k : ℝ) * (C * h ^ 2) * exp (Λ * (k * h)) = (k * h) * (C * h) * exp (Λ * (k * h)) := by ring
    _ ≤ S * (C * h) * exp (Λ * S) := by gcongr
    _ = S * C * exp (Λ * S) * h := by ring

/-! ### The energy error -/

section energy

variable [MeasurableSpace E] [BorelSpace E]

variable (F) in
/-- `V` is a potential of the field, `∇V = -(D-1) F`. For `F = s/(D-1)` with the score `s` of
`π = e^{-L}` this is `V = L`. -/
def Pot (V : E → ℝ) : Prop := ∀ x, HasGradientAt V (-((cod E : ℝ) • F x)) x

variable {V : E → ℝ}

omit [MeasurableSpace E] [BorelSpace E] in
theorem Pot.continuous (hV : Pot F V) : Continuous V :=
  continuous_iff_continuousAt.mpr fun x => (hV x).hasFDerivAt.continuousAt

omit [MeasurableSpace E] [BorelSpace E] in
theorem Pot.line (hV : Pot F V) (x v : E) (t : ℝ) :
    HasDerivAt (fun t : ℝ => V (x + t • v)) (-(cod E * ⟪F (x + t • v), v⟫)) t := by
  have h1 : HasDerivAt (fun t : ℝ => x + t • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  refine ((hV _).hasFDerivAt.comp_hasDerivAt t h1).congr_deriv ?_
  rw [InnerProductSpace.toDual_apply_apply, inner_neg_left, real_inner_smul_left]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The energy error of one pass is of second order in the step size. -/
theorem energy_step (hF : LocallyLipschitz F) (hV : Pot F V) {l : List Sub} (hd : dsum l = 1)
    (hk : ksum l = 1) (R : ℝ) : ∃ C, 0 ≤ C ∧ ∀ h, 0 ≤ h → h ≤ 1 → ∀ z : Phase E, ‖z.1‖ ≤ R →
      |V (st F (l.map (scale h)) z).1 - V z.1 + cod E * lt F (l.map (scale h)) z| ≤ C * h ^ 2 := by
  have A0 := darc_nonneg l
  obtain ⟨C, C0, hC⟩ := local_err hF l R
  obtain ⟨M, M0, hM, hL⟩ := ball_bounds hF (R + darc l)
  refine ⟨cod E * (M * darc l ^ 2 + M * C + C), by positivity, fun h h0 h1 z hz => ?_⟩
  obtain ⟨a1, -, a3⟩ := hC h h0 h1 z hz
  have dx := st_disp (F := F) l h0 z
  rw [hd, mul_one] at a1
  rw [hk, mul_one] at a3
  set x' := (st F (l.map (scale h)) z).1 with x'_def
  set q := lt F (l.map (scale h)) z with q_def
  have dA : h * darc l ≤ darc l := mul_le_of_le_one_left A0 h1
  have hz' : ‖z.1‖ ≤ R + darc l := by linarith
  have t1 := taylor_one (zero_le_one) (fun t _ => hV.line z.1 (x' - z.1) t)
    (C := cod E * (M * (h * darc l) ^ 2)) fun t ht => by
      have n1 : ‖t • (x' - z.1)‖ ≤ h * darc l := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans dx
      have n2 : ‖z.1 + t • (x' - z.1)‖ ≤ R + darc l :=
        (norm_add_le _ _).trans (by linarith)
      have n3 := hL _ _ n2 hz'
      rw [add_sub_cancel_left] at n3
      have e : -(cod E * ⟪F (z.1 + t • (x' - z.1)), x' - z.1⟫) -
          -(cod E * ⟪F (z.1 + (0 : ℝ) • (x' - z.1)), x' - z.1⟫) =
          -(cod E * ⟪F (z.1 + t • (x' - z.1)) - F z.1, x' - z.1⟫) := by
        rw [zero_smul, add_zero, inner_sub_left]; ring
      rw [e, norm_neg, norm_mul, Real.norm_natCast]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      refine (norm_inner_le_norm _ _).trans ?_
      calc _ ≤ (M * (h * darc l)) * (h * darc l) := by gcongr; exact n3.trans (by gcongr)
        _ = _ := by ring
  simp only [one_smul, zero_smul, add_zero, mul_one, add_sub_cancel] at t1
  have t2 : |⟪F z.1, x' - z.1 - h • (z.2 : E)⟫| ≤ M * (C * h ^ 2) :=
    (norm_inner_le_norm (𝕜 := ℝ) _ _).trans (mul_le_mul (hM _ hz') a1 (norm_nonneg _) M0)
  have e : V x' - V z.1 + cod E * q = (V x' - V z.1 - -(cod E * ⟪F z.1, x' - z.1⟫)) +
      cod E * (-⟪F z.1, x' - z.1 - h • (z.2 : E)⟫ + (q - h * ⟪F z.1, (z.2 : E)⟫)) := by
    simp only [inner_sub_right, inner_smul_right]; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [Real.norm_eq_abs] at t1
  have t3 : |(cod E : ℝ) * (-⟪F z.1, x' - z.1 - h • (z.2 : E)⟫ + (q - h * ⟪F z.1, (z.2 : E)⟫))| ≤
      cod E * (M * (C * h ^ 2) + C * h ^ 2) := by
    rw [abs_mul, Nat.abs_cast]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ a3)) (Nat.cast_nonneg _)
    rwa [abs_neg]
  refine (add_le_add t1 t3).trans (le_of_eq ?_)
  ring

/-- The energy error of `K` passes is the sum of the errors of the passes. -/
theorem energy_sum (T : List Sub) (K : ℕ) (z : Phase E) :
    energy V (fun _ : Unit => F) (moves T fun _ : Fin K => ()) z =
      ∑ k ∈ Finset.range K, (V (st F T ((st F T)^[k] z)).1 - V ((st F T)^[k] z).1 +
        cod E * lt F T ((st F T)^[k] z)) := by
  obtain ⟨a, b⟩ := run_moves (F := F) T K z
  rw [energy, a, b, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  have := Finset.sum_range_sub (fun k => V ((st F T)^[k] z).1) K
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id] at this
  exact this.symm

/-- The energy error of `K` steps of arc `S/K` is at most of order `1/K`, uniformly for `|x| ≤ R`. -/
theorem energy_conv (hF : LocallyLipschitz F) (hV : Pot F V) {l : List Sub} (hd : dsum l = 1)
    (hk : ksum l = 1) (R : ℝ) {S : ℝ} (hS : 0 ≤ S) :
    ∃ C, 0 ≤ C ∧ ∀ K : ℕ, 0 < K → S ≤ K → ∀ z : Phase E, ‖z.1‖ ≤ R →
      |energy V (fun _ : Unit => F) (moves (l.map (scale (S / K))) fun _ : Fin K => ()) z| ≤
        C * (S / K) := by
  have A0 := darc_nonneg l
  obtain ⟨C, C0, hC⟩ := energy_step hF hV hd hk (R + S * darc l)
  refine ⟨S * C, by positivity, fun K K0 hK z hz => ?_⟩
  have K0' : (0 : ℝ) < K := by exact_mod_cast K0
  set h : ℝ := S / K with h_def
  have h0 : 0 ≤ h := by positivity
  have h1 : h ≤ 1 := by rw [h_def, div_le_one K0']; exact hK
  have hKh : (K : ℝ) * h = S := by rw [h_def]; field_simp
  rw [energy_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (C * h ^ 2)
    fun k hk' => hC h h0 h1 _ ?_).trans (le_of_eq ?_))
  · have := iter_disp (F := F) l h0 z k
    have kK : (k : ℝ) * h ≤ S := by
      rw [← hKh]; gcongr; exact (Finset.mem_range.mp hk').le
    nlinarith [mul_le_mul_of_nonneg_right kK A0]
  · rw [Finset.card_range, nsmul_eq_mul, ← hKh]; ring

end energy

/-! ### Limits -/

/-- `K` steps of arc `S/K` converge to the flow at time `S`. -/
theorem tendsto_run (hF : LocallyLipschitz F) {l : List Sub} (hd : dsum l = 1) (hk : ksum l = 1)
    {S : ℝ} (hS : 0 ≤ S) (z : Phase E) :
    Tendsto (fun K : ℕ => run (fun _ : Unit => F) (moves (l.map (scale (S / K))) fun _ : Fin K => ()) z)
      atTop (𝓝 (flow F S z)) := by
  obtain ⟨C, C0, hC⟩ := conv hF hd hk ‖z.1‖ hS
  rw [tendsto_iff_dist_tendsto_zero]
  have lim : Tendsto (fun K : ℕ => C * (S / K)) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat S).const_mul C
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ lim
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop ⌈S⌉₊] with K K0 hK
  have := hC K K0 ((Nat.le_ceil S).trans (by exact_mod_cast hK)) z le_rfl K le_rfl
  have K0' : (K : ℝ) ≠ 0 := by exact_mod_cast K0.ne'
  rw [show (K : ℝ) * (S / K) = S by field_simp] at this
  rwa [(run_moves _ K z).1]

theorem tendsto_energy [MeasurableSpace E] [BorelSpace E] {V : E → ℝ} (hF : LocallyLipschitz F)
    (hV : Pot F V) {l : List Sub} (hd : dsum l = 1) (hk : ksum l = 1) {S : ℝ} (hS : 0 ≤ S) (z : Phase E) :
    Tendsto (fun K : ℕ => energy V (fun _ : Unit => F)
      (moves (l.map (scale (S / K))) fun _ : Fin K => ()) z) atTop (𝓝 0) := by
  obtain ⟨C, C0, hC⟩ := energy_conv hF hV hd hk ‖z.1‖ hS
  have lim : Tendsto (fun K : ℕ => C * (S / K)) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat S).const_mul C
  refine squeeze_zero_norm' ?_ lim
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop ⌈S⌉₊] with K K0 hK
  exact hC K K0 ((Nat.le_ceil S).trans (by exact_mod_cast hK)) z le_rfl

end RTS.FlowSteps
