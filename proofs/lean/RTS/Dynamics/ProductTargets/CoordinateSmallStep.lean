import RTS.Dynamics.ProductTargets.GridSums
import RTS.Dynamics.ProductTargets.ProductEnergyExpansion

/-!
# The limit of the coordinate function as the step size vanishes (paper: `thm:product`)

Two step sizes `η, η'` give paths, projections `m` and functions `U` that differ by `O(η + η')` at equal times. The function `V` of
the expansion therefore has a limit, which depends on the trajectory length alone.
-/

open Real MeasureTheory Finset

namespace RTS.StepLimit

open ScoreMoments LeapMap LeapFun StepFun PairLaw PairMeans Corrector Coarse Expansion StepTime

variable {L s s1 s2 s3 : ℝ → ℝ} {M : ℝ}

/-- Families that depend on the step size in a Lipschitz way. -/
def UD (s : ℝ → ℝ) (f : Eta → Z → ℝ) : Prop :=
  ∃ p C, 0 ≤ C ∧ ∀ (η η' : Eta) z, |f η z - f η' z| ≤ C * (η.1 + η'.1) * w s z ^ p

theorem UB.bd {f : Eta → Z → ℝ} (h : UB s f) : ∃ p C, 0 ≤ C ∧ ∀ (η : Eta) z, |f η z| ≤ C * w s z ^ p := by
  obtain ⟨p, C, h⟩ := h
  exact ⟨p, C, (h ⟨1, zero_le_one, le_rfl⟩).nonneg, fun η z => (h η).b0 z⟩

theorem up {C : ℝ} (C0 : 0 ≤ C) {p q : ℕ} (h : p ≤ q) (z : Z) : C * w s z ^ p ≤ C * w s z ^ q := by
  gcongr; exact one_le_w s z

theorem UD.add {f g : Eta → Z → ℝ} (hf : UD s f) (hg : UD s g) : UD s fun η z => f η z + g η z := by
  obtain ⟨p, C, C0, h⟩ := hf
  obtain ⟨q, D, D0, k⟩ := hg
  refine ⟨p + q, C + D, by positivity, fun η η' z => ?_⟩
  have := add_nonneg η.2.1 η'.2.1
  rw [add_sub_add_comm, add_mul, add_mul]
  exact (abs_add_le _ _).trans (add_le_add ((h η η' z).trans (up (by positivity) (by omega) z))
    ((k η η' z).trans (up (by positivity) (by omega) z)))

theorem UD.mul {f g : Eta → Z → ℝ} (hf : UD s f) (hg : UD s g) (bf : UB s f) (bg : UB s g) :
    UD s fun η z => f η z * g η z := by
  obtain ⟨p, C, C0, h⟩ := hf
  obtain ⟨q, D, D0, k⟩ := hg
  obtain ⟨p', C', C0', h'⟩ := UB.bd bf
  obtain ⟨q', D', D0', k'⟩ := UB.bd bg
  refine ⟨(p + q') + (p' + q), C * D' + C' * D, by positivity, fun η η' z => ?_⟩
  have e := add_nonneg η.2.1 η'.2.1
  have w1 := (w0 s z).le
  have : f η z * g η z - f η' z * g η' z = (f η z - f η' z) * g η z + f η' z * (g η z - g η' z) := by ring
  rw [this]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  calc _ ≤ (C * (η.1 + η'.1) * w s z ^ p) * (D' * w s z ^ q') + (C' * w s z ^ p') * (D * (η.1 + η'.1) * w s z ^ q) := by
        gcongr; exacts [h η η' z, k' η z, h' η' z, k η η' z]
    _ = (C * D' * (η.1 + η'.1)) * w s z ^ (p + q') + (C' * D * (η.1 + η'.1)) * w s z ^ (p' + q) := by ring
    _ ≤ (C * D' * (η.1 + η'.1)) * w s z ^ ((p + q') + (p' + q)) + (C' * D * (η.1 + η'.1)) * w s z ^ ((p + q') + (p' + q)) :=
        add_le_add (up (by positivity) (by omega) z) (up (by positivity) (by omega) z)
    _ = _ := by ring

theorem UD.const (f : Z → ℝ) : UD s fun _ z => f z := ⟨0, 0, le_rfl, fun η η' z => by simp⟩

theorem ud_eta : UD s fun (η : Eta) (_ : Z) => η.1 := ⟨0, 1, zero_le_one, fun η η' z => by
  have := η.2.1; have := η'.2.1
  rw [pow_zero, one_mul, mul_one, abs_le]; constructor <;> linarith⟩

theorem ub_const {c : Eta → ℝ} (h : ∀ η, |c η| ≤ 1) : UB s fun (η : Eta) (_ : Z) => c η :=
  ⟨0, 1, fun η => ⟨by fun_prop, fun z => by simpa using h η, by simp, by simp⟩⟩

theorem v_w (z : Z) : |z.2| ≤ w s z := by unfold w; linarith [abs_nonneg (s z.1)]

theorem mid_diff (η η' : Eta) (z : Z) : |mid η.1 z - mid η'.1 z| ≤ (η.1 + η'.1) * w s z := by
  have : mid η.1 z - mid η'.1 z = (η.1 - η'.1) / 2 * z.2 := by unfold mid; ring
  have a := η.2.1; have b := η'.2.1
  have w1 := (w0 s z).le
  rw [this, abs_mul]
  gcongr
  · rw [abs_le]; constructor <;> linarith
  · exact v_w z

theorem ud_smid (P : Pot L s s1 s2 s3 M) : UD s fun (η : Eta) (z : Z) => s (mid η.1 z) :=
  ⟨1, M, P.M0.le, fun η η' z => (P.lip _ _).trans (by
    rw [mul_assoc, pow_one]; have := P.M0; gcongr; exact mid_diff η η' z)⟩

theorem ud_s1mid (P : Pot L s s1 s2 s3 M) : UD s fun (η : Eta) (z : Z) => s1 (mid η.1 z) :=
  ⟨1, M, P.M0.le, fun η η' z => (P.lip1 _ _).trans (by
    rw [mul_assoc, pow_one]; have := P.M0; gcongr; exact mid_diff η η' z)⟩

theorem m3 (P : Pot L s s1 s2 s3 M) : Continuous s3 := by
  have M0 := P.M0
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε / M, by positivity, fun y hy => ?_⟩
  rw [Real.dist_eq] at hy ⊢
  calc _ ≤ M * |y - x| := P.l3 y x
    _ < M * (ε / M) := by gcongr
    _ = ε := by field_simp

theorem ud_Rm (P : Pot L s s1 s2 s3 M) {T : Eta → Z → ℝ} (h : UD s T) :
    UD s fun (η : Eta) (z : Z) => Rm s2 (mid η.1 z, T η z) := by
  obtain ⟨p, C, C0, h⟩ := h
  have M0 := P.M0
  refine ⟨p + 1, 4 * M * (1 + C), by positivity, fun η η' z => ?_⟩
  have e := add_nonneg η.2.1 η'.2.1
  have w1 := one_le_w s z
  refine ((rem_lb P (m3 P)).1.dist _ _).trans ?_
  have a : |mid η.1 z - mid η'.1 z| ≤ (η.1 + η'.1) * w s z ^ (p + 1) := (mid_diff η η' z).trans (by
    gcongr; exact le_self_pow₀ w1 (by omega))
  have b : |T η z - T η' z| ≤ C * (η.1 + η'.1) * w s z ^ (p + 1) :=
    (h η η' z).trans (up (by positivity) (by omega) z)
  have a0 : 0 ≤ (η.1 + η'.1) * w s z ^ (p + 1) := by positivity
  have b0 : 0 ≤ C * (η.1 + η'.1) * w s z ^ (p + 1) := by positivity
  have n : ‖((mid η.1 z, T η z) : ℝ × ℝ) - (mid η'.1 z, T η' z)‖ ≤ (1 + C) * ((η.1 + η'.1) * w s z ^ (p + 1)) := by
    rw [Prod.norm_def]
    refine max_le (a.trans ?_) (b.trans ?_) <;> nlinarith
  exact (mul_le_mul_of_nonneg_left n (by positivity)).trans_eq (by ring)

theorem ud_nv (P : Pot L s s1 s2 s3 M) : UD s fun (η : Eta) (z : Z) => nv s η.1 z :=
  (UD.const _).add (ud_eta.mul (ud_smid P) (ub_const abs_eta) (ub_s P))

theorem ud_chi (P : Pot L s s1 s2 s3 M) : UD s fun (η : Eta) (z : Z) => chi s η.1 z := by
  have g := ub_s P
  have h := ud_smid P
  have half : UD s fun (_ : Eta) (_ : Z) => (1 / 2 : ℝ) := UD.const _
  have bh : UB s fun (_ : Eta) (_ : Z) => (1 / 2 : ℝ) := ub_const (c := fun _ => 1 / 2) (by intro; norm_num [abs_le])
  have x := h.mul ((UD.const fun z : Z => z.2).add ((half.mul ud_eta bh (ub_const abs_eta)).mul h
    (bh.mul (ub_const abs_eta) P) g)) g (ub_v.add ((bh.mul (ub_const abs_eta) P).mul g P))
  obtain ⟨p, C, C0, k⟩ := x
  refine ⟨p, C, C0, fun η η' z => ?_⟩
  have := k η η' z
  simp only [chi]
  convert this using 3 <;> ring

theorem ud_vt (P : Pot L s s1 s2 s3 M) : UD s fun (η : Eta) (z : Z) => vt L s s1 s2 η.1 z := by
  have v := ub_v (s := s)
  have g := ub_s P
  have n := ub_nv P
  have dv : UD s fun (_ : Eta) (z : Z) => z.2 := UD.const _
  have dg := ud_smid P
  have dn := ud_nv P
  have e := ub_const (s := s) abs_eta
  have de := ud_eta (s := s)
  have c := fun (a : ℝ) (h : |a| ≤ 1) => ub_const (s := s) (c := fun _ => a) fun _ => h
  have dc := fun a : ℝ => UD.const (s := s) fun _ => a
  have h8 : |(1 / 8 : ℝ)| ≤ 1 := by norm_num [abs_le]
  have h8' : |(-(1 / 8) : ℝ)| ≤ 1 := by norm_num [abs_le]
  have h2 : |(1 / 2 : ℝ)| ≤ 1 := by norm_num [abs_le]
  have h2' : |(-(1 / 2) : ℝ)| ≤ 1 := by norm_num [abs_le]
  -- bounds of the pieces
  have bvg := v.mul g P
  have bgg := g.mul g P
  have begg := e.mul bgg P
  have dvg := dv.mul dg v g
  have dgg := dg.mul dg g g
  have degg := de.mul dgg e bgg
  have b1 := ub_s1 P
  have d1 := ud_s1mid P
  have bA := (bvg.add bvg).add begg
  have dA := (dvg.add dvg).add degg
  have r1 := ub_Rm P (T := fun η z => η.1 / 2 * nv s η.1 z) (C := 1 + 6 * M) fun η =>
    ((nv_lb P η).smul (η.1 / 2)).mono (mul_le_of_le_one_left (by have := P.M0; positivity) (abs_eta2 η))
  have r2 := ub_Rm P (T := fun η z => -(η.1 / 2) * z.2) (C := 1) fun η =>
    (snd_lb.smul (-(η.1 / 2))).mono (by rw [abs_neg, mul_one]; exact abs_eta2 η)
  have t1 : UD s fun (η : Eta) (z : Z) => η.1 / 2 * nv s η.1 z := by
    obtain ⟨p, C, C0, k⟩ := (((dc (1 / 2)).mul de (c _ h2) e).mul dn ((c _ h2).mul e P) n)
    exact ⟨p, C, C0, fun η η' z => by have := k η η' z; convert this using 3 <;> ring⟩
  have t2 : UD s fun (η : Eta) (z : Z) => -(η.1 / 2) * z.2 := by
    obtain ⟨p, C, C0, k⟩ := (((dc (-(1 / 2))).mul de (c _ h2') e).mul dv ((c _ h2').mul e P) v)
    exact ⟨p, C, C0, fun η η' z => by have := k η η' z; convert this using 3 <;> ring⟩
  have dr1 := ud_Rm P t1
  have dr2 := ud_Rm P t2
  have bn3 := (n.mul n P).mul n P
  have dn3 := (dn.mul dn n n).mul dn (n.mul n P) n
  have bv3 := (v.mul v P).mul v P
  have dv3 := (dv.mul dv v v).mul dv (v.mul v P) v
  have x := (((dc (-(1 / 8))).mul (d1.mul dA b1 bA) (c _ h8') (b1.mul bA P)).add
    ((dc (1 / 8)).mul ((dn3.mul dr1 bn3 r1).add (dv3.mul dr2 bv3 r2)) (c _ h8) ((bn3.mul r1 P).add (bv3.mul r2 P))))
  have y : UD s fun (η : Eta) (z : Z) => ths s s1 s2 η.1 z := by
    obtain ⟨p, C, C0, k⟩ := x
    exact ⟨p, C, C0, fun η η' z => by have := k η η' z; simp only [ths]; convert this using 3 <;> ring⟩
  obtain ⟨p, C, C0, k⟩ := ud_chi P
  refine y.add ⟨p, |kap L s / 12| * C, by positivity, fun η η' z => ?_⟩
  rw [← mul_sub, abs_mul, abs_neg, mul_assoc, mul_assoc, ← mul_assoc C]
  gcongr; exact k η η' z

/-! ### Paths -/

theorem sum_Q (s : ℝ → ℝ) (η : ℝ) (n : ℕ) (z : Z) :
    ∑ j ∈ range n, η • Q s η ((S s η)^[j] z) = (S s η)^[n] z - z := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, Function.iterate_succ_apply', S_eq]; abel

/-- The path at time `t`. -/
noncomputable def pa (s : ℝ → ℝ) (η : Eta) (z : Z) (t : ℝ) : Z := (S s η.1)^[⌊t / η.1⌋₊] z

theorem fl_le {η t Θ : ℝ} (h0 : 0 < η) (ht : t ∈ Set.Icc 0 Θ) {j : ℕ} (hj : j ≤ ⌊t / η⌋₊) : (j : ℝ) * η ≤ Θ := by
  have a := Nat.floor_le (div_nonneg ht.1 h0.le)
  rw [le_div_iff₀ h0] at a
  have : (j : ℝ) ≤ ⌊t / η⌋₊ := by exact_mod_cast hj
  nlinarith [ht.2]

theorem path_diff (P : Pot L s s1 s2 s3 M) (Θ : ℝ) : ∃ C, 0 ≤ C ∧ ∀ (η η' : Eta) (z : Z), 0 < η.1 → 0 < η'.1 →
    ∀ t ∈ Set.Icc 0 Θ, ‖pa s η z t - pa s η' z t‖ ≤ C * (η.1 + η'.1) * w s z := by
  have M0 := P.M0
  obtain ⟨E, E1, hE⟩ := iter_unif P Θ
  refine ⟨2 * ((2 * M * E) + |Θ| * (2 * M * E)) * exp (2 * (6 * M + 1) * Θ), by positivity, fun η η' z h0 h0' => ?_⟩
  have w1 := (w0 s z).le
  have bQ : ∀ η : Eta, 0 < η.1 → ∀ t ∈ Set.Icc 0 Θ, ∀ j ≤ ⌊t / η.1⌋₊, ‖Q s η.1 ((S s η.1)^[j] z)‖ ≤ 2 * M * E * w s z :=
    fun η h0 t ht j hj => (norm_Q P η.2.1 η.2.2 _).trans (by
      have := (hE η.1 j η.2.1 η.2.2 (fl_le h0 ht hj)).2 z
      calc _ ≤ 2 * M * (E * w s z) := by gcongr
        _ = _ := by ring)
  have rep : ∀ η : Eta, 0 < η.1 → ∀ t ∈ Set.Icc 0 Θ,
      ‖(∫ r in (0 : ℝ)..t, Q s η.1 (pa s η z r)) - (pa s η z t - z)‖ ≤ η.1 * (2 * M * E * w s z) := fun η h0 t ht => by
    have := sum_int (g := fun j => Q s η.1 ((S s η.1)^[j] z)) h0 ht.1 (bQ η h0 t ht)
    rw [sum_Q] at this
    exact this
  have iQ : ∀ η : Eta, 0 < η.1 → ∀ t ∈ Set.Icc 0 Θ, IntervalIntegrable (fun r => Q s η.1 (pa s η z r)) volume 0 t :=
    fun η h0 t ht => int_step (g := fun j => Q s η.1 ((S s η.1)^[j] z)) h0 ht.1 (bQ η h0 t ht)
  have near : ∀ η : Eta, 0 < η.1 → ∀ t ∈ Set.Icc 0 Θ, ‖pa s η z t - z‖ ≤ (1 + |Θ|) * (2 * M * E * w s z) := fun η h0 t ht => by
    unfold pa
    rw [← sum_Q]
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ _j ∈ range ⌊t / η.1⌋₊, η.1 * (2 * M * E * w s z) := by
          refine sum_le_sum fun j hj => ?_
          rw [norm_smul, norm_eq_abs, abs_of_pos h0]
          gcongr; exact bQ η h0 t ht j (mem_range.mp hj).le
      _ = (⌊t / η.1⌋₊ * η.1) * (2 * M * E * w s z) := by rw [sum_const, card_range, nsmul_eq_mul]; ring
      _ ≤ _ := by gcongr; linarith [fl_le h0 ht le_rfl, le_abs_self Θ]
  have ip : ∀ η : Eta, 0 < η.1 → ∀ t ∈ Set.Icc 0 Θ, IntervalIntegrable (fun r => pa s η z r) volume 0 t := fun η h0 t ht =>
    int_step (g := fun j => (S s η.1)^[j] z) (B := (1 + |Θ|) * (2 * M * E * w s z) + ‖z‖) h0 ht.1 fun j hj => by
      have j0 : (j : ℝ) * η.1 ∈ Set.Icc 0 Θ := ⟨by positivity, fl_le h0 ht hj⟩
      have := near η h0 _ j0
      have e : pa s η z (j * η.1) = (S s η.1)^[j] z := by
        unfold pa; rw [mul_div_cancel_right₀ _ h0.ne', Nat.floor_natCast]
      rw [e] at this
      have := norm_add_le ((S s η.1)^[j] z - z) z
      rw [sub_add_cancel] at this
      linarith
  have g := vgron (Δ := fun t => ‖pa s η z t - pa s η' z t‖) (a := ((2 * M * E) + |Θ| * (2 * M * E)) * (η.1 + η'.1) * w s z)
    (C := 6 * M + 1) (B := 2 * ((1 + |Θ|) * (2 * M * E * w s z))) (T := Θ) (by positivity) (by positivity) (by positivity)
    (fun t ht => by
      have : pa s η z t - pa s η' z t = (pa s η z t - z) - (pa s η' z t - z) := by abel
      rw [this]; refine (norm_sub_le _ _).trans ?_
      linarith [near η h0 t ht, near η' h0' t ht])
    (fun t ht => ((ip η h0 t ht).sub (ip η' h0' t ht)).norm) (fun t ht => by
      have a := rep η h0 t ht
      have b := rep η' h0' t ht
      have dQ : ∀ r ∈ Set.Icc 0 t, ‖Q s η.1 (pa s η z r) - Q s η'.1 (pa s η' z r)‖ ≤
          (6 * M + 1) * ‖pa s η z r - pa s η' z r‖ + 2 * M * E * (η.1 + η'.1) * w s z := fun r hr => by
        have hr' : r ∈ Set.Icc 0 Θ := ⟨hr.1, hr.2.trans ht.2⟩
        have x1 := (Q_lb P η.2.1 η.2.2).dist (pa s η z r) (pa s η' z r)
        obtain ⟨y, hy⟩ : ∃ y, y = pa s η' z r := ⟨_, rfl⟩
        have wy : w s y ≤ E * w s z := by
          rw [hy]; exact (hE η'.1 _ η'.2.1 η'.2.2 (fl_le h0' hr' le_rfl)).2 z
        rw [← hy] at x1 ⊢
        have x2 : ‖Q s η.1 y - Q s η'.1 y‖ ≤ 2 * M * (η.1 + η'.1) * w s y := by
          have wy0 := (w0 s y).le
          have M1 := P.M1
          have ds : |s (mid η.1 y) - s (mid η'.1 y)| ≤ M * ((η.1 + η'.1) * w s y) :=
            (P.lip _ _).trans (by gcongr; exact mid_diff η η' y)
          have sb := abs_smid P η'.2.1 η'.2.2 y
          have e0 : 0 ≤ (η.1 + η'.1) * w s y := by positivity
          rw [Prod.norm_def]
          refine max_le ?_ ?_
          · change |y.2 + η.1 / 2 * s (mid η.1 y) - (y.2 + η'.1 / 2 * s (mid η'.1 y))| ≤ _
            have : y.2 + η.1 / 2 * s (mid η.1 y) - (y.2 + η'.1 / 2 * s (mid η'.1 y)) =
                η.1 / 2 * (s (mid η.1 y) - s (mid η'.1 y)) + (η.1 - η'.1) / 2 * s (mid η'.1 y) := by ring
            rw [this]
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < η.1 / 2)]
            have h1 := η.2.2
            have q : |(η.1 - η'.1) / 2| ≤ (η.1 + η'.1) / 2 := by rw [abs_le]; constructor <;> linarith
            calc _ ≤ 1 / 2 * (M * ((η.1 + η'.1) * w s y)) + (η.1 + η'.1) / 2 * (M * w s y) := by gcongr
              _ = M * ((η.1 + η'.1) * w s y) := by ring
              _ ≤ _ := by nlinarith
          · change |s (mid η.1 y) - s (mid η'.1 y)| ≤ _
            refine ds.trans ?_
            nlinarith
        have x3 : 2 * M * (η.1 + η'.1) * w s y ≤ 2 * M * E * (η.1 + η'.1) * w s z := by
          calc _ ≤ 2 * M * (η.1 + η'.1) * (E * w s z) := by gcongr
            _ = _ := by ring
        have := norm_add_le (Q s η.1 (pa s η z r) - Q s η.1 y) (Q s η.1 y - Q s η'.1 y)
        rw [sub_add_sub_cancel] at this
        linarith
      have I : ‖(∫ r in (0 : ℝ)..t, Q s η.1 (pa s η z r)) - ∫ r in (0 : ℝ)..t, Q s η'.1 (pa s η' z r)‖ ≤
          (6 * M + 1) * (∫ r in (0 : ℝ)..t, ‖pa s η z r - pa s η' z r‖) + 2 * M * E * (η.1 + η'.1) * w s z * t := by
        rw [← intervalIntegral.integral_sub (iQ η h0 t ht) (iQ η' h0' t ht)]
        refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans ?_
        have ii := ((ip η h0 t ht).sub (ip η' h0' t ht)).norm
        have := intervalIntegral.integral_mono_on ht.1 ((iQ η h0 t ht).sub (iQ η' h0' t ht)).norm
          ((ii.const_mul (6 * M + 1)).add (intervalIntegrable_const (c := 2 * M * E * (η.1 + η'.1) * w s z))) dQ
        refine this.trans_eq ?_
        rw [intervalIntegral.integral_add (ii.const_mul _) intervalIntegrable_const, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const]
        simp only [sub_zero, smul_eq_mul]; ring
      have T1 : 2 * M * E * (η.1 + η'.1) * w s z * t ≤ 2 * M * E * (η.1 + η'.1) * w s z * |Θ| := by
        gcongr; exact ht.2.trans (le_abs_self _)
      have e : pa s η z t - pa s η' z t = ((∫ r in (0 : ℝ)..t, Q s η.1 (pa s η z r)) - ∫ r in (0 : ℝ)..t, Q s η'.1 (pa s η' z r)) -
          ((∫ r in (0 : ℝ)..t, Q s η.1 (pa s η z r)) - (pa s η z t - z)) +
          ((∫ r in (0 : ℝ)..t, Q s η'.1 (pa s η' z r)) - (pa s η' z t - z)) := by abel
      have := (norm_add_le _ _).trans (add_le_add_left (norm_sub_le
        ((∫ r in (0 : ℝ)..t, Q s η.1 (pa s η z r)) - ∫ r in (0 : ℝ)..t, Q s η'.1 (pa s η' z r))
        ((∫ r in (0 : ℝ)..t, Q s η.1 (pa s η z r)) - (pa s η z t - z)))
          ‖(∫ r in (0 : ℝ)..t, Q s η'.1 (pa s η' z r)) - (pa s η' z t - z)‖)
      rw [← e] at this
      linarith)
  intro t ht
  refine (g t ht).trans_eq (by ring)

end RTS.StepLimit
