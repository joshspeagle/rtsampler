import RTS.Dynamics.ProductTargets.ProductScoreMoments

/-!
# The leapfrog map of one coordinate and functions of controlled growth (paper: `thm:product`)

`S η` is one drift-kick-drift step of a coordinate `(x, v)`. Its iterates up to a fixed time have bounded first
derivatives with a bounded Lipschitz constant. `GB p C f`: `f` and its derivative grow at most like
`C (1 + |v| + |s x|)^p`, and the derivative is Lipschitz with a constant of this growth.
-/

open Real

namespace RTS.LeapMap

open ScoreMoments

abbrev Z := ℝ × ℝ

variable {L s s1 s2 s3 : ℝ → ℝ} {M : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The growth function. -/
def w (s : ℝ → ℝ) (z : Z) : ℝ := 1 + |z.2| + |s z.1|

theorem one_le_w (s : ℝ → ℝ) (z : Z) : 1 ≤ w s z := by unfold w; have := abs_nonneg z.2; have := abs_nonneg (s z.1); linarith

theorem w0 (s : ℝ → ℝ) (z : Z) : 0 < w s z := by linarith [one_le_w s z]

noncomputable def mid (η : ℝ) (z : Z) : ℝ := z.1 + η / 2 * z.2
noncomputable def nv (s : ℝ → ℝ) (η : ℝ) (z : Z) : ℝ := z.2 + η * s (mid η z)
/-- One leapfrog step. -/
noncomputable def S (s : ℝ → ℝ) (η : ℝ) (z : Z) : Z := (mid η z + η / 2 * nv s η z, nv s η z)

/-- Bounded derivative with a bounded Lipschitz constant. -/
structure LB (C : ℝ) (T : Z → F) : Prop where
  diff : Differentiable ℝ T
  b : ∀ z, ‖fderiv ℝ T z‖ ≤ C
  l : ∀ z z', ‖fderiv ℝ T z - fderiv ℝ T z'‖ ≤ C * ‖z - z'‖

theorem LB.nonneg {C : ℝ} {T : Z → F} (h : LB C T) : 0 ≤ C := (norm_nonneg _).trans (h.b 0)

theorem LB.dist {C : ℝ} {T : Z → F} (h : LB C T) (z z' : Z) : ‖T z - T z'‖ ≤ C * ‖z - z'‖ :=
  Convex.norm_image_sub_le_of_norm_fderiv_le (fun x _ => h.diff x) (fun x _ => h.b x) convex_univ
    (Set.mem_univ z') (Set.mem_univ z)

theorem LB.mono {C D : ℝ} {T : Z → F} (h : LB C T) (hD : C ≤ D) : LB D T :=
  ⟨h.diff, fun z => (h.b z).trans hD, fun z z' => (h.l z z').trans (by gcongr)⟩

/-- The increment `S z - z` divided by `η`. -/
noncomputable def Q (s : ℝ → ℝ) (η : ℝ) (z : Z) : Z := (z.2 + η / 2 * s (mid η z), s (mid η z))

theorem S_eq (s : ℝ → ℝ) (η : ℝ) (z : Z) : S s η z = z + η • Q s η z := by
  ext
  · simp [S, Q, nv, mid]; ring
  · simp [S, Q, nv]

abbrev fst' : Z →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
abbrev snd' : Z →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ

theorem n1 : ‖(fst' : Z →L[ℝ] ℝ)‖ ≤ 1 := ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ
theorem n2 : ‖(snd' : Z →L[ℝ] ℝ)‖ ≤ 1 := ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ

theorem hasFDerivAt_mid (η : ℝ) (z : Z) : HasFDerivAt (mid η) (fst' + (η / 2) • snd') z := by
  have a : HasFDerivAt (fun z : Z => z.1) fst' z := hasFDerivAt_fst
  have b : HasFDerivAt (fun z : Z => z.2) snd' z := hasFDerivAt_snd
  exact a.add (b.const_mul (η / 2))

theorem norm_dmid {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) : ‖(fst' + (η / 2) • snd' : Z →L[ℝ] ℝ)‖ ≤ 2 := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_eq_abs, abs_of_nonneg (by linarith)]
  nlinarith [n1, n2, norm_nonneg (snd' : Z →L[ℝ] ℝ)]

theorem mid_lb {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) : LB 2 (mid η) := by
  refine ⟨fun z => (hasFDerivAt_mid η z).differentiableAt, fun z => ?_, fun z z' => ?_⟩
  · rw [(hasFDerivAt_mid η z).fderiv]; exact norm_dmid h0 h1
  · rw [(hasFDerivAt_mid η z).fderiv, (hasFDerivAt_mid η z').fderiv, sub_self, norm_zero]; positivity

/-- A function of one variable with bounded derivative after a map of class `LB`. -/
theorem LB.scalar {C D : ℝ} {T : Z → ℝ} (h : LB C T) {q q' : ℝ → ℝ} (hq : ∀ x, HasDerivAt q (q' x) x) (hD : 0 ≤ D)
    (b : ∀ x, |q' x| ≤ D) (l : ∀ x y, |q' x - q' y| ≤ D * |x - y|) :
    LB (D * C + D * C * C) fun z => q (T z) := by
  have C0 := h.nonneg
  have d : ∀ z, HasFDerivAt (fun z => q (T z)) (q' (T z) • fderiv ℝ T z) z := fun z =>
    (hq (T z)).comp_hasFDerivAt z (h.diff z).hasFDerivAt
  refine ⟨fun z => (d z).differentiableAt, fun z => ?_, fun z z' => ?_⟩
  · rw [(d z).fderiv, norm_smul, norm_eq_abs]
    calc _ ≤ D * C := by gcongr; exacts [b _, h.b z]
      _ ≤ _ := by have : 0 ≤ D * C * C := by positivity
                  linarith
  · rw [(d z).fderiv, (d z').fderiv]
    have e : q' (T z) • fderiv ℝ T z - q' (T z') • fderiv ℝ T z' =
        q' (T z) • (fderiv ℝ T z - fderiv ℝ T z') + (q' (T z) - q' (T z')) • fderiv ℝ T z' := by module
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, norm_eq_abs, norm_eq_abs]
    have k := h.dist z z'
    rw [norm_eq_abs] at k
    calc _ ≤ D * (C * ‖z - z'‖) + D * (C * ‖z - z'‖) * C := by
          gcongr
          exacts [b _, h.l z z', (l _ _).trans (by gcongr), h.b z']
      _ = _ := by ring

theorem LB.add {C D : ℝ} {T U : Z → F} (h : LB C T) (k : LB D U) : LB (C + D) fun z => T z + U z := by
  have d : ∀ z, HasFDerivAt (fun z => T z + U z) (fderiv ℝ T z + fderiv ℝ U z) z := fun z =>
    (h.diff z).hasFDerivAt.add (k.diff z).hasFDerivAt
  refine ⟨fun z => (d z).differentiableAt, fun z => ?_, fun z z' => ?_⟩
  · rw [(d z).fderiv]; exact (norm_add_le _ _).trans (add_le_add (h.b z) (k.b z))
  · rw [(d z).fderiv, (d z').fderiv, add_sub_add_comm, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h.l z z') (k.l z z'))

theorem LB.smul {C : ℝ} {T : Z → F} (h : LB C T) (c : ℝ) : LB (|c| * C) fun z => c • T z := by
  have d : ∀ z, HasFDerivAt (fun z => c • T z) (c • fderiv ℝ T z) z := fun z => (h.diff z).hasFDerivAt.const_smul c
  refine ⟨fun z => (d z).differentiableAt, fun z => ?_, fun z z' => ?_⟩
  · rw [(d z).fderiv, norm_smul, norm_eq_abs]; gcongr; exact h.b z
  · have e : c • fderiv ℝ T z - c • fderiv ℝ T z' = c • (fderiv ℝ T z - fderiv ℝ T z') := by module
    rw [(d z).fderiv, (d z').fderiv, e, norm_smul, norm_eq_abs, mul_assoc]; gcongr; exact h.l z z'

theorem LB.prod {C : ℝ} {T U : Z → ℝ} (h : LB C T) (k : LB C U) : LB C fun z => (T z, U z) := by
  have d : ∀ z, HasFDerivAt (fun z => (T z, U z)) ((fderiv ℝ T z).prod (fderiv ℝ U z)) z := fun z =>
    (h.diff z).hasFDerivAt.prodMk (k.diff z).hasFDerivAt
  refine ⟨fun z => (d z).differentiableAt, fun z => ?_, fun z z' => ?_⟩
  · rw [(d z).fderiv, ContinuousLinearMap.opNorm_prod]; exact max_le (h.b z) (k.b z)
  · rw [(d z).fderiv, (d z').fderiv]
    have e : (fderiv ℝ T z).prod (fderiv ℝ U z) - (fderiv ℝ T z').prod (fderiv ℝ U z') =
        (fderiv ℝ T z - fderiv ℝ T z').prod (fderiv ℝ U z - fderiv ℝ U z') := by ext <;> simp
    rw [e, ContinuousLinearMap.opNorm_prod]; exact max_le (h.l z z') (k.l z z')

theorem snd_lb : LB 1 fun z : Z => z.2 := by
  have d : ∀ z : Z, HasFDerivAt (fun z : Z => z.2) snd' z := fun z => hasFDerivAt_snd
  refine ⟨fun z => (d z).differentiableAt, fun z => ?_, fun z z' => ?_⟩
  · rw [(d z).fderiv]; exact n2
  · rw [(d z).fderiv, (d z').fderiv, sub_self, norm_zero]; positivity

theorem smid_lb (P : Pot L s s1 s2 s3 M) {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) : LB (6 * M) fun z => s (mid η z) :=
  ((mid_lb h0 h1).scalar P.d1 P.M0.le P.b1 P.lip1).mono (by linarith)

theorem Q_lb (P : Pot L s s1 s2 s3 M) {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) : LB (6 * M + 1) (Q s η) := by
  have M0 := P.M0
  have a := smid_lb P h0 h1
  have b := (snd_lb.add (a.smul (η / 2))).mono (D := 6 * M + 1) (by rw [abs_of_nonneg (by linarith)]; nlinarith)
  exact b.prod (a.mono (by linarith))

theorem abs_smid (P : Pot L s s1 s2 s3 M) {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) (z : Z) : |s (mid η z)| ≤ M * w s z := by
  have M1 := P.M1
  have a := P.lip (mid η z) z.1
  have e : mid η z - z.1 = η / 2 * z.2 := by unfold mid; ring
  rw [e, abs_mul, abs_of_nonneg (by linarith : 0 ≤ η / 2)] at a
  have b := abs_sub_abs_le_abs_sub (s (mid η z)) (s z.1)
  have v0 := abs_nonneg z.2
  have s0 := abs_nonneg (s z.1)
  unfold w
  have : M * (η / 2 * |z.2|) ≤ M * |z.2| := by gcongr; nlinarith
  nlinarith

theorem norm_Q (P : Pot L s s1 s2 s3 M) {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) (z : Z) : ‖Q s η z‖ ≤ 2 * M * w s z := by
  have M1 := P.M1
  have a := abs_smid P h0 h1 z
  have w1 := one_le_w s z
  have : |z.2| ≤ w s z := by unfold w; have := abs_nonneg (s z.1); linarith
  refine max_le ?_ ?_
  · change |z.2 + η / 2 * s (mid η z)| ≤ _
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ η / 2)]
    have : η / 2 * |s (mid η z)| ≤ 1 * |s (mid η z)| := by gcongr; linarith
    nlinarith
  · change |s (mid η z)| ≤ _
    nlinarith

theorem w_lip (P : Pot L s s1 s2 s3 M) (z z' : Z) : w s z' ≤ w s z + 2 * M * ‖z' - z‖ := by
  have M1 := P.M1
  have a := P.lip z'.1 z.1
  have b := abs_sub_abs_le_abs_sub (s z'.1) (s z.1)
  have c := abs_sub_abs_le_abs_sub z'.2 z.2
  have d1 : |z'.1 - z.1| ≤ ‖z' - z‖ := norm_fst_le (z' - z)
  have d2 : |z'.2 - z.2| ≤ ‖z' - z‖ := norm_snd_le (z' - z)
  have := norm_nonneg (z' - z)
  unfold w
  have : M * |z'.1 - z.1| ≤ M * ‖z' - z‖ := by gcongr
  nlinarith

/-- The rate of growth of one step. -/
noncomputable def cc (M : ℝ) : ℝ := 4 * M ^ 2 + 6 * M + 1

theorem w_S (P : Pot L s s1 s2 s3 M) {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) (z : Z) :
    w s (S s η z) ≤ (1 + cc M * η) * w s z := by
  have M1 := P.M1
  have a := w_lip P z (S s η z)
  rw [S_eq, add_sub_cancel_left, norm_smul, norm_eq_abs, abs_of_nonneg h0, ← S_eq] at a
  have b := norm_Q P h0 h1 z
  have w1 := w0 s z
  have : 2 * M * (η * ‖Q s η z‖) ≤ 2 * M * (η * (2 * M * w s z)) := by gcongr
  have q : 0 ≤ (6 * M + 1) * η * w s z := by positivity
  unfold cc
  nlinarith

/-- **Iterates of the leapfrog step.** -/
theorem iter (P : Pot L s s1 s2 s3 M) {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) (n : ℕ) :
    Differentiable ℝ (S s η)^[n] ∧ (∀ z, ‖fderiv ℝ (S s η)^[n] z‖ ≤ (1 + cc M * η) ^ n) ∧
    (∀ z z', ‖fderiv ℝ (S s η)^[n] z - fderiv ℝ (S s η)^[n] z'‖ ≤
      n * (cc M * η) * ((1 + cc M * η) ^ n) ^ 2 * ‖z - z'‖) ∧
    ∀ z, w s ((S s η)^[n] z) ≤ (1 + cc M * η) ^ n * w s z := by
  have M1 := P.M1
  obtain ⟨c, hc⟩ : ∃ c, c = cc M := ⟨_, rfl⟩
  have c0 : 0 ≤ c := by rw [hc]; unfold cc; positivity
  rw [← hc]
  have q := Q_lb P h0 h1
  have cQ : 6 * M + 1 ≤ c := by rw [hc]; unfold cc; nlinarith [sq_nonneg M]
  have dS : ∀ z, HasFDerivAt (S s η) (ContinuousLinearMap.id ℝ Z + η • fderiv ℝ (Q s η) z) z := fun z => by
    have := (hasFDerivAt_id z).add ((q.diff z).hasFDerivAt.const_smul η)
    exact this.congr_of_eventuallyEq (.of_forall fun z => S_eq s η z)
  have r1 : 1 ≤ 1 + c * η := by nlinarith [mul_nonneg c0 h0]
  have nS : ∀ z, ‖ContinuousLinearMap.id ℝ Z + η • fderiv ℝ (Q s η) z‖ ≤ 1 + c * η := fun z => by
    refine (norm_add_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le ?_)
    rw [norm_smul, norm_eq_abs, abs_of_nonneg h0, mul_comm]
    gcongr; exact (q.b z).trans cQ
  induction n with
  | zero =>
    refine ⟨differentiable_id, fun z => ?_, fun z z' => ?_, fun z => by simp⟩
    · simp only [Function.iterate_zero, pow_zero, fderiv_id]; exact ContinuousLinearMap.norm_id_le
    · simp only [Function.iterate_zero, fderiv_id, sub_self, norm_zero]; positivity
  | succ n ih =>
    obtain ⟨d, b, l, g⟩ := ih
    obtain ⟨A, hA⟩ : ∃ A, A = (1 + c * η) ^ n := ⟨_, rfl⟩
    have A1 : 1 ≤ A := by rw [hA]; exact one_le_pow₀ r1
    rw [← hA] at b l g
    let T := (S s η)^[n]
    have D : ∀ z, HasFDerivAt (S s η)^[n + 1]
        ((ContinuousLinearMap.id ℝ Z + η • fderiv ℝ (Q s η) (T z)).comp (fderiv ℝ T z)) z := fun z => by
      rw [Function.iterate_succ']
      exact (dS (T z)).comp z (d z).hasFDerivAt
    have lT : ∀ z z', ‖T z - T z'‖ ≤ A * ‖z - z'‖ := fun z z' =>
      Convex.norm_image_sub_le_of_norm_fderiv_le (fun x _ => d x) (fun x _ => b x) convex_univ
        (Set.mem_univ z') (Set.mem_univ z)
    rw [pow_succ, ← hA]
    refine ⟨fun z => (D z).differentiableAt, fun z => ?_, fun z z' => ?_, fun z => ?_⟩
    · rw [(D z).fderiv]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      rw [mul_comm]
      exact mul_le_mul (b z) (nS _) (norm_nonneg _) (by linarith)
    · rw [(D z).fderiv, (D z').fderiv]
      have e : (ContinuousLinearMap.id ℝ Z + η • fderiv ℝ (Q s η) (T z)).comp (fderiv ℝ T z) -
          (ContinuousLinearMap.id ℝ Z + η • fderiv ℝ (Q s η) (T z')).comp (fderiv ℝ T z') =
          (ContinuousLinearMap.id ℝ Z + η • fderiv ℝ (Q s η) (T z)).comp (fderiv ℝ T z - fderiv ℝ T z') +
          (η • (fderiv ℝ (Q s η) (T z) - fderiv ℝ (Q s η) (T z'))).comp (fderiv ℝ T z') := by
        ext <;> simp <;> ring
      rw [e]
      refine (norm_add_le _ _).trans ((add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
        (ContinuousLinearMap.opNorm_comp_le _ _)).trans ?_)
      rw [norm_smul, norm_eq_abs, abs_of_nonneg h0]
      have k1 : ‖fderiv ℝ (Q s η) (T z) - fderiv ℝ (Q s η) (T z')‖ ≤ c * (A * ‖z - z'‖) :=
        (q.l _ _).trans (by gcongr; exact lT z z')
      have N := norm_nonneg (z - z')
      calc _ ≤ (1 + c * η) * (n * (c * η) * A ^ 2 * ‖z - z'‖) + η * (c * (A * ‖z - z'‖)) * A := by
            gcongr
            exacts [nS _, l z z', b z']
        _ = (n * (1 + c * η) + 1) * (c * η * A ^ 2 * ‖z - z'‖) := by ring
        _ ≤ ((n + 1) * (1 + c * η) ^ 2) * (c * η * A ^ 2 * ‖z - z'‖) := by
            have cn : 0 ≤ c * η := by positivity
            gcongr
            have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
            have r2 : 1 + c * η ≤ (1 + c * η) ^ 2 := by nlinarith
            nlinarith
        _ = _ := by push_cast; ring
    · rw [Function.iterate_succ_apply']
      calc _ ≤ (1 + c * η) * w s (T z) := by rw [hc]; exact w_S P h0 h1 _
        _ ≤ (1 + c * η) * (A * w s z) := by gcongr; exact g z
        _ = _ := by ring

/-- Uniform bounds up to time `Θ`. -/
theorem iter_unif (P : Pot L s s1 s2 s3 M) (Θ : ℝ) : ∃ C, 1 ≤ C ∧ ∀ (η : ℝ) (n : ℕ), 0 ≤ η → η ≤ 1 → n * η ≤ Θ →
    LB C (S s η)^[n] ∧ ∀ z, w s ((S s η)^[n] z) ≤ C * w s z := by
  have M0 := P.M0
  have c0 : 0 ≤ cc M := by unfold cc; positivity
  refine ⟨exp (cc M * |Θ|) + cc M * |Θ| * exp (cc M * |Θ|) ^ 2, ?_, fun η n h0 h1 hn => ?_⟩
  · have := one_le_exp (by positivity : 0 ≤ cc M * |Θ|)
    have : 0 ≤ cc M * |Θ| * exp (cc M * |Θ|) ^ 2 := by positivity
    linarith
  obtain ⟨d, b, l, g⟩ := iter P h0 h1 n
  have hn' : n * η ≤ |Θ| := hn.trans (le_abs_self _)
  have p : (1 + cc M * η) ^ n ≤ exp (cc M * |Θ|) := by
    have : 1 + cc M * η ≤ exp (cc M * η) := by linarith [add_one_le_exp (cc M * η)]
    refine (pow_le_pow_left₀ (by positivity) this n).trans ?_
    rw [← exp_nat_mul]
    refine exp_le_exp.mpr ?_
    calc _ = cc M * (n * η) := by ring
      _ ≤ _ := by gcongr
  have q0 : 0 ≤ cc M * |Θ| * exp (cc M * |Θ|) ^ 2 := by positivity
  refine ⟨⟨d, fun z => (b z).trans (by linarith), fun z z' => (l z z').trans ?_⟩, fun z => (g z).trans ?_⟩
  · gcongr
    calc _ = cc M * (n * η) * ((1 + cc M * η) ^ n) ^ 2 := by ring
      _ ≤ cc M * |Θ| * exp (cc M * |Θ|) ^ 2 := by gcongr
      _ ≤ _ := by have := exp_pos (cc M * |Θ|); linarith
  · have := w0 s z
    gcongr; linarith

end RTS.LeapMap
