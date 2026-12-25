import RTS.Dynamics.ProductTargets.CoupledStepExpansion

/-!
# The functions averaged over the coordinates (paper: `thm:product`)

Six functions of one coordinate enter the energy error through their averages. Each has controlled growth and is Lipschitz at
distances below `w`, uniformly over step sizes and step numbers with `n η ≤ Θ`.
-/

open Real MeasureTheory Measure ProbabilityTheory Finset

namespace RTS.PairFam

open ScoreMoments LeapMap LeapFun StepFun PairLaw PairMeans Corrector KickStep Coarse StepExpand

variable {L s s1 s2 s3 : ℝ → ℝ} {M : ℝ}

structure GrL (s : ℝ → ℝ) (p : ℕ) (C : ℝ) (f : Z → ℝ) : Prop where
  m : Measurable f
  b : ∀ z, |f z| ≤ C * w s z ^ p
  l : ∀ z z', ‖z' - z‖ ≤ w s z → |f z' - f z| ≤ C * w s z ^ p * ‖z' - z‖

theorem GrL.nonneg {p : ℕ} {C : ℝ} {f : Z → ℝ} (h : GrL s p C f) : 0 ≤ C :=
  nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (h.b 0)) (pow_pos (w0 s 0) p)

theorem GrL.mono {p q : ℕ} {C D : ℝ} {f : Z → ℝ} (h : GrL s p C f) (hp : p ≤ q) (hC : C ≤ D) : GrL s q D f := by
  have D0 := h.nonneg.trans hC
  have a : ∀ z, C * w s z ^ p ≤ D * w s z ^ q := fun z =>
    mul_le_mul hC (pow_le_pow_right₀ (one_le_w s z) hp) (pow_nonneg (w0 s z).le _) D0
  exact ⟨h.m, fun z => (h.b z).trans (a z), fun z z' hz =>
    (h.l z z' hz).trans (mul_le_mul_of_nonneg_right (a z) (norm_nonneg _))⟩

theorem of_gb (P : Pot L s s1 s2 s3 M) {p : ℕ} {C : ℝ} {f : Z → ℝ} (h : GB s p C f) : GrL s p (C * BB M ^ p) f := by
  have C0 := h.nonneg
  have b1 : 1 ≤ BB M ^ p := one_le_pow₀ (BB1 P)
  refine ⟨gb_meas h, fun z => (h.b0 z).trans ?_, fun z z' hz => h.dist P hz⟩
  have := (w0 s z).le
  gcongr
  exact le_mul_of_one_le_right C0 b1

/-- Derivative in the velocity along a function `g`. -/
theorem gl_dv (P : Pot L s s1 s2 s3 M) {p q : ℕ} {C D : ℝ} {f g : Z → ℝ} (h : GB s p C f) (k : GrL s q D g) :
    GrL s (p + q) (C * D * (1 + BB M ^ q)) fun z => fderiv ℝ f z (0, g z) := by
  have C0 := h.nonneg
  have D0 := k.nonneg
  have B1 := BB1 P
  have bq : 1 ≤ BB M ^ q := one_le_pow₀ B1
  have e : ∀ z, fderiv ℝ f z (0, g z) = g z * fderiv ℝ f z (0, 1) := fun z => by
    have : ((0, g z) : Z) = g z • (0, 1) := by simp
    rw [this, _root_.map_smul, smul_eq_mul]
  have n01 : ‖((0, 1) : Z)‖ = 1 := by simp [Prod.norm_def]
  have ap : ∀ T : Z →L[ℝ] ℝ, |T (0, 1)| ≤ ‖T‖ := fun T => by
    refine (T.le_opNorm _).trans ?_
    rw [n01, mul_one]
  simp only [e]
  refine ⟨k.m.mul (measurable_fderiv_apply_const ℝ f (0, 1)), fun z => ?_, fun z z' hz => ?_⟩
  · have w1 := (w0 s z).le
    rw [abs_mul]
    calc _ ≤ (D * w s z ^ q) * (C * w s z ^ p) := by gcongr; exacts [k.b z, (ap _).trans (h.b1 z)]
      _ = C * D * 1 * w s z ^ (p + q) := by ring
      _ ≤ _ := by gcongr; linarith
  · have w1 := (w0 s z).le
    have w2 := (w0 s z').le
    have wn := w_near P hz
    have x : g z' * fderiv ℝ f z' (0, 1) - g z * fderiv ℝ f z (0, 1) =
        g z' * (fderiv ℝ f z' - fderiv ℝ f z) (0, 1) + (g z' - g z) * fderiv ℝ f z (0, 1) := by
      rw [_root_.sub_apply]; ring
    rw [x]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    calc _ ≤ (D * (BB M * w s z) ^ q) * (C * w s z ^ p * ‖z' - z‖) + (D * w s z ^ q * ‖z' - z‖) * (C * w s z ^ p) := by
          gcongr
          exacts [(k.b z').trans (by gcongr), (ap _).trans (h.l1 z z' hz), k.l z z' hz, (ap _).trans (h.b1 z)]
      _ = _ := by rw [mul_pow]; ring

/-- The six functions. -/
noncomputable def fam (L s s1 s2 : ℝ → ℝ) (i : Fin 6) (η : ℝ) (n : ℕ) (z : Z) : ℝ :=
  match i with
  | 0 => chi s η z
  | 1 => F1 s s1 η z
  | 2 => s (mid η z) * s (mid η z)
  | 3 => F2 s s1 η z
  | 4 => fderiv ℝ (U L s s1 s2 η n) z (0, z.2)
  | 5 => fderiv ℝ (U L s s1 s2 η n) z (0, s (mid η z))

theorem fam_gl (P : Pot L s s1 s2 s3 M) (Θ : ℝ) : ∃ p C, 0 ≤ C ∧ ∀ (i : Fin 6) (η : Eta) (n : ℕ), n * η.1 ≤ Θ →
    GrL s p C (fam L s s1 s2 i η.1 n) := by
  have v := ub_v (s := s)
  have g := ub_s P
  obtain ⟨p0, C0, h0⟩ := ub_chi P
  obtain ⟨p1, C1, h1⟩ := (ub_s1 P).mul (v.mul v P) P
  obtain ⟨p2, C2, h2⟩ := g.mul g P
  obtain ⟨p3, C3, h3⟩ := (ub_s1 P).mul (v.mul g P) P
  obtain ⟨pv, Cv, hv⟩ := v
  obtain ⟨pg, Cg, hg⟩ := g
  obtain ⟨p, C, _, hU⟩ := U_bounds P Θ
  let q : Fin 6 → ℕ := ![p0, p1, p2, p3, p + pv, p + pg]
  let D : Fin 6 → ℝ := ![C0 * BB M ^ p0, C1 * BB M ^ p1, C2 * BB M ^ p2, C3 * BB M ^ p3,
    C * (Cv * BB M ^ pv) * (1 + BB M ^ pv), C * (Cg * BB M ^ pg) * (1 + BB M ^ pg)]
  have key : ∀ (i : Fin 6) (η : Eta) (n : ℕ), n * η.1 ≤ Θ → GrL s (q i) (D i) (fam L s s1 s2 i η.1 n) := by
    intro i η n hn
    fin_cases i
    · exact of_gb P (h0 η)
    · exact of_gb P (h1 η)
    · exact of_gb P (h2 η)
    · exact of_gb P (h3 η)
    · exact gl_dv P (hU η n hn).1 (of_gb P (hv η))
    · exact gl_dv P (hU η n hn).1 (of_gb P (hg η))
  refine ⟨∑ i, q i, ∑ i, |D i|, sum_nonneg fun i _ => abs_nonneg _, fun i η n hn => (key i η n hn).mono ?_ ?_⟩
  · exact single_le_sum (f := q) (fun j _ => Nat.zero_le _) (mem_univ i)
  · exact (le_abs_self _).trans (single_le_sum (f := fun i => |D i|) (fun j _ => abs_nonneg _) (mem_univ i))

theorem mean_near (P : Pot L s s1 s2 s3 M) {f g : Z → ℝ} (mf : Measurable f) (mg : Measurable g) {C D : ℝ} {p q : ℕ}
    (hg : ∀ z, |g z| ≤ D * w s z ^ q) (h : ∀ z, |f z - g z| ≤ C * w s z ^ p) :
    |∫ z, f z ∂mu L - ∫ z, g z ∂mu L| ≤ C * mom L s p := by
  have ig := int_of P mg hg
  have i0 := int_of P (mf.sub mg) h
  have i1 : Integrable f (mu L) := by
    refine (i0.add ig).congr (.of_forall fun z => ?_)
    simp
  rw [← integral_sub i1 ig]
  exact mean_le P h

/-- The means of the six functions. -/
theorem fam_means (P : Pot L s s1 s2 s3 M) (Θ : ℝ) : ∃ C, 0 ≤ C ∧ ∀ (η : Eta) (n : ℕ), 0 < η.1 → n * η.1 ≤ Θ →
    |∫ z, fam L s s1 s2 0 η.1 n z ∂mu L| ≤ C * η.1 ^ 2 ∧ |∫ z, fam L s s1 s2 1 η.1 n z ∂mu L + kap L s| ≤ C * η.1 ∧
    |∫ z, fam L s s1 s2 2 η.1 n z ∂mu L - kap L s| ≤ C * η.1 ∧ |∫ z, fam L s s1 s2 3 η.1 n z ∂mu L| ≤ C * η.1 ∧
    ∫ z, fam L s s1 s2 4 η.1 n z ∂mu L = m L s s1 s2 η.1 n ∧ |m L s s1 s2 η.1 n| ≤ C ∧
    |∫ z, fam L s s1 s2 5 η.1 n z ∂mu L| ≤ C := by
  have M0 := P.M0
  have M1 := P.M1
  have cs := P.cs
  have c1 := P.c1
  obtain ⟨K, K0, hK⟩ := mean_chi P
  obtain ⟨p, Cf, Cf0, hf⟩ := fam_gl P Θ
  obtain ⟨p', CU, CU0, hU⟩ := U_bounds P Θ
  have m0 := mom_nonneg L s
  refine ⟨K + M ^ 2 * mom L s 3 + (M + M ^ 2) * mom L s 2 + 2 * M ^ 3 * mom L s 3 + CU + Cf * mom L s p, by
    have := m0 3; have := m0 2; have := m0 p; positivity, fun η n h0 hn => ?_⟩
  obtain ⟨C, hC⟩ : ∃ C, C = K + M ^ 2 * mom L s 3 + (M + M ^ 2) * mom L s 2 + 2 * M ^ 3 * mom L s 3 + CU + Cf * mom L s p :=
    ⟨_, rfl⟩
  have n1 : 0 ≤ M ^ 2 * mom L s 3 := by have := m0 3; positivity
  have n2 : 0 ≤ (M + M ^ 2) * mom L s 2 := by have := m0 2; positivity
  have n3 : 0 ≤ 2 * M ^ 3 * mom L s 3 := by have := m0 3; positivity
  have n4 : 0 ≤ Cf * mom L s p := by have := m0 p; positivity
  rw [← hC]
  have h1 := η.2.2
  have v : ∀ z : Z, |z.2| ≤ w s z := fun z => by unfold w; linarith [abs_nonneg (s z.1)]
  have sv : ∀ z : Z, |s z.1| ≤ w s z := fun z => by unfold w; linarith [abs_nonneg z.2]
  have W := fun z => (w0 s z).le
  have mi : ∀ z : Z, |mid η.1 z - z.1| ≤ η.1 * w s z := fun z => by
    have : mid η.1 z - z.1 = η.1 / 2 * z.2 := by unfold mid; ring
    rw [this, abs_mul, abs_of_pos (by positivity : 0 < η.1 / 2)]
    have := v z; have := W z
    gcongr; linarith
  have ds : ∀ z, |s (mid η.1 z) - s z.1| ≤ M * η.1 * w s z := fun z => (P.lip _ _).trans (by
    rw [mul_assoc]; gcongr; exact mi z)
  have ds1 : ∀ z, |s1 (mid η.1 z) - s1 z.1| ≤ M * η.1 * w s z := fun z => (P.lip1 _ _).trans (by
    rw [mul_assoc]; gcongr; exact mi z)
  obtain ⟨e1, e2⟩ := mean_s1 P
  refine ⟨?_, ?_, ?_, ?_, m_ibp P (hU η n hn).1, (hU η n hn).2.trans (by rw [hC]; linarith), ?_⟩
  · exact (hK η).trans (by gcongr; rw [hC]; linarith)
  · have := mean_near P (f := fam L s s1 s2 1 η.1 n) (g := fun z => s1 z.1 * z.2 ^ 2) (hf 1 η n hn).m (by fun_prop)
      (C := M * η.1) (D := M) (p := 3) (q := 2) (fun z => by
        rw [abs_mul, abs_pow]; have := W z; gcongr; exacts [P.b1 _, v z]) (fun z => by
        have e : fam L s s1 s2 1 η.1 n z - s1 z.1 * z.2 ^ 2 = (s1 (mid η.1 z) - s1 z.1) * z.2 ^ 2 := by
          simp only [fam, F1]; ring
        rw [e, abs_mul, abs_pow]
        have := W z
        calc _ ≤ (M * η.1 * w s z) * w s z ^ 2 := by gcongr; exacts [ds1 z, v z]
          _ = _ := by ring)
    rw [e1, sub_neg_eq_add] at this
    refine this.trans ?_
    have m3 := m0 3
    calc _ = M * 1 * mom L s 3 * η.1 := by ring
      _ ≤ M * M * mom L s 3 * η.1 := by gcongr
      _ ≤ _ := by gcongr; rw [hC]; linarith
  · have := mean_near P (f := fam L s s1 s2 2 η.1 n) (g := fun z => s z.1 ^ 2) (hf 2 η n hn).m (by fun_prop)
      (C := (M + M ^ 2) * η.1) (D := 1) (p := 2) (q := 2) (fun z => by
        rw [abs_pow, one_mul]; gcongr; exact sv z) (fun z => by
        have e : fam L s s1 s2 2 η.1 n z - s z.1 ^ 2 = (s (mid η.1 z) - s z.1) * (s (mid η.1 z) + s z.1) := by
          simp only [fam]; ring
        rw [e, abs_mul]
        have := W z
        have a := abs_smid P η.2.1 h1 z
        calc _ ≤ (M * η.1 * w s z) * (M * w s z + w s z) := by
              gcongr; exacts [ds z, (abs_add_le _ _).trans (add_le_add a (sv z))]
          _ = _ := by ring)
    refine this.trans ?_
    calc _ = (M + M ^ 2) * mom L s 2 * η.1 := by ring
      _ ≤ _ := by gcongr; rw [hC]; linarith
  · have pr := mean_prod P (fun x => s1 x * s x) fun v => v
    rw [gauss_two.2, mul_zero] at pr
    have := mean_near P (f := fam L s s1 s2 3 η.1 n) (g := fun z => s1 z.1 * s z.1 * z.2) (hf 3 η n hn).m (by fun_prop)
      (C := 2 * M ^ 3 * η.1) (D := M) (p := 3) (q := 2) (fun z => by
        rw [abs_mul, abs_mul]; have := W z
        calc _ ≤ M * w s z * w s z := by gcongr; exacts [P.b1 _, sv z, v z]
          _ = _ := by ring) (fun z => by
        have e : fam L s s1 s2 3 η.1 n z - s1 z.1 * s z.1 * z.2 =
            ((s1 (mid η.1 z) - s1 z.1) * s (mid η.1 z) + s1 z.1 * (s (mid η.1 z) - s z.1)) * z.2 := by
          simp only [fam, F2]; ring
        rw [e, abs_mul]
        have w1 := one_le_w s z
        have := W z
        have a := abs_smid P η.2.1 h1 z
        calc _ ≤ ((M * η.1 * w s z) * (M * w s z) + M * (M * η.1 * w s z)) * w s z := by
              gcongr
              · refine (abs_add_le _ _).trans ?_
                rw [abs_mul, abs_mul]
                gcongr; exacts [ds1 z, P.b1 _, ds z]
              · exact v z
          _ = M ^ 2 * η.1 * (1 * w s z ^ 3 + w s z ^ 2 * 1) := by ring
          _ ≤ M ^ 2 * η.1 * (M * w s z ^ 3 + w s z ^ 2 * (M * w s z)) := by
              gcongr
              nlinarith
          _ = _ := by ring)
    rw [pr, sub_zero] at this
    refine this.trans ?_
    calc _ = 2 * M ^ 3 * mom L s 3 * η.1 := by ring
      _ ≤ _ := by gcongr; rw [hC]; linarith
  · exact (mean_le P (hf 5 η n hn).b).trans (by rw [hC]; linarith)

end RTS.PairFam
