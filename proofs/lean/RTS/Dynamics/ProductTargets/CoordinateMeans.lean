import RTS.Dynamics.ProductTargets.CoordinateLeapfrogLaw

/-!
# Means of the coordinate functions (paper: `thm:product`)

Under the law of a coordinate, `chi` and `ths` have means of order `η²`, and Gaussian integration by parts in the velocity
gives `E v ∂ᵥ f = E (v² - 1) f`.
-/

open Real MeasureTheory Measure ProbabilityTheory

namespace RTS.PairMeans

open ScoreMoments LeapMap LeapFun StepFun PairLaw

variable {L s s1 s2 s3 : ℝ → ℝ} {M : ℝ}

theorem cont_w (P : Pot L s s1 s2 s3 M) : Continuous (w s) := by have := P.cs; unfold w; fun_prop

/-- A function of polynomial growth is integrable. -/
theorem int_of (P : Pot L s s1 s2 s3 M) {f : Z → ℝ} (mf : Measurable f) {C : ℝ} {p : ℕ}
    (h : ∀ z, |f z| ≤ C * w s z ^ p) : Integrable f (mu L) :=
  ((w_int P p).const_mul C).mono' mf.aestronglyMeasurable (.of_forall h)

/-- The moments of the growth function. -/
noncomputable def mom (L s : ℝ → ℝ) (p : ℕ) : ℝ := ∫ z, w s z ^ p ∂mu L

theorem mom_nonneg (L s : ℝ → ℝ) (p : ℕ) : 0 ≤ mom L s p :=
  integral_nonneg fun z => by have := w0 s z; positivity

theorem mean_le (P : Pot L s s1 s2 s3 M) {f : Z → ℝ} {C : ℝ} {p : ℕ} (h : ∀ z, |f z| ≤ C * w s z ^ p) :
    |∫ z, f z ∂mu L| ≤ C * mom L s p := by
  rw [mom, ← integral_const_mul]
  have h' : ∀ z, ‖f z‖ ≤ C * w s z ^ p := h
  exact norm_integral_le_of_norm_le ((w_int P p).const_mul C) (.of_forall h')

theorem tilt_mean (P : Pot L s s1 s2 s3 M) (g : ℝ → ℝ) :
    ∫ x, g x ∂(volume : Measure ℝ).tilted (fun x => -L x) = (∫ x, exp (-L x))⁻¹ * ∫ x, g x * exp (-L x) := by
  rw [integral_tilted, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [smul_eq_mul]; ring

/-- `E s² = κ`. -/
noncomputable def kap (L s : ℝ → ℝ) : ℝ := ∫ z, s z.1 ^ 2 ∂mu L

theorem mean_prod (P : Pot L s s1 s2 s3 M) (g k : ℝ → ℝ) :
    ∫ z, g z.1 * k z.2 ∂mu L = (∫ x, g x ∂(volume : Measure ℝ).tilted (fun x => -L x)) * ∫ v, k v ∂gaussianReal 0 1 :=
  integral_prod_mul g k

theorem gauss_two : ∫ v : ℝ, v ^ 2 ∂gaussianReal 0 1 = 1 ∧ ∫ v : ℝ, v ∂gaussianReal 0 1 = 0 := by
  refine ⟨?_, by simp⟩
  have := variance_eq_integral (X := fun v : ℝ => v) (μ := gaussianReal 0 1) (by fun_prop)
  simp only [integral_id_gaussianReal, sub_zero] at this
  rw [← this]
  exact variance_id_gaussianReal.trans (by simp)

/-- `E v² s'(x) = E s'(x) = -κ`. -/
theorem mean_s1 (P : Pot L s s1 s2 s3 M) : ∫ z, s1 z.1 * z.2 ^ 2 ∂mu L = -kap L s ∧ ∫ z, s z.1 * z.2 ∂mu L = 0 := by
  have := prob P
  obtain ⟨g2, g1⟩ := gauss_two
  have k : kap L s = ∫ x, s x ^ 2 ∂(volume : Measure ℝ).tilted (fun x => -L x) := by
    have := mean_prod P (fun x => s x ^ 2) fun _ => 1
    simpa [kap] using this
  refine ⟨?_, by rw [mean_prod P s fun v => v, g1, mul_zero]⟩
  rw [mean_prod P s1 fun v => v ^ 2, g2, mul_one, k, tilt_mean P, tilt_mean P]
  have a := P.score_sq.2
  have M1 := P.M1
  have i1 : Integrable fun x => s1 x * exp (-L x) := by
    refine ((P.pow_int 0).const_mul M).mono' (by have := P.c1; have := P.cL; fun_prop) (.of_forall fun x => ?_)
    rw [norm_mul, norm_eq_abs, norm_eq_abs, abs_of_pos (exp_pos _), pow_zero, one_mul]; gcongr; exact P.b1 x
  have i2 : Integrable fun x => s x ^ 2 * exp (-L x) := by
    refine (P.pow_int 2).mono' (by have := P.cs; have := P.cL; fun_prop) (.of_forall fun x => ?_)
    rw [norm_mul, norm_eq_abs, norm_eq_abs, abs_of_pos (exp_pos _), abs_pow]
    gcongr; linarith [abs_nonneg (s x)]
  have e : (fun x => (s1 x + s x * s x) * exp (-L x)) = fun x => s1 x * exp (-L x) + s x ^ 2 * exp (-L x) := by
    funext x; ring
  rw [e, integral_add i1 i2] at a
  rw [show ∫ x, s1 x * exp (-L x) = -∫ x, s x ^ 2 * exp (-L x) by linarith]; ring

/-- The first-order expansion of the score at the midpoint. -/
theorem s_mid (P : Pot L s s1 s2 s3 M) {η : ℝ} (h0 : 0 ≤ η) (z : Z) :
    |s (mid η z) - s z.1 - η / 2 * z.2 * s1 z.1| ≤ M * η ^ 2 * w s z ^ 2 ∧ |s (mid η z) - s z.1| ≤ M * η * w s z := by
  have M0 := P.M0
  have v : |z.2| ≤ w s z := by unfold w; linarith [abs_nonneg (s z.1)]
  have w1 := (w0 s z).le
  have e : mid η z - z.1 = η / 2 * z.2 := by unfold mid; ring
  constructor
  · have b := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.uIcc z.1 (mid η z)) (C := M * |η / 2 * z.2|)
      (f := fun x => s x - s1 z.1 * x) (f' := fun x => s1 x - s1 z.1)
      (fun y _ => by
        have := (P.d1 y).fun_sub ((hasDerivAt_id' y).const_mul (s1 z.1))
        rw [mul_one] at this
        exact this.hasDerivWithinAt)
      (fun y hy => by
        refine (P.lip1 y z.1).trans ?_
        have := Set.abs_sub_left_of_mem_uIcc hy
        rw [e] at this
        exact mul_le_mul_of_nonneg_left this M0.le) (convex_uIcc _ _) Set.left_mem_uIcc Set.right_mem_uIcc
    rw [e, norm_eq_abs, norm_eq_abs] at b
    have q : s (mid η z) - s1 z.1 * mid η z - (s z.1 - s1 z.1 * z.1) = s (mid η z) - s z.1 - η / 2 * z.2 * s1 z.1 := by
      unfold mid; ring
    rw [q] at b
    refine b.trans ?_
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ η / 2)]
    calc _ = M * η ^ 2 * |z.2| ^ 2 / 4 := by ring
      _ ≤ M * η ^ 2 * w s z ^ 2 / 1 := by gcongr; norm_num
      _ = _ := by ring
  · refine (P.lip _ _).trans ?_
    rw [e, abs_mul, abs_of_nonneg (by linarith : 0 ≤ η / 2), mul_assoc]
    gcongr
    linarith

theorem cont_mid (η : ℝ) : Continuous (mid η) := by unfold mid; fun_prop

/-- **The mean of `chi` is `O(η²)`.** -/
theorem mean_chi (P : Pot L s s1 s2 s3 M) : ∃ K, 0 ≤ K ∧ ∀ η : Eta, |∫ z, chi s η.1 z ∂mu L| ≤ K * η.1 ^ 2 := by
  have M0 := P.M0
  have M1 := P.M1
  have cs := P.cs
  have c1 := P.c1
  refine ⟨4 * M ^ 2 * mom L s 3, by have := mom_nonneg L s 3; positivity, fun η => ?_⟩
  have h0 := η.2.1
  have h1 := η.2.2
  have cm := cont_mid η.1
  -- the main part has mean zero
  let A : Z → ℝ := fun z => s z.1 * z.2 + η.1 / 2 * (s1 z.1 * z.2 ^ 2 + s z.1 ^ 2)
  have v : ∀ z : Z, |z.2| ≤ w s z := fun z => by unfold w; linarith [abs_nonneg (s z.1)]
  have sv : ∀ z : Z, |s z.1| ≤ w s z := fun z => by unfold w; linarith [abs_nonneg z.2]
  have i0 : Integrable (fun z : Z => s z.1 * z.2) (mu L) := int_of P (by fun_prop) (C := 1) (p := 2) fun z => by
    rw [abs_mul, one_mul, sq]; gcongr; exacts [(w0 s z).le, sv z, v z]
  have i1 : Integrable (fun z : Z => s1 z.1 * z.2 ^ 2) (mu L) := int_of P (by fun_prop) (C := M) (p := 2) fun z => by
    rw [abs_mul, abs_pow]; gcongr; exacts [P.b1 _, v z]
  have i2 : Integrable (fun z : Z => s z.1 ^ 2) (mu L) := int_of P (by fun_prop) (C := 1) (p := 2) fun z => by
    rw [abs_pow, one_mul]; gcongr; exact sv z
  have mA : ∫ z, A z ∂mu L = 0 := by
    obtain ⟨a, b⟩ := mean_s1 P
    have j1 : ∫ z, A z ∂mu L = ∫ z, s z.1 * z.2 ∂mu L + ∫ z, η.1 / 2 * (s1 z.1 * z.2 ^ 2 + s z.1 ^ 2) ∂mu L :=
      integral_add i0 ((i1.add i2).const_mul _)
    have j2 : ∫ z, (s1 z.1 * z.2 ^ 2 + s z.1 ^ 2) ∂mu L = ∫ z, s1 z.1 * z.2 ^ 2 ∂mu L + ∫ z, s z.1 ^ 2 ∂mu L :=
      integral_add i1 i2
    rw [j1, integral_const_mul, j2, a, b, kap]; ring
  have iA : Integrable A (mu L) := i0.add ((i1.add i2).const_mul _)
  have d : ∀ z, |chi s η.1 z - A z| ≤ 4 * M ^ 2 * η.1 ^ 2 * w s z ^ 3 := fun z => by
    obtain ⟨a, b⟩ := s_mid P h0 z
    have w1 := one_le_w s z
    have c := abs_smid P h0 h1 z
    have e : chi s η.1 z - A z = (s (mid η.1 z) - s z.1 - η.1 / 2 * z.2 * s1 z.1) * z.2 +
        η.1 / 2 * ((s (mid η.1 z) - s z.1) * (s (mid η.1 z) + s z.1)) := by simp only [chi, A]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ η.1 / 2)]
    have k : |s (mid η.1 z) + s z.1| ≤ 2 * M * w s z := (abs_add_le _ _).trans (by
      have := sv z; nlinarith)
    calc _ ≤ (M * η.1 ^ 2 * w s z ^ 2) * w s z + η.1 / 2 * ((M * η.1 * w s z) * (2 * M * w s z)) := by
          gcongr; exact v z
      _ = M * 1 * η.1 ^ 2 * w s z ^ 3 + M ^ 2 * η.1 ^ 2 * (w s z ^ 2 * 1) := by ring
      _ ≤ M * M * η.1 ^ 2 * w s z ^ 3 + M ^ 2 * η.1 ^ 2 * (w s z ^ 2 * w s z) := by gcongr
      _ = 2 * M ^ 2 * η.1 ^ 2 * w s z ^ 3 := by ring
      _ ≤ _ := by gcongr; norm_num
  have ic : Integrable (chi s η.1) (mu L) := by
    have := int_of P (f := fun z => chi s η.1 z - A z) (by unfold chi; fun_prop) d
    have := this.add iA
    refine this.congr (.of_forall fun z => ?_)
    simp
  have := mean_le P d
  rw [integral_sub ic iA, mA, sub_zero] at this
  calc _ ≤ _ := this
    _ = _ := by ring

theorem gb_meas {p : ℕ} {C : ℝ} {f : Z → ℝ} (h : GB s p C f) : Measurable f := h.diff.continuous.measurable

set_option maxHeartbeats 1600000 in
/-- **The mean of `ths` is `O(η²)`**, because the step preserves Lebesgue measure. -/
theorem mean_ths (P : Pot L s s1 s2 s3 M) : ∃ K, 0 ≤ K ∧ ∀ η : Eta, 0 < η.1 →
    |∫ z, ths s s1 s2 η.1 z ∂mu L| ≤ K * η.1 ^ 2 := by
  obtain ⟨q, D, hq⟩ := ub_ths P
  obtain ⟨E, E1, hE⟩ := iter_unif P 1
  have D0 : 0 ≤ D := (hq ⟨1, zero_le_one, le_rfl⟩).nonneg
  have cE := cont_En P
  have cw := cont_w P
  have ncp := nc_pos P
  refine ⟨D ^ 2 * (1 + E ^ (2 * q)) * mom L s (2 * q), by have := mom_nonneg L s (2 * q); positivity, fun η h0 => ?_⟩
  have h1 := η.2.2
  let a : Z → ℝ := fun z => η.1 ^ 3 * ths s s1 s2 η.1 z
  have ma : Measurable a := (gb_meas (hq η)).const_mul _
  have ea : ∀ z, En L (S s η.1 z) = En L z + a z := fun z => by
    have := energy_step P η.1 z; simp only [a]; linarith
  have cS := cont_S P η.1
  have pS := preserving P η.1
  have wS : ∀ z, w s z ≤ E * w s (S s η.1 z) := fun z => by
    have := (hE η.1 1 η.2.1 h1 (by simpa using h1)).2 (Rv (S s η.1 z))
    rw [Function.iterate_one, S_Rv, w_Rv, w_Rv] at this
    exact this
  have ba : ∀ z, |a z| ≤ η.1 ^ 3 * D * w s z ^ q := fun z => by
    simp only [a]
    rw [abs_mul, abs_of_pos (by positivity), mul_assoc]
    gcongr; exact (hq η).b0 z
  have ia : Integrable a (mu L) := int_of P ma ba
  -- transport of integrals
  have tr : ∀ f : Z → ℝ, Measurable f → Integrable (fun z => f z * exp (-En L z)) →
      Integrable (fun z => f (S s η.1 z) * exp (-a z)) (mu L) ∧
        ∫ z, f (S s η.1 z) * exp (-a z) ∂mu L = ∫ z, f z ∂mu L := fun f mf hf => by
    have e : (fun z => f (S s η.1 z) * exp (-a z) * exp (-En L z)) =
        fun z => f (S s η.1 z) * exp (-En L (S s η.1 z)) := by
      funext z; rw [ea, mul_assoc, ← exp_add]; ring_nf
    have m : AEStronglyMeasurable (fun z => f z * exp (-En L z)) (volume : Measure Z) := by fun_prop
    constructor
    · rw [mu_integrable P, e]
      exact (pS.integrable_comp m).mpr hf
    · rw [mu_int P, mu_int P, e]
      congr 1
      have := integral_map (μ := (volume : Measure Z)) cS.aemeasurable (f := fun z => f z * exp (-En L z))
        (by rw [pS.map_eq]; exact m)
      rw [pS.map_eq] at this
      exact this.symm
  have := prob P
  obtain ⟨j1, k1⟩ := tr (fun _ => 1) measurable_const (by simpa using w_lint P 0)
  simp only [one_mul, integral_const, probReal_univ, smul_eq_mul, mul_one] at j1 k1
  obtain ⟨j2, k2⟩ := tr (fun z => w s z ^ (2 * q)) (by fun_prop) (w_lint P (2 * q))
  have taylor : ∀ x : ℝ, |exp (-x) - 1 + x| ≤ x ^ 2 * (1 + exp (-x)) := fun x => by
    have l := add_one_le_exp (-x)
    rw [abs_of_nonneg (by linarith)]
    have r := exp_diff 0 x
    have r2 := add_one_le_exp x
    have ex : exp (-x) * exp x = 1 := by rw [← exp_add]; simp
    have p := exp_pos (-x)
    rcases le_total 0 x with c | c
    · nlinarith [mul_nonneg c p.le]
    · nlinarith [mul_nonneg (neg_nonneg.mpr c) p.le]
  have key : ∀ z, |exp (-a z) - 1 + a z| ≤ (η.1 ^ 3 * D) ^ 2 * (w s z ^ (2 * q) +
      E ^ (2 * q) * (w s (S s η.1 z) ^ (2 * q) * exp (-a z))) := fun z => by
    have w1 := (w0 s z).le
    have p := exp_pos (-a z)
    refine (taylor _).trans ?_
    have a2 : a z ^ 2 ≤ (η.1 ^ 3 * D) ^ 2 * w s z ^ (2 * q) := by
      rw [← sq_abs]
      calc _ ≤ (η.1 ^ 3 * D * w s z ^ q) ^ 2 := by gcongr; exact ba z
        _ = _ := by ring
    have w2 : w s z ^ (2 * q) ≤ E ^ (2 * q) * w s (S s η.1 z) ^ (2 * q) := by rw [← mul_pow]; gcongr; exact wS z
    calc _ ≤ (η.1 ^ 3 * D) ^ 2 * w s z ^ (2 * q) * (1 + exp (-a z)) := by gcongr
      _ = (η.1 ^ 3 * D) ^ 2 * (w s z ^ (2 * q) + w s z ^ (2 * q) * exp (-a z)) := by ring
      _ ≤ (η.1 ^ 3 * D) ^ 2 * (w s z ^ (2 * q) + E ^ (2 * q) * w s (S s η.1 z) ^ (2 * q) * exp (-a z)) := by gcongr
      _ = _ := by ring
  have iw := w_int P (2 * q)
  have ib : Integrable (fun z => (η.1 ^ 3 * D) ^ 2 * (w s z ^ (2 * q) +
      E ^ (2 * q) * (w s (S s η.1 z) ^ (2 * q) * exp (-a z)))) (mu L) :=
    (iw.add (j2.const_mul (E ^ (2 * q)))).const_mul ((η.1 ^ 3 * D) ^ 2)
  have key' : ∀ z, ‖exp (-a z) - 1 + a z‖ ≤ (η.1 ^ 3 * D) ^ 2 * (w s z ^ (2 * q) +
      E ^ (2 * q) * (w s (S s η.1 z) ^ (2 * q) * exp (-a z))) := key
  have b := norm_integral_le_of_norm_le ib (.of_forall key')
  have e1 : ∫ z, (exp (-a z) - 1 + a z) ∂mu L = ∫ z, a z ∂mu L := by
    have x1 : ∫ z, (exp (-a z) - 1 + a z) ∂mu L = ∫ z, (exp (-a z) - 1) ∂mu L + ∫ z, a z ∂mu L :=
      integral_add (j1.sub (integrable_const 1)) ia
    rw [x1, integral_sub j1 (integrable_const 1), k1]; simp
  have e2 : ∫ z, (η.1 ^ 3 * D) ^ 2 * (w s z ^ (2 * q) + E ^ (2 * q) * (w s (S s η.1 z) ^ (2 * q) * exp (-a z))) ∂mu L =
      (η.1 ^ 3 * D) ^ 2 * ((1 + E ^ (2 * q)) * mom L s (2 * q)) := by
    rw [integral_const_mul, integral_add iw (j2.const_mul _), integral_const_mul, k2, mom]; ring
  have b : |∫ z, a z ∂mu L| ≤ (η.1 ^ 3 * D) ^ 2 * ((1 + E ^ (2 * q)) * mom L s (2 * q)) := by
    rw [← e1, ← e2]; exact b
  simp only [a] at b
  rw [integral_const_mul, abs_mul, abs_of_pos (by positivity)] at b
  have c3 : 0 < η.1 ^ 3 := by positivity
  refine le_of_mul_le_mul_left (b.trans ?_) c3
  have mm := mom_nonneg L s (2 * q)
  calc _ = η.1 ^ 3 * (D ^ 2 * (1 + E ^ (2 * q)) * mom L s (2 * q) * (η.1 ^ 2 * η.1)) := by ring
    _ ≤ η.1 ^ 3 * (D ^ 2 * (1 + E ^ (2 * q)) * mom L s (2 * q) * (η.1 ^ 2 * 1)) := by gcongr
    _ = _ := by ring

/-- Gaussian integration by parts in the velocity. -/
theorem ibp_v (P : Pot L s s1 s2 s3 M) {f : Z → ℝ} {p : ℕ} {C : ℝ} (h : GB s p C f) :
    ∫ z, fderiv ℝ f z (0, z.2) ∂mu L = ∫ z, (z.2 ^ 2 - 1) * f z ∂mu L := by
  have cE := cont_En P
  have C0 := h.nonneg
  have v : ∀ z : Z, |z.2| ≤ w s z := fun z => by unfold w; linarith [abs_nonneg (s z.1)]
  have mf := gb_meas h
  have cf := h.diff.continuous
  have mg : Measurable fun z : Z => fderiv ℝ f z (0, 1) := measurable_fderiv_apply_const ℝ f (0, 1)
  have dv : ∀ z : Z, HasFDerivAt (fun z : Z => z.2) snd' z := fun z => hasFDerivAt_snd
  have df : ∀ z : Z, HasFDerivAt (fun z : Z => z.1) fst' z := fun z => hasFDerivAt_fst
  have dk : ∀ z, HasFDerivAt (fun z : Z => z.2 * f z) (z.2 • fderiv ℝ f z + f z • snd') z := fun z =>
    (dv z).mul (h.diff z).hasFDerivAt
  have ek : ∀ z, fderiv ℝ (fun z : Z => z.2 * f z) z (0, 1) = z.2 * fderiv ℝ f z (0, 1) + f z := fun z => by
    rw [(dk z).fderiv]; simp
  have dE : ∀ z, HasFDerivAt (En L) (-s z.1 • fst' + (1 / 2 : ℝ) • (z.2 • snd' + z.2 • snd')) z := fun z => by
    have a : HasFDerivAt (fun z : Z => L z.1) (-s z.1 • fst') z := (P.d0 z.1).comp_hasFDerivAt z (df z)
    have b := ((dv z).mul (dv z)).const_mul (1 / 2)
    refine (a.fun_add b).congr_of_eventuallyEq (.of_forall fun y => ?_)
    simp only [En, Pi.mul_apply]; ring
  have dx : ∀ z, HasFDerivAt (fun z => exp (-En L z))
      (exp (-En L z) • -(-s z.1 • fst' + (1 / 2 : ℝ) • (z.2 • snd' + z.2 • snd'))) z := fun z => (dE z).fun_neg.exp
  have ex : ∀ z, fderiv ℝ (fun z => exp (-En L z)) z (0, 1) = -(z.2 * exp (-En L z)) := fun z => by
    rw [(dx z).fderiv]; simp; ring
  have n01 : ‖((0, 1) : Z)‖ = 1 := by simp [Prod.norm_def]
  have bg : ∀ z, |fderiv ℝ f z (0, 1)| ≤ C * w s z ^ p := fun z => by
    refine ((fderiv ℝ f z).le_opNorm _).trans ?_
    rw [n01, mul_one]; exact h.b1 z
  have w1 := fun z => (w0 s z).le
  have i0 : Integrable f (mu L) := int_of P mf h.b0
  have i1 : Integrable (fun z => z.2 * fderiv ℝ f z (0, 1)) (mu L) :=
    int_of P (by fun_prop) (C := C) (p := p + 1) fun z => by
      have := w1 z
      rw [abs_mul]
      calc _ ≤ w s z * (C * w s z ^ p) := by gcongr; exacts [v z, bg z]
        _ = _ := by ring
  have i2 : Integrable (fun z => z.2 ^ 2 * f z) (mu L) :=
    int_of P (by fun_prop) (C := C) (p := p + 2) fun z => by
      have := w1 z
      rw [abs_mul, abs_pow]
      calc _ ≤ w s z ^ 2 * (C * w s z ^ p) := by gcongr; exacts [v z, h.b0 z]
        _ = _ := by ring
  have i3 : Integrable (fun z => z.2 * f z) (mu L) :=
    int_of P (by fun_prop) (C := C) (p := p + 1) fun z => by
      have := w1 z
      rw [abs_mul]
      calc _ ≤ w s z * (C * w s z ^ p) := by gcongr; exacts [v z, h.b0 z]
        _ = _ := by ring
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure Z)) (𝕜 := ℝ)
    (f := fun z : Z => z.2 * f z) (g := fun z => exp (-En L z)) (v := ((0, 1) : Z))
    (((mu_integrable P _).mp (i1.add i0)).congr (.of_forall fun z => by simp only [ek, Pi.add_apply]))
    (((mu_integrable P _).mp i2).neg.congr (.of_forall fun z => by simp only [ex, Pi.neg_apply]; ring))
    ((mu_integrable P _).mp i3) (fun z _ => (dk z).differentiableAt) (fun z _ => (dx z).differentiableAt)
  have l : ∫ z, z.2 ^ 2 * f z ∂mu L = ∫ z, (z.2 * fderiv ℝ f z (0, 1) + f z) ∂mu L := by
    rw [mu_int P, mu_int P]
    congr 1
    have e1 : (fun z : Z => z.2 ^ 2 * f z * exp (-En L z)) =
        fun z => -(z.2 * f z * fderiv ℝ (fun z => exp (-En L z)) z (0, 1)) := by funext z; rw [ex]; ring
    have e2 : (fun z : Z => (z.2 * fderiv ℝ f z (0, 1) + f z) * exp (-En L z)) =
        fun z => fderiv ℝ (fun z : Z => z.2 * f z) z (0, 1) * exp (-En L z) := by funext z; rw [ek]
    rw [e1, e2, integral_neg, key, neg_neg]
  have e3 : (fun z : Z => fderiv ℝ f z (0, z.2)) = fun z => z.2 * fderiv ℝ f z (0, 1) := by
    funext z
    have : ((0, z.2) : Z) = z.2 • (0, 1) := by simp
    rw [this, _root_.map_smul, smul_eq_mul]
  have e4 : (fun z : Z => (z.2 ^ 2 - 1) * f z) = fun z => z.2 ^ 2 * f z - f z := by funext z; ring
  rw [e3, e4, integral_sub i2 i0, l, integral_add i1 i0]; ring

end RTS.PairMeans
