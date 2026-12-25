import RTS.Dynamics.ProductTargets.CoordinateMeans

/-!
# The corrector of the energy error (paper: `thm:product`)

`U 0 = 0`, `U (n+1) = U n ∘ S + η (vt - m n χ)` with `m n = E (v² - 1) U n`. Summing `vt` along a trajectory is then a function
of the start alone, up to the terms in which the coordinates are coupled. `U n` is of controlled growth and its mean is
`O(η²)`, uniformly over `n η ≤ Θ`.
-/

open Real MeasureTheory Measure ProbabilityTheory Finset

namespace RTS.Corrector

open ScoreMoments LeapMap LeapFun StepFun PairLaw PairMeans

variable {L s s1 s2 s3 : ℝ → ℝ} {M : ℝ}

/-- The energy error of a coordinate over `η³`, with the mean effect of the coupling. -/
noncomputable def vt (L s s1 s2 : ℝ → ℝ) (η : ℝ) (z : Z) : ℝ := ths s s1 s2 η z + -(kap L s / 12) * chi s η z

/-- The corrector. -/
noncomputable def U (L s s1 s2 : ℝ → ℝ) (η : ℝ) : ℕ → Z → ℝ
  | 0 => fun _ => 0
  | n + 1 => fun z => U L s s1 s2 η n (S s η z) +
      η * (vt L s s1 s2 η z - (∫ y, (y.2 ^ 2 - 1) * U L s s1 s2 η n y ∂mu L) * chi s η z)

/-- Its projection on `v² - 1`. -/
noncomputable def m (L s s1 s2 : ℝ → ℝ) (η : ℝ) (n : ℕ) : ℝ := ∫ y, (y.2 ^ 2 - 1) * U L s s1 s2 η n y ∂mu L

theorem U_succ (η : ℝ) (n : ℕ) (z : Z) : U L s s1 s2 η (n + 1) z = U L s s1 s2 η n (S s η z) +
    η * (vt L s s1 s2 η z - m L s s1 s2 η n * chi s η z) := rfl

theorem U_sum (η : ℝ) (n : ℕ) (z : Z) : U L s s1 s2 η n z = ∑ j ∈ range n, η * (vt L s s1 s2 η ((S s η)^[j] z) -
    m L s s1 s2 η (n - 1 - j) * chi s η ((S s η)^[j] z)) := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [U_succ, ih, sum_range_succ']
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [← Function.iterate_succ_apply]
    congr 4
    omega

theorem gb_zero (p : ℕ) : GB s p 0 fun _ => 0 :=
  ⟨by fun_prop, by simp, by simp, by simp⟩

theorem gb_sum {p : ℕ} {f : ℕ → Z → ℝ} {C : ℕ → ℝ} (n : ℕ) (h : ∀ j < n, GB s p (C j) (f j)) :
    GB s p (∑ j ∈ range n, C j) fun z => ∑ j ∈ range n, f j z := by
  induction n with
  | zero => simpa using gb_zero p
  | succ n ih =>
    have := (ih fun j hj => h j (by omega)).add (h n (by omega))
    rw [sum_range_succ]
    refine (congrArg (GB s p _) ?_).mp this
    funext z; rw [sum_range_succ]

theorem ub_vt (P : Pot L s s1 s2 s3 M) : UB s fun (η : Eta) (z : Z) => vt L s s1 s2 η.1 z :=
  (ub_ths P).add ((ub_chi P).const_mul (c := fun _ => -(kap L s / 12)) (K := |kap L s / 12|) (by simp))

/-- Pairs of a step size and a number of steps with `n η ≤ Θ`. -/
abbrev En' (Θ : ℝ) := {e : Eta × ℕ // e.2 * e.1.1 ≤ Θ}

/-- Composition with the leapfrog iterates keeps uniform growth bounds. -/
theorem ub_iter (P : Pot L s s1 s2 s3 M) (Θ : ℝ) {f : Eta → Z → ℝ} (h : UB s f) :
    UB s fun (e : En' Θ) z => f e.1.1 ((S s e.1.1.1)^[e.1.2] z) := by
  obtain ⟨p, C, h⟩ := h
  obtain ⟨E, E1, hE⟩ := iter_unif P Θ
  exact ⟨p, _, fun e => (h e.1.1).comp P E1 (hE e.1.1.1 e.1.2 e.1.1.2.1 e.1.1.2.2 e.2).1
    (hE e.1.1.1 e.1.2 e.1.1.2.1 e.1.1.2.2 e.2).2⟩

theorem v_le (z : Z) : |z.2 ^ 2 - 1| ≤ w s z ^ 2 := by
  have : |z.2| ≤ w s z := by unfold w; linarith [abs_nonneg (s z.1)]
  have w1 := one_le_w s z
  have a : z.2 ^ 2 ≤ w s z ^ 2 := by rw [← sq_abs]; gcongr
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg z.2]

theorem proj_le (P : Pot L s s1 s2 s3 M) {f : Z → ℝ} {p : ℕ} {C : ℝ} (h : ∀ z, |f z| ≤ C * w s z ^ p) :
    |∫ y, (y.2 ^ 2 - 1) * f y ∂mu L| ≤ mom L s (p + 2) * C := by
  have := mean_le P (f := fun y => (y.2 ^ 2 - 1) * f y) (C := C) (p := p + 2) fun z => by
    have := w0 s z
    rw [abs_mul]
    calc _ ≤ w s z ^ 2 * (C * w s z ^ p) := by gcongr; exacts [v_le z, h z]
      _ = _ := by ring
  rwa [mul_comm]

/-- **Uniform bounds for the corrector.** -/
theorem U_bounds (P : Pot L s s1 s2 s3 M) (Θ : ℝ) : ∃ p C, 0 ≤ C ∧ ∀ (η : Eta) (n : ℕ), n * η.1 ≤ Θ →
    GB s p C (U L s s1 s2 η.1 n) ∧ |m L s s1 s2 η.1 n| ≤ C := by
  obtain ⟨p1, C1, h1⟩ := ub_iter P Θ (ub_vt P)
  obtain ⟨p2, C2, h2⟩ := ub_iter P Θ (ub_chi P)
  obtain ⟨p, hp⟩ : ∃ p, p = max p1 p2 := ⟨_, rfl⟩
  have k1 := fun e => (h1 e).mono (hp ▸ le_max_left p1 p2) (le_abs_self C1)
  have k2 := fun e => (h2 e).mono (hp ▸ le_max_right p1 p2) (le_abs_self C2)
  have R0 := mom_nonneg L s (p + 2)
  obtain ⟨R, hR⟩ : ∃ R, R = mom L s (p + 2) := ⟨_, rfl⟩
  rw [← hR] at R0
  obtain ⟨a, ha⟩ : ∃ a, a = |C1| + R * |C2| := ⟨_, rfl⟩
  have a0 : 0 ≤ a := by rw [ha]; positivity
  have key : ∀ (η : Eta) (n : ℕ), n * η.1 ≤ Θ → GB s p ((1 + η.1 * a) ^ n - 1) (U L s s1 s2 η.1 n) := fun η n => by
    have e0 := η.2.1
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      have le : ∀ i ≤ n, (i : ℝ) * η.1 ≤ Θ := fun i hi => le_trans (by
        have : (i : ℝ) ≤ n := by exact_mod_cast hi
        gcongr) hn
      have um : ∀ i < n, |m L s s1 s2 η.1 i| ≤ R * ((1 + η.1 * a) ^ i - 1) := fun i hi => by
        rw [hR]; exact proj_le P (ih i hi (le i hi.le)).b0
      have t := gb_sum (s := s) (p := p) (f := fun j z => η.1 * (vt L s s1 s2 η.1 ((S s η.1)^[j] z) -
          m L s s1 s2 η.1 (n - 1 - j) * chi s η.1 ((S s η.1)^[j] z)))
        (C := fun j => η.1 * (|C1| + R * ((1 + η.1 * a) ^ (n - 1 - j) - 1) * |C2|)) n fun j hj => by
          have b1 := k1 ⟨(η, j), le j hj.le⟩
          have b2 := (k2 ⟨(η, j), le j hj.le⟩).const_mul (-m L s s1 s2 η.1 (n - 1 - j))
          have := (b1.add b2).const_mul η.1
          rw [abs_of_nonneg e0, abs_neg] at this
          have k := this.mono le_rfl (show _ ≤ η.1 * (|C1| + R * ((1 + η.1 * a) ^ (n - 1 - j) - 1) * |C2|) by
            gcongr; exact um _ (by omega))
          refine (congrArg (GB s p _) ?_).mp k
          funext z; ring
      have e : U L s s1 s2 η.1 n = fun z => ∑ j ∈ range n, η.1 * (vt L s s1 s2 η.1 ((S s η.1)^[j] z) -
          m L s s1 s2 η.1 (n - 1 - j) * chi s η.1 ((S s η.1)^[j] z)) := funext fun z => U_sum η.1 n z
      rw [e]
      refine t.mono le_rfl ?_
      rw [sum_range_reflect (fun i => η.1 * (|C1| + R * ((1 + η.1 * a) ^ i - 1) * |C2|)) n]
      have := sum_range_sub (fun i => (1 + η.1 * a) ^ i) n
      rw [pow_zero] at this
      rw [← this]
      refine sum_le_sum fun i _ => ?_
      have q1 : 1 ≤ (1 + η.1 * a) ^ i := one_le_pow₀ (by have := mul_nonneg e0 a0; linarith)
      have : (1 + η.1 * a) ^ (i + 1) - (1 + η.1 * a) ^ i = η.1 * (a * (1 + η.1 * a) ^ i) := by ring
      rw [this]
      gcongr
      obtain ⟨Y, hY⟩ : ∃ Y, Y = (1 + η.1 * a) ^ i := ⟨_, rfl⟩
      rw [← hY] at q1 ⊢
      rw [ha]
      nlinarith [mul_nonneg (abs_nonneg C1) (sub_nonneg.mpr q1), mul_nonneg R0 (abs_nonneg C2)]
  have bd : ∀ (η : Eta) (n : ℕ), n * η.1 ≤ Θ → (1 + η.1 * a) ^ n - 1 ≤ exp (a * Θ) := fun η n hn => by
    have : (1 + η.1 * a) ^ n ≤ exp (a * Θ) := by
      calc _ ≤ exp (η.1 * a) ^ n := by
            have := mul_nonneg η.2.1 a0
            gcongr; rw [add_comm]; exact add_one_le_exp _
        _ = exp (a * (n * η.1)) := by rw [← exp_nat_mul]; ring_nf
        _ ≤ _ := by gcongr
    linarith
  refine ⟨p, (1 + R) * exp (a * Θ), by positivity, fun η n hn => ?_⟩
  have E0 := (exp_pos (a * Θ)).le
  have g := (key η n hn).mono le_rfl (bd η n hn)
  refine ⟨g.mono le_rfl (by nlinarith), ?_⟩
  have := proj_le P g.b0
  rw [← hR] at this
  exact this.trans (by nlinarith)

/-- **The corrector has a mean of order `η²`.** -/
theorem U_mean (P : Pot L s s1 s2 s3 M) (Θ : ℝ) : ∃ K, 0 ≤ K ∧ ∀ (η : Eta) (n : ℕ), n * η.1 ≤ Θ → 0 < η.1 →
    |∫ z, U L s s1 s2 η.1 n z ∂mu L| ≤ K * η.1 ^ 2 := by
  obtain ⟨p, C, C0, hC⟩ := U_bounds P Θ
  obtain ⟨K1, K10, h1⟩ := mean_chi P
  obtain ⟨K2, K20, h2⟩ := mean_ths P
  obtain ⟨q1, D1, d1⟩ := ub_vt P
  obtain ⟨q2, D2, d2⟩ := ub_chi P
  obtain ⟨A1, A10, a1⟩ := drift P Θ q1
  obtain ⟨A2, A20, a2⟩ := drift P Θ q2
  obtain ⟨q3, D3, d3⟩ := ub_ths P
  have D10 : 0 ≤ D1 := (d1 ⟨1, zero_le_one, le_rfl⟩).nonneg
  have D20 : 0 ≤ D2 := (d2 ⟨1, zero_le_one, le_rfl⟩).nonneg
  obtain ⟨k, hk⟩ : ∃ k, k = |kap L s / 12| := ⟨_, rfl⟩
  have k0 : 0 ≤ k := hk ▸ abs_nonneg _
  refine ⟨|Θ| * ((A1 * D1 + (K2 + k * K1)) + C * (A2 * D2 + K1)), by positivity, fun η n hn e0 => ?_⟩
  have le : ∀ i ≤ n, (i : ℝ) * η.1 ≤ Θ := fun i hi => le_trans (by
    have : (i : ℝ) ≤ n := by exact_mod_cast hi
    gcongr) hn
  have ichi := int_of P (gb_meas (d2 η)) (d2 η).b0
  have mv : |∫ z, vt L s s1 s2 η.1 z ∂mu L| ≤ (K2 + k * K1) * η.1 ^ 2 := by
    have : ∫ z, vt L s s1 s2 η.1 z ∂mu L = ∫ z, ths s s1 s2 η.1 z ∂mu L + ∫ z, -(kap L s / 12) * chi s η.1 z ∂mu L :=
      integral_add (int_of P (gb_meas (d3 η)) (d3 η).b0) (ichi.const_mul _)
    rw [this, integral_const_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_neg, ← hk, add_mul, mul_assoc]
    gcongr
    exacts [h2 η e0, h1 η]
  have e : (fun z => U L s s1 s2 η.1 n z) = fun z => ∑ j ∈ range n, η.1 * (vt L s s1 s2 η.1 ((S s η.1)^[j] z) -
      m L s s1 s2 η.1 (n - 1 - j) * chi s η.1 ((S s η.1)^[j] z)) := funext fun z => U_sum η.1 n z
  have i1 := fun j (hj : j ≤ n) => a1 η j (le j hj) _ D1 (gb_meas (d1 η)) (d1 η).b0
  have i2 := fun j (hj : j ≤ n) => a2 η j (le j hj) _ D2 (gb_meas (d2 η)) (d2 η).b0
  have ii : ∀ j ∈ range n, Integrable (fun z => η.1 * (vt L s s1 s2 η.1 ((S s η.1)^[j] z) -
      m L s s1 s2 η.1 (n - 1 - j) * chi s η.1 ((S s η.1)^[j] z))) (mu L) := fun j hj =>
    ((i1 j (mem_range.mp hj).le).1.sub ((i2 j (mem_range.mp hj).le).1.const_mul _)).const_mul _
  rw [e, integral_finsetSum _ ii]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _j ∈ range n, η.1 * (((A1 * D1 + (K2 + k * K1)) + C * (A2 * D2 + K1)) * η.1 ^ 2) := by
        refine sum_le_sum fun j hj => ?_
        have hj := (mem_range.mp hj).le
        have y : ∫ z, (vt L s s1 s2 η.1 ((S s η.1)^[j] z) - m L s s1 s2 η.1 (n - 1 - j) * chi s η.1 ((S s η.1)^[j] z)) ∂mu L =
            ∫ z, vt L s s1 s2 η.1 ((S s η.1)^[j] z) ∂mu L -
              m L s s1 s2 η.1 (n - 1 - j) * ∫ z, chi s η.1 ((S s η.1)^[j] z) ∂mu L := by
          rw [← integral_const_mul]
          exact integral_sub (i1 j hj).1 ((i2 j hj).1.const_mul _)
        rw [integral_const_mul, y, abs_mul, abs_of_pos e0]
        gcongr
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, add_mul, mul_assoc C]
        have x1 : |∫ z, vt L s s1 s2 η.1 ((S s η.1)^[j] z) ∂mu L| ≤ (A1 * D1 + (K2 + k * K1)) * η.1 ^ 2 := by
          have := abs_add_le (∫ z, vt L s s1 s2 η.1 ((S s η.1)^[j] z) ∂mu L - ∫ z, vt L s s1 s2 η.1 z ∂mu L)
            (∫ z, vt L s s1 s2 η.1 z ∂mu L)
          rw [sub_add_cancel] at this
          have := (i1 j hj).2
          linarith
        have x2 : |∫ z, chi s η.1 ((S s η.1)^[j] z) ∂mu L| ≤ (A2 * D2 + K1) * η.1 ^ 2 := by
          have := abs_add_le (∫ z, chi s η.1 ((S s η.1)^[j] z) ∂mu L - ∫ z, chi s η.1 z ∂mu L)
            (∫ z, chi s η.1 z ∂mu L)
          rw [sub_add_cancel] at this
          have := (i2 j hj).2
          have := h1 η
          linarith
        gcongr
        exact (hC η _ (le _ (by omega))).2
    _ = (n * η.1) * (((A1 * D1 + (K2 + k * K1)) + C * (A2 * D2 + K1)) * η.1 ^ 2) := by
        rw [sum_const, card_range, nsmul_eq_mul]; ring
    _ ≤ |Θ| * (((A1 * D1 + (K2 + k * K1)) + C * (A2 * D2 + K1)) * η.1 ^ 2) := by
        gcongr; exact hn.trans (le_abs_self _)
    _ = _ := by ring

/-- `E v ∂ᵥ U n = m n`. -/
theorem m_ibp (P : Pot L s s1 s2 s3 M) {p : ℕ} {C : ℝ} {η : ℝ} {n : ℕ} (h : GB s p C (U L s s1 s2 η n)) :
    ∫ z, fderiv ℝ (U L s s1 s2 η n) z (0, z.2) ∂mu L = m L s s1 s2 η n := ibp_v P h

/-- **Telescoping.** Along any sequence of points the sum of `vt` is the corrector at the start, plus the terms
that measure how far the sequence is from the leapfrog map. -/
theorem telescope (η : ℝ) (K : ℕ) (z : ℕ → Z) :
    ∑ k ∈ range K, η * vt L s s1 s2 η (z k) = U L s s1 s2 η K (z 0) +
      ∑ k ∈ range K, (η * m L s s1 s2 η (K - 1 - k) * chi s η (z k) +
        (U L s s1 s2 η (K - 1 - k) (z (k + 1)) - U L s s1 s2 η (K - 1 - k) (S s η (z k)))) := by
  have t := sum_range_sub' (fun k => U L s s1 s2 η (K - k) (z k)) K
  simp only [Nat.sub_self, Nat.sub_zero] at t
  have : U L s s1 s2 η 0 (z K) = 0 := rfl
  rw [this, sub_zero] at t
  rw [← t, ← sum_add_distrib]
  refine sum_congr rfl fun k hk => ?_
  have hk := mem_range.mp hk
  have e : K - k = (K - 1 - k) + 1 := by omega
  have e' : K - (k + 1) = K - 1 - k := by omega
  rw [e, e', U_succ]; ring

end RTS.Corrector
