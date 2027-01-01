import RTS.Adjusted.OffShell.OffShellLimitPath

/-!
# Quarter turns from the mode (paper: `prop:off-shell`(v))

For `θ = π/2` the first trajectory from the mode ends at `|x| ≈ (π/2) √D`. If `β̄ < 0`, as for KDK steps, the second trajectory is accepted.
It ends inside of the shell (`below`), where all further trajectories are rejected (`quarter`).

`below`: with `φ = log m`, `A = φ(0)` and `S = sin (√2 (θ - s))` the function `√2 q S + φ cos (√2 (θ - s))` has the derivative
`-√2 S (e^φ - 1 - φ) ≤ 0`, so `φ(θ) ≤ A cos (√2 θ) - √2 ∫ S (e^φ - 1 - φ)`, and `R = r² - log r² + φ`.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.ShelQuarter

open Sampler ShelPlane ShelLim ShelFlow ShelSign ShelRand ShelList ShelChain ShelNext ShelPath

/-- `m ≤ r²` for `r ≥ 1`. -/
theorem m_le {r : ℝ} (r1 : 1 < r) (t : ℝ) : ShelFlow.mt r t ≤ r ^ 2 := by
  have a := key (by linarith : 0 < r) t
  have r2 : 0 < r ^ 2 - 1 := by nlinarith
  by_contra hc
  rw [not_le] at hc
  have := mul_pos r2 (sub_pos.mpr hc)
  nlinarith [mul_nonneg (sq_nonneg r) (sq_nonneg (qq r t))]

/-- `log m ≥ log r² - (r² - 1) t²`. -/
theorem log_ge {r : ℝ} (r1 : 1 < r) {t : ℝ} (t0 : 0 ≤ t) : log (r ^ 2) - (r ^ 2 - 1) * t ^ 2 ≤ log (ShelFlow.mt r t) := by
  have r0 : 0 < r := by linarith
  have z := at_zero r
  -- `q ≥ -(r² - 1) t`
  have a : Monotone fun t => qq r t + (r ^ 2 - 1) * t := by
    have d : ∀ t, HasDerivAt (fun t => qq r t + (r ^ 2 - 1) * t) (1 - ShelFlow.mt r t + (r ^ 2 - 1)) t := fun t =>
      ((dq r t).add ((hasDerivAt_id t).const_mul (r ^ 2 - 1))).congr_deriv (by ring)
    refine monotone_of_deriv_nonneg (fun t => (d t).differentiableAt) fun t => ?_
    rw [(d t).deriv]; linarith [m_le r1 t]
  have b : MonotoneOn (fun t => log (ShelFlow.mt r t) + (r ^ 2 - 1) * t ^ 2) (Ici 0) := by
    have d : ∀ t, HasDerivAt (fun t => log (ShelFlow.mt r t) + (r ^ 2 - 1) * t ^ 2) (2 * qq r t + (r ^ 2 - 1) * (2 * t)) t := fun t => by
      have := ((dm r t).log (mpos r0 t).ne').add (((hasDerivAt_id t).pow 2).const_mul (r ^ 2 - 1))
      refine this.congr_deriv ?_
      have := (mpos r0 t).ne'
      simp only [id]
      field_simp
      ring
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun t _ => (d t).continuousAt.continuousWithinAt)
      (fun t _ => (d t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [interior_Ici, mem_Ioi] at ht
    rw [(d t).deriv]
    have := a ht.le
    simp only [z.1, mul_zero, add_zero] at this
    linarith
  have c := b (mem_Ici.mpr le_rfl) (mem_Ici.mpr t0) t0
  simp only [z.2] at c
  linarith

theorem log_num : (0.9 : ℝ) ≤ log ((π / 2) ^ 2) := by
  have p := pi_gt_d4
  rw [le_log_iff_exp_le (by positivity)]
  have e : exp (0.9 : ℝ) ^ 10 = exp 1 ^ 9 := by rw [← exp_nat_mul, ← exp_nat_mul]; norm_num
  refine le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (by positivity) ?_
  rw [e]
  calc exp 1 ^ 9 ≤ 2.7182818286 ^ 9 := pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le 9
    _ ≤ ((3.1415 / 2) ^ 2) ^ 10 := by norm_num
    _ ≤ _ := by gcongr

theorem sqrt_two_num : (1.4142 : ℝ) < √2 ∧ √2 < 1.4143 :=
  ⟨(lt_sqrt (by norm_num)).mpr (by norm_num), (sqrt_lt' (by norm_num)).mpr (by norm_num)⟩

theorem cos_num : cos (√2 * (π / 2)) ≤ -0.58 := by
  obtain ⟨s1, s2⟩ := sqrt_two_num
  have p1 := pi_gt_d4
  have p2 := pi_lt_d4
  obtain ⟨y, hy⟩ : ∃ y, y = (√2 - 1) * (π / 2) := ⟨_, rfl⟩
  have y1 : 0.65 ≤ y := by rw [hy]; nlinarith
  have y2 : y ≤ 0.651 := by rw [hy]; nlinarith
  have e : √2 * (π / 2) = y + π / 2 := by rw [hy]; ring
  rw [e, cos_add_pi_div_two]
  have a := sin_gt_sub_cube (x := y) (by linarith)
  have b : y ^ 3 ≤ 0.651 ^ 3 := pow_le_pow_left₀ (by linarith) y2 3
  norm_num at b ⊢
  linarith

/-- **A quarter turn from `|x| = (π/2) √D` ends inside of the shell.** -/
theorem below : Rt (π / 2) (π / 2) < 1 := by
  obtain ⟨r, hr⟩ : ∃ r, r = π / 2 := ⟨_, rfl⟩
  have p1 := pi_gt_d4
  have p2 := pi_lt_d4
  obtain ⟨s1, s2⟩ := sqrt_two_num
  have r1 : 1.5707 < r := by rw [hr]; linarith
  have r2 : r < 1.5708 := by rw [hr]; linarith
  have r0 : 0 < r := by linarith
  have rr : r ^ 2 ≤ 2.46742 := by nlinarith
  have A := log_num
  have B := cos_num
  rw [← hr] at A B ⊢
  have z := at_zero r
  have w0 : 0 < √(2 : ℝ) := by positivity
  have ww : √(2 : ℝ) * √2 = 2 := mul_self_sqrt (by norm_num)
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ → ℝ, Φ = fun s => √2 * qq r s * sin (√2 * (r - s)) + log (ShelFlow.mt r s) * cos (√2 * (r - s)) := ⟨_, rfl⟩
  have d : ∀ s, HasDerivAt Φ (√2 * sin (√2 * (r - s)) * (1 - ShelFlow.mt r s + log (ShelFlow.mt r s))) s := fun s => by
    rw [hΦ]
    have a : HasDerivAt (fun s => √2 * (r - s)) (-√2) s := by
      simpa using ((hasDerivAt_id s).const_sub r).const_mul √2
    have b := (((dq r s).const_mul √2).mul a.sin).add (((dm r s).log (mpos r0 s).ne').mul a.cos)
    refine b.congr_deriv ?_
    have := (mpos r0 s).ne'
    generalize cos (√2 * (r - s)) = C
    generalize sin (√2 * (r - s)) = D
    field_simp
    linear_combination (-(qq r s) * C) * ww
  have cont : ∀ s, ContinuousAt Φ s := fun s => (d s).continuousAt
  have m0 := mpos r0
  -- the first quarter of a unit of time
  have a1 : AntitoneOn (fun s => Φ s + 0.3 * s) (Icc 0 (1 / 4)) := by
    have d' : ∀ s, HasDerivAt (fun s => Φ s + 0.3 * s) (√2 * sin (√2 * (r - s)) * (1 - ShelFlow.mt r s + log (ShelFlow.mt r s)) + 0.3) s :=
      fun s => ((d s).add ((hasDerivAt_id s).const_mul 0.3)).congr_deriv (by ring)
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun s _ => (d' s).continuousAt.continuousWithinAt)
      (fun s _ => (d' s).differentiableAt.differentiableWithinAt) fun s hs => ?_
    rw [interior_Icc] at hs
    rw [(d' s).deriv]
    have S : 0.78 ≤ sin (√2 * (r - s)) := by
      obtain ⟨y, hy⟩ : ∃ y, y = √2 * (r - s) - π / 2 := ⟨_, rfl⟩
      have e : √2 * (r - s) = y + π / 2 := by rw [hy]; ring
      have y1 : 0 ≤ y := by rw [hy]; nlinarith [hs.1, hs.2]
      have y2 : y ≤ 0.652 := by rw [hy]; nlinarith [hs.1, hs.2, mul_pos w0 hs.1]
      rw [e, sin_add_pi_div_two]
      have := one_sub_sq_div_two_le_cos (x := y)
      nlinarith
    have L := log_ge (by linarith : 1 < r) hs.1.le
    have s2' : s ^ 2 ≤ 1 / 16 := by nlinarith [hs.1, hs.2]
    obtain ⟨φ, hφ⟩ : ∃ φ, φ = log (ShelFlow.mt r s) := ⟨_, rfl⟩
    have φ0 : 0.8 ≤ φ := by rw [hφ]; nlinarith [sq_nonneg s]
    have q := quadratic_le_exp_of_nonneg (show 0 ≤ φ by linarith)
    have e : exp φ = ShelFlow.mt r s := by rw [hφ, exp_log (m0 s)]
    rw [← hφ, ← e]
    have g : 0.32 ≤ exp φ - 1 - φ := by nlinarith
    have k : 1.1 ≤ √2 * sin (√2 * (r - s)) := by nlinarith
    nlinarith
  -- the rest
  have a2 : AntitoneOn Φ (Icc (1 / 4) r) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun s _ => (cont s).continuousWithinAt)
      (fun s _ => (d s).differentiableAt.differentiableWithinAt) fun s hs => ?_
    rw [interior_Icc] at hs
    rw [(d s).deriv]
    have S : 0 ≤ sin (√2 * (r - s)) := by
      refine sin_nonneg_of_nonneg_of_le_pi (mul_nonneg w0.le (by linarith [hs.2])) ?_
      nlinarith [hs.1, hs.2]
    have l := log_le_sub_one_of_pos (m0 s)
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg w0.le S) (by linarith)
  have b1 := a1 (left_mem_Icc.mpr (by norm_num)) (right_mem_Icc.mpr (by norm_num)) (by norm_num)
  have b2 := a2 (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith)) (by linarith)
  have e0 : Φ 0 = log (r ^ 2) * cos (√2 * r) := by rw [hΦ]; simp [z.1, z.2]
  have e1 : Φ r = log (ShelFlow.mt r r) := by rw [hΦ]; simp
  simp only [e0, mul_zero, add_zero] at b1
  rw [e1] at b2
  have i := inv r0 r
  rw [Rt_eq]
  nlinarith

theorem Rt_pos {r : ℝ} (r0 : 0 < r) (t : ℝ) : 0 < Rt r t := by
  rw [Rt_eq]; have := mpos r0 t; positivity

/-- **Quarter turns with `β̄ < 0`.** After `n + 2` iterations from the mode the chain is at `|x| ≈ r₁ √D` with a radius `r₁ < 1` and
probability at least `1 - ε`. -/
theorem quarter {J : Type*} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J] (P : Measure J) [IsProbabilityMeasure P]
    {l : J → List Sub} (hl : ∀ j, Comp (l j)) (hβ : bbar P l < 0) : ∃ r₁ : ℝ, 0 < r₁ ∧ r₁ < 1 ∧ r₁ ^ 2 = Rt (π / 2) (π / 2) ∧
    ∀ (n : ℕ) {ε : ℝ}, 0 < ε → ∃ d : ℝ, 0 < d ∧ ∃ H₀ : ℝ, 0 < H₀ ∧ ∃ D₀ : ℕ, 2 ≤ D₀ ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
      D₀ ≤ Module.finrank ℝ E → ∀ (K : ℕ) (h : ℝ), H₀ ≤ h → h / √(Module.finrank ℝ E : ℝ) ≤ d →
        |K * h / √(Module.finrank ℝ E : ℝ) - π / 2| ≤ d →
          1 - ENNReal.ofReal ε ≤ (pos l K (Measure.pi fun _ : Fin K => P) h ^ (n + 2)) (0 : E) (shell E r₁ ε) := by
  have p1 := pi_gt_three
  have t0 : 0 < π / 2 := by positivity
  have t1 : 1 < π / 2 := by linarith
  have b := below
  have b0 := Rt_pos t0 (π / 2)
  have r0 : 0 < √(Rt (π / 2) (π / 2)) := sqrt_pos.mpr b0
  have r1 : √(Rt (π / 2) (π / 2)) < 1 := by rw [sqrt_lt' one_pos, one_pow]; exact b
  have hP : π / 2 ≤ π / √2 := by
    refine div_le_div_of_nonneg_left pi_pos.le (by positivity) ?_
    rw [sqrt_le_left (by norm_num)]; norm_num
  refine ⟨√(Rt (π / 2) (π / 2)), r0, r1, sq_sqrt b0.le, fun n ε ε0 => ?_⟩
  obtain ⟨d, d0, H₀, H0, D₀, hD₀, H⟩ := mode_path P hl t0 1 (fun j => if j = 0 then π / 2 else √(Rt (π / 2) (π / 2))) (by simp)
    (fun j hj => by
      have : j = 0 := by omega
      subst this; simp)
    (fun j hj => by
      have : j = 0 := by omega
      subst this
      simp only [if_true]
      exact mul_neg_of_neg_of_pos hβ (sub_pos.mpr (lt_of_gt t1 (no_return t0 t1.ne' t0 (hP.trans_lt half_lt)))))
    (by
      simp only [one_ne_zero, if_false]
      exact mul_pos_of_neg_of_neg hβ (sub_neg.mpr (gt_of_lt r0 r1 (no_return r0 r1.ne t0 (hP.trans_lt half_lt))))) n ε0
  refine ⟨d, d0, H₀, H0, D₀, hD₀, ?_⟩
  intro E _ _ _ _ _ hD K h h0 h1 hK
  have := H E hD K h h0 h1 hK
  simp only [one_ne_zero, if_false] at this
  rwa [show n + 2 = 1 + (1 + n) by ring]

end RTS.ShelQuarter
