import RTS.Directional.PoissonEquation.KineticStartDerivatives

/-!
# Two schedules, moments and the semigroup property (paper: `lem:poisson`)

* `keep_good`: the moved start is followed without correction.
* `merge_good`: with step `1/n`, the moved start meets the original one after `n` steps.
* `Lyap`, `moment`: exponential moments of a Lyapunov function, uniformly in the number of steps.
* `semigroup`: expectations after `m + l` steps.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal

namespace RTS.Schedules

open ShiftedNoise KineticChain ChainBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section schedules

abbrev P1 : (E × E) →L[ℝ] E := ContinuousLinearMap.fst ℝ E E
abbrev P2 : (E × E) →L[ℝ] E := ContinuousLinearMap.snd ℝ E E

theorem P1_le : ‖(P1 : (E × E) →L[ℝ] E)‖ ≤ 1 := ContinuousLinearMap.norm_fst_le ℝ E E
theorem P2_le : ‖(P2 : (E × E) →L[ℝ] E)‖ ≤ 1 := ContinuousLinearMap.norm_snd_le ℝ E E

theorem smul_le {r R B : ℝ} {L : (E × E) →L[ℝ] E} (hr : |r| ≤ R) (hL : ‖L‖ ≤ B) : ‖r • L‖ ≤ R * B :=
  (ContinuousLinearMap.opNorm_smul_le r L).trans
    (mul_le_mul hr hL (norm_nonneg L) ((abs_nonneg r).trans hr))

noncomputable def ka (h : ℝ) (j : ℕ) : (E × E) →L[ℝ] E := P1 + (j * h) • P2
noncomputable def kc (_ : ℕ) : (E × E) →L[ℝ] E := P2

theorem keep_good {n : ℕ} {h : ℝ} (h0 : 0 < h) (hn : n * h ≤ 1) :
    Good (E := E) n h 14 (ka h) kc where
  sched :=
    { a0 := fun w => by simp [ka]
      c0 := fun w => rfl
      step := fun j w => by
        change w.1 + (((j + 1 : ℕ) : ℝ) * h) • w.2 = w.1 + ((j : ℝ) * h) • w.2 + h • w.2
        push_cast; module }
  ha := fun j hj => by
    have hj' : (j : ℝ) * h ≤ 1 := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) h0.le).trans hn
    have a1 := smul_le (E := E) (r := j * h) (R := 1) (by rw [abs_of_nonneg (by positivity)]; exact hj')
      P2_le
    exact (norm_add_le (P1 : (E × E) →L[ℝ] E) _).trans (by linarith [P1_le (E := E)])
  hc := fun j _ => (P2_le (E := E)).trans (by norm_num)
  hd := fun j _ => by
    have : (kc (j + 1) - kc j : (E × E) →L[ℝ] E) = 0 := sub_self _
    rw [this]
    have : ‖(0 : (E × E) →L[ℝ] E)‖ = 0 := ContinuousLinearMap.opNorm_zero
    rw [this]; positivity

/-- The correction that closes the position gap. -/
noncomputable def kap (n : ℕ) : (E × E) →L[ℝ] E :=
  (-(6 * (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1))) • (P1 + (((n : ℝ) - 1) / (2 * n)) • P2)

theorem kap_le {n : ℕ} (hn : 2 ≤ n) : ‖(kap n : (E × E) →L[ℝ] E)‖ ≤ 12 := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have d : 0 < (n : ℝ) ^ 2 - 1 := by nlinarith
  have a1 := smul_le (E := E) (r := ((n : ℝ) - 1) / (2 * n)) (R := 1 / 2) (by
    rw [abs_of_nonneg (div_nonneg (by linarith) (by positivity)), div_le_div_iff₀ (by positivity)
      (by norm_num)]; linarith) P2_le
  have a2 : ‖P1 + (((n : ℝ) - 1) / (2 * n)) • (P2 : (E × E) →L[ℝ] E)‖ ≤ 3 / 2 :=
    (norm_add_le (P1 : (E × E) →L[ℝ] E) _).trans (by linarith [P1_le (E := E)])
  refine (smul_le (R := 8) (by
    rw [abs_neg, abs_of_nonneg (by positivity), div_le_iff₀ d]; nlinarith) a2).trans (by norm_num)

noncomputable def mc (n j : ℕ) : (E × E) →L[ℝ] E :=
  (1 - (j : ℝ) / n) • (P2 + ((j : ℝ) / n) • kap n)

noncomputable def ma (n j : ℕ) : (E × E) →L[ℝ] E :=
  P1 + ((1 / (n : ℝ)) * (j - j * (j + 1) / (2 * n))) • P2 +
    ((1 / (n : ℝ)) * (j * (j + 1) / (2 * n) - j * (j + 1) * (2 * j + 1) / (6 * (n : ℝ) ^ 2))) • kap n

theorem merge_good {n : ℕ} (hn : 2 ≤ n) : Good (E := E) n (1 / n) 14 (ma n) (mc n) where
  sched :=
    { a0 := fun w => by simp [ma]
      c0 := fun w => by simp [mc]
      step := fun j w => by
        have h0 : (n : ℝ) ≠ 0 := by positivity
        change w.1 + ((1 / (n : ℝ)) * (((j + 1 : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) + 1) /
            (2 * n))) • w.2 + ((1 / (n : ℝ)) * (((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) + 1) / (2 * n) -
            ((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) + 1) * (2 * ((j + 1 : ℕ) : ℝ) + 1) /
              (6 * (n : ℝ) ^ 2))) • kap n w =
          w.1 + ((1 / (n : ℝ)) * (j - j * (j + 1) / (2 * n))) • w.2 +
            ((1 / (n : ℝ)) * (j * (j + 1) / (2 * n) - j * (j + 1) * (2 * j + 1) / (6 * (n : ℝ) ^ 2))) •
              kap n w + (1 / (n : ℝ)) • ((1 - ((j + 1 : ℕ) : ℝ) / n) • (w.2 + (((j + 1 : ℕ) : ℝ) / n) •
                kap n w))
        push_cast
        match_scalars <;> field_simp <;> ring }
  ha := fun j hj => by
    have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
    have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have n0 : (0 : ℝ) < n := by linarith
    have a1 := smul_le (E := E) (r := (1 / (n : ℝ)) * (j - j * (j + 1) / (2 * n))) (R := 1) (by
      have e : (1 / (n : ℝ)) * (j - j * (j + 1) / (2 * n)) = j * (2 * n - (j + 1)) / (2 * n ^ 2) := by
        field_simp
      rw [e, abs_of_nonneg (div_nonneg (mul_nonneg j0 (by linarith)) (by positivity)),
        div_le_one (by positivity)]
      nlinarith) P2_le
    have a2 := smul_le (E := E) (r := (1 / (n : ℝ)) * (j * (j + 1) / (2 * n) -
        j * (j + 1) * (2 * j + 1) / (6 * (n : ℝ) ^ 2))) (R := 1) (by
      have e : (1 / (n : ℝ)) * (j * (j + 1) / (2 * n) - j * (j + 1) * (2 * j + 1) / (6 * (n : ℝ) ^ 2)) =
          j * (j + 1) * (3 * n - (2 * j + 1)) / (6 * n ^ 3) := by field_simp; ring
      have p0 : (0 : ℝ) ≤ 3 * n - (2 * j + 1) := by linarith
      rw [e, abs_of_nonneg (by positivity), div_le_one (by positivity)]
      have q1 : (j : ℝ) * (j + 1) ≤ 2 * n ^ 2 := by nlinarith
      calc _ ≤ 2 * (n : ℝ) ^ 2 * (3 * n) := by
            refine mul_le_mul q1 (by linarith) p0 (by positivity)
        _ = _ := by ring) (kap_le hn)
    have t1 := norm_add_le (P1 : (E × E) →L[ℝ] E)
      (((1 / (n : ℝ)) * (j - j * (j + 1) / (2 * n))) • P2)
    refine (norm_add_le _ (((1 / (n : ℝ)) * (j * (j + 1) / (2 * n) -
        j * (j + 1) * (2 * j + 1) / (6 * (n : ℝ) ^ 2))) • (kap n : (E × E) →L[ℝ] E))).trans ?_
    linarith [P1_le (E := E)]
  hc := fun j hj => by
    have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have n0 : (0 : ℝ) < n := by linarith
    have hj' : (j : ℝ) / n ≤ 1 := by rw [div_le_one n0]; exact_mod_cast hj
    have j0 : (0 : ℝ) ≤ (j : ℝ) / n := by positivity
    have a1 := smul_le (E := E) (r := (j : ℝ) / n) (R := 1) (by rwa [abs_of_nonneg j0]) (kap_le hn)
    have a2 := (norm_add_le (P2 : (E × E) →L[ℝ] E) (((j : ℝ) / n) • kap n)).trans
      (add_le_add P2_le a1)
    refine (smul_le (r := 1 - (j : ℝ) / n) (R := 1) (by rw [abs_of_nonneg (by linarith)]; linarith)
      a2).trans (by norm_num)
  hd := fun j hj => by
    have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have n0 : (0 : ℝ) < n := by linarith
    have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
    have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have e : (mc n (j + 1) - mc n j : (E × E) →L[ℝ] E) = (-(1 / (n : ℝ))) • P2 +
        ((1 / (n : ℝ)) * (1 - (2 * j + 1) / n)) • kap n := by
      rw [mc, mc]; push_cast
      match_scalars <;> field_simp <;> ring
    rw [e]
    have a1 := smul_le (E := E) (r := -(1 / (n : ℝ))) (R := 1 / n)
      (by rw [abs_neg, abs_of_pos (by positivity)]) P2_le
    have a2 := smul_le (E := E) (r := (1 / (n : ℝ)) * (1 - (2 * j + 1) / n)) (R := 1 / n) (by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (n : ℝ))]
      refine mul_le_of_le_one_right (by positivity) (abs_le.mpr ⟨?_, ?_⟩)
      · have : (2 * (j : ℝ) + 1) / n ≤ 2 := by rw [div_le_iff₀ n0]; linarith
        linarith
      · have : 0 ≤ (2 * (j : ℝ) + 1) / n := by positivity
        linarith) (kap_le hn)
    refine (norm_add_le ((-(1 / (n : ℝ))) • (P2 : (E × E) →L[ℝ] E)) _).trans ?_
    have : 0 < 1 / (n : ℝ) := by positivity
    linarith

theorem merge_end {n : ℕ} (hn : 2 ≤ n) (w : E × E) : ma n n w = 0 ∧ mc n n w = 0 := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (n : ℝ) ≠ 0 := by positivity
  have d : (n : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  constructor
  · change w.1 + ((1 / (n : ℝ)) * (n - n * (n + 1) / (2 * n))) • w.2 +
      ((1 / (n : ℝ)) * (n * (n + 1) / (2 * n) - n * (n + 1) * (2 * n + 1) / (6 * (n : ℝ) ^ 2))) •
        ((-(6 * (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1))) • (w.1 + (((n : ℝ) - 1) / (2 * n)) • w.2)) = 0
    match_scalars <;> field_simp <;> ring
  · change (1 - (n : ℝ) / n) • (w.2 + ((n : ℝ) / n) • kap n w) = 0
    rw [div_self n0, sub_self, zero_smul]

end schedules

/-- A Lyapunov function for the chains with step `1/n`, `n ≥ n₀`. -/
structure Lyap [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (s : E → E) (γ : ℝ)
    (V : E × E → ℝ) (κ K θ₀ Cv : ℝ) (n₀ : ℕ) : Prop where
  cont : Continuous V
  nonneg : ∀ z, 0 ≤ V z
  κ0 : 0 < κ
  κ1 : κ ≤ 1
  K0 : 0 ≤ K
  θ0 : 0 < θ₀
  Cv0 : 0 ≤ Cv
  n2 : 2 ≤ n₀
  slow : ∀ z w, V (z + w) ≤ 2 * V z + Cv * (1 + ‖w‖ ^ 2)
  drift : ∀ n ≥ n₀, ∀ θ, 0 ≤ θ → θ ≤ θ₀ → ∀ z,
    ∫⁻ ζ, ENNReal.ofReal (exp (θ * V (stp s γ (1 / n) z ζ))) ∂stdGaussian E ≤
      ENNReal.ofReal (exp (θ * ((1 - κ / n) * V z + K / n)))

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {s : E → E} {γ : ℝ}
  {V : E × E → ℝ} {κ K θ₀ Cv : ℝ} {n₀ : ℕ}

theorem moment (hs : Continuous s) (L : Lyap s γ V κ K θ₀ Cv n₀) {n : ℕ} (hn : n₀ ≤ n) (z : E × E)
    (m : ℕ) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ θ₀) :
    ∫⁻ o, ENNReal.ofReal (exp (θ * V (pth s γ (1 / n) z m o))) ∂PN E ≤
      ENNReal.ofReal (exp (θ * ((1 - κ / n) ^ m * V z + K / κ))) := by
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (by have := L.n2; omega : 1 ≤ n)
  have n0 : (0 : ℝ) < n := by linarith
  have κ0 := L.κ0
  have q0 : 0 ≤ 1 - κ / n := by
    have : κ / n ≤ 1 := by rw [div_le_one n0]; linarith [L.κ1]
    linarith
  have q1 : 1 - κ / n ≤ 1 := by have : 0 ≤ κ / n := by positivity
                                linarith
  have mV := L.cont.measurable
  induction m generalizing θ with
  | zero =>
    simp only [pth, pow_zero, one_mul, lintegral_const, measure_univ, mul_one]
    refine ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ h0))
    have := div_nonneg L.K0 κ0.le
    linarith
  | succ m ih =>
    have ms := (continuous_stp (γ := γ) (h := 1 / n) hs).measurable
    have l := lintegral_next (measurable_pth (γ := γ) (h := 1 / n) hs z m)
      (f := fun p => ENNReal.ofReal (exp (θ * V (stp s γ (1 / n) p.1 p.2))))
      ((mV.comp ms).const_mul θ).exp.ennreal_ofReal
    have θ' : θ * (1 - κ / n) ≤ θ₀ := (mul_le_of_le_one_right h0 q1).trans h1
    have mm := (measurable_pth (γ := γ) (h := 1 / n) hs z m).mono (past_le m) le_rfl
    calc _ = _ := l
      _ ≤ ∫⁻ o, ENNReal.ofReal (exp (θ * (1 - κ / n) * V (pth s γ (1 / n) z m o))) *
          ENNReal.ofReal (exp (θ * (K / n))) ∂PN E := by
          refine lintegral_mono fun o => (L.drift n hn θ h0 h1 _).trans (le_of_eq ?_)
          rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]; congr 2; ring
      _ ≤ ENNReal.ofReal (exp (θ * (1 - κ / n) * ((1 - κ / n) ^ m * V z + K / κ))) *
          ENNReal.ofReal (exp (θ * (K / n))) := by
          have m3 : Measurable fun o => ENNReal.ofReal
              (exp (θ * (1 - κ / n) * V (pth s γ (1 / n) z m o))) :=
            ((mV.comp mm).const_mul _).exp.ennreal_ofReal
          rw [lintegral_mul_const _ m3]
          gcongr
          exact ih (mul_nonneg h0 q0) θ'
      _ = _ := by
          rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]; congr 2
          rw [pow_succ]; field_simp; ring

theorem moment' (hs : Continuous s) (L : Lyap s γ V κ K θ₀ Cv n₀) {n : ℕ} (hn : n₀ ≤ n) (z : E × E)
    (m : ℕ) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ θ₀) :
    ∫⁻ o, ENNReal.ofReal (exp (θ * V (pth s γ (1 / n) z m o))) ∂PN E ≤
      ENNReal.ofReal (exp (θ₀ * (K / κ)) * exp (θ * V z)) := by
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (by have := L.n2; omega : 1 ≤ n)
  have κ0 := L.κ0
  have q0 : 0 ≤ 1 - κ / n := by
    have : κ / n ≤ 1 := by rw [div_le_one (by linarith)]; linarith [L.κ1]
    linarith
  have q1 : (1 - κ / n) ^ m ≤ 1 := pow_le_one₀ q0 (by
    have := div_nonneg κ0.le (by linarith : (0 : ℝ) ≤ n)
    linarith)
  refine (moment hs L hn z m h0 h1).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [← exp_add]
  refine exp_le_exp.mpr ?_
  have a1 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (L.nonneg z) q1) h0
  have a2 := mul_le_mul_of_nonneg_right h1 (div_nonneg L.K0 κ0.le)
  linarith

/-- The expectation of `f` after `m` steps of size `1/n`. -/
noncomputable def Ex (s : E → E) (γ : ℝ) (n : ℕ) (f : E × E → ℝ) (m : ℕ) (z : E × E) : ℝ :=
  ∫ o, f (pth s γ (1 / n) z m o) ∂PN E

/-- Measurable functions with exponential growth in `V`. -/
def Gr (V : E × E → ℝ) (θ A : ℝ) (f : E × E → ℝ) : Prop :=
  Measurable f ∧ ∀ z, |f z| ≤ A * exp (θ * V z)

theorem Gr.nonneg {θ A : ℝ} {f : E × E → ℝ} (h : Gr V θ A f) : 0 ≤ A := by
  have := (abs_nonneg _).trans (h.2 0)
  exact nonneg_of_mul_nonneg_left this (exp_pos _)

theorem integrable_pth (hs : Continuous s) (L : Lyap s γ V κ K θ₀ Cv n₀) {n : ℕ} (hn : n₀ ≤ n)
    {θ A : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ θ₀) {f : E × E → ℝ} (hf : Gr V θ A f) (z : E × E) (m : ℕ) :
    Integrable (fun o => f (pth s γ (1 / n) z m o)) (PN E) := by
  have mm := (measurable_pth (γ := γ) (h := 1 / n) hs z m).mono (past_le m) le_rfl
  have i1 : Integrable (fun o => exp (θ * V (pth s γ (1 / n) z m o))) (PN E) := by
    refine ⟨((L.cont.measurable.comp mm).const_mul θ).exp.aestronglyMeasurable, ?_⟩
    exact (hasFiniteIntegral_iff_ofReal (.of_forall fun o => (exp_pos _).le)).mpr
      ((moment' hs L hn z m h0 h1).trans_lt ENNReal.ofReal_lt_top)
  exact (i1.const_mul A).mono' (hf.1.comp mm).aestronglyMeasurable (.of_forall fun o => hf.2 _)

theorem measurable_Ex (hs : Continuous s) {n : ℕ} {f : E × E → ℝ} (hf : Measurable f) (m : ℕ) :
    Measurable (Ex s γ n f m) := by
  have m1 : ∀ m, Measurable fun p : (E × E) × (ℕ → E) => pth s γ (1 / n) p.1 m p.2 := by
    intro m; induction m with
    | zero => exact measurable_fst
    | succ m ih =>
      exact (continuous_stp hs).measurable.comp (ih.prodMk ((measurable_pi_apply m).comp measurable_snd))
  have m2 : StronglyMeasurable fun p : (E × E) × (ℕ → E) => f (pth s γ (1 / n) p.1 m p.2) :=
    (hf.comp (m1 m)).stronglyMeasurable
  exact (m2.integral_prod_right' (ν := PN E)).measurable

theorem Ex_le (hs : Continuous s) (L : Lyap s γ V κ K θ₀ Cv n₀) {n : ℕ} (hn : n₀ ≤ n)
    {θ A : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ θ₀) {f : E × E → ℝ} (hf : Gr V θ A f) (m : ℕ) :
    Gr V θ (A * exp (θ₀ * (K / κ))) (Ex s γ n f m) := by
  refine ⟨measurable_Ex hs hf.1 m, fun z => ?_⟩
  refine (norm_integral_le_lintegral_norm (μ := PN E)
    fun o => f (pth s γ (1 / n) z m o)).trans ?_
  have A0 := hf.nonneg
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  calc _ ≤ ∫⁻ o, ENNReal.ofReal A * ENNReal.ofReal (exp (θ * V (pth s γ (1 / n) z m o))) ∂PN E := by
        refine lintegral_mono fun o => ?_
        rw [← ENNReal.ofReal_mul A0]; exact ENNReal.ofReal_le_ofReal (hf.2 _)
    _ ≤ ENNReal.ofReal A * ENNReal.ofReal (exp (θ₀ * (K / κ)) * exp (θ * V z)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        gcongr; exact moment' hs L hn z m h0 h1
    _ = _ := by rw [← ENNReal.ofReal_mul A0, mul_assoc]

theorem Ex_succ (hs : Continuous s) (L : Lyap s γ V κ K θ₀ Cv n₀) {n : ℕ} (hn : n₀ ≤ n)
    {θ A : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ θ₀) {f : E × E → ℝ} (hf : Gr V θ A f) (m : ℕ) (z : E × E) :
    Ex s γ n f (m + 1) z = Ex s γ n (Ex s γ n f 1) m z := by
  have ms := (continuous_stp (γ := γ) (h := 1 / n) hs).measurable
  have l := integral_next (measurable_pth (γ := γ) (h := 1 / n) hs z m)
    (f := fun p => f (stp s γ (1 / n) p.1 p.2)) (hf.1.comp ms) (integrable_pth hs L hn h0 h1 hf z (m + 1))
  refine Eq.trans l (integral_congr_ae (.of_forall fun o => ?_))
  have k := integral_next (n := 0) (X := fun _ : ℕ → E => pth s γ (1 / n) z m o) measurable_const
    (f := fun p => f (stp s γ (1 / n) p.1 p.2)) (hf.1.comp ms)
    (integrable_pth hs L hn h0 h1 hf (pth s γ (1 / n) z m o) 1)
  simp only [integral_const, probReal_univ, one_smul] at k
  exact k.symm

theorem semigroup (hs : Continuous s) (L : Lyap s γ V κ K θ₀ Cv n₀) {n : ℕ} (hn : n₀ ≤ n)
    {θ A : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ θ₀) {f : E × E → ℝ} (hf : Gr V θ A f) (m l : ℕ) (z : E × E) :
    Ex s γ n f (m + l) z = Ex s γ n (Ex s γ n f l) m z := by
  induction l generalizing A f with
  | zero =>
    have : Ex s γ n f 0 = f := funext fun z => by simp [Ex, pth]
    rw [this, add_zero]
  | succ l ih =>
    rw [← add_assoc, Ex_succ hs L hn h0 h1 hf, ih (Ex_le hs L hn h0 h1 hf 1)]
    congr 1
    funext z'
    exact (Ex_succ hs L hn h0 h1 hf l z').symm

end RTS.Schedules
