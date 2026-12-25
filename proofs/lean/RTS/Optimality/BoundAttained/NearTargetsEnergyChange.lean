import RTS.Optimality.BoundAttained.NearTargetsDefs

/-!
# The change of the energy in one step (paper: `thm:optimal`)

Everything here follows from the bounds of the kicks in `LamDefs.KickM` and from the properties `LamDefs.En` of the energy `V`. Write `h = e ^ 2`,
`N = √(1 + |z|²)`, and `Q = 1 + q²` for the size `q` of the random numbers. All bounds are uniform in `|t| ≤ 1`, `e ≤ e₀` and `z`.
* `step_size`: the step has at most the size `(1 + R) (e q + min (1, h Q) N)`. The minimum joins the bounds `size` and `cap` of the kicks.
* `change_size`: the energy changes by at most a multiple of `Q (e N + h N²)`.
* `dom_int`: `Q² exp (l Q / 2)` is integrable. It dominates all functions whose means are used.
* `change_mean`: the mean of the change is at most `h (-c₀ V + C₀) + C (h + h² N²)`.
-/

open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.LamDriftSize

open LamDefs
open ChainStep (mid)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The step as an increment. -/
theorem next_eq (e : ℝ) (z : E × E) (a b : E) : next e z a b = z + (e ^ 2 • z.2 + (e ^ 2 / 2) • a, b) := by
  refine Prod.ext ?_ ?_
  · simp only [next, mid, Prod.fst_add]; module
  · simp only [next, Prod.snd_add]

/-- The number `N = √(1 + |z|²)`. -/
theorem root (z : E × E) : 1 ≤ √(1 + ‖z‖ ^ 2) ∧ √(1 + ‖z‖ ^ 2) ^ 2 = 1 + ‖z‖ ^ 2 ∧ ‖z.2‖ ≤ √(1 + ‖z‖ ^ 2) :=
  ⟨one_le_sqrt.mpr (by linarith [sq_nonneg ‖z‖]), sq_sqrt (by positivity), (norm_snd_le z).trans (le_sqrt_of_sq_le (by linarith))⟩

/-- A bound for small and one for large random numbers, together. -/
theorem kick {R e q N b : ℝ} (h1 : b ≤ R * (e * q + e ^ 2 * (1 + q ^ 2) * N)) (h2 : b ≤ R * (e * q + N)) :
    b ≤ R * (e * q + min 1 (e ^ 2 * (1 + q ^ 2)) * N) := by
  rcases min_cases 1 (e ^ 2 * (1 + q ^ 2)) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
  · rwa [one_mul]
  · exact h1

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {q : Ω → ℝ}
  {r₁ r₂ : ℝ → ℝ → E × E → Ω → E} {s p : E → E} {G : E → E →L[ℝ] E} {V : E × E → ℝ} {e₀ R l c₀ C₀ L t e : ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem C0 (H : En V s p G c₀ C₀) : 0 ≤ C₀ := by
  have h := H.low 0
  have v := H.V0 0
  rw [norm_zero, zero_pow two_ne_zero] at h
  exact nonneg_of_mul_nonneg_left h (by linarith)

/-- **The size of a step.** -/
theorem step_size (K : KickM P q r₁ r₂ s p G e₀ R l) (ht : |t| ≤ 1) (e0 : 0 < e) (he : e ≤ e₀) (z : E × E) (w : Ω) :
    ‖(e ^ 2 • z.2 + (e ^ 2 / 2) • r₁ t e z w, r₂ t e z w)‖ ≤ (1 + R) * (e * q w + min 1 (e ^ 2 * (1 + q w ^ 2)) * √(1 + ‖z‖ ^ 2)) := by
  have R0 := K.R0
  have q0 := K.qn w
  obtain ⟨N1, -, vN⟩ := root z
  have k1 := kick (K.size₁ t ht e e0 he z w) (K.cap₁ t ht e e0 he z w)
  have k2 := kick (K.size₂ t ht e e0 he z w) (K.cap₂ t ht e e0 he z w)
  obtain ⟨N, hN⟩ : ∃ N, N = √(1 + ‖z‖ ^ 2) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = min 1 (e ^ 2 * (1 + q w ^ 2)) := ⟨_, rfl⟩
  rw [← hN, ← hm] at k1 k2 ⊢
  rw [← hN] at N1 vN
  have h1 : e ^ 2 ≤ 1 := pow_le_one₀ e0.le (he.trans K.e1)
  have hm' : e ^ 2 ≤ m := by
    rw [hm]; exact le_min h1 (le_mul_of_one_le_right (by positivity) (by linarith [sq_nonneg (q w)]))
  have m0 : 0 ≤ m := (sq_nonneg e).trans hm'
  have b0 : 0 ≤ e * q w + m * N := by positivity
  rw [Prod.norm_def]
  refine max_le ?_ (k2.trans (by gcongr; linarith))
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < e ^ 2), abs_of_pos (by positivity : 0 < e ^ 2 / 2)]
  have a1 : e ^ 2 * ‖z.2‖ ≤ m * N := by gcongr
  have a2 : e ^ 2 / 2 * ‖r₁ t e z w‖ ≤ 1 * (R * (e * q w + m * N)) := by gcongr; linarith
  have a3 : 0 ≤ e * q w := by positivity
  linarith

/-- The size of a step, without the minimum. -/
theorem step_sq (K : KickM P q r₁ r₂ s p G e₀ R l) (ht : |t| ≤ 1) (e0 : 0 < e) (he : e ≤ e₀) (z : E × E) (w : Ω) :
    ‖(e ^ 2 • z.2 + (e ^ 2 / 2) • r₁ t e z w, r₂ t e z w)‖ ^ 2 ≤ 2 * (1 + R) ^ 2 * (e ^ 2 + e ^ 4 * (1 + ‖z‖ ^ 2)) * (1 + q w ^ 2) ^ 2 := by
  have R0 := K.R0
  have q0 := K.qn w
  obtain ⟨N1, N2, -⟩ := root z
  have k := step_size K ht e0 he z w
  rw [← N2]
  obtain ⟨N, hN⟩ : ∃ N, N = √(1 + ‖z‖ ^ 2) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 1 + q w ^ 2 := ⟨_, rfl⟩
  rw [← hN, ← hQ] at k ⊢
  rw [← hN] at N1
  have Q1 : 1 ≤ Q := by rw [hQ]; linarith [sq_nonneg (q w)]
  have qQ : q w ≤ Q := by rw [hQ]; nlinarith [sq_nonneg (q w - 1)]
  calc _ ≤ ((1 + R) * (e * Q + e ^ 2 * Q * N)) ^ 2 := by
        gcongr
        refine k.trans ?_
        gcongr
        exact min_le_right _ _
    _ = (1 + R) ^ 2 * Q ^ 2 * (e + e ^ 2 * N) ^ 2 := by ring
    _ ≤ (1 + R) ^ 2 * Q ^ 2 * (2 * (e ^ 2 + e ^ 4 * N ^ 2)) := by gcongr; nlinarith [sq_nonneg (e - e ^ 2 * N)]
    _ = _ := by ring

/-- **The change of the energy.** -/
theorem change_size (K : KickM P q r₁ r₂ s p G e₀ R l) (H : En V s p G c₀ C₀) (ht : |t| ≤ 1) (e0 : 0 < e) (he : e ≤ e₀) (z : E × E) (w : Ω) :
    |V (next e z (r₁ t e z w) (r₂ t e z w)) - V z| ≤
      5 * C₀ * (1 + R) ^ 2 * (e * √(1 + ‖z‖ ^ 2) + e ^ 2 * (1 + ‖z‖ ^ 2)) * (1 + q w ^ 2) := by
  have R0 := K.R0
  have q0 := K.qn w
  have C0 := C0 H
  obtain ⟨N1, N2, -⟩ := root z
  have k := step_size K ht e0 he z w
  have g := H.grad z
  rw [next_eq]
  obtain ⟨d, hd⟩ : ∃ d, d = (e ^ 2 • z.2 + (e ^ 2 / 2) • r₁ t e z w, r₂ t e z w) := ⟨_, rfl⟩
  have sc := H.second z d
  have fd := (fderiv ℝ V z).le_opNorm d
  rw [Real.norm_eq_abs] at fd
  rw [← hd] at k ⊢
  obtain ⟨N, hN⟩ : ∃ N, N = √(1 + ‖z‖ ^ 2) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 1 + q w ^ 2 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = min 1 (e ^ 2 * Q) := ⟨_, rfl⟩
  rw [← hN, ← hQ, ← hm] at k
  rw [← hN] at N1 N2 g
  rw [← hN, ← hQ, ← N2]
  have Q1 : 1 ≤ Q := by rw [hQ]; linarith [sq_nonneg (q w)]
  have qQ : q w ≤ Q := by rw [hQ]; nlinarith [sq_nonneg (q w - 1)]
  have q2 : q w ^ 2 ≤ Q := by rw [hQ]; linarith
  have m1 : m ≤ 1 := by rw [hm]; exact min_le_left _ _
  have mQ : m ≤ e ^ 2 * Q := by rw [hm]; exact min_le_right _ _
  have m0 : 0 ≤ m := by rw [hm]; positivity
  obtain ⟨b, hb⟩ : ∃ b, b = e * q w + m * N := ⟨_, rfl⟩
  have b0 : 0 ≤ b := by rw [hb]; positivity
  rw [← hb] at k
  have key : b ^ 2 + N * b ≤ 5 * (e * N + e ^ 2 * N ^ 2) * Q := by
    have a1 : b ^ 2 ≤ 2 * (e ^ 2 * q w ^ 2) + 2 * (m ^ 2 * N ^ 2) := by rw [hb]; nlinarith [sq_nonneg (e * q w - m * N)]
    have a2 : m ^ 2 * N ^ 2 ≤ e ^ 2 * Q * N ^ 2 := by
      gcongr
      calc m ^ 2 = m * m := sq m
        _ ≤ 1 * (e ^ 2 * Q) := by gcongr
        _ = _ := one_mul _
    have a3 : m * N ^ 2 ≤ e ^ 2 * Q * N ^ 2 := by gcongr
    have a4 : e ^ 2 * q w ^ 2 ≤ e ^ 2 * (Q * N ^ 2) := by
      gcongr
      exact q2.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ N1))
    have a5 : N * (e * q w) ≤ N * (e * Q) := by gcongr
    have a6 : 0 ≤ N * (e * Q) := by positivity
    have a7 : N * b = N * (e * q w) + m * N ^ 2 := by rw [hb]; ring
    linarith
  calc _ ≤ |V (z + d) - V z - fderiv ℝ V z d| + |fderiv ℝ V z d| := by
        have := abs_add_le (V (z + d) - V z - fderiv ℝ V z d) (fderiv ℝ V z d)
        rwa [sub_add_cancel] at this
    _ ≤ C₀ * ‖d‖ ^ 2 + C₀ * N * ‖d‖ := by gcongr; exact fd.trans (by gcongr)
    _ ≤ C₀ * ((1 + R) * b) ^ 2 + C₀ * N * ((1 + R) ^ 2 * b) := by
        gcongr
        refine k.trans ?_
        gcongr
        nlinarith
    _ = C₀ * (1 + R) ^ 2 * (b ^ 2 + N * b) := by ring
    _ ≤ C₀ * (1 + R) ^ 2 * (5 * (e * N + e ^ 2 * N ^ 2) * Q) := by gcongr
    _ = _ := by ring

/-- **One function dominates** everything whose mean is used. -/
theorem dom_int (K : KickM P q r₁ r₂ s p G e₀ R l) : Integrable (fun w => (1 + q w ^ 2) ^ 2 * exp (l / 2 * (1 + q w ^ 2))) P := by
  have l0 := K.l0
  have mq := K.mq
  have I : Integrable (fun w => exp (l * q w ^ 2)) P :=
    ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal (.of_forall fun _ => (exp_pos _).le)).mpr K.expq⟩
  refine (I.const_mul (8 / l ^ 2 * exp l)).mono' (by fun_prop) (.of_forall fun w => ?_)
  obtain ⟨y, hy⟩ : ∃ y, y = l / 2 * (1 + q w ^ 2) := ⟨_, rfl⟩
  have y0 : 0 ≤ y := by rw [hy]; positivity
  have a1 : (1 + q w ^ 2) ^ 2 = 4 / l ^ 2 * y ^ 2 := by rw [hy]; field_simp; ring
  have a2 : y ^ 2 ≤ 2 * exp y := by linarith [quadratic_le_exp_of_nonneg y0]
  have a3 : exp l * exp (l * q w ^ 2) = exp y * exp y := by rw [← exp_add, ← exp_add, hy]; congr 1; ring
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), a1, ← hy]
  calc _ ≤ 4 / l ^ 2 * (2 * exp y) * exp y := by gcongr
    _ = 8 / l ^ 2 * (exp y * exp y) := by ring
    _ = _ := by rw [← a3]; ring

/-- The second moment of `Q = 1 + q²`. -/
theorem sq_int (K : KickM P q r₁ r₂ s p G e₀ R l) : Integrable (fun w => (1 + q w ^ 2) ^ 2) P := by
  have l0 := K.l0
  have mq := K.mq
  refine (dom_int K).mono' (by fun_prop) (.of_forall fun w => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact le_mul_of_one_le_right (by positivity) (one_le_exp (by positivity))

/-- The next energy is a measurable function of the random numbers. -/
theorem change_meas (K : KickM P q r₁ r₂ s p G e₀ R l) (cV : Continuous V) (t e : ℝ) (z : E × E) :
    Measurable fun w => V (next e z (r₁ t e z w) (r₂ t e z w)) :=
  cV.measurable.comp ((next_meas (K.m₁ t e) (K.m₂ t e)).comp measurable_prodMk_left)

/-- The kicks are integrable. -/
theorem kick_int (K : KickM P q r₁ r₂ s p G e₀ R l) (e0 : 0 < e) (z : E × E) {r : Ω → E} (mr : Measurable r)
    (hr : ∀ w, ‖r w‖ ≤ R * (e * q w + e ^ 2 * (1 + q w ^ 2) * √(1 + ‖z‖ ^ 2))) : Integrable r P := by
  have R0 := K.R0
  refine ((sq_int K).const_mul (R * (e + e ^ 2 * √(1 + ‖z‖ ^ 2)))).mono' mr.aestronglyMeasurable (.of_forall fun w => (hr w).trans ?_)
  have q0 := K.qn w
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 1 + q w ^ 2 := ⟨_, rfl⟩
  rw [← hQ]
  have Q1 : 1 ≤ Q := by rw [hQ]; linarith [sq_nonneg (q w)]
  have Q2 : Q ≤ Q ^ 2 := by nlinarith
  have qQ : q w ≤ Q ^ 2 := le_trans (by rw [hQ]; nlinarith [sq_nonneg (q w - 1)]) Q2
  calc _ ≤ R * (e * Q ^ 2 + e ^ 2 * Q ^ 2 * √(1 + ‖z‖ ^ 2)) := by gcongr
    _ = _ := by ring

/-- The change of the energy is integrable. -/
theorem change_int (K : KickM P q r₁ r₂ s p G e₀ R l) (H : En V s p G c₀ C₀) [IsProbabilityMeasure P] (ht : |t| ≤ 1) (e0 : 0 < e) (he : e ≤ e₀)
    (z : E × E) : Integrable (fun w => V (next e z (r₁ t e z w) (r₂ t e z w)) - V z) P := by
  have C0 := C0 H
  refine ((sq_int K).const_mul _).mono' ((change_meas K H.smooth.continuous t e z).sub_const _).aestronglyMeasurable
    (.of_forall fun w => (change_size K H ht e0 he z w).trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  nlinarith [sq_nonneg (q w)]

/-- **The mean of the change of the energy.** The part of first order is the dissipation at the midpoint of the step. -/
theorem change_mean [IsProbabilityMeasure P] (K : KickM P q r₁ r₂ s p G e₀ R l) (H : En V s p G c₀ C₀) (Ls : ∀ x y, ‖s x - s y‖ ≤ L * ‖x - y‖) :
    ∃ C, 0 ≤ C ∧ ∀ t, |t| ≤ 1 → ∀ e, 0 < e → e ≤ e₀ → ∀ z, ∫ w, (V (next e z (r₁ t e z w) (r₂ t e z w)) - V z) ∂P ≤
      e ^ 2 * (-c₀ * V z + C₀) + C * (e ^ 2 + e ^ 4 * (1 + ‖z‖ ^ 2)) := by
  have R0 := K.R0
  have C0 := C0 H
  obtain ⟨M, hM⟩ : ∃ M, M = ∫ w, (1 + q w ^ 2) ^ 2 ∂P := ⟨_, rfl⟩
  have M0 : 0 ≤ M := by rw [hM]; exact integral_nonneg fun w => by positivity
  refine ⟨C₀ * (2 * R + |L|) + C₀ * (2 * (1 + R) ^ 2 * M), by positivity, fun t ht e e0 he z => ?_⟩
  have IQ := sq_int K
  have I1 : Integrable (fun w => r₁ t e z w) P := kick_int K e0 z ((K.m₁ t e).comp measurable_prodMk_left) (K.size₁ t ht e e0 he z)
  have I2 : Integrable (fun w => r₂ t e z w) P := kick_int K e0 z ((K.m₂ t e).comp measurable_prodMk_left) (K.size₂ t ht e e0 he z)
  have I0 : Integrable (fun w => (e ^ 2 / 2) • r₁ t e z w) P := I1.smul _
  have I3 : Integrable (fun w => e ^ 2 • z.2 + (e ^ 2 / 2) • r₁ t e z w) P := (integrable_const _).add I0
  have I4 : Integrable (fun w => (e ^ 2 • z.2 + (e ^ 2 / 2) • r₁ t e z w, r₂ t e z w)) P := I3.prodMk I2
  have b1 := K.mean₁ t ht e e0 he z
  have b2 := K.mean₂ t ht e e0 he z
  have g := H.grad z
  have ds := H.diss t ht z (mid (e ^ 2) z)
  obtain ⟨y, hy⟩ : ∃ y, y = mid (e ^ 2) z := ⟨_, rfl⟩
  obtain ⟨m₁, hm₁⟩ : ∃ m, m = ∫ w, r₁ t e z w ∂P := ⟨_, rfl⟩
  obtain ⟨m₂, hm₂⟩ : ∃ m, m = ∫ w, r₂ t e z w ∂P := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = 2 * (1 + R) ^ 2 * (e ^ 2 + e ^ 4 * (1 + ‖z‖ ^ 2)) := ⟨_, rfl⟩
  have ed : ∫ w, (e ^ 2 • z.2 + (e ^ 2 / 2) • r₁ t e z w, r₂ t e z w) ∂P = (e ^ 2 • z.2 + (e ^ 2 / 2) • m₁, m₂) := by
    rw [integral_pair I3 I2, integral_add (integrable_const _) I0, integral_const, integral_smul, probReal_univ, one_smul, hm₁, hm₂]
  have up : ∀ w, V (next e z (r₁ t e z w) (r₂ t e z w)) - V z ≤
      fderiv ℝ V z (e ^ 2 • z.2 + (e ^ 2 / 2) • r₁ t e z w, r₂ t e z w) + C₀ * (T * (1 + q w ^ 2) ^ 2) := fun w => by
    have h1 := (abs_le.mp (H.second z (e ^ 2 • z.2 + (e ^ 2 / 2) • r₁ t e z w, r₂ t e z w))).2
    have h2 := mul_le_mul_of_nonneg_left (step_sq K ht e0 he z w) C0
    rw [← hT] at h2
    rw [next_eq]
    linarith
  have J1 : Integrable (fun w => fderiv ℝ V z (e ^ 2 • z.2 + (e ^ 2 / 2) • r₁ t e z w, r₂ t e z w)) P := (fderiv ℝ V z).integrable_comp I4
  have J2 : Integrable (fun w => C₀ * (T * (1 + q w ^ 2) ^ 2)) P := (IQ.const_mul _).const_mul _
  refine (integral_mono (change_int K H ht e0 he z) (J1.add J2) up).trans ?_
  have e1 : ∫ w, (fderiv ℝ V z (e ^ 2 • z.2 + (e ^ 2 / 2) • r₁ t e z w, r₂ t e z w) + C₀ * (T * (1 + q w ^ 2) ^ 2)) ∂P =
      fderiv ℝ V z (e ^ 2 • z.2 + (e ^ 2 / 2) • m₁, m₂) + C₀ * (T * M) := by
    rw [integral_add J1 J2, (fderiv ℝ V z).integral_comp_comm I4, ed, integral_const_mul, integral_const_mul, hM]
  refine e1.le.trans ?_
  obtain ⟨N1, N2, vN⟩ := root z
  rw [← hm₁] at b1
  rw [← hy, ← hm₂] at b2
  rw [← hy] at ds
  obtain ⟨N, hN⟩ : ∃ N, N = √(1 + ‖z‖ ^ 2) := ⟨_, rfl⟩
  rw [← hN] at b1 b2 g N1 N2 vN
  rw [← N2] at hT ⊢
  have N0 : 0 ≤ N := by linarith
  have e2 : (e ^ 2 • z.2 + (e ^ 2 / 2) • m₁, m₂) = e ^ 2 • (z.2, s z.1 - t • p y - G y z.2) +
      ((e ^ 2 / 2) • m₁, (m₂ - e ^ 2 • (s y - t • p y - G y z.2)) + e ^ 2 • (s y - s z.1)) := by
    refine Prod.ext rfl ?_
    simp only [Prod.snd_add, Prod.smul_snd]; module
  have n1 : ‖(e ^ 2 / 2) • m₁‖ ≤ (2 * R + |L|) * (e ^ 4 * N) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc _ ≤ e ^ 2 / 2 * (R * e ^ 2 * N) := by gcongr
      _ = R / 2 * (e ^ 4 * N) := by ring
      _ ≤ _ := by gcongr; linarith [abs_nonneg L]
  have n2 : ‖(m₂ - e ^ 2 • (s y - t • p y - G y z.2)) + e ^ 2 • (s y - s z.1)‖ ≤ (2 * R + |L|) * (e ^ 4 * N) := by
    have a1 : ‖y - z.1‖ ≤ e ^ 2 / 2 * N := by
      rw [hy, mid, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]; gcongr
    have a2 : ‖e ^ 2 • (s y - s z.1)‖ ≤ e ^ 2 * (|L| * (e ^ 2 / 2 * N)) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < e ^ 2)]
      gcongr
      exact (Ls _ _).trans ((mul_le_mul_of_nonneg_right (le_abs_self L) (norm_nonneg _)).trans (by gcongr))
    refine (norm_add_le _ _).trans ?_
    have a3 : 0 ≤ |L| * (e ^ 4 * N) := by positivity
    have a4 : 0 ≤ R * (e ^ 4 * N) := by positivity
    linarith
  have rest : fderiv ℝ V z ((e ^ 2 / 2) • m₁, (m₂ - e ^ 2 • (s y - t • p y - G y z.2)) + e ^ 2 • (s y - s z.1)) ≤
      C₀ * (2 * R + |L|) * (e ^ 4 * N ^ 2) := by
    refine (Real.le_norm_self _).trans (((fderiv ℝ V z).le_opNorm _).trans ?_)
    calc _ ≤ C₀ * N * ((2 * R + |L|) * (e ^ 4 * N)) := by gcongr; exact max_le n1 n2
      _ = _ := by ring
  rw [e2, map_add, map_smul, smul_eq_mul]
  have a1 := mul_le_mul_of_nonneg_left ds (sq_nonneg e)
  have a2 : 0 ≤ C₀ * (2 * R + |L|) * e ^ 2 := by positivity
  rw [hT]
  linarith

end RTS.LamDriftSize
