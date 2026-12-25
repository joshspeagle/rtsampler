import RTS.Bias.SmallArcs.SmallArcGap
import RTS.Dynamics.PolarGaussian.SphereMoments

/-!
# Taylor expansion of the Gaussian flow on polynomials in `(R, q)` (paper: `res:clean-series`)

`R = |x|²`, `q = x·u`. Polynomials in `(R, q)` are lists of monomials, and `lieL` is their derivative along `eq:Rq`.
The Taylor polynomial of `f ∘ φ_S` in `S` has an error of `L²(π ⊗ unif)` norm at most `S^N ‖𝒜^N f‖` (`taylor`),
because the flow preserves the law. The same invariance gives the moments of `R` and of the refreshed direction
(`mom_succ`, `dirM_succ`).
-/

open Real Set MeasureTheory Measure Filter Topology ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.CleanSeriesTaylor

open Sampler FlowMap RadialChain CleanSeriesPath CleanSeriesLip CleanSeriesGap ReversibleChain

/-! ### Polynomials -/

/-- The polynomial `∑ a Rⁱ qʲ` of a list of monomials `(a, i, j)`. -/
def evL (l : List (ℝ × ℕ × ℕ)) (R q : ℝ) : ℝ := (l.map fun m => m.1 * R ^ m.2.1 * q ^ m.2.2).sum

/-- The derivative along `Ṙ = 2q`, `q̇ = 1 - c (R - q²)`. -/
def lieL (c : ℝ) (l : List (ℝ × ℕ × ℕ)) : List (ℝ × ℕ × ℕ) :=
  l.flatMap fun m => [(2 * m.1 * m.2.1, m.2.1 - 1, m.2.2 + 1), (m.1 * m.2.2, m.2.1, m.2.2 - 1),
    (-(m.1 * m.2.2 * c), m.2.1 + 1, m.2.2 - 1), (m.1 * m.2.2 * c, m.2.1, m.2.2 + 1)]

theorem evL_nil (R q : ℝ) : evL [] R q = 0 := rfl

theorem evL_cons (m : ℝ × ℕ × ℕ) (l : List (ℝ × ℕ × ℕ)) (R q : ℝ) :
    evL (m :: l) R q = m.1 * R ^ m.2.1 * q ^ m.2.2 + evL l R q := by simp [evL]

theorem evL_append (l l' : List (ℝ × ℕ × ℕ)) (R q : ℝ) : evL (l ++ l') R q = evL l R q + evL l' R q := by simp [evL]

theorem lieL_cons (c : ℝ) (m : ℝ × ℕ × ℕ) (l : List (ℝ × ℕ × ℕ)) :
    lieL c (m :: l) = [(2 * m.1 * m.2.1, m.2.1 - 1, m.2.2 + 1), (m.1 * m.2.2, m.2.1, m.2.2 - 1),
      (-(m.1 * m.2.2 * c), m.2.1 + 1, m.2.2 - 1), (m.1 * m.2.2 * c, m.2.1, m.2.2 + 1)] ++ lieL c l := by
  simp [lieL]

theorem evL_deriv {c t : ℝ} {R q : ℝ → ℝ} (hR : HasDerivAt R (2 * q t) t) (hq : HasDerivAt q (1 - c * (R t - q t ^ 2)) t)
    (l : List (ℝ × ℕ × ℕ)) : HasDerivAt (fun t => evL l (R t) (q t)) (evL (lieL c l) (R t) (q t)) t := by
  induction l with
  | nil => simpa [evL, lieL] using hasDerivAt_const t (0 : ℝ)
  | cons m l ih =>
    obtain ⟨a, i, j⟩ := m
    simp only [evL_cons, lieL_cons, evL_append, evL_nil]
    refine ((((hR.fun_pow i).const_mul a).fun_mul (hq.fun_pow j)).fun_add ih).congr_deriv ?_
    rcases j with _ | j
    · simp; ring
    · simp only [Nat.add_sub_cancel]; push_cast; ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The polynomial at a phase point. -/
noncomputable def ev (l : List (ℝ × ℕ × ℕ)) (z : Phase E) : ℝ := evL l (‖z.1‖ ^ 2) ⟪z.1, (z.2 : E)⟫

theorem ev_append (l l' : List (ℝ × ℕ × ℕ)) (z : Phase E) : ev (l ++ l') z = ev l z + ev l' z := evL_append _ _ _ _

theorem ev_cont (l : List (ℝ × ℕ × ℕ)) : Continuous (ev l : Phase E → ℝ) := by
  induction l with
  | nil => exact continuous_const
  | cons m l ih =>
    have h1 : Continuous fun z : Phase E => m.1 * (‖z.1‖ ^ 2) ^ m.2.1 * ⟪z.1, (z.2 : E)⟫ ^ m.2.2 := by fun_prop
    exact (h1.add ih).congr fun z => (evL_cons _ _ _ _).symm

theorem ev_bound (l : List (ℝ × ℕ × ℕ)) : ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ z : Phase E, |ev l z| ≤ C * (1 + ‖z.1‖) ^ k := by
  induction l with
  | nil => exact ⟨0, le_rfl, 0, fun z => by simp [ev, evL]⟩
  | cons m l ih =>
    obtain ⟨C, C0, k, h⟩ := ih
    obtain ⟨a, i, j⟩ := m
    refine ⟨|a| + C, by positivity, (2 * i + j) + k, fun z => ?_⟩
    have n0 := norm_nonneg z.1
    have o : (1 : ℝ) ≤ 1 + ‖z.1‖ := by linarith
    have hq : |⟪z.1, (z.2 : E)⟫| ≤ ‖z.1‖ := by
      have := abs_real_inner_le_norm z.1 (z.2 : E)
      rwa [norm_dir, mul_one] at this
    have h1 : |a * (‖z.1‖ ^ 2) ^ i * ⟪z.1, (z.2 : E)⟫ ^ j| ≤ |a| * (1 + ‖z.1‖) ^ (2 * i + j) := by
      have e0 : |(‖z.1‖ ^ 2) ^ i| = (‖z.1‖ ^ 2) ^ i := abs_of_nonneg (by positivity)
      rw [abs_mul, abs_mul, e0, abs_pow, pow_add, pow_mul, mul_assoc]
      have e1 : (‖z.1‖ ^ 2) ^ i ≤ ((1 + ‖z.1‖) ^ 2) ^ i := by gcongr; linarith
      have e2 : |⟪z.1, (z.2 : E)⟫| ^ j ≤ (1 + ‖z.1‖) ^ j := by gcongr; linarith
      gcongr
    have p1 : (1 + ‖z.1‖) ^ (2 * i + j) ≤ (1 + ‖z.1‖) ^ ((2 * i + j) + k) := pow_le_pow_right₀ o (by omega)
    have p2 : (1 + ‖z.1‖) ^ k ≤ (1 + ‖z.1‖) ^ ((2 * i + j) + k) := pow_le_pow_right₀ o (by omega)
    change |evL ((a, i, j) :: l) _ _| ≤ _
    rw [evL_cons, add_mul]
    refine (abs_add_le _ _).trans (add_le_add (h1.trans ?_) ((h z).trans ?_))
    · exact mul_le_mul_of_nonneg_left p1 (abs_nonneg _)
    · exact mul_le_mul_of_nonneg_left p2 C0

variable [FiniteDimensional ℝ E] {c : ℝ}

/-- The derivative along the flow. -/
theorem along (c : ℝ) (l : List (ℝ × ℕ × ℕ)) (z : Phase E) (t : ℝ) :
    HasDerivAt (fun t => ev l (flow (pull c) t z)) (ev (lieL c l) (flow (pull c) t z)) t := by
  have r := isRay_flow (pull_lip (E := E) c) z
  have h0 := red_deriv r
  have h1 : HasDerivAt (fun t => ‖(flow (pull c) t z).1‖ ^ 2)
      (2 * ⟪(flow (pull c) t z).1, ((flow (pull c) t z).2 : E)⟫) t := SturmFlow.fst_deriv h0 t
  have h2 : HasDerivAt (fun t => ⟪(flow (pull c) t z).1, ((flow (pull c) t z).2 : E)⟫)
      (1 - c * (‖(flow (pull c) t z).1‖ ^ 2 - ⟪(flow (pull c) t z).1, ((flow (pull c) t z).2 : E)⟫ ^ 2)) t :=
    SturmFlow.snd_deriv h0 t
  have h3 := evL_deriv (R := fun t => ‖(flow (pull c) t z).1‖ ^ 2)
    (q := fun t => ⟪(flow (pull c) t z).1, ((flow (pull c) t z).2 : E)⟫) h1 h2 l
  exact h3

/-- The derivative changes the parity in the direction. -/
theorem parity (c : ℝ) {l : List (ℝ × ℕ × ℕ)} {s : ℝ} (h : ∀ z : Phase E, ev l (Sampler.flip z) = s * ev l z) (z : Phase E) :
    ev (lieL c l) (Sampler.flip z) = -s * ev (lieL c l) z := by
  have h1 := along c l (Sampler.flip z) 0
  have e : (fun t => ev l (flow (pull c) t (Sampler.flip z))) = fun t => s * ev l (flow (pull c) (-t) z) := by
    funext t
    rw [flow_neg (pull_lip c), ← h, Sampler.flip_flip]
  have h2 : HasDerivAt (fun t => s * ev l (flow (pull c) (-t) z)) (-s * ev (lieL c l) z) 0 := by
    have h3 := along c l z (-0)
    have h4 := (h3.scomp 0 (hasDerivAt_neg (0 : ℝ))).const_mul s
    simp only [neg_zero, flow_zero (pull_lip c)] at h4
    refine h4.congr_deriv ?_
    simp
  rw [e] at h1
  have := h1.unique h2
  rwa [flow_zero (pull_lip c)] at this

theorem parity_iter (c : ℝ) {l : List (ℝ × ℕ × ℕ)} (h : ∀ z : Phase E, ev l (Sampler.flip z) = ev l z) (k : ℕ) (z : Phase E) :
    ev ((lieL c)^[k] l) (Sampler.flip z) = (-1) ^ k * ev ((lieL c)^[k] l) z := by
  induction k generalizing z with
  | zero => simpa using h z
  | succ k ih =>
    rw [Function.iterate_succ_apply', parity c ih, pow_succ]; ring

/-! ### The Taylor remainder -/

/-- The error of the Taylor polynomial of order `N` in the arc. -/
noncomputable def rem (c : ℝ) (N : ℕ) (l : List (ℝ × ℕ × ℕ)) (S : ℝ) (z : Phase E) : ℝ :=
  ev l (flow (pull c) S z) - ∑ k ∈ Finset.range N, S ^ k / k.factorial * ev ((lieL c)^[k] l) z

theorem rem_start (N : ℕ) (l : List (ℝ × ℕ × ℕ)) (z : Phase E) : rem c (N + 1) l 0 z = 0 := by
  rw [rem, flow_zero (pull_lip c), Finset.sum_range_succ', Finset.sum_eq_zero fun k _ => by simp]
  simp

theorem rem_deriv (N : ℕ) (l : List (ℝ × ℕ × ℕ)) (z : Phase E) (t : ℝ) :
    HasDerivAt (fun t => rem c (N + 1) l t z) (rem c N (lieL c l) t z) t := by
  have h1 := along c l z t
  have h2 : HasDerivAt (fun t : ℝ => ∑ k ∈ Finset.range (N + 1), t ^ k / k.factorial * ev ((lieL c)^[k] l) z)
      (∑ k ∈ Finset.range N, t ^ k / k.factorial * ev ((lieL c)^[k] (lieL c l)) z) t := by
    have h3 : HasDerivAt (fun t : ℝ => ∑ k ∈ Finset.range (N + 1), t ^ k / k.factorial * ev ((lieL c)^[k] l) z)
        (∑ k ∈ Finset.range (N + 1), k * t ^ (k - 1) / k.factorial * ev ((lieL c)^[k] l) z) t :=
      HasDerivAt.fun_sum fun k _ => ((hasDerivAt_pow k t).div_const _).mul_const _
    refine h3.congr_deriv ?_
    rw [Finset.sum_range_succ']
    simp only [CharP.cast_eq_zero, zero_mul, zero_div, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Function.iterate_succ_apply, Nat.add_sub_cancel, Nat.factorial_succ]
    have : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast at this ⊢
    congr 1
    field_simp
  exact h1.fun_sub h2

theorem rem_cont (N : ℕ) (l : List (ℝ × ℕ × ℕ)) : Continuous fun p : ℝ × Phase E => rem c N l p.1 p.2 := by
  have h1 := (ev_cont (E := E) l).comp (continuous_flow (pull_lip (E := E) c))
  refine h1.sub (continuous_finsetSum _ fun k _ => ?_)
  exact ((continuous_fst.pow k).div_const _).mul ((ev_cont _).comp continuous_snd)

theorem rem_cont_left (N : ℕ) (l : List (ℝ × ℕ × ℕ)) (z : Phase E) : Continuous fun t : ℝ => rem c N l t z := by
  have h1 : Continuous fun t : ℝ => flow (pull c) t z := (isRay_flow (pull_lip (E := E) c) z).continuous
  have h2 : Continuous fun t : ℝ => ev l (flow (pull c) t z) := (ev_cont l).comp h1
  unfold rem
  exact h2.sub (continuous_finsetSum _ fun k _ => ((continuous_id.pow k).div_const _).mul continuous_const)

/-- The Cauchy-Schwarz inequality on an interval. -/
theorem sq_int_le {g : ℝ → ℝ} (hg : Continuous g) {S : ℝ} (hS : 0 ≤ S) :
    (∫ t in (0 : ℝ)..S, g t) ^ 2 ≤ S * ∫ t in (0 : ℝ)..S, g t ^ 2 := by
  rcases hS.eq_or_lt with h | h
  · simp [← h]
  set m := (∫ t in (0 : ℝ)..S, g t) / S with hm
  have e : ∫ t in (0 : ℝ)..S, g t = m * S := by rw [hm]; field_simp
  have h0 : 0 ≤ ∫ t in (0 : ℝ)..S, (g t - m) ^ 2 := intervalIntegral.integral_nonneg hS fun t _ => sq_nonneg _
  have e2 : ∀ t, (g t - m) ^ 2 = g t ^ 2 + (-(2 * m) * g t + m ^ 2) := fun t => by ring
  simp only [e2] at h0
  have i1 : IntervalIntegrable (fun t => g t ^ 2) volume 0 S := (hg.pow 2).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun t => -(2 * m) * g t) volume 0 S := (hg.const_mul _).intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun _ : ℝ => m ^ 2) volume 0 S := continuous_const.intervalIntegrable _ _
  have i4 : IntervalIntegrable (fun t => -(2 * m) * g t + m ^ 2) volume 0 S := i2.add i3
  rw [intervalIntegral.integral_add i1 i4, intervalIntegral.integral_add i2 i3,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, e, sub_zero, smul_eq_mul] at h0
  rw [e]
  nlinarith

variable [MeasurableSpace E] [BorelSpace E]

theorem ev_memLp [Nontrivial E] (l : List (ℝ × ℕ × ℕ)) : MemLp (ev l : Phase E → ℝ) 2 (gp E) := by
  obtain ⟨C, C0, k, h⟩ := ev_bound (E := E) l
  have h1 : MemLp (fun x : E => (1 + ‖x‖) ^ k) 2 (stdGaussian E) := by
    rw [memLp_two_iff_integrable_sq (by fun_prop)]
    refine ((int_weight (E := E) 0 1).const_mul ((k * 2).factorial * exp 1)).mono' (by fun_prop) (.of_forall fun x => ?_)
    have n0 := norm_nonneg x
    rw [Real.norm_of_nonneg (by positivity), ← pow_mul]
    have := Real.pow_div_factorial_le_exp (1 + ‖x‖) (by positivity) (k * 2)
    rw [div_le_iff₀ (by positivity), exp_add] at this
    refine this.trans (le_of_eq ?_)
    simp; ring
  refine MemLp.of_le_mul (c := C) (h1.comp_measurePreserving mp_pos) (ev_cont l).aestronglyMeasurable (.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, Function.comp_apply, Real.norm_of_nonneg (by have := norm_nonneg z.1; positivity)]
  exact h z

theorem normsq_toLp {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {f : X → ℝ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [← ReversibleChain.norm_sq]; exact integral_congr_ae (hf.coeFn_toLp.mono fun x hx => by simp only [hx])

theorem mean_le {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {f : X → ℝ} (hf : MemLp f 2 μ) :
    |∫ x, f x ∂μ| ≤ ‖hf.toLp f‖ := by
  refine abs_le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [normsq_toLp]
  have h := variance_nonneg f μ
  rw [variance_eq_sub hf] at h
  have e : ∫ x, (f ^ 2) x ∂μ = ∫ x, f x ^ 2 ∂μ := rfl
  linarith

variable (E) in
/-- The norm of a polynomial in `L²(π ⊗ unif)`. -/
noncomputable def nm (l : List (ℝ × ℕ × ℕ)) : ℝ := √(∫ z : Phase E, ev l z ^ 2 ∂gp E)

theorem nm_nonneg (l : List (ℝ × ℕ × ℕ)) : 0 ≤ nm E l := Real.sqrt_nonneg _

section taylor

variable [Nontrivial E] (hc : c * ((Module.finrank ℝ E : ℝ) - 1) = 1) (hD : 2 ≤ Module.finrank ℝ E)

include hc hD

theorem rem_memLp (N : ℕ) (l : List (ℝ × ℕ × ℕ)) (S : ℝ) : MemLp (rem c N l S : Phase E → ℝ) 2 (gp E) :=
  ((ev_memLp l).comp_measurePreserving (flow_pres hc hD S)).sub
    (memLp_finsetSum _ fun k _ => (ev_memLp ((lieL c)^[k] l)).const_mul (S ^ k / k.factorial))

theorem taylor_lint (N : ℕ) (l : List (ℝ × ℕ × ℕ)) {S : ℝ} (hS : 0 ≤ S) :
    ∫⁻ z : Phase E, ENNReal.ofReal (rem c N l S z ^ 2) ∂gp E ≤
      ENNReal.ofReal (S ^ (2 * N) * ∫ z : Phase E, ev ((lieL c)^[N] l) z ^ 2 ∂gp E) := by
  induction N generalizing l S with
  | zero =>
    have e : ∀ z : Phase E, rem c 0 l S z = ev l (flow (pull c) S z) := fun z => by simp [rem]
    simp only [e]
    have m := (ev_memLp (E := E) l).comp_measurePreserving (flow_pres hc hD S)
    have i1 : Integrable (fun z : Phase E => ev l (flow (pull c) S z) ^ 2) (gp E) := m.integrable_sq
    rw [← ofReal_integral_eq_lintegral_ofReal i1 (.of_forall fun z => sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    have := integral_mp (flow_pres hc hD S) (g := fun z : Phase E => ev l z ^ 2) ((ev_cont l).pow 2).aestronglyMeasurable
    simpa using this
  | succ N ih =>
    obtain ⟨K, hK⟩ : ∃ K, K = ∫ z : Phase E, ev ((lieL c)^[N + 1] l) z ^ 2 ∂gp E := ⟨_, rfl⟩
    have K0 : 0 ≤ K := by rw [hK]; exact integral_nonneg fun z => sq_nonneg _
    have cr : Continuous fun p : ℝ × Phase E => rem c N (lieL c l) p.1 p.2 := rem_cont N (lieL c l)
    have cj : Continuous fun p : ℝ × Phase E => rem c N (lieL c l) p.1 p.2 ^ 2 := cr.pow 2
    have pw : ∀ z : Phase E, ENNReal.ofReal (rem c (N + 1) l S z ^ 2) ≤
        ENNReal.ofReal S * ∫⁻ t in Ioc 0 S, ENNReal.ofReal (rem c N (lieL c l) t z ^ 2) := fun z => by
      have cg := rem_cont_left (c := c) N (lieL c l) z
      have e : ∫ t in (0 : ℝ)..S, rem c N (lieL c l) t z = rem c (N + 1) l S z - rem c (N + 1) l 0 z :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => rem c (N + 1) l t z)
            (f' := fun t => rem c N (lieL c l) t z)
          (fun t _ => rem_deriv N l z t) (cg.intervalIntegrable 0 S)
      rw [rem_start, sub_zero] at e
      have i1 : IntegrableOn (fun t => rem c N (lieL c l) t z ^ 2) (Ioc 0 S) := (cg.pow 2).integrableOn_Ioc
      have h1 := sq_int_le cg hS
      rw [e, intervalIntegral.integral_of_le hS] at h1
      refine (ENNReal.ofReal_le_ofReal h1).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_mul hS, ofReal_integral_eq_lintegral_ofReal i1 (.of_forall fun t => sq_nonneg _)]
    have mj : Measurable fun p : Phase E × ℝ => ENNReal.ofReal (rem c N (lieL c l) p.2 p.1 ^ 2) :=
      (cj.comp continuous_swap).measurable.ennreal_ofReal
    calc _ ≤ ∫⁻ z : Phase E, (ENNReal.ofReal S * ∫⁻ t in Ioc 0 S, ENNReal.ofReal (rem c N (lieL c l) t z ^ 2)) ∂gp E :=
          lintegral_mono pw
      _ = ENNReal.ofReal S * ∫⁻ t in Ioc 0 S, (∫⁻ z : Phase E, ENNReal.ofReal (rem c N (lieL c l) t z ^ 2) ∂gp E) := by
        rw [lintegral_const_mul _ mj.lintegral_prod_right', lintegral_lintegral_swap mj.aemeasurable]
      _ ≤ ENNReal.ofReal S * ∫⁻ _ in Ioc 0 S, ENNReal.ofReal (S ^ (2 * N) * K) := by
        refine mul_le_mul_right (setLIntegral_mono' measurableSet_Ioc fun t ht => (ih (lieL c l) ht.1.le).trans ?_) _
        rw [← Function.iterate_succ_apply, ← hK]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.1.le ht.2 _) K0)
      _ = _ := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hS, ← hK]
        congr 1; ring

/-- **The Taylor bound**: the error of order `N` is at most `S^N ‖𝒜^N f‖` in `L²(π ⊗ unif)`. -/
theorem taylor (N : ℕ) (l : List (ℝ × ℕ × ℕ)) {S : ℝ} (hS : 0 ≤ S) :
    ‖(rem_memLp hc hD N l S).toLp (rem c N l S : Phase E → ℝ)‖ ≤ S ^ N * nm E ((lieL c)^[N] l) := by
  have m := rem_memLp hc hD N l S
  have K0 : 0 ≤ ∫ z : Phase E, ev ((lieL c)^[N] l) z ^ 2 ∂gp E := integral_nonneg fun z => sq_nonneg _
  have h := taylor_lint hc hD N l hS
  rw [← ofReal_integral_eq_lintegral_ofReal m.integrable_sq (.of_forall fun z => sq_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  refine abs_le_of_sq_le_sq' ?_ (mul_nonneg (by positivity) (nm_nonneg _)) |>.2
  rw [normsq_toLp, mul_pow, nm, Real.sq_sqrt K0, ← pow_mul, mul_comm N 2]
  exact h

/-- Derivatives along the flow have mean zero. -/
theorem int_lie (l : List (ℝ × ℕ × ℕ)) : ∫ z : Phase E, ev (lieL c l) z ∂gp E = 0 := by
  have key : ∀ S : ℝ, 0 < S → |∫ z : Phase E, ev (lieL c l) z ∂gp E| ≤ S * nm E ((lieL c)^[2] l) := fun S hS => by
    have m := rem_memLp hc hD 2 l S
    have h1 := (mean_le m).trans (taylor hc hD 2 l hS.le)
    have e : ∀ z : Phase E, rem c 2 l S z = ev l (flow (pull c) S z) - (ev l z + S * ev (lieL c l) z) := fun z => by
      simp [rem, Finset.sum_range_succ]
    have i0 : Integrable (fun z : Phase E => ev l z) (gp E) := (ev_memLp l).integrable (by norm_num)
    have i1 : Integrable (fun z : Phase E => ev (lieL c l) z) (gp E) := (ev_memLp _).integrable (by norm_num)
    have i2 : Integrable (fun z : Phase E => ev l (flow (pull c) S z)) (gp E) :=
      ((ev_memLp l).comp_measurePreserving (flow_pres hc hD S)).integrable (by norm_num)
    have i3 : Integrable (fun z : Phase E => ev l z + S * ev (lieL c l) z) (gp E) := i0.add (i1.const_mul S)
    simp only [e] at h1
    rw [integral_sub i2 i3, integral_add i0 (i1.const_mul S), integral_const_mul,
      integral_mp (flow_pres hc hD S) (ev_cont l).aestronglyMeasurable] at h1
    rw [show ∀ a b : ℝ, a - (a + S * b) = S * -b from fun a b => by ring, abs_mul, abs_neg, abs_of_pos hS, sq, mul_assoc] at h1
    exact le_of_mul_le_mul_left h1 hS
  by_contra h
  have p := abs_pos.mpr h
  have n0 := nm_nonneg (E := E) ((lieL c)^[2] l)
  have := key (|∫ z : Phase E, ev (lieL c l) z ∂gp E| / (2 * (nm E ((lieL c)^[2] l) + 1))) (by positivity)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at this
  nlinarith

end taylor

end RTS.CleanSeriesTaylor
