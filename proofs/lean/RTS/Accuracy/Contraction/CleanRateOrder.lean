import RTS.Accuracy.Contraction.AutocorrelationTimeOrder
import RTS.Accuracy.Contraction.LogisticContraction
import RTS.Accuracy.Contraction.CleanContractionFactor
import RTS.Accuracy.Contraction.ExactStepCondition

/-!
# The order of the rate (paper: `prop:contraction-limits`)

* `clean`: with exact gradients the laws of two chains approach each other at the rate `4 h m / (5 γ)` or faster if `(m + M) h² ≤ 4 tanh² (γ h / 2)`.
* `RateTime.lower` and `order_ub`: for a Gaussian target of curvature `m` the rate is at most `(2 + γ h) h m / γ`.
* `thr_one`: the threshold of `RateThreshold.threshold` without damping, with `noise_two` as an example of the noise.
* `geo_needs`: the condition `5 h √M ≤ 1 - e^{-γ h}` needs `γ > 5 √M`.
-/

open Finset Real MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.RateClean

open RateTarget RatePair RateEnergy RateKernel RateTransport RandomStep RefreshExpansion RateSharp RateThreshold
open ChainStep (mid)

section clean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {s : E → E} {m M h γ : ℝ}

/-- One step of the two copies, for every refresh vector. -/
theorem clean_step (T : Tgt s m M) (h0 : 0 < h) (γ0 : 0 < γ) (hh : (m + M) * h ^ 2 ≤ 4 * tanh (γ * h / 2) ^ 2) (p : (E × E) × (E × E))
    (o : Unit × E) (σ : ℝ) :
    Sn (ca γ h) (h * (1 + ca γ h) / 2)
        (mid h (Fs s (fun _ _ => 0) (fun _ _ => ContinuousLinearMap.id ℝ E) h (ca γ h) σ (p.1, o)) -
          mid h (Fs s (fun _ _ => 0) (fun _ _ => ContinuousLinearMap.id ℝ E) h (ca γ h) σ (p.2, o)))
        ((Fs s (fun _ _ => 0) (fun _ _ => ContinuousLinearMap.id ℝ E) h (ca γ h) σ (p.1, o)).2 -
          (Fs s (fun _ _ => 0) (fun _ _ => ContinuousLinearMap.id ℝ E) h (ca γ h) σ (p.2, o)).2) ≤
      (1 - 4 * h * m / (5 * γ)) ^ 2 * Sn (ca γ h) (h * (1 + ca γ h) / 2) (mid h p.1 - mid h p.2) (p.1.2 - p.2.2) := by
  obtain ⟨c0, c1⟩ := RateAlgo.ca_lt γ0 h0
  have m0 := T.m0
  have θ0 : 0 < h * (1 + ca γ h) / 2 := by positivity
  obtain ⟨d, hd⟩ : ∃ d, d = mid h p.1 - mid h p.2 := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f, f = p.1.2 - p.2.2 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = s (mid h p.2) - s (mid h p.1) := ⟨_, rfl⟩
  have tw := T.two (mid h p.1) (mid h p.2)
  rw [← hd, ← ha] at tw
  have e1 : mid h (Fs s (fun _ _ => 0) (fun _ _ => ContinuousLinearMap.id ℝ E) h (ca γ h) σ (p.1, o)) -
      mid h (Fs s (fun _ _ => 0) (fun _ _ => ContinuousLinearMap.id ℝ E) h (ca γ h) σ (p.2, o)) = d + (h * (1 + ca γ h) / 2) • (f - h • a) := by
    obtain ⟨o₁, ζ⟩ := o
    rw [Fs_mid, Fs_mid, hd, hf, ha]
    change _ + ((h * (1 + ca γ h) / 2) • (p.1.2 + h • (s (mid h p.1) + 0)) + (h / 2 * σ) • ζ) -
      (_ + ((h * (1 + ca γ h) / 2) • (p.2.2 + h • (s (mid h p.2) + 0)) + (h / 2 * σ) • ζ)) = _
    module
  have e2 : (Fs s (fun _ _ => 0) (fun _ _ => ContinuousLinearMap.id ℝ E) h (ca γ h) σ (p.1, o)).2 -
      (Fs s (fun _ _ => 0) (fun _ _ => ContinuousLinearMap.id ℝ E) h (ca γ h) σ (p.2, o)).2 = ca γ h • (f - h • a) := by
    rw [hf, ha]
    change ca γ h • (p.1.2 + h • (s (mid h p.1) + 0)) + σ • o.2 - (ca γ h • (p.2.2 + h • (s (mid h p.2) + 0)) + σ • o.2) = _
    module
  rw [e1, e2, ← hd, ← hf]
  have cn : (m + M) * ts (ca γ h) (h * (1 + ca γ h) / 2) h ≤ 2 := (cond_iff γ0 h0).mpr hh
  refine (contract_rate c0 c1 θ0 h0 m0 T.mM cn tw).trans (mul_le_mul_of_nonneg_right ?_ (Sn_nonneg c0.le _ _ _))
  have r := rate_ge γ0 h0
  have r' := mul_le_mul_of_nonneg_left r m0.le
  have t0 : 0 ≤ ts (ca γ h) (h * (1 + ca γ h) / 2) h := by
    have : 0 < 1 - ca γ h := by linarith
    unfold ts; positivity
  have x1 : m * ts (ca γ h) (h * (1 + ca γ h) / 2) h ≤ 1 := by
    have := mul_le_mul_of_nonneg_right T.mM t0
    linarith
  have s0 : 0 ≤ √(ca γ h) := Real.sqrt_nonneg _
  refine pow_le_pow_left₀ ?_ ?_ 2
  · have : (1 - √(ca γ h)) * (m * ts (ca γ h) (h * (1 + ca γ h) / 2) h) ≤ 1 * 1 := by
      refine mul_le_mul (by linarith) x1 (by positivity) zero_le_one
    linarith
  · have e : m * (4 / 5 * (h / γ)) = 4 * h * m / (5 * γ) := by field_simp
    rw [e] at r'
    have : m * ((1 - √(ca γ h)) * ts (ca γ h) (h * (1 + ca γ h) / 2) h) =
        (1 - √(ca γ h)) * (m * ts (ca γ h) (h * (1 + ca γ h) / 2) h) := by ring
    change m * ((1 - √(exp (-γ * h))) * ts (exp (-γ * h)) (h * (1 + exp (-γ * h)) / 2) h) = _ at this
    linarith

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Exact gradients.** The laws after `k` steps from two starts have a coupling whose mean square distance of the positions decreases like
`(1 - 4 h m / (5 γ)) ^ (2 k)`. -/
theorem clean (T : Tgt s m M) (h0 : 0 < h) (γ0 : 0 < γ) (hh : (m + M) * h ^ 2 ≤ 4 * tanh (γ * h / 2) ^ 2) (z z' : E × E) (k : ℕ) :
    ∃ Q ∈ Cpl ((rk ((Measure.dirac ()).prod (stdGaussian E)) (Fs s (fun _ _ => 0) (fun _ _ => ContinuousLinearMap.id ℝ E) h (ca γ h) (cs γ h)) ^ k) z)
        ((rk ((Measure.dirac ()).prod (stdGaussian E)) (Fs s (fun _ _ => 0) (fun _ _ => ContinuousLinearMap.id ℝ E) h (ca γ h) (cs γ h)) ^ k) z'),
      ∫⁻ p, ENNReal.ofReal (‖p.1.1 - p.2.1‖ ^ 2) ∂Q ≤
        ENNReal.ofReal ((1 - 4 * h * m / (5 * γ)) ^ (2 * k) * (2 * Sn (ca γ h) (h * (1 + ca γ h) / 2) (mid h z - mid h z') (z.2 - z'.2))) := by
  obtain ⟨c0, c1⟩ := RateAlgo.ca_lt γ0 h0
  have mF : Measurable (Fs s (fun (_ : Unit) _ => (0 : E)) (fun _ _ => ContinuousLinearMap.id ℝ E) h (ca γ h) (cs γ h)) :=
    Fs_meas T.cont (fun _ => continuous_const) fun _ => continuous_const
  let G : (E × E) × (E × E) → ℝ := fun p => Sn (ca γ h) (h * (1 + ca γ h) / 2) (mid h p.1 - mid h p.2) (p.1.2 - p.2.2)
  have cG : Continuous G := by unfold G Sn mid; fun_prop
  have mG : Measurable fun p => ENNReal.ofReal (G p) := cG.measurable.ennreal_ofReal
  have G0 : ∀ p, 0 ≤ G p := fun p => Sn_nonneg c0.le _ _ _
  obtain ⟨q, hq⟩ : ∃ q, q = (1 - 4 * h * m / (5 * γ)) ^ 2 := ⟨_, rfl⟩
  have q0 : 0 ≤ q := by rw [hq]; positivity
  have st : ∀ p, ∫⁻ w, ENNReal.ofReal (G w) ∂rk ((Measure.dirac ()).prod (stdGaussian E))
      (twin (Fs s (fun _ _ => 0) (fun _ _ => ContinuousLinearMap.id ℝ E) h (ca γ h) (cs γ h))) p ≤ ENNReal.ofReal q * ENNReal.ofReal (G p) := fun p => by
    rw [lint_rk (twin_meas mF) mG, ← ENNReal.ofReal_mul q0]
    refine (lintegral_mono fun o => ENNReal.ofReal_le_ofReal (?_ : _ ≤ q * G p)).trans (by rw [lintegral_const, measure_univ, mul_one])
    rw [hq]; exact clean_step T h0 γ0 hh p o (cs γ h)
  have hQ : Measure.dirac (z, z') ∈ Cpl (Measure.dirac z) (Measure.dirac z') :=
    ⟨Measure.map_dirac' measurable_fst _, Measure.map_dirac' measurable_snd _⟩
  have c := cpl_pow (μ := (Measure.dirac ()).prod (stdGaussian E)) mF hQ k
  rw [Measure.dirac_bind (Kernel.measurable _), Measure.dirac_bind (Kernel.measurable _)] at c
  refine ⟨_, c, ?_⟩
  have cost := cost_cpl_pow mG st k (Measure.dirac (z, z'))
  rw [lintegral_dirac' _ mG, ← ENNReal.ofReal_pow q0, ← ENNReal.ofReal_mul (by positivity)] at cost
  have po : ∀ p : (E × E) × (E × E), ENNReal.ofReal (‖p.1.1 - p.2.1‖ ^ 2) ≤ ENNReal.ofReal 2 * ENNReal.ofReal (G p) := fun p => by
    rw [← ENNReal.ofReal_mul zero_le_two]
    refine ENNReal.ofReal_le_ofReal ?_
    have := pos_le c0 c1 h0 (p.1.1 - p.2.1) (p.1.2 - p.2.2)
    have e : p.1.1 - p.2.1 + (h / 2) • (p.1.2 - p.2.2) = mid h p.1 - mid h p.2 := by unfold mid; module
    rwa [e] at this
  refine (lintegral_mono po).trans ?_
  rw [lintegral_const_mul _ mG]
  refine (mul_le_mul_right cost _).trans ?_
  rw [← ENNReal.ofReal_mul zero_le_two]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [hq, ← pow_mul]; simp only [G]; ring

end clean

/-! ### Elementary facts about the step -/

theorem exp_frac {γ h : ℝ} (h0 : 0 < h) (γ0 : 0 < γ) : exp (-γ * h) * (1 + γ * h) ≤ 1 := by
  have g0 : 0 < γ * h := mul_pos γ0 h0
  have e : exp (-γ * h) * exp (γ * h) = 1 := by rw [← exp_add]; simp
  have := mul_le_mul_of_nonneg_left (add_one_le_exp (γ * h)) (exp_pos (-γ * h)).le
  linarith

/-- The rate in `RateTime.lower` is at most `(2 + γ h) h m / γ`. -/
theorem order_ub {γ h m : ℝ} (h0 : 0 < h) (γ0 : 0 < γ) (m0 : 0 < m) :
    (1 + exp (-γ * h)) * (h ^ 2 * m) / (1 - exp (-γ * h)) ≤ (2 + γ * h) * (h * m / γ) := by
  have a := exp_frac h0 γ0
  have g0 : 0 < γ * h := mul_pos γ0 h0
  have c1 : exp (-γ * h) < 1 := exp_lt_one_iff.mpr (by linarith)
  rw [div_le_iff₀ (by linarith)]
  have e : (2 + γ * h) * (h * m / γ) * (1 - exp (-γ * h)) = h ^ 2 * m / (γ * h) * ((2 + γ * h) * (1 - exp (-γ * h))) := by field_simp
  rw [e]
  have k : (1 + exp (-γ * h)) * (γ * h) ≤ (2 + γ * h) * (1 - exp (-γ * h)) := by nlinarith
  calc _ = h ^ 2 * m / (γ * h) * ((1 + exp (-γ * h)) * (γ * h)) := by field_simp
    _ ≤ _ := by gcongr

/-- The condition on the step can hold only if the refresh rate is above `5 √M`. -/
theorem geo_needs {γ h M : ℝ} (h0 : 0 < h) (γ0 : 0 < γ) (geo : 5 * √M * h ≤ 1 - exp (-γ * h)) : 5 * √M < γ := by
  have g0 : 0 < γ * h := mul_pos γ0 h0
  have a : 1 - exp (-γ * h) < γ * h := by
    have := add_one_lt_exp (x := -γ * h) (by linarith)
    linarith
  exact lt_of_mul_lt_mul_right (geo.trans_lt a) h0.le

/-- A simple bound for the step in `clean`. It needs `γ > √(m + M)`. -/
theorem clean_geo {γ h K : ℝ} (h0 : 0 < h) (γ0 : 0 < γ) (K0 : 0 < K) (hh : h ≤ 2 / √K - 2 / γ) : K * h ^ 2 ≤ 4 * tanh (γ * h / 2) ^ 2 := by
  have g0 : 0 < γ * h := mul_pos γ0 h0
  have r0 : 0 < √K := Real.sqrt_pos.mpr K0
  have p0 := exp_pos (-γ * h)
  have e : tanh (γ * h / 2) = (1 - exp (-γ * h)) / (1 + exp (-γ * h)) := by
    have q : exp (-γ * h) = exp (-(γ * h / 2)) * exp (-(γ * h / 2)) := by rw [← exp_add]; congr 1; ring
    have r : exp (γ * h / 2) * exp (-(γ * h / 2)) = 1 := by rw [← exp_add]; simp
    rw [tanh_eq, div_eq_div_iff (by positivity) (by positivity), q]
    linear_combination (2 * exp (-(γ * h / 2))) * r
  have lo : γ * h / (2 + γ * h) ≤ tanh (γ * h / 2) := by
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    have := exp_frac h0 γ0
    nlinarith
  have a : √K * h ≤ 2 * (γ * h / (2 + γ * h)) := by
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    have k : √K * (2 + γ * h) ≤ 2 * γ := by
      have := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ √K * γ)
      have e2 : √K * γ * (2 / √K - 2 / γ) = 2 * γ - 2 * √K := by field_simp
      rw [e2] at this; linarith
    nlinarith
  have b : √K * h ≤ 2 * tanh (γ * h / 2) := by linarith
  calc K * h ^ 2 = (√K * h) ^ 2 := by rw [mul_pow, Real.sq_sqrt K0.le]
    _ ≤ (2 * tanh (γ * h / 2)) ^ 2 := pow_le_pow_left₀ (by positivity) b 2
    _ = _ := by ring

/-- **Simple conditions** on the errors under `5 h √M ≤ 1 - e^{-γ h}`, for halves of `N` draws. -/
theorem small_geo {h γ m M Bn ℓd S2 N D : ℝ} (h0 : 0 < h) (m0 : 0 < m) (M0 : 0 < M) (D0 : 0 ≤ D) (N2 : 2 ≤ N)
    (g : 5 * √M * h ≤ 1 - exp (-γ * h)) (h2 : 46 * (h * S2) ^ 2 ≤ 4 * N ^ 2 * m) (h3 : 36 * h * ℓd ^ 2 ≤ N * m * √M)
    (h4 : (h * (Bn * ℓd)) ^ 2 * (1452 * Bn ^ 2 / M + 10890 * D) ≤ m ^ 2 * (N - 1) ^ 2) : RateGeneral.Small h γ m M Bn ℓd S2 N D := by
  have r0 : 0 < √M := Real.sqrt_pos.mpr M0
  have n1 : 0 < N - 1 := by linarith
  have N0 : 0 < N := by linarith
  have g0 : 0 < 1 - exp (-γ * h) := lt_of_lt_of_le (by positivity) g
  refine ⟨RateExample.sq_geo h0 M0 g, ?_, ?_, ?_⟩
  · calc _ = h ^ 2 * (46 * (h * S2) ^ 2) / (4 * N ^ 2) := by field_simp; ring
      _ ≤ h ^ 2 * (4 * N ^ 2 * m) / (4 * N ^ 2) := by gcongr
      _ = _ := by field_simp
  · calc _ = 5 * h * (36 * h * ℓd ^ 2) / N := by ring
      _ ≤ 5 * h * (N * m * √M) / N := by gcongr
      _ = m * (5 * √M * h) := by field_simp
      _ ≤ _ := by gcongr
  · have a : 36300 * h ^ 2 * Bn ^ 2 / (1 - exp (-γ * h)) ^ 2 ≤ 1452 * Bn ^ 2 / M := by
      rw [div_le_div_iff₀ (by positivity) M0]
      have := mul_le_mul_of_nonneg_left (RateExample.sq_geo h0 M0 g) (by positivity : 0 ≤ 1452 * Bn ^ 2)
      linarith
    calc _ ≤ (h * (Bn * ℓd / (N - 1))) ^ 2 * (1452 * Bn ^ 2 / M + 10890 * D) := by gcongr
      _ = (h * (Bn * ℓd)) ^ 2 * (1452 * Bn ^ 2 / M + 10890 * D) / (N - 1) ^ 2 := by field_simp
      _ ≤ m ^ 2 * (N - 1) ^ 2 / (N - 1) ^ 2 := by gcongr
      _ = _ := by field_simp

/-- The threshold without damping. -/
theorem thr_one {γ h m : ℝ} : thr (exp (-γ * h)) h 1 m = m * (4 - m * h ^ 2) * tanh (γ * h / 2) := by
  have p0 := exp_pos (-γ * h)
  have e : tanh (γ * h / 2) = (1 - exp (-γ * h)) / (1 + exp (-γ * h)) := by
    have q : exp (-γ * h) = exp (-(γ * h / 2)) * exp (-(γ * h / 2)) := by rw [← exp_add]; congr 1; ring
    have r : exp (γ * h / 2) * exp (-(γ * h / 2)) = 1 := by rw [← exp_add]; simp
    rw [tanh_eq, div_eq_div_iff (by positivity) (by positivity), q]
    linear_combination (2 * exp (-(γ * h / 2))) * r
  rw [e, thr, mul_one]; field_simp

/-- An example of the noise: `± ℓ x` with probability one half each. -/
theorem noise_two {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (ℓ : ℝ) :
    Lin (fun _ : Bool => (1 / 2 : ℝ)) (fun b => (if b then ℓ else -ℓ) • ContinuousLinearMap.id ℝ E) ℓ := by
  refine ⟨fun _ => by norm_num, by simp, fun d => ?_, fun d => ?_⟩
  · rw [Fintype.sum_bool]
    change (1 / 2 : ℝ) • (ℓ • d) + (1 / 2 : ℝ) • (-ℓ • d) = 0
    module
  · rw [Fintype.sum_bool]
    change 1 / 2 * ‖ℓ • d‖ ^ 2 + 1 / 2 * ‖-ℓ • d‖ ^ 2 = _
    rw [norm_smul, norm_smul, norm_neg, mul_pow, Real.norm_eq_abs, sq_abs]; ring

section location

open RateAlgo RateBatch RateCut BatchVar AlgoTwo RateExample

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Gaussian observations add the same curvature everywhere. -/
theorem tgt_shift {s₀ : E → E} {p q n : ℝ} (T : Tgt s₀ p q) (n0 : 0 ≤ n) (g : E) : Tgt (fun x => s₀ x + (g - n • x)) (p + n) (q + n) := by
  refine ⟨by have := T.m0; linarith, by have := T.mM; linarith, fun x y => ?_⟩
  have h := T.two x y
  have e1 : s₀ y + (g - n • y) - (s₀ x + (g - n • x)) - (p + n) • (x - y) = s₀ y - s₀ x - p • (x - y) := by module
  have e2 : (q + n) • (x - y) - (s₀ y + (g - n • y) - (s₀ x + (g - n • x))) = q • (x - y) - (s₀ y - s₀ x) := by module
  rw [e1, e2]; exact h

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  {J : Type*} [Fintype J] [DecidableEq J] {κ : Type*} [Fintype κ] [Nonempty κ] [MeasurableSpace (J → κ)]
  [MeasurableSingletonClass ((J → κ) × (J → κ))]

/-- **Gaussian observations** `y j` of `x` with any prior whose negative log-density has a Hessian between `p > 0` and `q`. The errors of the
scores do not depend on the position. The rate holds for noise of any size. -/
theorem location_any {s₀ : E → E} {p q γ h : ℝ} (T₀ : Tgt s₀ p q) (y : κ → E) (hN : 2 ≤ Fintype.card J) (h0 : 0 < h) (γ0 : 0 < γ)
    (geo : 5 * √(q + Fintype.card κ) * h ≤ 1 - exp (-γ * h)) :
    ∃ ν : Measure ((J → κ) × (J → κ)), IsProbabilityMeasure ν ∧ ∃ μs : Measure (E × E), IsProbabilityMeasure μs ∧
      Pa ν (fun x => s₀ x + ∑ j, (y j - x)) (fun j _ => (Fintype.card κ : ℝ) • y j - ∑ i, y i) h γ ∘ₘ μs = μs ∧
      ∀ x v : E, ∃ C : ℝ, ∀ k : ℕ,
        ∃ Q ∈ Cpl μs ((Pa ν (fun x => s₀ x + ∑ j, (y j - x)) (fun j _ => (Fintype.card κ : ℝ) • y j - ∑ i, y i) h γ ^ k) (x, v)),
          ∫⁻ q, ENNReal.ofReal (‖q.1.1 - q.2.1‖ ^ 2) ∂Q ≤ ENNReal.ofReal ((1 - rho h γ (p + Fintype.card κ) (3 / 2)) ^ k * C) := by
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = Fintype.card κ := ⟨_, rfl⟩
  have n0 : 0 < n := by rw [hn]; exact_mod_cast Fintype.card_pos
  have e : (fun x => s₀ x + ∑ j, (y j - x)) = fun x => s₀ x + (∑ j, y j - n • x) := funext fun x => by
    rw [sum_sub_distrib, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ, ← hn]
  have T : Tgt (fun x => s₀ x + ∑ j, (y j - x)) (p + n) (q + n) := by rw [e]; exact tgt_shift T₀ n0.le _
  have w0 : ∀ _ : κ, 0 ≤ (Fintype.card κ : ℝ)⁻¹ := fun _ => by positivity
  have w1 : ∑ _j : κ, (Fintype.card κ : ℝ)⁻¹ = 1 := unif_sum
  have m0 : ∑ j : κ, (Fintype.card κ : ℝ)⁻¹ • ((Fintype.card κ : ℝ) • y j - ∑ i, y i) = 0 := by
    rw [← smul_sum, sum_sub_distrib, sum_const, card_univ, ← smul_sum, ← Nat.cast_smul_eq_nsmul ℝ, sub_self, smul_zero]
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ j : κ, ‖(Fintype.card κ : ℝ) • y j - ∑ i, y i‖ ≤ B :=
    ⟨∑ j, ‖(Fintype.card κ : ℝ) • y j - ∑ i, y i‖, fun j => single_le_sum (f := fun j => ‖(Fintype.card κ : ℝ) • y j - ∑ i, y i‖)
      (fun j _ => norm_nonneg _) (mem_univ j)⟩
  obtain ⟨ν, pν, hν⟩ := CutSharp.law_batch (Ω := (J → κ) × (J → κ)) (fun a => mul_nonneg (pr_nonneg w0 a.1) (pr_nonneg w0 a.2))
    (halves (J := J) (ξ := fun j (_ : E) => (Fintype.card κ : ℝ) • y j - ∑ i, y i) w0 w1 (fun _ => m0) hN 0 |>.pair (ω := 3 / 2) (by norm_num)).p1
  obtain ⟨x₀, hx⟩ := zero_exists T
  rw [← hn] at geo ⊢
  obtain ⟨S2, hS2, big⟩ : ∃ S2 : ℝ, B ^ 2 ≤ S2 ∧ 3 / 2 ≤ h ^ 2 * S2 / (2 * Fintype.card J) := by
    have J0 : (0 : ℝ) < Fintype.card J := by have : 0 < Fintype.card J := by omega
                                             exact_mod_cast this
    refine ⟨B ^ 2 + 3 * Fintype.card J / h ^ 2, le_add_of_nonneg_right (by positivity), ?_⟩
    rw [le_div_iff₀ (by positivity), mul_add]
    have : h ^ 2 * (3 * Fintype.card J / h ^ 2) = 3 * Fintype.card J := by field_simp
    rw [this]; nlinarith [mul_nonneg (sq_nonneg h) (sq_nonneg B)]
  obtain ⟨μs, a1, a2, -, -, a5⟩ := mixing_additive (ν := ν) T hx w0 w1 m0 hN hν h0 γ0 (sq_geo h0 T.M0 geo)
    (S2 := S2) (z := 3 / 2) (fun e => (cov_le w0 w1 hB e).trans (by gcongr)) (by rw [min_eq_right big]) ((sq_nonneg B).trans hS2) rfl
  rw [← hn] at a2 a5
  exact ⟨ν, pν, μs, a1, a2, fun x v => ⟨_, a5 x v⟩⟩

end location

end RTS.RateClean
