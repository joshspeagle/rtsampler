import RTS.Accuracy.Contraction.AlgorithmContracts
import RTS.Accuracy.Contraction.ContractionAutocorrelation

/-!
# The autocorrelation time of the algorithm, and the order of the rate (paper: `thm:contraction`)

* `time_additive`: the integrated autocorrelation time of a Lipschitz function of the position under the algorithm with score errors that do not
  depend on the position. The dimension enters through a logarithm.
* `lower`: for a Gaussian target of curvature `m` and exact gradients, no coupling of the laws after `k` steps has a smaller mean distance than
  `(1 - (1 + c) h² m / (1 - c)) ^ k` times the first distance, for a suitable pair of starts. The rate in `RateAlgo.mixing_additive` has the
  same order.
-/

open Finset Real MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.RateTime

open AlgoTwo BatchVar RateForm RateTarget RatePair RateEnergy RateKernel RateDrift RateTransport RateStationary RateMixing RateLaw RateCut RateBatch
  RandomStep RefreshExpansion RateAlgo RateEss
open ChainStep (mid)

section time

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] {w : ι → ℝ} {s : E → E} {h γ : ℝ}
variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E] [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))]
  {ν : Measure ((J → ι) × (J → ι))} [IsProbabilityMeasure ν] {m M : ℝ} {x₀ : E}

/-- **The autocorrelation time.** -/
theorem time_additive {ζ : ι → E} (T : Tgt s m M) (hx : s x₀ = 0) (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (m0 : ∑ i, w i • ζ i = 0)
    (hN : 2 ≤ Fintype.card J) (hν : ∀ b, ν.real {b} = CutSharp.pp (pr w) b) (h0 : 0 < h) (γ0 : 0 < γ)
    (geo : 25 * (h ^ 2 * M) ≤ (1 - exp (-γ * h)) ^ 2) {S2 z V : ℝ} (hS : ∀ e, ⟪Cv w ζ e, e⟫ ≤ S2 * ‖e‖ ^ 2)
    (hz : z = min (h ^ 2 * S2 / (2 * Fintype.card J)) (3 / 2)) (S0 : 0 ≤ S2) (hV : V = (∑ i, w i * ‖ζ i‖ ^ 2) / (2 * Fintype.card J))
    {μs : Measure (E × E)} [IsProbabilityMeasure μs] (inv : Pa ν s (fun i _ => ζ i) h γ ∘ₘ μs = μs)
    {f : E → ℝ} (hf : ∀ x y, |f x - f y| ≤ ‖x - y‖) {v : ℝ} (hv : v = ∫ q, (f q.1 - ∫ r, f r.1 ∂μs) ^ 2 ∂μs) (v0 : 0 < v) (k : ℕ) :
    1 + 2 * ∑ j ∈ range k, |acov (Pa ν s (fun i _ => ζ i) h γ) μs (fun q => f q.1) (j + 1)| / v ≤
      3 + 4 / rho h γ m z + 2 / rho h γ m z * max 0 (log (100 * (γ * h + 19 / 32 * z) / (3 * (1 - exp (-γ * h)) * m * v) *
        (11 * Module.finrank ℝ E + 72 * h ^ 2 * V / (1 - exp (-γ * h))))) := by
  obtain ⟨c0, c1⟩ := ca_lt γ0 h0
  have e1 : exp (-γ * h) = ca γ h := rfl
  have N0 : (0 : ℝ) < Fintype.card J := by have : 0 < Fintype.card J := by omega
                                           exact_mod_cast this
  haveI : Nonempty (Fin (Module.finrank ℝ E)) := Fin.pos_iff_nonempty.mp Module.finrank_pos
  have z0 : 0 ≤ z := by rw [hz]; exact le_min (by positivity) (by norm_num)
  have z1 : z ≤ 3 / 2 := by rw [hz]; exact min_le_right _ _
  have V0 : 0 ≤ V := by rw [hV]; exact div_nonneg (sum_nonneg fun i _ => mul_nonneg (w0 i) (sq_nonneg _)) (by positivity)
  have H := halves (ξ := fun i (_ : E) => ζ i) w0 w1 (fun _ => m0) hN
  obtain ⟨sA, A0, A1⟩ := Am_mem (ξ := fun i (_ : E) => ζ i) (h := h) w0 w1 (fun _ => m0) hN (S2 := S2) (fun _ => hS) 0
  rw [← hz] at A1
  have g0 : 0 < 1 - ca γ h := by linarith
  have P : Par (ca γ h) (h * (1 + ca γ h) / 2) (1 - 19 / 32 * z) 1 (fun i => 1 - ev (Am w (fun i (_ : E) => ζ i) J h 0) i / 2) :=
    par c0.le c1 (by positivity) sA A0 (by linarith) fun e => (A1 e).trans (le_of_eq (by ring))
  have N : Dmp (fun b => ν.real {b}) (eb (Am w (fun i (_ : E) => ζ i) J h 0)) (fun i => 1 - ev (Am w (fun i (_ : E) => ζ i) J h 0) i / 2)
      (nb fun i (_ : E) => ζ i) (Kb (fun i (_ : E) => ζ i) h) 0 0 0 := by
    have : (fun b => ν.real {b}) = CutSharp.pp (pr w) := funext hν
    rw [this]
    have := dmp (h := h) (A₀ := Am w (fun i (_ : E) => ζ i) J h 0) (χ := 0) (Ls := 0) (ℓ := 0) H (ω := 3 / 2) (by norm_num) (by norm_num) sA
      le_rfl le_rfl (fun x e => by
        change ‖Am w (fun i (_ : E) => ζ i) J h 0 e - Am w (fun i (_ : E) => ζ i) J h 0 e‖ ≤ _
        rw [sub_self, norm_zero]; simp)
      (fun x y => by simp [hs]) (fun x y => by simp)
    rw [mul_zero] at this
    exact this
  have C : Cond (ca γ h) (h * (1 + ca γ h) / 2) h 1 m M 0 0 :=
    ⟨h0, by nlinarith, by nlinarith, by rw [mul_one, ← e1]; exact geo, by have := T.m0; norm_num; positivity,
      by rw [mul_one]; have := mul_pos T.m0 g0; norm_num; linarith⟩
  have cK : ∀ b, Continuous (Kb (J := J) (fun i (_ : E) => ζ i) h b) := fun b => by
    have : Kb (J := J) (fun i (_ : E) => ζ i) h b = fun _ => Kb (J := J) (fun i (_ : E) => ζ i) h b 0 := rfl
    rw [this]; exact continuous_const
  have cn : ∀ b, Continuous (nb (J := J) (fun i (_ : E) => ζ i) b) := fun b => by
    have : nb (J := J) (fun i (_ : E) => ζ i) b = fun _ => nb (J := J) (fun i (_ : E) => ζ i) b 0 := rfl
    rw [this]; exact continuous_const
  have hv0 : ∑ b, ν.real {b} * ‖nb (fun i (_ : E) => ζ i) b x₀‖ ^ 2 ≤ V := by
    simp only [hν]; rw [nb_sq (ξ := fun i (_ : E) => ζ i) w0 w1 (fun _ => m0) hN x₀, hV]
  have eP : Pa ν s (fun i _ => ζ i) h γ = rk (ν.prod (stdGaussian E)) (Fs s (nb fun i _ => ζ i) (Kb (fun i _ => ζ i) h) h (ca γ h) (cs γ h)) := by
    rw [Pa, step_eq hN]
  rw [eP] at inv ⊢
  obtain ⟨μ₁, p₁, -, mom, uni, -⟩ := mixing2 (σ := cs γ h) P N T C cn cK hx hv0
  have eμ : μs = μ₁ := uni μs inferInstance inv
  rw [← eμ] at mom
  have cf : Continuous f := (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by
    rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul]; exact hf x y).continuous
  have l0 : 0 ≤ 10 / (3 * (1 - ca γ h)) := by positivity
  have key := ess2 (σ := cs γ h) P N T C cn cK hv0 inv mom (f := fun q => f q.1) (cf.comp continuous_fst).measurable l0 (fun p => by
    have a := (dist_NZ (e := eb (Am w (fun i (_ : E) => ζ i) J h 0)) P zero_le_one h0 p).1
    rw [mul_one] at a
    refine le_trans ?_ a
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hf _ _) 2) hv v0 k
  refine key.trans ?_
  obtain ⟨r0, r1⟩ := rho_le (z := z) γ0 h0 T.m0 z0
  have l1 := (lam_mem P C T.m0 T.mM).1
  have cv := CV_le γ0 h0 T.m0 z0 V0 (Nat.cast_nonneg (Module.finrank ℝ E))
  rw [e1] at cv ⊢
  have a1 : 4 / lam (ca γ h) (h * (1 + ca γ h) / 2) h (1 - 19 / 32 * z) m ≤ 4 / rho h γ m z := by gcongr
  have a2 : 2 / lam (ca γ h) (h * (1 + ca γ h) / 2) h (1 - 19 / 32 * z) m ≤ 2 / rho h γ m z := by gcongr
  have a3 : max 0 (log (2 * (10 / (3 * (1 - ca γ h))) * (CV (ca γ h) (cs γ h) h 1 V (Module.finrank ℝ E) /
      lam (ca γ h) (h * (1 + ca γ h) / 2) h (1 - 19 / 32 * z) m) / v)) ≤
      max 0 (log (100 * (γ * h + 19 / 32 * z) / (3 * (1 - ca γ h) * m * v) * (11 * Module.finrank ℝ E + 72 * h ^ 2 * V / (1 - ca γ h)))) := by
    refine max_le_max le_rfl ?_
    have cv0 := CV_nonneg (σ := cs γ h) P V0 (Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E))
    have up : 2 * (10 / (3 * (1 - ca γ h))) * (CV (ca γ h) (cs γ h) h 1 V (Module.finrank ℝ E) /
        lam (ca γ h) (h * (1 + ca γ h) / 2) h (1 - 19 / 32 * z) m) / v ≤
        100 * (γ * h + 19 / 32 * z) / (3 * (1 - ca γ h) * m * v) * (11 * Module.finrank ℝ E + 72 * h ^ 2 * V / (1 - ca γ h)) := by
      have m0' := T.m0
      calc _ ≤ 2 * (10 / (3 * (1 - ca γ h))) * (5 * (γ * h + 19 / 32 * z) / m * (11 * Module.finrank ℝ E + 72 * h ^ 2 * V / (1 - ca γ h))) / v := by
            gcongr
        _ = _ := by field_simp; ring
    rcases eq_or_lt_of_le (div_nonneg (mul_nonneg (mul_nonneg zero_le_two l0) (div_nonneg cv0 l1.le)) v0.le) with e | pos
    · rw [← e, Real.log_zero]
      -- the bound is at least one half of the ratio of the moments, so its logarithm may be negative only in the maximum
      by_contra bad
      push Not at bad
      have D1 : (1 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast Module.finrank_pos (R := ℝ) (M := E)
      have : 0 < CV (ca γ h) (cs γ h) h 1 V (Module.finrank ℝ E) := by
        have sq := cs_sq γ0 h0.le
        have s0 : 0 < cs γ h ^ 2 := by rw [sq]; nlinarith
        unfold CV
        have t1 : 0 ≤ 72 * ((h * (1 + ca γ h) / 2) ^ 2 / (1 - ca γ h * 1)) * (h ^ 2 * V) := by rw [mul_one]; positivity
        have t2 : 0 < cs γ h ^ 2 * Module.finrank ℝ E * (h ^ 2 / 2 + 5 * ((h * (1 + ca γ h) / 2) ^ 2 / (1 - ca γ h * 1))) := by rw [mul_one]; positivity
        linarith
      have := div_pos (mul_pos (by positivity : 0 < 2 * (10 / (3 * (1 - ca γ h)))) (div_pos this l1)) v0
      rw [← e] at this
      exact lt_irrefl _ this
    · exact Real.log_le_log pos up
  have b1 : 0 ≤ max 0 (log (2 * (10 / (3 * (1 - ca γ h))) * (CV (ca γ h) (cs γ h) h 1 V (Module.finrank ℝ E) /
      lam (ca γ h) (h * (1 + ca γ h) / 2) h (1 - 19 / 32 * z) m) / v)) := le_max_left _ _
  have a4 := mul_le_mul a2 a3 b1 (by positivity)
  linarith

end time

/-! ### The order of the rate -/

section lower

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- One step with exact gradients on the Gaussian target of curvature `m`. -/
noncomputable def Gs (h c σ m : ℝ) : (E × E) × (Unit × E) → E × E :=
  Fs (fun x : E => -(m • x)) (fun (_ : Unit) _ => 0) (fun _ _ => ContinuousLinearMap.id ℝ E) h c σ

/-- The mean of one step as a linear map. -/
noncomputable def Al (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (h c m : ℝ) : E × E →L[ℝ] E × E :=
  ((1 - h ^ 2 * m / 2) • ContinuousLinearMap.fst ℝ E E + (h - h ^ 3 * m / 4) • ContinuousLinearMap.snd ℝ E E).prod
    ((c * (-(h * m))) • ContinuousLinearMap.fst ℝ E E + (c * (1 - h ^ 2 * m / 2)) • ContinuousLinearMap.snd ℝ E E)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
theorem Gs_eq (h c σ m : ℝ) (z : E × E) (o : Unit × E) : Gs h c σ m (z, o) = Al E h c m z + (0, σ • o.2) := by
  refine Prod.ext ?_ ?_
  · change mid h z + (h / 2) • (z.2 + h • (-(m • mid h z) + 0)) = ((1 - h ^ 2 * m / 2) • z.1 + (h - h ^ 3 * m / 4) • z.2) + 0
    unfold mid; module
  · change c • (z.2 + h • (-(m • mid h z) + 0)) + σ • o.2 = ((c * (-(h * m))) • z.1 + (c * (1 - h ^ 2 * m / 2)) • z.2) + σ • o.2
    unfold mid; module

omit [Nontrivial E] in
theorem Gs_meas (h c σ m : ℝ) : Measurable (Gs (E := E) h c σ m) := by
  have : Gs (E := E) h c σ m = fun q => Al E h c m q.1 + (0, σ • q.2.2) := funext fun q => Gs_eq h c σ m q.1 q.2
  rw [this]; fun_prop

/-- The kernel of the chain with exact gradients for the Gaussian target. -/
noncomputable def Gk (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (h c σ m : ℝ) : Kernel (E × E) (E × E) := rk ((Measure.dirac ()).prod (stdGaussian E)) (Gs h c σ m)

omit [Nontrivial E] in
theorem Gk_markov (h c σ m : ℝ) : IsMarkovKernel (Gk E h c σ m) := rk_markov (Gs_meas h c σ m)

/-- The slow eigenvalue of the mean of one step. -/
theorem slow {h c m : ℝ} (h0 : 0 < h) (c0 : 0 < c) (c1 : c < 1) (m0 : 0 < m) (geo : 25 * (h ^ 2 * m) ≤ (1 - c) ^ 2) :
    ∃ lm r : ℝ, 1 - (1 + c) * (h ^ 2 * m) / (1 - c) ≤ lm ∧ 0 ≤ lm ∧
      (1 - h ^ 2 * m / 2) + (h - h ^ 3 * m / 4) * r = lm ∧ c * (-(h * m)) + c * (1 - h ^ 2 * m / 2) * r = lm * r := by
  have g0 : 0 < 1 - c := by linarith
  obtain ⟨a, ha⟩ : ∃ a, a = h ^ 2 * m := ⟨_, rfl⟩
  have a0 : 0 < a := by rw [ha]; positivity
  rw [← ha] at geo ⊢
  have a1 : a ≤ 1 / 25 := by nlinarith
  obtain ⟨t, ht⟩ : ∃ t, t = (1 - c) + (1 + c) * a / 2 := ⟨_, rfl⟩
  have t0 : 1 - c ≤ t := by rw [ht]; have : 0 ≤ (1 + c) * a / 2 := by positivity
                            linarith
  have disc : 0 ≤ t ^ 2 - 2 * (1 + c) * a := by nlinarith [mul_nonneg a0.le (by linarith : 0 ≤ 1 - c), pow_le_pow_left₀ g0.le t0 2]
  obtain ⟨d, hd, d0⟩ : ∃ d, d ^ 2 = t ^ 2 - 2 * (1 + c) * a ∧ 0 ≤ d := ⟨√(t ^ 2 - 2 * (1 + c) * a), Real.sq_sqrt disc, Real.sqrt_nonneg _⟩
  have dt : d ≤ t := by nlinarith [mul_pos (by linarith : 0 < 1 + c) a0]
  obtain ⟨u, hu⟩ : ∃ u, u = (t - d) / 2 := ⟨_, rfl⟩
  have u0 : 0 ≤ u := by rw [hu]; linarith
  have uq : u ^ 2 - t * u + (1 + c) * a / 2 = 0 := by rw [hu]; nlinarith
  have u1 : u ≤ (1 + c) * a / (1 - c) := by
    rw [le_div_iff₀ g0]
    have k : u * (t + d) = (1 + c) * a := by rw [hu]; nlinarith
    calc u * (1 - c) ≤ u * (t + d) := by gcongr; linarith
      _ = _ := k
  have u2 : u ≤ 1 := by
    refine u1.trans ?_
    rw [div_le_one g0]; nlinarith
  have H0 : h * (1 - a / 4) ≠ 0 := (mul_pos h0 (by linarith)).ne'
  obtain ⟨r, hr⟩ : ∃ r, r * (h * (1 - a / 4)) = (1 - u) - (1 - a / 2) := ⟨_, div_mul_cancel₀ _ H0⟩
  refine ⟨1 - u, r, by linarith, by linarith, by linear_combination hr + (r * h / 4) * ha, ?_⟩
  have key : (c * (-(h * m)) + c * (1 - a / 2) * r - (1 - u) * r) * (h * (1 - a / 4)) = 0 := by
    linear_combination (c * (1 - a / 2) - (1 - u)) * hr + c * (1 - a / 4) * ha - uq - u * ht
  exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_right H0)

omit [Nontrivial E] in
/-- The laws after `k` steps have a finite first moment. -/
theorem first_moment (h c σ m : ℝ) : ∀ k : ℕ, ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
    ∀ z : E × E, ∫⁻ y, ENNReal.ofReal ‖y‖ ∂(Gk E h c σ m ^ k) z ≤ ENNReal.ofReal (a * ‖z‖ + b)
  | 0 => ⟨1, 0, zero_le_one, le_rfl, fun z => by
      rw [pow_zero]
      change ∫⁻ y, ENNReal.ofReal ‖y‖ ∂(Kernel.id z) ≤ _
      rw [Kernel.id_apply, lintegral_dirac' _ (by fun_prop), one_mul, add_zero]⟩
  | k + 1 => by
      obtain ⟨a, b, a0, b0, hk⟩ := first_moment h c σ m k
      haveI := Gk_markov (E := E) h c σ m
      haveI := pow_markov (Gk E h c σ m) k
      obtain ⟨g, hg⟩ : ∃ g : ℝ, g = ∫ ζ : E, ‖ζ‖ ∂stdGaussian E := ⟨_, rfl⟩
      have g0 : 0 ≤ g := by rw [hg]; positivity
      have ig : Integrable (fun ζ : E => ‖ζ‖) (stdGaussian E) := (IsGaussian.integrable_id (μ := stdGaussian E)).norm
      refine ⟨a * ‖Al E h c m‖, a * (|σ| * g) + b, by positivity, by positivity, fun z => ?_⟩
      have st : (Gk E h c σ m ^ (k + 1)) z = ((Gk E h c σ m ^ k : Kernel (E × E) (E × E)) ∘ₖ Gk E h c σ m) z := by rw [pow_succ]; rfl
      rw [st, Kernel.lintegral_comp _ _ _ (by fun_prop)]
      refine (lintegral_mono fun y => hk y).trans ?_
      rw [Gk, lint_rk (Gs_meas h c σ m) (by fun_prop)]
      have bd : ∀ o : Unit × E, a * ‖Gs h c σ m (z, o)‖ + b ≤ a * (‖Al E h c m‖ * ‖z‖ + |σ| * ‖o.2‖) + b := fun o => by
        have : ‖Gs h c σ m (z, o)‖ ≤ ‖Al E h c m‖ * ‖z‖ + |σ| * ‖o.2‖ := by
          rw [Gs_eq]
          refine (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.le_opNorm _ _) ?_)
          rw [Prod.norm_mk, norm_zero, norm_smul, Real.norm_eq_abs, max_eq_right (by positivity)]
        gcongr
      refine (lintegral_mono fun o => ENNReal.ofReal_le_ofReal (bd o)).trans ?_
      have ig' : Integrable (fun o : Unit × E => a * (‖Al E h c m‖ * ‖z‖ + |σ| * ‖o.2‖) + b) ((Measure.dirac ()).prod (stdGaussian E)) := by
        have : Integrable (fun o : Unit × E => ‖o.2‖) ((Measure.dirac ()).prod (stdGaussian E)) := ig.comp_snd _
        exact (((integrable_const _).add (this.const_mul _)).const_mul _).add (integrable_const _)
      rw [← ofReal_integral_eq_lintegral_ofReal ig' (Filter.Eventually.of_forall fun o => by positivity)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      have i2 : ∫ o : Unit × E, ‖o.2‖ ∂((Measure.dirac ()).prod (stdGaussian E)) = g := by
        rw [integral_fun_snd (fun ζ : E => ‖ζ‖), hg]; simp
      have i3 : Integrable (fun o : Unit × E => ‖o.2‖) ((Measure.dirac ()).prod (stdGaussian E)) := ig.comp_snd _
      have i4 : Integrable (fun o : Unit × E => |σ| * ‖o.2‖) ((Measure.dirac ()).prod (stdGaussian E)) := i3.const_mul _
      have i5 : Integrable (fun o : Unit × E => ‖Al E h c m‖ * ‖z‖ + |σ| * ‖o.2‖) ((Measure.dirac ()).prod (stdGaussian E)) :=
        (integrable_const _).add i4
      rw [integral_add (i5.const_mul a) (integrable_const _), integral_const_mul, integral_add (integrable_const _) i4,
        integral_const_mul |σ| (fun o : Unit × E => ‖o.2‖), i2]
      simp only [integral_const, probReal_univ, one_smul]
      ring

omit [Nontrivial E] in
/-- A shift of the start along an eigenvector of the mean shifts the law after `k` steps. -/
theorem shift {h c σ m lm : ℝ} {d : E × E} (hd : Al E h c m d = lm • d) : ∀ (k : ℕ) (z : E × E) (r : ℝ),
    (Gk E h c σ m ^ k) (z + r • d) = ((Gk E h c σ m ^ k) z).map fun y => y + (lm ^ k * r) • d
  | 0, z, r => by
      rw [pow_zero]
      change Kernel.id _ = (Kernel.id z).map _
      have md := Measure.map_dirac' (f := fun y : E × E => y + (lm ^ 0 * r) • d) (by fun_prop) z
      rw [Kernel.id_apply, Kernel.id_apply, md, pow_zero, one_mul]
  | k + 1, z, r => by
      haveI := Gk_markov (E := E) h c σ m
      haveI := pow_markov (Gk E h c σ m) k
      have st : ∀ z, (Gk E h c σ m ^ (k + 1)) z = ((Gk E h c σ m ^ k : Kernel (E × E) (E × E)) ∘ₖ Gk E h c σ m) z := fun z => by rw [pow_succ]; rfl
      refine Measure.ext_of_lintegral _ fun f hf => ?_
      rw [lintegral_map hf (by fun_prop), st, st, Kernel.lintegral_comp _ _ _ hf, Kernel.lintegral_comp _ _ _ (by fun_prop), Gk,
        lint_rk (Gs_meas h c σ m) (Measurable.lintegral_kernel hf), lint_rk (Gs_meas h c σ m) (Measurable.lintegral_kernel (by fun_prop))]
      refine lintegral_congr fun o => ?_
      have e : Gs h c σ m (z + r • d, o) = Gs h c σ m (z, o) + (lm * r) • d := by
        rw [Gs_eq, Gs_eq, map_add, map_smul, hd, smul_smul, mul_comm r lm]; abel
      rw [e]
      have ih := shift (σ := σ) hd k (Gs h c σ m (z, o)) (lm * r)
      rw [Gk] at ih
      rw [ih, lintegral_map hf (by fun_prop), pow_succ, mul_assoc]

/-- **The order of the rate cannot be improved.** For the Gaussian target of curvature `m` and exact gradients there is a shift `d` of the start with
`‖d.1‖ = 1` such that every coupling of the laws after `k` steps from `z + d` and `z` has a mean distance of at least
`(1 - (1 + c) h² m / (1 - c)) ^ k` between the positions. -/
theorem lower {h γ m : ℝ} (h0 : 0 < h) (γ0 : 0 < γ) (m0 : 0 < m) (geo : 25 * (h ^ 2 * m) ≤ (1 - exp (-γ * h)) ^ 2) :
    ∃ d : E × E, ‖d.1‖ = 1 ∧ ∀ (z : E × E) (k : ℕ), ∀ Q ∈ Cpl ((Gk E h (ca γ h) (cs γ h) m ^ k) (z + d)) ((Gk E h (ca γ h) (cs γ h) m ^ k) z),
      ENNReal.ofReal ((1 - (1 + exp (-γ * h)) * (h ^ 2 * m) / (1 - exp (-γ * h))) ^ k) ≤ ∫⁻ p, ENNReal.ofReal ‖p.1.1 - p.2.1‖ ∂Q := by
  obtain ⟨c0, c1⟩ := ca_lt γ0 h0
  have e1 : exp (-γ * h) = ca γ h := rfl
  rw [e1] at geo ⊢
  obtain ⟨lm, r, l1, l0, q1, q2⟩ := slow h0 c0 c1 m0 geo
  have g0 : 0 < 1 - ca γ h := by linarith
  have low0 : 0 ≤ 1 - (1 + ca γ h) * (h ^ 2 * m) / (1 - ca γ h) := by
    rw [sub_nonneg, div_le_one g0]
    have : 0 ≤ h ^ 2 * m := by positivity
    nlinarith
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  have hd : Al E h (ca γ h) m (e, r • e) = lm • ((e, r • e) : E × E) := by
    refine Prod.ext ?_ ?_
    · change (1 - h ^ 2 * m / 2) • e + (h - h ^ 3 * m / 4) • (r • e) = lm • e
      rw [smul_smul, ← add_smul, q1]
    · change (ca γ h * (-(h * m))) • e + (ca γ h * (1 - h ^ 2 * m / 2)) • (r • e) = lm • (r • e)
      rw [smul_smul, ← add_smul, q2, smul_smul]
  refine ⟨(e, r • e), he, fun z k Q hQ => ?_⟩
  haveI := Gk_markov (E := E) h (ca γ h) (cs γ h) m
  haveI mk := pow_markov (Gk E h (ca γ h) (cs γ h) m) k
  haveI pQ : IsProbabilityMeasure Q := by
    refine ⟨?_⟩
    have : Q.map Prod.snd Set.univ = 1 := by rw [hQ.2]; exact measure_univ
    rwa [Measure.map_apply measurable_snd MeasurableSet.univ, Set.preimage_univ] at this
  obtain ⟨a, b, a0, b0, hk⟩ := first_moment (E := E) h (ca γ h) (cs γ h) m k
  have int1 : ∀ y : E × E, Integrable (fun u : E × E => u.1) ((Gk E h (ca γ h) (cs γ h) m ^ k) y) := fun y => by
    refine ⟨measurable_fst.aestronglyMeasurable, ?_⟩
    refine lt_of_le_of_lt (lintegral_mono fun u => ?_) (lt_of_le_of_lt (hk y) ENNReal.ofReal_lt_top)
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (norm_fst_le u)
  have sh := shift (σ := cs γ h) hd k z 1
  rw [one_smul, mul_one] at sh
  have E1 : ∫ u, u.1 ∂(Gk E h (ca γ h) (cs γ h) m ^ k) (z + (e, r • e)) = ∫ u, u.1 ∂(Gk E h (ca γ h) (cs γ h) m ^ k) z + lm ^ k • e := by
    rw [sh, integral_map (by fun_prop) (by fun_prop)]
    change ∫ u : E × E, (u.1 + lm ^ k • e) ∂_ = _
    rw [integral_add (int1 z) (integrable_const _), integral_const, probReal_univ, one_smul]
  have i1 : Integrable (fun p : (E × E) × (E × E) => p.1.1) Q := by
    have := int1 (z + (e, r • e)); rw [← hQ.1] at this
    exact (integrable_map_measure (by fun_prop) (by fun_prop)).mp this
  have i2 : Integrable (fun p : (E × E) × (E × E) => p.2.1) Q := by
    have := int1 z; rw [← hQ.2] at this
    exact (integrable_map_measure (by fun_prop) (by fun_prop)).mp this
  have v1 : ∫ p, p.1.1 ∂Q = ∫ u, u.1 ∂(Gk E h (ca γ h) (cs γ h) m ^ k) (z + (e, r • e)) := by
    rw [← hQ.1, integral_map (by fun_prop) (by fun_prop)]
  have v2 : ∫ p, p.2.1 ∂Q = ∫ u, u.1 ∂(Gk E h (ca γ h) (cs γ h) m ^ k) z := by
    rw [← hQ.2, integral_map (by fun_prop) (by fun_prop)]
  have tot : ∫ p : (E × E) × (E × E), (p.1.1 - p.2.1) ∂Q = lm ^ k • e := by
    rw [integral_sub i1 i2, v1, v2, E1]; abel
  calc _ ≤ ENNReal.ofReal (lm ^ k) := ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ low0 l1 k)
    _ = ‖∫ p : (E × E) × (E × E), (p.1.1 - p.2.1) ∂Q‖ₑ := by
        rw [tot, ← ofReal_norm, norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    _ ≤ ∫⁻ p : (E × E) × (E × E), ‖p.1.1 - p.2.1‖ₑ ∂Q := enorm_integral_le_lintegral_enorm _
    _ = _ := lintegral_congr fun p => (ofReal_norm _).symm

end lower

end RTS.RateTime
