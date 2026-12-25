import RTS.LargeData.GaussianRates.WeightMeanStep
import RTS.LargeData.GaussianRates.ChainsCoincideOnSet

/-!
# Scores that agree with the changed ones near the mode

Supplement to the main theorem of Part B (`GsrRule.near_gauss`), last part of the statement. The scores of a second chain agree with those of the first one in
the ball of radius `R` around the mode, and nothing is assumed about them elsewhere. `leave` compares the laws of the two chains after `k` steps from the same
start. The bound is `4 (W₀ + k κ)/(a R²)`, where `κ` is of the order `h²`. A relaxation time has of the order `1/h²` steps, so that the bound stays small during
many relaxation times when `R` is large. The proof combines `GsrExit.exit_set` with the weight of `GsrLyap` and `GsrMove.drift`.
-/

open Finset Real MeasureTheory Measure ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.GsrFree

open ChainStep (mid)
open AlgoTwo BatchVar CutSharp DampCov NoiseLimit HalvesRule RandomStep RateCut RateBatch RateAlgo RateEnergy GsrForm GsrStep GsrBatch GsrAlg GsrWork GsrFour GsrRule
open GsrLyap GsrMove

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The mean of maps with `|K x|² ≤ x·Kx` is nonnegative and does not increase the norm. -/
theorem A_facts {B : Type*} [Fintype B] {p : B → ℝ} {K : B → E →L[ℝ] E} {A : E →L[ℝ] E} (p0 : ∀ b, 0 ≤ p b) (p1 : ∑ b, p b = 1)
    (mA : ∀ e, ∑ b, p b • K b e = A e) (firm : ∀ b v, ‖K b v‖ ^ 2 ≤ ⟪K b v, v⟫) : (∀ x, 0 ≤ ⟪A x, x⟫) ∧ ∀ x, ‖A x‖ ≤ ‖x‖ := by
  constructor
  · intro x
    rw [← mA, sum_inner]
    exact sum_nonneg fun b _ => by rw [real_inner_smul_left]; exact mul_nonneg (p0 b) ((sq_nonneg _).trans (firm b x))
  · intro x
    rw [← mA]
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ b, p b * ‖x‖ := sum_le_sum fun b _ => by
          rw [norm_smul, norm_eq_abs, abs_of_nonneg (p0 b)]
          exact mul_le_mul_of_nonneg_left (firm_le (firm b x)) (p0 b)
      _ = _ := by rw [← sum_mul, p1, one_mul]

variable [FiniteDimensional ℝ E]
variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] {w : ι → ℝ} {ξ ξ' : ι → E → E} {s s' : E → E} {H : E →L[ℝ] E} {m : E}
variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
variable [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))] {ν : Measure ((J → ι) × (J → ι))} [IsProbabilityMeasure ν]

/-- **Two chains whose scores agree near the mode.** The first chain satisfies the assumptions of `GsrRule.near_gauss`, and its potential is at most the
radial derivative (`cv`). The scores of the second chain agree with those of the first one for `|y - m| < R`. From the same start law, the probabilities of
every event after `k` steps differ by at most `4 (W₀ + k κ)/(a R²)`. Here `W₀` bounds the mean of `4|y - m|² + (h²/a³)(400 U(y) + 205 |v|²)` at the start,
with the first midpoint `y`. -/
theorem leave (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (m0 : ∀ y, ∑ i, w i • ξ i y = 0) (m0' : ∀ y, ∑ i, w i • ξ' i y = 0) (hN : 2 ≤ Fintype.card J)
    (hν : ∀ b, ν.real {b} = pp (pr w) b) {l Λ h γ c : ℝ} (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (l0 : 0 < l) (hl : ∀ x, l * ‖x‖ ^ 2 ≤ ⟪H x, x⟫)
    (hΛ : ∀ x, ⟪H x, x⟫ ≤ Λ * ‖x‖ ^ 2) (h0 : 0 < h) (hγ : 0 < γ) (hH : h ^ 2 * Λ ≤ 0.16) (hc : c = exp (-γ * h)) (c2 : 1 / 2 ≤ c)
    -- the potential of the first chain
    {U : E → ℝ} {M : ℝ} (cU : Continuous U) (sm : Smooth U s M) (U0 : ∀ y, 0 ≤ U y) (U1 : ∀ y, U y ≤ ⟪H (y - m), y - m⟫) (M0 : 0 < M) (hM : M * h ^ 2 ≤ 1 - c)
    (cv : ∀ y, U y ≤ -⟪s y, y - m⟫)
    -- the change of the score and of the errors
    {n₀ ℓ ρ ε : ℝ} (cs : Continuous s) (cξ : ∀ i, Continuous (ξ i)) (n0 : 0 ≤ n₀) (hn : ∀ i y, ‖ξ i y‖ ≤ n₀) (ℓ0 : 0 ≤ ℓ)
    (hℓ : ∀ x y, ∑ i, w i * ‖ξ i x - ξ i y‖ ^ 2 ≤ ℓ ^ 2 * ‖x - y‖ ^ 2) (ρ0 : 0 ≤ ρ) (hρ : ∀ y, ∑ i, w i * ‖ξ i y - ξ i m‖ ^ 2 ≤ ρ ^ 2)
    (ε0 : 0 ≤ ε) (score : ∀ y, ‖s y + H (y - m)‖ ≤ ε * ‖H (y - m)‖)
    -- the errors at the mode
    {S2 a : ℝ} (hS : ∀ e, ⟪Cv w (fun i => ξ i m) e, e⟫ ≤ S2 * ‖e‖ ^ 2) (S0 : 0 ≤ S2) (a0 : 0 < a)
    (hA : ∀ e, a * ‖e‖ ^ 2 ≤ ⟪e - Ag J w (fun i => ξ i m) h e, e⟫)
    -- the second chain
    (cs' : Continuous s') (cξ' : ∀ i, Continuous (ξ' i)) {R : ℝ} (R0 : 0 < R) (hs : ∀ y, ‖y - m‖ < R → s y = s' y)
    (hξ : ∀ i y, ‖y - m‖ < R → ξ i y = ξ' i y)
    -- the constants
    {δ L Z κ : ℝ} (hδ : δ = 11 / 16 * h ^ 2 * (n₀ * ρ / (Fintype.card J - 1))) (hL : L = 11 / 16 * h ^ 2 * (n₀ * ℓ / (Fintype.card J - 1)))
    (hZ : Z = (h * n₀) ^ 2 / (2 * Fintype.card J)) (δa : δ ≤ 0.4 * a) (RL : R * L ≤ 1) (hMa : 100 * (M * h ^ 2) ≤ a ^ 2)
    (hκ : κ = 640 * (h ^ 2 / a ^ 3) * (Z + (1 - c ^ 2) * Module.finrank ℝ E) + 8 * M * (δ * R * (h / a)) ^ 2 + δ ^ 4 * R ^ 2)
    -- the start law
    {μ : Measure (E × E)} [IsProbabilityMeasure μ] {W₀ : ℝ} (W0 : 0 ≤ W₀)
    (hW : ∫⁻ z, ENNReal.ofReal (4 * ‖mid h z - m‖ ^ 2 + h ^ 2 / a ^ 3 * (400 * U (mid h z) + 205 * ‖z.2‖ ^ 2)) ∂μ ≤ ENNReal.ofReal W₀)
    (k : ℕ) {S : Set (E × E)} (mS : MeasurableSet S) :
    |((Pa ν s' ξ' h γ ^ k : Kernel (E × E) (E × E)) ∘ₘ μ).real S - ((Pa ν s ξ h γ ^ k : Kernel (E × E) (E × E)) ∘ₘ μ).real S| ≤
      4 / (a * R ^ 2) * (W₀ + k * κ) := by
  have c1 : c < 1 := by rw [hc, exp_lt_one_iff]; nlinarith [mul_pos hγ h0]
  have q0 : 0 ≤ 1 - c ^ 2 := by nlinarith
  have hσ : √(1 - exp (-2 * γ * h)) ^ 2 = 1 - c ^ 2 := by
    have e : exp (-2 * γ * h) = c ^ 2 := by rw [hc, sq, ← exp_add]; congr 1; ring
    rw [e]; exact Real.sq_sqrt q0
  have N2 : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hN
  have Z0 : 0 ≤ Z := by rw [hZ]; positivity
  have pot : Pot U s H m M h c := ⟨cU, sm, U0, U1, M0, hM⟩
  have N := near_alg (J := J) (h := h) w0 w1 m0 hN cs cξ h0.le n0 hn ℓ0 hℓ ρ0 hρ ε0 score
  rw [← hδ, ← hL] at N
  have pn : ∀ b : (J → ι) × (J → ι), 0 ≤ pp (pr w) b := fun b => mul_nonneg (pr_nonneg w0 _) (pr_nonneg w0 _)
  have ps : ∑ b : (J → ι) × (J → ι), pp (pr w) b = 1 := ((halves (J := J) w0 w1 m0 hN m).pair (ω := 3 / 2) (by norm_num)).p1
  have firm := firm_alg (J := J) w0 w1 m0 hN h
  -- the mean damping at the mode
  have hH' : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ 0.16 * ‖x‖ ^ 2 := fun x => by
    calc _ ≤ h ^ 2 * (Λ * ‖x‖ ^ 2) := by gcongr; exact hΛ x
      _ = (h ^ 2 * Λ) * ‖x‖ ^ 2 := by ring
      _ ≤ _ := by gcongr
  obtain ⟨I, V, D, -⟩ := algo_dat (m := m) w0 w1 (m0 m) hN sH l0 hl h0 hγ hH' hS S0
  have mA : ∀ e, ∑ b, pp (pr w) b • Kb ξ h b m e = Ag J w (fun i => ξ i m) h e := fun e =>
    (Finset.sum_congr rfl fun b _ => congrArg (fun T : E →L[ℝ] E => pp (pr w) b • T e) (Kb_at ξ h b m)).trans (D.st.mean e)
  obtain ⟨A0, nA⟩ := A_facts (K := fun b => Kb ξ h b m) pn ps mA fun b v => firm b m v
  have a1 : a ≤ 1 := by
    obtain ⟨e, he⟩ := exists_ne (0 : E)
    have i := hA e
    have j := A0 e
    rw [inner_sub_left, real_inner_self_eq_norm_sq] at i
    exact le_of_mul_le_mul_right (by linarith : a * ‖e‖ ^ 2 ≤ 1 * ‖e‖ ^ 2) (pow_pos (norm_pos_iff.mpr he) 2)
  obtain ⟨Y, IY⟩ := inv_mk (by linarith) c1 a0 a1 D.st.sA A0 hA nA
  have hZ' : ∀ y, ∑ b : (J → ι) × (J → ι), pp (pr w) b * ‖h • nb ξ b y‖ ^ 2 ≤ Z := fun y => by
    have k : ∀ b : (J → ι) × (J → ι), pp (pr w) b * ‖h • nb ξ b y‖ ^ 2 = h ^ 2 * (pp (pr w) b * ‖nb ξ b y‖ ^ 2) := fun b => by
      rw [norm_smul, mul_pow, norm_eq_abs, sq_abs]; ring
    simp only [k]
    rw [← mul_sum, nb_sq w0 w1 m0 hN, hZ, mul_pow, mul_div_assoc]
    have : ∑ i, w i * ‖ξ i y‖ ^ 2 ≤ n₀ ^ 2 := by
      calc _ ≤ ∑ i, w i * n₀ ^ 2 := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hn i y) 2) (w0 i)
        _ = _ := by rw [← sum_mul, w1, one_mul]
    gcongr
  -- the weight
  obtain ⟨Wf, hWf⟩ : ∃ Wf : E × E → ℝ, Wf = fun z => Wy (B := (J → ι) × (J → ι)) U (pp (pr w)) (Kb ξ h) (Ag J w (fun i => ξ i m) h) Y m h c a (mid h z) z.2 := ⟨_, rfl⟩
  have cW : Continuous Wf := by rw [hWf]; exact Wy_cont N pot
  have lw : ∀ z : E × E, a / 4 * ‖mid h z - m‖ ^ 2 ≤ Wf z ∧ Wf z ≤ 4 * ‖mid h z - m‖ ^ 2 + h ^ 2 / a ^ 3 * (400 * U (mid h z) + 205 * ‖z.2‖ ^ 2) := fun z => by
    rw [hWf]; exact low IY N pn ps pot c2 c1.le h0 δa (mid h z) z.2
  have dr : ∀ z : E × E, ‖mid h z - m‖ ≤ R →
      ∫⁻ o, ENNReal.ofReal (Wf (step (J := J) s ξ h γ (z, o))) ∂ν.prod (stdGaussian E) ≤ ENNReal.ofReal (Wf z + κ) := fun z hz => by
    have i := drift (ν := ν) IY N hν pn ps pot c2 c1.le hσ h0 δa mA firm hZ' hMa cv RL z hz
    rw [hσ, ← hκ] at i
    rw [step_eq hN, hWf, hc]
    rw [hc] at i
    exact i
  obtain ⟨r, hr⟩ : ∃ r, r = 4 / (a * R ^ 2) := ⟨_, rfl⟩
  have r0 : 0 ≤ r := by rw [hr]; positivity
  have κ0 : 0 ≤ κ := by rw [hκ]; positivity
  have meas : ∀ {s : E → E} {ξ : ι → E → E}, Continuous s → (∀ i, Continuous (ξ i)) → (∀ y, ∑ i, w i • ξ i y = 0) →
      Measurable (step (J := J) s ξ h γ) := fun {s ξ} cs cξ m0 => by
    rw [step_eq hN]
    exact RateKernel.Fs_meas cs (fun b => ((av_cont cξ b.1).add (av_cont cξ b.2)).const_smul (1 / 2 : ℝ))
      fun b => Kx_cont (halves (J := J) w0 w1 m0 hN) (by norm_num) (fun a => Rb_cont cξ a) h b
  rw [← hr]
  refine GsrExit.exit_set (N := ν.prod (stdGaussian E)) (F := step (J := J) s ξ h γ) (F' := step (J := J) s' ξ' h γ) (meas cs cξ m0) (meas cs' cξ' m0')
    {z | ‖mid h z - m‖ < R} (fun z hz o => GsrLocal.step_congr hN z (hs _ hz) (fun i => hξ i _ hz) o) (W := fun z => ENNReal.ofReal (r * Wf z))
    (cW.const_mul r).measurable.ennreal_ofReal (κ := ENNReal.ofReal (r * κ)) (fun z hz => ?_) (fun z hz => ?_) k (by positivity) ?_ mS
  · -- outside of the ball
    have hz' : R ≤ ‖mid h z - m‖ := not_lt.mp hz
    refine ENNReal.one_le_ofReal.mpr ?_
    calc 1 = r * (a / 4 * R ^ 2) := by rw [hr]; field_simp
      _ ≤ r * (a / 4 * ‖mid h z - m‖ ^ 2) := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_left (lw z).1 r0
  · -- inside of the ball
    have w0' : 0 ≤ Wf z := le_trans (by positivity) (lw z).1
    simp only [ENNReal.ofReal_mul r0]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_add, ← ENNReal.ofReal_add w0' κ0]
    exact mul_le_mul_right (dr z (le_of_lt hz)) _
  · -- the start
    have i : ∫⁻ z, ENNReal.ofReal (r * Wf z) ∂μ ≤ ENNReal.ofReal (r * W₀) := by
      simp only [ENNReal.ofReal_mul r0]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_right ((lintegral_mono fun z => ENNReal.ofReal_le_ofReal (lw z).2).trans hW) _
    have j : (k : ℝ≥0∞) * ENNReal.ofReal (r * κ) = ENNReal.ofReal (k * (r * κ)) := by rw [ENNReal.ofReal_mul (Nat.cast_nonneg k), ENNReal.ofReal_natCast]
    rw [j]
    refine (add_le_add_left i _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring

end RTS.GsrFree
