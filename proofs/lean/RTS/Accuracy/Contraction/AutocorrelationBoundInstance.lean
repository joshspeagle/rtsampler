import RTS.Accuracy.Contraction.CleanRateOrder
import RTS.Bias.NoisyChain.KickedDirectionNullSets

/-!
# The bound for the autocorrelation time has an instance (paper: `thm:contraction`(ii))

`RateTime.time_additive` assumes that the function has a positive variance under the stationary law. This holds for every linear function
of the position and every chain of part (i).

* `not_const`: a chain with a Gaussian refresh has no stationary law under which `⟪e, x⟫` is constant.
* `time_linear`: the bound for `⟪e, x⟫` and every chain of part (i).
* `time_location`: Gaussian observations with any prior.
-/

open Finset Real MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.RevETime

open AlgoTwo BatchVar RateForm RateTarget RatePair RateEnergy RateKernel RateCut RateBatch RandomStep RefreshExpansion RateAlgo RateTime RateEss
open ChainStep (mid)

section general

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {β : Type*} {s : E → E} {n : β → E → E} {K : β → E → E →L[ℝ] E}
  {h c σ m M : ℝ}

/-- The position after a step with the batch `b`. The refresh noise does not enter. -/
noncomputable def pos (s : E → E) (n : β → E → E) (K : β → E → E →L[ℝ] E) (h : ℝ) (b : β) (z : E × E) : E :=
  mid h z + (h / 2) • vk s n K h b (mid h z) z.2

/-- If the velocity moves by the unit vector `e`, then the position after the step moves in the direction of `e`. -/
theorem pos_move (T : Tgt s m M) (h0 : 0 < h) (hM : h ^ 2 * M < 2) {b : β} (K1 : ∀ x y, K b x = K b y) (n1 : ∀ x y, n b x = n b y)
    (K0 : ∀ x v, 0 ≤ ⟪K b x v, v⟫) {e : E} (he : ‖e‖ = 1) (x v : E) :
    ⟪e, pos s n K h b (x, v)⟫ < ⟪e, pos s n K h b (x, v + e)⟫ := by
  obtain ⟨y, hy⟩ : ∃ y, y = mid h (x, v) := ⟨_, rfl⟩
  have e1 : mid h (x, v + e) = y + (h / 2) • e := by rw [hy]; simp only [mid]; module
  obtain ⟨k, hk⟩ : ∃ k, k = K b y := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = n b y := ⟨_, rfl⟩
  have e2 : pos s n K h b (x, v + e) - pos s n K h b (x, v) = (h / 2) • (e + k e + h • (s (y + (h / 2) • e) - s y)) := by
    simp only [pos]
    rw [e1, ← hy, vk, vk, K1 (y + (h / 2) • e) y, n1 (y + (h / 2) • e) y, ← hk, ← hg, map_add]; module
  have a1 : ‖s (y + (h / 2) • e) - s y‖ ≤ M * (h / 2) := by
    rw [norm_sub_rev]; refine (T.lip (y + (h / 2) • e) y).trans (le_of_eq ?_)
    rw [add_sub_cancel_left, norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have a2 : -(M * (h / 2)) ≤ ⟪e, s (y + (h / 2) • e) - s y⟫ := by
    have := abs_real_inner_le_norm e (s (y + (h / 2) • e) - s y)
    rw [he, one_mul] at this
    exact neg_le_of_abs_le (this.trans a1)
  have a3 : 0 ≤ ⟪e, k e⟫ := by rw [hk, real_inner_comm]; exact K0 y e
  have a4 : ⟪e, pos s n K h b (x, v + e)⟫ - ⟪e, pos s n K h b (x, v)⟫ =
      h / 2 * (1 + ⟪e, k e⟫ + h * ⟪e, s (y + (h / 2) • e) - s y⟫) := by
    rw [← inner_sub_right, e2, real_inner_smul_right, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      he]; ring
  have a5 : 0 < 1 + ⟪e, k e⟫ + h * ⟪e, s (y + (h / 2) • e) - s y⟫ := by nlinarith [mul_le_mul_of_nonneg_left a2 h0.le]
  have := mul_pos (half_pos h0) a5
  linarith

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
  {ν : Measure β} [IsProbabilityMeasure ν]

/-- **No stationary law makes a linear function of the position constant.** The damping and the errors do not depend on the position. -/
theorem not_const (T : Tgt s m M) (h0 : 0 < h) (hM : h ^ 2 * M < 2) (hσ : σ ≠ 0) (K1 : ∀ b x y, K b x = K b y) (n1 : ∀ b x y, n b x = n b y)
    (K0 : ∀ b x v, 0 ≤ ⟪K b x v, v⟫) {μs : Measure (E × E)} [IsProbabilityMeasure μs]
    (inv : rk (ν.prod (stdGaussian E)) (Fs s n K h c σ) ∘ₘ μs = μs) {e : E} (he : ‖e‖ = 1) (a : ℝ) : ¬ ∀ᵐ q ∂μs, ⟪e, q.1⟫ = a := by
  intro hc
  have cK : ∀ b, Continuous (K b) := fun b => by
    have : K b = fun _ => K b 0 := funext fun x => K1 b x 0
    rw [this]; exact continuous_const
  have cn : ∀ b, Continuous (n b) := fun b => by
    have : n b = fun _ => n b 0 := funext fun x => n1 b x 0
    rw [this]; exact continuous_const
  have cs' := T.cont
  have mF := Fs_meas (h := h) (c := c) (σ := σ) cs' cn cK
  have mA : MeasurableSet {q : E × E | ¬ ⟪e, q.1⟫ = a} := (measurableSet_eq_fun (by fun_prop) measurable_const).compl
  obtain ⟨g, hg⟩ : ∃ g : E × E → ℝ≥0∞, g = Set.indicator {q : E × E | ¬ ⟪e, q.1⟫ = a} 1 := ⟨_, rfl⟩
  have mg : Measurable g := by rw [hg]; exact measurable_one.indicator mA
  have z0 : ∫⁻ q, g q ∂μs = 0 := by rw [hg, lintegral_indicator_one mA]; exact hc
  obtain ⟨P, hP⟩ : ∃ P : Kernel (E × E) (E × E), P = rk (ν.prod (stdGaussian E)) (Fs s n K h c σ) := ⟨_, rfl⟩
  rw [← hP] at inv
  have st : ∀ f : E × E → ℝ≥0∞, Measurable f → ∫⁻ z, (∫⁻ y, f y ∂P z) ∂μs = ∫⁻ q, f q ∂μs := fun f mf => by
    conv_rhs => rw [← inv]
    rw [Measure.lintegral_bind (Kernel.aemeasurable _) mf.aemeasurable]
  obtain ⟨G, hG⟩ : ∃ G : E × E → ℝ≥0∞, G = fun z => ∫⁻ y, g y ∂P z := ⟨_, rfl⟩
  have mG : Measurable G := by rw [hG]; exact mg.lintegral_kernel
  have zG : ∫⁻ z, (∫⁻ y, G y ∂P z) ∂μs = 0 := by rw [st G mG, hG, st g mg, z0]
  obtain ⟨z, hz⟩ : ∃ z, ∫⁻ y, G y ∂P z = 0 := ((lintegral_eq_zero_iff mG.lintegral_kernel).mp zG).exists
  obtain ⟨b, hb⟩ : ∃ b, ν {b} ≠ 0 := by
    by_contra q
    push Not at q
    have : ν Set.univ = 0 := by rw [← Set.iUnion_of_singleton β]; exact measure_iUnion_null q
    rw [measure_univ] at this; exact one_ne_zero this
  have one : ∀ f : E × E → ℝ≥0∞, Measurable f → ∀ z, ∫⁻ y, f y ∂P z = 0 → ∫⁻ ζ, f (Fs s n K h c σ (z, (b, ζ))) ∂stdGaussian E = 0 :=
    fun f mf z hz => by
      rw [hP, lint_F cs' cn cK mf] at hz
      exact (mul_eq_zero.mp (Finset.sum_eq_zero_iff.mp hz b (mem_univ b))).resolve_left hb
  have gp : ∀ z', G z' = 0 → ⟪e, pos s n K h b z'⟫ = a := fun z' hz' => by
    rw [hG] at hz'
    have k := one g mg z' hz'
    by_contra q
    have : ∀ ζ, g (Fs s n K h c σ (z', (b, ζ))) = 1 := fun ζ => by
      rw [hg]; exact Set.indicator_of_mem (show ¬ ⟪e, (Fs s n K h c σ (z', (b, ζ))).1⟫ = a from q) _
    simp only [this, lintegral_one, measure_univ, one_ne_zero] at k
  have ae1 : ∀ᵐ ζ ∂stdGaussian E, G (Fs s n K h c σ (z, (b, ζ))) = 0 :=
    (lintegral_eq_zero_iff (mG.comp (mF.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))))).mp (one G mG z hz)
  obtain ⟨x₁, hx₁⟩ : ∃ x, x = pos s n K h b z := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = c • vk s n K h b (mid h z) z.2 := ⟨_, rfl⟩
  have eF : ∀ ζ, Fs s n K h c σ (z, (b, ζ)) = (x₁, w + σ • ζ) := fun ζ => by rw [hx₁, hw]; rfl
  have cp0 : Continuous fun z' : E × E => pos s n K h b z' := by
    have := continuous_fst.comp ((Fs_cont (h := h) (c := c) (σ := σ) cs' cn cK b).comp (continuous_id.prodMk (continuous_const (y := (0 : E)))))
    exact this
  have cp : Continuous fun ζ : E => ⟪e, pos s n K h b (x₁, w + σ • ζ)⟫ :=
    continuous_const.inner (cp0.comp (continuous_const.prodMk (continuous_const.add (continuous_id.const_smul σ))))
  have all : (fun ζ : E => ⟪e, pos s n K h b (x₁, w + σ • ζ)⟫) = fun _ => a :=
    (Continuous.ae_eq_iff_eq (volume : Measure E) cp continuous_const).mp
      (FinDNull.ac.ae_le (ae1.mono fun ζ hζ => gp _ (by rw [← eF]; exact hζ)))
  have l := pos_move T h0 hM (K1 b) (n1 b) (K0 b) he x₁ w
  have p0 := congrFun all 0
  have p1 := congrFun all (σ⁻¹ • e)
  simp only [smul_zero, add_zero] at p0
  simp only [smul_smul, mul_inv_cancel₀ hσ, one_smul] at p1
  rw [p0, p1] at l
  exact lt_irrefl _ l

end general

section algo

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] {w : ι → ℝ} {s : E → E} {h γ : ℝ}
variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E] [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))]
  {ν : Measure ((J → ι) × (J → ι))} [IsProbabilityMeasure ν] {m M : ℝ} {x₀ : E}

/-- **Every chain of part (i) satisfies the assumption of part (ii)** for the functions `⟪e, x⟫` with `‖e‖ = 1`. -/
theorem time_linear {ζ : ι → E} (T : Tgt s m M) (hx : s x₀ = 0) (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (m0 : ∑ i, w i • ζ i = 0)
    (hN : 2 ≤ Fintype.card J) (hν : ∀ b, ν.real {b} = CutSharp.pp (pr w) b) (h0 : 0 < h) (γ0 : 0 < γ)
    (geo : 25 * (h ^ 2 * M) ≤ (1 - exp (-γ * h)) ^ 2) {S2 z V : ℝ} (hS : ∀ e, ⟪Cv w ζ e, e⟫ ≤ S2 * ‖e‖ ^ 2)
    (hz : z = min (h ^ 2 * S2 / (2 * Fintype.card J)) (3 / 2)) (S0 : 0 ≤ S2) (hV : V = (∑ i, w i * ‖ζ i‖ ^ 2) / (2 * Fintype.card J))
    {μs : Measure (E × E)} [IsProbabilityMeasure μs] (inv : Pa ν s (fun i _ => ζ i) h γ ∘ₘ μs = μs) {e : E} (he : ‖e‖ = 1) :
    ∃ v, v = ∫ q, (⟪e, q.1⟫ - ∫ r, ⟪e, r.1⟫ ∂μs) ^ 2 ∂μs ∧ 0 < v ∧ ∀ k : ℕ,
      1 + 2 * ∑ j ∈ range k, |acov (Pa ν s (fun i _ => ζ i) h γ) μs (fun q => ⟪e, q.1⟫) (j + 1)| / v ≤
        3 + 4 / rho h γ m z + 2 / rho h γ m z * max 0 (log (100 * (γ * h + 19 / 32 * z) / (3 * (1 - exp (-γ * h)) * m * v) *
          (11 * Module.finrank ℝ E + 72 * h ^ 2 * V / (1 - exp (-γ * h))))) := by
  obtain ⟨μ₁, p₁, -, uni, mom, -⟩ := mixing_additive (ν := ν) T hx w0 w1 m0 hN hν h0 γ0 geo hS hz S0 hV
  have eμ : μs = μ₁ := uni μs inferInstance inv
  rw [← eμ] at mom
  obtain ⟨c0, c1⟩ := ca_lt γ0 h0
  have mem : MemLp (fun q : E × E => q.1 - x₀) 2 μs := by
    refine (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr ⟨by fun_prop, ?_⟩
    refine lt_of_le_of_lt (lintegral_mono fun q => ?_) (mom.trans_lt ENNReal.ofReal_lt_top)
    rw [Real.eNorm_eq_ofReal (sq_nonneg _)]
  have L2 : MemLp (fun q : E × E => ⟪e, q.1⟫) 2 μs := by
    have := (mem.const_inner (𝕜 := ℝ) e).add (memLp_const (μ := μs) (p := 2) ⟪e, x₀⟫)
    refine this.ae_eq (.of_forall fun q => ?_)
    change ⟪e, q.1 - x₀⟫ + ⟪e, x₀⟫ = ⟪e, q.1⟫
    rw [inner_sub_right]; ring
  have v0 : 0 < ∫ q, (⟪e, q.1⟫ - ∫ r, ⟪e, r.1⟫ ∂μs) ^ 2 ∂μs := by
    obtain ⟨a, ha⟩ : ∃ a, a = ∫ r, ⟪e, r.1⟫ ∂μs := ⟨_, rfl⟩
    rw [← ha]
    have I2 : Integrable (fun q : E × E => (⟪e, q.1⟫ - a) ^ 2) μs := (L2.sub (memLp_const a)).integrable_sq
    refine lt_of_le_of_ne (integral_nonneg fun q => sq_nonneg _) fun q0 => ?_
    have z := (integral_eq_zero_iff_of_nonneg (fun q => sq_nonneg _) I2).mp q0.symm
    rw [Pa, step_eq hN] at inv
    have H := halves (ξ := fun i (_ : E) => ζ i) w0 w1 (fun _ => m0) hN
    refine not_const T h0 ?_ ?_ (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun b x v => ?_) inv he a (z.mono fun q hq => ?_)
    · have e1 : exp (-γ * h) = ca γ h := rfl
      rw [e1] at geo
      nlinarith
    · intro hs
      have := cs_sq γ0 h0.le
      rw [hs] at this
      nlinarith
    · exact (sq_nonneg _).trans (firm_one ((half_scale (H x) h).pair (ω := 3 / 2) (by norm_num)) (by norm_num) b v)
    · have : (⟪e, q.1⟫ - a) ^ 2 = 0 := hq
      exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)
  refine ⟨_, rfl, v0, fun k => time_additive T hx w0 w1 m0 hN hν h0 γ0 geo hS hz S0 hV inv (f := fun x => ⟪e, x⟫) (fun x y => ?_) rfl v0 k⟩
  rw [← inner_sub_right]
  exact (abs_real_inner_le_norm _ _).trans (by rw [he, one_mul])

end algo

section location

open RateClean RateExample

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  {J : Type*} [Fintype J] [DecidableEq J] {κ : Type*} [Fintype κ] [Nonempty κ] [MeasurableSpace (J → κ)]
  [MeasurableSingletonClass ((J → κ) × (J → κ))]

/-- **Gaussian observations** `y j` of `x` with any prior whose negative log-density has a Hessian between `p > 0` and `q`. The variance `v`
of `⟪e, x⟫` is positive, and the autocorrelation time is bounded for noise of any size. -/
theorem time_location {s₀ : E → E} {p q γ h : ℝ} (T₀ : Tgt s₀ p q) (y : κ → E) (hN : 2 ≤ Fintype.card J) (h0 : 0 < h) (γ0 : 0 < γ)
    (geo : 5 * √(q + Fintype.card κ) * h ≤ 1 - exp (-γ * h)) {e : E} (he : ‖e‖ = 1) :
    ∃ ν : Measure ((J → κ) × (J → κ)), IsProbabilityMeasure ν ∧ ∃ μs : Measure (E × E), IsProbabilityMeasure μs ∧
      Pa ν (fun x => s₀ x + ∑ j, (y j - x)) (fun j _ => (Fintype.card κ : ℝ) • y j - ∑ i, y i) h γ ∘ₘ μs = μs ∧
      ∃ v, v = ∫ q, (⟪e, q.1⟫ - ∫ r, ⟪e, r.1⟫ ∂μs) ^ 2 ∂μs ∧ 0 < v ∧ ∃ C : ℝ, ∀ k : ℕ,
        1 + 2 * ∑ j ∈ range k, |acov (Pa ν (fun x => s₀ x + ∑ j, (y j - x)) (fun j _ => (Fintype.card κ : ℝ) • y j - ∑ i, y i) h γ) μs
          (fun q => ⟪e, q.1⟫) (j + 1)| / v ≤
          3 + 4 / rho h γ (p + Fintype.card κ) (3 / 2) + 2 / rho h γ (p + Fintype.card κ) (3 / 2) * max 0 (log (C / v)) := by
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = Fintype.card κ := ⟨_, rfl⟩
  have n0 : 0 < n := by rw [hn]; exact_mod_cast Fintype.card_pos
  have e0 : (fun x => s₀ x + ∑ j, (y j - x)) = fun x => s₀ x + (∑ j, y j - n • x) := funext fun x => by
    rw [sum_sub_distrib, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ, ← hn]
  have T : Tgt (fun x => s₀ x + ∑ j, (y j - x)) (p + n) (q + n) := by rw [e0]; exact tgt_shift T₀ n0.le _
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
  have g2 := sq_geo h0 T.M0 geo
  have hS := fun e => (cov_le w0 w1 hB e).trans (show B ^ 2 * ‖e‖ ^ 2 ≤ S2 * ‖e‖ ^ 2 by gcongr)
  have hz : (3 / 2 : ℝ) = min (h ^ 2 * S2 / (2 * Fintype.card J)) (3 / 2) := by rw [min_eq_right big]
  obtain ⟨μs, a1, a2, -, -, -⟩ := mixing_additive (ν := ν) T hx w0 w1 m0 hN hν h0 γ0 g2 (S2 := S2) (z := 3 / 2) hS hz ((sq_nonneg B).trans hS2) rfl
  obtain ⟨v, v1, v0, hv⟩ := time_linear (ν := ν) T hx w0 w1 m0 hN hν h0 γ0 g2 (S2 := S2) (z := 3 / 2) hS hz ((sq_nonneg B).trans hS2) rfl a2 he
  rw [← hn] at a2 hv
  refine ⟨ν, pν, μs, a1, a2, v, v1, v0, 100 * (γ * h + 19 / 32 * (3 / 2)) / (3 * (1 - exp (-γ * h)) * (p + n)) *
    (11 * Module.finrank ℝ E + 72 * h ^ 2 * ((∑ i, (Fintype.card κ : ℝ)⁻¹ * ‖(Fintype.card κ : ℝ) • y i - ∑ j, y j‖ ^ 2) /
      (2 * Fintype.card J)) / (1 - exp (-γ * h))), fun k => (hv k).trans (le_of_eq ?_)⟩
  rw [← hn]
  congr 4
  field_simp

end location

end RTS.RevETime
