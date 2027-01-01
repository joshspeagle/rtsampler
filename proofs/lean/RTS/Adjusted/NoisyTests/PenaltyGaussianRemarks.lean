import RTS.Adjusted.NoisyTests.NoisyTestChain
import RTS.Dynamics.GaussianEnergy.EnergyErrorLimit
import RTS.Dynamics.PolarGaussian.GaussianPolarStart
import RTS.Dynamics.PolarGaussian.SphereMoments

/-!
# Penalty tests on the Gaussian and the exponent of the penalty (paper: remarks on `prop:f-batch-tests` and `prop:s-batch-test`)

`walk η` proposes `x + δ` with `δ ∼ η`. On `N(0, I_D)` the penalty test with batch size `B` and per-datum variance `σ₁²`
accepts a step `δ` with probability `2 Φ(-t/2)` at stationarity, where `t² = |δ|² (1 + σ₁²/B)` (`acceptance`). The
normalized squared jump `(B + σ₁²) ∑ᵢ ESJDᵢ / B` is therefore at most the maximum of `2 t² Φ(-t/2)`, in every dimension and
for every symmetric law of the steps (`random_walk`). `exponent`: `log (2 Φ(-s/2)) / s² → -1/8`.
-/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal

namespace RTS.TextAdjPenalty

open TestChain Tuning

variable {D : ℕ}

local notation "Eu" => EuclideanSpace ℝ (Fin D)

/-- The random-walk proposal with steps of law `η`. -/
noncomputable def walk (η : Measure Eu) : Kernel Eu Eu := (Kernel.id ×ₖ Kernel.const Eu η).map fun p => p.1 + p.2

variable {η : Measure (EuclideanSpace ℝ (Fin D))} [IsProbabilityMeasure η]

instance : IsMarkovKernel (walk η) := by unfold walk; exact Kernel.IsMarkovKernel.map _ (by fun_prop)

theorem lintegral_walk (x : Eu) {g : Eu → ℝ≥0∞} (hg : Measurable g) : ∫⁻ y, g y ∂walk η x = ∫⁻ d, g (x + d) ∂η := by
  rw [walk, Kernel.lintegral_map _ (by fun_prop) _ hg, Kernel.lintegral_prod _ _ _ (by fun_prop), Kernel.id_apply,
    lintegral_dirac' _ (by fun_prop)]
  rfl

theorem accN_meas {α : Type*} [MeasurableSpace α] {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a => Penalty.accN (f a) (g a) :=
  Measurable.comp (g := fun p : ℝ × ℝ => Penalty.accN p.1 p.2) (f := fun a => (f a, g a)) Penalty.measurable_accN (hf.prodMk hg)

/-- Minus the log ratio of the target `N(0, I)` for a symmetric proposal. -/
noncomputable def lr (z : Eu × Eu) : ℝ := ‖z.2‖ ^ 2 / 2 - ‖z.1‖ ^ 2 / 2

/-- Averages over a stationary proposal. -/
theorem lintegral_pair {g : Eu × Eu → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z, g z ∂(stdGaussian Eu ⊗ₘ walk η) = ∫⁻ d, ∫⁻ x, g (x, x + d) ∂stdGaussian Eu ∂η := by
  rw [Measure.lintegral_compProd hg, lintegral_lintegral_swap (by fun_prop)]
  exact lintegral_congr fun x => lintegral_walk x (hg.comp measurable_prodMk_left)

/-- The log ratio has the exchange property of a symmetric proposal. -/
theorem flip_walk (hη : η.map (fun d => -d) = η) : FlipSymmetric (stdGaussian Eu ⊗ₘ walk η) Prod.swap (lr (D := D)) where
  measF := measurable_swap
  measW := by unfold lr; fun_prop
  invol z := Prod.swap_swap z
  odd z := by simp only [lr, Prod.fst_swap, Prod.snd_swap]; ring
  cov f hf := by
    have ml : Measurable (lr : Eu × Eu → ℝ) := by unfold lr; fun_prop
    rw [lintegral_pair (by fun_prop), lintegral_pair hf]
    conv_rhs => rw [← hη, lintegral_map (Measurable.lintegral_prod_left' (f := fun p : Eu × Eu => f (p.1, p.1 + p.2))
        (by fun_prop))
      measurable_neg]
    refine lintegral_congr fun d => ?_
    rw [← GaussianStart.withDensity_L0, lintegral_withDensity_eq_lintegral_mul _
        (by have := GaussianStart.measurable_L0 (E := Eu); fun_prop)
      (by fun_prop), lintegral_withDensity_eq_lintegral_mul _ (by have := GaussianStart.measurable_L0 (E := Eu); fun_prop)
          (by fun_prop)]
    conv_rhs => rw [← lintegral_add_right_eq_self (μ := volume) _ d]
    refine lintegral_congr fun x => ?_
    simp only [Pi.mul_apply, Prod.swap_prod_mk, add_neg_cancel_right]
    rw [mul_left_comm, mul_comm (f _), ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
    congr 3
    simp only [GaussianStart.L0, lr]; ring

/-- At stationarity the penalty test with noise level `s` accepts the step `d` with probability `2 Φ(-t/2)`, `t² = |d|² + s²`. -/
theorem acceptance (d : Eu) (s t : ℝ≥0) (ht : (t : ℝ) ^ 2 = ‖d‖ ^ 2 + (s : ℝ) ^ 2) :
    ∫⁻ x, Penalty.accN s (lr (x, x + d)) ∂stdGaussian Eu = 2 * gaussianReal 0 1 (Set.Iic (-(t : ℝ) / 2)) := by
  have l1 : (stdGaussian Eu).map (fun x => lr (x, x + d)) = gaussianReal (‖d‖ ^ 2 / 2) (‖d‖₊ ^ 2) := by
    refine Measure.ext_of_charFun (funext fun r => ?_)
    have e : ∀ x : Eu, lr (x, x + d) = ⟪x, d⟫ + ‖d‖ ^ 2 / 2 := fun x => by
      simp only [lr]; rw [norm_add_sq_real]; ring
    simp only [e]
    rw [charFun_gaussianReal, charFun_apply, integral_map (by fun_prop) (by fun_prop)]
    have c := charFun_stdGaussian (E := Eu) (r • d)
    rw [charFun_apply] at c
    have : ∀ x : Eu, Complex.exp (⟪⟪x, d⟫ + ‖d‖ ^ 2 / 2, r⟫ * Complex.I) =
        Complex.exp (r * (‖d‖ ^ 2 / 2) * Complex.I) * Complex.exp (⟪x, r • d⟫ * Complex.I) := fun x => by
      rw [← Complex.exp_add]; congr 1; rw [inner_smul_right]; simp; ring
    simp only [this]
    rw [integral_const_mul, c, ← Complex.exp_add]
    congr 1
    have a : ((‖r • d‖ : ℝ) : ℂ) ^ 2 = (r : ℂ) ^ 2 * (‖d‖ : ℂ) ^ 2 := by
      rw [← Complex.ofReal_pow, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; push_cast; ring
    rw [a]; push_cast; ring
  rw [← EnergyLimit.meanAcc_gaussian t, Acceptance.meanAcc]
  have ms : Measurable fun x : Eu => lr (x, x + d) := by unfold lr; fun_prop
  have ma : Measurable fun w => Penalty.accN s w := accN_meas measurable_const measurable_id
  rw [← lintegral_map ma ms, l1]
  simp only [Penalty.accN_eq]
  -- the sum of two independent normal variables
  have conv : gaussianReal ((t : ℝ) ^ 2 / 2) (t ^ 2) =
      ((gaussianReal (‖d‖ ^ 2 / 2) (‖d‖₊ ^ 2)).prod (gaussianReal ((s : ℝ) ^ 2 / 2) (s ^ 2))).map fun p => p.1 + p.2 := by
    have h := gaussianReal_conv_gaussianReal (m₁ := ‖d‖ ^ 2 / 2) (m₂ := (s : ℝ) ^ 2 / 2) (v₁ := ‖d‖₊ ^ 2) (v₂ := s ^ 2)
    rw [Measure.conv] at h
    rw [h]
    congr 1
    · linarith
    · ext; push_cast; exact ht
  rw [conv, lintegral_map (by fun_prop) (by fun_prop), lintegral_prod _ (by fun_prop)]
  rfl

/-- The noise level of a batch estimate with `B` data of variance `σ2` along the move. -/
noncomputable def sd (σ2 B : ℝ) (z : Eu × Eu) : ℝ≥0 := (√(σ2 / B) * ‖z.2 - z.1‖).toNNReal

theorem sd_coe {σ2 B : ℝ} (z : Eu × Eu) : (sd σ2 B z : ℝ) = √(σ2 / B) * ‖z.2 - z.1‖ :=
  Real.coe_toNNReal _ (by positivity)

theorem meas_acc (σ2 B : ℝ) : Measurable fun z : Eu × Eu => Penalty.accN (sd σ2 B z) (lr z) := by
  have h1 : Measurable fun z : Eu × Eu => (sd σ2 B z : ℝ) := by unfold sd; fun_prop
  have h2 : Measurable (lr : Eu × Eu → ℝ) := by unfold lr; fun_prop
  exact accN_meas h1 h2

/-- The penalty random walk on `N(0, I_D)` with steps of law `η`, batch size `B` and per-datum variance `σ2`. -/
noncomputable def chain (η : Measure Eu) (σ2 B : ℝ) : Kernel Eu Eu := mh (walk η) _ (meas_acc σ2 B)

instance (σ2 B : ℝ) : IsMarkovKernel (chain η σ2 B) := isMarkov_mh fun _ => accN_le_one _ _

/-- The chain is reversible for `N(0, I_D)`. -/
theorem chain_reversible (hη : η.map (fun d => -d) = η) (σ2 B : ℝ) : (chain η σ2 B).IsReversible (stdGaussian Eu) := by
  refine reversible (flip_walk hη) (fun z => accN_le_one _ _) fun z => ?_
  have e : sd σ2 B z.swap = sd σ2 B z := by unfold sd; rw [Prod.fst_swap, Prod.snd_swap, norm_sub_rev]
  rw [e, (flip_walk hη).odd]; exact accN_balance _ _

/-- The expected squared jump of a coordinate: `E δᵢ² 2 Φ(-t/2)` with `t² = |δ|² (1 + σ₁²/B)`. -/
theorem jump_eq (hη : η.map (fun d => -d) = η) {σ2 B : ℝ} (σ0 : 0 ≤ σ2) (B0 : 0 < B) (i : Fin D) :
    ENNReal.ofReal (jump (chain η σ2 B) (stdGaussian Eu) i) =
      ∫⁻ d, ENNReal.ofReal (d i ^ 2) * Penalty.cap (√(1 + σ2 / B) * ‖d‖) ∂η := by
  have hi : (chain η σ2 B).Invariant (stdGaussian Eu) := (chain_reversible hη σ2 B).invariant
  have hx : MemLp (fun x : Eu => x i) 2 (stdGaussian Eu) := by
    have := SphereMoments.unit_law (E := Eu) (e := EuclideanSpace.single i 1) (by simp)
    have h2 := (memLp_id_gaussianReal (μ := 0) (v := 1) 2).comp_measurePreserving ⟨by fun_prop, this.map_eq⟩
    refine h2.ae_eq (.of_forall fun x => ?_)
    simp [EuclideanSpace.inner_single_right]
  have L1 : MemLp (fun z : Eu × Eu => z.2 i - z.1 i) 2 (stdGaussian Eu ⊗ₘ chain η σ2 B) :=
    (hx.comp_measurePreserving (ReversibleChain.mp_snd hi)).sub (hx.comp_measurePreserving ReversibleChain.mp_fst)
  rw [jump, ofReal_integral_eq_lintegral_ofReal L1.integrable_sq (.of_forall fun z => sq_nonneg _), chain,
    lintegral_step (fun z => accN_le_one _ _) (g := fun z : Eu × Eu => ENNReal.ofReal ((z.2 i - z.1 i) ^ 2)) (by fun_prop)]
  have m1 := meas_acc (D := D) σ2 B
  rw [lintegral_pair (by fun_prop)]
  refine lintegral_congr fun d => ?_
  have s1 : ∀ x : Eu, sd σ2 B (x, x + d) = (√(σ2 / B) * ‖d‖).toNNReal := fun x => by simp [sd]
  have ht : ((√(1 + σ2 / B) * ‖d‖).toNNReal : ℝ) ^ 2 = ‖d‖ ^ 2 + (((√(σ2 / B) * ‖d‖).toNNReal : ℝ≥0) : ℝ) ^ 2 := by
    rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity), mul_pow, mul_pow, sq_sqrt (by positivity),
      sq_sqrt (by positivity)]; ring
  have a := acceptance d _ _ ht
  have mx : Measurable fun x : Eu => Penalty.accN ((√(σ2 / B) * ‖d‖).toNNReal : ℝ) (lr (x, x + d)) := by
    have : Measurable fun x : Eu => lr (x, x + d) := by unfold lr; fun_prop
    exact accN_meas measurable_const this
  calc _ = ∫⁻ x, ENNReal.ofReal (d i ^ 2) * Penalty.accN ((√(σ2 / B) * ‖d‖).toNNReal : ℝ) (lr (x, x + d)) ∂stdGaussian Eu := by
        refine lintegral_congr fun x => ?_
        rw [s1]; simp [mul_comm]
    _ = _ := by
        rw [lintegral_const_mul _ mx, a, Real.coe_toNNReal _ (by positivity)]; rfl

/-- **Penalty random walks on `N(0, I_D)`.** For every symmetric law of the steps and in every dimension, the normalized squared
jump per datum-gradient `(B + σ₁²) ∑ᵢ ESJDᵢ / B` is at most `κ`, the maximum of `2 t² Φ(-t/2)`. If all coordinates have the same
squared jump `J`, this is `D (B + σ₁²) J / B ≤ κ`. -/
theorem random_walk (hη : η.map (fun d => -d) = η) {σ2 B : ℝ} (σ0 : 0 ≤ σ2) (B0 : 0 < B) :
    ∃ w κ : ℝ, 0 < w ∧ 4 * Phi (-w / 2) = w * phi (w / 2) ∧ κ = 2 * w ^ 2 * Phi (-w / 2) ∧
      (B + σ2) / B * ∑ i, jump (chain η σ2 B) (stdGaussian Eu) i ≤ κ ∧
      ∀ J, (∀ i, jump (chain η σ2 B) (stdGaussian Eu) i = J) → D * (B + σ2) * J / B ≤ κ := by
  obtain ⟨w, w0, hw, -, hκ⟩ := Penalty.kappa
  have P0 : 0 < Phi (-w / 2) := Phi_pos _
  have J0 : ∀ i, 0 ≤ jump (chain η σ2 B) (stdGaussian Eu) i := fun i => integral_nonneg fun z => sq_nonneg _
  have c0 : 0 ≤ (B + σ2) / B := by positivity
  have mc : Measurable fun d : Eu => Penalty.cap (√(1 + σ2 / B) * ‖d‖) := Penalty.measurable_cap.comp (by fun_prop)
  have main : (B + σ2) / B * ∑ i, jump (chain η σ2 B) (stdGaussian Eu) i ≤ 2 * w ^ 2 * Phi (-w / 2) := by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_mul c0, ENNReal.ofReal_sum_of_nonneg fun i _ => J0 i]
    simp only [jump_eq hη σ0 B0]
    rw [← lintegral_finsetSum _ fun i _ => by fun_prop, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc _ ≤ ∫⁻ _, ENNReal.ofReal (2 * w ^ 2 * Phi (-w / 2)) ∂η := by
          refine lintegral_mono fun d => ?_
          rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _, ← EuclideanSpace.real_norm_sq_eq,
              ← mul_assoc,
            ← ENNReal.ofReal_mul c0]
          have := hκ (√(1 + σ2 / B) * ‖d‖).toNNReal
          rw [Real.coe_toNNReal _ (by positivity), ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow (NNReal.coe_nonneg _),
            Real.coe_toNNReal _ (by positivity), mul_pow, sq_sqrt (by positivity)] at this
          convert this using 3
          field_simp
      _ = _ := by simp
  refine ⟨w, _, w0, hw, rfl, main, fun J hJ => ?_⟩
  simp only [hJ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at main
  calc _ = (B + σ2) / B * (D * J) := by ring
    _ ≤ _ := main

/-- If the law of the steps is unchanged by permutations of the coordinates, all coordinates have the same squared jump. -/
theorem jump_const (hη : η.map (fun d => -d) = η)
    (hp : ∀ e : Equiv.Perm (Fin D), η.map (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e) = η) {σ2 B : ℝ} (σ0 : 0 ≤ σ2) (B0 : 0 < B)
    (i j : Fin D) : jump (chain η σ2 B) (stdGaussian Eu) i = jump (chain η σ2 B) (stdGaussian Eu) j := by
  have J0 : ∀ i, 0 ≤ jump (chain η σ2 B) (stdGaussian Eu) i := fun i => integral_nonneg fun z => sq_nonneg _
  rw [← ENNReal.ofReal_eq_ofReal_iff (J0 i) (J0 j), jump_eq hη σ0 B0, jump_eq hη σ0 B0]
  have mc : Measurable fun d : Eu => Penalty.cap (√(1 + σ2 / B) * ‖d‖) := Penalty.measurable_cap.comp (by fun_prop)
  conv_rhs => rw [← hp (Equiv.swap i j), lintegral_map (by fun_prop) (LinearIsometryEquiv.continuous _).measurable]
  refine lintegral_congr fun d => ?_
  rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.piLpCongrLeft_apply]
  simp [Equiv.piCongrLeft'_apply]

/-- **The random walk with normal steps**: `D (B + σ₁²) ESJD₁ / B ≤ κ` in every dimension `D ≥ 1`. -/
theorem normal_walk (a : ℝ) {σ2 B : ℝ} (σ0 : 0 ≤ σ2) (B0 : 0 < B) :
    ∃ w κ : ℝ, 0 < w ∧ 4 * Phi (-w / 2) = w * phi (w / 2) ∧ κ = 2 * w ^ 2 * Phi (-w / 2) ∧
      ∀ i, D * (B + σ2) * jump (chain ((stdGaussian Eu).map (a • ·)) σ2 B) (stdGaussian Eu) i / B ≤ κ := by
  have hη : ((stdGaussian Eu).map (a • ·)).map (fun d => -d) = (stdGaussian Eu).map (a • ·) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    conv_rhs => rw [← ChiMoments.neg_law, Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1; funext x; simp
  have hp : ∀ e : Equiv.Perm (Fin D), ((stdGaussian Eu).map (a • ·)).map (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e) =
      (stdGaussian Eu).map (a • ·) := fun e => by
    have m := (LinearIsometryEquiv.continuous (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e)).measurable
    rw [Measure.map_map m (by fun_prop)]
    conv_rhs => rw [← stdGaussian_map (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e), Measure.map_map (by fun_prop) m]
    congr 1
  obtain ⟨w, κ, w0, hw, hκ, -, h⟩ := random_walk hη σ0 B0
  exact ⟨w, κ, w0, hw, hκ, fun i => h _ fun j => jump_const hη hp σ0 B0 j i⟩

/-! ### The exponent of the penalty test -/

theorem Phi_ge {a : ℝ} (ha : a ≤ 0) : phi (a - 1) ≤ Phi a := by
  obtain ⟨c, hc, e⟩ := exists_hasDerivAt_eq_slope Phi phi (by linarith : a - 1 < a)
    (continuous_iff_continuousAt.mpr fun x => (hasDerivAt_Phi x).continuousAt).continuousOn fun x _ => hasDerivAt_Phi x
  have h1 : phi c = Phi a - Phi (a - 1) := by rw [e]; field_simp; ring
  have h2 : phi (a - 1) ≤ phi c := by
    rw [phi_eq, phi_eq]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
    nlinarith [hc.1, hc.2]
  linarith [Phi_pos (a - 1)]

/-- The mean acceptance rate at a normal energy error with mean `t²/2` and variance `t²` is at most `e^{-t²/8}`. -/
theorem accept_le (t : ℝ≥0) :
    Acceptance.meanAcc (gaussianReal ((t : ℝ) ^ 2 / 2) (t ^ 2)) ≤ ENNReal.ofReal (exp (-(t : ℝ) ^ 2 / 8)) := by
  have i := integrable_exp_mul_gaussianReal (μ := (t : ℝ) ^ 2 / 2) (v := t ^ 2) (-(1 / 2))
  have c := mgf_gaussianReal (p := gaussianReal ((t : ℝ) ^ 2 / 2) (t ^ 2)) (X := id) (μ := (t : ℝ) ^ 2 / 2) (v := t ^ 2)
      HasLaw.id (-(1 / 2))
  rw [mgf] at c
  simp only [id] at c
  have pt : ∀ w : ℝ, min 1 (exp (-w)) ≤ exp (-(1 / 2) * w) := fun w => by
    have p := exp_pos (-(1 / 2) * w)
    have s : exp (-w) = exp (-(1 / 2) * w) * exp (-(1 / 2) * w) := by rw [← exp_add]; congr 1; ring
    rcases le_total (exp (-(1 / 2) * w)) 1 with h | h
    · refine (min_le_right _ _).trans ?_; rw [s]; exact mul_le_of_le_one_left p.le h
    · exact (min_le_left _ _).trans h
  calc _ ≤ ∫⁻ w, ENNReal.ofReal (exp (-(1 / 2) * w)) ∂gaussianReal ((t : ℝ) ^ 2 / 2) (t ^ 2) :=
        lintegral_mono fun w => ENNReal.ofReal_le_ofReal (pt w)
    _ = ENNReal.ofReal (exp (-(t : ℝ) ^ 2 / 8)) := by
        rw [← ofReal_integral_eq_lintegral_ofReal i (.of_forall fun x => (exp_pos _).le), c]
        congr 2; push_cast; ring

/-- `2 Φ(-s/2)` decays with the exponent `s²/8` of the bound for an arbitrary rule. -/
theorem exponent : (∀ s : ℝ, 0 ≤ s → 2 * Phi (-s / 2) ≤ exp (-s ^ 2 / 8)) ∧
    Tendsto (fun s : ℝ => log (2 * Phi (-s / 2)) / s ^ 2) atTop (𝓝 (-(1 / 8))) := by
  have up : ∀ s : ℝ, 0 ≤ s → 2 * Phi (-s / 2) ≤ exp (-s ^ 2 / 8) := fun s s0 => by
    have h2 := accept_le s.toNNReal
    rw [EnergyLimit.meanAcc_gaussian, Real.coe_toNNReal _ s0] at h2
    have e : gaussianReal 0 1 (Set.Iic (-s / 2)) = ENNReal.ofReal (Phi (-s / 2)) := (ofReal_cdf _ _).symm
    rwa [e, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul two_pos.le, ENNReal.ofReal_le_ofReal_iff (exp_pos _).le] at h2
  refine ⟨up, ?_⟩
  set c := log (√(2 * π))⁻¹ with hc
  have lo : Tendsto (fun s : ℝ => c * (s⁻¹) ^ 2 - (1 / 2 + s⁻¹) ^ 2 / 2) atTop (𝓝 (-(1 / 8))) := by
    have i := tendsto_inv_atTop_zero (𝕜 := ℝ)
    have := ((i.pow 2).const_mul c).sub (((i.const_add (1 / 2)).pow 2).div_const 2)
    convert this using 2; norm_num
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with s s0
    have h := Phi_ge (a := -s / 2) (by linarith)
    have p := Phi_pos (-s / 2)
    have l : log (phi (-s / 2 - 1)) ≤ log (2 * Phi (-s / 2)) := log_le_log (phi_pos _) (by linarith)
    rw [phi_eq, log_mul (by positivity) (exp_pos _).ne', log_exp, ← hc] at l
    rw [le_div_iff₀ (by positivity)]
    calc _ = c + -(-s / 2 - 1) ^ 2 / 2 := by field_simp; ring
      _ ≤ _ := l
  · filter_upwards [eventually_gt_atTop 0] with s s0
    have p := Phi_pos (-s / 2)
    have l := log_le_log (by positivity) (up s s0.le)
    rw [log_exp] at l
    rw [div_le_iff₀ (by positivity)]; linarith

end RTS.TextAdjPenalty
