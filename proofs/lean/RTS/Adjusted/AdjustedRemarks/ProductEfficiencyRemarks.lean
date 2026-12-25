import RTS.Dynamics.ProductTargets.ProductAcceptance
import RTS.Dynamics.GaussianEnergy.HmcEnergyLimit

/-!
# The efficiency on the Gaussian and two product targets (paper: running text of `sec:adjusted-energy`)

* `gauss_efficiency`: MARTS on `N(0, I_D)` with `h_⊥ = ℓ D^{-1/4}` and `K = ⌊ϑ/h_⊥ + 1/2⌋`. `D^{1/4}` times the squared jump
  of a coordinate per gradient tends to `2 (1 - cos ϑ) p ℓ/ϑ` with `p = 2 Φ(-σ/2)`, `σ² = ℓ⁴ sin²(ϑ/√2)/18`. This is the
  efficiency `E` of the paper. It is `thm:product` for `L(x) = x²/2` with `J(ϑ) = 2 (1 - cos ϑ)` and `G(ϑ) = G_RT(ϑ)`.
* `cos_pot`, `logcosh_pot`: the potentials `x²/2 + (3/2) cos x` and `2 log(2 cosh x) + x²/8` satisfy the hypotheses of
  `thm:product`.
-/

open Real MeasureTheory Measure ProbabilityTheory Filter Topology

namespace RTS.TextAdjProduct

open Sampler ScoreMoments PairLaw PairMeans CoordLimit MartsLimit SamplerRun ProductStart Fluctuation ProductLimit ProductJump
  ProductTarget GaussianStart StepFun

/-! ### The Gaussian potential -/

/-- `L(x) = x²/2`. -/
noncomputable def Lg (x : ℝ) : ℝ := x ^ 2 / 2

theorem gauss_pot : Pot Lg (fun x => -x) (fun _ => -1) (fun _ => 0) (fun _ => 0) 1 := by
  refine ⟨le_rfl, fun x => ?_, fun x => (hasDerivAt_id x).neg, fun x => hasDerivAt_const _ _, fun x => hasDerivAt_const _ _,
    fun x => by simp, fun x => by simp, fun x => by simp, fun x y => by simp, ?_⟩
  · have := ((hasDerivAt_id x).pow 2).div_const 2
    refine this.congr_deriv ?_
    simp
  · have := integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num)
    refine this.congr (.of_forall fun x => ?_)
    simp only [Lg]; congr 1; ring

theorem lz1_gauss : lz1 Lg = log (2 * π) / 2 := by
  have := integral_gaussian (1 / 2)
  have e : ∫ x : ℝ, exp (-Lg x) = √(π / (1 / 2)) := by
    rw [← this]; refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [Lg]; congr 1; ring
  rw [lz1, e, log_sqrt (by positivity)]
  congr 2; ring

/-- The product potential with its normalizing constant is `L0`, and the field of the product target is the field of the
Gaussian. -/
theorem LD_gauss (n : ℕ) : (LD Lg (lz1 Lg) : Sp n → ℝ) = L0 := by
  funext x
  rw [LD, L0, lz1_gauss, Finset.sum_add_distrib, EuclideanSpace.real_norm_sq_eq, Finset.sum_div]
  simp only [Lg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, finrank_euclideanSpace]
  ring

theorem fld_gauss (n : ℕ) : (fld (fun x => -x) : Unit → Sp n → Sp n) = field := by
  funext i x
  have : (cod (Sp n) : ℝ) = n := by simp [cod]
  rw [fld, field, this]
  ext j; simp [sv]

theorem W_gauss (ℓ ϑ : ℝ) (n : ℕ) : ProductLimit.W Lg (fun x => -x) ℓ ϑ n = MartsLimit.W ℓ ϑ n := by
  unfold ProductLimit.W MartsLimit.W
  rw [LD_gauss, fld_gauss]
  rfl

/-! ### The displacement of one coordinate -/

theorem S_gauss (η : ℝ) : LeapMap.S (fun x => -x) η = HMCLimit.verlet η := by
  funext z
  simp only [LeapMap.S, LeapMap.mid, LeapMap.nv, HMCLimit.verlet]
  refine Prod.ext ?_ ?_ <;> simp only <;> ring

/-- `|n ω(η) - n η| ≤ n η · η²/4` for the angle `ω(η) = 2 arcsin(η/2)` of one leapfrog step. -/
theorem angle_near {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1) (K : ℕ) : |K * HMCLimit.om h - K * h| ≤ K * h * h ^ 2 / 4 := by
  have pi := pi_gt_three
  obtain ⟨x, hx⟩ : ∃ x, x = h / 2 := ⟨_, rfl⟩
  have x0 : 0 < x := by rw [hx]; linarith
  have x1 : x ≤ 1 / 2 := by rw [hx]; linarith
  have a : x ≤ arcsin x := by rw [le_arcsin_iff_sin_le' ⟨by linarith, by linarith⟩]; exact sin_le x0.le
  have b : arcsin x ≤ x + x ^ 3 := by
    have y1 : x + x ^ 3 ≤ 1 := by nlinarith [pow_le_pow_left₀ x0.le x1 3]
    have y0 : 0 < x + x ^ 3 := by positivity
    rw [arcsin_le_iff_le_sin' ⟨by linarith, by linarith⟩]
    refine le_trans ?_ (sin_gt_sub_cube y0).le
    have a : x ^ 2 ≤ 1 / 4 := by nlinarith
    have b : (x + x ^ 3) ^ 3 = x ^ 3 * (1 + x ^ 2) ^ 3 := by ring
    have c : (1 + x ^ 2) ^ 3 ≤ 4 := by
      nlinarith [sq_nonneg x, pow_le_pow_left₀ (by positivity : 0 ≤ 1 + x ^ 2) (by linarith : 1 + x ^ 2 ≤ 5 / 4) 3]
    rw [b]
    nlinarith [pow_nonneg x0.le 3, mul_le_mul_of_nonneg_left c (pow_nonneg x0.le 3)]
  have e : (K : ℝ) * HMCLimit.om h - K * h = K * (2 * (arcsin x - x)) := by rw [HMCLimit.om, hx]; ring
  have K0 : (0 : ℝ) ≤ K := K.cast_nonneg
  rw [e, abs_of_nonneg (mul_nonneg K0 (by linarith))]
  calc (K : ℝ) * (2 * (arcsin x - x)) ≤ K * (2 * x ^ 3) := by gcongr; linarith
    _ = _ := by rw [hx]; ring

/-- The limit displacement of one coordinate over the angle `ϑ`. -/
noncomputable def dg (ϑ : ℝ) (z : LeapMap.Z) : ℝ := (cos ϑ - 1) * z.1 + sin ϑ * z.2

theorem dg_bound {ϑ : ℝ} (hϑ : 0 ≤ ϑ) (z : LeapMap.Z) : |dg ϑ z| ≤ (ϑ + 3) * LeapMap.w (fun x => -x) z := by
  have a1 : |cos ϑ - 1| ≤ 2 := by rw [abs_le]; constructor <;> linarith [neg_one_le_cos ϑ, cos_le_one ϑ]
  have a2 := abs_sin_le_one ϑ
  have p1 := abs_nonneg z.1
  have p2 := abs_nonneg z.2
  calc |dg ϑ z| ≤ |cos ϑ - 1| * |z.1| + |sin ϑ| * |z.2| := by
        rw [dg, ← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ 2 * |z.1| + 1 * |z.2| := by gcongr
    _ ≤ (ϑ + 3) * LeapMap.w (fun x => -x) z := by rw [LeapMap.w, abs_neg]; nlinarith

theorem dg_near {ϑ : ℝ} (hϑ : 0 ≤ ϑ) (η : Eta) (n : ℕ) (h0 : 0 < η.1) (hn : Ks ϑ η.1 n) (z : LeapMap.Z) :
    |(((LeapMap.S (fun x => -x) η.1)^[n] z).1 - z.1) - dg ϑ z| ≤ (ϑ + 3) * η.1 * LeapMap.w (fun x => -x) z := by
  have h1 := η.2.2
  have hnϑ := Ks_le hϑ h0 hn
  obtain ⟨h, hh⟩ : ∃ h, h = η.1 := ⟨_, rfl⟩
  rw [← hh] at h0 h1 hn hnϑ ⊢
  rw [S_gauss, HMCLimit.verlet_iterate h0 (by linarith)]
  obtain ⟨ω, hω⟩ : ∃ ω, ω = (n : ℝ) * HMCLimit.om h := ⟨_, rfl⟩
  rw [← hω]
  -- the angle
  have near : |(n : ℝ) * h - ϑ| ≤ h := by
    have a := Nat.floor_le (div_nonneg hϑ h0.le)
    have b := (Nat.lt_floor_add_one (ϑ / h)).le
    rw [le_div_iff₀ h0] at a
    rw [div_le_iff₀ h0] at b
    rw [abs_le]
    rcases hn with rfl | rfl
    · constructor <;> linarith
    · push_cast; constructor <;> linarith
  have dω : |ω - ϑ| ≤ (ϑ + 1) * h / 4 + h := by
    have a := angle_near h0 h1 n
    rw [← hω] at a
    have b : n * h * h ^ 2 / 4 ≤ (ϑ + 1) * h / 4 := by
      have : h ^ 2 ≤ h := by nlinarith
      have : (n : ℝ) * h * h ^ 2 ≤ (ϑ + 1) * h := by gcongr
      linarith
    calc |ω - ϑ| = |(ω - n * h) + (n * h - ϑ)| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (by linarith)
  have c0 := HMCLimit.chi_pos h0 (by linarith : h < 2)
  have c2 := HMCLimit.chi_sq h0 (by linarith : h < 2)
  have c1 : HMCLimit.chi h ≤ 1 := by nlinarith
  have c3 : 1 - HMCLimit.chi h ≤ h / 4 := by nlinarith
  have e1 : |cos ω - cos ϑ| ≤ (ϑ + 3) * h := (abs_cos_sub_cos_le _ _).trans (dω.trans (by nlinarith))
  have e2 : |HMCLimit.chi h * sin ω - sin ϑ| ≤ (ϑ + 3) * h := by
    have a : HMCLimit.chi h * sin ω - sin ϑ = (sin ω - sin ϑ) - (1 - HMCLimit.chi h) * sin ω := by ring
    rw [a]
    refine (abs_sub _ _).trans ?_
    have b : |(1 - HMCLimit.chi h) * sin ω| ≤ h / 4 := by
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - HMCLimit.chi h)]
      calc _ ≤ (1 - HMCLimit.chi h) * 1 := by gcongr; exact abs_sin_le_one _
        _ ≤ _ := by linarith
    have := (abs_sin_sub_sin_le ω ϑ).trans dω
    nlinarith
  have p1 := abs_nonneg z.1
  have p2 := abs_nonneg z.2
  have e : cos ω * z.1 + HMCLimit.chi h * sin ω * z.2 - z.1 - dg ϑ z =
      (cos ω - cos ϑ) * z.1 + (HMCLimit.chi h * sin ω - sin ϑ) * z.2 := by rw [dg]; ring
  simp only
  rw [e]
  calc _ ≤ |cos ω - cos ϑ| * |z.1| + |HMCLimit.chi h * sin ω - sin ϑ| * |z.2| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ (ϑ + 3) * h * |z.1| + (ϑ + 3) * h * |z.2| := by gcongr
    _ ≤ (ϑ + 3) * h * LeapMap.w (fun x => -x) z := by
        rw [LeapMap.w, abs_neg]
        have : 0 ≤ (ϑ + 3) * h := by positivity
        nlinarith

/-- Under the stationary law one coordinate is a pair of independent standard normal variables. -/
theorem mu_gauss : mu Lg = (gaussianReal 0 1).prod (gaussianReal 0 1) := by
  have : (volume : Measure ℝ).tilted (fun x => -Lg x) = gaussianReal 0 1 := by
    rw [gaussianReal_of_var_ne_zero _ one_ne_zero, Measure.tilted]
    congr 1; funext x
    have e : ∫ x : ℝ, exp (-Lg x) = √(2 * π) := by
      have := lz1_gauss
      rw [lz1] at this
      have p : 0 < ∫ x : ℝ, exp (-Lg x) := integral_exp_pos gauss_pot.int
      rw [← exp_log p, this, ← exp_log (by positivity : 0 < √(2 * π)), log_sqrt (by positivity)]
    rw [e, gaussianPDF, gaussianPDFReal]
    congr 1
    simp only [Lg, NNReal.coe_one, mul_one, sub_zero]
    rw [div_eq_inv_mul]; congr 2; ring
  rw [mu, this]

/-- `J(ϑ) = 2 (1 - cos ϑ)` for the Gaussian. -/
theorem jump_gauss (ϑ : ℝ) : ∫ z, dg ϑ z ^ 2 ∂mu Lg = 2 * (1 - cos ϑ) := by
  have L2 : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  have i2 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) := L2.integrable_sq
  have i1 : Integrable (fun x : ℝ => x) (gaussianReal 0 1) := L2.integrable (by norm_num)
  obtain ⟨g2, g1⟩ := gauss_two
  have I1 : Integrable (fun z : ℝ × ℝ => z.1 ^ 2) ((gaussianReal 0 1).prod (gaussianReal 0 1)) := i2.comp_fst _
  have I2 : Integrable (fun z : ℝ × ℝ => z.2 ^ 2) ((gaussianReal 0 1).prod (gaussianReal 0 1)) := i2.comp_snd _
  have I3 : Integrable (fun z : ℝ × ℝ => z.1 * z.2) ((gaussianReal 0 1).prod (gaussianReal 0 1)) := i1.mul_prod i1
  have e1 : ∫ z : ℝ × ℝ, z.1 ^ 2 ∂(gaussianReal 0 1).prod (gaussianReal 0 1) = 1 := by
    have := integral_fun_fst (μ := gaussianReal 0 1) (ν := gaussianReal 0 1) (f := fun x : ℝ => x ^ 2)
    rw [probReal_univ, one_smul, g2] at this; exact this
  have e2 : ∫ z : ℝ × ℝ, z.2 ^ 2 ∂(gaussianReal 0 1).prod (gaussianReal 0 1) = 1 := by
    have := integral_fun_snd (μ := gaussianReal 0 1) (ν := gaussianReal 0 1) (f := fun x : ℝ => x ^ 2)
    rw [probReal_univ, one_smul, g2] at this; exact this
  have e3 : ∫ z : ℝ × ℝ, z.1 * z.2 ∂(gaussianReal 0 1).prod (gaussianReal 0 1) = 0 := by
    rw [integral_prod_mul (fun x : ℝ => x) (fun x : ℝ => x), g1, mul_zero]
  have e : ∀ z : ℝ × ℝ, dg ϑ z ^ 2 =
      (cos ϑ - 1) ^ 2 * z.1 ^ 2 + sin ϑ ^ 2 * z.2 ^ 2 + 2 * (cos ϑ - 1) * sin ϑ * (z.1 * z.2) := fun z => by rw [dg]; ring
  have J12 : Integrable (fun z : ℝ × ℝ => (cos ϑ - 1) ^ 2 * z.1 ^ 2 + sin ϑ ^ 2 * z.2 ^ 2)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    (I1.const_mul _).add (I2.const_mul _)
  rw [mu_gauss, integral_congr_ae (.of_forall e), integral_add J12 (I3.const_mul _),
    integral_add (I1.const_mul _) (I2.const_mul _), integral_const_mul, integral_const_mul, integral_const_mul, e1, e2, e3]
  linear_combination sin_sq_add_cos_sq ϑ

/-! ### The efficiency -/

/-- The acceptance probability of a trajectory of MARTS on `N(0, I_D)`, `D = n + 1`. -/
noncomputable def acc (ℓ ϑ : ℝ) (n : ℕ) (z : Phase (Sp n)) : ℝ := min 1 (exp (-MartsLimit.W ℓ ϑ n z))

/-- The end point of the trajectory with `K = ⌊ϑ/h_⊥ + 1/2⌋` steps of size `h = √D h_⊥`, `h_⊥ = ℓ D^{-1/4}`. -/
noncomputable def endp (ℓ ϑ : ℝ) (n : ℕ) (z : Phase (Sp n)) : Phase (Sp n) :=
  run field (moves (DKD (ℓ * ((n : ℝ) + 1) ^ (1 / 4 : ℝ))) fun _ : Fin (Kn ℓ ϑ n) => ()) z

/-- The expected squared jump of a coordinate per gradient, averaged over the `D` coordinates. -/
noncomputable def esjd (ℓ ϑ : ℝ) (n : ℕ) : ℝ :=
  (∫ z, ‖(endp ℓ ϑ n z).1 - z.1‖ ^ 2 / ((n : ℝ) + 1) * acc ℓ ϑ n z ∂rho (L0 : Sp n → ℝ)) / Kn ℓ ϑ n

theorem acc_lim {ℓ ϑ : ℝ} (hℓ : 0 < ℓ) (hϑ : 0 < ϑ) :
    Tendsto (fun n => ∫ z, acc ℓ ϑ n z ∂rho (L0 : Sp n → ℝ)) atTop
      (𝓝 (2 * Tuning.Phi (-√(ℓ ^ 4 * (1 / 18 * sin (ϑ / √2) ^ 2)) / 2))) := by
  obtain ⟨σ, hσ⟩ : ∃ σ : NNReal, σ = (√(ℓ ^ 4 * (1 / 18 * sin (ϑ / √2) ^ 2))).toNNReal := ⟨_, rfl⟩
  have σe : (σ : ℝ) = √(ℓ ^ 4 * (1 / 18 * sin (ϑ / √2) ^ 2)) := by rw [hσ, coe_toNNReal _ (sqrt_nonneg _)]
  have A := (marts_limit hℓ hϑ (σ := σ) (by rw [σe, sq_sqrt (by positivity)])).2
  have B := (ENNReal.tendsto_toReal (by finiteness)).comp A
  rw [ENNReal.toReal_mul, σe] at B
  rw [Tuning.Phi, cdf_eq_real]
  refine B.congr fun n => ?_
  have mW : Measurable (acc ℓ ϑ n) := by
    have := W_meas gauss_pot ℓ ϑ n
    rw [W_gauss] at this
    unfold acc; fun_prop
  exact (integral_eq_lintegral_of_nonneg_ae (f := acc ℓ ϑ n) (.of_forall fun z => le_min zero_le_one (exp_pos _).le)
    mW.aestronglyMeasurable).symm

/-- **The efficiency of MARTS on the Gaussian**: `D^{1/4}` times the expected squared jump per gradient of a coordinate tends to
`2 (1 - cos ϑ) p ℓ/ϑ`, where `p = 2 Φ(-σ/2)` is the limit of the acceptance rate and `σ² = ℓ⁴ sin²(ϑ/√2)/18`. -/
theorem gauss_efficiency {ℓ ϑ : ℝ} (hℓ : 0 < ℓ) (hϑ : 0 < ϑ) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ (1 / 4 : ℝ) * esjd ℓ ϑ n) atTop
      (𝓝 (2 * (1 - cos ϑ) * (2 * Tuning.Phi (-√(ℓ ^ 4 * (1 / 18 * sin (ϑ / √2) ^ 2)) / 2)) * ℓ / ϑ)) := by
  have P := gauss_pot
  have pr := prob P
  let Pr : Measure (ℕ → LeapMap.Z) := Measure.infinitePi fun _ => mu Lg
  let Y : ℕ → (ℕ → LeapMap.Z) → LeapMap.Z := fun i ω => ω i
  have hY : ∀ i, HasLaw (Y i) (mu Lg) Pr := fun i =>
    ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval_infinitePi _ i).map_eq⟩
  have hi : iIndepFun Y Pr := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun i => measurable_pi_apply i)]
    change Pr.map id = _
    rw [Measure.map_id]
    change Measure.infinitePi (fun _ => mu Lg) = _
    congr 1; funext i; exact (hY i).map_eq.symm
  have hph := ph_law P hY hi
  simp only [LD_gauss] at hph
  have mac : ∀ n, Measurable (acc ℓ ϑ n) := fun n => by
    have := W_meas P ℓ ϑ n
    rw [W_gauss] at this
    unfold acc; fun_prop
  have ac0 : ∀ n z, 0 ≤ acc ℓ ϑ n z := fun n z => le_min zero_le_one (exp_pos _).le
  have ac1 : ∀ n z, |acc ℓ ϑ n z| ≤ 1 := fun n z => by rw [abs_of_nonneg (ac0 n z)]; exact min_le_left _ _
  have A2 := (acc_lim hℓ hϑ).congr fun n => ((hph n).integral_comp (mac n).aestronglyMeasurable).symm
  have ej : ∀ n (z : Phase (Sp n)), jp (fun x => -x) (ℓ * ((n : ℝ) + 1) ^ (1 / 4 : ℝ)) (Kn ℓ ϑ n) z =
      ‖(endp ℓ ϑ n z).1 - z.1‖ ^ 2 / ((n : ℝ) + 1) := fun n z => by rw [jp, fld_gauss]; rfl
  have mj : ∀ n, Measurable (jp (fun x => -x) (ℓ * ((n : ℝ) + 1) ^ (1 / 4 : ℝ)) (Kn ℓ ϑ n) : Phase (Sp n) → ℝ) :=
    fun n => jp_meas P _ _ n
  have mdg : Measurable (dg ϑ) := by unfold dg; fun_prop
  have Q := prod_lim (Pr := Pr)
    (Y := fun n ω => jp (fun x => -x) (ℓ * ((n : ℝ) + 1) ^ (1 / 4 : ℝ)) (Kn ℓ ϑ n) (ph (X Y n ω)))
    (a := fun n ω => acc ℓ ϑ n (ph (X Y n ω))) (B := (ϑ + 1) ^ 2)
    (fun n => (mj n).comp_aemeasurable (hph n).aemeasurable) (fun n => (mac n).comp_aemeasurable (hph n).aemeasurable)
    ((jp_bound hℓ hϑ).mono fun n h ω => h _) (fun n ω => ac1 n _)
    (jump_measure hY hi P hϑ (by positivity : 0 ≤ ϑ + 3) mdg (dg_bound hϑ.le) (dg_near hϑ.le) hℓ) A2
  have Q2 := Q.congr fun n => ((hph n).integral_comp
    (f := fun z => jp (fun x => -x) (ℓ * ((n : ℝ) + 1) ^ (1 / 4 : ℝ)) (Kn ℓ ϑ n) z * acc ℓ ϑ n z)
    ((mj n).mul (mac n)).aestronglyMeasurable)
  have fin := Q2.div (Kn_lim hℓ hϑ) (by positivity)
  rw [jump_gauss, div_div_eq_mul_div] at fin
  refine fin.congr fun n => ?_
  have D0 : (0 : ℝ) < ((n : ℝ) + 1) ^ (1 / 4 : ℝ) := by positivity
  simp only [esjd, Pi.div_apply, ej]
  rw [div_div_eq_mul_div, mul_comm (∫ z, _ ∂_), mul_div_assoc]

/-! ### Two potentials that satisfy the hypotheses of the product theorem -/

/-- `L(x) = x²/2 + (3/2) cos x`. -/
noncomputable def Lc (x : ℝ) : ℝ := x ^ 2 / 2 + 3 / 2 * cos x

theorem cos_pot : Pot Lc (fun x => -x + 3 / 2 * sin x) (fun x => -1 + 3 / 2 * cos x) (fun x => -(3 / 2 * sin x))
    (fun x => -(3 / 2 * cos x)) (5 / 2) := by
  have bs := fun x => abs_le.mp (abs_sin_le_one x)
  have bc := fun x => abs_le.mp (abs_cos_le_one x)
  refine ⟨by norm_num, fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun x y => ?_,
      ?_⟩
  · refine ((((hasDerivAt_id x).pow 2).div_const 2).add ((hasDerivAt_cos x).const_mul (3 / 2))).congr_deriv ?_
    simp; ring
  · exact (hasDerivAt_id x).neg.add ((hasDerivAt_sin x).const_mul (3 / 2))
  · refine (((hasDerivAt_cos x).const_mul (3 / 2)).const_add (-1)).congr_deriv ?_
    ring
  · exact ((hasDerivAt_sin x).const_mul (3 / 2)).neg
  · rw [abs_le]; constructor <;> linarith [(bc x).1, (bc x).2]
  · rw [abs_le]; constructor <;> linarith [(bs x).1, (bs x).2]
  · rw [abs_le]; constructor <;> linarith [(bc x).1, (bc x).2]
  · rw [show -(3 / 2 * cos x) - -(3 / 2 * cos y) = -(3 / 2) * (cos x - cos y) by ring, abs_mul]
    have := abs_cos_sub_cos_le x y
    rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    nlinarith [abs_nonneg (x - y)]
  · have i := (integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).const_mul (exp (3 / 2))
    refine i.mono' (by unfold Lc; fun_prop) (.of_forall fun x => ?_)
    rw [norm_eq_abs, abs_exp, ← exp_add, exp_le_exp, Lc]
    linarith [(bc x).1]

theorem hasDerivAt_tanh (x : ℝ) : HasDerivAt tanh (1 - tanh x ^ 2) x := by
  have c0 := (cosh_pos x).ne'
  have := (hasDerivAt_sinh x).div (hasDerivAt_cosh x) c0
  have e : (fun y => sinh y / cosh y) = tanh := by funext y; exact (tanh_eq_sinh_div_cosh y).symm
  rw [show (sinh / cosh : ℝ → ℝ) = fun y => sinh y / cosh y from rfl, e] at this
  refine this.congr_deriv ?_
  rw [tanh_eq_sinh_div_cosh]; field_simp

/-- `L(x) = 2 log(2 cosh x) + x²/8`. -/
noncomputable def Lh (x : ℝ) : ℝ := 2 * log (2 * cosh x) + x ^ 2 / 8

theorem logcosh_pot : Pot Lh (fun x => -(2 * tanh x) - x / 4) (fun x => -(2 * (1 - tanh x ^ 2)) - 1 / 4)
    (fun x => 4 * tanh x * (1 - tanh x ^ 2)) (fun x => 4 * (1 - tanh x ^ 2) * (1 - 3 * tanh x ^ 2)) 80 := by
  have t1 : ∀ x, tanh x ^ 2 ≤ 1 := fun x => by
    rw [tanh_eq_sinh_div_cosh, div_pow, div_le_one (by have := cosh_pos x; positivity)]
    linarith [cosh_sq x]
  have t2 : ∀ x, |tanh x| ≤ 1 := fun x => (sq_le_one_iff_abs_le_one _).mp (t1 x)
  have d3 : ∀ x, HasDerivAt (fun x => 4 * tanh x * (1 - tanh x ^ 2)) (4 * (1 - tanh x ^ 2) * (1 - 3 * tanh x ^ 2)) x := fun x =>
      by
    have h := hasDerivAt_tanh x
    refine ((h.const_mul 4).mul ((h.pow 2).const_sub 1)).congr_deriv ?_
    simp; ring
  have d4 : ∀ x, HasDerivAt (fun x => 4 * (1 - tanh x ^ 2) * (1 - 3 * tanh x ^ 2))
      ((1 - tanh x ^ 2) * (tanh x * (48 * tanh x ^ 2 - 32))) x := fun x => by
    have h := hasDerivAt_tanh x
    refine ((((h.pow 2).const_sub 1).const_mul 4).mul (((h.pow 2).const_mul 3).const_sub 1)).congr_deriv ?_
    simp; ring
  refine ⟨by norm_num, fun x => ?_, fun x => ?_, fun x => ?_, d3, fun x => ?_, fun x => ?_, fun x => ?_, fun x y => ?_, ?_⟩
  · have c0 := cosh_pos x
    refine ((((hasDerivAt_cosh x).const_mul 2).log (by positivity)).const_mul 2 |>.add
      (((hasDerivAt_id x).pow 2).div_const 8)).congr_deriv ?_
    rw [tanh_eq_sinh_div_cosh]; simp; field_simp; ring
  · refine (((hasDerivAt_tanh x).const_mul 2).neg.sub ((hasDerivAt_id x).div_const 4)).congr_deriv ?_
    ring
  · refine ((((hasDerivAt_tanh x).pow 2).const_sub 1).const_mul 2).neg.sub_const (1 / 4) |>.congr_deriv ?_
    simp; ring
  · have := t1 x; have := sq_nonneg (tanh x)
    rw [abs_le]; constructor <;> linarith
  · have := t1 x; have := sq_nonneg (tanh x)
    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - tanh x ^ 2), abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    nlinarith [t2 x, abs_nonneg (tanh x)]
  · have := t1 x; have := sq_nonneg (tanh x)
    rw [abs_le]; constructor <;> nlinarith
  · refine lip_of_deriv d4 (fun x => ?_) x y
    have a := t1 x; have b := sq_nonneg (tanh x)
    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - tanh x ^ 2)]
    have c : |48 * tanh x ^ 2 - 32| ≤ 32 := by rw [abs_le]; constructor <;> linarith
    have e : |tanh x| * |48 * tanh x ^ 2 - 32| ≤ 1 * 32 := mul_le_mul (t2 x) c (abs_nonneg _) zero_le_one
    have p := mul_nonneg (abs_nonneg (tanh x)) (abs_nonneg (48 * tanh x ^ 2 - 32))
    nlinarith
  · have i := integrable_exp_neg_mul_sq (b := 1 / 8) (by norm_num)
    refine i.mono' ?_ (.of_forall fun x => ?_)
    · have : ∀ x : ℝ, 2 * cosh x ≠ 0 := fun x => by have := cosh_pos x; positivity
      have cl : Continuous fun x : ℝ => log (2 * cosh x) := (continuous_const.mul continuous_cosh).log this
      unfold Lh
      exact (Continuous.aestronglyMeasurable (by fun_prop))
    · have := log_nonneg (by linarith [one_le_cosh x] : 1 ≤ 2 * cosh x)
      rw [norm_eq_abs, abs_exp, exp_le_exp, Lh]
      linarith

end RTS.TextAdjProduct
