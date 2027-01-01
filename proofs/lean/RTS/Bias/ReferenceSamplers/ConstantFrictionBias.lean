import RTS.Bias.ReferenceSamplers.ConstantFrictionMoments
import RTS.Dynamics.PolarGaussian.GaussianNormMoments
import RTS.Dynamics.PolarGaussian.ShiftedGaussianNoise

/-!
# Bias of SGHMC with a constant friction under a noise level that varies in space (paper: `res:const-friction`)

The target is `N(0, I_D)` and the noise variance is `v T(x₁)` with a profile `T` that is bounded and agrees with
`exp(β x₁ - β²/2)` up to order `β⁴`. The total friction is `Γ = k γₙ`, where `γₙ = v h / 2` is the noise friction.
`const_friction` gives the third and fourth cumulants of every stationary law of the chain of `eq:sghmc` with
explicit orders in `β` and `h`. `clipped` shows that the clipped log-linear profile satisfies the hypotheses, and
`unclipped` that every stationary law has an infinite variance if the noise level grows exponentially along `x₁`.
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology Asymptotics
open scoped RealInnerProductSpace ENNReal

namespace RTS.ConstFriction

open ConstFrictionChain ConstFrictionMoments

/-- The hypotheses on the noise profile. -/
structure Profile (T : ℝ → ℝ → ℝ) (M A : ℝ) (n : ℕ) : Prop where
  one : 1 ≤ M
  cont : ∀ β, 0 < β → β ≤ 1 → Continuous (T β)
  nonneg : ∀ β, 0 < β → β ≤ 1 → ∀ y, 0 ≤ T β y
  le : ∀ β, 0 < β → β ≤ 1 → ∀ y, T β y ≤ M
  near : ∀ β, 0 < β → β ≤ 1 → ∀ y, |T β y - T3 β y| ≤ A * β ^ 4 * (1 + |y|) ^ n
  mean : ∀ β, 0 < β → β ≤ 1 → ∫ y, T β y ∂gaussianReal 0 1 = 1

section project

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The law of a step from `z`: one Gaussian in the momentum. -/
theorem chain_law {h Γ Q₀ s : ℝ} {σ : E → ℝ} (hσ : Measurable σ) (z : Fin 2 → E)
    (hs : s ^ 2 = (h * σ (det h Γ z 0)) ^ 2 + √Q₀ ^ 2) :
    (Measure.pi fun _ : Fin 2 => stdGaussian E).map (chain h Γ Q₀ σ z) =
      (stdGaussian E).map fun ζ => ![det h Γ z 0, det h Γ z 1 + s • ζ] := by
  have m1 : Measurable (chain h Γ Q₀ σ z) := (chain_meas (h := h) (Γ := Γ) (Q₀ := Q₀) hσ).comp measurable_prodMk_left
  have m2 : Measurable fun ζ : E => (![det h Γ z 0, det h Γ z 1 + s • ζ] : Fin 2 → E) := by
    refine measurable_pi_iff.mpr fun i => ?_
    fin_cases i
    · exact measurable_const
    · change Measurable fun ζ : E => det h Γ z 1 + s • ζ; fun_prop
  refine Measure.ext_of_lintegral _ fun f mf => ?_
  rw [lintegral_map mf m1, lintegral_map mf m2, lint_chain z hs mf]

variable {a : E} (ha : ‖a‖ = 1)

include ha in
/-- A stationary law gives the identity of `Cfg` for every monomial. -/
theorem stat_mono {h Γ Q₀ θ B : ℝ} (hθ : 0 < θ) {σ : E → ℝ} (hσ : Continuous σ) (τ : ℝ → ℝ) (Q0 : 0 ≤ Q₀)
    (hτ : ∀ x, (h * σ x) ^ 2 + Q₀ = τ ⟪a, x⟫) {μ : Measure (Fin 2 → E)} [IsProbabilityMeasure μ]
    (st : next h Γ Q₀ σ μ = μ) (bd : ∫⁻ z, ENNReal.ofReal (exp (θ * (‖z 0‖ ^ 2 + ‖z 1‖ ^ 2))) ∂μ ≤ ENNReal.ofReal B)
    (i j : ℕ) : Integrable (fun z => ⟪a, z 0⟫ ^ i * ⟪a, z 1⟫ ^ j) μ ∧
      ∫ z, ⟪a, z 0 + h • z 1⟫ ^ i * mom j (⟪a, z 1⟫ - h * (Γ * ⟪a, z 1⟫ + ⟪a, z 0 + h • z 1⟫)) (τ ⟪a, z 0 + h • z 1⟫) ∂μ =
        ∫ z, ⟪a, z 0⟫ ^ i * ⟪a, z 1⟫ ^ j ∂μ := by
  have nle : ∀ x : E, ⟪a, x⟫ ^ 2 ≤ ‖x‖ ^ 2 := fun x => by
    rw [← sq_abs]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    simpa [ha] using abs_real_inner_le_norm a x
  have mp : Measurable fun z : Fin 2 → E => (⟪a, z 0⟫, ⟪a, z 1⟫) := by fun_prop
  have pν : IsProbabilityMeasure (μ.map fun z : Fin 2 → E => (⟪a, z 0⟫, ⟪a, z 1⟫)) :=
    (Measure.isProbabilityMeasure_map_iff mp.aemeasurable).mpr inferInstance
  obtain ⟨K, _, H⟩ := gr_int hθ B (i + j)
  have g := (H _ pν (by
    rw [lintegral_map (by fun_prop) mp]
    refine (lintegral_mono fun z => ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)).trans bd
    exact mul_le_mul_of_nonneg_left (add_le_add (nle _) (nle _)) hθ.le)).1
  have i0 : Integrable (fun z : Fin 2 → E => ⟪a, z 0⟫ ^ i * ⟪a, z 1⟫ ^ j) μ := by
    have := (g.mono' (f := fun p : ℝ × ℝ => p.1 ^ i * p.2 ^ j) (by fun_prop) (.of_forall fun p => mono_gr i j p))
    exact this.comp_measurable mp
  refine ⟨i0, ?_⟩
  have mF := chain_meas (E := E) (h := h) (Γ := Γ) (Q₀ := Q₀) hσ.measurable
  have mm : AEStronglyMeasurable (fun z : Fin 2 → E => ⟪a, z 0⟫ ^ i * ⟪a, z 1⟫ ^ j) (next h Γ Q₀ σ μ) := by
    rw [st]; exact i0.aestronglyMeasurable
  have i1 : Integrable (fun z : (Fin 2 → E) × (Fin 2 → E) => ⟪a, chain h Γ Q₀ σ z.1 z.2 0⟫ ^ i *
      ⟪a, chain h Γ Q₀ σ z.1 z.2 1⟫ ^ j) (μ.prod (Measure.pi fun _ : Fin 2 => stdGaussian E)) := by
    have : Integrable (fun z : Fin 2 → E => ⟪a, z 0⟫ ^ i * ⟪a, z 1⟫ ^ j) (next h Γ Q₀ σ μ) := by rw [st]; exact i0
    exact (integrable_map_measure mm mF.aemeasurable).mp this
  symm
  calc ∫ z, ⟪a, z 0⟫ ^ i * ⟪a, z 1⟫ ^ j ∂μ = ∫ z, ⟪a, z 0⟫ ^ i * ⟪a, z 1⟫ ^ j ∂next h Γ Q₀ σ μ := by rw [st]
    _ = ∫ z, ∫ w, ⟪a, chain h Γ Q₀ σ z w 0⟫ ^ i * ⟪a, chain h Γ Q₀ σ z w 1⟫ ^ j
          ∂(Measure.pi fun _ : Fin 2 => stdGaussian E) ∂μ :=
        (integral_map mF.aemeasurable mm).trans (integral_prod _ i1)
    _ = _ := by
        refine integral_congr_ae (.of_forall fun z => ?_)
        obtain ⟨s2, hs2⟩ : ∃ s2, s2 = (h * σ (det h Γ z 0)) ^ 2 + √Q₀ ^ 2 := ⟨_, rfl⟩
        have s20 : 0 ≤ s2 := by rw [hs2]; positivity
        have hs : √s2 ^ 2 = (h * σ (det h Γ z 0)) ^ 2 + √Q₀ ^ 2 := by rw [sq_sqrt s20, hs2]
        have m1 : Measurable (chain h Γ Q₀ σ z) := mF.comp measurable_prodMk_left
        have m2 : Measurable fun ζ : E => (![det h Γ z 0, det h Γ z 1 + √s2 • ζ] : Fin 2 → E) := by
          refine measurable_pi_iff.mpr fun i => ?_
          fin_cases i
          · exact measurable_const
          · change Measurable fun ζ : E => det h Γ z 1 + √s2 • ζ; fun_prop
        have mf : Measurable fun z : Fin 2 → E => ⟪a, z 0⟫ ^ i * ⟪a, z 1⟫ ^ j := by fun_prop
        have e := congrArg (fun m : Measure (Fin 2 → E) => ∫ z, ⟪a, z 0⟫ ^ i * ⟪a, z 1⟫ ^ j ∂m)
          (chain_law hσ.measurable z hs)
        rw [integral_map m1.aemeasurable mf.aestronglyMeasurable, integral_map m2.aemeasurable mf.aestronglyMeasurable] at e
        change ∫ w, ⟪a, chain h Γ Q₀ σ z w 0⟫ ^ i * ⟪a, chain h Γ Q₀ σ z w 1⟫ ^ j ∂(Measure.pi fun _ : Fin 2 => stdGaussian E) = _
        rw [e]
        have e2 : ∀ ζ : E, ⟪a, (![det h Γ z 0, det h Γ z 1 + √s2 • ζ] : Fin 2 → E) 0⟫ ^ i *
            ⟪a, (![det h Γ z 0, det h Γ z 1 + √s2 • ζ] : Fin 2 → E) 1⟫ ^ j =
            ⟪a, det h Γ z 0⟫ ^ i * (⟪a, det h Γ z 1⟫ + √s2 * ⟪ζ, a⟫) ^ j := fun ζ => by
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, inner_add_right, inner_smul_right, real_inner_comm a ζ]
        simp only [e2]
        rw [integral_const_mul, gauss_mom ha, hs, sq_sqrt Q0, hτ]
        congr 2
        simp only [det, Matrix.cons_val_zero, Matrix.cons_val_one, inner_add_right, inner_sub_right, inner_smul_right]
        ring

end project

/-- The Hermite polynomials of the statement. -/
def He3 (x : ℝ) : ℝ := x ^ 3 - 3 * x
def He4 (x : ℝ) : ℝ := x ^ 4 - 6 * x ^ 2 + 3

/-- The coefficient `c₄(γ)` of the paper is the coefficient for a noise friction equal to the friction. -/
theorem ku_one (Γ : ℝ) : ku Γ 1 = 3 * (18 * Γ ^ 4 + 15 * Γ ^ 2 + 1) / ((2 * Γ ^ 2 + 1) * (3 * Γ ^ 2 + 4)) := by
  unfold ku sk; field_simp; ring

/-- `c₄ ≥ 3/4`, with strict inequality at every positive friction. -/
theorem ku_lower {Γ : ℝ} (hΓ : 0 < Γ) : 3 / 4 < ku Γ 1 := by
  rw [ku_one, div_lt_div_iff₀ (by norm_num) (by positivity)]
  nlinarith [sq_nonneg (Γ ^ 2), pow_pos hΓ 2, pow_pos hΓ 4]

/-- `c₄` increases with the friction. -/
theorem ku_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : ku a 1 < ku b 1 := by
  rw [ku_one, ku_one, div_lt_div_iff₀ (by positivity) (by positivity)]
  have h2 : a ^ 2 < b ^ 2 := by gcongr
  have a2 := sq_nonneg a
  obtain ⟨p, hp⟩ : ∃ p, p = a ^ 2 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = b ^ 2 := ⟨_, rfl⟩
  rw [show a ^ 4 = p ^ 2 by rw [hp]; ring, show b ^ 4 = q ^ 2 by rw [hq]; ring, ← hp, ← hq]
  rw [← hp, ← hq] at h2
  rw [← hp] at a2
  have : 0 < (q - p) * (108 * p * q + 66 * (p + q) + 49) := by
    have : 0 < q := by linarith
    have : 0 < q - p := by linarith
    positivity
  linarith

/-- The limits of `c₄` at small and at large friction. -/
theorem ku_limits : Tendsto (fun Γ => ku Γ 1) (𝓝 0) (𝓝 (3 / 4)) ∧ Tendsto (fun Γ => ku Γ 1) atTop (𝓝 9) := by
  constructor
  · have c : Continuous fun Γ : ℝ => 3 * (18 * Γ ^ 4 + 15 * Γ ^ 2 + 1) / ((2 * Γ ^ 2 + 1) * (3 * Γ ^ 2 + 4)) := by
      fun_prop (disch := intro x; positivity)
    have l := c.tendsto 0
    simp only [← ku_one] at l
    rwa [show ku 0 1 = 3 / 4 by rw [ku_one]; norm_num] at l
  · have i2 : Tendsto (fun Γ : ℝ => (Γ ^ 2)⁻¹) atTop (𝓝 0) := (tendsto_pow_atTop two_ne_zero).inv_tendsto_atTop
    have l : Tendsto (fun Γ : ℝ => 3 * (18 + 15 * (Γ ^ 2)⁻¹ + (Γ ^ 2)⁻¹ ^ 2) / ((2 + (Γ ^ 2)⁻¹) * (3 + 4 * (Γ ^ 2)⁻¹))) atTop
        (𝓝 (3 * (18 + 15 * 0 + 0 ^ 2) / ((2 + 0) * (3 + 4 * 0)))) :=
      Tendsto.div ((((i2.const_mul 15).const_add 18).add (i2.pow 2)).const_mul 3)
        ((i2.const_add 2).mul ((i2.const_mul 4).const_add 3)) (by norm_num)
    rw [show (3 * (18 + 15 * 0 + 0 ^ 2) / ((2 + 0) * (3 + 4 * 0)) : ℝ) = 9 by norm_num] at l
    refine l.congr' ((eventually_gt_atTop 0).mono fun Γ hΓ => ?_)
    change _ = ku Γ 1
    rw [ku_one]; field_simp

/-- **`res:const-friction`(i), (ii).** The chain of `eq:sghmc` on `N(0, I_D)` with the noise variance `v T(⟪a, x⟫)`,
the total friction `Γ = k γₙ` for `γₙ = v h / 2`, and the added noise `Q₀ = 2 (Γ - γₙ) h`. For small `h` a stationary law
exists, and under every stationary law the third and fourth Hermite moments of the coordinate along `a` have the stated
values, with errors of order `β³ / k + h` and `β⁴ / k + h`. The cubic term of the third one is explicit in the second
bound. The case `k = 1` is variant (V1). -/
theorem const_friction {T : ℝ → ℝ → ℝ} {M A : ℝ} {n : ℕ} (P : Profile T M A n) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {Γ : ℝ} (hΓ : 0 < Γ) :
    ∃ C h₀ : ℝ, 0 < C ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧ ∀ β k h v : ℝ, 0 < β → β ≤ 1 → 1 ≤ k → 0 < h → h ≤ h₀ → k * (v * h / 2) = Γ →
      ∀ a : E, ‖a‖ = 1 →
      (∃ μ : Measure (Fin 2 → E), IsProbabilityMeasure μ ∧
        next h Γ (2 * (Γ - v * h / 2) * h) (fun x => √(v * T β ⟪a, x⟫)) μ = μ) ∧
      ∀ μ : Measure (Fin 2 → E), IsProbabilityMeasure μ →
        next h Γ (2 * (Γ - v * h / 2) * h) (fun x => √(v * T β ⟪a, x⟫)) μ = μ →
        Integrable (fun z => He3 ⟪a, z 0⟫) μ ∧ Integrable (fun z => He4 ⟪a, z 0⟫) μ ∧
        |∫ z, He3 ⟪a, z 0⟫ ∂μ - 1 / k * (4 * Γ ^ 2 / (2 * Γ ^ 2 + 1) * β)| ≤ C * (β ^ 3 / k + h) ∧
        |∫ z, He3 ⟪a, z 0⟫ ∂μ - (1 / k * (4 * Γ ^ 2 / (2 * Γ ^ 2 + 1) * β) +
          1 / k ^ 2 * (8 * Γ ^ 4 / (2 * Γ ^ 2 + 1) ^ 2 * β ^ 3))| ≤ C * (β ^ 4 / k + h) ∧
        |∫ z, He4 ⟪a, z 0⟫ ∂μ - ku Γ (1 / k) * β ^ 2| ≤ C * (β ^ 4 / k + h) := by
  have hM := P.one
  obtain ⟨θ, B, h₀, θ0, B0, h00, h01, S⟩ := stationary E hΓ (zero_lt_one.trans_le hM)
  have θ3 : 0 < θ / 3 := by positivity
  obtain ⟨C1, c1⟩ := isBigO_top.mp (skew (Γ := Γ) (θ := θ / 3) (B := B) (M := M) (A := A) (n := n) hΓ hM θ3)
  obtain ⟨C2, c2⟩ := isBigO_top.mp (kurt (Γ := Γ) (θ := θ / 3) (B := B) (M := M) (A := A) (n := n) hΓ hM θ3)
  obtain ⟨C3, c3⟩ := isBigO_top.mp (skew_four (Γ := Γ) (θ := θ / 3) (B := B) (M := M) (A := A) (n := n) hΓ hM θ3)
  refine ⟨max (max C1 C2) (max C3 1), h₀, by positivity, h00, h01, fun β k h v β0 β1 k1 h0 hh hk a ha => ?_⟩
  have k0 : 0 < k := by linarith
  have h1 : h ≤ 1 := hh.trans h01
  have v0 : 0 < v := by
    by_contra hv
    have : k * (v * h / 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos k0.le (by nlinarith [not_lt.mp hv])
    linarith
  have cT := P.cont β β0 β1
  have cσ : Continuous fun x : E => √(v * T β ⟪a, x⟫) := by fun_prop
  have vk : v * h / 2 = 1 / k * Γ := by rw [← hk]; field_simp
  have g1 : v * h / 2 ≤ Γ := by
    rw [vk]; exact mul_le_of_le_one_left hΓ.le ((div_le_one k0).mpr k1)
  have Q0 : 0 ≤ 2 * (Γ - v * h / 2) * h := by have := sub_nonneg.mpr g1; positivity
  have κ0 : 0 ≤ 1 / k := by positivity
  have κ1 : 1 / k ≤ 1 := (div_le_one k0).mpr k1
  have var : ∀ x : E, (h * √(v * T β ⟪a, x⟫)) ^ 2 + 2 * (Γ - v * h / 2) * h = h * (2 * Γ * (1 + 1 / k * (T β ⟪a, x⟫ - 1))) :=
    fun x => by
      rw [mul_pow, sq_sqrt (mul_nonneg v0.le (P.nonneg β β0 β1 _))]
      linear_combination (2 * h * T β ⟪a, x⟫ - 2 * h) * vk
  have adm : Adm h Γ M (2 * (Γ - v * h / 2) * h) fun x : E => √(v * T β ⟪a, x⟫) := by
    refine ⟨cσ, Q0, fun x => ?_⟩
    rw [var]
    have e1 : 1 / k * (T β ⟪a, x⟫ - 1) ≤ M - 1 := by
      calc _ ≤ 1 / k * (M - 1) := mul_le_mul_of_nonneg_left (by linarith [P.le β β0 β1 ⟪a, x⟫]) κ0
        _ ≤ _ := mul_le_of_le_one_left (by linarith) κ1
    have e2 : 0 ≤ 2 * Γ * h := by positivity
    nlinarith [mul_le_mul_of_nonneg_left e1 e2]
  obtain ⟨ex, un⟩ := S h h0 hh _ _ adm
  refine ⟨ex, fun μ hμ st => ?_⟩
  have bd := un μ hμ st
  have mp : Measurable fun z : Fin 2 → E => (⟪a, z 0 + h • z 1⟫, ⟪a, z 1⟫) := by fun_prop
  have sm := fun i j => stat_mono ha θ0 cσ (fun y => h * (2 * Γ * (1 + 1 / k * (T β y - 1)))) Q0 var st bd i j
  let c : Cfg Γ (θ / 3) B M A n :=
    { β := β, h := h, κ := 1 / k, T := T β, ν := μ.map fun z : Fin 2 → E => (⟪a, z 0 + h • z 1⟫, ⟪a, z 1⟫)
      β0 := β0, β1 := β1, h0 := h0, h1 := h1, κ0 := κ0, κ1 := κ1
      prob := (Measure.isProbabilityMeasure_map_iff mp.aemeasurable).mpr inferInstance
      mT := cT.measurable, T0 := P.nonneg β β0 β1, T1 := P.le β β0 β1, near := P.near β β0 β1
      bound := by
        rw [lintegral_map (by fun_prop) mp]
        refine (lintegral_mono fun z => ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)).trans bd
        have nle : ∀ x : E, ⟪a, x⟫ ^ 2 ≤ ‖x‖ ^ 2 := fun x => by
          rw [← sq_abs]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
          simpa [ha] using abs_real_inner_le_norm a x
        have n1 : ‖z 0 + h • z 1‖ ^ 2 ≤ 2 * ‖z 0‖ ^ 2 + 2 * ‖z 1‖ ^ 2 := by
          have : ‖z 0 + h • z 1‖ ≤ ‖z 0‖ + ‖z 1‖ := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_smul, Real.norm_of_nonneg h0.le]
            have := mul_le_of_le_one_left (norm_nonneg (z 1)) h1
            linarith
          have := pow_le_pow_left₀ (norm_nonneg _) this 2
          nlinarith [sq_nonneg (‖z 0‖ - ‖z 1‖)]
        have n2 := nle (z 0 + h • z 1)
        have n3 := nle (z 1)
        have : ⟪a, z 0 + h • z 1⟫ ^ 2 + ⟪a, z 1⟫ ^ 2 ≤ 3 * (‖z 0‖ ^ 2 + ‖z 1‖ ^ 2) := by
          nlinarith [sq_nonneg ‖z 0‖]
        have := mul_le_mul_of_nonneg_left this θ3.le
        linarith
      stat := fun i j => by
        have mT := cT.measurable
        have mm : ∀ j, Measurable fun z : ℝ × ℝ => mom j (z.2 - h * (Γ * z.2 + z.1)) (h * (2 * Γ * (1 +
            1 / k * (T β z.1 - 1)))) :=
          fun j => by
            induction j using Nat.twoStepInduction with
            | zero => simp only [mom]; fun_prop
            | one => simp only [mom]; fun_prop
            | more j ih0 ih1 => simp only [mom]; fun_prop
        have mL : Measurable fun z : ℝ × ℝ => z.1 ^ i * mom j (z.2 - h * (Γ * z.2 + z.1)) (h * (2 * Γ * (1 +
            1 / k * (T β z.1 - 1)))) :=
          (by fun_prop : Measurable fun z : ℝ × ℝ => z.1 ^ i).mul (mm j)
        have mR : Measurable fun z : ℝ × ℝ => (z.1 - h * z.2) ^ i * z.2 ^ j := by fun_prop
        rw [integral_map mp.aemeasurable mL.aestronglyMeasurable, integral_map mp.aemeasurable mR.aestronglyMeasurable]
        refine (sm i j).2.trans (integral_congr_ae (.of_forall fun z => ?_))
        simp only [inner_add_right, inner_smul_right, add_sub_cancel_right] }
  have ee : ∀ i, e i 0 c = ∫ z, ⟪a, z 0⟫ ^ i ∂μ := fun i => by
    have := (sm i 0).2
    simp only [mom, pow_zero, mul_one] at this
    rw [← this]
    simp only [e, pow_zero, mul_one]
    exact integral_map mp.aemeasurable (by fun_prop)
  have ii : ∀ i, Integrable (fun z => ⟪a, z 0⟫ ^ i) μ := fun i => by simpa using (sm i 0).1
  have i3 : Integrable (fun z => He3 ⟪a, z 0⟫) μ := by
    have := (ii 3).sub ((ii 1).const_mul 3)
    exact this.congr (.of_forall fun z => by simp [He3])
  have i4 : Integrable (fun z => He4 ⟪a, z 0⟫) μ := by
    have := ((ii 4).sub ((ii 2).const_mul 6)).add (integrable_const (3 : ℝ))
    exact this.congr (.of_forall fun z => by simp [He4])
  have v3 : ∫ z, He3 ⟪a, z 0⟫ ∂μ = e 3 0 c - 3 * e 1 0 c := by
    rw [ee, ee, ← integral_const_mul, ← integral_sub (ii 3) ((ii 1).const_mul 3)]
    exact integral_congr_ae (.of_forall fun z => by simp [He3])
  have v4 : ∫ z, He4 ⟪a, z 0⟫ ∂μ = e 4 0 c - 6 * e 2 0 c + 3 := by
    have c3 : ∫ _z : Fin 2 → E, (3 : ℝ) ∂μ = 3 := by simp
    have s1 := integral_add (f := fun z : Fin 2 → E => ⟪a, z 0⟫ ^ 4 - 6 * ⟪a, z 0⟫ ^ 2) (g := fun _ => (3 : ℝ))
      ((ii 4).sub ((ii 2).const_mul 6)) (integrable_const _)
    rw [c3, integral_sub (ii 4) ((ii 2).const_mul 6), integral_const_mul, ← ee, ← ee] at s1
    exact s1
  refine ⟨i3, i4, ?_, ?_, ?_⟩
  · have := c1 c
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Dk_pos 3 c).le] at this
    rw [v3]
    have e1 : Dk 3 c = β ^ 3 / k + h := by change 1 / k * β ^ 3 + h = _; ring
    have e2 : c.κ * (sk Γ * c.β) = 1 / k * (4 * Γ ^ 2 / (2 * Γ ^ 2 + 1) * β) := rfl
    rw [e1, e2] at this
    refine this.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) (by positivity))
  · have := c3 c
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Dk_pos 4 c).le] at this
    rw [v3]
    have e1 : Dk 4 c = β ^ 4 / k + h := by change 1 / k * β ^ 4 + h = _; ring
    have e2 : c.κ * (sk Γ * c.β) + c.κ ^ 2 * (sk Γ ^ 2 * c.β ^ 3 / 2) = 1 / k * (4 * Γ ^ 2 / (2 * Γ ^ 2 + 1) * β) +
        1 / k ^ 2 * (8 * Γ ^ 4 / (2 * Γ ^ 2 + 1) ^ 2 * β ^ 3) := by
      change 1 / k * (4 * Γ ^ 2 / (2 * Γ ^ 2 + 1) * β) + (1 / k) ^ 2 * ((4 * Γ ^ 2 / (2 * Γ ^ 2 + 1)) ^ 2 * β ^ 3 / 2) = _
      rw [div_pow, div_pow]; ring
    rw [e1, e2] at this
    refine this.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (by positivity))
  · have := c2 c
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Dk_pos 4 c).le] at this
    rw [v4]
    have e1 : Dk 4 c = β ^ 4 / k + h := by change 1 / k * β ^ 4 + h = _; ring
    have e2 : ku Γ c.κ * c.β ^ 2 = ku Γ (1 / k) * β ^ 2 := rfl
    rw [e1, e2] at this
    refine this.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) (by positivity))

/-- **`res:const-friction`(ii), the budget.** At small `β` and `h` a third Hermite moment of at most `ε` needs
`k ≥ s β / (2 ε)`, and `k ≥ 3 s β / (2 ε)` is enough, with `s = 4 Γ² / (2 Γ² + 1)`. -/
theorem budget {T : ℝ → ℝ → ℝ} {M A : ℝ} {n : ℕ} (P : Profile T M A n) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {Γ : ℝ} (hΓ : 0 < Γ) :
    ∃ β₀ r h₀ : ℝ, 0 < β₀ ∧ β₀ ≤ 1 ∧ 0 < r ∧ 0 < h₀ ∧ ∀ β k h v ε : ℝ, 0 < β → β ≤ β₀ → 1 ≤ k → 0 < h → h ≤ h₀ →
      h ≤ r * (β / k) → k * (v * h / 2) = Γ → 0 < ε → ∀ a : E, ‖a‖ = 1 → ∀ μ : Measure (Fin 2 → E), IsProbabilityMeasure μ →
      next h Γ (2 * (Γ - v * h / 2) * h) (fun x => √(v * T β ⟪a, x⟫)) μ = μ →
      (|∫ z, He3 ⟪a, z 0⟫ ∂μ| ≤ ε → sk Γ * β / (2 * ε) ≤ k) ∧ (3 * sk Γ * β / (2 * ε) ≤ k → |∫ z, He3 ⟪a, z 0⟫ ∂μ| ≤ ε) := by
  obtain ⟨C, h₀, C0, h00, _, H⟩ := const_friction P E hΓ
  have s0 : 0 < sk Γ := by unfold sk; positivity
  refine ⟨min 1 (sk Γ / (4 * C)), sk Γ / (4 * C), h₀, by positivity, min_le_left _ _, by positivity, h00,
    fun β k h v ε β0 hβ k1 h0 hh hr hk ε0 a ha μ hμ st => ?_⟩
  have β1 : β ≤ 1 := hβ.trans (min_le_left _ _)
  have k0 : 0 < k := by linarith
  have m := ((H β k h v β0 β1 k1 h0 hh hk a ha).2 μ hμ st).2.2.1
  have b2 : C * (β ^ 3 / k) ≤ sk Γ * β / (4 * k) := by
    have h1 : C * β ≤ sk Γ / 4 := by
      have := mul_le_mul_of_nonneg_left (hβ.trans (min_le_right _ _)) C0.le
      calc _ ≤ _ := this
        _ = _ := by field_simp
    have h2 : β ^ 3 ≤ β * β := by nlinarith [mul_pos β0 β0]
    calc C * (β ^ 3 / k) ≤ C * (β * β / k) := by gcongr
      _ = C * β * (β / k) := by ring
      _ ≤ sk Γ / 4 * (β / k) := by gcongr
      _ = _ := by ring
  have b3 : C * h ≤ sk Γ * β / (4 * k) := by
    calc C * h ≤ C * (sk Γ / (4 * C) * (β / k)) := by gcongr
      _ = _ := by field_simp
  have e : 1 / k * (4 * Γ ^ 2 / (2 * Γ ^ 2 + 1) * β) = sk Γ * β / k := by unfold sk; ring
  have q1 : sk Γ * β / (4 * k) = sk Γ * β / k / 4 := by ring
  have q0 : 0 < sk Γ * β / k := by positivity
  rw [e] at m
  have m2 : |∫ z, He3 ⟪a, z 0⟫ ∂μ - sk Γ * β / k| ≤ sk Γ * β / k / 2 := by linarith [m]
  obtain ⟨l, u⟩ := abs_le.mp m2
  have pos : 0 ≤ ∫ z, He3 ⟪a, z 0⟫ ∂μ := by linarith
  rw [abs_of_nonneg pos]
  constructor
  · intro le
    have : sk Γ * β / k ≤ 2 * ε := by linarith
    rw [div_le_iff₀ k0] at this
    rw [div_le_iff₀ (by positivity)]; linarith
  · intro le
    rw [div_le_iff₀ (by positivity)] at le
    have : sk Γ * β / k ≤ 2 / 3 * ε := by rw [div_le_iff₀ k0]; linarith
    linarith

/-- **`res:const-friction`(ii), the cost.** With one-datum variance `σ₁²` and batch size `B`, the noise variance is
`σ₁² / B`. At the total friction `Γ = k γₙ` the number of per-datum gradients per unit of time is `k σ₁² / (2 Γ)`. -/
theorem cost {Γ k h σ₁ B : ℝ} (hΓ : 0 < Γ) (hh : 0 < h) (hB : 0 < B) (hk : k * (σ₁ ^ 2 / B * h / 2) = Γ) :
    B / h = k * σ₁ ^ 2 / (2 * Γ) := by
  rw [← hk] at hΓ ⊢
  have s : k * σ₁ ^ 2 ≠ 0 := fun h0 => by
    have : k * (σ₁ ^ 2 / B * h / 2) = k * σ₁ ^ 2 * (h / (2 * B)) := by ring
    rw [this, h0, zero_mul] at hΓ; exact lt_irrefl _ hΓ
  have k0 : k ≠ 0 := left_ne_zero_of_mul s
  have s0 : σ₁ ^ 2 ≠ 0 := right_ne_zero_of_mul s
  have s1 : σ₁ ≠ 0 := fun h => s0 (by rw [h]; ring)
  field_simp

section clip

/-- The log-linear profile with its exponent clipped at `± b`, and its mean under `N(0, 1)`. -/
noncomputable def Sc (b β y : ℝ) : ℝ := exp (max (-b) (min b (β * y - β ^ 2 / 2)))
noncomputable def mc (b β : ℝ) : ℝ := ∫ y, Sc b β y ∂gaussianReal 0 1
noncomputable def Tc (b β y : ℝ) : ℝ := Sc b β y / mc b β

theorem real_mom (j : ℕ) : Integrable (fun y : ℝ => y ^ j) (gaussianReal 0 1) ∧ ∫ y, y ^ j ∂gaussianReal 0 1 = mom j 0 1 := by
  have h1 : ‖(1 : ℝ)‖ = 1 := by simp
  have l := NoiseMoments.law_inner (E := ℝ) h1
  have mf : Measurable fun x : ℝ => ⟪(1 : ℝ), x⟫ := by fun_prop
  have i := pow_gauss (E := ℝ) h1 0 1 j
  have v := gauss_mom (E := ℝ) h1 0 1 j
  have e : ∀ ζ : ℝ, (0 + 1 * ⟪ζ, (1 : ℝ)⟫) ^ j = ⟪(1 : ℝ), ζ⟫ ^ j := fun ζ => by rw [real_inner_comm]; ring
  simp only [e] at i v
  rw [one_pow] at v
  constructor
  · rw [← l, integrable_map_measure (by fun_prop) mf.aemeasurable]; exact i
  · rw [← l, integral_map mf.aemeasurable (by fun_prop)]; exact v

theorem T3_mean (β : ℝ) : Integrable (T3 β) (gaussianReal 0 1) ∧ ∫ y, T3 β y ∂gaussianReal 0 1 = 1 := by
  obtain ⟨i1, v1⟩ := real_mom 1
  obtain ⟨i2, v2⟩ := real_mom 2
  obtain ⟨i3, v3⟩ := real_mom 3
  have m1 : mom 1 0 1 = 0 := by simp [mom]
  have m2 : mom 2 0 1 = 1 := by simp [mom]
  have m3 : mom 3 0 1 = 0 := by simp [mom]
  rw [m1] at v1; rw [m2] at v2; rw [m3] at v3
  have H0 : HI (gaussianReal 0 1) (fun _ : ℝ => (1 : ℝ)) 1 := ⟨integrable_const _, by simp⟩
  have H1 : HI (gaussianReal 0 1) (fun y : ℝ => y ^ 1) 0 := ⟨i1, v1⟩
  have H2 : HI (gaussianReal 0 1) (fun y : ℝ => y ^ 2) 1 := ⟨i2, v2⟩
  have H3 : HI (gaussianReal 0 1) (fun y : ℝ => y ^ 3) 0 := ⟨i3, v3⟩
  exact (((H0.mul (1 - β ^ 2 / 2)).add (H1.mul (β - β ^ 3 / 2))).add ((H2.mul (β ^ 2 / 2)).add (H3.mul (β ^ 3 / 6)))).congr
    (fun y => by unfold T3; ring) (by ring)

/-- The clipped exponential agrees with its third-order expansion up to `β⁴`. -/
theorem Sc_near {b : ℝ} (hb : 0 < b) {β : ℝ} (β0 : 0 < β) (β1 : β ≤ 1) (y : ℝ) :
    |Sc b β y - T3 β y| ≤ (exp b + 1 + (exp b + 2) / b ^ 4) * β ^ 4 * (1 + |y|) ^ 7 := by
  obtain ⟨u, hu⟩ : ∃ u, u = β * y - β ^ 2 / 2 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = 1 + |y| := ⟨_, rfl⟩
  have w1 : 1 ≤ w := by rw [hw]; linarith [abs_nonneg y]
  have yw : |y| ≤ w := by rw [hw]; linarith
  have b2 : β ^ 2 ≤ β := by nlinarith
  have uw : |u| ≤ β * w := by
    rw [hu, hw]
    calc |β * y - β ^ 2 / 2| ≤ |β * y| + |β ^ 2 / 2| := abs_sub _ _
      _ = β * |y| + β ^ 2 / 2 := by rw [abs_mul, abs_of_pos β0, abs_of_nonneg (by positivity : 0 ≤ β ^ 2 / 2)]
      _ ≤ _ := by nlinarith
  have B4 : 0 ≤ β ^ 4 := by positivity
  have eb := exp_pos b
  rw [← hw]
  by_cases hc : |u| ≤ b
  · have hS : Sc b β y = exp u := by
      rw [Sc, ← hu, min_eq_right (abs_le.mp hc).2, max_eq_right (abs_le.mp hc).1]
    have h1 := Complex.norm_exp_sub_sum_le_norm_mul_exp (u : ℂ) 4
    have h2 : |exp u - (1 + u + u ^ 2 / 2 + u ^ 3 / 6)| ≤ |u| ^ 4 * exp |u| := by
      have e : Complex.exp (u : ℂ) - ∑ m ∈ Finset.range 4, (u : ℂ) ^ m / (m.factorial : ℂ) =
          ((exp u - (1 + u + u ^ 2 / 2 + u ^ 3 / 6) : ℝ) : ℂ) := by
        simp [Finset.sum_range_succ, Nat.factorial]
      rwa [e, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at h1
    have h3 : |u| ^ 4 * exp |u| ≤ β ^ 4 * w ^ 4 * exp b := by
      rw [← mul_pow]; gcongr
    have h4 : 1 + u + u ^ 2 / 2 + u ^ 3 / 6 - T3 β y = β ^ 4 * (1 / 8 - y ^ 2 / 4 + β * y / 8 - β ^ 2 / 48) := by
      rw [hu]; unfold T3; ring
    have h5 : |1 / 8 - y ^ 2 / 4 + β * y / 8 - β ^ 2 / 48| ≤ w ^ 2 := by
      have y2 : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
      have by1 : |β * y| ≤ |y| := by rw [abs_mul, abs_of_pos β0]; exact mul_le_of_le_one_left (abs_nonneg y) β1
      have := abs_le.mp by1
      rw [hw, abs_le]
      constructor <;> nlinarith [abs_nonneg y, sq_nonneg β, this.1, this.2]
    have h6 : |1 + u + u ^ 2 / 2 + u ^ 3 / 6 - T3 β y| ≤ β ^ 4 * w ^ 2 := by
      rw [h4, abs_mul, abs_of_nonneg B4]; exact mul_le_mul_of_nonneg_left h5 B4
    have w4 : w ^ 4 ≤ w ^ 7 := pow_le_pow_right₀ w1 (by norm_num)
    have w2 : w ^ 2 ≤ w ^ 7 := pow_le_pow_right₀ w1 (by norm_num)
    have r : 0 ≤ (exp b + 2) / b ^ 4 * β ^ 4 * w ^ 7 := by positivity
    calc |Sc b β y - T3 β y| = |(exp u - (1 + u + u ^ 2 / 2 + u ^ 3 / 6)) + (1 + u + u ^ 2 / 2 + u ^ 3 / 6 - T3 β y)| := by
          rw [hS]; congr 1; ring
      _ ≤ β ^ 4 * w ^ 4 * exp b + β ^ 4 * w ^ 2 := (abs_add_le _ _).trans (add_le_add (h2.trans h3) h6)
      _ ≤ β ^ 4 * w ^ 7 * exp b + β ^ 4 * w ^ 7 := by gcongr
      _ ≤ _ := by linarith
  · push Not at hc
    have hS : Sc b β y ≤ exp b := exp_le_exp.mpr (max_le (by linarith) (min_le_left _ _))
    have hS0 : 0 < Sc b β y := exp_pos _
    have h1 : b ^ 4 ≤ β ^ 4 * w ^ 4 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hb.le (hc.le.trans uw) 4
    have h2 : 1 ≤ β ^ 4 * w ^ 4 / b ^ 4 := by rw [le_div_iff₀ (by positivity)]; linarith
    have h3 : |T3 β y| ≤ 2 * w ^ 3 := by
      have t1 : |β * y| ≤ |y| := by rw [abs_mul, abs_of_pos β0]; exact mul_le_of_le_one_left (abs_nonneg y) β1
      have B2 : β ^ 2 ≤ 1 := pow_le_one₀ β0.le β1
      have B3 : β ^ 3 ≤ 1 := pow_le_one₀ β0.le β1
      have t2 : |β ^ 2 / 2 * (y ^ 2 - 1)| ≤ (|y| ^ 2 + 1) / 2 := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        have : |y ^ 2 - 1| ≤ |y| ^ 2 + 1 := by rw [sq_abs, abs_le]; constructor <;> nlinarith [sq_nonneg y]
        calc _ ≤ 1 / 2 * (|y| ^ 2 + 1) := by gcongr
          _ = _ := by ring
      have t3 : |β ^ 3 / 6 * (y ^ 3 - 3 * y)| ≤ (|y| ^ 3 + 3 * |y|) / 6 := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        have : |y ^ 3 - 3 * y| ≤ |y| ^ 3 + 3 * |y| := by
          refine (abs_sub _ _).trans ?_
          rw [abs_pow, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        calc _ ≤ 1 / 6 * (|y| ^ 3 + 3 * |y|) := by gcongr
          _ = _ := by ring
      have t4 : |T3 β y| ≤ 1 + |y| + (|y| ^ 2 + 1) / 2 + (|y| ^ 3 + 3 * |y|) / 6 := by
        unfold T3
        refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) t2)) t3)
        rw [abs_one]; linarith
      refine t4.trans ?_
      rw [hw]
      have := abs_nonneg y
      nlinarith [pow_nonneg this 2, pow_nonneg this 3]
    have w3 : 1 ≤ w ^ 3 := one_le_pow₀ w1
    calc |Sc b β y - T3 β y| ≤ |Sc b β y| + |T3 β y| := abs_sub _ _
      _ ≤ exp b * w ^ 3 + 2 * w ^ 3 := by
          rw [abs_of_pos hS0]
          exact add_le_add (hS.trans (le_mul_of_one_le_right eb.le w3)) h3
      _ = (exp b + 2) * w ^ 3 * 1 := by ring
      _ ≤ (exp b + 2) * w ^ 3 * (β ^ 4 * w ^ 4 / b ^ 4) := by gcongr
      _ = (exp b + 2) / b ^ 4 * β ^ 4 * w ^ 7 := by ring
      _ ≤ _ := by
          have : 0 ≤ (exp b + 1) * β ^ 4 * w ^ 7 := by positivity
          linarith

/-- **The clipped log-linear profile satisfies the hypotheses of `const_friction`.** -/
theorem clipped {b : ℝ} (hb : 0 < b) : ∃ A, Profile (Tc b) (exp (2 * b)) A 7 := by
  obtain ⟨A₁, hA₁⟩ : ∃ A₁, A₁ = exp b + 1 + (exp b + 2) / b ^ 4 := ⟨_, rfl⟩
  have A0 : 0 < A₁ := by rw [hA₁]; positivity
  obtain ⟨J, hJ⟩ : ∃ J, J = ∫ y, (1 + |y|) ^ 7 ∂gaussianReal 0 1 := ⟨_, rfl⟩
  have J0 : 0 ≤ J := by rw [hJ]; exact integral_nonneg fun y => by positivity
  have cS : ∀ β, Continuous (Sc b β) := fun β => by unfold Sc; fun_prop
  have lo : ∀ β y, exp (-b) ≤ Sc b β y := fun β y => exp_le_exp.mpr (le_max_left _ _)
  have up : ∀ β y, Sc b β y ≤ exp b := fun β y => exp_le_exp.mpr (max_le (by linarith) (min_le_left _ _))
  have iS : ∀ β, Integrable (Sc b β) (gaussianReal 0 1) := fun β =>
    Integrable.of_bound (cS β).aestronglyMeasurable (exp b) (.of_forall fun y => by
      rw [Real.norm_of_nonneg ((exp_pos _).le.trans (lo β y))]; exact up β y)
  have mlo : ∀ β, exp (-b) ≤ mc b β := fun β => by
    have := integral_mono (integrable_const (exp (-b))) (iS β) (lo β)
    simpa [mc] using this
  have m0 : ∀ β, 0 < mc b β := fun β => (exp_pos _).trans_le (mlo β)
  have mnear : ∀ β, 0 < β → β ≤ 1 → |mc b β - 1| ≤ A₁ * β ^ 4 * J := fun β β0 β1 => by
    obtain ⟨i3, v3⟩ := T3_mean β
    have e : mc b β - 1 = ∫ y, (Sc b β y - T3 β y) ∂gaussianReal 0 1 := by
      rw [integral_sub (iS β) i3, v3]; rfl
    rw [e, hJ, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (f := fun y => Sc b β y - T3 β y) ((PairLaw.gauss_pow 7).const_mul _) (.of_forall
        fun y => ?_)
    rw [hA₁]; exact Sc_near hb β0 β1 y
  have inv : ∀ β, 1 / mc b β ≤ exp b := fun β => by
    have := inv_anti₀ (exp_pos _) (mlo β)
    rwa [← exp_neg, neg_neg, ← one_div] at this
  refine ⟨A₁ + exp b * exp b * (A₁ * J), ?_, fun β _ _ => ?_, fun β _ _ y => ?_, fun β _ _ y => ?_, fun β β0 β1 y => ?_,
    fun β _ _ => ?_⟩
  · exact one_le_exp (by positivity)
  · exact (cS β).div_const _
  · exact div_nonneg (exp_pos _).le (m0 β).le
  · calc Tc b β y = Sc b β y * (1 / mc b β) := by unfold Tc; ring
      _ ≤ exp b * exp b := mul_le_mul (up β y) (inv β) (by have := m0 β; positivity) (exp_pos _).le
      _ = _ := by rw [← exp_add]; ring_nf
  · have m := m0 β
    have e : Tc b β y - T3 β y = (Sc b β y - T3 β y) + Sc b β y * (1 / mc b β) * (1 - mc b β) := by
      unfold Tc; field_simp; ring
    have w1 : (1 : ℝ) ≤ (1 + |y|) ^ 7 := one_le_pow₀ (by linarith [abs_nonneg y])
    have h1 : |Sc b β y * (1 / mc b β) * (1 - mc b β)| ≤ exp b * exp b * (A₁ * β ^ 4 * J) := by
      have p : 0 ≤ Sc b β y * (1 / mc b β) := mul_nonneg (exp_pos _).le (by positivity)
      rw [abs_mul, abs_sub_comm 1, abs_of_nonneg p]
      exact mul_le_mul (mul_le_mul (up β y) (inv β) (by positivity) (exp_pos _).le) (mnear β β0 β1) (abs_nonneg _) (by positivity)
    have h2 : exp b * exp b * (A₁ * β ^ 4 * J) ≤ exp b * exp b * (A₁ * β ^ 4 * J) * (1 + |y|) ^ 7 :=
      le_mul_of_one_le_right (by positivity) w1
    have h3 := Sc_near hb β0 β1 y
    rw [← hA₁] at h3
    rw [e]
    refine (abs_add_le _ _).trans ?_
    linarith
  · have m := m0 β
    simp only [Tc]
    rw [integral_div]
    exact div_self m.ne'

end clip

section unclip

variable {h Γ : ℝ} {R : ℝ → ℝ}

/-- One step of the chain, seen along one direction. The kick has the standard deviation `R y` at the position `y`. -/
noncomputable def step1 (h Γ : ℝ) (R : ℝ → ℝ) (G : ℝ × ℝ → ℝ≥0∞) (z : ℝ × ℝ) : ℝ≥0∞ :=
  ∫⁻ t, G (z.1 + h * z.2, (1 - Γ * h) * z.2 - h * (z.1 + h * z.2) + R (z.1 + h * z.2) * t) ∂gaussianReal 0 1

theorem step1_meas (mR : Measurable R) {G : ℝ × ℝ → ℝ≥0∞} (mG : Measurable G) : Measurable (step1 h Γ R G) := by
  have : Measurable fun q : (ℝ × ℝ) × ℝ => G (q.1.1 + h * q.1.2, (1 - Γ * h) * q.1.2 - h * (q.1.1 + h * q.1.2) +
      R (q.1.1 + h * q.1.2) * q.2) := mG.comp (by fun_prop)
  exact this.lintegral_prod_right'

theorem step1_mono {G G' : ℝ × ℝ → ℝ≥0∞} (le : ∀ z, G z ≤ G' z) (z : ℝ × ℝ) : step1 h Γ R G z ≤ step1 h Γ R G' z :=
  lintegral_mono fun _ => le _

theorem step1_add {F G : ℝ × ℝ → ℝ≥0∞} (mR : Measurable R) (mF : Measurable F) (q : ℝ × ℝ) :
    step1 h Γ R (fun q => F q + G q) q = step1 h Γ R F q + step1 h Γ R G q := by
  unfold step1
  exact lintegral_add_left (mF.comp (by have := mR; fun_prop)) _

theorem step1_mul {F : ℝ × ℝ → ℝ≥0∞} (mR : Measurable R) (mF : Measurable F) (p : ℝ≥0∞) (q : ℝ × ℝ) :
    step1 h Γ R (fun q => p * F q) q = p * step1 h Γ R F q := by
  unfold step1
  exact lintegral_const_mul _ (mF.comp (by have := mR; fun_prop))

theorem step1_const (K : ℝ≥0∞) (q : ℝ × ℝ) : step1 h Γ R (fun _ => K) q = K := by simp [step1]

theorem gauss_exp (b : ℝ) : ∫⁻ t, ENNReal.ofReal (exp (b * t)) ∂gaussianReal 0 1 = ENNReal.ofReal (exp (b ^ 2 / 2)) := by
  have h1 : ‖(1 : ℝ)‖ = 1 := by simp
  have l := NoiseMoments.law_inner (E := ℝ) h1
  rw [← l, lintegral_map (by fun_prop) (by fun_prop)]
  have := ShiftedNoise.lintegral_exp_inner (E := ℝ) b
  rw [Real.norm_eq_abs, sq_abs] at this
  rw [← this]
  refine lintegral_congr fun t => ?_
  congr 2
  simp

/-- A double exponential has an infinite Gaussian integral. -/
theorem double_exp (A B : ℝ) {C D : ℝ} (hC : 0 < C) (hD : 0 < D) :
    ∫⁻ t, ENNReal.ofReal (exp (A + B * t + C * exp (D * t))) ∂gaussianReal 0 1 = ∞ := by
  obtain ⟨d, hd⟩ : ∃ d, d = C * D ^ 3 / 6 := ⟨_, rfl⟩
  have d0 : 0 < d := by rw [hd]; positivity
  obtain ⟨t₀, ht⟩ : ∃ t₀, t₀ = 1 + (|A| + |B| + 1) / d := ⟨_, rfl⟩
  have q0 : 0 ≤ (|A| + |B| + 1) / d := by positivity
  have t1 : 1 ≤ t₀ := by rw [ht]; linarith
  have key : ∀ t, t₀ ≤ t → t ^ 2 / 2 ≤ A + B * t + C * exp (D * t) := fun t htt => by
    have t1' : 1 ≤ t := t1.trans htt
    have t0 : 0 ≤ t := by linarith
    have e : (D * t) ^ 3 / 6 ≤ exp (D * t) := by
      have := pow_div_factorial_le_exp (D * t) (by positivity) 3
      simpa [Nat.factorial] using this
    have e2 : d * t ^ 3 ≤ C * exp (D * t) := by
      calc d * t ^ 3 = C * ((D * t) ^ 3 / 6) := by rw [hd]; ring
        _ ≤ _ := by gcongr
    have e3 : |A| + |B| + 1 ≤ d * t := by
      have : (|A| + |B| + 1) / d ≤ t := by rw [ht] at htt; linarith
      rwa [div_le_iff₀ d0, mul_comm] at this
    have t2 : 1 ≤ t ^ 2 := one_le_pow₀ t1'
    have t2' : t ≤ t ^ 2 := by nlinarith
    have e4 : (|A| + |B| + 1) * t ^ 2 ≤ d * t ^ 3 := by
      calc _ ≤ d * t * t ^ 2 := by gcongr
        _ = _ := by ring
    have a1 : -(|A| * t ^ 2) ≤ A := by nlinarith [neg_abs_le A, abs_nonneg A]
    have b1 : -(|B| * t ^ 2) ≤ B * t := by
      have := mul_le_mul_of_nonneg_right (neg_abs_le B) t0
      nlinarith [abs_nonneg B]
    nlinarith
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1)
      (by fun_prop)]
  refine top_unique ?_
  calc (∞ : ℝ≥0∞) = ∫⁻ _t in Set.Ici t₀, ENNReal.ofReal ((√(2 * π))⁻¹) := by
        rw [setLIntegral_const, Real.volume_Ici, ENNReal.mul_top]
        exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    _ ≤ ∫⁻ t in Set.Ici t₀, (gaussianPDF 0 1 * fun t => ENNReal.ofReal (exp (A + B * t + C * exp (D * t)))) t := by
        refine setLIntegral_mono' measurableSet_Ici fun t htt => ?_
        rw [Pi.mul_apply, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 t)]
        refine ENNReal.ofReal_le_ofReal ?_
        have k := key t htt
        have : 1 ≤ exp (-(t ^ 2 / 2)) * exp (A + B * t + C * exp (D * t)) := by
          rw [← exp_add]; exact one_le_exp (by linarith)
        simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, neg_div]
        have p : 0 < (√(2 * π))⁻¹ := by positivity
        calc (√(2 * π))⁻¹ = (√(2 * π))⁻¹ * 1 := (mul_one _).symm
          _ ≤ (√(2 * π))⁻¹ * (exp (-(t ^ 2 / 2)) * exp (A + B * t + C * exp (D * t))) := by gcongr
          _ = _ := by ring
    _ ≤ _ := setLIntegral_le_lintegral _ _

/-- Two steps: the second moment of the position is at least the variance of a kick. -/
theorem two_ge {β c : ℝ} (hR : ∀ y, c * exp (β * y) ≤ R y ^ 2) {G : ℝ × ℝ → ℝ≥0∞}
    (le : ∀ q : ℝ × ℝ, ENNReal.ofReal ((q.1 + h * q.2) ^ 2) ≤ G q) (q : ℝ × ℝ) :
    ENNReal.ofReal (h ^ 2 * c * exp (β * (q.1 + h * q.2))) ≤ step1 h Γ R G q := by
  refine le_trans ?_ (step1_mono le q)
  obtain ⟨y, hy⟩ : ∃ y, y = q.1 + h * q.2 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = y + h * ((1 - Γ * h) * q.2 - h * y) := ⟨_, rfl⟩
  have e : step1 h Γ R (fun q : ℝ × ℝ => ENNReal.ofReal ((q.1 + h * q.2) ^ 2)) q =
      ∫⁻ t, ENNReal.ofReal ((m + h * R y * t) ^ 2) ∂gaussianReal 0 1 := by
    unfold step1
    refine lintegral_congr fun t => ?_
    simp only [← hy]
    congr 2; rw [hm]; ring
  obtain ⟨i1, v1⟩ := real_mom 1
  obtain ⟨i2, v2⟩ := real_mom 2
  have m1 : mom 1 0 1 = 0 := by simp [mom]
  have m2 : mom 2 0 1 = 1 := by simp [mom]
  rw [m1] at v1; rw [m2] at v2
  have H0 : HI (gaussianReal 0 1) (fun _ : ℝ => (1 : ℝ)) 1 := ⟨integrable_const _, by simp⟩
  have H : HI (gaussianReal 0 1) (fun t => (m + h * R y * t) ^ 2) (m ^ 2 + (h * R y) ^ 2) :=
    ((H0.mul (m ^ 2)).add ((HI.mul ⟨i1, v1⟩ (2 * m * (h * R y))).add (HI.mul ⟨i2, v2⟩ ((h * R y) ^ 2)))).congr
      (fun t => by ring) (by ring)
  rw [e, ← ofReal_integral_eq_lintegral_ofReal H.1 (.of_forall fun t => sq_nonneg _), H.2, ← hy]
  refine ENNReal.ofReal_le_ofReal ?_
  have := mul_le_mul_of_nonneg_left (hR y) (sq_nonneg h)
  nlinarith [sq_nonneg m]

/-- Three steps: the exponential moment of a kick. -/
theorem three_ge {b β c k : ℝ} (hk : 0 < k) (hR : ∀ y, c * exp (β * y) ≤ R y ^ 2) {G : ℝ × ℝ → ℝ≥0∞}
    (le : ∀ q : ℝ × ℝ, ENNReal.ofReal (k * exp (b * (q.1 + h * q.2))) ≤ G q) (q : ℝ × ℝ) :
    ENNReal.ofReal (k * exp (b * (q.1 + h * q.2) + b * h * ((1 - Γ * h) * q.2 - h * (q.1 + h * q.2)) +
      b ^ 2 * h ^ 2 * c / 2 * exp (β * (q.1 + h * q.2)))) ≤ step1 h Γ R G q := by
  refine le_trans ?_ (step1_mono le q)
  obtain ⟨y, hy⟩ : ∃ y, y = q.1 + h * q.2 := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = (1 - Γ * h) * q.2 - h * y := ⟨_, rfl⟩
  have m1 : Measurable fun t : ℝ => ENNReal.ofReal (exp (b * h * R y * t)) := by fun_prop
  have k1 : 0 ≤ k * exp (b * y + b * h * p) := by positivity
  have e : step1 h Γ R (fun q : ℝ × ℝ => ENNReal.ofReal (k * exp (b * (q.1 + h * q.2)))) q =
      ENNReal.ofReal (k * exp (b * y + b * h * p) * exp ((b * h * R y) ^ 2 / 2)) := by
    rw [ENNReal.ofReal_mul k1, ← gauss_exp, ← lintegral_const_mul _ m1]
    unfold step1
    refine lintegral_congr fun t => ?_
    rw [← ENNReal.ofReal_mul k1, mul_assoc, ← exp_add]
    simp only [← hy, ← hp]
    congr 3; ring
  rw [e, ← hy, ← hp]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_assoc k, ← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hk.le
  have := mul_le_mul_of_nonneg_left (hR y) (by positivity : 0 ≤ b ^ 2 * h ^ 2 / 2)
  nlinarith

/-- Four steps: the exponential moment of the exponential of a Gaussian. -/
theorem four_top (hh : 0 < h) {b β k d : ℝ} (hβ : 0 < β) (hk : 0 < k) (hd : 0 < d) (Rp : ∀ y, 0 < R y) {G : ℝ × ℝ → ℝ≥0∞}
    (le : ∀ q : ℝ × ℝ, ENNReal.ofReal (k * exp (b * (q.1 + h * q.2) + b * h * ((1 - Γ * h) * q.2 - h * (q.1 + h * q.2)) +
      d * exp (β * (q.1 + h * q.2)))) ≤ G q) (q : ℝ × ℝ) : step1 h Γ R G q = ∞ := by
  refine top_unique (le_trans ?_ (step1_mono le q))
  obtain ⟨y, hy⟩ : ∃ y, y = q.1 + h * q.2 := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = (1 - Γ * h) * q.2 - h * y := ⟨_, rfl⟩
  have Ry := Rp y
  have dd := double_exp (b * (y + h * p) + b * h * ((1 - Γ * h) * p - h * (y + h * p)))
    (b * h * R y + b * h * ((1 - Γ * h) - h * h) * R y) (C := d * exp (β * (y + h * p)))
    (D := β * h * R y) (by positivity) (by positivity)
  have pos : ENNReal.ofReal k ≠ 0 := (ENNReal.ofReal_pos.mpr hk).ne'
  rw [← ENNReal.mul_top pos, ← dd, ← lintegral_const_mul _ (by fun_prop)]
  unfold step1
  refine le_of_eq (lintegral_congr fun t => ?_)
  rw [← ENNReal.ofReal_mul hk.le]
  simp only [← hy, ← hp]
  have e1 : d * exp (β * (y + h * p)) * exp (β * h * R y * t) = d * exp (β * (y + h * (p + R y * t))) := by
    rw [mul_assoc, ← exp_add]; congr 2; ring
  rw [e1]; congr 3; ring

/-- Along the chain with a log-linear noise level the second moment of the position is infinite after four steps, from
every state. -/
theorem four (hh : 0 < h) {β c : ℝ} (hβ : 0 < β) (hc : 0 < c) (Rp : ∀ y, 0 < R y)
    (hR : ∀ y, c * exp (β * y) ≤ R y ^ 2) (q : ℝ × ℝ) :
    step1 h Γ R (step1 h Γ R (step1 h Γ R (step1 h Γ R fun q => ENNReal.ofReal (q.1 ^ 2)))) q = ∞ :=
  four_top hh hβ (by positivity) (by positivity) Rp (three_ge (by positivity) hR (two_ge hR fun q => by simp [step1])) q

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The added noise does not lower the lower bound of a kick. -/
theorem noise_low {h Q₀ c β : ℝ} (hh : 0 < h) (hc : 0 < c) {s R : ℝ → ℝ} (low : ∀ y, c * exp (β * y) ≤ s y ^ 2)
    (hR : R = fun y => √((h * s y) ^ 2 + √Q₀ ^ 2)) :
    (∀ y, 0 < R y) ∧ ∀ y, h ^ 2 * c * exp (β * y) ≤ R y ^ 2 := by
  have k : ∀ y, h ^ 2 * c * exp (β * y) ≤ (h * s y) ^ 2 + √Q₀ ^ 2 := fun y => by
    nlinarith [mul_le_mul_of_nonneg_left (low y) (sq_nonneg h), sq_nonneg √Q₀]
  have p : ∀ y, 0 < (h * s y) ^ 2 + √Q₀ ^ 2 := fun y => lt_of_lt_of_le (by positivity) (k y)
  exact ⟨fun y => by rw [hR]; exact sqrt_pos.mpr (p y), fun y => by rw [hR]; simp only; rw [sq_sqrt (p y).le]; exact k y⟩

/-- The chain seen along `a`, for a noise level that depends on this coordinate only. -/
theorem line_step {h Γ Q₀ : ℝ} {s R : ℝ → ℝ} (ms : Measurable s) (hR : R = fun y => √((h * s y) ^ 2 + √Q₀ ^ 2)) {a : E}
    (ha : ‖a‖ = 1) {μ : Measure (Fin 2 → E)} [IsProbabilityMeasure μ] (st : next h Γ Q₀ (fun x => s ⟪a, x⟫) μ = μ)
    {G : ℝ × ℝ → ℝ≥0∞} (mG : Measurable G) :
    ∫⁻ z, G (⟪a, z 0⟫, ⟪a, z 1⟫) ∂μ = ∫⁻ z, step1 h Γ R G (⟪a, z 0⟫, ⟪a, z 1⟫) ∂μ := by
  obtain ⟨σ, hσ⟩ : ∃ σ : E → ℝ, σ = fun x => s ⟪a, x⟫ := ⟨_, rfl⟩
  have mσ : Measurable σ := by rw [hσ]; fun_prop
  rw [← hσ] at st
  have mf : Measurable fun z : Fin 2 → E => G (⟪a, z 0⟫, ⟪a, z 1⟫) := mG.comp (by fun_prop)
  calc _ = ∫⁻ z, G (⟪a, z 0⟫, ⟪a, z 1⟫) ∂next h Γ Q₀ σ μ := by rw [st]
    _ = ∫⁻ z, ∫⁻ w, G (⟪a, chain h Γ Q₀ σ z w 0⟫, ⟪a, chain h Γ Q₀ σ z w 1⟫)
          ∂(Measure.pi fun _ : Fin 2 => stdGaussian E) ∂μ := lint_push (chain_meas mσ) mf
    _ = _ := by
        refine lintegral_congr fun z => ?_
        have hs : R ⟪a, det h Γ z 0⟫ ^ 2 = (h * σ (det h Γ z 0)) ^ 2 + √Q₀ ^ 2 := by
          rw [hR, hσ]; exact sq_sqrt (by positivity)
        rw [lint_chain z hs mf]
        have l := lintegral_map (μ := stdGaussian E) (g := fun ζ : E => ⟪a, ζ⟫) (f := fun t => G (⟪a, det h Γ z 0⟫,
          ⟪a, det h Γ z 1⟫ + R ⟪a, det h Γ z 0⟫ * t)) (mG.comp (by fun_prop)) (by fun_prop)
        rw [NoiseMoments.law_inner (E := E) ha] at l
        have e1 : step1 h Γ R G (⟪a, z 0⟫, ⟪a, z 1⟫) = ∫⁻ t, G (⟪a, det h Γ z 0⟫,
            ⟪a, det h Γ z 1⟫ + R ⟪a, det h Γ z 0⟫ * t) ∂gaussianReal 0 1 := by
          unfold step1
          simp only [det, Matrix.cons_val_zero, Matrix.cons_val_one, inner_add_right, inner_sub_right, inner_smul_right]
        rw [e1, l]
        refine lintegral_congr fun ζ => ?_
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, inner_add_right, inner_smul_right]

/-- **Unbounded noise levels.** If the variance of the errors depends on `⟪a, x⟫` only and is at least `c exp (β ⟪a, x⟫)`, then every stationary law of
the chain has an infinite second moment along `a`, at every step size, friction and added noise. -/
theorem unclipped {h Γ Q₀ c β : ℝ} (hh : 0 < h) (hc : 0 < c) (hβ : 0 < β) {s : ℝ → ℝ} (ms : Measurable s)
    (low : ∀ y, c * exp (β * y) ≤ s y ^ 2) {a : E} (ha : ‖a‖ = 1) {μ : Measure (Fin 2 → E)} [IsProbabilityMeasure μ]
    (st : next h Γ Q₀ (fun x => s ⟪a, x⟫) μ = μ) : ∫⁻ z, ENNReal.ofReal (⟪a, z 0⟫ ^ 2) ∂μ = ∞ := by
  obtain ⟨R, hR⟩ : ∃ R : ℝ → ℝ, R = fun y => √((h * s y) ^ 2 + √Q₀ ^ 2) := ⟨_, rfl⟩
  have mR : Measurable R := by rw [hR]; fun_prop
  have m0 : Measurable fun q : ℝ × ℝ => ENNReal.ofReal (q.1 ^ 2) := by fun_prop
  have m1 := step1_meas (h := h) (Γ := Γ) mR m0
  have m2 := step1_meas (h := h) (Γ := Γ) mR m1
  have m3 := step1_meas (h := h) (Γ := Γ) mR m2
  obtain ⟨Rp, Rl⟩ := noise_low (Q₀ := Q₀) hh hc low hR
  rw [line_step ms hR ha st m0, line_step ms hR ha st m1, line_step ms hR ha st m2, line_step ms hR ha st m3]
  simp only [four (h := h) (Γ := Γ) hh hβ (by positivity : 0 < h ^ 2 * c) Rp Rl, lintegral_const, measure_univ, mul_one]

end unclip

end RTS.ConstFriction
