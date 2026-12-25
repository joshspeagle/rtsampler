import RTS.Optimality.StrongBatchNoise.StrongNoiseTruncated
import RTS.Accuracy.ErrorOfAverages.AverageErrorAnyStart

/-!
# Averages along a chain whose energy has only a weight as a moment (paper: `thm:strong-general`)

`Kit` lists what the proof uses about a family of kernels `k e` for the step `h = e ^ 2`: an expansion `1 + e² G + O(e ^ (2 + j))`
on test functions, solutions of the Poisson equation of `G`, and the contraction of the weight `(1 + h V) ^ (θ / h)`.
`Kit.main` bounds the mean of `G φ` under stationary laws by `C e ^ j`, and its average along `n` steps, with `T = n h`, by
`(∫ (G φ² - 2 φ G φ) dρ / T) ^ (1/2) + C B₀ (1 / T + e ^ j)`, for every start.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal

namespace RTS.StrnMean

open StepExpansion StepBias ChainDecay GrowWeight StrnCut TavgChain TavgCore TavgPack TavgMain
open ReversibleChain (Chain)

universe w

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- What the proof uses about the family of kernels. -/
structure Kit (V : E × E → ℝ) (Γ : Set E) (ρ : Measure (E × E)) (k : ℝ → Kernel (E × E) (E × E))
    (G : (E × E → ℝ) → E × E → ℝ) (e₀ : ℝ) (j : ℕ) : Prop where
  e0 : 0 < e₀
  e1 : e₀ ≤ 1
  hj : j ≤ 2
  V0 : ∀ z, 0 ≤ V z
  cV : Continuous V
  pV : ChainDecay.Inv Γ V
  markov : ∀ e, IsMarkovKernel (k e)
  tame : Tame V e₀ k
  tG : ∀ φ, Test V Γ φ → Test V Γ (G φ)
  ex : ∀ φ, Test V Γ φ → Rm V k e₀ j φ (G φ)
  solv : ∀ g, Test V Γ g → ∃ ψ, Test V Γ ψ ∧ ∀ z, G ψ z = g z - ∫ y, g y ∂ρ
  drift : ∃ θ₀, 0 < θ₀ ∧ ∀ θ, 0 < θ → θ ≤ θ₀ → ∃ e₁, 0 < e₁ ∧ e₁ ≤ 1 ∧ ∃ c₁, 0 < c₁ ∧ ∃ D, 0 ≤ D ∧ ∀ e, 0 < e → e ≤ e₁ →
    ∀ z, ∫⁻ y, ENNReal.ofReal (wt θ (e ^ 2) (V y)) ∂k e z ≤
      ENNReal.ofReal ((1 - c₁ * e ^ 2) * wt θ (e ^ 2) (V z) + D * e ^ 2)

section moments

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {Y : Ω → E × E} {V a : E × E → ℝ} {θ h A M : ℝ}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem mem2 (mY : Measurable Y) (ma : Measurable a) (A0 : 0 ≤ A) (h0 : 0 < h) (V0 : ∀ z, 0 ≤ V z)
    (iW : Integrable (fun ω => wt θ h (V (Y ω))) Q) (lW : ∫ ω, wt θ h (V (Y ω)) ∂Q ≤ M)
    (ha : ∀ z, |a z| ≤ A * wt (θ / 2) h (V z)) : MemLp (fun ω => a (Y ω)) 2 Q ∧ nm Q (fun ω => a (Y ω)) ≤ A * √M := by
  have p : ∀ ω, a (Y ω) ^ 2 ≤ A ^ 2 * wt θ h (V (Y ω)) := fun ω => by
    rw [← sq_abs, ← wt_half h0 (V0 _), ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (ha _) 2
  have i : Integrable (fun ω => a (Y ω) ^ 2) Q := by
    refine (iW.const_mul (A ^ 2)).mono' ((ma.comp mY).pow_const 2).aestronglyMeasurable (.of_forall fun ω => ?_)
    rw [norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact p ω
  have M0 : 0 ≤ M := (integral_nonneg fun ω => (wt_pos h0 (V0 _)).le).trans lW
  refine ⟨(memLp_two_iff_integrable_sq (ma.comp mY).aestronglyMeasurable).mpr i, nm_le (by positivity) ?_⟩
  rw [mul_pow, sq_sqrt M0]
  refine (integral_mono i (iW.const_mul (A ^ 2)) p).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left lW (sq_nonneg A)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem mem1 (mY : Measurable Y) (ma : Measurable a) (A0 : 0 ≤ A) (iW : Integrable (fun ω => wt θ h (V (Y ω))) Q)
    (lW : ∫ ω, wt θ h (V (Y ω)) ∂Q ≤ M) (ha : ∀ z, |a z| ≤ A * wt θ h (V z)) :
    Integrable (fun ω => a (Y ω)) Q ∧ |∫ ω, a (Y ω) ∂Q| ≤ A * M := by
  have i := iW.const_mul A
  refine ⟨i.mono' (ma.comp mY).aestronglyMeasurable (.of_forall fun ω => ha _), ?_⟩
  have b := norm_integral_le_of_norm_le (f := fun ω => a (Y ω)) i (.of_forall fun ω => (Real.norm_eq_abs _).trans_le (ha (Y ω)))
  rw [Real.norm_eq_abs, integral_const_mul] at b
  exact b.trans (by gcongr)

end moments

variable {V : E × E → ℝ} {Γ : Set E} {ρ : Measure (E × E)} {k : ℝ → Kernel (E × E) (E × E)}
  {G : (E × E → ℝ) → E × E → ℝ} {e₀ θ : ℝ} {j : ℕ}

/-- The moment of a stationary law, from the contraction of the weight. -/
theorem stat_wt {P : Kernel (E × E) (E × E)} [IsMarkovKernel P] (cV : Continuous V) (V0 : ∀ z, 0 ≤ V z)
    (pV : ChainDecay.Inv Γ V) {h c D : ℝ} (h0 : 0 < h) (c0 : 0 < c) (D0 : 0 ≤ D) (ch : c * h < 1)
    (d : ∀ z, ∫⁻ y, ENNReal.ofReal (wt θ h (V y)) ∂P z ≤ ENNReal.ofReal ((1 - c * h) * wt θ h (V z) + D * h))
    {μ : Measure (E × E)} [IsProbabilityMeasure μ] (hμ : Stat Γ P μ) :
    ∫⁻ z, ENNReal.ofReal (wt θ h (V z)) ∂μ ≤ ENNReal.ofReal (D / c) := by
  have mE : Measurable fun z => ENNReal.ofReal (wt θ h (V z)) := ((wt_meas θ h).comp cV.measurable).ennreal_ofReal
  have q0 : 0 ≤ 1 - c * h := by linarith
  have w0 : ∀ z, 0 ≤ wt θ h (V z) := fun z => (wt_pos h0 (V0 z)).le
  have := StepDrift.drift_stationary (μ := μ) mE (fun _ => ENNReal.ofReal_ne_top) (q := ENNReal.ofReal (1 - c * h))
    (b := ENNReal.ofReal (D * h))
    (by rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr (by linarith [mul_pos c0 h0]))
    ENNReal.ofReal_ne_top fun N => ?_
  · refine this.trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ q0, ← ENNReal.ofReal_div_of_pos (by linarith [mul_pos c0 h0])]
    congr 1; field_simp; ring
  · have mN : Measurable fun z => min (ENNReal.ofReal (wt θ h (V z))) (N : ℝ≥0∞) := mE.min measurable_const
    rw [← hμ _ mN fun g hg z => by rw [pV g hg z]]
    refine lintegral_mono fun z => le_min ?_ ?_
    · refine (lintegral_mono fun y => min_le_left _ _).trans ((d z).trans (le_of_eq ?_))
      rw [ENNReal.ofReal_add (mul_nonneg q0 (w0 z)) (by positivity), ENNReal.ofReal_mul q0]
    · refine (lintegral_mono fun y => min_le_right _ _).trans ?_
      rw [lintegral_const, measure_univ, mul_one]

theorem sqrt_le_one_add {x : ℝ} (x0 : 0 ≤ x) : √x ≤ 1 + x := by
  nlinarith [sq_sqrt x0, sqrt_nonneg x, sq_nonneg (√x - 1)]

/-- The three parts of the error of an average, with `T = n h`. -/
theorem parts {T M Θ δ A₁ A₅ B₁ B₂ S N₁ N₂ N₃ : ℝ} (T0 : 0 < T) (M1 : 1 ≤ M) (Θ0 : 0 ≤ Θ) (δ0 : 0 ≤ δ) (A10 : 0 ≤ A₁) (A50 : 0 ≤ A₅)
    (B10 : 0 ≤ B₁) (B20 : 0 ≤ B₂) (h₁ : N₁ ≤ A₁ * √M) (h₂ : N₂ ≤ A₁ * √M) (h₃ : N₃ ≤ T * (B₁ * δ * √M))
    (hS : S ≤ T * Θ + 2 * A₅ * M + T * (B₂ * δ * M)) :
    |(0 : ℝ)| + (N₁ + N₂ + N₃ + √S) / T ≤ √(Θ / T) + (2 * A₁ + 2 + 2 * A₅ + B₁ + B₂) * (M * (1 / T + δ)) := by
  have M0 : 0 ≤ M := by linarith
  have sM : √M ≤ M := by
    rw [sqrt_le_left M0]; nlinarith
  have s1 : √S ≤ √(T * Θ) + (1 + 2 * A₅ * M) + (1 + T * (B₂ * δ * M)) := by
    refine (sqrt_le_sqrt hS).trans ((sqrt_split (by positivity) (by positivity)).trans (add_le_add ?_ ?_))
    · exact (sqrt_split (by positivity) (by positivity)).trans (add_le_add le_rfl (sqrt_le_one_add (by positivity)))
    · exact sqrt_le_one_add (by positivity)
  have s2 : √(T * Θ) / T = √(Θ / T) := by
    rw [show Θ / T = T * Θ / T ^ 2 by field_simp, sqrt_div (by positivity), sqrt_sq T0.le]
  have a1 : A₁ * √M ≤ A₁ * M := by gcongr
  have a3 : T * (B₁ * δ * √M) ≤ T * (B₁ * δ * M) := by gcongr
  have t : N₁ + N₂ + N₃ + √S ≤ √(T * Θ) + ((2 * A₁ + 2 + 2 * A₅) * M + T * ((B₁ + B₂) * (δ * M))) := by linarith
  rw [abs_zero, zero_add, ← s2]
  calc _ ≤ (√(T * Θ) + ((2 * A₁ + 2 + 2 * A₅) * M + T * ((B₁ + B₂) * (δ * M)))) / T := by gcongr
    _ = √(T * Θ) / T + ((2 * A₁ + 2 + 2 * A₅) * (M * (1 / T)) + (B₁ + B₂) * (M * δ)) := by field_simp
    _ ≤ _ := by
      have x1 : 0 ≤ (2 * A₁ + 2 + 2 * A₅) * (M * δ) := by positivity
      have x2 : 0 ≤ (B₁ + B₂) * (M * (1 / T)) := by positivity
      linarith

set_option maxHeartbeats 1000000 in
/-- **Stationary means and averages from every start.** -/
theorem Kit.main (K : Kit V Γ ρ k G e₀ j) {φ Θ : E × E → ℝ} (hφ : Test V Γ φ) (tq : Test V Γ fun z => φ z ^ 2) (tΘ : Test V Γ Θ)
    (hΘ : ∀ z, G (fun y => φ y ^ 2) z - 2 * φ z * G φ z = Θ z) (Θ0 : 0 ≤ ∫ z, Θ z ∂ρ) {p : ℕ} {A₀ : ℝ} (A00 : 0 ≤ A₀)
    (hp : ∀ z, |G φ z| ≤ A₀ * (1 + V z) ^ p) :
    ∃ θ₀, 0 < θ₀ ∧ ∀ θ, 0 < θ → θ ≤ θ₀ → ∃ e₂, 0 < e₂ ∧ e₂ ≤ e₀ ∧ ∃ C, 0 ≤ C ∧ ∀ e, 0 < e → e ≤ e₂ →
      (∀ μ : Measure (E × E), IsProbabilityMeasure μ → Stat Γ (k e) μ →
        ∫⁻ z, ENNReal.ofReal (wt θ (e ^ 2) (V z)) ∂μ ≤ ENNReal.ofReal C ∧ Integrable (G φ) μ ∧ |∫ z, G φ z ∂μ| ≤ C * e ^ j) ∧
      ∀ {Ω : Type w} {m0 : MeasurableSpace Ω} (Q : Measure Ω) [IsProbabilityMeasure Q] (ℱ : Filtration ℕ m0)
        (x : ℕ → Ω → E × E) (p₀ : Measure (E × E)), Chain Q ℱ (k e) p₀ x → ∀ B₀ : ℝ, 1 ≤ B₀ →
        ∫⁻ z, ENNReal.ofReal (wt θ (e ^ 2) (V z)) ∂p₀ ≤ ENNReal.ofReal B₀ → ∀ n : ℕ, 0 < n →
        MemLp (fun o => (∑ i ∈ range n, G φ (x (i + 1) o)) / n) 2 Q ∧
        nm Q (fun o => (∑ i ∈ range n, G φ (x (i + 1) o)) / n) ≤ √((∫ z, Θ z ∂ρ) / (n * e ^ 2)) +
          C * (B₀ * (1 / (n * e ^ 2) + e ^ j)) := by
  obtain ⟨θ₀, θ₀0, F⟩ := K.drift
  refine ⟨θ₀, θ₀0, fun θ θ0 hθ => ?_⟩
  obtain ⟨e₁, e10, e11, c₁, c10, D, D0, dr⟩ := F θ θ0 hθ
  have mk := K.markov
  have V0 := K.V0
  have mV := K.cV.measurable
  have mφ : Measurable φ := hφ.1.1.continuous.measurable
  have mg : Measurable (G φ) := (K.tG φ hφ).1.1.continuous.measurable
  obtain ⟨ψ, tψ, hψ⟩ := K.solv Θ tΘ
  have mψ : Measurable ψ := tψ.1.1.continuous.measurable
  obtain ⟨A₁, A10, hA₁⟩ := hφ.1.slow' (θ / 2 / 2) (by positivity)
  obtain ⟨A₅, A50, hA₅⟩ := tψ.1.slow' (θ / 2) (by positivity)
  obtain ⟨C₂, C20, h₂⟩ := step mV V0 K.e1 K.hj K.tame mφ hφ.1.slow' (K.ex φ hφ) (half_pos θ0)
  obtain ⟨e₃, e30, e31, C₃, C30, h₃⟩ := poly V0 (half_pos θ0) A00 hp
  obtain ⟨C₄, C40, h₄⟩ := var mV V0 K.e1 K.hj K.tame mφ hφ.1.slow' (K.tG φ hφ).1.slow' (K.ex φ hφ) (K.ex _ tq) θ0
  obtain ⟨C₅, C50, h₅⟩ := step mV V0 K.e1 K.hj K.tame mψ tψ.1.slow' (K.ex ψ tψ) θ0
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ∫ z, Θ z ∂ρ := ⟨_, rfl⟩
  have qD : 0 ≤ D / c₁ := by positivity
  obtain ⟨C, hC⟩ : ∃ C, C = (1 + D / c₁) * (2 * A₁ + 2 + 2 * A₅ + (C₂ + C₃) + (C₄ + C₅)) := ⟨_, rfl⟩
  refine ⟨min (min e₀ e₁) (min e₃ (1 / (1 + c₁))), lt_min (lt_min K.e0 e10) (lt_min e30 (by positivity)),
    (min_le_left _ _).trans (min_le_left _ _), C, by rw [hC]; positivity, fun e e0 he => ?_⟩
  have k0 : e ≤ e₀ := he.trans ((min_le_left _ _).trans (min_le_left _ _))
  have k1 : e ≤ e₁ := he.trans ((min_le_left _ _).trans (min_le_right _ _))
  have k3 : e ≤ e₃ := he.trans ((min_le_right _ _).trans (min_le_left _ _))
  have e1 := k0.trans K.e1
  have h0 : 0 < e ^ 2 := by positivity
  have h1 : e ^ 2 ≤ 1 := pow_le_one₀ e0.le e1
  have ch : c₁ * e ^ 2 < 1 := by
    have a := (le_div_iff₀ (by positivity)).mp (he.trans ((min_le_right _ _).trans (min_le_right _ _)))
    have b : e ^ 2 ≤ e := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left b c10.le]
  have pj : e ^ (2 + j) = e ^ 2 * e ^ j := pow_add _ _ _
  have δ0 : 0 ≤ e ^ j := by positivity
  have ww : ∀ z, wt (θ / 2) (e ^ 2) (V z) ≤ wt θ (e ^ 2) (V z) := fun z => by
    have := one_le_wt (θ := θ / 2) h0 (by positivity) (V0 z)
    rw [← wt_half (θ := θ) h0 (V0 z)]; nlinarith
  have W0 : ∀ z, 0 ≤ wt θ (e ^ 2) (V z) := fun z => (wt_pos h0 (V0 z)).le
  have mW : Measurable fun z => wt θ (e ^ 2) (V z) := (wt_meas θ _).comp mV
  have mu := tr_meas mV mφ e
  -- the remainder of the truncated solution
  obtain ⟨r, hr⟩ : ∃ r : E × E → ℝ, ∀ z, r z = act (k e) (tr V e φ) z - tr V e φ z - e ^ 2 * G φ z := ⟨_, fun z => rfl⟩
  have mr : Measurable r := by
    rw [funext hr]
    exact ((GrowBias.act_meas (k e) mu).sub mu).sub (mg.const_mul _)
  have br : ∀ z, |r z| ≤ (C₂ + C₃) * e ^ (2 + j) * wt (θ / 2) (e ^ 2) (V z) := fun z => by
    have a := h₂ e e0 k0 z
    have b := (h₃ e e0 k3 z).2
    have w0 := (wt_pos (θ := θ / 2) h0 (V0 z)).le
    have x : r z = (act (k e) (tr V e φ) z - (tr V e φ z + e ^ 2 * tr V e (G φ) z)) - e ^ 2 * (G φ z - tr V e (G φ) z) := by
      rw [hr]; ring
    rw [x]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg h0.le]
    have pw : e ^ 4 ≤ e ^ (2 + j) := pow_le_pow_of_le_one e0.le e1 (by have := K.hj; omega)
    calc _ ≤ C₂ * e ^ (2 + j) * wt (θ / 2) (e ^ 2) (V z) + 1 * (C₃ * e ^ (2 + j) * wt (θ / 2) (e ^ 2) (V z)) := by
          gcongr; exact b.trans (by gcongr)
      _ = _ := by ring
  constructor
  · -- stationary laws
    intro μ hμ sμ
    have st := stat_wt K.cV V0 K.pV h0 c10 D0 ch (dr e e0 k1) sμ
    obtain ⟨iw, lw⟩ := of_lint mW W0 qD st
    have leC : D / c₁ ≤ C := by
      rw [hC]; nlinarith [mul_nonneg qD (by positivity : 0 ≤ 2 * A₁ + 1 + 2 * A₅ + (C₂ + C₃) + (C₄ + C₅))]
    obtain ⟨ig, -⟩ := mem1 (Q := μ) (Y := id) (V := V) (θ := θ) (h := e ^ 2) measurable_id mg C30 iw lw fun z =>
      (h₃ e e0 k3 z).1.trans (by gcongr; exact ww z)
    obtain ⟨ir, lr⟩ := mem1 (Q := μ) (Y := id) (V := V) (θ := θ) (h := e ^ 2) (A := (C₂ + C₃) * e ^ (2 + j)) measurable_id mr
      (by positivity) iw lw fun z => (br z).trans (by gcongr; exact ww z)
    refine ⟨st.trans (ENNReal.ofReal_le_ofReal leC), ig, ?_⟩
    have iu : Integrable (tr V e φ) μ := Integrable.of_bound mu.aestronglyMeasurable (A₁ * exp (θ / 2 / 2 / e ^ 2))
      (.of_forall fun z => (Real.norm_eq_abs _).trans_le (tr_bd e0 (by positivity) A10 hA₁ z))
    obtain ⟨ia, ea⟩ := stat_integral sμ mu (fun g hg z => by simp only [tr, K.pV g hg z, hφ.2 g hg z]) iu
    have z0 : ∫ z, r z ∂μ = -(e ^ 2 * ∫ z, G φ z ∂μ) := by
      have ig' : Integrable (G φ) μ := ig
      have i6 : Integrable (fun z => act (k e) (tr V e φ) z - tr V e φ z) μ := ia.sub iu
      simp only [hr]
      rw [integral_sub i6 (ig'.const_mul _), integral_sub ia iu, ea, integral_const_mul]; ring
    change |∫ z, r z ∂μ| ≤ _ at lr
    rw [z0, abs_neg, abs_mul, abs_of_nonneg h0.le, pj] at lr
    have : e ^ 2 * |∫ z, G φ z ∂μ| ≤ e ^ 2 * ((C₂ + C₃) * (D / c₁) * e ^ j) := by linarith
    refine (le_of_mul_le_mul_left this h0).trans ?_
    gcongr
    rw [hC]
    nlinarith [mul_nonneg qD (by positivity : 0 ≤ 2 * A₁ + 2 + 2 * A₅ + (C₄ + C₅)),
      (by positivity : 0 ≤ 2 * A₁ + 2 + 2 * A₅ + (C₂ + C₃) + (C₄ + C₅))]
  · -- averages along a chain
    intro Ω m0 Q _ ℱ x p₀ hc B₀ B1 hB n hn
    have B00 : 0 ≤ B₀ := by linarith
    obtain ⟨M, hM⟩ : ∃ M, M = B₀ + D / c₁ := ⟨_, rfl⟩
    have M1 : 1 ≤ M := by rw [hM]; linarith
    have mom : ∀ i, Integrable (fun o => wt θ (e ^ 2) (V (x i o))) Q ∧ ∫ o, wt θ (e ^ 2) (V (x i o)) ∂Q ≤ M := fun i => by
      have := drift_chain mW W0 c10 D0 h0 ch.le (dr e e0 k1) hc B00 hB i
      rw [← hM] at this
      exact of_lint (mW.comp (meas hc i)) (fun o => W0 _) (by linarith) this
    have a1 := fun i => mem2 (meas hc i) mu A10 h0 V0 (mom i).1 (mom i).2 (tr_le V0 e0 (by positivity) A10 hA₁)
    have a2 := fun i => mem2 (meas hc i) mr (by positivity) h0 V0 (mom i).1 (mom i).2 br
    have mt := tr_meas mV mψ e
    have a5 := fun i => mem1 (meas hc i) mt A50 (mom i).1 (mom i).2 (tr_le V0 e0 θ0.le A50 hA₅)
    obtain ⟨L, bd⟩ := mse hc mu (fun i => (a1 i).1) (F := G φ) (r := r) (β := 0) h0
      (fun z => by change act (k e) (tr V e φ) z - tr V e φ z = _; rw [hr]; ring) (fun i => (a2 i).1) hn
    refine ⟨L, bd.trans ?_⟩
    -- the variances
    have pt : ∀ z, vc (k e) (tr V e φ) z ≤ (e ^ 2 * Z + (C₄ + C₅) * e ^ (2 + j) * wt θ (e ^ 2) (V z)) +
        (act (k e) (tr V e ψ) z - tr V e ψ z) := fun z => by
      have a := (abs_le.mp (h₄ e e0 k0 z)).2
      have b := (abs_le.mp (h₅ e e0 k0 z)).1
      simp only [hΘ] at a
      have t : tr V e Θ z ≤ Z + tr V e (G ψ) z := by
        unfold tr
        split_ifs
        · rw [hψ, ← hZ]; linarith
        · rw [hZ]; linarith
      have := mul_le_mul_of_nonneg_left t h0.le
      linarith
    have v1 : ∀ i, ∫ o, vc (k e) (tr V e φ) (x i o) ∂Q ≤ e ^ 2 * Z + (C₄ + C₅) * e ^ (2 + j) * M +
        (∫ o, tr V e ψ (x (i + 1) o) ∂Q - ∫ o, tr V e ψ (x i o) ∂Q) := fun i => by
      have mn := mean_next hc i mt (a5 (i + 1)).1
      have i1 : Integrable (fun o => act (k e) (tr V e ψ) (x i o)) Q := mn.1
      have q1 : ∫ o, tr V e ψ (x (i + 1) o) ∂Q = ∫ o, act (k e) (tr V e ψ) (x i o) ∂Q := mn.2
      have i2 := (inc_sq hc i mu (a1 (i + 1)).1).1
      have i3 : Integrable (fun o => (C₄ + C₅) * e ^ (2 + j) * wt θ (e ^ 2) (V (x i o))) Q := (mom i).1.const_mul _
      have i4 : Integrable (fun o => act (k e) (tr V e ψ) (x i o) - tr V e ψ (x i o)) Q := i1.sub (a5 i).1
      have i5 : Integrable (fun o => e ^ 2 * Z + (C₄ + C₅) * e ^ (2 + j) * wt θ (e ^ 2) (V (x i o))) Q :=
        (integrable_const _).add i3
      refine (integral_mono i2 (i5.add i4) fun o => pt _).trans ?_
      have s1 : ∫ o, ((e ^ 2 * Z + (C₄ + C₅) * e ^ (2 + j) * wt θ (e ^ 2) (V (x i o))) +
          (act (k e) (tr V e ψ) (x i o) - tr V e ψ (x i o))) ∂Q = e ^ 2 * Z +
          (C₄ + C₅) * e ^ (2 + j) * ∫ o, wt θ (e ^ 2) (V (x i o)) ∂Q +
          (∫ o, tr V e ψ (x (i + 1) o) ∂Q - ∫ o, tr V e ψ (x i o) ∂Q) := by
        rw [integral_add i5 i4, integral_add (integrable_const _) i3, integral_sub i1 (a5 i).1, integral_const,
          probReal_univ, one_smul, integral_const_mul, q1]
      refine (le_of_eq s1).trans ?_
      gcongr; exact (mom i).2
    have S : ∑ i ∈ range n, ∫ o, vc (k e) (tr V e φ) (x (i + 1) o) ∂Q ≤
        n * e ^ 2 * Z + 2 * A₅ * M + n * e ^ 2 * ((C₄ + C₅) * e ^ j * M) := by
      refine (sum_le_sum fun i _ => v1 (i + 1)).trans ?_
      rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
        sum_range_sub (fun i => ∫ o, tr V e ψ (x (i + 1) o) ∂Q) n, pj]
      have b1 := (abs_le.mp (a5 (n + 1)).2).2
      have b2 := (abs_le.mp (a5 (0 + 1)).2).1
      linarith
    have n0 : (0 : ℝ) < n := by exact_mod_cast hn
    have n3 : nm Q (fun o => ∑ i ∈ range n, r (x (i + 1) o)) ≤ n * e ^ 2 * ((C₂ + C₃) * e ^ j * √M) := by
      refine (nm_sum (f := fun i o => r (x (i + 1) o)) (fun i => (a2 (i + 1)).1) (fun i => (a2 (i + 1)).2) n).trans
        (le_of_eq ?_)
      rw [pj]; ring
    rw [← hZ]
    refine (parts (T := n * e ^ 2) (M := M) (Θ := Z) (δ := e ^ j) (A₁ := A₁) (A₅ := A₅) (B₁ := C₂ + C₃) (B₂ := C₄ + C₅)
      (by positivity) M1 (hZ ▸ Θ0) δ0 A10 A50 (by positivity) (by positivity) (a1 (n + 1)).2 (a1 1).2 n3 S).trans ?_
    refine add_le_add le_rfl ?_
    have q0 : 0 ≤ 1 / (n * e ^ 2) + e ^ j := by positivity
    have Mb : M ≤ (1 + D / c₁) * B₀ := by rw [hM]; nlinarith
    calc _ ≤ (2 * A₁ + 2 + 2 * A₅ + (C₂ + C₃) + (C₄ + C₅)) * ((1 + D / c₁) * B₀ * (1 / (n * e ^ 2) + e ^ j)) := by gcongr
      _ = _ := by rw [hC]; ring

end RTS.StrnMean
