import RTS.Optimality.FrictionMatrix.FrictionMatrixNoiseIntegrals
import RTS.Directional.MiniBatchBias.LogisticRegressionBias

/-!
# Small coefficients of the derivatives of one step (paper: `lem:friction-matrix`)

The derivative of one step is the identity plus small terms: `h α(x)`, `h β(x) v`, `√h β(x) ζ` with bounded smooth `α`, `β`, and sums and
products of such terms. `Sm` is the class of these terms. It is closed under derivatives in the state. With `x = h (1 + |v|)`:
* `Sm.size`: `|c| ≤ C ρ exp (C ρ)` with `ρ = √h |ζ| + x`;
* `Sm.sq`: `E c² ≤ C (h + x²) exp (C x)`;
* `Sm.mean`: `|E c| ≤ C x exp (C x)`, because the term of order `√h` is linear in the noise.
* `Sm.err`: `|E [c g]| ≤ C exp (C x) (x |E g| + (√h + x) sd g)` for every function `g` of the noise.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.FricCoef

open FricLight LogisticBias
open CutSharp (BD)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- **Small coefficients.** -/
inductive Sm : (ℝ → E × E → F → ℝ) → Prop
  | drift {α : E → ℝ} (hα : BD α) : Sm fun h z _ => h * α z.1
  | vel {β : E → E →L[ℝ] ℝ} (hβ : BD β) : Sm fun h z _ => h * β z.1 z.2
  | noise {β : E → F →L[ℝ] ℝ} (hβ : BD β) : Sm fun h z ζ => √h * β z.1 ζ
  | add {c d : ℝ → E × E → F → ℝ} (hc : Sm c) (hd : Sm d) : Sm fun h z ζ => c h z ζ + d h z ζ
  | mul {c d : ℝ → E × E → F → ℝ} (hc : Sm c) (hd : Sm d) : Sm fun h z ζ => c h z ζ * d h z ζ
  | smul (r : ℝ) {c : ℝ → E × E → F → ℝ} (hc : Sm c) : Sm fun h z ζ => r * c h z ζ

/-- The size of a small coefficient. -/
noncomputable def rh (h : ℝ) (z : E × E) (ζ : F) : ℝ := √h * ‖ζ‖ + h * (1 + ‖z.2‖)

theorem rh_nonneg {h : ℝ} (h0 : 0 ≤ h) (z : E × E) (ζ : F) : 0 ≤ rh h z ζ := by unfold rh; positivity

/-- The derivative of a function of the position. -/
theorem fst_deriv {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {β : E → G} (hβ : BD β) (z : E × E) :
    HasFDerivAt (fun z : E × E => β z.1) ((fderiv ℝ β z.1).comp (ContinuousLinearMap.fst ℝ E E)) z :=
  HasFDerivAt.comp z ((hβ.1.differentiable (by simp)).differentiableAt.hasFDerivAt) (hasFDerivAt_fst (𝕜 := ℝ) (p := z))

namespace Sm

variable {c d : ℝ → E × E → F → ℝ}

theorem zero : Sm fun (_ : ℝ) (_ : E × E) (_ : F) => (0 : ℝ) := by
  have := Sm.drift (F := F) (BD.const (E := E) (0 : ℝ))
  simpa using this

theorem ite (p : Prop) [Decidable p] (hc : Sm c) : Sm fun h z ζ => if p then c h z ζ else 0 := by
  split_ifs
  · exact hc
  · exact zero

theorem sum {ι : Type*} (u : Finset ι) {c : ι → ℝ → E × E → F → ℝ} (hc : ∀ i ∈ u, Sm (c i)) : Sm fun h z ζ => ∑ i ∈ u, c i h z ζ := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using zero (E := E) (F := F)
  | insert a u ha ih =>
    simp only [sum_insert ha]
    exact (hc a (mem_insert_self a u)).add (ih fun i hi => hc i (mem_insert_of_mem hi))

theorem smooth (hc : Sm c) (h : ℝ) (ζ : F) : ContDiff ℝ ∞ fun z => c h z ζ := by
  induction hc with
  | drift hα => exact contDiff_const.mul (hα.1.comp contDiff_fst)
  | vel hβ => exact contDiff_const.mul ((hβ.1.comp contDiff_fst).clm_apply contDiff_snd)
  | noise hβ => exact contDiff_const.mul ((hβ.1.comp contDiff_fst).clm_apply contDiff_const)
  | add _ _ ha hb => exact ha.add hb
  | mul _ _ ha hb => exact ha.mul hb
  | smul r _ ha => exact contDiff_const.mul ha

theorem cont (hc : Sm c) (h : ℝ) (z : E × E) : Continuous (c h z) := by
  induction hc with
  | drift hα => exact continuous_const
  | vel hβ => exact continuous_const
  | noise hβ => exact continuous_const.mul (ContinuousLinearMap.continuous _)
  | add _ _ ha hb => exact ha.add hb
  | mul _ _ ha hb => exact ha.mul hb
  | smul r _ ha => exact continuous_const.mul ha

/-- **The class is closed under derivatives.** -/
theorem deriv (hc : Sm c) (e : E × E) : Sm fun h z ζ => fderiv ℝ (fun z => c h z ζ) z e := by
  have df : ∀ {c : ℝ → E × E → F → ℝ}, Sm c → ∀ h ζ z, DifferentiableAt ℝ (fun z => c h z ζ) z := fun hc h ζ z =>
    ((hc.smooth h ζ).differentiable (by simp)).differentiableAt
  induction hc with
  | @drift α hα =>
    have k := Sm.drift (F := F) ((bd_fderiv hα).clm (ContinuousLinearMap.apply ℝ ℝ e.1))
    convert k using 4 with h z ζ
    rw [((fst_deriv hα z).const_mul h).fderiv]; simp
  | @vel β hβ =>
    have k := (Sm.vel (F := F) ((bd_fderiv hβ).clm (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) e.1))).add
      (Sm.drift (F := F) (hβ.clm (ContinuousLinearMap.apply ℝ ℝ e.2)))
    convert k using 4 with h z ζ
    rw [(((fst_deriv hβ z).clm_apply (hasFDerivAt_snd (𝕜 := ℝ) (p := z))).const_mul h).fderiv]
    simp; ring
  | @noise β hβ =>
    have k := Sm.noise ((bd_fderiv hβ).clm (ContinuousLinearMap.apply ℝ (F →L[ℝ] ℝ) e.1))
    convert k using 4 with h z ζ
    rw [(((fst_deriv hβ z).clm_apply (hasFDerivAt_const ζ z)).const_mul (√h)).fderiv]
    simp
  | @add c d hc hd ha hb =>
    convert ha.add hb using 4 with h z ζ
    have k : HasFDerivAt (fun z => c h z ζ + d h z ζ) _ z := (df hc h ζ z).hasFDerivAt.add (df hd h ζ z).hasFDerivAt
    change fderiv ℝ (fun z => c h z ζ + d h z ζ) z e = _
    rw [k.fderiv]; rfl
  | @mul c d hc hd ha hb =>
    convert (hc.mul hb).add (hd.mul ha) using 4 with h z ζ
    have k : HasFDerivAt (fun z => c h z ζ * d h z ζ) _ z := (df hc h ζ z).hasFDerivAt.mul (df hd h ζ z).hasFDerivAt
    change fderiv ℝ (fun z => c h z ζ * d h z ζ) z e = _
    rw [k.fderiv]; rfl
  | @smul r c hc ha =>
    convert ha.smul r using 4 with h z ζ
    rw [((df hc h ζ z).hasFDerivAt.const_mul r).fderiv]; rfl

/-- The size. -/
theorem size (hc : Sm c) : ∃ C, 0 ≤ C ∧ ∀ h z ζ, 0 ≤ h → h ≤ 1 → |c h z ζ| ≤ C * rh h z ζ * exp (C * rh h z ζ) := by
  have base : ∀ {a C ρ : ℝ}, 0 ≤ C → 0 ≤ ρ → a ≤ C * ρ → a ≤ C * ρ * exp (C * ρ) := fun hC hρ h =>
    h.trans (le_mul_of_one_le_right (by positivity) (one_le_exp (by positivity)))
  induction hc with
  | drift hα =>
    obtain ⟨C, C0, hC⟩ := hα.bound
    refine ⟨C, C0, fun h z ζ h0 _ => base C0 (rh_nonneg h0 z ζ) ?_⟩
    rw [abs_mul, abs_of_nonneg h0, rh, mul_comm]
    have h1 : h * 1 ≤ √h * ‖ζ‖ + h * (1 + ‖z.2‖) := by
      have : 0 ≤ √h * ‖ζ‖ := by positivity
      have : 0 ≤ h * ‖z.2‖ := by positivity
      linarith
    rw [mul_one] at h1
    exact mul_le_mul (hC z.1) h1 h0 C0
  | vel hβ =>
    obtain ⟨C, C0, hC⟩ := hβ.bound
    refine ⟨C, C0, fun h z ζ h0 _ => base C0 (rh_nonneg h0 z ζ) ?_⟩
    rw [abs_mul, abs_of_nonneg h0, rh]
    have h1 := (hβ.1 |> fun _ => (ContinuousLinearMap.le_opNorm _ z.2).trans (mul_le_mul_of_nonneg_right (hC z.1) (norm_nonneg z.2)))
    rw [Real.norm_eq_abs] at h1
    have : 0 ≤ C * (√h * ‖ζ‖) := by positivity
    have : 0 ≤ C * h := by positivity
    linarith [mul_le_mul_of_nonneg_left h1 h0]
  | noise hβ =>
    obtain ⟨C, C0, hC⟩ := hβ.bound
    refine ⟨C, C0, fun h z ζ h0 _ => base C0 (rh_nonneg h0 z ζ) ?_⟩
    rw [abs_mul, abs_of_nonneg (sqrt_nonneg h), rh]
    have h1 := (ContinuousLinearMap.le_opNorm _ ζ).trans (mul_le_mul_of_nonneg_right (hC z.1) (norm_nonneg ζ))
    rw [Real.norm_eq_abs] at h1
    have : 0 ≤ C * (h * (1 + ‖z.2‖)) := by positivity
    linarith [mul_le_mul_of_nonneg_left h1 (sqrt_nonneg h)]
  | add _ _ ha hb =>
    obtain ⟨A, A0, hA⟩ := ha
    obtain ⟨B, B0, hB⟩ := hb
    refine ⟨A + B, by positivity, fun h z ζ h0 h1 => ?_⟩
    have ρ0 := rh_nonneg h0 z ζ
    have e1 : exp (A * rh h z ζ) ≤ exp ((A + B) * rh h z ζ) := by gcongr; linarith
    have e2 : exp (B * rh h z ζ) ≤ exp ((A + B) * rh h z ζ) := by gcongr; linarith
    calc _ ≤ A * rh h z ζ * exp (A * rh h z ζ) + B * rh h z ζ * exp (B * rh h z ζ) :=
          (abs_add_le _ _).trans (add_le_add (hA h z ζ h0 h1) (hB h z ζ h0 h1))
      _ ≤ A * rh h z ζ * exp ((A + B) * rh h z ζ) + B * rh h z ζ * exp ((A + B) * rh h z ζ) := by gcongr
      _ = _ := by ring
  | mul _ _ ha hb =>
    obtain ⟨A, A0, hA⟩ := ha
    obtain ⟨B, B0, hB⟩ := hb
    refine ⟨A * B + A + B + 1, by positivity, fun h z ζ h0 h1 => ?_⟩
    obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = rh h z ζ := ⟨_, rfl⟩
    have ρ0 : 0 ≤ ρ := hρ ▸ rh_nonneg h0 z ζ
    have hA := hA h z ζ h0 h1
    have hB := hB h z ζ h0 h1
    rw [← hρ] at hA hB ⊢
    have e3 : ρ ≤ exp ρ := by linarith [add_one_le_exp ρ]
    have AB : 0 ≤ A * B := by positivity
    rw [abs_mul]
    calc _ ≤ (A * ρ * exp (A * ρ)) * (B * ρ * exp (B * ρ)) := by gcongr
      _ = A * B * ρ * (exp (A * ρ) * exp (B * ρ)) * ρ := by ring
      _ ≤ A * B * ρ * (exp (A * ρ) * exp (B * ρ)) * exp ρ := by gcongr
      _ = A * B * ρ * exp ((A + B + 1) * ρ) := by
          have : exp ((A + B + 1) * ρ) = exp (A * ρ) * exp (B * ρ) * exp ρ := by rw [← exp_add, ← exp_add]; congr 1; ring
          rw [this]; ring
      _ ≤ _ := by gcongr <;> linarith
  | smul r _ ha =>
    obtain ⟨A, A0, hA⟩ := ha
    refine ⟨|r| * A + A, by positivity, fun h z ζ h0 h1 => ?_⟩
    have ρ0 := rh_nonneg h0 z ζ
    have rA : 0 ≤ |r| * A := by positivity
    rw [abs_mul]
    calc _ ≤ |r| * (A * rh h z ζ * exp (A * rh h z ζ)) := by gcongr; exact hA h z ζ h0 h1
      _ = |r| * A * rh h z ζ * exp (A * rh h z ζ) := by ring
      _ ≤ _ := by gcongr <;> linarith

/-- For a fixed step the coefficients are of slow growth. -/
theorem lg (hc : Sm c) {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) : Lg (c h) := by
  obtain ⟨C, C0, hC⟩ := hc.size
  refine Lg.of_exp (hc.cont h) (C := C + 1) (by positivity) fun z ζ => (hC h z ζ h0 h1).trans ?_
  have ρ0 := rh_nonneg h0 z ζ
  have s1 : √h ≤ 1 := sqrt_le_one.mpr h1
  have r1 : rh h z ζ ≤ 1 + ‖z‖ + ‖ζ‖ := by
    have a1 : √h * ‖ζ‖ ≤ 1 * ‖ζ‖ := by gcongr
    have a2 : h * (1 + ‖z.2‖) ≤ 1 * (1 + ‖z‖) := by gcongr; exact norm_snd_le z
    unfold rh; linarith
  have e3 : rh h z ζ ≤ exp (rh h z ζ) := by linarith [add_one_le_exp (rh h z ζ)]
  calc _ ≤ C * exp (rh h z ζ) * exp (C * rh h z ζ) := by gcongr
    _ = C * exp ((C + 1) * rh h z ζ) := by rw [mul_assoc, ← exp_add]; congr 2; ring
    _ ≤ _ := by gcongr; linarith

variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- The second moment. -/
theorem sq (hc : Sm c) : ∃ D, 0 ≤ D ∧ ∀ h z, 0 ≤ h → h ≤ 1 → ∫ ζ, c h z ζ ^ 2 ∂stdGaussian F ≤
    D * (h + (h * (1 + ‖z.2‖)) ^ 2) * exp (D * (h * (1 + ‖z.2‖))) := by
  obtain ⟨C, C0, hC⟩ := hc.size
  obtain ⟨D, D0, hD⟩ := mom (F := F) (C := 2 * C) (by positivity)
  refine ⟨C ^ 2 * D + 2 * C, by positivity, fun h z h0 h1 => ?_⟩
  obtain ⟨i, hI⟩ := hD h (h * (1 + ‖z.2‖)) h0 h1 (by positivity)
  have C2D : 0 ≤ C ^ 2 * D := by positivity
  have pt : ∀ ζ : F, c h z ζ ^ 2 ≤ C ^ 2 * ((√h * ‖ζ‖ + h * (1 + ‖z.2‖)) ^ 2 * exp (2 * C * (√h * ‖ζ‖ + h * (1 + ‖z.2‖)))) := fun ζ => by
    rw [← sq_abs]
    calc _ ≤ (C * rh h z ζ * exp (C * rh h z ζ)) ^ 2 := by gcongr; exact hC h z ζ h0 h1
      _ = C ^ 2 * (rh h z ζ ^ 2 * exp (C * rh h z ζ) ^ 2) := by ring
      _ = _ := by rw [← exp_nat_mul]; simp only [rh]; congr 3; push_cast; ring
  calc _ ≤ ∫ ζ : F, C ^ 2 * ((√h * ‖ζ‖ + h * (1 + ‖z.2‖)) ^ 2 * exp (2 * C * (√h * ‖ζ‖ + h * (1 + ‖z.2‖)))) ∂stdGaussian F := by
        refine integral_mono ?_ (i.const_mul _) pt
        have l := hc.lg h0 h1
        have := (l.mul l).int z
        simpa only [pow_two] using this
    _ = C ^ 2 * ∫ ζ : F, (√h * ‖ζ‖ + h * (1 + ‖z.2‖)) ^ 2 * exp (2 * C * (√h * ‖ζ‖ + h * (1 + ‖z.2‖))) ∂stdGaussian F := integral_const_mul _ _
    _ ≤ C ^ 2 * (D * (h + (h * (1 + ‖z.2‖)) ^ 2) * exp (2 * C * (h * (1 + ‖z.2‖)))) := by gcongr
    _ = C ^ 2 * D * (h + (h * (1 + ‖z.2‖)) ^ 2) * exp (2 * C * (h * (1 + ‖z.2‖))) := by ring
    _ ≤ _ := by gcongr <;> linarith

/-- **The mean is of first order in the step.** -/
theorem mean (hc : Sm c) : ∃ D, 0 ≤ D ∧ ∀ h z, 0 ≤ h → h ≤ 1 → |∫ ζ, c h z ζ ∂stdGaussian F| ≤
    D * (h * (1 + ‖z.2‖)) * exp (D * (h * (1 + ‖z.2‖))) := by
  have base : ∀ {a C x : ℝ}, 0 ≤ C → 0 ≤ x → a ≤ C * x → a ≤ C * x * exp (C * x) := fun hC hρ h =>
    h.trans (le_mul_of_one_le_right (by positivity) (one_le_exp (by positivity)))
  induction hc with
  | drift hα =>
    obtain ⟨C, C0, hC⟩ := hα.bound
    refine ⟨C, C0, fun h z h0 _ => base C0 (by positivity) ?_⟩
    rw [integral_const, probReal_univ, one_smul, abs_mul, abs_of_nonneg h0]
    have := hC z.1
    rw [Real.norm_eq_abs] at this
    have h3 : 0 ≤ C * (h * ‖z.2‖) := by positivity
    linarith [mul_le_mul_of_nonneg_left this h0]
  | vel hβ =>
    obtain ⟨C, C0, hC⟩ := hβ.bound
    refine ⟨C, C0, fun h z h0 _ => base C0 (by positivity) ?_⟩
    rw [integral_const, probReal_univ, one_smul, abs_mul, abs_of_nonneg h0]
    have h1 := (ContinuousLinearMap.le_opNorm _ z.2).trans (mul_le_mul_of_nonneg_right (hC z.1) (norm_nonneg z.2))
    rw [Real.norm_eq_abs] at h1
    have : 0 ≤ C * h := by positivity
    linarith [mul_le_mul_of_nonneg_left h1 h0]
  | @noise β hβ =>
    refine ⟨0, le_rfl, fun h z h0 _ => ?_⟩
    rw [integral_const_mul, integral_strongDual_stdGaussian]; simp
  | @add c d hc hd ha hb =>
    obtain ⟨A, A0, hA⟩ := ha
    obtain ⟨B, B0, hB⟩ := hb
    refine ⟨A + B, by positivity, fun h z h0 h1 => ?_⟩
    obtain ⟨x, hx⟩ : ∃ x, x = h * (1 + ‖z.2‖) := ⟨_, rfl⟩
    have x0 : 0 ≤ x := by rw [hx]; positivity
    have hA := hA h z h0 h1
    have hB := hB h z h0 h1
    rw [← hx] at hA hB ⊢
    rw [integral_add ((hc.lg h0 h1).int z) ((hd.lg h0 h1).int z)]
    have e1 : exp (A * x) ≤ exp ((A + B) * x) := by gcongr; linarith
    have e2 : exp (B * x) ≤ exp ((A + B) * x) := by gcongr; linarith
    calc _ ≤ A * x * exp (A * x) + B * x * exp (B * x) := (abs_add_le _ _).trans (add_le_add hA hB)
      _ ≤ A * x * exp ((A + B) * x) + B * x * exp ((A + B) * x) := by gcongr
      _ = _ := by ring
  | @mul c d hc hd _ _ =>
    obtain ⟨A, A0, hA⟩ := hc.sq
    obtain ⟨B, B0, hB⟩ := hd.sq
    refine ⟨A + B + 1, by positivity, fun h z h0 h1 => ?_⟩
    have hA := hA h z h0 h1
    have hB := hB h z h0 h1
    obtain ⟨x, hx⟩ : ∃ x, x = h * (1 + ‖z.2‖) := ⟨_, rfl⟩
    have hhx : h ≤ x := by rw [hx]; nlinarith [norm_nonneg z.2, mul_nonneg h0 (norm_nonneg z.2)]
    have x0 : 0 ≤ x := h0.trans hhx
    rw [← hx] at hA hB ⊢
    have l1 := hc.lg h0 h1
    have l2 := hd.lg h0 h1
    have i1 := (l1.mul l1).int z
    have i2 := (l2.mul l2).int z
    have i := (l1.mul l2).int z
    simp only [← pow_two] at i1 i2
    have y : |∫ ζ, c h z ζ * d h z ζ ∂stdGaussian F| ≤ (∫ ζ, c h z ζ ^ 2 ∂stdGaussian F + ∫ ζ, d h z ζ ^ 2 ∂stdGaussian F) / 2 := by
      rw [← integral_add i1 i2, ← integral_div]
      refine (abs_integral_le_integral_abs).trans (integral_mono i.abs ((i1.add i2).div_const 2) fun ζ => ?_)
      simp only [abs_mul]
      nlinarith [sq_nonneg (|c h z ζ| - |d h z ζ|), sq_abs (c h z ζ), sq_abs (d h z ζ)]
    have e3 : x ^ 2 ≤ x * exp x := by rw [pow_two]; gcongr; linarith [add_one_le_exp x]
    have e4 : h + x ^ 2 ≤ 2 * x * exp x := by
      have : x * 1 ≤ x * exp x := by gcongr; exact one_le_exp x0
      linarith
    have m : ∀ {D : ℝ}, 0 ≤ D → D ≤ A + B → D * (h + x ^ 2) * exp (D * x) ≤ D * (2 * x) * exp ((A + B + 1) * x) := fun {D} D0 hD => by
      calc _ ≤ D * (2 * x * exp x) * exp ((A + B) * x) := by gcongr
        _ = D * (2 * x) * (exp x * exp ((A + B) * x)) := by ring
        _ = _ := by rw [← exp_add]; congr 2; ring
    have mA := m A0 (by linarith)
    have mB := m B0 (by linarith)
    have p : 0 ≤ x * exp ((A + B + 1) * x) := by positivity
    linarith
  | @smul r c hc ha =>
    obtain ⟨A, A0, hA⟩ := ha
    refine ⟨|r| * A + A, by positivity, fun h z h0 h1 => ?_⟩
    have rA : 0 ≤ |r| * A := by positivity
    have x0 : 0 ≤ h * (1 + ‖z.2‖) := by positivity
    rw [integral_const_mul, abs_mul]
    calc _ ≤ |r| * (A * (h * (1 + ‖z.2‖)) * exp (A * (h * (1 + ‖z.2‖)))) := by gcongr; exact hA h z h0 h1
      _ = |r| * A * (h * (1 + ‖z.2‖)) * exp (A * (h * (1 + ‖z.2‖))) := by ring
      _ ≤ _ := by gcongr <;> linarith

/-- **The error made by a small coefficient.** The fluctuation of `G` enters with the factor `√h`, its mean with the factor `h`. -/
theorem err (hc : Sm c) : ∃ C, 0 ≤ C ∧ ∀ h z, 0 ≤ h → h ≤ 1 → ∀ G : F → ℝ, MemLp G 2 (stdGaussian F) →
    |∫ ζ, c h z ζ * G ζ ∂stdGaussian F| ≤ C * exp (C * (h * (1 + ‖z.2‖))) * (h * (1 + ‖z.2‖) * |∫ ζ, G ζ ∂stdGaussian F| +
      (√h + h * (1 + ‖z.2‖)) * √(∫ ζ, (G ζ - ∫ ζ, G ζ ∂stdGaussian F) ^ 2 ∂stdGaussian F)) := by
  obtain ⟨A, A0, hA⟩ := hc.mean
  obtain ⟨B, B0, hB⟩ := hc.sq
  refine ⟨A + B + 1, by positivity, fun h z h0 h1 G hG => ?_⟩
  have hA := hA h z h0 h1
  have hB := hB h z h0 h1
  obtain ⟨x, hx⟩ : ∃ x, x = h * (1 + ‖z.2‖) := ⟨_, rfl⟩
  have x0 : 0 ≤ x := by rw [hx]; positivity
  rw [← hx] at hA hB ⊢
  obtain ⟨m, hm⟩ : ∃ m, m = ∫ ζ, G ζ ∂stdGaussian F := ⟨_, rfl⟩
  rw [← hm]
  have lc : MemLp (c h z) 2 (stdGaussian F) := (hc.lg h0 h1).memLp z
  have lG : MemLp (fun ζ => G ζ - m) 2 (stdGaussian F) := hG.sub (memLp_const m)
  obtain ⟨i1, k1⟩ := GapSmall.cs lc lG
  have ic := (hc.lg h0 h1).int z
  have e : ∫ ζ, c h z ζ * G ζ ∂stdGaussian F = (∫ ζ, c h z ζ ∂stdGaussian F) * m + ∫ ζ, c h z ζ * (G ζ - m) ∂stdGaussian F := by
    rw [← integral_mul_const, ← integral_add (ic.mul_const m) i1]
    exact integral_congr_ae (.of_forall fun ζ => by simp only; ring)
  have s0 := sqrt_nonneg h
  have s2 : √h ^ 2 = h := sq_sqrt h0
  have r : √(∫ ζ, c h z ζ ^ 2 ∂stdGaussian F) ≤ (B + 1) * (√h + x) * exp (B * x) := by
    refine sqrt_le_iff.mpr ⟨by positivity, hB.trans ?_⟩
    have e1 : 1 ≤ exp (B * x) := one_le_exp (by positivity)
    have e2 : h + x ^ 2 ≤ (√h + x) ^ 2 := by nlinarith [mul_nonneg s0 x0]
    have e3 : B ≤ (B + 1) ^ 2 := by nlinarith
    calc _ ≤ (B + 1) ^ 2 * (√h + x) ^ 2 * (exp (B * x) * exp (B * x)) := by
          gcongr; exact le_mul_of_one_le_left (exp_pos _).le e1
      _ = _ := by ring
  have a1 : exp (A * x) ≤ exp ((A + B + 1) * x) := by gcongr; linarith
  have a2 : exp (B * x) ≤ exp ((A + B + 1) * x) := by gcongr; linarith
  have d0 := sqrt_nonneg (∫ ζ, (G ζ - m) ^ 2 ∂stdGaussian F)
  have m0 := abs_nonneg m
  rw [e]
  calc _ ≤ A * x * exp (A * x) * |m| + (B + 1) * (√h + x) * exp (B * x) * √(∫ ζ, (G ζ - m) ^ 2 ∂stdGaussian F) := by
        refine (abs_add_le _ _).trans (add_le_add ?_ (k1.trans ?_))
        · rw [abs_mul]; gcongr
        · gcongr
    _ ≤ (A + B + 1) * x * exp ((A + B + 1) * x) * |m| +
        (A + B + 1) * (√h + x) * exp ((A + B + 1) * x) * √(∫ ζ, (G ζ - m) ^ 2 ∂stdGaussian F) := by
        gcongr <;> linarith
    _ = _ := by ring

/-- The error made by finitely many small coefficients, with a scale `r`. -/
theorem err_sum {K : Type*} [Fintype K] {c : K → ℝ → E × E → F → ℝ} (hc : ∀ k, Sm (c k)) : ∃ C, 0 ≤ C ∧
    ∀ h z, 0 ≤ h → h ≤ 1 → ∀ (G : K → F → ℝ) (r X S : ℝ), 0 ≤ r → 0 ≤ S → (∀ k, MemLp (G k) 2 (stdGaussian F)) →
      (∀ k, r * |∫ ζ, G k ζ ∂stdGaussian F| ≤ X) →
      (∀ k, r ^ 2 * ∫ ζ, (G k ζ - ∫ ζ, G k ζ ∂stdGaussian F) ^ 2 ∂stdGaussian F ≤ S ^ 2) →
      r * |∫ ζ, ∑ k, c k h z ζ * G k ζ ∂stdGaussian F| ≤
        C * exp (C * (h * (1 + ‖z.2‖))) * (h * (1 + ‖z.2‖) * X + (√h + h * (1 + ‖z.2‖)) * S) := by
  choose C C0 hC using fun k => (hc k).err
  refine ⟨∑ k, C k, sum_nonneg fun k _ => C0 k, fun h z h0 h1 G r X S r0 S0 lG hX hS => ?_⟩
  have hC := fun k => hC k h z h0 h1 (G k) (lG k)
  obtain ⟨x, hx⟩ : ∃ x, x = h * (1 + ‖z.2‖) := ⟨_, rfl⟩
  have x0 : 0 ≤ x := by rw [hx]; positivity
  rw [← hx] at hC ⊢
  have s0 := sqrt_nonneg h
  have i : ∀ k, Integrable (fun ζ => c k h z ζ * G k ζ) (stdGaussian F) := fun k =>
    (GapSmall.cs (((hc k).lg h0 h1).memLp z) (lG k)).1
  rw [integral_finsetSum _ fun k _ => i k]
  have one : ∀ k, r * |∫ ζ, c k h z ζ * G k ζ ∂stdGaussian F| ≤ C k * exp ((∑ k, C k) * x) * (x * X + (√h + x) * S) := fun k => by
    have k1 := mul_le_mul_of_nonneg_left (hC k) r0
    refine k1.trans ?_
    have q : r * √(∫ ζ, (G k ζ - ∫ ζ, G k ζ ∂stdGaussian F) ^ 2 ∂stdGaussian F) ≤ S := by
      refine abs_le_of_sq_le_sq' ?_ S0 |>.2
      rw [mul_pow, sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]; exact hS k
    have Ck : C k ≤ ∑ k, C k := single_le_sum (f := C) (fun k _ => C0 k) (mem_univ k)
    have c0 := C0 k
    have X0 : 0 ≤ X := (mul_nonneg r0 (abs_nonneg _)).trans (hX k)
    calc _ = C k * exp (C k * x) * (x * (r * |∫ ζ, G k ζ ∂stdGaussian F|) +
          (√h + x) * (r * √(∫ ζ, (G k ζ - ∫ ζ, G k ζ ∂stdGaussian F) ^ 2 ∂stdGaussian F))) := by ring
      _ ≤ C k * exp ((∑ k, C k) * x) * (x * X + (√h + x) * S) := by gcongr; exact hX k
  calc _ ≤ ∑ k, r * |∫ ζ, c k h z ζ * G k ζ ∂stdGaussian F| := by
        rw [← mul_sum]; gcongr; exact abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, C k * exp ((∑ k, C k) * x) * (x * X + (√h + x) * S) := sum_le_sum fun k _ => one k
    _ = _ := by rw [← sum_mul, ← sum_mul]

end Sm

end RTS.FricCoef
