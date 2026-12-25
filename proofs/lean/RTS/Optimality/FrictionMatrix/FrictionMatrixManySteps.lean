import RTS.Optimality.FrictionMatrix.FrictionMatrixFamilies

/-!
# One step, and the product of many steps (paper: `lem:friction-matrix`)

* `grow`: if a sequence of functions satisfies `f_{m+1}(z) ≤ exp (C h (1 + |v|)) E f_m(z')`, then a time of length `m h` costs a factor that does not
  depend on the step `h`. This uses the energy of the chain.
* `err_mat`: the error made by a matrix of small coefficients, with one scale for each row.
* `absorb`: such an error is absorbed by a small part of the variance, up to the factor `exp (C h (1 + |v|))`.
* `keep_step`: the sum of the squares of a family after one step.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.FricOne

open FricDefs FricLight FricCoef FricChain FricJet StepExpansion

/-- **Absorption.** `X` is the size of the means, `S` the size of the fluctuations and `T` the size of the error. -/
theorem absorb {K C₀ L δ : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C₀) (hL : 0 < L) (hδ : 0 < δ) : ∃ C, 0 ≤ C ∧ ∀ h x X S T P G N : ℝ, 0 ≤ h → h ≤ x →
    0 ≤ X → 0 ≤ S → 0 ≤ T → T ≤ C₀ * exp (C₀ * x) * (x * X + (√h + x) * S) → P + δ * S ^ 2 ≤ G → X ^ 2 + S ^ 2 ≤ L * G →
      N ≤ P + K * (X * T + T ^ 2) → N ≤ exp (C * x) * G := by
  obtain ⟨B, hB⟩ : ∃ B, B = 2 * K * C₀ + (K * C₀) ^ 2 / (4 * δ) + 4 * K * C₀ ^ 2 := ⟨_, rfl⟩
  have B0 : 0 ≤ B := by rw [hB]; positivity
  refine ⟨B * L + 2 * C₀ + 1, by positivity, fun h x X S T P G N h0 hx hX hS hT0 hT hP hG hN => ?_⟩
  have x0 : 0 ≤ x := h0.trans hx
  have G0 : 0 ≤ G := by
    by_contra! g
    linarith [mul_neg_of_pos_of_neg hL g, sq_nonneg X, sq_nonneg S]
  obtain ⟨e, he⟩ : ∃ e, e = exp (C₀ * x) := ⟨_, rfl⟩
  have e1 : 1 ≤ e := by rw [he]; exact one_le_exp (by positivity)
  obtain ⟨c, hc⟩ : ∃ c, c = C₀ * e := ⟨_, rfl⟩
  have c0 : 0 ≤ c := by rw [hc]; positivity
  rw [← he, ← hc] at hT
  have s0 := sqrt_nonneg h
  have s2 : √h ^ 2 = h := sq_sqrt h0
  have t1 : X * T ≤ c * x * X ^ 2 + c * √h * (X * S) + c * x * (X * S) := by
    calc _ ≤ X * (c * (x * X + (√h + x) * S)) := by gcongr
      _ = _ := by ring
  have t2 : T ^ 2 ≤ 4 * c ^ 2 * (x + x ^ 2) * (X ^ 2 + S ^ 2) := by
    have a1 : (√h + x) ^ 2 ≤ 2 * (x + x ^ 2) := by nlinarith [sq_nonneg (√h - x)]
    have a2 : (x * X + (√h + x) * S) ^ 2 ≤ 2 * (x * X) ^ 2 + 2 * ((√h + x) * S) ^ 2 := by nlinarith [sq_nonneg (x * X - (√h + x) * S)]
    have a3 : ((√h + x) * S) ^ 2 ≤ 2 * (x + x ^ 2) * S ^ 2 := by rw [mul_pow]; gcongr
    have a4 : (x * X) ^ 2 ≤ (x + x ^ 2) * X ^ 2 := by rw [mul_pow]; gcongr; linarith
    have a5 : 0 ≤ (x + x ^ 2) * X ^ 2 := by positivity
    calc _ ≤ (c * (x * X + (√h + x) * S)) ^ 2 := by gcongr
      _ = c ^ 2 * (x * X + (√h + x) * S) ^ 2 := by ring
      _ ≤ c ^ 2 * (4 * (x + x ^ 2) * (X ^ 2 + S ^ 2)) := by gcongr; linarith
      _ = _ := by ring
  have t3 : K * (c * √h * (X * S)) ≤ δ * S ^ 2 + (K * c) ^ 2 / (4 * δ) * (x * (X ^ 2 + S ^ 2)) := by
    have a1 : K * (c * √h * (X * S)) = δ * S ^ 2 + (K * c * √h * X) ^ 2 / (4 * δ) - δ * (S - K * c * √h * X / (2 * δ)) ^ 2 := by
      field_simp; ring
    have a2 : 0 ≤ δ * (S - K * c * √h * X / (2 * δ)) ^ 2 := by positivity
    have a3 : (K * c * √h * X) ^ 2 / (4 * δ) = (K * c) ^ 2 / (4 * δ) * (h * X ^ 2) := by
      rw [mul_pow, mul_pow, s2]; ring
    have a4 : h * X ^ 2 ≤ x * (X ^ 2 + S ^ 2) := by gcongr; linarith [sq_nonneg S]
    have a5 := mul_le_mul_of_nonneg_left a4 (by positivity : 0 ≤ (K * c) ^ 2 / (4 * δ))
    linarith
  obtain ⟨w, hw⟩ : ∃ w, w = X ^ 2 + S ^ 2 := ⟨_, rfl⟩
  have w0 : 0 ≤ w := by rw [hw]; positivity
  rw [← hw] at t2 t3 hG
  have t4 : X * S ≤ w / 2 := by rw [hw]; nlinarith [sq_nonneg (X - S)]
  have t5 : X ^ 2 ≤ w := by rw [hw]; linarith [sq_nonneg S]
  obtain ⟨M, hM⟩ : ∃ M, M = exp ((2 * C₀ + 1) * x) := ⟨_, rfl⟩
  have eM : e ^ 2 * exp x = M := by rw [he, hM, ← exp_nat_mul, ← exp_add]; congr 1; push_cast; ring
  have x1 : 1 + x ≤ exp x := by linarith [add_one_le_exp x]
  have ex : 1 ≤ exp x := one_le_exp x0
  have M2 : e ^ 2 ≤ M := by rw [← eM]; exact le_mul_of_one_le_right (by positivity) ex
  have M1 : e ≤ M := (by nlinarith : e ≤ e ^ 2).trans M2
  have M3 : e ^ 2 * (1 + x) ≤ M := by rw [← eM]; gcongr
  have M4 : 1 ≤ M := e1.trans M1
  have br : 2 * K * c + (K * c) ^ 2 / (4 * δ) + 4 * K * c ^ 2 * (1 + x) ≤ B * M := by
    have b1 : 2 * K * c ≤ 2 * K * C₀ * M := by rw [hc, ← mul_assoc]; gcongr
    have b2 : (K * c) ^ 2 / (4 * δ) ≤ (K * C₀) ^ 2 / (4 * δ) * M := by
      calc _ = (K * C₀) ^ 2 / (4 * δ) * e ^ 2 := by rw [hc]; ring
        _ ≤ _ := by gcongr
    have b3 : 4 * K * c ^ 2 * (1 + x) ≤ 4 * K * C₀ ^ 2 * M := by
      calc _ = 4 * K * C₀ ^ 2 * (e ^ 2 * (1 + x)) := by rw [hc]; ring
        _ ≤ _ := by gcongr
    rw [hB]; linarith
  have key : K * (X * T + T ^ 2) ≤ δ * S ^ 2 + B * M * (x * w) := by
    have k1 := mul_le_mul_of_nonneg_left t1 hK
    have k2 := mul_le_mul_of_nonneg_left t2 hK
    have k3 : K * (c * x * (X * S)) ≤ K * (c * x * (w / 2)) := by gcongr
    have k4 : K * (c * x * X ^ 2) ≤ K * (c * x * w) := by gcongr
    have k5 : 0 ≤ K * c * (x * w) := by positivity
    have k6 := mul_le_mul_of_nonneg_right br (by positivity : 0 ≤ x * w)
    linarith
  have M0 : 0 ≤ M := zero_le_one.trans M4
  have fin : B * M * (x * w) ≤ B * M * (x * (L * G)) := by gcongr
  calc N ≤ G + B * M * (x * (L * G)) := by linarith
    _ = G * (1 + M * (B * L * x)) := by ring
    _ ≤ G * (M * exp (B * L * x)) := by
        gcongr
        have : B * L * x + 1 ≤ exp (B * L * x) := add_one_le_exp _
        nlinarith [mul_le_mul_of_nonneg_left this M0]
    _ = _ := by rw [hM, ← exp_add, mul_comm]; congr 2; ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  {U : E → ℝ} {s : E → E} {Q : E → F →L[ℝ] E} {R : E → E →L[ℝ] F} {S : ℕ → ℝ} {α ζ₀ : ℝ} {V : E × E → ℝ} {κ K c θ₀ h₀ : ℝ}

/-- The exponential moment of the energy after one step, as an integral. -/
theorem exp_int (H : Energy s Q V κ K c θ₀ h₀) {θ h : ℝ} (t0 : 0 ≤ θ) (t1 : θ ≤ θ₀) (h0 : 0 < h) (h1 : h ≤ h₀) (z : E × E) :
    Integrable (fun ζ => exp (θ * V (stQ s Q h z ζ))) (stdGaussian F) ∧
      ∫ ζ, exp (θ * V (stQ s Q h z ζ)) ∂stdGaussian F ≤ exp (θ * ((1 - κ * h) * V z + K * h)) := by
  have m : Continuous fun ζ => exp (θ * V (stQ s Q h z ζ)) := by
    have := H.cont.comp (st_cont s Q h z)
    exact continuous_exp.comp (continuous_const.mul this)
  have b := H.step θ t0 t1 h h0 h1 z
  have nn : 0 ≤ᵐ[stdGaussian F] fun ζ => exp (θ * V (stQ s Q h z ζ)) := .of_forall fun _ => (exp_pos _).le
  refine ⟨⟨m.aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal nn]
    exact b.trans_lt ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae nn m.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (exp_pos _).le b

/-- **Many steps.** If every step costs at most the factor `exp (C h (1 + |v|))`, then a time of length `m h` costs a factor that does not depend on
the step `h`. -/
theorem grow (H : Energy s Q V κ K c θ₀ h₀) {C θ : ℝ} (C0 : 0 ≤ C) (t0 : 0 < θ) (t1 : θ ≤ θ₀) : ∃ D, 0 ≤ D ∧ ∀ h, 0 < h → h ≤ h₀ →
    ∀ (f : ℕ → E × E → ℝ) (M : ℕ) (B : ℝ), 0 ≤ B → (∀ m z, 0 ≤ f m z) →
      (∀ m < M, ∀ z, f (m + 1) z ≤ exp (C * (h * (1 + ‖z.2‖))) * ∫ ζ, f m (stQ s Q h z ζ) ∂stdGaussian F) →
      (∀ z, f 0 z ≤ B * exp (θ * V z)) → ∀ m ≤ M, ∀ z, f m z ≤ B * exp (D * (m * h)) * exp (θ * V z) := by
  have κ0 := H.κ0
  have K0 := H.K0
  have c0 := H.c0
  obtain ⟨D₁, hD₁⟩ : ∃ D₁, D₁ = C + θ * κ + C ^ 2 * c / (4 * (θ * κ)) := ⟨_, rfl⟩
  have D0 : 0 ≤ D₁ := by rw [hD₁]; positivity
  have pt : ∀ z : E × E, C * (1 + ‖z.2‖) ≤ θ * κ * V z + D₁ := fun z => by
    have a1 : ‖z.2‖ ^ 2 ≤ c * (1 + V z) := (by gcongr; exact norm_snd_le z : ‖z.2‖ ^ 2 ≤ ‖z‖ ^ 2).trans (H.low z)
    have a2 : C * ‖z.2‖ = θ * κ / c * ‖z.2‖ ^ 2 + C ^ 2 * c / (4 * (θ * κ)) - θ * κ / c * (‖z.2‖ - C * c / (2 * (θ * κ))) ^ 2 := by
      field_simp; ring
    have a3 : 0 ≤ θ * κ / c * (‖z.2‖ - C * c / (2 * (θ * κ))) ^ 2 := by positivity
    have a4 := mul_le_mul_of_nonneg_left a1 (by positivity : 0 ≤ θ * κ / c)
    have a5 : θ * κ / c * (c * (1 + V z)) = θ * κ + θ * κ * V z := by field_simp
    rw [hD₁]; linarith
  refine ⟨D₁ + θ * K, by positivity, fun h h0 h1 f M B B0 f0 step init m => ?_⟩
  induction m with
  | zero => intro _ z; simpa using init z
  | succ m ih =>
    intro hm z
    have ih := ih (by omega)
    obtain ⟨i, I⟩ := exp_int H t0.le t1 h0 h1 z
    have b0 : 0 ≤ B * exp ((D₁ + θ * K) * (m * h)) := by positivity
    have a1 : ∫ ζ, f m (stQ s Q h z ζ) ∂stdGaussian F ≤ B * exp ((D₁ + θ * K) * (m * h)) * exp (θ * ((1 - κ * h) * V z + K * h)) := by
      refine (integral_mono_of_nonneg (.of_forall fun ζ => f0 m _) (i.const_mul _) (.of_forall fun ζ => ih _)).trans ?_
      rw [integral_const_mul]
      gcongr
    calc _ ≤ exp (C * (h * (1 + ‖z.2‖))) * (B * exp ((D₁ + θ * K) * (m * h)) * exp (θ * ((1 - κ * h) * V z + K * h))) :=
          (step m (by omega) z).trans (by gcongr)
      _ = B * exp (C * (h * (1 + ‖z.2‖)) + (D₁ + θ * K) * (m * h) + θ * ((1 - κ * h) * V z + K * h)) := by
          rw [exp_add, exp_add]; ring
      _ ≤ B * exp ((D₁ + θ * K) * ((m + 1 : ℕ) * h) + θ * V z) := by
          refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) B0
          push_cast
          linarith [mul_le_mul_of_nonneg_left (pt z) h0.le]
      _ = _ := by rw [exp_add]; ring

/-- The variance of a function of the noise. -/
noncomputable def vr (G : F → ℝ) : ℝ := ∫ ζ, (G ζ - ∫ ζ, G ζ ∂stdGaussian F) ^ 2 ∂stdGaussian F

omit [FiniteDimensional ℝ E] in
theorem vr_nonneg (G : F → ℝ) : 0 ≤ vr G := integral_nonneg fun _ => sq_nonneg _

theorem vr_eq {G : F → ℝ} (hG : MemLp G 2 (stdGaussian F)) : (∫ ζ, G ζ ∂stdGaussian F) ^ 2 + vr G = ∫ ζ, G ζ ^ 2 ∂stdGaussian F := by
  obtain ⟨m, hm⟩ : ∃ m, m = ∫ ζ, G ζ ∂stdGaussian F := ⟨_, rfl⟩
  have i1 : Integrable G (stdGaussian F) := hG.integrable (by norm_num)
  have i2 : Integrable (fun ζ => G ζ ^ 2) (stdGaussian F) := hG.integrable_sq
  have e : ∫ ζ, (G ζ - m) ^ 2 ∂stdGaussian F = ∫ ζ, G ζ ^ 2 ∂stdGaussian F - 2 * m * m + m ^ 2 := by
    have : (fun ζ => (G ζ - m) ^ 2) = fun ζ => G ζ ^ 2 - 2 * m * G ζ + m ^ 2 := by funext ζ; ring
    have j1 : Integrable (fun ζ => G ζ ^ 2 - 2 * m * G ζ) (stdGaussian F) := i2.sub (i1.const_mul _)
    rw [this, integral_add j1 (integrable_const _), integral_sub i2 (i1.const_mul _), integral_const_mul, ← hm]
    simp
  rw [vr, ← hm, e]; ring

/-- **The error made by a matrix of small coefficients.** Row `i` has the scale `r i` and column `j` the scale `u j`. -/
theorem err_mat {I J : Type*} [Fintype I] [Fintype J] {c : I → J → ℝ → E × E → F → ℝ} (hc : ∀ i j, Sm (c i j)) : ∃ C, 0 ≤ C ∧
    ∀ h z, 0 ≤ h → h ≤ 1 → ∀ (G : J → F → ℝ) (r : I → ℝ) (u : J → ℝ) (X S : ℝ), (∀ i, 0 ≤ r i) → 0 ≤ X → 0 ≤ S →
      (∀ j, MemLp (G j) 2 (stdGaussian F)) → (∀ i j, (∀ ζ, c i j h z ζ = 0) ∨ r i ≤ u j) → (∀ j, u j * |∫ ζ, G j ζ ∂stdGaussian F| ≤ X) →
      (∀ j, u j ^ 2 * vr (G j) ≤ S ^ 2) → ∀ i, r i * |∫ ζ, ∑ j, c i j h z ζ * G j ζ ∂stdGaussian F| ≤
        C * exp (C * (h * (1 + ‖z.2‖))) * (h * (1 + ‖z.2‖) * X + (√h + h * (1 + ‖z.2‖)) * S) := by
  classical
  choose C C0 hC using fun i => Sm.err_sum (hc i)
  refine ⟨∑ i, C i, sum_nonneg fun i _ => C0 i, fun h z h0 h1 G r u X S r0 X0 S0 lG sup hX hS i => ?_⟩
  have Ci : C i ≤ ∑ i, C i := single_le_sum (f := C) (fun i _ => C0 i) (mem_univ i)
  have sC : 0 ≤ ∑ i, C i := (C0 i).trans Ci
  have c0 := C0 i
  have x0 : 0 ≤ h * (1 + ‖z.2‖) := by positivity
  have s0 := sqrt_nonneg h
  let G' : J → F → ℝ := fun j => if ∀ ζ, c i j h z ζ = 0 then fun _ => 0 else G j
  have e : (fun ζ => ∑ j, c i j h z ζ * G j ζ) = fun ζ => ∑ j, c i j h z ζ * G' j ζ := by
    funext ζ
    refine sum_congr rfl fun j _ => ?_
    by_cases q : ∀ ζ, c i j h z ζ = 0
    · rw [q ζ, zero_mul, zero_mul]
    · simp only [G', if_neg q]
  rw [e]
  refine (hC i h z h0 h1 G' (r i) X S (r0 i) S0 (fun j => ?_) (fun j => ?_) fun j => ?_).trans (by gcongr)
  · by_cases q : ∀ ζ, c i j h z ζ = 0
    · simp only [G', if_pos q]; exact memLp_const 0
    · simp only [G', if_neg q]; exact lG j
  · by_cases q : ∀ ζ, c i j h z ζ = 0
    · simp only [G', if_pos q, integral_zero, abs_zero, mul_zero]; exact X0
    · simp only [G', if_neg q]
      exact (mul_le_mul_of_nonneg_right ((sup i j).resolve_left q) (abs_nonneg _)).trans (hX j)
  · by_cases q : ∀ ζ, c i j h z ζ = 0
    · simp only [G', if_pos q, integral_zero, sub_zero, zero_pow two_ne_zero, mul_zero]; positivity
    · simp only [G', if_neg q]
      refine (mul_le_mul_of_nonneg_right ?_ (vr_nonneg (G j))).trans (hS j)
      have := (sup i j).resolve_left q
      have := r0 i
      gcongr

variable {ι : Type} [Fintype ι] {N : ι → ι → ℝ → E × E → F → ℝ}

/-- A slow function after one step is square integrable in the noise. -/
theorem ml (D : Data U s Q R S α ζ₀) (H : Energy s Q V κ K c θ₀ h₀) {f : E × E → ℝ} (hf : SC V f) {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (z : E × E) :
    MemLp (fun ζ => f (stQ s Q h z ζ)) 2 (stdGaussian F) := (lg_comp D H hf.1.continuous hf.slow' h0 h1).memLp z

/-- The mean and the error. -/
theorem Tn_split (D : Data U s Q R S α ζ₀) (H : Energy s Q V κ K c θ₀ h₀) (hN : ∀ i j, Sm (N i j)) {Y : ι → E × E → ℝ} (hY : ∀ i, SC V (Y i))
    {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (i : ι) (z : E × E) : Tn s Q N h Y i z =
      ∫ ζ, Y i (stQ s Q h z ζ) ∂stdGaussian F + ∫ ζ, ∑ j, N i j h z ζ * Y j (stQ s Q h z ζ) ∂stdGaussian F :=
  integral_add ((lg_comp D H (hY i).1.continuous (hY i).slow' h0 h1).int z)
    ((Lg.sum _ fun j _ => ((hN i j).lg h0 h1).mul (lg_comp D H (hY j).1.continuous (hY j).slow' h0 h1)).int z)

/-- **The sum of the squares of a family after one step.** -/
theorem keep_step (D : Data U s Q R S α ζ₀) (H : Energy s Q V κ K c θ₀ h₀) (hN : ∀ i j, Sm (N i j)) : ∃ C, 0 ≤ C ∧ ∀ h, 0 ≤ h → h ≤ 1 →
    ∀ Y : ι → E × E → ℝ, (∀ i, SC V (Y i)) → ∀ z, ∑ i, Tn s Q N h Y i z ^ 2 ≤
      exp (C * (h * (1 + ‖z.2‖))) * ∫ ζ, ∑ i, Y i (stQ s Q h z ζ) ^ 2 ∂stdGaussian F := by
  obtain ⟨C₁, C₁0, h₁⟩ := err_mat hN
  obtain ⟨C₂, C₂0, h₂⟩ := absorb (K := 2 * Fintype.card ι) (by positivity) C₁0 one_pos one_pos
  refine ⟨C₂, C₂0, fun h h0 h1 Y hY z => ?_⟩
  have lG := fun i => ml D H (hY i) h0 h1 z
  obtain ⟨G, hG⟩ : ∃ G : ι → F → ℝ, G = fun i ζ => Y i (stQ s Q h z ζ) := ⟨_, rfl⟩
  have lG : ∀ i, MemLp (G i) 2 (stdGaussian F) := by rw [hG]; exact lG
  obtain ⟨m, hm⟩ : ∃ m : ι → ℝ, m = fun i => ∫ ζ, G i ζ ∂stdGaussian F := ⟨_, rfl⟩
  have m1 : 0 ≤ ∑ i, m i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have v1 : 0 ≤ ∑ i, vr (G i) := sum_nonneg fun i _ => vr_nonneg _
  have hX : ∀ i, |m i| ≤ √(∑ i, m i ^ 2) := fun i => abs_le_sqrt (single_le_sum (f := fun i => m i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i))
  have hhx : h ≤ h * (1 + ‖z.2‖) := by nlinarith [mul_nonneg h0 (norm_nonneg z.2)]
  have x0 := h0.trans hhx
  have s0 := sqrt_nonneg h
  obtain ⟨T, hT⟩ : ∃ T, T = C₁ * exp (C₁ * (h * (1 + ‖z.2‖))) * (h * (1 + ‖z.2‖) * √(∑ i, m i ^ 2) +
    (√h + h * (1 + ‖z.2‖)) * √(∑ i, vr (G i))) := ⟨_, rfl⟩
  have T0 : 0 ≤ T := by rw [hT]; positivity
  have er : ∀ i, |Tn s Q N h Y i z - m i| ≤ T := fun i => by
    have := h₁ h z h0 h1 G (fun _ => 1) (fun _ => 1) (√(∑ i, m i ^ 2)) (√(∑ i, vr (G i))) (fun _ => zero_le_one) (sqrt_nonneg _) (sqrt_nonneg _) lG
      (fun _ _ => .inr le_rfl) (fun j => by rw [one_mul]; simpa only [hm] using hX j)
      (fun j => by rw [one_pow, one_mul, sq_sqrt v1]; exact single_le_sum (f := fun i => vr (G i)) (fun i _ => vr_nonneg _) (mem_univ j)) i
    rw [one_mul, ← hT] at this
    rw [Tn_split D H hN hY h0 h1]
    simp only [hm, hG] at this ⊢
    rwa [add_sub_cancel_left]
  have e : ∫ ζ, ∑ i, Y i (stQ s Q h z ζ) ^ 2 ∂stdGaussian F = ∑ i, m i ^ 2 + ∑ i, vr (G i) := by
    have : (fun ζ => ∑ i, Y i (stQ s Q h z ζ) ^ 2) = fun ζ => ∑ i, G i ζ ^ 2 := by rw [hG]
    rw [this, integral_finsetSum _ fun i _ => (lG i).integrable_sq, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [← vr_eq (lG i), hm]
  rw [e]
  refine h₂ h _ (√(∑ i, m i ^ 2)) (√(∑ i, vr (G i))) T (∑ i, m i ^ 2) _ _ h0 hhx (sqrt_nonneg _) (sqrt_nonneg _) T0 hT.le ?_ ?_ ?_
  · rw [sq_sqrt v1, one_mul]
  · rw [sq_sqrt v1, sq_sqrt m1, one_mul]
  · have one : ∀ i, Tn s Q N h Y i z ^ 2 ≤ m i ^ 2 + 2 * (√(∑ i, m i ^ 2) * T + T ^ 2) := fun i => by
      have a := er i
      have b := hX i
      have c1 : m i * (Tn s Q N h Y i z - m i) ≤ √(∑ i, m i ^ 2) * T := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]; gcongr
      have c2 : (Tn s Q N h Y i z - m i) ^ 2 ≤ T ^ 2 := by rw [← sq_abs]; gcongr
      nlinarith [sq_nonneg T]
    refine (sum_le_sum fun i _ => one i).trans (le_of_eq ?_)
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]; ring

end RTS.FricOne
