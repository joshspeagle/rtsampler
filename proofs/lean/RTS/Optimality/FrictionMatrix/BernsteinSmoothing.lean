import RTS.Optimality.FrictionMatrix.FrictionMatrixQuadraticForm
import RTS.Directional.GaussianNoise.GaussianIntegrationByParts

/-!
# Smoothing in one unit of time, by the method of Bernstein (paper: `lem:friction-matrix`)

For a family `Y` the function `Ps M t Y = M ∑ Y_i² + ∑ Lm t (∂_x Y) (∂_v Y)` contains the derivatives with powers of the clock `t`.
* `bessel`: the variance of `f` after one step is at least `2 h g₀ |E d f|²`, where `d` are the derivatives in the directions of the noise.
* `lam_int`: the form of the means and the variances are together at most the mean of the form.
* `bern_step`: `Ps M (t + h) (Tn N h Y) (z) ≤ exp (C h (1 + |v|)) E Ps M t Y (z')`.
* `bern`: after `n` steps of size `1 / n` the first derivatives of the family are bounded by `C (A₀ + A / √n) exp (θ V)`, where `A₀` is the size of
  the family and `A` the size of its derivatives at the start.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.FricBern

open FricDefs FricLight FricCoef FricChain FricJet FricOne FricLam StepExpansion CurveTaylor

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  {U : E → ℝ} {s : E → E} {Q : E → F →L[ℝ] E} {R : E → E →L[ℝ] F} {S : ℕ → ℝ} {α ζ₀ : ℝ} {V : E × E → ℝ} {κ K c θ₀ h₀ : ℝ}

/-! ### Variances -/

omit [FiniteDimensional ℝ E] in
/-- The variance of a combination. -/
theorem vr_two {p q : F → ℝ} (hp : MemLp p 2 (stdGaussian F)) (hq : MemLp q 2 (stdGaussian F)) (h : ℝ) :
    vr (fun ζ => h * p ζ + q ζ) ≤ 2 * vr q + 2 * h ^ 2 * vr p := by
  have i1 : Integrable p (stdGaussian F) := hp.integrable (by norm_num)
  have i2 : Integrable q (stdGaussian F) := hq.integrable (by norm_num)
  have e : ∫ ζ, (h * p ζ + q ζ) ∂stdGaussian F = h * ∫ ζ, p ζ ∂stdGaussian F + ∫ ζ, q ζ ∂stdGaussian F := by
    rw [integral_add (i1.const_mul h) i2, integral_const_mul]
  unfold vr
  rw [e]
  obtain ⟨a, ha⟩ : ∃ a, a = ∫ ζ, p ζ ∂stdGaussian F := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = ∫ ζ, q ζ ∂stdGaussian F := ⟨_, rfl⟩
  rw [← ha, ← hb]
  have j1 : Integrable (fun ζ => (p ζ - a) ^ 2) (stdGaussian F) := (hp.sub (memLp_const a)).integrable_sq
  have j2 : Integrable (fun ζ => (q ζ - b) ^ 2) (stdGaussian F) := (hq.sub (memLp_const b)).integrable_sq
  have j3 : Integrable (fun ζ => (h * p ζ + q ζ - (h * a + b)) ^ 2) (stdGaussian F) :=
    (((hp.const_mul h).add hq).sub (memLp_const (h * a + b))).integrable_sq
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (j2.const_mul 2) (j1.const_mul _)]
  exact integral_mono j3 ((j2.const_mul 2).add (j1.const_mul _)) fun ζ => by
    simp only
    linarith [sq_nonneg (h * (p ζ - a) - (q ζ - b))]

/-- **The mean of the quadratic form.** -/
theorem lam_int {p q : F → ℝ} (hp : MemLp p 2 (stdGaussian F)) (hq : MemLp q 2 (stdGaussian F)) {t : ℝ} (t0 : 0 ≤ t) :
    Integrable (fun ζ => Lm t (p ζ) (q ζ)) (stdGaussian F) ∧
      Lm t (∫ ζ, p ζ ∂stdGaussian F) (∫ ζ, q ζ ∂stdGaussian F) + t * vr q + t ^ 3 / 16 * vr p ≤ ∫ ζ, Lm t (p ζ) (q ζ) ∂stdGaussian F := by
  have hG : MemLp (fun ζ => 16 * q ζ - t * p ζ) 2 (stdGaussian F) := (hq.const_mul 16).sub (hp.const_mul t)
  have i1 : Integrable p (stdGaussian F) := hp.integrable (by norm_num)
  have i2 : Integrable q (stdGaussian F) := hq.integrable (by norm_num)
  have j1 := hq.integrable_sq.const_mul t
  have j2 := hp.integrable_sq.const_mul (t ^ 3 / 16)
  have j3 := hG.integrable_sq.const_mul (t / 16)
  have m : ∫ ζ, (16 * q ζ - t * p ζ) ∂stdGaussian F = 16 * ∫ ζ, q ζ ∂stdGaussian F - t * ∫ ζ, p ζ ∂stdGaussian F := by
    rw [integral_sub (i2.const_mul 16) (i1.const_mul t), integral_const_mul, integral_const_mul]
  have e : ∫ ζ, Lm t (p ζ) (q ζ) ∂stdGaussian F = t * ∫ ζ, q ζ ^ 2 ∂stdGaussian F + t ^ 3 / 16 * ∫ ζ, p ζ ^ 2 ∂stdGaussian F +
      t / 16 * ∫ ζ, (16 * q ζ - t * p ζ) ^ 2 ∂stdGaussian F := by
    have j4 : Integrable (fun ζ => t * q ζ ^ 2 + t ^ 3 / 16 * p ζ ^ 2) (stdGaussian F) := j1.add j2
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_add j1 j2, ← integral_add j4 j3]
    rfl
  refine ⟨(j1.add j2).add j3, ?_⟩
  rw [e, ← vr_eq hq, ← vr_eq hp, ← vr_eq hG, m, Lm]
  have : 0 ≤ t / 16 * vr fun ζ => 16 * q ζ - t * p ζ := mul_nonneg (by positivity) (vr_nonneg _)
  linarith

/-- The second moment of a linear function of the noise. -/
theorem lin_sq (e : F) : MemLp (fun ζ : F => ⟪ζ, e⟫) 2 (stdGaussian F) ∧ ∫ ζ : F, ⟪ζ, e⟫ ∂stdGaussian F = 0 ∧
    ∫ ζ : F, ⟪ζ, e⟫ ^ 2 ∂stdGaussian F = ‖e‖ ^ 2 := by
  have h : MemLp (fun x : F => ⟪e, x⟫) 2 (stdGaussian F) := (IsGaussian.memLp_two_id (μ := stdGaussian F)).const_inner e
  have h0 : ∫ x : F, ⟪e, x⟫ ∂stdGaussian F = 0 := by simpa using integral_strongDual_stdGaussian (innerSL ℝ e)
  have hv : Var[fun x : F => ⟪e, x⟫; stdGaussian F] = ‖e‖ ^ 2 := by
    have := variance_dual_stdGaussian (innerSL ℝ e)
    rw [innerSL_apply_norm] at this
    exact this
  rw [variance_eq_sub h] at hv
  simp only [Pi.pow_apply, h0] at hv
  simp only [real_inner_comm e]
  exact ⟨h, h0, by linarith⟩

/-- **The variance after one step** is at least `2 h g₀` times the square of the mean derivative in the directions of the noise. -/
theorem bessel (D : Data U s Q R S α ζ₀) (H : Energy s Q V κ K c θ₀ h₀) {g₀ : ℝ}
    (hg : ∀ x a, g₀ * ‖a‖ ^ 2 ≤ ‖ContinuousLinearMap.adjoint (Q x) a‖ ^ 2) {f : E × E → ℝ} (hf : SC V f) {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1)
    (z : E × E) : 2 * h * g₀ * ∑ a, (∫ ζ, dir (nb h (.inr a)) f (stQ s Q h z ζ) ∂stdGaussian F) ^ 2 ≤ vr fun ζ => f (stQ s Q h z ζ) := by
  obtain ⟨b, hb⟩ : ∃ b, b = stdOrthonormalBasis ℝ E := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : Fin (Module.finrank ℝ E) → ℝ, d = fun a => ∫ ζ, dir (nb h (.inr a)) f (stQ s Q h z ζ) ∂stdGaussian F := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = ∑ a, d a • b a := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = ContinuousLinearMap.adjoint (Q z.1) w := ⟨_, rfl⟩
  have wd : ∀ a, ⟪b a, w⟫ = d a := fun a => by
    rw [hw, inner_sum]
    simp only [inner_smul_right, b.inner_eq_ite, mul_ite, mul_one, mul_zero]
    simp
  have w2 : ‖w‖ ^ 2 = ∑ a, d a ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => rw [hw, sum_inner]
    exact sum_congr rfl fun a _ => by rw [real_inner_smul_left, ← hw, wd]; ring
  have df : Differentiable ℝ f := hf.1.differentiable (by simp)
  have sd : ∀ a, SC V (dir (nb h (.inr a)) f) := fun a => jet_sc (ι := Unit) H (nb h) (Y := fun _ => f) (fun _ => hf) (.inr ((), .inr a))
  have lG := ml D H hf h0 h1 z
  have ld := fun a => ml D H (sd a) h0 h1 z
  -- the derivative in the noise
  have dG : ∀ ζ, HasFDerivAt (fun ζ => f (stQ s Q h z ζ)) ((fderiv ℝ f (stQ s Q h z ζ)).comp
      ((h • √(2 * h) • Q z.1).prod (√(2 * h) • Q z.1))) ζ := fun ζ => by
    have k1 : HasFDerivAt (fun ζ => vlQ s Q h z ζ) (√(2 * h) • Q z.1) ζ := ((Q z.1).hasFDerivAt.const_smul _).const_add _
    exact HasFDerivAt.comp ζ (df _).hasFDerivAt (((k1.const_smul h).const_add z.1).prodMk k1)
  have eG : ∀ ζ u, fderiv ℝ (fun ζ => f (stQ s Q h z ζ)) ζ u = √(2 * h) * ∑ a, ⟪b a, Q z.1 u⟫ * dir (nb h (.inr a)) f (stQ s Q h z ζ) := fun ζ u => by
    have k : ((h • √(2 * h) • Q z.1).prod (√(2 * h) • Q z.1)) u = √(2 * h) • ∑ a, ⟪b a, Q z.1 u⟫ • nb h (.inr a) := by
      have k1 : ∑ a, ⟪b a, Q z.1 u⟫ • b a = Q z.1 u := b.sum_repr' _
      refine Prod.ext ?_ ?_
      · rw [Prod.smul_fst, Prod.fst_sum]
        simp only [Prod.smul_fst, nb, ← hb, smul_comm _ h, ← smul_sum]
        rw [k1]; rfl
      · rw [Prod.smul_snd, Prod.snd_sum]
        simp only [Prod.smul_snd, nb, ← hb]
        rw [k1]; rfl
    rw [(dG ζ).fderiv, ContinuousLinearMap.comp_apply, k, map_smul, _root_.map_sum, smul_eq_mul]
    exact congrArg _ (sum_congr rfl fun a _ => by rw [map_smul, smul_eq_mul]; rfl)
  obtain ⟨l1, l2, l3⟩ := lin_sq e
  obtain ⟨m, hm⟩ : ∃ m, m = ∫ ζ, f (stQ s Q h z ζ) ∂stdGaussian F := ⟨_, rfl⟩
  have iG : Integrable (fun ζ => f (stQ s Q h z ζ)) (stdGaussian F) := lG.integrable (by norm_num)
  have lH : MemLp (fun ζ => f (stQ s Q h z ζ) - m) 2 (stdGaussian F) := lG.sub (memLp_const m)
  obtain ⟨c1, -⟩ := GapSmall.cs l1 lG
  obtain ⟨c2, c3⟩ := GapSmall.cs l1 lH
  have i3 : ∀ a, Integrable (fun ζ => ⟪b a, Q z.1 e⟫ * dir (nb h (.inr a)) f (stQ s Q h z ζ)) (stdGaussian F) := fun a =>
    ((ld a).integrable (by norm_num)).const_mul _
  have i2 : Integrable (fun ζ => fderiv ℝ (fun ζ => f (stQ s Q h z ζ)) ζ e) (stdGaussian F) := by
    simp only [eG]
    exact (integrable_finsetSum _ fun a _ => i3 a).const_mul _
  have ibp := GaussIBP.gauss_ibp (fun ζ => (dG ζ).differentiableAt) e iG c1 i2
  have rhs : ∫ ζ, fderiv ℝ (fun ζ => f (stQ s Q h z ζ)) ζ e ∂stdGaussian F = √(2 * h) * ‖e‖ ^ 2 := by
    simp only [eG]
    rw [integral_const_mul, integral_finsetSum _ fun a _ => i3 a]
    congr 1
    calc _ = ∑ a, d a * ⟪b a, Q z.1 e⟫ := sum_congr rfl fun a _ => by rw [integral_const_mul, hd, mul_comm]
      _ = ⟪w, Q z.1 e⟫ := by rw [hw, sum_inner]; exact sum_congr rfl fun a _ => by rw [real_inner_smul_left]
      _ = _ := by rw [← ContinuousLinearMap.adjoint_inner_left, ← he, real_inner_self_eq_norm_sq]
  have lhs : ∫ ζ : F, ⟪ζ, e⟫ * (f (stQ s Q h z ζ) - m) ∂stdGaussian F = √(2 * h) * ‖e‖ ^ 2 := by
    rw [← rhs, ← ibp]
    simp only [mul_sub]
    rw [integral_sub c1 ((l1.integrable (by norm_num)).mul_const m), integral_mul_const, l2, zero_mul, sub_zero]
  rw [lhs, l3, sqrt_sq (norm_nonneg e), abs_of_nonneg (by positivity)] at c3
  have v0 : 0 ≤ ∫ ζ, (f (stQ s Q h z ζ) - m) ^ 2 ∂stdGaussian F := integral_nonneg fun _ => sq_nonneg _
  have key : 2 * h * ‖e‖ ^ 2 ≤ vr fun ζ => f (stQ s Q h z ζ) := by
    rw [vr, ← hm]
    rcases (norm_nonneg e).eq_or_lt with n0 | n0
    · rw [← n0]; simpa using v0
    have c4 : √(2 * h) * ‖e‖ ≤ √(∫ ζ, (f (stQ s Q h z ζ) - m) ^ 2 ∂stdGaussian F) := le_of_mul_le_mul_left (by linarith) n0
    calc _ = (√(2 * h) * ‖e‖) ^ 2 := by rw [mul_pow, sq_sqrt (by positivity)]
      _ ≤ √(∫ ζ, (f (stQ s Q h z ζ) - m) ^ 2 ∂stdGaussian F) ^ 2 := by gcongr
      _ = _ := sq_sqrt v0
  refine le_trans ?_ key
  have a := mul_le_mul_of_nonneg_left (hg z.1 w) (by positivity : 0 ≤ 2 * h)
  rw [← he, w2, hd] at a
  linarith

/-! ### One step -/

variable {ι : Type} [Fintype ι] {N : ι → ι → ℝ → E × E → F → ℝ}

/-- The function for the method of Bernstein. -/
noncomputable def Ps (M t : ℝ) (Y : ι → E × E → ℝ) (z : E × E) : ℝ :=
  M * ∑ i, Y i z ^ 2 + ∑ j : ι × Fin (Module.finrank ℝ E), Lm t (dir (bs (.inl j.2)) (Y j.1) z) (dir (bs (.inr j.2)) (Y j.1) z)

/-- The powers of the clock that belong to a function, to a derivative in a position and to a derivative in the direction of the noise. -/
noncomputable def wt (t : ℝ) : ι ⊕ ι × Cd E → ℝ
  | .inl _ => 1
  | .inr (_, .inl _) => √t ^ 3
  | .inr (_, .inr _) => √t

omit [Fintype ι] [MeasurableSpace F] [BorelSpace F] in
/-- An error in a derivative has the right power of the clock. -/
theorem wt_sup [DecidableEq ι] {t : ℝ} (t2 : t ≤ 2) (p j : ι ⊕ ι × Cd E) (h : ℝ) (z : E × E) :
    (∀ ζ : F, dN (Sn s Q) N p j h z ζ = 0) ∨ wt t p ≤ 3 * wt t j := by
  have r0 := sqrt_nonneg t
  have r2 : √t ≤ 3 / 2 := by rw [sqrt_le_left (by norm_num)]; linarith
  have r3 : √t ^ 3 ≤ 2 * √t := by
    have : √t ^ 2 ≤ 2 := by nlinarith [sqrt_le_sqrt t2, sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), sqrt_nonneg 2]
    calc √t ^ 3 = √t ^ 2 * √t := by ring
      _ ≤ _ := by gcongr
  have r4 := pow_nonneg r0 3
  rcases p with i | ⟨i, a | a⟩ <;> rcases j with j | ⟨j, b | b⟩
  · right; simp only [wt]; norm_num
  · left; intro ζ; rfl
  · left; intro ζ; rfl
  · right; simp only [wt]; linarith
  · right; simp only [wt]; linarith
  · right; simp only [wt]; linarith
  · right; simp only [wt]; linarith
  · left; intro ζ; simp [dN, Sn]
  · right; simp only [wt]; linarith

omit [Fintype ι] in
theorem dir_nb (h : ℝ) (a : Fin (Module.finrank ℝ E)) (f : E × E → ℝ) (y : E × E) :
    dir (nb h (.inr a)) f y = h * dir (bs (.inl a)) f y + dir (bs (.inr a)) f y := by
  have : (nb h (.inr a) : E × E) = h • bs (.inl a) + bs (.inr a) := by simp [bs, nb]
  rw [dir, this, map_add, map_smul]; rfl

set_option maxHeartbeats 1000000 in
/-- **One step of the method of Bernstein.** -/
theorem bern_step (D : Data U s Q R S α ζ₀) (H : Energy s Q V κ K c θ₀ h₀) (hN : ∀ i j, Sm (N i j)) : ∃ M, 1 ≤ M ∧ ∃ C, 0 ≤ C ∧
    ∀ h t, 0 < h → h ≤ 1 → h ≤ t → t ≤ 2 → ∀ Y : ι → E × E → ℝ, (∀ i, SC V (Y i)) → ∀ z,
      Ps M (t + h) (Tn s Q N h Y) z ≤ exp (C * (h * (1 + ‖z.2‖))) * ∫ ζ, Ps M t Y (stQ s Q h z ζ) ∂stdGaussian F := by
  classical
  obtain ⟨g₀, g0, hg⟩ := fr_pos D
  obtain ⟨C₁, C₁0, h₁⟩ := err_mat (dN_sm (Sn_sm D) hN)
  obtain ⟨M, M1, C, C0, h₂⟩ := fin_step (I := ι) (A := Fin (Module.finrank ℝ E)) g0 C₁0
  refine ⟨M, M1, C, C0, fun h t h0 h1 ht t2 Y hY z => ?_⟩
  have t0 : 0 < t := h0.trans_le ht
  have r0 := sqrt_nonneg t
  have r2 : √t ^ 2 = t := sq_sqrt t0.le
  have r6 : (√t ^ 3) ^ 2 = t ^ 3 := by rw [← pow_mul, mul_comm 3 2, pow_mul, r2]
  have hZ := jet_sc H (nb h) hY
  have hJ := jet_sc H bs hY
  -- the family after the step
  obtain ⟨Z, eZ⟩ : ∃ Z : ι ⊕ ι × Cd E → F → ℝ, Z = fun p ζ => jet (nb h) Y p (stQ s Q h z ζ) := ⟨_, rfl⟩
  have lZ : ∀ p, MemLp (Z p) 2 (stdGaussian F) := by rw [eZ]; exact fun p => ml D H (hZ p) h0.le h1 z
  obtain ⟨μ, hμ⟩ : ∃ μ : ι ⊕ ι × Cd E → ℝ, μ = fun p => ∫ ζ, Z p ζ ∂stdGaussian F := ⟨_, rfl⟩
  have tn : ∀ p, jet bs (Tn s Q N h Y) p z = μ p + ∫ ζ, ∑ j, dN (Sn s Q) N p j h z ζ * Z j ζ ∂stdGaussian F := fun p => by
    rw [jet_Tn D H (ch_nb D h) hN hY h0.le h1, Tn_split D H (dN_sm (Sn_sm D) hN) hZ h0.le h1, hμ, eZ]
  have lp : ∀ i a, MemLp (fun ζ => dir (bs (.inl a)) (Y i) (stQ s Q h z ζ)) 2 (stdGaussian F) := fun i a => ml D H (hJ (.inr (i, .inl a))) h0.le h1 z
  have lq : ∀ i a, MemLp (fun ζ => dir (bs (.inr a)) (Y i) (stQ s Q h z ζ)) 2 (stdGaussian F) := fun i a => ml D H (hJ (.inr (i, .inr a))) h0.le h1 z
  have Zp : ∀ i a, Z (.inr (i, .inl a)) = fun ζ => dir (bs (.inl a)) (Y i) (stQ s Q h z ζ) := fun i a => by rw [eZ]; rfl
  have Zd : ∀ i a, Z (.inr (i, .inr a)) = fun ζ => h * dir (bs (.inl a)) (Y i) (stQ s Q h z ζ) + dir (bs (.inr a)) (Y i) (stQ s Q h z ζ) := fun i a => by
    rw [eZ]; exact funext fun ζ => dir_nb h a (Y i) _
  -- the sizes
  have wt0 : ∀ p : ι ⊕ ι × Cd E, 0 ≤ wt t p := by rintro (i | ⟨i, a | a⟩) <;> simp only [wt] <;> positivity
  have split : ∀ g : ι ⊕ ι × Cd E → ℝ, ∑ p, wt t p ^ 2 * g p = ∑ i, g (.inl i) +
      ∑ j : ι × Fin (Module.finrank ℝ E), (t ^ 3 * g (.inr (j.1, .inl j.2)) + t * g (.inr (j.1, .inr j.2))) := fun g => by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    congr 1
    · exact sum_congr rfl fun i _ => by simp only [wt]; ring
    · refine sum_congr rfl fun i _ => ?_
      rw [Fintype.sum_sum_type, ← sum_add_distrib]
      exact sum_congr rfl fun a _ => by simp only [wt]; rw [r6, r2]
  obtain ⟨A, hA⟩ : ∃ A, A = ∑ p, wt t p ^ 2 * μ p ^ 2 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = ∑ p, wt t p ^ 2 * vr (Z p) := ⟨_, rfl⟩
  have a0 : ∀ p, 0 ≤ wt t p ^ 2 * μ p ^ 2 := fun p => by positivity
  have b0 : ∀ p, 0 ≤ wt t p ^ 2 * vr (Z p) := fun p => mul_nonneg (sq_nonneg _) (vr_nonneg _)
  have A0 : 0 ≤ A := hA ▸ sum_nonneg fun p _ => a0 p
  have B0 : 0 ≤ B := hB ▸ sum_nonneg fun p _ => b0 p
  have hhx : h ≤ h * (1 + ‖z.2‖) := by nlinarith [mul_nonneg h0.le (norm_nonneg z.2)]
  have x0 := h0.le.trans hhx
  have s0 := sqrt_nonneg h
  obtain ⟨T, hT⟩ : ∃ T, T = C₁ * exp (C₁ * (h * (1 + ‖z.2‖))) * (h * (1 + ‖z.2‖) * (3 * √A) + (√h + h * (1 + ‖z.2‖)) * (3 * √B)) := ⟨_, rfl⟩
  have T0 : 0 ≤ T := by rw [hT]; positivity
  have er : ∀ p, wt t p * |jet bs (Tn s Q N h Y) p z - μ p| ≤ T := fun p => by
    rw [tn, add_sub_cancel_left, hT]
    refine h₁ h z h0.le h1 Z (wt t) (fun j => 3 * wt t j) (3 * √A) (3 * √B) wt0 (by positivity) (by positivity) lZ
      (fun p j => wt_sup t2 p j h z) (fun j => ?_) (fun j => ?_) p
    · have a := single_le_sum (f := fun p => wt t p ^ 2 * μ p ^ 2) (fun p _ => a0 p) (mem_univ j)
      rw [← hA] at a
      have b : wt t j * |μ j| ≤ √A := le_sqrt_of_sq_le (by rw [mul_pow, sq_abs]; exact a)
      rw [hμ] at b
      linarith
    · have a := single_le_sum (f := fun p => wt t p ^ 2 * vr (Z p)) (fun p _ => b0 p) (mem_univ j)
      rw [← hB] at a
      rw [mul_pow, mul_pow, sq_sqrt B0]
      linarith
  -- the integral
  have iY : ∀ i, Integrable (fun ζ => Z (.inl i) ζ ^ 2) (stdGaussian F) := fun i => (lZ _).integrable_sq
  have iL := fun j : ι × Fin (Module.finrank ℝ E) => (lam_int (lp j.1 j.2) (lq j.1 j.2) t0.le).1
  have iPs : ∫ ζ, Ps M t Y (stQ s Q h z ζ) ∂stdGaussian F = M * ∑ i, (μ (.inl i) ^ 2 + vr (Z (.inl i))) +
      ∑ j : ι × Fin (Module.finrank ℝ E), ∫ ζ, Lm t (dir (bs (.inl j.2)) (Y j.1) (stQ s Q h z ζ)) (dir (bs (.inr j.2)) (Y j.1) (stQ s Q h z ζ)) ∂stdGaussian F := by
    have e1 : (fun ζ => Ps M t Y (stQ s Q h z ζ)) = fun ζ => M * ∑ i, Z (.inl i) ζ ^ 2 +
        ∑ j : ι × Fin (Module.finrank ℝ E), Lm t (dir (bs (.inl j.2)) (Y j.1) (stQ s Q h z ζ)) (dir (bs (.inr j.2)) (Y j.1) (stQ s Q h z ζ)) := by
      rw [eZ]; rfl
    rw [e1, integral_add ((integrable_finsetSum _ fun i _ => iY i).const_mul M) (integrable_finsetSum _ fun j _ => iL j), integral_const_mul,
      integral_finsetSum _ fun i _ => iY i, integral_finsetSum _ fun j _ => iL j]
    congr 2
    exact sum_congr rfl fun i _ => by rw [← vr_eq (lZ _), hμ]
  rw [iPs]
  have X2 : ∀ {A : ℝ}, 0 ≤ A → (3 * √A) ^ 2 = 9 * A := fun hA => by rw [mul_pow, sq_sqrt hA]; norm_num
  refine h₂ h t (h * (1 + ‖z.2‖)) (3 * √A) (3 * √B) T (fun i => μ (.inl i)) (fun i => vr (Z (.inl i))) (fun i => Tn s Q N h Y i z)
    (fun j => μ (.inr (j.1, .inl j.2))) (fun j => μ (.inr (j.1, .inr j.2))) (fun j => vr (Z (.inr (j.1, .inl j.2))))
    (fun j => vr fun ζ => dir (bs (.inr j.2)) (Y j.1) (stQ s Q h z ζ)) (fun j => vr (Z (.inr (j.1, .inr j.2))))
    (fun j => dir (bs (.inl j.2)) (Tn s Q N h Y j.1) z) (fun j => dir (bs (.inr j.2)) (Tn s Q N h Y j.1) z) _ h0 ht hhx (by positivity)
    (by positivity) T0 ?_ ?_ hT.le (fun i => ?_) (fun j => er (.inr (j.1, .inl j.2))) (fun j => er (.inr (j.1, .inr j.2))) (fun i => vr_nonneg _)
    (fun j => vr_nonneg _) (fun j => vr_nonneg _) (fun j => ?_) (fun i => ?_) (fun j => ?_)
  · rw [X2 A0, hA, split fun p => μ p ^ 2]
  · rw [X2 B0, hB, split fun p => vr (Z p)]
  · have := er (.inl i)
    simp only [wt, one_mul] at this
    exact this
  · simp only [Zp, Zd]
    exact vr_two (lp j.1 j.2) (lq j.1 j.2) h
  · have := bessel D H hg (hY i) h0.le h1 z
    simp only [hμ, eZ]
    exact this
  · have a := (lam_int (lp j.1 j.2) (lq j.1 j.2) t0.le).2
    have e : μ (.inr (j.1, .inr j.2)) - h * μ (.inr (j.1, .inl j.2)) = ∫ ζ, dir (bs (.inr j.2)) (Y j.1) (stQ s Q h z ζ) ∂stdGaussian F := by
      simp only [hμ, Zp, Zd]
      rw [integral_add (((lp j.1 j.2).integrable (by norm_num)).const_mul h) ((lq j.1 j.2).integrable (by norm_num)), integral_const_mul,
        add_sub_cancel_left]
    rw [e]
    simp only [hμ, Zp]
    exact a

end RTS.FricBern
