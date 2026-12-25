import RTS.HighDim.ProductQuartic.CoordinateIntegrationByParts

/-!
# The clean potential bias at small angle for many coordinates (paper: `res:product-quartic`(ii))

`thm:clean-general`(i) gives the coefficient `-D E[φ (A+B)² ψ_L]`, where `A + B` is the derivative along the ray and `ψ_L` solves
`Δψ - ∇L·∇ψ = L - E L`. For the product target `ψ_L = ∑ ψ₁(x_i)`, and `D (A+B)² ψ_L` is the second derivative of `ψ_L` along the
actual flow with respect to the orbital angle (`second`). `coef_limit`: the coefficient converges to `E[L₁''] (Var L₁ / 12 -
1/8)`.
-/

open Real MeasureTheory Measure ProbabilityTheory Metric Set Filter Topology
open scoped ENNReal

namespace RTS.MeanCoef

open Sampler MartsLimit MeanStart MeanResponse MeanDuhamel MeanCorrelation MeanField MeanShadow MeanPhi MeanIbp
open SamplerRun (sv LD co)
open PairLaw (mu En)
open MeanFree (Po X phi)

variable {L l l1 ψ p q : ℝ → ℝ} {n : ℕ} {ε : ℝ}

/-- The integral of a product against the start law of one coordinate. -/
theorem mu_mul (f g : ℝ → ℝ) : ∫ y, f y.1 * g y.2 ∂mu L = (∫ x, f x ∂pr L) * ∫ v, g v ∂gaussianReal 0 1 :=
  integral_prod_mul f g

/-- Products of a bounded and a vanishing sequence in mean square. -/
theorem uv {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {ν : ∀ n, Measure (Ω n)} {u v : ∀ n, Ω n → ℝ} {A : ℝ}
    (hu : ∀ᶠ n in atTop, MemLp (u n) 2 (ν n) ∧ ∫ z, u n z ^ 2 ∂ν n ≤ A) (hv : ∀ᶠ n in atTop, MemLp (v n) 2 (ν n))
    (h : Tendsto (fun n => ∫ z, v n z ^ 2 ∂ν n) atTop (𝓝 0)) : Tendsto (fun n => ∫ z, u n z * v n z ∂ν n) atTop (𝓝 0) := by
  refine kappa (A := A) (z := fun _ => 0) (fun κ hκ => ?_) h tendsto_const_nhds
  filter_upwards [hu, hv] with n ⟨a, b⟩ c
  have := (wcs a.aestronglyMeasurable c.aestronglyMeasurable a.integrable_sq c.integrable_sq).2 κ hκ
  nlinarith

/-- **The second derivative along the ray** of a sum over the coordinates. -/
theorem second (P : Po L l l1) (S : Sol L l ψ p q) (hn : 1 ≤ n) (z : Phase (Sp n)) :
    deriv (deriv fun θ => ∑ i, ψ ((fl l n θ z).1 i)) 0 = ((n : ℝ) + 1) * (Av (fun y => q y.1 * y.2 ^ 2) z -
      ((n : ℝ) + 1) / n * Av (fun y => l y.1 * p y.1) z + ((n : ℝ) + 1) / n * Av (pw l) z * Av (fun y => y.2 * p y.1) z) := by
  have c := fun i θ => coord_deriv P hn z i θ
  have c1 : ∀ i θ, HasDerivAt (fun θ => (co (fl l n θ z) i).1) (co (fl l n θ z) i).2 θ := fun i θ => by
    refine ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt θ (c i θ)).congr_deriv ?_
    simp [X]
  have c2 : ∀ i θ, HasDerivAt (fun θ => (co (fl l n θ z) i).2)
    (-l (co (fl l n θ z) i).1 + qq l n (fl l n θ z) (co (fl l n θ z) i)) θ :=
    fun i θ => by
      refine ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt θ (c i θ)).congr_deriv ?_
      simp [X]
  have d1 : ∀ θ, HasDerivAt (fun θ => ∑ i, ψ ((fl l n θ z).1 i)) (∑ i, p (co (fl l n θ z) i).1 * (co (fl l n θ z) i).2) θ :=
    fun θ =>
    HasDerivAt.fun_sum fun i _ => (S.d1 _).comp θ (c1 i θ)
  have d2 : HasDerivAt (fun θ => ∑ i, p (co (fl l n θ z) i).1 * (co (fl l n θ z) i).2)
      (∑ i, (q (co (fl l n 0 z) i).1 * (co (fl l n 0 z) i).2 * (co (fl l n 0 z) i).2 +
        p (co (fl l n 0 z) i).1 * (-l (co (fl l n 0 z) i).1 + qq l n (fl l n 0 z) (co (fl l n 0 z) i)))) 0 :=
    HasDerivAt.fun_sum fun i _ => ((S.d2 _).comp 0 (c1 i 0)).fun_mul (c2 i 0)
  rw [show deriv (fun θ => ∑ i, ψ ((fl l n θ z).1 i)) = fun θ => ∑ i, p (co (fl l n θ z) i).1 * (co (fl l n θ z) i).2 from
    funext fun θ => (d1 θ).deriv, d2.deriv, fl_zero P]
  have n0 : (n : ℝ) ≠ 0 := by positivity
  have D0 : (n : ℝ) + 1 ≠ 0 := by positivity
  generalize hm : Av (pw l) z = m
  have e : ∀ i, q (co z i).1 * (co z i).2 * (co z i).2 + p (co z i).1 * (-l (co z i).1 + qq l n z (co z i)) =
      q (co z i).1 * (co z i).2 ^ 2 - ((n : ℝ) + 1) / n * (l (co z i).1 * p (co z i).1) +
        ((n : ℝ) + 1) / n * m * ((co z i).2 * p (co z i).1) := fun i => by
    rw [qq, hm]; field_simp; ring
  simp only [e]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Av_eq, Av_eq, Av_eq]
  field_simp

/-- The mean-field part `ψ₁'' v² - L₁' ψ₁'` of the second derivative. -/
def qt (l p q : ℝ → ℝ) (y : LeapMap.Z) : ℝ := q y.1 * y.2 ^ 2 - l y.1 * p y.1

/-- The remainder of the second derivative. -/
noncomputable def rr (l p : ℝ → ℝ) (n : ℕ) (z : Phase (Sp n)) : ℝ :=
  ((n : ℝ) + 1) / n * (Av (pw l) z * Av (fun y => y.2 * p y.1) z) - (n : ℝ)⁻¹ * Av (fun y => l y.1 * p y.1) z

theorem second_eq (P : Po L l l1) (S : Sol L l ψ p q) (hn : 1 ≤ n) (z : Phase (Sp n)) :
    deriv (deriv fun θ => ∑ i, ψ ((fl l n θ z).1 i)) 0 = ((n : ℝ) + 1) * (Av (qt l p q) z + rr l p n z) := by
  have n0 : (n : ℝ) ≠ 0 := by positivity
  have e : Av (qt l p q) z = Av (fun y => q y.1 * y.2 ^ 2) z - Av (fun y => l y.1 * p y.1) z := by
    have := av_lin (n := n) (fun y => q y.1 * y.2 ^ 2) (fun y => l y.1 * p y.1) 1 (-1) z
    have f : (fun y : LeapMap.Z => 1 * (q y.1 * y.2 ^ 2) + -1 * (l y.1 * p y.1)) = qt l p q := by funext y; rw [qt]; ring
    rw [f] at this; rw [this]; ring
  rw [second P S hn, e, rr]; field_simp; ring

section
variable (P : Po L l l1) (S : Sol L l ψ p q)
include P S

theorem qt_fam : Fam L fun _ => qt l p q :=
  ((S.fam P).2.mul (Fam.npow P (Fam.vel P) 2)).sub ((Fam.force P).1.mul (S.fam P).1)

theorem lp_fam : Fam L fun _ y => l y.1 * p y.1 := (Fam.force P).1.mul (S.fam P).1

theorem vp_fam : Fam L fun _ y => y.2 * p y.1 := (Fam.vel P).mul (S.fam P).1

theorem rr_cont : Continuous (rr l p n) :=
  (continuous_const.mul ((Av_cont ((pw_fam P).c1 0)).mul (Av_cont ((vp_fam P S).c1 0)))).sub
    (continuous_const.mul (Av_cont ((lp_fam P S).c1 0)))

/-- The mean of the generator term is zero, coordinate by coordinate. -/
theorem qt_mean : ∫ y, qt l p q y ∂mu L = 0 := by
  have pr' := prob_pr P
  have a := mu_mul (L := L) q (fun v => v ^ 2)
  have b := mu_mul (L := L) (fun x => l x * p x) (fun _ => 1)
  rw [PairMeans.gauss_two.1, mul_one] at a
  simp only [mul_one, integral_const, probReal_univ, smul_eq_mul] at b
  have s := integral_sub (fam_int P ((S.fam P).2.mul (Fam.npow P (Fam.vel P) 2)) 0) (fam_int P (lp_fam P S) 0)
  have e : ∀ y, qt l p q y = q y.1 * y.2 ^ 2 - l y.1 * p y.1 := fun _ => rfl
  simp only [e]
  rw [s, a, b, ← integral_sub (pr_int P (S.fam P).2) (pr_int P (f := fun x => l x * p x) (lp_fam P S))]
  simp only [S.eq]
  rw [integral_sub (pr_int P (Fam.pot P)) (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]

/-- **The mean of the second derivative vanishes** for every number of coordinates. -/
theorem w_mean (hn : 1 ≤ n) : Integrable (fun z => Av (qt l p q) z + rr l p n z) (rh L n) ∧
    ∫ z, (Av (qt l p q) z + rr l p n z) ∂rh L n = 0 := by
  have pr' := prob_pr P
  have pr2 := prob_rh P (n := n)
  obtain ⟨ε, H⟩ := exists_ex P
  have n0 : (n : ℝ) ≠ 0 := by positivity
  have D0 : (n : ℝ) + 1 ≠ 0 := by positivity
  obtain ⟨a, ha⟩ : ∃ a, a = ∫ x, q x ∂pr L := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = ∫ x, l x * p x ∂pr L := ⟨_, rfl⟩
  have ab : a = b := by
    have := integral_sub (pr_int P (S.fam P).2) (pr_int P (f := fun x => l x * p x) (lp_fam P S))
    simp only [S.eq] at this
    rw [integral_sub (pr_int P (Fam.pot P)) (integrable_const _), integral_const, probReal_univ, one_smul, sub_self] at this
    rw [ha, hb]; linarith
  -- the mean of `Av (f v²)` and of `Av f`
  have key : ∀ (k : ℕ) (f : ℝ → ℝ), Fam L (fun _ y => f y.1) → (∀ z : Phase (Sp n), Av (fun y => y.2 ^ k) z = 1) →
      ∫ z : Phase (Sp n), Av (fun y => f y.1 * y.2 ^ k) z ∂rh L n = ∫ x, f x ∂pr L := fun k f hf hk => by
    obtain ⟨c, hc⟩ : ∃ c, c = ∫ x, f x ∂pr L := ⟨_, rfl⟩
    have F := (hf.sub (Fam.const P c)).mul (Fam.npow P (Fam.vel P) k)
    have z0 := mean_zero P (g := fun y => (f y.1 - c) * y.2 ^ k) F (fun v => by
      change ∫ x, (f x - c) * v ^ k ∂pr L = 0
      rw [integral_mul_const, integral_sub (pr_int P hf) (integrable_const _), integral_const, probReal_univ, one_smul, ← hc,
        sub_self,
        zero_mul]) hn
    have e : ∀ z : Phase (Sp n), Av (fun y => (f y.1 - c) * y.2 ^ k) z = Av (fun y => f y.1 * y.2 ^ k) z - c := fun z => by
      have := av_lin (n := n) (fun y => f y.1 * y.2 ^ k) (fun y => y.2 ^ k) 1 (-c) z
      rw [hk z] at this
      have g : (fun y : LeapMap.Z => 1 * (f y.1 * y.2 ^ k) + -c * y.2 ^ k) = fun y => (f y.1 - c) * y.2 ^ k := by funext y; ring
      rw [g] at this; rw [this]; ring
    simp only [e] at z0
    rw [integral_sub ((av_mem P (hf.mul (Fam.npow P (Fam.vel P) k)) 0).integrable (by norm_num)) (integrable_const _),
      integral_const,
      probReal_univ, one_smul] at z0
    rw [← hc]; linarith
  have k1 := key 2 q (S.fam P).2 av_sq
  have k2 := key 0 (fun x => l x * p x) (lp_fam P S) (fun z => by simpa using av_const (n := n) 1 z)
  have k3 := key 2 (fun x => l x * p x) (lp_fam P S) av_sq
  simp only [pow_zero, mul_one] at k2
  rw [← ha] at k1; rw [← hb] at k2 k3
  obtain ⟨c1, c10, h1⟩ := Fam.pow P (pw_fam P) 0 H.pos 1
  obtain ⟨c2, c20, h2⟩ := Fam.pow P (vp_fam P S) 0 H.pos 1
  have w0 : ∀ z, 0 ≤ exp (ε * En L z) := fun z => (exp_pos _).le
  have o := orth P H (n := n) ((pw_fam P).c1 0) ((vp_fam P S).c1 0) (C := c1 + c2)
    (fun z => (h1 0 (by simp) z).trans (mul_le_mul_of_nonneg_right (by linarith) (w0 z)))
    (fun z => (h2 0 (by simp) z).trans (mul_le_mul_of_nonneg_right (by linarith) (w0 z)))
    (fun v => by simp only [pw]; rw [integral_const_mul, (mean_l P).1, mul_zero])
  have e3 : (fun y : LeapMap.Z => pw l y * (y.2 * p y.1)) = fun y => l y.1 * p y.1 * y.2 ^ 2 := by funext y; rw [pw]; ring
  rw [e3, k3] at o
  have I1 : Integrable (fun z : Phase (Sp n) => Av (qt l p q) z) (rh L n) := (av_mem P (qt_fam P S) 0).integrable (by norm_num)
  have I2 : Integrable (fun z : Phase (Sp n) => Av (pw l) z * Av (fun y => y.2 * p y.1) z) (rh L n) :=
    (av_mem P (pw_fam P) 0).integrable_mul (av_mem P (vp_fam P S) 0)
  have I3 : Integrable (fun z : Phase (Sp n) => Av (fun y => l y.1 * p y.1) z) (rh L n) :=
    (av_mem P (lp_fam P S) 0).integrable (by norm_num)
  have Ir : Integrable (rr l p n) (rh L n) := (I2.const_mul (((n : ℝ) + 1) / n)).sub (I3.const_mul (n : ℝ)⁻¹)
  refine ⟨I1.add Ir, ?_⟩
  have m1 : ∫ z : Phase (Sp n), Av (qt l p q) z ∂rh L n = a - b := by
    have e : ∀ z : Phase (Sp n), Av (qt l p q) z = Av (fun y => q y.1 * y.2 ^ 2) z - Av (fun y => l y.1 * p y.1) z := fun z => by
      have := av_lin (n := n) (fun y => q y.1 * y.2 ^ 2) (fun y => l y.1 * p y.1) 1 (-1) z
      have f : (fun y : LeapMap.Z => 1 * (q y.1 * y.2 ^ 2) + -1 * (l y.1 * p y.1)) = qt l p q := by funext y; rw [qt]; ring
      rw [f] at this; rw [this]; ring
    simp only [e]
    rw [integral_sub ((av_mem P ((S.fam P).2.mul (Fam.npow P (Fam.vel P) 2)) 0).integrable (by norm_num)) I3, k1, k2]
  have m2 : ∫ z : Phase (Sp n), rr l p n z ∂rh L n = 0 := by
    have s := integral_sub (I2.const_mul (((n : ℝ) + 1) / n)) (I3.const_mul (n : ℝ)⁻¹)
    simp only [rr]
    rw [s, integral_const_mul, integral_const_mul, k2]
    have : ∫ z : Phase (Sp n), Av (pw l) z * Av (fun y => y.2 * p y.1) z ∂rh L n = b / ((n : ℝ) + 1) := by
      rw [eq_div_iff D0]; linarith
    rw [this]; field_simp; ring
  rw [integral_add I1 Ir, m1, m2, ab]; ring

/-- The remainder is of smaller order than `D^{-1/2}`. -/
theorem rr_small : (∀ n : ℕ, MemLp (rr l p n) 2 (rh L n)) ∧
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) * ∫ z, rr l p n z ^ 2 ∂rh L n) atTop (𝓝 0) := by
  obtain ⟨ε, H⟩ := exists_ex P
  have cp := (pw_fam P).c1 0
  have cv := (vp_fam P S).c1 0
  obtain ⟨A, A0, hA⟩ := fam_av P H (pw_fam P) 0 2
  obtain ⟨B, B0, hB⟩ := fam_av P H (vp_fam P S) 0 2
  obtain ⟨C, C0, hC⟩ := fam_av P H (lp_fam P S) 0 1
  obtain ⟨c1, c10, k1⟩ := Fam.pow P (pw_fam P) 0 H.pos 2
  obtain ⟨c2, c20, k2⟩ := Fam.pow P (Fam.force P).1 0 H.pos 2
  have w0 : ∀ z, 0 ≤ exp (ε * En L z) := fun z => (exp_pos _).le
  have a4 : ∀ n : ℕ, MemLp (fun z : Phase (Sp n) => Av (pw l) z ^ 2) 2 (rh L n) := fun n => by
    refine (memLp_two_iff_integrable_sq ((Av_cont cp).pow 2).aestronglyMeasurable).mpr
      ((hA n 0 (by simp)).1.congr (.of_forall fun z => ?_))
    simp only [Pi.pow_apply]; ring
  have b4 : ∀ n : ℕ, MemLp (fun z : Phase (Sp n) => Av (fun y => y.2 * p y.1) z ^ 2) 2 (rh L n) := fun n => by
    refine (memLp_two_iff_integrable_sq ((Av_cont cv).pow 2).aestronglyMeasurable).mpr
      ((hB n 0 (by simp)).1.congr (.of_forall fun z => ?_))
    simp only [Pi.pow_apply]; ring
  have ab : ∀ n : ℕ, MemLp (fun z : Phase (Sp n) => Av (pw l) z * Av (fun y => y.2 * p y.1) z) 2 (rh L n) := fun n => by
    refine (memLp_two_iff_integrable_sq ((Av_cont cp).mul (Av_cont cv)).aestronglyMeasurable).mpr
      (((a4 n).integrable_mul (b4 n)).congr (.of_forall fun z => ?_))
    simp only [Pi.mul_apply]; ring
  have c4 : ∀ n : ℕ, MemLp (fun z : Phase (Sp n) => Av (fun y => l y.1 * p y.1) z) 2 (rh L n) := fun n => av_mem P (lp_fam P S) 0
  have M : ∀ n : ℕ, MemLp (rr l p n) 2 (rh L n) :=
    fun n => ((ab n).const_mul (((n : ℝ) + 1) / n)).sub ((c4 n).const_mul (n : ℝ)⁻¹)
  refine ⟨M, ?_⟩
  -- the product of the two averages
  have T1 : Tendsto (fun n : ℕ => ∫ z : Phase (Sp n), (((n : ℝ) + 1) * Av (pw l) z ^ 2) * Av (fun y => y.2 * p y.1)
    z ^ 2 ∂rh L n)
      atTop (𝓝 0) := by
    refine uv (A := 3 * ((c1 + c2) * mo L ε)) (.of_forall fun n => ⟨(a4 n).const_mul _, ?_⟩) (.of_forall b4) ?_
    · have P4 := fourth_m P H (n := n) (C := c1 + c2)
        (fun z => (k1 0 (by simp) z).trans (mul_le_mul_of_nonneg_right (by linarith) (w0 z)))
        (fun z => (k2 0 (by simp) z).trans (mul_le_mul_of_nonneg_right (by linarith) (w0 z)))
      refine le_trans (le_of_eq ?_) P4
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun z => ?_)
      change _ = ((n : ℝ) + 1) ^ 2 * Av (pw l) z ^ 4
      ring
    · have f := fam_lln P H (vp_fam P S) 0
      have m0 : ∫ y : LeapMap.Z, y.2 * p y.1 ∂mu L = 0 := by
        have := mu_mul (L := L) p (fun v => v)
        rw [PairMeans.gauss_two.2, mul_zero] at this
        rw [← this]; congr 1; funext y; ring
      simp only [m0, sub_zero] at f
      refine f.congr fun n => integral_congr_ae (.of_forall fun z => ?_)
      ring
  have T2 : Tendsto (fun n : ℕ => 8 * (∫ z : Phase (Sp n), (((n : ℝ) + 1) * Av (pw l) z ^ 2) * Av (fun y => y.2 * p y.1)
    z ^ 2 ∂rh L n) +
      4 * C * (n : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using (T1.const_mul 8).add ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (4 * C))
  refine squeeze_zero' (.of_forall fun n => mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)) ?_ T2
  filter_upwards [eventually_ge_atTop 1] with n hn
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0 : ℝ) < n := by linarith
  have J1 : Integrable (fun z : Phase (Sp n) => (((n : ℝ) + 1) * Av (pw l) z ^ 2) * Av (fun y => y.2 * p y.1) z ^ 2) (rh L n) :=
    ((a4 n).const_mul ((n : ℝ) + 1)).integrable_mul (b4 n)
  have J2 := (c4 n).integrable_sq
  have b := integral_mono ((M n).integrable_sq.const_mul ((n : ℝ) + 1)) ((J1.const_mul 8).add (J2.const_mul (4 * (n : ℝ)⁻¹)))
    fun z => by
    simp only [Pi.add_apply, rr]
    generalize Av (pw l) z = x
    generalize Av (fun y : LeapMap.Z => y.2 * p y.1) z = y
    generalize Av (fun y : LeapMap.Z => l y.1 * p y.1) z = w
    have i1 : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ n1
    have i0 : 0 < (n : ℝ)⁻¹ := inv_pos.mpr n0
    have r1 : ((n : ℝ) + 1) / n = 1 + (n : ℝ)⁻¹ := by field_simp
    have r2 : ((n : ℝ) + 1) * (n : ℝ)⁻¹ = 1 + (n : ℝ)⁻¹ := by field_simp
    have s : (((n : ℝ) + 1) / n * (x * y) - (n : ℝ)⁻¹ * w) ^ 2 ≤ 2 * (4 * (x * y) ^ 2) + 2 * ((n : ℝ)⁻¹ ^ 2 * w ^ 2) := by
      rw [r1]
      have : (1 + (n : ℝ)⁻¹) ^ 2 ≤ 4 := by nlinarith
      nlinarith [sq_nonneg ((1 + (n : ℝ)⁻¹) * (x * y) + (n : ℝ)⁻¹ * w), mul_le_mul_of_nonneg_right this (sq_nonneg (x * y))]
    calc _ ≤ ((n : ℝ) + 1) * (2 * (4 * (x * y) ^ 2) + 2 * ((n : ℝ)⁻¹ ^ 2 * w ^ 2)) := by gcongr
      _ = 8 * (((n : ℝ) + 1) * x ^ 2 * y ^ 2) + 2 * (((n : ℝ) + 1) * (n : ℝ)⁻¹) * ((n : ℝ)⁻¹ * w ^ 2) := by ring
      _ ≤ 8 * (((n : ℝ) + 1) * x ^ 2 * y ^ 2) + 2 * 2 * ((n : ℝ)⁻¹ * w ^ 2) := by rw [r2]; gcongr; linarith
      _ = _ := by ring
  have s := integral_add (J1.const_mul 8) (J2.const_mul (4 * (n : ℝ)⁻¹))
  simp only [Pi.add_apply] at b s
  rw [s, integral_const_mul, integral_const_mul, integral_const_mul] at b
  refine b.trans ?_
  have := (hC n 0 (by simp)).2
  rw [mul_one] at this
  have i0 : 0 ≤ 4 * (n : ℝ)⁻¹ := by positivity
  nlinarith [mul_le_mul_of_nonneg_left this i0]

/-- The limit expressed through one coordinate. -/
theorem gc_qt : -∫ y, gc L l l1 y * qt l p q y ∂mu L = ∫ x, comb L l l1 p q x ∂pr L := by
  have pr' := prob_pr P
  obtain ⟨F0, F1, F2⟩ := fam_pot P
  obtain ⟨Fp, Fq⟩ := S.fam P
  obtain ⟨a, ha⟩ : ∃ a, a = ∫ x, l1 x ∂pr L := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = ∫ x, l x ^ 2 ∂pr L := ⟨_, rfl⟩
  have G1 := F2.sub (Fam.const P a)
  have G2 := (Fam.npow P F1 2).sub (Fam.const P b)
  have V2 := Fam.npow P (Fam.vel P) 2
  have V4 := Fam.npow P (Fam.vel P) 4
  have Flp := lp_fam P S
  have e : ∀ y : LeapMap.Z, gc L l l1 y * qt l p q y = -(1 / 24) * ((l1 y.1 - a) * q y.1 * y.2 ^ 4) +
    1 / 24 * ((l1 y.1 - a) * (l y.1 * p y.1) * y.2 ^ 2) +
      1 / 12 * ((l y.1 ^ 2 - b) * q y.1 * y.2 ^ 2) - 1 / 12 * ((l y.1 ^ 2 - b) * (l y.1 * p y.1) * 1) := fun y => by
    rw [gc, p1, qt, ← ha, ← hb]; ring
  have K1 := (fam_int P ((G1.mul Fq).mul V4) 0).const_mul (-(1 / 24))
  have K2 := (fam_int P ((G1.mul Flp).mul V2) 0).const_mul (1 / 24)
  have K3 := (fam_int P ((G2.mul Fq).mul V2) 0).const_mul (1 / 12)
  have K4 := (fam_int P ((G2.mul Flp).mul (Fam.one P)) 0).const_mul (1 / 12)
  have s1 := integral_sub ((K1.add K2).add K3) K4
  have s2 := integral_add (K1.add K2) K3
  have s3 := integral_add K1 K2
  simp only [Pi.add_apply] at s1 s2 s3
  have t1 := mu_mul (L := L) (fun x => (l1 x - a) * q x) (fun v => v ^ 4)
  have t2 := mu_mul (L := L) (fun x => (l1 x - a) * (l x * p x)) (fun v => v ^ 2)
  have t3 := mu_mul (L := L) (fun x => (l x ^ 2 - b) * q x) (fun v => v ^ 2)
  have t4 := mu_mul (L := L) (fun x => (l x ^ 2 - b) * (l x * p x)) (fun _ => 1)
  rw [EnergyLaw.gaussian_fourth] at t1
  rw [PairMeans.gauss_two.1, mul_one] at t2 t3
  simp only [mul_one, integral_const, probReal_univ, smul_eq_mul] at t4
  have H1 := (pr_int P (f := fun x => (l1 x - a) * q x) (G1.mul Fq)).const_mul (1 / 8)
  have H2 := (pr_int P (f := fun x => (l1 x - a) * (l x * p x)) (G1.mul Flp)).const_mul (1 / 24)
  have H3 := (pr_int P (f := fun x => (l x ^ 2 - b) * q x) (G2.mul Fq)).const_mul (1 / 12)
  have H4 := (pr_int P (f := fun x => (l x ^ 2 - b) * (l x * p x)) (G2.mul Flp)).const_mul (1 / 12)
  have r1 := integral_add ((H1.sub H2).sub H3) H4
  have r2 := integral_sub (H1.sub H2) H3
  have r3 := integral_sub H1 H2
  simp only [Pi.sub_apply] at r1 r2 r3
  have e2 : ∀ x, comb L l l1 p q x = 1 / 8 * ((l1 x - a) * q x) - 1 / 24 * ((l1 x - a) * (l x * p x)) -
    1 / 12 * ((l x ^ 2 - b) * q x) +
      1 / 12 * ((l x ^ 2 - b) * (l x * p x)) := fun x => by rw [comb, ← ha, ← hb]; ring
  simp only [e, e2]
  rw [r1, r2, r3]
  simp only [mul_one] at s1 ⊢
  rw [s1, s2, s3]
  simp only [integral_const_mul]
  rw [t1, t2, t3, t4]; ring

/-- **`res:product-quartic`(ii)**: the coefficient `-D E[φ (A+B)² ψ_L]` of the clean potential bias at small angle converges to
`E[L₁''] (Var L₁ / 12 - 1/8)` as the number of coordinates grows. -/
theorem coef_limit : Tendsto (fun n : ℕ => -∫ z, Ph L n z * deriv (deriv fun θ => ∑ i, ψ ((fl l n θ z).1 i)) 0 ∂rh L n) atTop
    (𝓝 ((∫ x, l1 x ∂pr L) * (Var[L; pr L] / 12 - 1 / 8))) := by
  obtain ⟨ε, H⟩ := exists_ex P
  obtain ⟨G, G0, hG⟩ := g_sq P H (gc_fam P) (gc_zero P)
  obtain ⟨C, C0, hC⟩ := Bn_sq P H
  obtain ⟨Mr, Tr⟩ := rr_small P S
  have pr2 := fun n => prob_rh P (n := n)
  have Mg : ∀ n : ℕ, MemLp (fun z : Phase (Sp n) => Av (gc L l l1) z) 2 (rh L n) := fun n => av_mem P (gc_fam P) 0
  have Mq : ∀ n : ℕ, MemLp (fun z : Phase (Sp n) => Av (qt l p q) z) 2 (rh L n) := fun n => av_mem P (qt_fam P S) 0
  have Mw : ∀ n : ℕ, MemLp (fun z : Phase (Sp n) => Av (qt l p q) z + rr l p n z) 2 (rh L n) := fun n => (Mq n).add (Mr n)
  -- the main term
  have T1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * ∫ z : Phase (Sp n), Av (gc L l l1) z * Av (qt l p q) z ∂rh L n) atTop
      (𝓝 (∫ y, gc L l l1 y * qt l p q y ∂mu L)) := by
    refine (fam_mean P H ((gc_fam P).mul (qt_fam P S)) 0).congr fun n => ?_
    obtain ⟨c1, c10, h1⟩ := Fam.pow P (gc_fam P) 0 H.pos 1
    obtain ⟨c2, c20, h2⟩ := Fam.pow P (qt_fam P S) 0 H.pos 1
    have w0 : ∀ z, 0 ≤ exp (ε * En L z) := fun z => (exp_pos _).le
    exact (orth P H (n := n) ((gc_fam P).c1 0) ((qt_fam P S).c1 0) (C := c1 + c2)
      (fun z => (h1 0 (by simp) z).trans (mul_le_mul_of_nonneg_right (by linarith) (w0 z)))
      (fun z => (h2 0 (by simp) z).trans (mul_le_mul_of_nonneg_right (by linarith) (w0 z))) (gc_zero P)).symm
  -- the remainder of the second derivative
  have T2 : Tendsto (fun n : ℕ => ∫ z : Phase (Sp n), (√((n : ℝ) + 1) * Av (gc L l l1) z)
    * (√((n : ℝ) + 1) * rr l p n z) ∂rh L n) atTop
      (𝓝 0) := by
    refine uv (A := G) (.of_forall fun n => ⟨(Mg n).const_mul _, ?_⟩) (.of_forall fun n => (Mr n).const_mul _) ?_
    · simp only [mul_pow, sq_sqrt (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity)]
      rw [integral_const_mul]; exact (hG n).2
    · refine Tr.congr fun n => ?_
      simp only [mul_pow, sq_sqrt (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity)]
      rw [integral_const_mul]
  -- the second derivative vanishes in mean square
  have Tw : Tendsto (fun n : ℕ => ∫ z : Phase (Sp n), (Av (qt l p q) z + rr l p n z) ^ 2 ∂rh L n) atTop (𝓝 0) := by
    obtain ⟨c, c0, hc⟩ := Fam.pow P (qt_fam P S) 0 H.pos 3
    have f := MeanLln.lln2 P H ((qt_fam P S).c1 0) (hc 0 (by simp))
    rw [qt_mean P S] at f
    simp only [sub_zero] at f
    have g := (f.const_mul 2).add (Tr.const_mul 2)
    simp only [mul_zero, add_zero] at g
    refine squeeze_zero (fun n => integral_nonneg fun _ => sq_nonneg _) (fun n => ?_) g
    have m := integral_mono (Mw n).integrable_sq (((Mq n).integrable_sq.const_mul 2).add ((Mr n).integrable_sq.const_mul 2))
      fun z => by
      simp only [Pi.add_apply]
      nlinarith [sq_nonneg (Av (qt l p q) z - rr l p n z)]
    have s := integral_add ((Mq n).integrable_sq.const_mul 2) ((Mr n).integrable_sq.const_mul 2)
    simp only [Pi.add_apply] at m s
    rw [s, integral_const_mul, integral_const_mul] at m
    refine m.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ zero_le_two))
    have : 0 ≤ ∫ z, rr l p n z ^ 2 ∂rh L n := integral_nonneg fun _ => sq_nonneg _
    have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  -- the corrections of order `1/D` to the modifier
  have MB : ∀ n : ℕ, 1 ≤ n → MemLp (Bn l n) 2 (rh L n) := fun n hn =>
    (memLp_two_iff_integrable_sq (Bn_cont P).aestronglyMeasurable).mpr (hC n hn).1
  have T3 : Tendsto (fun n : ℕ => ∫ z : Phase (Sp n), (((n : ℝ) + 1) * Bn l n z) * (Av (qt l p q) z + rr l p n z) ∂rh L n)
    atTop (𝓝 0) := by
    refine uv (A := 2 * C) ?_ (.of_forall Mw) Tw
    filter_upwards [eventually_ge_atTop 1] with n hn
    refine ⟨(MB n hn).const_mul _, ?_⟩
    have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have n0 : (0 : ℝ) < n := by linarith
    simp only [mul_pow]
    rw [integral_const_mul]
    have h := (hC n hn).2
    calc ((n : ℝ) + 1) ^ 2 * ∫ z, Bn l n z ^ 2 ∂rh L n = ((n : ℝ) + 1) * (((n : ℝ) + 1) * ∫ z, Bn l n z ^ 2 ∂rh L n) := by ring
      _ ≤ ((n : ℝ) + 1) * (C / n) := by gcongr
      _ ≤ (2 * n) * (C / n) := by gcongr; linarith
      _ = 2 * C := by field_simp
  have T := ((T1.add T2).add T3).neg
  rw [add_zero, add_zero, gc_qt P S, closed P S] at T
  refine T.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  congr 1
  have D0 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = -(∫ x, l1 x ∂pr L) / 24 + (∫ x, l x ^ 2 ∂pr L) / 12 := ⟨_, rfl⟩
  have e : ∀ z, Ph L n z * deriv (deriv fun θ => ∑ i, ψ ((fl l n θ z).1 i)) 0 =
      ((n : ℝ) + 1) * (Av (gc L l l1) z * Av (qt l p q) z) + (√((n : ℝ) + 1) * Av (gc L l l1) z) * (√((n : ℝ) + 1) * rr l p n z)
      +
        (((n : ℝ) + 1) * Bn l n z) * (Av (qt l p q) z + rr l p n z) + κ * ((n : ℝ) + 1) * (Av (qt l p q) z + rr l p n z) :=
        fun z => by
    have s := mul_self_sqrt D0
    have b : Ph L n z = Av (gc L l l1) z + κ + Bn l n z := by rw [ph_eq P hn, av_p1, hκ, Bn]
    rw [second_eq P S hn, b]
    linear_combination (-(Av (gc L l l1) z * rr l p n z)) * s
  obtain ⟨Iw, w0⟩ := w_mean P S hn
  have I1 := ((Mg n).integrable_mul (Mq n)).const_mul ((n : ℝ) + 1)
  have I2 := ((Mg n).const_mul (√((n : ℝ) + 1))).integrable_mul ((Mr n).const_mul (√((n : ℝ) + 1)))
  have I3 := ((MB n hn).const_mul ((n : ℝ) + 1)).integrable_mul (Mw n)
  have s1 := integral_add ((I1.add I2).add I3) (Iw.const_mul (κ * ((n : ℝ) + 1)))
  have s2 := integral_add (I1.add I2) I3
  have s3 := integral_add I1 I2
  simp only [Pi.add_apply, Pi.mul_apply] at s1 s2 s3
  simp only [e]
  rw [s1, s2, s3, integral_const_mul, integral_const_mul, w0, mul_zero, add_zero]

end

end RTS.MeanCoef
