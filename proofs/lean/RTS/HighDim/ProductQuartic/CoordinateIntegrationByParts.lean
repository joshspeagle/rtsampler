import RTS.HighDim.ProductQuartic.QuarticVariancePositive

/-!
# Integration by parts for one coordinate and the limiting bias coefficient (paper: `res:product-quartic`(ii))

`ibp`: `∫ (u' - u L₁') dπ₁ = 0`. `Sol`: a solution of the one-coordinate equation `ψ'' - L₁' ψ' = L₁ - ∫ L₁ dπ₁`. `closed`: the
combination of covariances that appears in the limit of the bias coefficient equals `E[L₁''] (Var L₁ / 12 - 1/8)`, whatever
the solution.
-/

open Real MeasureTheory Measure ProbabilityTheory Metric Set Filter Topology
open scoped ENNReal

namespace RTS.MeanIbp

open MeanStart MeanResponse MeanShadow MeanField
open PairLaw (mu En)
open MeanFree (Po)

variable {L l l1 : ℝ → ℝ}

theorem ibp (P : Po L l l1) {u u' : ℝ → ℝ} (hu : ∀ x, HasDerivAt u (u' x) x) (Fu : Fam L fun _ y => u y.1)
    (Fu' : Fam L fun _ y => u' y.1) :
    ∫ x, (u' x - u x * l x) ∂pr L = 0 := by
  have I1 := pr_int P Fu
  have I2 := pr_int P Fu'
  have I3 := pr_int P (f := fun x => u x * l x) (Fu.mul (Fam.force P).1)
  have a := (integrable_tilted_iff (int_L P) _).mp I1
  have b := (integrable_tilted_iff (int_L P) _).mp (I2.sub I3)
  simp only [smul_eq_mul, Pi.sub_apply] at a b
  have d : ∀ x, HasDerivAt (fun x => exp (-L x) * u x) (exp (-L x) * (u' x - u x * l x)) x := fun x => by
    have := ((P.d0 x).fun_neg.exp).fun_mul (hu x)
    exact this.congr_deriv (by ring)
  have z := integral_eq_zero_of_hasDerivAt_of_integrable d b a
  rw [integral_tilted]
  have e : ∀ x, (exp (-L x) / ∫ x, exp (-L x)) • (u' x - u x * l x) = (∫ x, exp (-L x))⁻¹ * (exp (-L x) * (u' x - u x * l x)) :=
    fun x => by
    rw [smul_eq_mul]; ring
  simp only [e]
  rw [integral_const_mul, z, mul_zero]

/-- The potential and its derivatives as functions of the position. -/
theorem fam_pot (P : Po L l l1) : (Fam L fun _ y => L y.1) ∧ (Fam L fun _ y => l y.1) ∧ Fam L fun _ y => l1 y.1 :=
  ⟨Fam.pot P, (Fam.force P).1, (Fam.force P).2⟩

/-- The mean force vanishes, and `E[L₁'²] = E[L₁'']`. -/
theorem mean_l (P : Po L l l1) : ∫ x, l x ∂pr L = 0 ∧ ∫ x, l x ^ 2 ∂pr L = ∫ x, l1 x ∂pr L := by
  obtain ⟨F0, F1, F2⟩ := fam_pot P
  constructor
  · have := ibp P (u := fun _ => 1) (u' := fun _ => 0) (fun x => hasDerivAt_const x 1) (Fam.one P) (Fam.const P 0)
    have e : ∀ x, (0 : ℝ) - 1 * l x = -1 * l x := fun x => by ring
    simp only [e] at this
    rw [integral_const_mul] at this; linarith
  · have := ibp P (u := l) (u' := l1) P.d1 F1 F2
    have s := integral_sub (pr_int P F2) (pr_int P (f := fun x => l x * l x) (F1.mul F1))
    rw [s] at this
    simp only [sq]; linarith

/-- `Cov(L₁'' - L₁'², L₁) = -E[L₁'']`. -/
theorem cov_gen (P : Po L l l1) : ∫ x, (l1 x - l x ^ 2) * L x ∂pr L = -∫ x, l1 x ∂pr L := by
  obtain ⟨F0, F1, F2⟩ := fam_pot P
  have := ibp P (u := fun x => l x * L x) (u' := fun x => l1 x * L x + l x * l x) (fun x => (P.d1 x).fun_mul (P.d0 x))
    (F1.mul F0)
    ((F2.mul F0).add (F1.mul F1))
  have e : ∀ x, l1 x * L x + l x * l x - l x * L x * l x = (l1 x - l x ^ 2) * L x + l x ^ 2 := fun x => by ring
  simp only [e] at this
  have s := integral_add (pr_int P (f := fun x => (l1 x - l x ^ 2) * L x) ((F2.sub (Fam.npow P F1 2)).mul F0))
    (pr_int P (f := fun x => l x ^ 2) (Fam.npow P F1 2))
  rw [s, (mean_l P).2] at this
  linarith

/-- A solution of the one-coordinate equation, with derivatives `p`, `q`. -/
structure Sol (L l : ℝ → ℝ) (ψ p q : ℝ → ℝ) : Prop where
  d1 : ∀ x, HasDerivAt ψ (p x) x
  d2 : ∀ x, HasDerivAt p (q x) x
  eq : ∀ x, q x - l x * p x = L x - ∫ x, L x ∂pr L
  gr : ∀ ε > 0, ∃ C, ∀ x, |p x| ≤ C * exp (ε * L x)

variable {ψ p q : ℝ → ℝ}

theorem Sol.fam (P : Po L l l1) (S : Sol L l ψ p q) : (Fam L fun _ y => p y.1) ∧ Fam L fun _ y => q y.1 := by
  have cp : Continuous p := continuous_iff_continuousAt.mpr fun x => (S.d2 x).continuousAt
  have a : Fam L fun _ y => p y.1 := by
    refine ⟨cp.comp (continuous_fst.comp continuous_snd), fun Θ ε hε => ?_⟩
    obtain ⟨C, hC⟩ := S.gr ε hε
    refine ⟨|C|, abs_nonneg _, fun _ _ z => (hC z.1).trans ?_⟩
    have : ε * L z.1 ≤ ε * En L z := by rw [En]; nlinarith [mul_nonneg hε.le (sq_nonneg z.2)]
    calc C * exp (ε * L z.1) ≤ |C| * exp (ε * L z.1) := by gcongr; exact le_abs_self _
      _ ≤ _ := by gcongr
  refine ⟨a, ?_⟩
  have b := ((Fam.force P).1.mul a).add ((Fam.pot P).sub (Fam.const P (∫ x, L x ∂pr L)))
  have e : (fun (_ : ℝ) (y : LeapMap.Z) => l y.1 * p y.1 + (L y.1 - ∫ x, L x ∂pr L)) = fun _ y => q y.1 := by
    funext _ y; linarith [S.eq y.1]
  rwa [e] at b

/-- `E[G' ψ'] = -E[G (L₁ - E L₁)]`. -/
theorem Sol.pair (P : Po L l l1) (S : Sol L l ψ p q) {G G' : ℝ → ℝ} (hG : ∀ x, HasDerivAt G (G' x) x)
    (F : Fam L fun _ y => G y.1)
    (F' : Fam L fun _ y => G' y.1) : ∫ x, G' x * p x ∂pr L = -∫ x, G x * (L x - ∫ x, L x ∂pr L) ∂pr L := by
  obtain ⟨Fp, Fq⟩ := S.fam P
  have i := ibp P (u := fun x => G x * p x) (u' := fun x => G' x * p x + G x * q x) (fun x => (hG x).fun_mul (S.d2 x)) (F.mul Fp)
    ((F'.mul Fp).add (F.mul Fq))
  have e : ∀ x, G' x * p x + G x * q x - G x * p x * l x = G' x * p x + G x * (L x - ∫ x, L x ∂pr L) := fun x => by
    rw [← S.eq x]; ring
  simp only [e] at i
  have s := integral_add (pr_int P (f := fun x => G' x * p x) (F'.mul Fp)) (pr_int P (f := fun x => G x * (L x - ∫ x, L x ∂pr L))
    (F.mul ((Fam.pot P).sub (Fam.const P _))))
  rw [s] at i; linarith

/-- The centred combination that appears in the limit of the bias coefficient. -/
noncomputable def comb (L l l1 p q : ℝ → ℝ) (x : ℝ) : ℝ :=
  1 / 8 * (l1 x - ∫ x, l1 x ∂pr L) * q x - 1 / 24 * (l1 x - ∫ x, l1 x ∂pr L) * (l x * p x) -
    1 / 12 * (l x ^ 2 - ∫ x, l x ^ 2 ∂pr L) * q x + 1 / 12 * (l x ^ 2 - ∫ x, l x ^ 2 ∂pr L) * (l x * p x)

/-- **The closed form of the limiting coefficient.** -/
theorem closed (P : Po L l l1) (S : Sol L l ψ p q) :
    ∫ x, comb L l l1 p q x ∂pr L = (∫ x, l1 x ∂pr L) * (Var[L; pr L] / 12 - 1 / 8) := by
  have pr' := prob_pr P
  obtain ⟨F0, F1, F2⟩ := fam_pot P
  obtain ⟨Fp, Fq⟩ := S.fam P
  obtain ⟨-, m2⟩ := mean_l P
  have cg := cov_gen P
  obtain ⟨a, ha⟩ : ∃ a, a = ∫ x, l1 x ∂pr L := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = ∫ x, L x ∂pr L := ⟨_, rfl⟩
  have v : Var[L; pr L] = ∫ x, L x ^ 2 ∂pr L - m ^ 2 := by
    have M : MemLp L 2 (pr L) := (memLp_two_iff_integrable_sq P.cL.aestronglyMeasurable).mpr (pr_int P (f := fun x => L x ^ 2)
      (Fam.npow P F0 2))
    rw [variance_eq_sub M, hm]; rfl
  -- the pairing with `G = L₁'²/2 - a L₁`
  have k := S.pair P (G := fun x => l x ^ 2 / 2 - a * L x) (G' := fun x => (l1 x - a) * l x) (fun x => by
      have := (((P.d1 x).fun_pow 2).div_const 2).fun_sub ((P.d0 x).const_mul a)
      exact this.congr_deriv (by push_cast; ring))
    (by
      have := ((Fam.npow P F1 2).const_mul (1 / 2)).sub (F0.const_mul a)
      have e : (fun (_ : ℝ) (y : LeapMap.Z) => 1 / 2 * l y.1 ^ 2 - a * L y.1) = fun _ y => l y.1 ^ 2 / 2 - a * L y.1 :=
        by funext _ y; ring
      rwa [e] at this)
    ((F2.sub (Fam.const P a)).mul F1)
  rw [← hm] at k
  -- the elementary integrals
  have I0 := pr_int P F0
  have I1 := pr_int P F2
  have I2 := pr_int P (f := fun x => l x ^ 2) (Fam.npow P F1 2)
  have I3 := pr_int P (f := fun x => l1 x * L x) (F2.mul F0)
  have I4 := pr_int P (f := fun x => l x ^ 2 * L x) ((Fam.npow P F1 2).mul F0)
  have I5 := pr_int P (f := fun x => L x ^ 2) (Fam.npow P F0 2)
  have I6 := pr_int P (f := fun x => (l1 x - a) * l x * p x) (((F2.sub (Fam.const P a)).mul F1).mul Fp)
  have c1 : ∫ x, l1 x * L x ∂pr L - ∫ x, l x ^ 2 * L x ∂pr L = -a := by
    rw [ha, ← cg, ← integral_sub I3 I4]; congr 1; funext x; ring
  have k2 : ∫ x, (l x ^ 2 / 2 - a * L x) * (L x - m) ∂pr L = 1 / 2 * ∫ x, l x ^ 2 * L x ∂pr L - a * ∫ x, L x ^ 2 ∂pr L -
      m / 2 * ∫ x, l x ^ 2 ∂pr L + a * m * ∫ x, L x ∂pr L := by
    have e : ∀ x, (l x ^ 2 / 2 - a * L x) * (L x - m) = 1 / 2 * (l x ^ 2 * L x) - a * L x ^ 2 - m / 2 * l x ^ 2 + a * m * L x :=
      fun x => by ring
    have s1 := integral_add (((I4.const_mul (1 / 2)).sub (I5.const_mul a)).sub (I2.const_mul (m / 2))) (I0.const_mul (a * m))
    have s2 := integral_sub ((I4.const_mul (1 / 2)).sub (I5.const_mul a)) (I2.const_mul (m / 2))
    have s3 := integral_sub (I4.const_mul (1 / 2)) (I5.const_mul a)
    simp only [Pi.sub_apply] at s1 s2 s3
    simp only [e]
    rw [s1, s2, s3, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
  have e : ∀ x, comb L l l1 p q x = 1 / 12 * ((l1 x - a) * l x * p x) + 1 / 8 * (l1 x * L x) - 1 / 12 * (l x ^ 2 * L x) -
    m / 8 * l1 x +
      m / 12 * l x ^ 2 - a / 24 * L x + a * m / 24 := fun x => by
    have q0 : q x = l x * p x + (L x - m) := by rw [hm]; linarith [S.eq x]
    rw [comb, m2, ← ha, q0]; ring
  have t1 := integral_add (((((I6.const_mul (1 / 12)).add (I3.const_mul (1 / 8))).sub (I4.const_mul (1 / 12))).sub
    (I1.const_mul (m / 8))).add
    (I2.const_mul (m / 12)) |>.sub (I0.const_mul (a / 24))) (integrable_const (a * m / 24))
  have t2 := integral_sub ((((I6.const_mul (1 / 12)).add (I3.const_mul (1 / 8))).sub (I4.const_mul (1 / 12))).sub
    (I1.const_mul (m / 8)) |>.add
    (I2.const_mul (m / 12))) (I0.const_mul (a / 24))
  have t3 := integral_add (((I6.const_mul (1 / 12)).add (I3.const_mul (1 / 8))).sub (I4.const_mul (1 / 12)) |>.sub
    (I1.const_mul (m / 8)))
    (I2.const_mul (m / 12))
  have t4 := integral_sub (((I6.const_mul (1 / 12)).add (I3.const_mul (1 / 8))).sub (I4.const_mul (1 / 12)))
    (I1.const_mul (m / 8))
  have t5 := integral_sub ((I6.const_mul (1 / 12)).add (I3.const_mul (1 / 8))) (I4.const_mul (1 / 12))
  have t6 := integral_add (I6.const_mul (1 / 12)) (I3.const_mul (1 / 8))
  simp only [Pi.sub_apply, Pi.add_apply] at t1 t2 t3 t4 t5 t6
  simp only [e]
  rw [t1, t2, t3, t4, t5, t6]
  simp only [integral_const_mul, integral_const, probReal_univ, one_smul]
  rw [k, k2, v, ← ha, ← hm, m2, ← ha]
  linear_combination (1 / 8) * c1

end RTS.MeanIbp
