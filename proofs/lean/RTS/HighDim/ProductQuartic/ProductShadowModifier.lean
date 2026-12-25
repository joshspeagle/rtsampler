import RTS.HighDim.ProductQuartic.ProductEnergyHighDim
import RTS.Bias.Shadow.ShadowStatements

/-!
# The shadow modifier of a product target (paper: `res:product-quartic`)

`Ph L n` is the function `φ` of `thm:shadow` for DKD on the product target. `ph_eq`: it is the average of the one-coordinate
modifier `φ₁` up to terms of order `1/D`. `full_limit`: `D Var[φ(z_θ) - φ(z_0)]` along the exact flow has the limit of
`shadow_limit`.
-/

open Real MeasureTheory Measure ProbabilityTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace RTS.MeanPhi

open Sampler MartsLimit ProductStart MeanStart MeanResponse MeanDuhamel MeanCorrelation MeanField MeanShadow
open KickStep (avg)
open PairLaw (mu En)
open MeanFree (Po X phi phi_zero)
open SamplerRun (sv LD co)
open ShadowThm (scr Hess)

variable {L l l1 l2 : ℝ → ℝ} {n : ℕ} {ε : ℝ}

/-- The function `φ` of `thm:shadow` for DKD on the product target in dimension `n + 1`. -/
noncomputable def Ph (L : ℝ → ℝ) (n : ℕ) (z : Phase (Sp n)) : ℝ :=
  KdkGeneral.phiD (Hess (LD L (lz1 L))) (scr (LD L (lz1 L))) (cod (Sp n) : ℝ)⁻¹ z.1 z.2

theorem grad_eq (P : Po L l l1) (b : ℝ) : gradient (LD (n := n) L b) = sv l := by
  funext x
  rw [((score P b).grad x).gradient]
  ext i; simp [sv]

theorem scr_eq (P : Po L l l1) (b : ℝ) : scr (LD (n := n) L b) = sv fun y => -l y := by
  funext x
  rw [scr, grad_eq P]
  ext i; simp [sv]

theorem hess_eq (P : Po L l l1) (b : ℝ) (x u : Sp n) (i : Fin (n + 1)) : (Hess (LD L b) x u) i = l1 (x i) * u i := by
  have d : HasFDerivAt (sv l : Sp n → Sp n) (fderiv ℝ (sv l) x) x := by
    refine DifferentiableAt.hasFDerivAt ?_
    have : ContDiff ℝ 1 (sv l : Sp n → Sp n) := contDiff_euclidean.mpr fun i =>
      (P.Cl.of_le (by norm_num)).comp (contDiff_euclidean.mp contDiff_id i)
    exact this.differentiable one_ne_zero x
  have a := (EuclideanSpace.proj i : Sp n →L[ℝ] ℝ).hasFDerivAt.comp x d
  have b' : HasFDerivAt (fun x : Sp n => l (x i)) (l1 (x i) • (EuclideanSpace.proj i : Sp n →L[ℝ] ℝ)) x :=
    (P.d1 (x i)).comp_hasFDerivAt x (EuclideanSpace.proj i : Sp n →L[ℝ] ℝ).hasFDerivAt
  have e := a.unique b'
  have := congrArg (fun T : Sp n →L[ℝ] ℝ => T u) e
  rw [Hess, grad_eq P]
  simpa using this

/-- **The modifier of the product target.** -/
theorem ph_eq (P : Po L l l1) (hn : 1 ≤ n) (z : Phase (Sp n)) :
    Ph L n z = Av (p1 l l1) z + (1 / (12 * (n : ℝ)) * Av (fun y => l y.1 ^ 2) z - ((n : ℝ) + 1) / (12 * n) * Av (pw l) z ^ 2) :=
    by
  have n0 : (n : ℝ) ≠ 0 := by positivity
  have D0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have sq := sq_sqrt D0.le
  have a : ⟪(z.2 : Sp n), Hess (LD L (lz1 L)) z.1 z.2⟫ = ((n : ℝ) + 1) * (Av (fun y => l1 y.1 * y.2 ^ 2) z / ((n : ℝ) + 1)) := by
    rw [mul_div_cancel₀ _ D0.ne', SamplerRun.inner_sum, Av_eq, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hess_eq P]; simp only [co]
    rw [mul_pow, sq]; field_simp
  have b : ‖(sv (fun y => -l y) z.1 : Sp n)‖ ^ 2 = ((n : ℝ) + 1) * Av (fun y => l y.1 ^ 2) z := by
    rw [SamplerRun.norm_sum, Av_eq, mul_div_cancel₀ _ D0.ne']
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [sv, co]
  have c : ⟪(sv (fun y => -l y) z.1 : Sp n), (z.2 : Sp n)⟫ ^ 2 = ((n : ℝ) + 1) * Av (pw l) z ^ 2 := by
    have : √((n : ℝ) + 1) * ⟪(sv (fun y => -l y) z.1 : Sp n), (z.2 : Sp n)⟫ = -(((n : ℝ) + 1) * Av (pw l) z) := by
      rw [SamplerRun.inner_sum, Av_eq, mul_div_cancel₀ _ D0.ne', Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [sv, co, pw]; ring
    have h2 := congrArg (· ^ 2) this
    simp only [mul_pow, neg_sq, sq] at h2
    have : ((n : ℝ) + 1) * (⟪(sv (fun y => -l y) z.1 : Sp n), (z.2 : Sp n)⟫ ^ 2 - ((n : ℝ) + 1) * Av (pw l) z ^ 2) = 0 :=
      by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h D0.ne'
    · linarith
  have e : Av (p1 l l1) z = -1 / 24 * Av (fun y => l1 y.1 * y.2 ^ 2) z + 1 / 12 * Av (fun y => l y.1 ^ 2) z := by
    rw [← av_lin]; congr 1; funext y; rw [p1]; ring
  rw [Ph, KdkGeneral.phiD, a, ShadowMain.perp_eq, scr_eq P, b, c, e, cod_Sp]
  field_simp; ring

/-- Perturbation of a variance. -/
theorem var_pert {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {ν : ∀ n, Measure (Ω n)} {A B : ∀ n, Ω n → ℝ} {c : ℝ} {N : ℕ}
    (hν : ∀ n, IsProbabilityMeasure (ν n)) (mA : ∀ n ≥ N, MemLp (A n) 2 (ν n)) (mB : ∀ n ≥ N, MemLp (B n) 2 (ν n))
    (hA : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * Var[A n; ν n]) atTop (𝓝 c))
    (hB : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * ∫ z, B n z ^ 2 ∂ν n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) * Var[fun z => A n z + B n z; ν n]) atTop (𝓝 c) := by
  have key : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * Var[fun z => A n z + B n z; ν n] - ((n : ℝ) + 1) * Var[A n; ν n])
    atTop (𝓝 0) := by
    refine kappa (A := c + 1) (y := fun n : ℕ => ((n : ℝ) + 1) * ∫ z, B n z ^ 2 ∂ν n)
      (z := fun n : ℕ => ((n : ℝ) + 1) * ∫ z, B n z ^ 2 ∂ν n)
      (fun κ hκ => ?_) hB hB
    filter_upwards [eventually_ge_atTop N, hA.eventually_le_const (show c < c + 1 by linarith)] with n hn h1
    have := hν n
    have a := mA n hn
    have b := mB n hn
    have D0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have s : Var[fun z => A n z + B n z; ν n] = Var[A n; ν n] + 2 * cov[A n, B n; ν n] + Var[B n; ν n] := variance_add a b
    have s1 : 0 ≤ κ ^ 2 * Var[A n; ν n] + 2 * (κ * cov[A n, B n; ν n]) + Var[B n; ν n] := by
      have h := variance_add (a.const_mul κ) b
      have v := variance_nonneg ((fun z => κ * A n z) + B n) (ν n)
      rw [h] at v
      have e1 : Var[fun z => κ * A n z; ν n] = κ ^ 2 * Var[A n; ν n] := variance_const_mul κ (A n) (ν n)
      have e2 : cov[fun z => κ * A n z, B n; ν n] = κ * cov[A n, B n; ν n] := covariance_const_mul_left κ
      rwa [e1, e2] at v
    have s2 : 0 ≤ κ ^ 2 * Var[A n; ν n] - 2 * (κ * cov[A n, B n; ν n]) + Var[B n; ν n] := by
      have h := variance_sub (a.const_mul κ) b
      have v := variance_nonneg ((fun z => κ * A n z) - B n) (ν n)
      rw [h] at v
      have e1 : Var[fun z => κ * A n z; ν n] = κ ^ 2 * Var[A n; ν n] := variance_const_mul κ (A n) (ν n)
      have e2 : cov[fun z => κ * A n z, B n; ν n] = κ * cov[A n, B n; ν n] := covariance_const_mul_left κ
      rwa [e1, e2] at v
    have vB : Var[B n; ν n] ≤ ∫ z, B n z ^ 2 ∂ν n := variance_le_expectation_sq b.aestronglyMeasurable
    have vB0 := variance_nonneg (B n) (ν n)
    have cb : |2 * cov[A n, B n; ν n]| ≤ κ * Var[A n; ν n] + κ⁻¹ * Var[B n; ν n] := by
      have e1 : κ * Var[A n; ν n] + κ⁻¹ * Var[B n; ν n] + 2 * cov[A n, B n; ν n] =
          κ⁻¹ * (κ ^ 2 * Var[A n; ν n] + 2 * (κ * cov[A n, B n; ν n]) + Var[B n; ν n]) := by field_simp; ring
      have e2 : κ * Var[A n; ν n] + κ⁻¹ * Var[B n; ν n] - 2 * cov[A n, B n; ν n] =
          κ⁻¹ * (κ ^ 2 * Var[A n; ν n] - 2 * (κ * cov[A n, B n; ν n]) + Var[B n; ν n]) := by field_simp; ring
      have p1 := mul_nonneg (inv_pos.mpr hκ).le s1
      have p2 := mul_nonneg (inv_pos.mpr hκ).le s2
      rw [abs_le]; constructor <;> linarith
    have fin : |Var[fun z => A n z + B n z; ν n] - Var[A n; ν n]| ≤ κ * Var[A n; ν n] + κ⁻¹ * ∫ z, B n z ^ 2 ∂ν n +
      ∫ z, B n z ^ 2 ∂ν n := by
      rw [s, show Var[A n; ν n] + 2 * cov[A n, B n; ν n] + Var[B n; ν n] - Var[A n; ν n] = 2 * cov[A n, B n; ν n] +
        Var[B n; ν n] by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg vB0]
      have := mul_le_mul_of_nonneg_left vB (inv_pos.mpr hκ).le
      linarith
    rw [← mul_sub, abs_mul, abs_of_pos D0]
    calc _ ≤ ((n : ℝ) + 1) * (κ * Var[A n; ν n] + κ⁻¹ * ∫ z, B n z ^ 2 ∂ν n + ∫ z, B n z ^ 2 ∂ν n) := by gcongr
      _ = κ * (((n : ℝ) + 1) * Var[A n; ν n]) + κ⁻¹ * (((n : ℝ) + 1) * ∫ z, B n z ^ 2 ∂ν n) + ((n : ℝ) + 1) * ∫ z,
        B n z ^ 2 ∂ν n := by ring
      _ ≤ _ := by gcongr
  have := key.add hA
  simpa using this

/-- The terms of order `1/D`. -/
noncomputable def Bn (l : ℝ → ℝ) (n : ℕ) (z : Phase (Sp n)) : ℝ :=
  1 / (12 * (n : ℝ)) * Av (fun y => l y.1 ^ 2) z - ((n : ℝ) + 1) / (12 * n) * Av (pw l) z ^ 2

theorem Bn_cont (P : Po L l l1) : Continuous (Bn l n) :=
  (continuous_const.mul (Av_cont ((P.cl.comp continuous_fst).pow 2))).sub
  (continuous_const.mul ((Av_cont ((pw_fam P).c1 0)).pow 2))

theorem Bn_sq (P : Po L l l1) (H : Ex L ε) : ∃ C, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → Integrable (fun z => Bn l n z ^ 2) (rh L n) ∧
    ((n : ℝ) + 1) * ∫ z, Bn l n z ^ 2 ∂rh L n ≤ C / n := by
  obtain ⟨C, C0, hC⟩ := fam_av P H (Fam.npow P (Fam.force P).1 2) 0 1
  obtain ⟨D, D0, hD⟩ := fam_av P H (pw_fam P) 0 2
  obtain ⟨c1, c10, k1⟩ := Fam.pow P (pw_fam P) 0 H.pos 2
  obtain ⟨c2, c20, k2⟩ := Fam.pow P (Fam.force P).1 0 H.pos 2
  have w0 : ∀ z, 0 ≤ exp (ε * En L z) := fun z => (exp_pos _).le
  have M0 := mo_nonneg L ε
  refine ⟨4 * C + 4 * (3 * ((c1 + c2) * mo L ε)), by positivity, fun n hn => ?_⟩
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0 : ℝ) < n := by linarith
  have N0 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have P4 := fourth_m P H (n := n) (C := c1 + c2)
    (fun z => (k1 0 (by simp) z).trans (mul_le_mul_of_nonneg_right (by linarith) (w0 z)))
    (fun z => (k2 0 (by simp) z).trans (mul_le_mul_of_nonneg_right (by linarith) (w0 z)))
  have a := hC n 0 (by simp)
  have I4 : Integrable (fun z : Phase (Sp n) => Av (pw l) z ^ 4) (rh L n) := (hD n 0 (by simp)).1
  have I2 : Integrable (fun z : Phase (Sp n) => Av (fun y => l y.1 ^ 2) z ^ 2) (rh L n) := by simpa using a.1
  have b2 : ∫ z : Phase (Sp n), Av (fun y => l y.1 ^ 2) z ^ 2 ∂rh L n ≤ C := by simpa using a.2
  have J := (I2.const_mul (2 / (n : ℝ) ^ 2)).add (I4.const_mul 2)
  have p : ∀ z : Phase (Sp n), Bn l n z ^ 2 ≤ 2 / (n : ℝ) ^ 2 * Av (fun y => l y.1 ^ 2) z ^ 2 + 2 * Av (pw l) z ^ 4 :=
    fun z => by
    rw [Bn]
    generalize Av (fun y => l y.1 ^ 2) z = u
    generalize Av (pw l) z = m
    have h1 : (1 / (12 * (n : ℝ)) * u - ((n : ℝ) + 1) / (12 * n) * m ^ 2) ^ 2 ≤
        2 * (1 / (12 * (n : ℝ)) * u) ^ 2 + 2 * (((n : ℝ) + 1) / (12 * n) * m ^ 2) ^ 2 := by
      nlinarith [sq_nonneg (1 / (12 * (n : ℝ)) * u + ((n : ℝ) + 1) / (12 * n) * m ^ 2)]
    have h2 : (1 / (12 * (n : ℝ)) * u) ^ 2 ≤ 1 / (n : ℝ) ^ 2 * u ^ 2 := by
      rw [mul_pow]; gcongr
      rw [div_pow, one_pow]
      gcongr; linarith
    have h3 : (((n : ℝ) + 1) / (12 * n) * m ^ 2) ^ 2 ≤ m ^ 4 := by
      have : ((n : ℝ) + 1) / (12 * n) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      have q : ((n : ℝ) + 1) / (12 * n) * m ^ 2 ≤ 1 * m ^ 2 := by gcongr
      calc _ ≤ (1 * m ^ 2) ^ 2 := by gcongr
        _ = m ^ 4 := by ring
    calc _ ≤ _ := h1
      _ ≤ 2 * (1 / (n : ℝ) ^ 2 * u ^ 2) + 2 * m ^ 4 := by gcongr
      _ = _ := by ring
  have IB : Integrable (fun z => Bn l n z ^ 2) (rh L n) := by
    refine J.mono' ((Bn_cont P).pow 2).aestronglyMeasurable (.of_forall fun z => ?_)
    rw [norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact p z
  refine ⟨IB, ?_⟩
  have m := integral_mono IB J p
  have e := integral_add (I2.const_mul (2 / (n : ℝ) ^ 2)) (I4.const_mul 2)
  simp only [Pi.add_apply] at m e
  rw [e, integral_const_mul, integral_const_mul] at m
  have q4 : ∫ z : Phase (Sp n), Av (pw l) z ^ 4 ∂rh L n ≤ 3 * ((c1 + c2) * mo L ε) / ((n : ℝ) + 1) ^ 2 := by
    rw [le_div_iff₀ (by positivity), mul_comm]; exact P4
  have K0 : 0 ≤ 3 * ((c1 + c2) * mo L ε) := by positivity
  generalize 3 * ((c1 + c2) * mo L ε) = K at q4 K0 ⊢
  calc ((n : ℝ) + 1) * ∫ z, Bn l n z ^ 2 ∂rh L n ≤ ((n : ℝ) + 1) * (2 / (n : ℝ) ^ 2 * C + 2 * (K / ((n : ℝ) + 1) ^ 2)) := by
        gcongr; exact m.trans (by gcongr)
    _ = 2 * C * (((n : ℝ) + 1) / n) / n + 2 * K / ((n : ℝ) + 1) := by field_simp
    _ ≤ 2 * C * 2 / n + 4 * K / n := by
      have h1 : ((n : ℝ) + 1) / n ≤ 2 := by rw [div_le_iff₀ n0]; linarith
      have h2 : 2 * K / ((n : ℝ) + 1) ≤ 4 * K / n := by
        rw [div_le_div_iff₀ N0 n0]; nlinarith
      gcongr
    _ = _ := by ring

theorem fl_cont1 (P : Po L l l1) (θ : ℝ) : Continuous (fl l n θ) := (fl_cont P).comp (Continuous.prodMk_right θ)

theorem Ph_mem (P : Po L l l1) (hn : 1 ≤ n) : Continuous (Ph L n) ∧ MemLp (Ph L n) 2 (rh L n) := by
  obtain ⟨ε, H⟩ := exists_ex P
  obtain ⟨C, C0, hC⟩ := Bn_sq P H
  have c : Continuous (Ph L n) := by
    have e : Ph L n = fun z => Av (p1 l l1) z + Bn l n z := funext fun z => ph_eq P hn z
    rw [e]; exact (Av_cont ((p1_fam P).c1 0)).add (Bn_cont P)
  refine ⟨c, ?_⟩
  have e : Ph L n = fun z => Av (p1 l l1) z + Bn l n z := funext fun z => ph_eq P hn z
  rw [e]
  exact (av_mem P (p1_fam P) 0).add ((memLp_two_iff_integrable_sq (Bn_cont P).aestronglyMeasurable).mpr (hC n hn).1)

/-- **The variance of the change of the modifier of the whole target along the flow.** -/
theorem full_limit (P : Pt L l l1 l2) {X : ℝ → ℝ} (V : Vol L l l1 (p1 l l1) X) {θ : ℝ} (hθ : 0 ≤ θ) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) * Var[fun z : Phase (Sp n) => Ph L n (fl l n θ z) - Ph L n z; rh L n]) atTop
      (𝓝 (2 * (Gam L l l1 X 0 - Gam L l l1 X θ))) := by
  have P0 := P.po
  obtain ⟨ε, H⟩ := exists_ex P0
  obtain ⟨C, C0, hC⟩ := Bn_sq P0 H
  have mB : ∀ n ≥ 1, MemLp (Bn l n) 2 (rh L n) := fun n hn =>
    (memLp_two_iff_integrable_sq (Bn_cont P0).aestronglyMeasurable).mpr (hC n hn).1
  have mBf : ∀ n ≥ 1, MemLp (fun z => Bn l n (fl l n θ z)) 2 (rh L n) :=
    fun n hn => (mB n hn).comp_measurePreserving (fl_mp P0 hn θ)
  have T := var_pert (ν := fun n => rh L n) (N := 1) (A := fun n (z : Phase (Sp n)) => Av (p1 l l1) (fl l n θ z) -
    Av (p1 l l1) z)
    (B := fun n z => Bn l n (fl l n θ z) - Bn l n z) (fun n => prob_rh P0)
    (fun n hn => (fl_mem P0 hn (p1_fam P0) θ).sub (av_mem P0 (p1_fam P0) 0))
    (fun n hn => (mBf n hn).sub (mB n hn)) (shadow_limit P V hθ) ?_
  · refine T.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    congr 2; funext z
    rw [ph_eq P0 hn, ph_eq P0 hn, Bn, Bn]; ring
  · refine squeeze_zero' (.of_forall fun n => mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _))
      (g := fun n : ℕ => 4 * C / n) ?_
      (tendsto_const_div_atTop_nhds_zero_nat _)
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨I, b⟩ := hC n hn
    obtain ⟨J, e⟩ := fl_int P0 hn θ (f := fun z => Bn l n z ^ 2) ((Bn_cont P0 (n := n)).pow 2) I
    have K := (J.const_mul 2).add (I.const_mul 2)
    have m := integral_mono ((mBf n hn).sub (mB n hn)).integrable_sq K fun z => by
      simp only [Pi.add_apply, Pi.sub_apply]
      nlinarith [sq_nonneg (Bn l n (fl l n θ z) + Bn l n z)]
    have s := integral_add (J.const_mul 2) (I.const_mul 2)
    simp only [Pi.add_apply, Pi.sub_apply] at m s
    rw [s, integral_const_mul, integral_const_mul, e] at m
    have D0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    calc _ ≤ ((n : ℝ) + 1) * (2 * ∫ z, Bn l n z ^ 2 ∂rh L n + 2 * ∫ z, Bn l n z ^ 2 ∂rh L n) := by gcongr
      _ = 4 * (((n : ℝ) + 1) * ∫ z, Bn l n z ^ 2 ∂rh L n) := by ring
      _ ≤ 4 * (C / n) := by gcongr
      _ = _ := by ring

end RTS.MeanPhi
