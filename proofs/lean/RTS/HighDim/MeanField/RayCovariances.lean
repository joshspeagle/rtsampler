import RTS.HighDim.MeanField.DuhamelIdentity

/-!
# Covariances along the ray for product targets (paper: `res:mean-field`)

`cov_limit`: for observables `g`, `h` of one coordinate, with `g` of mean zero for every velocity, `D Cov(Av g(z₀), Av
h(z_θ))` converges to
`∫ g h(phi θ) + ∫₀^θ X (θ - s) (∫ g p(phi s)) ds`, where `p = v L₁'` and `X` solves the Volterra equation
`X = Re h + X * Re p`.
-/

open Real MeasureTheory Measure ProbabilityTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace RTS.MeanCorrelation

open Sampler MartsLimit ProductStart MeanStart MeanResponse MeanDuhamel
open KickStep (avg)
open PairLaw (mu En)
open MeanFree (Po X phi phi_zero)

variable {L l l1 : ℝ → ℝ} {n : ℕ} {ε : ℝ} {F : ℝ → LeapMap.Z → ℝ} {g h : LeapMap.Z → ℝ}

theorem kappa {x y z : ℕ → ℝ} {A : ℝ} (h : ∀ κ > 0, ∀ᶠ n in atTop, |x n| ≤ κ * A + κ⁻¹ * y n + z n) (hy : Tendsto y atTop (𝓝 0))
    (hz : Tendsto z atTop (𝓝 0)) : Tendsto x atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have κ0 : 0 < δ / (3 * (|A| + 1)) := by positivity
  have h2 := (hy.const_mul (δ / (3 * (|A| + 1)))⁻¹).eventually_lt_const (show (δ / (3 * (|A| + 1)))⁻¹ * 0 < δ / 3 by
    rw [mul_zero]; positivity)
  filter_upwards [h _ κ0, h2, hz.eventually_lt_const (show 0 < δ / 3 by positivity)] with n h1 h2 h3
  rw [Real.dist_eq, sub_zero]
  have : δ / (3 * (|A| + 1)) * A ≤ δ / 3 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [le_abs_self A, abs_nonneg A]
  linarith

/-- Weighted Cauchy-Schwarz inequality. -/
theorem wcs {α : Type*} [MeasurableSpace α] {ν : Measure α} {u v : α → ℝ} (mu : AEStronglyMeasurable u ν)
    (mv : AEStronglyMeasurable v ν)
    (hu : Integrable (fun x => u x ^ 2) ν) (hv : Integrable (fun x => v x ^ 2) ν) :
    Integrable (fun x => u x * v x) ν ∧ ∀ κ > 0, |∫ x, u x * v x ∂ν| ≤ κ * ∫ x, u x ^ 2 ∂ν + κ⁻¹ * ∫ x, v x ^ 2 ∂ν := by
  have p : ∀ κ > 0, ∀ x, ‖u x * v x‖ ≤ κ * u x ^ 2 + κ⁻¹ * v x ^ 2 := fun κ hκ x => by
    rw [norm_eq_abs, abs_le]
    have e1 : κ * u x ^ 2 + κ⁻¹ * v x ^ 2 - 2 * (u x * v x) = κ⁻¹ * (κ * u x - v x) ^ 2 := by field_simp; ring
    have e2 : κ * u x ^ 2 + κ⁻¹ * v x ^ 2 + 2 * (u x * v x) = κ⁻¹ * (κ * u x + v x) ^ 2 := by field_simp; ring
    have q1 : 0 ≤ κ⁻¹ * (κ * u x - v x) ^ 2 := by positivity
    have q2 : 0 ≤ κ⁻¹ * (κ * u x + v x) ^ 2 := by positivity
    have q3 : 0 ≤ κ * u x ^ 2 + κ⁻¹ * v x ^ 2 := by positivity
    constructor <;> linarith
  have I : ∀ κ : ℝ, Integrable (fun x => κ * u x ^ 2 + κ⁻¹ * v x ^ 2) ν := fun κ => (hu.const_mul κ).add (hv.const_mul κ⁻¹)
  refine ⟨(I 1).mono' (mu.mul mv) (.of_forall (p 1 one_pos)), fun κ hκ => ?_⟩
  have := norm_integral_le_of_norm_le (I κ) (.of_forall (p κ hκ))
  rwa [integral_add (hu.const_mul κ) (hv.const_mul κ⁻¹), integral_const_mul, integral_const_mul, norm_eq_abs] at this

/-- Moments of averages, uniformly over the dimension and the parameter. -/
theorem fam_av (P : Po L l l1) (H : Ex L ε) (hF : Fam L F) (Θ : ℝ) (k : ℕ) : ∃ C, 0 ≤ C ∧ ∀ (n : ℕ) σ, |σ| ≤ Θ →
    Integrable (fun z : Phase (Sp n) => Av (F σ) z ^ (2 * k)) (rh L n) ∧ ∫ z, Av (F σ) z ^ (2 * k) ∂rh L n ≤ C := by
  obtain ⟨C, C0, hC⟩ := Fam.pow P hF Θ H.pos k
  exact ⟨C * mo L ε, mul_nonneg C0 (mo_nonneg L ε), fun n σ hσ => av_moment P H (hF.c1 σ) (hC σ hσ)⟩

theorem fam_int1 (P : Po L l l1) (H : Ex L ε) (hF : Fam L F) (Θ : ℝ) : ∃ C, 0 ≤ C ∧ ∀ (n : ℕ) σ, |σ| ≤ Θ →
    Integrable (fun z : Phase (Sp n) => Av (F σ) z) (rh L n) ∧ |∫ z, Av (F σ) z ∂rh L n| ≤ C := by
  obtain ⟨C, C0, hC⟩ := fam_av P H hF Θ 1
  refine ⟨1 + C, by positivity, fun n σ hσ => ?_⟩
  have := prob_rh P (n := n)
  obtain ⟨a, b⟩ := hC n σ hσ
  obtain ⟨c, d⟩ := wcs (ν := rh L n) (u := fun _ => 1) (v := fun z => Av (F σ) z) aestronglyMeasurable_const
    (Av_cont (hF.c1 σ)).aestronglyMeasurable (by simp) a
  simp only [one_mul] at c d
  refine ⟨c, (d 1 one_pos).trans ?_⟩
  simp only [one_pow, integral_const, probReal_univ, smul_eq_mul, mul_one, inv_one, one_mul]
  linarith

theorem fam_lln (P : Po L l l1) (H : Ex L ε) (hF : Fam L F) (σ : ℝ) :
    Tendsto (fun n => ∫ z : Phase (Sp n), (Av (F σ) z - ∫ y, F σ y ∂mu L) ^ 4 ∂rh L n) atTop (𝓝 0) := by
  obtain ⟨C, C0, hC⟩ := Fam.pow P hF |σ| H.pos 3
  exact MeanLln.lln4 P H (hF.c1 σ) (hC σ le_rfl)

theorem fam_mean (P : Po L l l1) (H : Ex L ε) (hF : Fam L F) (σ : ℝ) :
    Tendsto (fun n => ∫ z : Phase (Sp n), Av (F σ) z ∂rh L n) atTop (𝓝 (∫ y, F σ y ∂mu L)) := by
  obtain ⟨C, C0, hC⟩ := Fam.pow P hF |σ| H.pos 3
  have l2 := MeanLln.lln2 P H (hF.c1 σ) (hC σ le_rfl)
  obtain ⟨m, hm⟩ : ∃ m, m = ∫ y, F σ y ∂mu L := ⟨_, rfl⟩
  rw [← hm] at l2 ⊢
  obtain ⟨C1, -, h1⟩ := fam_int1 P H hF |σ|
  obtain ⟨C2, -, h2⟩ := fam_av P H hF |σ| 1
  have : Tendsto (fun n => ∫ z : Phase (Sp n), Av (F σ) z ∂rh L n - m) atTop (𝓝 0) := by
    refine kappa (A := 1) (z := fun _ => 0) (fun κ hκ => .of_forall fun n => ?_) l2 tendsto_const_nhds
    have := prob_rh P (n := n)
    have a : MemLp (Av (F σ)) 2 (rh L n) := (memLp_two_iff_integrable_sq (Av_cont (hF.c1 σ)).aestronglyMeasurable).mpr
      (h2 n σ le_rfl).1
    have := (wcs (ν := rh L n) (u := fun _ => 1) (v := fun z => Av (F σ) z - m) aestronglyMeasurable_const
      ((Av_cont (hF.c1 σ)).sub continuous_const).aestronglyMeasurable (by simp) (a.sub (memLp_const m)).integrable_sq).2 κ hκ
    simp only [one_mul, one_pow, integral_const, probReal_univ, smul_eq_mul, mul_one] at this
    rw [integral_sub (h1 n σ le_rfl).1 (integrable_const m), integral_const, probReal_univ, one_smul] at this
    linarith
  simpa using this.add_const m

/-! ### The error of the mean-field approximation -/

/-- The difference between the response of the average and its mean-field value. -/
noncomputable def Er (L l l1 : ℝ → ℝ) (h : LeapMap.Z → ℝ) (σ : ℝ) (w : Phase (Sp n)) : ℝ :=
  M l l1 h σ w - Re L l l1 h σ * Av (pw l) w

theorem er_point (hn : 1 ≤ n) {κ : ℝ} (hκ : 0 < κ) (p f k R : ℝ) :
    ((n : ℝ) + 1) * (((n : ℝ) + 1) / n * p * f - (n : ℝ)⁻¹ * k - R * p) ^ 2 ≤
      κ * (((n : ℝ) + 1) ^ 2 * p ^ 4) + κ⁻¹ * (f - R) ^ 4 + 4 / n * (p ^ 4 + f ^ 4 + 2 * k ^ 2) := by
  have N1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  generalize (n : ℝ) = N at N1
  have N0 : 0 < N := by linarith
  have e : (N + 1) / N * p * f - N⁻¹ * k - R * p = p * (f - R) + N⁻¹ * (p * f - k) := by field_simp; ring
  rw [e]
  have a1 : (p * (f - R) + N⁻¹ * (p * f - k)) ^ 2 ≤ 2 * (p * (f - R)) ^ 2 + 2 * (N⁻¹ * (p * f - k)) ^ 2 := by
    nlinarith [sq_nonneg (p * (f - R) - N⁻¹ * (p * f - k))]
  have a2 : (N + 1) * (2 * (p * (f - R)) ^ 2) ≤ κ * ((N + 1) ^ 2 * p ^ 4) + κ⁻¹ * (f - R) ^ 4 := by
    have e1 : κ * ((N + 1) ^ 2 * p ^ 4) + κ⁻¹ * (f - R) ^ 4 - (N + 1) * (2 * (p * (f - R)) ^ 2) =
        κ⁻¹ * (κ * ((N + 1) * p ^ 2) - (f - R) ^ 2) ^ 2 := by field_simp; ring
    have : 0 ≤ κ⁻¹ * (κ * ((N + 1) * p ^ 2) - (f - R) ^ 2) ^ 2 := by positivity
    linarith
  have a3 : (N + 1) * (2 * (N⁻¹ * (p * f - k)) ^ 2) ≤ 4 / N * (p ^ 4 + f ^ 4 + 2 * k ^ 2) := by
    have b1 : (p * f - k) ^ 2 ≤ p ^ 4 + f ^ 4 + 2 * k ^ 2 := by
      nlinarith [sq_nonneg (p * f + k), sq_nonneg (p ^ 2 - f ^ 2)]
    have b2 : (N + 1) * (2 * (N⁻¹ * (p * f - k)) ^ 2) = (2 * (N + 1) / N) / N * (p * f - k) ^ 2 := by field_simp
    have b3 : 2 * (N + 1) / N ≤ 4 := by rw [div_le_iff₀ N0]; linarith
    rw [b2]; gcongr
  calc _ ≤ (N + 1) * (2 * (p * (f - R)) ^ 2 + 2 * (N⁻¹ * (p * f - k)) ^ 2) := by gcongr
    _ ≤ _ := by rw [mul_add]; linarith

theorem Er_cont (P : Po L l l1) (O : Obs L h) : Continuous fun p : ℝ × Phase (Sp n) => Er L l l1 h p.1 p.2 :=
  (M_cont P O).sub (((Re_cont P O).comp continuous_fst).mul (Av_fam_cont (pw_fam P)))

theorem four_int {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν] {f : α → ℝ} (R : ℝ)
    (mf : AEStronglyMeasurable f ν)
    (b1 : Integrable (fun w => f w ^ 4) ν) : Integrable (fun w => (f w - R) ^ 4) ν ∧ ∫ w, (f w - R) ^ 4 ∂ν ≤
    8 * (∫ w, f w ^ 4 ∂ν + R ^ 4) := by
  have J := (b1.add (integrable_const (R ^ 4))).const_mul 8
  have pt : ∀ w, (f w - R) ^ 4 ≤ 8 * (f w ^ 4 + R ^ 4) := fun w => by
    have := Even.add_pow_le (n := 4) (a := f w) (b := -R) (by decide)
    rw [Even.neg_pow (by decide), ← sub_eq_add_neg] at this
    exact this.trans (le_of_eq (by norm_num))
  have I : Integrable (fun w => (f w - R) ^ 4) ν := J.mono' ((mf.sub aestronglyMeasurable_const).pow 4) (.of_forall fun w => by
    rw [norm_eq_abs, abs_of_nonneg (by positivity)]; exact pt w)
  refine ⟨I, (integral_mono I J pt).trans (le_of_eq ?_)⟩
  have e := integral_add b1 (integrable_const (R ^ 4))
  simp only [Pi.add_apply] at e ⊢
  rw [integral_const_mul, e, integral_const, probReal_univ, one_smul]

theorem er_abs {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν] (hn : 1 ≤ n) {p f k E : α → ℝ} (R : ℝ)
    (hE : ∀ w, E w = ((n : ℝ) + 1) / n * p w * f w - (n : ℝ)⁻¹ * k w - R * p w) (mE : AEStronglyMeasurable E ν)
    (mf : AEStronglyMeasurable f ν)
    (a1 : Integrable (fun w => p w ^ 4) ν) (b1 : Integrable (fun w => f w ^ 4) ν) (d1 : Integrable (fun w => k w ^ 2) ν)
    {A C1 C2 C3 : ℝ}
    (a2 : ((n : ℝ) + 1) ^ 2 * ∫ w, p w ^ 4 ∂ν ≤ A) (a3 : ∫ w, p w ^ 4 ∂ν ≤ C1) (b2 : ∫ w, f w ^ 4 ∂ν ≤ C2)
    (d2 : ∫ w, k w ^ 2 ∂ν ≤ C3) :
    Integrable (fun w => E w ^ 2) ν ∧ ∀ κ > 0, ((n : ℝ) + 1) * ∫ w, E w ^ 2 ∂ν ≤
      κ * A + κ⁻¹ * ∫ w, (f w - R) ^ 4 ∂ν + 4 * (C1 + C2 + 2 * C3) / n := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have u4 := (four_int R mf b1).1
  have J1 : ∀ κ : ℝ, Integrable (fun w => κ * (((n : ℝ) + 1) ^ 2 * p w ^ 4)) ν := fun κ => (a1.const_mul _).const_mul κ
  have J2 : ∀ κ : ℝ, Integrable (fun w => κ⁻¹ * (f w - R) ^ 4) ν := fun κ => u4.const_mul _
  have J3 : Integrable (fun w => 4 / (n : ℝ) * (p w ^ 4 + f w ^ 4 + 2 * k w ^ 2)) ν :=
    ((a1.add b1).add (d1.const_mul 2)).const_mul _
  have pt : ∀ κ > 0, ∀ w, ((n : ℝ) + 1) * E w ^ 2 ≤ κ * (((n : ℝ) + 1) ^ 2 * p w ^ 4) + κ⁻¹ * (f w - R) ^ 4 +
      4 / n * (p w ^ 4 + f w ^ 4 + 2 * k w ^ 2) := fun κ hκ w => by rw [hE]; exact er_point hn hκ _ _ _ _
  have I : Integrable (fun w => E w ^ 2) ν := by
    refine (((J1 1).add (J2 1)).add J3).mono' (mE.pow 2) (.of_forall fun w => ?_)
    rw [norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    refine le_trans ?_ (pt 1 one_pos w)
    exact le_mul_of_one_le_left (sq_nonneg _) (by linarith)
  refine ⟨I, fun κ hκ => ?_⟩
  have m := integral_mono (I.const_mul ((n : ℝ) + 1)) (((J1 κ).add (J2 κ)).add J3) (pt κ hκ)
  rw [integral_const_mul] at m
  refine m.trans ?_
  have e1 := integral_add ((J1 κ).add (J2 κ)) J3
  have e2 := integral_add (J1 κ) (J2 κ)
  have e3 := integral_add (a1.add b1) (d1.const_mul 2)
  have e4 := integral_add a1 b1
  simp only [Pi.add_apply] at e1 e2 e3 e4 ⊢
  rw [e1, e2, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, e3, e4, integral_const_mul]
  refine add_le_add (add_le_add (by gcongr) le_rfl) ?_
  rw [mul_div_right_comm]; gcongr

/-- The mean square of the error, for all dimensions and all lags in a bounded interval. -/
theorem er_int (P : Po L l l1) (H : Ex L ε) (O : Obs L h) (Θ : ℝ) : ∃ A B, 0 ≤ A ∧ 0 ≤ B ∧ ∀ n : ℕ, 1 ≤ n → ∀ σ, |σ| ≤ Θ →
    Integrable (fun w : Phase (Sp n) => Er L l l1 h σ w ^ 2) (rh L n) ∧ ∀ κ > 0, ((n : ℝ) + 1) * ∫ w : Phase (Sp n),
    Er L l l1 h σ w ^ 2 ∂rh L n ≤
      κ * A + κ⁻¹ * ∫ w : Phase (Sp n), (Av (fun y => y.2 * Q l l1 h σ y) w - Re L l l1 h σ) ^ 4 ∂rh L n + B / n := by
  have f1 := (Fam.vel P).mul (Q_fam P O)
  have f2 := (Fam.force P).1.mul (Q_fam P O)
  obtain ⟨C1, C10, h1⟩ := fam_av P H (pw_fam P) Θ 2
  obtain ⟨C2, C20, h2⟩ := fam_av P H f1 Θ 2
  obtain ⟨C3, C30, h3⟩ := fam_av P H f2 Θ 1
  obtain ⟨c1, c10, k1⟩ := Fam.pow P (pw_fam P) 0 H.pos 2
  obtain ⟨c2, c20, k2⟩ := Fam.pow P (Fam.force P).1 0 H.pos 2
  have w0 : ∀ z, 0 ≤ exp (ε * En L z) := fun z => (exp_pos _).le
  have M0 := mo_nonneg L ε
  refine ⟨3 * ((c1 + c2) * mo L ε), 4 * (C1 + C2 + 2 * C3), by positivity, by positivity, fun n hn σ hσ => ?_⟩
  have pr := prob_rh P (n := n)
  have P4 := fourth_m P H (n := n) (C := c1 + c2)
    (fun z => (k1 0 (by simp) z).trans (mul_le_mul_of_nonneg_right (by linarith) (w0 z)))
    (fun z => (k2 0 (by simp) z).trans (mul_le_mul_of_nonneg_right (by linarith) (w0 z)))
  have cE : Continuous fun w : Phase (Sp n) => Er L l l1 h σ w := by
    have := Continuous.comp (g := fun p : ℝ × Phase (Sp n) => Er L l l1 h p.1 p.2) (Er_cont P O) (Continuous.prodMk_right σ)
    simpa only [Function.comp_def] using this
  exact er_abs hn (Re L l l1 h σ) (fun w => rfl) cE.aestronglyMeasurable (Av_cont (f1.c1 σ)).aestronglyMeasurable
    (h1 n σ hσ).1 (h2 n σ hσ).1 (h3 n σ hσ).1 P4 (h1 n σ hσ).2 (h2 n σ hσ).2 (h3 n σ hσ).2

/-- The mean square of the error, multiplied by the dimension. -/
noncomputable def Sn (L l l1 : ℝ → ℝ) (h : LeapMap.Z → ℝ) (n : ℕ) (σ : ℝ) : ℝ :=
  ((n : ℝ) + 1) * ∫ w : Phase (Sp n), Er L l l1 h σ w ^ 2 ∂rh L n

theorem Sn_nonneg (σ : ℝ) : 0 ≤ Sn L l l1 h n σ := mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)

theorem Sn_lim (P : Po L l l1) (H : Ex L ε) (O : Obs L h) (σ : ℝ) : Tendsto (fun n => Sn L l l1 h n σ) atTop (𝓝 0) := by
  obtain ⟨A, B, A0, B0, hAB⟩ := er_int P H O |σ|
  have u := fam_lln P H ((Fam.vel P).mul (Q_fam P O)) σ
  have v : Tendsto (fun n : ℕ => B / (n : ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine kappa (A := A) (fun κ hκ => ?_) u v
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [abs_of_nonneg (Sn_nonneg σ)]
  exact (hAB n hn σ le_rfl).2 κ hκ

theorem Sn_bdd (P : Po L l l1) (H : Ex L ε) (O : Obs L h) (Θ : ℝ) : ∃ C, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∀ σ, |σ| ≤ Θ →
    Sn L l l1 h n σ ≤ C := by
  obtain ⟨A, B, A0, B0, hAB⟩ := er_int P H O Θ
  have f1 := (Fam.vel P).mul (Q_fam P O)
  obtain ⟨C2, C20, h2⟩ := fam_av P H f1 Θ 2
  obtain ⟨R, hR⟩ := (isCompact_Icc (a := -Θ) (b := Θ)).exists_bound_of_continuousOn (Re_cont P O).continuousOn
  refine ⟨A + 8 * (C2 + |R| ^ 4) + B, by positivity, fun n hn σ hσ => ((hAB n hn σ hσ).2 1 one_pos).trans ?_⟩
  have pr := prob_rh P (n := n)
  have a := (four_int (Re L l l1 h σ) (Av_cont (f1.c1 σ)).aestronglyMeasurable (h2 n σ hσ).1).2
  have b : Re L l l1 h σ ^ 4 ≤ |R| ^ 4 := by
    have := (hR σ (abs_le.mp hσ)).trans (le_abs_self R)
    rw [norm_eq_abs] at this
    calc _ = |Re L l l1 h σ| ^ 4 := (Even.pow_abs (by decide) _).symm
      _ ≤ _ := by gcongr
  have c : B / (n : ℝ) ≤ B := div_le_self B0 (by exact_mod_cast hn)
  have d := (h2 n σ hσ).2
  rw [one_mul, inv_one, one_mul]
  have : ∫ w : Phase (Sp n), (Av (fun y => y.2 * Q l l1 h σ y) w - Re L l l1 h σ) ^ 4 ∂rh L n ≤ 8 * (C2 + |R| ^ 4) :=
    a.trans (by gcongr)
  linarith

/-! ### Covariances -/

theorem fl_int (P : Po L l l1) (hn : 1 ≤ n) (τ : ℝ) {f : Phase (Sp n) → ℝ} (cf : Continuous f) (I : Integrable f (rh L n)) :
    Integrable (fun z => f (fl l n τ z)) (rh L n) ∧ ∫ z, f (fl l n τ z) ∂rh L n = ∫ z, f z ∂rh L n := by
  have m := fl_mp P hn τ
  refine ⟨m.integrable_comp_of_integrable I, ?_⟩
  conv_rhs => rw [← m.map_eq]
  rw [integral_map m.measurable.aemeasurable cf.aestronglyMeasurable]

/-- Exchange of the integrals over the time and over the start. -/
theorem fub (P : Po L l l1) (hn : 1 ≤ n) (cg : Continuous g) (Ig : Integrable (fun z : Phase (Sp n) => Av g z ^ 2) (rh L n))
    {Φ : ℝ → Phase (Sp n) → ℝ} (cΦ : Continuous fun p : ℝ × Phase (Sp n) => Φ p.1 p.2) {r C : ℝ} (hr : 0 ≤ r)
    (hΦ : ∀ σ, |σ| ≤ r → Integrable (fun w => Φ σ w ^ 2) (rh L n) ∧ ∫ w, Φ σ w ^ 2 ∂rh L n ≤ C) :
    Integrable (fun z => Av g z * ∫ τ in (0 : ℝ)..r, Φ (r - τ) (fl l n τ z)) (rh L n) ∧
      IntervalIntegrable (fun τ => ∫ z, Av g z * Φ (r - τ) (fl l n τ z) ∂rh L n) volume 0 r ∧
      ∫ z, Av g z * (∫ τ in (0 : ℝ)..r, Φ (r - τ) (fl l n τ z)) ∂rh L n = ∫ τ in (0 : ℝ)..r, ∫ z, Av g z * Φ (r - τ)
      (fl l n τ z) ∂rh L n := by
  have pr := prob_rh P (n := n)
  have fin : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc 0 r)) := ⟨by simp⟩
  have c1 : Continuous fun p : ℝ × Phase (Sp n) => Φ (r - p.1) (fl l n p.1 p.2) := by
    have := Continuous.comp (g := fun p : ℝ × Phase (Sp n) => Φ p.1 p.2)
      cΦ ((continuous_const.sub continuous_fst).prodMk (fl_cont (n := n) P))
      (f := fun p : ℝ × Phase (Sp n) => (r - p.1, fl l n p.1 p.2))
    simpa only [Function.comp_def] using this
  have c2 : Continuous fun p : ℝ × Phase (Sp n) => Av g p.2 * Φ (r - p.1) (fl l n p.1 p.2) :=
    ((Av_cont cg).comp continuous_snd).mul c1
  have c3 : ∀ σ, Continuous (Φ σ) := fun σ => cΦ.comp (Continuous.prodMk_right σ)
  have s : ∀ τ, 0 < τ → τ ≤ r → Integrable (fun z => Av g z * Φ (r - τ) (fl l n τ z)) (rh L n) ∧
      ∫ z, ‖Av g z * Φ (r - τ) (fl l n τ z)‖ ∂rh L n ≤ ∫ z : Phase (Sp n), Av g z ^ 2 ∂rh L n + C := fun τ h1 h2 => by
    obtain ⟨a, b⟩ := hΦ (r - τ) (by rw [abs_of_nonneg (by linarith)]; linarith)
    obtain ⟨a', b'⟩ := fl_int P hn τ (f := fun w => Φ (r - τ) w ^ 2) ((c3 (r - τ)).pow 2) a
    have m : AEStronglyMeasurable (fun z => Φ (r - τ) (fl l n τ z)) (rh L n) :=
      ((c3 (r - τ)).comp ((fl_cont (n := n) P).comp (Continuous.prodMk_right τ))).aestronglyMeasurable
    refine ⟨(wcs (Av_cont cg).aestronglyMeasurable m Ig a').1, ?_⟩
    have J := Ig.add a'
    have := integral_mono (wcs (Av_cont cg).aestronglyMeasurable m Ig a').1.norm J fun z => by
      simp only [Pi.add_apply, norm_eq_abs, abs_mul]
      nlinarith [sq_nonneg (|Av g z| - |Φ (r - τ) (fl l n τ z)|), sq_abs (Av g z), sq_abs (Φ (r - τ) (fl l n τ z)),
        sq_nonneg (Av g z),
        sq_nonneg (Φ (r - τ) (fl l n τ z))]
    refine this.trans ?_
    have e := integral_add Ig a'
    simp only [Pi.add_apply] at e ⊢
    rw [e, b']; exact add_le_add le_rfl b
  have I : Integrable (fun p : ℝ × Phase (Sp n) => Av g p.2 * Φ (r - p.1) (fl l n p.1 p.2))
    ((volume.restrict (Ioc 0 r)).prod (rh L n)) := by
    rw [integrable_prod_iff c2.aestronglyMeasurable]
    refine ⟨(ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun τ hτ => (s τ hτ.1 hτ.2).1), ?_⟩
    refine Integrable.of_bound c2.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable (∫ z : Phase (Sp n),
      Av g z ^ 2 ∂rh L n + C)
      ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun τ hτ => ?_))
    rw [norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact (s τ hτ.1 hτ.2).2
  have e : ∀ z, ∫ τ in Ioc 0 r, Av g z * Φ (r - τ) (fl l n τ z) = Av g z * ∫ τ in (0 : ℝ)..r, Φ (r - τ) (fl l n τ z) :=
    fun z => by
    rw [integral_const_mul, intervalIntegral.integral_of_le hr]
  refine ⟨I.integral_prod_right.congr (.of_forall e), ?_, ?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr]; exact I.integral_prod_left
  · rw [intervalIntegral.integral_of_le hr, integral_integral_swap I]
    exact integral_congr_ae (.of_forall fun z => (e z).symm)

/-- The covariance of the start with an average at angle `r`, multiplied by the dimension. -/
noncomputable def Cv (L l : ℝ → ℝ) (g h : LeapMap.Z → ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  ((n : ℝ) + 1) * ∫ z : Phase (Sp n), Av g z * Av h (fl l n r z) ∂rh L n

/-- The part of the covariance that comes from the error. -/
noncomputable def dl (L l l1 : ℝ → ℝ) (g h : LeapMap.Z → ℝ) (n : ℕ) (r τ : ℝ) : ℝ :=
  ((n : ℝ) + 1) * ∫ z : Phase (Sp n), Av g z * Er L l l1 h (r - τ) (fl l n τ z) ∂rh L n

theorem g_sq (P : Po L l l1) (H : Ex L ε) (hg : Fam L fun _ => g) (h0 : ∀ v, ∫ x, g (x, v) ∂pr L = 0) : ∃ G, 0 ≤ G ∧ ∀ n : ℕ,
    Integrable (fun z : Phase (Sp n) => Av g z ^ 2) (rh L n) ∧ ((n : ℝ) + 1) * ∫ z : Phase (Sp n), Av g z ^ 2 ∂rh L n ≤ G := by
  obtain ⟨G, G0, hG⟩ := fam_int1 P H (hg.mul hg) 0
  obtain ⟨C, C0, hC⟩ := fam_av P H hg 0 1
  obtain ⟨c, c0, hc⟩ := Fam.pow P hg 0 H.pos 1
  refine ⟨G, G0, fun n => ⟨(hC n 0 (by simp)).1, ?_⟩⟩
  have o := orth P H (n := n) (hg.c1 0) (hg.c1 0) (hc 0 (by simp)) (hc 0 (by simp)) h0
  have e : ∀ z : Phase (Sp n), Av g z ^ 2 = Av g z * Av g z := fun z => sq _
  simp only [e]
  rw [o]
  exact (le_abs_self _).trans (hG n 0 (by simp)).2

theorem pw_sq (P : Po L l l1) (H : Ex L ε) : ∃ G, 0 ≤ G ∧ ∀ n : ℕ,
    Integrable (fun z : Phase (Sp n) => Av (pw l) z ^ 2) (rh L n) ∧ ((n : ℝ) + 1) * ∫ z : Phase (Sp n),
    Av (pw l) z ^ 2 ∂rh L n ≤ G := by
  obtain ⟨C, C0, hC⟩ := fam_av P H (pw_fam P) 0 1
  obtain ⟨D, D0, hD⟩ := fam_av P H (pw_fam P) 0 2
  obtain ⟨c1, c10, k1⟩ := Fam.pow P (pw_fam P) 0 H.pos 2
  obtain ⟨c2, c20, k2⟩ := Fam.pow P (Fam.force P).1 0 H.pos 2
  have w0 : ∀ z, 0 ≤ exp (ε * En L z) := fun z => (exp_pos _).le
  have M0 := mo_nonneg L ε
  refine ⟨1 + 3 * ((c1 + c2) * mo L ε), by positivity, fun n => ⟨(hC n 0 (by simp)).1, ?_⟩⟩
  have pr := prob_rh P (n := n)
  have P4 := fourth_m P H (n := n) (C := c1 + c2)
    (fun z => (k1 0 (by simp) z).trans (mul_le_mul_of_nonneg_right (by linarith) (w0 z)))
    (fun z => (k2 0 (by simp) z).trans (mul_le_mul_of_nonneg_right (by linarith) (w0 z)))
  have I2 : Integrable (fun z : Phase (Sp n) => Av (pw l) z ^ 2) (rh L n) := (hC n 0 (by simp)).1
  have I4 : Integrable (fun z : Phase (Sp n) => Av (pw l) z ^ 4) (rh L n) := (hD n 0 (by simp)).1
  have J := (integrable_const (1 : ℝ) (μ := rh L n)).add (I4.const_mul (((n : ℝ) + 1) ^ 2))
  have m := integral_mono (I2.const_mul ((n : ℝ) + 1)) J fun z => by
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (((n : ℝ) + 1) * Av (pw l) z ^ 2 - 1)]
  have e := integral_add (integrable_const (1 : ℝ) (μ := rh L n)) (I4.const_mul (((n : ℝ) + 1) ^ 2))
  simp only [Pi.add_apply] at m e
  rw [integral_const_mul, e, integral_const, probReal_univ, one_smul, integral_const_mul] at m
  exact m.trans (add_le_add le_rfl P4)

/-- The contribution of the error, by the weighted Cauchy-Schwarz inequality and the invariance of the law. -/
theorem dl_bound (P : Po L l l1) (O : Obs L h) (hn : 1 ≤ n) (cg : Continuous g) {G : ℝ}
    (hG : Integrable (fun z : Phase (Sp n) => Av g z ^ 2) (rh L n) ∧ ((n : ℝ) + 1) * ∫ z : Phase (Sp n), Av g z ^ 2 ∂rh L n ≤ G)
    {r τ : ℝ}
    (I : Integrable (fun w : Phase (Sp n) => Er L l l1 h (r - τ) w ^ 2) (rh L n)) {κ : ℝ} (hκ : 0 < κ) :
    |dl L l l1 g h n r τ| ≤ κ * G + κ⁻¹ * Sn L l l1 h n (r - τ) := by
  have cE : Continuous fun w : Phase (Sp n) => Er L l l1 h (r - τ) w := by
    have := Continuous.comp (g := fun p : ℝ × Phase (Sp n) => Er L l l1 h p.1 p.2) (Er_cont P O)
      (Continuous.prodMk_right (r - τ))
    simpa only [Function.comp_def] using this
  obtain ⟨a, b⟩ := fl_int P hn τ (f := fun w => Er L l l1 h (r - τ) w ^ 2) (cE.pow 2) I
  have m : AEStronglyMeasurable (fun z => Er L l l1 h (r - τ) (fl l n τ z)) (rh L n) :=
    (cE.comp ((fl_cont (n := n) P).comp (Continuous.prodMk_right τ))).aestronglyMeasurable
  have c := (wcs (Av_cont cg).aestronglyMeasurable m hG.1 a).2 κ hκ
  have D0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [dl, abs_mul, abs_of_pos D0, Sn, ← b]
  calc _ ≤ ((n : ℝ) + 1) * (κ * ∫ z : Phase (Sp n), Av g z ^ 2 ∂rh L n + κ⁻¹ * ∫ z : Phase (Sp n), Er L l l1 h (r - τ)
    (fl l n τ z) ^ 2 ∂rh L n) := by gcongr
    _ = κ * (((n : ℝ) + 1) * ∫ z : Phase (Sp n), Av g z ^ 2 ∂rh L n) +
      κ⁻¹ * (((n : ℝ) + 1) * ∫ z : Phase (Sp n), Er L l l1 h (r - τ) (fl l n τ z) ^ 2 ∂rh L n) := by ring
    _ ≤ _ := by gcongr; exact hG.2

theorem dl_lim (P : Po L l l1) (H : Ex L ε) (O : Obs L h) (hg : Fam L fun _ => g) (h0 : ∀ v, ∫ x, g (x, v) ∂pr L = 0) (r τ : ℝ) :
    Tendsto (fun n => dl L l l1 g h n r τ) atTop (𝓝 0) := by
  obtain ⟨G, G0, hG⟩ := g_sq P H hg h0
  obtain ⟨A, B, -, -, hAB⟩ := er_int P H O |r - τ|
  refine kappa (A := G) (z := fun _ => 0) (fun κ hκ => ?_) (Sn_lim P H O (r - τ)) tendsto_const_nhds
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [add_zero]
  exact dl_bound P O hn (hg.c1 0) (hG n) (hAB n hn (r - τ) le_rfl).1 hκ

theorem dl_bdd (P : Po L l l1) (H : Ex L ε) (O : Obs L h) (hg : Fam L fun _ => g) (h0 : ∀ v, ∫ x, g (x, v) ∂pr L = 0) (T : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∀ r τ, |r - τ| ≤ T → |dl L l l1 g h n r τ| ≤ C := by
  obtain ⟨G, G0, hG⟩ := g_sq P H hg h0
  obtain ⟨A, B, -, -, hAB⟩ := er_int P H O T
  obtain ⟨S, S0, hS⟩ := Sn_bdd P H O T
  refine ⟨G + S, by positivity, fun n hn r τ hr => (dl_bound P O hn (hg.c1 0) (hG n) (hAB n hn (r - τ) hr).1 one_pos).trans ?_⟩
  rw [inv_one, one_mul, one_mul]; exact add_le_add le_rfl (hS n hn _ hr)

theorem pw_obs (P : Po L l l1) : Obs L (pw l) := by
  have d : ∀ z, HasFDerivAt (pw l) (z.2 • (l1 z.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) + l z.1 • ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
    fun z =>
    (hasFDerivAt_snd (𝕜 := ℝ) (p := z)).mul ((P.d1 z.1).comp_hasFDerivAt z hasFDerivAt_fst)
  refine ⟨contDiff_snd.mul ((P.Cl.of_le (by norm_num)).comp contDiff_fst), pw_fam P, ?_, ?_⟩
  · have e : (fun (_ : ℝ) z => fderiv ℝ (pw l) z (1, 0)) = fun _ z => z.2 * l1 z.1 := by
      funext _ z; rw [(d z).fderiv]; simp
    rw [e]; exact (Fam.vel P).mul (Fam.force P).2
  · have e : (fun (_ : ℝ) z => fderiv ℝ (pw l) z (0, 1)) = fun _ z => l z.1 := by
      funext _ z; rw [(d z).fderiv]; simp
    rw [e]; exact (Fam.force P).1

theorem Cv_meas (P : Po L l l1) (cg : Continuous g) (ch : Continuous h) : StronglyMeasurable fun r => Cv L l g h n r := by
  have := prob_rh P (n := n)
  have c : Continuous fun p : ℝ × Phase (Sp n) => Av g p.2 * Av h (fl l n p.1 p.2) :=
    ((Av_cont cg).comp continuous_snd).mul ((Av_cont ch).comp (fl_cont P))
  exact (c.stronglyMeasurable.integral_prod_right' (ν := rh L n)).const_mul _

/-- **The covariance along the ray**, exactly: the free motion, the error and the response to the forcing. -/
theorem cov_eq (P : Po L l l1) (H : Ex L ε) (O : Obs L h) (hg : Fam L fun _ => g) (h0 : ∀ v, ∫ x, g (x, v) ∂pr L = 0)
    (hn : 1 ≤ n) {r : ℝ}
    (hr : 0 ≤ r) : IntervalIntegrable (fun τ => dl L l l1 g h n r τ) volume 0 r ∧
      Cv L l g h n r = ∫ z : Phase (Sp n), Av (fun y => g y * h (phi l r y)) z ∂rh L n +
      (∫ τ in (0 : ℝ)..r, dl L l l1 g h n r τ) +
        ∫ τ in (0 : ℝ)..r, Re L l l1 h (r - τ) * Cv L l g (pw l) n τ := by
  have pr := prob_rh P (n := n)
  obtain ⟨G, -, hG⟩ := g_sq P H hg h0
  obtain ⟨G', G0', hG'⟩ := pw_sq P H
  obtain ⟨A, B, A0, B0, hAB⟩ := er_int P H O r
  obtain ⟨S, S0, hS⟩ := Sn_bdd P H O r
  have D1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have D0 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have drop : ∀ {x C : ℝ}, 0 ≤ x → ((n : ℝ) + 1) * x ≤ C → x ≤ C := fun hx h => (le_mul_of_one_le_left hx D1).trans h
  obtain ⟨R, hR⟩ := (isCompact_Icc (a := -r) (b := r)).exists_bound_of_continuousOn (Re_cont P O).continuousOn
  obtain ⟨a1, a2, a3⟩ := fub P hn (hg.c1 0) (hG n).1 (Φ := fun σ w => Er L l l1 h σ w) (Er_cont P O) hr fun σ hσ =>
    ⟨(hAB n hn σ hσ).1, drop (integral_nonneg fun _ => sq_nonneg _) (hS n hn σ hσ)⟩
  have cR : Continuous fun p : ℝ × Phase (Sp n) => Re L l l1 h p.1 * Av (pw l) p.2 :=
    ((Re_cont P O).comp continuous_fst).mul ((Av_cont (pw_fam P |>.c1 0)).comp continuous_snd)
  obtain ⟨b1, b2, b3⟩ := fub P hn (hg.c1 0) (hG n).1 (Φ := fun σ w => Re L l l1 h σ * Av (pw l) w) (C := R ^ 2 * G')
    cR hr fun σ hσ => by
    have e : ∀ w : Phase (Sp n), (Re L l l1 h σ * Av (pw l) w) ^ 2 = Re L l l1 h σ ^ 2 * Av (pw l) w ^ 2 :=
      fun w => mul_pow _ _ _
    simp only [e]
    refine ⟨(hG' n).1.const_mul _, ?_⟩
    rw [integral_const_mul]
    have q : Re L l l1 h σ ^ 2 ≤ R ^ 2 := by
      have := hR σ (abs_le.mp hσ)
      rw [norm_eq_abs] at this
      rw [← sq_abs]; gcongr
    exact mul_le_mul q (drop (integral_nonneg fun _ => sq_nonneg _) (hG' n).2) (integral_nonneg fun _ => sq_nonneg _)
      (sq_nonneg _)
  refine ⟨a2.const_mul _, ?_⟩
  have hf := Fam.flow P O.g0
  obtain ⟨C2, -, h2⟩ := fam_av P H hf r 1
  have r1 : |r| ≤ r := (abs_of_nonneg hr).le
  have c1 := (wcs (ν := rh L n) (Av_cont (hg.c1 0)).aestronglyMeasurable (Av_cont (hf.c1 r)).aestronglyMeasurable (hG n).1
    (h2 n r r1).1).1
  have pt : ∀ z : Phase (Sp n), Av g z * Av h (fl l n r z) = Av g z * Av (fun y => h (phi l r y)) z +
      Av g z * (∫ τ in (0 : ℝ)..r, Er L l l1 h (r - τ) (fl l n τ z)) + Av g z * ∫ τ in (0 : ℝ)..r,
      Re L l l1 h (r - τ) * Av (pw l) (fl l n τ z) := fun z => by
    have c0 : Continuous fun τ : ℝ => fl l n τ z := (fl_cont (n := n) P).comp (Continuous.prodMk_left z)
    have c2 : Continuous fun τ : ℝ => (r - τ, fl l n τ z) := (continuous_const.sub continuous_id).prodMk c0
    have e1 := Continuous.comp (g := fun p : ℝ × Phase (Sp n) => Er L l l1 h p.1 p.2) (Er_cont P O) c2
    have e2 := Continuous.comp (g := fun p : ℝ × Phase (Sp n) => Re L l l1 h p.1 * Av (pw l) p.2) cR c2
    simp only [Function.comp_def] at e1 e2
    have s := intervalIntegral.integral_add (e1.intervalIntegrable 0 r (μ := volume)) (e2.intervalIntegrable 0 r)
    rw [duhamel_avg P O hn z hr, ← mul_add, ← mul_add, add_assoc, ← s]
    congr 2
    exact intervalIntegral.integral_congr fun τ _ => by simp only [Er]; ring
  obtain ⟨c, c0, hc⟩ := Fam.pow P hg 0 H.pos 1
  obtain ⟨d, d0, hd⟩ := Fam.pow P hf r H.pos 1
  have w0 : ∀ z, 0 ≤ exp (ε * En L z) := fun z => (exp_pos _).le
  have o : ((n : ℝ) + 1) * ∫ z : Phase (Sp n), Av g z * Av (fun y => h (phi l r y)) z ∂rh L n =
      ∫ z : Phase (Sp n), Av (fun y => g y * h (phi l r y)) z ∂rh L n :=
    orth P H (n := n) (hg.c1 0) (hf.c1 r) (C := c + d)
    (fun z => (hc 0 (by simp) z).trans (mul_le_mul_of_nonneg_right (by linarith) (w0 z)))
      (fun z => (hd r r1 z).trans (mul_le_mul_of_nonneg_right (by linarith) (w0 z))) h0
  rw [Cv, integral_congr_ae (.of_forall pt)]
  have s1 := integral_add (c1.add a1) b1
  have s2 := integral_add c1 a1
  simp only [Pi.add_apply] at s1 s2
  have t1 : ((n : ℝ) + 1) * ∫ τ in (0 : ℝ)..r, ∫ z : Phase (Sp n), Av g z * Er L l l1 h (r - τ) (fl l n τ z) ∂rh L n =
      ∫ τ in (0 : ℝ)..r, dl L l l1 g h n r τ := by rw [← intervalIntegral.integral_const_mul]; rfl
  have t2 : ((n : ℝ) + 1) * ∫ τ in (0 : ℝ)..r, ∫ z : Phase (Sp n),
    Av g z * (Re L l l1 h (r - τ) * Av (pw l) (fl l n τ z)) ∂rh L n =
      ∫ τ in (0 : ℝ)..r, Re L l l1 h (r - τ) * Cv L l g (pw l) n τ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun τ _ => ?_
    have : ∫ z : Phase (Sp n), Av g z * (Re L l l1 h (r - τ) * Av (pw l) (fl l n τ z)) ∂rh L n =
        Re L l l1 h (r - τ) * ∫ z : Phase (Sp n), Av g z * Av (pw l) (fl l n τ z) ∂rh L n := by
      rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun z => by ring)
    beta_reduce
    rw [this]; unfold Cv; ring
  rw [s1, s2, a3, b3, mul_add, mul_add, o, t1, t2]

theorem err_lim (P : Po L l l1) (H : Ex L ε) (O : Obs L h) (hg : Fam L fun _ => g) (h0 : ∀ v, ∫ x, g (x, v) ∂pr L = 0) {r : ℝ}
    (hr : 0 ≤ r) :
    Tendsto (fun n => ∫ τ in (0 : ℝ)..r, dl L l l1 g h n r τ) atTop (𝓝 0) := by
  obtain ⟨C, C0, hC⟩ := dl_bdd P H O hg h0 r
  have := intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume) (a := 0) (b := r)
    (F := fun n τ => dl L l l1 g h n r τ)
    (f := fun _ => 0) (l := atTop) (fun _ => C) (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact (cov_eq P H O hg h0 hn hr).1.def'.aestronglyMeasurable) (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      refine .of_forall fun τ hτ => ?_
      rw [uIoc_of_le hr] at hτ
      exact hC n hn r τ (by rw [abs_of_nonneg (by linarith [hτ.2])]; linarith [hτ.1])) intervalIntegrable_const
      (.of_forall fun τ _ => dl_lim P H O hg h0 r τ)
  simpa using this

theorem err_bdd (P : Po L l l1) (H : Ex L ε) (O : Obs L h) (hg : Fam L fun _ => g) (h0 : ∀ v, ∫ x, g (x, v) ∂pr L = 0) (T : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∀ r, 0 ≤ r → r ≤ T → |∫ τ in (0 : ℝ)..r, dl L l l1 g h n r τ| ≤ C := by
  obtain ⟨C, C0, hC⟩ := dl_bdd P H O hg h0 T
  refine ⟨C * |T|, by positivity, fun n hn r r0 rT => ?_⟩
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := r) (f := fun τ => dl L l l1 g h n r τ)
    (C := C) fun τ hτ => by
    rw [uIoc_of_le r0] at hτ
    exact hC n hn r τ (by rw [abs_of_nonneg (by linarith [hτ.2])]; linarith [hτ.1])
  refine this.trans ?_
  rw [sub_zero, abs_of_nonneg r0]
  have := rT.trans (le_abs_self T)
  gcongr

/-- The value along the free motion: `∫ g h(phi r)`. -/
noncomputable def fr (L l : ℝ → ℝ) (g h : LeapMap.Z → ℝ) (r : ℝ) : ℝ := ∫ y, g y * h (phi l r y) ∂mu L

/-- **Mean-field limit of the covariances.** `X` is the solution of `X = Re h + X * Re p` with `p = v L₁'`. -/
theorem cov_limit (P : Po L l l1) (O : Obs L h) (hg : Fam L fun _ => g) (h0 : ∀ v, ∫ x, g (x, v) ∂pr L = 0) {X : ℝ → ℝ}
    (cX : Continuous X) {T : ℝ}
    (T0 : 0 ≤ T) (hX : ∀ r, 0 ≤ r → r ≤ T → X r = Re L l l1 h r + ∫ s in (0 : ℝ)..r, Re L l l1 (pw l) (r - s) * X s) :
    Tendsto (fun n => Cv L l g h n T) atTop (𝓝 (fr L l g h T + ∫ s in (0 : ℝ)..T, X (T - s) * fr L l g (pw l) s)) := by
  obtain ⟨ε, H⟩ := exists_ex P
  have Op := pw_obs P
  have fam : ∀ {f : LeapMap.Z → ℝ}, Obs L f → Fam L fun σ y => g y * f (phi l σ y) := fun O => hg.mul (Fam.flow P O.g0)
  obtain ⟨G, -, hG⟩ := g_sq P H hg h0
  obtain ⟨G', G0', hG'⟩ := pw_sq P H
  obtain ⟨C1, C10, h1⟩ := fam_int1 P H (fam Op) T
  obtain ⟨C2, C20, h2⟩ := err_bdd P H Op hg h0 T
  have sh := tendsto_add_atTop_nat 1
  have key := MeanVolterra.limit (K := Re L l l1 (pw l)) (R := Re L l l1 h) (X := X) (T := T) (Re_cont P Op) cX hX T0
    (a := fun n s => Cv L l g (pw l) (n + 1) s)
    (b := fun n s => ∫ z : Phase (Sp (n + 1)), Av (fun y => g y * pw l (phi l s y)) z ∂rh L (n + 1) + ∫ τ in (0 : ℝ)..s,
    dl L l l1 g (pw l) (n + 1) s τ)
    (β := fr L l g (pw l)) (fun n => (Cv_meas P (hg.c1 0) (Op.g0.c1 0)).aestronglyMeasurable) (fun n => ?_)
    (.of_forall fun n s s0 _ => (cov_eq P H Op hg h0 (Nat.le_add_left 1 n) s0.le).2) (fun s s0 _ => ?_) (C := C1 + C2)
    (.of_forall fun n s s0 sT => ?_)
  · have u : Tendsto (fun n => Cv L l g h (n + 1) T)
      atTop (𝓝 (fr L l g h T + 0 + ∫ s in (0 : ℝ)..T, X (T - s) * fr L l g (pw l) s)) := by
      have := (((fam_mean P H (fam O) T).add (err_lim P H O hg h0 T0)).comp sh).add key
      refine this.congr fun n => ?_
      exact (cov_eq P H O hg h0 (Nat.le_add_left 1 n) T0).2.symm
    rw [add_zero] at u
    exact (tendsto_add_atTop_iff_nat 1).mp u
  · refine ⟨G + G', fun s _ _ => ?_⟩
    have pr := prob_rh P (n := n + 1)
    obtain ⟨a, b⟩ := fl_int P (Nat.le_add_left 1 n) s (f := fun w => Av (pw l) w ^ 2) ((Av_cont (Op.g0.c1 0)).pow 2)
      (hG' (n + 1)).1
    have m : AEStronglyMeasurable (fun z : Phase (Sp (n + 1)) => Av (pw l) (fl l (n + 1) s z)) (rh L (n + 1)) :=
      ((Av_cont (Op.g0.c1 0)).comp ((fl_cont P).comp (Continuous.prodMk_right s))).aestronglyMeasurable
    have c := (wcs (Av_cont (hg.c1 0)).aestronglyMeasurable m (hG (n + 1)).1 a).2 1 one_pos
    rw [b, one_mul, inv_one, one_mul] at c
    have D0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + 1 := by positivity
    rw [Cv, abs_mul, abs_of_pos D0]
    calc _ ≤ _ := mul_le_mul_of_nonneg_left c D0.le
      _ ≤ _ := by rw [mul_add]; exact add_le_add (hG (n + 1)).2 (hG' (n + 1)).2
  · have := ((fam_mean P H (fam Op) s).add (err_lim P H Op hg h0 s0.le)).comp sh
    rw [add_zero] at this
    exact this
  · refine (abs_add_le _ _).trans (add_le_add (h1 (n + 1) s ?_).2 (h2 (n + 1) (Nat.le_add_left 1 n) s s0.le sT))
    rw [abs_of_pos s0]; exact sT

end RTS.MeanCorrelation
