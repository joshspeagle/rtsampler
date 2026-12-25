import RTS.Langevin.FixedDimension.StrongFieldMean
import RTS.Bias.AveragedStep.GaussianLaplacian
import RTS.Bias.AveragedStep.NoisyKickExpansions
/-!
# Mean effect of a kick with a weak or moderate field (tool for `res:finiteD`(i))

`near`: the bound of `FinDFar.far` for `h G ≤ L ≤ L₁`. The mean is expanded to second order in the noise. The Laplacian of the
squared distance is negative at the unstable point, zero at the stable point, and Lipschitz.
-/
open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal ContDiff

namespace RTS.FinDNear
open Sampler AvgKick AvgMean AvgGauss AvgTaylor AvgLap FinDKick FinDBase FinDFar

section der
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] {F : Z → ℝ}

theorem der2_smul (z d : Z) (t : ℝ) : der F 2 z (t • d) = t ^ 2 * der F 2 z d := by
  unfold der
  have := (iteratedFDeriv ℝ 2 F z).map_smul_univ (fun _ => t) (fun _ => d)
  simpa using this

/-- An upper bound for the second derivative from one for the second difference. -/
theorem der2_le (hF : ContDiff ℝ 4 F) {z d : Z} {a A : ℝ} (A0 : 0 ≤ A)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → SD F z (t • d) ≤ a * t ^ 2 + A * t ^ 4) : der F 2 z d ≤ a := by
  obtain ⟨B, B0, hB⟩ := sd4 hF ‖z‖ ‖d‖
  set M := B * ‖d‖ ^ 4 + A + 1 with hM
  have M0 : 0 < M := by positivity
  refine le_of_forall_pos_le_add fun ε ε0 => ?_
  set t := min 1 (ε / M) with ht
  have t0 : 0 < t := by positivity
  have t1 : t ≤ 1 := min_le_left _ _
  have t2 : t * M ≤ ε := by
    have := min_le_right 1 (ε / M)
    rwa [← ht, le_div_iff₀ M0] at this
  have nd : ‖t • d‖ = t * ‖d‖ := by rw [norm_smul, norm_eq_abs, abs_of_pos t0]
  have h1 := hB z (t • d) le_rfl (by rw [nd]; exact mul_le_of_le_one_left (norm_nonneg _) t1)
  rw [der2_smul, nd] at h1
  have h2 := h t t0 t1
  have h3 := (abs_le.mp h1).1
  have h4 : t ^ 2 * der F 2 z d ≤ t ^ 2 * (a + t * M) := by
    have e1 : t ^ 4 ≤ t ^ 3 := pow_le_pow_of_le_one t0.le t1 (by norm_num)
    have e2 : (B * ‖d‖ ^ 4 + A) * t ^ 4 ≤ M * t ^ 3 := by
      rw [hM]; nlinarith [pow_pos t0 3, pow_nonneg (norm_nonneg d) 4, mul_nonneg B0 (pow_nonneg (norm_nonneg d) 4)]
    nlinarith
  have := le_of_mul_le_mul_left h4 (by positivity)
  linarith
end der

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The distance of the kicked `e` to `e`. -/
theorem up_self (e : Dir E) {w : E} (hw : w ≠ 0) : ∃ Z : ℝ, exp (-‖w‖) ≤ Z ∧ Z ≤ exp ‖w‖ ∧
    up (e : E) (KK w e : E) = (cosh ‖w‖ - 1) * ((‖w‖ ^ 2 - ⟪(e : E), w⟫ ^ 2) / ‖w‖ ^ 2) / Z := by
  set f := ‖w‖⁻¹ • w with hf
  have hf1 : ‖f‖ = 1 := (polar hw).1
  have W0 : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have he := norm_dir e
  have Zp := Z_pos ‖w‖ hf1 he
  have hZ : Z ‖w‖ f e = cosh ‖w‖ + ⟪(e : E), f⟫ * sinh ‖w‖ := rfl
  have hc : cosh ‖w‖ = (exp ‖w‖ + exp (-‖w‖)) / 2 := Real.cosh_eq _
  have hs : sinh ‖w‖ = (exp ‖w‖ - exp (-‖w‖)) / 2 := Real.sinh_eq _
  have s0 : 0 ≤ sinh ‖w‖ := sinh_nonneg_iff.mpr W0.le
  have c1 : |⟪(e : E), f⟫| ≤ 1 := by simpa [he, hf1] using abs_real_inner_le_norm (e : E) f
  obtain ⟨c2, c3⟩ := abs_le.mp c1
  have i1 : ⟪(e : E), w⟫ = ‖w‖ * ⟪(e : E), f⟫ := by rw [hf, inner_smul_right]; field_simp
  have hee : ⟪(e : E), (e : E)⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have hk : (KK w e : E) = (Z ‖w‖ f e)⁻¹ • ((e : E) + (sinh ‖w‖ + (cosh ‖w‖ - 1) * ⟪(e : E), f⟫) • f) := rfl
  refine ⟨Z ‖w‖ f e, ?_, ?_, ?_⟩
  · rw [hZ]; nlinarith [mul_nonneg (by linarith : 0 ≤ 1 + ⟪(e : E), f⟫) s0]
  · rw [hZ]; nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - ⟪(e : E), f⟫) s0]
  · rw [eq_div_iff Zp.ne', up, hk, inner_smul_right, inner_add_right, inner_smul_right, hee, i1]
    field_simp
    rw [hZ]; ring

theorem cosh_bounds {x : ℝ} (x0 : 0 ≤ x) : x ^ 2 / 2 ≤ cosh x - 1 ∧ cosh x - 1 ≤ x ^ 2 / 2 * exp x := by
  have h1 : cosh x - 1 = 2 * sinh (x / 2) ^ 2 := by
    have := cosh_two_mul (x / 2)
    rw [show 2 * (x / 2) = x by ring, cosh_sq] at this
    linarith
  have h2 : x / 2 ≤ sinh (x / 2) := self_le_sinh_iff.mpr (by linarith)
  constructor
  · rw [h1]; have := pow_le_pow_left₀ (by linarith) h2 2; linarith
  · have h3 : sinh (x / 2) ≤ x / 2 * exp (x / 2) := by
      have e1 : 1 - x ≤ exp (-x) := by have := add_one_le_exp (-x); linarith
      have e2 : exp (-(x / 2)) = exp (x / 2) * exp (-x) := by rw [← exp_add]; congr 1; ring
      rw [Real.sinh_eq, e2]
      have := mul_le_mul_of_nonneg_left e1 (exp_pos (x / 2)).le
      linarith
    have := pow_le_pow_left₀ (sinh_nonneg_iff.mpr (by linarith)) h3 2
    rw [h1]
    have e3 : (x / 2 * exp (x / 2)) ^ 2 = x ^ 2 / 4 * exp x := by
      rw [mul_pow, ← exp_nat_mul]; push_cast; rw [show 2 * (x / 2) = x by ring]; ring
    rw [e3] at this; linarith

/-- Bounds for `up_self` in terms of the part of the field that is normal to `e`. -/
theorem up_self_bounds (e : Dir E) (w : E) : (‖w‖ ^ 2 - ⟪(e : E), w⟫ ^ 2) / 2 * exp (-‖w‖) ≤ up (e : E) (KK w e : E) ∧
    up (e : E) (KK w e : E) ≤ (‖w‖ ^ 2 - ⟪(e : E), w⟫ ^ 2) / 2 * exp (2 * ‖w‖) := by
  rcases eq_or_ne w 0 with rfl | hw
  · rw [KK_zero, up, real_inner_self_eq_norm_sq, norm_dir]; simp
  obtain ⟨Z, z1, z2, hz⟩ := up_self e hw
  have W0 : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have Z0 : 0 < Z := (exp_pos _).trans_le z1
  obtain ⟨c1, c2⟩ := cosh_bounds W0.le
  have q0 : 0 ≤ ‖w‖ ^ 2 - ⟪(e : E), w⟫ ^ 2 := by
    have := abs_real_inner_le_norm (e : E) w
    rw [norm_dir, one_mul] at this
    have := pow_le_pow_left₀ (abs_nonneg _) this 2
    rw [sq_abs] at this; linarith
  set q := ‖w‖ ^ 2 - ⟪(e : E), w⟫ ^ 2 with hq
  have k0 : 0 ≤ q / ‖w‖ ^ 2 := by positivity
  rw [hz]
  constructor
  · rw [le_div_iff₀ Z0]
    have h1 := mul_le_mul_of_nonneg_right c1 k0
    have h2 : ‖w‖ ^ 2 / 2 * (q / ‖w‖ ^ 2) = q / 2 := by field_simp
    have h3 : exp (-‖w‖) * Z ≤ 1 := by
      have := mul_le_mul_of_nonneg_left z2 (exp_pos (-‖w‖)).le
      rwa [← exp_add, neg_add_cancel, exp_zero] at this
    calc q / 2 * exp (-‖w‖) * Z = q / 2 * (exp (-‖w‖) * Z) := by ring
      _ ≤ q / 2 * 1 := by gcongr
      _ ≤ _ := by linarith
  · rw [div_le_iff₀ Z0]
    have h1 := mul_le_mul_of_nonneg_right c2 k0
    have h2 : ‖w‖ ^ 2 / 2 * exp ‖w‖ * (q / ‖w‖ ^ 2) = q / 2 * exp ‖w‖ := by field_simp
    have h3 : exp ‖w‖ ≤ exp (2 * ‖w‖) * Z := by
      have := mul_le_mul_of_nonneg_left z1 (exp_pos (2 * ‖w‖)).le
      rwa [← exp_add, show 2 * ‖w‖ + -‖w‖ = ‖w‖ by ring] at this
    calc _ ≤ q / 2 * exp ‖w‖ := by linarith
      _ ≤ q / 2 * (exp (2 * ‖w‖) * Z) := by gcongr
      _ = _ := by ring

/-- The noise-free kick decreases the distance to `-e`. -/
theorem dn_free (e u : Dir E) {L L₁ : ℝ} (L0 : 0 ≤ L) (hL : L ≤ L₁) :
    dn (e : E) (KK (-(L • (e : E))) u : E) ≤ dn (e : E) u * (1 - up (e : E) u * (L / (1 + 2 * L₁))) := by
  have he := norm_dir e
  have hu := norm_dir u
  have p0 := dn_nonneg he hu
  have v0 := up_nonneg he hu
  have v2 := up_le he hu
  rcases eq_or_lt_of_le L0 with rfl | L0
  · simp [KK_zero]
  have nw : ‖-(L • (e : E))‖ = L := by rw [norm_neg, norm_smul, he, norm_eq_abs, abs_of_pos L0, mul_one]
  have hw : -(L • (e : E)) ≠ 0 := norm_pos_iff.mp (by rw [nw]; exact L0)
  obtain ⟨Z, Z0, hZ, -, h2⟩ := kick_frame hw u
  have hf : -(‖-(L • (e : E))‖⁻¹ • -(L • (e : E))) = (e : E) := by
    rw [nw, smul_neg, neg_neg, smul_smul, inv_mul_cancel₀ L0.ne', one_smul]
  rw [hf, nw] at hZ h2
  rw [h2, div_le_iff₀ Z0, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ p0
  set v := up (e : E) (u : E) with hv
  have s0 : 0 < sinh L := sinh_pos_iff.mpr L0
  have hs : sinh L = (exp L - exp (-L)) / 2 := Real.sinh_eq _
  have e0 := exp_pos L
  have e1 := exp_pos (-L)
  have l1 : 0 < 1 + 2 * L₁ := by linarith
  -- `(1 + 2 L) sinh L ≥ L e^L`
  have k1 : L * exp L ≤ (1 + 2 * L) * sinh L := by
    have : (1 + 2 * L) * exp (-L) ≤ exp L := by
      have h3 : 1 + 2 * L ≤ exp (2 * L) := by have := add_one_le_exp (2 * L); linarith
      have h4 : exp L = exp (2 * L) * exp (-L) := by rw [← exp_add]; congr 1; ring
      rw [h4]; exact mul_le_mul_of_nonneg_right h3 e1.le
    rw [hs]; linarith
  have k2 : L / (1 + 2 * L₁) * exp L ≤ sinh L := by
    rw [div_mul_eq_mul_div, div_le_iff₀ l1]
    refine k1.trans ?_
    rw [mul_comm]; gcongr
  have Z1 : Z ≤ exp L := by rw [hZ]; nlinarith
  have k3 : L / (1 + 2 * L₁) * Z ≤ sinh L := (mul_le_mul_of_nonneg_left Z1 (by positivity)).trans k2
  have k4 := mul_le_mul_of_nonneg_left k3 v0
  linarith

section expand
variable [FiniteDimensional ℝ E]

/-- The distance to `-e` after the kick, as a smooth function of `((e, u), w)`. -/
noncomputable def G1 (q : (E × E) × E) : ℝ := 1 + ⟪q.1.1, Ut q.2 q.1.2⟫
/-- Its square. -/
noncomputable def G2 (q : (E × E) × E) : ℝ := G1 q ^ 2

theorem contDiff_G1 {k : WithTop ℕ∞} : ContDiff ℝ k (G1 : (E × E) × E → ℝ) := by
  have h : ContDiff ℝ k fun q : (E × E) × E => Ut q.2 q.1.2 := AvgKickMean.cd_Ut contDiff_snd (contDiff_snd.comp contDiff_fst)
  exact contDiff_const.add ((contDiff_fst.comp contDiff_fst).inner ℝ h)

theorem contDiff_G2 {k : WithTop ℕ∞} : ContDiff ℝ k (G2 : (E × E) × E → ℝ) := contDiff_G1.pow 2

theorem G1_dir (e u : Dir E) (w : E) : G1 (((e : E), (u : E)), w) = dn (e : E) (KK w u : E) := by
  rw [G1, Ut_dir, dn]

theorem G2_dir (e u : Dir E) (w : E) : G2 (((e : E), (u : E)), w) = dn (e : E) (KK w u : E) ^ 2 := by rw [G2, G1_dir]

/-- The part normal to `e` of a point on a line through `-L e`. -/
theorem normal_line (e : Dir E) (L s : ℝ) {b : E} (hb : ‖b‖ = 1) :
    ‖-(L • (e : E)) + s • b‖ ^ 2 - ⟪(e : E), -(L • (e : E)) + s • b⟫ ^ 2 = s ^ 2 * (1 - ⟪(e : E), b⟫ ^ 2) := by
  have hee : ⟪(e : E), (e : E)⟫ = 1 := by rw [real_inner_self_eq_norm_sq, norm_dir]; norm_num
  rw [norm_add_sq_real, norm_neg, norm_smul, norm_smul, norm_dir, hb, inner_neg_left, inner_smul_left, inner_smul_right,
    inner_add_right, inner_neg_right, inner_smul_right, inner_smul_right, hee]
  simp only [norm_eq_abs, mul_one, sq_abs, conj_trivial]; ring

theorem norm_line (e : Dir E) {L L₁ s : ℝ} (L0 : 0 ≤ L) (hL : L ≤ L₁) (hs : |s| ≤ 1) {b : E} (hb : ‖b‖ = 1) :
    ‖-(L • (e : E)) + s • b‖ ≤ L₁ + 1 := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg, norm_smul, norm_smul, norm_dir, hb, norm_eq_abs, norm_eq_abs, abs_of_nonneg L0]; linarith

theorem SD_G (F : (E × E) × E → ℝ) (p : E × E) (W b : E) (t : ℝ) : SD F (p, W) (t • ((0, 0), b)) =
    F (p, W + t • b) + F (p, W + (-t) • b) - 2 * F (p, W) := by
  have h1 : (p, W) + t • (((0 : E), (0 : E)), b) = (p, W + t • b) := by ext <;> simp
  have h2 : (p, W) - t • (((0 : E), (0 : E)), b) = (p, W + (-t) • b) := by ext <;> simp [sub_eq_add_neg]
  rw [SD, h1, h2]

/-- At the unstable point the Laplacian is negative. -/
theorem lap_e (hE : 2 ≤ Module.finrank ℝ E) (L₁ : ℝ) : ∃ c, 0 < c ∧ ∀ L, 0 ≤ L → L ≤ L₁ → ∀ e : Dir E,
    lap (fun w => G2 (((e : E), (e : E)), w)) (-(L • (e : E))) ≤ -c := by
  have D2 : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hE
  set m := exp (-(L₁ + 1)) with hm
  have m0 : 0 < m := exp_pos _
  refine ⟨2 * m, by positivity, fun L L0 hL e => ?_⟩
  rw [lap_eq (contDiff_G2.of_le le_top)]
  have key : ∀ i, der G2 2 (((e : E), (e : E)), -(L • (e : E))) (0, stdOrthonormalBasis ℝ E i) ≤
      -(2 * m) * (1 - ⟪stdOrthonormalBasis ℝ E i, (e : E)⟫ ^ 2) := fun i => by
    set b := stdOrthonormalBasis ℝ E i with hb
    have nb : ‖b‖ = 1 := (stdOrthonormalBasis ℝ E).norm_eq_one i
    have hv : ∀ s : ℝ, |s| ≤ 1 → G2 (((e : E), (e : E)), -(L • (e : E)) + s • b) ≤ 4 - m * (1 - ⟪b, (e : E)⟫ ^ 2) * s ^ 2 :=
        fun s hs => by
      rw [G2_dir]
      have h1 := (up_self_bounds e (-(L • (e : E)) + s • b)).1
      rw [normal_line e L s nb] at h1
      have h2 := norm_line e L0 hL hs nb
      have h3 : m ≤ exp (-‖-(L • (e : E)) + s • b‖) := exp_le_exp.mpr (by linarith)
      have q0 : 0 ≤ 1 - ⟪(e : E), b⟫ ^ 2 := by
        have := abs_real_inner_le_norm (e : E) b
        rw [norm_dir, nb, one_mul] at this
        have := pow_le_pow_left₀ (abs_nonneg _) this 2
        rw [sq_abs] at this; linarith
      have h4 : s ^ 2 * (1 - ⟪(e : E), b⟫ ^ 2) / 2 * m ≤ up (e : E) (KK (-(L • (e : E)) + s • b) e : E) :=
        le_trans (by gcongr) h1
      have h5 := up_le (norm_dir e) (norm_dir (KK (-(L • (e : E)) + s • b) e))
      have h6 := up_nonneg (norm_dir e) (norm_dir (KK (-(L • (e : E)) + s • b) e))
      have h7 := up_add_dn (e : E) (KK (-(L • (e : E)) + s • b) e : E)
      have h8 : dn (e : E) (KK (-(L • (e : E)) + s • b) e : E) = 2 - up (e : E) (KK (-(L • (e : E)) + s • b) e : E) := by linarith
      rw [h8, real_inner_comm (e : E) b]
      nlinarith
    refine der2_le (contDiff_G2.of_le le_top) (A := 0) le_rfl fun t t0 t1 => ?_
    have h0 : G2 (((e : E), (e : E)), -(L • (e : E))) = 4 := by
      have h1 := (up_self_bounds e (-(L • (e : E))))
      have h2 := normal_line e L 0 nb
      rw [zero_smul, add_zero] at h2
      rw [h2] at h1
      have h3 : up (e : E) (KK (-(L • (e : E))) e : E) = 0 := by
        obtain ⟨h4, h5⟩ := h1
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_div] at h4 h5
        exact le_antisymm h5 h4
      have h7 := up_add_dn (e : E) (KK (-(L • (e : E))) e : E)
      rw [G2_dir, show dn (e : E) (KK (-(L • (e : E))) e : E) = 2 by linarith]; norm_num
    have e0 : ((0 : E × E), b) = (((0 : E), (0 : E)), b) := rfl
    rw [e0, SD_G, h0]
    have h1 := hv t (by rw [abs_of_pos t0]; exact t1)
    have h2 := hv (-t) (by rw [abs_neg, abs_of_pos t0]; exact t1)
    rw [neg_sq] at h2
    linarith
  refine (Finset.sum_le_sum fun i _ => key i).trans ?_
  rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  have h1 := (stdOrthonormalBasis ℝ E).sum_sq_norm_inner_right (e : E)
  simp only [norm_eq_abs, sq_abs, norm_dir] at h1
  rw [h1]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  nlinarith

/-- At the stable point the Laplacian is not positive. -/
theorem lap_me (L₁ : ℝ) {L : ℝ} (L0 : 0 ≤ L) (hL : L ≤ L₁) (e : Dir E) :
    lap (fun w => G2 (((e : E), ((-e : Dir E) : E)), w)) (-(L • (e : E))) ≤ 0 := by
  rw [lap_eq (contDiff_G2.of_le le_top)]
  refine Finset.sum_nonpos fun i _ => ?_
  set b := stdOrthonormalBasis ℝ E i with hb
  have nb : ‖b‖ = 1 := (stdOrthonormalBasis ℝ E).norm_eq_one i
  set M := exp (2 * (L₁ + 1)) with hM
  have M0 : 0 < M := exp_pos _
  have hv : ∀ s : ℝ, |s| ≤ 1 → G2 (((e : E), ((-e : Dir E) : E)), -(L • (e : E)) + s • b) ≤ M ^ 2 * s ^ 4 := fun s hs => by
    rw [G2_dir]
    have h1 := (up_self_bounds (-e) (-(L • (e : E)) + s • b)).2
    have hne : ((-e : Dir E) : E) = -(e : E) := rfl
    have e1 : ⟪((-e : Dir E) : E), -(L • (e : E)) + s • b⟫ ^ 2 = ⟪(e : E), -(L • (e : E)) + s • b⟫ ^ 2 := by
      rw [hne, inner_neg_left, neg_sq]
    rw [e1, normal_line e L s nb] at h1
    have h2 := norm_line e L0 hL hs nb
    have h3 : exp (2 * ‖-(L • (e : E)) + s • b‖) ≤ M := exp_le_exp.mpr (by linarith)
    have e2 : up ((-e : Dir E) : E) (KK (-(L • (e : E)) + s • b) (-e) : E) =
        dn (e : E) (KK (-(L • (e : E)) + s • b) (-e) : E) := by
      rw [up, dn, hne, inner_neg_left]; ring
    rw [e2] at h1
    have q0 : 1 - ⟪(e : E), b⟫ ^ 2 ≤ 1 := by linarith [sq_nonneg ⟪(e : E), b⟫]
    have q1 : 0 ≤ 1 - ⟪(e : E), b⟫ ^ 2 := by
      have := abs_real_inner_le_norm (e : E) b
      rw [norm_dir, nb, one_mul] at this
      have := pow_le_pow_left₀ (abs_nonneg _) this 2
      rw [sq_abs] at this; linarith
    have h4 : dn (e : E) (KK (-(L • (e : E)) + s • b) (-e) : E) ≤ s ^ 2 * M := by
      refine h1.trans ?_
      calc _ ≤ s ^ 2 * 1 / 2 * M := by gcongr
        _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg s) M0.le]
    have := pow_le_pow_left₀ (dn_nonneg (norm_dir e) (norm_dir _)) h4 2
    calc _ ≤ (s ^ 2 * M) ^ 2 := this
      _ = _ := by ring
  refine der2_le (contDiff_G2.of_le le_top) (a := 0) (A := 2 * M ^ 2) (by positivity) fun t t0 t1 => ?_
  have e0 : ((0 : E × E), b) = (((0 : E), (0 : E)), b) := rfl
  rw [e0, SD_G]
  have h1 := hv t (by rw [abs_of_pos t0]; exact t1)
  have h2 := hv (-t) (by rw [abs_neg, abs_of_pos t0]; exact t1)
  have h3 : 0 ≤ G2 (((e : E), ((-e : Dir E) : E)), -(L • (e : E))) := sq_nonneg _
  rw [show (-t) ^ 4 = t ^ 4 by ring] at h2
  linarith

variable [MeasurableSpace E] [BorelSpace E]

/-- **A weak or moderate field.** -/
theorem near (hE : 2 ≤ Module.finrank ℝ E) {g L₁ : ℝ} (g0 : 0 < g) (hL₁ : 0 ≤ L₁) : ∃ C G h₀, 1 ≤ C ∧ 0 < G ∧ 0 < h₀ ∧
    ∀ h, 0 < h → h ≤ h₀ → ∀ L, h * G ≤ L → L ≤ L₁ → ∀ e u : Dir E,
    h * ∫ ζ, dn (e : E) (KK (fd L √(g * h) e ζ) u : E) ∂stdGaussian E +
      C * ∫ ζ, dn (e : E) (KK (fd L √(g * h) e ζ) u : E) ^ 2 ∂stdGaussian E ≤ C * dn (e : E) u ^ 2 + h / 2 := by
  set S : Set (E × E) := {p | ‖p.1‖ = 1 ∧ ‖p.2‖ = 1} with hS
  have S1 : ∀ p ∈ S, ‖p‖ ≤ 1 := fun p hp => by rw [Prod.norm_def, hp.1, hp.2, max_self]
  have b1 : ∀ p ∈ S, ∀ w, |G1 (p, w)| ≤ 4 * exp (0 * ‖w‖) := fun p hp w => by
    have := abs_dn ⟨p.1, by simpa using hp.1⟩ (KK w ⟨p.2, by simpa using hp.2⟩)
    rw [← G1_dir] at this
    rw [zero_mul, exp_zero]; exact this.trans (by norm_num)
  have b2 : ∀ p ∈ S, ∀ w, |G2 (p, w)| ≤ 4 * exp (0 * ‖w‖) := fun p hp w => by
    have := abs_dn ⟨p.1, by simpa using hp.1⟩ (KK w ⟨p.2, by simpa using hp.2⟩)
    rw [← G1_dir] at this
    have := pow_le_pow_left₀ (abs_nonneg _) this 2
    rw [zero_mul, exp_zero, G2, abs_pow]; linarith
  obtain ⟨C1, C10, H1⟩ := mean_four (contDiff_G1 (E := E)) S1 (by norm_num) le_rfl b1 L₁ 1
  obtain ⟨C2, C20, H2⟩ := mean_four (contDiff_G2 (E := E)) S1 (by norm_num) le_rfl b2 L₁ 1
  obtain ⟨B, B0, hB⟩ := lap_lip (contDiff_G2 (E := E)) (max 1 L₁)
  obtain ⟨M1, M10, hM1⟩ := lap_bound (contDiff_G1 (E := E)) (max 1 L₁)
  obtain ⟨M2, M20, hM2⟩ := lap_bound (contDiff_G2 (E := E)) (max 1 L₁)
  obtain ⟨c, c0, hc⟩ := lap_e hE L₁
  set C := 1 + 8 / (g * c) with hC
  have C1' : 1 ≤ C := by rw [hC]; have : 0 < 8 / (g * c) := by positivity
                         linarith
  have C0 : 0 < C := by linarith
  have Cc : 2 ≤ C * g * c / 4 := by
    have : C * g * c / 4 = g * c / 4 + 2 := by rw [hC]; field_simp; ring
    rw [this]; have : 0 < g * c := by positivity
    linarith
  set δ := min 1 (c / (2 * (B + 1))) with hδ
  have δ0 : 0 < δ := by positivity
  have δB : B * δ ≤ c / 2 := by
    have := min_le_right 1 (c / (2 * (B + 1)))
    rw [← hδ, le_div_iff₀ (by positivity)] at this; nlinarith
  set δ' := min (1 / 2) (1 / (4 * C * g * (B + 1))) with hδ'
  have δ0' : 0 < δ' := by positivity
  have δB' : C * g * (B * δ') ≤ 1 / 4 := by
    have := min_le_right (1 / 2) (1 / (4 * C * g * (B + 1)))
    rw [← hδ', le_div_iff₀ (by positivity)] at this
    have : 0 ≤ C * g * δ' := by positivity
    nlinarith
  set A := M1 * g + C1 * g ^ 2 + C * (C2 * g ^ 2) with hA
  have A0 : 0 ≤ A := by positivity
  set q := (δ' ^ 2 / 2) ^ 2 * (δ ^ 2 / 2) / (1 + 2 * L₁) with hq
  have q0 : 0 < q := by positivity
  refine ⟨C, (2 + C * g * M2 / 2) / q, min 1 (min (1 / g) (1 / (4 * (A + 1)))), C1', by positivity, by positivity,
    fun h h0 hh L hL hL' e u => ?_⟩
  have h1 : h ≤ 1 := hh.trans (min_le_left _ _)
  have h2 : g * h ≤ 1 := by
    have := hh.trans ((min_le_right _ _).trans (min_le_left _ _))
    rwa [le_div_iff₀' g0] at this
  have h3 : A * h ≤ 1 / 4 := by
    have := hh.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at this; nlinarith
  have L0 : 0 ≤ L := le_trans (by positivity) hL
  have t2 : √(g * h) ^ 2 = g * h := sq_sqrt (by positivity)
  have t4 : √(g * h) ^ 4 = (g * h) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, t2]
  have he := norm_dir e
  have hu := norm_dir u
  have hW : ‖-(L • (e : E))‖ = L := by rw [norm_neg, norm_smul, he, norm_eq_abs, abs_of_nonneg L0, mul_one]
  have pS : ((e : E), (u : E)) ∈ S := ⟨he, hu⟩
  have e1 := H1 _ pS (-(L • (e : E))) √(g * h) (by rw [hW]; exact hL') (sqrt_nonneg _) (sqrt_le_one.mpr h2)
  have e2 := H2 _ pS (-(L • (e : E))) √(g * h) (by rw [hW]; exact hL') (sqrt_nonneg _) (sqrt_le_one.mpr h2)
  simp only [G1_dir, G2_dir, t2, t4] at e1 e2
  change |∫ ζ, dn (e : E) (KK (fd L √(g * h) e ζ) u : E) ∂stdGaussian E - _ - _| ≤ _ at e1
  change |∫ ζ, dn (e : E) (KK (fd L √(g * h) e ζ) u : E) ^ 2 ∂stdGaussian E - _ - _| ≤ _ at e2
  set I1 := ∫ ζ, dn (e : E) (KK (fd L √(g * h) e ζ) u : E) ∂stdGaussian E with hI1
  set I2 := ∫ ζ, dn (e : E) (KK (fd L √(g * h) e ζ) u : E) ^ 2 ∂stdGaussian E with hI2
  set p := dn (e : E) (u : E) with hp
  set v := up (e : E) (u : E) with hv
  set pL := dn (e : E) (KK (-(L • (e : E))) u : E) with hpL
  have R1 : (1 : ℝ) ≤ max 1 L₁ := le_max_left _ _
  have R2 : ‖-(L • (e : E))‖ ≤ max 1 L₁ := by rw [hW]; exact hL'.trans (le_max_right _ _)
  have l1 := hM1 ((e : E), (u : E)) (-(L • (e : E))) ((S1 _ pS).trans R1) R2
  have l2 := hM2 ((e : E), (u : E)) (-(L • (e : E))) ((S1 _ pS).trans R1) R2
  simp only [G1_dir, G2_dir] at l1 l2
  set Λ1 := lap (fun w => dn (e : E) (KK w u : E)) (-(L • (e : E))) with hΛ1
  set Λ := lap (fun w => dn (e : E) (KK w u : E) ^ 2) (-(L • (e : E))) with hΛ
  have p0 : 0 ≤ p := dn_nonneg he hu
  have p2 : p ≤ 2 := dn_le he hu
  have v0 : 0 ≤ v := up_nonneg he hu
  have pL0 : 0 ≤ pL := dn_nonneg he (norm_dir _)
  have pf : pL ≤ p * (1 - v * (L / (1 + 2 * L₁))) := dn_free e u L0 hL'
  have pp : pL ≤ p := by
    refine pf.trans (mul_le_of_le_one_right p0 ?_)
    have : 0 ≤ v * (L / (1 + 2 * L₁)) := by positivity
    linarith
  have pp2 : pL ^ 2 ≤ p ^ 2 := pow_le_pow_left₀ pL0 pp 2
  -- the common bound
  have T : h * I1 + C * I2 ≤ h * pL + C * pL ^ 2 + C * g * h / 2 * Λ + h / 4 := by
    have a1 : I1 ≤ pL + 1 / 2 * (g * h * M1) + C1 * (g * h) ^ 2 := by
      have := (abs_le.mp e1).2
      have : g * h * Λ1 ≤ g * h * M1 := by have := (abs_le.mp l1).2; gcongr
      linarith
    have a2 : I2 ≤ pL ^ 2 + 1 / 2 * (g * h * Λ) + C2 * (g * h) ^ 2 := by linarith [(abs_le.mp e2).2]
    have a3 := mul_le_mul_of_nonneg_left a1 h0.le
    have a4 := mul_le_mul_of_nonneg_left a2 C0.le
    have a5 : h * (1 / 2 * (g * h * M1)) + h * (C1 * (g * h) ^ 2) + C * (C2 * (g * h) ^ 2) ≤ h / 4 := by
      have b1 : h * (1 / 2 * (g * h * M1)) ≤ M1 * g * h * h := by
        have : 0 ≤ M1 * g * h * h := by positivity
        linarith
      have b2 : h * (C1 * (g * h) ^ 2) ≤ C1 * g ^ 2 * h * h := by
        have : C1 * g ^ 2 * h * h * h ≤ C1 * g ^ 2 * h * h * 1 := by gcongr
        linarith
      have b3 : (M1 * g + C1 * g ^ 2 + C * (C2 * g ^ 2)) * h * h ≤ 1 / 4 * h := by gcongr
      linarith
    linarith
  have hee : ‖((e : E), (e : E))‖ ≤ max 1 L₁ := by rw [Prod.norm_def, he, max_self]; exact R1
  have hen : ‖((e : E), ((-e : Dir E) : E))‖ ≤ max 1 L₁ := by rw [Prod.norm_def, he, norm_dir, max_self]; exact R1
  rcases le_total v (δ ^ 2 / 2) with hv1 | hv1
  · -- near the unstable point
    have d1 : ‖(u : E) - e‖ ≤ δ := by
      refine abs_le_of_sq_le_sq' ?_ δ0.le |>.2
      have := up_eq he hu
      rw [norm_sub_rev]; linarith
    have := hB ((e : E), (u : E)) ((e : E), (e : E)) (-(L • (e : E))) (-(L • (e : E))) ((S1 _ pS).trans R1) hee R2 R2
    have hc' := hc L L0 hL' e
    simp only [G2_dir] at this hc'
    rw [Prod.mk_sub_mk, sub_self, sub_self, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _),
      max_eq_left (norm_nonneg _)] at this
    have k1 : Λ ≤ -(c / 2) := by
      have := (abs_le.mp this).2
      have : B * ‖(u : E) - e‖ ≤ B * δ := by gcongr
      linarith
    have k2 : C * g * h / 2 * Λ ≤ C * g * h / 2 * -(c / 2) := by gcongr
    have k3 : 2 * h ≤ C * g * c / 4 * h := by gcongr
    have k4 : h * pL ≤ h * 2 := by gcongr; linarith
    have k5 : C * pL ^ 2 ≤ C * p ^ 2 := by gcongr
    linarith
  rcases le_total p (δ' ^ 2 / 2) with hp1 | hp1
  · -- near the stable point
    have hne : ((-e : Dir E) : E) = -(e : E) := rfl
    have d1 : ‖(u : E) - ((-e : Dir E) : E)‖ ≤ δ' := by
      refine abs_le_of_sq_le_sq' ?_ δ0'.le |>.2
      have := dn_eq he hu
      rw [hne, sub_neg_eq_add, add_comm]; linarith
    have := hB ((e : E), (u : E)) ((e : E), ((-e : Dir E) : E)) (-(L • (e : E))) (-(L • (e : E))) ((S1 _ pS).trans R1) hen R2 R2
    have hc' := lap_me L₁ L0 hL' e
    simp only [G2_dir] at this hc'
    rw [Prod.mk_sub_mk, sub_self, sub_self, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _),
      max_eq_left (norm_nonneg _)] at this
    have k1 : Λ ≤ B * δ' := by
      have := (abs_le.mp this).2
      have : B * ‖(u : E) - ((-e : Dir E) : E)‖ ≤ B * δ' := by gcongr
      linarith
    have k2 : C * g * h / 2 * Λ ≤ C * g * h / 2 * (B * δ') := by gcongr
    have k3 : C * g * (B * δ') * h ≤ 1 / 4 * h := by gcongr
    have k4 : p ≤ 1 / 8 := by
      have : δ' ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ δ0'.le (min_le_left _ _) 2
      norm_num at this; linarith
    have k5 : h * pL ≤ h * (1 / 8) := by gcongr; linarith
    have k6 : C * pL ^ 2 ≤ C * p ^ 2 := by gcongr
    linarith
  · -- between the two points
    have k1 : Λ ≤ M2 := (abs_le.mp l2).2
    have k2 : C * g * h / 2 * Λ ≤ C * g * h / 2 * M2 := by gcongr
    have k3 : h * (2 + C * g * M2 / 2) ≤ q * L := by
      have := mul_le_mul_of_nonneg_left hL q0.le
      calc _ = q * (h * ((2 + C * g * M2 / 2) / q)) := by field_simp
        _ ≤ _ := this
    have k4 : pL ^ 2 ≤ p ^ 2 - q * L := by
      have a1 : pL ^ 2 ≤ p * pL := by rw [sq]; gcongr
      have a2 : p * pL ≤ p * (p * (1 - v * (L / (1 + 2 * L₁)))) := by gcongr
      have a3 : q * L ≤ p ^ 2 * v * (L / (1 + 2 * L₁)) := by
        have : q * L = (δ' ^ 2 / 2) ^ 2 * (δ ^ 2 / 2) * (L / (1 + 2 * L₁)) := by rw [hq]; ring
        rw [this]; gcongr
      linarith
    have k5 : C * pL ^ 2 ≤ C * (p ^ 2 - q * L) := by gcongr
    have k6 : 1 * (q * L) ≤ C * (q * L) := by gcongr
    have k7 : h * pL ≤ h * 2 := by gcongr; linarith
    linarith

/-- **The one-step bound** for every field strength above `h G`. -/
theorem kick_drift (hE : 2 ≤ Module.finrank ℝ E) {g : ℝ} (g0 : 0 < g) : ∃ C G h₀, 1 ≤ C ∧ 0 < G ∧ 0 < h₀ ∧
    ∀ h, 0 < h → h ≤ h₀ → ∀ L, h * G ≤ L → ∀ e u : Dir E,
    h * ∫ ζ, dn (e : E) (KK (fd L √(g * h) e ζ) u : E) ∂stdGaussian E +
      C * ∫ ζ, dn (e : E) (KK (fd L √(g * h) e ζ) u : E) ^ 2 ∂stdGaussian E ≤ C * dn (e : E) u ^ 2 + h / 2 := by
  obtain ⟨L₁, hL₁, F⟩ := far hE g0
  obtain ⟨C, G, h₁, C1, G0, h10, N⟩ := near hE g0 (by linarith : 0 ≤ L₁)
  obtain ⟨h₂, h20, F⟩ := F C C1
  refine ⟨C, G, min h₁ h₂, C1, G0, lt_min h10 h20, fun h h0 hh L hL e u => ?_⟩
  rcases le_total L L₁ with h' | h'
  · exact N h h0 (hh.trans (min_le_left _ _)) L hL h' e u
  · exact F h h0 (hh.trans (min_le_right _ _)) L h' e u

end expand

end RTS.FinDNear
