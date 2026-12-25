import RTS.Langevin.FixedDimension.FarDriftChain
/-!
# First-order expansion of one step at bounded positions (part of `res:finiteD`(i))

The means of `Y·u'` and `(Y·u')²` after a kick with field `-κ h Y` and noise of variance `g h`, with an error `O(h²)` that is
uniform for `|Y| ≤ M` (`mean_first`, `mean_second`), and the resulting bounds for the pair (`step_Q`, `step_q`).
-/
open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal ContDiff

namespace RTS.FinDExpand
open Sampler AvgKick AvgMean AvgGauss AvgTaylor AvgLap FinDBase NoisyStep

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
local notation "nn" => (cod E : ℝ)

/-- `Y·u'` as a smooth function of `((Y, u), w)`. -/
noncomputable def Ga (q : (E × E) × E) : ℝ := ⟪q.1.1, Ut q.2 q.1.2⟫
/-- Its square. -/
noncomputable def Gb (q : (E × E) × E) : ℝ := Ga q ^ 2

theorem contDiff_Ga {k : WithTop ℕ∞} : ContDiff ℝ k (Ga : (E × E) × E → ℝ) := by
  have h : ContDiff ℝ k fun q : (E × E) × E => Ut q.2 q.1.2 := AvgKickMean.cd_Ut contDiff_snd (contDiff_snd.comp contDiff_fst)
  exact (contDiff_fst.comp contDiff_fst).inner ℝ h

theorem contDiff_Gb {k : WithTop ℕ∞} : ContDiff ℝ k (Gb : (E × E) × E → ℝ) := contDiff_Ga.pow 2

theorem Ga_dir (Y : E) (u : Dir E) (w : E) : Ga ((Y, (u : E)), w) = ⟪Y, (KK w u : E)⟫ := by rw [Ga, Ut_dir]
theorem Gb_dir (Y : E) (u : Dir E) (w : E) : Gb ((Y, (u : E)), w) = ⟪Y, (KK w u : E)⟫ ^ 2 := by rw [Gb, Ga_dir]

/-- Along a ray of fields. -/
theorem d_ray (Y w : E) (u : Dir E) (t : ℝ) : HasDerivAt (fun t : ℝ => ⟪Y, (KK (t • w) u : E)⟫)
    (⟪Y, w⟫ - ⟪(KK (t • w) u : E), w⟫ * ⟪Y, (KK (t • w) u : E)⟫) t := by
  refine ((hasDerivAt_const t Y).inner ℝ (hasDerivAt_KK w u t)).congr_deriv ?_
  rw [inner_sub_right, inner_smul_right, inner_zero_left, add_zero]

theorem d_ray' (Y w : E) (u : Dir E) : HasDerivAt (fun t : ℝ => ⟪Y, w⟫ - ⟪(KK (t • w) u : E), w⟫ * ⟪Y, (KK (t • w) u : E)⟫)
    (-((‖w‖ ^ 2 - ⟪(u : E), w⟫ ^ 2) * ⟪Y, (u : E)⟫) - ⟪(u : E), w⟫ * (⟪Y, w⟫ - ⟪(u : E), w⟫ * ⟪Y, (u : E)⟫)) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => ⟪(KK (t • w) u : E), w⟫) (⟪w, w⟫ - ⟪(KK ((0 : ℝ) • w) u : E), w⟫ * ⟪w,
      (KK ((0 : ℝ) • w) u : E)⟫) 0 := by
    refine (d_ray w w u 0).congr_of_eventuallyEq (.of_forall fun t => ?_)
    exact real_inner_comm _ _
  refine ((h1.mul (d_ray Y w u 0)).const_sub ⟪Y, w⟫).congr_deriv ?_
  rw [zero_smul, KK_zero, real_inner_self_eq_norm_sq, real_inner_comm (u : E) w]; ring

theorem sums (Y : E) (u : Dir E) :
    ∑ i, ⟪(u : E), stdOrthonormalBasis ℝ E i⟫ ^ 2 = 1 ∧ ∑ i, ⟪Y, stdOrthonormalBasis ℝ E i⟫ ^ 2 = ‖Y‖ ^ 2 ∧
    ∑ i, ⟪(u : E), stdOrthonormalBasis ℝ E i⟫ * ⟪Y, stdOrthonormalBasis ℝ E i⟫ = ⟪Y, (u : E)⟫ := by
  have h := fun x y : E => (stdOrthonormalBasis ℝ E).sum_inner_mul_inner x y
  refine ⟨?_, ?_, ?_⟩
  · have := h (u : E) (u : E)
    rw [real_inner_self_eq_norm_sq, norm_dir] at this
    rw [← one_pow 2, ← this]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm (u : E)]; ring
  · rw [← real_inner_self_eq_norm_sq, ← h Y Y]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm Y]; ring
  · rw [← h Y (u : E)]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm (u : E)]; ring

theorem lap_Ga [Nontrivial E] (Y : E) (u : Dir E) : lap (fun w => Ga ((Y, (u : E)), w)) 0 = -(nn * ⟪Y, (u : E)⟫) := by
  simp only [Ga_dir]
  rw [lap_of (f1 := fun i t => ⟪Y, stdOrthonormalBasis ℝ E i⟫ - ⟪(KK (t • stdOrthonormalBasis ℝ E i) u : E),
      stdOrthonormalBasis ℝ E i⟫ *
      ⟪Y, (KK (t • stdOrthonormalBasis ℝ E i) u : E)⟫) (fun i t =>
          by simpa only [zero_add] using d_ray Y (stdOrthonormalBasis ℝ E i) u t)
      (fun i => d_ray' Y (stdOrthonormalBasis ℝ E i) u)]
  obtain ⟨s1, s2, s3⟩ := sums Y u
  have e : ∀ i, -((‖stdOrthonormalBasis ℝ E i‖ ^ 2 - ⟪(u : E), stdOrthonormalBasis ℝ E i⟫ ^ 2) * ⟪Y, (u : E)⟫) -
      ⟪(u : E), stdOrthonormalBasis ℝ E i⟫ * (⟪Y, stdOrthonormalBasis ℝ E i⟫ - ⟪(u : E), stdOrthonormalBasis ℝ E i⟫ * ⟪Y,
          (u : E)⟫) =
      -⟪Y, (u : E)⟫ + 2 * ⟪Y, (u : E)⟫ * ⟪(u : E), stdOrthonormalBasis ℝ E i⟫ ^ 2 -
        ⟪(u : E), stdOrthonormalBasis ℝ E i⟫ * ⟪Y, stdOrthonormalBasis ℝ E i⟫ := fun i => by
    rw [(stdOrthonormalBasis ℝ E).norm_eq_one i]; ring
  simp only [e]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, s1, s3]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [AvgKickMean.dim_eq]; ring

theorem lap_Gb [Nontrivial E] (Y : E) (u : Dir E) : lap (fun w => Gb ((Y, (u : E)), w)) 0 =
    2 * (‖Y‖ ^ 2 - ⟪Y, (u : E)⟫ ^ 2) - 2 * nn * ⟪Y, (u : E)⟫ ^ 2 := by
  simp only [Gb_dir]
  set y := ⟪Y, (u : E)⟫ with hy
  rw [lap_of (f1 := fun i t => 2 * ⟪Y, (KK (t • stdOrthonormalBasis ℝ E i) u : E)⟫ * (⟪Y, stdOrthonormalBasis ℝ E i⟫ -
      ⟪(KK (t • stdOrthonormalBasis ℝ E i) u : E), stdOrthonormalBasis ℝ E i⟫ * ⟪Y, (KK (t • stdOrthonormalBasis ℝ E i) u : E)⟫))
      (f2 := fun i => 2 * (⟪Y, stdOrthonormalBasis ℝ E i⟫ - ⟪(u : E), stdOrthonormalBasis ℝ E i⟫ * y) ^ 2 +
        2 * y * (-((‖stdOrthonormalBasis ℝ E i‖ ^ 2 - ⟪(u : E), stdOrthonormalBasis ℝ E i⟫ ^ 2) * y) -
          ⟪(u : E), stdOrthonormalBasis ℝ E i⟫ * (⟪Y, stdOrthonormalBasis ℝ E i⟫ - ⟪(u : E), stdOrthonormalBasis ℝ E i⟫ * y)))
      (fun i t => ?_) (fun i => ?_)]
  · obtain ⟨s1, s2, s3⟩ := sums Y u
    have e : ∀ i, 2 * (⟪Y, stdOrthonormalBasis ℝ E i⟫ - ⟪(u : E), stdOrthonormalBasis ℝ E i⟫ * y) ^ 2 +
        2 * y * (-((‖stdOrthonormalBasis ℝ E i‖ ^ 2 - ⟪(u : E), stdOrthonormalBasis ℝ E i⟫ ^ 2) * y) -
          ⟪(u : E), stdOrthonormalBasis ℝ E i⟫ * (⟪Y, stdOrthonormalBasis ℝ E i⟫ - ⟪(u : E), stdOrthonormalBasis ℝ E i⟫ * y)) =
        2 * ⟪Y, stdOrthonormalBasis ℝ E i⟫ ^ 2 - 6 * y * (⟪(u : E), stdOrthonormalBasis ℝ E i⟫ * ⟪Y, stdOrthonormalBasis ℝ E i⟫) +
          6 * y ^ 2 * ⟪(u : E), stdOrthonormalBasis ℝ E i⟫ ^ 2 - 2 * y ^ 2 := fun i => by
      rw [(stdOrthonormalBasis ℝ E).norm_eq_one i]; ring
    simp only [e]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.mul_sum,
      s1, s2, s3, ← hy]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [AvgKickMean.dim_eq]; ring
  · have := (d_ray Y (stdOrthonormalBasis ℝ E i) u t).pow 2
    simp only [zero_add]
    refine this.congr_deriv ?_
    norm_num
  · have h1 := d_ray Y (stdOrthonormalBasis ℝ E i) u 0
    have h2 := d_ray' Y (stdOrthonormalBasis ℝ E i) u
    refine ((h1.const_mul 2).mul h2).congr_deriv ?_
    rw [zero_smul, KK_zero, ← hy]; ring

/-- The first derivative along a line from a derivative of the function. -/
theorem der_one {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {F : Z → ℝ} (hF : ContDiff ℝ 1 F) (z d : Z) {f' : ℝ}
    (h : HasDerivAt (fun t : ℝ => F (z + t • d)) f' 0) : der F 1 z d = f' := by
  have h1 := hasDerivAt_der (k := 1) hF (i := 0) one_pos z d 0
  simp only [der_zero, zero_add, zero_smul, add_zero] at h1
  exact h1.unique h

variable [MeasurableSpace E] [BorelSpace E]

/-- The set of positions of norm at most `M` with unit directions. -/
def SM (E : Type*) [NormedAddCommGroup E] (M : ℝ) : Set (E × E) := {p | ‖p.1‖ ≤ M ∧ ‖p.2‖ = 1}

theorem gen_first {G : (E × E) × E → ℝ} (hG : ContDiff ℝ 4 G) {M A κ g : ℝ} (M1 : 1 ≤ M) (A0 : 0 ≤ A) (κ0 : 0 ≤ κ) (g0 : 0 < g)
    (hA : ∀ p ∈ SM E M, ∀ w, |G (p, w)| ≤ A) : ∃ C, 0 ≤ C ∧ ∀ h, 0 < h → h ≤ 1 → g * h ≤ 1 → ∀ p ∈ SM E M,
      |∫ ζ, G (p, -((κ * h) • p.1) + √(g * h) • ζ) ∂stdGaussian E -
        (G (p, 0) - κ * h * der G 1 (p, 0) ((0, 0), p.1) + 1 / 2 * (g * h * lap (fun w => G (p, w)) 0))| ≤ C * h ^ 2 := by
  have hS : ∀ p ∈ SM E M, ‖p‖ ≤ M := fun p hp => by
    rw [Prod.norm_def]; exact max_le hp.1 (hp.2.le.trans M1)
  have hA' : ∀ p ∈ SM E M, ∀ w, |G (p, w)| ≤ A * exp (0 * ‖w‖) := fun p hp w => by
    rw [zero_mul, exp_zero, mul_one]; exact hA p hp w
  obtain ⟨C1, C10, H1⟩ := mean_four hG hS A0 le_rfl hA' (κ * M) 1
  obtain ⟨C2, C20, H2⟩ := lap_lip (hG.of_le (by norm_num)) (max M (κ * M))
  obtain ⟨C3, C30, H3⟩ := line (k := 2) (hG.of_le (by norm_num)) M (κ * M)
  have M0 : 0 ≤ M := by linarith
  refine ⟨C1 * g ^ 2 + 1 / 2 * (g * (C2 * (κ * M))) + C3 * (κ * M) ^ 2, by positivity, fun h h0 h1 hg p hp => ?_⟩
  have t2 : √(g * h) ^ 2 = g * h := sq_sqrt (by positivity)
  have t4 : √(g * h) ^ 4 = (g * h) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, t2]
  have nW : ‖-((κ * h) • p.1)‖ ≤ κ * M * h := by
    rw [norm_neg, norm_smul, norm_eq_abs, abs_of_nonneg (by positivity)]
    calc κ * h * ‖p.1‖ ≤ κ * h * M := by gcongr; exact hp.1
      _ = _ := by ring
  have nW1 : ‖-((κ * h) • p.1)‖ ≤ κ * M := nW.trans (mul_le_of_le_one_right (by positivity) h1)
  have e1 := H1 p hp (-((κ * h) • p.1)) √(g * h) nW1 (sqrt_nonneg _) (sqrt_le_one.mpr hg)
  rw [t2, t4] at e1
  have e2 := H2 p p (-((κ * h) • p.1)) 0 ((hS p hp).trans (le_max_left _ _)) ((hS p hp).trans (le_max_left _ _))
    (nW1.trans (le_max_right _ _)) (by rw [norm_zero]; exact M0.trans (le_max_left _ _))
  rw [sub_self, norm_zero, sub_zero, max_eq_right (norm_nonneg _)] at e2
  have nd : ‖(((0 : E), (0 : E)), p.1)‖ = ‖p.1‖ := by simp [Prod.norm_def]
  have e3 := H3 (p, 0) ((0, 0), p.1) (by rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]; exact hS p hp) (-(κ * h)) (by
    rw [nd, abs_neg, abs_of_nonneg (by positivity)]
    calc κ * h * ‖p.1‖ ≤ κ * 1 * M := by gcongr; exact hp.1
      _ = _ := by ring)
  have ez : (p, (0 : E)) + (-(κ * h)) • (((0 : E), (0 : E)), p.1) = (p, -((κ * h) • p.1)) := by
    ext <;> simp
  rw [ez, nd, abs_neg, abs_of_nonneg (by positivity : 0 ≤ κ * h)] at e3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, der_zero] at e3
  norm_num at e3
  have e4 : C3 * (κ * h * ‖p.1‖) ^ 2 ≤ C3 * (κ * M) ^ 2 * h ^ 2 := by
    calc _ ≤ C3 * (κ * h * M) ^ 2 := by gcongr; exact hp.1
      _ = _ := by ring
  have e5 : g * h * |lap (fun w => G (p, w)) (-((κ * h) • p.1)) - lap (fun w => G (p, w)) 0| ≤ g * h * (C2 * (κ * M * h)) := by
    gcongr; exact e2.trans (by gcongr)
  obtain ⟨a1, a2⟩ := abs_le.mp e1
  obtain ⟨a3, a4⟩ := abs_le.mp (e3.trans e4)
  rw [← abs_of_pos (by positivity : 0 < g * h), ← abs_mul, abs_of_pos (by positivity : 0 < g * h)] at e5
  obtain ⟨a5, a6⟩ := abs_le.mp e5
  rw [abs_le]
  constructor <;> nlinarith

/-- **First-order expansion of the means.** -/
theorem mean_two [Nontrivial E] {M κ g : ℝ} (M1 : 1 ≤ M) (κ0 : 0 ≤ κ) (g0 : 0 < g) : ∃ C, 0 ≤ C ∧ ∀ h, 0 < h → h ≤ 1 → g * h ≤ 1 →
    ∀ (Y : E) (u : Dir E), ‖Y‖ ≤ M →
      |∫ ζ, ⟪Y, (KK (-((κ * h) • Y) + √(g * h) • ζ) u : E)⟫ ∂stdGaussian E - (⟪Y, (u : E)⟫ -
        κ * h * (‖Y‖ ^ 2 - ⟪Y, (u : E)⟫ ^ 2) - 1 / 2 * (g * h) * (nn * ⟪Y, (u : E)⟫))| ≤ C * h ^ 2 ∧
      |∫ ζ, ⟪Y, (KK (-((κ * h) • Y) + √(g * h) • ζ) u : E)⟫ ^ 2 ∂stdGaussian E - (⟪Y, (u : E)⟫ ^ 2 -
        2 * κ * h * ⟪Y, (u : E)⟫ * (‖Y‖ ^ 2 - ⟪Y, (u : E)⟫ ^ 2) +
          g * h * ((‖Y‖ ^ 2 - ⟪Y, (u : E)⟫ ^ 2) - nn * ⟪Y, (u : E)⟫ ^ 2))| ≤ C * h ^ 2 := by
  have b0 : ∀ (Y v : E), ‖Y‖ ≤ M → ‖v‖ = 1 → |⟪Y, v⟫| ≤ M := fun Y v hY hv => by
    have := abs_real_inner_le_norm Y v
    rw [hv, mul_one] at this; exact this.trans hY
  have hd : ∀ p ∈ SM E M, ∃ u : Dir E, p = (p.1, (u : E)) := fun p hp => ⟨⟨p.2, by simpa using hp.2⟩, rfl⟩
  obtain ⟨C1, C10, H1⟩ := gen_first (contDiff_Ga (E := E)) M1 (by linarith : 0 ≤ M) κ0 g0 fun p hp w => by
    obtain ⟨u, hu⟩ := hd p hp
    rw [hu, Ga_dir]; exact b0 _ _ hp.1 (norm_dir _)
  obtain ⟨C2, C20, H2⟩ := gen_first (contDiff_Gb (E := E)) M1 (by positivity : 0 ≤ M ^ 2) κ0 g0 fun p hp w => by
    obtain ⟨u, hu⟩ := hd p hp
    rw [hu, Gb_dir, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (b0 _ _ hp.1 (norm_dir _)) 2
  refine ⟨max C1 C2, C10.trans (le_max_left _ _), fun h h0 h1 hg Y u hY => ?_⟩
  have hp : (Y, (u : E)) ∈ SM E M := ⟨hY, norm_dir u⟩
  have ed : ∀ t : ℝ, ((Y, (u : E)), (0 : E)) + t • (((0 : E), (0 : E)), Y) = ((Y, (u : E)), t • Y) := fun t => by ext <;> simp
  have D0 := d_ray Y Y u 0
  have e0 : ⟪Y, Y⟫ - ⟪(KK ((0 : ℝ) • Y) u : E), Y⟫ * ⟪Y, (KK ((0 : ℝ) • Y) u : E)⟫ = ‖Y‖ ^ 2 - ⟪Y, (u : E)⟫ ^ 2 := by
    rw [zero_smul, KK_zero, real_inner_self_eq_norm_sq, real_inner_comm Y (u : E)]; ring
  have d1 : der Ga 1 ((Y, (u : E)), (0 : E)) ((0, 0), Y) = ‖Y‖ ^ 2 - ⟪Y, (u : E)⟫ ^ 2 := by
    refine der_one contDiff_Ga _ _ ?_
    simp only [ed, Ga_dir]
    rw [← e0]; exact D0
  have d2 : der Gb 1 ((Y, (u : E)), (0 : E)) ((0, 0), Y) = 2 * ⟪Y, (u : E)⟫ * (‖Y‖ ^ 2 - ⟪Y, (u : E)⟫ ^ 2) := by
    refine der_one contDiff_Gb _ _ ?_
    simp only [ed, Gb_dir]
    refine (D0.pow 2).congr_deriv ?_
    rw [e0, zero_smul, KK_zero]; norm_num
  have h1' := H1 h h0 h1 hg _ hp
  have h2' := H2 h h0 h1 hg _ hp
  rw [d1, lap_Ga] at h1'
  rw [d2, lap_Gb] at h2'
  simp only [Ga_dir, Gb_dir, KK_zero] at h1' h2'
  have k : 0 ≤ h ^ 2 := by positivity
  constructor
  · refine le_trans (le_of_eq ?_) (h1'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) k))
    congr 1; ring
  · refine le_trans (le_of_eq ?_) (h2'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) k))
    congr 1; ring

end RTS.FinDExpand
