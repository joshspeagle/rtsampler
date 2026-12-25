import RTS.HighDim.ProductQuartic.QuarticVariancePositive
import RTS.Dynamics.GaussianEnergy.OptimalAcceptance

/-!
# The expected squared jump and the choice of the angle (paper: `res:product-quartic`(iii))

`jump_limit`: on a product target the squared jump per coordinate of the exact ray over the orbital angle `θ` has the limit
`J(θ) = E[(X_θ - X_0)²]`, where `X` is the free motion of one coordinate from the stationary law. `tune`: for a Gaussian
acceptance law
`2 Φ(-ℓ² √G / 2)` the best step at a fixed angle satisfies `ℓ⁴ G = w²` with one number `w`, and the best efficiency is
proportional to
`J / (θ G^{1/4})`.
-/

open Real MeasureTheory Measure ProbabilityTheory Metric Set Filter Topology
open scoped ENNReal

namespace RTS.MeanJump

open Sampler MartsLimit MeanStart MeanResponse MeanDuhamel MeanCorrelation MeanField
open SamplerRun (sv LD co)
open KickStep (avg)
open PairLaw (mu En)
open MeanFree (Po X phi phi_zero)

variable {L l l1 : ℝ → ℝ} {n : ℕ} {ε : ℝ}

/-- The mean squared displacement of the free motion of one coordinate. -/
noncomputable def Jp (L l : ℝ → ℝ) (θ : ℝ) : ℝ := ∫ y, ((phi l θ y).1 - y.1) ^ 2 ∂mu L

/-- The square of an integral over time. -/
theorem sq_int {g : ℝ → ℝ} (hg : Continuous g) {S : ℝ} (hS : 0 ≤ S) :
    (∫ t in (0 : ℝ)..S, g t) ^ 2 ≤ S * ∫ t in (0 : ℝ)..S, g t ^ 2 := by
  rcases hS.eq_or_lt with h | h
  · rw [← h]; simp
  obtain ⟨c, hc⟩ : ∃ c, c = (∫ t in (0 : ℝ)..S, g t) / S := ⟨_, rfl⟩
  have p : 0 ≤ ∫ t in (0 : ℝ)..S, (g t - c) ^ 2 := intervalIntegral.integral_nonneg hS fun _ _ => sq_nonneg _
  have I1 : IntervalIntegrable (fun t => g t ^ 2) volume 0 S := (hg.pow 2).intervalIntegrable _ _
  have I2 : IntervalIntegrable (fun t => 2 * c * g t) volume 0 S := (hg.const_mul _).intervalIntegrable _ _
  have I3 : IntervalIntegrable (fun _ : ℝ => c ^ 2) volume 0 S := continuous_const.intervalIntegrable _ _
  have I4 : IntervalIntegrable (fun t => g t ^ 2 - 2 * c * g t) volume 0 S := I1.sub I2
  have e : ∀ t, (g t - c) ^ 2 = g t ^ 2 - 2 * c * g t + c ^ 2 := fun t => by ring
  simp only [e] at p
  rw [intervalIntegral.integral_add I4 I3, intervalIntegral.integral_sub I1 I2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at p
  have : ∫ t in (0 : ℝ)..S, g t = c * S := by rw [hc]; field_simp
  rw [this] at p ⊢
  have q := mul_nonneg hS p
  nlinarith

/-- The position is an observable if it grows slower than `exp (ε L₁)` for every `ε > 0`. -/
theorem fst_obs (P : Po L l l1) (hx : ∀ ε > 0, ∃ C, ∀ x, |x| ≤ C * exp (ε * L x)) : Obs L fun y => y.1 := by
  have d : ∀ z : LeapMap.Z, fderiv ℝ (fun y : LeapMap.Z => y.1) z = ContinuousLinearMap.fst ℝ ℝ ℝ :=
    fun z => hasFDerivAt_fst.fderiv
  refine ⟨contDiff_fst, ⟨continuous_fst.comp continuous_snd, fun Θ ε hε => ?_⟩, ?_, ?_⟩
  · obtain ⟨C, hC⟩ := hx ε hε
    refine ⟨|C|, abs_nonneg _, fun _ _ z => (hC z.1).trans ?_⟩
    have : ε * L z.1 ≤ ε * En L z := by rw [En]; nlinarith [mul_nonneg hε.le (sq_nonneg z.2)]
    calc C * exp (ε * L z.1) ≤ |C| * exp (ε * L z.1) := by gcongr; exact le_abs_self _
      _ ≤ _ := by gcongr
  · simp only [d]; simpa using Fam.one P
  · simp only [d]; simpa using Fam.const P 0

variable {h : LeapMap.Z → ℝ}

/-- **The Duhamel identity for one coordinate.** -/
theorem coord_duhamel (P : Po L l l1) (O : Obs L h) (hn : 1 ≤ n) (z : Phase (Sp n)) (i : Fin (n + 1)) {r : ℝ} (hr : 0 ≤ r) :
    Continuous (fun τ => qq l n (fl l n τ z) (co (fl l n τ z) i) * Q l l1 h (r - τ) (co (fl l n τ z) i)) ∧
    h (co (fl l n r z) i) - h (phi l r (co z i)) =
      ∫ τ in (0 : ℝ)..r, qq l n (fl l n τ z) (co (fl l n τ z) i) * Q l l1 h (r - τ) (co (fl l n τ z) i) := by
  have c1 : Continuous fun τ : ℝ => fl l n τ z := (fl_cont (n := n) P).comp (Continuous.prodMk_left z)
  have cc : Continuous fun τ : ℝ => co (fl l n τ z) i := (co_cont i).comp c1
  have cQ : Continuous fun τ : ℝ => Q l l1 h (r - τ) (co (fl l n τ z) i) := by
    have c2 : Continuous fun τ : ℝ => (r - τ, co (fl l n τ z) i) := (continuous_const.sub continuous_id).prodMk cc
    have := Continuous.comp (g := fun p : ℝ × LeapMap.Z => Q l l1 h p.1 p.2) (Q_fam P O).c c2
    simpa only [Function.comp_def] using this
  have cq : Continuous fun τ : ℝ => qq l n (fl l n τ z) (co (fl l n τ z) i) := by
    unfold qq
    exact ((continuous_const.mul ((Av_cont ((pw_fam P).c1 0)).comp c1)).mul (continuous_snd.comp cc)).sub
      (continuous_const.mul (P.cl.comp (continuous_fst.comp cc)))
  refine ⟨cq.mul cQ, ?_⟩
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := r)
    (f := fun s => h (phi l (r - s) (co (fl l n s z) i)))
    (f' := fun τ => qq l n (fl l n τ z) (co (fl l n τ z) i) * Q l l1 h (r - τ) (co (fl l n τ z) i)) (fun τ hτ => by
      rw [uIcc_of_le hr] at hτ
      exact chain P O hτ.2 (coord_deriv P hn z i τ)) ((cq.mul cQ).intervalIntegrable _ _)
  rw [this]
  simp only [sub_self, sub_zero, phi_zero P, fl_zero P]

/-- A bound for the mean square of the response of one coordinate. -/
noncomputable def Fi (l l1 : ℝ → ℝ) (h : LeapMap.Z → ℝ) (n : ℕ) (σ : ℝ) (w : Phase (Sp n)) : ℝ :=
  8 * Av (pw l) w ^ 2 * Av (fun y => (y.2 * Q l l1 h σ y) ^ 2) w + 2 * (n : ℝ)⁻¹ ^ 2 * Av (fun y => (l y.1 * Q l l1 h σ y) ^ 2) w

theorem Fi_le (hn : 1 ≤ n) (σ : ℝ) (w : Phase (Sp n)) : Av (fun y => (qq l n w y * Q l l1 h σ y) ^ 2) w ≤ Fi l l1 h n σ w := by
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0 : ℝ) < n := by linarith
  have e := MeanShadow.av_lin (n := n) (fun y => (y.2 * Q l l1 h σ y) ^ 2) (fun y => (l y.1 * Q l l1 h σ y) ^ 2)
    (8 * Av (pw l) w ^ 2) (2 * (n : ℝ)⁻¹ ^ 2) w
  rw [Fi, ← e]
  refine Coarse.avg_mono fun i => ?_
  generalize co w i = y
  beta_reduce
  generalize Q l l1 h σ y = q
  unfold qq
  generalize Av (pw l) w = m
  have i1 : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ n1
  have i0 : 0 < (n : ℝ)⁻¹ := inv_pos.mpr n0
  have r1 : ((n : ℝ) + 1) / n = 1 + (n : ℝ)⁻¹ := by field_simp
  rw [r1]
  have k : (1 + (n : ℝ)⁻¹) ^ 2 ≤ 4 := by nlinarith
  have a : ((1 + (n : ℝ)⁻¹) * m * y.2 - (n : ℝ)⁻¹ * l y.1) ^ 2 * q ^ 2 ≤
      2 * ((1 + (n : ℝ)⁻¹) ^ 2 * (m ^ 2 * (y.2 * q) ^ 2)) + 2 * (n : ℝ)⁻¹ ^ 2 * (l y.1 * q) ^ 2 := by
    nlinarith [sq_nonneg (((1 + (n : ℝ)⁻¹) * m * y.2 + (n : ℝ)⁻¹ * l y.1) * q)]
  have b := mul_le_mul_of_nonneg_right k (show 0 ≤ m ^ 2 * (y.2 * q) ^ 2 by positivity)
  rw [mul_pow]
  linarith

section
variable (P : Po L l l1) (O : Obs L h)
include P O

theorem fam_a : Fam L fun σ y => (y.2 * Q l l1 h σ y) ^ 2 := Fam.npow P ((Fam.vel P).mul (Q_fam P O)) 2
theorem fam_b : Fam L fun σ y => (l y.1 * Q l l1 h σ y) ^ 2 := Fam.npow P ((Fam.force P).1.mul (Q_fam P O)) 2

theorem Fi_cont : Continuous fun p : ℝ × Phase (Sp n) => Fi l l1 h n p.1 p.2 :=
  ((continuous_const.mul ((Av_fam_cont (pw_fam P)).pow 2)).mul (Av_fam_cont (fam_a P O))).add
    (continuous_const.mul (Av_fam_cont (fam_b P O)))

/-- The bound is of order `1/D` in the mean, uniformly in the lag. -/
theorem Fi_spec (Θ : ℝ) : ∃ C, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∀ σ, |σ| ≤ Θ →
    (Integrable (fun w => Fi l l1 h n σ w ^ 2) (rh L n) ∧ ∫ w, Fi l l1 h n σ w ^ 2 ∂rh L n ≤ C) ∧
      ((n : ℝ) + 1) * ∫ w, Fi l l1 h n σ w ∂rh L n ≤ C := by
  obtain ⟨ε, H⟩ := exists_ex P
  obtain ⟨C1, C10, h1⟩ := fam_av P H (pw_fam P) Θ 4
  obtain ⟨C2, C20, h2⟩ := fam_av P H (fam_a P O) Θ 2
  obtain ⟨C3, C30, h3⟩ := fam_av P H (fam_b P O) Θ 1
  obtain ⟨C4, C40, h4⟩ := fam_av P H (fam_a P O) Θ 1
  obtain ⟨C5, C50, h5⟩ := fam_int1 P H (fam_b P O) Θ
  obtain ⟨C6, C60, h6⟩ := fam_av P H (pw_fam P) Θ 2
  obtain ⟨c1, c10, k1⟩ := Fam.pow P (pw_fam P) 0 H.pos 2
  obtain ⟨c2, c20, k2⟩ := Fam.pow P (Fam.force P).1 0 H.pos 2
  have w0 : ∀ z, 0 ≤ exp (ε * En L z) := fun z => (exp_pos _).le
  have M0 := mo_nonneg L ε
  refine ⟨64 * (C1 + C2) + 8 * C3 + (4 * (3 * ((c1 + c2) * mo L ε)) + 4 * C4 + 4 * C5), by positivity, fun n hn σ hσ => ?_⟩
  have pr := prob_rh P (n := n)
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0 : ℝ) < n := by linarith
  have i1 : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ n1
  have i0 : 0 < (n : ℝ)⁻¹ := inv_pos.mpr n0
  have P4 := fourth_m P H (n := n) (C := c1 + c2)
    (fun z => (k1 0 (by simp) z).trans (mul_le_mul_of_nonneg_right (by linarith) (w0 z)))
    (fun z => (k2 0 (by simp) z).trans (mul_le_mul_of_nonneg_right (by linarith) (w0 z)))
  have c : Continuous fun w : Phase (Sp n) => Fi l l1 h n σ w := by
    have := Continuous.comp (g := fun p : ℝ × Phase (Sp n) => Fi l l1 h n p.1 p.2) (Fi_cont P O) (Continuous.prodMk_right σ)
    simpa only [Function.comp_def] using this
  have a0 : ∀ w : Phase (Sp n), 0 ≤ Av (fun y => (y.2 * Q l l1 h σ y) ^ 2) w := fun w => Coarse.avg_nonneg fun i => sq_nonneg _
  have b0 : ∀ w : Phase (Sp n), 0 ≤ Av (fun y => (l y.1 * Q l l1 h σ y) ^ 2) w := fun w => Coarse.avg_nonneg fun i => sq_nonneg _
  have J := (((h1 n σ hσ).1.add (h2 n σ hσ).1).const_mul 64).add ((h3 n σ hσ).1.const_mul 8)
  have p : ∀ w : Phase (Sp n), Fi l l1 h n σ w ^ 2 ≤
    64 * (Av (pw l) w ^ (2 * 4) + Av (fun y => (y.2 * Q l l1 h σ y) ^ 2) w ^ (2 * 2)) +
      8 * Av (fun y => (l y.1 * Q l l1 h σ y) ^ 2) w ^ (2 * 1) := fun w => by
    rw [Fi]
    generalize Av (pw l) w = m
    generalize Av (fun y => (y.2 * Q l l1 h σ y) ^ 2) w = a
    generalize Av (fun y => (l y.1 * Q l l1 h σ y) ^ 2) w = b
    have k : ((n : ℝ)⁻¹ ^ 2) ^ 2 ≤ 1 := by
      have : (n : ℝ)⁻¹ ^ 2 ≤ 1 := pow_le_one₀ i0.le i1
      exact pow_le_one₀ (by positivity) this
    have k2 := mul_le_mul_of_nonneg_right k (sq_nonneg b)
    nlinarith [sq_nonneg (8 * m ^ 2 * a - 2 * (n : ℝ)⁻¹ ^ 2 * b), sq_nonneg (m ^ 4 - a ^ 2)]
  have I : Integrable (fun w => Fi l l1 h n σ w ^ 2) (rh L n) := by
    refine J.mono' (c.pow 2).aestronglyMeasurable (.of_forall fun w => ?_)
    rw [norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact p w
  have T0 : 0 ≤ 4 * (3 * ((c1 + c2) * mo L ε)) + 4 * C4 + 4 * C5 := by positivity
  refine ⟨⟨I, ?_⟩, ?_⟩
  · have m := integral_mono I J p
    have s1 := integral_add (((h1 n σ hσ).1.add (h2 n σ hσ).1).const_mul 64) ((h3 n σ hσ).1.const_mul 8)
    have s2 := integral_add (h1 n σ hσ).1 (h2 n σ hσ).1
    simp only [Pi.add_apply] at m s1 s2
    rw [s1, integral_const_mul, integral_const_mul, s2] at m
    linarith [(h1 n σ hσ).2, (h2 n σ hσ).2, (h3 n σ hσ).2]
  · have IF : Integrable (fun w => Fi l l1 h n σ w) (rh L n) :=
      ((memLp_two_iff_integrable_sq c.aestronglyMeasurable).mpr I).integrable (by norm_num)
    have K := (((h6 n σ hσ).1.const_mul (((n : ℝ) + 1) ^ 2)).const_mul 4).add
      (((h4 n σ hσ).1.const_mul 4).add ((h5 n σ hσ).1.const_mul 4))
    have m := integral_mono (IF.const_mul ((n : ℝ) + 1)) K fun w => by
      simp only [Pi.add_apply, Fi]
      have b1 := b0 w
      generalize Av (pw l) w = m
      generalize Av (fun y => (y.2 * Q l l1 h σ y) ^ 2) w = a
      generalize Av (fun y => (l y.1 * Q l l1 h σ y) ^ 2) w = b at b1 ⊢
      have r2 : ((n : ℝ) + 1) * (n : ℝ)⁻¹ ^ 2 ≤ 2 := by
        have : ((n : ℝ) + 1) * (n : ℝ)⁻¹ = 1 + (n : ℝ)⁻¹ := by field_simp
        nlinarith
      have r3 := mul_le_mul_of_nonneg_right r2 b1
      nlinarith [sq_nonneg (((n : ℝ) + 1) * m ^ 2 - a)]
    have s1 := integral_add (((h6 n σ hσ).1.const_mul (((n : ℝ) + 1) ^ 2)).const_mul 4)
      (((h4 n σ hσ).1.const_mul 4).add ((h5 n σ hσ).1.const_mul 4))
    have s2 := integral_add ((h4 n σ hσ).1.const_mul 4) ((h5 n σ hσ).1.const_mul 4)
    simp only [Pi.add_apply] at m s1 s2
    rw [s1, s2] at m
    simp only [integral_const_mul] at m
    have q1 := (h4 n σ hσ).2
    have q2 := (le_abs_self _).trans (h5 n σ hσ).2
    have q3 : ((n : ℝ) + 1) ^ 2 * ∫ z, Av (pw l) z ^ (2 * 2) ∂rh L n ≤ 3 * ((c1 + c2) * mo L ε) := P4
    nlinarith

/-- **The distance of one coordinate from the free motion** is of order `D^{-1/2}` in mean square. -/
theorem coord_close {θ : ℝ} (hθ : 0 ≤ θ) : ∃ C, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∃ B : Phase (Sp n) → ℝ, Integrable B (rh L n) ∧
    (∀ z, avg (fun i => (h (co (fl l n θ z) i) - h (phi l θ (co z i))) ^ 2) ≤ B z) ∧ ((n : ℝ) + 1) * ∫ z, B z ∂rh L n ≤ C := by
  obtain ⟨C, C0, hC⟩ := Fi_spec P O θ
  refine ⟨θ * (θ * C), by positivity, fun n hn => ?_⟩
  have pr := prob_rh P (n := n)
  have D0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have cF := Fi_cont (n := n) P O
  have one : ∀ z : Phase (Sp n), Av (fun _ : LeapMap.Z => (1 : ℝ)) z = 1 := fun z => MeanShadow.av_const 1 z
  obtain ⟨F1, F2, F3⟩ := fub P hn (g := fun _ => 1) continuous_const (by simp only [one]; simp)
    (Φ := fun σ w => Fi l l1 h n σ w) cF hθ
    (fun σ hσ => (hC n hn σ hσ).1)
  simp only [one, one_mul] at F1 F2 F3
  refine ⟨fun z => θ * ∫ τ in (0 : ℝ)..θ, Fi l l1 h n (θ - τ) (fl l n τ z), F1.const_mul θ, fun z => ?_, ?_⟩
  · have c1 : Continuous fun τ : ℝ => fl l n τ z := (fl_cont (n := n) P).comp (Continuous.prodMk_left z)
    have c2 : Continuous fun τ : ℝ => Fi l l1 h n (θ - τ) (fl l n τ z) := by
      have := Continuous.comp (g := fun p : ℝ × Phase (Sp n) => Fi l l1 h n p.1 p.2)
        cF ((continuous_const.sub continuous_id).prodMk c1)
        (f := fun τ : ℝ => (θ - τ, fl l n τ z))
      simpa only [Function.comp_def] using this
    have k := fun i => coord_duhamel P O hn z i hθ
    have c3 : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))), IntervalIntegrable
        (fun τ => (qq l n (fl l n τ z) (co (fl l n τ z) i) * Q l l1 h (θ - τ) (co (fl l n τ z) i)) ^ 2) volume 0 θ :=
      fun i _ => ((k i).1.pow 2).intervalIntegrable _ _
    have b1 : avg (fun i => (h (co (fl l n θ z) i) - h (phi l θ (co z i))) ^ 2) ≤ avg fun i => θ * ∫ τ in (0 : ℝ)..θ,
        (qq l n (fl l n τ z) (co (fl l n τ z) i) * Q l l1 h (θ - τ) (co (fl l n τ z) i)) ^ 2 :=
      Coarse.avg_mono fun i => by rw [(k i).2]; exact sq_int (k i).1 hθ
    refine b1.trans ?_
    have e : (avg fun i => θ * ∫ τ in (0 : ℝ)..θ,
      (qq l n (fl l n τ z) (co (fl l n τ z) i) * Q l l1 h (θ - τ) (co (fl l n τ z) i)) ^ 2) =
        θ * ∫ τ in (0 : ℝ)..θ, Av (fun y => (qq l n (fl l n τ z) y * Q l l1 h (θ - τ) y) ^ 2) (fl l n τ z) := by
      simp only [Av_eq]
      rw [intervalIntegral.integral_div, intervalIntegral.integral_finsetSum c3, SamplerRun.avg_eq, ← Finset.mul_sum,
        mul_div_assoc]
    rw [e]
    refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hθ ?_ (c2.intervalIntegrable _ _) fun τ _ =>
      Fi_le hn _ _) hθ
    simp only [Av_eq]
    have c4 := (IntervalIntegrable.sum _ c3).div_const ((n : ℝ) + 1)
    simp only [Finset.sum_apply] at c4
    exact c4
  · rw [integral_const_mul, F3]
    have g : ∀ τ ∈ Icc (0 : ℝ) θ, ∫ z, Fi l l1 h n (θ - τ) (fl l n τ z) ∂rh L n ≤ C / ((n : ℝ) + 1) := fun τ hτ => by
      have hs : |θ - τ| ≤ θ := by rw [abs_of_nonneg (by linarith [hτ.2])]; linarith [hτ.1]
      obtain ⟨⟨a, -⟩, b⟩ := hC n hn (θ - τ) hs
      have c : Continuous fun w : Phase (Sp n) => Fi l l1 h n (θ - τ) w := by
        have := Continuous.comp (g := fun p : ℝ × Phase (Sp n) => Fi l l1 h n p.1 p.2) cF (Continuous.prodMk_right (θ - τ))
        simpa only [Function.comp_def] using this
      have IF : Integrable (fun w => Fi l l1 h n (θ - τ) w) (rh L n) :=
        ((memLp_two_iff_integrable_sq c.aestronglyMeasurable).mpr a).integrable (by norm_num)
      rw [(fl_int P hn τ c IF).2, le_div_iff₀ D0]; linarith
    have m := intervalIntegral.integral_mono_on hθ F2 (intervalIntegrable_const (c := C / ((n : ℝ) + 1)) (μ := volume)) g
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at m
    calc ((n : ℝ) + 1) * (θ * ∫ τ in (0 : ℝ)..θ, ∫ z, Fi l l1 h n (θ - τ) (fl l n τ z) ∂rh L n) ≤
      ((n : ℝ) + 1) * (θ * (θ * (C / ((n : ℝ) + 1)))) := by
          gcongr
      _ = _ := by field_simp

end

/-- **`res:product-quartic`(iii), the squared jump**: per coordinate it converges to that of the free motion of one
coordinate. -/
theorem jump_limit (P : Po L l l1) (hx : ∀ ε > 0, ∃ C, ∀ x, |x| ≤ C * exp (ε * L x)) {θ : ℝ} (hθ : 0 ≤ θ) :
    Tendsto (fun n : ℕ => (∫ z : Phase (Sp n), ‖(fl l n θ z).1 - z.1‖ ^ 2 ∂rh L n) / ((n : ℝ) + 1)) atTop (𝓝 (Jp L l θ)) := by
  have O := fst_obs P hx
  obtain ⟨ε, H⟩ := exists_ex P
  obtain ⟨C, C0, hC⟩ := coord_close P O hθ
  have F : Fam L fun σ y => ((phi l σ y).1 - y.1) ^ 2 := Fam.npow P ((Fam.flow P O.g0).sub O.g0) 2
  obtain ⟨K, K0, hK⟩ := fam_int1 P H F θ
  have lim := fam_mean P H F θ
  have t : Tendsto (fun n : ℕ => C * ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (1 : ℝ)
      tendsto_natCast_atTop_atTop)).const_mul C
  have err : Tendsto (fun n : ℕ => (∫ z : Phase (Sp n), ‖(fl l n θ z).1 - z.1‖ ^ 2 ∂rh L n) / ((n : ℝ) + 1) -
      ∫ z : Phase (Sp n), Av (fun y => ((phi l θ y).1 - y.1) ^ 2) z ∂rh L n) atTop (𝓝 0) := by
    refine kappa (A := K) (fun κ hκ => ?_) t t
    filter_upwards [eventually_ge_atTop 1] with n hn
    have D0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    obtain ⟨B, IB, hB, eB⟩ := hC n hn
    obtain ⟨IA, bA⟩ := hK n θ (by rw [abs_of_nonneg hθ])
    have e : ∀ z : Phase (Sp n), ‖(fl l n θ z).1 - z.1‖ ^ 2 / ((n : ℝ) + 1) =
        avg fun i => (((phi l θ (co z i)).1 - (co z i).1) + ((co (fl l n θ z) i).1 - (phi l θ (co z i)).1)) ^ 2 := fun z => by
      rw [SamplerRun.norm_sum, SamplerRun.avg_eq]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by simp only [co, PiLp.sub_apply]; ring
    have pt : ∀ z : Phase (Sp n), |‖(fl l n θ z).1 - z.1‖ ^ 2 / ((n : ℝ) + 1) - Av (fun y => ((phi l θ y).1 - y.1) ^ 2) z| ≤
        κ * Av (fun y => ((phi l θ y).1 - y.1) ^ 2) z + (1 + κ⁻¹) * B z := fun z => by
      have q : ∀ a d : ℝ, a ^ 2 - (κ * a ^ 2 + (1 + κ⁻¹) * d ^ 2) ≤ (a + d) ^ 2 ∧ (a + d) ^ 2 ≤
        a ^ 2 + (κ * a ^ 2 + (1 + κ⁻¹) * d ^ 2) := fun a d => by
        have e1 : κ * a ^ 2 + κ⁻¹ * d ^ 2 - 2 * (a * d) = κ⁻¹ * (κ * a - d) ^ 2 := by field_simp; ring
        have e2 : κ * a ^ 2 + κ⁻¹ * d ^ 2 + 2 * (a * d) = κ⁻¹ * (κ * a + d) ^ 2 := by field_simp; ring
        have q1 : 0 ≤ κ⁻¹ * (κ * a - d) ^ 2 := by positivity
        have q2 : 0 ≤ κ⁻¹ * (κ * a + d) ^ 2 := by positivity
        constructor <;> nlinarith [sq_nonneg d]
      have s1 := Coarse.avg_mono (fun i => (q ((phi l θ (co z i)).1 - (co z i).1)
        ((co (fl l n θ z) i).1 - (phi l θ (co z i)).1)).1)
      have s2 := Coarse.avg_mono (fun i => (q ((phi l θ (co z i)).1 - (co z i).1)
        ((co (fl l n θ z) i).1 - (phi l θ (co z i)).1)).2)
      have hb := hB z
      rw [← e z] at s1 s2
      have k0 : 0 ≤ 1 + κ⁻¹ := by positivity
      have hb2 := mul_le_mul_of_nonneg_left hb k0
      rw [SamplerRun.avg_eq] at s1 s2 hb2
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at s1
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at s2
      rw [Av_eq, abs_le]
      have g1 : (∑ i, ((phi l θ (co z i)).1 - (co z i).1) ^ 2 -
        (κ * ∑ i, ((phi l θ (co z i)).1 - (co z i).1) ^ 2 + (1 + κ⁻¹) * ∑ i,
          ((co (fl l n θ z) i).1 - (phi l θ (co z i)).1) ^ 2)) / ((n : ℝ) + 1) = (∑ i, ((phi l θ (co z i)).1 - (co z i).1) ^ 2)
          / ((n : ℝ) + 1) -
          (κ * ((∑ i, ((phi l θ (co z i)).1 - (co z i).1) ^ 2) / ((n : ℝ) + 1)) + (1 + κ⁻¹) * ((∑ i,
          ((co (fl l n θ z) i).1 - (phi l θ (co z i)).1) ^ 2) / ((n : ℝ) + 1))) := by ring
      have g2 : (∑ i, ((phi l θ (co z i)).1 - (co z i).1) ^ 2 +
        (κ * ∑ i, ((phi l θ (co z i)).1 - (co z i).1) ^ 2 + (1 + κ⁻¹) * ∑ i,
          ((co (fl l n θ z) i).1 - (phi l θ (co z i)).1) ^ 2)) / ((n : ℝ) + 1) = (∑ i, ((phi l θ (co z i)).1 - (co z i).1) ^ 2)
          / ((n : ℝ) + 1) +
          (κ * ((∑ i, ((phi l θ (co z i)).1 - (co z i).1) ^ 2) / ((n : ℝ) + 1)) + (1 + κ⁻¹) * ((∑ i,
          ((co (fl l n θ z) i).1 - (phi l θ (co z i)).1) ^ 2) / ((n : ℝ) + 1))) := by ring
      rw [g1] at s1
      rw [g2] at s2
      constructor <;> linarith
    have cj : Continuous fun z : Phase (Sp n) => ‖(fl l n θ z).1 - z.1‖ ^ 2 / ((n : ℝ) + 1) := by
      have c1 : Continuous (fl l n θ) := (fl_cont (n := n) P).comp (Continuous.prodMk_right θ)
      exact (((continuous_fst.comp c1).sub continuous_fst).norm.pow 2).div_const _
    have IR := (IA.const_mul κ).add (IB.const_mul (1 + κ⁻¹))
    have cA := Av_cont (n := n) (F.c1 θ)
    have Idiff : Integrable (fun z : Phase (Sp n) => ‖(fl l n θ z).1 - z.1‖ ^ 2 / ((n : ℝ) + 1) -
      Av (fun y => ((phi l θ y).1 - y.1) ^ 2) z) (rh L n) :=
      IR.mono' (cj.sub cA).aestronglyMeasurable (.of_forall fun z => by rw [norm_eq_abs]; exact pt z)
    have Ij : Integrable (fun z : Phase (Sp n) => ‖(fl l n θ z).1 - z.1‖ ^ 2 / ((n : ℝ) + 1)) (rh L n) :=
      (Idiff.add IA).congr (.of_forall fun z => by simp only [Pi.add_apply]; ring)
    have b := norm_integral_le_of_norm_le IR (.of_forall fun z => by rw [norm_eq_abs]; exact pt z)
    have s1 := integral_sub Ij IA
    have s2 := integral_add (IA.const_mul κ) (IB.const_mul (1 + κ⁻¹))
    simp only [Pi.add_apply] at b
    rw [s1, s2, integral_const_mul, integral_const_mul, integral_div, norm_eq_abs] at b
    refine b.trans ?_
    have a1 := (le_abs_self _).trans bA
    have b1 : ∫ z, B z ∂rh L n ≤ C * ((n : ℝ) + 1)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ D0]; linarith
    have k0 : 0 ≤ 1 + κ⁻¹ := by positivity
    nlinarith [mul_le_mul_of_nonneg_left a1 hκ.le, mul_le_mul_of_nonneg_left b1 k0]
  have := err.add lim
  simpa [Jp] using this

/-! ### The choice of the step and of the angle -/

/-- **`res:product-quartic`(iii), the step of the adjusted sampler**: one number `w`, the root of `Φ(-w/2) = w Φ'(w/2)`,
serves every
target. If the acceptance rate at the step `h_⊥ = ℓ D^{-1/4}` is `2 Φ(-ℓ² √G / 2)`, then the expected squared jump per
gradient, proportional to
`ℓ · 2 Φ(-ℓ² √G / 2) · J / θ`, is at most `2 Φ(-w/2) √w · J / (θ G^{1/4})`, with equality only at `ℓ⁴ = w² / G`. -/
theorem tune : ∃ w, 0 < w ∧ Tuning.Phi (-w / 2) = w * Tuning.phi (w / 2) ∧ ∀ G J θ ℓ : ℝ, 0 < G → 0 < J → 0 < θ → 0 < ℓ →
    ℓ * (2 * Tuning.Phi (-√(ℓ ^ 4 * G) / 2)) * J / θ ≤ 2 * Tuning.Phi (-w / 2) * √w * (J / (θ * √(√G))) ∧
      (ℓ * (2 * Tuning.Phi (-√(ℓ ^ 4 * G) / 2)) * J / θ = 2 * Tuning.Phi (-w / 2) * √w * (J / (θ * √(√G))) ↔
      ℓ ^ 4 = w ^ 2 / G) := by
  obtain ⟨w, w0, hw, k⟩ := Tuning.optimal_tuning
  refine ⟨w, w0, hw, fun G J θ ℓ hG hJ hθ hℓ => ?_⟩
  obtain ⟨a, b⟩ := k G π ℓ hG pi_pos (by rw [cos_pi]; norm_num) hℓ
  have q0 : 0 < √(√G) := sqrt_pos.mpr (sqrt_pos.mpr hG)
  have p0 := pi_pos
  have e1 : ℓ * (2 * Tuning.Phi (-√(ℓ ^ 4 * G) / 2)) * J / θ = Tuning.eff G π ℓ * (π * J / (4 * θ)) := by
    rw [Tuning.eff, cos_pi]; field_simp; ring
  have e2 : 2 * Tuning.Phi (-w / 2) * √w * (J / (θ * √(√G))) =
      2 * (2 * Tuning.Phi (-w / 2)) * √w * (1 - cos π) / (π * √(√G)) * (π * J / (4 * θ)) := by
    rw [cos_pi]; field_simp; ring
  have c0 : 0 < π * J / (4 * θ) := by positivity
  rw [e1, e2]
  exact ⟨mul_le_mul_of_nonneg_right a c0.le, by rw [← b]; exact ⟨fun h => mul_right_cancel₀ c0.ne' h, fun h => by rw [h]⟩⟩

end RTS.MeanJump
