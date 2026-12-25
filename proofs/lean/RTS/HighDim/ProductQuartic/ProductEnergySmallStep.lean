import RTS.HighDim.ProductQuartic.ProductShadowModifier
import RTS.Bias.RadialTargets.RegularTargets
import RTS.Bias.Shadow.GaussianStepsRate

/-!
# The energy error of a product target as the step goes to zero (paper: `res:product-quartic`)

`Wn L n h K` is the energy error of `K` DKD steps of size `h` on the product target in dimension `n + 1`. `step_bound`: one
step has an
energy error of order `h³` times a power of the derivatives near the start. `var_small`: `Var W / h⁴` at `h = S / K` tends to
the variance
of the change of the modifier `φ` along the exact flow, for potentials with derivatives that grow slower than `exp (ε L)`.
-/

open Real MeasureTheory Measure ProbabilityTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace RTS.MeanSmall

open Sampler MartsLimit ProductStart MeanStart MeanResponse MeanDuhamel MeanCorrelation MeanField MeanShadow MeanPhi
open KickStep (avg)
open PairLaw (mu En)
open MeanFree (Po X phi phi_zero)
open SamplerRun (sv LD co)
open ShadowThm (scr Hess)
open ShadowDensity (fld)
open FlowSteps (st lt)

variable {L l l1 l2 : ℝ → ℝ} {n : ℕ} {ε : ℝ}

/-- The energy error of `K` steps of size `h`. -/
noncomputable def Wn (L : ℝ → ℝ) (n : ℕ) (h : ℝ) (K : ℕ) (z : Phase (Sp n)) : ℝ :=
  energy (LD L (lz1 L)) (fun _ : Unit => fld (scr (LD L (lz1 L)))) (moves (DKD h) fun _ : Fin K => ()) z

theorem fld_eq (P : Po L l l1) : fld (scr (LD (n := n) L (lz1 L))) = Fl l n := by
  funext x; rw [fld, scr_eq P, Fl]

/-! ### Growth on an interval -/

theorem grow (P : Po L l l1) (R : ℝ) : ∃ C, ∀ x t, |t - x| ≤ R → L t ≤ 3 * L x + C := by
  obtain ⟨ε, he⟩ : ∃ ε, ε = 1 / (|R| + 1) := ⟨_, rfl⟩
  have e0 : 0 < ε := by rw [he]; positivity
  obtain ⟨C, hC⟩ := P.gr ε e0
  refine ⟨2 * (C / ε), fun x t h => ?_⟩
  have cL := P.cL
  have g0 : ∀ y, |l y| ≤ ε * (L y + C / ε) := fun y => by
    have : ε * (L y + C / ε) = C + ε * L y := by field_simp; ring
    rw [this]; linarith [hC y, abs_nonneg (l1 y)]
  have d1 : ∀ y, HasDerivAt (fun y => (L y + C / ε) * exp (-(ε * y))) ((l y - ε * (L y + C / ε)) * exp (-(ε * y))) y :=
    fun y => by
    have a := ((P.d0 y).add_const (C / ε)).mul (((hasDerivAt_id y).const_mul ε).neg.exp)
    refine a.congr_deriv ?_
    simp only [id, Pi.neg_apply]; ring
  have d2 : ∀ y, HasDerivAt (fun y => (L y + C / ε) * exp (ε * y)) ((l y + ε * (L y + C / ε)) * exp (ε * y)) y := fun y => by
    have a := ((P.d0 y).add_const (C / ε)).mul (((hasDerivAt_id y).const_mul ε).exp)
    refine a.congr_deriv ?_
    simp only [id]; ring
  have a1 : Antitone fun y => (L y + C / ε) * exp (-(ε * y)) :=
    antitone_of_deriv_nonpos (fun y => (d1 y).differentiableAt) fun y => by
    rw [(d1 y).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [g0 y, le_abs_self (l y)]) (exp_pos _).le
  have a2 : Monotone fun y => (L y + C / ε) * exp (ε * y) :=
    monotone_of_deriv_nonneg (fun y => (d2 y).differentiableAt) fun y => by
    rw [(d2 y).deriv]
    exact mul_nonneg (by linarith [g0 y, neg_abs_le (l y)]) (exp_pos _).le
  have k0 : 0 ≤ L x + C / ε := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans (g0 x)) e0
  have key : L t + C / ε ≤ (L x + C / ε) * exp (ε * |t - x|) := by
    rcases le_total x t with hx | hx
    · have := mul_le_mul_of_nonneg_right (a1 hx) (exp_pos (ε * t)).le
      beta_reduce at this
      rw [mul_assoc, mul_assoc, ← exp_add, ← exp_add, neg_add_cancel, exp_zero, mul_one] at this
      rw [abs_of_nonneg (by linarith)]
      exact this.trans_eq (by congr 2; ring)
    · have := mul_le_mul_of_nonneg_right (a2 hx) (exp_pos (-(ε * t))).le
      beta_reduce at this
      rw [mul_assoc, mul_assoc, ← exp_add, ← exp_add, add_neg_cancel, exp_zero, mul_one] at this
      rw [abs_of_nonpos (by linarith)]
      exact this.trans_eq (by congr 2; ring)
  have e3 : exp (ε * |t - x|) ≤ 3 := by
    have : ε * |t - x| ≤ 1 := by
      have h1 : |t - x| ≤ |R| + 1 := h.trans ((le_abs_self R).trans (by linarith))
      rw [he, one_div, inv_mul_le_iff₀ (by positivity), mul_one]; exact h1
    exact (exp_le_exp.mpr this).trans (by linarith [exp_one_lt_d9])
  nlinarith [mul_le_mul_of_nonneg_left e3 k0]

/-- A common bound of the derivatives on an interval. -/
theorem env (P : Pt L l l1 l2) (R : ℝ) {η : ℝ} (hη : 0 < η) : ∃ C, 0 ≤ C ∧ ∀ x t, |t - x| ≤ R →
    1 ≤ C * exp (η * L x) ∧ |l t| ≤ C * exp (η * L x) ∧ |l1 t| ≤ C * exp (η * L x) ∧ |l2 t| ≤ C * exp (η * L x) := by
  obtain ⟨C, hC⟩ := grow P.po R
  have h3 : 0 < η / 3 := by positivity
  obtain ⟨a0, a00, b0⟩ := (Fam.one P.po).g 0 (η / 3) h3
  obtain ⟨a1, a10, b1⟩ := (Fam.force P.po).1.g 0 (η / 3) h3
  obtain ⟨a2, a20, b2⟩ := (Fam.force P.po).2.g 0 (η / 3) h3
  obtain ⟨a3, a30, b3⟩ := (l2_fam P).g 0 (η / 3) h3
  have E0 := exp_pos (η / 3 * C)
  refine ⟨(a0 + a1 + a2 + a3) * exp (η / 3 * C), by positivity, fun x t ht => ?_⟩
  have e : exp (η / 3 * En L (t, 0)) ≤ exp (η / 3 * C) * exp (η * L x) := by
    rw [← exp_add]
    refine exp_le_exp.mpr ?_
    simp only [En]
    nlinarith [mul_le_mul_of_nonneg_left (hC x t ht) h3.le]
  have b : ∀ a, 0 ≤ a → a ≤ a0 + a1 + a2 + a3 → a * exp (η / 3 * En L (t, 0)) ≤
    (a0 + a1 + a2 + a3) * exp (η / 3 * C) * exp (η * L x) := fun a h0 h1 => by
    rw [mul_assoc]; exact mul_le_mul h1 e (exp_pos _).le (by positivity)
  have z0 : |(0 : ℝ)| ≤ 0 := by simp
  refine ⟨?_, (b1 0 z0 (t, 0)).trans (b a1 a10 (by linarith)), (b2 0 z0 (t, 0)).trans (b a2 a20 (by linarith)),
    (b3 0 z0 (t, 0)).trans (b a3 a30 (by linarith))⟩
  have := b0 0 z0 (t, 0)
  rw [abs_one] at this
  exact this.trans (b a0 a00 (by linarith))

/-! ### One step -/

theorem tay (P : Pt L l l1 l2) {y δ B : ℝ} (B0 : 0 ≤ B) (hB : ∀ t, |t - y| ≤ |δ| → |l2 t| ≤ B) :
    |L (y + δ) - (L y + δ * l y + δ ^ 2 / 2 * l1 y)| ≤ B * |δ| ^ 3 := by
  have := ShadowRate.taylor3 (f := fun u => L (y + u)) (f1 := fun u => l (y + u)) (f2 := fun u => l1 (y + u))
    (f3 := fun u => l2 (y + u)) (t := δ) B0
    (fun u _ => (P.po.d0 (y + u)).comp_const_add y u) (fun u _ => (P.po.d1 (y + u)).comp_const_add y u)
    (fun u _ => (P.d2 (y + u)).comp_const_add y u) fun u hu => hB _ (by simpa using hu)
  simpa using this

theorem step_form {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (F : E → E) (h : ℝ)
    (z : Phase E) :
    (st F (DKD h) z).1 = z.1 + (h / 2) • (z.2 : E) + (h / 2) • (KK (h • F (z.1 + (h / 2) • (z.2 : E))) z.2 : E) ∧
      lt F (DKD h) z = log (ZK (h • F (z.1 + (h / 2) • (z.2 : E))) z.2) := by
  refine ⟨rfl, ?_⟩
  simp [lt, DKD, tot, lz, act]

theorem coord_le (x : Sp n) (i : Fin (n + 1)) : |x i| ≤ ‖x‖ := by
  have := PiLp.norm_apply_le x i
  rwa [norm_eq_abs] at this

theorem norm_le_sum (x : Sp n) : ‖x‖ ≤ ∑ i, |x i| := by
  refine le_of_sq_le_sq ?_ (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  rw [SamplerRun.norm_sum]
  calc ∑ i, x i ^ 2 = ∑ i, |x i| * |x i| := Finset.sum_congr rfl fun i _ => by rw [← sq, sq_abs]
    _ ≤ ∑ i, |x i| * ∑ j, |x j| := by
      gcongr with i _
      exact Finset.single_le_sum (f := fun j => |x j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    _ = _ := by rw [← Finset.sum_mul, sq]

theorem alg {m N A h w : ℝ} (m0 : 0 ≤ m) (mN : m ≤ N) (N1 : 1 ≤ N) (A1 : 1 ≤ A) (h0 : 0 ≤ h) (w0 : 0 ≤ w)
    (hw : w ≤ h * (N * A)) :
    N * (2 * (A * h ^ 3)) + N * (h ^ 2 * A * w) + m * w ^ 3 ≤ 4 * N ^ 4 * A ^ 3 * h ^ 3 := by
  have N0 : 0 ≤ N := by linarith
  have A0 : 0 ≤ A := by linarith
  have h3 : 0 ≤ h ^ 3 := by positivity
  have c3 : m * w ^ 3 ≤ N * (h * (N * A)) ^ 3 := by gcongr
  have c2 : N * (h ^ 2 * A * w) ≤ N * (h ^ 2 * A * (h * (N * A))) := by gcongr
  have q1 : N * A ≤ N ^ 4 * A ^ 3 := by
    calc N * A = N ^ 1 * A ^ 1 := by ring
      _ ≤ N ^ 4 * A ^ 3 := by gcongr <;> norm_num
  have q2 : N ^ 2 * A ^ 2 ≤ N ^ 4 * A ^ 3 := by gcongr <;> norm_num
  have r1 := mul_le_mul_of_nonneg_right q1 h3
  have r2 := mul_le_mul_of_nonneg_right q2 h3
  have e3 : N * (h * (N * A)) ^ 3 = N ^ 4 * A ^ 3 * h ^ 3 := by ring
  have e2 : N * (h ^ 2 * A * (h * (N * A))) = N ^ 2 * A ^ 2 * h ^ 3 := by ring
  linarith

/-- **The energy error of one step** is of third order in the step size. -/
theorem step_bound (P : Pt L l l1 l2) (hn : 1 ≤ n) {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (z : Phase (Sp n)) {A : ℝ} (A1 : 1 ≤ A)
    (hA : ∀ i t, |t - z.1 i| ≤ 1 → |l t| ≤ A ∧ |l1 t| ≤ A ∧ |l2 t| ≤ A) :
    |LD L (lz1 L) (st (Fl l n) (DKD h) z).1 - LD L (lz1 L) z.1 + cod (Sp n) * lt (Fl l n) (DKD h) z| ≤
    4 * ((n : ℝ) + 1) ^ 4 * A ^ 3 * h ^ 3 := by
  obtain ⟨e1, e2⟩ := step_form (Fl l n) h z
  obtain ⟨u, hu⟩ : ∃ u : Sp n, u = (z.2 : Sp n) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : Sp n, y = z.1 + (h / 2) • u := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : Sp n, w = h • Fl l n y := ⟨_, rfl⟩
  obtain ⟨u', hu'⟩ : ∃ u' : Sp n, u' = (KK w z.2 : Sp n) := ⟨_, rfl⟩
  have n0 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have np : (0 : ℝ) < n := by linarith
  have A0 : 0 ≤ A := by linarith
  have nu : ‖u‖ = 1 := by rw [hu]; exact norm_dir _
  have nu' : ‖u'‖ = 1 := by rw [hu']; exact norm_dir _
  have cu : ∀ i : Fin (n + 1), |u i| ≤ 1 := fun i => (coord_le u i).trans nu.le
  have cu' : ∀ i : Fin (n + 1), |u' i| ≤ 1 := fun i => (coord_le u' i).trans nu'.le
  rw [← hu, ← hy, ← hw, ← hu'] at e1
  rw [← hu, ← hy, ← hw] at e2
  have yi : ∀ i : Fin (n + 1), y i = z.1 i + h / 2 * u i := fun i => by rw [hy]; simp
  have wi : ∀ i : Fin (n + 1), w i = -(h / n * l (y i)) := fun i => by rw [hw, Fl, cod_Sp]; simp [sv]; ring
  have small : ∀ i : Fin (n + 1), ∀ a : ℝ, |a| ≤ 1 → |h / 2 * a| ≤ 1 / 2 := fun i a ha => by
    rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ h / 2)]
    nlinarith [abs_nonneg a]
  have near : ∀ (i : Fin (n + 1)) (t : ℝ), |t - y i| ≤ 1 / 2 → |l t| ≤ A ∧ |l1 t| ≤ A ∧ |l2 t| ≤ A := fun i t ht => hA i t <| by
    have := small i (u i) (cu i)
    calc |t - z.1 i| = |(t - y i) + h / 2 * u i| := by rw [yi]; congr 1; ring
      _ ≤ |t - y i| + |h / 2 * u i| := abs_add_le _ _
      _ ≤ 1 := by linarith
  have at_y : ∀ i : Fin (n + 1), |l (y i)| ≤ A ∧ |l1 (y i)| ≤ A ∧ |l2 (y i)| ≤ A := fun i => near i (y i) (by simp)
  have nw : ‖w‖ ≤ h * (((n : ℝ) + 1) * A) := by
    refine (norm_le_sum w).trans ?_
    calc ∑ i, |w i| ≤ ∑ _i : Fin (n + 1), h * A := Finset.sum_le_sum fun i _ => by
          rw [wi, abs_neg, abs_mul, abs_of_nonneg (by positivity)]
          have : h / n ≤ h := div_le_self h0 n0
          exact mul_le_mul this (at_y i).1 (abs_nonneg _) h0
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have w0 := norm_nonneg w
  have du : ∀ i : Fin (n + 1), |u' i - u i| ≤ ‖w‖ := fun i => by
    have := coord_le (u' - u) i
    refine this.trans ?_
    rw [hu', hu]; exact (FlowSteps.kick_est w z.2).1
  have h3 : ∀ a : ℝ, |a| ≤ 1 → A * |h / 2 * a| ^ 3 ≤ A * h ^ 3 := fun a ha => by
    have : |h / 2 * a| ≤ h := by
      rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ h / 2)]; nlinarith [abs_nonneg a]
    gcongr
  -- the potential
  have T : ∀ i : Fin (n + 1), |L ((st (Fl l n) (DKD h) z).1 i) - L (z.1 i) -
    (h / 2 * l (y i) * (u i + u' i) + h ^ 2 / 8 * l1 (y i) * (u' i ^ 2 - u i ^ 2))| ≤ 2 * (A * h ^ 3) := fun i => by
    have a := (tay P (y := y i) (δ := h / 2 * u' i) A0 fun t ht => (near i t (ht.trans (small i _ (cu' i)))).2.2).trans
      (h3 _ (cu' i))
    have b0 := tay P (y := y i) (δ := -(h / 2 * u i)) A0 fun t ht =>
      (near i t (ht.trans (by rw [abs_neg]; exact small i _ (cu i)))).2.2
    rw [abs_neg] at b0
    have b := b0.trans (h3 _ (cu i))
    have x1 : (st (Fl l n) (DKD h) z).1 i = y i + h / 2 * u' i := by rw [e1]; simp
    have x0 : z.1 i = y i + -(h / 2 * u i) := by rw [yi]; ring
    rw [x1]
    conv_lhs => rw [show L (z.1 i) = L (y i + -(h / 2 * u i)) by rw [← x0]]
    rw [abs_le] at a b ⊢
    constructor <;> nlinarith [a.1, a.2, b.1, b.2]
  have Q : ∀ i : Fin (n + 1), |h ^ 2 / 8 * l1 (y i) * (u' i ^ 2 - u i ^ 2)| ≤ h ^ 2 * A * ‖w‖ := fun i => by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), show u' i ^ 2 - u i ^ 2 = (u' i - u i) * (u' i + u i) by ring, abs_mul]
    have s : |u' i + u i| ≤ 2 := (abs_add_le _ _).trans (by linarith [cu i, cu' i])
    have p := mul_le_mul (du i) s (abs_nonneg _) w0
    calc _ ≤ h ^ 2 / 8 * A * (‖w‖ * 2) := by gcongr; exact (at_y i).2.1
      _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg (sq_nonneg h) A0) w0]
  -- the normalizer
  have k := BiasTame.kick_trap w z.2
  rw [← hu', ← hu] at k
  have iw : ∀ v : Sp n, (n : ℝ) * ⟪v, w⟫ = -(h * ∑ i, l (y i) * v i) := fun v => by
    rw [SamplerRun.inner_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [wi]; field_simp
  have N : |(n : ℝ) * log (ZK w z.2) + ∑ i, h / 2 * l (y i) * (u i + u' i)| ≤ n * ‖w‖ ^ 3 := by
    have e : (n : ℝ) * log (ZK w z.2) + ∑ i, h / 2 * l (y i) * (u i + u' i) =
      n * (log (ZK w z.2) - 1 / 2 * (⟪u, w⟫ + ⟪u', w⟫)) := by
      have : ∑ i, h / 2 * l (y i) * (u i + u' i) = 1 / 2 * (h * ∑ i, l (y i) * u i) + 1 / 2 * (h * ∑ i, l (y i) * u' i) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [this]; linear_combination (1 / 2 : ℝ) * (iw u) + (1 / 2 : ℝ) * (iw u')
    rw [e, abs_mul, abs_of_pos np]
    exact mul_le_mul_of_nonneg_left k np.le
  have split : LD L (lz1 L) (st (Fl l n) (DKD h) z).1 - LD L (lz1 L) z.1 + cod (Sp n) * lt (Fl l n) (DKD h) z =
      ∑ i, (L ((st (Fl l n) (DKD h) z).1 i) - L (z.1 i) -
      (h / 2 * l (y i) * (u i + u' i) + h ^ 2 / 8 * l1 (y i) * (u' i ^ 2 - u i ^ 2))) +
      ∑ i, h ^ 2 / 8 * l1 (y i) * (u' i ^ 2 - u i ^ 2) + (n * log (ZK w z.2) + ∑ i, h / 2 * l (y i) * (u i + u' i)) := by
    rw [e2, cod_Sp, LD, LD, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib]; ring
  rw [split]
  have S1 := (Finset.abs_sum_le_sum_abs (fun i => L ((st (Fl l n) (DKD h) z).1 i) - L (z.1 i) - (h / 2 * l (y i) * (u i + u' i) +
    h ^ 2 / 8 * l1 (y i) * (u' i ^ 2 - u i ^ 2))) Finset.univ).trans (Finset.sum_le_sum fun i _ => T i)
  have S2 := (Finset.abs_sum_le_sum_abs (fun i => h ^ 2 / 8 * l1 (y i) * (u' i ^ 2 - u i ^ 2)) Finset.univ).trans
    (Finset.sum_le_sum fun i _ => Q i)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at S1 S2
  push_cast at S1 S2
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add S1 S2)) N).trans ?_)
  exact alg np.le (by linarith) (by linarith) A1 h0 w0 nw

end RTS.MeanSmall
