import RTS.Basics.Analysis.UniformOrders
import RTS.Dynamics.GaussianEnergy.StepAgainstRotation
import RTS.Dynamics.Step.LyapunovDissipation

/-!
# One-step decrease of the Lyapunov function (paper: `lem:apx-lyap`)

Notation of the paper: `r = |y|²/D`, `p = y·u/√D`, `δ² = h² r + σ² h²`, `m = R - Q²`. Here
`s = σ² h²`, which is `2 γₙ h` under friction scaling.
-/

open Real Filter Topology

namespace RTS.LyapunovStep

noncomputable def rr (h R Q : ℝ) : ℝ := R + h * Q + h ^ 2 / 4
noncomputable def pp (h Q : ℝ) : ℝ := Q + h / 2
noncomputable def a1 (x : ℝ) : ℝ := sinh √x / √x
noncomputable def a2 (x : ℝ) : ℝ := (cosh √x - 1) / x
noncomputable def xx (h s R Q : ℝ) : ℝ := h ^ 2 * rr h R Q + s
noncomputable def ZZ (h s R Q : ℝ) : ℝ := cosh √(xx h s R Q) - h * pp h Q * a1 (xx h s R Q)
noncomputable def ee (h s R Q : ℝ) : ℝ :=
  pp h Q - (h * (R - Q ^ 2) * a1 (xx h s R Q) + s * a2 (xx h s R Q) * pp h Q) / ZZ h s R Q
/-- The limit map `F(R, Q)`. -/
noncomputable def F1 (h s R Q : ℝ) : ℝ := rr h R Q + h * ee h s R Q + h ^ 2 / 4
noncomputable def F2 (h s ρ R Q : ℝ) : ℝ := ρ * (ee h s R Q + h / 2)
noncomputable def GG (h s R Q : ℝ) : ℝ := (a1 (xx h s R Q) - a2 (xx h s R Q) * h * pp h Q) ^ 2
/-- The `β` of the lemma. -/
noncomputable def bb (h s R Q : ℝ) : ℝ := s * rr h R Q * GG h s R Q / (R - Q ^ 2)
/-- `𝓗 = R - log m`. -/
noncomputable def HH (R Q : ℝ) : ℝ := R - log (R - Q ^ 2)

theorem rr_sub (h R Q : ℝ) : rr h R Q - pp h Q ^ 2 = R - Q ^ 2 := by simp only [rr, pp]; ring

section exact

variable {h s R Q : ℝ} (h0 : 0 < h) (hs : 0 ≤ s) (hm : 0 < R - Q ^ 2)
include h0 hs hm

omit h0 hs in
theorem rr_pos : 0 < rr h R Q := by nlinarith [rr_sub h R Q, sq_nonneg (pp h Q)]

theorem xx_pos : 0 < xx h s R Q := by have := rr_pos (h := h) hm; unfold xx; positivity

theorem ZZ_pos : 0 < ZZ h s R Q := by
  have x0 := xx_pos h0 hs hm
  have d0 := sqrt_pos.mpr x0
  have d2 := sq_sqrt x0.le
  have hp : h * pp h Q ≤ √(xx h s R Q) := by
    refine le_sqrt_of_sq_le ?_
    have := rr_sub h R Q
    simp only [xx]; nlinarith [mul_pos (pow_pos h0 2) hm]
  have s0 := sinh_pos_iff.mpr d0
  have c := sinh_lt_cosh √(xx h s R Q)
  have e : h * pp h Q * a1 (xx h s R Q) ≤ sinh √(xx h s R Q) := by
    rw [a1, mul_div_assoc', div_le_iff₀ d0]; nlinarith
  rw [ZZ]; linarith

/-- `m₁ = (m + σ² h² r (a₁ - a₂ h p)²)/Z²` of `lem:apx-reduced`(ii). -/
theorem m1_eq : (rr h R Q - ee h s R Q ^ 2) * ZZ h s R Q ^ 2 = (R - Q ^ 2) * (1 + bb h s R Q) := by
  have x0 := xx_pos h0 hs hm
  have z0 := ZZ_pos h0 hs hm
  have d0 := sqrt_pos.mpr x0
  have d2 := sq_sqrt x0.le
  have C : cosh √(xx h s R Q) = 1 + a2 (xx h s R Q) * xx h s R Q := by
    rw [a2]; field_simp; ring
  have T : a1 (xx h s R Q) ^ 2 = 2 * a2 (xx h s R Q) + a2 (xx h s R Q) ^ 2 * xx h s R Q := by
    have c := cosh_sq √(xx h s R Q)
    rw [C] at c
    have e : a1 (xx h s R Q) ^ 2 * xx h s R Q = sinh √(xx h s R Q) ^ 2 := by
      rw [a1, div_pow, d2]; field_simp
    have : (a1 (xx h s R Q) ^ 2 - (2 * a2 (xx h s R Q) + a2 (xx h s R Q) ^ 2 * xx h s R Q)) *
        xx h s R Q = 0 := by rw [sub_mul, e]; linear_combination -c
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h x0.ne'
  have ez : ee h s R Q * ZZ h s R Q = pp h Q * ZZ h s R Q -
      (h * (R - Q ^ 2) * a1 (xx h s R Q) + s * a2 (xx h s R Q) * pp h Q) := by
    rw [ee]; field_simp
  have eb : (R - Q ^ 2) * (1 + bb h s R Q) = (R - Q ^ 2) + s * rr h R Q * GG h s R Q := by
    rw [bb]; field_simp
  have eZ : ZZ h s R Q = 1 + a2 (xx h s R Q) * xx h s R Q - h * pp h Q * a1 (xx h s R Q) := by
    rw [ZZ, C]
  rw [eb, sub_mul, ← mul_pow, ez, eZ, GG]
  have ex : xx h s R Q = h ^ 2 * rr h R Q + s := rfl
  have em := rr_sub h R Q
  rw [← em]
  generalize a1 (xx h s R Q) = α at *
  generalize a2 (xx h s R Q) = ω at *
  rw [ex] at T ⊢
  generalize rr h R Q = r at *
  generalize pp h Q = p at *
  linear_combination r * (h ^ 2 * p ^ 2 - h ^ 2 * r - s) * T

/-- `lem:apx-lyap`(i). -/
theorem lyapunov_identity {ρ : ℝ} (hρ : ρ ^ 2 ≤ 1) :
    HH (F1 h s R Q) (F2 h s ρ R Q) - HH R Q = h * (pp h Q + ee h s R Q) + 2 * log (ZZ h s R Q) -
      log (1 + bb h s R Q) -
      log (1 + (1 - ρ ^ 2) * (ee h s R Q + h / 2) ^ 2 / (rr h R Q - ee h s R Q ^ 2)) := by
  have z0 := ZZ_pos h0 hs hm
  have r0 := rr_pos (h := h) hm
  have b0 : 0 ≤ bb h s R Q := by unfold bb GG; positivity
  have e := m1_eq h0 hs hm
  have m1 : rr h R Q - ee h s R Q ^ 2 = (R - Q ^ 2) * (1 + bb h s R Q) / ZZ h s R Q ^ 2 := by
    rw [← e]; field_simp
  have m0 : 0 < rr h R Q - ee h s R Q ^ 2 := by rw [m1]; positivity
  have q0 : 0 ≤ (1 - ρ ^ 2) * (ee h s R Q + h / 2) ^ 2 / (rr h R Q - ee h s R Q ^ 2) := by
    have := sub_nonneg.mpr hρ
    positivity
  have e2 : F1 h s R Q - F2 h s ρ R Q ^ 2 = (rr h R Q - ee h s R Q ^ 2) *
      (1 + (1 - ρ ^ 2) * (ee h s R Q + h / 2) ^ 2 / (rr h R Q - ee h s R Q ^ 2)) := by
    field_simp; simp only [F1, F2]; ring
  have e3 : log (rr h R Q - ee h s R Q ^ 2) =
      log (R - Q ^ 2) + log (1 + bb h s R Q) - 2 * log (ZZ h s R Q) := by
    rw [m1, log_div (by positivity) (by positivity), log_mul hm.ne' (by positivity), log_pow]
    push_cast; ring
  rw [HH, HH, e2, log_mul m0.ne' (by positivity), e3]
  simp only [F1, rr, pp]; ring

end exact

/-- `Φ = Q g(R)`, `g(R) = (R - 1)/(R + 1)`. -/
noncomputable def Ph (R Q : ℝ) : ℝ := Q * ((R - 1) / (R + 1))
/-- The derivative of `Φ` along the limit flow, as in `lyapunov_dissipation`. -/
noncomputable def dPh (γ R Q : ℝ) : ℝ :=
  (1 - (R - Q ^ 2) - γ * Q) * ((R - 1) / (R + 1)) + 2 * Q ^ 2 * (2 / (R + 1) ^ 2)
noncomputable def mn (R Q : ℝ) : ℝ := min 1 ((R - 1) ^ 2 + Q ^ 2)

theorem log_bound {z : ℝ} (hz : |z| ≤ 1 / 2) : |log (1 + z) - z| ≤ 2 * |z * z| := by
  have h := abs_log_sub_add_sum_range_le (x := -z) (by rw [abs_neg]; linarith) 1
  rw [abs_neg] at h
  norm_num at h
  rw [show log (1 + z) - z = -z + log (1 + z) by ring, abs_mul]
  refine h.trans ?_
  rw [div_le_iff₀ (by linarith)]
  rw [← sq_abs]; nlinarith [abs_nonneg z, sq_nonneg |z|]

theorem series_bounds {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) :
    |cosh √x - 1 - x / 2| ≤ 1 * |x * x| ∧ |a1 x - 1| ≤ 1 * |x| ∧ |a2 x - 1 / 2| ≤ 1 * |x| := by
  have d0 := sqrt_pos.mpr h0
  have d2 := sq_sqrt h0.le
  have d1 : √x ≤ 1 := sqrt_le_one.mpr h1
  obtain ⟨a, b⟩ := RadialStep.sinh_cosh_bounds (x := √x) (by rwa [abs_of_pos d0])
  rw [abs_of_pos d0] at a b
  have p4 : √x ^ 4 = x * x := by rw [show √x ^ 4 = (√x ^ 2) ^ 2 by ring, d2]; ring
  rw [p4, d2] at b
  have c : |cosh √x - 1 - x / 2| ≤ x * x / 10 := b
  refine ⟨by rw [abs_of_pos (mul_pos h0 h0)]; nlinarith, ?_, ?_⟩
  · have e : a1 x - 1 = (sinh √x - √x - √x ^ 3 / 6 + √x ^ 3 / 6) / √x := by
      rw [a1]; field_simp; ring
    have p3 : √x ^ 3 = x * √x := by rw [show √x ^ 3 = √x ^ 2 * √x by ring, d2]
    have p5 : √x ^ 5 = x * x * √x := by rw [show √x ^ 5 = √x ^ 4 * √x by ring, p4]
    rw [e, abs_div, abs_of_pos d0, div_le_iff₀ d0, abs_of_pos h0]
    rw [abs_le] at a ⊢
    have := mul_pos h0 d0
    have : x * x * √x ≤ x * √x := by nlinarith
    constructor <;> nlinarith [a.1, a.2]
  · have e : a2 x - 1 / 2 = (cosh √x - 1 - x / 2) / x := by rw [a2]; field_simp
    rw [e, abs_div, abs_of_pos h0, div_le_iff₀ h0]
    nlinarith

section orders

variable {ι : Type*} {l : Filter ι} {h R Q : ι → ℝ} {γn γr R5 : ℝ}

local notation "O" => Om l h (fun _ => 1) 0

attribute [local irreducible] Om rr pp a1 a2 xx ZZ ee F1 F2 GG in
set_option maxHeartbeats 1600000 in
/-- Uniform expansions of the limit map under friction scaling, for `R ≤ R₅`. -/
theorem expansions (hγ : 0 < γn) (G : Regime l h fun _ => 1) (hm : ∀ᶠ i in l, 0 < R i - Q i ^ 2)
    (hR : ∀ᶠ i in l, R i ≤ R5) :
    (O 2 fun i => h i * (pp (h i) (Q i) + ee (h i) (2 * γn * h i) (R i) (Q i)) +
      2 * log (ZZ (h i) (2 * γn * h i) (R i) (Q i)) - 2 * γn * h i) ∧
    (O 2 fun i => Ph (F1 (h i) (2 * γn * h i) (R i) (Q i))
        (F2 (h i) (2 * γn * h i) (1 - γr * h i) (R i) (Q i)) - Ph (R i) (Q i) -
        h i * dPh (γn + γr) (rr (h i) (R i) (Q i)) (pp (h i) (Q i))) ∧
    (O 0 fun i => dPh (γn + γr) (rr (h i) (R i) (Q i)) (pp (h i) (Q i))) ∧
    (O 1 fun i => mn (rr (h i) (R i) (Q i)) (pp (h i) (Q i)) - mn (R i) (Q i)) ∧
    (O 1 fun i => GG (h i) (2 * γn * h i) (R i) (Q i) - 1) := by
  have w : ∀ {f : ι → ℝ} {b d : ℕ}, d ≤ b → O b f → O d f := fun hbd hf => G.weaken hf (by omega)
  have oh : O 1 h := (Regime.pow 1).congr (.of_forall fun i => by ring)
  have o1 : ∀ r : ℝ, O 0 fun _ => r := Om.const
  have oR : O 0 R := (o1 R5).of_le 1 (by
    filter_upwards [hm, hR] with i a b
    have : 0 < R i := by nlinarith [sq_nonneg (Q i)]
    rw [one_mul, abs_of_pos this]; exact b.trans (le_abs_self _))
  have oQ : O 0 Q := (o1 (R5 + 1)).of_le 1 (by
    filter_upwards [hm, hR] with i a b
    rw [one_mul]
    refine le_trans ?_ (le_abs_self _)
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (Q i - 1), sq_nonneg (Q i + 1)])
  obtain ⟨p, hp⟩ : ∃ p : ι → ℝ, p = fun i => pp (h i) (Q i) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ι → ℝ, r = fun i => rr (h i) (R i) (Q i) := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : ι → ℝ, x = fun i => xx (h i) (2 * γn * h i) (R i) (Q i) := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : ι → ℝ, Z = fun i => ZZ (h i) (2 * γn * h i) (R i) (Q i) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : ι → ℝ, e = fun i => ee (h i) (2 * γn * h i) (R i) (Q i) := ⟨_, rfl⟩
  have epQ : ∀ i, p i - Q i = 1 / 2 * h i := fun i => by simp only [hp, pp]; ring
  have erR : ∀ i, r i - R i = h i * Q i + 1 / 4 * (h i * h i) := fun i => by
    simp only [hr, rr]; ring
  have ex : ∀ i, x i = h i * h i * r i + 2 * γn * h i := fun i => by simp only [hx, hr, xx]; ring
  have opQ : O 1 fun i => p i - Q i := (oh.smul (1 / 2)).congr (.of_forall epQ)
  have orR : O 1 fun i => r i - R i :=
    ((oh.mul oQ).add (w (by norm_num) ((oh.mul oh).smul (1 / 4)))).congr (.of_forall erR)
  have op : O 0 p := ((w (by norm_num) opQ).add oQ).congr (.of_forall fun i => by ring)
  have or' : O 0 r := ((w (by norm_num) orR).add oR).congr (.of_forall fun i => by ring)
  have om : O 0 fun i => R i - Q i ^ 2 := (oR.sub (oQ.mul oQ)).congr (.of_forall fun i => by ring)
  have ox : O 1 x := ((w (by norm_num) ((oh.mul oh).mul or')).add (oh.smul (2 * γn))).congr
    (.of_forall ex)
  have bas : ∀ᶠ i in l, 0 < h i ∧ 0 < R i ∧ 0 < x i ∧ 0 < Z i ∧ 0 < r i := by
    filter_upwards [G.pos, hm] with i h0 m0
    have s0 : 0 ≤ 2 * γn * h i := by positivity
    simp only [hx, hZ, hr]
    exact ⟨h0, by nlinarith [sq_nonneg (Q i)], xx_pos h0 s0 m0, ZZ_pos h0 s0 m0, rr_pos m0⟩
  have x1 := G.eventually_le ox (by norm_num) one_pos
  have sb : ∀ᶠ i in l, _ := (bas.and x1).mono fun i hi =>
    series_bounds hi.1.2.2.1 ((le_abs_self _).trans hi.2)
  have oC : O 2 fun i => cosh √(x i) - 1 - x i / 2 :=
    (ox.mul ox).of_le 1 (sb.mono fun i hi => hi.1)
  have oa1 : O 1 fun i => a1 (x i) - 1 := ox.of_le 1 (sb.mono fun i hi => hi.2.1)
  have oa2 : O 1 fun i => a2 (x i) - 1 / 2 := ox.of_le 1 (sb.mono fun i hi => hi.2.2)
  have oa1' : O 0 fun i => a1 (x i) :=
    ((w (by norm_num) oa1).add (o1 1)).congr (.of_forall fun i => by ring)
  have oa2' : O 0 fun i => a2 (x i) :=
    ((w (by norm_num) oa2).add (o1 (1 / 2))).congr (.of_forall fun i => by ring)
  -- `Z`
  have oZ2 : O 2 fun i => Z i - 1 - γn * h i + h i * p i := by
    have a := (oC.add (((oh.mul oh).mul or').smul (1 / 2))).sub ((oh.mul op).mul oa1)
    refine a.congr (.of_forall fun i => ?_)
    have : Z i = cosh √(x i) - h i * p i * a1 (x i) := by simp only [hZ, hx, hp, ZZ]
    rw [this]; beta_reduce; rw [ex i]; ring
  have oZ1 : O 1 fun i => Z i - 1 :=
    (((w (by norm_num) oZ2).add (oh.smul γn)).sub (oh.mul op)).congr
      (.of_forall fun i => by ring)
  have z1 := G.eventually_le oZ1 (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2)
  have oL : O 2 fun i => log (Z i) - (Z i - 1) := (oZ1.mul oZ1).of_le 2 (z1.mono fun i hi => by
    have := log_bound hi
    rwa [add_sub_cancel] at this)
  have oiZ : O 0 fun i => (Z i)⁻¹ := (o1 2).of_le 1 (z1.mono fun i hi => by
    have := (abs_le.mp hi).1
    rw [abs_inv, abs_two, abs_of_pos (by linarith), one_mul]
    exact inv_le_of_inv_le₀ (by norm_num) (by linarith))
  -- `e`
  have oN : O 2 fun i => h i * (R i - Q i ^ 2) * a1 (x i) + 2 * γn * h i * a2 (x i) * p i -
      h i * (R i - Q i ^ 2) - γn * h i * p i := by
    have a := ((oh.mul om).mul oa1).add (((oh.mul op).mul oa2).smul (2 * γn))
    exact a.congr (.of_forall fun i => by ring)
  have oN1 : O 1 fun i => h i * (R i - Q i ^ 2) * a1 (x i) + 2 * γn * h i * a2 (x i) * p i := by
    have a := ((oh.mul om).mul oa1').add (((oh.mul op).mul oa2').smul (2 * γn))
    exact a.congr (.of_forall fun i => by ring)
  have ee1 : ∀ i, e i = p i - (h i * (R i - Q i ^ 2) * a1 (x i) +
      2 * γn * h i * a2 (x i) * p i) * (Z i)⁻¹ := fun i => by
    simp only [he, hp, hx, hZ, ee, div_eq_mul_inv]
  have oE : O 2 fun i => e i - p i + h i * (R i - Q i ^ 2) + γn * h i * p i := by
    have a := ((oN1.mul oZ1).mul oiZ).sub oN
    refine a.congr (bas.mono fun i hi => ?_)
    have := hi.2.2.2.1
    beta_reduce; rw [ee1 i]; field_simp; ring
  have oep : O 1 fun i => e i - p i := by
    have a := (w (d := 1) (by norm_num) oE).sub ((oh.mul om).add ((oh.mul op).smul γn))
    exact a.congr (.of_forall fun i => by ring)
  -- first component of the map
  have eF1 : ∀ i, F1 (h i) (2 * γn * h i) (R i) (Q i) = r i + h i * e i + h i ^ 2 / 4 := fun i => by
    simp only [hr, he, F1]
  have eF2 : ∀ i, F2 (h i) (2 * γn * h i) (1 - γr * h i) (R i) (Q i) =
      (1 - γr * h i) * (e i + h i / 2) := fun i => by simp only [he, F2]
  obtain ⟨U, hU⟩ : ∃ U : ι → ℝ, U = fun i => r i + h i * e i + h i ^ 2 / 4 := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ι → ℝ, W = fun i => (1 - γr * h i) * (e i + h i / 2) := ⟨_, rfl⟩
  have oU2 : O 2 fun i => U i - R i - 2 * h i * Q i := by
    have a := (oh.mul oep).add (oh.mul oh)
    refine a.congr (.of_forall fun i => ?_)
    have h1 := erR i; have h2 := epQ i
    simp only [hU]; linear_combination h1 + h i * h2
  have oU1 : O 1 fun i => U i - R i :=
    ((w (by norm_num) oU2).add ((oh.mul oQ).smul 2)).congr (.of_forall fun i => by ring)
  have oW2 : O 2 fun i => W i - Q i - h i * (1 - (R i - Q i ^ 2) - (γn + γr) * Q i) := by
    have a := (oE.sub ((oh.mul oh).smul (γn / 2))).sub ((oh.mul (oep.add oh)).smul γr)
    refine a.congr (.of_forall fun i => ?_)
    have h2 := epQ i
    simp only [hW]; linear_combination (1 - γn * h i + γr * h i * 0 + 0) * h2 - γr * h i * h2
  have oc : O 0 fun i => 1 - (R i - Q i ^ 2) - (γn + γr) * Q i := ((o1 1).sub om).sub (oQ.smul _)
  have oW1 : O 1 fun i => W i - Q i :=
    ((w (by norm_num) oW2).add (oh.mul oc)).congr (.of_forall fun i => by ring)
  -- denominators
  have inv : ∀ f : ι → ℝ, (∀ᶠ i in l, 1 / 2 ≤ f i) → O 0 fun i => (f i)⁻¹ := fun f hf =>
    (o1 2).of_le 1 (hf.mono fun i hi => by
      rw [abs_inv, abs_two, abs_of_pos (by linarith), one_mul]
      exact inv_le_of_inv_le₀ (by norm_num) (by linarith))
  have dU : ∀ᶠ i in l, 1 / 2 ≤ U i + 1 := by
    filter_upwards [bas, G.eventually_le oU1 (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2)]
      with i a b
    linarith [(abs_le.mp b).1, a.2.1]
  have dR : ∀ᶠ i in l, 1 / 2 ≤ R i + 1 := bas.mono fun i a => by linarith [a.2.1]
  have dr : ∀ᶠ i in l, 1 / 2 ≤ r i + 1 := bas.mono fun i a => by linarith [a.2.2.2.2]
  have iU := inv _ dU
  have iR := inv _ dR
  have ir := inv _ dr
  have og : ∀ f : ι → ℝ, (∀ᶠ i in l, 1 / 2 ≤ f i + 1) → O 0 fun i => (f i - 1) / (f i + 1) :=
    fun f hf => ((o1 1).sub ((inv _ hf).smul 2)).congr (hf.mono fun i hi => by
      have : f i + 1 ≠ 0 := by linarith
      field_simp; ring)
  -- change of `Φ`
  have P1 : O 2 fun i => Ph (U i) (W i) - Ph (R i) (Q i) - h i * dPh (γn + γr) (R i) (Q i) := by
    have a := oW2.mul (og R dR)
    have b := (((oW1.mul oU1).mul iU).add ((oQ.mul oU2).mul iU)).sub
      (((((oh.mul oQ).mul oQ).mul oU1).mul (iU.mul iR)).smul 2)
    have c := (iR.mul b).smul 2
    refine (a.add c).congr ?_
    filter_upwards [dU, dR] with i h1 h2
    have : U i + 1 ≠ 0 := by linarith
    have : R i + 1 ≠ 0 := by linarith
    simp only [Ph, dPh]; field_simp; ring
  have P2 : O 1 fun i => dPh (γn + γr) (R i) (Q i) - dPh (γn + γr) (r i) (p i) := by
    have a := ((oc.mul orR).mul (iR.mul ir)).smul (-2)
    have b := (opQ.mul (og r dr)).smul (γn + γr)
    have c := ((opQ.mul (op.add oQ)).mul (iR.mul iR)).smul (-4)
    have d := (((op.mul op).mul orR).mul ((iR.mul ir).mul (iR.add ir))).smul 4
    refine (((a.add b).add c).add d).congr ?_
    filter_upwards [dr, dR] with i h1 h2
    have : r i + 1 ≠ 0 := by linarith
    have : R i + 1 ≠ 0 := by linarith
    have hmm : r i - p i ^ 2 = R i - Q i ^ 2 := by simp only [hr, hp]; exact rr_sub _ _ _
    simp only [dPh]; rw [hmm]; field_simp; ring
  have P3 : O 0 fun i => dPh (γn + γr) (r i) (p i) := by
    have hmm : ∀ i, r i - p i ^ 2 = R i - Q i ^ 2 := fun i => by
      simp only [hr, hp]; exact rr_sub _ _ _
    have a := (((o1 1).sub om).sub (op.smul (γn + γr))).mul (og r dr)
    have b := ((op.mul op).mul (ir.mul ir)).smul 4
    refine (a.add b).congr (dr.mono fun i hi => ?_)
    have : r i + 1 ≠ 0 := by linarith
    simp only [dPh]; rw [hmm]; field_simp; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have a := ((oh.mul oep).add (oL.smul 2)).add (oZ2.smul 2)
    refine a.congr (.of_forall fun i => ?_)
    simp only [hp, he, hZ]; ring
  · have a := P1.add (oh.mul P2)
    refine a.congr (.of_forall fun i => ?_)
    simp only [eF1, eF2, hU, hW, hr, hp]; ring
  · exact P3.congr (.of_forall fun i => by simp only [hr, hp])
  · have a := (orR.mul ((or'.add oR).sub (o1 2))).add (opQ.mul (op.add oQ))
    refine a.of_le 1 (.of_forall fun i => ?_)
    have : |mn (r i) (p i) - mn (R i) (Q i)| ≤
        |((r i - 1) ^ 2 + p i ^ 2) - ((R i - 1) ^ 2 + Q i ^ 2)| := by
      have := abs_min_sub_min_le_max 1 ((r i - 1) ^ 2 + p i ^ 2) 1 ((R i - 1) ^ 2 + Q i ^ 2)
      simpa [mn] using this
    simp only [hr, hp] at this ⊢
    refine this.trans_eq ?_
    rw [one_mul]; congr 1; ring
  · have oG : O 1 fun i => a1 (x i) - a2 (x i) * h i * p i - 1 :=
      (oa1.sub ((oa2'.mul oh).mul op)).congr (.of_forall fun i => by ring)
    have a := oG.mul ((w (d := 0) (by norm_num) oG).add (o1 2))
    refine a.congr (.of_forall fun i => ?_)
    simp only [hx, hp, GG]; ring

end orders

/-- The perturbed Lyapunov function `𝓥 = 𝓗 + ε Q g(R)`. -/
noncomputable def VV (ε R Q : ℝ) : ℝ := HH R Q + ε * Ph R Q

attribute [local irreducible] Om rr pp a1 a2 xx ZZ ee F1 F2 GG bb HH Ph dPh mn VV in
set_option maxHeartbeats 1600000 in
/-- `lem:apx-lyap`(ii), for every refresh factor `1 - γ' h` with a rate `γ'` that may change with `h`, where `0 ≤ γ' ≤ γᵣ` and `γᵣ - γ' ≤ K h`. -/
theorem lyapunov_decrease {γn γr K : ℝ} (hγ : 0 < γn) (hr : 0 ≤ γr) (hK : 0 ≤ K) (R5 : ℝ) :
    let ε := min (γn / 8) (γn / (4 * (γn + γr) ^ 2))
    ∃ h5, 0 < h5 ∧ ∃ C5, 0 ≤ C5 ∧ ∀ h γ' R Q : ℝ, 0 < h → h ≤ h5 → 0 ≤ γ' → γ' ≤ γr → γr - γ' ≤ K * h → 0 < R - Q ^ 2 → R ≤ R5 →
      VV ε (F1 h (2 * γn * h) R Q) (F2 h (2 * γn * h) (1 - γ' * h) R Q) - VV ε R Q ≤ -(1 / 20) ∨
      VV ε (F1 h (2 * γn * h) R Q) (F2 h (2 * γn * h) (1 - γ' * h) R Q) - VV ε R Q ≤
        -(ε * h / 12) * min 1 ((R - 1) ^ 2 + Q ^ 2) + C5 * h ^ 2 := by
  intro ε
  have hγ' : 0 < γn + γr := by linarith
  have ε0 : 0 < ε := by positivity
  have ε1 : ε ≤ γn / 8 := min_le_left _ _
  have ε2 : ε * (4 * (γn + γr) ^ 2) ≤ γn := by
    have := mul_le_mul_of_nonneg_right (min_le_right (γn / 8) (γn / (4 * (γn + γr) ^ 2)))
      (by positivity : 0 ≤ 4 * (γn + γr) ^ 2)
    rwa [div_mul_cancel₀ _ (by positivity)] at this
  obtain ⟨l, hl⟩ : ∃ l : Filter (ℝ × ℝ × ℝ), l = comap Prod.fst (𝓝[>] 0) ⊓
    𝓟 {x | 0 < x.2.1 - x.2.2 ^ 2 ∧ x.2.1 ≤ R5} := ⟨_, rfl⟩
  have hS : ∀ᶠ x : ℝ × ℝ × ℝ in l, 0 < x.2.1 - x.2.2 ^ 2 ∧ x.2.1 ≤ R5 := by
    rw [hl]; exact mem_inf_of_right (mem_principal_self _)
  have hT : Tendsto (Prod.fst : ℝ × ℝ × ℝ → ℝ) l (𝓝[>] 0) := by
    rw [hl]; exact tendsto_comap.mono_left inf_le_left
  have hT0 := hT.mono_right nhdsWithin_le_nhds
  have G : Regime l (fun x => x.1) (fun _ => 1) :=
    ⟨hT0, hT.eventually self_mem_nhdsWithin, .of_forall fun _ => le_rfl,
      (hT0.eventually (gt_mem_nhds one_pos)).mono fun x hx => by rw [one_mul]; exact hx.le⟩
  obtain ⟨o1, o2, o3, o4, o5⟩ := expansions (γr := γr) (R5 := R5) hγ G (hS.mono fun x h => h.1)
    (hS.mono fun x h => h.2)
  have oh : Om l (fun x => x.1) (fun _ => 1) 0 1 (fun x : ℝ × ℝ × ℝ => x.1) :=
    (Regime.pow 1).congr (.of_forall fun i => by ring)
  have oT := ((G.weaken (d := 1) o1 (by norm_num)).add (oh.smul (2 * γn))).add
    (((G.weaken (d := 1) o2 (by norm_num)).add (oh.mul o3)).smul ε)
  obtain ⟨c1, p1, b1⟩ := o1.bound G
  obtain ⟨c2, p2, b2⟩ := o2.bound G
  obtain ⟨c4, p4, b4⟩ := o4.bound G
  obtain ⟨c5, p5, b5⟩ := o5.bound G
  have key : ∀ᶠ x in l, _ := b1.and (b2.and (b4.and (b5.and
    ((G.eventually_le oT (by norm_num) (by norm_num : (0 : ℝ) < 1 / 10)).and
      ((G.eventually_le o5 (by norm_num) (by norm_num : (0 : ℝ) < 1 / 3)).and
        (G.eventually_le (oh.smul γr) (by norm_num) (by norm_num : (0 : ℝ) < 1)))))))
  rw [hl, eventually_inf_principal, eventually_comap] at key
  obtain ⟨u, hu, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).mp key
  have hu : 0 < u := hu
  obtain ⟨B, hB⟩ : ∃ B, B = |R5| + 2 := ⟨_, rfl⟩
  have B0 : 0 ≤ B := by rw [hB]; positivity
  refine ⟨min (u / 2) (min 1 (1 / (20 * (ε * (K * B) + 1)))), by positivity,
    c1 + ε * c2 + ε / 12 * c4 + 2 * γn * c5 + 16 * γn ^ 2 + ε * (K * B), by positivity, fun h γ' R Q h0 hh hr' hrr hd hm hR => ?_⟩
  have R50 : 0 ≤ R5 := by linarith [sq_nonneg Q]
  rw [abs_of_nonneg R50] at hB
  have h1 : h ≤ u / 2 := hh.trans (min_le_left _ _)
  have h11 : h ≤ 1 := hh.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h12 : ε * (K * B) * h ≤ 1 / 20 := by
    have a := hh.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at a
    linarith
  obtain ⟨g1, g2, g4, g5, gT, gG, gρ⟩ := hsub ⟨h0, by linarith⟩ (h, R, Q) rfl ⟨hm, hR⟩
  simp only [one_pow, one_mul, pow_one] at g1 g2 g4 g5 gT gG gρ
  have s0 : 0 ≤ 2 * γn * h := by positivity
  have r0' : 0 ≤ γ' * h := by positivity
  have hρ : (1 - γ' * h) ^ 2 ≤ 1 := by
    have a := (abs_le.mp gρ).2
    have b := mul_le_mul_of_nonneg_right hrr h0.le
    exact pow_le_one₀ (by linarith only [a, b]) (by linarith only [r0'])
  have id := lyapunov_identity h0 s0 hm hρ
  have r0 := rr_pos (h := h) hm
  have b0 : 0 ≤ bb h (2 * γn * h) R Q := by unfold bb GG; positivity
  have z0 := ZZ_pos h0 s0 hm
  have m0 : 0 < rr h R Q - ee h (2 * γn * h) R Q ^ 2 := by
    have e := m1_eq h0 s0 hm
    have : 0 < (R - Q ^ 2) * (1 + bb h (2 * γn * h) R Q) := by positivity
    rw [← e] at this
    exact pos_of_mul_pos_left this (by positivity)
  have q0 : 0 ≤ log (1 + (1 - (1 - γ' * h) ^ 2) * (ee h (2 * γn * h) R Q + h / 2) ^ 2 /
      (rr h R Q - ee h (2 * γn * h) R Q ^ 2)) := by
    refine log_nonneg (le_add_of_nonneg_right ?_)
    have := sub_nonneg.mpr hρ
    positivity
  have lb := le_log_one_add_of_nonneg b0
  -- The two factors change `Φ` by at most `K B h²`.
  have dP : ε * (Ph (F1 h (2 * γn * h) R Q) (F2 h (2 * γn * h) (1 - γ' * h) R Q) -
      Ph (F1 h (2 * γn * h) R Q) (F2 h (2 * γn * h) (1 - γr * h) R Q)) ≤ ε * (K * B) * h ^ 2 := by
    have F0 : 0 < F1 h (2 * γn * h) R Q := by
      have : F1 h (2 * γn * h) R Q = (rr h R Q - ee h (2 * γn * h) R Q ^ 2) + (ee h (2 * γn * h) R Q + h / 2) ^ 2 := by
        simp only [F1]; ring
      rw [this]; positivity
    have g0 : |(F1 h (2 * γn * h) R Q - 1) / (F1 h (2 * γn * h) R Q + 1)| ≤ 1 := by
      rw [abs_div, abs_of_pos (by linarith : 0 < F1 h (2 * γn * h) R Q + 1), div_le_one (by linarith), abs_le]
      constructor <;> linarith
    have e0 : |ee h (2 * γn * h) R Q + h / 2| ≤ B := by
      have r1 : rr h R Q ≤ (R5 + 1) ^ 2 := by
        have q1 : h * (2 * Q) ≤ h * (Q ^ 2 + 1) := mul_le_mul_of_nonneg_left (by linarith only [sq_nonneg (Q - 1)]) h0.le
        have q2 : h * (Q ^ 2 + 1) ≤ 1 * (Q ^ 2 + 1) := mul_le_mul_of_nonneg_right h11 (by positivity)
        have q3 : h ^ 2 ≤ 1 := pow_le_one₀ h0.le h11
        simp only [rr]
        linarith only [q1, q2, q3, hm, hR, R50, sq_nonneg R5]
      have e1 : |ee h (2 * γn * h) R Q| ≤ R5 + 1 := abs_le_of_sq_le_sq (by linarith) (by linarith)
      rw [abs_le] at e1 ⊢
      rw [hB]; constructor <;> linarith [e1.1, e1.2]
    have eq : Ph (F1 h (2 * γn * h) R Q) (F2 h (2 * γn * h) (1 - γ' * h) R Q) - Ph (F1 h (2 * γn * h) R Q) (F2 h (2 * γn * h) (1 - γr * h) R Q) =
        (γr - γ') * h * ((ee h (2 * γn * h) R Q + h / 2) * ((F1 h (2 * γn * h) R Q - 1) / (F1 h (2 * γn * h) R Q + 1))) := by
      simp only [Ph, F2]; ring
    have b1 : (ee h (2 * γn * h) R Q + h / 2) * ((F1 h (2 * γn * h) R Q - 1) / (F1 h (2 * γn * h) R Q + 1)) ≤ B := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      calc _ ≤ B * 1 := mul_le_mul e0 g0 (abs_nonneg _) B0
        _ = B := mul_one B
    have d0 : 0 ≤ (γr - γ') * h := mul_nonneg (by linarith) h0.le
    have b2 : (γr - γ') * h * B ≤ K * h * h * B := by gcongr
    rw [eq]
    calc _ ≤ ε * ((γr - γ') * h * B) := by gcongr
      _ ≤ ε * (K * h * h * B) := by gcongr
      _ = _ := by ring
  have h2 : ε * (K * B) * h ^ 2 ≤ 1 / 20 := by
    have : ε * (K * B) * h ^ 2 ≤ ε * (K * B) * h := by
      rw [pow_two]; exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left h0.le h11) (by positivity)
    linarith
  have eV : VV ε (F1 h (2 * γn * h) R Q) (F2 h (2 * γn * h) (1 - γ' * h) R Q) - VV ε R Q =
      (HH (F1 h (2 * γn * h) R Q) (F2 h (2 * γn * h) (1 - γ' * h) R Q) - HH R Q) +
      ε * (Ph (F1 h (2 * γn * h) R Q) (F2 h (2 * γn * h) (1 - γr * h) R Q) - Ph R Q) +
      ε * (Ph (F1 h (2 * γn * h) R Q) (F2 h (2 * γn * h) (1 - γ' * h) R Q) -
        Ph (F1 h (2 * γn * h) R Q) (F2 h (2 * γn * h) (1 - γr * h) R Q)) := by
    simp only [VV]; ring
  rw [eV, id]
  generalize ε * (Ph (F1 h (2 * γn * h) R Q) (F2 h (2 * γn * h) (1 - γ' * h) R Q) -
    Ph (F1 h (2 * γn * h) R Q) (F2 h (2 * γn * h) (1 - γr * h) R Q)) = dd at dP ⊢
  obtain ⟨β, hβ⟩ : ∃ β, β = bb h (2 * γn * h) R Q := ⟨_, rfl⟩
  rw [← hβ] at b0 lb ⊢
  rcases le_or_gt (1 / 4) β with hc | hc
  · left
    have : 2 / 9 ≤ 2 * β / (β + 2) := by rw [le_div_iff₀ (by linarith)]; linarith
    have := (abs_le.mp gT).2
    linarith
  · right
    have diss := lyapunov_dissipation (R := rr h R Q) (Q := pp h Q) (γ := γn + γr) (γd := γn)
      (by rw [rr_sub]; exact hm) ε0 ε1 ε2
    rw [rr_sub] at diss
    obtain ⟨w, hw⟩ : ∃ w, w = pp h Q ^ 2 / (R - Q ^ 2) := ⟨_, rfl⟩
    have w0 : 0 ≤ w := by rw [hw]; positivity
    obtain ⟨g, hg⟩ : ∃ g, g = GG h (2 * γn * h) R Q := ⟨_, rfl⟩
    rw [← hg] at g5 gG
    have gl := (abs_le.mp gG).1
    have gu := (abs_le.mp gG).2
    have eβ : β = 2 * γn * h * g + 2 * γn * h * g * w := by
      have : rr h R Q = (R - Q ^ 2) + pp h Q ^ 2 := by linarith [rr_sub h R Q]
      rw [hβ, bb, ← hg, hw, this]; field_simp
    have q1 : β - β ^ 2 / 2 ≤ 2 * β / (β + 2) := by
      rw [le_div_iff₀ (by linarith only [b0])]; linarith only [mul_nonneg b0 (sq_nonneg β)]
    obtain ⟨a, ha⟩ : ∃ a, a = 2 * γn * h * g := ⟨_, rfl⟩
    have a0 : 0 ≤ a := by rw [ha]; have : 0 ≤ g := by linarith
                          positivity
    have eβ' : β = a + a * w := by rw [eβ, ha]
    have aw0 : 0 ≤ a * w := by positivity
    have q2 : a + 3 / 4 * (a * w) - a ^ 2 ≤ β - β ^ 2 / 2 := by
      have : a * w ≤ 1 / 4 := by linarith
      rw [eβ']; linarith only [sq_nonneg (a - a * w), mul_le_mul_of_nonneg_left this aw0]
    have q3 : γn * h * w ≤ 3 / 4 * (a * w) := by
      rw [ha]
      have := mul_nonneg (mul_nonneg (mul_nonneg hγ.le h0.le) w0) (by linarith only [gl] : 0 ≤ g - 2 / 3)
      linarith only [this]
    have q4 : 2 * γn * h - 2 * γn * c5 * h ^ 2 ≤ a := by
      have := (abs_le.mp g5).1
      rw [ha]; linarith only [mul_le_mul_of_nonneg_left (by linarith only [this] : 1 - c5 * h ≤ g)
        (by positivity : 0 ≤ 2 * γn * h)]
    have q5 : a ^ 2 ≤ 16 * γn ^ 2 * h ^ 2 := by
      have : a ≤ 4 * γn * h := by
        rw [ha]; linarith only [mul_nonneg (mul_pos hγ h0).le (by linarith only [gu] : 0 ≤ 2 - g)]
      have := pow_le_pow_left₀ a0 this 2
      linarith only [this]
    have dm : ε / 12 * mn (rr h R Q) (pp h Q) ≤ γn * w - ε * dPh (γn + γr) (rr h R Q) (pp h Q) := by
      have hmm := rr_sub h R Q
      simp only [mn, dPh]; rw [hmm, hw]; exact diss
    have dm' := mul_le_mul_of_nonneg_left dm h0.le
    have q6 := mul_le_mul_of_nonneg_left (abs_le.mp g2).2 ε0.le
    have q7 := mul_le_mul_of_nonneg_left (abs_le.mp g4).1 (by positivity : 0 ≤ ε / 12 * h)
    have q8 := (abs_le.mp g1).2
    have em : min 1 ((R - 1) ^ 2 + Q ^ 2) = mn R Q := by rw [mn]
    rw [em]
    suffices H : h * (pp h Q + ee h (2 * γn * h) R Q) + 2 * log (ZZ h (2 * γn * h) R Q) - log (1 + β) -
        log (1 + (1 - (1 - γ' * h) ^ 2) * (ee h (2 * γn * h) R Q + h / 2) ^ 2 / (rr h R Q - ee h (2 * γn * h) R Q ^ 2)) +
        ε * (Ph (F1 h (2 * γn * h) R Q) (F2 h (2 * γn * h) (1 - γr * h) R Q) - Ph R Q) ≤
        -(ε * h / 12) * mn R Q + (c1 + ε * c2 + ε / 12 * c4 + 2 * γn * c5 + 16 * γn ^ 2) * h ^ 2 by linarith
    generalize mn R Q = X1 at *
    generalize mn (rr h R Q) (pp h Q) = X2 at *
    generalize dPh (γn + γr) (rr h R Q) (pp h Q) = X3 at *
    linarith only [q8, lb, q1, q2, q3, q4, q5, q0, q6, dm', q7]

end RTS.LyapunovStep
