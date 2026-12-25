import RTS.Concentration.UniformStep.UniformQuadraticForm

/-!
# The local quadratic form with a weight that grows along a trajectory (`ass:C`, constants that do not depend on the step)

`qp p θ a b = p a² + b² + θ a b` with `p` between `1/2` and `1`. After a full refresh `b` is replaced by a small number, and
`qp (1/2) θ a 0 ≤ qp (1/2 + θ²/4) θ a b`.
-/

open MeasureTheory Real

namespace RTS.StepUQuad

open LyapunovStep LocalContraction DstarNear DstarQuad

noncomputable def qp (p θ a b : ℝ) : ℝ := p * a ^ 2 + b ^ 2 + θ * (a * b)

theorem qp_eq (p θ a b : ℝ) : qp p θ a b = qf θ a b + (p - 1 / 2) * a ^ 2 := by unfold qp qf; ring

theorem qp_ge {p θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 2) (p0 : 1 / 2 ≤ p) (a b : ℝ) : (a ^ 2 + b ^ 2) / 4 ≤ qp p θ a b := by
  rw [qp_eq]
  have := mul_nonneg (sub_nonneg.mpr p0) (sq_nonneg a)
  linarith [qf_ge h0 h1 a b]

theorem qp_le {p θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 2) (p1 : p ≤ 1) (a b : ℝ) : qp p θ a b ≤ 2 * (a ^ 2 + b ^ 2) := by
  have k1 := mul_le_mul_of_nonneg_right p1 (sq_nonneg a)
  have k2 : θ * (a * b) ≤ (a ^ 2 + b ^ 2) / 4 := by
    nlinarith [mul_nonneg h0 (sq_nonneg (a - b)), mul_nonneg (sub_nonneg.mpr h1) (add_nonneg (sq_nonneg a) (sq_nonneg b))]
  unfold qp; linarith [sq_nonneg a, sq_nonneg b]

theorem qp_nonneg {p θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 2) (p0 : 1 / 2 ≤ p) (a b : ℝ) : 0 ≤ qp p θ a b :=
  le_trans (by positivity) (qp_ge h0 h1 p0 a b)

/-- The full refresh does not raise the form if the weight falls from `1/2 + θ²/4` to `1/2`. -/
theorem qp_refresh (θ a b : ℝ) : qp (1 / 2) θ a 0 ≤ qp (1 / 2 + θ ^ 2 / 4) θ a b := by
  unfold qp; nlinarith [sq_nonneg (b + θ * a / 2)]

set_option maxHeartbeats 1000000 in
/-- A fixed point `(Rs h, 0)` for every refresh factor. For every small weight `θ` of the cross term the form `qf θ` decreases by
`θ/4 · h (u² + Q²)`, and `u² = (R - Rs)²` grows by at most `30 h (u² + Q²)`. -/
theorem local_map {γn Γ θ : ℝ} (hγ : 0 < γn) (hΓ : 0 ≤ Γ) (θ0 : 0 < θ) (θ1 : θ ≤ 1 / 2) (θ2 : θ * (2 + (γn + Γ) ^ 2 / 2) ≤ γn) :
    ∃ (r h₁ C : ℝ) (Rs : ℝ → ℝ), 0 < r ∧ r ≤ 1 ∧ 0 < h₁ ∧
    h₁ ≤ 1 ∧ 0 ≤ C ∧ C * h₁ ≤ r ∧ ∀ h, 0 < h → h ≤ h₁ → |Rs h - 1| ≤ C * h ∧ F1 h (2 * γn * h) (Rs h) 0 = Rs h ∧
      (∀ ρ, F2 h (2 * γn * h) ρ (Rs h) 0 = 0) ∧ ∀ g R Q : ℝ, 0 ≤ g → g ≤ Γ → |R - 1| ≤ r → |Q| ≤ r →
        qf θ (F1 h (2 * γn * h) R Q - Rs h) (F2 h (2 * γn * h) (1 - g * h) R Q) ≤
          qf θ (R - Rs h) Q - h * (θ / 4) * ((R - Rs h) ^ 2 + Q ^ 2) ∧
        (F1 h (2 * γn * h) R Q - Rs h) ^ 2 ≤ (R - Rs h) ^ 2 + 30 * h * ((R - Rs h) ^ 2 + Q ^ 2) := by
  obtain ⟨t0, t0p, t01, C, C0, key⟩ := KK_bounds hγ
  obtain ⟨_, _, h6, h60, _, _, C₁, C10, H⟩ := local_contraction hγ le_rfl
  obtain ⟨B, hB⟩ : ∃ B, B = C + (1 + Γ) * (1 + γn + C) := ⟨_, rfl⟩
  have B0 : 0 < B := by rw [hB]; positivity
  obtain ⟨M, hM⟩ : ∃ M, M = 8 * B + 8 * (γn + Γ + 4) ^ 2 := ⟨_, rfl⟩
  have M0 : 0 < M := by rw [hM]; positivity
  obtain ⟨r, r0, r1, r2, r3⟩ : ∃ r, 0 < r ∧ r ≤ t0 ∧ B * r ≤ 1 ∧ M * r ≤ θ / 4 := by
    refine ⟨min t0 (min (1 / B) (θ / (4 * M))), by positivity, min_le_left _ _, ?_, ?_⟩
    · calc B * _ ≤ B * (1 / B) := by gcongr; exact (min_le_right _ _).trans (min_le_left _ _)
        _ = 1 := by field_simp
    · calc M * _ ≤ M * (θ / (4 * M)) := by
            gcongr; exact (min_le_right _ _).trans (min_le_right _ _)
        _ = θ / 4 := by field_simp
  obtain ⟨h₁, hh⟩ : ∃ h₁, h₁ = min h6 (min r (r / (C₁ + 1))) := ⟨_, rfl⟩
  have p0 : 0 < h₁ := by rw [hh]; positivity
  have p1 : h₁ ≤ h6 := by rw [hh]; exact min_le_left _ _
  have p2 : h₁ ≤ r := by rw [hh]; exact (min_le_right _ _).trans (min_le_left _ _)
  have p3 : C₁ * h₁ ≤ r := by
    have : h₁ ≤ r / (C₁ + 1) := by rw [hh]; exact (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this; nlinarith
  have r1' : r ≤ 1 := r1.trans t01
  have ex : ∀ h, ∃ Rs, 0 < h → h ≤ h₁ → |Rs - 1| ≤ C₁ * h ∧ F1 h (2 * γn * h) Rs 0 = Rs ∧
      F2 h (2 * γn * h) (1 - 0 * h) Rs 0 = 0 := fun h => by
    by_cases hh : 0 < h ∧ h ≤ h₁
    · obtain ⟨Rs, hR⟩ := (H h hh.1 (hh.2.trans p1)).1
      exact ⟨Rs, fun _ _ => hR⟩
    · exact ⟨0, fun a b => absurd ⟨a, b⟩ hh⟩
  choose Rs hRs using ex
  refine ⟨r, h₁, C₁, Rs, r0, r1', p0, p2.trans r1', C10, p3, fun h h0 hh' => ?_⟩
  obtain ⟨a1, a2, a3⟩ := hRs h h0 hh'
  have a4 : ∀ ρ, F2 h (2 * γn * h) ρ (Rs h) 0 = 0 := fun ρ => by
    simp only [F2] at a3 ⊢
    rw [zero_mul, sub_zero, one_mul] at a3
    rw [a3, mul_zero]
  refine ⟨a1, a2, a4, fun g R Q g0 g1 hR hQ => ?_⟩
  have hhr : h ≤ r := hh'.trans p2
  have hRr : |Rs h - 1| ≤ r := a1.trans ((mul_le_mul_of_nonneg_left hh' C10).trans p3)
  have K := (key r h R Q (Rs h) 0 r0 r1 h0 hhr hR hQ hRr (by simpa using r0.le)).2
  have f1 : F1 h (2 * γn * h) R Q - Rs h = F1 h (2 * γn * h) R Q - F1 h (2 * γn * h) (Rs h) 0 := by rw [a2]
  have f2 : F2 h (2 * γn * h) (1 - g * h) R Q =
      F2 h (2 * γn * h) (1 - g * h) R Q - F2 h (2 * γn * h) (1 - g * h) (Rs h) 0 := by rw [a4, sub_zero]
  rw [sub_zero] at K
  obtain ⟨u, hu⟩ : ∃ u, u = R - Rs h := ⟨_, rfl⟩
  obtain ⟨η, hη⟩ : ∃ η, η = KK γn h R Q - KK γn h (Rs h) 0 - (u + γn * Q) := ⟨_, rfl⟩
  rw [← hu, ← hη] at K
  obtain ⟨s, hs⟩ : ∃ s, s = |u| + |Q| := ⟨_, rfl⟩
  rw [← hs] at K
  have s0 : 0 ≤ s := by rw [hs]; positivity
  have us : |u| ≤ s := by linarith [abs_nonneg Q]
  have vs : |Q| ≤ s := by linarith [abs_nonneg u]
  have dK : |u + γn * Q + η| ≤ (1 + γn + C) * s := by
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) K).trans ?_)
    rw [abs_mul, abs_of_pos hγ]
    have h1 := mul_le_mul_of_nonneg_left vs hγ.le
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left r1' C0) s0
    linarith
  have b1 : |-(h * (u + γn * Q + η))| ≤ B * r * (|u| + |Q|) := by
    rw [abs_neg, abs_mul, abs_of_pos h0, ← hs]
    have h1 := mul_le_mul hhr dK (abs_nonneg _) r0.le
    have h2 : 0 ≤ (C + Γ * (1 + γn + C)) * r * s := by positivity
    rw [hB]; linarith
  have b2 : |-η + g * (h * (u + γn * Q + η))| ≤ B * r * (|u| + |Q|) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_mul, abs_mul, abs_of_pos h0, abs_of_nonneg g0, ← hs]
    have h1 := mul_le_mul g1 (mul_le_mul hhr dK (abs_nonneg _) r0.le) (by positivity) hΓ
    have h2 : 0 ≤ (1 + γn + C) * r * s := by positivity
    rw [hB]; linarith
  have E := qf_step (γ := γn + g) (G := γn + Γ) hγ (by linarith) (by linarith) θ0.le θ1 θ2 h0.le
    (by positivity : 0 ≤ B * r) r2 b1 b2
  have e1 : F1 h (2 * γn * h) R Q - F1 h (2 * γn * h) (Rs h) 0 = u + h * (2 * Q + -(h * (u + γn * Q + η))) := by
    rw [F1_eq, F1_eq, hη, hu]; ring
  have e2 : F2 h (2 * γn * h) (1 - g * h) R Q - F2 h (2 * γn * h) (1 - g * h) (Rs h) 0 =
      Q + h * (-u - (γn + g) * Q + (-η + g * (h * (u + γn * Q + η)))) := by
    rw [F2_eq, F2_eq, hη, hu]; ring
  rw [f1, f2, e1, e2, ← hu]
  have n0 : 0 ≤ u ^ 2 + Q ^ 2 := by positivity
  constructor
  · refine E.trans ?_
    have small : 8 * (B * r) + 8 * (γn + Γ + 4) ^ 2 * h ≤ θ / 4 := by
      have := mul_le_mul_of_nonneg_left hhr (by positivity : 0 ≤ 8 * (γn + Γ + 4) ^ 2)
      rw [hM] at r3; linarith
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left small h0.le) n0
    linarith
  · obtain ⟨η₁, hη1⟩ : ∃ η₁, η₁ = -(h * (u + γn * Q + η)) := ⟨_, rfl⟩
    rw [← hη1] at b1 ⊢
    have h1 : h ≤ 1 := hhr.trans r1'
    have b3 : |η₁| ≤ |u| + |Q| := b1.trans (mul_le_of_le_one_left (by positivity) r2)
    have s2 : (|u| + |Q|) ^ 2 ≤ 2 * (u ^ 2 + Q ^ 2) := by
      rw [← sq_abs u, ← sq_abs Q]; nlinarith [sq_nonneg (|u| - |Q|)]
    have u0 := abs_nonneg u
    have v0 := abs_nonneg Q
    have c1 : |2 * Q + η₁| ≤ 3 * (|u| + |Q|) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_two]; linarith
    have c2 : u * (2 * Q + η₁) ≤ 3 * (|u| + |Q|) ^ 2 := by
      calc u * (2 * Q + η₁) ≤ |u| * |2 * Q + η₁| := by rw [← abs_mul]; exact le_abs_self _
        _ ≤ (|u| + |Q|) * (3 * (|u| + |Q|)) := mul_le_mul (by linarith) c1 (abs_nonneg _) (by positivity)
        _ = _ := by ring
    have c3 : (2 * Q + η₁) ^ 2 ≤ 9 * (|u| + |Q|) ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) c1 2
      rw [sq_abs, mul_pow] at this; linarith
    have c4 := mul_le_mul_of_nonneg_left (c2.trans (mul_le_mul_of_nonneg_left s2 (by norm_num : (0 : ℝ) ≤ 3))) h0.le
    have c5 := mul_le_mul_of_nonneg_left (c3.trans (mul_le_mul_of_nonneg_left s2 (by norm_num : (0 : ℝ) ≤ 9))) (sq_nonneg h)
    have c6 : h ^ 2 * (u ^ 2 + Q ^ 2) ≤ h * (u ^ 2 + Q ^ 2) := by gcongr; nlinarith
    have e3 : (u + h * (2 * Q + η₁)) ^ 2 = u ^ 2 + 2 * (h * (u * (2 * Q + η₁))) + h ^ 2 * (2 * Q + η₁) ^ 2 := by ring
    rw [e3]; linarith

/-- Moments of the quadratic form of two variables that are near `x` and `y`. -/
theorem near_qp {θ : ℝ} (θ0 : 0 ≤ θ) (θ1 : θ ≤ 1 / 2) (K K' : ℕ → ℝ) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Type)
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (f g : Ω → ℝ) (p x y ε : ℝ), 1 / 2 ≤ p → p ≤ 1 →
      0 ≤ ε → |x| ≤ 1 → |y| ≤ 1 →
      Near P ε K f x → Near P ε K' g y →
        ∫ ω, qp p θ (f ω) (g ω) ^ (k + 1) ∂P ≤ qp p θ x y ^ (k + 1) + C * (ε * qp p θ x y ^ k + ε ^ (k + 1)) := by
  obtain ⟨C, C0, H⟩ := pow_expand k
  obtain ⟨L, hL⟩ : ∃ L, L = 5 * (|K 0| + |K' 0|) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = 2 * (|K 1| + |K' 1|) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = 4 ^ (k + 1) * (|K (k + 1)| + |K' (k + 1)|) := ⟨_, rfl⟩
  have L0 : 0 ≤ L := by rw [hL]; positivity
  have S0 : 0 ≤ S := by rw [hS]; positivity
  have T0 : 0 ≤ T := by rw [hT]; positivity
  refine ⟨(k + 1) * L + C * S + C * T, by positivity, fun Ω _ P _ f g p x y ε p0 p1 ε0 hx hy hf hg => ?_⟩
  obtain ⟨A, hA⟩ : ∃ A, A = qp p θ x y := ⟨_, rfl⟩
  have A0 : 0 ≤ A := by rw [hA]; exact qp_nonneg θ0 θ1 p0 x y
  rw [← hA]
  obtain ⟨B, hB⟩ : ∃ B : Ω → ℝ, B = fun ω => (2 * p * x + θ * y) * (f ω - x) + (2 * y + θ * x) * (g ω - y) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : Ω → ℝ, D = fun ω => qp p θ (f ω - x) (g ω - y) := ⟨_, rfl⟩
  have D0 : ∀ ω, 0 ≤ D ω := fun ω => by rw [hD]; exact qp_nonneg θ0 θ1 p0 _ _
  have e : ∀ ω, qp p θ (f ω) (g ω) = A + B ω + D ω := fun ω => by rw [hA, hB, hD]; simp only [qp]; ring
  have cs : ∀ ω, B ω ^ 2 ≤ 4 * (A * D ω) := fun ω => by
    have h1 : 4 * (A * D ω) - B ω ^ 2 = (4 * p - θ ^ 2) * (x * (g ω - y) - y * (f ω - x)) ^ 2 := by
      rw [hA, hB, hD]; simp only [qp]; ring
    have h2 : 0 ≤ (4 * p - θ ^ 2) * (x * (g ω - y) - y * (f ω - x)) ^ 2 :=
      mul_nonneg (by nlinarith) (sq_nonneg _)
    linarith
  have mf := hf.meas
  have mg := hg.meas
  have mD : Measurable D := by rw [hD]; unfold qp; fun_prop
  have mB : Measurable B := by rw [hB]; fun_prop
  obtain ⟨b₁, hb1⟩ := bdd_pow (a := x) hf.bdd 1
  obtain ⟨b₂, hb2⟩ := bdd_pow (a := y) hg.bdd 1
  simp only [pow_one] at hb1 hb2
  have bD : ∃ b, ∀ ω, |D ω| ≤ b := by
    refine ⟨2 * (b₁ ^ 2 + b₂ ^ 2), fun ω => ?_⟩
    rw [abs_of_nonneg (D0 ω)]
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (hb1 ω) 2
    have h2 := pow_le_pow_left₀ (abs_nonneg _) (hb2 ω) 2
    rw [sq_abs] at h1 h2
    rw [hD]; exact (qp_le θ0 θ1 p1 _ _).trans (by linarith)
  have pw : ∀ {φ : Ω → ℝ}, (∃ b, ∀ ω, |φ ω| ≤ b) → ∀ j, ∃ b, ∀ ω, |φ ω ^ j| ≤ b := fun {φ} h j => by
    obtain ⟨b, hb⟩ := h
    exact ⟨b ^ j, fun ω => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hb ω) j⟩
  have i1 : Integrable (fun ω => f ω - x) P := hf.integrable.sub (integrable_const _)
  have i2 : Integrable (fun ω => g ω - y) P := hg.integrable.sub (integrable_const _)
  have i1' : Integrable (fun ω => (2 * p * x + θ * y) * (f ω - x)) P := i1.const_mul _
  have i2' : Integrable (fun ω => (2 * y + θ * x) * (g ω - y)) P := i2.const_mul _
  have iB : Integrable B P := by rw [hB]; exact i1'.add i2'
  have iD : Integrable D P := integrable_bdd mD bD
  have iDk : Integrable (fun ω => D ω ^ (k + 1)) P := integrable_bdd (mD.pow_const _) (pw bD _)
  have j1 : Integrable (fun ω => (k + 1) * (A ^ k * B ω)) P := (iB.const_mul _).const_mul _
  have j2 : Integrable (fun ω => D ω * A ^ k + D ω ^ (k + 1)) P := (iD.mul_const _).add iDk
  have j3 : Integrable (fun ω => C * (D ω * A ^ k + D ω ^ (k + 1))) P := j2.const_mul _
  have j4 : Integrable (fun ω => A ^ (k + 1) + (k + 1) * (A ^ k * B ω)) P := (integrable_const _).add j1
  have mB' : ∫ ω, B ω ∂P ≤ L * ε := by
    have hB' : ∫ ω, B ω ∂P = (2 * p * x + θ * y) * (∫ ω, f ω ∂P - x) + (2 * y + θ * x) * (∫ ω, g ω ∂P - y) := by
      rw [hB, integral_add i1' i2', integral_const_mul, integral_const_mul, integral_sub hf.integrable (integrable_const _),
        integral_sub hg.integrable (integrable_const _)]; simp
    have c1 : |2 * p * x + θ * y| ≤ 5 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul (2 * p) x, abs_mul θ y, abs_of_nonneg (by linarith : 0 ≤ 2 * p), abs_of_nonneg θ0]
      nlinarith [abs_nonneg y, abs_nonneg x]
    have c2 : |2 * y + θ * x| ≤ 5 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg θ0, abs_two]; nlinarith [abs_nonneg x]
    have d1 : |∫ ω, f ω ∂P - x| ≤ |K 0| * ε := hf.mean.trans (mul_le_mul_of_nonneg_right (le_abs_self _) ε0)
    have d2 : |∫ ω, g ω ∂P - y| ≤ |K' 0| * ε := hg.mean.trans (mul_le_mul_of_nonneg_right (le_abs_self _) ε0)
    have u1 := mul_le_mul c1 d1 (abs_nonneg _) (by norm_num)
    have u2 := mul_le_mul c2 d2 (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at u1 u2
    rw [hB', hL]
    linarith [le_abs_self ((2 * p * x + θ * y) * (∫ ω, f ω ∂P - x)), le_abs_self ((2 * y + θ * x) * (∫ ω, g ω ∂P - y))]
  have mD' : ∫ ω, D ω ∂P ≤ S * ε := by
    have q1 := hf.integrable_pow 2
    have q2 := hg.integrable_pow 2
    calc ∫ ω, D ω ∂P ≤ ∫ ω, 2 * ((f ω - x) ^ 2 + (g ω - y) ^ 2) ∂P :=
          integral_mono iD ((q1.add q2).const_mul _) fun ω => by rw [hD]; exact qp_le θ0 θ1 p1 _ _
      _ = 2 * (∫ ω, (f ω - x) ^ 2 ∂P + ∫ ω, (g ω - y) ^ 2 ∂P) := by rw [integral_const_mul, integral_add q1 q2]
      _ ≤ 2 * (|K 1| * ε + |K' 1| * ε) := by
          gcongr
          · exact hf.sq_le.trans (mul_le_mul_of_nonneg_right (le_abs_self _) ε0)
          · exact hg.sq_le.trans (mul_le_mul_of_nonneg_right (le_abs_self _) ε0)
      _ = _ := by rw [hS]; ring
  have mDk : ∫ ω, D ω ^ (k + 1) ∂P ≤ T * ε ^ (k + 1) := by
    have q1 := hf.integrable_pow (2 * (k + 1))
    have q2 := hg.integrable_pow (2 * (k + 1))
    have εk : 0 ≤ ε ^ (k + 1) := by positivity
    calc ∫ ω, D ω ^ (k + 1) ∂P ≤ ∫ ω, 4 ^ (k + 1) * ((f ω - x) ^ (2 * (k + 1)) + (g ω - y) ^ (2 * (k + 1))) ∂P := by
          refine integral_mono iDk ((q1.add q2).const_mul _) fun ω => ?_
          have h1 : D ω ≤ 2 * ((f ω - x) ^ 2 + (g ω - y) ^ 2) := by rw [hD]; exact qp_le θ0 θ1 p1 _ _
          have p1 : 0 ≤ (f ω - x) ^ 2 := sq_nonneg _
          have p2 : 0 ≤ (g ω - y) ^ 2 := sq_nonneg _
          simp only [pow_mul]
          refine (pow_le_pow_left₀ (D0 ω) h1 (k + 1)).trans ?_
          generalize (f ω - x) ^ 2 = a at *
          generalize (g ω - y) ^ 2 = b at *
          rcases le_total a b with h | h
          · calc (2 * (a + b)) ^ (k + 1) ≤ (4 * b) ^ (k + 1) := pow_le_pow_left₀ (by positivity) (by linarith) _
              _ = 4 ^ (k + 1) * b ^ (k + 1) := mul_pow _ _ _
              _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (by positivity)
          · calc (2 * (a + b)) ^ (k + 1) ≤ (4 * a) ^ (k + 1) := pow_le_pow_left₀ (by positivity) (by linarith) _
              _ = 4 ^ (k + 1) * a ^ (k + 1) := mul_pow _ _ _
              _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)
      _ = 4 ^ (k + 1) * (∫ ω, (f ω - x) ^ (2 * (k + 1)) ∂P + ∫ ω, (g ω - y) ^ (2 * (k + 1)) ∂P) := by
          rw [integral_const_mul, integral_add q1 q2]
      _ ≤ 4 ^ (k + 1) * (|K (k + 1)| * ε ^ (k + 1) + |K' (k + 1)| * ε ^ (k + 1)) := by
          gcongr
          · exact (hf.mom _ (by omega)).trans (mul_le_mul_of_nonneg_right (le_abs_self _) εk)
          · exact (hg.mom _ (by omega)).trans (mul_le_mul_of_nonneg_right (le_abs_self _) εk)
      _ = _ := by rw [hT]; ring
  have Ak : 0 ≤ A ^ k := by positivity
  calc ∫ ω, qp p θ (f ω) (g ω) ^ (k + 1) ∂P ≤
        ∫ ω, (A ^ (k + 1) + (k + 1) * (A ^ k * B ω) + C * (D ω * A ^ k + D ω ^ (k + 1))) ∂P := by
        refine integral_mono (integrable_bdd ?_ ?_) (j4.add j3) fun ω => ?_
        · unfold qp; fun_prop
        · refine pw ?_ _
          obtain ⟨c₁, hc1⟩ := hf.bdd
          obtain ⟨c₂, hc2⟩ := hg.bdd
          refine ⟨2 * (c₁ ^ 2 + c₂ ^ 2), fun ω => ?_⟩
          rw [abs_of_nonneg (qp_nonneg θ0 θ1 p0 _ _)]
          have h1 := pow_le_pow_left₀ (abs_nonneg _) (hc1 ω) 2
          have h2 := pow_le_pow_left₀ (abs_nonneg _) (hc2 ω) 2
          rw [sq_abs] at h1 h2
          exact (qp_le θ0 θ1 p1 _ _).trans (by linarith)
        · simp only [e]; exact H A (B ω) (D ω) A0 (D0 ω) (cs ω)
    _ = A ^ (k + 1) + (k + 1) * (A ^ k * ∫ ω, B ω ∂P) + C * ((∫ ω, D ω ∂P) * A ^ k + ∫ ω, D ω ^ (k + 1) ∂P) := by
        rw [integral_add j4 j3, integral_add (integrable_const _) j1, integral_const_mul, integral_const_mul, integral_const_mul,
          integral_add (iD.mul_const _) iDk, integral_mul_const]; simp
    _ ≤ A ^ (k + 1) + (k + 1) * (A ^ k * (L * ε)) + C * (S * ε * A ^ k + T * ε ^ (k + 1)) := by gcongr
    _ ≤ _ := by
        have εk : 0 ≤ ε ^ (k + 1) := by positivity
        have h1 : 0 ≤ ((k + 1) * L + C * S) * ε ^ (k + 1) := by positivity
        have h2 : 0 ≤ C * T * (ε * A ^ k) := by positivity
        linarith

end RTS.StepUQuad
