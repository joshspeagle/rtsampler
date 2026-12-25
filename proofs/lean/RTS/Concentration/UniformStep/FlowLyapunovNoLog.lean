import RTS.Concentration.LimitMap.CircularOrbitContraction
import RTS.Concentration.UniformStep.KickCoefficients

/-!
# A Lyapunov function for the limit flow without a logarithm (`lem:unif-core`, used for `thm:uniform`)

The limit map is a step of size `h` along `R' = 2Q`, `Q' = 1 - (R - Q²) - γ Q` up to `O(h²)`. The function
`Vb = -(R - Q²) e^{-R} + e Q (R - 1) e^{-2R}` decreases along the flow at a rate bounded below by `γₙ e^{-R} Q² + (e/2)
e^{-2R} (R - 1)²`, uniformly over `γ ∈ [γₙ, γₙ + Γ]`. -/

open Real Set Filter Topology

namespace RTS.DstarFlow

open LyapunovStep LocalContraction

/-! ### The limit map and the flow -/

theorem KK_flow {γn M : ℝ} (hγ : 0 < γn) (hM : 0 ≤ M) : ∃ C h₁ : ℝ, 0 ≤ C ∧ 0 < h₁ ∧ h₁ ≤ 1 ∧ ∀ h R Q : ℝ, 0 < h → h ≤ h₁ →
    Q ^ 2 ≤ R → R ≤ M ^ 2 → |KK γn h R Q - (R - Q ^ 2 + γn * Q)| ≤ C * h := by
  obtain ⟨A, hA⟩ : ∃ A, A = M ^ 2 + M + 1 + 2 * γn := ⟨_, rfl⟩
  obtain ⟨B₁, hB1⟩ : ∃ B, B = M ^ 2 * A + 2 * γn * A * (M + 1) + γn / 2 := ⟨_, rfl⟩
  obtain ⟨B₂, hB2⟩ : ∃ B, B = 2 * A + 2 * (M + 1) := ⟨_, rfl⟩
  have A1 : 1 ≤ A := by rw [hA]; nlinarith [sq_nonneg M]
  have B10 : 0 ≤ B₁ := by rw [hB1]; positivity
  have B20 : 2 ≤ B₂ := by rw [hB2]; linarith
  refine ⟨2 * (B₁ + (M ^ 2 + γn * M) * B₂), 1 / (2 * B₂), by positivity, by positivity, ?_, fun h R Q h0 hh hQ hR => ?_⟩
  · rw [div_le_one (by positivity)]; linarith
  have hB : h * (2 * B₂) ≤ 1 := by rwa [le_div_iff₀ (by positivity)] at hh
  have h1 : h ≤ 1 := by nlinarith
  have qa := abs_le_of_sq_le_sq (hQ.trans hR) hM
  have qb := abs_le.mp qa
  have R0 : 0 ≤ R := (sq_nonneg Q).trans hQ
  have r0 : 0 ≤ rr h R Q := by nlinarith [rr_sub h R Q, sq_nonneg (pp h Q)]
  have r1 : rr h R Q ≤ M ^ 2 + M + 1 := by
    have : h * Q ≤ 1 * M := mul_le_mul h1 qb.2 |> fun f => by
      rcases le_total 0 Q with q | q
      · exact f q zero_le_one
      · nlinarith
    unfold rr; nlinarith
  obtain ⟨x, hx⟩ : ∃ x, x = xx h (2 * γn * h) R Q := ⟨_, rfl⟩
  have x0 : 0 < x := by rw [hx]; unfold xx; positivity
  have xA : x ≤ A * h := by
    rw [hx, hA]; unfold xx
    have : h ^ 2 * rr h R Q ≤ h * (M ^ 2 + M + 1) := mul_le_mul (by nlinarith) r1 r0 h0.le
    linarith
  have x1 : x ≤ 1 := xA.trans (by nlinarith)
  obtain ⟨b1, b2, b3⟩ := series_bounds x0 x1
  rw [one_mul, abs_of_pos (mul_pos x0 x0)] at b1
  rw [one_mul, abs_of_pos x0] at b2 b3
  have pa : |pp h Q| ≤ M + 1 := by rw [pp, abs_le]; constructor <;> linarith
  have m0 : 0 ≤ R - Q ^ 2 := by linarith
  have m1 : R - Q ^ 2 ≤ M ^ 2 := by linarith [sq_nonneg Q]
  have t1 : |NN γn h R Q - (R - Q ^ 2 + γn * Q)| ≤ B₁ * h := by
    rw [NN, ← hx, show (R - Q ^ 2) * a1 x + 2 * γn * a2 x * pp h Q - (R - Q ^ 2 + γn * Q) =
      (R - Q ^ 2) * (a1 x - 1) + 2 * γn * ((a2 x - 1 / 2) * pp h Q) + γn * (h / 2) by rw [pp]; ring]
    refine (abs_add_three _ _ _).trans ?_
    have u1 : |(R - Q ^ 2) * (a1 x - 1)| ≤ M ^ 2 * (A * h) := by
      rw [abs_mul, abs_of_nonneg m0]; exact mul_le_mul m1 (b2.trans xA) (abs_nonneg _) (by positivity)
    have u2 : |2 * γn * ((a2 x - 1 / 2) * pp h Q)| ≤ 2 * γn * (A * h * (M + 1)) := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * γn), abs_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (b3.trans xA) pa (abs_nonneg _) (by positivity)) (by positivity)
    rw [abs_of_pos (by positivity : 0 < γn * (h / 2)), hB1]; linarith
  have t2 : |ZZ h (2 * γn * h) R Q - 1| ≤ B₂ * h := by
    rw [ZZ, ← hx, show cosh √x - h * pp h Q * a1 x - 1 = (cosh √x - 1 - x / 2) + x / 2 + -(h * (pp h Q * a1 x)) by ring]
    refine (abs_add_three _ _ _).trans ?_
    have a1' : |a1 x| ≤ 2 := by have := abs_le.mp b2; rw [abs_le]; constructor <;> linarith
    have u1 : |-(h * (pp h Q * a1 x))| ≤ h * ((M + 1) * 2) := by
      rw [abs_neg, abs_mul, abs_of_pos h0, abs_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul pa a1' (abs_nonneg _) (by positivity)) h0.le
    rw [abs_of_pos (half_pos x0), hB2]
    have : x * x ≤ x := by nlinarith
    linarith
  have z1 : 1 / 2 ≤ ZZ h (2 * γn * h) R Q := by have := (abs_le.mp t2).1; nlinarith
  have z0 : 0 < ZZ h (2 * γn * h) R Q := by linarith
  have n0 : |R - Q ^ 2 + γn * Q| ≤ M ^ 2 + γn * M := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg m0, abs_mul, abs_of_pos hγ]
    have := mul_le_mul_of_nonneg_left qa hγ.le; linarith
  rw [KK, show NN γn h R Q / ZZ h (2 * γn * h) R Q - (R - Q ^ 2 + γn * Q) =
    ((NN γn h R Q - (R - Q ^ 2 + γn * Q)) + -((R - Q ^ 2 + γn * Q) * (ZZ h (2 * γn * h) R Q - 1))) / ZZ h (2 * γn * h) R Q by
      field_simp; ring, abs_div, abs_of_pos z0, div_le_iff₀ z0]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg, abs_mul]
  have t3 := mul_le_mul n0 t2 (abs_nonneg _) (by positivity)
  have t4 : 0 ≤ (B₁ + (M ^ 2 + γn * M) * B₂) * h := by positivity
  nlinarith

/-- One step of size `h` along the flow, up to `O(h²)`, uniformly over refresh rates in `[0, Γ]`. -/
theorem F_flow {γn Γ M : ℝ} (hγ : 0 < γn) (hΓ : 0 ≤ Γ) (hM : 0 ≤ M) : ∃ C h₁ : ℝ, 0 ≤ C ∧ 0 < h₁ ∧ h₁ ≤ 1 ∧
    ∀ h g R Q : ℝ, 0 < h → h ≤ h₁ → 0 ≤ g → g ≤ Γ → Q ^ 2 ≤ R → R ≤ M ^ 2 →
      |F1 h (2 * γn * h) R Q - R - h * (2 * Q)| ≤ C * h ^ 2 ∧
      |F2 h (2 * γn * h) (1 - g * h) R Q - Q - h * (1 - (R - Q ^ 2) - (γn + g) * Q)| ≤ C * h ^ 2 := by
  obtain ⟨C, h₁, C0, h10, h11, H⟩ := KK_flow hγ hM
  obtain ⟨B, hB⟩ : ∃ B, B = 1 + (M ^ 2 + γn * M) + C := ⟨_, rfl⟩
  have B0 : 0 ≤ B := by rw [hB]; positivity
  refine ⟨B + C + Γ * B, h₁, by positivity, h10, h11, fun h g R Q h0 hh g0 g1 hQ hR => ?_⟩
  have h1 := hh.trans h11
  have k := H h R Q h0 hh hQ hR
  have qa := abs_le_of_sq_le_sq (hQ.trans hR) hM
  have m0 : 0 ≤ R - Q ^ 2 := by linarith
  have m1 : R - Q ^ 2 ≤ M ^ 2 := by linarith [sq_nonneg Q]
  have n0 : |R - Q ^ 2 + γn * Q| ≤ M ^ 2 + γn * M := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg m0, abs_mul, abs_of_pos hγ]
    have := mul_le_mul_of_nonneg_left qa hγ.le; linarith
  have hk : |1 - KK γn h R Q| ≤ B := by
    rw [show 1 - KK γn h R Q = 1 + -(R - Q ^ 2 + γn * Q) + -(KK γn h R Q - (R - Q ^ 2 + γn * Q)) by ring]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_one, abs_neg, abs_neg, hB]
    have : C * h ≤ C := mul_le_of_le_one_right C0 h1
    linarith
  have h2 : 0 ≤ h ^ 2 := sq_nonneg h
  constructor
  · rw [F1_eq, show R + 2 * h * Q + h ^ 2 * (1 - KK γn h R Q) - R - h * (2 * Q) = h ^ 2 * (1 - KK γn h R Q) by ring,
      abs_mul, abs_of_nonneg h2]
    have := mul_le_mul_of_nonneg_left hk h2
    have : 0 ≤ (C + Γ * B) * h ^ 2 := by positivity
    linarith
  · rw [F2_eq, show (1 - g * h) * (Q + h * (1 - KK γn h R Q)) - Q - h * (1 - (R - Q ^ 2) - (γn + g) * Q) =
      -(h * (KK γn h R Q - (R - Q ^ 2 + γn * Q))) + -(g * h ^ 2 * (1 - KK γn h R Q)) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_neg, abs_mul, abs_of_pos h0, abs_mul, abs_of_nonneg (by positivity : 0 ≤ g * h ^ 2)]
    have u1 := mul_le_mul_of_nonneg_left k h0.le
    have u2 : g * h ^ 2 * |1 - KK γn h R Q| ≤ Γ * h ^ 2 * B := by gcongr
    have : 0 ≤ B * h ^ 2 := by positivity
    nlinarith

/-! ### Second-order expansion with the derivative -/

theorem expand_fderiv {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) (A : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ a ∈ Icc (-A) A ×ˢ Icc (-A) A, ‖fderiv ℝ f a‖ ≤ C ∧ ∀ b ∈ Icc (-A) A ×ˢ Icc (-A) A,
      |f b - f a - fderiv ℝ f a (b - a)| ≤ C * ‖b - a‖ ^ 2 := by
  obtain ⟨K, hK⟩ : ∃ K : Set (ℝ × ℝ), K = Icc (-A) A ×ˢ Icc (-A) A := ⟨_, rfl⟩
  have cK : IsCompact K := by rw [hK]; exact isCompact_Icc.prod isCompact_Icc
  have vK : Convex ℝ K := by rw [hK]; exact (convex_Icc _ _).prod (convex_Icc _ _)
  rw [← hK]
  have h1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  obtain ⟨L, hL⟩ := h1.contDiffOn.exists_lipschitzOnWith one_ne_zero vK cK
  obtain ⟨B, hB⟩ := cK.exists_bound_of_continuousOn h1.continuous.continuousOn
  refine ⟨max (L : ℝ) B, le_max_of_le_left L.2, fun a ha => ⟨(hB a ha).trans (le_max_right _ _), fun b hb => ?_⟩⟩
  have hs : segment ℝ a b ⊆ K := vK.segment_subset ha hb
  have key := (convex_segment (𝕜 := ℝ) a b).norm_image_sub_le_of_norm_hasFDerivWithin_le' (f := f) (f' := fderiv ℝ f)
    (φ := fderiv ℝ f a) (C := L * ‖b - a‖) (x := a) (y := b) (fun x hx => ?_) (fun x hx => ?_) (left_mem_segment ℝ a b)
    (right_mem_segment ℝ a b)
  · rw [Real.norm_eq_abs] at key
    refine key.trans ?_
    rw [mul_assoc, ← sq]
    gcongr
    exact le_max_left _ _
  · exact ((hf.differentiable (by norm_num)) x).hasFDerivAt.hasFDerivWithinAt
  · have h2 := hL.dist_le_mul x (hs hx) a ha
    rw [dist_eq_norm, dist_eq_norm] at h2
    refine h2.trans ?_
    gcongr
    have := segment_subset_closedBall_left a b hx
    rwa [Metric.mem_closedBall, dist_eq_norm, dist_eq_norm, ← norm_neg (a - b), neg_sub] at this

/-! ### The function -/

noncomputable def Vb (e : ℝ) (z : ℝ × ℝ) : ℝ :=
  -((z.1 - z.2 ^ 2) * exp (-z.1)) + e * (z.2 * (z.1 - 1) * exp (-(2 * z.1)))
/-- `Vb` cut off at large `R`. -/
noncomputable def Vc (e M₂ : ℝ) (z : ℝ × ℝ) : ℝ := smoothTransition (M₂ - z.1) * Vb e z
/-- A lower bound of the rate of decrease. -/
noncomputable def Db (γn e : ℝ) (z : ℝ × ℝ) : ℝ := γn * exp (-z.1) * z.2 ^ 2 + e / 2 * exp (-(2 * z.1)) * (z.1 - 1) ^ 2

theorem contDiff_Vb (e : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (Vb e) := by unfold Vb; fun_prop

theorem contDiff_Vc (e M₂ : ℝ) : ContDiff ℝ 2 (Vc e M₂) := by
  have h1 : ContDiff ℝ 2 fun z : ℝ × ℝ => smoothTransition (M₂ - z.1) :=
    smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ 2 fun z : ℝ × ℝ => M₂ - z.1)
  exact h1.mul (contDiff_Vb e)

theorem Vc_eq {e M₂ : ℝ} {z : ℝ × ℝ} (h : z.1 ≤ M₂ - 1) : Vc e M₂ z = Vb e z := by
  rw [Vc, smoothTransition.one_of_one_le (by linarith), one_mul]

theorem Vc_zero {e M₂ : ℝ} {z : ℝ × ℝ} (h : M₂ ≤ z.1) : Vc e M₂ z = 0 := by
  rw [Vc, smoothTransition.zero_of_nonpos (by linarith), zero_mul]

theorem deriv_line {f : ℝ × ℝ → ℝ} {R Q : ℝ} (hf : DifferentiableAt ℝ f (R, Q)) (x y : ℝ) :
    HasDerivAt (fun t : ℝ => f (R + t * x, Q + t * y)) (fderiv ℝ f (R, Q) (x, y)) 0 := by
  have c1 : HasDerivAt (fun t : ℝ => R + t * x) x 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const x).const_add R
  have c2 : HasDerivAt (fun t : ℝ => Q + t * y) y 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const y).const_add Q
  have hd : HasFDerivAt f (fderiv ℝ f (R, Q)) ((fun t : ℝ => (R + t * x, Q + t * y)) 0) := by
    simpa using hf.hasFDerivAt
  exact hd.comp_hasDerivAt 0 (c1.prodMk c2)

theorem fderiv_Vb (e R Q x y : ℝ) : fderiv ℝ (Vb e) (R, Q) (x, y) =
    -((x - 2 * Q * y) * exp (-R)) + (R - Q ^ 2) * x * exp (-R) +
      e * ((y * (R - 1) + Q * x - 2 * x * (Q * (R - 1))) * exp (-(2 * R))) := by
  have c1 : HasDerivAt (fun t : ℝ => R + t * x) x 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const x).const_add R
  have c2 : HasDerivAt (fun t : ℝ => Q + t * y) y 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const y).const_add Q
  have h1 := deriv_line (((contDiff_Vb e (n := 1)).differentiable (by norm_num)) (R, Q)) x y
  have h2 : HasDerivAt (fun t : ℝ => Vb e (R + t * x, Q + t * y)) (-((x - 2 * Q * y) * exp (-R)) + (R - Q ^ 2) * x * exp (-R) +
      e * ((y * (R - 1) + Q * x - 2 * x * (Q * (R - 1))) * exp (-(2 * R)))) 0 := by
    have e1 : HasDerivAt (fun t : ℝ => exp (-(R + t * x))) (exp (-(R + 0 * x)) * -x) 0 := c1.fun_neg.exp
    have e2 : HasDerivAt (fun t : ℝ => exp (-(2 * (R + t * x)))) (exp (-(2 * (R + 0 * x))) * -(2 * x)) 0 :=
      (c1.const_mul 2).fun_neg.exp
    have h3 := (((c1.fun_sub (c2.fun_pow 2)).fun_mul e1).fun_neg).fun_add
      (((c2.fun_mul (c1.sub_const 1)).fun_mul e2).const_mul e)
    refine HasDerivAt.congr_deriv (f := fun t : ℝ => Vb e (R + t * x, Q + t * y)) h3 ?_
    simp only [zero_mul, add_zero, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
  exact h1.unique h2

/-- The coefficient of the cross term. -/
noncomputable def ep (γn Γ : ℝ) : ℝ := γn / (5 + (γn + Γ) ^ 2 / 2)

theorem ep_pos {γn Γ : ℝ} (hγ : 0 < γn) : 0 < ep γn Γ := by unfold ep; positivity

theorem flow_decrease {γn Γ g R Q : ℝ} (hγ : 0 < γn) (g0 : 0 ≤ g) (g1 : g ≤ Γ) (hR : 0 ≤ R) :
    fderiv ℝ (Vb (ep γn Γ)) (R, Q) (2 * Q, 1 - (R - Q ^ 2) - (γn + g) * Q) ≤ -Db γn (ep γn Γ) (R, Q) := by
  have e0 := ep_pos (Γ := Γ) hγ
  have he : ep γn Γ * (5 + (γn + Γ) ^ 2 / 2) = γn := by unfold ep; field_simp
  rw [fderiv_Vb, Db]
  generalize ep γn Γ = e at *
  obtain ⟨γ, hg⟩ : ∃ γ, γ = γn + g := ⟨_, rfl⟩
  rw [← hg]
  have hγ1 : γn ≤ γ := by linarith
  have he' : e * (5 + γ ^ 2 / 2) ≤ γn := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ e0.le) he.le
    have : γ ^ 2 ≤ (γn + Γ) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    linarith
  have x0 := exp_pos (-(2 * R))
  have x1 : exp (-(2 * R)) ≤ exp (-R) := exp_le_exp.mpr (by linarith)
  simp only
  generalize exp (-(2 * R)) = E₂ at *
  generalize exp (-R) = E₁ at *
  have k1 : 0 ≤ e * E₂ * ((R - 1 + γ * Q) ^ 2 / 2 + 3 * R * Q ^ 2) := by positivity
  have k2 : 0 ≤ (2 * γ - γn) * Q ^ 2 * (E₁ - E₂) :=
    mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (by linarith)
  have k3 : 0 ≤ (2 * γ - γn - e * (5 + γ ^ 2 / 2)) * Q ^ 2 * E₂ :=
    mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) x0.le
  nlinarith

end RTS.DstarFlow
