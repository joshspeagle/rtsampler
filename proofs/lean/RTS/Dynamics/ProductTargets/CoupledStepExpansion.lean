import RTS.Dynamics.ProductTargets.CoupledAgainstLeapfrog

/-!
# One step of the coupled system against the leapfrog step (paper: `thm:product`)

`energy_one`: the energy error of a coordinate over one step is `η³ ths` plus `(η³/4)(q s₁ v² - ε s₁ v g)`, up to
`η⁴ (|q| + |ε|) w³`. `corr_one`: a function `U` of controlled growth changes by `-η q v ∂ᵥU + η ε g ∂ᵥU` against its value at
the leapfrog step, up to `η² (|q| + |ε|) w^(p+2)`.
-/

open Real Finset

namespace RTS.StepExpand

open ScoreMoments LeapMap LeapFun StepFun Corrector KickStep Coarse

variable {L s s1 s2 s3 : ℝ → ℝ} {M : ℝ}

theorem s_taylor (P : Pot L s s1 s2 s3 M) (y x : ℝ) : |s (y + x) - s y - s1 y * x| ≤ M * x ^ 2 := by
  have M0 := P.M0
  have b := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.uIcc y (y + x)) (C := M * |x|)
    (f := fun u => s u - s1 y * u) (f' := fun u => s1 u - s1 y)
    (fun u _ => by
      have := (P.d1 u).fun_sub ((hasDerivAt_id' u).const_mul (s1 y))
      rw [mul_one] at this
      exact this.hasDerivWithinAt)
    (fun u hu => by
      refine (P.lip1 u y).trans ?_
      have := Set.abs_sub_left_of_mem_uIcc hu
      rw [add_sub_cancel_left] at this
      exact mul_le_mul_of_nonneg_left this M0.le) (convex_uIcc _ _) Set.left_mem_uIcc Set.right_mem_uIcc
  rw [add_sub_cancel_left, norm_eq_abs, norm_eq_abs] at b
  have q : s (y + x) - s1 y * (y + x) - (s y - s1 y * y) = s (y + x) - s y - s1 y * x := by ring
  rw [q] at b
  refine b.trans_eq ?_
  rw [mul_assoc, ← sq, sq_abs]

/-- The leading part of the departure from the leapfrog kick. -/
theorem dv_lead (P : Pot L s s1 s2 s3 M) {η : Eta} {q ε : ℝ} (h : 1 / 2 ≤ 1 + η.1 * q / 2) (z : Z) :
    |dv s η.1 q ε z - η.1 * (-(q * z.2) + ε * s (mid η.1 z))| ≤
      3 * M * η.1 ^ 2 * (|q| * (1 + |q| + |ε|)) * w s z := by
  have M1 := P.M1
  have e0 := η.2.1
  have e1 := η.2.2
  have w1 := one_le_w s z
  have g := abs_smid P e0 e1 z
  have v : |z.2| ≤ w s z := by unfold w; linarith [abs_nonneg (s z.1)]
  obtain ⟨G, hG⟩ : ∃ G, G = s (mid η.1 z) := ⟨_, rfl⟩
  rw [dv, ← hG]
  rw [← hG] at g
  have pos : 0 < 1 + η.1 * q / 2 := by linarith
  have e : η.1 / (1 + η.1 * q / 2) * (-(q * (z.2 + η.1 / 2 * G)) + ε * G) - η.1 * (-(q * z.2) + ε * G) =
      η.1 ^ 2 * (-(q / 2) / (1 + η.1 * q / 2) * (-(q * (z.2 + η.1 / 2 * G)) + ε * G) - q / 2 * G) := by
    have n1 : 2 + η.1 * q ≠ 0 := by linarith
    field_simp; ring
  rw [e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ η.1 ^ 2)]
  have n : |-(q * (z.2 + η.1 / 2 * G)) + ε * G| ≤ 2 * M * (|q| + |ε|) * w s z := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_mul, abs_mul]
    have b : |z.2 + η.1 / 2 * G| ≤ 2 * M * w s z := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ η.1 / 2)]
      calc _ ≤ w s z + 1 / 2 * (M * w s z) := by gcongr
        _ ≤ _ := by nlinarith
    calc _ ≤ |q| * (2 * M * w s z) + |ε| * (M * w s z) := by gcongr
      _ ≤ |q| * (2 * M * w s z) + |ε| * (2 * M * w s z) := by gcongr; linarith
      _ = _ := by ring
  have k : |-(q / 2) / (1 + η.1 * q / 2)| ≤ |q| := by
    rw [abs_div, abs_neg, abs_of_pos pos, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2), div_le_iff₀ pos]
    nlinarith [abs_nonneg q]
  have m : |-(q / 2) / (1 + η.1 * q / 2) * (-(q * (z.2 + η.1 / 2 * G)) + ε * G) - q / 2 * G| ≤
      3 * M * (|q| * (1 + |q| + |ε|)) * w s z := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul (q / 2), abs_div q, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    calc _ ≤ |q| * (2 * M * (|q| + |ε|) * w s z) + |q| / 2 * (M * w s z) := by gcongr
      _ ≤ _ := by
        have : 0 ≤ |q| * M * w s z := by positivity
        have : 0 ≤ |q| * M * w s z * (|q| + |ε|) := by positivity
        nlinarith
  calc _ ≤ η.1 ^ 2 * (3 * M * (|q| * (1 + |q| + |ε|)) * w s z) := by gcongr
    _ = _ := by ring

/-- The two coupling functions of the energy error. -/
noncomputable def F1 (s s1 : ℝ → ℝ) (η : ℝ) (z : Z) : ℝ := s1 (mid η z) * (z.2 * z.2)
noncomputable def F2 (s s1 : ℝ → ℝ) (η : ℝ) (z : Z) : ℝ := s1 (mid η z) * (z.2 * s (mid η z))

/-- **The energy error of one coordinate over one step.** -/
theorem energy_one (P : Pot L s s1 s2 s3 M) (B : ℝ) (B1 : 1 ≤ B) : ∃ C, 0 ≤ C ∧ ∀ (η : Eta) (q ε : ℝ) (z : Z),
    1 / 2 ≤ 1 + η.1 * q / 2 → |q| ≤ B → |ε| ≤ B →
    |L (S s η.1 z + dv s η.1 q ε z • ((η.1 / 2, 1) : Z)).1 - L z.1 +
      s (mid η.1 z) * (η.1 / 2 * (z.2 + (S s η.1 z + dv s η.1 q ε z • ((η.1 / 2, 1) : Z)).2)) -
      η.1 ^ 3 * ths s s1 s2 η.1 z - η.1 ^ 3 / 4 * (q * F1 s s1 η.1 z - ε * F2 s s1 η.1 z)| ≤
        C * (η.1 ^ 4 * (|q| + |ε|)) * w s z ^ 3 := by
  have M1 := P.M1
  refine ⟨8 * M ^ 3 * B + 2 * M ^ 4 * 4 + (M * (9 * M * B) + M ^ 3), by positivity, fun η q ε z hh hq hε => ?_⟩
  have e0 := η.2.1
  have e1 := η.2.2
  have w1 := one_le_w s z
  have g := abs_smid P e0 e1 z
  have v : |z.2| ≤ w s z := by unfold w; linarith [abs_nonneg (s z.1)]
  have hd := abs_dv P hh z (ε := ε)
  have hl := dv_lead P hh z (ε := ε)
  obtain ⟨d, hd'⟩ : ∃ d, d = dv s η.1 q ε z := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = mid η.1 z := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = |q| + |ε| := ⟨_, rfl⟩
  have N0 : 0 ≤ N := by rw [hN]; positivity
  have N2 : N ≤ 2 * B := by rw [hN]; linarith
  have qN : |q| ≤ N := by rw [hN]; linarith [abs_nonneg ε]
  have nV : |nv s η.1 z| ≤ 2 * M * w s z := by
    unfold nv
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg e0]
    calc _ ≤ w s z + 1 * (M * w s z) := by gcongr
      _ ≤ _ := by nlinarith
  obtain ⟨V, hV⟩ : ∃ V, V = nv s η.1 z := ⟨_, rfl⟩
  have hV2 : V = z.2 + η.1 * s y := by rw [hV, nv, hy]
  have en := energy_leap P η.1 z
  rw [← hd', ← hN] at hd
  rw [← hd'] at hl ⊢
  rw [← hV] at nV en
  rw [← hy] at g hl en ⊢
  have S1 : (S s η.1 z).1 = y + η.1 / 2 * V := by simp only [S, hy, hV]
  have S2 : (S s η.1 z).2 = V := by simp only [S, hV]
  have c1 : (S s η.1 z + d • ((η.1 / 2, 1) : Z)).1 = y + η.1 / 2 * V + η.1 / 2 * d := by
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, S1]; ring
  have c2 : (S s η.1 z + d • ((η.1 / 2, 1) : Z)).2 = V + d := by
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, S2]; ring
  rw [c1, c2]
  rw [S1] at en
  have t1 := P.descent (y + η.1 / 2 * V) (η.1 / 2 * d)
  have t2 := s_taylor P y (η.1 / 2 * V)
  have bs1 := P.b1 y
  have F1e : F1 s s1 η.1 z = s1 y * (z.2 * z.2) := by rw [F1, hy]
  have F2e : F2 s s1 η.1 z = s1 y * (z.2 * s y) := by rw [F2, hy]
  rw [F1e, F2e]
  -- the exact decomposition
  have dec : L (y + η.1 / 2 * V + η.1 / 2 * d) - L z.1 + s y * (η.1 / 2 * (z.2 + (V + d))) -
      η.1 ^ 3 * ths s s1 s2 η.1 z - η.1 ^ 3 / 4 * (q * (s1 y * (z.2 * z.2)) - ε * (s1 y * (z.2 * s y))) =
      (L (y + η.1 / 2 * V + η.1 / 2 * d) - L (y + η.1 / 2 * V) + s (y + η.1 / 2 * V) * (η.1 / 2 * d)) -
      (s (y + η.1 / 2 * V) - s y - s1 y * (η.1 / 2 * V)) * (η.1 / 2 * d) -
      η.1 ^ 2 / 4 * s1 y * (z.2 * (d - η.1 * (-(q * z.2) + ε * s y)) + η.1 * s y * d) := by
    rw [← en, hV2]; ring
  rw [dec]
  have w0' : 0 ≤ w s z := by linarith
  have η2 : η.1 ^ 5 ≤ η.1 ^ 4 := pow_le_pow_of_le_one e0 e1 (by norm_num)
  have w23 : w s z ^ 2 ≤ w s z ^ 3 := pow_le_pow_right₀ w1 (by norm_num)
  have a1 : |L (y + η.1 / 2 * V + η.1 / 2 * d) - L (y + η.1 / 2 * V) + s (y + η.1 / 2 * V) * (η.1 / 2 * d)| ≤
      8 * M ^ 3 * B * (η.1 ^ 4 * N) * w s z ^ 3 := by
    refine t1.trans ?_
    calc _ = M / 4 * η.1 ^ 2 * |d| ^ 2 := by rw [sq_abs]; ring
      _ ≤ M / 4 * η.1 ^ 2 * (4 * M * η.1 * N * w s z) ^ 2 := by gcongr
      _ = 4 * M ^ 3 * (η.1 ^ 4 * N) * w s z ^ 2 * N := by ring
      _ ≤ 4 * M ^ 3 * (η.1 ^ 4 * N) * w s z ^ 3 * (2 * B) := by gcongr
      _ = _ := by ring
  have a2 : |(s (y + η.1 / 2 * V) - s y - s1 y * (η.1 / 2 * V)) * (η.1 / 2 * d)| ≤
      2 * M ^ 4 * 4 * (η.1 ^ 4 * N) * w s z ^ 3 := by
    rw [abs_mul, abs_mul (η.1 / 2), abs_of_nonneg (by positivity : 0 ≤ η.1 / 2)]
    calc _ ≤ M * (η.1 / 2 * V) ^ 2 * (η.1 / 2 * (4 * M * η.1 * N * w s z)) := by gcongr
      _ = M ^ 2 / 2 * η.1 ^ 4 * N * w s z * |V| ^ 2 := by rw [sq_abs]; ring
      _ ≤ M ^ 2 / 2 * η.1 ^ 4 * N * w s z * (2 * M * w s z) ^ 2 := by gcongr
      _ = 2 * M ^ 4 * 1 * (η.1 ^ 4 * N) * w s z ^ 3 := by ring
      _ ≤ _ := by gcongr; norm_num
  have a3 : |η.1 ^ 2 / 4 * s1 y * (z.2 * (d - η.1 * (-(q * z.2) + ε * s y)) + η.1 * s y * d)| ≤
      (M * (9 * M * B) + M ^ 3) * (η.1 ^ 4 * N) * w s z ^ 3 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ η.1 ^ 2 / 4)]
    have x1 : |z.2 * (d - η.1 * (-(q * z.2) + ε * s y))| ≤ 9 * M * B * (η.1 ^ 2 * N) * w s z ^ 2 := by
      rw [abs_mul]
      calc _ ≤ w s z * (3 * M * η.1 ^ 2 * (|q| * (1 + |q| + |ε|)) * w s z) := by gcongr
        _ ≤ w s z * (3 * M * η.1 ^ 2 * (N * (3 * B)) * w s z) := by gcongr; linarith
        _ = _ := by ring
    have x2 : |η.1 * s y * d| ≤ 4 * M ^ 2 * (η.1 ^ 2 * N) * w s z ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg e0]
      calc _ ≤ η.1 * (M * w s z) * (4 * M * η.1 * N * w s z) := by gcongr
        _ = _ := by ring
    calc _ ≤ η.1 ^ 2 / 4 * M * (9 * M * B * (η.1 ^ 2 * N) * w s z ^ 2 + 4 * M ^ 2 * (η.1 ^ 2 * N) * w s z ^ 2) := by
          gcongr; exact (abs_add_le _ _).trans (add_le_add x1 x2)
      _ = (M * (9 * M * B) / 4 + M ^ 3) * (η.1 ^ 4 * N) * w s z ^ 2 := by ring
      _ ≤ _ := by
          have : 0 ≤ M * (9 * M * B) := by positivity
          gcongr; linarith
  rw [← hN]
  calc _ ≤ 8 * M ^ 3 * B * (η.1 ^ 4 * N) * w s z ^ 3 + 2 * M ^ 4 * 4 * (η.1 ^ 4 * N) * w s z ^ 3 +
        (M * (9 * M * B) + M ^ 3) * (η.1 ^ 4 * N) * w s z ^ 3 :=
        (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add a1 a2)) a3)
    _ = _ := by ring

/-- **The change of a function of controlled growth over one step.** -/
theorem corr_one (P : Pot L s s1 s2 s3 M) (B : ℝ) (B1 : 1 ≤ B) (p : ℕ) (C : ℝ) : ∃ D h1, 0 ≤ D ∧ 0 < h1 ∧
    ∀ (η : Eta) (q ε : ℝ) (z : Z) (U : Z → ℝ), GB s p C U → η.1 ≤ h1 → 1 / 2 ≤ 1 + η.1 * q / 2 → |q| ≤ B → |ε| ≤ B →
    |U (S s η.1 z + dv s η.1 q ε z • ((η.1 / 2, 1) : Z)) - U (S s η.1 z) -
      (-(η.1 * q) * fderiv ℝ U z (0, z.2) + η.1 * ε * fderiv ℝ U z (0, s (mid η.1 z)))| ≤
        D * (η.1 ^ 2 * (|q| + |ε|)) * w s z ^ (p + 2) := by
  have M1 := P.M1
  obtain ⟨E, E1, hE⟩ := iter_unif P 1
  refine ⟨|C| * (E ^ p * (32 * M ^ 2 * B) + 8 * M ^ 2 + 4 * M + 9 * M * B), 1 / (8 * M * B * E), by positivity, by positivity,
    fun η q ε z U hU hη hh hq hε => ?_⟩
  have C0 := hU.nonneg
  rw [abs_of_nonneg C0]
  have e0 := η.2.1
  have e1 := η.2.2
  have w1 := one_le_w s z
  have w0' : 0 ≤ w s z := by linarith
  have hη' : 8 * M * B * E * η.1 ≤ 1 := by rwa [le_div_iff₀ (by positivity), mul_comm] at hη
  have hd := abs_dv P hh z (ε := ε)
  have hl := dv_lead P hh z (ε := ε)
  obtain ⟨d, hd'⟩ : ∃ d, d = dv s η.1 q ε z := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = |q| + |ε| := ⟨_, rfl⟩
  have N0 : 0 ≤ N := by rw [hN]; positivity
  have N2 : N ≤ 2 * B := by rw [hN]; linarith
  have qN : |q| ≤ N := by rw [hN]; linarith [abs_nonneg ε]
  rw [← hd', ← hN] at hd
  rw [← hd'] at hl ⊢
  obtain ⟨hL, hw⟩ := hE η.1 1 e0 e1 (by simpa using e1)
  rw [Function.iterate_one] at hw
  have wr : w s z ≤ E * w s (S s η.1 z) := by
    have := hw (PairLaw.Rv (S s η.1 z))
    rw [PairLaw.S_Rv, PairLaw.w_Rv, PairLaw.w_Rv] at this
    exact this
  obtain ⟨Y, hY⟩ : ∃ Y, Y = S s η.1 z := ⟨_, rfl⟩
  have hwz := hw z
  rw [← hY] at wr hwz ⊢
  have wY := (w0 s Y).le
  obtain ⟨e, he⟩ : ∃ e : Z, e = d • ((η.1 / 2, 1) : Z) := ⟨_, rfl⟩
  have ne : ‖e‖ ≤ |d| := by
    rw [he, norm_smul, norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (norm_dir η)
  have ne1 : ‖(Y + e) - Y‖ ≤ w s Y := by
    rw [add_sub_cancel_left]
    refine ne.trans (hd.trans ?_)
    calc _ ≤ 4 * M * η.1 * (2 * B) * (E * w s Y) := by gcongr
      _ = 8 * M * B * E * η.1 * w s Y := by ring
      _ ≤ 1 * w s Y := by gcongr
      _ = _ := one_mul _
  have T := hU.taylor P ne1
  rw [add_sub_cancel_left] at T
  have nYz : ‖Y - z‖ ≤ η.1 * (2 * M * w s z) := by
    rw [hY, S_eq, add_sub_cancel_left, norm_smul, norm_eq_abs, abs_of_nonneg e0]
    gcongr; exact norm_Q P e0 e1 z
  have nYz1 : ‖Y - z‖ ≤ w s z := nYz.trans (by
    have : 2 * M * η.1 ≤ 1 := by
      refine le_trans ?_ hη'
      have : 1 ≤ B * E := by nlinarith
      calc 2 * M * η.1 = 2 * M * η.1 * 1 := by ring
        _ ≤ 8 * M * η.1 * (B * E) := by gcongr; norm_num
        _ = _ := by ring
    calc _ = 2 * M * η.1 * w s z := by ring
      _ ≤ 1 * w s z := by gcongr
      _ = _ := one_mul _)
  have LL := hU.l1 z Y nYz1
  have B1' := hU.b1 z
  rw [← he]
  have e2 : e = (d * (η.1 / 2)) • ((1, 0) : Z) + d • ((0, 1) : Z) := by rw [he]; ext <;> simp
  have f1 : fderiv ℝ U z (0, z.2) = z.2 * fderiv ℝ U z (0, 1) := by
    have : ((0, z.2) : Z) = z.2 • (0, 1) := by simp
    rw [this, _root_.map_smul, smul_eq_mul]
  have f2 : fderiv ℝ U z (0, s (mid η.1 z)) = s (mid η.1 z) * fderiv ℝ U z (0, 1) := by
    have : ((0, s (mid η.1 z)) : Z) = s (mid η.1 z) • (0, 1) := by simp
    rw [this, _root_.map_smul, smul_eq_mul]
  have n01 : ‖((0, 1) : Z)‖ = 1 := by simp [Prod.norm_def]
  have n10 : ‖((1, 0) : Z)‖ = 1 := by simp [Prod.norm_def]
  have u1 : |fderiv ℝ U z (0, 1)| ≤ C * w s z ^ p := by
    refine ((fderiv ℝ U z).le_opNorm _).trans ?_
    rw [n01, mul_one]; exact B1'
  have u2 : |fderiv ℝ U z (1, 0)| ≤ C * w s z ^ p := by
    refine ((fderiv ℝ U z).le_opNorm _).trans ?_
    rw [n10, mul_one]; exact B1'
  have dec : U (Y + e) - U Y - (-(η.1 * q) * fderiv ℝ U z (0, z.2) + η.1 * ε * fderiv ℝ U z (0, s (mid η.1 z))) =
      (U (Y + e) - U Y - fderiv ℝ U Y e) + (fderiv ℝ U Y - fderiv ℝ U z) e +
      d * (η.1 / 2) * fderiv ℝ U z (1, 0) +
      (d - η.1 * (-(q * z.2) + ε * s (mid η.1 z))) * fderiv ℝ U z (0, 1) := by
    have : fderiv ℝ U z e = d * (η.1 / 2) * fderiv ℝ U z (1, 0) + d * fderiv ℝ U z (0, 1) := by
      rw [e2, _root_.map_add, _root_.map_smul, _root_.map_smul, smul_eq_mul, smul_eq_mul]
    rw [_root_.sub_apply, this, f1, f2]; ring
  rw [dec]
  have ww : w s z ^ (p + 1) ≤ w s z ^ (p + 2) := pow_le_pow_right₀ w1 (by omega)
  have X0 : 0 ≤ η.1 ^ 2 * N * w s z ^ (p + 2) := by positivity
  have a1 : |U (Y + e) - U Y - fderiv ℝ U Y e| ≤ C * (E ^ p * (32 * M ^ 2 * B)) * (η.1 ^ 2 * N * w s z ^ (p + 2)) := by
    refine T.trans ?_
    calc _ ≤ C * (E * w s z) ^ p * (4 * M * η.1 * N * w s z) ^ 2 := by gcongr; exact ne.trans hd
      _ = C * E ^ p * (16 * M ^ 2) * (η.1 ^ 2 * N * w s z ^ (p + 2)) * N := by ring
      _ ≤ C * E ^ p * (16 * M ^ 2) * (η.1 ^ 2 * N * w s z ^ (p + 2)) * (2 * B) := by gcongr
      _ = _ := by ring
  have a2 : |(fderiv ℝ U Y - fderiv ℝ U z) e| ≤ C * (8 * M ^ 2) * (η.1 ^ 2 * N * w s z ^ (p + 2)) := by
    refine ((fderiv ℝ U Y - fderiv ℝ U z).le_opNorm e).trans ?_
    calc _ ≤ C * w s z ^ p * (η.1 * (2 * M * w s z)) * (4 * M * η.1 * N * w s z) := by
          gcongr
          exacts [LL.trans (by gcongr), ne.trans hd]
      _ = _ := by ring
  have a3 : |d * (η.1 / 2) * fderiv ℝ U z (1, 0)| ≤ C * (4 * M) * (η.1 ^ 2 * N * w s z ^ (p + 2)) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ η.1 / 2)]
    calc _ ≤ 4 * M * η.1 * N * w s z * (η.1 / 1) * (C * w s z ^ p) := by gcongr; norm_num
      _ = C * (4 * M) * (η.1 ^ 2 * N * w s z ^ (p + 1)) := by ring
      _ ≤ _ := by gcongr
  have a4 : |(d - η.1 * (-(q * z.2) + ε * s (mid η.1 z))) * fderiv ℝ U z (0, 1)| ≤
      C * (9 * M * B) * (η.1 ^ 2 * N * w s z ^ (p + 2)) := by
    rw [abs_mul]
    calc _ ≤ 3 * M * η.1 ^ 2 * (N * (3 * B)) * w s z * (C * w s z ^ p) := by
          gcongr
          refine hl.trans ?_
          gcongr; linarith
      _ = C * (9 * M * B) * (η.1 ^ 2 * N * w s z ^ (p + 1)) := by ring
      _ ≤ _ := by gcongr
  rw [← hN]
  calc _ ≤ C * (E ^ p * (32 * M ^ 2 * B)) * (η.1 ^ 2 * N * w s z ^ (p + 2)) + C * (8 * M ^ 2) * (η.1 ^ 2 * N * w s z ^ (p + 2)) +
        C * (4 * M) * (η.1 ^ 2 * N * w s z ^ (p + 2)) + C * (9 * M * B) * (η.1 ^ 2 * N * w s z ^ (p + 2)) :=
        (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add a1 a2)) a3)) a4)
    _ = _ := by ring

end RTS.StepExpand
