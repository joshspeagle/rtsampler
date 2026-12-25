import RTS.LargeData.AllTimes.LongLangevinDefinitions
/-!
# The coefficients of the Lyapunov function (paper: `thm:long-langevin`)

* `Coef m M γ ε η`: five conditions on the coefficients `ε` and `η`. Each of them controls one mixed term of the drift. `exists_coef` shows that
  `ε = min(γ/10, m γ³/(75 M²))` and `η = ε m γ/(6 M)` satisfy them if the friction is at least `thr m M`.
* `form_le`: the sum of the five mixed terms is smaller than the damping.
* `phi`: the Lyapunov function of the vectors `X = (x - x')/√D`, `Z = u - v'/√D` and of the number `P = u·X` (`lyap_eq`).
* `lyap_ge`, `lyap_le`: the Lyapunov function is equivalent to the squared distance `gap`.
-/
open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.LngForm
open Sampler GelRay LngDefs

/-- A mixed term against two squares. -/
theorem young2 {k p q : ℝ} (p0 : 0 ≤ p) (q0 : 0 ≤ q) (h : k ^ 2 ≤ 4 * p * q) (x y : ℝ) : k * x * y ≤ p * x ^ 2 + q * y ^ 2 := by
  have a : (k * x * y) ^ 2 ≤ (p * x ^ 2 + q * y ^ 2) ^ 2 := by
    calc (k * x * y) ^ 2 = k ^ 2 * (x * y) ^ 2 := by ring
      _ ≤ 4 * p * q * (x * y) ^ 2 := by gcongr
      _ ≤ _ := by nlinarith [sq_nonneg (p * x ^ 2 - q * y ^ 2)]
  exact (abs_le_of_sq_le_sq' a (by positivity)).2

/-- **The conditions on the coefficients** `ε` and `η`. -/
structure Coef (m M γ ε η : ℝ) : Prop where
  ε0 : 0 < ε
  η0 : 0 < η
  ε1 : ε ≤ γ / 10
  t1 : ((M - m) / 2) ^ 2 ≤ 2 / 5 * (γ * (ε * m))
  t2 : ((M - m) / 2) ^ 2 ≤ 1 / 5 * (γ * (η * γ))
  t3 : ε ^ 2 * (2 * M) ≤ 4 / 25 * (γ * (η * γ))
  t4 : η ^ 2 * (2 * M) ≤ 1 / 3 * (ε * m * (η * γ))
  t5 : (ε * ((M - m) / 2)) ^ 2 ≤ 1 / 6 * (ε * m * (η * γ))

section num
variable {m M γ ε η : ℝ}

/-- What the friction gives, with `θ = M/m - 1`. -/
theorem thr_facts (m0 : 0 < m) (mM : m ≤ M) (hγ : thr m M ≤ γ) :
    9 * M * (M / m - 1) ^ 2 ≤ γ ^ 2 ∧ 81 * M ^ 2 * (M / m - 1) ^ 2 ≤ γ ^ 4 ∧ 729 * M ^ 3 * (M / m - 1) ^ 2 ≤ γ ^ 6 := by
  have M0 : 0 < M := by linarith
  obtain ⟨t, ht⟩ : ∃ t, t = M / m - 1 := ⟨_, rfl⟩
  have t0 : 0 ≤ t := by rw [ht, sub_nonneg, le_div_iff₀ m0]; linarith
  obtain ⟨r, hr⟩ : ∃ r, r = √M := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr]; exact sqrt_pos.mpr M0
  have r2 : r ^ 2 = M := by rw [hr]; exact sq_sqrt M0.le
  rw [thr, ← ht, ← hr] at hγ
  have a : 3 * r * t ≤ γ := le_trans (by gcongr; exact le_max_right _ _) hγ
  have b : 3 * r * t ^ (1 / 3 : ℝ) ≤ γ := le_trans (by gcongr; exact le_max_left _ _) hγ
  have g0 : 0 ≤ γ := le_trans (by positivity) a
  have c : (t ^ (1 / 3 : ℝ)) ^ 3 = t := by rw [← rpow_natCast, ← rpow_mul t0]; norm_num
  have b3 : 27 * r ^ 3 * t ≤ γ ^ 3 := by
    calc _ = (3 * r * t ^ (1 / 3 : ℝ)) ^ 3 := by rw [mul_pow, c]; ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) b 3
  rw [← ht, ← r2]
  refine ⟨?_, ?_, ?_⟩
  · calc _ = (3 * r * t) ^ 2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) a 2
  · calc _ = (3 * r * t) * (27 * r ^ 3 * t) := by ring
      _ ≤ γ * γ ^ 3 := mul_le_mul a b3 (by positivity) g0
      _ = _ := by ring
  · calc _ = (27 * r ^ 3 * t) ^ 2 := by ring
      _ ≤ (γ ^ 3) ^ 2 := pow_le_pow_left₀ (by positivity) b3 2
      _ = _ := by ring

/-- **Enough friction gives good coefficients.** -/
theorem exists_coef (m0 : 0 < m) (mM : m ≤ M) (g0 : 0 < γ) (hγ : thr m M ≤ γ) : ∃ ε η, Coef m M γ ε η := by
  have M0 : 0 < M := by linarith
  obtain ⟨f2, f4, f6⟩ := thr_facts m0 mM hγ
  obtain ⟨t, ht⟩ : ∃ t, t = M / m - 1 := ⟨_, rfl⟩
  have d : (M - m) / 2 = m * t / 2 := by rw [ht]; field_simp
  rw [← ht] at f2 f4 f6
  have mM2 : m * (m * t ^ 2) ≤ m * (M * t ^ 2) := by gcongr
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min (γ / 10) (m * γ ^ 3 / (75 * M ^ 2)) := ⟨_, rfl⟩
  have e1 : ε ≤ γ / 10 := by rw [hε]; exact min_le_left _ _
  have e2 : ε ≤ m * γ ^ 3 / (75 * M ^ 2) := by rw [hε]; exact min_le_right _ _
  have e0 : 0 < ε := by rw [hε]; exact lt_min (by positivity) (by positivity)
  have g4 : 81 * (M * t ^ 2) ≤ γ ^ 4 / M := by rw [le_div_iff₀ M0]; linarith
  have g42 : 81 * t ^ 2 ≤ γ ^ 4 / M ^ 2 := by rw [le_div_iff₀ (by positivity)]; linarith
  have g63 : 729 * t ^ 2 ≤ γ ^ 6 / M ^ 3 := by rw [le_div_iff₀ (by positivity)]; linarith
  have q0 : 0 ≤ m * (m * t ^ 2) := by positivity
  have T : 1 / 4 * (m * (m * t ^ 2)) ≤ 2 / 5 * (γ * (ε * m)) ∧ 1 / 4 * (m * (m * t ^ 2)) ≤ 1 / 30 * (ε * m * (γ ^ 3 / M)) := by
    rcases min_choice (γ / 10) (m * γ ^ 3 / (75 * M ^ 2)) with h | h
    · rw [← hε] at h
      rw [h]
      constructor
      · have := mul_le_mul_of_nonneg_left f2 m0.le
        nlinarith
      · have e : 1 / 30 * (γ / 10 * m * (γ ^ 3 / M)) = 1 / 300 * (m * (γ ^ 4 / M)) := by ring
        have := mul_le_mul_of_nonneg_left g4 m0.le
        rw [e]; nlinarith
    · rw [← hε] at h
      rw [h]
      constructor
      · have e : 2 / 5 * (γ * (m * γ ^ 3 / (75 * M ^ 2) * m)) = 2 / 375 * (m * (m * (γ ^ 4 / M ^ 2))) := by field_simp; ring
        have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left g42 m0.le) m0.le
        rw [e]; nlinarith
      · have e : 1 / 30 * (m * γ ^ 3 / (75 * M ^ 2) * m * (γ ^ 3 / M)) = 1 / 2250 * (m * (m * (γ ^ 6 / M ^ 3))) := by field_simp; ring
        have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left g63 m0.le) m0.le
        rw [e]; nlinarith
  refine ⟨ε, ε * m * γ / (6 * M), e0, by positivity, e1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [d]; exact le_trans (le_of_eq (by ring)) T.1
  · rw [d]; exact le_trans (le_of_eq (by ring)) (T.2.trans (le_of_eq (by field_simp; ring)))
  · rw [le_div_iff₀ (by positivity)] at e2
    have e : 4 / 25 * (γ * (ε * m * γ / (6 * M) * γ)) = ε * (2 * (m * γ ^ 3) / (75 * M)) := by field_simp; ring
    have k : ε * (2 * M) ≤ 2 * (m * γ ^ 3) / (75 * M) := by rw [le_div_iff₀ (by positivity)]; nlinarith
    rw [e]
    calc ε ^ 2 * (2 * M) = ε * (ε * (2 * M)) := by ring
      _ ≤ _ := by gcongr
  · exact le_of_eq (by field_simp; ring)
  · have e : 1 / 6 * (ε * m * (ε * m * γ / (6 * M) * γ)) = ε ^ 2 * (m * (m * (γ ^ 2 / (36 * M)))) := by field_simp; norm_num
    have k : t ^ 2 / 4 ≤ γ ^ 2 / (36 * M) := by rw [le_div_iff₀ (by positivity)]; linarith
    rw [e, d]
    calc (ε * (m * t / 2)) ^ 2 = ε ^ 2 * (m * (m * (t ^ 2 / 4))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left k m0.le) m0.le) (sq_nonneg ε)

/-- **The mixed terms of the drift are smaller than the damping.** Here `a = |Z|`, `b` is the length of the part of `X` orthogonal to `u`, and `c` is
the length of the part along `u`. -/
theorem form_le (C : Coef m M γ ε η) (m0 : 0 < m) (M0 : 0 < M) (g0 : 0 < γ) (a b c : ℝ) :
    (M - m) / 2 * a * b + (M - m) / 2 * a * c + ε * ((M - m) / 2) * b * c + ε * √(2 * M) * a * c + η * √(2 * M) * b * c ≤
      13 / 20 * (γ * a ^ 2) + 19 / 20 * (ε * m * b ^ 2) + 113 / 120 * (η * γ * c ^ 2) := by
  have e0 := C.ε0
  have n0 := C.η0
  have k2 : √(2 * M) ^ 2 = 2 * M := sq_sqrt (by positivity)
  have y1 := young2 (k := (M - m) / 2) (p := γ / 5) (q := ε * m / 2) (by positivity) (by positivity) (C.t1.trans (le_of_eq (by ring))) a b
  have y2 := young2 (k := (M - m) / 2) (p := γ / 4) (q := η * γ / 5) (by positivity) (by positivity) (C.t2.trans (le_of_eq (by ring))) a c
  have y3 := young2 (k := ε * √(2 * M)) (p := γ / 5) (q := η * γ / 5) (by positivity) (by positivity)
    (by rw [mul_pow, k2]; exact C.t3.trans (le_of_eq (by ring))) a c
  have y4 := young2 (k := η * √(2 * M)) (p := ε * m / 4) (q := η * γ / 3) (by positivity) (by positivity)
    (by rw [mul_pow, k2]; exact C.t4.trans (le_of_eq (by ring))) b c
  have y5 := young2 (k := ε * ((M - m) / 2)) (p := ε * m / 5) (q := 5 * (η * γ) / 24) (by positivity) (by positivity)
    (C.t5.trans (le_of_eq (by ring))) b c
  linarith

end num

/-! ### The function -/

section phi
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {β ε η : ℝ}

/-- The Lyapunov function of `X = (x - x')/√D`, `Z = u - v'/√D` and `P = u·X`. -/
noncomputable def phi (β ε η : ℝ) (X Z : E) (P : ℝ) : ℝ := β / 2 * ‖X‖ ^ 2 + 1 / 2 * ‖Z‖ ^ 2 + ε * ⟪X, Z⟫ + η / 2 * P ^ 2

theorem phi_ge (β0 : 0 < β) (h : ε ^ 2 ≤ β / 2) (η0 : 0 ≤ η) (X Z : E) (P : ℝ) : min β 1 / 8 * (‖X‖ ^ 2 + ‖Z‖ ^ 2) + η / 2 * P ^ 2 ≤ phi β ε η X Z P := by
  have a := young2 (k := |ε|) (p := 3 / 8 * β) (q := 3 / 8) (by positivity) (by norm_num) (by rw [sq_abs]; linarith) ‖X‖ ‖Z‖
  have b : |ε * ⟪X, Z⟫| ≤ |ε| * ‖X‖ * ‖Z‖ := by
    rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm X Z) (abs_nonneg _)
  have c := (abs_le.mp b).1
  have d1 := mul_le_mul_of_nonneg_right (min_le_left β 1) (sq_nonneg ‖X‖)
  have d2 := mul_le_mul_of_nonneg_right (min_le_right β 1) (sq_nonneg ‖Z‖)
  rw [phi]; linarith

theorem phi_le (β0 : 0 < β) (h : ε ^ 2 ≤ β / 2) (η0 : 0 ≤ η) (X Z : E) {P : ℝ} (hP : P ^ 2 ≤ ‖X‖ ^ 2) :
    phi β ε η X Z P ≤ (β + η + 1) * (‖X‖ ^ 2 + ‖Z‖ ^ 2) := by
  have a := young2 (k := |ε|) (p := 3 / 8 * β) (q := 3 / 8) (by positivity) (by norm_num) (by rw [sq_abs]; linarith) ‖X‖ ‖Z‖
  have b : |ε * ⟪X, Z⟫| ≤ |ε| * ‖X‖ * ‖Z‖ := by
    rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm X Z) (abs_nonneg _)
  have c := (abs_le.mp b).2
  have d := mul_le_mul_of_nonneg_left hP η0
  have x0 : 0 ≤ β * ‖X‖ ^ 2 := by positivity
  have z0 : 0 ≤ β * ‖Z‖ ^ 2 := by positivity
  have z1 : 0 ≤ η * ‖Z‖ ^ 2 := by positivity
  have x1 : 0 ≤ η * ‖X‖ ^ 2 := by positivity
  rw [phi]; nlinarith [sq_nonneg ‖X‖, sq_nonneg ‖Z‖]

local notation "dd" => (Module.finrank ℝ E : ℝ)

theorem lyap_eq (D0 : 0 < dd) (z : Phase E) (w : E × E) : lyap β ε η z w =
    phi β ε η ((√dd)⁻¹ • z.1 - (√dd)⁻¹ • w.1) ((z.2 : E) - (√dd)⁻¹ • w.2) ⟪(z.2 : E), (√dd)⁻¹ • z.1 - (√dd)⁻¹ • w.1⟫ := by
  have q0 : √dd ≠ 0 := (sqrt_pos.mpr D0).ne'
  have i2 : (√dd)⁻¹ ^ 2 = 1 / dd := by rw [inv_pow, sq_sqrt D0.le, one_div]
  have e1 : (√dd)⁻¹ • z.1 - (√dd)⁻¹ • w.1 = (√dd)⁻¹ • (z.1 - w.1) := by rw [smul_sub]
  have e2 : (z.2 : E) - (√dd)⁻¹ • w.2 = (√dd)⁻¹ • (√dd • (z.2 : E) - w.2) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ q0, one_smul]
  rw [e1, e2, phi, norm_unit D0, norm_unit D0, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, ← mul_assoc ((√dd)⁻¹), ← sq,
    mul_pow, i2, lyap]
  ring

variable {k : LngDefs.Num} {m M γ : ℝ}

theorem ok_facts (ok : k.Ok m M γ) (m0 : 0 < m) (M0 : 0 < M) (g0 : 0 < γ) : 0 < k.β ∧ k.ε ^ 2 ≤ k.β / 2 ∧ 0 < k.lo ∧ 1 ≤ k.hi := by
  have e0 := ok.ε0
  have b0 : 0 < k.β := by rw [ok.hβ]; positivity
  refine ⟨b0, ?_, by unfold LngDefs.Num.lo; have := lt_min b0 one_pos; positivity, by unfold LngDefs.Num.hi; linarith [ok.η0]⟩
  rw [ok.hβ]; nlinarith [mul_le_mul_of_nonneg_left ok.ε1 e0.le]

/-- **The Lyapunov function is at least a multiple of the squared distance.** -/
theorem lyap_ge (ok : k.Ok m M γ) (m0 : 0 < m) (M0 : 0 < M) (g0 : 0 < γ) (D0 : 0 < dd) (z : Phase E) (w : E × E) :
    k.lo * gap z w ≤ lyap k.β k.ε k.η z w := by
  obtain ⟨b0, e2, -, -⟩ := ok_facts ok m0 M0 g0
  rw [lyap_eq D0, gap_eq D0, LngDefs.Num.lo]
  refine le_trans ?_ (phi_ge b0 e2 ok.η0.le _ _ _)
  have := mul_nonneg (by linarith [ok.η0] : 0 ≤ k.η / 2) (sq_nonneg ⟪(z.2 : E), (√dd)⁻¹ • z.1 - (√dd)⁻¹ • w.1⟫)
  linarith

/-- **The Lyapunov function is at most a multiple of the squared distance.** -/
theorem lyap_le (ok : k.Ok m M γ) (m0 : 0 < m) (M0 : 0 < M) (g0 : 0 < γ) (D0 : 0 < dd) (z : Phase E) (w : E × E) :
    lyap k.β k.ε k.η z w ≤ k.hi * gap z w := by
  obtain ⟨b0, e2, -, -⟩ := ok_facts ok m0 M0 g0
  rw [lyap_eq D0, gap_eq D0, LngDefs.Num.hi]
  exact phi_le b0 e2 ok.η0.le _ _ (GelKick.sq_le (norm_dir z.2) _)

theorem lyap_nonneg (ok : k.Ok m M γ) (m0 : 0 < m) (M0 : 0 < M) (g0 : 0 < γ) (D0 : 0 < dd) (z : Phase E) (w : E × E) :
    0 ≤ lyap k.β k.ε k.η z w :=
  le_trans (mul_nonneg (ok_facts ok m0 M0 g0).2.2.1.le (gap_nonneg z w)) (lyap_ge ok m0 M0 g0 D0 z w)

end phi

end RTS.LngForm
