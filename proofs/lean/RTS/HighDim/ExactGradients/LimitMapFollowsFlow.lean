import RTS.HighDim.ExactGradients.LimitMapAllNoise

/-!
# Trajectories of the limit map follow the limit flow (paper: `hyp:L`)

For small steps `h` the iterates of `FF h v` from `(R, 0)` stay within `C h` of the limit flow, uniformly on bounded sets and on
bounded ranges of the angle `k h` (`close`). Around `R = 1` the refreshed limit map is a contraction whose factor is close to
`|cos (√2 ϑ)|` (`contract`).
-/

open Real Set Filter Topology

namespace RTS.RadiusMap

open RadiusStep RadiusFlow

/-- Discrete Gronwall inequality. -/
theorem gronwall {a : ℕ → ℝ} {a0 α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (a00 : 0 ≤ a0) (h0 : a 0 ≤ a0) {n : ℕ}
    (hs : ∀ k < n, a (k + 1) ≤ (1 + α) * a k + β) : ∀ k ≤ n, a k ≤ (a0 + k * β) * exp (k * α) := by
  intro k
  induction k with
  | zero => intro _; simpa using h0
  | succ k ih =>
    intro hk
    have i := ih (by omega)
    have s := hs k (by omega)
    have e1 : 1 + α ≤ exp α := by linarith [add_one_le_exp α]
    have e2 : (1 : ℝ) ≤ exp ((k + 1 : ℕ) * α) := one_le_exp (by positivity)
    have e3 : exp ((k + 1 : ℕ) * α) = exp α * exp (k * α) := by rw [← exp_add]; congr 1; push_cast; ring
    have p : 0 ≤ (a0 + k * β) * exp (k * α) := by positivity
    calc a (k + 1) ≤ (1 + α) * ((a0 + k * β) * exp (k * α)) + β := s.trans (by gcongr)
      _ ≤ exp α * ((a0 + k * β) * exp (k * α)) + β * exp ((k + 1 : ℕ) * α) := by
          gcongr; exact le_mul_of_one_le_right hβ e2
      _ = _ := by rw [e3]; push_cast; ring

/-- Taylor's theorem of order one for a curve whose derivative varies by at most `C`. -/
theorem local_err {g g' : ℝ → ℝ × ℝ} {t h C : ℝ} (h0 : 0 ≤ h) (hg : ∀ s, HasDerivAt g (g' s) s)
    (hb : ∀ u ∈ Icc t (t + h), ‖g' u - g' t‖ ≤ C) : ‖g (t + h) - g t - h • g' t‖ ≤ C * h := by
  have hd : ∀ u ∈ Icc t (t + h), HasDerivWithinAt (fun u => g u - u • g' t) (g' u - g' t) (Icc t (t + h)) u := fun u _ => by
    have := (hg u).fun_sub ((hasDerivAt_id u).smul_const (g' t))
    simp only [id, one_smul] at this
    exact this.hasDerivWithinAt
  have := (convex_Icc t (t + h)).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith))
  rw [show t + h - t = h by ring, Real.norm_eq_abs, abs_of_nonneg h0] at this
  convert this using 2
  rw [add_smul]; abel

theorem pair_norm_le {a b C : ℝ} (h1 : |a| ≤ C) (h2 : |b| ≤ C) : ‖((a, b) : ℝ × ℝ)‖ ≤ C := by
  rw [Prod.norm_def, max_le_iff]; exact ⟨h1, h2⟩

theorem field_bound {B : ℝ} (hB : 1 ≤ B) {z : ℝ × ℝ} (hz : z.2 ^ 2 ≤ z.1) (hz1 : z.1 ≤ B) :
    ‖SturmFlow.field 1 z‖ ≤ 2 * B := by
  have q := abs_le.mp (abs_le_of_sq_le_sq (by nlinarith : z.2 ^ 2 ≤ B ^ 2) (by linarith))
  refine pair_norm_le ?_ ?_ <;> rw [abs_le] <;> constructor <;> nlinarith [sq_nonneg z.2]

theorem field_lip {B : ℝ} (hB : 1 ≤ B) {z z' : ℝ × ℝ} (hz : z.2 ^ 2 ≤ z.1) (hz1 : z.1 ≤ B) (hz' : z'.2 ^ 2 ≤ z'.1)
    (hz1' : z'.1 ≤ B) : ‖SturmFlow.field 1 z - SturmFlow.field 1 z'‖ ≤ 3 * B * ‖z - z'‖ := by
  have q := abs_le_of_sq_le_sq (by nlinarith : z.2 ^ 2 ≤ B ^ 2) (by linarith)
  have q' := abs_le_of_sq_le_sq (by nlinarith : z'.2 ^ 2 ≤ B ^ 2) (by linarith)
  have dR : |z.1 - z'.1| ≤ ‖z - z'‖ := by have := norm_fst_le (z - z'); simpa using this
  have dQ : |z.2 - z'.2| ≤ ‖z - z'‖ := by have := norm_snd_le (z - z'); simpa using this
  have n0 := norm_nonneg (z - z')
  have e : SturmFlow.field 1 z - SturmFlow.field 1 z' =
      (2 * (z.2 - z'.2), -(z.1 - z'.1) + (z.2 + z'.2) * (z.2 - z'.2)) := by
    ext <;> simp [SturmFlow.field] <;> ring
  rw [e]
  refine pair_norm_le ?_ ?_
  · rw [abs_mul, abs_two]; nlinarith
  · refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    have := am ((abs_add_le z.2 z'.2).trans (add_le_add q q')) dQ
    nlinarith

variable {h v : ℝ}

/-- **Closeness to the limit flow.** -/
theorem close {M ϑ₁ vb : ℝ} (M0 : 0 ≤ M) (ϑ0 : 0 ≤ ϑ₁) : ∃ h₁, 0 < h₁ ∧ ∃ C, 0 ≤ C ∧ ∀ (h v R : ℝ) (k : ℕ), 0 < h → h ≤ h₁ →
    0 ≤ v → v ≤ vb → 0 ≤ R → R ≤ M → k * h ≤ ϑ₁ → ‖(FF h v)^[k] (R, 0) - Phi (k * h) R‖ ≤ C * h := by
  obtain ⟨B, hBd⟩ : ∃ B, B = 1 + |vb| + (√M + ϑ₁) ^ 2 + (M + 1) * exp ϑ₁ := ⟨_, rfl⟩
  have B2 : 0 ≤ (√M + ϑ₁) ^ 2 := sq_nonneg _
  have B3 : 0 ≤ (M + 1) * exp ϑ₁ := by positivity
  have B4 := abs_nonneg vb
  have hB : 1 ≤ B := by linarith
  have B0 : 0 < B := by linarith
  refine ⟨1 / (1000 * B ^ 2), by positivity, ϑ₁ * (14 * B ^ 2) * exp (3 * B * ϑ₁), by positivity,
    fun h v R k h0 hh v0 v1 R0 R1 hk => ?_⟩
  have hh' : 1000 * B ^ 2 * h ≤ 1 := by rwa [le_div_iff₀ (by positivity), mul_comm] at hh
  have v1' : v ≤ B := by linarith [le_abs_self vb]
  obtain ⟨p0, hp⟩ := Phi_spec R0
  have start : ((R, 0) : ℝ × ℝ).2 ^ 2 ≤ ((R, 0) : ℝ × ℝ).1 := by simpa using R0
  have m1 : ∀ j ≤ k, ((FF h v)^[j] (R, 0)).2 ^ 2 ≤ ((FF h v)^[j] (R, 0)).1 ∧ ((FF h v)^[j] (R, 0)).1 ≤ B := fun j hj => by
    obtain ⟨a, b, -⟩ := iter_mem h0 v0 start j
    refine ⟨a, ?_⟩
    have jk : (j : ℝ) * h ≤ k * h := by have : (j : ℝ) ≤ k := by exact_mod_cast hj
                                        gcongr
    have : √((FF h v)^[j] (R, 0)).1 ≤ √M + ϑ₁ := b.trans (by linarith [sqrt_le_sqrt R1])
    have := (sqrt_le_left (by positivity)).mp this
    linarith
  have m2 : ∀ t, 0 ≤ t → t ≤ ϑ₁ → (Phi t R).2 ^ 2 ≤ (Phi t R).1 ∧ (Phi t R).1 ≤ B := fun t t0 t1 => by
    obtain ⟨a, b⟩ := Phi_mem R0 t
    refine ⟨a, ?_⟩
    rw [abs_of_nonneg t0] at b
    have : (R + 1) * exp t ≤ (M + 1) * exp ϑ₁ := by gcongr
    linarith
  -- one step of the flow
  have fl : ∀ t, 0 ≤ t → t + h ≤ ϑ₁ → ‖Phi (t + h) R - Phi t R - h • SturmFlow.field 1 (Phi t R)‖ ≤ 6 * B ^ 2 * h * h := by
    intro t t0 t1
    refine local_err (g := fun t => Phi t R) (g' := fun t => SturmFlow.field 1 (Phi t R)) h0.le hp fun u hu => ?_
    have a := m2 t t0 (by linarith)
    have b := m2 u (t0.trans hu.1) (hu.2.trans t1)
    refine (field_lip hB b.1 b.2 a.1 a.2).trans ?_
    have := (convex_Icc t u).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun t => Phi t R)
      (f' := fun t => SturmFlow.field 1 (Phi t R)) (C := 2 * B) (fun s _ => (hp s).hasDerivWithinAt) (fun s hs => by
        have c := m2 s (t0.trans hs.1) (hs.2.trans (hu.2.trans t1))
        exact field_bound hB c.1 c.2) (left_mem_Icc.mpr hu.1) (right_mem_Icc.mpr hu.1)
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hu.1])] at this
    calc 3 * B * ‖Phi u R - Phi t R‖ ≤ 3 * B * (2 * B * (u - t)) := by gcongr
      _ ≤ 3 * B * (2 * B * h) := by gcongr; linarith [hu.2]
      _ = _ := by ring
  have key := gronwall (a := fun j => ‖(FF h v)^[j] (R, 0) - Phi (j * h) R‖) (a0 := 0) (α := 3 * B * h)
    (β := 14 * B ^ 2 * h ^ 2) (by positivity) (by positivity) le_rfl (by simp [p0]) (n := k) (fun j hj => ?_) k le_rfl
  · refine key.trans ?_
    have e : exp (k * (3 * B * h)) ≤ exp (3 * B * ϑ₁) := exp_le_exp.mpr (by
      calc k * (3 * B * h) = 3 * B * (k * h) := by ring
        _ ≤ _ := by gcongr)
    calc (0 + k * (14 * B ^ 2 * h ^ 2)) * exp (k * (3 * B * h)) = (k * h) * (14 * B ^ 2) * h * exp (k * (3 * B * h)) := by ring
      _ ≤ ϑ₁ * (14 * B ^ 2) * h * exp (3 * B * ϑ₁) := by gcongr
      _ = _ := by ring
  · obtain ⟨a1, a2⟩ := m1 j hj.le
    have jk : ((j : ℝ) + 1) * h ≤ k * h := by
      have : (j : ℝ) + 1 ≤ k := by exact_mod_cast hj
      gcongr
    have j0 : 0 ≤ (j : ℝ) * h := by positivity
    obtain ⟨c1, c2⟩ := m2 (j * h) j0 (by linarith)
    have s1 := step_near hB h0 hh' v0 v1' a1 a2
    have s2 := fl (j * h) j0 (by linarith)
    have s3 := field_lip hB a1 a2 c1 c2
    rw [Function.iterate_succ_apply']
    generalize (FF h v)^[j] (R, 0) = w at *
    have et : ((j + 1 : ℕ) : ℝ) * h = j * h + h := by push_cast; ring
    rw [et]
    have e : FF h v w - Phi (j * h + h) R = (FF h v w - w - h • SturmFlow.field 1 w) -
        (Phi (j * h + h) R - Phi (j * h) R - h • SturmFlow.field 1 (Phi (j * h) R)) + (w - Phi (j * h) R) +
        h • (SturmFlow.field 1 w - SturmFlow.field 1 (Phi (j * h) R)) := by rw [smul_sub]; abel
    rw [e]
    have s4 : ‖h • (SturmFlow.field 1 w - SturmFlow.field 1 (Phi (j * h) R))‖ ≤ h * (3 * B * ‖w - Phi (j * h) R‖) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos h0]; gcongr
    refine (norm_add₃_le ..).trans ((add_le_add (add_le_add ((norm_sub_le _ _).trans (add_le_add s1 s2)) le_rfl) s4).trans
      (le_of_eq (by ring)))

theorem Phi_one (t : ℝ) : Phi t 1 = (1, 0) := by
  have e := RadialChain.flowR_unique (c := 1) (z := fun _ => ((1 : ℝ), (0 : ℝ))) (fun t => by
    refine (hasDerivAt_const t ((1 : ℝ), (0 : ℝ))).congr_deriv ?_
    ext <;> simp [SturmFlow.field]) (by simp) t
  exact e.symm

/-- The solution of the linearized flow from `(u, 0)`. -/
noncomputable def lin (u t : ℝ) : ℝ × ℝ := (u * cos (√2 * t), -(u * sin (√2 * t) / √2))

theorem lin_deriv (u t : ℝ) : HasDerivAt (lin u) (2 * (lin u t).2, -(lin u t).1) t := by
  have s : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
  have s0 : √2 ≠ 0 := by positivity
  have l : HasDerivAt (fun t => √2 * t) (√2) t := by simpa using (hasDerivAt_id t).const_mul √2
  refine (((l.cos).const_mul u).prodMk (((l.sin).const_mul u).div_const √2).fun_neg).congr_deriv ?_
  ext
  · simp only [lin]; field_simp; linear_combination (-(u * sin (√2 * t))) * s
  · simp only [lin]; field_simp

theorem lin_lip (u s t : ℝ) : ‖((2 * (lin u s).2, -(lin u s).1) : ℝ × ℝ) - (2 * (lin u t).2, -(lin u t).1)‖ ≤
    2 * |u| * |s - t| := by
  have q : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
  have q0 : 0 < √2 := by positivity
  have q1 : √2 ≤ 2 := by nlinarith
  have a1 : |sin (√2 * s) - sin (√2 * t)| ≤ √2 * |s - t| := by
    have := abs_sin_sub_sin_le (√2 * s) (√2 * t)
    rwa [← mul_sub, abs_mul, abs_of_pos q0] at this
  have a2 : |cos (√2 * s) - cos (√2 * t)| ≤ √2 * |s - t| := by
    have := abs_cos_sub_cos_le (√2 * s) (√2 * t)
    rwa [← mul_sub, abs_mul, abs_of_pos q0] at this
  have u0 := abs_nonneg u
  have d0 := abs_nonneg (s - t)
  refine pair_norm_le ?_ ?_
  · have e : ((2 * (lin u s).2, -(lin u s).1) : ℝ × ℝ).1 - ((2 * (lin u t).2, -(lin u t).1) : ℝ × ℝ).1 =
        -(√2 * (u * (sin (√2 * s) - sin (√2 * t)))) := by
      simp only [lin]; field_simp; linear_combination (u * (sin (√2 * s) - sin (√2 * t))) * q
    rw [e, abs_neg, abs_mul, abs_mul, abs_of_pos q0]
    calc √2 * (|u| * |sin (√2 * s) - sin (√2 * t)|) ≤ √2 * (|u| * (√2 * |s - t|)) := by gcongr
      _ = √2 * √2 * |u| * |s - t| := by ring
      _ = _ := by rw [q]
  · have e : ((2 * (lin u s).2, -(lin u s).1) : ℝ × ℝ).2 - ((2 * (lin u t).2, -(lin u t).1) : ℝ × ℝ).2 =
        -(u * (cos (√2 * s) - cos (√2 * t))) := by simp only [lin]; ring
    rw [e, abs_neg, abs_mul]
    calc |u| * |cos (√2 * s) - cos (√2 * t)| ≤ |u| * (√2 * |s - t|) := by gcongr
      _ ≤ |u| * (2 * |s - t|) := by gcongr
      _ = _ := by ring

/-- The refreshed limit map: `R` after `K` steps from a full refresh at `R`. -/
noncomputable def G (h v : ℝ) (K : ℕ) (R : ℝ) : ℝ := ((FF h v)^[K] (R, 0)).1

set_option maxHeartbeats 1000000 in
/-- **Local contraction of the refreshed limit map** around `R = 1`, for trajectory angles in a compact part of `(0, π/√2)`. -/
theorem contract {ϑ₀ ϑ₁ vb : ℝ} (h0' : 0 < ϑ₀) (h1' : ϑ₁ * √2 < π) (h01 : ϑ₀ ≤ ϑ₁) : ∃ r, 0 < r ∧ r ≤ 1 / 4 ∧
    ∃ q, 0 ≤ q ∧ q < 1 ∧ ∃ h₁, 0 < h₁ ∧ ∀ (h v : ℝ) (K : ℕ), 0 < h → h ≤ h₁ → 0 ≤ v → v ≤ vb → ϑ₀ ≤ K * h → K * h ≤ ϑ₁ →
      (∀ R R', |R - 1| ≤ r → |R' - 1| ≤ r → |G h v K R - G h v K R'| ≤ q * |R - R'|) ∧ |G h v K 1 - 1| ≤ (1 - q) * r := by
  have ϑ0 : 0 ≤ ϑ₁ := h0'.le.trans h01
  -- the factor of the linearized flow
  obtain ⟨q₀, q00, q01, hq₀⟩ : ∃ q₀, 0 ≤ q₀ ∧ q₀ < 1 ∧ ∀ ϑ, ϑ₀ ≤ ϑ → ϑ ≤ ϑ₁ → |cos (√2 * ϑ)| ≤ q₀ := by
    obtain ⟨p, hp, hm⟩ := (isCompact_Icc (a := ϑ₀) (b := ϑ₁)).exists_isMaxOn ⟨ϑ₀, le_rfl, h01⟩
      (f := fun ϑ => |cos (√2 * ϑ)|) (by fun_prop)
    refine ⟨|cos (√2 * p)|, abs_nonneg _, ?_, fun ϑ a b => hm ⟨a, b⟩⟩
    have p0 : 0 < p := h0'.trans_le hp.1
    have s := sin_pos_of_pos_of_lt_pi (x := √2 * p) (by positivity) (by
      have := mul_le_mul_of_nonneg_right hp.2 (sqrt_nonneg 2); linarith)
    rw [← sq_lt_one_iff_abs_lt_one]
    nlinarith [sin_sq_add_cos_sq (√2 * p)]
  obtain ⟨h2, h20, C, C0, hcl⟩ := close (M := 5 / 4) (ϑ₁ := ϑ₁) (vb := vb) (by norm_num) ϑ0
  obtain ⟨B, hBd⟩ : ∃ B, B = 1 + |vb| + (√(5 / 4) + ϑ₁) ^ 2 := ⟨_, rfl⟩
  have B2 : 0 ≤ (√(5 / 4) + ϑ₁) ^ 2 := sq_nonneg _
  have B4 := abs_nonneg vb
  have hB : 1 ≤ B := by linarith
  have B0 : 0 < B := by linarith
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = exp (4 * B * ϑ₁) := ⟨_, rfl⟩
  have Λ0 : 0 < Λ := by rw [hΛ]; positivity
  obtain ⟨a, ha⟩ : ∃ a, a = 2 * ϑ₁ * exp (2 * ϑ₁) * Λ ^ 2 := ⟨_, rfl⟩
  have a0 : 0 ≤ a := by rw [ha]; positivity
  obtain ⟨b, hb⟩ : ∃ b, b = ϑ₁ * exp (2 * ϑ₁) * (40 * B ^ 2 * Λ + 2 * C * Λ + 2) := ⟨_, rfl⟩
  have b0 : 0 ≤ b := by rw [hb]; positivity
  have g0 : 0 < 1 - q₀ := by linarith
  obtain ⟨r, r0, r1, r2⟩ : ∃ r, 0 < r ∧ r ≤ 1 / 4 ∧ a * r ≤ (1 - q₀) / 4 := by
    refine ⟨min (1 / 4) ((1 - q₀) / (4 * (a + 1))), by positivity, min_le_left _ _, ?_⟩
    calc a * min (1 / 4) ((1 - q₀) / (4 * (a + 1))) ≤ (a + 1) * ((1 - q₀) / (4 * (a + 1))) := by
          gcongr
          · linarith
          · exact min_le_right _ _
      _ = _ := by field_simp
  obtain ⟨h₁, h10, h11, h12, h13, h14⟩ : ∃ h₁, 0 < h₁ ∧ h₁ ≤ h2 ∧ 1000 * B ^ 2 * h₁ ≤ 1 ∧ b * h₁ ≤ (1 - q₀) / 4 ∧
      C * h₁ ≤ (1 - q₀) / 2 * r := by
    refine ⟨min h2 (min (1 / (1000 * B ^ 2)) (min ((1 - q₀) / (4 * (b + 1))) ((1 - q₀) / 2 * r / (C + 1)))),
      by positivity, min_le_left _ _, ?_, ?_, ?_⟩
    · calc _ ≤ 1000 * B ^ 2 * (1 / (1000 * B ^ 2)) := by
            gcongr; exact (min_le_right _ _).trans (min_le_left _ _)
        _ = 1 := by field_simp
    · calc _ ≤ (b + 1) * ((1 - q₀) / (4 * (b + 1))) := by
            gcongr
            · linarith
            · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
        _ = _ := by field_simp
    · calc _ ≤ (C + 1) * ((1 - q₀) / 2 * r / (C + 1)) := by
            gcongr
            · linarith
            · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
        _ = _ := by field_simp
  refine ⟨r, r0, r1, (1 + q₀) / 2, by linarith, by linarith, h₁, h10, fun h v K h0 hh v0 v1 k0 k1 => ⟨fun R R' hR hR' => ?_, ?_⟩⟩
  swap
  · have := hcl h v 1 K h0 (hh.trans h11) v0 v1 zero_le_one (by norm_num) k1
    rw [Phi_one] at this
    have e := (norm_fst_le ((FF h v)^[K] (1, 0) - (1, 0))).trans this
    rw [Prod.fst_sub, Real.norm_eq_abs] at e
    refine e.trans ?_
    calc C * h ≤ C * h₁ := by gcongr
      _ ≤ _ := h14
      _ = _ := by ring
  have hh' : 1000 * B ^ 2 * h ≤ 1 := le_trans (by gcongr) h12
  have v1' : v ≤ B := by linarith [le_abs_self vb]
  have T1 : 1000 * (B * h) ≤ 1 := by nlinarith [mul_pos B0 h0]
  -- both trajectories stay in the region
  have reg : ∀ R, |R - 1| ≤ r → ∀ j ≤ K, ((FF h v)^[j] (R, 0)).2 ^ 2 ≤ ((FF h v)^[j] (R, 0)).1 ∧
      ((FF h v)^[j] (R, 0)).1 ≤ B := fun R hR j hj => by
    rw [abs_le] at hR
    have R0 : 0 ≤ R := by linarith [hR.1]
    obtain ⟨a, b, -⟩ := iter_mem h0 v0 (z := (R, 0)) (by simpa using R0) j
    refine ⟨a, ?_⟩
    have jk : (j : ℝ) * h ≤ K * h := by have : (j : ℝ) ≤ K := by exact_mod_cast hj
                                        gcongr
    have : √((FF h v)^[j] (R, 0)).1 ≤ √(5 / 4) + ϑ₁ :=
      b.trans (by linarith [sqrt_le_sqrt (by linarith [hR.2] : R ≤ 5 / 4)])
    have := (sqrt_le_left (by positivity)).mp this
    linarith
  -- growth of differences
  have grow : ∀ R R', |R - 1| ≤ r → |R' - 1| ≤ r → ∀ j ≤ K,
      ‖(FF h v)^[j] (R, 0) - (FF h v)^[j] (R', 0)‖ ≤ Λ * |R - R'| := fun R R' hR hR' j hj => by
    have g := gronwall (a := fun j => ‖(FF h v)^[j] (R, 0) - (FF h v)^[j] (R', 0)‖) (a0 := |R - R'|) (α := 4 * B * h)
      (β := 0) (by positivity) le_rfl (abs_nonneg _) (by simp [Prod.norm_def]) (n := K) (fun i hi => ?_) j hj
    · refine g.trans ?_
      rw [mul_zero, add_zero, mul_comm, hΛ]
      have jk : (j : ℝ) * h ≤ K * h := by have : (j : ℝ) ≤ K := by exact_mod_cast hj
                                          gcongr
      have e : exp (j * (4 * B * h)) ≤ exp (4 * B * ϑ₁) := exp_le_exp.mpr (by
        calc j * (4 * B * h) = 4 * B * (j * h) := by ring
          _ ≤ 4 * B * ϑ₁ := by gcongr; linarith)
      gcongr
    · obtain ⟨a1, a2⟩ := reg R hR i hi.le
      obtain ⟨a3, a4⟩ := reg R' hR' i hi.le
      simp only [Function.iterate_succ_apply']
      have s1 := step_diff hB h0 hh' v0 v1' a1 a2 a3 a4
      have s2 := field_lip hB a1 a2 a3 a4
      generalize (FF h v)^[i] (R, 0) = z at *
      generalize (FF h v)^[i] (R', 0) = z' at *
      have n0 := norm_nonneg (z - z')
      have e : FF h v z - FF h v z' = (FF h v z - FF h v z' - (z - z') - h • (SturmFlow.field 1 z - SturmFlow.field 1 z')) +
          (z - z') + h • (SturmFlow.field 1 z - SturmFlow.field 1 z') := by abel
      have s3 : ‖h • (SturmFlow.field 1 z - SturmFlow.field 1 z')‖ ≤ h * (3 * B * ‖z - z'‖) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos h0]; gcongr
      have s4 : 40 * B ^ 2 * h ^ 2 * ‖z - z'‖ ≤ B * h * ‖z - z'‖ := by
        refine mul_le_mul_of_nonneg_right ?_ n0
        calc 40 * B ^ 2 * h ^ 2 = (40 * (B * h)) * (B * h) := by ring
          _ ≤ 1 * (B * h) := by gcongr; linarith
          _ = _ := one_mul _
      rw [e]
      refine (norm_add₃_le ..).trans ((add_le_add (add_le_add (s1.trans s4) le_rfl) s3).trans (le_of_eq (by ring)))
  -- distance to `(1, 0)`
  have small : ∀ R, |R - 1| ≤ r → ∀ j ≤ K, |((FF h v)^[j] (R, 0)).2| ≤ Λ * r + C * h := fun R hR j hj => by
    have jk : (j : ℝ) * h ≤ K * h := by have : (j : ℝ) ≤ K := by exact_mod_cast hj
                                        gcongr
    have s1 := grow R 1 hR (by simpa using r0.le) j hj
    have s2 := hcl h v 1 j h0 (hh.trans h11) v0 v1 zero_le_one (by norm_num) (jk.trans k1)
    rw [Phi_one] at s2
    have t : ‖(FF h v)^[j] (R, 0) - (1, 0)‖ ≤ Λ * r + C * h := by
      have e : (FF h v)^[j] (R, 0) - (1, 0) = ((FF h v)^[j] (R, 0) - (FF h v)^[j] (1, 0)) +
        ((FF h v)^[j] (1, 0) - (1, 0)) := by abel
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add (s1.trans (by gcongr)) s2)
    have := (norm_snd_le ((FF h v)^[j] (R, 0) - (1, 0))).trans t
    simpa using this
  -- comparison with the linear flow
  obtain ⟨u, hu⟩ : ∃ u, u = R - R' := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = ((40 * B ^ 2 * h ^ 2 + 2 * (Λ * r + C * h) * h) * Λ + 2 * h ^ 2) * |u| := ⟨_, rfl⟩
  have β0 : 0 ≤ β := by rw [hβ]; positivity
  have key := gronwall (a := fun j => ‖(FF h v)^[j] (R, 0) - (FF h v)^[j] (R', 0) - lin u (j * h)‖) (a0 := 0)
    (α := 2 * h) (β := β) (by positivity) β0 le_rfl (by
      simp only [Function.iterate_zero, id, Nat.cast_zero, zero_mul]
      rw [norm_le_zero_iff]; ext <;> simp [lin, hu]) (n := K) (fun j hj => ?_) K le_rfl
  · have bound : (0 + K * β) * exp (K * (2 * h)) ≤ (1 - q₀) / 2 * |u| := by
      have e1 : exp (K * (2 * h)) ≤ exp (2 * ϑ₁) := exp_le_exp.mpr (by linarith)
      have e2 : K * β = (K * h) * (((40 * B ^ 2 * h + 2 * (Λ * r + C * h)) * Λ + 2 * h) * |u|) := by rw [hβ]; ring
      calc (0 + K * β) * exp (K * (2 * h)) = (K * h) * (((40 * B ^ 2 * h + 2 * (Λ * r + C * h)) * Λ + 2 * h) * |u|) *
            exp (K * (2 * h)) := by rw [zero_add, e2]
        _ ≤ ϑ₁ * (((40 * B ^ 2 * h + 2 * (Λ * r + C * h)) * Λ + 2 * h) * |u|) * exp (2 * ϑ₁) := by gcongr
        _ = (a * r + b * h) * |u| := by rw [ha, hb]; ring
        _ ≤ (a * r + b * h₁) * |u| := by gcongr
        _ ≤ ((1 - q₀) / 4 + (1 - q₀) / 4) * |u| := by gcongr
        _ = _ := by ring
    have k3 := (norm_fst_le ((FF h v)^[K] (R, 0) - (FF h v)^[K] (R', 0) - lin u (K * h))).trans (key.trans bound)
    have k4 := hq₀ (K * h) k0 k1
    have e : G h v K R - G h v K R' = ((FF h v)^[K] (R, 0) - (FF h v)^[K] (R', 0) - lin u (K * h)).1 +
        u * cos (√2 * (K * h)) := by simp [G, lin]
    rw [e, ← hu]
    refine (abs_add_le _ _).trans ?_
    rw [Real.norm_eq_abs] at k3
    have : |u * cos (√2 * (K * h))| ≤ |u| * q₀ := by rw [abs_mul]; gcongr
    linarith
  · obtain ⟨a1, a2⟩ := reg R hR j hj.le
    obtain ⟨a3, a4⟩ := reg R' hR' j hj.le
    have b1 := small R hR j hj.le
    have b2 := small R' hR' j hj.le
    have b3 := grow R R' hR hR' j hj.le
    rw [← hu] at b3
    simp only [Function.iterate_succ_apply']
    have s1 := step_diff hB h0 hh' v0 v1' a1 a2 a3 a4
    generalize (FF h v)^[j] (R, 0) = z at *
    generalize (FF h v)^[j] (R', 0) = z' at *
    have et : ((j + 1 : ℕ) : ℝ) * h = j * h + h := by push_cast; ring
    rw [et]
    obtain ⟨t, ht⟩ : ∃ t, t = (j : ℝ) * h := ⟨_, rfl⟩
    rw [← ht]
    have l1 := local_err (g := lin u) (g' := fun t => (2 * (lin u t).2, -(lin u t).1)) (t := t) (h := h) (C := 2 * |u| * h) h0.le
      (lin_deriv u) (fun s hs => (lin_lip u s t).trans (by
        have : |s - t| ≤ h := by rw [abs_of_nonneg (by linarith [hs.1])]; linarith [hs.2]
        gcongr))
    have dQ : |z.2 - z'.2| ≤ ‖z - z'‖ := by have := norm_snd_le (z - z'); simpa using this
    -- the nonlinear part of the field
    have s2 : ‖SturmFlow.field 1 z - SturmFlow.field 1 z' - (2 * (z - z').2, -(z - z').1)‖ ≤
        2 * (Λ * r + C * h) * ‖z - z'‖ := by
      have e : SturmFlow.field 1 z - SturmFlow.field 1 z' - (2 * (z - z').2, -(z - z').1) =
          (0, (z.2 + z'.2) * (z.2 - z'.2)) := by ext <;> simp [SturmFlow.field] <;> ring
      rw [e]
      refine pair_norm_le (by rw [abs_zero]; positivity) ?_
      refine (am ((abs_add_le z.2 z'.2).trans (add_le_add b1 b2)) dQ).trans (le_of_eq (by ring))
    have s3 : ‖((2 * (z - z' - lin u t).2, -(z - z' - lin u t).1) : ℝ × ℝ)‖ ≤ 2 * ‖z - z' - lin u t‖ := by
      have n1 := norm_fst_le (z - z' - lin u t)
      have n2 := norm_snd_le (z - z' - lin u t)
      rw [Real.norm_eq_abs] at n1 n2
      refine pair_norm_le ?_ ?_
      · rw [abs_mul, abs_two]; linarith
      · rw [abs_neg]; linarith [norm_nonneg (z - z' - lin u t)]
    have e : FF h v z - FF h v z' - lin u (t + h) =
        (FF h v z - FF h v z' - (z - z') - h • (SturmFlow.field 1 z - SturmFlow.field 1 z')) +
        h • (SturmFlow.field 1 z - SturmFlow.field 1 z' - (2 * (z - z').2, -(z - z').1)) -
        (lin u (t + h) - lin u t - h • ((2 * (lin u t).2, -(lin u t).1) : ℝ × ℝ)) +
        ((z - z' - lin u t) + h • ((2 * (z - z' - lin u t).2, -(z - z' - lin u t).1) : ℝ × ℝ)) := by
      ext <;> simp <;> ring
    rw [e]
    have nh : ∀ w : ℝ × ℝ, ‖h • w‖ = h * ‖w‖ := fun w => by rw [norm_smul, Real.norm_eq_abs, abs_of_pos h0]
    have t1 : ‖h • (SturmFlow.field 1 z - SturmFlow.field 1 z' - (2 * (z - z').2, -(z - z').1))‖ ≤
        h * (2 * (Λ * r + C * h) * ‖z - z'‖) := by rw [nh]; gcongr
    have t2 : ‖h • ((2 * (z - z' - lin u t).2, -(z - z' - lin u t).1) : ℝ × ℝ)‖ ≤ h * (2 * ‖z - z' - lin u t‖) := by
      rw [nh]; gcongr
    have t3 : 40 * B ^ 2 * h ^ 2 * ‖z - z'‖ + h * (2 * (Λ * r + C * h) * ‖z - z'‖) ≤
        (40 * B ^ 2 * h ^ 2 + 2 * (Λ * r + C * h) * h) * (Λ * |u|) := by
      calc _ = (40 * B ^ 2 * h ^ 2 + 2 * (Λ * r + C * h) * h) * ‖z - z'‖ := by ring
        _ ≤ _ := by gcongr
    refine (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add s1 t1)) l1)) ((norm_add_le _ _).trans (add_le_add le_rfl t2))).trans ?_)
    rw [hβ]
    linarith

end RTS.RadiusMap
