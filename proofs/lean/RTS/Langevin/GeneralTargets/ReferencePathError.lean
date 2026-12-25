import RTS.Langevin.GeneralTargets.ReferenceAgainstLangevin
/-!
# The error of the reference chain along one path (paper: `thm:langevin-general`)

The difference of the Langevin equation and the reference chain after `n` steps is an explicit linear function `Nn` of the increments of the path,
plus an error that a discrete Gronwall inequality controls (`path_err`). For a Brownian path the increments are independent, so `Nn` has size
`h √(n h)`. This is the reason for the error `h²` in the mean square. No probability is used here.
-/
open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal NNReal

namespace RTS.GelErr
open GelOde GelRef GelBm GelPath NearFlow
open GrowRuns (run)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {s : E → E} {M γ h : ℝ}

/-- The constant of one step of the difference. -/
noncomputable def dk (M γ : ℝ) : ℝ := lk M γ √(2 * γ) + 2 * rc M γ + 1 + γ

theorem rc_nonneg (M0 : 0 ≤ M) (g0 : 0 ≤ γ) : 0 ≤ rc M γ := by
  have := one_lc M0
  unfold rc; positivity

theorem dk_nonneg (M0 : 0 ≤ M) (g0 : 0 ≤ γ) : 0 ≤ dk M γ := by
  have := lk_nonneg M0 g0 (sqrt_nonneg (2 * γ))
  have := rc_nonneg M0 g0
  unfold dk; positivity

/-- The sum of the integrals `ic` over the first `n` steps. -/
noncomputable def Sn (w : ℝ → E) (h : ℝ) (n : ℕ) : E := ∑ k ∈ range n, ic w h (k * h)

/-- The sum of the increments over the first `n` steps. -/
noncomputable def Ln (w : ℝ → E) (h : ℝ) (n : ℕ) : E := ∑ k ∈ range n, (w (k * h + h) - w (k * h))

/-- The leading part of the difference: a linear function of the increments of the path. -/
noncomputable def Nn (γ h : ℝ) (w : ℝ → E) (n : ℕ) : E × E :=
  (√(2 * γ) • Sn w h n - (h / 2 * √(1 - exp (-(2 * γ * h))) * (√h)⁻¹) • Ln w h n,
    ((√(2 * γ) * √h - √(1 - exp (-(2 * γ * h)))) * (√h)⁻¹) • Ln w h n - (γ * √(2 * γ)) • Sn w h n)

/-- **The size of the leading part.** -/
theorem Nn_le (g0 : 0 ≤ γ) (h0 : 0 < h) (w : ℝ → E) (n : ℕ) :
    ‖Nn γ h w n‖ ≤ (1 + γ) * √(2 * γ) * (‖Sn w h n‖ + h * ‖Ln w h n‖) := by
  have q0 : 0 < √h := sqrt_pos.mpr h0
  obtain ⟨c, hc⟩ : ∃ c, c = √(2 * γ) := ⟨_, rfl⟩
  obtain ⟨al, ha⟩ : ∃ al, al = √(1 - exp (-(2 * γ * h))) := ⟨_, rfl⟩
  have c0 : 0 ≤ c := hc ▸ sqrt_nonneg _
  have al0 : 0 ≤ al := ha ▸ sqrt_nonneg _
  have t0 : 0 ≤ 2 * γ * h := by positivity
  have cq : c * √h = √(2 * γ * h) := by rw [hc, ← sqrt_mul (by positivity)]
  have al1 : al ≤ c * √h := by
    rw [ha, cq]; exact sqrt_le_sqrt (by linarith [add_one_le_exp (-(2 * γ * h))])
  have d := GelVel.root_diff t0
  rw [← cq, ← ha] at d
  have d1 : c * √h - al ≤ c * γ * h * √h := by
    refine le_of_sq_le_sq (d.trans (le_of_eq ?_)) (by positivity)
    have c2 : c ^ 2 = 2 * γ := by rw [hc, sq_sqrt (by positivity)]
    have h2 : √h ^ 2 = h := sq_sqrt h0.le
    calc (2 * γ * h) ^ 3 / 4 = (2 * γ) * γ ^ 2 * h ^ 2 * h := by ring
      _ = (c * γ * h * √h) ^ 2 := by rw [mul_pow, h2, mul_pow, mul_pow, c2]
  have S0 := norm_nonneg (Sn w h n)
  have L0 := norm_nonneg (Ln w h n)
  have u1 : ‖(h / 2 * al * (√h)⁻¹) • Ln w h n‖ ≤ h / 2 * c * ‖Ln w h n‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_right ?_ L0
    rw [← div_eq_mul_inv, div_le_iff₀ q0]
    nlinarith [mul_le_mul_of_nonneg_left al1 (by positivity : 0 ≤ h / 2)]
  have u2 : ‖((c * √h - al) * (√h)⁻¹) • Ln w h n‖ ≤ c * γ * h * ‖Ln w h n‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith) (by positivity))]
    refine mul_le_mul_of_nonneg_right ?_ L0
    rw [← div_eq_mul_inv, div_le_iff₀ q0]; exact d1
  have u3 : ‖c • Sn w h n‖ = c * ‖Sn w h n‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg c0]
  have u4 : ‖(γ * c) • Sn w h n‖ = γ * c * ‖Sn w h n‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have p1 : 0 ≤ c * ‖Sn w h n‖ := by positivity
  have p2 : 0 ≤ c * (h * ‖Ln w h n‖) := by positivity
  rw [Nn, ← hc, ← ha]
  refine max_le ?_ ?_
  · refine (norm_sub_le _ _).trans ?_
    rw [u3]
    nlinarith [mul_nonneg g0 p1, mul_nonneg g0 p2]
  · refine (norm_sub_le _ _).trans ?_
    rw [u4]
    nlinarith

variable [FiniteDimensional ℝ E]

/-- **One step of the difference** between the Langevin equation and the reference chain. -/
theorem diff_step (H : Fld s M) (g0 : 0 ≤ γ) (h0 : 0 < h) (h1 : h ≤ 1) {w x v : ℝ → E} (S : Sol s γ √(2 * γ) w x v) (cw : Continuous w)
    (n : ℕ) (z : E × E) :
    ‖((x (n * h + h), v (n * h + h)) - ref s γ h z (nz h w n) - Nn γ h w (n + 1)) - ((x (n * h), v (n * h)) - z - Nn γ h w n)‖ ≤
      dk M γ * h * (‖(x (n * h), v (n * h)) - z‖ + h * (‖z.2‖ + ‖s z.1‖ + ‖nz h w n‖) + ib w h (n * h)) := by
  have M0 := H.M0
  have q0 : 0 < √h := sqrt_pos.mpr h0
  obtain ⟨c, hc⟩ : ∃ c, c = √(2 * γ) := ⟨_, rfl⟩
  obtain ⟨al, ha⟩ : ∃ al, al = √(1 - exp (-(2 * γ * h))) := ⟨_, rfl⟩
  have c0 : 0 ≤ c := hc ▸ sqrt_nonneg _
  rw [← hc] at S
  obtain ⟨a1, a2⟩ := lang_step H g0 c0 S cw (by positivity : (0 : ℝ) ≤ n * h) h0.le h1 z
  obtain ⟨b2, b1⟩ := ref_step H g0 h0.le h1 z (nz h w n)
  rw [← ha] at b2
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = nz h w n := ⟨_, rfl⟩
  obtain ⟨z', hz⟩ : ∃ z', z' = ref s γ h z ζ := ⟨_, rfl⟩
  have wi : w (n * h + h) - w (n * h) = √h • ζ := by rw [hζ, nz, smul_smul, mul_inv_cancel₀ q0.ne', one_smul]
  rw [← hζ, ← hz] at b1 b2 ⊢
  rw [wi] at a2
  have r1 := rc_nonneg M0 g0
  have l1 := lk_nonneg M0 g0 c0
  have β0 := ib_nonneg w h0.le (n * h)
  have δ0 := norm_nonneg ((x (n * h), v (n * h)) - z)
  obtain ⟨V, hV⟩ : ∃ V, V = ‖z.2‖ := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = ‖s z.1‖ := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ‖ζ‖ := ⟨_, rfl⟩
  have V0 : 0 ≤ V := hV ▸ norm_nonneg _
  have R0 : 0 ≤ R := hR ▸ norm_nonneg _
  have Z0 : 0 ≤ Z := hZ ▸ norm_nonneg _
  have dS : Sn w h (n + 1) = Sn w h n + ic w h (n * h) := sum_range_succ _ _
  have dL : Ln w h (n + 1) = Ln w h n + √h • ζ := by rw [← wi]; exact sum_range_succ _ _
  obtain ⟨I, hI⟩ : ∃ I, I = ic w h (n * h) := ⟨_, rfl⟩
  rw [← hI] at a1 a2 dS
  have Dk : dk M γ = lk M γ c + 2 * rc M γ + 1 + γ := by rw [dk, hc]
  rw [Nn, Nn, dS, dL, ← hc, ← ha, Dk, ← hV, ← hR, ← hZ]
  rw [← hV, ← hR] at a1 a2
  rw [← hV, ← hR, ← hZ] at b1 b2
  have k1 : √h * (√h)⁻¹ = 1 := mul_inv_cancel₀ q0.ne'
  have hZ0 : 0 ≤ h * Z := by positivity
  obtain ⟨T, hT⟩ : ∃ T, T = ‖(x (n * h), v (n * h)) - z‖ + h * (V + R + Z) + ib w h (n * h) := ⟨_, rfl⟩
  have t1 : lk M γ c * h * (‖(x (n * h), v (n * h)) - z‖ + h * (V + R) + ib w h (n * h)) ≤ lk M γ c * h * T := by
    have : h * (V + R) ≤ h * (V + R + Z) := mul_le_mul_of_nonneg_left (by linarith) h0.le
    exact mul_le_mul_of_nonneg_left (by rw [hT]; linarith) (by positivity)
  have t2 : h * (V + R + Z) ≤ T := by rw [hT]; linarith
  have t3 : rc M γ * h ^ 2 * (V + R + Z) ≤ rc M γ * h * T := by
    calc _ = rc M γ * h * (h * (V + R + Z)) := by ring
      _ ≤ _ := by gcongr
  have T0 : 0 ≤ T := le_trans (by positivity) t2
  rw [← hT]
  have p1 : 0 ≤ rc M γ * h * T := by positivity
  have p2 : 0 ≤ h * T := by positivity
  refine max_le ?_ ?_
  · -- the positions
    have e : (((x (n * h + h), v (n * h + h)) - z' - (c • (Sn w h n + I) - (h / 2 * al * (√h)⁻¹) • (Ln w h n + √h • ζ),
        ((c * √h - al) * (√h)⁻¹) • (Ln w h n + √h • ζ) - (γ * c) • (Sn w h n + I))) - ((x (n * h), v (n * h)) - z -
          (c • Sn w h n - (h / 2 * al * (√h)⁻¹) • Ln w h n, ((c * √h - al) * (√h)⁻¹) • Ln w h n - (γ * c) • Sn w h n))).1 =
        (x (n * h + h) - (x (n * h) + h • z.2 + c • I)) - (z'.1 - (z.1 + (h / 2) • (z.2 + z'.2))) -
          (h / 2) • (z'.2 - (z.2 + h • s z.1 - (γ * h) • z.2 + al • ζ)) - (h / 2) • (h • s z.1 - (γ * h) • z.2) := by
      have k2 : (h / 2 * al * (√h)⁻¹) • √h • ζ = (h / 2 * al) • ζ := by rw [smul_smul, mul_assoc, mul_comm (√h)⁻¹, k1, mul_one]
      simp only [Prod.fst_sub, smul_add, k2]; module
    rw [e]
    have n1 : ‖(h / 2) • (z'.2 - (z.2 + h • s z.1 - (γ * h) • z.2 + al • ζ))‖ ≤ rc M γ * h * T := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have := mul_le_mul (by linarith : h / 2 ≤ 1) (b2.trans t3) (norm_nonneg _) zero_le_one
      linarith
    have n2 : ‖(h / 2) • (h • s z.1 - (γ * h) • z.2)‖ ≤ (1 + γ) * (h * T) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have a : ‖h • s z.1 - (γ * h) • z.2‖ ≤ h * R + γ * h * V := (norm_sub_le _ _).trans (by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos h0, abs_of_nonneg (by positivity), ← hV, ← hR])
      have b : h * R + γ * h * V ≤ (1 + γ) * T := by
        have x1 : h * R ≤ T := le_trans (by nlinarith) t2
        have x2 : h * V ≤ T := le_trans (by nlinarith) t2
        nlinarith [mul_le_mul_of_nonneg_left x2 g0]
      calc _ ≤ h / 2 * ((1 + γ) * T) := by gcongr; exact a.trans b
        _ ≤ _ := by nlinarith [mul_nonneg g0 p2]
    have := (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add (a1.trans t1) (b1.trans t3))) n1)) n2)
    refine this.trans (le_of_eq ?_)
    ring
  · -- the velocities
    have e : (((x (n * h + h), v (n * h + h)) - z' - (c • (Sn w h n + I) - (h / 2 * al * (√h)⁻¹) • (Ln w h n + √h • ζ),
        ((c * √h - al) * (√h)⁻¹) • (Ln w h n + √h • ζ) - (γ * c) • (Sn w h n + I))) - ((x (n * h), v (n * h)) - z -
          (c • Sn w h n - (h / 2 * al * (√h)⁻¹) • Ln w h n, ((c * √h - al) * (√h)⁻¹) • Ln w h n - (γ * c) • Sn w h n))).2 =
        (v (n * h + h) - (v (n * h) + h • (s z.1 - γ • z.2) + c • √h • ζ - (γ * c) • I)) -
          (z'.2 - (z.2 + h • s z.1 - (γ * h) • z.2 + al • ζ)) := by
      have k2 : ((c * √h - al) * (√h)⁻¹) • √h • ζ = (c * √h - al) • ζ := by rw [smul_smul, mul_assoc, mul_comm (√h)⁻¹, k1, mul_one]
      simp only [Prod.snd_sub, smul_add, k2]; module
    rw [e]
    refine ((norm_sub_le _ _).trans (add_le_add (a2.trans t1) (b2.trans t3))).trans ?_
    nlinarith [mul_nonneg g0 p2]

/-- A discrete Gronwall inequality with a sum. -/
theorem gron {a g : ℕ → ℝ} {q : ℝ} (q0 : 0 ≤ q) (g0 : ∀ k, 0 ≤ g k) (h : ∀ n, a (n + 1) ≤ (1 + q) * a n + g n) (a0 : a 0 ≤ 0) (n : ℕ) :
    a n ≤ exp (q * n) * ∑ k ∈ range n, g k := by
  induction n with
  | zero => simpa using a0
  | succ n ih =>
    have e : exp (q * (n + 1 : ℕ)) = exp q * exp (q * n) := by rw [← exp_add]; push_cast; ring_nf
    have b := add_one_le_exp q
    have s0 : 0 ≤ ∑ k ∈ range n, g k := sum_nonneg fun k _ => g0 k
    have o : 1 ≤ exp q * exp (q * n) := by rw [← exp_add]; exact one_le_exp (by positivity)
    rw [sum_range_succ, e, mul_add]
    refine (h n).trans (add_le_add ?_ (le_mul_of_one_le_left (g0 n) o))
    calc (1 + q) * a n ≤ (1 + q) * (exp (q * n) * ∑ k ∈ range n, g k) := mul_le_mul_of_nonneg_left ih (by linarith)
      _ ≤ exp q * (exp (q * n) * ∑ k ∈ range n, g k) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring

/-- The square of the terms that enter the error in step `k`: the sums of the increments, the chain and the noise. -/
noncomputable def Jn (s : E → E) (γ h : ℝ) (w : ℝ → E) (z₀ : E × E) (k : ℕ) : ℝ :=
  (‖Sn w h k‖ + h * ‖Ln w h k‖) ^ 2 +
    (h * (‖(run (ref s γ h) z₀ (nz h w) k).2‖ + ‖s (run (ref s γ h) z₀ (nz h w) k).1‖ + ‖nz h w k‖)) ^ 2 + ib w h (k * h) ^ 2

omit [FiniteDimensional ℝ E] in
theorem Jn_nonneg (w : ℝ → E) (z₀ : E × E) (k : ℕ) : 0 ≤ Jn s γ h w z₀ k := by unfold Jn; positivity

/-- The factor of the leading part in the error. -/
noncomputable def Ga (γ : ℝ) : ℝ := 1 + ((1 + γ) * √(2 * γ)) ^ 2

/-- **The error along one path.** The solution of the Langevin equation and the reference chain have the same start. -/
theorem path_err (H : Fld s M) (g0 : 0 ≤ γ) (h0 : 0 < h) (h1 : h ≤ 1) {w x v : ℝ → E} (S : Sol s γ √(2 * γ) w x v) (cw : Continuous w)
    (n : ℕ) :
    ‖(x (n * h), v (n * h)) - run (ref s γ h) (x 0, v 0) (nz h w) n‖ ^ 2 ≤ 6 * Ga γ * (Jn s γ h w (x 0, v 0) n +
      exp (2 * (dk M γ * (n * h))) * dk M γ ^ 2 * (n * h ^ 2) * ∑ k ∈ range n, Jn s γ h w (x 0, v 0) k) := by
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = run (ref s γ h) (x 0, v 0) (nz h w) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = dk M γ := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = (1 + γ) * √(2 * γ) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℕ → ℝ, P = fun k => ‖Sn w h k‖ + h * ‖Ln w h k‖ := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℕ → ℝ, r = fun k => h * (‖(Z k).2‖ + ‖s (Z k).1‖ + ‖nz h w k‖) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℝ, β = fun k : ℕ => ib w h (k * h) := ⟨_, rfl⟩
  have d0 : 0 ≤ d := hd ▸ dk_nonneg H.M0 g0
  have G0 : 0 ≤ G := by rw [hG]; positivity
  have P0 : ∀ k, 0 ≤ P k := fun k => by rw [hP]; positivity
  have r0 : ∀ k, 0 ≤ r k := fun k => by rw [hr]; positivity
  have β0 : ∀ k, 0 ≤ β k := fun k => by rw [hβ]; exact ib_nonneg w h0.le _
  have J : ∀ k, Jn s γ h w (x 0, v 0) k = P k ^ 2 + r k ^ 2 + β k ^ 2 := fun k => by rw [Jn, hP, hr, hβ, hZ]
  have N : ∀ k, ‖Nn γ h w k‖ ≤ G * P k := fun k => by rw [hG, hP]; exact Nn_le g0 h0 w k
  have Ga1 : Ga γ = 1 + G ^ 2 := by rw [Ga, hG]
  obtain ⟨D, hD⟩ : ∃ D : ℕ → ℝ, D = fun k : ℕ => ‖(x (k * h), v (k * h)) - Z k - Nn γ h w k‖ := ⟨_, rfl⟩
  have tri : ∀ k : ℕ, ‖(x (k * h), v (k * h)) - Z k‖ ≤ D k + G * P k := fun k => by
    have := norm_add_le ((x (k * h), v (k * h)) - Z k - Nn γ h w k) (Nn γ h w k)
    rw [sub_add_cancel] at this
    rw [hD]; exact this.trans (add_le_add_right (N k) _)
  have st : ∀ k, D (k + 1) ≤ (1 + d * h) * D k + d * h * (G * P k + r k + β k) := fun k => by
    have a := diff_step H g0 h0 h1 S cw k (Z k)
    have e : ((k + 1 : ℕ) : ℝ) * h = k * h + h := by push_cast; ring
    have e2 : Z (k + 1) = ref s γ h (Z k) (nz h w k) := by rw [hZ]; rfl
    have b := norm_le_insert' ((x (k * h + h), v (k * h + h)) - ref s γ h (Z k) (nz h w k) - Nn γ h w (k + 1))
      ((x (k * h), v (k * h)) - Z k - Nn γ h w k)
    have t := tri k
    rw [← hd] at a
    have c : D (k + 1) ≤ D k + d * h * (‖(x (k * h), v (k * h)) - Z k‖ + r k + β k) := by
      rw [hD, hr, hβ]; simp only [e, e2]; exact b.trans (add_le_add_right a _)
    have m := mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ d * h)
    nlinarith
  have D0 : D 0 ≤ 0 := by
    rw [hD, hZ]
    simp [Nn, Sn, Ln, run]
  have g := gron (by positivity : 0 ≤ d * h) (fun k => by have := P0 k; have := r0 k; have := β0 k; positivity) st D0 n
  have cs : (∑ k ∈ range n, d * h * (G * P k + r k + β k)) ^ 2 ≤ n * ((d * h) ^ 2 * (3 * (1 + G ^ 2)) * ∑ k ∈ range n, (P k ^ 2 + r k ^ 2 + β k ^ 2)) := by
    refine (sq_sum_le_card_mul_sum_sq).trans ?_
    rw [card_range]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
    rw [mul_sum]
    refine sum_le_sum fun k _ => ?_
    have q : (G * P k + r k + β k) ^ 2 ≤ 3 * (1 + G ^ 2) * (P k ^ 2 + r k ^ 2 + β k ^ 2) := by
      nlinarith [sq_nonneg (G * P k - r k), sq_nonneg (G * P k - β k), sq_nonneg (r k - β k), mul_nonneg (sq_nonneg G) (sq_nonneg (r k)),
        mul_nonneg (sq_nonneg G) (sq_nonneg (β k)), sq_nonneg (P k)]
    calc _ = (d * h) ^ 2 * (G * P k + r k + β k) ^ 2 := by ring
      _ ≤ (d * h) ^ 2 * (3 * (1 + G ^ 2) * (P k ^ 2 + r k ^ 2 + β k ^ 2)) := by gcongr
      _ = _ := by ring
  have Dn0 : 0 ≤ D n := by rw [hD]; positivity
  have D2 : D n ^ 2 ≤ exp (2 * (d * (n * h))) * (n * ((d * h) ^ 2 * (3 * (1 + G ^ 2)) * ∑ k ∈ range n, (P k ^ 2 + r k ^ 2 + β k ^ 2))) := by
    have a := pow_le_pow_left₀ Dn0 g 2
    have e : exp (d * h * n) ^ 2 = exp (2 * (d * (n * h))) := by rw [← exp_nat_mul]; congr 1; push_cast; ring
    rw [mul_pow, e] at a
    exact a.trans (mul_le_mul_of_nonneg_left cs (exp_pos _).le)
  have f := pow_le_pow_left₀ (norm_nonneg _) (tri n) 2
  have f2 : (D n + G * P n) ^ 2 ≤ 2 * D n ^ 2 + 2 * G ^ 2 * P n ^ 2 := by nlinarith [sq_nonneg (D n - G * P n)]
  simp only [J]
  rw [← hZ, ← hd, Ga1]
  refine (f.trans f2).trans ?_
  have g2 : 2 * G ^ 2 * P n ^ 2 ≤ 6 * (1 + G ^ 2) * (P n ^ 2 + r n ^ 2 + β n ^ 2) := by
    nlinarith [mul_nonneg (sq_nonneg G) (sq_nonneg (r n)), mul_nonneg (sq_nonneg G) (sq_nonneg (β n)), sq_nonneg (P n), sq_nonneg (r n),
      sq_nonneg (β n), mul_nonneg (sq_nonneg G) (sq_nonneg (P n))]
  have e : 6 * (1 + G ^ 2) * (P n ^ 2 + r n ^ 2 + β n ^ 2 + exp (2 * (d * (n * h))) * d ^ 2 * (n * h ^ 2) *
      ∑ k ∈ range n, (P k ^ 2 + r k ^ 2 + β k ^ 2)) = 6 * (1 + G ^ 2) * (P n ^ 2 + r n ^ 2 + β n ^ 2) +
      2 * (exp (2 * (d * (n * h))) * (n * ((d * h) ^ 2 * (3 * (1 + G ^ 2)) * ∑ k ∈ range n, (P k ^ 2 + r k ^ 2 + β k ^ 2)))) := by ring
  rw [e]
  linarith

end RTS.GelErr
