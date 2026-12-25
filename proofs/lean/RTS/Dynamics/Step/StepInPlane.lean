import RTS.Dynamics.Step.LyapunovOneStep
import RTS.Dynamics.Step.ExactKick

/-!
# One exact step in the plane (paper: `lem:apx-reduced`)

With `y/√D = p u + q n` and noise `σ(a u + b n + √τ n')`, one kick and one partial refresh give the
new `(R, Q)` as an explicit function of `(p, q)`, of the noise variables `(a, b, τ, κ)`,
`κ = D/(D-1)`, and of the refresh variables `(a', b', τ')`. The limit map is its value at
`(0, 0, 1, 1)`, `(0, 0, ν²)`.
-/

open Real

namespace RTS.PlanarStep

open RTS.LyapunovStep RTS

section defs
variable (h σ : ℝ)

noncomputable def WW (p q a b τ : ℝ) : ℝ := (-p + σ * a) ^ 2 + (-q + σ * b) ^ 2 + σ ^ 2 * τ
noncomputable def XX (p q a b τ κ : ℝ) : ℝ := (κ * h) ^ 2 * WW σ p q a b τ
noncomputable def yw (p q a b : ℝ) : ℝ := p * (-p + σ * a) + q * (-q + σ * b)
noncomputable def ZD (p q a b τ κ : ℝ) : ℝ :=
  1 + XX h σ p q a b τ κ * a2 (XX h σ p q a b τ κ) +
    κ * h * (-p + σ * a) * a1 (XX h σ p q a b τ κ)
/-- `y·u₁/√D` after the kick. -/
noncomputable def eD (p q a b τ κ : ℝ) : ℝ :=
  (p + κ * h * a1 (XX h σ p q a b τ κ) * yw σ p q a b +
    (κ * h) ^ 2 * a2 (XX h σ p q a b τ κ) * (-p + σ * a) * yw σ p q a b) / ZD h σ p q a b τ κ
end defs

/-- `Q` after a partial refresh of a state with cosine part `Q` and `|P_u x|/√D = q`. -/
noncomputable def refr (Q q a b τ : ℝ) : ℝ :=
  ((1 + a) * Q + b * q) / √((1 + a) ^ 2 + b ^ 2 + τ)

variable {h σ : ℝ}

theorem XX_pos (h0 : 0 < h) (hσ : 0 < σ) {p q a b τ κ : ℝ} (hτ : 0 < τ) (hκ : 0 < κ) :
    0 < XX h σ p q a b τ κ := by unfold XX WW; positivity

theorem cosh_form {x : ℝ} (hx : 0 < x) : 1 + x * a2 x = cosh √x ∧ √x * a1 x = sinh √x := by
  have := (sqrt_pos.mpr hx).ne'
  constructor
  · rw [a2]; field_simp; ring
  · rw [a1]; field_simp

theorem ZD_pos (h0 : 0 < h) (hσ : 0 < σ) {p q a b τ κ : ℝ} (hτ : 0 < τ) (hκ : 0 < κ) :
    0 < ZD h σ p q a b τ κ := by
  have x0 := XX_pos (p := p) (q := q) (a := a) (b := b) h0 hσ hτ hκ
  obtain ⟨e1, e2⟩ := cosh_form x0
  have d0 := sqrt_pos.mpr x0
  have a0 : 0 < a1 (XX h σ p q a b τ κ) := by
    have := sinh_pos_iff.mpr d0; unfold a1; positivity
  have hb : -(κ * h * (-p + σ * a)) ≤ √(XX h σ p q a b τ κ) := by
    refine le_sqrt_of_sq_le ?_
    have : 0 ≤ (κ * h) ^ 2 * ((-q + σ * b) ^ 2 + σ ^ 2 * τ) := by positivity
    unfold XX WW; nlinarith
  have := mul_le_mul_of_nonneg_right hb a0.le
  have := sinh_lt_cosh √(XX h σ p q a b τ κ)
  rw [ZD, e1]; linarith

/-- The limit map is the noiseless value of the exact step. -/
theorem eD_limit (h0 : 0 < h) (hσ : 0 < σ) {R Q : ℝ} (hm : 0 ≤ R - Q ^ 2) :
    eD h σ (pp h Q) √(R - Q ^ 2) 0 0 1 1 = ee h (σ ^ 2 * h ^ 2) R Q := by
  have hx : XX h σ (pp h Q) √(R - Q ^ 2) 0 0 1 1 = xx h (σ ^ 2 * h ^ 2) R Q := by
    have := sq_sqrt hm; have := rr_sub h R Q
    simp only [XX, WW, xx]; nlinarith
  have x0 : 0 < xx h (σ ^ 2 * h ^ 2) R Q := by rw [← hx]; exact XX_pos h0 hσ one_pos one_pos
  have z0 := ZD_pos (p := pp h Q) (q := √(R - Q ^ 2)) (a := 0) (b := 0) h0 hσ one_pos one_pos
  obtain ⟨e1, -⟩ := cosh_form x0
  have hz : ZD h σ (pp h Q) √(R - Q ^ 2) 0 0 1 1 = ZZ h (σ ^ 2 * h ^ 2) R Q := by
    rw [ZD, hx, e1, ZZ]; ring
  rw [hz] at z0
  rw [eD, hz, ee, hx, eq_sub_iff_add_eq, ← add_div, div_eq_iff z0.ne', ZZ, ← e1, yw]
  have := sq_sqrt hm
  have r1 : rr h R Q = R - Q ^ 2 + pp h Q ^ 2 := by linarith [rr_sub h R Q]
  rw [show √(R - Q ^ 2) * (-√(R - Q ^ 2) + σ * 0) = -(R - Q ^ 2) by nlinarith]
  simp only [xx, r1]; ring

section geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "⟪" x ", " y "⟫" => inner ℝ x y

/-- The exact kick with field `D/(D-1) (-y + σ ζ)` over a step `h √D`, in planar variables. `Y` is
`y/√D`, `n` is the unit normal of `u` in the plane, and `N = σ ζ/√D` has the listed components. -/
theorem kick_planar (h0 : 0 < h) (hσ : 0 < σ) {u n Y N : E} (hu : ‖u‖ = 1) (hn : ‖n‖ = 1)
    (hun : ⟪u, n⟫ = 0) {p q a b τ κ : ℝ} (hτ : 0 < τ) (hκ : 0 < κ) (hY : Y = p • u + q • n)
    (ha : ⟪N, u⟫ = σ * a) (hb : ⟪N, n⟫ = σ * b)
    (hN : ‖N‖ ^ 2 = σ ^ 2 * (a ^ 2 + b ^ 2 + τ)) :
    ⟪Y, kick (κ * h * ‖-Y + N‖) (‖-Y + N‖⁻¹ • (-Y + N)) u⟫ = eD h σ p q a b τ κ := by
  have uu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have nn : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  have nu : ⟪n, u⟫ = 0 := by rw [real_inner_comm]; exact hun
  have i1 : ⟪u, -Y + N⟫ = -p + σ * a := by
    rw [hY]; simp only [inner_add_right, inner_neg_right, inner_smul_right, uu, hun]
    rw [real_inner_comm, ha]; ring
  have i2 : ⟪Y, -Y + N⟫ = yw σ p q a b := by
    rw [hY]; simp only [inner_add_right, inner_neg_right, inner_smul_right, inner_add_left,
      inner_smul_left, uu, hun, nn, nu]
    rw [real_inner_comm N u, real_inner_comm N n, ha, hb, yw]; simp; ring
  have i3 : ⟪Y, u⟫ = p := by
    rw [hY]; simp only [inner_add_left, inner_smul_left, uu, nu]; simp
  have hW : ‖-Y + N‖ ^ 2 = WW σ p q a b τ := by
    have yy : ‖Y‖ ^ 2 = p ^ 2 + q ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hY]
      simp only [inner_add_right, inner_smul_right, inner_add_left, inner_smul_left, uu, hun, nn, nu]
      simp; ring
    have yN : ⟪-Y, N⟫ = -(p * (σ * a) + q * (σ * b)) := by
      rw [hY]; simp only [inner_neg_left, inner_add_left, inner_smul_left]
      rw [real_inner_comm N u, real_inner_comm N n, ha, hb]; simp
    rw [norm_add_sq_real, norm_neg, yy, hN, yN, WW]; ring
  have W0 : 0 < ‖-Y + N‖ := by
    have : 0 < ‖-Y + N‖ ^ 2 := by rw [hW]; unfold WW; positivity
    exact lt_of_le_of_ne (norm_nonneg _) fun h => by rw [← h] at this; norm_num at this
  obtain ⟨g, hg⟩ : ∃ g, g = ‖-Y + N‖ := ⟨_, rfl⟩
  rw [← hg] at W0 hW ⊢
  have x0 := XX_pos (p := p) (q := q) (a := a) (b := b) h0 hσ hτ hκ
  have hX : √(XX h σ p q a b τ κ) = κ * h * g := by
    rw [XX, ← hW, ← mul_pow, sqrt_sq (by positivity)]
  obtain ⟨e1, e2⟩ := cosh_form x0
  have k0 : 0 < κ * h := by positivity
  have XE : XX h σ p q a b τ κ = (κ * h) ^ 2 * g ^ 2 := by rw [XX, hW]
  rw [hX] at e1 e2
  have hc : cosh (κ * h * g) - 1 = (κ * h) ^ 2 * g ^ 2 * a2 (XX h σ p q a b τ κ) := by
    rw [← e1, ← XE]; ring
  have hZ : Z (κ * h * g) (g⁻¹ • (-Y + N)) u = ZD h σ p q a b τ κ := by
    rw [Z, inner_smul_right, i1, ← e2, ← e1, ZD]; field_simp
  rw [kick, inner_smul_right, inner_add_right, inner_smul_right, hZ, i3]
  simp only [inner_smul_right, i1, i2]
  rw [hc, ← e2, eD]
  field_simp
  ring

end geometry

section lipschitz

theorem contDiffAt_a1 {x : ℝ} (hx : 0 < x) : ContDiffAt ℝ 1 a1 x :=
  (contDiff_sinh.contDiffAt.comp x (contDiffAt_sqrt hx.ne')).div (contDiffAt_sqrt hx.ne')
    (sqrt_pos.mpr hx).ne'

theorem contDiffAt_a2 {x : ℝ} (hx : 0 < x) : ContDiffAt ℝ 1 a2 x :=
  ((contDiff_cosh.contDiffAt.comp x (contDiffAt_sqrt hx.ne')).sub contDiffAt_const).div
    contDiffAt_id hx.ne'

/-- The kick is Lipschitz in the noise variables, uniformly over bounded states. -/
theorem eD_lip (h0 : 0 < h) (hσ : 0 < σ) (M : ℝ) : ∃ C, 0 ≤ C ∧ ∀ p q a b τ κ : ℝ, |p| ≤ M →
    |q| ≤ M → |a| ≤ 1 / 2 → |b| ≤ 1 / 2 → |τ - 1| ≤ 1 / 2 → |κ - 1| ≤ 1 / 2 →
      |eD h σ p q a b τ κ - eD h σ p q 0 0 1 1| ≤ C * (|a| + |b| + |τ - 1| + |κ - 1|) := by
  let K : Set (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) := Set.Icc (-M) M ×ˢ Set.Icc (-M) M ×ˢ
    Set.Icc (-(1 / 2)) (1 / 2) ×ˢ Set.Icc (-(1 / 2)) (1 / 2) ×ˢ Set.Icc (1 / 2) (3 / 2) ×ˢ
      Set.Icc (1 / 2) (3 / 2)
  have hc : ContDiffOn ℝ 1 (fun v : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ =>
      eD h σ v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2) K := by
    rintro v ⟨-, -, -, -, hτ, hκ⟩
    have hτ : 0 < v.2.2.2.2.1 := by linarith [hτ.1]
    have hκ : 0 < v.2.2.2.2.2 := by linarith [hκ.1]
    have cX : ContDiffAt ℝ 1 (fun v : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ =>
        XX h σ v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2) v := by
      unfold XX WW; fun_prop
    have x0 := XX_pos (p := v.1) (q := v.2.1) (a := v.2.2.1) (b := v.2.2.2.1) h0 hσ hτ hκ
    have c1 := (contDiffAt_a1 x0).comp v cX
    have c2 := (contDiffAt_a2 x0).comp v cX
    simp only [Function.comp_def] at c1 c2
    refine ContDiffAt.contDiffWithinAt ?_
    refine ContDiffAt.div ?_ ?_ (ZD_pos h0 hσ hτ hκ).ne'
    · unfold yw; fun_prop
    · unfold ZD; fun_prop
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))))
  have hV : Convex ℝ K := (convex_Icc _ _).prod ((convex_Icc _ _).prod ((convex_Icc _ _).prod
    ((convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _)))))
  obtain ⟨C, hC⟩ := hc.exists_lipschitzOnWith one_ne_zero hV hK
  refine ⟨C, C.2, fun p q a b τ κ hp hq ha hb hτ hκ => ?_⟩
  rw [abs_le] at hp hq ha hb hτ hκ
  have := hC.dist_le_mul (p, q, a, b, τ, κ) ⟨hp, hq, ha, hb, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩⟩ (p, q, 0, 0, 1, 1) ⟨hp, hq, by norm_num, by norm_num, by norm_num,
      by norm_num⟩
  rw [dist_eq] at this
  refine this.trans (mul_le_mul_of_nonneg_left ?_ C.2)
  simp only [Prod.dist_eq, dist_self, dist_eq, sub_zero]
  have := abs_nonneg a; have := abs_nonneg b; have := abs_nonneg (τ - 1); have := abs_nonneg (κ - 1)
  refine max_le (by positivity) (max_le (by positivity) (max_le (by linarith) (max_le (by linarith)
    (max_le (by linarith) (by linarith)))))

/-- The same for the partial refresh. The limit does not depend on `q`. -/
theorem refr_lip (M T : ℝ) (hT : 0 ≤ T) : ∃ C, 0 ≤ C ∧ ∀ Q Q' q a b τ : ℝ, |Q| ≤ M → |Q'| ≤ M →
    |q| ≤ M → |a| ≤ 1 / 2 → |b| ≤ 1 / 2 → 0 ≤ τ → |τ - T| ≤ 1 →
      |refr Q q a b τ - Q' / √(1 + T)| ≤ C * (|Q - Q'| + |a| + |b| + |τ - T|) := by
  let K : Set (ℝ × ℝ × ℝ × ℝ × ℝ) := Set.Icc (-M) M ×ˢ Set.Icc (-M) M ×ˢ
    Set.Icc (-(1 / 2)) (1 / 2) ×ˢ Set.Icc (-(1 / 2)) (1 / 2) ×ˢ Set.Icc 0 (T + 1)
  have hc : ContDiffOn ℝ 1 (fun v : ℝ × ℝ × ℝ × ℝ × ℝ =>
      refr v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2) K := by
    rintro v ⟨-, -, ha, -, hτ⟩
    have : 0 < 1 + v.2.2.1 := by linarith [ha.1]
    have : 0 < (1 + v.2.2.1) ^ 2 + v.2.2.2.1 ^ 2 + v.2.2.2.2 := by
      have := hτ.1; positivity
    refine ContDiffAt.contDiffWithinAt ?_
    refine ContDiffAt.div (by fun_prop) ?_ (sqrt_pos.mpr this).ne'
    exact ContDiffAt.sqrt (by fun_prop) this.ne'
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod
    (isCompact_Icc.prod isCompact_Icc)))
  have hV : Convex ℝ K := (convex_Icc _ _).prod ((convex_Icc _ _).prod ((convex_Icc _ _).prod
    ((convex_Icc _ _).prod (convex_Icc _ _))))
  obtain ⟨C, hC⟩ := hc.exists_lipschitzOnWith one_ne_zero hV hK
  refine ⟨C, C.2, fun Q Q' q a b τ hQ hQ' hq ha hb hτ0 hτ => ?_⟩
  rw [abs_le] at hQ hQ' hq ha hb hτ
  have := hC.dist_le_mul (Q, q, a, b, τ) ⟨hQ, hq, ha, hb, ⟨hτ0, by linarith⟩⟩
    (Q', q, 0, 0, T) ⟨hQ', hq, by norm_num, by norm_num, ⟨hT, by linarith⟩⟩
  rw [dist_eq] at this
  have e : refr Q' q 0 0 T = Q' / √(1 + T) := by simp [refr]
  simp only [e] at this
  refine this.trans (mul_le_mul_of_nonneg_left ?_ C.2)
  simp only [Prod.dist_eq, dist_self, dist_eq, sub_zero]
  have := abs_nonneg a; have := abs_nonneg b; have := abs_nonneg (τ - T); have := abs_nonneg (Q - Q')
  refine max_le (by linarith) (max_le (by positivity) (max_le (by linarith) (max_le (by linarith)
    (by linarith))))

end lipschitz

end RTS.PlanarStep
