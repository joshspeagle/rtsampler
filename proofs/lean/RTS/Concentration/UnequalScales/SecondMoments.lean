import RTS.Concentration.UniformStep.KickCoefficients

/-!
# The recursion of the second moments for unequal curvatures

This file belongs to `prop:f-unequal-steps`, the bias of the steps for unequal curvatures, in the second online appendix of the constant-speed
paper. The target is normal with finitely many curvatures `l g = ω g ^ 2`, and the fraction of the coordinates with this curvature tends to `p g`.
In high dimension a step of the sampler with normal errors `σ ζ`, `σ ^ 2 h = 2 γn`, and a partial refresh with friction `γr` change the group averages
`a = |x|² / D`, `b = ⟨x, v⟩ / D`, `c = |v|² / D` of all groups by a fixed map, `next`.

* `next_eq`: the map moves a point by `h * drift`, with a function `drift` that is smooth near `h = 0`,
* `sum_next`: the map keeps `∑ c = 1`, the constant speed,
* `drift_start`: the moments `start` of the equilibrium are a rest point of the limit `h = 0`,
* `strict_drift`: the derivative `lin` of the drift at this point.
-/

open Filter Topology Set
open RTS.DstarSmooth (S At Bt Zt contDiff_S S_at_zero S_one S_two)
open RTS.LyapunovStep (a1 a2)

namespace RTS.UnequalScales

variable {ι : Type*} [Fintype ι]

/-- Finitely many groups of coordinates with the curvatures `l g` and the fractions `p g`, and the frictions `γn` of the noise and `γr` of the partial
refreshes. At least one of the two frictions is positive. -/
structure Groups (ι : Type*) [Fintype ι] where
  /-- the curvature of a group, `ω ^ 2` -/
  l : ι → ℝ
  /-- the fraction of the coordinates that belong to a group -/
  p : ι → ℝ
  /-- the friction of the noise -/
  γn : ℝ
  /-- the friction of the partial refreshes -/
  γr : ℝ
  l_pos : ∀ g, 0 < l g
  p_pos : ∀ g, 0 < p g
  p_sum : ∑ g, p g = 1
  γn_nonneg : 0 ≤ γn
  γr_nonneg : 0 ≤ γr
  γ_pos : 0 < γn + γr

/-- The averages `|x|² / D`, `⟨x, v⟩ / D`, `|v|² / D` over the coordinates of every group. -/
abbrev Moments (ι : Type*) := (ι → ℝ) × (ι → ℝ) × (ι → ℝ)

variable (m : Groups ι)

/-! ### One step and one partial refresh -/

/-- `|y|² / D` for the midpoint `y = x + (h/2) v`. The argument is `q = (h, a, b, c)`. -/
noncomputable def midA (q : ℝ × Moments ι) (g : ι) : ℝ := q.2.1 g + q.1 * q.2.2.1 g + q.1 ^ 2 / 4 * q.2.2.2 g
/-- `⟨y, v⟩ / D` for the midpoint. -/
noncomputable def midB (q : ℝ × Moments ι) (g : ι) : ℝ := q.2.2.1 g + q.1 / 2 * q.2.2.2 g
/-- `|Λ y|² / D`, the squared size of the score. -/
noncomputable def force (q : ℝ × Moments ι) : ℝ := ∑ g, m.l g ^ 2 * midA q g
/-- `⟨Λ y, v⟩ / D`. -/
noncomputable def power (q : ℝ × Moments ι) : ℝ := ∑ g, m.l g * midB q g
/-- The squared size `h² (|Λ y|² / D + σ²)` of the kick. -/
noncomputable def kick (q : ℝ × Moments ι) : ℝ := q.1 * (q.1 * force m q + 2 * m.γn)
/-- The inner product of the velocity with the kick. -/
noncomputable def tilt (q : ℝ × Moments ι) : ℝ := -(q.1 * power m q)
/-- The coefficient of the old velocity in the turn. -/
noncomputable def al (q : ℝ × Moments ι) : ℝ := At (tilt m q) (kick m q)
/-- The coefficient of the kick in the turn. -/
noncomputable def be (q : ℝ × Moments ι) : ℝ := Bt (tilt m q) (kick m q)
/-- `⟨y, v'⟩ / D` after the turn. -/
noncomputable def turnB (q : ℝ × Moments ι) (g : ι) : ℝ := al m q * midB q g - q.1 * be m q * (m.l g * midA q g)
/-- `|v'|² / D` after the turn. -/
noncomputable def turnC (q : ℝ × Moments ι) (g : ι) : ℝ :=
  al m q ^ 2 * q.2.2.2 g - 2 * al m q * (q.1 * be m q) * (m.l g * midB q g) + (q.1 * be m q) ^ 2 * (m.l g ^ 2 * midA q g) +
    2 * m.γn * q.1 * be m q ^ 2 * m.p g
/-- The factor `(1 + 2 γr h) ^ (-1/2)` of the partial refresh. -/
noncomputable def shrink (h : ℝ) : ℝ := (√(1 + 2 * m.γr * h))⁻¹

/-- The group averages after one step of size `h` and a partial refresh. -/
noncomputable def next (h : ℝ) (z : Moments ι) : Moments ι :=
  (fun g => midA (h, z) g + h * turnB m (h, z) g + h ^ 2 / 4 * turnC m (h, z) g,
    fun g => shrink m h * (turnB m (h, z) g + h / 2 * turnC m (h, z) g),
    fun g => shrink m h ^ 2 * (turnC m (h, z) g + 2 * m.γr * h * m.p g))

/-- The group averages in equilibrium. -/
noncomputable def start : Moments ι := (fun g => m.p g / m.l g, fun _ => 0, m.p)

/-! ### The form of a small step -/

/-- `(Z - 1) / h` for the normalizer `Z` of the turn. -/
noncomputable def zeta (q : ℝ × Moments ι) : ℝ := (q.1 * force m q + 2 * m.γn) * S 2 (kick m q) - power m q * S 1 (kick m q)
/-- `(1 - al) / h`. -/
noncomputable def al1 (q : ℝ × Moments ι) : ℝ := zeta m q * al m q
/-- The change of `|v|² / D` in the turn, divided by `h`. -/
noncomputable def c1 (q : ℝ × Moments ι) (g : ι) : ℝ :=
  -2 * al1 m q * q.2.2.2 g + q.1 * al1 m q ^ 2 * q.2.2.2 g - 2 * al m q * be m q * (m.l g * midB q g) +
    q.1 * be m q ^ 2 * (m.l g ^ 2 * midA q g) + 2 * m.γn * be m q ^ 2 * m.p g
/-- The change of `⟨x, v⟩ / D` in the step, divided by `h`. -/
noncomputable def b1 (q : ℝ × Moments ι) (g : ι) : ℝ :=
  (q.2.2.2 g + turnC m q g) / 2 - al1 m q * midB q g - be m q * (m.l g * midA q g)
/-- `(1 - shrink) / h`. -/
noncomputable def shrink1 (h : ℝ) : ℝ := 2 * m.γr * shrink m h * (√(1 + 2 * m.γr * h) + 1)⁻¹

/-- The change of the group averages in one step and one refresh, divided by `h`. -/
noncomputable def drift (q : ℝ × Moments ι) : Moments ι :=
  (fun g => q.2.2.1 g + q.1 / 4 * q.2.2.2 g + turnB m q g + q.1 / 4 * turnC m q g,
    fun g => b1 m q g - shrink1 m q.1 * (q.2.2.1 g + q.1 * b1 m q g),
    fun g => c1 m q g + 2 * m.γr * shrink m q.1 ^ 2 * (m.p g - turnC m q g))

theorem Zt_eq (q : ℝ × Moments ι) : Zt (tilt m q) (kick m q) = 1 + q.1 * zeta m q := by
  unfold Zt tilt zeta; rw [show kick m q = q.1 * (q.1 * force m q + 2 * m.γn) from rfl]; ring

variable {m}

theorem al_mul {q : ℝ × Moments ι} (hZ : Zt (tilt m q) (kick m q) ≠ 0) : al m q * Zt (tilt m q) (kick m q) = 1 := inv_mul_cancel₀ hZ

theorem al_eq {q : ℝ × Moments ι} (hZ : Zt (tilt m q) (kick m q) ≠ 0) : al m q = 1 - q.1 * al1 m q := by
  have := al_mul hZ
  rw [Zt_eq] at this
  unfold al1; linear_combination this

theorem root_pos {h : ℝ} (h0 : 0 ≤ h) : 0 < 1 + 2 * m.γr * h := by have := m.γr_nonneg; positivity

theorem shrink_sq {h : ℝ} (h0 : 0 ≤ h) : shrink m h ^ 2 * (1 + 2 * m.γr * h) = 1 := by
  have := root_pos (m := m) h0
  rw [shrink, inv_pow, Real.sq_sqrt this.le, inv_mul_cancel₀ this.ne']

theorem shrink_eq {h : ℝ} (h0 : 0 ≤ h) : shrink m h = 1 - h * shrink1 m h := by
  have p := root_pos (m := m) h0
  have s := Real.sqrt_pos.mpr p
  have e := Real.sq_sqrt p.le
  rw [shrink1, shrink]
  obtain ⟨r, hr⟩ : ∃ r, r = √(1 + 2 * m.γr * h) := ⟨_, rfl⟩
  rw [← hr] at s e ⊢
  have : (r + 1) ≠ 0 := by positivity
  field_simp
  linear_combination -e

theorem turnC_eq {q : ℝ × Moments ι} (hZ : Zt (tilt m q) (kick m q) ≠ 0) (g : ι) : turnC m q g = q.2.2.2 g + q.1 * c1 m q g := by
  unfold turnC c1
  linear_combination (al m q + 1 - q.1 * al1 m q) * q.2.2.2 g * al_eq hZ

/-- **One pass is a small step.** -/
theorem next_eq {h : ℝ} (h0 : 0 ≤ h) {z : Moments ι} (hZ : Zt (tilt m (h, z)) (kick m (h, z)) ≠ 0) :
    next m h z = z + h • drift m (h, z) := by
  refine Prod.ext (funext fun g => ?_) (Prod.ext (funext fun g => ?_) (funext fun g => ?_))
  · change midA (h, z) g + h * turnB m (h, z) g + h ^ 2 / 4 * turnC m (h, z) g =
      z.1 g + h * (z.2.1 g + h / 4 * z.2.2 g + turnB m (h, z) g + h / 4 * turnC m (h, z) g)
    unfold midA; ring
  · change shrink m h * (turnB m (h, z) g + h / 2 * turnC m (h, z) g) =
      z.2.1 g + h * (b1 m (h, z) g - shrink1 m h * (z.2.1 g + h * b1 m (h, z) g))
    have e : turnB m (h, z) g + h / 2 * turnC m (h, z) g = z.2.1 g + h * b1 m (h, z) g := by
      rw [turnB, al_eq hZ, b1, midB]; ring
    rw [e, shrink_eq h0]; ring
  · change shrink m h ^ 2 * (turnC m (h, z) g + 2 * m.γr * h * m.p g) =
      z.2.2 g + h * (c1 m (h, z) g + 2 * m.γr * shrink m h ^ 2 * (m.p g - turnC m (h, z) g))
    have e : turnC m (h, z) g = z.2.2 g + h * c1 m (h, z) g := turnC_eq hZ g
    linear_combination turnC m (h, z) g * shrink_sq (m := m) h0 + e

/-! ### The speed is constant -/

/-- The turn is a rotation or a boost of the unit sphere, so the new velocity has the old speed. -/
theorem kick_identity {w x : ℝ} (x0 : 0 < x) (hZ : Zt w x ≠ 0) : At w x ^ 2 + 2 * At w x * Bt w x * w + Bt w x ^ 2 * x = 1 := by
  have e : S 1 x ^ 2 = 2 * S 2 x + x * S 2 x ^ 2 := by
    rw [S_one x0, S_two x0, a1, a2]
    have s := Real.sqrt_pos.mpr x0
    have e := Real.sq_sqrt x0.le
    have c := Real.cosh_sq (√x)
    rw [div_pow, e]; field_simp; linear_combination -c
  have a : At w x * Zt w x = 1 := inv_mul_cancel₀ hZ
  have b : Bt w x = (S 1 x + S 2 x * w) * At w x := rfl
  rw [b]
  have k : 1 + 2 * (S 1 x + S 2 x * w) * w + (S 1 x + S 2 x * w) ^ 2 * x = Zt w x ^ 2 := by
    rw [Zt]; linear_combination (x - w ^ 2) * e
  linear_combination At w x ^ 2 * k + (At w x * Zt w x + 1) * a

theorem sum_turnC {q : ℝ × Moments ι} (hc : ∑ g, q.2.2.2 g = 1) (x0 : 0 < kick m q) (hZ : Zt (tilt m q) (kick m q) ≠ 0) :
    ∑ g, turnC m q g = 1 := by
  have e : ∑ g, turnC m q g = al m q ^ 2 * ∑ g, q.2.2.2 g - 2 * al m q * (q.1 * be m q) * power m q + (q.1 * be m q) ^ 2 * force m q +
      2 * m.γn * q.1 * be m q ^ 2 * ∑ g, m.p g := by
    unfold turnC power force
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  have k : al m q ^ 2 + 2 * al m q * be m q * tilt m q + be m q ^ 2 * kick m q = 1 := kick_identity x0 hZ
  simp only [tilt, kick] at k
  rw [e, hc, m.p_sum]; linear_combination k

/-- **The map keeps the speed.** -/
theorem sum_next {h : ℝ} (h0 : 0 ≤ h) {z : Moments ι} (hc : ∑ g, z.2.2 g = 1) (x0 : 0 < kick m (h, z))
    (hZ : Zt (tilt m (h, z)) (kick m (h, z)) ≠ 0) : ∑ g, (next m h z).2.2 g = 1 := by
  change ∑ g, shrink m h ^ 2 * (turnC m (h, z) g + 2 * m.γr * h * m.p g) = 1
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, sum_turnC hc x0 hZ, m.p_sum]
  linear_combination shrink_sq (m := m) h0

/-! ### The limit of small steps -/

theorem S_one_zero : S 1 0 = 1 := by rw [S_at_zero]; simp
theorem S_two_zero : S 2 0 = 1 / 2 := by rw [S_at_zero]; norm_num [Nat.factorial]

variable (m) in
/-- The differential equation of the group averages in the limit of small steps. -/
theorem drift_zero (z : Moments ι) : drift m (0, z) = (fun g => 2 * z.2.1 g,
    fun g => z.2.2 g - (m.γn - ∑ k, m.l k * z.2.1 k) * z.2.1 g - m.l g * z.1 g - m.γr * z.2.1 g,
    fun g => -2 * (m.γn - ∑ k, m.l k * z.2.1 k) * z.2.2 g - 2 * m.l g * z.2.1 g + 2 * m.γn * m.p g + 2 * m.γr * (m.p g - z.2.2 g)) := by
  have k0 : kick m (0, z) = 0 := by simp [kick]
  have t0 : tilt m (0, z) = 0 := by simp [tilt]
  have p0 : power m (0, z) = ∑ k, m.l k * z.2.1 k := by simp [power, midB]
  have A0 : al m (0, z) = 1 := by rw [al, k0, t0]; simp [At, Zt]
  have B0 : be m (0, z) = 1 := by rw [be, k0, t0]; simp [Bt, Zt, S_one_zero]
  have Z0 : al1 m (0, z) = m.γn - ∑ k, m.l k * z.2.1 k := by rw [al1, zeta, k0, S_one_zero, S_two_zero, p0, A0]; ring
  have mA : ∀ g, midA (0, z) g = z.1 g := fun g => by simp [midA]
  have mB : ∀ g, midB (0, z) g = z.2.1 g := fun g => by simp [midB]
  have tB : ∀ g, turnB m (0, z) g = z.2.1 g := fun g => by rw [turnB, A0, mB]; ring
  have tC : ∀ g, turnC m (0, z) g = z.2.2 g := fun g => by rw [turnC, A0]; ring
  have s0 : shrink m 0 = 1 := by simp [shrink]
  have s1 : shrink1 m 0 = m.γr := by rw [shrink1, s0]; norm_num; ring
  refine Prod.ext (funext fun g => ?_) (Prod.ext (funext fun g => ?_) (funext fun g => ?_))
  · change z.2.1 g + 0 / 4 * z.2.2 g + turnB m (0, z) g + 0 / 4 * turnC m (0, z) g = 2 * z.2.1 g
    rw [tB]; ring
  · change b1 m (0, z) g - shrink1 m 0 * (z.2.1 g + 0 * b1 m (0, z) g) = _
    rw [b1, tC, Z0, mB, B0, mA, s1]; ring
  · change c1 m (0, z) g + 2 * m.γr * shrink m 0 ^ 2 * (m.p g - turnC m (0, z) g) = _
    rw [c1, tC, Z0, A0, B0, mB, s0]; ring

variable (m) in
theorem drift_start : drift m (0, start m) = 0 := by
  rw [drift_zero]
  refine Prod.ext (funext fun g => ?_) (Prod.ext (funext fun g => ?_) (funext fun g => ?_))
  · simp [start]
  · have := (m.l_pos g).ne'
    simp only [start, mul_zero, sub_zero, Prod.snd_zero, Prod.fst_zero, Pi.zero_apply]; field_simp; ring
  · simp only [start, mul_zero, Finset.sum_const_zero, sub_zero, Prod.snd_zero, Pi.zero_apply]; ring

variable (m) in
/-- The derivative of the drift at the equilibrium and `h = 0`, in a direction `w` of the averages. -/
noncomputable def lin (w : Moments ι) : Moments ι :=
  (fun g => 2 * w.2.1 g, fun g => w.2.2 g - m.l g * w.1 g - (m.γn + m.γr) * w.2.1 g,
    fun g => -(2 * m.l g * w.2.1 g) - 2 * (m.γn + m.γr) * w.2.2 g + 2 * (∑ k, m.l k * w.2.1 k) * m.p g)

theorem hasDerivAt_quad (a b c : ℝ) : HasDerivAt (fun t : ℝ => a + t * (b + t * c)) b 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).mul (((hasDerivAt_id (0 : ℝ)).mul_const c).const_add b)).const_add a
  simpa using h

/-! ### Smoothness -/

theorem smooth_midA (g : ι) : ContDiff ℝ 1 fun q : ℝ × Moments ι => midA q g := by unfold midA; fun_prop
theorem smooth_midB (g : ι) : ContDiff ℝ 1 fun q : ℝ × Moments ι => midB q g := by unfold midB; fun_prop
variable (m) in
theorem smooth_force : ContDiff ℝ 1 (force m) := by
  unfold force; exact ContDiff.sum fun g _ => contDiff_const.mul (smooth_midA g)
variable (m) in
theorem smooth_power : ContDiff ℝ 1 (power m) := by
  unfold power; exact ContDiff.sum fun g _ => contDiff_const.mul (smooth_midB g)
variable (m) in
theorem smooth_kick : ContDiff ℝ 1 (kick m) := by
  unfold kick; exact contDiff_fst.mul ((contDiff_fst.mul (smooth_force m)).add contDiff_const)
variable (m) in
theorem smooth_tilt : ContDiff ℝ 1 (tilt m) := by
  unfold tilt; exact (contDiff_fst.mul (smooth_power m)).neg
variable (m) in
theorem smooth_S (k : ℕ) : ContDiff ℝ 1 fun q : ℝ × Moments ι => S k (kick m q) := (contDiff_S k).comp (smooth_kick m)
variable (m) in
theorem smooth_Zt : ContDiff ℝ 1 fun q : ℝ × Moments ι => Zt (tilt m q) (kick m q) := by
  unfold Zt; exact (contDiff_const.add ((smooth_kick m).mul (smooth_S m 2))).add ((smooth_tilt m).mul (smooth_S m 1))

theorem smooth_al {q : ℝ × Moments ι} (hZ : Zt (tilt m q) (kick m q) ≠ 0) : ContDiffAt ℝ 1 (al m) q := by
  unfold al At; exact (smooth_Zt m).contDiffAt.inv hZ

theorem smooth_be {q : ℝ × Moments ι} (hZ : Zt (tilt m q) (kick m q) ≠ 0) : ContDiffAt ℝ 1 (be m) q := by
  unfold be Bt
  exact ((smooth_S m 1).add ((smooth_S m 2).mul (smooth_tilt m))).contDiffAt.mul ((smooth_Zt m).contDiffAt.inv hZ)

theorem smooth_zeta : ContDiff ℝ 1 (zeta m) := by
  unfold zeta
  exact (((contDiff_fst.mul (smooth_force m)).add contDiff_const).mul (smooth_S m 2)).sub ((smooth_power m).mul (smooth_S m 1))

theorem smooth_root {q : ℝ × Moments ι} (h0 : 0 ≤ q.1) : ContDiffAt ℝ 1 (fun q : ℝ × Moments ι => √(1 + 2 * m.γr * q.1)) q :=
  ContDiffAt.sqrt (contDiff_const.add (contDiff_const.mul contDiff_fst)).contDiffAt (root_pos h0).ne'

/-- The drift is smooth where the normalizer does not vanish. -/
theorem smooth_drift {q : ℝ × Moments ι} (h0 : 0 ≤ q.1) (hZ : Zt (tilt m q) (kick m q) ≠ 0) : ContDiffAt ℝ 1 (drift m) q := by
  have hA := smooth_al hZ
  have hB := smooth_be hZ
  have hz := (smooth_zeta (m := m)).contDiffAt (x := q)
  have hr := smooth_root (m := m) h0
  have r1 : √(1 + 2 * m.γr * q.1) ≠ 0 := (Real.sqrt_pos.mpr (root_pos h0)).ne'
  have r2 : √(1 + 2 * m.γr * q.1) + 1 ≠ 0 := by positivity
  have hs : ContDiffAt ℝ 1 (fun q : ℝ × Moments ι => shrink m q.1) q := by unfold shrink; exact hr.inv r1
  have hs1 : ContDiffAt ℝ 1 (fun q : ℝ × Moments ι => shrink1 m q.1) q := by
    unfold shrink1; exact (contDiffAt_const.mul hs).mul ((hr.add contDiffAt_const).inv r2)
  have mA := fun g => (smooth_midA (ι := ι) g).contDiffAt (x := q)
  have mB := fun g => (smooth_midB (ι := ι) g).contDiffAt (x := q)
  have ha1 : ContDiffAt ℝ 1 (al1 m) q := by unfold al1; exact hz.mul hA
  have tB : ∀ g, ContDiffAt ℝ 1 (fun q => turnB m q g) q := fun g => by
    unfold turnB; exact (hA.mul (mB g)).sub ((contDiffAt_fst.mul hB).mul (contDiffAt_const.mul (mA g)))
  have cC : ∀ g, ContDiffAt ℝ 1 (fun q : ℝ × Moments ι => q.2.2.2 g) q := fun g => by fun_prop
  have cB : ∀ g, ContDiffAt ℝ 1 (fun q : ℝ × Moments ι => q.2.2.1 g) q := fun g => by fun_prop
  have tC : ∀ g, ContDiffAt ℝ 1 (fun q => turnC m q g) q := fun g => by
    unfold turnC
    exact ((((hA.pow 2).mul (cC g)).sub (((contDiffAt_const.mul hA).mul (contDiffAt_fst.mul hB)).mul (contDiffAt_const.mul (mB g)))).add
      (((contDiffAt_fst.mul hB).pow 2).mul (contDiffAt_const.mul (mA g)))).add (((contDiffAt_const.mul contDiffAt_fst).mul (hB.pow 2)).mul contDiffAt_const)
  have hc1 : ∀ g, ContDiffAt ℝ 1 (fun q => c1 m q g) q := fun g => by
    unfold c1
    exact ((((((contDiffAt_const.mul ha1).mul (cC g)).add ((contDiffAt_fst.mul (ha1.pow 2)).mul (cC g))).sub
      (((contDiffAt_const.mul hA).mul hB).mul (contDiffAt_const.mul (mB g))))).add
      ((contDiffAt_fst.mul (hB.pow 2)).mul (contDiffAt_const.mul (mA g)))).add ((contDiffAt_const.mul (hB.pow 2)).mul contDiffAt_const)
  have hb1 : ∀ g, ContDiffAt ℝ 1 (fun q => b1 m q g) q := fun g => by
    unfold b1
    exact (((((cC g).add (tC g)).div_const 2)).sub (ha1.mul (mB g))).sub (hB.mul (contDiffAt_const.mul (mA g)))
  unfold drift
  refine ContDiffAt.prodMk (contDiffAt_pi.mpr fun g => ?_) (ContDiffAt.prodMk (contDiffAt_pi.mpr fun g => ?_) (contDiffAt_pi.mpr fun g => ?_))
  · exact (((cB g).add ((contDiffAt_fst.div_const 4).mul (cC g))).add (tB g)).add ((contDiffAt_fst.div_const 4).mul (tC g))
  · exact (hb1 g).sub (hs1.mul ((cB g).add (contDiffAt_fst.mul (hb1 g))))
  · exact (hc1 g).add ((contDiffAt_const.mul (hs.pow 2)).mul (contDiffAt_const.sub (tC g)))

variable (m) in
theorem Zt_start (z : Moments ι) : Zt (tilt m (0, z)) (kick m (0, z)) = 1 := by simp [tilt, kick, Zt]

variable (m) in
/-- **The linearization at the equilibrium.** -/
theorem strict_drift : ∃ G' : ℝ × Moments ι →L[ℝ] Moments ι, HasStrictFDerivAt (drift m) G' (0, start m) ∧ ∀ w, G' (0, w) = lin m w := by
  have sm : ContDiffAt ℝ 1 (drift m) (0, start m) := smooth_drift le_rfl (by rw [Zt_start]; exact one_ne_zero)
  refine ⟨_, sm.hasStrictFDerivAt_fderiv one_ne_zero, fun w => ?_⟩
  have F := (sm.hasStrictFDerivAt_fderiv one_ne_zero).hasFDerivAt
  have cv : HasDerivAt (fun t : ℝ => ((0 : ℝ), start m + t • w)) ((0 : ℝ), w) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (start m)
    rw [one_smul] at h
    exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk h
  have D1 := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) F cv (by simp)
  have D2 : HasDerivAt (fun t : ℝ => drift m (0, start m + t • w)) (lin m w) 0 := by
    have e : (fun t : ℝ => drift m (0, start m + t • w)) = fun t => (fun g => 0 + t * (2 * w.2.1 g + t * 0),
        fun g => 0 + t * (w.2.2 g - m.l g * w.1 g - (m.γn + m.γr) * w.2.1 g + t * ((∑ k, m.l k * w.2.1 k) * w.2.1 g)),
        fun g => 0 + t * (-(2 * m.l g * w.2.1 g) - 2 * (m.γn + m.γr) * w.2.2 g + 2 * (∑ k, m.l k * w.2.1 k) * m.p g +
          t * (2 * (∑ k, m.l k * w.2.1 k) * w.2.2 g))) := by
      funext t
      have T : ∑ k, m.l k * (start m + t • w).2.1 k = t * ∑ k, m.l k * w.2.1 k := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
        change m.l k * (0 + t * w.2.1 k) = _; ring
      rw [drift_zero, T]
      refine Prod.ext (funext fun g => ?_) (Prod.ext (funext fun g => ?_) (funext fun g => ?_))
      · change 2 * (0 + t * w.2.1 g) = 0 + t * (2 * w.2.1 g + t * 0); ring
      · have := (m.l_pos g).ne'
        change m.p g + t * w.2.2 g - (m.γn - t * ∑ k, m.l k * w.2.1 k) * (0 + t * w.2.1 g) - m.l g * (m.p g / m.l g + t * w.1 g) -
          m.γr * (0 + t * w.2.1 g) = 0 + t * (w.2.2 g - m.l g * w.1 g - (m.γn + m.γr) * w.2.1 g + t * ((∑ k, m.l k * w.2.1 k) * w.2.1 g))
        field_simp; ring
      · change -2 * (m.γn - t * ∑ k, m.l k * w.2.1 k) * (m.p g + t * w.2.2 g) - 2 * m.l g * (0 + t * w.2.1 g) + 2 * m.γn * m.p g +
          2 * m.γr * (m.p g - (m.p g + t * w.2.2 g)) = 0 + t * (-(2 * m.l g * w.2.1 g) - 2 * (m.γn + m.γr) * w.2.2 g +
          2 * (∑ k, m.l k * w.2.1 k) * m.p g + t * (2 * (∑ k, m.l k * w.2.1 k) * w.2.2 g))
        ring
    rw [e]
    exact (hasDerivAt_pi.mpr fun g => hasDerivAt_quad _ _ _).prodMk
      ((hasDerivAt_pi.mpr fun g => hasDerivAt_quad _ _ _).prodMk (hasDerivAt_pi.mpr fun g => hasDerivAt_quad _ _ _))
  exact D1.unique D2

end RTS.UnequalScales
