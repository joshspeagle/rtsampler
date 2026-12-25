import RTS.Concentration.UnequalScales.SamplerStep

/-!
# One pass in the limit of high dimension

This file belongs to `prop:f-unequal-steps`, the bias of the steps for unequal curvatures, in the second online appendix of the constant-speed
paper. The group averages after a pass are the function `nextN` of `D / (D - 1)`, of the averages before the pass and of the averages of the products with the
normal vectors. In the limit `D → ∞` these numbers tend to `argLim`: the mixed products average to zero and the squares to the fractions `p` of the groups.

* `nextN_lim`: at this point the function has the value `next`, the recursion of `SecondMoments.lean`,
* `contAt_nextN`: the function is continuous there.
-/

open Filter Topology Set
open RTS.DstarSmooth (S At Bt Zt contDiff_S)

namespace RTS.UnequalScales

variable {ι : Type*} [Fintype ι]

/-- `D / (D - 1)`, the averages before the pass, and the averages of the products `y ζ`, `v ζ`, `ζ ζ`, `x' ξ`, `v' ξ`, `ξ ξ`. -/
abbrev Arg (ι : Type*) := ℝ × Moments ι × (Fin 6 → ι → ℝ)

variable (m : Groups ι)

/-- The averages of the products with the normal vectors in the limit. -/
noncomputable def drawsLim : Fin 6 → ι → ℝ := ![0, 0, m.p, 0, 0, m.p]

/-- The limit of the arguments. -/
noncomputable def argLim (z : Moments ι) : Arg ι := (1, z, drawsLim m)

variable {m}

/-! ### The value at the limit -/

section value

variable {h : ℝ} {z : Moments ι}

theorem sig_sq (h0 : 0 < h) : h * sig m h ^ 2 = 2 * m.γn := by
  have := m.γn_nonneg
  rw [sig, Real.sq_sqrt (by positivity)]; field_simp

theorem tau_sq (h0 : 0 < h) : tau m h ^ 2 = 2 * m.γr * h := by
  have := m.γr_nonneg
  rw [tau, Real.sq_sqrt (by positivity)]

theorem ss_lim (g : ι) : ss m h (argLim m z) g = m.l g ^ 2 * midA (h, z) g + sig m h ^ 2 * m.p g := by
  change m.l g ^ 2 * midA (h, z) g - 2 * m.l g * sig m h * 0 + sig m h ^ 2 * m.p g = _; ring

theorem xN_lim (h0 : 0 < h) : xN m h (argLim m z) = kick m (h, z) := by
  rw [xN, Finset.sum_congr rfl fun g _ => ss_lim g, Finset.sum_add_distrib, ← Finset.mul_sum, m.p_sum]
  change (1 * h) ^ 2 * (force m (h, z) + sig m h ^ 2 * 1) = h * (h * force m (h, z) + 2 * m.γn)
  linear_combination h * sig_sq (m := m) h0

theorem wN_lim : wN m h (argLim m z) = tilt m (h, z) := by
  have e : ∀ g, vs m h (argLim m z) g = -(m.l g * midB (h, z) g) := fun g => by
    change -(m.l g * midB (h, z) g) + sig m h * 0 = _; ring
  rw [wN, Finset.sum_congr rfl fun g _ => e g, Finset.sum_neg_distrib]
  change 1 * h * -power m (h, z) = -(h * power m (h, z)); ring

theorem yvN_lim (h0 : 0 < h) (g : ι) : yvN m h (argLim m z) g = turnB m (h, z) g := by
  rw [yvN, xN_lim h0, wN_lim]
  change al m (h, z) * midB (h, z) g + 1 * h * be m (h, z) * (-(m.l g * midA (h, z) g) + sig m h * 0) =
    al m (h, z) * midB (h, z) g - h * be m (h, z) * (m.l g * midA (h, z) g)
  ring

theorem vvN_lim (h0 : 0 < h) (g : ι) : vvN m h (argLim m z) g = turnC m (h, z) g := by
  rw [vvN, xN_lim h0, wN_lim, ss_lim]
  change al m (h, z) ^ 2 * z.2.2 g + 2 * al m (h, z) * (1 * h * be m (h, z)) * (-(m.l g * midB (h, z) g) + sig m h * 0) +
    (1 * h * be m (h, z)) ^ 2 * (m.l g ^ 2 * midA (h, z) g + sig m h ^ 2 * m.p g) =
    al m (h, z) ^ 2 * z.2.2 g - 2 * al m (h, z) * (h * be m (h, z)) * (m.l g * midB (h, z) g) +
      (h * be m (h, z)) ^ 2 * (m.l g ^ 2 * midA (h, z) g) + 2 * m.γn * h * be m (h, z) ^ 2 * m.p g
  linear_combination h * be m (h, z) ^ 2 * m.p g * sig_sq (m := m) h0

theorem Zt_lim (h0 : 0 < h) (hz : (h, z) ∈ good m) : Zt (wN m h (argLim m z)) (xN m h (argLim m z)) ≠ 0 := by
  rw [xN_lim h0, wN_lim]; exact hz.2.ne'

theorem spN_lim (h0 : 0 < h) (hz : (h, z) ∈ good m) (hc : ∑ g, z.2.2 g = 1) : spN m h (argLim m z) = 1 + 2 * m.γr * h := by
  have e : ∀ g, vvN m h (argLim m z) g + 2 * tau m h * (argLim m z).2.2 4 g + tau m h ^ 2 * (argLim m z).2.2 5 g =
      turnC m (h, z) g + 2 * m.γr * h * m.p g := fun g => by
    rw [vvN_lim h0, tau_sq h0]; change turnC m (h, z) g + 2 * tau m h * 0 + 2 * m.γr * h * m.p g = _; ring
  rw [spN, Finset.sum_congr rfl fun g _ => e g, Finset.sum_add_distrib, ← Finset.mul_sum, m.p_sum, sum_turnC hc (kick_pos m h0 hz) hz.2.ne', mul_one]

/-- **The recursion of the group averages is the limit of one pass.** -/
theorem nextN_lim (h0 : 0 < h) (hz : (h, z) ∈ good m) (hc : ∑ g, z.2.2 g = 1) : nextN m h (argLim m z) = next m h z := by
  have s := spN_lim h0 hz hc
  have s2 : (1 + 2 * m.γr * h)⁻¹ = shrink m h ^ 2 := by rw [shrink, inv_pow, Real.sq_sqrt (root_pos h0.le).le]
  refine Prod.ext (funext fun g => ?_) (Prod.ext (funext fun g => ?_) (funext fun g => ?_))
  · change midA (h, z) g + h * yvN m h (argLim m z) g + h ^ 2 / 4 * vvN m h (argLim m z) g = _
    rw [yvN_lim h0, vvN_lim h0]; rfl
  · change (√(spN m h (argLim m z)))⁻¹ * (yvN m h (argLim m z) g + h / 2 * vvN m h (argLim m z) g + tau m h * 0) = _
    rw [yvN_lim h0, vvN_lim h0, s, mul_zero, add_zero]; rfl
  · change (spN m h (argLim m z))⁻¹ * (vvN m h (argLim m z) g + 2 * tau m h * 0 + tau m h ^ 2 * m.p g) = _
    rw [vvN_lim h0, s, s2, tau_sq h0, mul_zero, add_zero]; rfl

end value

/-! ### Continuity -/

section cont

variable (h : ℝ) (g : ι)

omit [Fintype ι] in
theorem cont_midA : Continuous fun q : Arg ι => midA (h, q.2.1) g := by unfold midA; fun_prop
omit [Fintype ι] in
theorem cont_midB : Continuous fun q : Arg ι => midB (h, q.2.1) g := by unfold midB; fun_prop
omit [Fintype ι] in
theorem cont_draw (k : Fin 6) : Continuous fun q : Arg ι => q.2.2 k g := by fun_prop

variable (m)

theorem cont_ys : Continuous fun q : Arg ι => ys m h q g := by
  unfold ys; exact ((continuous_const.mul (cont_midA h g)).neg).add (continuous_const.mul (cont_draw g 0))

theorem cont_vs : Continuous fun q : Arg ι => vs m h q g := by
  unfold vs; exact ((continuous_const.mul (cont_midB h g)).neg).add (continuous_const.mul (cont_draw g 1))

theorem cont_ss : Continuous fun q : Arg ι => ss m h q g := by
  unfold ss; exact ((continuous_const.mul (cont_midA h g)).sub (continuous_const.mul (cont_draw g 0))).add (continuous_const.mul (cont_draw g 2))

theorem cont_xN : Continuous (xN m h : Arg ι → ℝ) := by
  unfold xN; exact ((continuous_fst.mul continuous_const).pow 2).mul (continuous_finsetSum _ fun g _ => cont_ss m h g)

theorem cont_wN : Continuous (wN m h : Arg ι → ℝ) := by
  unfold wN; exact (continuous_fst.mul continuous_const).mul (continuous_finsetSum _ fun g _ => cont_vs m h g)

theorem cont_S (k : ℕ) : Continuous fun q : Arg ι => S k (xN m h q) := (contDiff_S k (n := 0)).continuous.comp (cont_xN m h)

theorem cont_Zt : Continuous fun q : Arg ι => Zt (wN m h q) (xN m h q) := by
  unfold Zt; exact (continuous_const.add ((cont_xN m h).mul (cont_S m h 2))).add ((cont_wN m h).mul (cont_S m h 1))

variable {m h g} {q : Arg ι} (hZ : Zt (wN m h q) (xN m h q) ≠ 0)
include hZ

theorem contAt_At : ContinuousAt (fun q : Arg ι => At (wN m h q) (xN m h q)) q := by
  unfold At; exact (cont_Zt m h).continuousAt.inv₀ hZ

theorem contAt_Bt : ContinuousAt (fun q : Arg ι => q.1 * h * Bt (wN m h q) (xN m h q)) q := by
  unfold Bt
  exact (continuous_fst.mul continuous_const).continuousAt.mul
    (((cont_S m h 1).add ((cont_S m h 2).mul (cont_wN m h))).continuousAt.mul ((cont_Zt m h).continuousAt.inv₀ hZ))

theorem contAt_yvN : ContinuousAt (fun q : Arg ι => yvN m h q g) q := by
  unfold yvN
  exact ((contAt_At hZ).mul (cont_midB h g).continuousAt).add ((contAt_Bt hZ).mul (cont_ys m h g).continuousAt)

theorem contAt_vvN : ContinuousAt (fun q : Arg ι => vvN m h q g) q := by
  have c : ContinuousAt (fun q : Arg ι => q.2.1.2.2 g) q := by fun_prop
  unfold vvN
  exact (((contAt_At hZ).pow 2).mul c |>.add (((continuousAt_const.mul (contAt_At hZ)).mul (contAt_Bt hZ)).mul (cont_vs m h g).continuousAt)).add
    (((contAt_Bt hZ).pow 2).mul (cont_ss m h g).continuousAt)

theorem contAt_spN : ContinuousAt (spN m h : Arg ι → ℝ) q := by
  unfold spN
  exact tendsto_finsetSum _ fun g _ => ((contAt_vvN hZ).add (continuous_const.mul (cont_draw g 4)).continuousAt).add
    (continuous_const.mul (cont_draw g 5)).continuousAt

/-- **The averages after a pass depend continuously on the arguments**, at every point at which the normalizer of the turn and the length of the refreshed
velocity do not vanish. -/
theorem contAt_nextN (hs : 0 < spN m h q) : ContinuousAt (nextN m h : Arg ι → Moments ι) q := by
  have s := contAt_spN hZ
  have r : ContinuousAt (fun q : Arg ι => (√(spN m h q))⁻¹) q := s.sqrt.inv₀ (Real.sqrt_pos.mpr hs).ne'
  unfold nextN
  refine ContinuousAt.prodMk (continuousAt_pi.mpr fun g => ?_) (ContinuousAt.prodMk (continuousAt_pi.mpr fun g => ?_) (continuousAt_pi.mpr fun g => ?_))
  · exact ((cont_midA h g).continuousAt.add (continuousAt_const.mul (contAt_yvN hZ))).add (continuousAt_const.mul (contAt_vvN hZ))
  · exact r.mul (((contAt_yvN hZ).add (continuousAt_const.mul (contAt_vvN hZ))).add (continuous_const.mul (cont_draw g 3)).continuousAt)
  · exact (s.inv₀ hs.ne').mul (((contAt_vvN hZ).add (continuous_const.mul (cont_draw g 4)).continuousAt).add
      (continuous_const.mul (cont_draw g 5)).continuousAt)

end cont

end RTS.UnequalScales
