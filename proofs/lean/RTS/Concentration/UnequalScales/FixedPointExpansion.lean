import RTS.Concentration.UnequalScales.LyapunovForm
import RTS.Concentration.UnequalScales.OrdersInStep

/-!
# The variances at the fixed point, up to the third order in the step

This file belongs to `prop:f-unequal-steps`, the bias of the steps for unequal curvatures, in the second online appendix of the constant-speed
paper. The equations of a fixed point of `next` are solved exactly as far as possible (`fixed_C` to `fixed_pos`). They are then expanded in the size `h`
of the step.

`expansion`: at the fixed point the variance `a / p` of a coordinate with the curvature `l` satisfies
`l a / p = 1 + γn h / 6 - γn² h² / 180 + h² (G/12 - l/4 + (w/4) (l - G)) + O(h³)`, where `G = ∑ p l` and `w = γn / (γn + γr)`.
-/

open Filter Topology Set Asymptotics
open scoped Nat
open RTS.DstarSmooth (S At Bt Zt)

namespace RTS.UnequalScales

/-! ### The equations of the fixed point -/

variable {ι : Type*} [Fintype ι] {m : Groups ι}

section exact

variable {h : ℝ} {z : Moments ι}

theorem fixed_C (h0 : 0 < h) (hz : next m h z = z) (g : ι) :
    turnC m (h, z) g = z.2.2 g + 2 * m.γr * h * (z.2.2 g - m.p g) := by
  have e : shrink m h ^ 2 * (turnC m (h, z) g + 2 * m.γr * h * m.p g) = z.2.2 g := congrFun (congrArg (fun w => w.2.2) hz) g
  have s := shrink_sq (m := m) h0.le
  linear_combination (1 + 2 * m.γr * h) * e - (turnC m (h, z) g + 2 * m.γr * h * m.p g) * s

theorem fixed_B (h0 : 0 < h) (hz : next m h z = z) (g : ι) :
    turnB m (h, z) g = -z.2.1 g - h * (z.2.2 g + turnC m (h, z) g) / 4 := by
  have e : midA (h, z) g + h * turnB m (h, z) g + h ^ 2 / 4 * turnC m (h, z) g = z.1 g := congrFun (congrArg (fun w => w.1) hz) g
  have e' : midA (h, z) g = z.1 g + h * z.2.1 g + h ^ 2 / 4 * z.2.2 g := rfl
  refine mul_left_cancel₀ h0.ne' ?_
  linear_combination e - e'

theorem fixed_b (h0 : 0 < h) (hz : next m h z = z) (g : ι) :
    z.2.1 g * (1 + shrink m h) = h ^ 2 * (m.γr * shrink m h / 2) * (z.2.2 g - m.p g) := by
  have e : shrink m h * (turnB m (h, z) g + h / 2 * turnC m (h, z) g) = z.2.1 g := congrFun (congrArg (fun w => w.2.1) hz) g
  rw [fixed_B h0 hz, fixed_C h0 hz] at e
  linear_combination -e

theorem fixed_force (h0 : 0 < h) (hz : next m h z = z) (g : ι) :
    h * be m (h, z) * (m.l g * midA (h, z) g) = (1 + al m (h, z)) * midB (h, z) g + h ^ 2 * m.γr / 2 * (z.2.2 g - m.p g) := by
  have e := fixed_B h0 hz g
  rw [fixed_C h0 hz] at e
  have d : turnB m (h, z) g = al m (h, z) * midB (h, z) g - h * be m (h, z) * (m.l g * midA (h, z) g) := rfl
  have b : midB (h, z) g = z.2.1 g + h / 2 * z.2.2 g := rfl
  linear_combination d - e - b

variable (hZ : Zt (tilt m (h, z)) (kick m (h, z)) ≠ 0)
include hZ

theorem fixed_speed (h0 : 0 < h) (hz : next m h z = z) (g : ι) :
    2 * m.γr * (z.2.2 g - m.p g) + al1 m (h, z) * (1 + al m (h, z)) * z.2.2 g =
      al1 m (h, z) * h * be m (h, z) * (m.l g * midB (h, z) g) + h ^ 2 * be m (h, z) * m.γr / 2 * (m.l g * (z.2.2 g - m.p g)) +
        2 * m.γn * be m (h, z) ^ 2 * m.p g := by
  have e := fixed_C h0 hz g
  have f := fixed_force h0 hz g
  have a : al m (h, z) = 1 - h * al1 m (h, z) := al_eq hZ
  have d : turnC m (h, z) g = al m (h, z) ^ 2 * z.2.2 g - 2 * al m (h, z) * (h * be m (h, z)) * (m.l g * midB (h, z) g) +
      (h * be m (h, z)) ^ 2 * (m.l g ^ 2 * midA (h, z) g) + 2 * m.γn * h * be m (h, z) ^ 2 * m.p g := rfl
  refine mul_left_cancel₀ h0.ne' ?_
  linear_combination d - e + h * be m (h, z) * m.l g * f + ((1 + al m (h, z)) * z.2.2 g - h * be m (h, z) * (m.l g * midB (h, z) g)) * a

theorem fixed_sum (h0 : 0 < h) (hz : next m h z = z) (hc : ∑ g, z.2.2 g = 1) :
    al1 m (h, z) * (1 + al m (h, z)) = al1 m (h, z) * h * be m (h, z) * power m (h, z) +
      h ^ 2 * be m (h, z) * m.γr / 2 * (∑ k, m.l k * (z.2.2 k - m.p k)) + 2 * m.γn * be m (h, z) ^ 2 := by
  have s := Finset.sum_congr rfl fun g (_ : g ∈ Finset.univ) => fixed_speed hZ h0 hz g
  have e1 : ∑ g, (2 * m.γr * (z.2.2 g - m.p g) + al1 m (h, z) * (1 + al m (h, z)) * z.2.2 g) =
      2 * m.γr * ∑ g, (z.2.2 g - m.p g) + al1 m (h, z) * (1 + al m (h, z)) * ∑ g, z.2.2 g := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  have e2 : ∑ g, (al1 m (h, z) * h * be m (h, z) * (m.l g * midB (h, z) g) + h ^ 2 * be m (h, z) * m.γr / 2 * (m.l g * (z.2.2 g - m.p g)) +
      2 * m.γn * be m (h, z) ^ 2 * m.p g) = al1 m (h, z) * h * be m (h, z) * power m (h, z) +
      h ^ 2 * be m (h, z) * m.γr / 2 * (∑ k, m.l k * (z.2.2 k - m.p k)) + 2 * m.γn * be m (h, z) ^ 2 * ∑ g, m.p g := by
    simp only [power, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [e1, e2, Finset.sum_sub_distrib, hc, m.p_sum] at s
  linear_combination s

/-- The deviation `c - p` of the squared speed of a group from its share. -/
theorem fixed_dev (h0 : 0 < h) (hz : next m h z = z) (hc : ∑ g, z.2.2 g = 1) (g : ι) :
    (2 * m.γr + al1 m (h, z) * (1 + al m (h, z))) * (z.2.2 g - m.p g) =
      al1 m (h, z) * h * be m (h, z) * (m.l g * midB (h, z) g - m.p g * power m (h, z)) +
        h ^ 2 * be m (h, z) * m.γr / 2 * (m.l g * (z.2.2 g - m.p g) - m.p g * ∑ k, m.l k * (z.2.2 k - m.p k)) := by
  linear_combination fixed_speed hZ h0 hz g - m.p g * fixed_sum hZ h0 hz hc

theorem fixed_pos (h0 : 0 < h) (hz : next m h z = z) (g : ι) {β : ℝ} (hb : z.2.1 g = h * β) :
    2 * (S 1 (kick m (h, z)) + S 2 (kick m (h, z)) * tilt m (h, z)) * (m.l g * midA (h, z) g) =
      (Zt (tilt m (h, z)) (kick m (h, z)) + 1) * (2 * β + z.2.2 g) +
        Zt (tilt m (h, z)) (kick m (h, z)) * h * m.γr * (z.2.2 g - m.p g) := by
  have f := fixed_force h0 hz g
  have a := al_mul (m := m) hZ
  have d : be m (h, z) = (S 1 (kick m (h, z)) + S 2 (kick m (h, z)) * tilt m (h, z)) * al m (h, z) := rfl
  have b : midB (h, z) g = z.2.1 g + h / 2 * z.2.2 g := rfl
  rw [hb] at b
  rw [d] at f
  refine mul_left_cancel₀ h0.ne' ?_
  linear_combination 2 * Zt (tilt m (h, z)) (kick m (h, z)) * f + (2 * midB (h, z) g -
    2 * h * (S 1 (kick m (h, z)) + S 2 (kick m (h, z)) * tilt m (h, z)) * (m.l g * midA (h, z) g)) * a +
    2 * (Zt (tilt m (h, z)) (kick m (h, z)) + 1) * b

end exact

/-! ### The expansion -/

variable (m) in
/-- The mean curvature `G = ∑ p l`. -/
noncomputable def mean : ℝ := ∑ g, m.p g * m.l g

/-- A family of fixed points, one for every small `h`, at a distance of the order `h` from the equilibrium. -/
structure Family (m : Groups ι) (z : ℝ → Moments ι) : Prop where
  fix : ∀ᶠ h in 𝓝[>] 0, next m h (z h) = z h
  speed : ∀ᶠ h in 𝓝[>] 0, ∑ g, (z h).2.2 g = 1
  good : ∀ᶠ h in 𝓝[>] 0, (h, z h) ∈ good m
  near : ∃ C, ∀ᶠ h in 𝓝[>] 0, ‖z h - start m‖ ≤ C * h

variable {z : ℝ → Moments ι}

theorem ord_near (F : Family m z) : (∀ g, Ord 1 fun h => (z h).1 g - m.p g / m.l g) ∧ (∀ g, Ord 1 fun h => (z h).2.1 g) ∧
    ∀ g, Ord 1 fun h => (z h).2.2 g - m.p g := by
  obtain ⟨C, hC⟩ := F.near
  have k : ∀ f : ℝ → ℝ, (∀ h, |f h| ≤ ‖z h - start m‖) → Ord 1 f := fun f hf => IsBigO.of_bound C (by
    filter_upwards [hC, self_mem_nhdsWithin] with h hh h0
    rw [pow_one, Real.norm_of_nonneg (le_of_lt h0)]; exact (hf h).trans hh)
  refine ⟨fun g => k _ fun h => ?_, fun g => k _ fun h => ?_, fun g => k _ fun h => ?_⟩
  · exact (norm_le_pi_norm (z h - start m).1 g).trans (norm_fst_le _)
  · have := ((norm_le_pi_norm (z h - start m).2.1 g).trans (norm_fst_le _)).trans (norm_snd_le _)
    simpa [start] using this
  · exact ((norm_le_pi_norm (z h - start m).2.2 g).trans (norm_snd_le _)).trans (norm_snd_le (z h - start m))

/-- The orders of the quantities in the turn. -/
structure TurnOrders (m : Groups ι) (z : ℝ → Moments ι) : Prop where
  oforce : Ord 1 fun h => force m (h, z h) - mean m
  opower : Ord 1 fun h => power m (h, z h)
  okick : Ord 1 fun h => kick m (h, z h)
  otilt : Ord 2 fun h => tilt m (h, z h)
  onorm : Ord 1 fun h => Zt (tilt m (h, z h)) (kick m (h, z h)) - 1
  oslope : Ord 1 fun h => S 1 (kick m (h, z h)) + S 2 (kick m (h, z h)) * tilt m (h, z h) - 1
  oal : Ord 1 fun h => al m (h, z h) - 1
  oal1 : Ord 1 fun h => al1 m (h, z h) - m.γn
  obe : Ord 1 fun h => be m (h, z h) - 1

theorem ord_c (F : Family m z) (g : ι) : Ord 0 fun h => (z h).2.2 g := Ord.bounded (k := 0) ((ord_near F).2.2 g)

theorem ord_midB (F : Family m z) (g : ι) : Ord 1 fun h => midB (h, z h) g := by
  refine (((ord_near F).2.1 g).add ((Ord.var.mul (ord_c F g)).const_mul (1 / 2))).congr (.of_forall fun h => ?_)
  change _ = (z h).2.1 g + h / 2 * (z h).2.2 g; ring

theorem turn_orders (F : Family m z) : TurnOrders m z := by
  obtain ⟨oa, ob, oe⟩ := ord_near F
  have H := Ord.var
  have f1 : Ord 1 fun h => force m (h, z h) - mean m := by
    refine Ord.congr (Ord.sum fun k (_ : k ∈ Finset.univ) => (((oa k).const_mul (m.l k ^ 2)).add
      (((H.mul (ob k)).mono one_le_two).const_mul (m.l k ^ 2))).add
      ((((H.mul H).mul (ord_c F k)).mono one_le_two).const_mul (m.l k ^ 2 / 4))) (.of_forall fun h => ?_)
    rw [force, mean, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have := (m.l_pos k).ne'
    change _ = m.l k ^ 2 * ((z h).1 k + h * (z h).2.1 k + h ^ 2 / 4 * (z h).2.2 k) - m.p k * m.l k
    field_simp; ring
  have f0 : Ord 0 fun h => force m (h, z h) := Ord.bounded (k := 0) f1
  have P1 : Ord 1 fun h => power m (h, z h) := Ord.sum fun k _ => (ord_midB F k).const_mul (m.l k)
  have x1 : Ord 1 fun h => kick m (h, z h) :=
    (H.mul (((H.mul f0).mono (Nat.zero_le 1)).add (Ord.const (2 * m.γn)))).congr (.of_forall fun h => rfl)
  have w2 : Ord 2 fun h => tilt m (h, z h) := by
    refine ((H.mul P1).const_mul (-1)).congr (.of_forall fun h => ?_)
    change _ = -(h * power m (h, z h)); ring
  have s1 : ∀ x, S 1 x = 1 + x * S 3 x := fun x => by rw [S_step 1 x]; norm_num
  have s2 : ∀ x, S 2 x = 1 / 2 + x * S 4 x := fun x => by rw [S_step 2 x]; norm_num [Nat.factorial]
  have ζ1 : Ord 1 fun h => zeta m (h, z h) - m.γn := by
    refine (((H.mul (f0.mul (x1.S_bounded 2))).add ((x1.mul (x1.S_bounded 4)).const_mul (2 * m.γn))).sub (P1.mul (x1.S_bounded 1))).congr
      (.of_forall fun h => ?_)
    change _ = (h * force m (h, z h) + 2 * m.γn) * S 2 (kick m (h, z h)) - power m (h, z h) * S 1 (kick m (h, z h)) - m.γn
    linear_combination -(2 * m.γn) * s2 (kick m (h, z h))
  have ζ0 : Ord 0 fun h => zeta m (h, z h) := Ord.bounded (k := 0) ζ1
  have Z1 : Ord 1 fun h => Zt (tilt m (h, z h)) (kick m (h, z h)) - 1 := by
    refine (H.mul ζ0).congr (.of_forall fun h => ?_)
    rw [Zt_eq]; ring
  have A0 : Ord 0 fun h => al m (h, z h) := Ord.inv_bounded (k := 0) Z1
  have A1 : Ord 1 fun h => al m (h, z h) - 1 := by
    refine ((H.mul (ζ0.mul A0)).const_mul (-1)).congr (F.good.mono fun h hh => ?_)
    have e : al m (h, z h) = 1 - h * al1 m (h, z h) := al_eq hh.2.ne'
    rw [al1] at e; linear_combination -e
  have v1 : Ord 1 fun h => S 1 (kick m (h, z h)) + S 2 (kick m (h, z h)) * tilt m (h, z h) - 1 := by
    refine ((x1.mul (x1.S_bounded 3)).add (((x1.S_bounded 2).mul w2).mono one_le_two)).congr (.of_forall fun h => ?_)
    linear_combination -s1 (kick m (h, z h))
  refine ⟨f1, P1, x1, w2, Z1, v1, A1, ?_, ?_⟩
  · refine ((ζ1.mul A0).add (A1.const_mul m.γn)).congr (.of_forall fun h => ?_)
    rw [al1]; ring
  · refine ((v1.mul A0).add A1).congr (.of_forall fun h => ?_)
    change _ = (S 1 (kick m (h, z h)) + S 2 (kick m (h, z h)) * tilt m (h, z h)) * al m (h, z h) - 1; ring

/-- The inner product of position and velocity is small compared with the deviation of the squared speeds. -/
theorem ord_b (F : Family m z) : ∃ r : ℝ → ℝ, Ord 0 r ∧ ∀ g, ∀ᶠ h in 𝓝[>] 0, (z h).2.1 g = h * (h * r h * ((z h).2.2 g - m.p g)) := by
  have st : Tendsto (fun h => shrink m h) (𝓝[>] 0) (𝓝 1) := by
    have c : ContinuousAt (fun h => shrink m h) 0 := by
      unfold shrink
      exact ContinuousAt.inv₀ (by fun_prop) (by simp)
    have e : shrink m 0 = 1 := by simp [shrink]
    have := c.tendsto; rw [e] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine ⟨fun h => m.γr * shrink m h / 2 * (1 + shrink m h)⁻¹,
    Ord.of_tendsto (((st.const_mul m.γr).div_const 2).mul ((st.const_add 1).inv₀ (by norm_num))), fun g => ?_⟩
  filter_upwards [F.fix, self_mem_nhdsWithin] with h hh h0
  have e := fixed_b h0 hh g
  have : 0 < shrink m h := inv_pos.mpr (Real.sqrt_pos.mpr (root_pos (le_of_lt h0)))
  have : (1 + shrink m h) ≠ 0 := by positivity
  field_simp; linear_combination 2 * e

/-- The deviations of the squared speeds from the shares of the groups are of the order `h ^ 2`, and their leading term is known. -/
theorem ord_dev (F : Family m z) : (∀ g, Ord 2 fun h => (z h).2.2 g - m.p g) ∧
    ∀ g, Ord 3 fun h => (z h).2.2 g - m.p g - m.p g * h ^ 2 * (m.γn / (m.γn + m.γr) / 4 * (m.l g - mean m)) := by
  obtain ⟨-, -, oe⟩ := ord_near F
  have T := turn_orders F
  obtain ⟨r, r0, hr⟩ := ord_b F
  have H := Ord.var
  have A0 : Ord 0 fun h => al m (h, z h) := Ord.bounded (k := 0) T.oal
  have L0 : Ord 0 fun h => al1 m (h, z h) := Ord.bounded (k := 0) T.oal1
  have B0 : Ord 0 fun h => be m (h, z h) := Ord.bounded (k := 0) T.obe
  have b3 : ∀ k, Ord 3 fun h => (z h).2.1 k := fun k => (H.mul ((H.mul r0).mul (oe k))).congr ((hr k).mono fun h hh => hh.symm)
  have B2 : ∀ k, Ord 2 fun h => midB (h, z h) k - h * m.p k / 2 := fun k => by
    refine (((b3 k).mono (by norm_num)).add ((H.mul (oe k)).const_mul (1 / 2))).congr (.of_forall fun h => ?_)
    change _ = (z h).2.1 k + h / 2 * (z h).2.2 k - h * m.p k / 2; ring
  have P2 : Ord 2 fun h => power m (h, z h) - h * mean m / 2 := by
    refine (Ord.sum fun k (_ : k ∈ Finset.univ) => (B2 k).const_mul (m.l k)).congr (.of_forall fun h => ?_)
    have : h * mean m / 2 = ∑ k, m.l k * (h * m.p k / 2) := by
      rw [mean, Finset.mul_sum, Finset.sum_div]; exact Finset.sum_congr rfl fun k _ => by ring
    rw [this, power, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have y0 := m.γ_pos
  have D1 : Ord 1 fun h => 2 * m.γr + al1 m (h, z h) * (1 + al m (h, z h)) - 2 * (m.γn + m.γr) := by
    refine ((T.oal1.mul ((Ord.const 1).add A0)).add (T.oal.const_mul m.γn)).congr (.of_forall fun h => ?_)
    ring
  have U1 : ∀ k, Ord 1 fun h => m.l k * midB (h, z h) k - m.p k * power m (h, z h) := fun k =>
    ((ord_midB F k).const_mul (m.l k)).sub (T.opower.const_mul (m.p k))
  have dev : ∀ k, ∀ᶠ h in 𝓝[>] 0, (2 * m.γr + al1 m (h, z h) * (1 + al m (h, z h))) * ((z h).2.2 k - m.p k) =
      al1 m (h, z h) * h * be m (h, z h) * (m.l k * midB (h, z h) k - m.p k * power m (h, z h)) +
        h ^ 2 * be m (h, z h) * m.γr / 2 * (m.l k * ((z h).2.2 k - m.p k) - m.p k * ∑ i, m.l i * ((z h).2.2 i - m.p i)) := fun k => by
    filter_upwards [F.fix, F.speed, F.good, self_mem_nhdsWithin] with h h1 h2 h3 h0 using fixed_dev h3.2.ne' h0 h1 h2 k
  have V : ∀ {j : ℕ}, (∀ k, Ord j fun h => (z h).2.2 k - m.p k) → ∀ k, Ord (j + 2) fun h =>
      h ^ 2 * be m (h, z h) * m.γr / 2 * (m.l k * ((z h).2.2 k - m.p k) - m.p k * ∑ i, m.l i * ((z h).2.2 i - m.p i)) := fun {j} hj k => by
    refine ((((H.mul H).mul B0).mul (((hj k).const_mul (m.l k)).sub ((Ord.sum fun i (_ : i ∈ Finset.univ) => (hj i).const_mul (m.l i)).const_mul
      (m.p k)))).const_mul (m.γr / 2)).mono (by omega) |>.congr (.of_forall fun h => ?_)
    ring
  have e2 : ∀ k, Ord 2 fun h => (z h).2.2 k - m.p k := fun k => by
    refine ((((((L0.mul H).mul B0).mul (U1 k)).add ((V oe k).mono (by norm_num))).sub (D1.mul (oe k))).const_mul
      (1 / (2 * (m.γn + m.γr)))).congr ((dev k).mono fun h hh => ?_)
    rw [← hh]; field_simp; ring
  refine ⟨e2, fun g => ?_⟩
  have LB : Ord 1 fun h => al1 m (h, z h) * be m (h, z h) - m.γn := by
    refine ((T.oal1.mul B0).add (T.obe.const_mul m.γn)).congr (.of_forall fun h => ?_)
    ring
  have K : Ord 3 fun h => al1 m (h, z h) * h * be m (h, z h) * (m.l g * midB (h, z h) g - m.p g * power m (h, z h)) -
      m.γn * h ^ 2 * m.p g * (m.l g - mean m) / 2 := by
    refine (((LB.mul H).mul (U1 g)).add ((H.mul (((B2 g).const_mul (m.l g)).sub (P2.const_mul (m.p g)))).const_mul m.γn)).congr (.of_forall fun h => ?_)
    ring
  refine (((K.add ((V e2 g).mono (by norm_num))).sub (D1.mul (e2 g))).const_mul (1 / (2 * (m.γn + m.γr)))).congr ((dev g).mono fun h hh => ?_)
  have hh' := hh
  rw [← sub_eq_iff_eq_add'] at hh'
  rw [← hh']; field_simp; ring

theorem midA_algebra {v N K A c l h r p y : ℝ} (hv : v ≠ 0) (e : 2 * v * (l * A) = (N + 1) * (2 * (h * r * (c - p)) + c) + N * h * y * (c - p)) :
    1 / 2 * (v⁻¹ * ((N + 1 - 2 * v * (1 + (K / 12 - K ^ 2 / 720))) * c + 2 * ((N + 1) * (h * r * (c - p))) + y * (N * h * (c - p)))) =
      l * A - (1 + (K / 12 - K ^ 2 / 720)) * c := by
  have R : (N + 1 - 2 * v * (1 + (K / 12 - K ^ 2 / 720))) * c + 2 * ((N + 1) * (h * r * (c - p))) + y * (N * h * (c - p)) =
      2 * v * (l * A - (1 + (K / 12 - K ^ 2 / 720)) * c) := by linear_combination -e
  rw [R, ← mul_assoc v⁻¹, mul_left_comm v⁻¹, inv_mul_cancel₀ hv]; ring

/-- The averages `l |y|² / D` at the midpoint. -/
theorem ord_midA (F : Family m z) (g : ι) :
    Ord 3 fun h => m.l g * midA (h, z h) g - (1 + (kick m (h, z h) / 12 - kick m (h, z h) ^ 2 / 720)) * (z h).2.2 g := by
  have T := turn_orders F
  obtain ⟨r, r0, hr⟩ := ord_b F
  have e2 := (ord_dev F).1 g
  have H := Ord.var
  have Z0 : Ord 0 fun h => Zt (tilt m (h, z h)) (kick m (h, z h)) := Ord.bounded (k := 0) T.onorm
  have R3 := turn_expansion T.okick T.otilt
  have vi := Ord.inv_bounded (k := 0) T.oslope
  have bβ := (H.mul r0).mul e2
  refine ((vi.mul (((R3.mul (ord_c F g)).add (((Z0.add (Ord.const 1)).mul bβ).const_mul 2)).add (((Z0.mul H).mul e2).const_mul m.γr))).const_mul
    (1 / 2)).congr ?_
  have vt : ∀ᶠ h in 𝓝[>] 0, S 1 (kick m (h, z h)) + S 2 (kick m (h, z h)) * tilt m (h, z h) ≠ 0 := by
    have t : Tendsto (fun h => S 1 (kick m (h, z h)) + S 2 (kick m (h, z h)) * tilt m (h, z h)) (𝓝[>] 0) (𝓝 1) := by
      simpa using (Ord.tendsto (k := 0) T.oslope).add_const 1
    exact t.eventually_ne one_ne_zero
  filter_upwards [F.fix, F.good, self_mem_nhdsWithin, hr g, vt] with h h1 h3 h0 hb hv
  exact midA_algebra hv (fixed_pos h3.2.ne' h0 h1 g hb)

/-- **The expansion of the variances at the fixed point.** -/
theorem expansion (F : Family m z) (g : ι) : Ord 3 fun h => m.l g * (z h).1 g / m.p g - 1 - m.γn * h / 6 + m.γn ^ 2 * h ^ 2 / 180 -
    h ^ 2 * (mean m / 12 - m.l g / 4 + m.γn / (m.γn + m.γr) / 4 * (m.l g - mean m)) := by
  have T := turn_orders F
  obtain ⟨r, r0, hr⟩ := ord_b F
  obtain ⟨e2, e3⟩ := ord_dev F
  have H := Ord.var
  have H2 := H.mul H
  have f0 : Ord 0 fun h => force m (h, z h) := Ord.bounded (k := 0) T.oforce
  have hb : Ord 3 fun h => h * (z h).2.1 g :=
    (H.mul (H.mul ((H.mul r0).mul (e2 g)))).mono (by norm_num) |>.congr ((hr g).mono fun h hh => by rw [← hh])
  have q1 : Ord 1 fun h => kick m (h, z h) / 12 - kick m (h, z h) ^ 2 / 720 := by
    refine ((T.okick.const_mul (1 / 12)).sub (((T.okick.mul T.okick).mono one_le_two).const_mul (1 / 720))).congr (.of_forall fun h => ?_)
    ring
  have k3 : Ord 3 fun h => kick m (h, z h) / 12 - kick m (h, z h) ^ 2 / 720 - m.γn * h / 6 + m.γn ^ 2 * h ^ 2 / 180 - h ^ 2 * mean m / 12 := by
    refine (((H2.mul T.oforce).const_mul (1 / 12)).sub ((H2.mul ((H.mul f0).mul (((H.mul f0).mono (Nat.zero_le 1)).add
      (Ord.const (4 * m.γn))))).const_mul (1 / 720))).congr (.of_forall fun h => ?_)
    have ek : kick m (h, z h) = h * (h * force m (h, z h) + 2 * m.γn) := rfl
    rw [ek]; ring
  have p0 := (m.p_pos g).ne'
  refine ((((((ord_midA F g).sub (hb.const_mul (m.l g))).add (q1.mul (e2 g))).add (e3 g)).add
    ((k3.const_mul (m.p g)).sub (((H2.mul (e2 g)).const_mul (m.l g / 4)).mono (by norm_num)))).const_mul (1 / m.p g)).congr (.of_forall fun h => ?_)
  have eA : midA (h, z h) g = (z h).1 g + h * (z h).2.1 g + h ^ 2 / 4 * (z h).2.2 g := rfl
  rw [eA]
  field_simp
  ring

end RTS.UnequalScales
