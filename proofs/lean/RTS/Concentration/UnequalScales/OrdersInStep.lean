import RTS.Concentration.UniformStep.KickCoefficients

/-!
# Orders in the size of the step

This file belongs to `prop:f-unequal-steps`, the bias of the steps for unequal curvatures, in the second online appendix of the constant-speed
paper. `Ord k f` means that `f h` is of the order `h ^ k` as `h` decreases to zero. The file contains the rules for sums and products of such functions, and
the expansion of the normalizer and the slope of the turn (`turn_expansion`). The latter is the series `x coth x = 1 + x² / 3 - x⁴ / 45 + ...` in disguise.
-/

open Filter Topology Set Asymptotics
open scoped Nat
open RTS.DstarSmooth (S Zt contDiff_S S_eq)

namespace RTS.UnequalScales

/-! ### Orders in the size of the step -/

/-- `f` is of the order `h ^ k` as `h` decreases to zero. -/
def Ord (k : ℕ) (f : ℝ → ℝ) : Prop := f =O[𝓝[>] 0] fun h : ℝ => h ^ k

namespace Ord

variable {j k : ℕ} {f g : ℝ → ℝ}

theorem add (hf : Ord k f) (hg : Ord k g) : Ord k fun h => f h + g h := IsBigO.add hf hg

theorem sub (hf : Ord k f) (hg : Ord k g) : Ord k fun h => f h - g h := IsBigO.sub hf hg

theorem mul (hf : Ord j f) (hg : Ord k g) : Ord (j + k) fun h => f h * g h :=
  (IsBigO.mul hf hg).congr_right fun h => (pow_add h j k).symm

theorem const_mul (c : ℝ) (hf : Ord k f) : Ord k fun h => c * f h := IsBigO.const_mul_left hf c

theorem mono (hf : Ord j f) (hjk : k ≤ j) : Ord k f := by
  refine IsBigO.trans hf (IsBigO.of_bound 1 ?_)
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with h hh
  rw [one_mul, Real.norm_of_nonneg (pow_nonneg hh.1.le _), Real.norm_of_nonneg (pow_nonneg hh.1.le _)]
  exact pow_le_pow_of_le_one hh.1.le hh.2.le hjk

theorem congr (hf : Ord k f) (h : ∀ᶠ h in 𝓝[>] 0, f h = g h) : Ord k g := IsBigO.congr' hf h .rfl

theorem of_tendsto {a : ℝ} (h : Tendsto f (𝓝[>] 0) (𝓝 a)) : Ord 0 f := by
  have := h.isBigO_one ℝ; simpa [Ord] using this

theorem const (c : ℝ) : Ord 0 fun _ => c := of_tendsto tendsto_const_nhds

theorem var : Ord 1 fun h => h := by simpa [Ord] using isBigO_refl (fun h : ℝ => h) (𝓝[>] 0)

theorem sum {ι : Type*} {s : Finset ι} {f : ι → ℝ → ℝ} (h : ∀ i ∈ s, Ord k (f i)) : Ord k fun x => ∑ i ∈ s, f i x :=
  (IsBigO.sum h).congr_left fun x => Finset.sum_apply x s f

theorem tendsto (hf : Ord (k + 1) f) : Tendsto f (𝓝[>] 0) (𝓝 0) := by
  refine IsBigO.trans_tendsto hf ?_
  have : Tendsto (fun h : ℝ => h ^ (k + 1)) (𝓝 0) (𝓝 0) := by simpa using (continuous_pow (k + 1)).tendsto (0 : ℝ)
  exact this.mono_left nhdsWithin_le_nhds

/-- A function that differs from a constant by a small term is bounded. -/
theorem bounded {c : ℝ} (hf : Ord (k + 1) fun h => f h - c) : Ord 0 f := by
  refine of_tendsto (a := c) ?_
  simpa using hf.tendsto.add_const c

/-- The inverse of a function that tends to one is bounded. -/
theorem inv_bounded (hf : Ord (k + 1) fun h => f h - 1) : Ord 0 fun h => (f h)⁻¹ := by
  have : Tendsto f (𝓝[>] 0) (𝓝 1) := by simpa using hf.tendsto.add_const 1
  exact of_tendsto (this.inv₀ one_ne_zero)

end Ord

/-- The first term of the series of the entire function `S k`. -/
theorem S_step (k : ℕ) (x : ℝ) : S k x = 1 / (k ! : ℝ) + x * S (k + 2) x := by
  have s : Summable fun n : ℕ => x ^ n / ((2 * n + k)! : ℝ) := by
    refine Summable.of_norm_bounded (g := fun n : ℕ => |x| ^ n / (n ! : ℝ)) (Real.summable_pow_div_factorial |x|) fun n => ?_
    rw [norm_div, norm_pow, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast Nat.factorial_le (by omega))
  rw [S_eq, S_eq, s.tsum_eq_zero_add, ← tsum_mul_left]
  congr 1
  · simp
  · refine tsum_congr fun n => ?_
    rw [show 2 * (n + 1) + k = 2 * n + (k + 2) by ring, pow_succ]; ring

theorem Ord.S_bounded {x : ℝ → ℝ} (hx : Ord 1 x) (k : ℕ) : Ord 0 fun h => S k (x h) :=
  Ord.of_tendsto (((contDiff_S k (n := 0)).continuous.tendsto 0).comp (Ord.tendsto (k := 0) hx))

/-- The normalizer and the slope of the turn, as functions of the squared size `x` and the tilt `w` of the kick. -/
theorem turn_expansion {x w : ℝ → ℝ} (hx : Ord 1 x) (hw : Ord 2 w) :
    Ord 3 fun h => Zt (w h) (x h) + 1 - 2 * (S 1 (x h) + S 2 (x h) * w h) * (1 + (x h / 12 - x h ^ 2 / 720)) := by
  have q1 : Ord 1 fun h => x h / 12 - x h ^ 2 / 720 := by
    refine ((hx.const_mul (1 / 12)).sub (((hx.mul hx).mono one_le_two).const_mul (1 / 720))).congr (.of_forall fun h => ?_)
    ring
  have q0 : Ord 0 fun h => 1 + (x h / 12 - x h ^ 2 / 720) := (Ord.const 1).add (q1.mono (Nat.zero_le 1))
  have s1 : ∀ x, S 1 x = 1 + x * S 3 x := fun x => by rw [S_step 1 x]; norm_num
  have s1' : ∀ x, S 1 x = 1 + x / 6 + x ^ 2 / 120 + x ^ 3 * S 7 x := fun x => by
    rw [S_step 1 x, S_step (1 + 2) x, S_step (1 + 2 + 2) x]; norm_num [Nat.factorial]; ring
  have s2 : ∀ x, S 2 x = 1 / 2 + x * S 4 x := fun x => by rw [S_step 2 x]; norm_num [Nat.factorial]
  have s2' : ∀ x, S 2 x = 1 / 2 + x / 24 + x ^ 2 * S 6 x := fun x => by
    rw [S_step 2 x, S_step (2 + 2) x]; norm_num [Nat.factorial]; ring
  have t1 := ((hx.mul hx).mul hx).mul ((((hx.S_bounded 6).sub (((hx.S_bounded 7).mul q0).const_mul 2)).sub (Ord.const (1 / 1080))).add
    ((hx.mono (Nat.zero_le 1)).const_mul (1 / 43200)))
  have t2 := hw.mul (((hx.mul (hx.S_bounded 3)).sub ((hx.mul ((hx.S_bounded 4).mul q0)).const_mul 2)).sub q1)
  refine (t1.add t2).congr (.of_forall fun h => ?_)
  obtain ⟨x, hx⟩ : ∃ y, y = x h := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ y, y = w h := ⟨_, rfl⟩
  rw [Zt, ← hx, ← hw]
  linear_combination (2 * (1 + (x / 12 - x ^ 2 / 720))) * s1' x - x * s2' x - w * s1 x + 2 * w * (1 + (x / 12 - x ^ 2 / 720)) * s2 x

end RTS.UnequalScales
