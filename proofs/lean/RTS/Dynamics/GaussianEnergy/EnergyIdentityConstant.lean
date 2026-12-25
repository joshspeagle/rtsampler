import RTS.Dynamics.GaussianEnergy.EnergyIdentity

/-!
# The constant `1/45` is optimal (paper: `lem:beskos-gamma`)

The slope of `Γ_r(δ, β)` in `β` at `β = 0` is `-(δ⁵/45)(1 + O(δ))`.
-/

open Real Filter Topology

namespace RTS.GammaSharp

open EnergyIdentity

/-- Slope of `E β s` in `β` at zero. -/
noncomputable def G (s : ℝ) : ℝ := 2 * s * p1 (tanh s) - 2 * tanh s - 2 * s ^ 2 / 3 * p2 (tanh s)

theorem shifts {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) (s : ℝ) :
    HasDerivAt (fun β => f (β + s)) (f' s) 0 ∧ HasDerivAt (fun β => f (β - s)) (f' (-s)) 0 := by
  exact ⟨HasDerivAt.comp_add_const 0 s (by rw [zero_add]; exact hf s),
    HasDerivAt.comp_sub_const 0 s (by rw [zero_sub]; exact hf (-s))⟩

theorem hasDerivAt_E (s : ℝ) : HasDerivAt (fun β => E β s) (G s) 0 := by
  have hlog : ∀ x, HasDerivAt (fun x => log (cosh x)) (tanh x) x := fun x => by
    rw [tanh_eq_sinh_div_cosh]; exact (hasDerivAt_cosh x).log (cosh_pos x).ne'
  obtain ⟨t1, t2⟩ := shifts hasDerivAt_tanh s
  obtain ⟨l1, l2⟩ := shifts hlog s
  obtain ⟨p1', p2'⟩ := shifts d1 s
  have h := (((t1.fun_add t2).const_mul s).fun_sub (l1.fun_sub l2)).fun_sub
    ((p1'.fun_sub p2').const_mul (s ^ 2 / 3))
  refine h.congr_deriv ?_
  simp only [G, tanh_neg, p1, p2]
  ring

/-- `sinh` and `cosh` to fifth order. -/
theorem sinh_taylor {s : ℝ} (hs : |s| ≤ 1) : |sinh s - (s + s ^ 3 / 6 + s ^ 5 / 120)| ≤ |s| ^ 6 ∧
    |cosh s - (1 + s ^ 2 / 2 + s ^ 4 / 24)| ≤ |s| ^ 6 := by
  have h1 := exp_bound hs (n := 6) (by norm_num)
  have h2 := exp_bound (x := -s) (by rwa [abs_neg]) (n := 6) (by norm_num)
  rw [abs_neg] at h2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h1 h2
  norm_num at h1 h2
  have p : 0 ≤ |s| ^ 6 := by positivity
  rw [abs_le] at h1 h2
  rw [sinh_eq, cosh_eq]
  constructor <;> rw [abs_le] <;> constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

/-- `|G s + 32 s⁵ / 45| ≤ 400 s⁶` for `0 ≤ s ≤ 1/3`. -/
theorem G_expand {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1 / 3) :
    G s * cosh s ^ 3 ≤ -(32 / 45) * s ^ 5 + 400 * s ^ 6 := by
  have hc := (cosh_pos s).ne'
  have e : G s * cosh s ^ 3 = 2 * s * cosh s - (sinh (3 * s) + sinh s) / 2 + 4 / 3 * s ^ 2 * sinh s := by
    have h3 : sinh (3 * s) = 4 * sinh s ^ 3 + 3 * sinh s := sinh_three_mul s
    have hcs := cosh_sq s
    rw [h3]
    simp only [G, p1, p2, tanh_eq_sinh_div_cosh]
    field_simp
    linear_combination (12 * s * cosh s + 8 * s ^ 2 * sinh s - 12 * sinh s) * hcs
  rw [e]
  obtain ⟨a1, a2⟩ := sinh_taylor (s := s) (by rw [abs_of_nonneg h0]; linarith)
  obtain ⟨b1, -⟩ := sinh_taylor (s := 3 * s) (by rw [abs_of_nonneg (by linarith)]; linarith)
  rw [abs_of_nonneg h0, abs_le] at a1 a2
  rw [abs_of_nonneg (by linarith : 0 ≤ 3 * s), abs_le] at b1
  have p6 : 0 ≤ s ^ 6 := by positivity
  have p7 : s ^ 7 ≤ s ^ 6 := pow_le_pow_of_le_one h0 (by linarith) (by norm_num)
  have p8 : s ^ 8 ≤ s ^ 6 := pow_le_pow_of_le_one h0 (by linarith) (by norm_num)
  have q1 : 2 * s * cosh s ≤ 2 * s * (1 + s ^ 2 / 2 + s ^ 4 / 24 + s ^ 6) :=
    mul_le_mul_of_nonneg_left (by linarith [a2.2]) (by linarith)
  have q2 : 4 / 3 * s ^ 2 * sinh s ≤ 4 / 3 * s ^ 2 * (s + s ^ 3 / 6 + s ^ 5 / 120 + s ^ 6) :=
    mul_le_mul_of_nonneg_left (by linarith [a1.2]) (by positivity)
  have p9 : 0 ≤ s ^ 5 := by positivity
  have b2 := b1.1
  have a3 := a1.1
  ring_nf at q1 q2 b2 a3 p7 p8 ⊢
  nlinarith

/-- `lem:beskos-gamma`: no constant below `1/45` works. -/
theorem sharp {C : ℝ} (hC : C < 1 / 45) : ∃ δ β : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < β ∧ β ≤ 1 ∧
    C * δ ^ 5 * |β| < |GamR δ β| := by
  -- a small step at which the slope exceeds `C δ⁵`
  obtain ⟨s, s0, s1, hs⟩ : ∃ s : ℝ, 0 < s ∧ s ≤ 1 / 3 ∧ C * (2 * s) ^ 5 < -G s := by
    have hcont : Tendsto (fun s : ℝ => (32 / 45 - 400 * s) - 32 * C * cosh s ^ 3) (𝓝[>] 0)
        (𝓝 ((32 / 45 - 400 * 0) - 32 * C * cosh 0 ^ 3)) := by
      have : Continuous fun s : ℝ => (32 / 45 - 400 * s) - 32 * C * cosh s ^ 3 := by fun_prop
      exact (this.tendsto 0).mono_left nhdsWithin_le_nhds
    have hpos : 0 < (32 / 45 - 400 * 0) - 32 * C * cosh 0 ^ 3 := by simp; linarith
    have h1 := hcont.eventually (lt_mem_nhds hpos)
    have h2 : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Set.Ioc (0:ℝ) (1 / 3) := Ioc_mem_nhdsGT (by norm_num)
    obtain ⟨s, h3, h4⟩ := (h1.and h2).exists
    refine ⟨s, h4.1, h4.2, ?_⟩
    have h5 := G_expand h4.1.le h4.2
    have hc : 0 < cosh s ^ 3 := by have := cosh_pos s; positivity
    have h6 : 0 < s ^ 5 := by have := h4.1; positivity
    refine lt_of_mul_lt_mul_right ?_ hc.le
    nlinarith [mul_pos h6 h3]
  -- the slope is reached as `β → 0`
  have hd := (hasDerivAt_E s).tendsto_slope_zero_right
  have E0 : E 0 s = 0 := by
    simp only [E, zero_add, zero_sub, tanh_neg, cosh_neg, p1]; ring
  simp only [zero_add, E0, sub_zero, smul_eq_mul] at hd
  have h1 := hd.eventually (gt_mem_nhds (show G s < -(C * (2 * s) ^ 5) by linarith))
  have h2 : ∀ᶠ β : ℝ in 𝓝[>] 0, β ∈ Set.Ioc (0:ℝ) 1 := Ioc_mem_nhdsGT (by norm_num)
  obtain ⟨β, h3, h4⟩ := (h1.and h2).exists
  refine ⟨2 * s, β, by linarith, by linarith, h4.1, h4.2, ?_⟩
  have h := rapidity_dm zero_le_one (2 * s) β
  rw [sqrt_one, one_mul, one_mul, one_mul] at h
  have e : GamR (2 * s) β = E β s := by
    rw [GamR, ← h]; simp only [Gam, E, p1, mul_div_cancel_left₀ s (two_ne_zero' ℝ)]; ring
  rw [e, abs_of_pos h4.1]
  have h5 : E β s < -(C * (2 * s) ^ 5) * β := by
    rw [inv_mul_eq_div, div_lt_iff₀ h4.1] at h3; exact h3
  linarith [neg_abs_le (E β s)]

end RTS.GammaSharp
