import Mathlib

/-!
# Uniform Taylor expansions on compact sets (paper: `thm:shadow`, `prop:palindromic`, `rem:h4`)

`Exp K n f` says that `f z h` has a Taylor polynomial of degree `n - 1` in `h` with coefficients that are
continuous in `z` on `K`, and a remainder bounded by `C |h|^n` for all `z ∈ K` and `|h| ≤ 1`.
`exists_exp` proves this for every function that is jointly `C^n` near `K × [-1, 1]`, with `K` compact.
`odd_gain` is the step that removes an even order by reversal.
-/

open Set Filter Topology Finset
open scoped ContDiff

namespace RTS.ShadowTaylor

/-! ### The mean value estimate -/

/-- If `|f' - p'| ≤ C |u|^k` between `0` and `t` and `f 0 = p 0`, then `|f t - p t| ≤ C |t|^(k+1)`. -/
theorem gain_abs {f p f' p' : ℝ → ℝ} {t C : ℝ} (k : ℕ) (hC : 0 ≤ C)
    (hf : ∀ u, |u| ≤ |t| → HasDerivAt f (f' u) u) (hp : ∀ u, HasDerivAt p (p' u) u) (h0 : f 0 = p 0)
    (hd : ∀ u, |u| ≤ |t| → |f' u - p' u| ≤ C * |u| ^ k) : |f t - p t| ≤ C * |t| ^ (k + 1) := by
  have key : ∀ u ∈ uIcc 0 t, |u| ≤ |t| := fun u hu => by
    have := abs_sub_left_of_mem_uIcc hu
    simpa using this
  have := (convex_uIcc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun u => f u - p u)
    (fun u hu => ((hf u (key u hu)).fun_sub (hp u)).hasDerivWithinAt) (C := C * |t| ^ k) (fun u hu =>
      (hd u (key u hu)).trans (by have := key u hu; gcongr))
    left_mem_uIcc right_mem_uIcc
  simp only [h0, sub_self, sub_zero, Real.norm_eq_abs] at this
  exact this.trans (le_of_eq (by ring))

/-! ### Expansions -/

variable {X : Type*} [TopologicalSpace X]

/-- A Taylor expansion of `f z h` in `h` to the order `n`, uniform for `z ∈ K`. -/
def Exp (K : Set X) (n : ℕ) (f : X → ℝ → ℝ) : Prop :=
  ∃ a : ℕ → X → ℝ, (∀ k < n, ContinuousOn (a k) K) ∧ ∃ C, 0 ≤ C ∧ ∀ z ∈ K, ∀ h, |h| ≤ 1 →
    |f z h - ∑ k ∈ range n, a k z * h ^ k| ≤ C * |h| ^ n

theorem Exp.congr {K : Set X} {n : ℕ} {f g : X → ℝ → ℝ} (hf : Exp K n f)
    (h : ∀ z ∈ K, ∀ h, |h| ≤ 1 → f z h = g z h) : Exp K n g := by
  obtain ⟨a, ha, C, hC, hb⟩ := hf
  exact ⟨a, ha, C, hC, fun z hz t ht => by rw [← h z hz t ht]; exact hb z hz t ht⟩

theorem Exp.add {K : Set X} {n : ℕ} {f g : X → ℝ → ℝ} (hf : Exp K n f) (hg : Exp K n g) :
    Exp K n fun z h => f z h + g z h := by
  obtain ⟨a, ha, C, hC, hb⟩ := hf
  obtain ⟨a', ha', C', hC', hb'⟩ := hg
  refine ⟨fun k z => a k z + a' k z, fun k hk => (ha k hk).add (ha' k hk), C + C', by positivity, fun z hz h hh => ?_⟩
  have e : f z h + g z h - ∑ k ∈ range n, (a k z + a' k z) * h ^ k =
      (f z h - ∑ k ∈ range n, a k z * h ^ k) + (g z h - ∑ k ∈ range n, a' k z * h ^ k) := by
    simp only [add_mul, sum_add_distrib]; ring
  rw [e, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hb z hz h hh) (hb' z hz h hh))

/-- Multiplication by `h` raises the order. -/
theorem Exp.mul_var {K : Set X} {n : ℕ} {f : X → ℝ → ℝ} (hf : Exp K n f) :
    Exp K (n + 1) fun z h => h * f z h := by
  obtain ⟨a, ha, C, hC, hb⟩ := hf
  refine ⟨fun k z => Nat.casesOn k 0 fun j => a j z, fun k hk => ?_, C, hC, fun z hz h hh => ?_⟩
  · cases k with
    | zero => exact continuousOn_const
    | succ j => exact ha j (by omega)
  · rw [sum_range_succ']
    have e : h * f z h - (∑ k ∈ range n, a k z * h ^ (k + 1) + 0 * h ^ 0) =
        h * (f z h - ∑ k ∈ range n, a k z * h ^ k) := by
      rw [mul_sub, mul_sum]; congr 1; rw [zero_mul, add_zero]
      exact sum_congr rfl fun k _ => by ring
    refine (congrArg abs e).le.trans ?_
    rw [abs_mul, pow_succ]
    calc |h| * _ ≤ |h| * (C * |h| ^ n) := by gcongr; exact hb z hz h hh
      _ = _ := by ring

theorem Exp.comp {Y : Type*} [TopologicalSpace Y] {K : Set X} {n : ℕ} {f : X → ℝ → ℝ} (hf : Exp K n f)
    {i : Y → X} (hi : Continuous i) {K' : Set Y} (hK : ∀ y ∈ K', i y ∈ K) : Exp K' n fun y h => f (i y) h := by
  obtain ⟨a, ha, C, hC, hb⟩ := hf
  exact ⟨fun k y => a k (i y), fun k hk => (ha k hk).comp hi.continuousOn hK, C, hC,
    fun y hy h hh => hb (i y) (hK y hy) h hh⟩

theorem Exp.mono {K K' : Set X} {n : ℕ} {f : X → ℝ → ℝ} (hf : Exp K n f) (h : K' ⊆ K) : Exp K' n f :=
  hf.comp continuous_id fun _ hy => h hy

section smooth
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The derivative in the last variable. -/
noncomputable def dt (f : P × ℝ → ℝ) (z : P × ℝ) : ℝ := fderiv ℝ f z (0, 1)

theorem hasDerivAt_dt {f : P × ℝ → ℝ} {p : P} {h : ℝ} (hf : DifferentiableAt ℝ f (p, h)) :
    HasDerivAt (fun t => f (p, t)) (dt f (p, h)) h := by
  have h1 : HasDerivAt (fun t : ℝ => (p, t)) ((0 : P), (1 : ℝ)) h := (hasDerivAt_const h p).prodMk (hasDerivAt_id h)
  exact hf.hasFDerivAt.comp_hasDerivAt h h1

/-- Taylor's formula with a remainder that is uniform on a compact set. -/
theorem exists_exp {K : Set P} (hK : IsCompact K) (n : ℕ) : ∀ f : P × ℝ → ℝ,
    (∀ p ∈ K, ∀ h, |h| ≤ 1 → ContDiffAt ℝ n f (p, h)) → Exp K n fun p h => f (p, h) := by
  induction n with
  | zero =>
    intro f hf
    have c : ContinuousOn f (K ×ˢ Icc (-1 : ℝ) 1) := fun z hz =>
      (hf z.1 hz.1 z.2 (abs_le.mpr hz.2)).continuousAt.continuousWithinAt
    obtain ⟨C, hC⟩ := (hK.prod isCompact_Icc).exists_bound_of_continuousOn c
    refine ⟨fun _ _ => 0, by simp, max C 0, le_max_right _ _, fun z hz h hh => ?_⟩
    have := hC (z, h) ⟨hz, abs_le.mp hh⟩
    simp only [Real.norm_eq_abs] at this
    simpa using Or.inl this
  | succ n ih =>
    intro f hf
    have d : ∀ p ∈ K, ∀ h, |h| ≤ 1 → ContDiffAt ℝ n (dt f) (p, h) := fun p hp h hh => by
      have := (hf p hp h hh).fderiv_right (m := (n : WithTop ℕ∞)) (by norm_cast)
      exact this.clm_apply contDiffAt_const
    obtain ⟨b, hb, C, hC, hB⟩ := ih (dt f) d
    refine ⟨fun k p => Nat.casesOn k (f (p, 0)) fun j => b j p / (j + 1), fun k hk => ?_, C, hC, fun p hp h hh => ?_⟩
    · cases k with
      | zero =>
        intro p hp
        have h1 := (hf p hp 0 (by simp)).continuousAt
        exact (h1.comp (f := fun p : P => (p, (0 : ℝ))) (by fun_prop)).continuousWithinAt
      | succ j => exact (hb j (by omega)).div_const _
    · refine gain_abs (f := fun t => f (p, t))
        (p := fun t => ∑ k ∈ range (n + 1), (Nat.casesOn k (f (p, 0)) fun j => b j p / (j + 1) : ℝ) * t ^ k)
        (f' := fun t => dt f (p, t)) (p' := fun t => ∑ k ∈ range n, b k p * t ^ k) n hC
        (fun u hu => hasDerivAt_dt ((hf p hp u (hu.trans hh)).differentiableAt (by norm_cast)))
        (fun u => ?_) ?_ (fun u hu => hB p hp u (hu.trans hh))
      · simp only [sum_range_succ' _ n]
        have : HasDerivAt (fun t : ℝ => ∑ k ∈ range n, b k p / (k + 1) * t ^ (k + 1))
            (∑ k ∈ range n, b k p * u ^ k) u := by
          refine HasDerivAt.fun_sum fun k _ => ?_
          have := (hasDerivAt_pow (k + 1) u).const_mul (b k p / (k + 1))
          refine this.congr_deriv ?_
          have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
          push_cast
          field_simp
        simpa using this.add_const (f (p, 0) * u ^ 0)
      · simp [sum_range_succ']

end smooth

/-! ### Coefficients -/

/-- A polynomial that is `o(h^m)` at `0` has no terms up to the order `m`. -/
theorem coeff_zero (m : ℕ) : ∀ (n : ℕ) (a : ℕ → ℝ),
    Tendsto (fun h : ℝ => (∑ k ∈ range n, a k * h ^ k) / h ^ m) (𝓝[≠] 0) (𝓝 0) → ∀ k ≤ m, k < n → a k = 0 := by
  induction m with
  | zero =>
    intro n a h k hk hn
    obtain rfl : k = 0 := by omega
    obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    have c : Tendsto (fun h : ℝ => ∑ k ∈ range (n + 1), a k * h ^ k) (𝓝[≠] 0)
        (𝓝 (∑ k ∈ range (n + 1), a k * (0 : ℝ) ^ k)) :=
      ((by fun_prop : Continuous fun h : ℝ => ∑ k ∈ range (n + 1), a k * h ^ k).tendsto 0).mono_left
        nhdsWithin_le_nhds
    have := tendsto_nhds_unique c (by simpa using h)
    simpa [sum_range_succ'] using this
  | succ m ih =>
    intro n a h k hk hn
    obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    have h0 : a 0 = 0 := by
      refine ih (n + 1) a ?_ 0 (by omega) (by omega)
      have h1 : Tendsto (fun h : ℝ => h) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      have := h.mul h1
      rw [zero_mul] at this
      refine this.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht : t ≠ 0 := ht
      field_simp
      ring
    cases k with
    | zero => exact h0
    | succ k =>
      refine ih n (fun j => a (j + 1)) (h.congr' ?_) k (by omega) (by omega)
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht : t ≠ 0 := ht
      rw [sum_range_succ', h0, zero_mul, add_zero, pow_succ, div_eq_div_iff (by positivity) (by positivity),
        sum_mul, sum_mul]
      exact sum_congr rfl fun j _ => by ring

/-- `thm:shadow`, the parity step. Let `f` have a uniform expansion of the order `n + 1` on the compact `K'`,
let it be `o(h^m)` at every point with `n ≤ m + 1` and `n` even, and let it change sign under a reversal
`f (Ψ_h z) (-h) = -f z h`. Then `|f z h| ≤ C |h|^(n+1)`. -/
theorem odd_gain {K K' : Set X} {n m : ℕ} (hn : Even n) (hm : n ≤ m + 1) {f : X → ℝ → ℝ} (hf : Exp K' (n + 1) f)
    (hK : K ⊆ K') {Ψ : ℝ → X → X} {δ : ℝ} (hδ : 0 < δ) (hΨ : ∀ z ∈ K, ∀ h, |h| ≤ δ → Ψ h z ∈ K')
    (hc : ∀ z ∈ K, Tendsto (fun h => Ψ h z) (𝓝 0) (𝓝 z))
    (ho : ∀ z ∈ K', Tendsto (fun h => f z h / h ^ m) (𝓝[≠] 0) (𝓝 0))
    (hr : ∀ z ∈ K, ∀ h, f (Ψ h z) (-h) = -f z h) :
    ∃ C, 0 ≤ C ∧ ∀ z ∈ K, ∀ h, |h| ≤ 1 → |f z h| ≤ C * |h| ^ (n + 1) := by
  obtain ⟨a, ha, C, hC, hb⟩ := hf
  -- the coefficients below the order `n` vanish
  have low : ∀ z ∈ K', ∀ k < n, a k z = 0 := fun z hz k hk => by
    refine coeff_zero (n - 1) (n + 1) (fun k => a k z) ?_ k (by omega) (by omega)
    have e1 : Tendsto (fun h => f z h / h ^ (n - 1)) (𝓝[≠] 0) (𝓝 0) := by
      have c : Tendsto (fun h : ℝ => h ^ (m - (n - 1))) (𝓝[≠] 0) (𝓝 (0 ^ (m - (n - 1)))) :=
        ((continuous_pow _).tendsto 0).mono_left nhdsWithin_le_nhds
      have := (ho z hz).mul c
      rw [zero_mul] at this
      refine this.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht : t ≠ 0 := ht
      have : t ^ m = t ^ (n - 1) * t ^ (m - (n - 1)) := by rw [← pow_add]; congr 1; omega
      rw [this]; field_simp
    have e2 : Tendsto (fun h => (f z h - ∑ k ∈ range (n + 1), a k z * h ^ k) / h ^ (n - 1)) (𝓝[≠] 0) (𝓝 0) := by
      have c : Tendsto (fun h : ℝ => C * |h| ^ 2) (𝓝[≠] 0) (𝓝 0) := by
        have : Tendsto (fun h : ℝ => C * |h| ^ 2) (𝓝 0) (𝓝 (C * |(0 : ℝ)| ^ 2)) :=
          (by fun_prop : Continuous fun h : ℝ => C * |h| ^ 2).tendsto 0
        simpa using this.mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' ?_ c
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℝ) one_pos)] with t ht h1
      have ht : t ≠ 0 := ht
      have h1 : |t| ≤ 1 := by simpa using (mem_ball_zero_iff.mp h1).le
      have tp : 0 < |t| := abs_pos.mpr ht
      rw [Real.norm_eq_abs, abs_div, abs_pow, div_le_iff₀ (by positivity)]
      refine (hb z hz t h1).trans (le_of_eq ?_)
      rw [mul_assoc, ← pow_add]; congr 2; omega
    have := e1.sub e2
    rw [sub_zero] at this
    refine this.congr fun t => ?_
    rw [← sub_div]; congr 1; ring
  have e : ∀ z ∈ K', ∀ h, |h| ≤ 1 → |f z h - a n z * h ^ n| ≤ C * |h| ^ (n + 1) := fun z hz h hh => by
    have := hb z hz h hh
    rwa [sum_range_succ, sum_eq_zero fun k hk => by rw [low z hz k (Finset.mem_range.mp hk), zero_mul], zero_add] at this
  -- the coefficient of the order `n` vanishes by reversal
  have top : ∀ z ∈ K, a n z = 0 := fun z hz => by
    have c1 : Tendsto (fun h => a n (Ψ h z) + a n z) (𝓝[≠] 0) (𝓝 (a n z + a n z)) := by
      refine Tendsto.add_const _ ?_
      have h1 : Tendsto (fun h => Ψ h z) (𝓝[≠] 0) (𝓝[K'] z) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨(hc z hz).mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ)] with t ht
        exact hΨ z hz t (by simpa using (mem_ball_zero_iff.mp ht).le)
      exact (ha n (by omega) z (hK hz)).tendsto.comp h1
    have c2 : Tendsto (fun h => a n (Ψ h z) + a n z) (𝓝[≠] 0) (𝓝 0) := by
      have c : Tendsto (fun h : ℝ => 2 * C * |h|) (𝓝[≠] 0) (𝓝 0) := by
        have : Tendsto (fun h : ℝ => 2 * C * |h|) (𝓝 0) (𝓝 (2 * C * |(0 : ℝ)|)) :=
          (by fun_prop : Continuous fun h : ℝ => 2 * C * |h|).tendsto 0
        simpa using this.mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' ?_ c
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ),
        mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℝ) one_pos)] with t ht h2 h1
      have ht : t ≠ 0 := ht
      have h1 : |t| ≤ 1 := by simpa using (mem_ball_zero_iff.mp h1).le
      have h2 : |t| ≤ δ := by simpa using (mem_ball_zero_iff.mp h2).le
      have tp : 0 < |t| := abs_pos.mpr ht
      have b1 := e z (hK hz) t h1
      have b2 := e (Ψ t z) (hΨ z hz t h2) (-t) (by rwa [abs_neg])
      rw [hr z hz t, hn.neg_pow, abs_neg] at b2
      have b3 : |(a n (Ψ t z) + a n z) * t ^ n| ≤ 2 * C * |t| * |t| ^ n := by
        have : (a n (Ψ t z) + a n z) * t ^ n = -(f z t - a n z * t ^ n) - (-f z t - a n (Ψ t z) * t ^ n) := by ring
        rw [this]
        refine (abs_sub _ _).trans ?_
        rw [abs_neg]
        calc _ ≤ C * |t| ^ (n + 1) + C * |t| ^ (n + 1) := add_le_add b1 b2
          _ = _ := by ring
      rw [abs_mul, abs_pow] at b3
      exact le_of_mul_le_mul_right b3 (by positivity)
    have := tendsto_nhds_unique c1 c2
    linarith
  refine ⟨C, hC, fun z hz h hh => ?_⟩
  have := e z (hK hz) h hh
  rwa [top z hz, zero_mul, sub_zero] at this

/-- If moreover `f z h = b z h^n + o(h^n)` at every point, then the error is `O(h^(n+1))` uniformly on `K`. -/
theorem leading {K : Set X} {n : ℕ} {f : X → ℝ → ℝ} (hf : Exp K (n + 1) f) (b : X → ℝ)
    (ho : ∀ z ∈ K, Tendsto (fun h => (f z h - b z * h ^ n) / h ^ n) (𝓝[≠] 0) (𝓝 0)) :
    ∃ C, 0 ≤ C ∧ ∀ z ∈ K, ∀ h, |h| ≤ 1 → |f z h - b z * h ^ n| ≤ C * |h| ^ (n + 1) := by
  obtain ⟨a, -, C, hC, hb⟩ := hf
  have key : ∀ z ∈ K, ∀ k < n + 1, a k z - (if k = n then b z else 0) = 0 := fun z hz k hk => by
    refine coeff_zero n (n + 1) (fun k => a k z - if k = n then b z else 0) ?_ k (by omega) hk
    have e2 : Tendsto (fun h => (f z h - ∑ k ∈ range (n + 1), a k z * h ^ k) / h ^ n) (𝓝[≠] 0) (𝓝 0) := by
      have c : Tendsto (fun h : ℝ => C * |h|) (𝓝[≠] 0) (𝓝 0) := by
        have : Tendsto (fun h : ℝ => C * |h|) (𝓝 0) (𝓝 (C * |(0 : ℝ)|)) :=
          (by fun_prop : Continuous fun h : ℝ => C * |h|).tendsto 0
        simpa using this.mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' ?_ c
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℝ) one_pos)] with t ht h1
      have ht : t ≠ 0 := ht
      have h1 : |t| ≤ 1 := by simpa using (mem_ball_zero_iff.mp h1).le
      have tp : 0 < |t| := abs_pos.mpr ht
      rw [Real.norm_eq_abs, abs_div, abs_pow, div_le_iff₀ (by positivity)]
      exact (hb z hz t h1).trans (le_of_eq (by ring))
    have := (ho z hz).sub e2
    rw [sub_zero] at this
    refine this.congr fun t => ?_
    rw [← sub_div]; congr 1
    simp only [sub_mul, sum_sub_distrib, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq' (range (n + 1)) n]
    simp
  refine ⟨C, hC, fun z hz h hh => ?_⟩
  have e : ∑ k ∈ range (n + 1), a k z * h ^ k = b z * h ^ n := by
    have : ∀ k ∈ range (n + 1), a k z * h ^ k = if k = n then b z * h ^ n else 0 := fun k hk => by
      have := key z hz k (Finset.mem_range.mp hk)
      split_ifs at this ⊢ with hkn
      · subst hkn; rw [sub_eq_zero.mp this]
      · rw [sub_zero] at this; rw [this, zero_mul]
    rw [sum_congr rfl this, Finset.sum_ite_eq' (range (n + 1)) n]; simp
  rw [← e]; exact hb z hz h hh

end RTS.ShadowTaylor
