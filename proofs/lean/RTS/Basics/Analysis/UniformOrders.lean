import Mathlib

/-!
# Uniform order estimates

`Om l t M a b f` says `f = O(M^a t^b)` along `l`, in the regime `t → 0⁺`, `1 ≤ M`, `M t ≤ 1`. Taking
for `l` a filter on tuples of parameters makes such a statement a bound with one constant, uniform
in all of them.
-/

open Filter Topology Asymptotics

namespace RTS

variable {ι : Type*} {l : Filter ι} {t M : ι → ℝ}

structure Regime (l : Filter ι) (t M : ι → ℝ) : Prop where
  lim : Tendsto t l (𝓝 0)
  pos : ∀ᶠ i in l, 0 < t i
  one_le : ∀ᶠ i in l, 1 ≤ M i
  mul_le : ∀ᶠ i in l, M i * t i ≤ 1

def Om (l : Filter ι) (t M : ι → ℝ) (a b : ℕ) (f : ι → ℝ) : Prop :=
  f =O[l] fun i => M i ^ a * t i ^ b

namespace Om

variable {a b c d : ℕ} {f g : ι → ℝ}

theorem add (hf : Om l t M a b f) (hg : Om l t M a b g) : Om l t M a b fun i => f i + g i :=
  IsBigO.add hf hg

theorem sub (hf : Om l t M a b f) (hg : Om l t M a b g) : Om l t M a b fun i => f i - g i :=
  IsBigO.sub hf hg

theorem smul (r : ℝ) (hf : Om l t M a b f) : Om l t M a b fun i => r * f i :=
  IsBigO.const_mul_left hf r

theorem mul (hf : Om l t M a b f) (hg : Om l t M c d g) :
    Om l t M (a + c) (b + d) fun i => f i * g i :=
  (IsBigO.mul hf hg).congr_right fun i => by ring

theorem congr (hf : Om l t M a b f) (h : ∀ᶠ i in l, g i = f i) : Om l t M a b g :=
  (EventuallyEq.trans_isBigO h hf)

theorem of_le (hf : Om l t M a b f) (r : ℝ) (h : ∀ᶠ i in l, |g i| ≤ r * |f i|) : Om l t M a b g :=
  (IsBigO.of_bound r h).trans hf

theorem const (r : ℝ) : Om l t M 0 0 fun _ => r := by
  simpa [Om] using isBigO_const_const r (one_ne_zero (α := ℝ)) l

theorem bound (hf : Om l t M a b f) (R : Regime l t M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in l, |f i| ≤ C * (M i ^ a * t i ^ b) := by
  obtain ⟨C, hC⟩ := IsBigO.bound hf
  refine ⟨|C|, abs_nonneg C, ?_⟩
  filter_upwards [hC, R.pos, R.one_le] with i h h0 h1
  have : 0 < M i := by linarith
  have e : ‖M i ^ a * t i ^ b‖ = M i ^ a * t i ^ b := Real.norm_of_nonneg (by positivity)
  rw [e] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))

end Om

namespace Regime

variable {a b c d : ℕ} {f g : ι → ℝ} (R : Regime l t M)
include R

omit R in
theorem self : Om l t M 0 1 t := by simpa [Om] using isBigO_refl t l

theorem weaken (h : Om l t M a b f) (hab : d + (a - c) ≤ b) : Om l t M c d f := by
  refine h.trans (IsBigO.of_bound 1 ?_)
  filter_upwards [R.pos, R.one_le, R.mul_le] with i h0 h1 h2
  have M0 : 0 < M i := by linarith
  have t1 : t i ≤ 1 := by nlinarith
  rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  calc M i ^ a * t i ^ b ≤ M i ^ (c + (a - c)) * t i ^ (d + (a - c)) :=
        mul_le_mul (pow_le_pow_right₀ h1 (by omega)) (pow_le_pow_of_le_one h0.le t1 hab)
          (by positivity) (by positivity)
    _ = M i ^ c * t i ^ d * (M i * t i) ^ (a - c) := by rw [pow_add, pow_add, mul_pow]; ring
    _ ≤ M i ^ c * t i ^ d * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ (by positivity) h2) (by positivity)
    _ = _ := mul_one _

omit R in
theorem pow (n : ℕ) : Om l t M 0 n fun i => t i ^ n := by
  simpa [Om] using isBigO_refl (fun i => t i ^ n) l

theorem div (n : ℕ) (h : Om l t M a (b + n) f) : Om l t M a b fun i => f i / t i ^ n := by
  obtain ⟨C, -, hC⟩ := h.bound R
  refine IsBigO.of_bound C ?_
  filter_upwards [hC, R.pos, R.one_le] with i h h0 h1
  have : 0 < M i := by linarith
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos h0 n), div_le_iff₀ (pow_pos h0 n),
    Real.norm_of_nonneg (by positivity)]
  exact h.trans_eq (by ring)

theorem small (h : Om l t M a b f) (hab : a + 1 ≤ b) : Tendsto f l (𝓝 0) := by
  have := R.weaken (c := 0) (d := 1) h (by omega)
  refine IsBigO.trans_tendsto this ?_
  simpa using R.lim

theorem eventually_le (h : Om l t M a b f) (hab : a + 1 ≤ b) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ i in l, |f i| ≤ r := by
  have := (R.small h hab).abs
  rw [abs_zero] at this
  exact (this.eventually (gt_mem_nhds hr)).mono fun i hi => hi.le

end Regime

end RTS
