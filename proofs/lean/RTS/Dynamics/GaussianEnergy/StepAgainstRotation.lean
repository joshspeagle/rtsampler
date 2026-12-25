import RTS.Basics.Analysis.UniformOrders
import RTS.Dynamics.GaussianEnergy.EnergyIdentity

/-!
# One Gaussian step against a rotation, and the limit of the energy error
(paper: `lem:beskos-local`, `lem:beskos-orbit`, `thm:beskos`)

`t = D^{-1/8}`, so `D = t⁻⁸`, `n = D - 1`, `h = ℓ D^{1/4} = ℓ/t²` and `h_⊥ = ℓ t²`. The state is
`V = (m̃ + κ, q)`, written as the complex number `V.re + i V.im`.
-/

open Real Filter Topology

namespace RTS.RadialStep

/-! ### Pointwise bounds -/

theorem sinh_cosh_bounds {x : ℝ} (hx : |x| ≤ 1) :
    |sinh x - x - x ^ 3 / 6| ≤ |x| ^ 5 / 100 ∧ |cosh x - 1 - x ^ 2 / 2| ≤ |x| ^ 4 / 10 := by
  have hx' : |-x| ≤ 1 := by rwa [abs_neg]
  have a := exp_bound hx (n := 5) (by norm_num)
  have b := exp_bound hx' (n := 5) (by norm_num)
  have c := exp_bound hx (n := 4) (by norm_num)
  have d := exp_bound hx' (n := 4) (by norm_num)
  rw [abs_neg] at b d
  norm_num [Finset.sum_range_succ, Nat.factorial] at a b c d
  have p := pow_nonneg (abs_nonneg x) 4
  rw [sinh_eq, cosh_eq]
  rw [abs_le] at a b c d ⊢
  rw [abs_le]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith [a.1, a.2, b.1, b.2, c.1, c.2, d.1, d.2]

/-- `A = cosh²(δ/2) + sinh² β`. -/
noncomputable def A (δ β : ℝ) : ℝ := cosh (δ / 2) ^ 2 + sinh β ^ 2

theorem one_le_A (δ β : ℝ) : 1 ≤ A δ β := by
  rw [A, cosh_sq]; nlinarith [sq_nonneg (sinh (δ / 2)), sq_nonneg (sinh β)]

theorem A_bound {δ β : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (hβ : |β| ≤ 1) :
    |A δ β - 1 - δ ^ 2 / 4| ≤ δ ^ 4 + 4 * β ^ 2 := by
  have e : cosh (δ / 2) ^ 2 = (1 + cosh δ) / 2 := by
    have := cosh_two_mul (δ / 2)
    rw [mul_div_cancel₀ δ two_ne_zero] at this
    linarith [cosh_sq (δ / 2)]
  have c := (sinh_cosh_bounds (x := δ) (by rwa [abs_of_nonneg h0])).2
  rw [abs_of_nonneg h0] at c
  have s : |sinh β| ≤ 2 * |β| := by
    have a := (sinh_cosh_bounds hβ).1
    have b0 := abs_nonneg β
    have a1 : |β| ^ 5 ≤ |β| := by simpa using pow_le_of_le_one b0 hβ (n := 5) (by norm_num)
    have a2 : |β| ^ 3 ≤ |β| := by simpa using pow_le_of_le_one b0 hβ (n := 3) (by norm_num)
    have a3 : |β ^ 3 / 6| = |β| ^ 3 / 6 := by rw [abs_div, abs_pow]; norm_num
    have := abs_add_three (sinh β - β - β ^ 3 / 6) β (β ^ 3 / 6)
    rw [show sinh β - β - β ^ 3 / 6 + β + β ^ 3 / 6 = sinh β by ring, a3] at this
    linarith
  have s2 : sinh β ^ 2 ≤ 4 * β ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) s 2
    rwa [sq_abs, mul_pow, sq_abs, show (2 : ℝ) ^ 2 = 4 by norm_num] at this
  have p := pow_nonneg h0 4
  rw [A, e]
  rw [abs_le] at c ⊢
  constructor <;> nlinarith [sq_nonneg (sinh β), sq_nonneg β, c.1, c.2]

/-- `sinh δ / A = δ (1 - δ²/12)` up to `4 δ (δ⁴ + β²)`. -/
theorem q_bound {δ β : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (hβ : |β| ≤ 1) :
    |sinh δ / A δ β - δ * (1 - δ ^ 2 / 12)| ≤ 4 * δ * (δ ^ 4 + β ^ 2) := by
  have hA := one_le_A δ β
  have a := A_bound h0 h1 hβ
  have s := (sinh_cosh_bounds (x := δ) (by rwa [abs_of_nonneg h0])).1
  rw [abs_of_nonneg h0] at s
  set a' := A δ β - 1 - δ ^ 2 / 4
  set u := sinh δ - δ - δ ^ 3 / 6
  have e : sinh δ / A δ β - δ * (1 - δ ^ 2 / 12) =
      (u - δ * (1 - δ ^ 2 / 12) * a' + δ ^ 5 / 48) / A δ β := by
    field_simp; simp only [a', u]; ring
  have d1 : 0 ≤ 1 - δ ^ 2 / 12 := by nlinarith
  have d2 : δ * (1 - δ ^ 2 / 12) ≤ δ := by nlinarith [pow_nonneg h0 3]
  have p5 : δ ^ 5 = δ * δ ^ 4 := by ring
  have k : |δ * (1 - δ ^ 2 / 12) * a'| ≤ δ * (δ ^ 4 + 4 * β ^ 2) := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg h0 d1)]
    exact mul_le_mul d2 a (abs_nonneg _) h0
  have p := mul_nonneg h0 (pow_nonneg h0 4)
  rw [e, abs_div, abs_of_pos (by linarith : 0 < A δ β)]
  refine (div_le_self (abs_nonneg _) hA).trans ?_
  rw [abs_le] at k s ⊢
  constructor <;> nlinarith [k.1, k.2, s.1, s.2]

/-- `sinh δ sinh 2β / A² = 2 δ β` up to `100 δ |β| (δ² + β²)`. -/
theorem m_bound {δ β : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (hβ : |β| ≤ 1 / 2) :
    |sinh δ * sinh (2 * β) / A δ β ^ 2 - 2 * δ * β| ≤ 100 * δ * |β| * (δ ^ 2 + β ^ 2) := by
  have hA := one_le_A δ β
  have a := A_bound h0 h1 (hβ.trans (by norm_num))
  have s := (sinh_cosh_bounds (x := δ) (by rwa [abs_of_nonneg h0])).1
  have s' := (sinh_cosh_bounds (x := 2 * β) (by rw [abs_mul, abs_two]; linarith)).1
  rw [abs_of_nonneg h0] at s
  have b0 := abs_nonneg β
  obtain ⟨b, hb⟩ : ∃ b, b = |β| := ⟨_, rfl⟩
  have b2 : β ^ 2 = b ^ 2 := by rw [hb, sq_abs]
  rw [← hb] at b0 hβ ⊢
  have u1 : |sinh δ - δ| ≤ δ * δ ^ 2 := by
    have p : δ ^ 5 ≤ δ ^ 3 := pow_le_pow_of_le_one h0 h1 (by norm_num)
    rw [abs_le] at s ⊢; constructor <;> nlinarith [s.1, s.2, pow_nonneg h0 3]
  have v1 : |sinh (2 * β) - 2 * β| ≤ 2 * b * b ^ 2 := by
    have e1 : |(2 * β) ^ 3 / 6| = 4 / 3 * b ^ 3 := by
      rw [abs_div, abs_pow, abs_mul, ← hb]; norm_num; ring
    have e2 : |2 * β| ^ 5 = 32 * b ^ 5 := by rw [abs_mul, ← hb]; norm_num; ring
    have p : b ^ 5 ≤ b ^ 3 := pow_le_pow_of_le_one b0 (by linarith) (by norm_num)
    have := abs_add_le (sinh (2 * β) - 2 * β - (2 * β) ^ 3 / 6) ((2 * β) ^ 3 / 6)
    rw [sub_add_cancel, e1] at this
    rw [e2] at s'
    nlinarith [pow_nonneg b0 3]
  rw [b2] at a ⊢
  have A1 : A δ β - 1 ≤ 2 * δ ^ 2 + 4 * b ^ 2 := by
    have p : δ ^ 4 ≤ δ ^ 2 := pow_le_pow_of_le_one h0 h1 (by norm_num)
    have := (abs_le.mp a).2
    nlinarith [sq_nonneg δ]
  have A3 : A δ β - 1 ≤ 3 := by nlinarith
  have A2 : A δ β ^ 2 - 1 ≤ 20 * (δ ^ 2 + b ^ 2) := by
    nlinarith [sq_nonneg δ, sq_nonneg b]
  have A0 : 0 ≤ A δ β ^ 2 - 1 := by nlinarith
  set u := sinh δ - δ
  set v := sinh (2 * β) - 2 * β
  have e : sinh δ * sinh (2 * β) / A δ β ^ 2 - 2 * δ * β =
      (δ * v + 2 * β * u + u * v - 2 * δ * β * (A δ β ^ 2 - 1)) / A δ β ^ 2 := by
    have : A δ β ≠ 0 := by linarith
    field_simp; simp only [u, v]; ring
  have k1 : |δ * v| ≤ δ * (2 * b * b ^ 2) := by
    rw [abs_mul, abs_of_nonneg h0]; exact mul_le_mul_of_nonneg_left v1 h0
  have k2 : |2 * β * u| ≤ 2 * b * (δ * δ ^ 2) := by
    rw [abs_mul, abs_mul, abs_two, ← hb]; exact mul_le_mul_of_nonneg_left u1 (by positivity)
  have k3 : |u * v| ≤ δ * δ ^ 2 * (2 * b * b ^ 2) := by
    rw [abs_mul]; exact mul_le_mul u1 v1 (abs_nonneg _) (by positivity)
  have k4 : |2 * δ * β * (A δ β ^ 2 - 1)| ≤ 2 * δ * b * (20 * (δ ^ 2 + b ^ 2)) := by
    rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_nonneg h0, ← hb, abs_of_nonneg A0]
    exact mul_le_mul_of_nonneg_left A2 (by positivity)
  have k5 : δ * δ ^ 2 * (2 * b * b ^ 2) ≤ 2 * δ * b * b ^ 2 := by
    have : δ ^ 2 ≤ 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 2 * δ * b * b ^ 2)]
  have q0 : 0 ≤ δ * b * δ ^ 2 := by positivity
  have q1 : 0 ≤ δ * b * b ^ 2 := by positivity
  rw [e, abs_div, abs_of_pos (by positivity : 0 < A δ β ^ 2)]
  refine (div_le_self (abs_nonneg _) (by linarith)).trans ?_
  rw [abs_le] at k1 k2 k3 k4 ⊢
  constructor <;> nlinarith [k1.1, k1.2, k2.1, k2.2, k3.1, k3.2, k4.1, k4.2]

theorem abs_tanh_sub_le (x : ℝ) : |tanh x - x| ≤ |x| ^ 3 / 3 := by
  have h1 : ∀ s : ℝ, 0 ≤ s → |tanh s| ≤ 1 * s ^ 1 := fun s hs => by
    have := EnergyIdentity.abs_le_of_deriv (g := tanh) (g' := fun s => EnergyIdentity.p1 (tanh s))
      (k := 0) (C := 1) tanh_zero EnergyIdentity.hasDerivAt_tanh (fun s _ => by
        have h1 : tanh s ^ 2 ≤ 1 := by
          rw [tanh_eq_sinh_div_cosh, div_pow, div_le_one (by have := cosh_pos s; positivity),
            cosh_sq]
          linarith
        rw [EnergyIdentity.p1, abs_of_nonneg (by linarith)]; nlinarith [sq_nonneg (tanh s)]) hs
    simpa using this
  have h2 : ∀ s : ℝ, 0 ≤ s → |tanh s - s| ≤ s ^ 3 / 3 := fun s hs => by
    have := EnergyIdentity.abs_le_of_deriv (g := fun s => tanh s - s) (g' := fun s => -tanh s ^ 2)
      (k := 2) (C := 1) (by simp)
      (fun s => ((EnergyIdentity.hasDerivAt_tanh s).fun_sub (hasDerivAt_id' s)).congr_deriv
        (by simp only [EnergyIdentity.p1]; ring))
      (fun s hs => by
        rw [abs_neg, abs_pow, one_mul]
        have := pow_le_pow_left₀ (abs_nonneg _) (h1 s hs) 2
        simpa using this) hs
    norm_num at this ⊢; exact this
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]; exact h2 x h
  · have := h2 (-x) (by linarith)
    rw [tanh_neg, ← neg_sub', abs_neg] at this
    rwa [abs_of_nonpos h]

theorem artanh_bound {s : ℝ} (hs : |s| ≤ 1 / 2) : |artanh s - s| ≤ 8 * |s| ^ 3 := by
  obtain ⟨a, b⟩ := abs_le.mp hs
  have hm : s ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  set x := artanh s with hx
  have e : tanh x = s := tanh_artanh hm
  have h1 : |x| ≤ 2 * |s| := by
    have h2 : |x| ≤ |sinh x| := by
      rw [abs_sinh]; exact self_le_sinh_iff.mpr (abs_nonneg x)
    have h3 : 1 / 2 ≤ √(1 - s ^ 2) := le_sqrt_of_sq_le (by nlinarith)
    refine h2.trans ?_
    rw [hx, sinh_artanh hm, abs_div, abs_of_nonneg (sqrt_nonneg _), div_le_iff₀ (by linarith)]
    nlinarith [abs_nonneg s]
  have h4 := abs_tanh_sub_le x
  rw [e, abs_sub_comm] at h4
  have h5 := pow_le_pow_left₀ (abs_nonneg x) h1 3
  have : (2 * |s|) ^ 3 = 8 * |s| ^ 3 := by ring
  nlinarith [pow_nonneg (abs_nonneg s) 3]

/-! ### The step -/

noncomputable def nn (t : ℝ) : ℝ := 1 / t ^ 8 - 1
noncomputable def hh (ℓ t : ℝ) : ℝ := ℓ / t ^ 2
noncomputable def kap (ℓ : ℝ) : ℝ := √2 * ℓ ^ 2 / 12

/-- `P = |y|²` at the midpoint, with `m = n + √(2n) μ`. -/
noncomputable def PP (ℓ t μ q : ℝ) : ℝ := nn t + √(2 * nn t) * μ + (q + hh ℓ t / 2) ^ 2
noncomputable def del (ℓ t μ q : ℝ) : ℝ := hh ℓ t * (1 / nn t) * √(PP ℓ t μ q)
noncomputable def bet (ℓ t μ q : ℝ) : ℝ :=
  artanh ((q + hh ℓ t / 2) / √(PP ℓ t μ q)) - del ℓ t μ q / 2
/-- `y·u'` after the kick, `lem:beskos-step`(a). -/
noncomputable def pout (ℓ t μ q : ℝ) : ℝ :=
  √(PP ℓ t μ q) * tanh (bet ℓ t μ q - del ℓ t μ q / 2)
noncomputable def qout (ℓ t μ q : ℝ) : ℝ := pout ℓ t μ q + hh ℓ t / 2
noncomputable def muout (ℓ t μ q : ℝ) : ℝ :=
  (PP ℓ t μ q - pout ℓ t μ q ^ 2 - nn t) / √(2 * nn t)

/-! Normalized quantities. -/
noncomputable def kk (t : ℝ) : ℝ := 1 / √(1 - t ^ 8)
noncomputable def ep (ℓ t μ q : ℝ) : ℝ :=
  √2 * t ^ 4 * μ * kk t + (t ^ 4 * q + ℓ * t ^ 2 / 2) ^ 2 * kk t ^ 2
noncomputable def ww (ℓ t μ q : ℝ) : ℝ := √(1 + ep ℓ t μ q)

section exact

variable {ℓ t μ q : ℝ} (t0 : 0 < t) (t1 : t ^ 8 < 1)
include t0 t1

omit t0 in
theorem kk_pos : 0 < kk t := by have := sqrt_pos.mpr (sub_pos.mpr t1); unfold kk; positivity

theorem nn_eq : nn t = 1 / (kk t ^ 2 * t ^ 8) := by
  have h : 0 < 1 - t ^ 8 := sub_pos.mpr t1
  rw [kk, div_pow, sq_sqrt h.le, nn]; field_simp

theorem nn_pos : 0 < nn t := by
  have := kk_pos t1
  rw [nn_eq t0 t1]; positivity

theorem sqrt_nn : √(2 * nn t) = √2 / (kk t * t ^ 4) := by
  have := kk_pos t1
  rw [nn_eq t0 t1, show 2 * (1 / (kk t ^ 2 * t ^ 8)) = 2 / (kk t * t ^ 4) ^ 2 by ring,
    sqrt_div (by norm_num), sqrt_sq (by positivity)]

theorem PP_eq : PP ℓ t μ q = (1 + ep ℓ t μ q) / (kk t ^ 2 * t ^ 8) := by
  have := kk_pos t1
  rw [PP, sqrt_nn t0 t1, nn_eq t0 t1, ep, hh]; field_simp; ring

theorem sqrt_PP : √(PP ℓ t μ q) = ww ℓ t μ q / (kk t * t ^ 4) := by
  have := kk_pos t1
  rw [PP_eq t0 t1, show kk t ^ 2 * t ^ 8 = (kk t * t ^ 4) ^ 2 by ring,
    sqrt_div' _ (by positivity), sqrt_sq (by positivity), ww]

theorem del_eq : del ℓ t μ q = ℓ * t ^ 2 * kk t * ww ℓ t μ q := by
  have := kk_pos t1
  rw [del, sqrt_PP t0 t1, nn_eq t0 t1, hh]; field_simp

end exact

theorem ww_sq {ℓ t μ q : ℝ} (h : |ep ℓ t μ q| ≤ 1 / 2) : ww ℓ t μ q ^ 2 = 1 + ep ℓ t μ q :=
  sq_sqrt (by linarith [(abs_le.mp h).1])

theorem ww_nonneg (ℓ t μ q : ℝ) : 0 ≤ ww ℓ t μ q := sqrt_nonneg _

theorem PP_def (ℓ t μ q : ℝ) :
    PP ℓ t μ q = nn t + √(2 * nn t) * μ + (q + hh ℓ t / 2) ^ 2 := rfl

theorem ep_def (ℓ t μ q : ℝ) : ep ℓ t μ q =
    √2 * t ^ 4 * μ * kk t + (t ^ 4 * q + ℓ * t ^ 2 / 2) ^ 2 * kk t ^ 2 := rfl

/-! ### Order estimates -/

section orders

variable {ι : Type*} {l : Filter ι} {t M q μ : ι → ℝ} {ℓ : ℝ}

theorem om_kk (R : Regime l t M) : Om l t M 0 8 fun i => kk (t i) - 1 := by
  refine (Regime.pow 8).of_le 2 ?_
  filter_upwards [R.pos, R.eventually_le (Regime.pow 8) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2)]
    with i h0 h1
  rw [abs_of_pos (pow_pos h0 8)] at h1 ⊢
  set x := t i ^ 8
  have x0 : 0 < x := pow_pos h0 8
  have r2 : √(1 - x) ^ 2 = 1 - x := sq_sqrt (by linarith)
  have r1 : √(1 - x) ≤ 1 := sqrt_le_one.mpr (by linarith)
  have r0 := sqrt_nonneg (1 - x)
  have rh : 1 / 2 ≤ √(1 - x) := by nlinarith
  have e : kk (t i) - 1 = (1 - √(1 - x)) / √(1 - x) := by
    have : √(1 - x) ≠ 0 := by linarith
    change 1 / √(1 - x) - 1 = _
    field_simp
  rw [e, abs_of_nonneg (div_nonneg (by linarith) r0), div_le_iff₀ (by linarith)]
  nlinarith

theorem om_kk0 (R : Regime l t M) : Om l t M 0 0 fun i => kk (t i) :=
  ((R.weaken (om_kk R) (by norm_num)).add (Om.const 1)).congr (.of_forall fun i => by ring)

theorem om_ep (R : Regime l t M) (hq : Om l t M 1 0 q) (hμ : Om l t M 1 0 μ) :
    Om l t M 1 4 fun i => ep ℓ (t i) (μ i) (q i) := by
  have k := om_kk0 R
  have a : Om l t M 1 4 _ := R.weaken (((Regime.pow 4).mul (hμ.mul k)).smul √2) (by norm_num)
  have b : Om l t M 0 2 _ := (R.weaken ((Regime.pow 4).mul hq) (by norm_num)).add ((Regime.pow 2).smul (ℓ / 2))
  have c : Om l t M 1 4 _ := R.weaken ((b.mul b).mul (k.mul k)) (by norm_num)
  exact (a.add c).congr (.of_forall fun i => by simp only [ep]; ring)

theorem om_ww (R : Regime l t M) (hq : Om l t M 1 0 q) (hμ : Om l t M 1 0 μ) :
    Om l t M 1 4 (fun i => ww ℓ (t i) (μ i) (q i) - 1) ∧
      ∀ᶠ i in l, 1 / 2 ≤ ww ℓ (t i) (μ i) (q i) := by
  have e := om_ep (ℓ := ℓ) R hq hμ
  have h : ∀ᶠ i in l, |ww ℓ (t i) (μ i) (q i) - 1| ≤ 1 * |ep ℓ (t i) (μ i) (q i)| := by
    filter_upwards [R.eventually_le e (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2)] with i h
    obtain ⟨h1, h2⟩ := abs_le.mp h
    have w2 : ww ℓ (t i) (μ i) (q i) ^ 2 = 1 + ep ℓ (t i) (μ i) (q i) := ww_sq h
    have w0 := ww_nonneg ℓ (t i) (μ i) (q i)
    have : ep ℓ (t i) (μ i) (q i) = (ww ℓ (t i) (μ i) (q i) - 1) * (ww ℓ (t i) (μ i) (q i) + 1) := by
      linear_combination -w2
    rw [this, abs_mul, abs_of_nonneg (by linarith : 0 ≤ ww ℓ (t i) (μ i) (q i) + 1)]
    nlinarith [abs_nonneg (ww ℓ (t i) (μ i) (q i) - 1)]
  refine ⟨e.of_le 1 h, ?_⟩
  filter_upwards [h, R.eventually_le e (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2)] with i h h'
  linarith [(abs_le.mp h).1]

attribute [local irreducible] nn hh kap PP del bet pout qout muout kk ep ww A Om in
set_option maxHeartbeats 1600000 in
/-- All the estimates of `lem:beskos-local`, with `θ = √2 h_⊥`. -/
theorem estimates (hℓ : 0 < ℓ) (R : Regime l t M) (hq : Om l t M 1 0 q) (hμ : Om l t M 1 0 μ) :
    (∀ᶠ i in l, 0 < del ℓ (t i) (μ i) (q i) ∧ del ℓ (t i) (μ i) (q i) ≤ 2 * ℓ * t i ^ 2 ∧
      √(PP ℓ (t i) (μ i) (q i)) * tanh (bet ℓ (t i) (μ i) (q i) + del ℓ (t i) (μ i) (q i) / 2) =
        q i + hh ℓ (t i) / 2 ∧ 0 < PP ℓ (t i) (μ i) (q i)) ∧
    Om l t M 0 2 (fun i => del ℓ (t i) (μ i) (q i)) ∧
    Om l t M 1 4 (fun i => bet ℓ (t i) (μ i) (q i)) ∧
    Om l t M 1 4 (fun i => qout ℓ (t i) (μ i) (q i) - q i + √2 * ℓ * t i ^ 2 * (μ i + kap ℓ)) ∧
    Om l t M 1 4 (fun i => muout ℓ (t i) (μ i) (q i) - μ i - √2 * ℓ * t i ^ 2 * q i) := by
  have oe := om_ep (ℓ := ℓ) R hq hμ
  obtain ⟨ow, w2⟩ := om_ww (ℓ := ℓ) R hq hμ
  have ok := om_kk R
  have ok0 := om_kk0 R
  have ow0 : Om l t M 0 0 fun i => ww ℓ (t i) (μ i) (q i) :=
    ((R.weaken ow (by norm_num)).add (Om.const 1)).congr (.of_forall fun i => by ring)
  have oiw : Om l t M 0 0 fun i => (ww ℓ (t i) (μ i) (q i))⁻¹ :=
    (Om.const 2).of_le 1 (w2.mono fun i h => by
      rw [abs_inv, abs_two, abs_of_pos (by linarith), one_mul]
      exact inv_le_of_inv_le₀ (by norm_num) (by linarith))
  have t8 : ∀ᶠ i in l, 0 < t i ∧ t i ^ 8 < 1 := by
    filter_upwards [R.pos, R.eventually_le (Regime.pow 8) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2)]
      with i h0 h1
    exact ⟨h0, by linarith [(abs_le.mp h1).2]⟩
  have od : Om l t M 0 2 fun i => del ℓ (t i) (μ i) (q i) :=
    (((Regime.pow 2).mul (ok0.mul ow0)).smul ℓ).congr
      (t8.mono fun i h => by rw [del_eq h.1 h.2]; ring)
  -- the midpoint cosine
  obtain ⟨s, hs⟩ : ∃ s : ι → ℝ, s = fun i => (q i + hh ℓ (t i) / 2) / √(PP ℓ (t i) (μ i) (q i)) := ⟨_, rfl⟩
  have es : ∀ᶠ i in l, s i = kk (t i) * (t i ^ 4 * q i + ℓ / 2 * t i ^ 2) *
      (ww ℓ (t i) (μ i) (q i))⁻¹ := by
    filter_upwards [t8, w2] with i h hw
    have := kk_pos h.2
    have : 0 < ww ℓ (t i) (μ i) (q i) := by linarith
    have := h.1
    simp only [hs]; rw [sqrt_PP h.1 h.2, hh]; field_simp
  have os : Om l t M 0 2 s := by
    have b : Om l t M 0 2 _ :=
      (R.weaken ((Regime.pow 4).mul hq) (by norm_num)).add ((Regime.pow 2).smul (ℓ / 2))
    exact Om.congr ((ok0.mul b).mul oiw) es
  have s1 := R.eventually_le os (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨e3, he3⟩ : ∃ e3 : ι → ℝ, e3 = fun i => artanh (s i) - s i := ⟨_, rfl⟩
  have o3 : Om l t M 0 6 e3 := Om.of_le ((os.mul os).mul os) 8 (s1.mono fun i h => by
    simp only [he3]
    refine (artanh_bound h).trans_eq ?_
    rw [abs_mul, abs_mul]; ring)
  -- `√P β = B / k`, `B = q + O(M t²)`
  obtain ⟨B, hB⟩ : ∃ B : ι → ℝ, B = fun i => ww ℓ (t i) (μ i) (q i) * bet ℓ (t i) (μ i) (q i) / t i ^ 4 := ⟨_, rfl⟩
  have eB : ∀ᶠ i in l, B i - q i = (kk (t i) - 1) * q i -
      ℓ / 2 * (kk (t i) * (ep ℓ (t i) (μ i) (q i) / t i ^ 2)) +
      ww ℓ (t i) (μ i) (q i) * (e3 i / t i ^ 4) := by
    filter_upwards [t8, w2, es, R.eventually_le oe (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2)]
      with i h hw hsi he
    have t0 := h.1
    have w0 : 0 < ww ℓ (t i) (μ i) (q i) := by linarith
    have w2 : ww ℓ (t i) (μ i) (q i) ^ 2 = 1 + ep ℓ (t i) (μ i) (q i) := ww_sq he
    have hb : bet ℓ (t i) (μ i) (q i) = e3 i + s i - del ℓ (t i) (μ i) (q i) / 2 := by
      simp only [he3, hs, bet]; ring
    simp only [hB]
    rw [hb, hsi, del_eq h.1 h.2]
    field_simp
    linear_combination (-(ℓ * t i ^ 2 * kk (t i))) * w2
  have oB : Om l t M 1 2 fun i => B i - q i := by
    have a : Om l t M 1 2 _ := R.weaken (ok.mul hq) (by norm_num)
    have b : Om l t M 1 2 _ :=
      R.weaken ((ok0.mul (R.div (b := 2) 2 oe)).smul (ℓ / 2)) (by norm_num)
    have c : Om l t M 1 2 _ := R.weaken (ow0.mul (R.div (b := 2) 4 o3)) (by norm_num)
    exact ((a.sub b).add c).congr eB
  have oB0 : Om l t M 1 0 B :=
    ((R.weaken oB (by norm_num)).add hq).congr (.of_forall fun i => by ring)
  have ob : Om l t M 1 4 fun i => bet ℓ (t i) (μ i) (q i) := by
    have a : Om l t M 1 4 _ := R.weaken ((oiw.mul oB0).mul (Regime.pow 4)) (by norm_num)
    refine a.congr ?_
    filter_upwards [t8, w2] with i h hw
    have := h.1
    have : 0 < ww ℓ (t i) (μ i) (q i) := by linarith
    simp only [hB]; field_simp
  have d1 := R.eventually_le od (by norm_num) (by norm_num : (0 : ℝ) < 1)
  have b1 := R.eventually_le ob (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2)
  -- signs and the incoming direction
  have basic : ∀ᶠ i in l, 0 < del ℓ (t i) (μ i) (q i) ∧
      del ℓ (t i) (μ i) (q i) ≤ 2 * ℓ * t i ^ 2 ∧
      √(PP ℓ (t i) (μ i) (q i)) * tanh (bet ℓ (t i) (μ i) (q i) + del ℓ (t i) (μ i) (q i) / 2) =
        q i + hh ℓ (t i) / 2 ∧ 0 < PP ℓ (t i) (μ i) (q i) := by
    filter_upwards [t8, w2, s1, R.eventually_le ok (by norm_num) (by norm_num : (0 : ℝ) < 1 / 4),
      R.eventually_le ow (by norm_num) (by norm_num : (0 : ℝ) < 1 / 4)] with i h hw hs1 hk hw'
    have t0 := h.1
    have k0 := kk_pos h.2
    have w0 : 0 < ww ℓ (t i) (μ i) (q i) := by linarith
    have hP : 0 < √(PP ℓ (t i) (μ i) (q i)) := by rw [sqrt_PP h.1 h.2]; positivity
    refine ⟨by rw [del_eq h.1 h.2]; positivity, ?_, ?_, sqrt_pos.mp hP⟩
    · rw [del_eq h.1 h.2]
      have : kk (t i) * ww ℓ (t i) (μ i) (q i) ≤ 2 := by
        nlinarith [(abs_le.mp hk).2, (abs_le.mp hw').2]
      have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ ℓ * t i ^ 2)
      linarith
    · obtain ⟨a, b⟩ := abs_le.mp hs1
      have : bet ℓ (t i) (μ i) (q i) + del ℓ (t i) (μ i) (q i) / 2 = artanh (s i) := by
        simp only [bet, hs]; ring
      rw [this, tanh_artanh ⟨by linarith, by linarith⟩]
      simp only [hs]; field_simp
  refine ⟨basic, od, ob, ?_, ?_⟩
  · -- the `q` component
    obtain ⟨e1, he1⟩ : ∃ e1 : ι → ℝ, e1 = fun i => sinh (del ℓ (t i) (μ i) (q i)) /
      A (del ℓ (t i) (μ i) (q i)) (bet ℓ (t i) (μ i) (q i)) -
        del ℓ (t i) (μ i) (q i) * (1 - del ℓ (t i) (μ i) (q i) ^ 2 / 12) := ⟨_, rfl⟩
    have o1 : Om l t M 1 9 e1 := by
      have a : Om l t M 1 7 _ := (R.weaken ((od.mul od).mul (od.mul od)) (by norm_num)).add
        (R.weaken (ob.mul ob) (by norm_num))
      have b : Om l t M 1 9 _ := R.weaken (od.mul a) (by norm_num)
      refine b.of_le 4 ?_
      filter_upwards [basic, d1, b1] with i h hd hb
      simp only [he1]
      refine (q_bound h.1.le ((le_abs_self _).trans hd) (hb.trans (by norm_num))).trans_eq ?_
      rw [abs_of_nonneg (mul_nonneg h.1.le (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)))]
      ring
    have eq : ∀ᶠ i in l, qout ℓ (t i) (μ i) (q i) - q i + √2 * ℓ * t i ^ 2 * (μ i + kap ℓ) =
        -(√2 * ℓ * (t i ^ 2 * μ i * (kk (t i) - 1))) -
        ℓ * (kk (t i) ^ 2 * (t i ^ 6 * (q i * q i))) - ℓ ^ 2 * (kk (t i) ^ 2 * (t i ^ 4 * q i)) -
        ℓ ^ 3 / 6 * (t i ^ 2 * ((kk (t i) - 1) * (kk (t i) + 1))) +
        ℓ ^ 3 / 12 * (t i ^ 2 * (kk (t i) ^ 2 * (ep ℓ (t i) (μ i) (q i) *
          (2 + ep ℓ (t i) (μ i) (q i))))) -
        (kk (t i))⁻¹ * (ww ℓ (t i) (μ i) (q i) * (e1 i / t i ^ 4)) := by
      filter_upwards [t8, w2, basic, R.eventually_le oe (by norm_num)
        (by norm_num : (0 : ℝ) < 1 / 2)] with i h hw hb he
      have t0 := h.1
      have k0 := kk_pos h.2
      have w2 : ww ℓ (t i) (μ i) (q i) ^ 2 = 1 + ep ℓ (t i) (μ i) (q i) := ww_sq he
      have dq := rapidity_dq (PP ℓ (t i) (μ i) (q i)) (del ℓ (t i) (μ i) (q i))
        (bet ℓ (t i) (μ i) (q i))
      rw [hb.2.2.1] at dq
      have e0 : √(PP ℓ (t i) (μ i) (q i)) * sinh (del ℓ (t i) (μ i) (q i)) /
          (cosh (del ℓ (t i) (μ i) (q i) / 2) ^ 2 + sinh (bet ℓ (t i) (μ i) (q i)) ^ 2) =
          √(PP ℓ (t i) (μ i) (q i)) * (e1 i + del ℓ (t i) (μ i) (q i) *
            (1 - del ℓ (t i) (μ i) (q i) ^ 2 / 12)) := by
        simp only [he1, A]; ring
      have eo : qout ℓ (t i) (μ i) (q i) - q i = hh ℓ (t i) - √(PP ℓ (t i) (μ i) (q i)) *
          (e1 i + del ℓ (t i) (μ i) (q i) * (1 - del ℓ (t i) (μ i) (q i) ^ 2 / 12)) := by
        rw [← e0, ← dq, qout, pout]; ring
      have e4 : √(PP ℓ (t i) (μ i) (q i)) * (e1 i + del ℓ (t i) (μ i) (q i) *
          (1 - del ℓ (t i) (μ i) (q i) ^ 2 / 12)) =
          (kk (t i))⁻¹ * (ww ℓ (t i) (μ i) (q i) * (e1 i / t i ^ 4)) +
          ℓ / t i ^ 2 * (1 + ep ℓ (t i) (μ i) (q i)) *
            (1 - ℓ ^ 2 * t i ^ 4 * kk (t i) ^ 2 * (1 + ep ℓ (t i) (μ i) (q i)) / 12) := by
        rw [sqrt_PP h.1 h.2, del_eq h.1 h.2, ← w2]; field_simp
      have e5 : ep ℓ (t i) (μ i) (q i) = √2 * t i ^ 4 * μ i * kk (t i) +
        (t i ^ 4 * q i + ℓ * t i ^ 2 / 2) ^ 2 * kk (t i) ^ 2 := ep_def _ _ _ _
      have r2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
      rw [eo, e4, hh, kap]
      generalize ep ℓ (t i) (μ i) (q i) = x at *
      have t2 : t i ^ 2 ≠ 0 := by positivity
      have e6 : ℓ / t i ^ 2 * x = √2 * ℓ * t i ^ 2 * μ i * kk (t i) +
          ℓ * kk (t i) ^ 2 * (t i ^ 6 * q i ^ 2 + ℓ * t i ^ 4 * q i + ℓ ^ 2 * t i ^ 2 / 4) := by
        rw [e5]; field_simp; ring
      have e7 : ℓ / t i ^ 2 * (1 + x) * (1 - ℓ ^ 2 * t i ^ 4 * kk (t i) ^ 2 * (1 + x) / 12) =
          ℓ / t i ^ 2 + ℓ / t i ^ 2 * x - ℓ ^ 3 * t i ^ 2 * kk (t i) ^ 2 * (1 + x) ^ 2 / 12 := by
        field_simp
      rw [e7, e6]
      linear_combination ℓ ^ 3 * t i ^ 2 / 12 * r2
    have k2 : Om l t M 0 0 fun i => kk (t i) ^ 2 :=
      (ok0.mul ok0).congr (.of_forall fun i => by ring)
    have a1 : Om l t M 1 4 _ :=
      R.weaken ((((Regime.pow 2).mul hμ).mul ok).smul (√2 * ℓ)) (by norm_num)
    have a2 : Om l t M 1 4 _ := R.weaken ((k2.mul ((Regime.pow 6).mul (hq.mul hq))).smul ℓ) (by norm_num)
    have a3 : Om l t M 1 4 _ := R.weaken ((k2.mul ((Regime.pow 4).mul hq)).smul (ℓ ^ 2)) (by norm_num)
    have a4 : Om l t M 1 4 _ :=
      R.weaken (((Regime.pow 2).mul (ok.mul (ok0.add (Om.const 1)))).smul (ℓ ^ 3 / 6)) (by norm_num)
    have a5 : Om l t M 1 4 _ := R.weaken (((Regime.pow 2).mul (k2.mul (oe.mul
      ((Om.const 2).add (R.weaken oe (by norm_num) : Om l t M 0 0 _))))).smul (ℓ ^ 3 / 12))
      (by norm_num)
    have oik : Om l t M 0 0 fun i => (kk (t i))⁻¹ := by
      refine (Om.const 2).of_le 1 ?_
      filter_upwards [R.eventually_le ok (by norm_num) (by norm_num : (0 : ℝ) < 1 / 4)] with i h
      have := (abs_le.mp h).1
      rw [abs_inv, abs_two, abs_of_pos (by linarith), one_mul]
      exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
    have a6 : Om l t M 1 4 _ :=
      R.weaken (oik.mul (ow0.mul (R.div (b := 5) 4 o1))) (by norm_num)
    exact ((((((a1.smul (-1)).sub a2).sub a3).sub a4).add a5).sub a6).congr
      (eq.mono fun i h => by rw [h]; ring)
  · -- the `m̃` component
    obtain ⟨e2, he2⟩ : ∃ e2 : ι → ℝ, e2 = fun i => sinh (del ℓ (t i) (μ i) (q i)) *
      sinh (2 * bet ℓ (t i) (μ i) (q i)) /
        A (del ℓ (t i) (μ i) (q i)) (bet ℓ (t i) (μ i) (q i)) ^ 2 -
        2 * del ℓ (t i) (μ i) (q i) * bet ℓ (t i) (μ i) (q i) := ⟨_, rfl⟩
    have o2 : Om l t M 1 10 e2 := by
      have a : Om l t M 0 4 _ := (R.weaken (od.mul od) (by norm_num)).add
        (R.weaken (ob.mul ob) (by norm_num))
      have b : Om l t M 1 10 _ := R.weaken ((od.mul ob).mul a) (by norm_num)
      refine b.of_le 100 ?_
      filter_upwards [basic, d1, b1] with i h hd hb
      simp only [he2]
      refine (m_bound h.1.le ((le_abs_self _).trans hd) hb).trans_eq ?_
      rw [abs_mul, abs_mul, abs_of_pos h.1,
        abs_of_nonneg (add_nonneg (mul_self_nonneg (del ℓ (t i) (μ i) (q i)))
          (mul_self_nonneg (bet ℓ (t i) (μ i) (q i))))]
      ring
    have eq : ∀ᶠ i in l, muout ℓ (t i) (μ i) (q i) - μ i - √2 * ℓ * t i ^ 2 * q i =
        √2 * ℓ * (t i ^ 2 * (B i - q i)) +
        √2 * ℓ * (t i ^ 2 * (ep ℓ (t i) (μ i) (q i) * B i)) +
        1 / √2 * ((kk (t i))⁻¹ * (ww ℓ (t i) (μ i) (q i) * ww ℓ (t i) (μ i) (q i) *
          (e2 i / t i ^ 4))) := by
      filter_upwards [t8, w2, basic, R.eventually_le oe (by norm_num)
        (by norm_num : (0 : ℝ) < 1 / 2)] with i h hw hb he
      have t0 := h.1
      have k0 := kk_pos h.2
      have w2 : ww ℓ (t i) (μ i) (q i) ^ 2 = 1 + ep ℓ (t i) (μ i) (q i) := ww_sq he
      have dm := rapidity_dm hb.2.2.2.le (del ℓ (t i) (μ i) (q i)) (bet ℓ (t i) (μ i) (q i))
      rw [hb.2.2.1] at dm
      have r2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
      have r0 : 0 < √2 := by positivity
      have sn := sqrt_nn h.1 h.2
      have sn0 : 0 < √(2 * nn (t i)) := by rw [sn]; positivity
      have e0 : PP ℓ (t i) (μ i) (q i) * sinh (del ℓ (t i) (μ i) (q i)) *
          sinh (2 * bet ℓ (t i) (μ i) (q i)) / (cosh (del ℓ (t i) (μ i) (q i) / 2) ^ 2 +
            sinh (bet ℓ (t i) (μ i) (q i)) ^ 2) ^ 2 =
          PP ℓ (t i) (μ i) (q i) * (e2 i + 2 * del ℓ (t i) (μ i) (q i) * bet ℓ (t i) (μ i) (q i)) := by
        simp only [he2, A]; ring
      have eo : muout ℓ (t i) (μ i) (q i) - μ i = PP ℓ (t i) (μ i) (q i) *
          (e2 i + 2 * del ℓ (t i) (μ i) (q i) * bet ℓ (t i) (μ i) (q i)) / √(2 * nn (t i)) := by
        rw [← e0, ← dm, muout, pout]
        have : PP ℓ (t i) (μ i) (q i) =
          nn (t i) + √(2 * nn (t i)) * μ i + (q i + hh ℓ (t i) / 2) ^ 2 := PP_def _ _ _ _
        field_simp
        linear_combination 4 * this
      rw [eo, sn, PP_eq h.1 h.2, del_eq h.1 h.2, ← w2]
      have e8 : ep ℓ (t i) (μ i) (q i) = ww ℓ (t i) (μ i) (q i) ^ 2 - 1 := by linarith
      rw [e8]
      simp only [hB]
      field_simp
      linear_combination (-(ℓ * t i ^ 2 * kk (t i) * ww ℓ (t i) (μ i) (q i) ^ 3 *
        bet ℓ (t i) (μ i) (q i))) * r2
    have oik : Om l t M 0 0 fun i => (kk (t i))⁻¹ := by
      refine (Om.const 2).of_le 1 ?_
      filter_upwards [R.eventually_le ok (by norm_num) (by norm_num : (0 : ℝ) < 1 / 4)] with i h
      have := (abs_le.mp h).1
      rw [abs_inv, abs_two, abs_of_pos (by linarith), one_mul]
      exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
    have a1 : Om l t M 1 4 _ := R.weaken (((Regime.pow 2).mul oB).smul (√2 * ℓ)) (by norm_num)
    have a2 : Om l t M 1 4 _ :=
      R.weaken (((Regime.pow 2).mul (oe.mul oB0)).smul (√2 * ℓ)) (by norm_num)
    have a3 : Om l t M 1 4 _ :=
      R.weaken ((oik.mul ((ow0.mul ow0).mul (R.div (b := 6) 4 o2))).smul (1 / √2)) (by norm_num)
    exact ((a1.add a2).add a3).congr eq

end orders

end RTS.RadialStep
