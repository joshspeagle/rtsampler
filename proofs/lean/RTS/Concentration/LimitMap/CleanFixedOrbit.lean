import RTS.Concentration.LimitMap.CleanLimitMap
import RTS.Dynamics.Step.ExactKick

/-!
# The fixed orbit of the limit map (paper: `thm:limit-chain`(i), (ii))

A step on the fixed orbit is a rotation of the pair (position, direction), its angle is `h` to
leading order, and the squared radius has the printed series in `h`.
-/

open Real Filter Topology
open scoped RealInnerProductSpace

namespace RTS.LimitOrbit

variable {h δ : ℝ}

section rotation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- One DKD step on `N(0, I)` in the units of the limit: position `X = x/√D`, per-coordinate step
`h`, and rapidity `h |Y|` at the midpoint `Y`. -/
noncomputable def step (h : ℝ) (z : E × E) : E × E :=
  let Y := z.1 + (h / 2) • z.2
  let v := kick (h * ‖Y‖) (-(‖Y‖⁻¹ • Y)) z.2
  (Y + (h / 2) • v, v)

/-- `thm:limit-chain`(i): on the fixed orbit a step rotates the pair `(X/√R_c, u)` by the angle
`2 gd (δ/2)`. -/
theorem step_orbit (h0 : 0 < h) (d0 : 0 < δ) (hd : 2 * δ * tanh (δ / 2) = h ^ 2) {X u : E}
    (hX : ‖X‖ ^ 2 = δ / sinh δ) (hu : ‖u‖ = 1) (hXu : ⟪X, u⟫ = 0) :
    step h (X, u) = (cos (angle δ) • X + (√(δ / sinh δ) * sin (angle δ)) • u,
      -(sin (angle δ) / √(δ / sinh δ)) • X + cos (angle δ) • u) := by
  have ht : 0 < tanh (δ / 2) := tanh_pos (by linarith)
  have h2 : 0 < 1 - tanh (δ / 2) ^ 2 := by linarith [tanh_sq_lt_one (δ / 2)]
  have hm := mid_eq h0 d0 hd
  have nY : ‖X + (h / 2) • u‖ = δ / h := by
    rw [← sqrt_sq (norm_nonneg _), norm_add_sq_real, inner_smul_right, hXu, norm_smul, hu, hX,
      norm_of_nonneg (by positivity : (0:ℝ) ≤ h / 2)]
    rw [show δ / sinh δ + 2 * (h / 2 * 0) + (h / 2 * 1) ^ 2 = (δ / h) ^ 2 by rw [← hm]; ring]
    exact sqrt_sq (by positivity)
  have hδ : h * (δ / h) = δ := mul_div_cancel₀ _ h0.ne'
  have uu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have ue : ⟪u, -((δ / h)⁻¹ • (X + (h / 2) • u))⟫ = -tanh (δ / 2) := by
    rw [inner_neg_right, inner_smul_right, inner_add_right, inner_smul_right, uu, real_inner_comm, hXu]
    have : tanh (δ / 2) = h ^ 2 / (2 * δ) := by rw [← hd]; field_simp
    rw [this]; field_simp
    ring
  have hZ : Z δ (-((δ / h)⁻¹ • (X + (h / 2) • u))) u = 1 := by
    have h3 := normalizer h0 d0 hd
    rw [hδ, pp, zero_add] at h3
    rw [Z, ue, ← h3]
    have : tanh (δ / 2) = h / 2 / (δ / h) := by
      have : tanh (δ / 2) = h ^ 2 / (2 * δ) := by rw [← hd]; field_simp
      rw [this]; field_simp
    rw [this]; ring
  have e1 := cosh_of_half δ
  have e2 := sinh_of_half δ
  have e3 : sinh δ + (cosh δ - 1) * -tanh (δ / 2) = 2 * tanh (δ / 2) := by
    refine mul_right_cancel₀ h2.ne' ?_
    linear_combination e2 - tanh (δ / 2) * e1
  -- the squared radius through `T = tanh (δ/2)`
  have hR : √(δ / sinh δ) = h * √(1 - tanh (δ / 2) ^ 2) / (2 * tanh (δ / 2)) := by
    have : δ / sinh δ = (h * √(1 - tanh (δ / 2) ^ 2) / (2 * tanh (δ / 2))) ^ 2 := by
      have e4 : sinh δ = 2 * tanh (δ / 2) / (1 - tanh (δ / 2) ^ 2) := by rw [eq_div_iff h2.ne', e2]
      rw [div_pow, mul_pow, sq_sqrt h2.le, ← hd, e4]; field_simp
    rw [this]; exact sqrt_sq (by positivity)
  have hs := sq_sqrt h2.le
  have hs0 : √(1 - tanh (δ / 2) ^ 2) ≠ 0 := (sqrt_pos.mpr h2).ne'
  have r1 : √(δ / sinh δ) * sin (angle δ) = h * (1 - tanh (δ / 2) ^ 2) := by
    rw [hR, sin_angle]; field_simp; rw [hs]
  have r2 : sin (angle δ) / √(δ / sinh δ) = 2 * tanh (δ / 2) * h / δ := by
    rw [hR, sin_angle]; field_simp; linarith [hd]
  have hk : kick δ (-((δ / h)⁻¹ • (X + (h / 2) • u))) u =
      u - (2 * tanh (δ / 2) * h / δ) • (X + (h / 2) • u) := by
    rw [kick, hZ, ue, e3, inv_one, one_smul, inv_div]
    module
  simp only [step, nY, hδ, hk, r1, r2, cos_angle]
  have e5 : 2 * tanh (δ / 2) * h / δ * (h / 2) = 2 * tanh (δ / 2) ^ 2 := by
    field_simp; linear_combination (-1 : ℝ) * hd
  generalize tanh (δ / 2) = T at e5 ⊢
  refine Prod.ext ?_ ?_ <;> simp only
  · match_scalars
    · linear_combination (-1 : ℝ) * e5
    · linear_combination (-h / 2) * e5
  · match_scalars
    · linear_combination (-1 : ℝ) * e5
    · ring

/-- The orbit is reproduced: the rotated pair has the same radius and stays orthogonal. -/
theorem step_mem (h0 : 0 < h) (d0 : 0 < δ) (hd : 2 * δ * tanh (δ / 2) = h ^ 2) {X u : E}
    (hX : ‖X‖ ^ 2 = δ / sinh δ) (hu : ‖u‖ = 1) (hXu : ⟪X, u⟫ = 0) :
    ‖(step h (X, u)).1‖ ^ 2 = δ / sinh δ ∧ ‖(step h (X, u)).2‖ = 1 ∧
      ⟪(step h (X, u)).1, (step h (X, u)).2⟫ = 0 := by
  have hr : 0 < δ / sinh δ := div_pos d0 (sinh_pos_iff.mpr d0)
  have hs := sq_sqrt hr.le
  have hs0 := (sqrt_pos.mpr hr).ne'
  have hc := sin_sq_add_cos_sq (angle δ)
  rw [step_orbit h0 d0 hd hX hu hXu]
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_add_sq_real, inner_smul_left, inner_smul_right, hXu, norm_smul, norm_smul, hu, mul_pow,
      mul_pow, hX, norm_eq_abs, norm_eq_abs, sq_abs, sq_abs, mul_pow, hs]
    linear_combination (δ / sinh δ) * hc
  · rw [← sqrt_sq (norm_nonneg _), norm_add_sq_real, inner_smul_left, inner_smul_right, hXu, norm_smul,
      norm_smul, hu, mul_pow, mul_pow, hX, norm_eq_abs, norm_eq_abs, sq_abs, sq_abs, neg_sq, div_pow, hs]
    rw [show sin (angle δ) ^ 2 / (δ / sinh δ) * (δ / sinh δ) = sin (angle δ) ^ 2 from
      div_mul_cancel₀ _ hr.ne']
    simp [hc]
  · have uu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
    have hux : ⟪u, X⟫ = 0 := by rw [real_inner_comm, hXu]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hXu, hux, uu,
      real_inner_self_eq_norm_sq, hX, RCLike.conj_to_real, mul_zero, add_zero, zero_add, mul_one]
    generalize √(δ / sinh δ) = ρ at hs hs0 ⊢
    rw [← hs]; field_simp; ring

/-- `thm:limit-chain`(i): `K` steps rotate the pair by `Θ = 2 K gd (δ/2)`. -/
theorem iterate_orbit (h0 : 0 < h) (d0 : 0 < δ) (hd : 2 * δ * tanh (δ / 2) = h ^ 2) {X u : E}
    (hX : ‖X‖ ^ 2 = δ / sinh δ) (hu : ‖u‖ = 1) (hXu : ⟪X, u⟫ = 0) (K : ℕ) :
    (step h)^[K] (X, u) = (cos (K * angle δ) • X + (√(δ / sinh δ) * sin (K * angle δ)) • u,
      -(sin (K * angle δ) / √(δ / sinh δ)) • X + cos (K * angle δ) • u) := by
  have hr : 0 < δ / sinh δ := div_pos d0 (sinh_pos_iff.mpr d0)
  have hs0 := (sqrt_pos.mpr hr).ne'
  have inv : ∀ K, ‖((step h)^[K] (X, u)).1‖ ^ 2 = δ / sinh δ ∧ ‖((step h)^[K] (X, u)).2‖ = 1 ∧
      ⟪((step h)^[K] (X, u)).1, ((step h)^[K] (X, u)).2⟫ = 0 := fun K => by
    induction K with
    | zero => exact ⟨hX, hu, hXu⟩
    | succ K ih => rw [Function.iterate_succ_apply']; exact step_mem h0 d0 hd ih.1 ih.2.1 ih.2.2
  induction K with
  | zero => simp
  | succ K ih =>
    obtain ⟨i1, i2, i3⟩ := inv K
    rw [Function.iterate_succ_apply']
    have := step_orbit h0 d0 hd i1 i2 i3
    rw [Prod.mk.eta] at this
    rw [this, ih]
    push_cast
    rw [add_mul, one_mul, cos_add, sin_add]
    refine Prod.ext ?_ ?_ <;> simp only <;> match_scalars <;> field_simp <;> ring

end rotation

/-- The remainder of the series, a polynomial in `w = δ²` and in the scaled remainders of `sinh`
and `cosh`. -/
noncomputable def tail (w a b : ℝ) : ℝ :=
    -2*a^4*w^15/945 - 8*a + w^14*(-a^3*b/45 - a^3/595350) + w^13*(-23*a^3/226800 + a^2*b^2/3 -
    a^2*b/75600 - a^2/2000376000) + w^12*(-53*a^3/22680 + a^2*b/2700 - 23*a^2/381024000 - a*b^3 +
    a*b^2/7560 - a*b/381024000 - a/15122842560000) + w^11*(-37*a^3/1890 + a^2*b/60 - 61*a^2/25401600
    + a*b^2/720 + a*b/6804000 - 23*a/1920360960000 - b^3/5040 + b^2/76204800 - b/5761082880000 -
    1/304876506009600000) + w^10*(-2*a^3/45 + 4*a^2*b/15 - 149*a^2/3175200 - a*b^2/72 +
    211*a*b/18144000 - 13*a/19203609600 - b^3/120 + b^2/3628800 + b/68584320000 -
    23/29035857715200000) + w^9*(4*a^2*b/3 - 347*a^2/907200 - 5*a*b^2/6 + 313*a*b/907200 -
    12547*a/640120320000 - b^3/6 - 13*b^2/907200 + 151*b/91445760000 - 337/5807171543040000) +
    w^8*(13*a^2/6300 - 6*a*b^2 + 1469*a*b/302400 - 2509*a/9144576000 - 59*b^2/60480 +
    2797*b/45722880000 - 21241/9678619238400000) + w^7*(89*a^2/1260 + a*b/40 + 5*a/12192768 -
    149*b^2/7560 + 1193*b/1524096000 - 5239/115221657600000) + w^6*(8*a^2/15 - 37*a*b/180 +
    208777*a/2286144000 - 17*b^2/90 - 1049*b/108864000 - 199/480090240000) + w^5*(4*a^2/3 - 10*a*b/3
    + 3137*a/1814400 - 2*b^2/3 - 2777*b/5443200 + 8647/2880541440000) + w^4*(-12*a*b + 83*a/5400 -
    47*b/5600 + 37229/274337280000) + w^3*(67*a/1512 - 557*b/7560 + 6043/3429216000) + w^2*(-16*a/45
    - 31*b/90 + 13571/1143072000) + w*(-10*a/3 - 2*b/3 + 1/24300) + 13/226800

theorem tail_cont : Continuous fun p : ℝ × ℝ × ℝ => tail p.1 p.2.1 p.2.2 := by
  unfold tail; fun_prop

theorem taylor {δ : ℝ} (d0 : 0 < δ) (d1 : δ ≤ 1) : ∃ a b : ℝ, |a| ≤ 1 ∧ |b| ≤ 1 ∧
    sinh δ = δ * (1 + δ ^ 2 / 6 + (δ ^ 2) ^ 2 / 120 + (δ ^ 2) ^ 3 / 5040 + (δ ^ 2) ^ 4 * a) ∧
    cosh δ = 1 + δ ^ 2 / 2 + (δ ^ 2) ^ 2 / 24 + (δ ^ 2) ^ 3 / 720 + (δ ^ 2) ^ 4 * b := by
  have hx : |δ| ≤ 1 := by rwa [abs_of_pos d0]
  have hy : |-δ| ≤ 1 := by rwa [abs_neg]
  have p1 := exp_bound hx (n := 9) (by norm_num)
  have p2 := exp_bound hy (n := 9) (by norm_num)
  have p3 := exp_bound hx (n := 8) (by norm_num)
  have p4 := exp_bound hy (n := 8) (by norm_num)
  rw [abs_neg] at p2 p4
  rw [abs_of_pos d0] at p1 p2 p3 p4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at p1 p2 p3 p4
  norm_num at p1 p2 p3 p4
  rw [abs_le] at p1 p2 p3 p4
  have q8 : 0 < δ ^ 8 := by positivity
  have q9 : 0 < δ ^ 9 := by positivity
  refine ⟨(sinh δ - δ * (1 + δ ^ 2 / 6 + (δ ^ 2) ^ 2 / 120 + (δ ^ 2) ^ 3 / 5040)) / δ ^ 9,
    (cosh δ - (1 + δ ^ 2 / 2 + (δ ^ 2) ^ 2 / 24 + (δ ^ 2) ^ 3 / 720)) / δ ^ 8, ?_, ?_, ?_, ?_⟩
  · rw [abs_div, abs_of_pos q9, div_le_one q9, abs_le, sinh_eq]
    constructor <;> nlinarith [p1.1, p1.2, p2.1, p2.2]
  · rw [abs_div, abs_of_pos q8, div_le_one q8, abs_le, cosh_eq]
    constructor <;> nlinarith [p3.1, p3.2, p4.1, p4.2]
  · field_simp; ring
  · field_simp; ring

/-- `thm:limit-chain`(ii): the series of the squared radius. -/
theorem radius_series : ∃ C : ℝ, ∀ h δ : ℝ, 0 < h → 0 < δ → δ ≤ 1 → 2 * δ * tanh (δ / 2) = h ^ 2 →
    |δ / sinh δ - (1 - h ^ 2 / 6 + h ^ 4 / 180 + h ^ 6 / 3780)| ≤ C * h ^ 8 := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := ((0:ℝ), (-1:ℝ), (-1:ℝ))) (b := (1, 1, 1))).exists_bound_of_continuousOn
    tail_cont.continuousOn
  refine ⟨16 * M, fun h δ h0 d0 d1 hd => ?_⟩
  obtain ⟨a, b, ha, hb, eS, eC⟩ := taylor d0 d1
  have hS : 0 < sinh δ := sinh_pos_iff.mpr d0
  have hC := one_le_cosh δ
  obtain ⟨w, hw⟩ : ∃ w, w = δ ^ 2 := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = 1 + w / 6 + w ^ 2 / 120 + w ^ 3 / 5040 + w ^ 4 * a := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = 1 + w / 2 + w ^ 2 / 24 + w ^ 3 / 720 + w ^ 4 * b := ⟨_, rfl⟩
  rw [← hw, ← hs] at eS
  rw [← hw, ← hc] at eC
  have w0 : 0 < w := by rw [hw]; positivity
  have w1 : w ≤ 1 := by rw [hw]; exact pow_le_one₀ d0.le d1
  have s1 : 1 ≤ s := by
    have := self_le_sinh_iff.mpr d0.le
    rw [eS] at this
    exact le_of_mul_le_mul_left (by linarith) d0
  have c1 : 1 ≤ c := by rw [← eC]; exact hC
  have c3 : c ≤ 3 := by
    have p2 : w ^ 2 ≤ 1 := pow_le_one₀ w0.le w1
    have p3 : w ^ 3 ≤ 1 := pow_le_one₀ w0.le w1
    have p4 : w ^ 4 ≤ 1 := pow_le_one₀ w0.le w1
    have : w ^ 4 * b ≤ w ^ 4 * 1 := mul_le_mul_of_nonneg_left (abs_le.mp hb).2 (by positivity)
    rw [hc]; linarith
  have hT : tanh (δ / 2) = sinh δ / (1 + cosh δ) := by
    have h2 : 0 < 1 - tanh (δ / 2) ^ 2 := by linarith [tanh_sq_lt_one (δ / 2)]
    rw [eq_div_iff (by linarith)]
    refine mul_right_cancel₀ h2.ne' ?_
    linear_combination tanh (δ / 2) * cosh_of_half δ - sinh_of_half δ
  have hz : h ^ 2 = 2 * w * s / (1 + c) := by rw [← hd, hT, eS, eC, hw]; ring
  have hR : δ / sinh δ = 1 / s := by rw [eS]; field_simp
  have h4 : h ^ 4 = (2 * w * s / (1 + c)) ^ 2 := by rw [← hz]; ring
  have h6 : h ^ 6 = (2 * w * s / (1 + c)) ^ 3 := by rw [← hz]; ring
  have h8 : h ^ 8 = (2 * w * s / (1 + c)) ^ 4 := by rw [← hz]; ring
  have key : δ / sinh δ - (1 - h ^ 2 / 6 + h ^ 4 / 180 + h ^ 6 / 3780) =
      w ^ 4 * tail w a b / (s * (1 + c) ^ 3) := by
    have s0 : s ≠ 0 := by linarith
    have c0 : 1 + c ≠ 0 := by linarith
    rw [hR, h4, h6, hz, eq_div_iff (by positivity)]
    field_simp
    rw [hs, hc, tail]
    ring
  have hq : |tail w a b| ≤ M := by
    have := hM (w, a, b) ⟨⟨w0.le, (abs_le.mp ha).1, (abs_le.mp hb).1⟩, ⟨w1, (abs_le.mp ha).2, (abs_le.mp hb).2⟩⟩
    simpa using this
  have M0 : 0 ≤ M := (abs_nonneg _).trans hq
  have hw2 : w ≤ 2 * h ^ 2 := by
    rw [hz, mul_div_assoc', le_div_iff₀ (by linarith)]
    nlinarith
  have hw8 : w ^ 4 ≤ 16 * h ^ 8 := by
    calc w ^ 4 ≤ (2 * h ^ 2) ^ 4 := pow_le_pow_left₀ w0.le hw2 4
      _ = 16 * h ^ 8 := by ring
  have hden : 1 ≤ s * (1 + c) ^ 3 := by
    have : (1:ℝ) ≤ (1 + c) ^ 3 := one_le_pow₀ (by linarith)
    nlinarith
  rw [key, abs_div, abs_mul, abs_of_pos (by positivity : 0 < w ^ 4), abs_of_pos (a := s * (1 + c) ^ 3) (by linarith)]
  calc w ^ 4 * |tail w a b| / (s * (1 + c) ^ 3) ≤ w ^ 4 * |tail w a b| :=
        div_le_self (by positivity) hden
    _ ≤ (16 * h ^ 8) * M := mul_le_mul hw8 hq (abs_nonneg _) (by positivity)
    _ = 16 * M * h ^ 8 := by ring

theorem slope_one {f : ℝ → ℝ} (h0 : f 0 = 0) (hf : HasDerivAt f 1 0) :
    Tendsto (fun x => f x / x) (𝓝[>] 0) (𝓝 1) := by
  have := hf.tendsto_slope_zero_right
  simp only [zero_add, h0, sub_zero, smul_eq_mul] at this
  exact this.congr fun x => by rw [inv_mul_eq_div]

/-- `thm:limit-chain`(i): if `K` steps of size `h → 0` cover the orbital angle `K h → ϑ`, then the
rotation angle `2 K gd (δ/2)` tends to `ϑ`. -/
theorem angle_limit {ι : Type*} {l : Filter ι} {h δ : ι → ℝ} {K : ι → ℕ} {ϑ : ℝ}
    (h0 : ∀ i, 0 < h i) (d0 : ∀ i, 0 < δ i) (hd : ∀ i, 2 * δ i * tanh (δ i / 2) = h i ^ 2)
    (hh : Tendsto h l (𝓝 0)) (hK : Tendsto (fun i => K i * h i) l (𝓝 ϑ)) :
    Tendsto (fun i => K i * angle (δ i)) l (𝓝 ϑ) := by
  -- the rapidity tends to zero
  have mono0 : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, δ i < ε := fun ε hε => by
    have hp : 0 < 2 * ε * tanh (ε / 2) := mul_pos (by linarith) (tanh_pos (by linarith))
    have h2 : Tendsto (fun i => h i ^ 2) l (𝓝 0) := by simpa using hh.pow 2
    filter_upwards [h2.eventually (gt_mem_nhds hp)] with i hi
    rw [← hd i] at hi
    exact (mono.lt_iff_lt (Set.mem_Ici.mpr (d0 i).le) (Set.mem_Ici.mpr hε.le)).mp hi
  have hδ : Tendsto (fun i => δ i / 2) l (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall fun i => Set.mem_Ioi.mpr (by linarith [d0 i])⟩
    refine tendsto_order.mpr ⟨fun a ha => .of_forall fun i => by linarith [d0 i], fun a ha => ?_⟩
    filter_upwards [mono0 (2 * a) (by linarith)] with i hi; linarith
  have t1 : HasDerivAt tanh 1 0 := by
    simpa [EnergyIdentity.p1] using EnergyIdentity.hasDerivAt_tanh 0
  have t2 : HasDerivAt (fun x => arcsin (tanh x)) 1 0 := by
    have h3 : HasDerivAt arcsin 1 (tanh 0) := by
      rw [tanh_zero]
      simpa using hasDerivAt_arcsin (x := 0) (by norm_num) (by norm_num)
    simpa [Function.comp_def] using h3.comp 0 t1
  have A := (slope_one (by simp) t2).comp hδ
  have B := (slope_one tanh_zero t1).comp hδ
  have Q : Tendsto (fun i => angle (δ i) / h i) l (𝓝 1) := by
    have h3 := A.div (B.sqrt) (by simp)
    rw [sqrt_one, div_one] at h3
    refine h3.congr fun i => ?_
    have e1 : √(tanh (δ i / 2) / (δ i / 2)) = h i / δ i := by
      rw [← sqrt_sq (by have := h0 i; have := d0 i; positivity : 0 ≤ h i / δ i)]
      congr 1
      have := (d0 i).ne'
      rw [div_pow, ← hd i]; field_simp
    simp only [Pi.div_apply, Function.comp_apply, e1, angle]
    have h4 := (h0 i).ne'
    have h5 := (d0 i).ne'
    field_simp
  have := hK.mul Q
  rw [mul_one] at this
  refine this.congr fun i => ?_
  have h4 := (h0 i).ne'
  field_simp

end RTS.LimitOrbit
