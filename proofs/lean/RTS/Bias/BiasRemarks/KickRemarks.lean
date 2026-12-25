import RTS.Dynamics.Flow.StepsToFlowRate
import RTS.Dynamics.Step.KickAngles
import Mathlib.Analysis.SpecialFunctions.Artanh

/-!
# Claims about the kick in the running text (paper: Section 2.2, caption of `fig:kick`)

`KK w u` is the kick of `u ∈ S` with the field times arc `w = h g`, and `δ = |w|`.

`mem_span`: the kick stays in the plane of `u` and `g`. `cosine_ode`, `rapidity`: `ς = u·ê` solves `ς' = |g|(1 - ς²)` and `artanh ς` grows by `δ`.
`Z_eq_one`, `area_factor`: the kick shrinks the area near `u` if `u·ê > -tanh(δ/2)`, keeps it at equality, and enlarges it below.
`projected_euler`: the kick agrees with a projected Euler step up to `(5/2) δ²`.
`kick_merge`, `kdk_reuse`: two half kicks at one position are one kick, so `K` KDK steps use `K + 1` gradients.
-/

open Real Set MeasureTheory
open scoped RealInnerProductSpace

namespace RTS.TextCleanKick

open RTS.Sampler RTS.FlowMap RTS.FlowSteps

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {e u : E}

/-- The kick stays in the span of `u` and the field. -/
theorem mem_span (w : E) (u : Dir E) : (KK w u : E) ∈ Submodule.span ℝ {(u : E), w} := by
  have h1 : (u : E) ∈ Submodule.span ℝ {(u : E), w} := Submodule.subset_span (by simp)
  have h2 : w ∈ Submodule.span ℝ {(u : E), w} := Submodule.subset_span (by simp)
  change kick ‖w‖ (‖w‖⁻¹ • w) (u : E) ∈ _
  unfold kick
  exact Submodule.smul_mem _ _ (Submodule.add_mem _ h1 (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ h2)))

/-- `ς(t) = u(t)·ê` along the kick with the field `g = a ê` solves `ς' = a (1 - ς²)`. -/
theorem cosine_ode (a t : ℝ) (he : ‖e‖ = 1) (hu : ‖u‖ = 1) :
    HasDerivAt (fun t => ⟪kick (t * a) e u, e⟫) (a * (1 - ⟪kick (t * a) e u, e⟫ ^ 2)) t := by
  have d := (hasDerivAt_kick a t he hu).inner ℝ (hasDerivAt_const t e)
  refine d.congr_deriv ?_
  rw [inner_zero_right, zero_add, inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, he]
  ring

/-- The hyperbolic rapidity `artanh (u·ê)` grows by `δ`, so `d/dt artanh ς = |g|`. The poles `u = ±ê` are fixed points. -/
theorem rapidity (δ : ℝ) (he : ‖e‖ = 1) (h : ⟪u, e⟫ ∈ Ioo (-1 : ℝ) 1) :
    artanh ⟪kick δ e u, e⟫ = artanh ⟪u, e⟫ + δ := by
  set β := artanh ⟪u, e⟫ with hβ
  have hs : ⟪u, e⟫ = tanh β := (tanh_artanh h).symm
  have hc := (cosh_pos β).ne'
  have hd := (cosh_pos (β + δ)).ne'
  have : ⟪kick δ e u, e⟫ = tanh (β + δ) := by
    rw [inner_kick δ he, Z, hs, tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh]
    have e1 : cosh δ + sinh β / cosh β * sinh δ = cosh (β + δ) / cosh β := by
      rw [cosh_add]; field_simp
    have e2 : sinh β / cosh β * cosh δ + sinh δ = sinh (β + δ) / cosh β := by
      rw [sinh_add]; field_simp
    rw [e1, e2]; field_simp
  rw [this, artanh_tanh]

theorem rapidity_deriv (a t : ℝ) (he : ‖e‖ = 1) (h : ⟪u, e⟫ ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun t => artanh ⟪kick (t * a) e u, e⟫) a t := by
  have : (fun t => artanh ⟪kick (t * a) e u, e⟫) = fun t => artanh ⟪u, e⟫ + t * a := by
    funext t; exact rapidity _ he h
  rw [this]
  simpa using ((hasDerivAt_id t).mul_const a).const_add (artanh ⟪u, e⟫)

/-- `Z - 1 = 2 sinh(δ/2) cosh(δ/2) (u·ê + tanh(δ/2))`. -/
theorem Z_sub_one (δ : ℝ) (e u : E) :
    Z δ e u - 1 = 2 * sinh (δ / 2) * cosh (δ / 2) * (⟪u, e⟫ + tanh (δ / 2)) := by
  have hc := (cosh_pos (δ / 2)).ne'
  have h1 : cosh δ = cosh (δ / 2) ^ 2 + sinh (δ / 2) ^ 2 := by rw [← cosh_two_mul]; ring_nf
  have h2 : sinh δ = 2 * sinh (δ / 2) * cosh (δ / 2) := by rw [← sinh_two_mul]; ring_nf
  have h3 := cosh_sq (δ / 2)
  rw [Z, h1, h2, tanh_eq_sinh_div_cosh]
  field_simp
  linear_combination h3

/-- The open circle of `fig:kick`: for `δ > 0` the normalizer is `1` exactly where `u·ê = -tanh(δ/2)`. -/
theorem Z_eq_one {δ : ℝ} (hδ : 0 < δ) (e u : E) : Z δ e u = 1 ↔ ⟪u, e⟫ = -tanh (δ / 2) := by
  have h := Z_sub_one δ e u
  have hp : 0 < 2 * sinh (δ / 2) * cosh (δ / 2) := by
    have := sinh_pos_iff.mpr (half_pos hδ); have := cosh_pos (δ / 2); positivity
  constructor
  · intro hz
    rw [hz, sub_self, eq_comm, mul_eq_zero] at h
    linarith [h.resolve_left hp.ne']
  · intro hu
    rw [hu, neg_add_cancel, mul_zero] at h; linarith

/-- The area factor `Z^{-(D-1)}` of the kick is below `1` exactly where `u·ê > -tanh(δ/2)`, and above `1` where `u·ê < -tanh(δ/2)`. -/
theorem area_factor {δ : ℝ} (hδ : 0 < δ) (he : ‖e‖ = 1) (hu : ‖u‖ = 1) {n : ℕ} (hn : n ≠ 0) :
    ((Z δ e u ^ n)⁻¹ < 1 ↔ -tanh (δ / 2) < ⟪u, e⟫) ∧ (1 < (Z δ e u ^ n)⁻¹ ↔ ⟪u, e⟫ < -tanh (δ / 2)) := by
  have h := Z_sub_one δ e u
  have hZ := Z_pos δ he hu
  have hp : 0 < 2 * sinh (δ / 2) * cosh (δ / 2) := by
    have := sinh_pos_iff.mpr (half_pos hδ); have := cosh_pos (δ / 2); positivity
  have h1 : 1 < Z δ e u ↔ -tanh (δ / 2) < ⟪u, e⟫ := by
    rw [← sub_pos, h, mul_pos_iff_of_pos_left hp]; constructor <;> intro <;> linarith
  have h2 : Z δ e u < 1 ↔ ⟪u, e⟫ < -tanh (δ / 2) := by
    rw [← sub_neg, h, mul_neg_iff]
    constructor
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · linarith
      · linarith
    · intro h; exact Or.inl ⟨hp, by linarith⟩
  constructor
  · rw [inv_lt_one₀ (pow_pos hZ n), one_lt_pow_iff_of_nonneg hZ.le hn, h1]
  · rw [one_lt_inv₀ (pow_pos hZ n), pow_lt_one_iff_of_nonneg hZ.le hn, h2]

/-- A projected Euler step `(u + P_u w)/|u + P_u w|` differs from the kick by at most `(5/2) δ²`. -/
theorem projected_euler (w : E) (u : Dir E) :
    ‖(KK w u : E) - ‖(u : E) + tang w u‖⁻¹ • ((u : E) + tang w u)‖ ≤ 5 / 2 * ‖w‖ ^ 2 := by
  have hu := norm_dir u
  set v := (u : E) + tang w u with hv
  have ho : ⟪(u : E), tang w u⟫ = 0 := by rw [inner_tang, hu]; ring
  have h1 : ‖v‖ ^ 2 = 1 + ‖tang w u‖ ^ 2 := by rw [hv, norm_add_sq_real, ho, hu]; ring
  have ht : ‖tang w u‖ ≤ ‖w‖ := norm_tang_le w hu
  have h2 : 1 ≤ ‖v‖ := by
    by_contra! hlt
    nlinarith [norm_nonneg v, sq_nonneg ‖tang w (u : E)‖]
  have h3 : ‖v‖ - 1 ≤ ‖w‖ ^ 2 / 2 := by nlinarith [norm_nonneg (tang w (u : E)), norm_nonneg w]
  have hv0 : ‖v‖ ≠ 0 := by positivity
  have h4 : ‖v - ‖v‖⁻¹ • v‖ = ‖v‖ - 1 := by
    have : v - ‖v‖⁻¹ • v = (1 - ‖v‖⁻¹) • v := by module
    rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by rw [sub_nonneg]; exact inv_le_one_of_one_le₀ h2)]
    field_simp
  have h5 := (kick_est w u).2.1
  have e1 : (KK w u : E) - ‖v‖⁻¹ • v = ((KK w u : E) - u - tang w u) + (v - ‖v‖⁻¹ • v) := by rw [hv]; abel
  rw [e1]
  calc _ ≤ ‖(KK w u : E) - u - tang w u‖ + ‖v - ‖v‖⁻¹ • v‖ := norm_add_le _ _
    _ ≤ 2 * ‖w‖ ^ 2 + ‖w‖ ^ 2 / 2 := by rw [h4]; linarith
    _ = _ := by ring

/-- Two kicks with the same field at the same position are one kick. -/
theorem kick_merge {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (w : E) (u : Dir E) :
    KK (b • w) (KK (a • w) u) = KK ((a + b) • w) u := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp only [smul_zero, KK_zero]
  have hn := norm_ne_zero_iff.mpr hw
  have he : ‖‖w‖⁻¹ • w‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hw
  have key : ∀ (r : ℝ), 0 ≤ r → ∀ v : Dir E, (KK (r • w) v : E) = kick (r * ‖w‖) (‖w‖⁻¹ • w) (v : E) := by
    intro r hr v
    change kick ‖r • w‖ (‖r • w‖⁻¹ • r • w) (v : E) = _
    have h1 : ‖r • w‖ = r * ‖w‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]
    rcases hr.eq_or_lt with h0 | h0
    · rw [h1, ← h0]; simp
    · have : (r * ‖w‖)⁻¹ • r • w = ‖w‖⁻¹ • w := by rw [smul_smul]; congr 1; field_simp
      rw [h1, this]
  apply Subtype.ext
  rw [key b hb, key a ha, key (a + b) (by linarith), kick_kick _ _ he (norm_dir u)]
  congr 1; ring

/-- `K = k + 1` KDK steps of size `h ≥ 0` are a half kick, then `k` rounds of a drift and a full kick, then a drift and a half kick. Each kick needs
the gradient at one new position, so `K` steps use `K + 1` gradients. -/
theorem kdk_reuse (F : E → E) {h : ℝ} (hh : 0 ≤ h) (k : ℕ) (z : Phase E) :
    (st F (KDK h))^[k + 1] z =
      st F [.drift h, .kick (h / 2)] ((st F [.drift h, .kick h])^[k] (st F [.kick (h / 2)] z)) := by
  have one : ∀ z, st F (KDK h) z = st F [.drift h, .kick (h / 2)] (st F [.kick (h / 2)] z) := fun z => rfl
  have two : ∀ z, st F [.kick (h / 2)] (st F [.drift h, .kick (h / 2)] z) = st F [.drift h, .kick h] z := by
    intro z
    refine Prod.ext rfl ?_
    change KK ((h / 2) • F (z.1 + h • (z.2 : E))) (KK ((h / 2) • F (z.1 + h • (z.2 : E))) z.2) = KK (h • F (z.1 + h • (z.2 : E))) z.2
    rw [kick_merge (by linarith) (by linarith)]; congr 2; ring
  induction k with
  | zero => exact one z
  | succ k ih => rw [Function.iterate_succ_apply', ih, one, two, Function.iterate_succ_apply']

/-- After the first half kick, the kicks of `K` KDK steps act at the `K` step ends, where the next step starts. -/
theorem kdk_kick_points (F : E → E) (h : ℝ) (z : Phase E) :
    (st F [.drift h, .kick h] z).1 = z.1 + h • (z.2 : E) ∧
      (st F (KDK h) z).1 = (st F [.drift h, .kick (h / 2)] (st F [.kick (h / 2)] z)).1 := ⟨rfl, rfl⟩

end RTS.TextCleanKick
