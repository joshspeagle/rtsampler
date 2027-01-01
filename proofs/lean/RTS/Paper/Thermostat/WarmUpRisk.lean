import RTS.Paper.Thermostat.WarmUpNumbers

/-!
# How often the automatic step is too long or too short (`thm:s-automatic`, parts (iii) and (iv))

The step `ĥ` of Algorithm 2 is computed from `R` batches. `warmUpFailure` is the probability `p₊` that the averages over these batches
satisfy the last two measured conditions at the step `h₊`, the largest one with the condition (27). The errors have any distribution with
finite second moments.

> (iii) Let `q₊` be the probability that `r̂(h₊) > 0.41 R tanh (γ_r h₊/2)` for one batch. Then `p₊ ≤ (1 - q₊)^R`. At the step `h₊` one of
> the two conditions (27) is an equality, the second one in the direction of a unit vector `w`. Let `Y = λ̄` in the first case, and let
> `Y = ½ ∑_{a=1}² w · (X_a - X̂_a) w` in the second case, both at the step `h₊`. If `E Y² ≤ χ (E Y)²` with a finite `E Y²` and a number
> `χ > 1`, then `p₊ ≤ exp (-R / (32 χ - 29))`.
>
> (iv) Let `h_max` satisfy the last two conditions of the step rule (24). Then `h_max ≤ h₊`. If `E λ̄² ≤ χ (E λ̄)²` with a finite `E λ̄²`,
> then the probability that `ĥ < min {0.8 h_max, 0.4 λ_max(H)^{-1/2}}` is at most `4 (χ - 1) / R + R tanh (γ_r h_max/2)`.

**Where to look.** `meanExcess` is the number `r̂(h)` of one batch, `excessAlong` is the number `Y` of the second case, and `MomentRatio` is
the condition with `χ`, all in the file `WarmUpNumbers`. The Online Supplement takes `λ̄` in the first case at `h = 1`. This changes `Y` by
the factor `h₊²`, and the condition with `χ` stays the same. The theorems are `warm_up_failure` for part (iii) and `rarely_short` for part
(iv).
-/

open MeasureTheory ProbabilityTheory Finset Real Filter Topology
open scoped RealInnerProductSpace
open RTS.WarmRule (ex ex2 mn pick)
open RTS.SafeStep (Looks)

namespace RTS.Paper.Thermostat

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {J ι : Type*} [Fintype J] {H Hinv : E →L[ℝ] E} {ζ : ι → E} {γ h hp χ : ℝ}

variable [MeasurableSpace ι] [MeasurableSpace E] [BorelSpace E]
variable {p : Measure ι} [IsProbabilityMeasure p]

/-! ### Part (iii) -/

/-- The mean of `Y` in the second case, in terms of the matrices of one half. -/
theorem excessAlong_mean (mζ : Measurable ζ) (hζ : MemLp ζ 2 p) (h : ℝ) (w : E) :
    Integrable (excessAlong (J := J) h ζ w) (batchLaw J p) ∧
    ∫ b, excessAlong h ζ w b ∂batchLaw J p = h ^ 2 * heatForm J p ζ w - cutForm J p ζ h w := by
  have i1 := ((halfCov_integrable (J := J) hζ h).apply_continuousLinearMap w).inner_const (𝕜 := ℝ) w
  have i2 := ((cut_integrable (J := J) (p := p) mζ h).apply_continuousLinearMap w).inner_const (𝕜 := ℝ) w
  obtain ⟨g, hg⟩ : ∃ g : (J → ι) → ℝ, g = fun β => ⟪halfCov h (fun j => ζ (β j)) w, w⟫ - ⟪cut (halfCov h fun j => ζ (β j)) w, w⟫ := ⟨_, rfl⟩
  have ig : Integrable g (Measure.pi fun _ : J => p) := by rw [hg]; exact i1.sub i2
  have mg : ∫ β, g β ∂(Measure.pi fun _ : J => p) = h ^ 2 * heatForm J p ζ w - cutForm J p ζ h w := by
    rw [hg, integral_sub i1 i2, heatForm_scale]; rfl
  have e : excessAlong (J := J) h ζ w = fun b => (g b.1 + g b.2) / 2 := funext fun b => by
    rw [excessAlong, hg]
    change (⟪_ - _, w⟫ + ⟪_ - _, w⟫) / 2 = _
    rw [inner_sub_left, inner_sub_left]; rfl
  have j1 : Integrable (fun b : (J → ι) × (J → ι) => g b.1) (batchLaw J p) := ig.comp_fst _
  have j2 : Integrable (fun b : (J → ι) × (J → ι) => g b.2) (batchLaw J p) := ig.comp_snd _
  rw [e]
  refine ⟨(j1.add j2).div_const 2, ?_⟩
  rw [integral_div, integral_add j1 j2, batchLaw, integral_fun_fst (f := g), integral_fun_snd (f := g), mg]
  simp

/-- **At the step `h₊` one of the two conditions is an equality.** -/
theorem safe_touch (mζ : Measurable ζ) (hζ : MemLp ζ 2 p) (largest : IsGreatest {h | 0 < h ∧ SafeForms J p ζ γ h} hp) :
    hp ^ 2 * ∫ b, meanEigenvalue 1 ζ b ∂batchLaw J p = 4 / 3 * 0.4 ∨
    ∃ w : E, ‖w‖ = 1 ∧ hp ^ 2 * heatForm J p ζ w = 1.03 * cutForm J p ζ hp w + 4 / 3 * (0.41 * tanh (γ * hp / 2)) := by
  obtain ⟨⟨p0, a, b⟩, up⟩ := largest
  by_contra no
  rw [not_or, not_exists] at no
  obtain ⟨n1, n2⟩ := no
  -- the two sides are continuous functions of the step and of the direction
  have ic := cut_integrable (J := J) (p := p) mζ
  have cc : Continuous fun h => ∫ β : J → ι, cut (halfCov h fun j => ζ (β j)) ∂(Measure.pi fun _ : J => p) := by
    refine continuous_of_dominated (bound := fun _ => 3 / 2) (fun h => (ic h).aestronglyMeasurable)
      (fun h => .of_forall fun β => AnyError.cap_norm (halfCov_sym h _) (halfCov_nonneg h _)) (integrable_const _) (.of_forall fun β => ?_)
    have e : (fun h : ℝ => cut (halfCov h fun j => ζ (β j))) = fun h => cut (halfCov 1 fun j => h • ζ (β j)) := funext fun h => by
      congr 1
      have hm : halfMean (fun j => h • ζ (β j)) = h • halfMean fun j => ζ (β j) := by
        rw [halfMean, halfMean, ← smul_sum, smul_comm]
      have o : ∀ u : E, outer (h • u) = h ^ 2 • outer u := fun u => by
        ext x
        change outer (h • u) x = h ^ 2 • outer u x
        rw [outer_apply, outer_apply, real_inner_smul_left, smul_smul, smul_smul]; congr 1; ring
      rw [halfCov_scale h, halfCov, halfCov, hm]
      simp only [← smul_sub, o, ← smul_sum]
      rw [smul_comm]
    rw [e]
    exact (cut_halfCov_cont 1).comp (by fun_prop)
  have ec : ∀ h x, cutForm J p ζ h x = ⟪(∫ β : J → ι, cut (halfCov h fun j => ζ (β j)) ∂(Measure.pi fun _ : J => p)) x, x⟫ := fun h x => by
    rw [ContinuousLinearMap.integral_apply (ic h), real_inner_comm, ← integral_inner ((ic h).apply_continuousLinearMap x)]
    exact integral_congr_ae (.of_forall fun β => real_inner_comm _ _)
  have ih := halfCov_integrable (J := J) hζ 1
  have eh : ∀ x, heatForm J p ζ x = ⟪(∫ β : J → ι, halfCov 1 (fun j => ζ (β j)) ∂(Measure.pi fun _ : J => p)) x, x⟫ := fun x => by
    rw [ContinuousLinearMap.integral_apply ih, real_inner_comm, ← integral_inner (ih.apply_continuousLinearMap x)]
    exact integral_congr_ae (.of_forall fun β => real_inner_comm _ _)
  have th : Continuous fun h : ℝ => tanh (γ * h / 2) := continuous_tanh.comp (by fun_prop)
  let G : ℝ × E → ℝ := fun z => 1.03 * cutForm J p ζ z.1 z.2 + 4 / 3 * (0.41 * tanh (γ * z.1 / 2)) - z.1 ^ 2 * heatForm J p ζ z.2
  have cG : Continuous G := by
    have k1 : Continuous fun z : ℝ × E => cutForm J p ζ z.1 z.2 := by
      simp only [ec]; exact ((cc.comp continuous_fst).clm_apply continuous_snd).inner continuous_snd
    have k2 : Continuous fun z : ℝ × E => heatForm J p ζ z.2 := by
      simp only [eh]; exact (continuous_const.clm_apply continuous_snd).inner continuous_snd
    have k3 : Continuous fun z : ℝ × E => tanh (γ * z.1 / 2) := th.comp continuous_fst
    exact ((continuous_const.mul k1).add (continuous_const.mul (continuous_const.mul k3))).sub ((continuous_fst.pow 2).mul k2)
  have pos : ∀ x ∈ Metric.sphere (0 : E) 1, 0 < G (hp, x) := fun x hx => by
    have x1 : ‖x‖ = 1 := by simpa using hx
    have k := b x
    rw [x1, one_pow, mul_one] at k
    have n := n2 x
    rw [not_and] at n
    exact sub_pos.mpr (lt_of_le_of_ne k (n x1))
  have near : ∀ᶠ h in 𝓝 hp, ∀ x ∈ Metric.sphere (0 : E) 1, 0 < G (h, x) :=
    (isCompact_sphere (0 : E) 1).eventually_forall_of_forall_eventually (P := fun h x => 0 < G (h, x)) fun x hx =>
      (cG.tendsto (hp, x)).eventually (lt_mem_nhds (pos x hx))
  have heat : ∀ᶠ h in 𝓝 hp, h ^ 2 * ∫ b, meanEigenvalue 1 ζ b ∂batchLaw J p < 4 / 3 * 0.4 :=
    ((continuous_pow 2).mul continuous_const).tendsto hp |>.eventually (gt_mem_nhds (lt_of_le_of_ne a n1))
  obtain ⟨ε, ε0, k⟩ := Metric.eventually_nhds_iff.mp (near.and heat)
  obtain ⟨k1, k2⟩ := k (y := hp + ε / 2) (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]; linarith)
  refine absurd (up ⟨by linarith, k2.le, fun x => ?_⟩) (not_le.mpr (by linarith : hp < hp + ε / 2))
  rcases eq_or_ne x 0 with rfl | x0
  · simp [ec, eh]
  · have n0 : 0 < ‖x‖ := norm_pos_iff.mpr x0
    have j := (k1 (‖x‖⁻¹ • x) (by simp [norm_smul, n0.ne'])).le
    have sc : ∀ A : E →L[ℝ] E, ⟪A (‖x‖⁻¹ • x), ‖x‖⁻¹ • x⟫ = (‖x‖ ^ 2)⁻¹ * ⟪A x, x⟫ := fun A => by
      rw [map_smul, real_inner_smul_left, real_inner_smul_right]; ring
    simp only [G, ec, eh, sc] at j
    rw [ec, eh]
    have := mul_le_mul_of_nonneg_left j (sq_nonneg ‖x‖)
    have q : ‖x‖ ^ 2 * (‖x‖ ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
    linear_combination this + (1.03 * ⟪(∫ β : J → ι, cut (halfCov (hp + ε / 2) fun j => ζ (β j)) ∂(Measure.pi fun _ : J => p)) x, x⟫ -
      (hp + ε / 2) ^ 2 * ⟪(∫ β : J → ι, halfCov 1 (fun j => ζ (β j)) ∂(Measure.pi fun _ : J => p)) x, x⟫) * q

/-- In the direction of a unit vector the excess lies between zero and the excess of the largest eigenvalue. -/
theorem excessAlong_le {w : E} (hw : ‖w‖ = 1) (h : ℝ) (b : (J → ι) × (J → ι)) :
    0 ≤ excessAlong h ζ w b ∧ excessAlong h ζ w b ≤ meanExcess h ζ b := by
  have one : ∀ β : J → ι, 0 ≤ ⟪(halfCov h (fun j => ζ (β j)) - cut (halfCov h fun j => ζ (β j))) w, w⟫ ∧
      ⟪(halfCov h (fun j => ζ (β j)) - cut (halfCov h fun j => ζ (β j))) w, w⟫ ≤ excess h fun j => ζ (β j) := fun β => by
    have e : ⟪(halfCov h (fun j => ζ (β j)) - cut (halfCov h fun j => ζ (β j))) w, w⟫ = SafeStep.removed (halfCov 1 fun j => ζ (β j)) h w := by
      rw [SafeStep.removed, ← halfCov_scale, ← cut_eq]; exact inner_sub_left _ _ _
    have k := SafeStep.removed_le (halfCov_sym 1 fun j => ζ (β j)) h w
    rw [hw, one_pow, mul_one] at k
    rw [e, excess_half]
    exact ⟨SafeStep.removed_nonneg (halfCov_sym 1 _) h w, k⟩
  obtain ⟨a1, a2⟩ := one b.1
  obtain ⟨b1, b2⟩ := one b.2
  unfold excessAlong meanExcess
  constructor <;> linarith

/-- The two measured conditions of Algorithm 2 at the step `hp`, as bounds for sums over the batches. -/
theorem sums_of_measured {R : ℕ} {b : Fin R → (J → ι) × (J → ι)} (hR : 0 < R) (k : hp ^ 2 * average (meanEigenvalue 1 ζ) b ≤ 0.4 ∧
    average (fun b => (max (hp ^ 2 * halfEigenvalue ζ b.1 - 3 / 2) 0 + max (hp ^ 2 * halfEigenvalue ζ b.2 - 3 / 2) 0) / 2) b ≤
      0.41 * tanh (γ * hp / 2)) :
    ∑ r, meanEigenvalue hp ζ (b r) ≤ R * 0.4 ∧ ∑ r, meanExcess hp ζ (b r) ≤ R * (0.41 * tanh (γ * hp / 2)) := by
  have R0 : (0 : ℝ) < R := by exact_mod_cast hR
  obtain ⟨k1, k2⟩ := k
  simp only [average] at k1 k2
  rw [← mul_div_assoc, div_le_iff₀ R0, mul_sum] at k1
  rw [div_le_iff₀ R0] at k2
  simp only [meanEigenvalue_scale hp, meanExcess_eq]
  exact ⟨by linarith, by rw [mul_comm]; exact k2⟩

/-- **The bound for `p₊` from one number `Y` of a batch.** Let the measured conditions imply that the average of `Y ≥ 0` over the batches is at
most three quarters of its mean, and let `χ` bound the moment ratio of `Y`. -/
theorem failure_exp {Y : (J → ι) × (J → ι) → ℝ} (mY : Measurable Y) (Y0 : ∀ b, 0 ≤ Y b) (pos : 0 < ∫ b, Y b ∂batchLaw J p) (χ1 : 1 < χ)
    (ratio : MomentRatio (batchLaw J p) Y χ) (R : ℕ)
    (low : ∀ b : Fin R → (J → ι) × (J → ι), 0 < R → ∑ r, meanEigenvalue hp ζ (b r) ≤ R * 0.4 →
      ∑ r, meanExcess hp ζ (b r) ≤ R * (0.41 * tanh (γ * hp / 2)) → ∑ r, Y (b r) ≤ R * (3 / 4 * ∫ b, Y b ∂batchLaw J p)) :
    warmUpFailure J p ζ γ R hp ≤ exp (-(R / (32 * χ - 29))) := by
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp only [Nat.cast_zero, zero_div, neg_zero, exp_zero]; exact measureReal_le_one
  exact (measureReal_mono fun b hb => low b hR (sums_of_measured hR hb).1 (sums_of_measured hR hb).2).trans (average_low mY Y0 ratio pos χ1 R)

/-- The first case of `thm:s-automatic`(iii). -/
theorem failure_of_heat (mζ : Measurable ζ) (eq : ∫ b, meanEigenvalue hp ζ b ∂batchLaw J p = 4 / 3 * 0.4) (χ1 : 1 < χ)
    (ratio : MomentRatio (batchLaw J p) (meanEigenvalue hp ζ) χ) (R : ℕ) : warmUpFailure J p ζ γ R hp ≤ exp (-(R / (32 * χ - 29))) :=
  failure_exp (meanEigenvalue_measurable mζ hp) (meanEigenvalue_nonneg hp ζ) (by rw [eq]; norm_num) χ1 ratio R fun b _ k _ => by
    rw [eq]; exact k.trans (by norm_num)

/-- **`thm:s-automatic`(iii).** The number `hp` is the step `h₊`, and `warmUpFailure` is `p₊`. The equation in the second case is
`w · E[X₁ - X̂₁] w = 0.03 w · E[X̂₁] w + (4/3) · 0.41 tanh (γ h₊/2)`, since `cutForm J p ζ hp w` is the mean of `w · X̂₁ w`. -/
theorem warm_up_failure (setting : Setting J p H Hinv ζ γ) (mζ : Measurable ζ) (finite : MemLp ζ 2 p)
    (largest : IsGreatest {h | 0 < h ∧ Safe J p ζ γ h} hp) :
    (∀ R : ℕ, warmUpFailure J p ζ γ R hp ≤ (1 - (batchLaw J p).real {b | 0.41 * R * tanh (γ * hp / 2) < meanExcess hp ζ b}) ^ R) ∧
    ((∫ b, meanEigenvalue hp ζ b ∂batchLaw J p = 4 / 3 * 0.4 ∧
        ∀ χ, 1 < χ → MomentRatio (batchLaw J p) (meanEigenvalue hp ζ) χ → ∀ R : ℕ, warmUpFailure J p ζ γ R hp ≤ exp (-(R / (32 * χ - 29)))) ∨
      ∃ w : E, ‖w‖ = 1 ∧ ∫ b, excessAlong hp ζ w b ∂batchLaw J p = 0.03 * cutForm J p ζ hp w + 4 / 3 * (0.41 * tanh (γ * hp / 2)) ∧
        ∀ χ, 1 < χ → MomentRatio (batchLaw J p) (excessAlong hp ζ w) χ → ∀ R : ℕ, warmUpFailure J p ζ γ R hp ≤ exp (-(R / (32 * χ - 29)))) := by
  have p0 := largest.1.1
  have tp : 0 < tanh (γ * hp / 2) := SafeStep.tanh_pos (by have := setting.friction; positivity)
  refine ⟨fun R => ?_, ?_⟩
  · have ms : MeasurableSet {b | 0.41 * R * tanh (γ * hp / 2) < meanExcess (J := J) hp ζ b} :=
      measurableSet_lt measurable_const (meanExcess_measurable mζ hp)
    have one : (batchLaw J p).real {b | meanExcess hp ζ b ≤ 0.41 * R * tanh (γ * hp / 2)} =
        1 - (batchLaw J p).real {b | 0.41 * R * tanh (γ * hp / 2) < meanExcess hp ζ b} := by
      rw [← probReal_compl_eq_one_sub ms]
      congr 1; ext c; simp
    refine (measureReal_mono (s₂ := Set.univ.pi fun _ : Fin R => {b | meanExcess hp ζ b ≤ 0.41 * R * tanh (γ * hp / 2)})
      fun b hb r _ => ?_).trans (le_of_eq ?_)
    · have q := single_le_sum (f := fun r => meanExcess hp ζ (b r)) (fun r _ => by
        rw [meanExcess_eq]; exact WarmRule.ex2_nonneg _ _ _) (mem_univ r)
      change meanExcess hp ζ (b r) ≤ _
      linarith [(sums_of_measured r.pos hb).2]
    · rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod, prod_const, card_univ, Fintype.card_fin, ← one]; rfl
  · simp only [safe_forms mζ finite] at largest
    rcases safe_touch mζ finite largest with eq | ⟨w, w1, eq⟩
    · rw [← meanEigenvalue_mean] at eq
      exact Or.inl ⟨eq, fun χ χ1 ratio R => failure_of_heat mζ eq χ1 ratio R⟩
    · obtain ⟨-, mean⟩ := excessAlong_mean (J := J) (p := p) mζ finite hp w
      have eq' : ∫ b, excessAlong hp ζ w b ∂batchLaw J p = 0.03 * cutForm J p ζ hp w + 4 / 3 * (0.41 * tanh (γ * hp / 2)) := by
        rw [mean, eq]; ring
      have low : 4 / 3 * (0.41 * tanh (γ * hp / 2)) ≤ ∫ b, excessAlong hp ζ w b ∂batchLaw J p := by
        rw [eq']; linarith [cutForm_nonneg (J := J) (p := p) (ζ := ζ) hp w]
      refine Or.inr ⟨w, w1, eq', fun χ χ1 ratio R => failure_exp (excessAlong_measurable mζ hp w) (fun b => (excessAlong_le w1 hp b).1)
        (lt_of_lt_of_le (by positivity) low) χ1 ratio R fun b _ _ k => ?_⟩
      have j : ∑ r, excessAlong hp ζ w (b r) ≤ ∑ r, meanExcess hp ζ (b r) := sum_le_sum fun r _ => (excessAlong_le w1 hp _).2
      have i := mul_le_mul_of_nonneg_left low (Nat.cast_nonneg (α := ℝ) R)
      linarith

/-! ### Part (iv) -/

/-- **`thm:s-automatic`(iv).** The step `hm` satisfies the last two conditions of the step rule. For example, it is the largest such step. The
step `ĥ` is computed at any point `x₀`. -/
theorem rarely_short (setting : Setting J p H Hinv ζ γ) (mζ : Measurable ζ) (finite : MemLp ζ 2 p) (noise : 0 < ∫ i, ‖ζ i‖ ^ 2 ∂p) (m x₀ : E)
    {hm : ℝ} (m0 : 0 < hm) (heat : ∫ b, meanEigenvalue hm ζ b ∂batchLaw J p ≤ 0.4)
    (tail : ∫ b, excess hm (fun j => ζ (b.1 j)) ∂batchLaw J p ≤ 0.41 * tanh (γ * hm / 2)) :
    Safe J p ζ γ hm ∧ ∀ χ, MomentRatio (batchLaw J p) (meanEigenvalue 1 ζ) χ → ∀ R : ℕ, 0 < R →
      (warmUpLaw J p R E).real {ω | automaticStep H (fun i => normalScore H m ζ i x₀) γ ω < min (0.8 * hm) (0.4 / √(largestEigenvalue H))} ≤
        4 * (χ - 1) / R + R * tanh (γ * hm / 2) := by
  have hγ := setting.friction
  have tp : 0 < tanh (γ * hm / 2) := SafeStep.tanh_pos (by positivity)
  have cm := cut_mean (halfCov_integrable (J := J) finite hm) (cut_measurable mζ hm).aestronglyMeasurable (fun β => halfCov_sym hm _)
    fun β => halfCov_nonneg hm _
  have tail' := tail
  rw [excess_first] at tail
  refine ⟨(safe_forms mζ finite).mpr ⟨by rw [← meanEigenvalue_mean]; linarith, fun x => ?_⟩, fun χ ratio R hR => ?_⟩
  · have k := (cm x).2
    rw [heatForm_scale] at k
    have c0 := cutForm_nonneg (J := J) (p := p) (ζ := ζ) hm x
    have k2 := mul_le_mul_of_nonneg_right tail (sq_nonneg ‖x‖)
    have k3 : 0 ≤ tanh (γ * hm / 2) * ‖x‖ ^ 2 := by positivity
    change _ ≤ cutForm J p ζ hm x + _ at k
    linarith
  have nt : Nontrivial E := by
    by_contra k
    rw [not_nontrivial_iff_subsingleton] at k
    exact absurd noise (not_lt.mpr (le_of_eq (by simp [Subsingleton.elim _ (0 : E)])))
  have R0 : (0 : ℝ) < R := by exact_mod_cast hR
  have M0 := meanEigenvalue_pos setting mζ finite noise
  rw [meanEigenvalue_mean] at heat
  obtain ⟨M, hM⟩ : ∃ M, M = ∫ b, meanEigenvalue 1 ζ b ∂batchLaw J p := ⟨_, rfl⟩
  rw [← hM] at heat M0
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = largestEigenvalue H := ⟨_, rfl⟩
  have top : ∀ x, ⟪H x, x⟫ ≤ Λ * ‖x‖ ^ 2 := fun x => by rw [hΛ]; exact CutSharp.lmax_le setting.symm x
  have Λ0 : 0 < Λ := by
    obtain ⟨u, hu⟩ := exists_ne (0 : E)
    exact pos_of_mul_pos_left ((setting.pos' u hu).trans_le (top u)) (sq_nonneg _)
  rw [← hΛ]
  obtain ⟨h', hh⟩ : ∃ h', h' = 0.8 * hm := ⟨_, rfl⟩
  have h'0 : 0 < h' := by rw [hh]; positivity
  rw [← hh]
  -- Chebyshev's inequality for the first condition
  obtain ⟨c1, hc1⟩ : ∃ c1, c1 = 0.4 / h' ^ 2 := ⟨_, rfl⟩
  have g1 : 25 / 16 * M ≤ c1 := by
    rw [hc1, le_div_iff₀ (by positivity), hh]
    calc _ = hm ^ 2 * M := by ring
      _ ≤ _ := heat
  obtain ⟨ind, mom⟩ := moment_draw (R := R) (meanEigenvalue_measurable (J := J) mζ 1) ratio.1
  have r2 := ratio.2
  rw [← hM] at r2
  have χ0 : 0 ≤ χ - 1 := by
    have v := variance_nonneg (meanEigenvalue (J := J) 1 ζ) (batchLaw J p)
    rw [variance_eq_sub ratio.1, ← hM] at v
    change 0 ≤ ∫ b, meanEigenvalue 1 ζ b ^ 2 ∂batchLaw J p - _ at v
    have : 0 ≤ (χ - 1) * M ^ 2 := by linarith
    exact nonneg_of_mul_nonneg_left this (by positivity)
  have e1 : (Measure.pi fun _ : Fin R => batchLaw J p).real {b | R * c1 < ∑ r, meanEigenvalue 1 ζ (b r)} ≤ 4 * (χ - 1) / R := by
    have k := WarmTail.upper_tail hR (P := Measure.pi fun _ : Fin R => batchLaw J p) (X := fun r b => meanEigenvalue 1 ζ (b r)) (μ := M) (c := c1)
      (V := (χ - 1) * M ^ 2) ind (fun r => (mom r).1) (by linarith) (fun r => (mom r).2.1.trans hM.symm) fun r => by
        rw [(mom r).2.2]; linarith
    refine k.trans ?_
    have : (χ - 1) * M ^ 2 / (R * (c1 - M) ^ 2) ≤ (χ - 1) * M ^ 2 / (R * (1 / 2 * M) ^ 2) := by gcongr; linarith
    refine this.trans (le_of_eq ?_)
    field_simp; norm_num
  -- Markov's inequality for the excess of one batch at `hm`
  have ie : Integrable (fun β : J → ι => excess hm fun j => ζ (β j)) (Measure.pi fun _ : J => p) :=
    ((largestEigenvalue_integrable (halfCov_integrable (J := J) finite hm) (fun β => halfCov_sym hm _) fun β => halfCov_nonneg hm _).sub
      (integrable_const (3 / 2))).pos_part
  have i1 : Integrable (fun b : (J → ι) × (J → ι) => excess hm fun j => ζ (b.1 j)) (batchLaw J p) := ie.comp_fst _
  have i2 : Integrable (fun b : (J → ι) × (J → ι) => excess hm fun j => ζ (b.2 j)) (batchLaw J p) := ie.comp_snd _
  have im : Integrable (meanExcess (J := J) hm ζ) (batchLaw J p) := (i1.add i2).div_const 2
  have mm : ∫ b, meanExcess hm ζ b ∂batchLaw J p ≤ 0.41 * tanh (γ * hm / 2) := by
    have e : ∫ b, excess hm (fun j => ζ (b.2 j)) ∂batchLaw J p = ∫ b, excess hm (fun j => ζ (b.1 j)) ∂batchLaw J p := by
      rw [batchLaw, integral_fun_fst (fun β : J → ι => excess hm fun j => ζ (β j)), integral_fun_snd fun β : J → ι => excess hm fun j => ζ (β j)]
    simp only [meanExcess]
    rw [integral_div, integral_add i1 i2, e]; linarith
  have en : ∀ b, 0 ≤ meanExcess (J := J) hm ζ b := fun b => by rw [meanExcess_eq]; exact WarmRule.ex2_nonneg _ _ _
  have e2 : ∀ r : Fin R, (Measure.pi fun _ : Fin R => batchLaw J p).real {b | 0.421875 ≤ meanExcess hm ζ (b r)} ≤ tanh (γ * hm / 2) := fun r => by
    have k := mul_meas_ge_le_integral_of_nonneg (.of_forall en) im 0.421875
    have mp := measurePreserving_eval (fun _ : Fin R => batchLaw J p) r
    have q := mp.measureReal_preimage (s := {b | 0.421875 ≤ meanExcess hm ζ b})
      (measurableSet_le measurable_const (meanExcess_measurable mζ hm)).nullMeasurableSet
    change (Measure.pi fun _ : Fin R => batchLaw J p).real {b | 0.421875 ≤ meanExcess hm ζ (b r)} = _ at q
    rw [q]; linarith
  have e3 : (Measure.pi fun _ : Fin R => batchLaw J p).real (⋃ r : Fin R, {b | 0.421875 ≤ meanExcess hm ζ (b r)}) ≤ R * tanh (γ * hm / 2) := by
    refine (measureReal_iUnion_fintype_le _).trans ((sum_le_sum fun r _ => e2 r).trans (le_of_eq ?_))
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  obtain ⟨A, hA⟩ : ∃ A : Set (Fin R → (J → ι) × (J → ι)), A = {b | R * c1 < ∑ r, meanEigenvalue 1 ζ (b r)} ∪
    ⋃ r : Fin R, {b | 0.421875 ≤ meanExcess hm ζ (b r)} := ⟨_, rfl⟩
  have s0 := meanEigenvalue_nonneg (J := J) 1 ζ
  have l0 := halfEigenvalue_nonneg (J := J) ζ
  -- if none of these events occurs, the measured conditions hold at the smaller step
  have sub : {ω | automaticStep H (fun i => normalScore H m ζ i x₀) γ ω < min h' (0.4 / √Λ)} ⊆
      (Set.univ ×ˢ {0} : Set ((Fin R → (J → ι) × (J → ι)) × E)) ∪ A ×ˢ Set.univ := fun ω lt => by
    by_contra k
    rw [Set.mem_union, not_or] at k
    obtain ⟨z0, k⟩ := k
    have z0 : ω.2 ≠ 0 := fun e => z0 ⟨trivial, e⟩
    have k : ω.1 ∉ A := fun a => k ⟨a, trivial⟩
    rw [hA, Set.mem_union, not_or, Set.mem_iUnion, not_exists] at k
    obtain ⟨k1, k2⟩ := k
    have k1 : ∑ r, meanEigenvalue 1 ζ (ω.1 r) ≤ R * c1 := not_lt.mp k1
    have lt : pick (meanEigenvalue 1 ζ) (halfEigenvalue ζ) γ (WarmPower.est H 10 ω.2) ω.1 < min h' (0.4 / √Λ) := by
      rw [← automaticStep_pick, ← automaticStep_shift setting.batch (-H (x₀ - m)) ω]; exact lt
    obtain ⟨Λ', e, he, hHe, hΛ'⟩ := WarmPower.exists_top setting.symm
    have le : Λ' ≤ Λ := by
      have := top e
      rwa [hHe, real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow, mul_one, mul_one] at this
    obtain ⟨p1, q, -⟩ := WarmPower.est_spec setting.symm setting.pos' he hHe hΛ' 10 z0
    have q0 : 0 < min h' (0.4 / √Λ) := lt_min h'0 (by positivity)
    have zero : ∀ r, ex2 (halfEigenvalue ζ) h' (ω.1 r) = 0 := fun r => by
      have j : ex2 (halfEigenvalue ζ) hm (ω.1 r) < 0.421875 := by rw [← meanExcess_eq]; exact not_le.mp (k2 r)
      have n1 := WarmRule.ex_nonneg hm (halfEigenvalue ζ (ω.1 r).1)
      have n2 := WarmRule.ex_nonneg hm (halfEigenvalue ζ (ω.1 r).2)
      have small : ∀ x, ex hm x < 0.84375 → ex h' x = 0 := fun x hx => by
        have : hm ^ 2 * x - 3 / 2 ≤ ex hm x := le_max_left _ _
        unfold ex
        refine max_eq_right ?_
        rw [hh]
        nlinarith
      unfold ex2 at j ⊢
      rw [small _ (by linarith), small _ (by linarith)]; norm_num
    have looks : Looks (meanEigenvalue 1 ζ) (halfEigenvalue ζ) γ h' ω.1 := by
      constructor
      · have j := (div_le_iff₀ R0).mpr (k1.trans (le_of_eq (mul_comm _ _)))
        calc _ ≤ h' ^ 2 * c1 := by unfold mn; gcongr
          _ = _ := by rw [hc1]; field_simp
      · have : 0 < tanh (γ * h' / 2) := SafeStep.tanh_pos (by positivity)
        unfold mn
        simp only [zero, sum_const_zero, zero_div]
        positivity
    have ok : WarmRule.Meas (meanEigenvalue 1 ζ) (halfEigenvalue ζ) γ (WarmPower.est H 10 ω.2) ω.1 (min h' (0.4 / √Λ)) :=
      ⟨(min_le_right _ _).trans (by gcongr; exact q.trans le), looks.shrink s0 l0 hγ q0 (min_le_left _ _)⟩
    exact absurd (((WarmRule.pick_spec s0 l0 hγ p1 ω.1).2 _ q0).mp ok) (not_le.mpr lt)
  have nul : (warmUpLaw J p R E).real (Set.univ ×ˢ {0} : Set ((Fin R → (J → ι) × (J → ι)) × E)) = 0 := by
    have k : stdGaussian E {(0 : E)} = 0 := GaussianStart.absCont (measure_singleton (0 : E))
    rw [warmUpLaw, measureReal_prod_prod, measureReal_def (stdGaussian E), k]; simp
  have big : (warmUpLaw J p R E).real (A ×ˢ Set.univ) ≤ 4 * (χ - 1) / R + R * tanh (γ * hm / 2) := by
    rw [warmUpLaw, measureReal_prod_prod, probReal_univ, mul_one, hA]
    exact (measureReal_union_le _ _).trans (add_le_add e1 e3)
  calc _ ≤ _ := measureReal_mono sub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := add_le_add nul.le big
    _ = _ := by rw [zero_add]

end RTS.Paper.Thermostat
