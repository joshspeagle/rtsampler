import RTS.Collapse.LimitProcess.NoisyStepScheme

/-!
# The generator of the limit semigroup (paper: `thm:aniso`)

* `small_time`: `P_δ f = f + δ 𝓛 f + O(δ^{3/2})` for bounded positions, whenever the averaged step satisfies
  `F_h f = f + h 𝓛 f + o(h)` uniformly.
* `deriv_right`, `gen_eq`: `t ↦ P_t f(z)` has right derivative `P_t 𝓛 f(z)` and `P_t f - f = ∫₀ᵗ P_r 𝓛 f dr`.
* `invariant_gen`: a finite measure that is invariant under the semigroup satisfies `∫ 𝓛 f dρ = 0`.
-/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped RealInnerProductSpace NNReal ENNReal

set_option linter.unusedSectionVars false

namespace RTS.AnisoGenEq

open Sampler AnisoKick AnisoGenerator AnisoCompare AnisoScheme AnisoChains AnisoSemigroup AnisoKernel AnisoPlain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {G : E × E → E →L[ℝ] E × E} {B : E × E → E × E} {Ω : Type*} [MeasurableSpace Ω]
  {ν : Measure Ω} [IsProbabilityMeasure ν] {ζ : Ω → E} {Φ : ℝ → Phase E → Ω → Phase E} {η : ℝ → ℝ}

/-- `ℓ` is the uniform limit of `(F_h f - f) / h`. -/
def IsGen (ν : Measure Ω) (Φ : ℝ → Phase E → Ω → Phase E) (f ℓ : Phase E → ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ z, |Op ν (Φ h) f z - f z - h * ℓ z| ≤ ε * h

theorem Cls.int' {φ : Phase E → ℝ} {B₀ : ℝ} (hφ : Cls φ B₀) (μ : Measure (Phase E)) [IsFiniteMeasure μ] : Integrable φ μ :=
  integrable_cls hφ μ

/-- Telescoping: `n` steps of the averaged step against the first-order expansion. -/
theorem tele (S : Scheme ν ζ Φ G B η) {f ℓ : Phase E → ℝ} {B₁ B₂ : ℝ} (hf : Cls f B₁) (hℓ : Cls ℓ B₂) {h ε a : ℝ} (h0 : 0 < h)
    (h1 : h ≤ 1) (he : ∀ z, |Op ν (Φ h) f z - f z - h * ℓ z| ≤ ε * h) (z : Phase E) (n : ℕ)
    (ha : ∀ k < n, |(Op ν (Φ h))^[k] ℓ z - ℓ z| ≤ a) :
    |(Op ν (Φ h))^[n] f z - f z - n * h * ℓ z| ≤ n * h * (a + ε) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have mΦ := S.meas h h0 h1
    have p := law_prob (ν := ν) mΦ z n
    have i1 : Integrable (Op ν (Φ h) f) (law ν (Φ h) z n) :=
      Integrable.of_bound (hf.toBd.op mΦ).meas.aestronglyMeasurable B₁
        (.of_forall fun x => by rw [Real.norm_eq_abs]; exact (hf.toBd.op mΦ).bd x)
    have i2 := integrable_cls hf (law ν (Φ h) z n)
    have i3 := integrable_cls hℓ (law ν (Φ h) z n)
    have e1 : (Op ν (Φ h))^[n + 1] f z - (Op ν (Φ h))^[n] f z - h * (Op ν (Φ h))^[n] ℓ z =
        ∫ x, (Op ν (Φ h) f x - f x - h * ℓ x) ∂law ν (Φ h) z n := by
      have i4 : Integrable (fun x => Op ν (Φ h) f x - f x) (law ν (Φ h) z n) := i1.sub i2
      rw [integral_sub i4 (i3.const_mul h), integral_sub i1 i2, integral_const_mul, law_int mΦ (hf.toBd.op mΦ),
        law_int mΦ hf.toBd, law_int mΦ hℓ.toBd, Function.iterate_succ_apply]
    have e2 : |∫ x, (Op ν (Φ h) f x - f x - h * ℓ x) ∂law ν (Φ h) z n| ≤ ε * h := by
      have := norm_integral_le_of_norm_le_const (μ := law ν (Φ h) z n) (f := fun x => Op ν (Φ h) f x - f x - h * ℓ x)
        (C := ε * h) (.of_forall he)
      rwa [probReal_univ, mul_one, Real.norm_eq_abs] at this
    rw [← e1] at e2
    have e3 := ih fun k hk => ha k (by omega)
    have e4 := ha n (by omega)
    have e5 : |h * ((Op ν (Φ h))^[n] ℓ z - ℓ z)| ≤ h * a := by
      rw [abs_mul, abs_of_pos h0]; gcongr
    have e6 : (Op ν (Φ h))^[n + 1] f z - f z - ((n + 1 : ℕ) : ℝ) * h * ℓ z =
        ((Op ν (Φ h))^[n + 1] f z - (Op ν (Φ h))^[n] f z - h * (Op ν (Φ h))^[n] ℓ z) +
          ((Op ν (Φ h))^[n] f z - f z - n * h * ℓ z) + h * ((Op ν (Φ h))^[n] ℓ z - ℓ z) := by push_cast; ring
    rw [e6]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    push_cast
    linarith

/-- **Small times.** `P_δ f = f + δ ℓ + O(δ^{3/2})`, uniformly for bounded positions. -/
theorem small_time (H : Reg ν ζ Φ G B η) {f ℓ : Phase E → ℝ} {B₁ B₂ : ℝ} (hf : Cls f B₁) (hℓ : Cls ℓ B₂) (hg : IsGen ν Φ f ℓ)
    (r : ℝ) : ∃ c, 0 ≤ c ∧ ∀ δ, 0 ≤ δ → δ ≤ 1 → ∀ z : Phase E, ‖z.1‖ ≤ r →
      |∫ x, f x ∂semi ν Φ δ z - f z - δ * ℓ z| ≤ c * (δ * √δ) := by
  obtain ⟨L, L0, hL⟩ := hℓ.lip (r + 1)
  obtain ⟨c, c0, hc⟩ := rate H H.sch (r + 1) zero_le_one
  refine ⟨c * L, by positivity, fun δ δ0 δ1 z hz => ?_⟩
  refine le_of_forall_pos_le_add fun ε ε0 => ?_
  have ev := hk_tends'.eventually (hg ε ε0)
  have l1 : Tendsto (fun k => |(Op ν (Φ (hk k)))^[nk δ k] f z - f z - nk δ k * hk k * ℓ z|) atTop
      (𝓝 |∫ x, f x ∂semi ν Φ δ z - f z - δ * ℓ z|) :=
    ((((H.spec δ0 z).2 f B₁ hf).sub tendsto_const_nhds).sub ((nk_tends δ0).mul_const _)).abs
  have l2 : Tendsto (fun k => nk δ k * hk k * (c * L * (√(η (hk k)) + √(hk k) + √δ) + ε)) atTop
      (𝓝 (δ * (c * L * (0 + √δ) + ε))) :=
    (nk_tends δ0).mul ((((err_tends H.small).add tendsto_const_nhds).const_mul _).add tendsto_const_nhds)
  have l3 := le_of_tendsto_of_tendsto l1 l2 (by
    filter_upwards [ev] with k hk'
    refine tele H.sch hf hℓ (hk_pos k) (hk_le k) hk' z _ fun j hj => ?_
    have j1 : j * hk k ≤ δ := by
      have : (j : ℝ) ≤ nk δ k := by exact_mod_cast hj.le
      exact (mul_le_mul_of_nonneg_right this (hk_pos k).le).trans (nk_le δ0 k)
    have h2 := hc ℓ B₂ L hℓ L0 hL (hk k) j 0 (hk_pos k) (hk_le k) (j1.trans δ1) le_rfl zero_le_one z (by linarith)
    have j0 : |(j : ℝ) * hk k| = j * hk k := abs_of_nonneg (mul_nonneg (Nat.cast_nonneg j) (hk_pos k).le)
    rw [semi_zero H hℓ, sub_zero, j0] at h2
    refine h2.trans ?_
    gcongr)
  refine l3.trans ?_
  have : δ * ε ≤ ε := by nlinarith
  linarith

/-- The expansion at a later time. -/
theorem later (H : Reg ν ζ Φ G B η) {f ℓ : Phase E → ℝ} {B₁ B₂ : ℝ} (hf : Cls f B₁) (hℓ : Cls ℓ B₂) (hg : IsGen ν Φ f ℓ)
    {t : ℝ} (t0 : 0 ≤ t) (z : Phase E) : ∃ c, 0 ≤ c ∧ ∀ δ, 0 ≤ δ → δ ≤ 1 →
      |∫ x, f x ∂semi ν Φ (t + δ) z - ∫ x, f x ∂semi ν Φ t z - δ * ∫ x, ℓ x ∂semi ν Φ t z| ≤ c * (δ * √δ) := by
  obtain ⟨c, c0, hc⟩ := small_time H hf hℓ hg (‖z.1‖ + t)
  refine ⟨c, c0, fun δ δ0 δ1 => ?_⟩
  have p := (H.spec t0 z).1
  have i1 := integrable_cls (semi_cls H δ0 hf) (semi ν Φ t z)
  have i2 := integrable_cls hf (semi ν Φ t z)
  have i3 := integrable_cls hℓ (semi ν Φ t z)
  have i4 : Integrable (fun y => ∫ x, f x ∂semi ν Φ δ y - f y) (semi ν Φ t z) := i1.sub i2
  have e1 : ∫ x, f x ∂semi ν Φ (t + δ) z - ∫ x, f x ∂semi ν Φ t z - δ * ∫ x, ℓ x ∂semi ν Φ t z =
      ∫ y, (∫ x, f x ∂semi ν Φ δ y - f y - δ * ℓ y) ∂semi ν Φ t z := by
    rw [integral_sub i4 (i3.const_mul δ), integral_sub i1 i2, integral_const_mul, semi_add H t0 δ0 hf]
  have ae : ∀ᵐ y ∂semi ν Φ t z, ‖y.1‖ ≤ ‖z.1‖ + t := by
    have := ker_supp H ⟨t, t0⟩ z
    exact this
  rw [e1]
  have h2 := norm_integral_le_of_norm_le_const (μ := semi ν Φ t z) (f := fun y => ∫ x, f x ∂semi ν Φ δ y - f y - δ * ℓ y)
    (C := c * (δ * √δ)) (by filter_upwards [ae] with y hy; exact hc δ δ0 δ1 y hy)
  rwa [probReal_univ, mul_one, Real.norm_eq_abs] at h2

/-- **Kolmogorov's forward equation**, differential form: right derivative of `t ↦ P_t f(z)`. -/
theorem deriv_right (H : Reg ν ζ Φ G B η) {f ℓ : Phase E → ℝ} {B₁ B₂ : ℝ} (hf : Cls f B₁) (hℓ : Cls ℓ B₂)
    (hg : IsGen ν Φ f ℓ) {t : ℝ} (t0 : 0 ≤ t) (z : Phase E) :
    HasDerivWithinAt (fun t => ∫ x, f x ∂semi ν Φ t z) (∫ x, ℓ x ∂semi ν Φ t z) (Set.Ioi t) t := by
  obtain ⟨c, c0, hc⟩ := later H hf hℓ hg t0 z
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp), tendsto_iff_dist_tendsto_zero]
  have l1 : Tendsto (fun s => c * √(s - t)) (𝓝[>] t) (𝓝 0) := by
    have h1 : Continuous fun s : ℝ => c * √(s - t) := by fun_prop
    have h2 := (h1.tendsto t).mono_left (nhdsWithin_le_nhds (s := Set.Ioi t))
    simpa using h2
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ l1
  have ev : ∀ᶠ s in 𝓝[>] t, s < t + 1 := (gt_mem_nhds (by linarith : t < t + 1)).filter_mono nhdsWithin_le_nhds
  filter_upwards [ev, self_mem_nhdsWithin] with s hs hs'
  have δ0 : 0 < s - t := sub_pos.mpr hs'
  have h3 := hc (s - t) δ0.le (by linarith)
  rw [add_sub_cancel] at h3
  rw [Real.dist_eq, slope_def_field]
  have e : (∫ x, f x ∂semi ν Φ s z - ∫ x, f x ∂semi ν Φ t z) / (s - t) - ∫ x, ℓ x ∂semi ν Φ t z =
      (∫ x, f x ∂semi ν Φ s z - ∫ x, f x ∂semi ν Φ t z - (s - t) * ∫ x, ℓ x ∂semi ν Φ t z) / (s - t) := by
    field_simp
  rw [e, abs_div, abs_of_pos δ0, div_le_iff₀ δ0]
  linarith

/-- Continuity in time. -/
theorem cont_time (H : Reg ν ζ Φ G B η) {φ : Phase E → ℝ} {B₀ : ℝ} (hφ : Cls φ B₀) (z : Phase E) :
    ContinuousOn (fun t => ∫ x, φ x ∂semi ν Φ t z) (Set.Ici 0) := by
  intro t ht
  have t0 : 0 ≤ t := ht
  obtain ⟨L, L0, hL⟩ := hφ.lip (‖z.1‖ + (t + 1))
  obtain ⟨c, c0, hc⟩ := semi_time H (‖z.1‖ + (t + 1)) (T := t + 1) (by linarith)
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  have l1 : Tendsto (fun s => c * L * √|s - t|) (𝓝[Set.Ici 0] t) (𝓝 0) := by
    have h1 : Continuous fun s : ℝ => c * L * √|s - t| := by fun_prop
    have h2 := (h1.tendsto t).mono_left (nhdsWithin_le_nhds (s := Set.Ici 0))
    simpa using h2
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ l1
  have ev : ∀ᶠ s in 𝓝[Set.Ici 0] t, s < t + 1 := (gt_mem_nhds (by linarith : t < t + 1)).filter_mono nhdsWithin_le_nhds
  filter_upwards [ev, self_mem_nhdsWithin] with s hs hs'
  exact hc φ B₀ L hφ L0 hL s t hs' hs.le t0 (by linarith) z le_rfl

/-- **Kolmogorov's forward equation**: `P_t f(z) - f(z) = ∫₀ᵗ P_r 𝓛 f(z) dr`. -/
theorem gen_eq (H : Reg ν ζ Φ G B η) {f ℓ : Phase E → ℝ} {B₁ B₂ : ℝ} (hf : Cls f B₁) (hℓ : Cls ℓ B₂)
    (hg : IsGen ν Φ f ℓ) {t : ℝ} (t0 : 0 ≤ t) (z : Phase E) :
    ∫ r in (0 : ℝ)..t, ∫ x, ℓ x ∂semi ν Φ r z = ∫ x, f x ∂semi ν Φ t z - f z := by
  have sub : Set.uIcc 0 t ⊆ Set.Ici 0 := by rw [Set.uIcc_of_le t0]; exact fun x hx => hx.1
  have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right ((cont_time H hf z).mono sub)
    (fun x hx => deriv_right H hf hℓ hg (by rw [min_eq_left t0] at hx; exact hx.1.le) z)
    ((cont_time H hℓ z).mono sub).intervalIntegrable
  rw [h, semi_zero H hf]

theorem gen_bound (H : Reg ν ζ Φ G B η) {f ℓ : Phase E → ℝ} {B₁ B₂ : ℝ} (hf : Cls f B₁) (hℓ : Cls ℓ B₂)
    (hg : IsGen ν Φ f ℓ) {t : ℝ} (t0 : 0 ≤ t) (z : Phase E) : |∫ x, f x ∂semi ν Φ t z - f z| ≤ B₂ * t := by
  rw [← gen_eq H hf hℓ hg t0 z]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (C := B₂)
    (f := fun r => ∫ x, ℓ x ∂semi ν Φ r z) fun r hr => by
      rw [Set.uIoc_of_le t0] at hr
      exact H.semi_bd hr.1.le z hℓ.bd
  rwa [Real.norm_eq_abs, sub_zero, abs_of_nonneg t0] at h

/-- **An invariant finite measure of the semigroup is annihilated by the generator.** -/
theorem invariant_gen (H : Reg ν ζ Φ G B η) {f ℓ : Phase E → ℝ} {B₁ B₂ : ℝ} (hf : Cls f B₁) (hℓ : Cls ℓ B₂)
    (hg : IsGen ν Φ f ℓ) (ρ : Measure (Phase E)) [IsFiniteMeasure ρ] (inv : ∀ t : ℝ≥0, (H.ker t).Invariant ρ) :
    ∫ z, ℓ z ∂ρ = 0 := by
  have z0 : ∀ k, ∫ z, (∫ x, f x ∂semi ν Φ (hk k) z - f z) / hk k ∂ρ = 0 := fun k => by
    obtain ⟨t, ht⟩ : ∃ t : ℝ≥0, (t : ℝ) = hk k := ⟨⟨hk k, (hk_pos k).le⟩, rfl⟩
    have h1 := (invariant_iff_cls ρ).mp (inv t) f B₁ hf
    have h2 : ∫ z, ∫ x, f x ∂semi ν Φ (hk k) z ∂ρ = ∫ x, f x ∂ρ := by rw [← ht]; exact h1
    rw [integral_div, integral_sub (integrable_cls (semi_cls H (hk_pos k).le hf) ρ) (integrable_cls hf ρ), h2, sub_self, zero_div]
  have l1 : Tendsto (fun k => ∫ z, (∫ x, f x ∂semi ν Φ (hk k) z - f z) / hk k ∂ρ) atTop (𝓝 (∫ z, ℓ z ∂ρ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => B₂) (fun k => ?_) (integrable_const _)
      (fun k => .of_forall fun z => ?_) (.of_forall fun z => ?_)
    · exact (((semi_cls H (hk_pos k).le hf).cont.sub hf.cont).div_const _).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_div, abs_of_pos (hk_pos k), div_le_iff₀ (hk_pos k)]
      exact gen_bound H hf hℓ hg (hk_pos k).le z
    · obtain ⟨c, c0, hc⟩ := small_time H hf hℓ hg ‖z.1‖
      rw [tendsto_iff_dist_tendsto_zero]
      have h1 : Tendsto (fun k => c * √(hk k)) atTop (𝓝 0) := by
        have := ((Real.continuous_sqrt.tendsto 0).comp hk_tends).const_mul c
        simpa using this
      refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) h1
      have h2 := hc (hk k) (hk_pos k).le (hk_le k) z le_rfl
      have e : (∫ x, f x ∂semi ν Φ (hk k) z - f z) / hk k - ℓ z = (∫ x, f x ∂semi ν Φ (hk k) z - f z - hk k * ℓ z) / hk k := by
        have := (hk_pos k).ne'
        field_simp
      rw [Real.dist_eq, e, abs_div, abs_of_pos (hk_pos k), div_le_iff₀ (hk_pos k)]
      linarith
  simp only [z0] at l1
  exact tendsto_nhds_unique l1 tendsto_const_nhds

end RTS.AnisoGenEq
