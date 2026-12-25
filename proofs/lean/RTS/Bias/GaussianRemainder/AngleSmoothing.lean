import Mathlib

/-!
# Two smoothing estimates for a mean over an angle (paper: `thm:gauss-clean`)

`Φ r θ` is the squared radius at the end of a trajectory that starts at the signed radius `r` with the angle `θ`, and
`∂_θ Φ = - r sin θ · j`. `Dat` lists bounds for first and second differences of `Φ` and `j` in `r`. With them the mean
`Fm A n r = ∫₀^π A (Φ r θ) sin^{n+1} θ dθ` gains one order: it is Lipschitz in `r` if `A` is bounded (`stage1`), and its
second differences are `O(δ²)` if `A` is Lipschitz in the radius (`stage2`). Both proofs integrate by parts in `θ`, with a
primitive of `A`.
-/

open Real Set Filter Topology MeasureTheory

namespace RTS.CausticIbp

/-- Integration by parts against a Lipschitz function. -/
theorem ibp {u u' v : ℝ → ℝ} {δ V L T : ℝ} (T0 : 0 ≤ T) (L0 : 0 ≤ L) (hu : ∀ x, HasDerivAt u (u' x) x) (cu : Continuous u')
    (hδ : ∀ x ∈ Icc 0 T, |u x| ≤ δ) (hv : ∀ x ∈ Icc 0 T, ∀ y ∈ Icc 0 T, |v x - v y| ≤ L * |x - y|) (hV : ∀ x ∈ Icc 0 T, |v x| ≤ V) :
    |∫ x in (0 : ℝ)..T, u' x * v x| ≤ δ * (2 * V + L * T) := by
  have m0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, T0⟩
  have mT : T ∈ Icc 0 T := ⟨T0, le_rfl⟩
  have δ0 : 0 ≤ δ := (abs_nonneg _).trans (hδ 0 m0)
  have aU : AbsolutelyContinuousOnInterval u 0 T := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn cu.continuousOn
    have : LipschitzOnWith (Real.toNNReal C) u (uIcc 0 T) := by
      rw [uIcc_of_le T0]
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
      rw [dist_eq_norm, dist_eq_norm]
      exact (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le (fun x _ => (hu x).hasDerivWithinAt)
        (fun x hx => (hC x hx).trans (Real.le_coe_toNNReal C)) hy hx
    exact this.absolutelyContinuousOnInterval
  have lV : LipschitzOnWith (Real.toNNReal L) v (Icc 0 T) := LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
    rw [Real.coe_toNNReal _ L0, Real.dist_eq, Real.dist_eq]; exact hv x hx y hy
  have aV : AbsolutelyContinuousOnInterval v 0 T := by
    refine LipschitzOnWith.absolutelyContinuousOnInterval (K := Real.toNNReal L) ?_
    rwa [uIcc_of_le T0]
  have h := aV.integral_mul_deriv_eq_deriv_mul aU
  have e : ∀ x, deriv u x = u' x := fun x => (hu x).deriv
  simp only [e] at h
  have e1 : ∫ x in (0 : ℝ)..T, u' x * v x = ∫ x in (0 : ℝ)..T, v x * u' x := by simp only [mul_comm]
  have b1 : |∫ x in (0 : ℝ)..T, deriv v x * u x| ≤ L * δ * |T - 0| := by
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (μ := volume) T)] with x hx hx'
    rw [uIoc_of_le T0] at hx'
    have hx2 : x < T := lt_of_le_of_ne hx'.2 hx
    have := norm_deriv_le_of_lipschitzOn (Icc_mem_nhds hx'.1 hx2) lV
    rw [Real.coe_toNNReal _ L0] at this
    rw [norm_mul]
    exact mul_le_mul this (hδ x ⟨hx'.1.le, hx'.2⟩) (norm_nonneg _) L0
  rw [sub_zero, abs_of_nonneg T0] at b1
  have b2 : |v T * u T| ≤ V * δ := by
    rw [abs_mul]; exact mul_le_mul (hV T mT) (hδ T mT) (abs_nonneg _) ((abs_nonneg _).trans (hV T mT))
  have b3 : |v 0 * u 0| ≤ V * δ := by
    rw [abs_mul]; exact mul_le_mul (hV 0 m0) (hδ 0 m0) (abs_nonneg _) ((abs_nonneg _).trans (hV 0 m0))
  rw [e1, h]
  refine (abs_sub _ _).trans ?_
  have := abs_sub (v T * u T) (v 0 * u 0)
  linarith

/-- The primitive of `A` that vanishes at `0`. -/
noncomputable def pr (A : ℝ → ℝ) (ρ : ℝ) : ℝ := ∫ s in (0 : ℝ)..ρ, A s

theorem pr_deriv {A : ℝ → ℝ} (hA : Continuous A) (ρ : ℝ) : HasDerivAt (pr A) (A ρ) ρ := (hA.integral_hasStrictDerivAt 0 ρ).hasDerivAt

theorem pr_1 {A : ℝ → ℝ} (hA : Continuous A) {Y B : ℝ} (hB : ∀ ρ ∈ Icc 0 Y, |A ρ| ≤ B) {ρ ρ' : ℝ} (h : ρ ∈ Icc 0 Y) (h' : ρ' ∈ Icc 0 Y) :
    |pr A ρ' - pr A ρ| ≤ B * |ρ' - ρ| :=
  (convex_Icc 0 Y).norm_image_sub_le_of_norm_hasDerivWithin_le (fun x _ => (pr_deriv hA x).hasDerivWithinAt) hB h h'

/-- First-order expansion of the primitive if `A` is Lipschitz in the radius `√ρ`. -/
theorem pr_2 {A : ℝ → ℝ} (hA : Continuous A) {Y L : ℝ} (L0 : 0 ≤ L) (hL : ∀ ρ ∈ Icc 0 Y, ∀ ρ' ∈ Icc 0 Y, |A ρ - A ρ'| ≤ L * |√ρ - √ρ'|)
    {ρ ρ' : ℝ} (h : ρ ∈ Icc 0 Y) (h' : ρ' ∈ Icc 0 Y) : |pr A ρ' - pr A ρ - A ρ * (ρ' - ρ)| ≤ L * |√ρ' - √ρ| * |ρ' - ρ| := by
  have key := (convex_uIcc ρ ρ').norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s => pr A s - A ρ * s) (f' := fun s => A s - A ρ)
    (C := L * |√ρ' - √ρ|) (fun x _ => ((pr_deriv hA x).sub ((hasDerivAt_id x).const_mul (A ρ))).hasDerivWithinAt.congr_deriv (by simp))
    (fun s hs => by
      have sY : s ∈ Icc 0 Y := (uIcc_subset_Icc h h') hs
      refine (hL s sY ρ h).trans (mul_le_mul_of_nonneg_left ?_ L0)
      rcases le_total ρ ρ' with hρ | hρ
      · rw [uIcc_of_le hρ] at hs
        rw [abs_of_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt hs.1)), abs_of_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt hρ))]
        linarith [Real.sqrt_le_sqrt hs.2]
      · rw [uIcc_of_ge hρ] at hs
        rw [abs_of_nonpos (sub_nonpos.mpr (Real.sqrt_le_sqrt hs.2)), abs_of_nonpos (sub_nonpos.mpr (Real.sqrt_le_sqrt hρ))]
        linarith [Real.sqrt_le_sqrt hs.1]) left_mem_uIcc right_mem_uIcc
  have e : pr A ρ' - pr A ρ - A ρ * (ρ' - ρ) = pr A ρ' - A ρ * ρ' - (pr A ρ - A ρ * ρ) := by ring
  rw [e]
  exact key

/-- The bounds for the end point as a function of the signed start radius `r`, `|r| ≤ b`, and the angle `θ`. -/
structure Dat (Φ j : ℝ → ℝ → ℝ) (X Y b : ℝ) : Prop where
  X0 : 0 ≤ X
  d : ∀ r θ, HasDerivAt (Φ r) (-(r * sin θ * j r θ)) θ
  rg : ∀ r θ, |r| ≤ b → Φ r θ ∈ Icc 0 Y
  lo : ∀ r θ, |r| ≤ b → 1 ≤ X * j r θ
  hi : ∀ r θ, |r| ≤ b → |j r θ| ≤ X
  jt : ∀ r θ θ', |r| ≤ b → |j r θ - j r θ'| ≤ X * |θ - θ'|
  jr : ∀ r r' θ, |r| ≤ b → |r'| ≤ b → |j r θ - j r' θ| ≤ X * |r - r'|
  pr : ∀ r r' θ, |r| ≤ b → |r'| ≤ b → |Φ r θ - Φ r' θ| ≤ X * |r - r'|
  sr : ∀ r r' θ, |r| ≤ b → |r'| ≤ b → |√(Φ r θ) - √(Φ r' θ)| ≤ X * |r - r'|
  j2 : ∀ r δ θ, |r| ≤ b → |r + δ| ≤ b → |r - δ| ≤ b → |j (r + δ) θ + j (r - δ) θ - 2 * j r θ| ≤ X * δ ^ 2
  p2 : ∀ r δ θ, |r| ≤ b → |r + δ| ≤ b → |r - δ| ≤ b → |Φ (r + δ) θ + Φ (r - δ) θ - 2 * Φ r θ| ≤ X * δ ^ 2

/-- The mean over the angle, without the normalization. -/
noncomputable def Fm (Φ : ℝ → ℝ → ℝ) (A : ℝ → ℝ) (n : ℕ) (r : ℝ) : ℝ := ∫ θ in (0 : ℝ)..π, A (Φ r θ) * sin θ ^ (n + 1)

variable {Φ j : ℝ → ℝ → ℝ} {X Y b : ℝ}

theorem Dat.cΦ (D : Dat Φ j X Y b) (r : ℝ) : Continuous (Φ r) := continuous_iff_continuousAt.mpr fun θ => (D.d r θ).continuousAt

theorem Dat.cj (D : Dat Φ j X Y b) {r : ℝ} (hr : |r| ≤ b) : Continuous (j r) :=
  (LipschitzWith.of_dist_le_mul (K := Real.toNNReal X) fun θ θ' => by
    rw [Real.coe_toNNReal _ D.X0, Real.dist_eq, Real.dist_eq]; exact D.jt r θ θ' hr).continuous

theorem Dat.jpos (D : Dat Φ j X Y b) {r : ℝ} (hr : |r| ≤ b) (θ : ℝ) : 0 < j r θ := by
  by_contra h
  linarith [D.lo r θ hr, mul_nonpos_of_nonneg_of_nonpos D.X0 (not_lt.mp h)]

/-- The factor of the integration by parts. -/
theorem vfac (D : Dat Φ j X Y b) (n : ℕ) {r r₀ : ℝ} (h0 : 0 < r₀) (hr : r₀ ≤ r) (hb : |r| ≤ b) :
    (∀ θ, 0 < r * j r θ ∧ 1 / (r * j r θ) ≤ X / r₀) ∧ (∀ θ, |sin θ ^ n / (r * j r θ)| ≤ X / r₀) ∧
      ∀ θ θ', |sin θ ^ n / (r * j r θ) - sin θ' ^ n / (r * j r θ')| ≤ (n * (X / r₀) + b * X * (X / r₀) ^ 2) * |θ - θ'| := by
  have r0 : 0 < r := h0.trans_le hr
  have X0 := D.X0
  have rb : r ≤ b := (le_abs_self r).trans hb
  have b0 : 0 ≤ b := r0.le.trans rb
  have m0 : ∀ θ, 0 < r * j r θ := fun θ => mul_pos r0 (D.jpos hb θ)
  have m1 : ∀ θ, 1 / (r * j r θ) ≤ X / r₀ := fun θ => by
    rw [div_le_div_iff₀ (m0 θ) h0]
    have h1 := D.lo r θ hb
    have h2 := D.jpos hb θ
    calc 1 * r₀ ≤ 1 * r := by linarith
      _ ≤ X * j r θ * r := by gcongr
      _ = _ := by ring
  have s1 : ∀ θ, |sin θ ^ n| ≤ 1 := fun θ => by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_sin_le_one θ)
  have s2 : ∀ (n : ℕ) θ θ', |sin θ ^ n - sin θ' ^ n| ≤ n * |θ - θ'| := fun n θ θ' => by
    induction n with
    | zero => simp
    | succ n ih =>
      have e : sin θ ^ (n + 1) - sin θ' ^ (n + 1) = (sin θ ^ n - sin θ' ^ n) * sin θ + sin θ' ^ n * (sin θ - sin θ') := by ring
      have l1 : |sin θ - sin θ'| ≤ |θ - θ'| := by
        have := Real.lipschitzWith_sin.dist_le_mul θ θ'
        simpa [Real.dist_eq] using this
      have l2 : |sin θ' ^ n| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_sin_le_one θ')
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      push_cast
      have := mul_le_mul ih (abs_sin_le_one θ) (abs_nonneg _) (by positivity)
      have := mul_le_mul l2 l1 (abs_nonneg _) zero_le_one
      linarith
  refine ⟨fun θ => ⟨m0 θ, m1 θ⟩, fun θ => ?_, fun θ θ' => ?_⟩
  · rw [abs_div, abs_of_pos (m0 θ)]
    refine le_trans ?_ (m1 θ)
    gcongr
    · exact (m0 θ).le
    · exact s1 θ
  · have e : sin θ ^ n / (r * j r θ) - sin θ' ^ n / (r * j r θ') =
        (sin θ ^ n - sin θ' ^ n) * (1 / (r * j r θ)) + sin θ' ^ n * (r * (j r θ' - j r θ)) * (1 / (r * j r θ) * (1 / (r * j r θ'))) := by
      have := (m0 θ).ne'; have := (m0 θ').ne'
      have := (D.jpos hb θ).ne'; have := (D.jpos hb θ').ne'
      field_simp; ring
    rw [e]
    have p1 : 0 < 1 / (r * j r θ) := one_div_pos.mpr (m0 θ)
    have p2 : 0 < 1 / (r * j r θ') := one_div_pos.mpr (m0 θ')
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos p1, abs_of_pos (mul_pos p1 p2), abs_of_pos r0]
    have t1 : |sin θ ^ n - sin θ' ^ n| * (1 / (r * j r θ)) ≤ n * |θ - θ'| * (X / r₀) :=
      mul_le_mul (s2 n θ θ') (m1 θ) p1.le (by positivity)
    have t2 : |j r θ' - j r θ| ≤ X * |θ - θ'| := by rw [abs_sub_comm θ]; exact D.jt r θ' θ hb
    have t3 : |sin θ' ^ n| * (r * |j r θ' - j r θ|) * (1 / (r * j r θ) * (1 / (r * j r θ'))) ≤
        1 * (b * (X * |θ - θ'|)) * (X / r₀ * (X / r₀)) := by
      have := s1 θ'; have := m1 θ; have := m1 θ'
      gcongr
    calc _ ≤ n * |θ - θ'| * (X / r₀) + 1 * (b * (X * |θ - θ'|)) * (X / r₀ * (X / r₀)) := add_le_add t1 t3
      _ = _ := by ring

/-- The constant of `stage1`. -/
noncomputable def K1 (n : ℕ) (X b Z B : ℝ) : ℝ := B * X * (2 * Z + (n * Z + b * X * Z ^ 2) * π) + B * ((X + b * X) * Z) * π

/-- **The mean is Lipschitz** away from the origin if `A` is bounded. -/
theorem stage1 (D : Dat Φ j X Y b) {A : ℝ → ℝ} (hA : Continuous A) {B : ℝ} (hB : ∀ ρ ∈ Icc 0 Y, |A ρ| ≤ B) (n : ℕ) {r r' r₀ : ℝ} (h0 : 0 < r₀)
    (hr : |r| ≤ b) (hr' : |r'| ≤ b) (h' : r₀ ≤ r') : |Fm Φ A n r - Fm Φ A n r'| ≤ K1 n X b (X / r₀) B * |r - r'| := by
  have X0 := D.X0
  have b0 : 0 ≤ b := (abs_nonneg _).trans hr
  have B0 : 0 ≤ B := (abs_nonneg _).trans (hB _ (D.rg r 0 hr))
  obtain ⟨m, v1, v2⟩ := vfac D n h0 h' hr'
  have cr := D.cj hr
  have cr' := D.cj hr'
  have cΦ := D.cΦ r
  have cΦ' := D.cΦ r'
  have ne : ∀ θ, r' * j r' θ ≠ 0 := fun θ => (m θ).1.ne'
  set u' : ℝ → ℝ := fun θ => A (Φ r θ) * -(r * sin θ * j r θ) - A (Φ r' θ) * -(r' * sin θ * j r' θ)
  have cu : Continuous u' := by fun_prop
  have cv : Continuous fun θ => sin θ ^ n / (r' * j r' θ) := by fun_prop (disch := exact ne)
  have crest : Continuous fun θ => A (Φ r θ) * sin θ ^ (n + 1) * ((r * j r θ - r' * j r' θ) / (r' * j r' θ)) := by fun_prop (disch := exact ne)
  have cuv : Continuous fun θ => -(u' θ * (sin θ ^ n / (r' * j r' θ))) := (cu.mul cv).neg
  have key := ibp (u := fun θ => pr A (Φ r θ) - pr A (Φ r' θ)) (u' := u') (v := fun θ => sin θ ^ n / (r' * j r' θ)) (δ := B * (X * |r - r'|)) (T := π)
    pi_pos.le (by positivity) (fun θ => ((pr_deriv hA _).comp θ (D.d r θ)).sub ((pr_deriv hA _).comp θ (D.d r' θ))) cu
    (fun θ _ => (pr_1 hA hB (D.rg r' θ hr') (D.rg r θ hr)).trans (mul_le_mul_of_nonneg_left (D.pr r r' θ hr hr') B0))
    (fun θ _ θ' _ => v2 θ θ') (fun θ _ => v1 θ)
  have e : Fm Φ A n r - Fm Φ A n r' = -(∫ θ in (0 : ℝ)..π, u' θ * (sin θ ^ n / (r' * j r' θ))) -
      ∫ θ in (0 : ℝ)..π, A (Φ r θ) * sin θ ^ (n + 1) * ((r * j r θ - r' * j r' θ) / (r' * j r' θ)) := by
    unfold Fm
    rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop), ← intervalIntegral.integral_sub
      (cuv.intervalIntegrable _ _) (crest.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have := (h0.trans_le h').ne'
    have := (D.jpos hr' θ).ne'
    simp only [u']
    field_simp
    ring
  have rest : |∫ θ in (0 : ℝ)..π, A (Φ r θ) * sin θ ^ (n + 1) * ((r * j r θ - r' * j r' θ) / (r' * j r' θ))| ≤
      B * ((X + b * X) * |r - r'| * (X / r₀)) * |π - 0| := by
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have a1 := hB _ (D.rg r θ hr)
    have a2 : |sin θ ^ (n + 1)| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_sin_le_one θ)
    have a3 : |r * j r θ - r' * j r' θ| ≤ (X + b * X) * |r - r'| := by
      have e : r * j r θ - r' * j r' θ = (r - r') * j r θ + r' * (j r θ - j r' θ) := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have := mul_le_mul_of_nonneg_left (D.hi r θ hr) (abs_nonneg (r - r'))
      have := mul_le_mul hr' (D.jr r r' θ hr hr') (abs_nonneg _) b0
      linarith
    rw [abs_div, abs_of_pos (m θ).1, div_eq_mul_one_div]
    have a4 := (m θ).2
    have p := one_div_pos.mpr (m θ).1
    calc _ ≤ B * 1 * ((X + b * X) * |r - r'| * (X / r₀)) := by gcongr
      _ = _ := by ring
  rw [sub_zero, abs_of_pos pi_pos] at rest
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_neg]
  refine (add_le_add key rest).trans (le_of_eq ?_)
  rw [K1]; ring

/-- The constant of `stage2`. -/
noncomputable def K2 (n : ℕ) (X b Z B L : ℝ) : ℝ := (B * X + 2 * L * X ^ 2) * (2 * Z + (n * Z + b * X * Z ^ 2) * π) +
  (B * ((b * X + 2 * X) * Z) + 2 * (L * X * ((b * X + X) * Z))) * π

/-- **The second differences of the mean are `O(δ²)`** away from the origin if `A` is Lipschitz in the radius. -/
theorem stage2 (D : Dat Φ j X Y b) {A : ℝ → ℝ} (hA : Continuous A) {B L : ℝ} (hB : ∀ ρ ∈ Icc 0 Y, |A ρ| ≤ B) (L0 : 0 ≤ L)
    (hL : ∀ ρ ∈ Icc 0 Y, ∀ ρ' ∈ Icc 0 Y, |A ρ - A ρ'| ≤ L * |√ρ - √ρ'|) (n : ℕ) {r δ r₀ : ℝ} (h0 : 0 < r₀) (h : r₀ ≤ r)
    (hr : |r| ≤ b) (h₁ : |r + δ| ≤ b) (h₂ : |r - δ| ≤ b) :
    |Fm Φ A n (r + δ) + Fm Φ A n (r - δ) - 2 * Fm Φ A n r| ≤ K2 n X b (X / r₀) B L * δ ^ 2 := by
  have X0 := D.X0
  have b0 : 0 ≤ b := (abs_nonneg _).trans hr
  have B0 : 0 ≤ B := (abs_nonneg _).trans (hB _ (D.rg r 0 hr))
  obtain ⟨m, v1, v2⟩ := vfac D n h0 h hr
  have c0 := D.cj hr
  have c1 := D.cj h₁
  have c2 := D.cj h₂
  have q0 := D.cΦ r
  have q1 := D.cΦ (r + δ)
  have q2 := D.cΦ (r - δ)
  have ne : ∀ θ, r * j r θ ≠ 0 := fun θ => (m θ).1.ne'
  have d1 : |r + δ - r| = |δ| := by congr 1; ring
  have d2 : |r - δ - r| = |δ| := by rw [show r - δ - r = -δ by ring, abs_neg]
  have dd : |δ| * |δ| = δ ^ 2 := by rw [← sq, sq_abs]
  set u' : ℝ → ℝ := fun θ => A (Φ (r + δ) θ) * -((r + δ) * sin θ * j (r + δ) θ) + A (Φ (r - δ) θ) * -((r - δ) * sin θ * j (r - δ) θ) -
    2 * (A (Φ r θ) * -(r * sin θ * j r θ))
  have cu : Continuous u' := by fun_prop
  have cv : Continuous fun θ => sin θ ^ n / (r * j r θ) := by fun_prop (disch := exact ne)
  have cuv : Continuous fun θ => -(u' θ * (sin θ ^ n / (r * j r θ))) := (cu.mul cv).neg
  set g : ℝ → ℝ := fun θ => A (Φ (r + δ) θ) * (((r + δ) * j (r + δ) θ - r * j r θ) / (r * j r θ)) +
    A (Φ (r - δ) θ) * (((r - δ) * j (r - δ) θ - r * j r θ) / (r * j r θ))
  have cg : Continuous fun θ => sin θ ^ (n + 1) * g θ := by simp only [g]; fun_prop (disch := exact ne)
  have key := ibp (u := fun θ => pr A (Φ (r + δ) θ) + pr A (Φ (r - δ) θ) - 2 * pr A (Φ r θ)) (u' := u') (v := fun θ => sin θ ^ n / (r * j r θ))
    (δ := (B * X + 2 * L * X ^ 2) * δ ^ 2) (T := π) pi_pos.le (by positivity)
    (fun θ => (((pr_deriv hA _).comp θ (D.d (r + δ) θ)).add ((pr_deriv hA _).comp θ (D.d (r - δ) θ))).sub
      (((pr_deriv hA _).comp θ (D.d r θ)).const_mul 2)) cu
    (fun θ _ => by
      have a1 := pr_2 hA L0 hL (D.rg r θ hr) (D.rg (r + δ) θ h₁)
      have a2 := pr_2 hA L0 hL (D.rg r θ hr) (D.rg (r - δ) θ h₂)
      have s1 := D.sr (r + δ) r θ h₁ hr
      have s2 := D.sr (r - δ) r θ h₂ hr
      have p1 := D.pr (r + δ) r θ h₁ hr
      have p2 := D.pr (r - δ) r θ h₂ hr
      rw [d1] at s1 p1
      rw [d2] at s2 p2
      have b1 : L * |√(Φ (r + δ) θ) - √(Φ r θ)| * |Φ (r + δ) θ - Φ r θ| ≤ L * (X * |δ|) * (X * |δ|) := by gcongr
      have b2 : L * |√(Φ (r - δ) θ) - √(Φ r θ)| * |Φ (r - δ) θ - Φ r θ| ≤ L * (X * |δ|) * (X * |δ|) := by gcongr
      have b3 : |A (Φ r θ) * (Φ (r + δ) θ + Φ (r - δ) θ - 2 * Φ r θ)| ≤ B * (X * δ ^ 2) := by
        rw [abs_mul]; exact mul_le_mul (hB _ (D.rg r θ hr)) (D.p2 r δ θ hr h₁ h₂) (abs_nonneg _) B0
      have e : pr A (Φ (r + δ) θ) + pr A (Φ (r - δ) θ) - 2 * pr A (Φ r θ) =
          (pr A (Φ (r + δ) θ) - pr A (Φ r θ) - A (Φ r θ) * (Φ (r + δ) θ - Φ r θ)) +
          (pr A (Φ (r - δ) θ) - pr A (Φ r θ) - A (Φ r θ) * (Φ (r - δ) θ - Φ r θ)) +
          A (Φ r θ) * (Φ (r + δ) θ + Φ (r - δ) θ - 2 * Φ r θ) := by ring
      rw [e]
      refine (abs_add_three _ _ _).trans ?_
      have e2 : L * (X * |δ|) * (X * |δ|) = L * X ^ 2 * δ ^ 2 := by rw [← dd]; ring
      linarith)
    (fun θ _ θ' _ => v2 θ θ') (fun θ _ => v1 θ)
  have e : Fm Φ A n (r + δ) + Fm Φ A n (r - δ) - 2 * Fm Φ A n r = -(∫ θ in (0 : ℝ)..π, u' θ * (sin θ ^ n / (r * j r θ))) -
      ∫ θ in (0 : ℝ)..π, sin θ ^ (n + 1) * g θ := by
    unfold Fm
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg,
      ← intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop),
      ← intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop),
      ← intervalIntegral.integral_sub (cuv.intervalIntegrable _ _) (cg.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have := (h0.trans_le h).ne'
    have := (D.jpos hr θ).ne'
    simp only [u', g]
    field_simp
    ring
  have J : ∀ s, |s| ≤ b → |s - r| = |δ| → ∀ θ, |(s * j s θ - r * j r θ) / (r * j r θ)| ≤ (b * X + X) * |δ| * (X / r₀) := fun s hs hd θ => by
    have a3 : |s * j s θ - r * j r θ| ≤ (b * X + X) * |δ| := by
      have e : s * j s θ - r * j r θ = (s - r) * j s θ + r * (j s θ - j r θ) := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, hd]
      have t1 := mul_le_mul_of_nonneg_left (D.hi s θ hs) (abs_nonneg δ)
      have t2 := D.jr s r θ hs hr
      rw [hd] at t2
      have := mul_le_mul hr t2 (abs_nonneg _) b0
      linarith
    rw [abs_div, abs_of_pos (m θ).1, div_eq_mul_one_div]
    have a4 := (m θ).2
    have p := one_div_pos.mpr (m θ).1
    gcongr
  have rest : |∫ θ in (0 : ℝ)..π, sin θ ^ (n + 1) * g θ| ≤
      ((B * ((b * X + 2 * X) * (X / r₀)) + 2 * (L * X * ((b * X + X) * (X / r₀)))) * δ ^ 2) * |π - 0| := by
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => ?_
    rw [Real.norm_eq_abs, abs_mul]
    have a2 : |sin θ ^ (n + 1)| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_sin_le_one θ)
    have eg : g θ = A (Φ r θ) * ((r * (j (r + δ) θ + j (r - δ) θ - 2 * j r θ) + δ * (j (r + δ) θ - j (r - δ) θ)) / (r * j r θ)) +
        (A (Φ (r + δ) θ) - A (Φ r θ)) * (((r + δ) * j (r + δ) θ - r * j r θ) / (r * j r θ)) +
        (A (Φ (r - δ) θ) - A (Φ r θ)) * (((r - δ) * j (r - δ) θ - r * j r θ) / (r * j r θ)) := by
      have := (h0.trans_le h).ne'
      have := (D.jpos hr θ).ne'
      simp only [g]; field_simp; ring
    have g1 : |g θ| ≤ (B * ((b * X + 2 * X) * (X / r₀)) + 2 * (L * X * ((b * X + X) * (X / r₀)))) * δ ^ 2 := by
      rw [eg]
      refine (abs_add_three _ _ _).trans ?_
      have t1 : |A (Φ r θ) * ((r * (j (r + δ) θ + j (r - δ) θ - 2 * j r θ) + δ * (j (r + δ) θ - j (r - δ) θ)) / (r * j r θ))| ≤
          B * ((b * X + 2 * X) * δ ^ 2 * (X / r₀)) := by
        have s1 : |r * (j (r + δ) θ + j (r - δ) θ - 2 * j r θ) + δ * (j (r + δ) θ - j (r - δ) θ)| ≤ (b * X + 2 * X) * δ ^ 2 := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul]
          have t1 := mul_le_mul hr (D.j2 r δ θ hr h₁ h₂) (abs_nonneg _) b0
          have t2 := D.jr (r + δ) (r - δ) θ h₁ h₂
          have t3 : |r + δ - (r - δ)| = 2 * |δ| := by rw [show r + δ - (r - δ) = 2 * δ by ring, abs_mul, abs_two]
          rw [t3] at t2
          have t4 := mul_le_mul_of_nonneg_left t2 (abs_nonneg δ)
          have t5 : |δ| * (X * (2 * |δ|)) = 2 * X * δ ^ 2 := by rw [← dd]; ring
          linarith
        rw [abs_mul, abs_div, abs_of_pos (m θ).1, div_eq_mul_one_div]
        have a4 := (m θ).2
        have p := one_div_pos.mpr (m θ).1
        have a1 := hB _ (D.rg r θ hr)
        gcongr
      have t2 : |(A (Φ (r + δ) θ) - A (Φ r θ)) * (((r + δ) * j (r + δ) θ - r * j r θ) / (r * j r θ))| ≤
          L * (X * |δ|) * ((b * X + X) * |δ| * (X / r₀)) := by
        rw [abs_mul]
        have s1 := D.sr (r + δ) r θ h₁ hr
        rw [d1] at s1
        refine mul_le_mul ((hL _ (D.rg _ θ h₁) _ (D.rg r θ hr)).trans (by gcongr)) (J _ h₁ d1 θ) (abs_nonneg _) (by positivity)
      have t3 : |(A (Φ (r - δ) θ) - A (Φ r θ)) * (((r - δ) * j (r - δ) θ - r * j r θ) / (r * j r θ))| ≤
          L * (X * |δ|) * ((b * X + X) * |δ| * (X / r₀)) := by
        rw [abs_mul]
        have s1 := D.sr (r - δ) r θ h₂ hr
        rw [d2] at s1
        refine mul_le_mul ((hL _ (D.rg _ θ h₂) _ (D.rg r θ hr)).trans (by gcongr)) (J _ h₂ d2 θ) (abs_nonneg _) (by positivity)
      have e2 : L * (X * |δ|) * ((b * X + X) * |δ| * (X / r₀)) = L * X * ((b * X + X) * (X / r₀)) * δ ^ 2 := by rw [← dd]; ring
      rw [e2] at t2 t3
      linarith
    calc _ ≤ 1 * _ := mul_le_mul a2 g1 (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  rw [sub_zero, abs_of_pos pi_pos] at rest
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_neg]
  refine (add_le_add key rest).trans (le_of_eq ?_)
  rw [K2]; ring

end RTS.CausticIbp
