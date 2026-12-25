import RTS.Collapse.UnitSpeed.UnitSpeedCoupling

/-!
# Single directions of the coupled difference (finite step, `thm:unit-speed`)

The difference `Δ` of the coupled chains satisfies `Δ' = T(Δ + (0, q))` with `q = (τ√D - ‖v‖) u`. A fixed linear function
of `(0, u)` is of order `1/√D` in mean square, and `τ√D - ‖v‖` is of order one. The products are therefore of order
`1/√D`, and `T` contracts over two steps. -/

open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

set_option linter.unusedSectionVars false

namespace RTS.SphereDirectionalSingle

open Sampler ProductStart GaussOp MidpointLaw CoordPath SphereDirectionalStep SphereDirectionalLinear SphereDirectionalAC
  SphereDirectionalPair SphereDirectionalCoupling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {h c s ζ : ℝ} {Z P R : E →L[ℝ] E}

/-- `ℓ` is bounded by `k` in the norm that belongs to `nq`. -/
def Bdd (h k : ℝ) (ℓ : E × E →L[ℝ] ℝ) : Prop := ∀ z, |ℓ z| ≤ k * √(nq h z)

theorem Bdd.sq {k : ℝ} {ℓ : E × E →L[ℝ] ℝ} (h0 : 0 < h) (h2 : h < 2) (hk : Bdd h k ℓ) (z : E × E) : ℓ z ^ 2 ≤ k ^ 2 * nq h z := by
  have n0 := nq_nonneg (ta_facts h0 h2).2.2.le z
  have := pow_le_pow_left₀ (abs_nonneg _) (hk z) 2
  rwa [sq_abs, mul_pow, sq_sqrt n0] at this

theorem nq_snd (h : ℝ) (z : E × E) : nq h ((0 : E), z.2) ≤ nq h z := by
  unfold nq; simp only [norm_zero]; nlinarith [sq_nonneg ‖z.1‖]

/-- Second moment of a linear function of the Gaussian velocity. -/
theorem gauss_lin (h0 : 0 < h) (h2 : h < 2) {ℓ : E × E →L[ℝ] ℝ} {k : ℝ} (hk : Bdd h k ℓ) :
    ∫⁻ z : E × E, ENNReal.ofReal (ℓ ((0 : E), z.2) ^ 2) ∂Pi0 E h ≤ ENNReal.ofReal (k ^ 2) := by
  obtain ⟨t0, t2, m0⟩ := ta_facts h0 h2
  obtain ⟨b, hb⟩ : ∃ b : E, ∀ v : E, ⟪b, v⟫ = ℓ ((0 : E), v) :=
    ⟨(InnerProductSpace.toDual ℝ E).symm (ℓ.comp (ContinuousLinearMap.inr ℝ E E)), fun v => by
      rw [InnerProductSpace.toDual_symm_apply]; rfl⟩
  simp only [← hb]
  rw [pi_sq]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := hk.sq h0 h2 ((0 : E), b)
  rw [← hb, real_inner_self_eq_norm_sq] at h1
  have e1 : nq h ((0 : E), b) = (1 - h ^ 2 / 4) * ‖b‖ ^ 2 := by simp [nq]
  rw [e1] at h1
  rcases (sq_nonneg ‖b‖).eq_or_lt with z | z
  · rw [← z, mul_zero]; positivity
  · have h3 : ‖b‖ ^ 2 ≤ k ^ 2 * (1 - h ^ 2 / 4) := by
      by_contra hc
      push_neg at hc
      nlinarith [mul_lt_mul_of_pos_right hc z]
    calc _ ≤ ta h ^ 2 * (k ^ 2 * (1 - h ^ 2 / 4)) := mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
      _ = k ^ 2 * (ta h ^ 2 * (1 - h ^ 2 / 4)) := by ring
      _ = _ := by rw [t2, mul_one]

/-- Second moment of a linear function of the velocity under the stationary law. -/
theorem mu_lin (A : Con h c s ζ Z P R) (e : Dir E) {μ : Measure (E × E)} [IsProbabilityMeasure μ]
    (st : Stat (Pc h c s P R e) (NN E) μ) {C₂ : ℝ} (C0 : 0 ≤ C₂) {n : ℕ}
    (hn : ∫⁻ p, ENNReal.ofReal (nq h (p.1 - p.2)) ∂(lam h c s P R e μ n) ≤ ENNReal.ofReal C₂) {ℓ : E × E →L[ℝ] ℝ} {k : ℝ}
    (hk : Bdd h k ℓ) : ∫⁻ z, ENNReal.ofReal (ℓ ((0 : E), z.2) ^ 2) ∂μ ≤ ENNReal.ofReal (2 * k ^ 2 * (1 + C₂)) := by
  have m1 : Measurable fun z : E × E => ENNReal.ofReal (ℓ ((0 : E), z.2) ^ 2) := by fun_prop
  have mn : Measurable fun p : (E × E) × (E × E) => ENNReal.ofReal (nq h (p.1 - p.2)) :=
    ENNReal.measurable_ofReal.comp ((nq_meas h).comp (measurable_fst.sub measurable_snd))
  have n0 : ∀ z : E × E, 0 ≤ nq h z := nq_nonneg (ta_facts A.h0 A.h2).2.2.le
  rw [← lam_fst A e st n m1]
  have pt : ∀ p : (E × E) × (E × E), ENNReal.ofReal (ℓ ((0 : E), p.1.2) ^ 2) ≤
      ENNReal.ofReal 2 * ENNReal.ofReal (ℓ ((0 : E), p.2.2) ^ 2) + ENNReal.ofReal (2 * k ^ 2) *
          ENNReal.ofReal (nq h (p.1 - p.2)) := fun p => by
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (mul_nonneg (by positivity) (n0 _))]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : ((0 : E), p.1.2) = ((0 : E), p.2.2) + ((0 : E), (p.1 - p.2).2) := by ext <;> simp
    have b1 := hk.sq A.h0 A.h2 ((0 : E), (p.1 - p.2).2)
    have b2 := mul_le_mul_of_nonneg_left (nq_snd h (p.1 - p.2)) (sq_nonneg k)
    rw [e1, map_add]
    nlinarith [sq_nonneg (ℓ ((0 : E), p.2.2) - ℓ ((0 : E), (p.1 - p.2).2))]
  have q2 := lam_snd A e st n (f := fun z => ENNReal.ofReal 2 * ENNReal.ofReal (ℓ ((0 : E), z.2) ^ 2)) (by fun_prop)
  refine (lintegral_mono pt).trans ?_
  rw [lintegral_add_right _ (mn.const_mul _), q2, lintegral_const_mul _ m1, lintegral_const_mul _ mn]
  refine (add_le_add (mul_le_mul_right (gauss_lin A.h0 A.h2 hk) _) (mul_le_mul_right hn _)).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

theorem ta_one (h0 : 0 < h) (h2 : h < 2) : 1 ≤ ta h ^ 2 := by
  obtain ⟨t0, t2, m0⟩ := ta_facts h0 h2
  nlinarith [sq_nonneg h, sq_nonneg (ta h)]

/-- **A linear function of the correction of the speed is of order `1/√D`.** -/
theorem q_lin [Nontrivial E] (A : Con h c s ζ Z P R) (e : Dir E) {μ : Measure (E × E)} [IsProbabilityMeasure μ]
    (st : Stat (Pc h c s P R e) (NN E) μ) {C₁ : ℝ} (C10 : 0 ≤ C₁) (hD : ∫⁻ z, ENNReal.ofReal (Dq h z.2) ∂μ ≤ ENNReal.ofReal C₁)
    {C₂ : ℝ} (C0 : 0 ≤ C₂) {n : ℕ}
    (hn : ∫⁻ p, ENNReal.ofReal (nq h (p.1 - p.2)) ∂(lam h c s P R e μ n) ≤ ENNReal.ofReal C₂) {ℓ : E × E →L[ℝ] ℝ} {k : ℝ}
    (k0 : 0 ≤ k) (hk : Bdd h k ℓ) : ∫⁻ z, ENNReal.ofReal |ℓ ((0 : E), qv h e z.2)| ∂μ ≤
      ENNReal.ofReal (k * ((ta h ^ 2 + 1) * C₁ + 2 * (1 + C₂)) / rd E) := by
  obtain ⟨t0, t2, m0⟩ := ta_facts A.h0 A.h2
  obtain ⟨d0, -⟩ := rd_facts (E := E)
  have t1 := ta_one A.h0 A.h2
  rcases k0.eq_or_lt with z | kp
  · have : ∀ v : E, ℓ ((0 : E), qv h e v) = 0 := fun v => by
      have := hk ((0 : E), qv h e v); rw [← z, zero_mul] at this; exact abs_eq_zero.mp (le_antisymm this (abs_nonneg _))
    simp [this]
  have mD := Dq_meas (E := E) h
  have pt : ∀ v : E, |ℓ ((0 : E), qv h e v)| ≤ k * (ta h ^ 2 + 1) / rd E * Dq h v + 1 / (k * rd E) * ℓ ((0 : E), v) ^ 2 :=
      fun v => by
    obtain ⟨u, hu⟩ : ∃ u, u = ℓ ((0 : E), (dir e v : E)) := ⟨_, rfl⟩
    obtain ⟨x, hx⟩ : ∃ x, x = ℓ ((0 : E), v) := ⟨_, rfl⟩
    have e1 : ℓ ((0 : E), qv h e v) = (ta h * rd E - ‖v‖) * u := by
      have : ((0 : E), qv h e v) = (ta h * rd E - ‖v‖) • ((0 : E), (dir e v : E)) := by ext <;> simp [qv]
      rw [this, map_smul, hu, smul_eq_mul]
    have e2 : ta h * rd E * u = x + ℓ ((0 : E), qv h e v) := by
      rw [hu, hx, ← map_add, ← smul_eq_mul, ← map_smul]
      congr 1
      have h1 := SphereMoments.norm_smul_dir e v
      ext
      · simp
      · simp only [Prod.smul_snd, Prod.snd_add]
        nth_rewrite 2 [← h1]; unfold qv; module
    have e3 : (ta h * rd E - ‖v‖) ^ 2 = ta h ^ 2 * Dq h v := by unfold Dq; field_simp; ring
    have b1 := hk.sq A.h0 A.h2 ((0 : E), qv h e v)
    rw [nq_qv A.h0 A.h2] at b1
    have D0 := Dq_nonneg h v
    obtain ⟨y, hy⟩ : ∃ y, y = ℓ ((0 : E), qv h e v) := ⟨_, rfl⟩
    rw [← hy] at e1 e2 b1
    rw [← hy, ← hx]
    have b2 : (rd E * u) ^ 2 ≤ 2 * x ^ 2 + 2 * (k ^ 2 * Dq h v) := by
      have : ta h ^ 2 * (rd E * u) ^ 2 = (x + y) ^ 2 := by rw [← e2]; ring
      nlinarith [sq_nonneg (x - y), sq_nonneg (rd E * u)]
    have b3 : 2 * (k * rd E) * |y| ≤ k ^ 2 * (ta h ^ 2 * Dq h v) + (rd E * u) ^ 2 := by
      rw [e1, abs_mul, ← e3, ← sq_abs (ta h * rd E - ‖v‖), ← sq_abs (rd E * u), abs_mul (rd E), abs_of_pos d0]
      nlinarith [sq_nonneg (k * |ta h * rd E - ‖v‖| - rd E * |u|)]
    have b4 : k * rd E * |y| ≤ k ^ 2 * (ta h ^ 2 + 1) * Dq h v + x ^ 2 := by
      nlinarith [mul_nonneg (sq_nonneg k) D0, mul_nonneg (mul_nonneg (sq_nonneg k) (sq_nonneg (ta h))) D0]
    have e4 : k * (ta h ^ 2 + 1) / rd E * Dq h v + 1 / (k * rd E) * x ^ 2 =
        (k ^ 2 * (ta h ^ 2 + 1) * Dq h v + x ^ 2) / (k * rd E) := by
      field_simp
    rw [e4, le_div_iff₀ (by positivity)]; linarith
  have m1 : Measurable fun z : E × E => ENNReal.ofReal (ℓ ((0 : E), z.2) ^ 2) := by fun_prop
  have m2 : Measurable fun z : E × E => ENNReal.ofReal (Dq h z.2) := by fun_prop
  have a0 : 0 ≤ k * (ta h ^ 2 + 1) / rd E := by positivity
  have a1 : 0 ≤ 1 / (k * rd E) := by positivity
  calc _ ≤ ∫⁻ z, (ENNReal.ofReal (k * (ta h ^ 2 + 1) / rd E) * ENNReal.ofReal (Dq h z.2) +
        ENNReal.ofReal (1 / (k * rd E)) * ENNReal.ofReal (ℓ ((0 : E), z.2) ^ 2)) ∂μ := by
        refine lintegral_mono fun z => ?_
        rw [← ENNReal.ofReal_mul a0, ← ENNReal.ofReal_mul a1,
          ← ENNReal.ofReal_add (mul_nonneg a0 (Dq_nonneg _ _)) (mul_nonneg a1 (sq_nonneg _))]
        exact ENNReal.ofReal_le_ofReal (pt z.2)
    _ ≤ ENNReal.ofReal (k * (ta h ^ 2 + 1) / rd E) * ENNReal.ofReal C₁ + ENNReal.ofReal (1 / (k * rd E)) *
        ENNReal.ofReal (2 * k ^ 2 * (1 + C₂)) := by
        rw [lintegral_add_left (m2.const_mul _), lintegral_const_mul _ m2, lintegral_const_mul _ m1]
        exact add_le_add (mul_le_mul_right hD _) (mul_le_mul_right (mu_lin A e st C0 hn hk) _)
    _ = _ := by
        rw [← ENNReal.ofReal_mul a0, ← ENNReal.ofReal_mul a1, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; field_simp

/-- **A fixed linear function of the coupled difference is of order `1/√D`.** -/
theorem single [Nontrivial E] (A : Con h c s ζ Z P R) (e : Dir E) {μ : Measure (E × E)} [IsProbabilityMeasure μ]
    (st : Stat (Pc h c s P R e) (NN E) μ) {C₁ : ℝ} (C10 : 0 ≤ C₁) (hD : ∫⁻ z, ENNReal.ofReal (Dq h z.2) ∂μ ≤ ENNReal.ofReal C₁)
    {C₂ : ℝ} (C0 : 0 ≤ C₂) {n₀ : ℕ}
    (hn : ∀ n ≥ n₀, ∫⁻ p, ENNReal.ofReal (nq h (p.1 - p.2)) ∂(lam h c s P R e μ n) ≤ ENNReal.ofReal C₂) {ρ : ℝ} (r0 : 0 < ρ)
    (r1 : ρ < 1) (hρ : ρ ^ 4 = th h s ζ) : ∃ n ≥ n₀, ∀ (ℓ : E × E →L[ℝ] ℝ) (k₀ k₁ : ℝ), 0 ≤ k₀ → 0 ≤ k₁ → Bdd h k₀ ℓ →
      Bdd h k₁ (ℓ.comp (T h c P)) → ∫⁻ p, ENNReal.ofReal |ℓ (p.1 - p.2)| ∂(lam h c s P R e μ n) ≤
        ENNReal.ofReal ((1 + ρ * ((ta h ^ 2 + 1) * C₁ + 2 * (1 + C₂)) / (1 - ρ)) / rd E * (k₀ + ρ⁻¹ * k₁)) := by
  obtain ⟨d0, -⟩ := rd_facts (E := E)
  obtain ⟨t0, t2, m0⟩ := ta_facts A.h0 A.h2
  have n0 : ∀ z : E × E, 0 ≤ nq h z := nq_nonneg m0.le
  have r1' : 0 < 1 - ρ := by linarith
  obtain ⟨C', hC'⟩ : ∃ C', C' = (ta h ^ 2 + 1) * C₁ + 2 * (1 + C₂) := ⟨_, rfl⟩
  have C'0 : 0 ≤ C' := by rw [hC']; positivity
  obtain ⟨K, hK⟩ : ∃ K, K = ρ * C' / (1 - ρ) / rd E := ⟨_, rfl⟩
  have K0 : 0 ≤ K := by rw [hK]; positivity
  have K1 : K - ρ * K = ρ * C' / rd E := by rw [hK]; field_simp
  have mn : Measurable fun p : (E × E) × (E × E) => ENNReal.ofReal (nq h (p.1 - p.2)) :=
    ENNReal.measurable_ofReal.comp ((nq_meas h).comp (measurable_fst.sub measurable_snd))
  have claim : ∀ (j : ℕ) (ℓ : E × E →L[ℝ] ℝ) (k₀ k₁ : ℝ), 0 ≤ k₀ → 0 ≤ k₁ → Bdd h k₀ ℓ → Bdd h k₁ (ℓ.comp (T h c P)) →
      ∫⁻ p, ENNReal.ofReal |ℓ (p.1 - p.2)| ∂(lam h c s P R e μ (n₀ + j)) ≤
        ENNReal.ofReal ((ρ ^ j * (1 + C₂) + K) * (k₀ + ρ⁻¹ * k₁)) := by
    intro j
    induction j with
    | zero =>
      intro ℓ k₀ k₁ p0 p1 b0 b1
      have := (lam_marg A e st n₀).1
      have pt : ∀ p : (E × E) × (E × E), ENNReal.ofReal |ℓ (p.1 - p.2)| ≤ ENNReal.ofReal k₀ *
          (1 + ENNReal.ofReal (nq h (p.1 - p.2))) :=
        fun p => by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (n0 _), ← ENNReal.ofReal_mul p0]
          refine ENNReal.ofReal_le_ofReal ((b0 _).trans (mul_le_mul_of_nonneg_left ?_ p0))
          rw [sqrt_le_left (by have := n0 (p.1 - p.2); positivity)]
          nlinarith [n0 (p.1 - p.2)]
      refine (lintegral_mono pt).trans ?_
      have m1 : Measurable fun p : (E × E) × (E × E) => 1 + ENNReal.ofReal (nq h (p.1 - p.2)) := measurable_const.add mn
      rw [lintegral_const_mul _ m1, lintegral_add_left measurable_const, lintegral_const, Nat.add_zero,
        measure_univ, mul_one]
      refine (mul_le_mul_right (add_le_add_right (hn n₀ le_rfl) _) _).trans ?_
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one C0, ← ENNReal.ofReal_mul p0]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [pow_zero, one_mul]
      have : 0 ≤ ρ⁻¹ * k₁ := by positivity
      nlinarith [mul_nonneg K0 p0, mul_nonneg K0 this, mul_nonneg C0 this]
    | succ j ih =>
      intro ℓ k₀ k₁ p0 p1 b0 b1
      have b2 : Bdd h (ρ ^ 2 * k₀) ((ℓ.comp (T h c P)).comp (T h c P)) := fun z => by
        have q1 := two_steps A.D A.h0 A.h2 A.c0 A.s0 A.cs A.z0 A.z z
        have q2 := b0 (T h c P (T h c P z))
        have q3 : √(nq h (T h c P (T h c P z))) ≤ ρ ^ 2 * √(nq h z) := by
          rw [sqrt_le_left (by positivity), mul_pow, sq_sqrt (n0 z), ← pow_mul]
          simpa [hρ] using q1
        calc _ ≤ k₀ * √(nq h (T h c P (T h c P z))) := q2
          _ ≤ k₀ * (ρ ^ 2 * √(nq h z)) := mul_le_mul_of_nonneg_left q3 p0
          _ = _ := by ring
      have I1 := ih (ℓ.comp (T h c P)) k₁ (ρ ^ 2 * k₀) p1 (by positivity) b1 b2
      have I2 := q_lin A e st C10 hD C0 (hn (n₀ + j) (Nat.le_add_right _ _)) p1 b1
      rw [← hC'] at I2
      have mq : Measurable fun z : E × E => ENNReal.ofReal |(ℓ.comp (T h c P)) ((0 : E), qv h e z.2)| := by
        have : Measurable fun v : E => qv h e v := by
          unfold qv
          exact ((measurable_const.sub measurable_norm).smul (measurable_subtype_coe.comp (dir_meas e)))
        have m3 : Measurable fun z : E × E => ((0 : E), qv h e z.2) := measurable_const.prodMk (this.comp measurable_snd)
        exact ENNReal.measurable_ofReal.comp ((ℓ.comp (T h c P)).continuous.measurable.comp m3).abs
      have ml : ∀ ℓ : E × E →L[ℝ] ℝ, Measurable fun p : (E × E) × (E × E) => ENNReal.ofReal |ℓ (p.1 - p.2)| := fun ℓ =>
        ENNReal.measurable_ofReal.comp (ℓ.continuous.measurable.comp (measurable_fst.sub measurable_snd)).abs
      have q := lam_fst A e st (n₀ + j) mq
      have l : ∫⁻ p, ENNReal.ofReal |ℓ (p.1 - p.2)| ∂(lam h c s P R e μ (n₀ + j + 1)) ≤
          ∫⁻ p, (ENNReal.ofReal |(ℓ.comp (T h c P)) (p.1 - p.2)| + ENNReal.ofReal |(ℓ.comp (T h c P)) ((0 : E), qv h e p.1.2)|)
            ∂(lam h c s P R e μ (n₀ + j)) := by
        refine (lam_succ A e st (n₀ + j) (ml ℓ)).trans_le (lintegral_mono fun p => ?_)
        refine Op_le (Φ := both (Pc h c s P R e) (Pg h c s P R)) (f := fun p => ENNReal.ofReal |ℓ (p.1 - p.2)|) fun ω => ?_
        rw [diff, map_add, map_add, ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (abs_add_le _ _)
      refine l.trans ?_
      rw [lintegral_add_left (ml _), q]
      refine (add_le_add I1 I2).trans ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal (le_of_sub_nonneg ?_)
      have e1 : (ρ ^ (j + 1) * (1 + C₂) + K) * (k₀ + ρ⁻¹ * k₁) - ((ρ ^ j * (1 + C₂) + K) * (k₁ + ρ⁻¹ * (ρ ^ 2 * k₀)) + k₁ *
          C' / rd E) =
          (K - ρ * K) * (k₀ + ρ⁻¹ * k₁) - k₁ * C' / rd E := by field_simp; ring
      rw [e1, K1]
      have e2 : ρ * C' / rd E * (k₀ + ρ⁻¹ * k₁) - k₁ * C' / rd E = ρ * C' / rd E * k₀ := by field_simp; ring
      rw [e2]; positivity
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < 1 / (rd E * (1 + C₂))) r1
  refine ⟨n₀ + j, Nat.le_add_right _ _, fun ℓ k₀ k₁ p0 p1 b0 b1 =>
      (claim j ℓ k₀ k₁ p0 p1 b0 b1).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have h1 : ρ ^ j * (1 + C₂) ≤ 1 / rd E := by
    have := mul_le_mul_of_nonneg_right hj.le (by positivity : 0 ≤ 1 + C₂)
    refine this.trans (le_of_eq ?_); field_simp
  rw [hK, ← hC', add_div]; linarith

end RTS.SphereDirectionalSingle
