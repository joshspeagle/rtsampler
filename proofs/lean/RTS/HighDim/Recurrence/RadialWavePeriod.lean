import RTS.HighDim.Recurrence.PerturbedOscillatorZeros
import RTS.HighDim.Recurrence.RadialOrbitalUnits

/-!
# The radial motion as a wave, and its period near the circular orbit (paper: `res:recurrence`)

`wave` gives the hypotheses of `LargeWave.Wave` for the flow of a radial target. `period_near` compares the least period `T` in
orbital units with the period `2π/w` of the linear motion: `|2π/w - T| |Q₀| ≤ C A³` for a start of size `A ≤ a₁`.
-/

open Real Set Filter
open scoped RealInnerProductSpace Topology

namespace RTS.LargeSwing

open Sampler FlowMap FlowInvariance FlowRadial LargePeriod LargeWave LargeHill LargeCenter LargeReturn

section flow
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {g g' : ℝ → ℝ} {c : ℝ}
variable (dg : ∀ r, HasDerivAt g (g' r) r) (hg' : LocallyLipschitz g')
include dg hg'

/-- At an equilibrium the motion of `(R, q)` is constant. -/
theorem still {z : Phase E} (h0 : ⟪z.1, (z.2 : E)⟫ = 0) (h1 : acq c g' z = 0) (t : ℝ) : Rq (fl c g' t z) = Rq z := by
  refine unique_global (lip_planar c hg') (γ := fun t => Rq (fl c g' t z)) (γ' := fun _ => Rq z) (fun t => ?_) (fun t => ?_)
    (by simp only [fl_zero hg']) t
  · obtain ⟨h1, h2⟩ := fl_deriv (c := c) dg hg' z t
    exact h1.prodMk h2
  · have e : planar c g' (Rq z) = 0 := by
      simp only [planar, Rq]
      refine Prod.ext (by simp [h0]) ?_
      exact h1
    rw [e]; exact hasDerivAt_const _ _

/-- If there are arbitrarily small periods, the motion is constant. -/
theorem still_of_small {z : Phase E} (hz : (pers c g' z).Nonempty) (h : sInf (pers c g' z) = 0) (t : ℝ) :
    Rq (fl c g' t z) = Rq z := by
  have ck : Continuous fun t => Rq (fl c g' t z) := (Rq_cont hg').comp (by fun_prop : Continuous fun t : ℝ => (t, z))
  have cl : IsClosed {t : ℝ | Rq (fl c g' t z) = Rq z} := isClosed_eq ck continuous_const
  let G : AddSubgroup ℝ :=
    { carrier := {t : ℝ | Rq (fl c g' t z) = Rq z}
      add_mem' := fun {a b} ha hb => by
        simp only [mem_setOf_eq] at ha hb ⊢
        rw [per_all dg hg' hb]; exact ha
      zero_mem' := by simp only [mem_setOf_eq, fl_zero hg']
      neg_mem' := fun {a} ha => by
        simp only [mem_setOf_eq] at ha ⊢
        have := per_all dg hg' ha (-a)
        rw [neg_add_cancel, fl_zero hg'] at this
        exact this.symm }
  have dG : Dense (G : Set ℝ) := AddSubgroup.dense_of_not_isolated_zero G fun ε hε => by
    obtain ⟨t, ht, h1⟩ := exists_lt_of_csInf_lt hz (h ▸ hε : sInf (pers c g' z) < ε)
    exact ⟨t, ht.2, ht.1, h1⟩
  exact (closure_minimal (s := (G : Set ℝ)) (fun t ht => ht) cl) (dG t)

/-- **The radial motion as a wave.** `x` is not parallel to `u` and the start is not an equilibrium. -/
theorem wave (hm : MonotoneOn g' (Ici 0)) {r₁ : ℝ} (h1 : 0 ≤ r₁) (hr₁ : 0 < g' r₁) (hc : 0 < c) {z : Phase E}
    (hz : 0 < ‖z.1‖ ^ 2 - ⟪z.1, (z.2 : E)⟫ ^ 2) (hn : ¬(⟪z.1, (z.2 : E)⟫ = 0 ∧ acq c g' z = 0)) :
    Wave (fun t => ‖(fl c g' t z).1‖ ^ 2) (fun t => ⟪(fl c g' t z).1, ((fl c g' t z).2 : E)⟫)
      (fun t => acq c g' (fl c g' t z)) (period c g' z) := by
  obtain ⟨P, P0, hP⟩ := periodic_orbit dg hg' hm h1 hr₁ hc hz
  have ne : (pers c g' z).Nonempty := ⟨P, P0, by have := hP 0; rwa [zero_add, fl_zero hg'] at this⟩
  have dR := fun t => (fl_deriv (c := c) dg hg' z t).1
  have dq := fun t => (fl_deriv (c := c) dg hg' z t).2
  refine ⟨dR, dq, fun s t hst => ?_, fun t => by positivity, ?_, fun t₀ h0 => fl_symm dg hg' z h0, period_pos z, fun t => ?_,
      fun L L0 hL => ?_⟩
  · -- `q'` decreases with `R`
    have inv := fl_inv (c := c) dg hg' z
    obtain ⟨I, hI⟩ : ∃ I, I = (‖z.1‖ ^ 2 - ⟪z.1, (z.2 : E)⟫ ^ 2) * exp (-(2 * c * g (‖z.1‖ ^ 2))) := ⟨_, rfl⟩
    have I0 : 0 < I := by rw [hI]; positivity
    have e : ∀ t, acq c g' (fl c g' t z) =
        1 - 2 * c * I * (g' (‖(fl c g' t z).1‖ ^ 2) * exp (2 * c * g (‖(fl c g' t z).1‖ ^ 2))) := fun t => by
      have := inv t
      rw [← hI] at this
      rw [acq, this]; ring
    have m := mul_le_mul_of_nonneg_left (mono_prod dg hm hc.le (sq_nonneg _) hst) (by positivity : 0 ≤ 2 * c * I)
    simp only [e]; linarith
  · -- bounded
    have cR : Continuous fun t => ‖(fl c g' t z).1‖ ^ 2 := continuous_iff_continuousAt.mpr fun t => (dR t).continuousAt
    have p : Function.Periodic (fun t => ‖(fl c g' t z).1‖ ^ 2) P := fun t => congrArg Prod.fst (hP t)
    obtain ⟨B, hB⟩ := (p.isBounded_of_continuous P0.ne' cR).exists_norm_le
    exact ⟨B, fun t => hB _ (mem_range_self t)⟩
  · have := period_per dg hg' ne t
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  · have hL' : L ∈ pers c g' z := ⟨L0, by
      obtain ⟨a, b⟩ := hL 0
      rw [zero_add, fl_zero hg'] at a b
      exact Prod.ext a b⟩
    unfold period
    split_ifs with h
    · exfalso
      have k := still_of_small dg hg' ne h
      apply hn
      have k1 : ∀ t, ‖(fl c g' t z).1‖ ^ 2 = ‖z.1‖ ^ 2 := fun t => congrArg Prod.fst (k t)
      have k2 : ∀ t, ⟪(fl c g' t z).1, ((fl c g' t z).2 : E)⟫ = ⟪z.1, (z.2 : E)⟫ := fun t => congrArg Prod.snd (k t)
      have a := dR 0
      have b := dq 0
      simp only [k1] at a
      simp only [k2] at b
      have a' := a.unique (hasDerivAt_const _ _)
      have b' := b.unique (hasDerivAt_const _ _)
      rw [fl_zero hg'] at a' b'
      exact ⟨by linarith, b'⟩
    · exact csInf_le (pers_bdd z) hL'

end flow

/-- A wave in units in which the time is divided by `s` and `R` by `s²`. -/
theorem scale {R q a : ℝ → ℝ} {T : ℝ} (h : Wave R q a T) {s : ℝ} (hs : 0 < s) :
    Wave (fun θ => R (s * θ) / s ^ 2) (fun θ => q (s * θ) / s) (fun θ => a (s * θ)) (T / s) where
  dR θ := by
    have l : HasDerivAt (fun θ => s * θ) s θ := by simpa using (hasDerivAt_id' θ).const_mul s
    refine (((h.dR (s * θ)).comp θ l).div_const (s ^ 2)).congr_deriv ?_
    field_simp
  dq θ := by
    have l : HasDerivAt (fun θ => s * θ) s θ := by simpa using (hasDerivAt_id' θ).const_mul s
    refine (((h.dq (s * θ)).comp θ l).div_const s).congr_deriv ?_
    field_simp
  mono θ η hh := h.mono _ _ (by rwa [div_le_div_iff_of_pos_right (by positivity)] at hh)
  nonneg θ := div_nonneg (h.nonneg _) (by positivity)
  bdd := by
    obtain ⟨B, hB⟩ := h.bdd
    refine ⟨B / s ^ 2, fun θ => ?_⟩
    rw [abs_div, abs_of_pos (by positivity : 0 < s ^ 2)]
    exact div_le_div_of_nonneg_right (hB _) (by positivity)
  symm θ₀ h0 θ := by
    obtain ⟨a, b⟩ := h.symm (s * θ₀) ((div_eq_zero_iff.mp h0).resolve_right hs.ne') (s * θ)
    simp only [mul_add, mul_sub]
    rw [a, b]; exact ⟨rfl, neg_div _ _⟩
  pos := div_pos h.pos hs
  per θ := by
    have e : s * (θ + T / s) = s * θ + T := by field_simp
    obtain ⟨a, b⟩ := h.per (s * θ)
    simp only [e]
    rw [a, b]; exact ⟨rfl, rfl⟩
  least L L0 hL := by
    rw [div_le_iff₀ hs]
    refine h.least _ (by positivity) fun t => ?_
    obtain ⟨a, b⟩ := hL (t / s)
    have e : s * (t / s + L) = t + L * s := by field_simp
    have e2 : s * (t / s) = t := by field_simp
    simp only [e, e2] at a b
    exact ⟨(div_left_inj' (by positivity)).mp a, (div_left_inj' hs.ne').mp b⟩

/-- The derivatives of the coefficients near the circular orbit. -/
structure Loc' (h k h' k' : ℝ → ℝ) (w C₄ r₄ : ℝ) : Prop where
  hr : 0 < r₄
  hC : 0 ≤ C₄
  dh : ∀ y, |y| ≤ r₄ → HasDerivAt h (h' y) y
  dk : ∀ y, |y| ≤ r₄ → HasDerivAt k (k' y) y
  h1 : ∀ y, |y| ≤ r₄ → |h' y - w ^ 2 / 2| ≤ C₄ * |y|
  k1 : ∀ y, |y| ≤ r₄ → |k' y| ≤ C₄

variable {h k h' k' : ℝ → ℝ} {w b₂ k₀ C₃ r₀ C₄ r₄ : ℝ}

/-- `Q'` and the frequency of `Q'' = -Ω Q` for a motion of size `a`. -/
theorem freq (H : Loc h k w b₂ k₀ C₃ r₀) (H' : Loc' h k h' k' w C₄ r₄) : ∃ K ≥ 1,
    ∀ {a ν y Q : ℝ}, 0 ≤ a → a ≤ 1 → a ≤ r₀ → a ≤ r₄ →
    0 ≤ ν → ν ≤ a ^ 2 → |y| ≤ a → |Q| ≤ a → |1 - (1 + ν) * (h y - k y * Q ^ 2)| ≤ K * a ∧
      |2 * (1 + ν) * (h' y - k' y * Q ^ 2 - k y * (1 - (1 + ν) * (h y - k y * Q ^ 2))) - w ^ 2| ≤ K * a := by
  have hw := H.hw
  have C30 := H.hC
  have C40 := H'.hC
  obtain ⟨C₆, hC₆⟩ : ∃ C₆, C₆ = 4 * C₃ + w ^ 2 / 2 + 2 * |b₂| + 2 * |k₀| + 1 := ⟨_, rfl⟩
  have C60 : 0 < C₆ := by rw [hC₆]; positivity
  obtain ⟨K₁, hK₁⟩ : ∃ K₁, K₁ = C₆ + w ^ 2 / 2 := ⟨_, rfl⟩
  have K10 : 0 < K₁ := by rw [hK₁]; positivity
  have p1 : 0 ≤ (|k₀| + C₃) * K₁ := by positivity
  have w0 : 0 ≤ w ^ 2 := sq_nonneg w
  refine ⟨1 + K₁ + 4 * (2 * C₄ + (|k₀| + C₃) * K₁) + w ^ 2, by linarith, fun {a ν y Q} a0 a1 ar ar4 ν0 νa hy hQ => ?_⟩
  have a2 : a ^ 2 ≤ a := by nlinarith
  have nb := (nl_bound H a0 a1 ar ν0 νa hy hQ).2
  rw [← hC₆] at nb
  obtain ⟨V, hV⟩ : ∃ V, V = 1 - (1 + ν) * (h y - k y * Q ^ 2) := ⟨_, rfl⟩
  have Vb : |V| ≤ K₁ * a := by
    have e : V = nl h k w ν y Q + -(w ^ 2 / 2 * y) := by rw [hV, nl]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ w ^ 2 / 2)]
    have h1 : C₆ * a ^ 2 ≤ C₆ * a := mul_le_mul_of_nonneg_left a2 C60.le
    have h2 : w ^ 2 / 2 * |y| ≤ w ^ 2 / 2 * a := mul_le_mul_of_nonneg_left hy (by positivity)
    rw [hK₁]; linarith
  rw [← hV]
  refine ⟨Vb.trans (mul_le_mul_of_nonneg_right (by linarith) a0), ?_⟩
  have q2 : Q ^ 2 ≤ a := by
    have : Q ^ 2 ≤ a ^ 2 := by rw [← sq_abs Q]; exact pow_le_pow_left₀ (abs_nonneg _) hQ 2
    linarith
  have t1 : |h' y - w ^ 2 / 2| ≤ C₄ * a := (H'.h1 y (hy.trans ar4)).trans (mul_le_mul_of_nonneg_left hy C40)
  have t2 : |k' y * Q ^ 2| ≤ C₄ * a := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg Q)]; exact mul_le_mul (H'.k1 y (hy.trans ar4)) q2 (sq_nonneg _) C40
  have t3 : |k y * V| ≤ (|k₀| + C₃) * (K₁ * a) := by
    rw [abs_mul]
    refine mul_le_mul ?_ Vb (abs_nonneg _) (by positivity)
    have h1 := H.k1 y (hy.trans ar)
    have h2 : |k y| ≤ |k y - k₀| + |k₀| := by have := abs_add_le (k y - k₀) k₀; rwa [sub_add_cancel] at this
    have h3 : C₃ * |y| ≤ C₃ := by have := mul_le_mul_of_nonneg_left (hy.trans a1) C30; linarith
    linarith
  obtain ⟨X, hX⟩ : ∃ X, X = (h' y - w ^ 2 / 2) - k' y * Q ^ 2 - k y * V := ⟨_, rfl⟩
  have Xb : |X| ≤ 2 * (C₄ * a) + (|k₀| + C₃) * (K₁ * a) := by
    rw [hX]; exact (abs_sub _ _).trans (by have := abs_sub (h' y - w ^ 2 / 2) (k' y * Q ^ 2); linarith)
  have e : 2 * (1 + ν) * (h' y - k' y * Q ^ 2 - k y * V) - w ^ 2 = 2 * (1 + ν) * X + ν * w ^ 2 := by rw [hX]; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have ν1 : ν ≤ a := νa.trans a2
  have s1 : |2 * (1 + ν) * X| ≤ 4 * (2 * (C₄ * a) + (|k₀| + C₃) * (K₁ * a)) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (1 + ν))]
    exact mul_le_mul (by linarith) Xb (abs_nonneg _) (by norm_num)
  have s2 : |ν * w ^ 2| ≤ a * w ^ 2 := by
    rw [abs_of_nonneg (by positivity)]; exact mul_le_mul_of_nonneg_right ν1 w0
  have s3 : 0 ≤ K₁ * a := by positivity
  linarith

/-- **The period near the circular orbit.** For a start of size `A ≤ a₁` that is not an equilibrium, the whole orbit has the size
`C A`, and the least period `T` satisfies `|2π/w - T| ≤ C A` and `|2π/w - T| |Q₀| ≤ C A³`. -/
theorem period_near (H : Loc h k w b₂ k₀ C₃ r₀) (H' : Loc' h k h' k' w C₄ r₄) : ∃ C ≥ 1, ∃ a₁ > 0,
    ∀ (ν A ρ T : ℝ) (y Q a : ℝ → ℝ), 0 ≤ ν → 0 < A → A ≤ a₁ → ν ≤ A ^ 2 → Sol h k ν y Q → Wave (fun θ => y θ + ρ) Q a T →
      ¬(Q 0 = 0 ∧ a 0 = 0) → |y 0| ≤ A → |Q 0| ≤ A →
        (∀ θ, |y θ| ≤ C * A ∧ |Q θ| ≤ C * A) ∧ |2 * π / w - T| ≤ C * A ∧ |2 * π / w - T| * |Q 0| ≤ C * A ^ 3 := by
  have hw := H.hw
  have πp := pi_pos
  have Θ0 : 0 ≤ 4 * π / w := by positivity
  obtain ⟨C, C1, a₁, a₁0, st⟩ := stay H Θ0
  obtain ⟨C₇, C71, a₇, a₇0, rt⟩ := returns H le_rfl
  obtain ⟨K, K1, fr⟩ := freq H H'
  have C0 : 0 < C := by linarith
  have K0 : 0 < K := by linarith
  have r4 := H'.hr
  obtain ⟨P, hP⟩ : ∃ P, P = 16 * π ^ 2 / w ^ 3 * (K * C) := ⟨_, rfl⟩
  have P0 : 0 < P := by rw [hP]; positivity
  have q0 : 0 ≤ K * C * P ^ 2 := by positivity
  refine ⟨C + P + C₇ + K * C * P ^ 2, by linarith,
    min (min a₁ a₇) (min (r₄ / C) (w ^ 2 / (96 * π * (K * C)))), by positivity,
    fun ν A ρ T y Q a ν0 A0 hA νA S W ne y0 Q0 => ?_⟩
  have A1 : A ≤ a₁ := hA.trans ((min_le_left _ _).trans (min_le_left _ _))
  have A7 : A ≤ a₇ := hA.trans ((min_le_left _ _).trans (min_le_right _ _))
  have A4 : C * A ≤ r₄ := by
    have := hA.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ C0] at this; linarith
  have Aw : K * (C * A) * (96 * π) ≤ w ^ 2 := by
    have := hA.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at this; linarith
  obtain ⟨b1, br, size⟩ := st ν A y Q ν0 A0 A1 νA S y0 Q0
  have CA : 0 ≤ C * A := by positivity
  have νC : ν ≤ (C * A) ^ 2 := by
    rw [mul_pow]
    have : 1 ≤ C ^ 2 := one_le_pow₀ C1
    nlinarith [sq_nonneg A]
  obtain ⟨V, hV⟩ : ∃ V : ℝ → ℝ, V = fun θ => 1 - (1 + ν) * (h (y θ) - k (y θ) * Q θ ^ 2) := ⟨_, rfl⟩
  have Vθ : ∀ θ, V θ = 1 - (1 + ν) * (h (y θ) - k (y θ) * Q θ ^ 2) := fun θ => by rw [hV]
  have dQ : ∀ θ, HasDerivAt Q (V θ) θ := fun θ => by rw [Vθ]; exact S.dQ θ
  obtain ⟨Ω, hΩ⟩ : ∃ Ω : ℝ → ℝ, Ω = fun θ => 2 * (1 + ν) * (h' (y θ) - k' (y θ) * Q θ ^ 2 - k (y θ) * V θ) := ⟨_, rfl⟩
  have dV : ∀ θ ∈ Icc 0 (4 * π / w), HasDerivAt V (-(Ω θ * Q θ)) θ := fun θ hθ => by
    have sy := ((size θ hθ).1.trans A4)
    have d1 := (H'.dh _ sy).comp θ (S.dy θ)
    have d2 := (H'.dk _ sy).comp θ (S.dy θ)
    have := ((d1.sub (d2.mul ((dQ θ).pow 2))).const_mul (1 + ν)).const_sub 1
    rw [hV]
    refine this.congr_deriv ?_
    rw [hΩ]; simp only [Function.comp_apply, Pi.pow_apply]; push_cast; ring
  have fb : ∀ θ ∈ Icc 0 (4 * π / w), |V θ| ≤ K * (C * A) ∧ |Ω θ - w ^ 2| ≤ K * (C * A) := fun θ hθ => by
    have := fr CA b1 br A4 ν0 νC (size θ hθ).1 (size θ hθ).2
    rw [hΩ]; simp only [Vθ]; exact this
  have rpos : 0 < r2 w Q V 0 := by
    have a0 : a 0 = V 0 := (W.dq 0).unique (dQ 0)
    rw [a0] at ne
    unfold r2
    rcases not_and_or.mp ne with h | h <;> positivity
  obtain ⟨t₀, -, L, L0, Ld, z0, z1, nz⟩ := hill hw (by positivity) Aw dQ dV (fun θ hθ => (fb θ hθ).2) rpos
  have TL : T = 2 * L := two W L0 z0 z1 nz
  have Td : |2 * π / w - T| ≤ P * A := by
    have e : 2 * π / w - T = -(2 * (L - π / w)) := by rw [TL]; ring
    rw [e, abs_neg, abs_mul, abs_two, hP]
    calc 2 * |L - π / w| ≤ 2 * (8 * π ^ 2 / w ^ 3 * (K * (C * A))) := by gcongr
      _ = _ := by ring
  have T4 : T ≤ 4 * π / w := by
    have h1 : |L - π / w| ≤ π / w := by
      refine Ld.trans ?_
      have : 8 * π ^ 2 / w ^ 3 * (K * (C * A)) = K * (C * A) * (96 * π) / w ^ 2 * (π / w / 12) := by field_simp; ring
      rw [this]
      calc _ ≤ 1 * (π / w / 12) := by gcongr; rw [div_le_one (by positivity)]; exact Aw
        _ ≤ _ := by
          have : 0 < π / w := by positivity
          linarith
    have := (abs_le.mp h1).2
    have e : 4 * π / w = 4 * (π / w) := by ring
    rw [TL, e]; linarith
  -- the whole orbit
  have py : Function.Periodic y T := fun θ => by have := (W.per θ).1; linarith
  have pQ : Function.Periodic Q T := fun θ => (W.per θ).2
  have sy : ∀ θ, |y θ| ≤ C * A := fun θ => by
    obtain ⟨η, hη, e⟩ := py.exists_mem_Ico₀ W.pos θ
    rw [e]; exact (size η ⟨hη.1, hη.2.le.trans T4⟩).1
  have sQ : ∀ θ, |Q θ| ≤ C * A := fun θ => by
    obtain ⟨η, hη, e⟩ := pQ.exists_mem_Ico₀ W.pos θ
    rw [e]; exact (size η ⟨hη.1, hη.2.le.trans T4⟩).2
  have sV : ∀ θ, |V θ| ≤ K * (C * A) := fun θ => by
    rw [Vθ]; exact (fr CA b1 br A4 ν0 νC (sy θ) (sQ θ)).1
  refine ⟨fun θ => ⟨(sy θ).trans ?_, (sQ θ).trans ?_⟩, Td.trans ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_right (by linarith) A0.le
  · exact mul_le_mul_of_nonneg_right (by linarith) A0.le
  · exact mul_le_mul_of_nonneg_right (by linarith) A0.le
  -- the return
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 2 * π / w - T := ⟨_, rfl⟩
  rw [← hδ] at Td ⊢
  have r := (rt ν A y Q ν0 A0 A7 νA S y0 Q0).2
  have s0 := LargeRadialLocal.step (f := fun s => Q s - Q 0) (f' := V) (r := |δ|) (C := K * (C * A)) (n := 0) (by positivity)
    (fun s _ => (dQ s).sub_const _) (fun s _ => by rw [pow_zero, mul_one]; exact sV s) (sub_self _)
  have s1 := LargeRadialLocal.step (f := fun s => y (T + s) - y T - 2 * Q 0 * s) (f' := fun s => 2 * (Q s - Q 0)) (r := |δ|)
    (C := 2 * (K * (C * A))) (n := 1) (by positivity) (fun s _ => by
      have d := (S.dy (T + s)).comp_const_add T s
      refine ((d.sub_const _).sub ((hasDerivAt_id' s).const_mul (2 * Q 0))).congr_deriv ?_
      rw [add_comm T s, pQ s]; ring) (fun s hs => by
      have := s0 s hs
      rw [abs_mul, abs_two]; rw [zero_add] at this; linarith) (by simp) δ le_rfl
  have e1 : T + δ = 2 * π / w := by rw [hδ]; ring
  have e2 : y T = y 0 := by have := py 0; rwa [zero_add] at this
  simp only [e1, e2] at s1
  have d2 : |δ| ^ 2 ≤ (P * A) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) Td 2
  have m : 2 * (|δ| * |Q 0|) ≤ C₇ * A ^ 3 + 2 * (K * (C * A)) * (P * A) ^ 2 := by
    have e3 : 2 * (|δ| * |Q 0|) = |2 * Q 0 * δ| := by rw [abs_mul, abs_mul, abs_two]; ring
    have e4 : 2 * Q 0 * δ = (y (2 * π / w) - y 0) - (y (2 * π / w) - y 0 - 2 * Q 0 * δ) := by ring
    rw [e3, e4]
    exact (abs_sub _ _).trans (add_le_add r (s1.trans (mul_le_mul_of_nonneg_left d2 (by positivity))))
  have A3 : 0 < A ^ 3 := by positivity
  have fin : 2 * (|δ| * |Q 0|) ≤ 2 * ((C + P + C₇ + K * C * P ^ 2) * A ^ 3) := by
    refine m.trans ?_
    calc C₇ * A ^ 3 + 2 * (K * (C * A)) * (P * A) ^ 2 = (C₇ + 2 * (K * C * P ^ 2)) * A ^ 3 := by ring
      _ ≤ 2 * (C + P + C₇ + K * C * P ^ 2) * A ^ 3 := mul_le_mul_of_nonneg_right (by linarith) A3.le
      _ = _ := by ring
  linarith

end RTS.LargeSwing
