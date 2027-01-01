import RTS.Directional.StepRule.VelocityUnderStepRule
import RTS.Directional.NoiseLimit.NoiseLimitMatrix
import RTS.Directional.StepRule.MeasuredStepRule

/-!
# The bounds of the step rule for any curvature and any thresholds (paper: `thm:warm-up`)

`z` bounds the mean covariance of the kick noise, `g` bounds `h² H`, and `r tanh (γ h / 2)` bounds the mean excess of the largest eigenvalue
of a half estimate over the cut `3/2`. The limit of the second moments of `x - m` lies between `lo z g` and `up z g r` times `H⁻¹`, and the
limit of the second moment of `b · v` between `lo z g` and `up z g r / uu z g` times `|b|²` (`keeps`). The numbers of `thm:step-rule` belong
to `z = 0.4`, `g = 0.16` and `r = 0.41`.

* `band`: **the bounds under one condition on noise and curvature together**, `(19/16) E X̂ + h² H ≼ q I`, and with a cap that may remove a
  share of the capped noise. `keeps` and `SafeStep.Safe.keeps` are cases of it.
* `half_step`, `means_sq`: the means of the linear functions of `(x - m, v)` decay geometrically.
-/

open MeasureTheory ProbabilityTheory Finset Real
open RTS.CutSharp RTS.AlgoTwo RTS.NoiseLimit RTS.NfxForm RTS.DampCov RTS.DampLimit
open scoped RealInnerProductSpace

namespace RTS.WarmBounds

/-- `1 - q / 4`, where `q = 19/16 z + g` bounds the noise and the curvature of a step. -/
noncomputable def uu (z g : ℝ) : ℝ := 1 - (19 / 16 * z + g) / 4

/-- The factor in the lower bound. -/
noncomputable def lo (z g : ℝ) : ℝ := min (uu z g) 0.94

/-- The factor in the upper bound. -/
noncomputable def up (z g r : ℝ) : ℝ := max (1.1875 - 0.2645 / uu z g)⁻¹ (1 + r / (4 * uu z g ^ 2))

variable {z g r : ℝ}

theorem uu_ge (q3 : 19 / 16 * z + g ≤ 3) : 1 / 4 ≤ uu z g := by unfold uu; linarith

theorem uu_le (z0 : 0 ≤ z) (g0 : 0 ≤ g) : uu z g ≤ 1 := by unfold uu; linarith

theorem den {u : ℝ} (u1 : 1 / 4 ≤ u) : 0 < 1.1875 - 0.2645 / u := by
  have : 0.2645 / u ≤ 0.2645 / (1 / 4) := by gcongr
  norm_num at this ⊢
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} {R : Ω → E →L[ℝ] E} {v : Ω → E} {H : E →L[ℝ] E} {m : E} {h γ q t L a : ℝ}

/-- The statement about the velocity for a family of laws `F X k`, the law after `k` steps from the start `X`: the second moment
of `b · v` converges geometrically to a number between `a` and `c` times `|b|²`. -/
def Speed (m : E) (F : Measure (E × E) → ℕ → Measure (E × E)) (a c : ℝ) : Prop :=
  ∃ Θ : E → ℝ, (∀ b, a * ‖b‖ ^ 2 ≤ Θ b ∧ Θ b ≤ c * ‖b‖ ^ 2) ∧
    ∀ X : Measure (E × E), Fin2 m X → ∃ C ρ, 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ k b,
      |∫ w, ⟪b, w.2⟫ ^ 2 ∂F X k - Θ b| ≤ C * ρ ^ k * ‖b‖ ^ 2

/-- Both statements of `thm:step-rule`(ii) for a family of laws. The positions have second moments between `a` and `b` times
`H⁻¹` in the limit, and the velocities between `a` and `c` times the identity. -/
def Keeps (m : E) (H : E →L[ℝ] E) (F : Measure (E × E) → ℕ → Measure (E × E)) (a b c : ℝ) : Prop :=
  Range m H F a b ∧ Speed m F a c

/-- What the refresh pays for is not negative, so the upper factor `a` is at least one. -/
theorem one_le_up (h0 : 0 < h) (hγ : 0 < γ) (q4 : q < 4) (L0 : 0 ≤ L)
    (hL : L ≤ 4 * (1 - q / 4) ^ 2 * (a - 1) * tanh (γ * h / 2)) : 1 ≤ a := by
  have tp : 0 < tanh (γ * h / 2) := by rw [tanh_eq_sinh_div_cosh]; exact div_pos (sinh_pos_iff.mpr (by positivity)) (cosh_pos _)
  have u : 0 < 4 * (1 - q / 4) ^ 2 * tanh (γ * h / 2) := mul_pos (mul_pos four_pos (pow_pos (by linarith) 2)) tp
  linarith [nonneg_of_mul_nonneg_right (by linarith : 0 ≤ 4 * (1 - q / 4) ^ 2 * tanh (γ * h / 2) * (a - 1)) u]

/-- **The band of the step rule.** The capped noise and the curvature enter together, through a number `q < 4` with
`(19/16) E X̂ + h² H ≼ q I`. The heat `E X` may exceed `t E X̂` by `L I`, and the refresh pays for `L`. The second moments of the positions
converge from every start to one matrix between `min {1 - q/4, 0.94}` and `a` times `H⁻¹`, and those of `b · v` to a number between
`min {1 - q/4, 0.94}` and `a / (1 - q/4)` times `|b|²`. -/
theorem band (T : Half μ R v h) (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (h0 : 0 < h) (hγ : 0 < γ)
    (q0 : 0 < q) (q4 : q < 4) (Qq : ∀ x, 19 / 16 * ⟪Cm μ R (3 / 2) x, x⟫ + h ^ 2 * ⟪H x, x⟫ ≤ q * ‖x‖ ^ 2) (t0 : 0 < t) (L0 : 0 ≤ L)
    (loss : ∀ e, ∑ a, μ a * ⟪R a e, e⟫ ≤ t * ⟪Cm μ R (3 / 2) e, e⟫ + L * ‖e‖ ^ 2)
    (ha : t ≤ a * (1 - 3 / 16 * Gu (3 / 2) q)) (hL : L ≤ 4 * (1 - q / 4) ^ 2 * (a - 1) * tanh (γ * h / 2)) :
    Keeps m H (chain2 μ R v (3 / 2) H m h (exp (-γ * h)) √(1 - exp (-2 * γ * h))) (min (1 - q / 4) 0.94) a (a / (1 - q / 4)) := by
  have a1 := one_le_up h0 hγ q4 L0 hL
  have u0 : 0 < 1 - q / 4 := by linarith
  obtain ⟨r3, r4⟩ := refresh hγ h0
  have c0 := exp_pos (-γ * h)
  have th : tanh (γ * h / 2) = (1 - exp (-γ * h)) / (1 + exp (-γ * h)) := by rw [← AlgoRule.tanh_eq, neg_mul]
  have P := T.pair (ω := 3 / 2) (by norm_num)
  obtain ⟨I, V, hI, hV, Γ, b1, l1⟩ := RevAHeat.split_all (m := m) (n := nv v) (H := H) (ζ := 3 / 4) (q := q) (a := a) (t := t) (L := L) P
    (by norm_num) sH posH h0 r3 r4 c0.le T.noise_mean (by norm_num) (fun e => by have := P.U_le e; norm_num at this ⊢; exact this) q0 q4
    (fun x => by rw [show (1 + 3 / 4 / 4 : ℝ) = 19 / 16 by norm_num]; exact Qq x) (fun e => by rw [T.noise_cov]; exact T.below e)
    (fun e => by rw [T.noise_cov]; exact loss e) a1 t0 L0 (by rw [show (3 / 4 / 4 : ℝ) = 3 / 16 by norm_num]; exact ha) (by
      have p1 : 0 < 1 + exp (-γ * h) := by linarith
      calc L * (1 + exp (-γ * h)) ≤ 4 * (1 - q / 4) ^ 2 * (a - 1) * tanh (γ * h / 2) * (1 + exp (-γ * h)) :=
          mul_le_mul_of_nonneg_right hL p1.le
        _ = _ := by rw [th]; field_simp)
  have lw : min (1 - q / 4) 0.94 ≤ min (1 - q / 4) (1 + 3 / 4 / 4 * Gl (3 / 2))⁻¹ := min_le_min le_rfl (by unfold Gl; norm_num)
  have gx : ∀ y : E, Gs I V (y, 0) = ⟪y, I y⟫ := fun y => by simp [Gs]
  have gv : ∀ b : E, Gs I V (0, b) = ⟪b, V b⟫ := fun b => by simp [Gs]
  have up : ∀ b, ⟪b, V b⟫ ≤ ‖b‖ ^ 2 / (1 - q / 4) := fun b => by rw [le_div_iff₀ u0, mul_comm]; exact (hV b).2
  constructor
  · refine halves_matrix (by norm_num) T ⟨I, hI, Γ, fun y => ?_, fun X hX => ?_⟩
    · have k := b1 (y, 0)
      rw [gx] at k
      exact ⟨(mul_le_mul_of_nonneg_right lw (inv_form posH hI y)).trans k.1, k.2⟩
    · obtain ⟨K, ρ, K0, ρ0, ρ1, k⟩ := l1 X hX
      refine ⟨K, ρ, K0, ρ0, ρ1, fun j y => ?_⟩
      have := k j (y, 0)
      rw [gx] at this
      simp only [lin, inner_zero_left, add_zero] at this
      exact this
  · refine ⟨fun b => Γ (0, b), fun b => ?_, fun X hX => ?_⟩
    · have k := b1 (0, b)
      rw [gv] at k
      have n0 : 0 ≤ ‖b‖ ^ 2 := sq_nonneg _
      constructor
      · calc _ ≤ min (1 - q / 4) 0.94 * ⟪b, V b⟫ := mul_le_mul_of_nonneg_left (hV b).1 (le_min u0.le (by norm_num))
          _ ≤ _ := mul_le_mul_of_nonneg_right lw (n0.trans (hV b).1)
          _ ≤ _ := k.1
      · calc _ ≤ _ := k.2
          _ ≤ a * (‖b‖ ^ 2 / (1 - q / 4)) := mul_le_mul_of_nonneg_left (up b) (by linarith)
          _ = _ := by ring
    · obtain ⟨K, ρ, K0, ρ0, ρ1, k⟩ := l1 X hX
      refine ⟨K * (1 - q / 4)⁻¹, ρ, by positivity, ρ0, ρ1, fun j b => ?_⟩
      have k := k j (0, b)
      rw [gv] at k
      simp only [lin, inner_zero_left, zero_add] at k
      refine k.trans ?_
      calc _ ≤ K * ρ ^ j * (‖b‖ ^ 2 / (1 - q / 4)) := mul_le_mul_of_nonneg_left (up b) (by positivity)
        _ = _ := by ring

/-- **The band for given bounds `z` and `g`**, for every size of the noise and of the curvature with `19/16 z + g ≤ 3`. The numbers `l a`
bound the excess of the largest eigenvalue of `R a` over the cap. -/
theorem keeps (T : Half μ R v h) (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (h0 : 0 < h) (hγ : 0 < γ)
    (z0 : 0 ≤ z) (g0 : 0 < g) (q3 : 19 / 16 * z + g ≤ 3) (hH : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ g * ‖x‖ ^ 2)
    (hz : ∀ e, ∑ a, μ a * ⟪R a e, e⟫ ≤ z * ‖e‖ ^ 2) {l : Ω → ℝ} (l0 : ∀ a, 0 ≤ l a)
    (hl : ∀ a x, ⟪R a x, x⟫ ≤ (3 / 2 + l a) * ‖x‖ ^ 2)
    (hr : ∑ a, μ a * l a ≤ r * tanh (γ * h / 2)) :
    Keeps m H (chain2 μ R v (3 / 2) H m h (exp (-γ * h)) √(1 - exp (-2 * γ * h))) (lo z g) (up z g r) (up z g r / uu z g) := by
  have u1 := uu_ge q3
  have u0 : 0 < uu z g := by linarith
  have dn := den u1
  have a1 : (1.1875 - 0.2645 / uu z g)⁻¹ ≤ up z g r := le_max_left _ _
  have a2 : 1 + r / (4 * uu z g ^ 2) ≤ up z g r := le_max_right _ _
  have a0 : 1 ≤ (1.1875 - 0.2645 / uu z g)⁻¹ := by
    refine (one_le_inv₀ dn).mpr ?_
    have : 0.2645 / 1 ≤ 0.2645 / uu z g := div_le_div_of_nonneg_left (by norm_num) u0 (uu_le z0 g0.le)
    norm_num at this ⊢
    linarith
  have tp : 0 < tanh (γ * h / 2) := by rw [tanh_eq_sinh_div_cosh]; exact div_pos (sinh_pos_iff.mpr (by positivity)) (cosh_pos _)
  refine band T sH posH h0 hγ (by positivity) (by linarith) (fun x => by linarith [(T.below (ω := 3 / 2) x).trans (hz x), hH x]) one_pos
    (sum_nonneg fun a _ => mul_nonneg (T.p0 a) (l0 a)) (T.missed l0 hl) ?_ (hr.trans (mul_le_mul_of_nonneg_right ?_ tp.le))
  · have k : 1.1875 - 0.2645 / uu z g ≤ 1 - 3 / 16 * Gu (3 / 2) (19 / 16 * z + g) := by
      have : 1083 / 4096 / uu z g ≤ 0.2645 / uu z g := div_le_div_of_nonneg_right (by norm_num) u0.le
      calc 1.1875 - 0.2645 / uu z g ≤ 19 / 16 - 1083 / 4096 / uu z g := by norm_num at this ⊢; linarith
        _ = _ := by unfold Gu uu; ring
    calc (1 : ℝ) = (1.1875 - 0.2645 / uu z g)⁻¹ * (1.1875 - 0.2645 / uu z g) := (inv_mul_cancel₀ dn.ne').symm
      _ ≤ _ := mul_le_mul a1 k dn.le (by linarith)
  · calc r = 4 * uu z g ^ 2 * (r / (4 * uu z g ^ 2)) := by field_simp
      _ ≤ 4 * uu z g ^ 2 * (up z g r - 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem keeps_mono (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) {F : Measure (E × E) → ℕ → Measure (E × E)} {a a' b b' c c' : ℝ}
    (h1 : a' ≤ a) (h2 : b ≤ b') (h3 : c ≤ c') (k : Keeps m H F a b c) : Keeps m H F a' b' c' := by
  obtain ⟨⟨I, S, hI, sS, k1, k2⟩, Θ, k3, k4⟩ := k
  refine ⟨⟨I, S, hI, sS, fun u => ?_, k2⟩, Θ, fun u => ?_, k4⟩
  · have p := inv_form posH hI u
    exact ⟨(mul_le_mul_of_nonneg_right h1 p).trans (k1 u).1, (k1 u).2.trans (mul_le_mul_of_nonneg_right h2 p)⟩
  · have p := sq_nonneg ‖u‖
    exact ⟨(mul_le_mul_of_nonneg_right h1 p).trans (k3 u).1, (k3 u).2.trans (mul_le_mul_of_nonneg_right h3 p)⟩

/-! ### The means -/

omit [MeasurableSpace E] [BorelSpace E] in
/-- The comparison form of a step with two halves. The damping compensates its own fluctuations. -/
theorem half_step (T : Half μ R v h) (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (h0 : 0 < h) (hγ : 0 < γ)
    (q0 : 0 < q) (q4 : q < 4) (Qq : ∀ x, 19 / 16 * ⟪Cm μ R (3 / 2) x, x⟫ + h ^ 2 * ⟪H x, x⟫ ≤ q * ‖x‖ ^ 2)
    (pos : 0 ≤ 1 - 3 / 16 * Gu (3 / 2) q) : ∃ A J V : E →L[ℝ] E,
      Step (pp μ) (Ks (fun b => cutm (3 / 2) (R b.1)) fun b => cutm (3 / 2) (R b.2)) A H J V h (exp (-γ * h)) √(1 - exp (-2 * γ * h)) q ∧
      ∀ e, 0 ≤ 2 * ⟪e - A e, e⟫ - chi (pp μ) (Ks (fun b => cutm (3 / 2) (R b.1)) fun b => cutm (3 / 2) (R b.2)) A e / (1 - q / 4) := by
  have S := T.pair (ω := 3 / 2) (by norm_num)
  have var : ∀ e, U (pp μ) (fun b => cutm (3 / 2) (R b.1)) (fun b => cutm (3 / 2) (R b.2)) (Cm μ R (3 / 2)) e ≤ 3 / 4 *
      ⟪Cm μ R (3 / 2) e, e⟫ :=
    fun e => by have := S.U_le e; norm_num at this ⊢; exact this
  obtain ⟨J, V, D⟩ := NoiseLimit.mk (p := pp μ) (Zb := fun b => Xm (cutm (3 / 2) (R b.1)) (cutm (3 / 2) (R b.2)))
    (Z := XM (pp μ) (fun b => cutm (3 / 2) (R b.1)) fun b => cutm (3 / 2) (R b.2)) (H := H) (h := h) (c := exp (-γ * h))
    (s := √(1 - exp (-2 * γ * h))) (q := q) S.p0 S.p1 sH posH h0 (refresh hγ h0).1 (fun e => (XM_apply e).symm) S.sym
    (fun e => by rw [form S]; linarith [S.A_nonneg e, S.U_nonneg e]) q0 (fun x => by rw [form S]; linarith [var x, Qq x]) q4
  exact ⟨_, J, V, D, fun e => le_trans (mul_nonneg (by rw [show (3 / 4 / 4 : ℝ) = 3 / 16 by norm_num]; exact pos) (S.A_nonneg e))
    (balance S (by norm_num) q4 q0 (ζ := 3 / 4) (by norm_num) var e).1⟩

/-- **The squares of the means decay geometrically**, for every chain whose damping compensates its own fluctuations. -/
theorem means_sq {B : Type*} [Fintype B] {p : B → ℝ} {K : B → E →L[ℝ] E} {A J V : E →L[ℝ] E} {n : B → E} {c s : ℝ}
    (S : Step p K A H J V h c s q) (s0 : 0 < s) (hχ : ∀ e, 0 ≤ 2 * ⟪e - A e, e⟫ - chi p K A e / (1 - q / 4)) (hn : ∑ b, p b • n b = 0)
    {X : Measure (E × E)} (hX : Fin2 m X) : ∃ G ρ, 0 ≤ G ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ (k : ℕ) (z : E × E),
      (∫ w, lin m z w ∂law p K H n m h c s X k) ^ 2 ≤ G * ρ ^ k * Gs J V z := by
  obtain ⟨κ, κ0, κ1, two⟩ := DampLimit.two_steps S s0 hχ
  obtain ⟨M, M0, hM⟩ := NoiseLimit.quad_bound S (NoiseLimit.second_cont hX) fun t z => by
    simp only [NoiseLimit.lin_smul, mul_pow]; exact integral_const_mul _ _
  obtain ⟨G, G0, dec⟩ := DampLimit.decay S hχ (κ := κ ^ 4) (δ := κ ^ 2) (R := 0) (D := M) two (by positivity) le_rfl M0
    (pow_le_one₀ κ0.le κ1.le) (.inr ⟨by ring_nf; exact le_rfl, rfl⟩) (F := fun k z => (∫ w, lin m z w ∂law p K H n m h c s X k) ^ 2)
    (fun z => (NoiseLimit.mean_sq_le hX z).trans ((le_abs_self _).trans (hM z))) fun k z => by
      have e := (NoiseLimit.moments (X := law p K H n m h c s X k) S hn (fin2_law S.p0 S.p1 hX k)).2.1 z
      simp only [NoiseLimit.law, Function.iterate_succ_apply'] at e ⊢
      rw [e, zero_mul, zero_mul, add_zero]
      have := (even_two.convexOn_pow (𝕜 := ℝ)).map_sum_le (t := univ) (w := p)
          (p := fun b => ∫ w, lin m (T H h c (K b) z) w ∂(nxt p K H n m h c s)^[k] X)
        (fun b _ => S.p0 b) S.p1 (fun _ _ => Set.mem_univ _)
      simpa only [smul_eq_mul, Op] using this
  exact ⟨G, κ ^ 2, G0, by positivity, pow_lt_one₀ κ0.le κ1 two_ne_zero, dec⟩

/-! ### Numbers -/

/-- The factors of `thm:step-rule`. -/
theorem num_old : 0.841 ≤ lo 0.4 0.16 ∧ up 0.4 0.16 0.41 ≤ 1.146 := by
  constructor
  · unfold lo uu; refine le_min ?_ ?_ <;> norm_num
  · unfold up uu; refine max_le ?_ ?_ <;> norm_num

/-- The factors for thresholds that are missed by the factor `4/3` and `h² H ≤ 1/2`. -/
theorem num_half : 0.716 ≤ lo (0.4 / (1 - 1 / 4)) (1 / 2) ∧ up (0.4 / (1 - 1 / 4)) (1 / 2) (0.41 / (1 - 1 / 4)) ≤ 1.267 := by
  constructor
  · unfold lo uu; refine le_min ?_ ?_ <;> norm_num
  · unfold up uu; refine max_le ?_ ?_ <;> norm_num

/-- The factor for the velocity with thresholds that are missed by the factor `4/3` and `h² H ≤ 1/2`. -/
theorem num_speed : up (0.4 / (1 - 1 / 4)) (1 / 2) (0.41 / (1 - 1 / 4)) / uu (0.4 / (1 - 1 / 4)) (1 / 2) ≤ 1.767 := by
  have a : uu (0.4 / (1 - 1 / 4)) (1 / 2) = 43 / 60 := by unfold uu; norm_num
  have b : up (0.4 / (1 - 1 / 4)) (1 / 2) (0.41 / (1 - 1 / 4)) ≤ 1.2661 := by
    unfold up; rw [a]; refine max_le ?_ ?_ <;> norm_num
  rw [a, div_le_iff₀ (by norm_num)]
  exact b.trans (by norm_num)

end RTS.WarmBounds
