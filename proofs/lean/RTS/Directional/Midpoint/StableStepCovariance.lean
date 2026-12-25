import RTS.Directional.NoiseLimit.NoiseLimitRule

/-!
# Exact covariance of the stable step (paper: `prop:prekick`)

`v' = (1 - Z/2) v + h (s(y) + n)` between two half drifts, for `s(y) = -H (y - m)` and noise `n` of any
law with mean zero and covariance `Z / h²` that is uncorrelated with the state.
-/

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace RTS.PrekickLaw

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- For `Q` with `λ_max(Q) < 4` the operator `V = (1 - Q/4)⁻¹` exists. -/
theorem exists_V (Q : E →L[ℝ] E) (sQ : ∀ x y, ⟪Q x, y⟫ = ⟪x, Q y⟫) (lQ : ∀ x, x ≠ 0 → ⟪Q x, x⟫ < 4 * ‖x‖ ^ 2) :
    ∃ V : E →L[ℝ] E, (∀ x, V (x - (1 / 4 : ℝ) • Q x) = x) ∧ (∀ x y, ⟪V x, y⟫ = ⟪x, V y⟫) ∧ ∀ x, 0 ≤ ⟪V x, x⟫ := by
  let A : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - (1 / 4 : ℝ) • Q
  have hA : ∀ x, A x = x - (1 / 4 : ℝ) • Q x := fun x => rfl
  have pA : ∀ x, x ≠ 0 → 0 < ⟪A x, x⟫ := fun x hx => by
    have := lQ x hx
    rw [hA, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]; linarith
  have sA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫ := fun x y => by
    rw [hA, hA, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, sQ]
  obtain ⟨V, AV, VA⟩ := NoiseLimit.inverse A pA
  refine ⟨V, VA, fun x y => ?_, fun x => ?_⟩
  · conv_lhs => rw [← AV y]
    rw [← sA, AV]
  · rcases eq_or_ne (V x) 0 with e | e
    · rw [e, inner_zero_left]
    · have := pA _ e
      rw [AV, real_inner_comm] at this; exact this.le

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- `prop:prekick`: the step leaves the mean `(m, 0)` and the covariance `diag(H⁻¹, V)` unchanged. The
covariance is given by the second moments of all linear functions of `(x - m, v)`. -/
theorem prekick {Z H K V : E →L[ℝ] E} {h : ℝ} (h0 : h ≠ 0) {m : E}
    (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (sZ : ∀ x y, ⟪Z x, y⟫ = ⟪x, Z y⟫) (KH : ∀ x, K (H x) = x)
    (sK : ∀ x y, ⟪K x, y⟫ = ⟪x, K y⟫) (sV : ∀ x y, ⟪V x, y⟫ = ⟪x, V y⟫)
    (hV : ∀ x, V (x - (1 / 4 : ℝ) • (Z x + h ^ 2 • H x)) = x) {x v n x' v' : Ω → E}
    (hv : ∀ ω, v' ω = (v ω - (1 / 2 : ℝ) • Z (v ω)) + h • (-H (x ω + (h / 2) • v ω - m) + n ω))
    (hx : ∀ ω, x' ω = x ω + (h / 2) • v ω + (h / 2) • v' ω)
    (Lx : MemLp x 2 P) (Lv : MemLp v 2 P) (Ln : MemLp n 2 P)
    (mx : ∀ a, ∫ ω, ⟪a, x ω - m⟫ ∂P = 0) (mv : ∀ a, ∫ ω, ⟪a, v ω⟫ ∂P = 0) (mn : ∀ a, ∫ ω, ⟪a, n ω⟫ ∂P = 0)
    (c1 : ∀ a b, ∫ ω, (⟪a, x ω - m⟫ + ⟪b, v ω⟫) ^ 2 ∂P = ⟪K a, a⟫ + ⟪V b, b⟫)
    (c2 : ∀ a, ∫ ω, ⟪a, n ω⟫ ^ 2 ∂P = ⟪Z a, a⟫ / h ^ 2)
    (c3 : ∀ a b c, ∫ ω, (⟪a, x ω - m⟫ + ⟪b, v ω⟫) * ⟪c, n ω⟫ ∂P = 0) :
    (∀ a, ∫ ω, ⟪a, x' ω - m⟫ ∂P = 0) ∧ (∀ a, ∫ ω, ⟪a, v' ω⟫ ∂P = 0) ∧
      ∀ a b, ∫ ω, (⟪a, x' ω - m⟫ + ⟪b, v' ω⟫) ^ 2 ∂P = ⟪K a, a⟫ + ⟪V b, b⟫ := by
  have L1 : ∀ a, MemLp (fun ω => ⟪a, x ω - m⟫) 2 P := fun a => (Lx.sub (memLp_const m)).const_inner a
  have L2 : ∀ a, MemLp (fun ω => ⟪a, v ω⟫) 2 P := fun a => Lv.const_inner a
  have L3 : ∀ a, MemLp (fun ω => ⟪a, n ω⟫) 2 P := fun a => Ln.const_inner a
  -- the new linear function in terms of the old state and the noise
  have lin : ∀ a b ω, ⟪a, x' ω - m⟫ + ⟪b, v' ω⟫ =
      (⟪a - h • H (b + (h / 2) • a), x ω - m⟫ + ⟪(h / 2) • a + ((b + (h / 2) • a) -
        (1 / 2 : ℝ) • (Z (b + (h / 2) • a) + h ^ 2 • H (b + (h / 2) • a))), v ω⟫) +
        h * ⟪b + (h / 2) • a, n ω⟫ := fun a b ω => by
    obtain ⟨c, hc⟩ : ∃ c, c = b + (h / 2) • a := ⟨_, rfl⟩
    have hb : b = c - (h / 2) • a := by rw [hc]; abel
    obtain ⟨X, hX⟩ : ∃ X, X = x ω - m := ⟨_, rfl⟩
    have e1 : x ω + (h / 2) • v ω - m = X + (h / 2) • v ω := by rw [hX]; abel
    have e2 : x' ω - m = X + (h / 2) • v ω + (h / 2) • v' ω := by rw [hx, hX]; abel
    rw [← hc, e2, hb, hv, e1, ← hX]
    simp only [inner_add_right, inner_sub_right, inner_sub_left, inner_add_left, real_inner_smul_left,
      real_inner_smul_right, inner_neg_right, map_add, map_smul, sH, sZ]
    ring
  have mean : ∀ a b, ∫ ω, (⟪a, x' ω - m⟫ + ⟪b, v' ω⟫) ∂P = 0 := fun a b => by
    simp only [lin]
    have i1 := fun a => (L1 a).integrable (by norm_num : (1:ENNReal) ≤ 2)
    have i2 := fun a => (L2 a).integrable (by norm_num : (1:ENNReal) ≤ 2)
    have i3 := fun a => (L3 a).integrable (by norm_num : (1:ENNReal) ≤ 2)
    have s1 := fun p q r => integral_add ((i1 p).add (i2 q)) ((i3 r).const_mul h)
    simp only [Pi.add_apply] at s1
    rw [s1, integral_add (i1 _) (i2 _), integral_const_mul, mx, mv, mn]; simp
  refine ⟨fun a => by simpa using mean a 0, fun a => by simpa using mean 0 a, fun a b => ?_⟩
  simp only [lin]
  obtain ⟨c, hc⟩ : ∃ c, c = b + (h / 2) • a := ⟨_, rfl⟩
  rw [← hc]
  obtain ⟨p, hp⟩ : ∃ p, p = a - h • H c := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = (h / 2) • a + (c - (1 / 2 : ℝ) • (Z c + h ^ 2 • H c)) := ⟨_, rfl⟩
  rw [← hp, ← hq]
  have LA : MemLp (fun ω => ⟪p, x ω - m⟫ + ⟪q, v ω⟫) 2 P := (L1 p).add (L2 q)
  have LB : MemLp (fun ω => h * ⟪c, n ω⟫) 2 P := (L3 c).const_mul h
  have e : ∀ ω, (⟪p, x ω - m⟫ + ⟪q, v ω⟫ + h * ⟪c, n ω⟫) ^ 2 = (⟪p, x ω - m⟫ + ⟪q, v ω⟫) ^ 2 +
      (2 * h * ((⟪p, x ω - m⟫ + ⟪q, v ω⟫) * ⟪c, n ω⟫) + h ^ 2 * ⟪c, n ω⟫ ^ 2) := fun ω => by ring
  simp only [e]
  have s1 := integral_add LA.integrable_sq (((LA.integrable_mul (L3 c)).const_mul (2 * h)).add
    ((L3 c).integrable_sq.const_mul (h ^ 2)))
  simp only [Pi.add_apply, Pi.mul_apply] at s1
  rw [s1, c1]
  have s2 := integral_add ((LA.integrable_mul (L3 c)).const_mul (2 * h)) ((L3 c).integrable_sq.const_mul (h ^ 2))
  simp only [Pi.mul_apply] at s2
  rw [s2, integral_const_mul, integral_const_mul, c3, c2]
  -- the algebra
  have hb : b = c - (h / 2) • a := by rw [hc]; abel
  have hVq : ∀ z, V z - (1 / 4 : ℝ) • (V (Z z) + h ^ 2 • V (H z)) = z := fun z => by
    have := hV z; rwa [map_sub, map_smul, map_add, map_smul] at this
  have e1 : V q = (h / 2) • V a + ((2 : ℝ) • c - V c) := by
    rw [hq, map_add, map_smul, map_sub, map_smul, map_add, map_smul]
    linear_combination (norm := module) (2 : ℝ) • hVq c
  have e2 : ⟪K p, p⟫ = ⟪K a, a⟫ - 2 * h * ⟪c, a⟫ + h ^ 2 * ⟪H c, c⟫ := by
    have k1 : ⟪K a, H c⟫ = ⟪c, a⟫ := by rw [sK, KH, real_inner_comm]
    rw [hp, map_sub, map_smul, KH]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, k1]
    rw [real_inner_comm (H c) c]; ring
  have e3 : ⟪V q, q⟫ = h ^ 2 / 4 * ⟪V a, a⟫ + 2 * h * ⟪c, a⟫ - h * ⟪V c, a⟫ + ⟪V c, c⟫ - ⟪Z c, c⟫ - h ^ 2 * ⟪H c, c⟫ := by
    have k2 : ⟪V a, c - (1 / 2 : ℝ) • (Z c + h ^ 2 • H c)⟫ = 2 * ⟪c, a⟫ - ⟪V c, a⟫ := by
      rw [sV]
      have : V (c - (1 / 2 : ℝ) • (Z c + h ^ 2 • H c)) = (2 : ℝ) • c - V c := by
        rw [map_sub, map_smul, map_add, map_smul]
        linear_combination (norm := module) (2 : ℝ) • hVq c
      rw [this, inner_sub_right, real_inner_smul_right, real_inner_comm, real_inner_comm a (V c)]
    have k3 : ⟪V c, c - (1 / 2 : ℝ) • (Z c + h ^ 2 • H c)⟫ = 2 * ‖c‖ ^ 2 - ⟪V c, c⟫ := by
      rw [sV]
      have : V (c - (1 / 2 : ℝ) • (Z c + h ^ 2 • H c)) = (2 : ℝ) • c - V c := by
        rw [map_sub, map_smul, map_add, map_smul]
        linear_combination (norm := module) (2 : ℝ) • hVq c
      rw [this, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, sV]
    rw [e1, hq]
    rw [inner_add_left, inner_add_right, inner_add_right, inner_sub_left, inner_sub_left, k3]
    simp only [real_inner_smul_left, real_inner_smul_right, k2]
    have k4 : ⟪c, c - (1 / 2 : ℝ) • (Z c + h ^ 2 • H c)⟫ = ‖c‖ ^ 2 - 1 / 2 * (⟪Z c, c⟫ + h ^ 2 * ⟪H c, c⟫) := by
      rw [inner_sub_right, real_inner_smul_right, inner_add_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_comm (Z c), real_inner_comm (H c)]
    rw [k4]; ring
  have e4 : ⟪V b, b⟫ = ⟪V c, c⟫ - h * ⟪V c, a⟫ + h ^ 2 / 4 * ⟪V a, a⟫ := by
    have k5 : ⟪V a, c⟫ = ⟪V c, a⟫ := by rw [sV, real_inner_comm]
    rw [hb, map_sub, map_smul]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, k5]; ring
  rw [e2, e3, e4]
  field_simp
  ring

end RTS.PrekickLaw
