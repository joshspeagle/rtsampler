import RTS.Optimality.StrongBatchNoise.StrongNoiseOneStep
import RTS.Directional.MiniBatchStep.MiniBatchEnergyBound

/-!
# The energy in the regime of strong noise (paper: `thm:strong-general`)

The kick changes the velocity by `r_b` of size `e`, with the mean `e² (s - γ_n v)` up to `O(e⁴)`: the batch noise acts as friction on
average, and one batch may have no damping at all. The weight `(1 + h V) ^ (θ / h)` with `h = e ^ 2` still contracts
(`drift`, and `Sk_drift` for the chain), for every refresh friction `γ_r ≥ 0`, because its exponent is bounded by `θ / h`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal

namespace RTS.StrnDrift

open StepLyap GrowWeight GrowAverage GrowEnergy ChainStep RefreshExpansion StrnExpand StepSplitting

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {s g : E → E} {W : E → ℝ} {γr γn a κ K L C : ℝ}

/-- The state after a kick that changes the velocity by `r`, between two half drifts, and a refresh. -/
noncomputable def nxt (h c σ : ℝ) (z : E × E) (r ξ : E) : E × E := (z.1 + h • z.2 + (h / 2) • r, c • (z.2 + r) + σ • ξ)

theorem change {γ : ℝ} (H : Conf s g W γ a κ K L C) (h c σ : ℝ) (z : E × E) (r ξ : E) :
    Vq a W (nxt h c σ z r ξ) - Vq a W z ≤
      (2 * (c - 1 + a * h) * ⟪z.2 + a • z.1, z.2⟫ + h * ⟪z.2, g z.1⟫ +
          ⟪r, (2 * (c + a * h / 2)) • (z.2 + a • z.1) + (h / 2) • g z.1⟫ +
          (‖(c - 1 + a * h) • z.2 + (c + a * h / 2) • r‖ ^ 2 + L * ‖h • z.2 + (h / 2) • r‖ ^ 2)) +
        ⟪ξ, (2 * σ) • (z.2 + a • z.1 + ((c - 1 + a * h) • z.2 + (c + a * h / 2) • r))⟫ + σ ^ 2 * ‖ξ‖ ^ 2 := by
  obtain ⟨x, v⟩ := z
  obtain ⟨p, hp⟩ : ∃ p, p = v + a • x := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = (c - 1 + a * h) • v + (c + a * h / 2) • r := ⟨_, rfl⟩
  have e : c • (v + r) + σ • ξ + a • (x + h • v + (h / 2) • r) = p + d + σ • ξ := by rw [hp, hd]; module
  have t := H.tay x (h • v + (h / 2) • r)
  rw [← add_assoc] at t
  simp only [Vq, nxt]
  rw [← hp, ← hd, e, norm_add_sq_real (p + d), norm_add_sq_real p d, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have i1 : ⟪p, d⟫ = (c - 1 + a * h) * ⟪p, v⟫ + (c + a * h / 2) * ⟪r, p⟫ := by
    rw [hd, inner_add_right, inner_smul_right, inner_smul_right, real_inner_comm r p]
  have i2 : ⟪h • v + (h / 2) • r, g x⟫ = h * ⟪v, g x⟫ + h / 2 * ⟪r, g x⟫ := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have i3 : ⟪r, (2 * (c + a * h / 2)) • p + (h / 2) • g x⟫ = 2 * (c + a * h / 2) * ⟪r, p⟫ + h / 2 * ⟪r, g x⟫ := by
    rw [inner_add_right, inner_smul_right, inner_smul_right]
  have i4 : ⟪ξ, (2 * σ) • (p + d)⟫ = 2 * ⟪p + d, σ • ξ⟫ := by
    rw [inner_smul_right, inner_smul_right, real_inner_comm]; ring
  rw [i2] at t
  rw [i1, i3, i4]
  linarith

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {β : Type*} [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] {ν : Measure β} [IsProbabilityMeasure ν]

set_option maxHeartbeats 1000000 in
/-- **The exponential moment of the change of the energy**, with an exponent that decreases where the energy is large. -/
theorem expo (H : Conf s g W (γr + γn) a κ K L C) (g1 : 0 ≤ γr) (g2 : 0 ≤ γn) {R : ℝ} (R0 : 0 ≤ R) :
    ∃ N, 0 ≤ N ∧ ∀ θ e : ℝ, 0 ≤ θ → N * θ ≤ 1 → 0 < e → e ≤ 1 → ∀ (z : E × E) (c σ : ℝ) (r : β → E), 0 ≤ c → c ≤ 1 →
      |c - 1 + γr * e ^ 2| ≤ R * e ^ 4 → σ ^ 2 ≤ 2 * γr * e ^ 2 →
      (∀ b, ‖r b‖ ≤ R * (e + e ^ 2 * √(1 + Vq a W z))) →
      ‖∑ b, ν.real {b} • r b - e ^ 2 • (s z.1 - γn • z.2)‖ ≤ R * e ^ 4 * √(1 + Vq a W z) →
      ∑ b, (∫⁻ ξ, ENNReal.ofReal (exp (θ / (1 + e ^ 2 * Vq a W z) * (Vq a W (nxt (e ^ 2) c σ z (r b) ξ) - Vq a W z)))
        ∂stdGaussian E) * ν {b} ≤
        ENNReal.ofReal (exp (θ / (1 + e ^ 2 * Vq a W z) *
          (e ^ 2 * (-κ * Vq a W z + K + N + N * (θ + e ^ 2) * (1 + Vq a W z))))) := by
  have a0 := H.a0
  have L0 := H.L0
  have C0 := H.C0
  obtain ⟨M, hM⟩ : ∃ M, M = 1 + C := ⟨_, rfl⟩
  have M0 : 0 ≤ M := by rw [hM]; positivity
  obtain ⟨k, hk⟩ : ∃ k, k = γr + R + a := ⟨_, rfl⟩
  have k0 : 0 ≤ k := by rw [hk]; positivity
  obtain ⟨N₁, hN₁⟩ : ∃ N, N = 2 * (1 + a) + M := ⟨_, rfl⟩
  have N10 : 0 ≤ N₁ := by rw [hN₁]; positivity
  obtain ⟨N₂, hN₂⟩ : ∃ N, N = k * M + (1 + a) * R := ⟨_, rfl⟩
  have N20 : 0 ≤ N₂ := by rw [hN₂]; positivity
  obtain ⟨N₃, hN₃⟩ : ∃ N, N = M + R := ⟨_, rfl⟩
  have N30 : 0 ≤ N₃ := by rw [hN₃]; positivity
  obtain ⟨N₄, hN₄⟩ : ∃ N, N = 2 * (N₂ ^ 2 + L * N₃ ^ 2) := ⟨_, rfl⟩
  have N40 : 0 ≤ N₄ := by rw [hN₄]; positivity
  obtain ⟨N₅, hN₅⟩ : ∃ N, N = 8 * γr * (1 + 2 * N₂) ^ 2 := ⟨_, rfl⟩
  have N50 : 0 ≤ N₅ := by rw [hN₅]; positivity
  obtain ⟨M', hM'⟩ : ∃ N, N = (1 + γn) * M := ⟨_, rfl⟩
  have M'0 : 0 ≤ M' := by rw [hM']; positivity
  obtain ⟨N₆, hN₆⟩ : ∃ N, N = 2 * R * M + R * N₁ + 2 * k * M' + M' * M + N₄ := ⟨_, rfl⟩
  have N60 : 0 ≤ N₆ := by rw [hN₆]; positivity
  obtain ⟨N₇, hN₇⟩ : ∃ N, N = N₅ + 4 * (R * N₁) ^ 2 := ⟨_, rfl⟩
  have N70 : 0 ≤ N₇ := by rw [hN₇]; positivity
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = Module.finrank ℝ E := ⟨_, rfl⟩
  have D0 : 0 ≤ D := by rw [hD]; positivity
  obtain ⟨N, hN⟩ : ∃ N, N = N₆ + N₇ + N₄ + 4 * γr * D + 16 * γr + 2 * (R * N₁) := ⟨_, rfl⟩
  have x1 : 0 ≤ 4 * γr * D := by positivity
  have x2 : 0 ≤ R * N₁ := by positivity
  refine ⟨N, by rw [hN]; positivity, fun θ e θ0 hθ e0 e1 z c σ r c0 c1 hc hσ hr hm => ?_⟩
  obtain ⟨rt1, rt⟩ := ChainLyap.root H z
  have hv := rt (H.bv z)
  have hs := rt (H.bs z)
  have hg := rt (H.bg z)
  have ds := H.diss z
  have V0 := Vq_nonneg H z
  have hp : ‖z.2 + a • z.1‖ ^ 2 ≤ Vq a W z := by rw [Vq]; linarith [H.W0 z.1]
  have ch := fun b ξ => change H (e ^ 2) c σ z (r b) ξ
  obtain ⟨V, hV⟩ : ∃ V, V = Vq a W z := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = √(1 + V) := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h, h = e ^ 2 := ⟨_, rfl⟩
  have e4 : e ^ 4 = h ^ 2 := by rw [hh]; ring
  rw [← hV, ← hP, ← hM] at hv hs hg
  rw [← hV] at V0 hp rt1 ds
  simp only [e4, ← hh, ← hV, ← hP] at hc hσ hr hm rt1 ch ⊢
  obtain ⟨x, v⟩ := z
  beta_reduce at *
  obtain ⟨p, ep⟩ : ∃ p, p = v + a • x := ⟨_, rfl⟩
  simp only [← ep] at hp ds ch
  have P2 : P ^ 2 = 1 + V := by rw [hP]; exact sq_sqrt (by linarith)
  have P0 : 0 ≤ P := by linarith
  have h0 : 0 < h := by rw [hh]; positivity
  have h1 : h ≤ 1 := by rw [hh]; exact pow_le_one₀ e0.le e1
  have hh2 : h ^ 2 ≤ h := by nlinarith
  have np : ‖p‖ ≤ P := abs_le_of_sq_le_sq' (by linarith) P0 |>.2
  obtain ⟨l, hl⟩ : ∃ l, l = θ / (1 + h * V) := ⟨_, rfl⟩
  have pV : 0 < 1 + h * V := by positivity
  have l0 : 0 ≤ l := by rw [hl]; positivity
  have lθ : l ≤ θ := by rw [hl]; exact div_le_self θ0 (by nlinarith [mul_nonneg h0.le V0])
  have lV : l * (1 + h * V) = θ := by rw [hl]; field_simp
  simp only [← hl]
  -- the size of the kick
  obtain ⟨t, ht⟩ : ∃ t, t = e + h * P := ⟨_, rfl⟩
  have t0 : 0 ≤ t := by rw [ht]; positivity
  have t1 : h * P ≤ t := by rw [ht]; linarith
  have t2 : t ≤ 2 * P := by rw [ht]; nlinarith
  have u0 : h * P ^ 2 ≤ 1 + h * V := by rw [P2]; linarith
  have eP2 : (e * P) ^ 2 = h * P ^ 2 := by rw [hh]; ring
  have eP : e * P ≤ 1 + h * V := by
    refine abs_le_of_sq_le_sq' ?_ pV.le |>.2
    rw [eP2]; nlinarith [mul_nonneg h0.le V0]
  have t3 : t * P ≤ 2 * (1 + h * V) := by
    have : t * P = e * P + h * P ^ 2 := by rw [ht]; ring
    linarith
  have t4 : t ^ 2 ≤ 2 * (h + h ^ 2 * P ^ 2) := by
    have : t ^ 2 ≤ 2 * e ^ 2 + 2 * (h * P) ^ 2 := by rw [ht]; nlinarith [sq_nonneg (e - h * P)]
    rw [← hh] at this; linarith
  have t5 : (t * P) ^ 2 ≤ 4 * (1 + h * V) * (h * P ^ 2) := by
    have a1 : (t * P) ^ 2 ≤ 2 * (h + h ^ 2 * P ^ 2) * P ^ 2 := by rw [mul_pow]; gcongr
    have a2 : 2 * (h + h ^ 2 * P ^ 2) * P ^ 2 = 2 * (1 + h * P ^ 2) * (h * P ^ 2) := by ring
    rw [a2] at a1
    refine a1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    linarith [mul_nonneg h0.le V0]
  simp only [← ht] at hr
  have c2 : |c - 1 + a * h| ≤ k * h := by
    have : c - 1 + a * h = (c - 1 + γr * h) + (a * h - γr * h) := by ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    have y : |a * h - γr * h| ≤ (a + γr) * h := by
      rw [← sub_mul, abs_mul, abs_of_pos h0]; gcongr
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have : R * h ^ 2 ≤ R * h := by gcongr
    rw [hk]; linarith
  have c3 : |c - 1 + a * h / 2| ≤ k * h := by
    have : c - 1 + a * h / 2 = (c - 1 + γr * h) + (a * h / 2 - γr * h) := by ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    have y : |a * h / 2 - γr * h| ≤ (a + γr) * h := by
      have a1 : 0 ≤ a * h := by positivity
      have a2 : 0 ≤ γr * h := by positivity
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have : R * h ^ 2 ≤ R * h := by gcongr
    rw [hk]; linarith
  have c4 : |c + a * h / 2| ≤ 1 + a := by
    have a1 : a * h ≤ a * 1 := by gcongr
    have a2 : 0 ≤ a * h := by positivity
    rw [abs_of_nonneg (by positivity)]; linarith
  obtain ⟨m, em⟩ : ∃ m, m = (2 * (c + a * h / 2)) • p + (h / 2) • g x := ⟨_, rfl⟩
  have nm : ‖m‖ ≤ N₁ * P := by
    rw [em]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_two, abs_of_pos (half_pos h0)]
    have a1 : 2 * |c + a * h / 2| * ‖p‖ ≤ 2 * (1 + a) * P := by gcongr
    have a2 : h / 2 * ‖g x‖ ≤ 1 * (M * P) := by gcongr; linarith
    rw [hN₁]; linarith
  have xb : ∀ b, |l * ⟪r b, m⟫| ≤ l * (R * N₁ * (t * P)) := fun b => by
    rw [abs_mul, abs_of_nonneg l0]
    gcongr
    calc _ ≤ ‖r b‖ * ‖m‖ := abs_real_inner_le_norm _ _
      _ ≤ R * t * (N₁ * P) := by gcongr; exact hr b
      _ = _ := by ring
  have xb1 : l * (R * N₁ * (t * P)) ≤ 1 := by
    calc _ ≤ l * (R * N₁ * (2 * (1 + h * V))) := by gcongr
      _ = 2 * (R * N₁) * (l * (1 + h * V)) := by ring
      _ = 2 * (R * N₁) * θ := by rw [lV]
      _ ≤ N * θ := by gcongr; rw [hN]; linarith
      _ ≤ 1 := hθ
  obtain ⟨X, hX⟩ : ∃ X, X = 2 * (c - 1 + a * h) * ⟪p, v⟫ + h * ⟪v, g x⟫ := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = X + N₄ * (h + h ^ 2 * P ^ 2) + θ * N₅ * (h * P ^ 2) + 4 * γr * h * D := ⟨_, rfl⟩
  have one : ∀ b, ∫⁻ ξ, ENNReal.ofReal (exp (l * (Vq a W (nxt h c σ (x, v) (r b) ξ) - V))) ∂stdGaussian E ≤
      ENNReal.ofReal (exp (l * ⟪r b, m⟫ + l * Y)) := fun b => by
    refine (gauss_quad l0 (sq_nonneg σ) ?_ _ (fun ξ => ch b ξ)).trans (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_))
    · calc l * σ ^ 2 ≤ θ * (2 * γr * 1) := by gcongr; exact hσ.trans (by gcongr)
        _ ≤ 1 / 8 * (N * θ) := by
          have : 16 * γr ≤ N := by rw [hN]; linarith
          nlinarith [mul_le_mul_of_nonneg_right this θ0]
        _ ≤ _ := by linarith
    · rw [← em, ← hD, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ l0
      obtain ⟨d₁, h₁⟩ : ∃ d, d = (c - 1 + a * h) • v + (c + a * h / 2) • r b := ⟨_, rfl⟩
      obtain ⟨d₂, h₂⟩ : ∃ d, d = h • v + (h / 2) • r b := ⟨_, rfl⟩
      have n1 : ‖d₁‖ ≤ N₂ * t := by
        rw [h₁]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        calc _ ≤ k * h * (M * P) + (1 + a) * (R * t) := by gcongr; exact hr b
          _ = k * M * (h * P) + (1 + a) * R * t := by ring
          _ ≤ k * M * t + (1 + a) * R * t := by gcongr
          _ = _ := by rw [hN₂]; ring
      have n2 : ‖d₂‖ ≤ N₃ * t := by
        rw [h₂]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos h0, abs_of_pos (half_pos h0)]
        calc _ ≤ h * (M * P) + 1 * (R * t) := by
              gcongr
              · linarith
              · exact hr b
          _ = M * (h * P) + R * t := by ring
          _ ≤ M * t + R * t := by gcongr
          _ = _ := by rw [hN₃]; ring
      have q1 : ‖d₁‖ ^ 2 + L * ‖d₂‖ ^ 2 ≤ N₄ * (h + h ^ 2 * P ^ 2) := by
        calc _ ≤ (N₂ * t) ^ 2 + L * (N₃ * t) ^ 2 := by gcongr
          _ = (N₂ ^ 2 + L * N₃ ^ 2) * t ^ 2 := by ring
          _ ≤ (N₂ ^ 2 + L * N₃ ^ 2) * (2 * (h + h ^ 2 * P ^ 2)) := by gcongr
          _ = _ := by rw [hN₄]; ring
      have q2 : l * ‖(2 * σ) • (p + d₁)‖ ^ 2 ≤ θ * N₅ * (h * P ^ 2) := by
        have n3 : ‖p + d₁‖ ≤ (1 + 2 * N₂) * P := by
          calc _ ≤ ‖p‖ + ‖d₁‖ := norm_add_le _ _
            _ ≤ P + N₂ * (2 * P) := by gcongr; exact n1.trans (by gcongr)
            _ = _ := by ring
        rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_pow]
        calc _ ≤ θ * (2 ^ 2 * (2 * γr * h) * ((1 + 2 * N₂) * P) ^ 2) := by gcongr
          _ = _ := by rw [hN₅]; ring
      have q3 : 2 * σ ^ 2 * D ≤ 4 * γr * h * D := by
        have := mul_le_mul_of_nonneg_right hσ D0; linarith
      rw [← h₁, ← h₂, hY, hX]
      linarith
  -- the average over the batches
  have m1 := mass ν
  have s1 : ∑ b, ν.real {b} * (l * ⟪r b, m⟫) = l * ⟪∑ b, ν.real {b} • r b, m⟫ := by
    rw [sum_inner, mul_sum]
    exact sum_congr rfl fun b _ => by rw [real_inner_smul_left]; ring
  have s2 : ∑ b, ν.real {b} * (l * ⟪r b, m⟫) ^ 2 ≤ l * (θ * (4 * (R * N₁) ^ 2) * (h * P ^ 2)) := by
    calc _ ≤ ∑ b, ν.real {b} * (l * (R * N₁ * (t * P))) ^ 2 := by
          refine sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
          rw [← sq_abs]; gcongr; exact xb b
      _ = l * (l * (R * N₁) ^ 2 * (t * P) ^ 2) := by rw [← sum_mul, m1]; ring
      _ ≤ l * (l * (R * N₁) ^ 2 * (4 * (1 + h * V) * (h * P ^ 2))) := by gcongr
      _ = l * (l * (1 + h * V) * (4 * (R * N₁) ^ 2) * (h * P ^ 2)) := by ring
      _ = _ := by rw [lV]
  calc _ ≤ ∑ b, ENNReal.ofReal (exp (l * ⟪r b, m⟫ + l * Y)) * ν {b} := by gcongr with b _; exact one b
    _ ≤ _ := avg (fun b => l * ⟪r b, m⟫) (fun b => (xb b).trans xb1) (l * Y)
    _ ≤ _ := by
      refine ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)
      rw [s1]
      suffices hh : Y + ⟪∑ b, ν.real {b} • r b, m⟫ + θ * (4 * (R * N₁) ^ 2) * (h * P ^ 2) ≤
          h * (-κ * V + K + N + N * (θ + h) * (1 + V)) by
        have := mul_le_mul_of_nonneg_left hh l0
        linarith
      obtain ⟨w, hw⟩ : ∃ w, w = s x - γn • v := ⟨_, rfl⟩
      obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = ∑ b, ν.real {b} • r b - h • w := ⟨_, rfl⟩
      rw [← hw, ← hρ] at hm
      have nw : ‖w‖ ≤ M' * P := by
        rw [hw]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg g2]
        have := mul_le_mul_of_nonneg_left hv g2
        rw [hM']; linarith
      have e1 : ⟪∑ b, ν.real {b} • r b, m⟫ = h * (2 * (c + a * h / 2) * ⟪p, w⟫ + h / 2 * ⟪w, g x⟫) + ⟪ρ, m⟫ := by
        have : ∑ b, ν.real {b} • r b = h • w + ρ := by rw [hρ]; abel
        rw [this, inner_add_left, real_inner_smul_left]
        congr 2
        rw [em, inner_add_right, inner_smul_right, inner_smul_right, real_inner_comm w p]
      have e2 : ⟪p, s x - (γr + γn) • v + a • v⟫ = ⟪p, w⟫ + (a - γr) * ⟪p, v⟫ := by
        have : s x - (γr + γn) • v + a • v = w + (a - γr) • v := by rw [hw]; module
        rw [this, inner_add_right, inner_smul_right]
      rw [e2] at ds
      have b1 : |⟪p, v⟫| ≤ M * P ^ 2 := by
        calc _ ≤ ‖p‖ * ‖v‖ := abs_real_inner_le_norm _ _
          _ ≤ P * (M * P) := by gcongr
          _ = _ := by ring
      have b2 : |⟪p, w⟫| ≤ M' * P ^ 2 := by
        calc _ ≤ ‖p‖ * ‖w‖ := abs_real_inner_le_norm _ _
          _ ≤ P * (M' * P) := by gcongr
          _ = _ := by ring
      have b3 : |⟪w, g x⟫| ≤ M' * M * P ^ 2 := by
        calc _ ≤ ‖w‖ * ‖g x‖ := abs_real_inner_le_norm _ _
          _ ≤ M' * P * (M * P) := by gcongr
          _ = _ := by ring
      have b4 : ⟪ρ, m⟫ ≤ R * N₁ * (h ^ 2 * P ^ 2) := by
        calc _ ≤ ‖ρ‖ * ‖m‖ := real_inner_le_norm _ _
          _ ≤ R * h ^ 2 * P * (N₁ * P) := by gcongr
          _ = _ := by ring
      have d1 : 2 * ((c - 1 + γr * h) * ⟪p, v⟫) ≤ 2 * R * M * (h ^ 2 * P ^ 2) := by
        have := (le_abs_self _).trans_eq (abs_mul (c - 1 + γr * h) ⟪p, v⟫)
        have q := mul_le_mul hc b1 (abs_nonneg _) (by positivity)
        linarith
      have d2 : 2 * h * ((c - 1 + a * h / 2) * ⟪p, w⟫) ≤ 2 * k * M' * (h ^ 2 * P ^ 2) := by
        have := (le_abs_self _).trans_eq (abs_mul (c - 1 + a * h / 2) ⟪p, w⟫)
        have q := this.trans (mul_le_mul c3 b2 (abs_nonneg _) (by positivity))
        have := mul_le_mul_of_nonneg_left q (by positivity : 0 ≤ 2 * h)
        linarith
      have d3 : h ^ 2 / 2 * ⟪w, g x⟫ ≤ M' * M * (h ^ 2 * P ^ 2) := by
        have q := (le_abs_self _).trans b3
        have a1 := mul_le_mul_of_nonneg_left q (by positivity : 0 ≤ h ^ 2 / 2)
        have a2 : 0 ≤ M' * M * (h ^ 2 * P ^ 2) := by positivity
        linarith
      have d4 := mul_le_mul_of_nonneg_left ds h0.le
      have f1 : N₆ * (h ^ 2 * P ^ 2) ≤ N * (h ^ 2 * P ^ 2) := by gcongr; rw [hN]; linarith
      have f2 : N₇ * (θ * (h * P ^ 2)) ≤ N * (θ * (h * P ^ 2)) := by gcongr; rw [hN]; linarith
      have f3 : (N₄ + 4 * γr * D) * h ≤ N * h := by gcongr; rw [hN]; linarith
      rw [hN₆] at f1
      rw [hN₇] at f2
      have goal : h * (-κ * V + K + N + N * (θ + h) * (1 + V)) =
          h * (-κ * V + K) + N * h + N * (θ * (h * P ^ 2)) + N * (h ^ 2 * P ^ 2) := by rw [P2]; ring
      rw [goal, hY, hX, e1]
      linarith

/-- **The weight contracts** in one step, for every exponent below a threshold. -/
theorem drift (H : Conf s g W (γr + γn) a κ K L C) (g1 : 0 ≤ γr) (g2 : 0 ≤ γn) {R : ℝ} (R0 : 0 ≤ R) :
    ∃ θ₀, 0 < θ₀ ∧ ∀ θ, 0 < θ → θ ≤ θ₀ → ∃ e₁, 0 < e₁ ∧ e₁ ≤ 1 ∧ ∃ c₁, 0 < c₁ ∧ ∃ D, 0 ≤ D ∧ ∀ e, 0 < e → e ≤ e₁ →
      ∀ (z : E × E) (c σ : ℝ) (r : β → E), 0 ≤ c → c ≤ 1 → |c - 1 + γr * e ^ 2| ≤ R * e ^ 4 → σ ^ 2 ≤ 2 * γr * e ^ 2 →
      (∀ b, ‖r b‖ ≤ R * (e + e ^ 2 * √(1 + Vq a W z))) →
      ‖∑ b, ν.real {b} • r b - e ^ 2 • (s z.1 - γn • z.2)‖ ≤ R * e ^ 4 * √(1 + Vq a W z) →
      ∑ b, (∫⁻ ξ, ENNReal.ofReal (wt θ (e ^ 2) (Vq a W (nxt (e ^ 2) c σ z (r b) ξ))) ∂stdGaussian E) * ν {b} ≤
        ENNReal.ofReal ((1 - c₁ * e ^ 2) * wt θ (e ^ 2) (Vq a W z) + D * e ^ 2) := by
  have κ0 := H.κ0
  have K0 := H.K0
  obtain ⟨N, N0, F⟩ := expo (ν := ν) H g1 g2 R0
  refine ⟨min (1 / (N + 1)) (κ / (4 * (N + 1))), by positivity, fun θ θ0 hθ => ?_⟩
  have t1 : N * θ ≤ 1 := by
    have := (le_div_iff₀ (by positivity)).mp (hθ.trans (min_le_left _ _)); nlinarith
  have t2 : N * θ ≤ κ / 4 := by
    have := (le_div_iff₀ (by positivity)).mp (hθ.trans (min_le_right _ _)); nlinarith
  obtain ⟨h₁, h10, h11, c₁, c10, D, D0, cl⟩ := close θ0 (by positivity : 0 < κ / 4) (by positivity : 0 ≤ K + N + κ / 2)
  refine ⟨min h₁ (min 1 (κ / (4 * (N + 1)))), by positivity, (min_le_right _ _).trans (min_le_left _ _), c₁, c10, D, D0,
    fun e e0 he z c σ r c0 c1 hc hσ hr hm => ?_⟩
  have e1 : e ≤ 1 := he.trans ((min_le_right _ _).trans (min_le_left _ _))
  have se : e ^ 2 ≤ e := by nlinarith
  have e2 : N * e ^ 2 ≤ κ / 4 := by
    have := (le_div_iff₀ (by positivity)).mp (he.trans ((min_le_right _ _).trans (min_le_right _ _)))
    nlinarith [mul_le_mul_of_nonneg_left se N0]
  have st := F θ e θ0.le t1 e0 e1 z c σ r c0 c1 hc hσ hr hm
  have V0 := Vq_nonneg H z
  have pos : 0 < e ^ 2 := by positivity
  obtain ⟨V, hV⟩ : ∃ V, V = Vq a W z := ⟨_, rfl⟩
  rw [← hV] at st V0 ⊢
  have hG : e ^ 2 * (-κ * V + K + N + N * (θ + e ^ 2) * (1 + V)) ≤
      -(κ / 4 * (min (e ^ 2 * V) 1 + e ^ 2 * (e ^ 2 * V))) + (K + N + κ / 2) * e ^ 2 := by
    have a1 : N * (θ + e ^ 2) * (1 + V) ≤ κ / 2 * (1 + V) := by gcongr; linarith
    have a2 : min (e ^ 2 * V) 1 ≤ e ^ 2 * V := min_le_left _ _
    have a3 : e ^ 2 * (e ^ 2 * V) ≤ 1 * (e ^ 2 * V) := by gcongr; linarith
    have a4 := mul_le_mul_of_nonneg_left a1 pos.le
    have a5 := mul_le_mul_of_nonneg_left (add_le_add a2 a3) (by positivity : 0 ≤ κ / 4)
    linarith
  have fin := cl (e ^ 2) pos (se.trans (he.trans (min_le_left _ _))) V V0 _ hG
  have w0 : 0 ≤ wt θ (e ^ 2) V := (wt_pos pos V0).le
  calc _ ≤ ∑ b, (∫⁻ ξ, ENNReal.ofReal (wt θ (e ^ 2) V) * ENNReal.ofReal (exp (θ / (1 + e ^ 2 * V) *
        (Vq a W (nxt (e ^ 2) c σ z (r b) ξ) - V))) ∂stdGaussian E) * ν {b} := by
        gcongr with b _ ξ
        rw [← ENNReal.ofReal_mul w0]
        exact ENNReal.ofReal_le_ofReal (wt_step pos θ0.le V0 (Vq_nonneg H _))
    _ = ENNReal.ofReal (wt θ (e ^ 2) V) * ∑ b, (∫⁻ ξ, ENNReal.ofReal (exp (θ / (1 + e ^ 2 * V) *
        (Vq a W (nxt (e ^ 2) c σ z (r b) ξ) - V))) ∂stdGaussian E) * ν {b} := by
        rw [Finset.mul_sum]
        refine sum_congr rfl fun b _ => ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_assoc]
    _ ≤ _ := by gcongr
    _ = _ := (ENNReal.ofReal_mul w0).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal fin

end RTS.StrnDrift
