import RTS.Accuracy.Contraction.TwistedDistance

/-!
# One coupled step of the mini-batch chain (paper: `thm:contraction`)

The noise `n b y` and the damping `K b y` of the batch `b` may both depend on the position `y`. `Dmp` lists what is assumed. The damping of
every batch may fluctuate as much as it likes, provided that `E |K_b v|² ≤ E ⟨K_b v, v⟩`, which holds for symmetric dampings with
eigenvalues in `[0, 1]`. `pair_ms` bounds the mean square of the twisted distance of two copies after a step. The difference of the
dampings at the two positions leaves one term, which grows with the velocity `v'` of the second copy.
-/

open Finset Real
open scoped RealInnerProductSpace

namespace RTS.RatePair

open RateForm RateTarget

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι] {β : Type*} [Fintype β]

theorem norm_mean_le {p : β → ℝ} (p0 : ∀ b, 0 ≤ p b) (p1 : ∑ b, p b = 1) (x : β → E) :
    ‖∑ b, p b • x b‖ ^ 2 ≤ ∑ b, p b * ‖x b‖ ^ 2 := by
  obtain ⟨y, hy⟩ : ∃ y, y = ∑ b, p b • x b := ⟨_, rfl⟩
  have k : ∀ b, 2 * ⟪p b • x b, y⟫ - p b * ‖y‖ ^ 2 ≤ p b * ‖x b‖ ^ 2 := fun b => by
    have := mul_nonneg (p0 b) (sq_nonneg ‖x b - y‖)
    rw [norm_sub_sq_real] at this
    rw [real_inner_smul_left]; linarith
  have := sum_le_sum fun b (_ : b ∈ univ) => k b
  rw [sum_sub_distrib, ← mul_sum, ← sum_mul, p1, ← sum_inner, ← hy, real_inner_self_eq_norm_sq] at this
  rw [← hy]; linarith

/-- The variance. -/
theorem var_id {p : β → ℝ} (p1 : ∑ b, p b = 1) (x : β → E) (m : E) (hm : m = ∑ b, p b • x b) :
    ∑ b, p b * ‖x b - m‖ ^ 2 = ∑ b, p b * ‖x b‖ ^ 2 - ‖m‖ ^ 2 := by
  have k : ∀ b, p b * ‖x b - m‖ ^ 2 = p b * ‖x b‖ ^ 2 - 2 * ⟪p b • x b, m⟫ + p b * ‖m‖ ^ 2 := fun b => by
    rw [norm_sub_sq_real, real_inner_smul_left]; ring
  simp only [k]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, p1, ← sum_inner, ← hm, real_inner_self_eq_norm_sq]; ring

/-- **The batch.** `Kd e κ` is a fixed reference for the damping. The mean of the damping stays within `χ` of it. `firm` holds for
symmetric dampings with eigenvalues in `[0, 1]`, however much they fluctuate. The damping has the Lipschitz constant `L` in mean square
and the noise the constant `ℓ`. -/
structure Dmp (p : β → ℝ) (e : OrthonormalBasis ι ℝ E) (κ : ι → ℝ) (n : β → E → E) (K : β → E → E →L[ℝ] E) (χ L ℓ : ℝ) : Prop where
  p0 : ∀ b, 0 ≤ p b
  p1 : ∑ b, p b = 1
  χ0 : 0 ≤ χ
  L0 : 0 ≤ L
  mean : ∀ x, ∑ b, p b • n b x = 0
  firm : ∀ x v, ∑ b, p b * ‖K b x v‖ ^ 2 ≤ ⟪∑ b, p b • K b x v, v⟫
  bar : ∀ x v, ‖∑ b, p b • K b x v - Kd e κ v‖ ≤ χ * ‖v‖
  lipK : ∀ x y v, ∑ b, p b * ‖K b x v - K b y v‖ ^ 2 ≤ (L * ‖v‖ * ‖x - y‖) ^ 2
  lipn : ∀ x y, ∑ b, p b * ‖n b x - n b y‖ ^ 2 ≤ ℓ ^ 2 * ‖x - y‖ ^ 2

/-- **The conditions on the step.** `geo` says `5 h √M ≤ 1 - c κ₁`: the friction is strong enough for the curvature. `mean1` limits how
far the mean damping moves with the position and `lip` the Lipschitz constant of the noise. The size of the noise does not enter. -/
structure Cond (c θ h κ₁ m M χ ℓ : ℝ) : Prop where
  h0 : 0 < h
  hθ : h ≤ 2 * θ
  θh : θ ≤ h
  geo : 25 * (h ^ 2 * M) ≤ (1 - c * κ₁) ^ 2
  mean1 : 128 * χ ^ 2 ≤ h ^ 2 * m
  lip : 360 * (h ^ 2 * ℓ ^ 2) ≤ m * (1 - c * κ₁)

/-- **The rate**, `θ = h (1 + c) / 2`. -/
noncomputable def lam (c θ h κ₀ m : ℝ) : ℝ := 2 / 5 * (θ * h * m) / (1 - c * κ₀)

theorem yg {α : ℝ} (hα : 0 < α) (x y : ℝ) : 2 * x * y ≤ α * x ^ 2 + y ^ 2 / α := by
  have : α * x ^ 2 + y ^ 2 / α - 2 * x * y = (α * x - y) ^ 2 / α := by field_simp; ring
  have h2 : 0 ≤ (α * x - y) ^ 2 / α := by positivity
  linarith

set_option maxHeartbeats 1000000 in
/-- The bookkeeping of the error terms. `F D A` are the norms of the differences of the velocities, of the midpoints and of the scores. -/
theorem budget {θ h m M χ ℓ g c F D A Λ V X S₁ S₂ q W R₂ J : ℝ} (c1 : c ^ 2 ≤ 1) (g0 : 0 < g) (g1 : g ≤ 1) (θ0 : 0 < θ) (h0 : 0 < h)
    (hθ : h ≤ 2 * θ) (θh : θ ≤ h) (m0 : 0 < m) (mM : m ≤ M) (geo : 25 * (h ^ 2 * M) ≤ g ^ 2) (h1 : 128 * χ ^ 2 ≤ h ^ 2 * m)
    (h4 : 360 * (h ^ 2 * ℓ ^ 2) ≤ m * g) (F0 : 0 ≤ F) (D0 : 0 ≤ D) (A0 : 0 ≤ A) (χ0 : 0 ≤ χ) (Λ0 : 0 ≤ Λ) (q0 : 0 ≤ q)
    (X1 : m * D ^ 2 ≤ X) (X2 : A ^ 2 ≤ M * X) (s0 : S₂ ≤ S₁) (s1 : S₁ - S₂ ≤ F ^ 2 - c ^ 2 * S₁) (s2 : g * F ^ 2 ≤ F ^ 2 - c ^ 2 * S₁)
    (hq : q ≤ χ * F + Λ * D + h * A) (hW : W ≤ S₁ - S₂ + χ * F ^ 2) (hR : R₂ ≤ 2 * (Λ * D) ^ 2 + 2 * h ^ 2 * ℓ ^ 2 * D ^ 2 + V)
    (hJ : J ≤ χ * F * D + Λ * D ^ 2 - h * X) (V0 : 0 ≤ V) :
    2 * θ * J + 8 * (θ ^ 2 / g) * (F * q) + (1 + 3 * c ^ 2) * (θ ^ 2 / g) * (q ^ 2 + (9 / 8 * W + 9 * R₂)) +
      3 * (θ ^ 2 / g) * (c ^ 2 * S₂ - F ^ 2) ≤
      -(1 / 5 * θ ^ 2 * F ^ 2) - 9 / 20 * (θ * h * m) * D ^ 2 + 18 * (θ / (h * m)) * (Λ * D) ^ 2 + 36 * (θ ^ 2 / g) * V := by
  have M0 : 0 < M := m0.trans_le mM
  have X0 : 0 ≤ X := le_trans (by positivity) X1
  obtain ⟨N, hN⟩ : ∃ N, N = θ ^ 2 / g := ⟨_, rfl⟩
  have N0 : 0 < N := by rw [hN]; positivity
  have Ng : N * g = θ ^ 2 := by rw [hN]; field_simp
  obtain ⟨G, hG⟩ : ∃ G, G = Λ * D := ⟨_, rfl⟩
  have G0 : 0 ≤ G := by rw [hG]; positivity
  obtain ⟨T, hT⟩ : ∃ T, T = θ / (h * m) := ⟨_, rfl⟩
  have T0 : 0 < T := by rw [hT]; positivity
  have Tm : T * (h * m) = θ := by rw [hT]; field_simp
  rw [← hN, ← hG, ← hT]
  rw [← hG] at hq hR
  have hJ' : J ≤ χ * F * D + G * D - h * X := by rw [hG]; linarith
  have c0 := sq_nonneg c
  -- sizes
  have θ2 : θ ^ 2 ≤ θ * h := by nlinarith
  have hm : h ^ 2 * m ≤ h ^ 2 * M := by gcongr
  have χg : χ ≤ g / 40 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have : 128 * (25 * χ ^ 2) ≤ g ^ 2 := by linarith
    nlinarith [sq_nonneg χ]
  have χg2 : χ ≤ g / 56 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have : 128 * (25 * χ ^ 2) ≤ g ^ 2 := by linarith
    nlinarith [sq_nonneg χ, sq_nonneg g]
  have NgT : N / g ≤ T / 25 := by
    rw [div_le_iff₀ g0, div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]
    -- `25 N ≤ T g`
    refine le_of_mul_le_mul_right ?_ (show 0 < g * (h * m) by positivity)
    calc N * 25 * (g * (h * m)) = N * g * 25 * (h * m) := by ring
      _ = θ ^ 2 * (25 * (h * m)) := by rw [Ng]; ring
      _ ≤ θ * h * (25 * (h * m)) := by gcongr
      _ = θ * (25 * (h ^ 2 * m)) := by ring
      _ ≤ θ * g ^ 2 := by gcongr; linarith
      _ = T * (h * m) * g ^ 2 := by rw [Tm]
      _ = _ := by ring
  have NT : N ≤ T / 25 := by
    refine le_trans ?_ NgT
    rw [le_div_iff₀ g0]; nlinarith
  -- the score
  have a1 : 8 * N * (F * (h * A)) ≤ 3 / 4 * θ ^ 2 * F ^ 2 + 64 / 3 * (N / g) * (h * A) ^ 2 := by
    have y := yg (show 0 < 3 / 4 * θ ^ 2 by positivity) F (4 * N * (h * A))
    have e : (4 * N * (h * A)) ^ 2 / (3 / 4 * θ ^ 2) = 64 / 3 * (N / g) * (h * A) ^ 2 := by rw [← Ng]; field_simp; ring
    linarith
  have a2 : (N / g) * (h * A) ^ 2 ≤ θ * h * X / 25 := by
    have e : N / g * g ^ 2 = θ ^ 2 := by rw [← Ng]; field_simp
    have : (N / g) * (h ^ 2 * M) ≤ θ ^ 2 / 25 := by
      rw [← e]
      have : h ^ 2 * M ≤ g ^ 2 / 25 := by linarith
      calc _ ≤ N / g * (g ^ 2 / 25) := by gcongr
        _ = _ := by ring
    calc _ = N / g * h ^ 2 * A ^ 2 := by ring
      _ ≤ N / g * h ^ 2 * (M * X) := by gcongr
      _ = (N / g) * (h ^ 2 * M) * X := by ring
      _ ≤ θ ^ 2 / 25 * X := by gcongr
      _ ≤ θ * h / 25 * X := by gcongr
      _ = _ := by ring
  have a3 : N * (h * A) ^ 2 ≤ (N / g) * (h * A) ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [le_div_iff₀ g0]; nlinarith
  -- the mean damping
  have b1 : N * (χ * F ^ 2) ≤ θ ^ 2 * F ^ 2 / 56 := by
    calc _ ≤ N * (g / 56 * F ^ 2) := by gcongr
      _ = N * g * F ^ 2 / 56 := by ring
      _ = _ := by rw [Ng]
  have b2 : N * (χ * F) ^ 2 ≤ θ ^ 2 * F ^ 2 / 3136 := by
    calc _ = N * χ * χ * F ^ 2 := by ring
      _ ≤ N * (g / 56) * (g / 56) * F ^ 2 := by gcongr
      _ = N * g * g * F ^ 2 / 3136 := by ring
      _ ≤ N * g * 1 * F ^ 2 / 3136 := by gcongr
      _ = _ := by rw [Ng]; ring
  have b3 : 2 * θ * (χ * F * D) ≤ 1 / 8 * (θ * h * m) * D ^ 2 + 1 / 8 * θ ^ 2 * F ^ 2 := by
    have y := yg (show 0 < 1 / 8 * (θ * h * m) by positivity) D (θ * χ * F)
    have e : (θ * χ * F) ^ 2 / (1 / 8 * (θ * h * m)) ≤ 1 / 8 * θ ^ 2 * F ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      calc (θ * χ * F) ^ 2 = θ ^ 2 * F ^ 2 * χ ^ 2 := by ring
        _ ≤ θ ^ 2 * F ^ 2 * (h ^ 2 * m / 128) := by gcongr; linarith
        _ = θ ^ 2 * F ^ 2 * (h * (h * m)) / 128 := by ring
        _ ≤ θ ^ 2 * F ^ 2 * (2 * θ * (h * m)) / 128 := by gcongr
        _ = _ := by ring
    linarith
  -- the damping at two positions
  have d1 : 2 * θ * (G * D) ≤ 1 / 8 * (θ * h * m) * D ^ 2 + 8 * T * G ^ 2 := by
    have y := yg (show 0 < 1 / 8 * (θ * h * m) by positivity) D (θ * G)
    have e : (θ * G) ^ 2 / (1 / 8 * (θ * h * m)) = 8 * T * G ^ 2 := by rw [hT]; field_simp
    linarith
  have d2 : 8 * N * (F * G) ≤ 1 / 8 * θ ^ 2 * F ^ 2 + 128 * (N / g) * G ^ 2 := by
    have y := yg (show 0 < 1 / 8 * θ ^ 2 by positivity) F (4 * N * G)
    have e : (4 * N * G) ^ 2 / (1 / 8 * θ ^ 2) = 128 * (N / g) * G ^ 2 := by rw [← Ng]; field_simp; ring
    linarith
  have d3 := mul_le_mul_of_nonneg_right NgT (sq_nonneg G)
  have d4 := mul_le_mul_of_nonneg_right NT (sq_nonneg G)
  -- the noise at two positions
  have f1 : N * (h ^ 2 * ℓ ^ 2 * D ^ 2) ≤ θ * h * m * D ^ 2 / 360 := by
    calc _ ≤ N * (m * g / 360 * D ^ 2) := by gcongr; linarith
      _ = N * g * m * D ^ 2 / 360 := by ring
      _ = θ ^ 2 * m * D ^ 2 / 360 := by rw [Ng]
      _ ≤ θ * h * m * D ^ 2 / 360 := by gcongr
  -- the kick
  have k1 : 8 * N * (F * q) ≤ 8 * N * (F * (χ * F + G + h * A)) := by gcongr
  have k2 : (1 + 3 * c ^ 2) * N * q ^ 2 ≤ 4 * N * (5 / 4 * (h * A) ^ 2 + 10 * (χ * F) ^ 2 + 10 * G ^ 2) := by
    have : q ^ 2 ≤ (χ * F + G + h * A) ^ 2 := by gcongr
    have : (χ * F + G + h * A) ^ 2 ≤ 5 / 4 * (h * A) ^ 2 + 10 * (χ * F) ^ 2 + 10 * G ^ 2 := by
      nlinarith [sq_nonneg (h * A - 4 * (χ * F + G)), sq_nonneg (χ * F - G)]
    have : (1 + 3 * c ^ 2) * N ≤ 4 * N := by nlinarith
    calc _ ≤ 4 * N * q ^ 2 := by gcongr
      _ ≤ _ := by gcongr; linarith
  have k3 : (1 + 3 * c ^ 2) * N * (9 / 8 * W + 9 * R₂) ≤ (1 + 3 * c ^ 2) * N * (9 / 8 * (S₁ - S₂)) + 9 / 2 * (N * (χ * F ^ 2)) +
      36 * N * (2 * G ^ 2 + 2 * h ^ 2 * ℓ ^ 2 * D ^ 2 + V) := by
    have p1 : 0 ≤ (1 + 3 * c ^ 2) * N := by positivity
    have p2 : (1 + 3 * c ^ 2) * N ≤ 4 * N := by nlinarith
    have p3 : 0 ≤ 9 / 8 * (χ * F ^ 2) + 9 * (2 * G ^ 2 + 2 * h ^ 2 * ℓ ^ 2 * D ^ 2 + V) := by positivity
    calc _ ≤ (1 + 3 * c ^ 2) * N * (9 / 8 * (S₁ - S₂) + (9 / 8 * (χ * F ^ 2) + 9 * (2 * G ^ 2 + 2 * h ^ 2 * ℓ ^ 2 * D ^ 2 + V))) := by
          refine mul_le_mul_of_nonneg_left ?_ p1; linarith
      _ = (1 + 3 * c ^ 2) * N * (9 / 8 * (S₁ - S₂)) +
          (1 + 3 * c ^ 2) * N * (9 / 8 * (χ * F ^ 2) + 9 * (2 * G ^ 2 + 2 * h ^ 2 * ℓ ^ 2 * D ^ 2 + V)) := by ring
      _ ≤ (1 + 3 * c ^ 2) * N * (9 / 8 * (S₁ - S₂)) +
          4 * N * (9 / 8 * (χ * F ^ 2) + 9 * (2 * G ^ 2 + 2 * h ^ 2 * ℓ ^ 2 * D ^ 2 + V)) := by gcongr
      _ = _ := by ring
  -- the velocity
  have k4 : (1 + 3 * c ^ 2) * N * (9 / 8 * (S₁ - S₂)) + 3 * N * (c ^ 2 * S₂ - F ^ 2) ≤ -(3 / 2 * θ ^ 2 * F ^ 2) := by
    have : (1 + 3 * c ^ 2) * (9 / 8 * (S₁ - S₂)) + 3 * (c ^ 2 * S₂ - F ^ 2) ≤ -(3 / 2 * (g * F ^ 2)) := by
      have : (1 + 3 * c ^ 2) * (9 / 8 * (S₁ - S₂)) + 3 * (c ^ 2 * S₂ - F ^ 2) =
          (9 / 8 + 3 / 8 * c ^ 2) * (S₁ - S₂) - 3 * (F ^ 2 - c ^ 2 * S₁) := by ring
      rw [this]
      have : (9 / 8 + 3 / 8 * c ^ 2) * (S₁ - S₂) ≤ 3 / 2 * (S₁ - S₂) := by
        refine mul_le_mul_of_nonneg_right ?_ (by linarith); linarith
      linarith
    have := mul_le_mul_of_nonneg_left this N0.le
    calc _ = N * ((1 + 3 * c ^ 2) * (9 / 8 * (S₁ - S₂)) + 3 * (c ^ 2 * S₂ - F ^ 2)) := by ring
      _ ≤ _ := this
      _ = -(3 / 2 * (N * g) * F ^ 2) := by ring
      _ = _ := by rw [Ng]
  have x1 : θ * h * m * D ^ 2 ≤ θ * h * X := by
    calc _ = θ * h * (m * D ^ 2) := by ring
      _ ≤ _ := by gcongr
  have j1 : 2 * θ * J ≤ 2 * θ * (χ * F * D + G * D - h * X) := by gcongr
  have f0 : 0 ≤ θ ^ 2 * F ^ 2 := by positivity
  have g2 : 0 ≤ T * G ^ 2 := by positivity
  have d0 : 0 ≤ θ * h * m * D ^ 2 := by positivity
  rw [mul_add ((1 + 3 * c ^ 2) * N)]
  linarith

variable {e : OrthonormalBasis ι ℝ E} {κ : ι → ℝ} {c θ h κ₀ κ₁ m M χ L ℓ : ℝ} {p : β → ℝ} {n : β → E → E} {K : β → E → E →L[ℝ] E} {s : E → E}

theorem lam_mem [Nonempty ι] (P : Par c θ κ₀ κ₁ κ) (H : Cond c θ h κ₁ m M χ ℓ) (m0 : 0 < m) (mM : m ≤ M) :
    0 < lam c θ h κ₀ m ∧ lam c θ h κ₀ m ≤ 1 / 60 * (1 - c * κ₁) ∧ lam c θ h κ₀ m ≤ 1 / 60 := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have g := P.gap
  have c0 := P.c0
  have gk : 1 - c * κ₁ ≤ 1 - c * κ₀ := by have := mul_le_mul_of_nonneg_left ((P.lo i).trans (P.hi i)) c0; linarith
  have g1 : 1 - c * κ₁ ≤ 1 := by have := mul_nonneg c0 (P.κ0.trans ((P.lo i).trans (P.hi i))); linarith
  have g0 : 0 < 1 - c * κ₀ := g.trans_le gk
  have θ0 := P.θ0
  have h0 := H.h0
  have a : lam c θ h κ₀ m ≤ 1 / 60 * (1 - c * κ₁) := by
    unfold lam
    rw [div_le_iff₀ g0]
    have : θ * h * m ≤ (1 - c * κ₁) ^ 2 / 25 := by
      calc θ * h * m ≤ h * h * M := by gcongr; exact H.θh
        _ = h ^ 2 * M := by ring
        _ ≤ _ := by linarith [H.geo]
    nlinarith [mul_le_mul_of_nonneg_left gk g.le]
  exact ⟨by unfold lam; positivity, a, by linarith⟩

/-- The decrease of the form is a fixed fraction of it. -/
theorem rate_le [Nonempty ι] (P : Par c θ κ₀ κ₁ κ) (H : Cond c θ h κ₁ m M χ ℓ) (m0 : 0 < m) (mM : m ≤ M) (d f : E) :
    lam c θ h κ₀ m * MM e κ c θ κ₁ d f ≤ 1 / 5 * θ ^ 2 * ‖f‖ ^ 2 + 9 / 20 * (θ * h * m) * ‖d‖ ^ 2 := by
  obtain ⟨l0, l1, -⟩ := lam_mem P H m0 mM
  obtain ⟨i⟩ := ‹Nonempty ι›
  have g := P.gap
  have gk : 1 - c * κ₁ ≤ 1 - c * κ₀ := by have := mul_le_mul_of_nonneg_left ((P.lo i).trans (P.hi i)) P.c0; linarith
  have g0 : 0 < 1 - c * κ₀ := g.trans_le gk
  refine (mul_le_mul_of_nonneg_left (MM_le P d f) l0.le).trans ?_
  have a : lam c θ h κ₀ m * (9 / 8 * (1 - c * κ₀) * ‖d‖ ^ 2) = 9 / 20 * (θ * h * m) * ‖d‖ ^ 2 := by unfold lam; field_simp; ring
  have b : lam c θ h κ₀ m * (12 * (θ ^ 2 / (1 - c * κ₁)) * ‖f‖ ^ 2) ≤ 1 / 5 * θ ^ 2 * ‖f‖ ^ 2 := by
    calc _ ≤ 1 / 60 * (1 - c * κ₁) * (12 * (θ ^ 2 / (1 - c * κ₁)) * ‖f‖ ^ 2) := by gcongr
      _ = _ := by field_simp; ring
  linarith

/-- **One step against a second copy.** `u b` is the damped difference of the velocities, `ρ b` collects what the batch adds and `a` is the
difference of the scores. -/
theorem core [Nonempty ι] (P : Par c θ κ₀ κ₁ κ) (H : Cond c θ h κ₁ m M χ ℓ) (m0 : 0 < m) (mM : m ≤ M) (χ0 : 0 ≤ χ) (p0 : ∀ b, 0 ≤ p b)
    (p1 : ∑ b, p b = 1) {u ρ : β → E} {d f a : E} {Λ V : ℝ} (firm : ∑ b, p b * ‖u b‖ ^ 2 ≤ ⟪∑ b, p b • u b, f⟫)
    (bar : ‖∑ b, p b • u b - Kd e κ f‖ ≤ χ * ‖f‖) (ρ1 : ‖∑ b, p b • ρ b‖ ≤ Λ * ‖d‖) (Λ0 : 0 ≤ Λ)
    (ρ2 : ∑ b, p b * ‖ρ b‖ ^ 2 ≤ 2 * (Λ * ‖d‖) ^ 2 + 2 * h ^ 2 * ℓ ^ 2 * ‖d‖ ^ 2 + V) (V0 : 0 ≤ V)
    (X1 : m * ‖d‖ ^ 2 ≤ -⟪d, a⟫) (X2 : ‖a‖ ^ 2 ≤ M * -⟪d, a⟫) :
    ∑ b, p b * MM e κ c θ κ₁ (d + θ • (u b + ρ b + h • a)) (c • (u b + ρ b + h • a)) ≤
      (1 - lam c θ h κ₀ m) * MM e κ c θ κ₁ d f + 18 * (θ / (h * m)) * (Λ * ‖d‖) ^ 2 + 36 * (θ ^ 2 / (1 - c * κ₁)) * V := by
  have g := P.gap
  have g1 : 1 - c * κ₁ ≤ 1 := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    have := mul_nonneg P.c0 (P.κ0.trans ((P.lo i).trans (P.hi i))); linarith
  have h0 := H.h0
  obtain ⟨k1, k2, k3, k4, k5⟩ := Kd_facts (e := e) P f
  obtain ⟨ub, hu⟩ : ∃ x, x = ∑ b, p b • u b := ⟨_, rfl⟩
  obtain ⟨rb, hr⟩ : ∃ x, x = ∑ b, p b • ρ b := ⟨_, rfl⟩
  let μ : β → E := fun b => (u b - Kd e κ f) + ρ b + h • a
  have ex : ∀ b, u b + ρ b + h • a = Kd e κ f + μ b := fun b => by simp only [μ]; abel
  have one : ∀ x : E, ∑ b, p b • x = x := fun x => by rw [← sum_smul, p1, one_smul]
  have mb : ∑ b, p b • μ b = (ub - Kd e κ f) + rb + h • a := by
    simp only [μ, smul_add, smul_sub, sum_add_distrib, sum_sub_distrib, one]; rw [hu, hr]
  simp only [ex]
  refine (form_step P p0 p1 μ d f).trans ?_
  -- the second moment of the kick
  have sm : ∑ b, p b * ‖μ b‖ ^ 2 ≤ ‖∑ b, p b • μ b‖ ^ 2 + (9 / 8 * (∑ b, p b * ‖u b‖ ^ 2 - ‖ub‖ ^ 2) + 9 * ∑ b, p b * ‖ρ b‖ ^ 2) := by
    have v1 := var_id p1 μ _ rfl
    have v2 := var_id p1 u ub hu
    have v3 := var_id p1 ρ rb hr
    have k : ∀ b, p b * ‖μ b - ∑ b, p b • μ b‖ ^ 2 ≤ 9 / 8 * (p b * ‖u b - ub‖ ^ 2) + 9 * (p b * ‖ρ b - rb‖ ^ 2) := fun b => by
      have e1 : μ b - ∑ b, p b • μ b = (u b - ub) + (ρ b - rb) := by rw [mb]; simp only [μ]; abel
      rw [e1]
      have := norm_add_sq_real (u b - ub) (ρ b - rb)
      have c1 : 2 * ⟪u b - ub, ρ b - rb⟫ ≤ 1 / 8 * ‖u b - ub‖ ^ 2 + 8 * ‖ρ b - rb‖ ^ 2 := by
        have := real_inner_le_norm (u b - ub) (ρ b - rb)
        nlinarith [sq_nonneg (‖u b - ub‖ - 8 * ‖ρ b - rb‖)]
      have : ‖u b - ub + (ρ b - rb)‖ ^ 2 ≤ 9 / 8 * ‖u b - ub‖ ^ 2 + 9 * ‖ρ b - rb‖ ^ 2 := by linarith
      have := mul_le_mul_of_nonneg_left this (p0 b)
      linarith
    have := sum_le_sum fun b (_ : b ∈ univ) => k b
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, v1, v2, v3] at this
    nlinarith [sq_nonneg ‖rb‖]
  have hW : ∑ b, p b * ‖u b‖ ^ 2 - ‖ub‖ ^ 2 ≤ ⟪Kd e κ f, f⟫ - ‖Kd e κ f‖ ^ 2 + χ * ‖f‖ ^ 2 := by
    obtain ⟨β', hβ⟩ : ∃ x, x = ub - Kd e κ f := ⟨_, rfl⟩
    have e1 : ub = Kd e κ f + β' := by rw [hβ]; abel
    rw [← hu, ← hβ] at bar
    rw [← hu] at firm
    have i1 : ⟪β', f - (2 : ℝ) • Kd e κ f⟫ ≤ χ * ‖f‖ * ‖f‖ :=
      (real_inner_le_norm _ _).trans (mul_le_mul bar k5 (norm_nonneg _) (mul_nonneg χ0 (norm_nonneg _)))
    rw [inner_sub_right, real_inner_smul_right] at i1
    have e2 : ⟪ub, f⟫ = ⟪Kd e κ f, f⟫ + ⟪β', f⟫ := by rw [e1, inner_add_left]
    have e3 : ‖ub‖ ^ 2 = ‖Kd e κ f‖ ^ 2 + 2 * ⟪β', Kd e κ f⟫ + ‖β'‖ ^ 2 := by rw [e1, norm_add_sq_real, real_inner_comm]
    nlinarith [sq_nonneg ‖β'‖]
  have hq : ‖∑ b, p b • μ b‖ ≤ χ * ‖f‖ + Λ * ‖d‖ + h * ‖a‖ := by
    rw [mb]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [hu]; exact bar
    · rw [hr]; exact ρ1
    · rw [norm_smul, norm_eq_abs, abs_of_pos h0]
  have hJ : ⟪d, ∑ b, p b • μ b⟫ ≤ χ * ‖f‖ * ‖d‖ + Λ * ‖d‖ ^ 2 - h * -⟪d, a⟫ := by
    rw [mb, inner_add_right, inner_add_right, real_inner_smul_right]
    have j1 : ⟪d, ub - Kd e κ f⟫ ≤ ‖d‖ * (χ * ‖f‖) := (real_inner_le_norm _ _).trans (by gcongr; rw [hu]; exact bar)
    have j2 : ⟪d, rb⟫ ≤ ‖d‖ * (Λ * ‖d‖) := (real_inner_le_norm _ _).trans (by gcongr; rw [hr]; exact ρ1)
    linarith
  have c2 : c ^ 2 ≤ 1 := pow_le_one₀ P.c0 P.c1
  have N0 : 0 ≤ θ ^ 2 / (1 - c * κ₁) := by positivity
  have b := budget (F := ‖f‖) (D := ‖d‖) (A := ‖a‖) (S₁ := ⟪Kd e κ f, f⟫) (S₂ := ‖Kd e κ f‖ ^ 2) c2 g g1 P.θ0 h0 H.hθ H.θh m0 mM H.geo H.mean1
    H.lip (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) χ0 Λ0 (norm_nonneg _) X1 X2 k1 k2 k3 hq hW ρ2 hJ V0
  have t1 : 8 * (θ ^ 2 / (1 - c * κ₁)) * (‖Kd e κ f‖ * ‖∑ b, p b • μ b‖) ≤ 8 * (θ ^ 2 / (1 - c * κ₁)) * (‖f‖ * ‖∑ b, p b • μ b‖) := by gcongr
  have t2 := mul_le_mul_of_nonneg_left sm (show 0 ≤ (1 + 3 * c ^ 2) * (θ ^ 2 / (1 - c * κ₁)) by positivity)
  have r := rate_le (e := e) P H m0 mM d f
  linarith

/-- The velocity after the kick at the midpoint `y`. -/
noncomputable def vk (s : E → E) (n : β → E → E) (K : β → E → E →L[ℝ] E) (h : ℝ) (b : β) (y v : E) : E :=
  K b y v + h • (s y + n b y)

/-- **The mean square of a coupled step.** `y`, `y'` are the midpoints and `v`, `v'` the velocities of the two copies. -/
theorem pair_ms [Nonempty ι] (P : Par c θ κ₀ κ₁ κ) (N : Dmp p e κ n K χ L ℓ) (T : Tgt s m M) (H : Cond c θ h κ₁ m M χ ℓ) (y y' v v' : E) :
    ∑ b, p b * MM e κ c θ κ₁ (y - y' + θ • (vk s n K h b y v - vk s n K h b y' v')) (c • (vk s n K h b y v - vk s n K h b y' v')) ≤
      (1 - lam c θ h κ₀ m) * MM e κ c θ κ₁ (y - y') (v - v') + 18 * (θ / (h * m)) * (L * ‖v'‖ * ‖y - y'‖) ^ 2 := by
  have ex : ∀ b, vk s n K h b y v - vk s n K h b y' v' =
      K b y (v - v') + ((K b y v' - K b y' v') + h • (n b y - n b y')) + h • (s y - s y') := fun b => by
    simp only [vk, map_sub]; module
  simp only [ex]
  have L0 := N.L0
  have mz : ∑ b, p b • (n b y - n b y') = 0 := by simp only [smul_sub, sum_sub_distrib, N.mean, sub_zero]
  have mr : ∑ b, p b • ((K b y v' - K b y' v') + h • (n b y - n b y')) = ∑ b, p b • (K b y v' - K b y' v') := by
    have k : ∀ b, p b • ((K b y v' - K b y' v') + h • (n b y - n b y')) = p b • (K b y v' - K b y' v') + h • (p b • (n b y - n b y')) :=
      fun b => by module
    simp only [k, sum_add_distrib, ← smul_sum, mz, smul_zero, add_zero]
  have r1 : ‖∑ b, p b • (K b y v' - K b y' v')‖ ≤ L * ‖v'‖ * ‖y - y'‖ :=
    le_of_sq_le_sq ((norm_mean_le N.p0 N.p1 _).trans (N.lipK y y' v')) (by positivity)
  have r2 : ∑ b, p b * ‖(K b y v' - K b y' v') + h • (n b y - n b y')‖ ^ 2 ≤
      2 * (L * ‖v'‖ * ‖y - y'‖) ^ 2 + 2 * h ^ 2 * ℓ ^ 2 * ‖y - y'‖ ^ 2 + 0 := by
    have k : ∀ b, p b * ‖(K b y v' - K b y' v') + h • (n b y - n b y')‖ ^ 2 ≤
        2 * (p b * ‖K b y v' - K b y' v'‖ ^ 2) + 2 * h ^ 2 * (p b * ‖n b y - n b y'‖ ^ 2) := fun b => by
      obtain ⟨x1, h1⟩ : ∃ x, x = K b y v' - K b y' v' := ⟨_, rfl⟩
      obtain ⟨x2, h2⟩ : ∃ x, x = n b y - n b y' := ⟨_, rfl⟩
      rw [← h1, ← h2]
      have := parallelogram_law_with_norm ℝ x1 (h • x2)
      have e2 : ‖h • x2‖ * ‖h • x2‖ = h ^ 2 * ‖x2‖ ^ 2 := by rw [norm_smul, norm_eq_abs]; nlinarith [sq_abs h]
      have : ‖x1 + h • x2‖ ^ 2 ≤ 2 * ‖x1‖ ^ 2 + 2 * (h ^ 2 * ‖x2‖ ^ 2) := by nlinarith [mul_self_nonneg ‖x1 - h • x2‖]
      have := mul_le_mul_of_nonneg_left this (N.p0 b)
      linarith
    refine (sum_le_sum fun b _ => k b).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, add_zero]
    have a1 := N.lipK y y' v'
    have a2 := mul_le_mul_of_nonneg_left (N.lipn y y') (show 0 ≤ 2 * h ^ 2 by positivity)
    linarith
  have mo := T.mono y y'
  have cc := T.coco y y'
  have fl : -⟪y - y', s y - s y'⟫ = ⟪s y' - s y, y - y'⟫ := by
    rw [real_inner_comm, ← inner_neg_left, neg_sub]
  have co := core (e := e) (u := fun b => K b y (v - v')) (ρ := fun b => (K b y v' - K b y' v') + h • (n b y - n b y')) (d := y - y') (f := v - v')
    (a := s y - s y') (Λ := L * ‖v'‖) (V := 0) P H T.m0 T.mM N.χ0 N.p0 N.p1 (N.firm y (v - v')) (N.bar y (v - v')) (by rw [mr]; exact r1)
    (by positivity) r2 le_rfl (by rw [fl]; exact mo) (by rw [fl, norm_sub_rev]; exact cc)
  simpa using co

/-- **One step against the state at rest in the mode** `x₀`. `V₀` is the mean square of the noise at the mode. -/
theorem rest_ms [Nonempty ι] (P : Par c θ κ₀ κ₁ κ) (N : Dmp p e κ n K χ L ℓ) (T : Tgt s m M) (H : Cond c θ h κ₁ m M χ ℓ) {x₀ : E}
    (h0 : s x₀ = 0) {V₀ : ℝ} (hV : ∑ b, p b * ‖n b x₀‖ ^ 2 ≤ V₀) (y v : E) :
    ∑ b, p b * MM e κ c θ κ₁ (y - x₀ + θ • vk s n K h b y v) (c • vk s n K h b y v) ≤
      (1 - lam c θ h κ₀ m) * MM e κ c θ κ₁ (y - x₀) v + 72 * (θ ^ 2 / (1 - c * κ₁)) * (h ^ 2 * V₀) := by
  have ex : ∀ b, vk s n K h b y v = K b y v + h • n b y + h • (s y - s x₀) := fun b => by simp only [vk, h0]; module
  simp only [ex]
  have V00 : 0 ≤ V₀ := le_trans (sum_nonneg fun b _ => mul_nonneg (N.p0 b) (sq_nonneg _)) hV
  have mr : ∑ b, p b • (h • n b y) = 0 := by
    have k : ∀ b, p b • (h • n b y) = h • (p b • n b y) := fun b => by module
    simp only [k, ← smul_sum, N.mean, smul_zero]
  have r2 : ∑ b, p b * ‖h • n b y‖ ^ 2 ≤ 2 * (0 * ‖y - x₀‖) ^ 2 + 2 * h ^ 2 * ℓ ^ 2 * ‖y - x₀‖ ^ 2 + 2 * h ^ 2 * V₀ := by
    have k : ∀ b, p b * ‖h • n b y‖ ^ 2 ≤ 2 * h ^ 2 * (p b * ‖n b y - n b x₀‖ ^ 2) + 2 * h ^ 2 * (p b * ‖n b x₀‖ ^ 2) := fun b => by
      have := parallelogram_law_with_norm ℝ (n b y - n b x₀) (n b x₀)
      rw [sub_add_cancel] at this
      have : ‖n b y‖ ^ 2 ≤ 2 * ‖n b y - n b x₀‖ ^ 2 + 2 * ‖n b x₀‖ ^ 2 := by nlinarith [mul_self_nonneg ‖n b y - n b x₀ - n b x₀‖]
      rw [norm_smul, mul_pow, norm_eq_abs, sq_abs]
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this (sq_nonneg h)) (N.p0 b)
      linarith
    refine (sum_le_sum fun b _ => k b).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    have a2 := mul_le_mul_of_nonneg_left (N.lipn y x₀) (show 0 ≤ 2 * h ^ 2 by positivity)
    have a3 := mul_le_mul_of_nonneg_left hV (show 0 ≤ 2 * h ^ 2 by positivity)
    linarith
  have mo := T.mono y x₀
  have cc := T.coco y x₀
  have fl : -⟪y - x₀, s y - s x₀⟫ = ⟪s x₀ - s y, y - x₀⟫ := by
    rw [real_inner_comm, ← inner_neg_left, neg_sub]
  have co := core (e := e) (u := fun b => K b y v) (ρ := fun b => h • n b y) (d := y - x₀) (f := v)
    (a := s y - s x₀) (Λ := 0) (V := 2 * h ^ 2 * V₀) P H T.m0 T.mM N.χ0 N.p0 N.p1 (N.firm y v) (N.bar y v) (by rw [mr]; simp)
    le_rfl r2 (by positivity) (by rw [fl]; exact mo) (by rw [fl, norm_sub_rev]; exact cc)
  refine co.trans (le_of_eq ?_)
  ring

/-- The variance of a damping with `firm` is at most a quarter. -/
theorem Dmp.quarter (N : Dmp p e κ n K χ L ℓ) (x v : E) : ∑ b, p b * ‖K b x v - ∑ a, p a • K a x v‖ ^ 2 ≤ 1 / 4 * ‖v‖ ^ 2 := by
  rw [var_id N.p1 (fun b => K b x v) _ rfl]
  have a := N.firm x v
  have b := real_inner_le_norm (∑ a, p a • K a x v) v
  nlinarith [sq_nonneg (‖∑ a, p a • K a x v‖ - 1 / 2 * ‖v‖)]

end RTS.RatePair
