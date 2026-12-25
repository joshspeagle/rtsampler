import RTS.Accuracy.GrowingNoise.GrowthWeightDrift

/-!
# The one-step drift of the weight, with all constants (paper: `thm:minibatch`)
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal

namespace RTS.GrowStep

open GrowDrift GrowAverage GrowWeight GrowEnergy

universe u

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem force_lo {α ζ : ℝ} (α0 : 0 < α) {y s : E} (h : ⟪y, s⟫ ≤ -α * ‖y‖ ^ 2 + ζ) :
    3 / 4 * α ^ 2 * ‖y‖ ^ 2 - α * ζ ≤ ‖s‖ ^ 2 := by
  have a : -⟪y, s⟫ ≤ ‖y‖ * ‖s‖ := (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
  have b : α * (α * ‖y‖ ^ 2 - ζ) ≤ α * (‖y‖ * ‖s‖) := by gcongr; linarith
  nlinarith [sq_nonneg (α * ‖y‖ - 2 * ‖s‖)]

theorem cross_sq {h ε cU V : ℝ} (h0 : 0 < h) (ε0 : 0 ≤ ε) (ε1 : ε ≤ 1) (cU0 : 0 < cU) {c : ℝ} (c0 : 0 ≤ c) (c1 : c ≤ 1)
    (y v : E) (hV : cU * ‖y‖ ^ 2 + 1 / 2 * ‖v‖ ^ 2 ≤ V) :
    ‖v + c • cr ε h y‖ ^ 2 ≤ 2 * ‖v‖ ^ 2 + 2 * ε * (ac ε h y * ‖y‖ ^ 2) ∧
      ‖v + c • cr ε h y‖ ^ 2 ≤ (4 + 2 / cU) * V := by
  have a : ‖c • cr ε h y‖ ^ 2 ≤ ‖cr ε h y‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg c0]
    gcongr; exact mul_le_of_le_one_left (norm_nonneg _) c1
  have b : ‖v + c • cr ε h y‖ ^ 2 ≤ 2 * ‖v‖ ^ 2 + 2 * ‖cr ε h y‖ ^ 2 := by
    calc _ ≤ (‖v‖ + ‖c • cr ε h y‖) ^ 2 := by gcongr; exact norm_add_le _ _
      _ ≤ 2 * ‖v‖ ^ 2 + 2 * ‖c • cr ε h y‖ ^ 2 := by nlinarith [sq_nonneg (‖v‖ - ‖c • cr ε h y‖)]
      _ ≤ _ := by linarith
  refine ⟨b.trans ?_, b.trans ?_⟩
  · have := cr_sq h0.le ε0 y; linarith
  · have p := cr_sq' h0.le ε0 y
    have q : ε ^ 2 * ‖y‖ ^ 2 ≤ 1 * ‖y‖ ^ 2 := by gcongr; exact pow_le_one₀ ε0 ε1
    have r : ‖y‖ ^ 2 = 1 / cU * (cU * ‖y‖ ^ 2) := by field_simp
    have w : 1 / cU * (cU * ‖y‖ ^ 2) ≤ 1 / cU * V := by gcongr; linarith [sq_nonneg ‖v‖]
    have z : ‖v‖ ^ 2 ≤ 2 * V := by linarith [mul_nonneg cU0.le (sq_nonneg ‖y‖)]
    have e : (4 + 2 / cU) * V = 4 * V + 2 * (1 / cU * V) := by ring
    rw [e]; linarith

theorem cross_damp {h ε : ℝ} (h0 : 0 < h) (h1 : h ≤ 1) (ε0 : 0 ≤ ε) (y : E) :
    h * (1 + ‖y‖ ^ 2) * ‖cr ε h y‖ ^ 2 ≤ ε * (ac ε h y * ‖y‖ ^ 2) := by
  have p : 0 < 1 + h * ‖y‖ ^ 2 := by positivity
  have a := ac_nonneg h0.le ε0 y
  have e : ‖cr ε h y‖ ^ 2 = ac ε h y * (ac ε h y * ‖y‖ ^ 2) := by
    rw [cr, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring
  have k : h * (1 + ‖y‖ ^ 2) * ac ε h y ≤ ε := by
    rw [ac, mul_div_assoc', div_le_iff₀ p]
    nlinarith [mul_nonneg h0.le (sq_nonneg ‖y‖)]
  calc _ = h * (1 + ‖y‖ ^ 2) * ac ε h y * (ac ε h y * ‖y‖ ^ 2) := by rw [e]; ring
    _ ≤ _ := by gcongr

/-- The energy after a kick with batch `b` and a refresh, before the averages. -/
theorem change {β : Type*} [Fintype β] [MeasurableSpace β] {U : E → ℝ} {s : E → E} {n : β → E → E} {K : β → E → E →L[ℝ] E}
    {ν : Measure β} {h δ α ζ Λ cU CU CY Cn ρ₀ : ℝ} (H : Model U s n K ν h δ α ζ Λ cU CU CY Cn ρ₀) {ε γ₁ γ₂ g₁ c σ : ℝ}
    (δ0 : 0 < δ) (δ1 : δ < 1) (α0 : 0 < α) (z0 : 0 ≤ ζ) (Λ0 : 0 ≤ Λ) (CY0 : 0 ≤ CY) (ε0 : 0 < ε) (ε1 : ε ≤ 1)
    (h0 : 0 < h) (h1 : h ≤ 1) (hγ₁ : γ₁ = 4 * δ ^ 2 * g₁) (γ10 : 0 < γ₁)
    (hc : 1 / 2 ≤ c) (hc1 : c ≤ 1) (σ0 : 0 ≤ σ) (cs : c ^ 2 + σ ^ 2 = 1) (gl : g₁ * h ≤ σ ^ 2) (gu : σ ^ 2 ≤ γ₂ * h)
    (a1 : 6 * γ₂ ^ 2 * h + 12 * Λ * h + 12 * (3 * ε) ≤ γ₁ / 48)
    (a2 : γ₂ * h + 6 * γ₂ ^ 2 * h ^ 2 + 12 * Λ * h ^ 2 + 12 * (3 * ε) * h ≤ 3 / 8)
    (a3 : 48 * γ₂ ^ 2 / γ₁ * ε + 2 * (CY * ε) ≤ α / 2) (a4 : 4 * Λ * h ^ 2 + 4 * (3 * ε) * h ≤ 1) (y v : E) (b : β) (ξ : E) :
    2 * (U (y + (h / 2) • (vk h v (v - K b y v) (s y) (n b y) + vr h c σ v (v - K b y v) (s y) (n b y) ξ)) - U y) +
        ‖vr h c σ v (v - K b y v) (s y) (n b y) ξ‖ ^ 2 +
        2 * ⟪cr ε h (y + (h / 2) • (vk h v (v - K b y v) (s y) (n b y) + vr h c σ v (v - K b y v) (s y) (n b y) ξ)),
          vr h c σ v (v - K b y v) (s y) (n b y) ξ⟫ - ‖v‖ ^ 2 - 2 * ⟪cr ε h y, v⟫ ≤
      2 * h * ⟪v + c • cr ε h y, n b y⟫ + (2 + 1 / δ) * (h ^ 2 * ‖n b y‖ ^ 2) - γ₁ / 24 * (h * ‖v‖ ^ 2) -
        1 / 2 * (h ^ 2 * ‖s y‖ ^ 2) - α / 2 * (h * (ac ε h y * ‖y‖ ^ 2)) + 2 * (ε * ζ) * h +
        ⟪ξ, be h c σ v (v - K b y v) (s y) (n b y) (cr ε h y)⟫ + 2 * γ₂ * h * ‖ξ‖ ^ 2 := by
  have A0 : 0 ≤ ac ε h y * ‖y‖ ^ 2 := mul_nonneg (ac_nonneg h0.le ε0.le y) (sq_nonneg _)
  have g1 : γ₁ * h ≤ 4 * δ ^ 2 * σ ^ 2 := by
    rw [hγ₁]
    calc _ = 4 * δ ^ 2 * (g₁ * h) := by ring
      _ ≤ _ := by gcongr
  have k3 : CY * h ^ 2 * (1 + ‖y‖ ^ 2) * ‖cr ε h y‖ ^ 2 ≤ CY * ε * h * (ac ε h y * ‖y‖ ^ 2) := by
    calc _ = CY * h * (h * (1 + ‖y‖ ^ 2) * ‖cr ε h y‖ ^ 2) := by ring
      _ ≤ CY * h * (ε * (ac ε h y * ‖y‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (cross_damp h0 h1 ε0.le y) (by positivity)
      _ = _ := by ring
  have hU := H.desc y ((h / 2) • (vk h v (v - K b y v) (s y) (n b y) + vr h c σ v (v - K b y v) (s y) (n b y) ξ))
  have hb := cr_lip h0.le ε0.le y (y + (h / 2) • (vk h v (v - K b y v) (s y) (n b y) +
      vr h c σ v (v - K b y v) (s y) (n b y) ξ))
  rw [add_sub_cancel_left] at hb
  exact det h0 hc hc1 σ0 cs γ10 δ0 δ1 g1 gu Λ0 (by positivity) A0 (by positivity) α0.le (by positivity) a1 a2 a3 a4
    (H.k1 b y v) (H.k2 b y v) k3 (by linarith) hb (cr_sq h0.le ε0.le y) (cr_force h0.le ε0.le z0 (H.inw y))

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {β : Type*} [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]

set_option maxHeartbeats 1000000 in
/-- **The exponential moment of the change of the energy**, over the refresh and the batch. -/
theorem expo {U : E → ℝ} {s : E → E} {n : β → E → E} {K : β → E → E →L[ℝ] E}
    {ν : Measure β} [IsProbabilityMeasure ν] {h δ α ζ Λ cU CU CY Cn ρ₀ : ℝ} (H : Model U s n K ν h δ α ζ Λ cU CU CY Cn ρ₀)
    {ε γ₁ γ₂ g₁ c σ θ kM Q : ℝ}
    (δ0 : 0 < δ) (δ1 : δ < 1) (α0 : 0 < α) (z0 : 0 ≤ ζ) (Λ0 : 0 ≤ Λ) (CY0 : 0 ≤ CY) (ε0 : 0 < ε) (ε1 : ε ≤ 1)
    (cU0 : 0 < cU) (CU0 : 0 ≤ CU) (εc : 2 * ε ^ 2 ≤ cU) (γ20 : 0 < γ₂) (θ0 : 0 < θ) (hkM : kM = 2 + 1 / δ)
    (hQ : Q = 2 * Cn ^ 2 * (1 + 1 / cU))
    (h0 : 0 < h) (h1 : h ≤ 1) (hγ₁ : γ₁ = 4 * δ ^ 2 * g₁) (γ10 : 0 < γ₁)
    (hc : 1 / 2 ≤ c) (hc1 : c ≤ 1) (σ0 : 0 ≤ σ) (cs : c ^ 2 + σ ^ 2 = 1) (gl : g₁ * h ≤ σ ^ 2) (gu : σ ^ 2 ≤ γ₂ * h)
    (a1 : 6 * γ₂ ^ 2 * h + 12 * Λ * h + 12 * (3 * ε) ≤ γ₁ / 48)
    (a2 : γ₂ * h + 6 * γ₂ ^ 2 * h ^ 2 + 12 * Λ * h ^ 2 + 12 * (3 * ε) * h ≤ 3 / 8)
    (a3 : 48 * γ₂ ^ 2 / γ₁ * ε + 2 * (CY * ε) ≤ α / 2) (a4 : 4 * Λ * h ^ 2 + 4 * (3 * ε) * h ≤ 1)
    (b1 : (kM + 2) * ρ₀ ≤ α * ε / 32) (b2 : (kM + 2) * ρ₀ ≤ 3 * α ^ 2 / 32) (b3 : 2 * (kM + 2) * Cn ^ 2 * h ≤ α * ε / 32)
    (q1 : θ * (36 * γ₂) ≤ γ₁ / 48) (q2 : θ * (39 * γ₂) ≤ 1 / 4) (q3 : θ * (12 * γ₂ * ε) ≤ α / 4)
    (q4 : θ * (16 * Q) ≤ γ₁ / 96) (q5 : θ * (16 * Q * ε) ≤ α / 8) (q6 : θ * (2 * (kM + 1) ^ 2 * Q) ≤ 1)
    (q7 : θ * ((kM + 2) * Q) ≤ 3 / 4) (q8 : θ * (4 + 2 / cU) ≤ 1 / 4) (y v : E) :
    ∃ G, G ≤ -(min (γ₁ / 96 / 2) (min (3 * α ^ 2 / 32) (α / 16 * ε / 4)) / (2 * CU + 2) *
        (min (h * En U ε h y v) 1 + h * (h * En U ε h y v))) +
        (2 * (ε * ζ) + 4 * γ₂ * Module.finrank ℝ E + (2 * (kM + 2) * Cn ^ 2 + α * ζ / 8) + α * ζ / 8 +
          2 * (γ₁ / 96 + 3 * α ^ 2 / 32 + α / 16 * ε)) * h ∧
      ∑ b, (∫⁻ ξ, ENNReal.ofReal (exp (θ / (1 + h * En U ε h y v) * (En U ε h (nx s n K h c σ b y v ξ).1
        (nx s n K h c σ b y v ξ).2 - En U ε h y v))) ∂stdGaussian E) * ν {b} ≤
        ENNReal.ofReal (exp (θ / (1 + h * En U ε h y v) * G)) := by
  have kM0 : 0 ≤ kM := by rw [hkM]; positivity
  have c0' : 0 ≤ c := by linarith
  have Q0 : 0 ≤ Q := by rw [hQ]; positivity
  obtain ⟨V, hV⟩ : ∃ V, V = En U ε h y v := ⟨_, rfl⟩
  have Vlo : cU * ‖y‖ ^ 2 + 1 / 2 * ‖v‖ ^ 2 ≤ V := hV ▸ En_lo h0.le ε0.le εc H.lo y v
  have Vup : V ≤ (2 * CU + 2) * (1 + ‖y‖ ^ 2 + ‖v‖ ^ 2) := by rw [hV]; exact En_up h0.le ε0.le ε1 H.up CU0 y v
  have V0 : 0 ≤ V := le_trans (by positivity) Vlo
  have pV : 0 < 1 + h * V := by positivity
  obtain ⟨l, hl⟩ : ∃ l, l = θ / (1 + h * V) := ⟨_, rfl⟩
  have l0 : 0 ≤ l := by rw [hl]; positivity
  have lθ : l ≤ θ := by rw [hl]; exact div_le_self θ0.le (by nlinarith [mul_nonneg h0.le V0])
  have lV : ∀ {x k : ℝ}, x ≤ k * (1 + h * V) → l * x ≤ θ * k := fun {x k} hx => by
    calc l * x ≤ l * (k * (1 + h * V)) := by gcongr
      _ = _ := by rw [hl]; field_simp
  rw [← hV, ← hl]
  obtain ⟨A, hA⟩ : ∃ A, A = ac ε h y * ‖y‖ ^ 2 := ⟨_, rfl⟩
  have A0 : 0 ≤ A := by rw [hA]; exact mul_nonneg (ac_nonneg h0.le ε0.le y) (sq_nonneg _)
  obtain ⟨q, hq⟩ : ∃ q, q = v + c • cr ε h y := ⟨_, rfl⟩
  obtain ⟨Bn, hBn⟩ : ∃ Bn, Bn = ∑ b, ν.real {b} * (h ^ 2 * ‖n b y‖ ^ 2) := ⟨_, rfl⟩
  have cq := cross_sq h0 ε0.le ε1 cU0 c0' hc1 y v Vlo
  rw [← hq, ← hA] at cq
  have nn : ∀ b, ‖n b y‖ ^ 2 ≤ 2 * Cn ^ 2 * (1 + ‖y‖ ^ 2) := fun b => by
    calc _ ≤ (Cn * (1 + ‖y‖)) ^ 2 := by gcongr; exact H.grow b y
      _ = Cn ^ 2 * (1 + ‖y‖) ^ 2 := by ring
      _ ≤ Cn ^ 2 * (2 * (1 + ‖y‖ ^ 2)) := by gcongr; nlinarith [sq_nonneg (1 - ‖y‖)]
      _ = _ := by ring
  have hy : h * ‖y‖ ^ 2 ≤ 1 / cU * (h * V) := by
    have : cU * ‖y‖ ^ 2 ≤ V := by linarith [sq_nonneg ‖v‖]
    calc h * ‖y‖ ^ 2 = 1 / cU * (h * (cU * ‖y‖ ^ 2)) := by field_simp
      _ ≤ _ := by gcongr
  have hV0 : 0 ≤ h * V := by positivity
  have hH : ∀ b ξ, En U ε h (nx s n K h c σ b y v ξ).1 (nx s n K h c σ b y v ξ).2 - V ≤
      2 * h * ⟪q, n b y⟫ + kM * (h ^ 2 * ‖n b y‖ ^ 2) - γ₁ / 24 * (h * ‖v‖ ^ 2) - 1 / 2 * (h ^ 2 * ‖s y‖ ^ 2) -
        α / 2 * (h * A) + 2 * (ε * ζ) * h + ⟪ξ, be h c σ v (v - K b y v) (s y) (n b y) (cr ε h y)⟫ +
        2 * γ₂ * h * ‖ξ‖ ^ 2 := fun b ξ => by
    have k := change H δ0 δ1 α0 z0 Λ0 CY0 ε0 ε1 h0 h1 hγ₁ γ10 hc hc1 σ0 cs gl gu a1 a2 a3 a4 y v b ξ
    rw [hV, hkM, hq, hA]
    unfold En nx
    linarith
  have st := step (ν := ν) (β := β) (E := E) (h := h) (l := l) (θ := θ) (t := θ * Q) (γ₁ := γ₁) (γ₂ := γ₂) (ε := ε)
    (α := α) (C₁ := 2 * (ε * ζ)) (P := h * ‖v‖ ^ 2) (S := h ^ 2 * ‖s y‖ ^ 2) (A := h * A) (Bn := Bn) (kM := kM) (q := q)
    (m := fun b => n b y) (M := fun b => h ^ 2 * ‖n b y‖ ^ 2)
    (H := fun b ξ => En U ε h (nx s n K h c σ b y v ξ).1 (nx s n K h c σ b y v ξ).2 - V)
    (bb := fun b => be h c σ v (v - K b y v) (s y) (n b y) (cr ε h y))
    h0 h1 kM0 l0 lθ (by positivity) (by positivity) (by positivity) (by positivity) γ20.le (fun b => rfl) (H.mean y) hBn.symm hH
    (fun b => by
      have k := be_sq (n := n b y) (s := s y) h0 c0' hc1 gu δ0 δ1 (H.k1 b y v) (cr_sq h0.le ε0.le y)
      rw [← hA] at k; exact k)
    (by
      calc h * ‖q‖ ^ 2 ≤ h * (2 * ‖v‖ ^ 2 + 2 * ε * A) := by gcongr; exact cq.1
        _ = _ := by ring)
    (by
      refine (lV (k := 4 + 2 / cU) ?_).trans q8
      calc h * ‖q‖ ^ 2 ≤ h * ((4 + 2 / cU) * V) := by gcongr; exact cq.2
        _ = (4 + 2 / cU) * (h * V) := by ring
        _ ≤ _ := by gcongr; linarith)
    (fun b => lV (by
      calc h * ‖n b y‖ ^ 2 ≤ h * (2 * Cn ^ 2 * (1 + ‖y‖ ^ 2)) := by gcongr; exact nn b
        _ = 2 * Cn ^ 2 * (h + h * ‖y‖ ^ 2) := by ring
        _ ≤ 2 * Cn ^ 2 * (1 + 1 / cU * (h * V)) := by gcongr
        _ ≤ 2 * Cn ^ 2 * ((1 + 1 / cU) * (1 + h * V)) := by
            gcongr
            have : 0 ≤ 1 / cU := by positivity
            nlinarith
        _ = _ := by rw [hQ]; ring))
    q1 q2 q3 (by linarith) (by linarith) (by linarith) (by linarith)
  refine ⟨_, ?_, st⟩
  have hS := force_lo α0 (H.inw y)
  have nl := noise_le (S := h ^ 2 * ‖s y‖ ^ 2) (B := Bn) (k := kM + 2) (Cn := Cn) (ρ₀ := ρ₀) h0 h1 ε0 α0 z0 (sq_nonneg ‖y‖)
      (by linarith) b1 b2 b3
    (by gcongr)
    (by
      have := H.small y
      rw [mul_sum] at this
      rw [hBn]
      refine le_trans (le_of_eq (sum_congr rfl fun b _ => by ring)) this)
    (by
      have m1 := mass ν
      rw [hBn]
      calc _ ≤ ∑ b, ν.real {b} * (h ^ 2 * (2 * Cn ^ 2 * (1 + ‖y‖ ^ 2))) := by
            refine sum_le_sum fun b _ => ?_
            have : 0 ≤ ν.real {b} := measureReal_nonneg
            gcongr; exact nn b
        _ = _ := by rw [← sum_mul, m1]; ring)
  have ds := diss (h := h) (ε := ε) (a₁ := γ₁ / 96) (a₂ := 3 * α ^ 2 / 32) (a₃ := α / 16) (C := 2 * CU + 2) (x := ‖y‖ ^ 2)
    (y := ‖v‖ ^ 2) (V := V) h0 h1 ε0 (by positivity) (by positivity) (by positivity) (by linarith) (sq_nonneg _) (sq_nonneg _)
        Vup
  have eA : h * A = h * (ε / (1 + h * ‖y‖ ^ 2) * ‖y‖ ^ 2) := by rw [hA]; rfl
  rw [← eA] at nl ds
  have hS' : 3 * α ^ 2 / 32 * (h ^ 2 * ‖y‖ ^ 2) ≤ 1 / 8 * (h ^ 2 * ‖s y‖ ^ 2) + α * ζ / 8 * h := by
    have k1 : h ^ 2 * (3 / 4 * α ^ 2 * ‖y‖ ^ 2 - α * ζ) ≤ h ^ 2 * ‖s y‖ ^ 2 := by gcongr
    have k2 : α * ζ / 8 * h ^ 2 ≤ α * ζ / 8 * h := by gcongr; nlinarith
    linarith
  linarith

set_option maxHeartbeats 1000000 in
/-- **The drift in one step.** The bound `ρ₀` on the noise at `‖y‖ ≥ 1 / h` does not depend on the constants `ζ`, `CU`, `Cn`. -/
theorem drift {δ α Λ cU CY g₁ γ₂ : ℝ} (δ0 : 0 < δ) (δ1 : δ < 1) (α0 : 0 < α) (Λ0 : 0 ≤ Λ) (cU0 : 0 < cU) (CY0 : 0 ≤ CY)
    (g10 : 0 < g₁) (g20 : 0 < γ₂) :
    ∃ ε, 0 < ε ∧ ε ≤ 1 ∧ 2 * ε ^ 2 ≤ cU ∧ ∃ ρ₀, 0 < ρ₀ ∧ ∀ ζ CU Cn : ℝ, 0 ≤ ζ → 0 ≤ CU → 0 ≤ Cn →
      ∃ θ, 0 < θ ∧ ∃ h₁, 0 < h₁ ∧ h₁ ≤ 1 ∧ ∃ c₁, 0 < c₁ ∧ ∃ D, 0 ≤ D ∧
        ∀ {β : Type u} [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] (ν : Measure β)
          [IsProbabilityMeasure ν] (h : ℝ), 0 < h → h ≤ h₁ →
          ∀ (U : E → ℝ) (s : E → E) (n : β → E → E) (K : β → E → E →L[ℝ] E), Model U s n K ν h δ α ζ Λ cU CU CY Cn ρ₀ →
            ∀ c σ, 1 / 2 ≤ c → c ≤ 1 → 0 ≤ σ → c ^ 2 + σ ^ 2 = 1 → g₁ * h ≤ σ ^ 2 → σ ^ 2 ≤ γ₂ * h → ∀ y v : E,
              ∑ b, (∫⁻ ξ, ENNReal.ofReal (wt θ h (En U ε h (nx s n K h c σ b y v ξ).1 (nx s n K h c σ b y v ξ).2))
                ∂stdGaussian E) * ν {b} ≤ ENNReal.ofReal ((1 - c₁ * h) * wt θ h (En U ε h y v) + D * h) := by
  obtain ⟨γ₁, hγ₁⟩ : ∃ γ₁, γ₁ = 4 * δ ^ 2 * g₁ := ⟨_, rfl⟩
  have γ10 : 0 < γ₁ := by rw [hγ₁]; positivity
  obtain ⟨R, hR⟩ : ∃ R, R = 48 * γ₂ ^ 2 / γ₁ + 2 * CY + 1 := ⟨_, rfl⟩
  have R0 : 0 < R := by rw [hR]; positivity
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min 1 (min (cU / 2) (min (γ₁ / 3456) (α / (2 * R)))) := ⟨_, rfl⟩
  have ε0 : 0 < ε := by rw [hε]; positivity
  have ε1 : ε ≤ 1 := by rw [hε]; exact min_le_left _ _
  have ε2 : ε ≤ cU / 2 := by rw [hε]; exact (min_le_right _ _).trans (min_le_left _ _)
  have ε3 : ε ≤ γ₁ / 3456 := by rw [hε]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have ε4 : ε * (2 * R) ≤ α := by
    rw [← le_div_iff₀ (by positivity), hε]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have εc : 2 * ε ^ 2 ≤ cU := by nlinarith
  obtain ⟨kM, hkM⟩ : ∃ kM, kM = 2 + 1 / δ := ⟨_, rfl⟩
  have kM0 : 0 ≤ kM := by rw [hkM]; positivity
  have kB : 0 < kM + 2 := by linarith
  obtain ⟨ρ₀, hρ⟩ : ∃ ρ₀, ρ₀ = min (α * ε / 32) (3 * α ^ 2 / 32) / (kM + 2) := ⟨_, rfl⟩
  have ρ0 : 0 < ρ₀ := by rw [hρ]; positivity
  have ρe : (kM + 2) * ρ₀ = min (α * ε / 32) (3 * α ^ 2 / 32) := by rw [hρ]; field_simp
  refine ⟨ε, ε0, ε1, εc, ρ₀, ρ0, fun ζ CU Cn z0 CU0 Cn0 => ?_⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 2 * Cn ^ 2 * (1 + 1 / cU) := ⟨_, rfl⟩
  have Q0 : 0 ≤ Q := by rw [hQ]; positivity
  -- the exponent of the weight
  obtain ⟨T, hT⟩ : ∃ T, T = 36 * γ₂ / (γ₁ / 48) + 39 * γ₂ / (1 / 4) + 12 * γ₂ * ε / (α / 4) + 16 * Q / (γ₁ / 96) +
    16 * Q * ε / (α / 8) + 2 * (kM + 1) ^ 2 * Q / 1 + (kM + 2) * Q / (3 / 4) + (4 + 2 / cU) / (1 / 4) + 1 := ⟨_, rfl⟩
  have p1 : 0 ≤ 36 * γ₂ / (γ₁ / 48) := by positivity
  have p2 : 0 ≤ 39 * γ₂ / (1 / 4) := by positivity
  have p3 : 0 ≤ 12 * γ₂ * ε / (α / 4) := by positivity
  have p4 : 0 ≤ 16 * Q / (γ₁ / 96) := by positivity
  have p5 : 0 ≤ 16 * Q * ε / (α / 8) := by positivity
  have p6 : 0 ≤ 2 * (kM + 1) ^ 2 * Q / 1 := by positivity
  have p7 : 0 ≤ (kM + 2) * Q / (3 / 4) := by positivity
  have p8 : 0 ≤ (4 + 2 / cU) / (1 / 4) := by positivity
  have T0 : 0 < T := by rw [hT]; positivity
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = 1 / T := ⟨_, rfl⟩
  have θ0 : 0 < θ := by rw [hθ]; positivity
  have q1 : θ * (36 * γ₂) ≤ γ₁ / 48 := by rw [hθ]; exact ratio (by positivity) T0 (by rw [hT]; linarith)
  have q2 : θ * (39 * γ₂) ≤ 1 / 4 := by rw [hθ]; exact ratio (by positivity) T0 (by rw [hT]; linarith)
  have q3 : θ * (12 * γ₂ * ε) ≤ α / 4 := by rw [hθ]; exact ratio (by positivity) T0 (by rw [hT]; linarith)
  have q4 : θ * (16 * Q) ≤ γ₁ / 96 := by rw [hθ]; exact ratio (by positivity) T0 (by rw [hT]; linarith)
  have q5 : θ * (16 * Q * ε) ≤ α / 8 := by rw [hθ]; exact ratio (by positivity) T0 (by rw [hT]; linarith)
  have q6 : θ * (2 * (kM + 1) ^ 2 * Q) ≤ 1 := by rw [hθ]; exact ratio (by positivity) T0 (by rw [hT]; linarith)
  have q7 : θ * ((kM + 2) * Q) ≤ 3 / 4 := by rw [hθ]; exact ratio (by positivity) T0 (by rw [hT]; linarith)
  have q8 : θ * (4 + 2 / cU) ≤ 1 / 4 := by rw [hθ]; exact ratio (by positivity) T0 (by rw [hT]; linarith)
  -- the final constants
  obtain ⟨C, hC⟩ : ∃ C, C = 2 * CU + 2 := ⟨_, rfl⟩
  have C1 : 1 ≤ C := by rw [hC]; linarith
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ = min (γ₁ / 96 / 2) (min (3 * α ^ 2 / 32) (α / 16 * ε / 4)) / C := ⟨_, rfl⟩
  have c00 : 0 < c₀ := by rw [hc₀]; positivity
  obtain ⟨C₄, hC₄⟩ : ∃ C₄, C₄ = 2 * (ε * ζ) + 4 * γ₂ * Module.finrank ℝ E + (2 * (kM + 2) * Cn ^ 2 + α * ζ / 8) + α * ζ / 8 +
    2 * (γ₁ / 96 + 3 * α ^ 2 / 32 + α / 16 * ε) := ⟨_, rfl⟩
  have C40 : 0 ≤ C₄ := by rw [hC₄]; positivity
  obtain ⟨h₂, h20, h21, c₁, c10, D, D0, cl⟩ := close θ0 c00 C40
  obtain ⟨T', hT'⟩ : ∃ T', T' = (6 * γ₂ ^ 2 + 12 * Λ) / (γ₁ / 96) + (γ₂ + 6 * γ₂ ^ 2 + 12 * Λ + 36) / (3 / 8) +
      (4 * Λ + 12) / 1 +
    2 * (kM + 2) * Cn ^ 2 / (α * ε / 32) + 1 := ⟨_, rfl⟩
  have r1 : 0 ≤ (6 * γ₂ ^ 2 + 12 * Λ) / (γ₁ / 96) := by positivity
  have r2 : 0 ≤ (γ₂ + 6 * γ₂ ^ 2 + 12 * Λ + 36) / (3 / 8) := by positivity
  have r3 : 0 ≤ (4 * Λ + 12) / 1 := by positivity
  have r4 : 0 ≤ 2 * (kM + 2) * Cn ^ 2 / (α * ε / 32) := by positivity
  have T'0 : 0 < T' := by rw [hT']; positivity
  refine ⟨θ, θ0, min h₂ (1 / T'), by positivity, (min_le_left _ _).trans h21, c₁, c10, D, D0,
    fun {β} _ _ _ ν hν h h0 hh U s n K H c σ hc hc1 σ0 cs gl gu y v => ?_⟩
  have h2 : h ≤ h₂ := hh.trans (min_le_left _ _)
  have h1 : h ≤ 1 := h2.trans h21
  have hT1 : h ≤ 1 / T' := hh.trans (min_le_right _ _)
  have small : ∀ {x r : ℝ}, 0 ≤ x → 0 < r → x / r ≤ T' → h * x ≤ r := fun {x r} x0 r0 hx =>
    (mul_le_mul_of_nonneg_right hT1 x0).trans (ratio r0 T'0 hx)
  have w1 : h * (6 * γ₂ ^ 2 + 12 * Λ) ≤ γ₁ / 96 := small (by positivity) (by positivity) (by rw [hT']; linarith)
  have w2 : h * (γ₂ + 6 * γ₂ ^ 2 + 12 * Λ + 36) ≤ 3 / 8 := small (by positivity) (by positivity) (by rw [hT']; linarith)
  have w3 : h * (4 * Λ + 12) ≤ 1 := small (by positivity) (by positivity) (by rw [hT']; linarith)
  have w4 : h * (2 * (kM + 2) * Cn ^ 2) ≤ α * ε / 32 := small (by positivity) (by positivity) (by rw [hT']; linarith)
  have hh2 : h ^ 2 ≤ h := by nlinarith
  have c0' : 0 ≤ c := by linarith
  have k1 : ε * h ≤ 1 * h := by gcongr
  obtain ⟨G, hG, st⟩ := expo (Q := Q) H δ0 δ1 α0 z0 Λ0 CY0 ε0 ε1 cU0 CU0 εc g20 θ0 hkM hQ h0 h1 hγ₁ γ10 hc hc1 σ0 cs gl gu
    (by linarith)
    (by
      have : 12 * Λ * h ^ 2 ≤ 12 * Λ * h := by gcongr
      have : 6 * γ₂ ^ 2 * h ^ 2 ≤ 6 * γ₂ ^ 2 * h := by gcongr
      linarith)
    (by rw [hR] at ε4; linarith)
    (by
      have : 4 * Λ * h ^ 2 ≤ 4 * Λ * h := by gcongr
      linarith)
    (by rw [ρe]; exact min_le_left _ _) (by rw [ρe]; exact min_le_right _ _) (by linarith) q1 q2 q3 q4 q5 q6 q7 q8 y v
  rw [← hC₄, ← hC, ← hc₀] at hG
  have V0 : ∀ y v, 0 ≤ En U ε h y v := fun y v => le_trans (by positivity) (En_lo h0.le ε0.le εc H.lo y v)
  obtain ⟨V, hV⟩ : ∃ V, V = En U ε h y v := ⟨_, rfl⟩
  have fin := cl h h0 h2 V (hV ▸ V0 y v) G (by rw [hV]; exact hG)
  rw [← hV] at st ⊢
  have w0 : 0 ≤ wt θ h V := (wt_pos h0 (hV ▸ V0 y v)).le
  calc _ ≤ ∑ b, (∫⁻ ξ, ENNReal.ofReal (wt θ h V) * ENNReal.ofReal (exp (θ / (1 + h * V) *
        (En U ε h (nx s n K h c σ b y v ξ).1 (nx s n K h c σ b y v ξ).2 - V))) ∂stdGaussian E) * ν {b} := by
        gcongr with b _ ξ
        rw [← ENNReal.ofReal_mul w0]
        exact ENNReal.ofReal_le_ofReal (wt_step h0 θ0.le (hV ▸ V0 y v) (V0 _ _))
    _ = ENNReal.ofReal (wt θ h V) * ∑ b, (∫⁻ ξ, ENNReal.ofReal (exp (θ / (1 + h * V) *
        (En U ε h (nx s n K h c σ b y v ξ).1 (nx s n K h c σ b y v ξ).2 - V))) ∂stdGaussian E) * ν {b} := by
        rw [Finset.mul_sum]
        refine sum_congr rfl fun b _ => ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_assoc]
    _ ≤ ENNReal.ofReal (wt θ h V) * ENNReal.ofReal (exp (θ / (1 + h * V) * G)) := by gcongr
    _ = ENNReal.ofReal (wt θ h V * exp (θ / (1 + h * V) * G)) := (ENNReal.ofReal_mul w0).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal fin

end RTS.GrowStep
