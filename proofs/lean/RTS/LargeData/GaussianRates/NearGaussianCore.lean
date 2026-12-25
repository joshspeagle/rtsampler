import RTS.LargeData.GaussianRates.BatchCloseToMode

/-!
# The step rule near a Gaussian target (paper: `prop:near-gauss`, `alg:directional`)

`core`: every stationary law of the algorithm with finite second moments has second moments of the position between `a' - 2.3 A₀ η` and `A₀ + 2.3 A₀ η`
times those of the target, where `a'` and `A₀` are the constants of the Gaussian case for the errors at the mode. The number `η` is explicit and contains the
change of the scores and of their errors relative to the mode. The midpoints, where the scores are evaluated, have a similar upper bound. The fourth moment of the velocity enters as a hypothesis, which `GsrRule.near_gauss` removes.
-/

open Finset Real MeasureTheory Measure ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.GsrAlg

open ChainStep (mid)
open AlgoTwo BatchVar CutSharp DampCov NoiseLimit HalvesRule RandomStep RateAlgo RateEnergy GsrForm GsrPair GsrLaw GsrStep GsrLoss GsrDef GsrNear GsrThm GsrBatch

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] {w : ι → ℝ} {ξ : ι → E → E} {s : E → E} {H : E →L[ℝ] E} {m : E}
variable [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))] {ν : Measure ((J → ι) × (J → ι))} [IsProbabilityMeasure ν]

/-- **The comparison with the Gaussian case, for a given bound of the fourth moment.** The fourth moment of the velocity is assumed to be at most `(t M₄)²` whenever the second moments are at most
`t²` times the comparison form. -/
theorem core (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (m0 : ∀ y, ∑ i, w i • ξ i y = 0) (hN : 2 ≤ Fintype.card J)
    (hν : ∀ b, ν.real {b} = pp (pr w) b) {l Λ h γ c : ℝ} (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (l0 : 0 < l) (hl : ∀ x, l * ‖x‖ ^ 2 ≤ ⟪H x, x⟫)
    (hΛ : ∀ x, ⟪H x, x⟫ ≤ Λ * ‖x‖ ^ 2) (h0 : 0 < h) (hγ : 0 < γ) (hH : h ^ 2 * Λ ≤ 0.16) (hc : c = exp (-γ * h)) (c2 : 1 / 2 ≤ c)
    -- the change of the score and of the errors
    {n₀ ℓ ρ ε : ℝ} (cs : Continuous s) (cξ : ∀ i, Continuous (ξ i)) (n0 : 0 ≤ n₀) (hn : ∀ i y, ‖ξ i y‖ ≤ n₀) (ℓ0 : 0 ≤ ℓ)
    (hℓ : ∀ x y, ∑ i, w i * ‖ξ i x - ξ i y‖ ^ 2 ≤ ℓ ^ 2 * ‖x - y‖ ^ 2) (ρ0 : 0 ≤ ρ) (hρ : ∀ y, ∑ i, w i * ‖ξ i y - ξ i m‖ ^ 2 ≤ ρ ^ 2)
    (ε0 : 0 ≤ ε) (ε1 : ε ≤ 1) (score : ∀ y, ‖s y + H (y - m)‖ ≤ ε * ‖H (y - m)‖)
    -- the errors at the mode
    {S2 z a a' A₀ : ℝ} (hS : ∀ e, ⟪Cv w (fun i => ξ i m) e, e⟫ ≤ S2 * ‖e‖ ^ 2) (S0 : 0 ≤ S2) (hz : z = h ^ 2 * S2 / (2 * Fintype.card J))
    (a0 : 0 < a) (hA : ∀ e, a * ‖e‖ ^ 2 ≤ ⟪e - Ag J w (fun i => ξ i m) h e, e⟫)
    (ha : a' = 0.514 ∧ A₀ = max 1.485 (1 + 0.944 * (exc J w (fun i => ξ i m) h / tanh (γ * h / 2))) ∨
      a' = 0.841 ∧ A₀ = 1.146 ∧ Rule J w (fun i => ξ i m) γ h)
    -- the stationary law
    {μ : Measure (E × E)} [IsProbabilityMeasure μ] (f2 : Fin2 m μ) (inv : Pa ν s ξ h γ ∘ₘ μ = μ)
    {M₄ : ℝ} (M0 : 0 ≤ M₄) (h4 : ∀ (I V : E →L[ℝ] E) (q : ℝ), q ≤ 2 → Dat (pp (pr w)) (fun b : (J → ι) × (J → ι) => Kb ξ h b m) (Ag J w (fun i => ξ i m) h) H I V h c
      √(1 - exp (-2 * γ * h)) q (19 / 32 * min z (3 / 2)) l → ∀ t : ℝ, 1 ≤ t → (∀ z, ∫ o, lin m z o ^ 2 ∂μ ≤ t ^ 2 * Gs I V z) →
      ∫⁻ o, ENNReal.ofReal (‖o.2‖ ^ 4) ∂μ ≤ ENNReal.ofReal ((t * M₄) ^ 2))
    -- the constants
    {d δ L θ Q r F P η : ℝ} (hd : d = Module.finrank ℝ E) (hδ : δ = 11 / 16 * h ^ 2 * (n₀ * ρ / (Fintype.card J - 1)))
    (hL : L = 11 / 16 * h ^ 2 * (n₀ * ℓ / (Fintype.card J - 1))) (hθ : θ = h * ρ / √(2 * Fintype.card J))
    (hQ : Q = (1 - c) * (1 - c + 19 / 32 * min z (3 / 2)) / (h ^ 2 * l)) (hr : r = 0.35 * (1 - c ^ 2) / (1 + Q))
    (hF : F = 2.5 * δ * √d + 1.9 * h * ε * (√Λ * √d) + 1.8 * θ)
    (hP : P = 2.1 * h * ε * (√Λ * √d) + 2 / a * (1.5 * δ ^ 2 * √d + 5.5 * h * δ * (√Λ * √d) + 1.7 * h * L * M₄))
    (hη : η = P / (2 * √(r * a)) + F * (2 + 4 * √z + F) / a) (small : 1.7 * η ≤ 1 / 4) :
    ∃ I : E →L[ℝ] E, (∀ x, H (I x) = x) ∧ ∀ u : E, (a' - 2.3 * A₀ * η) * ⟪u, I u⟫ ≤ ∫ o, ⟪u, o.1 - m⟫ ^ 2 ∂μ ∧
      ∫ o, ⟪u, o.1 - m⟫ ^ 2 ∂μ ≤ (A₀ + 2.3 * A₀ * η) * ⟪u, I u⟫ ∧ ∫ o, ⟪u, mid h o - m⟫ ^ 2 ∂μ ≤ 1.08 * (A₀ + 2.3 * A₀ * η) * ⟪u, I u⟫ := by
  have hH' : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ 0.16 * ‖x‖ ^ 2 := fun x => by
    calc _ ≤ h ^ 2 * (Λ * ‖x‖ ^ 2) := by gcongr; exact hΛ x
      _ = (h ^ 2 * Λ) * ‖x‖ ^ 2 := by ring
      _ ≤ _ := by gcongr
  have hξ := m0 m
  -- the two cases give the same data
  obtain ⟨q, I, V, q0, q1, D, Γ, b1, l1⟩ : ∃ (q : ℝ) (I V : E →L[ℝ] E), 0 < q ∧ q ≤ 1.94125 ∧
      Dat (pp (pr w)) (Kg J (fun i => ξ i m) h) (Ag J w (fun i => ξ i m) h) H I V h (exp (-γ * h)) √(1 - exp (-2 * γ * h)) q
      (19 / 32 * min (h ^ 2 * S2 / (2 * Fintype.card J)) (3 / 2)) l ∧ ∃ Γ : E × E → ℝ, (∀ z, a' * Gs I V z ≤ Γ z ∧ Γ z ≤ A₀ * Gs I V z) ∧
      ∀ X : Measure (E × E), Fin2 m X → ∃ C' ρ, 0 ≤ C' ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ k z,
        |∫ x, lin m z x ^ 2 ∂run J w (fun i => ξ i m) H m h γ X k - Γ z| ≤ C' * ρ ^ k * Gs I V z := by
    rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl, hR⟩
    · obtain ⟨I, V, t⟩ := algo_dat (m := m) w0 w1 hξ hN sH l0 hl h0 hγ hH' hS S0; exact ⟨_, I, V, by norm_num, le_rfl, t⟩
    · obtain ⟨I, V, t⟩ := algo_rule (m := m) w0 w1 hξ hN sH l0 hl h0 hγ hH' hS S0 hR; exact ⟨_, I, V, by norm_num, by norm_num, t⟩
  have A1 : 1 ≤ A₀ := by
    rcases ha with ⟨-, rfl⟩ | ⟨-, rfl, -⟩
    · exact le_trans (by norm_num) (le_max_left _ _)
    · norm_num
  have eK : (fun b : (J → ι) × (J → ι) => Kb ξ h b m) = Kg J (fun i => ξ i m) h := funext fun b => Kb_at ξ h b m
  -- the law of the comparison
  obtain ⟨μ₀, pμ, inv0, f0, -⟩ := law_exists (n := nv (av fun i => ξ i m)) (m := m) D hν
  have lim : ∀ X : Measure (E × E), Fin2 m X → ∃ C γ', 0 ≤ C ∧ 0 < γ' ∧ γ' < 1 ∧ ∀ k z,
      |∫ w, lin m z w ^ 2 ∂law (pp (pr w)) (Kg J (fun i => ξ i m) h) H (nv (av fun i => ξ i m)) m h (exp (-γ * h)) √(1 - exp (-2 * γ * h)) X k - Γ z| ≤
        C * γ' ^ k * Gs I V z := fun X hX => by
    obtain ⟨C, ρ, h1, h2, h3, k⟩ := l1 X hX
    exact ⟨C, ρ, h1, h2, h3, fun j z => by rw [← run_law hN]; exact k j z⟩
  have mom := stat_moments hν lim f0 inv0
  have top : ∀ z, ∫ w, lin m z w ^ 2 ∂μ₀ ≤ A₀ * Gs I V z := fun z => by rw [mom]; exact (b1 z).2
  -- the lower bound of the damping
  have α2 := D.Aα
  have mn := min_le_left (h ^ 2 * S2 / (2 * Fintype.card J)) (3 / 2)
  have mr := min_le_right (h ^ 2 * S2 / (2 * Fintype.card J)) (3 / 2)
  have z0 : 0 ≤ min (h ^ 2 * S2 / (2 * Fintype.card J)) (3 / 2) := le_min (by positivity) (by norm_num)
  have aα : a ≤ 19 / 32 * min (h ^ 2 * S2 / (2 * Fintype.card J)) (3 / 2) := by
    obtain ⟨e, he⟩ := exists_ne (0 : E)
    exact le_of_mul_le_mul_right ((hA e).trans (α2 e)) (pow_pos (norm_pos_iff.mpr he) 2)
  have Λ0 : 0 ≤ Λ := by
    obtain ⟨e, he⟩ := exists_ne (0 : E)
    have k := (hl e).trans (hΛ e)
    exact l0.le.trans (le_of_mul_le_mul_right k (pow_pos (norm_pos_iff.mpr he) 2))
  have D' : Dat (pp (pr w)) (fun b : (J → ι) × (J → ι) => Kb ξ h b m) (Ag J w (fun i => ξ i m) h) H I V h c √(1 - exp (-2 * γ * h)) q
      (19 / 32 * min z (3 / 2)) l := by rw [eK, hc, hz]; exact D
  have N := near_alg (J := J) (h := h) w0 w1 m0 hN cs cξ h0.le n0 hn ℓ0 hℓ ρ0 hρ ε0 score
  rw [← hδ, ← hL, ← hθ] at N
  have inv' : rk (ν.prod (stdGaussian E)) (Fs s (nb ξ) (Kb ξ h) h c √(1 - exp (-2 * γ * h))) ∘ₘ μ = μ := by
    have := inv
    rw [Pa, step_eq hN] at this
    rw [hc]; exact this
  have eη : et δ L ε θ h Λ (Module.finrank ℝ E) a z M₄ (rl h c (19 / 32 * min z (3 / 2)) l) = η := by
    have e1 : rl h c (19 / 32 * min z (3 / 2)) l = r := by rw [rl, tw, Qh, ← hQ, hr]; ring
    rw [e1, ← hd, et, C1, C2, Fc, ← hF, ← hP, ← hη]
  have k := near (zb := z) D' N hν f2 inv' (by linarith) hΛ Λ0 (by rw [hz]; linarith) c2 ε1 a0 (by linarith) hA
    (fun e => by rw [eK]; exact marg w0 w1 hξ hN q0 q1 e) (fun e => by rw [hz]; exact zb_le w0 w1 hξ hN hS e) (by rw [hz]; linarith) M0 (h4 I V q (by linarith) D') f0
    (by rw [eK, hc]; exact inv0) A1 top (by rw [eη]; exact small)
  refine ⟨I, fun x => by have := D.st.HJ x; exact this, fun u => ?_⟩
  have k0 := k (u, 0)
  have b0 := b1 (u, 0)
  rw [mom, eη] at k0
  have gs : Gs I V (u, 0) = ⟪u, I u⟫ := by simp [Gs]
  have ln : ∀ o : E × E, lin m (u, 0) o = ⟪u, o.1 - m⟫ := fun o => by simp [lin]
  simp only [ln, gs] at k0 b0
  have k1 := abs_le.mp k0
  -- the midpoint
  have η0 : 0 ≤ η := by
    have d0 := N.δ0
    have t0 := N.θ0
    have x0 := N.L0
    have F0 : 0 ≤ F := by rw [hF]; positivity
    have P0 : 0 ≤ P := by rw [hP]; positivity
    rw [hη]; positivity
  have t0 : 0 ≤ A₀ + 2.3 * A₀ * η := by positivity
  have pm := GsrSize.pos1 (μ := μ) (m := m) (t := √(A₀ + 2.3 * A₀ * η)) D' (by linarith) (fun z => by
    have kz := (abs_le.mp (k z)).2
    rw [mom, eη] at kz
    rw [Real.sq_sqrt t0]
    linarith [(b1 z).2]) u
  rw [Real.sq_sqrt t0] at pm
  exact ⟨by linarith [k1.1, b0.1], by linarith [k1.2, b0.2], pm⟩

end RTS.GsrAlg
