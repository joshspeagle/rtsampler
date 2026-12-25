import RTS.Bias.RandomLength.RandomNumberTrajectories
import RTS.Bias.ShortTrajectories.ShortFlow

/-!
# Trajectories with a length near a short reference length (paper: `prop:random-length`)

The bounds `GapSteer.Short` for a length `S` between `T` and `(1 + κ/4) T` imply the same bounds for the reference length `T` with slightly worse constants (`shift`). So all
trajectories whose length lies in this window share the constants of the length `T`. For a random number of steps the event "the length lies in the window and the noise
vectors have a bounded mean size" has at least half the probability of the window (`good_len`, `noisy_win`). `flow_win` is the statement for exact trajectories.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal

namespace RTS.VaryShort

open Sampler FlowSteps ShadowThm BiasKernel BiasTame BiasSource BiasRun BiasPath BiasDrift BiasGauss GapSteer GapNoisePath GapFlow GapNoise VaryMix

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
variable {L : E → ℝ} {m b M Γ γ : ℝ}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Every vector is a multiple of a direction that points to the origin. -/
theorem dir_in [NormedSpace ℝ E] (x : E) : ∃ u₀ : Dir E, x = -(‖x‖ • (u₀ : E)) := by
  by_cases hx : x = 0
  · obtain ⟨v, hv⟩ := exists_norm_eq E zero_le_one
    exact ⟨⟨v, by simpa using hv⟩, by simp [hx]⟩
  · have nx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    refine ⟨⟨-(‖x‖⁻¹ • x), ?_⟩, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_neg, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ nx]
    · simp only [smul_neg, neg_neg, smul_smul, mul_inv_cancel₀ nx, one_smul]

/-- **Change of the reference length.** -/
theorem shift {X : E → Dir E → E} {T S κ r μ δ : ℝ} (k0 : 0 < κ) (k1 : κ ≤ 1 / 8) (μ0 : 0 < μ) (T0 : 0 < T) (h1 : T ≤ S) (h2 : S ≤ (1 + κ / 4) * T)
    (hX : Short X S (κ / 4) r (μ * S) δ) : Short X T κ r (min μ (1 / 2) * T) (min δ (1 / 16)) := by
  have S0 : 0 < S := by linarith
  have kT : κ * T ≤ 1 / 8 * T := by gcongr
  have kS : κ * S ≤ 1 / 8 * S := by gcongr
  have b1 : κ / 4 * S + (S - T) ≤ κ * T := by
    have : κ * S ≤ κ * ((1 + κ / 4) * T) := by gcongr
    nlinarith [mul_le_mul_of_nonneg_left kT k0.le]
  have q1 : min μ (1 / 2) * T ≤ 1 / 2 * T := by gcongr; exact min_le_right _ _
  have q2 : min μ (1 / 2) * T ≤ μ * S := by gcongr; exact min_le_left _ _
  refine ⟨hX.meas, fun x u hx => ?_, fun x x' u u' hx hx' => ?_, fun x hx => ?_⟩
  · have e : X x u - x - T • (u : E) = (X x u - x - S • (u : E)) + (S - T) • (u : E) := by module
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_dir, mul_one, Real.norm_of_nonneg (by linarith)]
    linarith [hX.pos x u (hx.trans (by linarith))]
  · have e : X x u - X x' u' - (x - x') - T • ((u : E) - u') = (X x u - X x' u' - (x - x') - S • ((u : E) - u')) + (S - T) • ((u : E) - u') := by module
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    have q := hX.dif x x' u u' (hx.trans (by linarith)) (hx'.trans (by linarith))
    have n1 := norm_nonneg (x - x')
    have n2 := norm_nonneg ((u : E) - u')
    have := mul_le_mul_of_nonneg_right b1 n2
    nlinarith [mul_nonneg k0.le n1]
  · rcases le_or_gt ‖x‖ (4 * S) with hx4 | hx4
    · obtain ⟨u₀, hu₀⟩ := dir_in x
      refine ⟨u₀, fun u hu => ?_⟩
      have hu' : ‖(u : E) - u₀‖ ≤ 1 / 16 := hu.trans (min_le_right _ _)
      have p := hX.pos x u hx4
      have e : X x u = (X x u - x - S • (u : E)) + (S - ‖x‖) • (u₀ : E) + S • ((u : E) - u₀) := by
        have e' : (S - ‖x‖) • (u₀ : E) + S • ((u : E) - u₀) = S • (u : E) + -(‖x‖ • (u₀ : E)) := by module
        rw [add_assoc, e', ← hu₀]; abel
      have n : ‖X x u‖ ≤ κ / 4 * S + |S - ‖x‖| + S * (1 / 16) := by
        rw [e]
        refine norm_add₃_le.trans ?_
        rw [norm_smul, norm_smul, norm_dir, mul_one, Real.norm_eq_abs, Real.norm_of_nonneg S0.le]
        gcongr
      rcases le_or_gt ‖x‖ S with hx1 | hx1
      · refine le_max_of_le_left (n.trans ?_)
        rw [abs_of_nonneg (by linarith)]
        linarith [norm_nonneg x]
      · refine le_max_of_le_right (n.trans ?_)
        rw [abs_of_neg (by linarith)]
        linarith
    · obtain ⟨u₀, hu⟩ := hX.inw x hx
      refine ⟨u₀, fun u hu' => (hu u (hu'.trans (min_le_left _ _))).trans (max_le ?_ ?_)⟩
      · exact le_max_of_le_right (by linarith)
      · exact le_max_of_le_right (by linarith)

/-- The numbers `k ≤ K` of steps of size `t` with a length between `T` and `(1 + κ) T`. -/
noncomputable def win (t T κ : ℝ) (K : ℕ) : Finset ℕ := (Finset.range (K + 1)).filter fun k => T ≤ k * t ∧ k * t ≤ (1 + κ) * T

/-- The event that the length lies in the window and that the noise vectors have a bounded mean size. -/
theorem good_len : ∃ N : ℝ, 0 ≤ N ∧ ∀ (t T κ : ℝ) (p : ℕ → ℝ) (K : ℕ) (g : ℝ), 0 < T → (∀ k, 0 ≤ p k) → g ≤ ∑ k ∈ win t T κ K, p k →
    ∃ Gd : Set (Trj E), MeasurableSet Gd ∧ ENNReal.ofReal (g / 2) ≤ tl p K Gd ∧
      ∀ ω ∈ Gd, (T ≤ ω.1 * t ∧ ω.1 * t ≤ (1 + κ) * T) ∧ ∑ i, ‖ω.2 i‖ ≤ N * ω.1 := by
  obtain ⟨N, N0, H⟩ := good_noise E
  choose! G mG pG hG using H
  refine ⟨N, N0, fun t T κ p K g T0 p0 hg => ?_⟩
  have kp : ∀ {k : ℕ}, T ≤ k * t → 0 < k := fun {k} hk => by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · rw [Nat.cast_zero, zero_mul] at hk; exact absurd hk (not_le.mpr T0)
    · exact h
  let Gd : Set (Trj E) := {ω | (T ≤ ω.1 * t ∧ ω.1 * t ≤ (1 + κ) * T) ∧ ω.2 ∈ G ω.1}
  have sec : ∀ k : ℕ, (T ≤ k * t ∧ k * t ≤ (1 + κ) * T) → (fun ω : Fin k → E => (⟨k, ω⟩ : Trj E)) ⁻¹' Gd = G k := fun k hk => by
    ext ω; exact ⟨fun hω => hω.2, fun hω => ⟨hk, hω⟩⟩
  have mGd : MeasurableSet Gd := meas_set.mpr fun k => by
    by_cases hk : T ≤ k * t ∧ k * t ≤ (1 + κ) * T
    · have := mG k (kp hk.1)
      rwa [← sec k hk] at this
    · have e : (fun ω : Fin k → E => (⟨k, ω⟩ : Trj E)) ⁻¹' Gd = ∅ := eq_empty_of_forall_notMem fun ω hω => hk hω.1
      have := MeasurableSet.empty (α := Fin k → E)
      rwa [← e] at this
  refine ⟨Gd, mGd, ?_, fun ω hω => ⟨hω.1, hG ω.1 (kp hω.1.1) ω.2 hω.2⟩⟩
  rw [← lintegral_indicator_one mGd, lint_tl p K (measurable_one.indicator mGd)]
  have low : ∀ k ∈ win t T κ K, ENNReal.ofReal (p k) * ENNReal.ofReal (1 / 2) ≤ ENNReal.ofReal (p k) * ∫⁻ ω, Gd.indicator 1 (⟨k, ω⟩ : Trj E) ∂noise E k := fun k hk => by
    have hk' := (Finset.mem_filter.mp hk).2
    refine mul_le_mul' le_rfl ((pG k (kp hk'.1)).trans (le_of_eq ?_))
    have e : (fun ω : Fin k → E => Gd.indicator (1 : Trj E → ℝ≥0∞) ⟨k, ω⟩) = (G k).indicator 1 := by
      rw [← sec k hk']; rfl
    rw [e, lintegral_indicator_one (mG k (kp hk'.1))]
  calc ENNReal.ofReal (g / 2) ≤ ENNReal.ofReal (∑ k ∈ win t T κ K, p k * (1 / 2)) := by
        rw [← Finset.sum_mul]; exact ENNReal.ofReal_le_ofReal (by linarith)
    _ = ∑ k ∈ win t T κ K, ENNReal.ofReal (p k) * ENNReal.ofReal (1 / 2) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun k _ => mul_nonneg (p0 k) (by norm_num)]
        exact Finset.sum_congr rfl fun k _ => ENNReal.ofReal_mul (p0 k)
    _ ≤ ∑ k ∈ win t T κ K, ENNReal.ofReal (p k) * ∫⁻ ω, Gd.indicator 1 (⟨k, ω⟩ : Trj E) ∂noise E k := Finset.sum_le_sum low
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-- **Trajectories with a random number of steps.** On an event with at least half the probability of the window the discrete trajectory has the properties `Short` for the
reference length `T`, for every admissible noise level and every factor `a ∈ [0, 2]`, with common constants. -/
theorem noisy_win (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {sb Ls κ : ℝ} (sb0 : 0 ≤ sb) (Ls0 : 0 ≤ Ls) (κ0 : 0 < κ) (κ1 : κ ≤ 1 / 8) :
    ∃ S₀ μ δ : ℝ, 0 < S₀ ∧ S₀ ≤ 1 ∧ 0 < μ ∧ 0 < δ ∧ ∀ T, 0 < T → T ≤ S₀ → ∀ (t : ℝ) (p : ℕ → ℝ) (K : ℕ) (g : ℝ), (∀ k, 0 ≤ p k) →
      g ≤ ∑ k ∈ win t T (κ / 4) K, p k → ∃ Gd : Set (Trj E), MeasurableSet Gd ∧ ENNReal.ofReal (g / 2) ≤ tl p K Gd ∧
        ∀ ω ∈ Gd, ∀ sg : E → ℝ, Lev sg sb Ls → ∀ a : ℝ, 0 ≤ a → a ≤ 2 → ∀ r : ℝ, Short (Xt L sg a t ω) T κ r (μ * T) δ := by
  obtain ⟨N, N0, HN⟩ := good_len (E := E)
  obtain ⟨S₀, μ, δ, S0', S1, μ0, δ0, F⟩ := noisy_short h hD pos_DKD DKD_sums.1 sb0 Ls0 N0 (show 0 < κ / 4 by positivity)
  refine ⟨S₀ / 2, min μ (1 / 2), min δ (1 / 16), by positivity, by linarith, by positivity, by positivity, fun T T0 hT t p K g p0 hg => ?_⟩
  obtain ⟨Gd, mG, pG, hG⟩ := HN t T (κ / 4) p K g T0 p0 hg
  refine ⟨Gd, mG, pG, fun ω hω sg hsg a a0 a2 r => ?_⟩
  obtain ⟨⟨w1, w2⟩, hN⟩ := hG ω hω
  obtain ⟨k, ω⟩ := ω
  simp only at w1 w2 hN
  have k0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · rw [Nat.cast_zero, zero_mul] at w1; exact absurd w1 (not_le.mpr T0)
    · exact h
  have k0' : (0 : ℝ) < k := by exact_mod_cast k0
  have s : κ / 4 * T ≤ 1 * T := by gcongr; linarith
  have q := F (k * t) (by linarith) (by linarith) k k0 sg hsg a a0 a2 ω hN r
  have e : (fun (x : E) (u : Dir E) => nF (scr L) sg a (DKD 1) (k * t) k (x, (u, ω))) = Xt L sg a t ⟨k, ω⟩ := by
    funext x u
    rw [nF, Xt, mul_div_cancel_left₀ _ k0'.ne', ← DKD_scale]
  rw [e] at q
  exact shift κ0 κ1 μ0 T0 w1 w2 q

/-- **Exact trajectories** with a length in the window have the properties `Short` for the reference length `T`. -/
theorem flow_win (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {κ : ℝ} (κ0 : 0 < κ) (κ1 : κ ≤ 1 / 8) :
    ∃ S₀ μ δ : ℝ, 0 < S₀ ∧ S₀ ≤ 1 ∧ 0 < μ ∧ 0 < δ ∧ ∀ T, 0 < T → T ≤ S₀ → ∀ S, T ≤ S → S ≤ (1 + κ / 4) * T → ∀ r : ℝ,
      Short (fun x u => (fl L S (x, u)).1) T κ r (μ * T) δ := by
  obtain ⟨S₀, μ, δ, S0', S1, μ0, δ0, F⟩ := flow_short h hD (show 0 < κ / 4 by positivity)
  refine ⟨S₀ / 2, min μ (1 / 2), min δ (1 / 16), by positivity, by linarith, by positivity, by positivity, fun T T0 hT S h1 h2 r => ?_⟩
  have s : κ / 4 * T ≤ 1 * T := by gcongr; linarith
  exact shift κ0 κ1 μ0 T0 h1 h2 (F S (by linarith) (by linarith) r)

end RTS.VaryShort
