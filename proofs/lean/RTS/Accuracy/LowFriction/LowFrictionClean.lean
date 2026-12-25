import RTS.Accuracy.LowFriction.LowFrictionChain
import RTS.Accuracy.LowFriction.LowFrictionNumbers
import RTS.Accuracy.Contraction.CleanRateOrder

/-!
# Exact gradients at low friction (paper: `prop:low-friction`)

`clean_gap`: for every positive gap two copies with the same refresh vectors approach each other at the rate `1 - rat` per step.
`clean_small`: the same with explicit constants for small steps. `rat_small` is the order of the rate.
-/

open Finset Real MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.ExplClean

open RateTarget RatePair RateEnergy RateKernel RateTransport RandomStep RefreshExpansion ExplCircle ExplStep ExplLow ExplNum
open ChainStep (mid)

section bounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {b c h : ℝ}

/-- The form is at most a sum of the squares of the midpoint and of the velocity. -/
theorem Vz_up (c0 : 0 < c) (bc : b ^ 2 ≤ c) (z : E × E) :
    Vz b c h z ≤ 2 * (1 + c - 2 * b) * ‖mid h z‖ ^ 2 + h ^ 2 * ((1 + c) ^ 2 / (2 * c)) * ‖z.2‖ ^ 2 := by
  obtain ⟨t, ht⟩ : ∃ t, t = h * (1 + c) / 2 / c := ⟨_, rfl⟩
  have n := Wf_nonneg bc (mid h z) (mid h z + t • z.2)
  have e : Wf b c (mid h z) (mid h z - t • z.2) + Wf b c (mid h z) (mid h z + t • z.2) =
      2 * (1 + c - 2 * b) * ‖mid h z‖ ^ 2 + 2 * c * t ^ 2 * ‖z.2‖ ^ 2 := by
    unfold Wf
    simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right]
    ring
  have e2 : 2 * c * t ^ 2 = h ^ 2 * ((1 + c) ^ 2 / (2 * c)) := by rw [ht]; field_simp
  rw [e2] at e
  rw [Vz, ← ht]; linarith

/-- The position of a state. -/
theorem Vz_low (c0 : 0 < c) (bc : b ^ 2 < c) (z : E × E) : ‖z.1‖ ^ 2 ≤ 2 * c / ((1 + c) * (c - b ^ 2)) * Vz b c h z :=
  pos_le c0 bc (Vz_pos c0 h z)

/-- Explicit constants for small steps. -/
theorem low_num {γ m M : ℝ} (h0 : 0 < h) (W0 : 0 < Wt γ m M) (c0 : 9 / 25 ≤ c) (c1 : c ≤ 1) (bc : b ^ 2 < c)
    (D1 : Wt γ m M * h ^ 2 / 12 ≤ 1 - b ^ 2 / c) (D2 : 1 + c - 2 * b ≤ 4 * (Wt γ m M * h ^ 2)) (z : E × E) :
    ‖z.1‖ ^ 2 ≤ 18 / (Wt γ m M * h ^ 2) * Vz b c h z ∧
      Vz b c h z ≤ 8 * (Wt γ m M * h ^ 2) * ‖mid h z‖ ^ 2 + 13 / 5 * h ^ 2 * ‖z.2‖ ^ 2 := by
  have cp : 0 < c := by linarith
  have k0 : 0 < c - b ^ 2 := by linarith
  have V0 : 0 ≤ Vz b c h z := Wf_nonneg bc.le _ _
  refine ⟨(Vz_low cp bc z).trans (mul_le_mul_of_nonneg_right ?_ V0), (Vz_up cp bc.le z).trans ?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have a1 : c * (Wt γ m M * h ^ 2 / 12) ≤ c - b ^ 2 := by
      calc _ ≤ c * (1 - b ^ 2 / c) := by gcongr
        _ = _ := by field_simp
    have a2 : 0 < Wt γ m M * h ^ 2 := by positivity
    have a3 := mul_le_mul_of_nonneg_left a1 (show 0 ≤ 18 * (1 + c) by positivity)
    have a4 : 0 ≤ c * (Wt γ m M * h ^ 2) * (3 * c - 1) := mul_nonneg (by positivity) (by linarith)
    linarith
  · have a1 : (1 + c) ^ 2 / (2 * c) ≤ 13 / 5 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.mpr c0) (sub_nonneg.mpr c1)]
    have a2 : h ^ 2 * ((1 + c) ^ 2 / (2 * c)) ≤ 13 / 5 * h ^ 2 := by
      calc _ ≤ h ^ 2 * (13 / 5) := by gcongr
        _ = _ := by ring
    calc _ ≤ 2 * (4 * (Wt γ m M * h ^ 2)) * ‖mid h z‖ ^ 2 + 13 / 5 * h ^ 2 * ‖z.2‖ ^ 2 := by gcongr
      _ = _ := by ring

end bounds

/-- **The order of the rate**: it is at least a multiple of `h` for small steps. -/
theorem rat_small {γ h m M : ℝ} (γ0 : 0 < γ) (h0 : 0 < h) (m0 : 0 < m) (mM : m ≤ M)
    (hh : γ ^ 2 * (γ ^ 2 + √(m * M)) * h ^ 2 ≤ 2 * (γ ^ 2 - (√M - √m) ^ 2)) :
    √(m * M) * min (γ ^ 2 - (√M - √m) ^ 2) (4 * √(m * M)) / (6 * (m + M) * γ) * h ≤ rat γ h m M := by
  have M0 : 0 < M := m0.trans_le mM
  have g := gap_small m0 mM hh
  have a : min (γ ^ 2 - (√M - √m) ^ 2) (4 * √(m * M)) / 2 * h ^ 2 ≤ min (gap γ h m M) (2 * √(m * M) * h ^ 2) := by
    refine le_min (le_trans ?_ g) ?_
    · gcongr; exact min_le_left _ _
    · calc _ ≤ 4 * √(m * M) / 2 * h ^ 2 := by gcongr; exact min_le_right _ _
        _ = _ := by ring
  unfold rat
  calc _ = √(m * M) * (min (γ ^ 2 - (√M - √m) ^ 2) (4 * √(m * M)) / 2 * h ^ 2) / (3 * (m + M) * (γ * h)) := by field_simp; ring
    _ ≤ _ := by gcongr

section chain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The chain with exact gradients. -/
noncomputable def Pe (s : E → E) (h γ : ℝ) : Kernel (E × E) (E × E) :=
  rk ((Measure.dirac ()).prod (stdGaussian E)) (Fs s (fun _ _ => 0) (fun _ _ => ContinuousLinearMap.id ℝ E) h (ca γ h) (cs γ h))

/-- The coupling for a form that contracts by the factor `r`. -/
theorem clean_form {s : E → E} {m M h γ b r l : ℝ} (T : Tgt s m M) (c0 : 0 < ca γ h) (bc : b ^ 2 ≤ ca γ h) (r0 : 0 ≤ r) (l0 : 0 ≤ l)
    (con : ∀ d a p : E, 0 ≤ ⟪a - m • d, M • d - a⟫ →
      Wf b (ca γ h) ((1 + ca γ h) • d - ca γ h • p - (h ^ 2 * (1 + ca γ h) / 2) • a) d ≤ r * Wf b (ca γ h) d p)
    (low : ∀ z : E × E, ‖z.1‖ ^ 2 ≤ l * Vz b (ca γ h) h z) (z z' : E × E) (k : ℕ) :
    ∃ Q ∈ Cpl ((Pe s h γ ^ k) z) ((Pe s h γ ^ k) z'),
      ∫⁻ p, ENNReal.ofReal (‖p.1.1 - p.2.1‖ ^ 2) ∂Q ≤ ENNReal.ofReal (r ^ k * (l * Vz b (ca γ h) h (z - z'))) := by
  have mF : Measurable (Fs s (fun (_ : Unit) _ => (0 : E)) (fun _ _ => ContinuousLinearMap.id ℝ E) h (ca γ h) (cs γ h)) :=
    Fs_meas T.cont (fun _ => continuous_const) fun _ => continuous_const
  have cG : Continuous fun p : (E × E) × (E × E) => Vz b (ca γ h) h (p.1 - p.2) := Vz_cont.comp (continuous_fst.sub continuous_snd)
  have mG : Measurable fun p : (E × E) × (E × E) => ENNReal.ofReal (Vz b (ca γ h) h (p.1 - p.2)) := cG.measurable.ennreal_ofReal
  have st : ∀ p, ∫⁻ w, ENNReal.ofReal (Vz b (ca γ h) h (w.1 - w.2)) ∂rk ((Measure.dirac ()).prod (stdGaussian E))
      (twin (Fs s (fun _ _ => 0) (fun _ _ => ContinuousLinearMap.id ℝ E) h (ca γ h) (cs γ h))) p ≤
        ENNReal.ofReal r * ENNReal.ofReal (Vz b (ca γ h) h (p.1 - p.2)) := fun p => by
    rw [lint_rk (twin_meas mF) mG, ← ENNReal.ofReal_mul r0]
    refine (lintegral_mono fun o => ENNReal.ofReal_le_ofReal (?_ : _ ≤ r * Vz b (ca γ h) h (p.1 - p.2))).trans
      (by rw [lintegral_const, measure_univ, mul_one])
    obtain ⟨i, ζ⟩ := o
    rw [twin_low c0.ne']
    have eV : Vz b (ca γ h) h (p.1 - p.2) = Wf b (ca γ h) (mid h p.1 - mid h p.2)
        (mid h p.1 - mid h p.2 - (h * (1 + ca γ h) / 2 / ca γ h) • (p.1.2 - p.2.2)) := by rw [Vz, mid_sub, Prod.snd_sub]
    rw [eV]
    refine le_trans (le_of_eq ?_) (con _ (s (mid h p.2) - s (mid h p.1)) _ (T.two (mid h p.1) (mid h p.2)))
    congr 1
    change _ + (h * (1 + ca γ h) / 2) • ((p.1.2 + h • (s (mid h p.1) + 0)) - (p.2.2 + h • (s (mid h p.2) + 0))) = _
    match_scalars <;> field_simp <;> ring
  have hQ : Measure.dirac (z, z') ∈ Cpl (Measure.dirac z) (Measure.dirac z') :=
    ⟨Measure.map_dirac' measurable_fst _, Measure.map_dirac' measurable_snd _⟩
  have c := cpl_pow (μ := (Measure.dirac ()).prod (stdGaussian E)) mF hQ k
  rw [Measure.dirac_bind (Kernel.measurable _), Measure.dirac_bind (Kernel.measurable _)] at c
  refine ⟨_, c, ?_⟩
  have cost := cost_cpl_pow mG st k (Measure.dirac (z, z'))
  rw [lintegral_dirac' _ mG, ← ENNReal.ofReal_pow r0, ← ENNReal.ofReal_mul (by positivity)] at cost
  have po : ∀ p : (E × E) × (E × E), ENNReal.ofReal (‖p.1.1 - p.2.1‖ ^ 2) ≤ ENNReal.ofReal l * ENNReal.ofReal (Vz b (ca γ h) h (p.1 - p.2)) := fun p => by
    rw [← ENNReal.ofReal_mul l0]
    exact ENNReal.ofReal_le_ofReal (low (p.1 - p.2))
  refine (lintegral_mono po).trans ?_
  rw [lintegral_const_mul _ mG]
  refine (mul_le_mul_right cost _).trans ?_
  rw [← ENNReal.ofReal_mul l0]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

/-- **Exact gradients for every positive gap.** The constant depends on `γ`, `h`, `m` and `M` only. -/
theorem clean_gap {γ h m M : ℝ} (γ0 : 0 < γ) (h0 : 0 < h) (m0 : 0 < m) (mM : m ≤ M) (G0 : 0 < gap γ h m M) :
    ∃ C : ℝ, 0 < C ∧ ∀ {s : E → E}, Tgt s m M → ∀ (z z' : E × E) (k : ℕ),
      ∃ Q ∈ Cpl ((Pe s h γ ^ k) z) ((Pe s h γ ^ k) z'), ∫⁻ p, ENNReal.ofReal (‖p.1.1 - p.2.1‖ ^ 2) ∂Q ≤
        ENNReal.ofReal (C * (1 - rat γ h m M) ^ (2 * k) * (‖mid h z - mid h z'‖ ^ 2 + h ^ 2 * ‖z.2 - z'.2‖ ^ 2)) := by
  obtain ⟨ρ0, ρ1, z₁, s₁, s0, z0, H, -, -, -⟩ := cir_rate γ0 h0 m0 mM G0
  have ec : ca γ h = exp (-(γ * h / 2)) ^ 2 := by unfold ca; rw [← exp_nat_mul]; congr 1; push_cast; ring
  obtain ⟨c0, c1⟩ := RateAlgo.ca_lt γ0 h0
  obtain ⟨b, hb⟩ : ∃ b, b = bf (exp (-(γ * h / 2))) (1 - rat γ h m M) ((1 - rat γ h m M) * z₁) := ⟨_, rfl⟩
  have bc : b ^ 2 < ca γ h := by rw [hb, ec]; exact bf_lt H
  have con : ∀ d a p : E, 0 ≤ ⟪a - m • d, M • d - a⟫ →
      Wf b (ca γ h) ((1 + ca γ h) • d - ca γ h • p - (h ^ 2 * (1 + ca γ h) / 2) • a) d ≤ (1 - rat γ h m M) ^ 2 * Wf b (ca γ h) d p := fun d a p T => by
    rw [hb, ec]; exact circle H T p
  obtain ⟨c, hc⟩ : ∃ c, c = ca γ h := ⟨_, rfl⟩
  have k0 : 0 < c - b ^ 2 := by rw [hc]; linarith
  have cp : 0 < c := by rw [hc]; exact c0
  have l0 : 0 < 2 * c / ((1 + c) * (c - b ^ 2)) := by positivity
  have b1 : 0 < 1 + c - 2 * b := by
    have : 0 < (1 - b) ^ 2 + (c - b ^ 2) := by positivity
    linarith
  refine ⟨2 * c / ((1 + c) * (c - b ^ 2)) * (2 * (1 + c - 2 * b) + (1 + c) ^ 2 / (2 * c)), by positivity, fun {s} T z z' k => ?_⟩
  obtain ⟨Q, hQ, B⟩ := clean_form T c0 bc.le (sq_nonneg _) (l := 2 * c / ((1 + c) * (c - b ^ 2))) l0.le con
    (fun w => by rw [hc]; exact Vz_low c0 bc w) z z' k
  refine ⟨Q, hQ, B.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have up := Vz_up (h := h) c0 bc.le (z - z')
  rw [mid_sub, Prod.snd_sub, ← hc] at up
  rw [← hc, ← pow_mul]
  have up2 : Vz b c h (z - z') ≤ (2 * (1 + c - 2 * b) + (1 + c) ^ 2 / (2 * c)) * (‖mid h z - mid h z'‖ ^ 2 + h ^ 2 * ‖z.2 - z'.2‖ ^ 2) := by
    have a1 : 0 ≤ (1 + c) ^ 2 / (2 * c) * ‖mid h z - mid h z'‖ ^ 2 := by positivity
    have a2 : 0 ≤ 2 * (1 + c - 2 * b) * (h ^ 2 * ‖z.2 - z'.2‖ ^ 2) := by positivity
    linarith
  calc _ ≤ (1 - rat γ h m M) ^ (2 * k) * (2 * c / ((1 + c) * (c - b ^ 2)) *
        ((2 * (1 + c - 2 * b) + (1 + c) ^ 2 / (2 * c)) * (‖mid h z - mid h z'‖ ^ 2 + h ^ 2 * ‖z.2 - z'.2‖ ^ 2))) := by
        gcongr
        rw [pow_mul]; positivity
    _ = _ := by ring

/-- **Exact gradients with explicit constants** for small steps. -/
theorem clean_small {s : E → E} {γ h m M : ℝ} (T : Tgt s m M) (γ0 : 0 < γ) (h0 : 0 < h) (G0 : 0 < gap γ h m M) (hg : γ * h ≤ 1)
    (hM : 2 * M * h ≤ γ) (z z' : E × E) (k : ℕ) :
    ∃ Q ∈ Cpl ((Pe s h γ ^ k) z) ((Pe s h γ ^ k) z'), ∫⁻ p, ENNReal.ofReal (‖p.1.1 - p.2.1‖ ^ 2) ∂Q ≤
      ENNReal.ofReal (144 * (1 - rat γ h m M) ^ (2 * k) * (‖mid h z - mid h z'‖ ^ 2 + 1 / (3 * Wt γ m M) * ‖z.2 - z'.2‖ ^ 2)) := by
  obtain ⟨-, -, c0, c1, b, H, D1, D2⟩ := num_low E γ0 h0 T.m0 T.mM G0 hg hM
  have W0 := Wt_pos (γ := γ) T.m0 T.mM
  have nm := fun w : E × E => low_num (b := b) h0 W0 c0 c1 H.bc D1 D2 w
  obtain ⟨Q, hQ, B⟩ := clean_form T H.c0 H.bc.le (sq_nonneg _) (l := 18 / (Wt γ m M * h ^ 2)) (by positivity) H.con (fun w => (nm w).1) z z' k
  refine ⟨Q, hQ, B.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have up := (nm (z - z')).2
  rw [mid_sub, Prod.snd_sub] at up
  rw [← pow_mul]
  calc _ ≤ (1 - rat γ h m M) ^ (2 * k) * (18 / (Wt γ m M * h ^ 2) *
        (8 * (Wt γ m M * h ^ 2) * ‖mid h z - mid h z'‖ ^ 2 + 13 / 5 * h ^ 2 * ‖z.2 - z'.2‖ ^ 2)) := by
        gcongr
        rw [pow_mul]; positivity
    _ = 144 * (1 - rat γ h m M) ^ (2 * k) * (‖mid h z - mid h z'‖ ^ 2 + 13 / 40 / Wt γ m M * ‖z.2 - z'.2‖ ^ 2) := by field_simp; ring
    _ ≤ _ := by
        have p0 : 0 ≤ (1 - rat γ h m M) ^ (2 * k) := by rw [pow_mul]; positivity
        have : 13 / 40 / Wt γ m M ≤ 1 / (3 * Wt γ m M) := by rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
        gcongr

end chain

end RTS.ExplClean
