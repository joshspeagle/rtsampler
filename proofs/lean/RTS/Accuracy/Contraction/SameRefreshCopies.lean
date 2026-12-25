import RTS.Accuracy.LowFriction.LowFrictionClean

/-!
# Two copies with the same refresh vectors (paper: `prop:contraction-limits`(i) and `prop:low-friction`(ii))

`RateClean.clean`, `ExplClean.clean_gap` and `ExplClean.clean_small` state that some coupling has the bound. Here the bounds are stated for the two
copies that use the same refresh vector in every step. `Pt s h γ` is one step of the pair, so `(Pt s h γ ^ k) (z, z')` is the joint law of the
copies after `k` steps from `z` and `z'`.
-/

open Finset Real MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.RevPTwin

open RateTarget RatePair RateEnergy RateKernel RateTransport RandomStep RefreshExpansion ExplCircle ExplStep ExplLow ExplNum ExplClean
open ChainStep (mid)
open RateSharp (Sn)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- One step of two copies of the chain with exact gradients that use the same refresh vector. -/
noncomputable def Pt (s : E → E) (h γ : ℝ) : Kernel ((E × E) × (E × E)) ((E × E) × (E × E)) :=
  rk ((Measure.dirac ()).prod (stdGaussian E))
    (twin (Fs s (fun _ _ => 0) (fun _ _ => ContinuousLinearMap.id ℝ E) h (ca γ h) (cs γ h)))

theorem Fs_m {s : E → E} (sc : Continuous s) (h γ : ℝ) :
    Measurable (Fs s (fun (_ : Unit) _ => (0 : E)) (fun _ _ => ContinuousLinearMap.id ℝ E) h (ca γ h) (cs γ h)) :=
  Fs_meas sc (fun _ => continuous_const) fun _ => continuous_const

/-- Each copy alone is the chain with exact gradients. -/
theorem copies {s : E → E} (sc : Continuous s) (h γ : ℝ) (z z' : E × E) (k : ℕ) :
    (Pt s h γ ^ k) (z, z') ∈ Cpl ((Pe s h γ ^ k) z) ((Pe s h γ ^ k) z') := by
  have hQ : Measure.dirac (z, z') ∈ Cpl (Measure.dirac z) (Measure.dirac z') :=
    ⟨Measure.map_dirac' measurable_fst _, Measure.map_dirac' measurable_snd _⟩
  have c := cpl_pow (μ := (Measure.dirac ()).prod (stdGaussian E)) (Fs_m sc h γ) hQ k
  rwa [Measure.dirac_bind (Kernel.measurable _), Measure.dirac_bind (Kernel.measurable _), Measure.dirac_bind (Kernel.measurable _)] at c

/-- A quantity that decreases by the factor `r` in every step, for every refresh vector. -/
theorem twin_sq {s : E → E} (sc : Continuous s) {γ h r l : ℝ} {G : (E × E) × (E × E) → ℝ} (mG : Measurable G) (r0 : 0 ≤ r) (l0 : 0 ≤ l)
    (st : ∀ p (o : Unit × E), G (twin (Fs s (fun _ _ => 0) (fun _ _ => ContinuousLinearMap.id ℝ E) h (ca γ h) (cs γ h)) (p, o)) ≤ r * G p)
    (po : ∀ p, ‖p.1.1 - p.2.1‖ ^ 2 ≤ l * G p) (z z' : E × E) (k : ℕ) :
    ∫⁻ p, ENNReal.ofReal (‖p.1.1 - p.2.1‖ ^ 2) ∂(Pt s h γ ^ k) (z, z') ≤ ENNReal.ofReal (r ^ k * (l * G (z, z'))) := by
  have mF := Fs_m sc h γ
  have mG' : Measurable fun p => ENNReal.ofReal (G p) := mG.ennreal_ofReal
  have step : ∀ p, ∫⁻ w, ENNReal.ofReal (G w) ∂rk ((Measure.dirac ()).prod (stdGaussian E))
      (twin (Fs s (fun _ _ => 0) (fun _ _ => ContinuousLinearMap.id ℝ E) h (ca γ h) (cs γ h))) p ≤
        ENNReal.ofReal r * ENNReal.ofReal (G p) := fun p => by
    rw [lint_rk (twin_meas mF) mG', ← ENNReal.ofReal_mul r0]
    exact (lintegral_mono fun o => ENNReal.ofReal_le_ofReal (st p o)).trans (by rw [lintegral_const, measure_univ, mul_one])
  have cost := cost_pow mG' step k (z, z')
  rw [← ENNReal.ofReal_pow r0, ← ENNReal.ofReal_mul (by positivity)] at cost
  have po' : ∀ p : (E × E) × (E × E), ENNReal.ofReal (‖p.1.1 - p.2.1‖ ^ 2) ≤ ENNReal.ofReal l * ENNReal.ofReal (G p) := fun p => by
    rw [← ENNReal.ofReal_mul l0]; exact ENNReal.ofReal_le_ofReal (po p)
  refine (lintegral_mono po').trans ?_
  rw [lintegral_const_mul _ mG']
  refine (mul_le_mul_right cost _).trans ?_
  rw [← ENNReal.ofReal_mul l0]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

/-- **`prop:contraction-limits`(i)** for the two copies with the same refresh vectors. -/
theorem clean_twin {s : E → E} {m M h γ : ℝ} (T : Tgt s m M) (h0 : 0 < h) (γ0 : 0 < γ)
    (hh : (m + M) * h ^ 2 ≤ 4 * tanh (γ * h / 2) ^ 2) (z z' : E × E) (k : ℕ) :
    ∫⁻ p, ENNReal.ofReal (‖p.1.1 - p.2.1‖ ^ 2) ∂(Pt s h γ ^ k) (z, z') ≤
      ENNReal.ofReal ((1 - 4 * h * m / (5 * γ)) ^ (2 * k) * (2 * Sn (ca γ h) (h * (1 + ca γ h) / 2) (mid h z - mid h z') (z.2 - z'.2))) := by
  obtain ⟨c0, c1⟩ := RateAlgo.ca_lt γ0 h0
  have cG : Continuous fun p : (E × E) × (E × E) => Sn (ca γ h) (h * (1 + ca γ h) / 2) (mid h p.1 - mid h p.2) (p.1.2 - p.2.2) := by
    unfold Sn mid; fun_prop
  have := twin_sq T.cont cG.measurable (sq_nonneg (1 - 4 * h * m / (5 * γ))) zero_le_two
    (fun p o => RateClean.clean_step T h0 γ0 hh p o (cs γ h)) (fun p => by
      have := RateSharp.pos_le c0 c1 h0 (p.1.1 - p.2.1) (p.1.2 - p.2.2)
      have e : p.1.1 - p.2.1 + (h / 2) • (p.1.2 - p.2.2) = mid h p.1 - mid h p.2 := by unfold mid; module
      rwa [e] at this) z z' k
  rwa [← pow_mul] at this

/-- The two copies and a form that contracts by the factor `r`. -/
theorem form_twin {s : E → E} {m M h γ b r l : ℝ} (T : Tgt s m M) (c0 : 0 < ca γ h) (r0 : 0 ≤ r) (l0 : 0 ≤ l)
    (con : ∀ d a p : E, 0 ≤ ⟪a - m • d, M • d - a⟫ →
      Wf b (ca γ h) ((1 + ca γ h) • d - ca γ h • p - (h ^ 2 * (1 + ca γ h) / 2) • a) d ≤ r * Wf b (ca γ h) d p)
    (low : ∀ z : E × E, ‖z.1‖ ^ 2 ≤ l * Vz b (ca γ h) h z) (z z' : E × E) (k : ℕ) :
    ∫⁻ p, ENNReal.ofReal (‖p.1.1 - p.2.1‖ ^ 2) ∂(Pt s h γ ^ k) (z, z') ≤ ENNReal.ofReal (r ^ k * (l * Vz b (ca γ h) h (z - z'))) := by
  have cG : Continuous fun p : (E × E) × (E × E) => Vz b (ca γ h) h (p.1 - p.2) := Vz_cont.comp (continuous_fst.sub continuous_snd)
  refine twin_sq T.cont cG.measurable r0 l0 (fun p o => ?_) (fun p => low (p.1 - p.2)) z z' k
  obtain ⟨i, ζ⟩ := o
  rw [twin_low c0.ne']
  have eV : Vz b (ca γ h) h (p.1 - p.2) = Wf b (ca γ h) (mid h p.1 - mid h p.2)
      (mid h p.1 - mid h p.2 - (h * (1 + ca γ h) / 2 / ca γ h) • (p.1.2 - p.2.2)) := by rw [Vz, mid_sub, Prod.snd_sub]
  rw [eV]
  refine le_trans (le_of_eq ?_) (con _ (s (mid h p.2) - s (mid h p.1)) _ (T.two (mid h p.1) (mid h p.2)))
  congr 1
  change _ + (h * (1 + ca γ h) / 2) • ((p.1.2 + h • (s (mid h p.1) + 0)) - (p.2.2 + h • (s (mid h p.2) + 0))) = _
  match_scalars <;> field_simp <;> ring

/-- **`prop:low-friction`(ii)** for the two copies with the same refresh vectors. One constant, which depends on `γ`, `h`, `m` and `M` only,
serves every space and every target. -/
theorem gap_twin {γ h m M : ℝ} (γ0 : 0 < γ) (h0 : 0 < h) (m0 : 0 < m) (mM : m ≤ M) (G0 : 0 < gap γ h m M) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
      {s : F → F}, Tgt s m M → ∀ (z z' : F × F) (k : ℕ), ∫⁻ p, ENNReal.ofReal (‖p.1.1 - p.2.1‖ ^ 2) ∂(Pt s h γ ^ k) (z, z') ≤
        ENNReal.ofReal (C * (1 - rat γ h m M) ^ (2 * k) * (‖mid h z - mid h z'‖ ^ 2 + h ^ 2 * ‖z.2 - z'.2‖ ^ 2)) := by
  obtain ⟨ρ0, ρ1, z₁, s₁, s0, z0, H, -, -, -⟩ := cir_rate γ0 h0 m0 mM G0
  have ec : ca γ h = exp (-(γ * h / 2)) ^ 2 := by unfold ca; rw [← exp_nat_mul]; congr 1; push_cast; ring
  obtain ⟨c0, c1⟩ := RateAlgo.ca_lt γ0 h0
  obtain ⟨b, hb⟩ : ∃ b, b = bf (exp (-(γ * h / 2))) (1 - rat γ h m M) ((1 - rat γ h m M) * z₁) := ⟨_, rfl⟩
  have bc : b ^ 2 < ca γ h := by rw [hb, ec]; exact bf_lt H
  obtain ⟨c, hc⟩ : ∃ c, c = ca γ h := ⟨_, rfl⟩
  have k0 : 0 < c - b ^ 2 := by rw [hc]; linarith
  have cp : 0 < c := by rw [hc]; exact c0
  have l0 : 0 < 2 * c / ((1 + c) * (c - b ^ 2)) := by positivity
  have b1 : 0 < 1 + c - 2 * b := by
    have : 0 < (1 - b) ^ 2 + (c - b ^ 2) := by positivity
    linarith
  refine ⟨2 * c / ((1 + c) * (c - b ^ 2)) * (2 * (1 + c - 2 * b) + (1 + c) ^ 2 / (2 * c)), by positivity, fun {F} _ _ _ _ _ {s} T z z' k => ?_⟩
  have con : ∀ d a p : F, 0 ≤ ⟪a - m • d, M • d - a⟫ →
      Wf b (ca γ h) ((1 + ca γ h) • d - ca γ h • p - (h ^ 2 * (1 + ca γ h) / 2) • a) d ≤ (1 - rat γ h m M) ^ 2 * Wf b (ca γ h) d p := fun d a p T => by
    rw [hb, ec]; exact circle H T p
  have B := form_twin T c0 (sq_nonneg _) (l := 2 * c / ((1 + c) * (c - b ^ 2))) l0.le con (fun w => by rw [hc]; exact Vz_low c0 bc w) z z' k
  refine B.trans (ENNReal.ofReal_le_ofReal ?_)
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

/-- **`prop:low-friction`(ii)**, the explicit constants for small steps. -/
theorem small_twin {s : E → E} {γ h m M : ℝ} (T : Tgt s m M) (γ0 : 0 < γ) (h0 : 0 < h) (G0 : 0 < gap γ h m M) (hg : γ * h ≤ 1)
    (hM : 2 * M * h ≤ γ) (z z' : E × E) (k : ℕ) :
    ∫⁻ p, ENNReal.ofReal (‖p.1.1 - p.2.1‖ ^ 2) ∂(Pt s h γ ^ k) (z, z') ≤
      ENNReal.ofReal (144 * (1 - rat γ h m M) ^ (2 * k) * (‖mid h z - mid h z'‖ ^ 2 + 1 / (3 * Wt γ m M) * ‖z.2 - z'.2‖ ^ 2)) := by
  obtain ⟨-, -, c0, c1, b, H, D1, D2⟩ := num_low E γ0 h0 T.m0 T.mM G0 hg hM
  have W0 := Wt_pos (γ := γ) T.m0 T.mM
  have nm := fun w : E × E => low_num (b := b) h0 W0 c0 c1 H.bc D1 D2 w
  have B := form_twin T H.c0 (sq_nonneg _) (l := 18 / (Wt γ m M * h ^ 2)) (by positivity) H.con (fun w => (nm w).1) z z' k
  refine B.trans (ENNReal.ofReal_le_ofReal ?_)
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

end RTS.RevPTwin
