import RTS.Accuracy.LowFriction.LowFrictionAlgorithm
import RTS.Accuracy.Contraction.PositionDependentErrors

/-!
# Errors that depend on the position, at low friction (paper: `prop:low-friction`)

`mean_gen`: the mean of the form after a step of two copies when the damping and the noise are Lipschitz in mean square. `contr_gen`: the
form times an exponential weight of the energy contracts. `mixw`: one stationary law and the convergence to it for such a weight.
`ExplLowFull.low_gen` applies them to the algorithm.
-/

open Finset Real MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.ExplLowGen

open AlgoTwo BatchVar RateTarget RatePair RateEnergy RateKernel RateTransport RateMixing RateStationary RateCut RateBatch RateAlgo RateGeneral
  RandomStep RefreshExpansion ExplCircle ExplStep ExplLow ExplNum ExplClean ExplLowAlgo ExplMix
open ChainStep (mid)

section chain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {β : Type*} [Fintype β] {n : β → E → E} {K : β → E → E →L[ℝ] E}
  {A : E → E →L[ℝ] E} {s : E → E} {b c h σ r₀ m M α L ℓ κ a' : ℝ}

/-- The error terms of `mean_low`. `y` and `y'` are the midpoints and `v` is the velocity of the second copy. -/
theorem err_terms {p : β → ℝ} (N : Bat p A n K α) (L0 : 0 ≤ L)
    (lipK : ∀ x y v, ∑ i, p i * ‖K i x v - K i y v‖ ^ 2 ≤ (L * ‖v‖ * ‖x - y‖) ^ 2)
    (lipn : ∀ x y, ∑ i, p i * ‖n i x - n i y‖ ^ 2 ≤ ℓ ^ 2 * ‖x - y‖ ^ 2) (h : ℝ) (y y' v : E) :
    ‖∑ i, p i • ((K i y v - K i y' v) + h • (n i y - n i y'))‖ ≤ L * ‖v‖ * ‖y - y'‖ ∧
      ∑ i, p i * ‖(K i y v - K i y' v) + h • (n i y - n i y')‖ ^ 2 ≤ 2 * (L * ‖v‖ * ‖y - y'‖) ^ 2 + 2 * (h ^ 2 * (ℓ ^ 2 * ‖y - y'‖ ^ 2)) := by
  constructor
  · have e : ∑ i, p i • ((K i y v - K i y' v) + h • (n i y - n i y')) = ∑ i, p i • (K i y v - K i y' v) := by
      have k : ∀ i, p i • ((K i y v - K i y' v) + h • (n i y - n i y')) = p i • (K i y v - K i y' v) + h • (p i • n i y - p i • n i y') :=
        fun i => by module
      simp only [k]
      rw [sum_add_distrib, ← smul_sum, sum_sub_distrib, N.mean, N.mean, sub_self, smul_zero, add_zero]
    rw [e]
    refine le_of_sq_le_sq ?_ (by positivity)
    exact (CutSharp.norm_mean_le N.p0 N.p1 _).trans (lipK y y' v)
  · have k : ∀ i, p i * ‖(K i y v - K i y' v) + h • (n i y - n i y')‖ ^ 2 ≤
        2 * (p i * ‖K i y v - K i y' v‖ ^ 2) + 2 * (h ^ 2 * (p i * ‖n i y - n i y'‖ ^ 2)) := fun i => by
      have t : ‖(K i y v - K i y' v) + h • (n i y - n i y')‖ ^ 2 ≤ 2 * ‖K i y v - K i y' v‖ ^ 2 + 2 * ‖h • (n i y - n i y')‖ ^ 2 := by
        have := parallelogram_law_with_norm ℝ (K i y v - K i y' v) (h • (n i y - n i y'))
        nlinarith [mul_self_nonneg ‖(K i y v - K i y' v) - h • (n i y - n i y')‖]
      rw [norm_smul, mul_pow, norm_eq_abs, sq_abs] at t
      calc _ ≤ p i * (2 * ‖K i y v - K i y' v‖ ^ 2 + 2 * (h ^ 2 * ‖n i y - n i y'‖ ^ 2)) := mul_le_mul_of_nonneg_left t (N.p0 i)
        _ = _ := by ring
    refine (sum_le_sum fun i _ => k i).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
    have a1 := lipK y y' v
    have a2 := lipn y y'
    gcongr

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace β] [MeasurableSingletonClass β] {ν : Measure β}
  [IsProbabilityMeasure ν]

/-- **The mean of the form after a step of two copies** when the damping and the noise are Lipschitz in mean square. -/
theorem mean_gen (H : Num E b c h r₀ m M) (r1 : r₀ ≤ 1) (N : Bat (fun i => ν.real {i}) A n K α) (T : Tgt s m M) (cn : ∀ i, Continuous (n i))
    (cK : ∀ i, Continuous (K i)) (L0 : 0 ≤ L) (κ0 : 0 < κ) (hκ : κ ≤ 1 - b ^ 2 / c) (a0 : 0 < a')
    (lipK : ∀ x y v, ∑ i, ν.real {i} * ‖K i x v - K i y v‖ ^ 2 ≤ (L * ‖v‖ * ‖x - y‖) ^ 2)
    (lipn : ∀ x y, ∑ i, ν.real {i} * ‖n i x - n i y‖ ^ 2 ≤ ℓ ^ 2 * ‖x - y‖ ^ 2) (p : (E × E) × (E × E)) :
    ∫⁻ q, ENNReal.ofReal (Vz b c h (q.1 - q.2)) ∂rk (ν.prod (stdGaussian E)) (twin (Fs s n K h c σ)) p ≤
      ENNReal.ofReal ((r₀ + 4 / 3 * α + a' + 10 * h ^ 2 * (h ^ 2 * ℓ ^ 2) / κ + h ^ 2 / κ * (1 / a' + 10) * L ^ 2 * ‖p.2.2‖ ^ 2) *
        Vz b c h (p.1 - p.2)) := by
  refine (mean_low (σ := σ) H N T cn cK p).trans (ENNReal.ofReal_le_ofReal ?_)
  obtain ⟨g1, g2⟩ := err_terms N L0 lipK lipn h (mid h p.1) (mid h p.2) p.2.2
  have eV : Vz b c h (p.1 - p.2) = Wf b c (mid h p.1 - mid h p.2) (mid h p.1 - mid h p.2 - (h * (1 + c) / 2 / c) • (p.1.2 - p.2.2)) := by
    rw [Vz, mid_sub, Prod.snd_sub]
  have con := H.con _ _ (mid h p.1 - mid h p.2 - (h * (1 + c) / 2 / c) • (p.1.2 - p.2.2)) (T.two (mid h p.1) (mid h p.2))
  have low := Wf_low (b := b) H.c0 (mid h p.1 - mid h p.2) (mid h p.1 - mid h p.2 - (h * (1 + c) / 2 / c) • (p.1.2 - p.2.2))
  rw [← eV] at con low
  obtain ⟨V, hV⟩ : ∃ V, V = Vz b c h (p.1 - p.2) := ⟨_, rfl⟩
  have V0 : 0 ≤ V := by rw [hV]; exact Wf_nonneg H.bc.le _ _
  obtain ⟨d, hd⟩ : ∃ d, d = mid h p.1 - mid h p.2 := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f, f = p.1.2 - p.2.2 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = s (mid h p.2) - s (mid h p.1) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = ∑ i, ν.real {i} • ((K i (mid h p.1) p.2.2 - K i (mid h p.2) p.2.2) + h • (n i (mid h p.1) - n i (mid h p.2))) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = ∑ i, ν.real {i} * ‖(K i (mid h p.1) p.2.2 - K i (mid h p.2) p.2.2) + h • (n i (mid h p.1) - n i (mid h p.2))‖ ^ 2 := ⟨_, rfl⟩
  rw [← hV, ← hd, ← hf, ← ha, ← he, ← hq]
  rw [← hV, ← hd, ← hf, ← ha] at con
  rw [← hV, ← hd] at low
  rw [← he, ← hd] at g1
  rw [← hq, ← hd] at g2
  obtain ⟨u, hu⟩ : ∃ u, u = (1 - b) • d + (h * (1 + c) / 2) • f - (h ^ 2 * (1 + c) / 2) • a := ⟨_, rfl⟩
  rw [← hu]
  have c0 := H.c0
  have h0 := H.h0
  -- the midpoint without damping and noise
  have u1 : ‖u‖ ^ 2 ≤ V := by
    have k : u = (1 + c) • d - c • (d - (h * (1 + c) / 2 / c) • f) - (h ^ 2 * (1 + c) / 2) • a - b • d := by
      rw [hu]; match_scalars <;> field_simp <;> ring
    rw [Wf_sq, ← k] at con
    have : 0 ≤ (c - b ^ 2) * ‖d‖ ^ 2 := mul_nonneg (by linarith [H.bc]) (sq_nonneg _)
    have : r₀ * V ≤ 1 * V := by gcongr
    linarith
  have d1 : ‖d‖ ^ 2 ≤ V / κ := by
    rw [le_div_iff₀ κ0]
    calc _ = κ * ‖d‖ ^ 2 := by ring
      _ ≤ (1 - b ^ 2 / c) * ‖d‖ ^ 2 := by gcongr
      _ ≤ V := low
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = h * (1 + c) / 2 := ⟨_, rfl⟩
  have θ0 : 0 ≤ θ := by rw [hθ]; positivity
  have θ1 : θ ≤ h := by rw [hθ]; nlinarith [H.c1]
  have θ2 : θ ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ θ0 θ1 2
  rw [← hθ]
  obtain ⟨v, hv⟩ : ∃ v, v = ‖p.2.2‖ := ⟨_, rfl⟩
  rw [← hv] at g1 g2 ⊢
  have v0 : 0 ≤ v := by rw [hv]; exact norm_nonneg _
  have cross : 2 * θ * ⟪u, e⟫ ≤ a' * V + h ^ 2 / a' * (L ^ 2 * v ^ 2 * (V / κ)) := by
    have s1 : ⟪u, e⟫ ≤ ‖u‖ * (L * v * ‖d‖) := (real_inner_le_norm u e).trans (mul_le_mul_of_nonneg_left g1 (norm_nonneg u))
    have s2 : 2 * θ * (‖u‖ * (L * v * ‖d‖)) ≤ a' * ‖u‖ ^ 2 + θ ^ 2 / a' * (L * v * ‖d‖) ^ 2 := by
      have : a' * ‖u‖ ^ 2 + θ ^ 2 / a' * (L * v * ‖d‖) ^ 2 - 2 * θ * (‖u‖ * (L * v * ‖d‖)) = (a' * ‖u‖ - θ * (L * v * ‖d‖)) ^ 2 / a' := by
        field_simp; ring
      have : 0 ≤ (a' * ‖u‖ - θ * (L * v * ‖d‖)) ^ 2 / a' := by positivity
      linarith
    calc 2 * θ * ⟪u, e⟫ ≤ 2 * θ * (‖u‖ * (L * v * ‖d‖)) := by gcongr
      _ ≤ a' * ‖u‖ ^ 2 + θ ^ 2 / a' * (L ^ 2 * v ^ 2 * ‖d‖ ^ 2) := by rw [mul_pow, mul_pow] at s2; exact s2
      _ ≤ _ := by gcongr
  have sq : 5 * θ ^ 2 * q ≤ 10 * h ^ 2 * (L ^ 2 * v ^ 2 * (V / κ)) + 10 * h ^ 2 * (h ^ 2 * (ℓ ^ 2 * (V / κ))) := by
    have q1 : q ≤ 2 * (L ^ 2 * v ^ 2 * (V / κ)) + 2 * (h ^ 2 * (ℓ ^ 2 * (V / κ))) := by
      refine g2.trans ?_
      rw [mul_pow, mul_pow]; gcongr
    have q0 : 0 ≤ q := by rw [hq]; exact sum_nonneg fun i _ => mul_nonneg measureReal_nonneg (sq_nonneg _)
    calc 5 * θ ^ 2 * q ≤ 5 * h ^ 2 * (2 * (L ^ 2 * v ^ 2 * (V / κ)) + 2 * (h ^ 2 * (ℓ ^ 2 * (V / κ)))) := by gcongr
      _ = _ := by ring
  calc _ ≤ (r₀ + 4 / 3 * α) * V + (a' * V + h ^ 2 / a' * (L ^ 2 * v ^ 2 * (V / κ))) +
        (10 * h ^ 2 * (L ^ 2 * v ^ 2 * (V / κ)) + 10 * h ^ 2 * (h ^ 2 * (ℓ ^ 2 * (V / κ)))) := by gcongr
    _ = _ := by field_simp; ring

/-- The weighted distance. -/
noncomputable def Gl (b c h : ℝ) (U : E → ℝ) (ϑ : ℝ) (p : (E × E) × (E × E)) : ℝ := √(Vz b c h (p.1 - p.2) * exp (ϑ * En U (kc c) h p.2))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem wgt_cont {U : E → ℝ} (cU : Continuous U) (ϑ k h : ℝ) : Continuous fun z : E × E => exp (ϑ * En U k h z) := by
  have : Continuous fun z : E × E => En U k h z := by unfold En mid; fun_prop
  exact Real.continuous_exp.comp (this.const_mul ϑ)

/-- **Contraction of the weighted distance.** `Λ` is the rate of the form and `C` the gain of the energy. The friction in the energy pays for
the growth of the form through the velocity. -/
theorem contr_gen {U : E → ℝ} {nb Λ C ϑ : ℝ} (H : Num E b c h r₀ m M) (r1 : r₀ ≤ 1) (N : Bat (fun i => ν.real {i}) A n K α) (T : Tgt s m M)
    (cn : ∀ i, Continuous (n i)) (cK : ∀ i, Continuous (K i)) (L0 : 0 ≤ L) (κ0 : 0 < κ) (hκ : κ ≤ 1 - b ^ 2 / c) (a0 : 0 < a')
    (lipK : ∀ x y v, ∑ i, ν.real {i} * ‖K i x v - K i y v‖ ^ 2 ≤ (L * ‖v‖ * ‖x - y‖) ^ 2)
    (lipn : ∀ x y, ∑ i, ν.real {i} * ‖n i x - n i y‖ ^ 2 ≤ ℓ ^ 2 * ‖x - y‖ ^ 2) (cU : Continuous U) (hU : Smooth U s M)
    (hσ : σ ^ 2 = 1 - c ^ 2) (hn : ∀ i x, ‖n i x‖ ≤ nb) (hK : ∀ i x v, ‖K i x v‖ ≤ ‖v‖)
    (hη : ∀ x v, ∑ i, ν.real {i} * ‖K i x v - ∑ a, ν.real {a} • K a x v‖ ^ 2 ≤ 1 / 4 * ‖v‖ ^ 2) (Mh : M * h ^ 2 ≤ 1 - c) (c1 : c < 1)
    (nb0 : 0 ≤ nb) (D1 : (1 : ℝ) ≤ Module.finrank ℝ E) (l0 : 0 < Λ) (l1 : 16 * Λ ≤ 3 * (1 - c ^ 2)) (l2 : 4 * Λ ≤ 1)
    (hC : C = Cin c h nb (Module.finrank ℝ E) (4 / (1 - c ^ 2))) (hϑ : ϑ = Λ / (4 * C))
    (tot : r₀ + 4 / 3 * α + a' + 10 * h ^ 2 * (h ^ 2 * ℓ ^ 2) / κ ≤ 1 - Λ)
    (pay : 128 * (h ^ 2 / κ * (1 / a' + 10) * L ^ 2) * C ≤ Λ * (1 - c ^ 2)) (r00 : 0 ≤ r₀) (p : (E × E) × (E × E)) :
    ∫⁻ q, ENNReal.ofReal (Gl b c h U ϑ q) ∂rk (ν.prod (stdGaussian E)) (twin (Fs s n K h c σ)) p ≤
      ENNReal.ofReal (exp (-(3 / 8 * Λ))) * ENNReal.ofReal (Gl b c h U ϑ p) := by
  have c0 := H.c0
  have h0 := H.h0
  have q0 : 0 < 1 - c ^ 2 := by nlinarith
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = Module.finrank ℝ E := ⟨_, rfl⟩
  rw [← hD] at D1 hC
  have r0 : 0 ≤ 4 / (1 - c ^ 2) := by positivity
  have nn : 0 ≤ h ^ 2 * nb ^ 2 := by positivity
  have C1 : 3 / 2 * (1 - c ^ 2) ≤ C := by
    have : 0 ≤ (1 + 4 / (1 - c ^ 2)) * (h ^ 2 * nb ^ 2) := by positivity
    rw [hC, Cin]; nlinarith
  have C2 : 4 / (1 - c ^ 2) * (h ^ 2 * nb ^ 2) ≤ C := by
    have : 0 ≤ 3 / 2 * (1 - c ^ 2) * D := by positivity
    rw [hC, Cin]; linarith
  have C0 : 0 < C := by linarith
  have tC : ϑ * C = Λ / 4 := by rw [hϑ]; field_simp
  have t0 : 0 ≤ ϑ := by rw [hϑ]; positivity
  have t1 : ϑ ≤ 1 / 32 := by
    refine le_of_mul_le_mul_right ?_ C0
    rw [tC]; linarith
  have t2 : 64 * ϑ * (h ^ 2 * nb ^ 2) ≤ 1 - c ^ 2 := by
    have a1 : ϑ * (4 / (1 - c ^ 2) * (h ^ 2 * nb ^ 2)) ≤ Λ / 4 := by rw [← tC]; gcongr
    have a2 : ϑ * (h ^ 2 * nb ^ 2) = ϑ * (4 / (1 - c ^ 2) * (h ^ 2 * nb ^ 2)) * ((1 - c ^ 2) / 4) := by field_simp
    calc _ = 64 * (ϑ * (h ^ 2 * nb ^ 2)) := by ring
      _ ≤ 64 * (Λ / 4 * ((1 - c ^ 2) / 4)) := by rw [a2]; gcongr
      _ = 4 * Λ * (1 - c ^ 2) := by ring
      _ ≤ 1 * (1 - c ^ 2) := by gcongr
      _ = _ := one_mul _
  obtain ⟨Y, hY⟩ : ∃ Y, Y = h ^ 2 / κ * (1 / a' + 10) * L ^ 2 := ⟨_, rfl⟩
  have Y0 : 0 ≤ Y := by rw [hY]; positivity
  have V0 : ∀ z : E × E, 0 ≤ Vz b c h z := fun z => Wf_nonneg H.bc.le _ _
  have a : ∫⁻ q, ENNReal.ofReal (Vz b c h (q.1 - q.2)) ∂rk (ν.prod (stdGaussian E)) (twin (Fs s n K h c σ)) p ≤
      ENNReal.ofReal ((1 - Λ + Y * ‖p.2.2‖ ^ 2) * Vz b c h (p.1 - p.2)) := by
    refine (mean_gen (σ := σ) H r1 N T cn cK L0 κ0 hκ a0 lipK lipn p).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← hY]
    exact mul_le_mul_of_nonneg_right (by linarith) (V0 _)
  have b' : ∫⁻ q, ENNReal.ofReal (exp (ϑ * En U (kc c) h q.2)) ∂rk (ν.prod (stdGaussian E)) (twin (Fs s n K h c σ)) p ≤
      ENNReal.ofReal (exp (ϑ * (En U (kc c) h p.2 - (1 - c ^ 2) / 32 * ‖p.2.2‖ ^ 2 + C))) := by
    have mE : Measurable fun q : (E × E) × (E × E) => ENNReal.ofReal (exp (ϑ * En U (kc c) h q.2)) :=
      ((wgt_cont cU ϑ (kc c) h).comp continuous_snd).measurable.ennreal_ofReal
    rw [lint_twin T.cont cn cK mE]
    have := energy_drift (z := p.2) hU T.M0.le h0 Mh c0.le c1.le hσ t0 t1 nb0 t2 r0 (η := 1 / 4) (by field_simp; norm_num) N.p0 N.p1 N.mean hn hK
      (R := fun x v => ∑ a, ν.real {a} • K a x v) hη
    rw [← hD, ← Cin, ← hC] at this
    refine le_trans (le_of_eq (sum_congr rfl fun b _ => ?_)) this
    rw [ofReal_measureReal]; rfl
  have N0 := V0 (p.1 - p.2)
  have x0 : 0 ≤ 1 - Λ + Y * ‖p.2.2‖ ^ 2 := by
    have : 0 ≤ Y * ‖p.2.2‖ ^ 2 := by positivity
    linarith
  have mV : Measurable fun q : (E × E) × (E × E) => Vz b c h (q.1 - q.2) := (Vz_cont.comp (continuous_fst.sub continuous_snd)).measurable
  have mE : Measurable fun q : (E × E) × (E × E) => exp (ϑ * En U (kc c) h q.2) := ((wgt_cont cU ϑ (kc c) h).comp continuous_snd).measurable
  refine (lint_sqrt _ mV mE (fun q => V0 _) (mul_nonneg x0 N0) a b').trans ?_
  rw [← ENNReal.ofReal_mul (exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have fin : (1 - Λ + Y * ‖p.2.2‖ ^ 2) * Vz b c h (p.1 - p.2) * exp (ϑ * (En U (kc c) h p.2 - (1 - c ^ 2) / 32 * ‖p.2.2‖ ^ 2 + C)) ≤
      exp (-(3 / 8 * Λ)) ^ 2 * (Vz b c h (p.1 - p.2) * exp (ϑ * En U (kc c) h p.2)) := by
    have v0 := sq_nonneg ‖p.2.2‖
    have pay' : Y ≤ ϑ * ((1 - c ^ 2) / 32) := by
      refine le_of_mul_le_mul_right ?_ C0
      rw [show ϑ * ((1 - c ^ 2) / 32) * C = ϑ * C * ((1 - c ^ 2) / 32) by ring, tC]
      rw [← hY] at pay; linarith
    have e1 : 1 - Λ + Y * ‖p.2.2‖ ^ 2 ≤ exp (-Λ + ϑ * ((1 - c ^ 2) / 32) * ‖p.2.2‖ ^ 2) := by
      refine le_trans ?_ (add_one_le_exp _)
      have := mul_le_mul_of_nonneg_right pay' v0
      linarith
    calc _ ≤ exp (-Λ + ϑ * ((1 - c ^ 2) / 32) * ‖p.2.2‖ ^ 2) * Vz b c h (p.1 - p.2) *
          exp (ϑ * (En U (kc c) h p.2 - (1 - c ^ 2) / 32 * ‖p.2.2‖ ^ 2 + C)) := by gcongr
      _ = Vz b c h (p.1 - p.2) * exp (-Λ + ϑ * C + ϑ * En U (kc c) h p.2) := by
          rw [mul_right_comm, ← exp_add, mul_comm]; congr 2; ring
      _ = _ := by rw [tC, ← exp_nat_mul, mul_left_comm, ← exp_add]; congr 2; push_cast; ring
  calc _ ≤ √(exp (-(3 / 8 * Λ)) ^ 2 * (Vz b c h (p.1 - p.2) * exp (ϑ * En U (kc c) h p.2))) := Real.sqrt_le_sqrt fin
    _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (exp_pos _).le]; rfl

end chain

section mixing

variable {Z Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Z × Ω → Z}
variable [NormedAddCommGroup Z] [BorelSpace Z] [SecondCountableTopology Z] [ProperSpace Z] {V : Z → ℝ} {A : ℝ}

/-- **One stationary law and the convergence to it** when a squared distance times a weight `g ≥ 1` contracts after a square root. -/
theorem mixw (S : Sq V A) (mF : Measurable F) (cF : ∀ ω, Continuous fun z => F (z, ω)) {r C : ℝ} (r0 : 0 ≤ r) (r1 : r < 1) (C0 : 0 ≤ C)
    {z₀ : Z} (dr : ∀ z, ∫⁻ w, ENNReal.ofReal (V (w - z₀)) ∂rk μ F z ≤ ENNReal.ofReal (r * V (z - z₀) + C)) {g : Z → ℝ} (cg : Continuous g)
    (g1 : ∀ z, 1 ≤ g z) {q : ℝ} (q0 : 0 ≤ q) (q1 : q < 1)
    (G1 : ∀ p, ∫⁻ w, ENNReal.ofReal √(V (w.1 - w.2) * g w.2) ∂rk μ (twin F) p ≤ ENNReal.ofReal q * ENNReal.ofReal √(V (p.1 - p.2) * g p.2)) :
    ∃ μs : Measure Z, IsProbabilityMeasure μs ∧ rk μ F ∘ₘ μs = μs ∧
      ∫⁻ w, ENNReal.ofReal (V (w - z₀)) ∂μs ≤ ENNReal.ofReal (C / (1 - r)) ∧
      (∀ μ' : Measure Z, IsProbabilityMeasure μ' → rk μ F ∘ₘ μ' = μ' → μ' = μs) ∧
      ∀ z k, ∃ Q ∈ Cpl μs ((rk μ F ^ k) z), ∫⁻ p, ENNReal.ofReal √(V (p.1 - p.2)) ∂Q ≤
        ENNReal.ofReal (q ^ k * √((2 * (C / (1 - r)) + 2 * V (z - z₀)) * g z)) := by
  have A0 := S.A0
  have g0 : ∀ z, 0 ≤ g z := fun z => zero_le_one.trans (g1 z)
  have cG : Continuous fun p : Z × Z => √(V (p.1 - p.2) * g p.2) := ((S.cV.comp (continuous_fst.sub continuous_snd)).mul (cg.comp continuous_snd)).sqrt
  have mG : Measurable fun p : Z × Z => ENNReal.ofReal √(V (p.1 - p.2) * g p.2) := cG.measurable.ennreal_ofReal
  have cW : Continuous fun z => V (z - z₀) := S.cV.comp (continuous_id.sub continuous_const)
  have ge : ∀ p : Z × Z, √(V (p.1 - p.2)) ≤ √(V (p.1 - p.2) * g p.2) := fun p => Real.sqrt_le_sqrt (le_mul_of_one_le_right (S.V0 _) (g1 _))
  obtain ⟨μs, pμ, inv, mom, uni, -⟩ := stationary mF cF (V := fun z => V (z - z₀)) cW (fun z => S.V0 _) (fun R => ⟨‖z₀‖ + (1 + A * R), fun z hz => by
      have a := S.low (z - z₀)
      have b : ‖z - z₀‖ ≤ 1 + A * R := by nlinarith [mul_le_mul_of_nonneg_left hz A0.le, sq_nonneg (‖z - z₀‖ - 1), norm_nonneg (z - z₀)]
      calc ‖z‖ = ‖z₀ + (z - z₀)‖ := by congr 1; abel
        _ ≤ _ := (norm_add_le _ _).trans (by linarith)⟩)
    r0 r1 C0 dr mG (fun ε ε0 => ⟨ENNReal.ofReal √A, ENNReal.ofReal_ne_top, fun p => by
      rw [← ofReal_norm, ← ENNReal.ofReal_mul (sqrt_nonneg _), ← ENNReal.ofReal_add ε0.le (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))]
      refine ENNReal.ofReal_le_ofReal ?_
      have a : ‖p.1 - p.2‖ ≤ √A * √(V (p.1 - p.2)) := by
        rw [← Real.sqrt_mul A0.le]; exact Real.le_sqrt_of_sq_le (S.low _)
      have b := mul_le_mul_of_nonneg_left (ge p) (sqrt_nonneg A)
      linarith⟩)
    (ρ := ENNReal.ofReal q) (by rw [ENNReal.ofReal_lt_one]; exact q1) G1 (A := fun z => ENNReal.ofReal √((2 + 2 * V (z - z₀)) * g z))
    (fun z => ENNReal.ofReal_ne_top) (fun w z => by
      have a := S.V0 (w - z₀)
      have b := S.V0 (z - z₀)
      rw [← ENNReal.ofReal_mul (by linarith)]
      refine ENNReal.ofReal_le_ofReal ?_
      have k1 : V (w - z) ≤ (V (w - z₀) + 1) ^ 2 * (2 + 2 * V (z - z₀)) := by
        have := S.two (w - z₀) (z - z₀)
        rw [sub_sub_sub_cancel_right] at this
        nlinarith [mul_nonneg a b, mul_nonneg a a, mul_nonneg (mul_nonneg a a) b]
      calc √(V (w - z) * g z) ≤ √((V (w - z₀) + 1) ^ 2 * ((2 + 2 * V (z - z₀)) * g z)) := by
            refine Real.sqrt_le_sqrt ?_
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right k1 (g0 z)
        _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)])
  refine ⟨μs, pμ, inv, mom, uni, fun z k => ?_⟩
  obtain ⟨Q, hQ, b⟩ := conv_from mF mG G1 inv z k
  refine ⟨Q, hQ, (lintegral_mono fun p => ENNReal.ofReal_le_ofReal (ge p)).trans (b.trans ?_)⟩
  have d0 : 0 < 1 - r := by linarith
  have vz := S.V0 (z - z₀)
  have b1 := cost_at S (div_nonneg C0 d0.le) mom z
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow q0]
  gcongr
  have mw : Measurable fun w : Z => V (w - z) := (S.cV.comp (continuous_id.sub continuous_const)).measurable
  exact lint_sqrt μs (f := fun w => V (w - z)) (g := fun _ => g z) mw measurable_const (fun w => S.V0 _)
    (A := 2 * (C / (1 - r)) + 2 * V (z - z₀)) (B := g z) (by positivity) b1 (by rw [lintegral_const, measure_univ, mul_one])

end mixing

end RTS.ExplLowGen
