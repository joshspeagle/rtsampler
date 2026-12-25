import RTS.Accuracy.Contraction.ContractionAutocorrelation

/-!
# Autocorrelations from a bound after `k` steps (paper: `prop:gauss-rate`)

`RateEss.acov_sq` bounds the autocovariances when two copies come closer in every step. Here the mean square difference of the observable is bounded only
after `k` steps, from two independent draws of the stationary law (`acov_pow`). `ess_pow` sums the bounds.
-/

open Finset Real MeasureTheory Measure ProbabilityTheory
open scoped ENNReal

namespace RTS.GsrEss

open RandomStep RateTransport RateStationary RateEss

variable {Z Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Z × Ω → Z}

/-- **The autocovariance at the lag `k`.** `D` bounds the mean square difference of `f` after `k` steps of two coupled copies that start from two
independent draws of the stationary law. -/
theorem acov_pow (hF : Measurable F) {a : Measure Z} [IsProbabilityMeasure a] (inv : rk μ F ∘ₘ a = a) {f : Z → ℝ} (mf : Measurable f)
    (f2 : MemLp f 2 a) {D : ℝ} (D0 : 0 ≤ D) (k : ℕ)
    (hD : ∫⁻ q, ENNReal.ofReal ((f q.1 - f q.2) ^ 2) ∂((rk μ (twin F) ^ k : Kernel (Z × Z) (Z × Z)) ∘ₘ (a.prod a)) ≤ ENNReal.ofReal D) :
    acov (rk μ F) a f k ^ 2 ≤ (∫ z, (f z - ∫ w, f w ∂a) ^ 2 ∂a) * min (∫ z, (f z - ∫ w, f w ∂a) ^ 2 ∂a) (D / 2) := by
  have mk : IsMarkovKernel (rk μ F) := rk_markov hF
  have mk' : IsMarkovKernel (rk μ (twin F)) := rk_markov (twin_meas hF)
  have mkn := pow_markov (rk μ F) k
  have mkn' := pow_markov (rk μ (twin F)) k
  have invk := inv_pow inv k
  have mu := up_meas (rk μ F) mf k
  have f1 : Integrable f a := f2.integrable (by norm_num)
  obtain ⟨m, hm⟩ : ∃ m, m = ∫ w, f w ∂a := ⟨_, rfl⟩
  have fm : MemLp (fun z => f z - m) 2 a := f2.sub (memLp_const m)
  -- almost every start gives a square integrable `f`
  have fin : ∫⁻ z, ∫⁻ w, ENNReal.ofReal ((f w - m) ^ 2) ∂(rk μ F ^ k : Kernel Z Z) z ∂a = ∫⁻ z, ENNReal.ofReal ((f z - m) ^ 2) ∂a := by
    rw [← lint_comp _ _ ((mf.sub_const m).pow_const 2).ennreal_ofReal, invk]
  have fin2 : ∫⁻ z, ENNReal.ofReal ((f z - m) ^ 2) ∂a = ENNReal.ofReal (∫ z, (f z - m) ^ 2 ∂a) :=
    (ofReal_integral_eq_lintegral_ofReal fm.integrable_sq (.of_forall fun x => sq_nonneg _)).symm
  have ae : ∀ᵐ z ∂a, MemLp (fun w => f w - m) 2 ((rk μ F ^ k : Kernel Z Z) z) := by
    have : ∀ᵐ z ∂a, ∫⁻ w, ENNReal.ofReal ((f w - m) ^ 2) ∂(rk μ F ^ k : Kernel Z Z) z < ⊤ :=
      ae_lt_top ((mf.sub_const m).pow_const 2).ennreal_ofReal.lintegral_kernel (by rw [fin, fin2]; exact ENNReal.ofReal_ne_top)
    filter_upwards [this] with z hz
    exact memLp_of_lint (mf.sub_const m) hz.ne
  have aei : ∀ᵐ z ∂a, Integrable f ((rk μ F ^ k : Kernel Z Z) z) := by
    filter_upwards [ae] with z hz
    have := (hz.integrable (by norm_num)).add (integrable_const m)
    refine this.congr (.of_forall fun w => ?_)
    simp
  have um : ∀ᵐ z ∂a, up (rk μ F) f k z - m = ∫ w, (f w - m) ∂(rk μ F ^ k : Kernel Z Z) z := by
    filter_upwards [aei] with z hz
    rw [integral_sub hz (integrable_const m), integral_const, probReal_univ, one_smul, up]
  -- the first bound of the second moment
  have b1 : ∫⁻ z, ENNReal.ofReal ((up (rk μ F) f k z - m) ^ 2) ∂a ≤ ENNReal.ofReal (∫ z, (f z - m) ^ 2 ∂a) := by
    rw [← fin2, ← fin]
    refine lintegral_mono_ae ?_
    filter_upwards [um] with z hz
    rw [hz]; exact jens (mf.sub_const m)
  have uL : MemLp (fun z => up (rk μ F) f k z - m) 2 a := memLp_of_lint (mu.sub_const m) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top b1)
  have v0 : 0 ≤ ∫ z, (f z - m) ^ 2 ∂a := integral_nonneg fun x => sq_nonneg _
  have c1 : ∫ z, (up (rk μ F) f k z - m) ^ 2 ∂a ≤ ∫ z, (f z - m) ^ 2 ∂a := by
    rw [← ENNReal.ofReal_le_ofReal_iff v0]
    exact (ofReal_integral_eq_lintegral_ofReal uL.integrable_sq (.of_forall fun x => sq_nonneg _)).trans_le b1
  -- the second bound uses the two copies
  have uL' : MemLp (up (rk μ F) f k) 2 a := by
    have := uL.add (memLp_const m)
    refine this.ae_eq (.of_forall fun z => ?_)
    simp
  have mean : ∫ z, up (rk μ F) f k z ∂a = m := by
    have := int_comp (rk μ F ^ k : Kernel Z Z) a (f := f) (by rw [invk]; exact f1)
    rw [invk] at this
    rw [hm, this]; rfl
  have mg : Measurable fun q : Z × Z => ENNReal.ofReal ((f q.1 - f q.2) ^ 2) :=
    (((mf.comp measurable_fst).sub (mf.comp measurable_snd)).pow_const 2).ennreal_ofReal
  have b2 : ∫⁻ p, ENNReal.ofReal ((up (rk μ F) f k p.1 - up (rk μ F) f k p.2) ^ 2) ∂(a.prod a) ≤ ENNReal.ofReal D := by
    have pt : ∀ᵐ p ∂(a.prod a), ENNReal.ofReal ((up (rk μ F) f k p.1 - up (rk μ F) f k p.2) ^ 2) ≤
        ∫⁻ q, ENNReal.ofReal ((f q.1 - f q.2) ^ 2) ∂(rk μ (twin F) ^ k : Kernel (Z × Z) (Z × Z)) p := by
      have h1 : ∀ᵐ p ∂(a.prod a), Integrable f ((rk μ F ^ k : Kernel Z Z) p.1) := Measure.quasiMeasurePreserving_fst.ae aei
      have h2 : ∀ᵐ p ∂(a.prod a), Integrable f ((rk μ F ^ k : Kernel Z Z) p.2) := Measure.quasiMeasurePreserving_snd.ae aei
      filter_upwards [h1, h2] with p i1 i2
      obtain ⟨T, hT⟩ : ∃ T, T = (rk μ (twin F) ^ k : Kernel (Z × Z) (Z × Z)) p := ⟨_, rfl⟩
      have t1 : T.map Prod.fst = (rk μ F ^ k : Kernel Z Z) p.1 := Measure.ext_of_lintegral _ fun φ mφ => by
        rw [lintegral_map mφ measurable_fst, hT, marg_fst hF mφ]
      have t2 : T.map Prod.snd = (rk μ F ^ k : Kernel Z Z) p.2 := Measure.ext_of_lintegral _ fun φ mφ => by
        rw [lintegral_map mφ measurable_snd, hT, marg_snd hF mφ]
      have pT : IsProbabilityMeasure T := by rw [hT]; infer_instance
      have j1 : Integrable (fun q : Z × Z => f q.1) T := by rw [← t1] at i1; exact i1.comp_measurable measurable_fst
      have j2 : Integrable (fun q : Z × Z => f q.2) T := by rw [← t2] at i2; exact i2.comp_measurable measurable_snd
      have e : up (rk μ F) f k p.1 - up (rk μ F) f k p.2 = ∫ q, (f q.1 - f q.2) ∂T := by
        rw [integral_sub j1 j2, up, up, ← t1, ← t2, integral_map measurable_fst.aemeasurable mf.aestronglyMeasurable,
          integral_map measurable_snd.aemeasurable mf.aestronglyMeasurable]
      rw [e, ← hT]
      exact jens ((mf.comp measurable_fst).sub (mf.comp measurable_snd))
    refine (lintegral_mono_ae pt).trans ?_
    rw [← lint_comp _ _ mg]; exact hD
  have c2 : ∫ z, (up (rk μ F) f k z - m) ^ 2 ∂a ≤ D / 2 := by
    obtain ⟨i, e⟩ := two_copies uL'
    rw [mean] at e
    have : ∫ p, (up (rk μ F) f k p.1 - up (rk μ F) f k p.2) ^ 2 ∂(a.prod a) ≤ D := by
      rw [← ENNReal.ofReal_le_ofReal_iff D0]
      exact (ofReal_integral_eq_lintegral_ofReal i (.of_forall fun x => sq_nonneg _)).trans_le b2
    linarith
  rw [acov, ← hm]
  exact (cs2 fm uL).trans (mul_le_mul_of_nonneg_left (le_min c1 c2) v0)

/-- **The sum of the autocorrelations** when the mean square difference after `k` steps is at most `2 v S (1 - r) ^ k`, with the variance `v`. -/
theorem ess_pow (hF : Measurable F) {a : Measure Z} [IsProbabilityMeasure a] (inv : rk μ F ∘ₘ a = a) {f : Z → ℝ} (mf : Measurable f)
    (f2 : MemLp f 2 a) {v S r : ℝ} (hv : v = ∫ z, (f z - ∫ w, f w ∂a) ^ 2 ∂a) (v0 : 0 < v) (S0 : 0 ≤ S) (r0 : 0 < r) (r1 : r < 1)
    (hD : ∀ k : ℕ, ∫⁻ q, ENNReal.ofReal ((f q.1 - f q.2) ^ 2) ∂((rk μ (twin F) ^ k : Kernel (Z × Z) (Z × Z)) ∘ₘ (a.prod a)) ≤
      ENNReal.ofReal (2 * v * S * (1 - r) ^ k)) (N : ℕ) :
    1 + 2 * ∑ k ∈ range N, |acov (rk μ F) a f (k + 1)| / v ≤ 3 + 4 / r + 2 / r * max 0 (log S) := by
  refine iat v0 r0 r1 (fun k => ?_) N
  have r2 : 0 ≤ (1 - r) ^ k := pow_nonneg (by linarith) k
  have := acov_pow hF inv mf f2 (by positivity) k (hD k)
  rw [← hv] at this
  refine this.trans (le_of_eq ?_)
  congr 2; ring

end RTS.GsrEss
