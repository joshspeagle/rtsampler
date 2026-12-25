import RTS.Bias.NoisyChain.NoRefreshChain
import RTS.Dynamics.PolarGaussian.ShiftedGaussianNoise
import RTS.Directional.Harris.HarrisExplicitRate
/-!
# The pair chain driven by shifted noise (part of `res:finiteD`(i))

The law of the pair after `N` steps is the law of the path with noise `ω k + β k`, weighted by the product of the densities of the
shifts (`shift`). The path is jointly measurable in the noise and in a parameter of the shifts (`measurable_zp`).
-/
open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.FinDShift
open Sampler FinDBase NoisyStep TextNoiseSym ShiftedNoise BiasHarris StepMoments

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- One step of the pair. -/
noncomputable def ps (u n : Dir E) (h τ b : ℝ) (z : ℝ × ℝ) (ζ : E) : ℝ × ℝ := obs (stp h τ b (sec u n z) ζ)

/-- The path of the pair with the noise `ω k + β k`. -/
noncomputable def zp (u n : Dir E) (h τ b : ℝ) (β : ℕ → E) (z₀ : ℝ × ℝ) : ℕ → (ℕ → E) → ℝ × ℝ
  | 0, _ => z₀
  | k + 1, ω => ps u n h τ b (zp u n h τ b β z₀ k ω) (ω k + β k)

/-- The product of the densities. -/
noncomputable def dp (β : ℕ → E) (N : ℕ) (ω : ℕ → E) : ℝ≥0∞ := ∏ k ∈ Finset.range N, ENNReal.ofReal (dens (β k) (ω k))

variable {u n : Dir E} {h τ b : ℝ}

theorem measurable_ps : Measurable fun p : (ℝ × ℝ) × E => ps u n h τ b p.1 p.2 := measurable_pair u n h τ b

/-- Measurability of a function of one step with measurable arguments. -/
theorem comp_ps {A : Type*} [MeasurableSpace A] {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) {z : A → ℝ × ℝ} {ζ : A → E}
    (hz : Measurable z)
    (hζ : Measurable ζ) : Measurable fun q => f (ps u n h τ b (z q) (ζ q)) := by
  have h1 := hz.prodMk hζ
  have h2 := (measurable_ps (u := u) (n := n) (h := h) (τ := τ) (b := b)).comp h1
  have h3 := hf.comp h2
  exact h3

theorem comp_all {A : Type*} [MeasurableSpace A] {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) {z : A → ℝ × ℝ} {ζ ζ' : A → E}
    {a : A → ℝ≥0∞} {d : E → ℝ}
    (hd : Measurable d) (ha : Measurable a) (hz : Measurable z) (hζ : Measurable ζ) (hζ' : Measurable ζ') :
    Measurable fun q => a q * (ENNReal.ofReal (d (ζ' q)) * f (ps u n h τ b (z q) (ζ q))) := by
  have h1 := comp_ps (u := u) (n := n) (h := h) (τ := τ) (b := b) hf hz hζ
  have h2 : Measurable fun q => ENNReal.ofReal (d (ζ' q)) := (hd.comp hζ').ennreal_ofReal
  exact ha.mul (h2.mul h1)

theorem measurable_dens (η : E) : Measurable (dens η : E → ℝ) := by unfold dens; fun_prop

/-- Joint measurability in a parameter and the noise. -/
theorem measurable_zp {Θ : Type*} [MeasurableSpace Θ] {β : Θ → ℕ → E} (hβ : ∀ k, Measurable fun c => β c k) (z₀ : ℝ × ℝ) (N : ℕ) :
    Measurable fun q : Θ × (ℕ → E) => zp u n h τ b (β q.1) z₀ N q.2 := by
  induction N with
  | zero => simp only [zp]; exact measurable_const
  | succ N ih =>
    simp only [zp]
    have h1 : Measurable fun q : Θ × (ℕ → E) => q.2 N + β q.1 N :=
      ((measurable_pi_apply N).comp measurable_snd).add ((hβ N).comp measurable_fst)
    have h2 := ih.prodMk h1
    have h3 := (measurable_ps (u := u) (n := n) (h := h) (τ := τ) (b := b)).comp h2
    exact h3

theorem past_zp (β : ℕ → E) (z₀ : ℝ × ℝ) (N : ℕ) : Measurable[past E N] (zp u n h τ b β z₀ N) := by
  induction N with
  | zero => exact @measurable_const _ _ _ (past E 0) _
  | succ N ih =>
    have h1 : Measurable[past E (N + 1)] fun ω : ℕ → E => ω N + β N := (measurable_noise (Nat.lt_succ_self N)).add_const (β N)
    have h2 : Measurable[past E (N + 1)] fun ω => (zp u n h τ b β z₀ N ω, ω N + β N) :=
      (ih.mono (past_mono N.le_succ) le_rfl).prodMk h1
    have h3 := (measurable_ps (u := u) (n := n) (h := h) (τ := τ) (b := b)).comp h2
    exact h3

theorem past_dp (β : ℕ → E) (N : ℕ) : Measurable[past E N] (dp β N) := by
  induction N with
  | zero => unfold dp; simp only [Finset.range_zero, Finset.prod_empty]; exact @measurable_const _ _ _ (past E 0) _
  | succ N ih =>
    have h1 : Measurable[past E (N + 1)] fun ω : ℕ → E => ENNReal.ofReal (dens (β N) (ω N)) :=
      (ENNReal.measurable_ofReal.comp (measurable_dens (β N))).comp (measurable_noise (Nat.lt_succ_self N))
    have h2 := (ih.mono (past_mono N.le_succ) le_rfl).mul h1
    have e : dp β (N + 1) = fun ω => dp β N ω * ENNReal.ofReal (dens (β N) (ω N)) := by
      funext ω; rw [dp, dp, Finset.prod_range_succ]
    rw [e]; exact h2

/-- **Change of the noise.** -/
theorem shift (β : ℕ → E) (z₀ : ℝ × ℝ) (N : ℕ) {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂(QK u n h τ b ^ N) z₀ = ∫⁻ ω, dp β N ω * f (zp u n h τ b β z₀ N ω) ∂PN E := by
  induction N generalizing f with
  | zero =>
    have : (QK u n h τ b ^ 0) z₀ = dirac z₀ := Kernel.id_apply z₀
    rw [this, lintegral_dirac' _ hf]
    simp [dp, zp]
  | succ N ih =>
    rw [pow_apply', lintegral_bind (Kernel.aemeasurable _) hf.aemeasurable, ih hf.lintegral_kernel]
    have mF : Measurable fun q : (ℝ≥0∞ × (ℝ × ℝ)) × E =>
        q.1.1 * (ENNReal.ofReal (dens (β N) q.2) * f (ps u n h τ b q.1.2 (q.2 + β N))) :=
      comp_all hf (measurable_dens (β N)) (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst)
          (measurable_snd.add_const _)
        measurable_snd
    have key := lintegral_next ((past_dp β N).prodMk (past_zp (u := u) (n := n) (h := h) (τ := τ) (b := b) β z₀ N)) mF
    have e1 : ∀ ω : ℕ → E, dp β (N + 1) ω * f (zp u n h τ b β z₀ (N + 1) ω) =
        dp β N ω * (ENNReal.ofReal (dens (β N) (ω N)) * f (ps u n h τ b (zp u n h τ b β z₀ N ω) (ω N + β N))) := fun ω => by
      rw [dp, Finset.prod_range_succ, mul_assoc]; rfl
    simp only [e1]
    refine Eq.trans ?_ key.symm
    refine lintegral_congr fun ω => ?_
    simp only
    have m1 : Measurable fun ζ : E => f (ps u n h τ b (zp u n h τ b β z₀ N ω) ζ) := comp_ps hf measurable_const measurable_id
    have m3 : Measurable fun ζ : E => f (ps u n h τ b (zp u n h τ b β z₀ N ω) (ζ + β N)) :=
      comp_ps hf measurable_const (measurable_id.add_const _)
    have m2 : Measurable fun ζ : E => ENNReal.ofReal (dens (β N) ζ) * f (ps u n h τ b (zp u n h τ b β z₀ N ω) (ζ + β N)) :=
      (measurable_dens (β N)).ennreal_ofReal.mul m3
    rw [lintegral_const_mul _ m2, lintegral_shift (β N) m1, lint_QK u n h τ b hf]
    rfl

end RTS.FinDShift
