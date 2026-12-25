import RTS.Langevin.GeneralTargets.PartialRefreshInequality
import RTS.Langevin.GeneralTargets.GeneralPairRun
/-!
# The ray tracer with partial refreshes (paper: `thm:langevin-general`)

`rayP` is one DKD step of the ray tracer with the noisy score `s(y) + σ ζ`, followed by the partial refresh `u ↦ (u + ν ξ)/|u + ν ξ|`. With
`σ² h = 2 c₁² γ` and `ν² D = 2 c₂² γ h` the friction from the noise is `c₁² γ` and the friction from the refresh is `c₂² γ`. The reference chain
`refP` is `GelRef.ref` with the friction `γ` and the normal vector `c₁ ζ + c₂ ξ`, where `c₁² + c₂² = 1`. `main` is the theorem `GelMain.main` for these
two chains.
-/
open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal Nat

namespace RTS.GelPrRay
open Sampler GelScore GelNoise GelVel GelStep GelOne GelRef GelRay NearFlow GelPrOne GelPrStep GelPrRun
open NoisyStep (nrm)
open GelRun (ray_meas path gap_meas)
open GelMain (start)
open CostSequential (draws)
open GrowRuns (run)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {s : E → E} {U : E → ℝ} {M γ h σ ν c₁ c₂ : ℝ}

local notation "dd" => (Module.finrank ℝ E : ℝ)

/-- **One step of the ray tracer with a partial refresh**: a DKD step of arc `h √D` with the noisy score `s(y) + σ ζ`, and then `u` is replaced by
`(u + ν ξ)/|u + ν ξ|`. The random input is the pair `(ζ, ξ)`. -/
noncomputable def rayP (s : E → E) (h σ ν : ℝ) (z : Phase E) (ω : E × E) : Phase E :=
  ((ray s h σ z ω.1).1, nrm (ray s h σ z ω.1).2 (((ray s h σ z ω.1).2 : E) + ν • ω.2))

/-- The reference chain with the friction `γ` and the normal vector `c₁ ζ + c₂ ξ`. -/
noncomputable def refP (s : E → E) (γ h c₁ c₂ : ℝ) (w ω : E × E) : E × E := ref s γ h w (c₁ • ω.1 + c₂ • ω.2)

theorem speed (h0 : 0 ≤ h) (z : Phase E) (ω : E × E) : ‖(rayP s h σ ν z ω).1 - z.1‖ ≤ h * √dd := by
  have := path (s := s) (σ := σ) h0 z (fun _ => ω.1) 1
  rw [Nat.cast_one, one_mul] at this
  exact this

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem rayP_meas (cs : Continuous s) : Measurable fun q : Phase E × (E × E) => rayP s h σ ν q.1 q.2 := by
  have a : Measurable fun q : Phase E × (E × E) => ray s h σ q.1 q.2.1 := (ray_meas cs h σ).comp (measurable_fst.prodMk measurable_snd.fst)
  exact a.fst.prodMk (StepMoments.measurable_nrm.comp (a.snd.prodMk ((measurable_subtype_coe.comp a.snd).add (measurable_snd.snd.const_smul ν))))

theorem refP_meas (H : Fld s M) : Measurable fun q : (E × E) × (E × E) => refP s γ h c₁ c₂ q.1 q.2 :=
  (ref_cont H γ h).measurable.comp (measurable_fst.prodMk ((measurable_snd.fst.const_smul c₁).add (measurable_snd.snd.const_smul c₂)))

/-- The combined noise vector is a standard normal vector. -/
theorem comb_pres (hs : c₁ ^ 2 + c₂ ^ 2 = 1) :
    MeasurePreserving (fun p : E × E => c₁ • p.1 + c₂ • p.2) ((stdGaussian E).prod (stdGaussian E)) (stdGaussian E) := by
  refine ⟨by fun_prop, ?_⟩
  have := NearGauss.gauss_sum (A := c₁ • ContinuousLinearMap.id ℝ E) (B := c₂ • ContinuousLinearMap.id ℝ E)
    (fun x y => by simp [real_inner_smul_left, real_inner_smul_right]) (fun x y => by simp [real_inner_smul_left, real_inner_smul_right])
    (fun x => by
      have : ‖c₁ • x‖ ^ 2 + ‖c₂ • x‖ ^ 2 = ‖x‖ ^ 2 := by rw [nsm, nsm, ← add_mul, hs, one_mul]
      simpa using this)
  simpa using this

theorem refP_pres (T : Tar U s M) (g0 : 0 ≤ γ) (h0 : 0 ≤ h) (hs : c₁ ^ 2 + c₂ ^ 2 = 1) :
    MeasurePreserving (fun q : (E × E) × (E × E) => refP s γ h c₁ c₂ q.1 q.2)
      (((law U).prod (stdGaussian E)).prod ((stdGaussian E).prod (stdGaussian E))) ((law U).prod (stdGaussian E)) := by
  haveI := T.prob
  exact (ref_pres (pr := law U) T.fld T.grad rfl g0 h0).comp ((MeasurePreserving.id _).prod (comb_pres hs))

/-- **One step of the ray tracer with a partial refresh and of the reference chain.** -/
theorem step_gap (H : Fld s M) (hD : 2 ≤ Module.finrank ℝ E) (g0 : 0 ≤ γ) (h0 : 0 < h) (h1 : h ≤ 1) (hc : 0 ≤ c₁) (hs : c₁ ^ 2 + c₂ ^ 2 = 1)
    (z : Phase E) (w : E × E) :
    ∫⁻ ω, ENNReal.ofReal (gap (rayP s h √(2 * (c₁ ^ 2 * γ) / h) (c₂ * (√(2 * γ * h) / √dd)) z ω) (refP s γ h c₁ c₂ w ω))
        ∂(stdGaussian E).prod (stdGaussian E) ≤
      ENNReal.ofReal ((1 + c2 (lam M γ) * h) * gap z w +
        c2 (lam M γ) * h * (refCost s M h w + (1 / dd + h ^ 2) * (‖s (mid h z)‖ ^ 2 / dd) ^ 4)) := by
  have d2 : (2 : ℝ) ≤ dd := by exact_mod_cast hD
  have d0 : (0 : ℝ) < dd := by linarith
  have q0 : 0 < √dd := sqrt_pos.mpr d0
  have qi : 0 < (√dd)⁻¹ := inv_pos.mpr q0
  have M0 := H.M0
  have n0 : 0 ≤ c₁ ^ 2 * γ := by positivity
  obtain ⟨l1, l2, l3, l4⟩ := lam_facts M0 g0
  have scal : ∀ {a : E} {C : ℝ} {x v ζ : E}, ‖a‖ ≤ C * h ^ 2 * (‖x‖ + ‖v‖ + ‖ζ‖) → C ≤ lam M γ →
      ‖(√dd)⁻¹ • a‖ ≤ lam M γ * h ^ 2 * (‖(√dd)⁻¹ • x‖ + ‖(√dd)⁻¹ • v‖ + √(‖ζ‖ ^ 2 / dd)) := fun {a C x v ζ} ha hC => by
    have e : √(‖ζ‖ ^ 2 / dd) = (√dd)⁻¹ * ‖ζ‖ := by rw [sqrt_div (sq_nonneg _), sqrt_sq (norm_nonneg _)]; ring
    rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos qi, e]
    calc _ ≤ (√dd)⁻¹ * (lam M γ * h ^ 2 * (‖x‖ + ‖v‖ + ‖ζ‖)) := by
          have := ha.trans (by gcongr : C * h ^ 2 * (‖x‖ + ‖v‖ + ‖ζ‖) ≤ lam M γ * h ^ 2 * (‖x‖ + ‖v‖ + ‖ζ‖))
          gcongr
      _ = _ := by ring
  have m : Measurable fun ω : E × E => ENNReal.ofReal (gap (rayP s h √(2 * (c₁ ^ 2 * γ) / h) (c₂ * (√(2 * γ * h) / √dd)) z ω)
      (refP s γ h c₁ c₂ w ω)) :=
    (gap_meas.comp (((rayP_meas H.C1.continuous).comp (measurable_const.prodMk measurable_id)).prodMk
      ((refP_meas H).comp (measurable_const.prodMk measurable_id)))).ennreal_ofReal
  rw [lintegral_prod _ m.aemeasurable]
  have O := GelPrStep.one_step (γ := γ) (h := h) (Λ := lam M γ) (M := M) (c₁ := c₁) (c₂ := c₂) hD g0 l3 l1 l2 h0 h1 hc hs ((√dd)⁻¹ • z.1)
    ((√dd)⁻¹ • w.1) ((√dd)⁻¹ • w.2) ((√dd)⁻¹ • s (mid h z)) ((√dd)⁻¹ • s w.1) z.2 (fun ζ => (√dd)⁻¹ • (ray s h √(2 * (c₁ ^ 2 * γ) / h) z ζ).1)
    (fun ζ => (ray s h √(2 * (c₁ ^ 2 * γ) / h) z ζ).2)
    (fun ζ ξ => (rayP s h √(2 * (c₁ ^ 2 * γ) / h) (c₂ * (√(2 * γ * h) / √dd)) z (ζ, ξ)).2)
    (fun ζ ξ => (√dd)⁻¹ • (refP s γ h c₁ c₂ w (ζ, ξ)).1) (fun ζ ξ => (√dd)⁻¹ • (refP s γ h c₁ c₂ w (ζ, ξ)).2)
    ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [gap_eq d0]
    refine O.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    have e1 : ⟪(√dd)⁻¹ • w.2, (√dd)⁻¹ • s w.1⟫ = ⟪w.2, s w.1⟫ / dd := by
      rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq, inv_pow, sq_sqrt d0.le]; ring
    have e2 : ‖(√dd)⁻¹ • s (mid h z)‖ ^ 8 = (‖s (mid h z)‖ ^ 2 / dd) ^ 4 := by rw [← norm_unit d0]; ring
    rw [e1, e2, norm_unit d0 w.2, norm_unit d0 (s w.1), refCost]; ring
  · -- the scores
    rw [← smul_sub, ← smul_sub, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos qi]
    have n : ‖mid h z - w.1‖ ≤ ‖z.1 - w.1‖ + h * √dd / 2 := by
      have e : mid h z - w.1 = (z.1 - w.1) + (h * √dd / 2) • (z.2 : E) := by rw [mid]; abel
      rw [e]
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_smul, norm_dir, Real.norm_eq_abs, abs_of_pos (by positivity), mul_one]
    calc _ ≤ (√dd)⁻¹ * (lam M γ * (‖z.1 - w.1‖ + h * √dd / 2)) := by
          have := (H.lip (mid h z) w.1).trans (mul_le_mul l2 n (norm_nonneg _) (by linarith))
          gcongr
      _ = _ := by field_simp
  · intro ζ
    rw [ray_eq, rapid hD h0 n0]
  · intro ζ ξ; rfl
  · intro ζ
    rw [ray_eq, mid]
    have e : (√dd)⁻¹ * (h * √dd / 2) = h / 2 := by field_simp
    simp only [smul_add, smul_smul, e]
    abel
  · intro ζ ξ
    have r := (ref_step H g0 h0.le h1 w (c₁ • ζ + c₂ • ξ)).1
    have e : (√dd)⁻¹ • (ref s γ h w (c₁ • ζ + c₂ • ξ)).2 - ((√dd)⁻¹ • w.2 + h • (√dd)⁻¹ • s w.1 - (γ * h) • (√dd)⁻¹ • w.2 +
        alp dd γ h • (c₁ • ζ + c₂ • ξ)) = (√dd)⁻¹ • ((ref s γ h w (c₁ • ζ + c₂ • ξ)).2 -
          (w.2 + h • s w.1 - (γ * h) • w.2 + √(1 - exp (-(2 * γ * h))) • (c₁ • ζ + c₂ • ξ))) := by
      rw [alp, div_eq_mul_inv]; module
    have a := scal r l4
    rw [← e] at a
    exact a
  · intro ζ ξ
    have r := (ref_step H g0 h0.le h1 w (c₁ • ζ + c₂ • ξ)).2
    have e : (√dd)⁻¹ • (ref s γ h w (c₁ • ζ + c₂ • ξ)).1 - ((√dd)⁻¹ • w.1 + (h / 2) • ((√dd)⁻¹ • w.2 + (√dd)⁻¹ • (ref s γ h w (c₁ • ζ + c₂ • ξ)).2)) =
        (√dd)⁻¹ • ((ref s γ h w (c₁ • ζ + c₂ • ξ)).1 - (w.1 + (h / 2) • (w.2 + (ref s γ h w (c₁ • ζ + c₂ • ξ)).2))) := by module
    have a := scal r l4
    rw [← e] at a
    exact a

/-- **The ray tracer with partial refreshes against the reference chain.** The noise `σ² h = 2 c₁² γ` of the score gives the friction `c₁² γ`, the
refresh `ν² D = 2 c₂² γ h` gives the friction `c₂² γ`, and `c₁² + c₂² = 1`. The reference chain has the friction `γ`. -/
theorem main (T : Tar U s M) (hD : 2 ≤ Module.finrank ℝ E) (g0 : 0 ≤ γ) (h0 : 0 < h) (h1 : h ≤ 1) (hc : 0 ≤ c₁) (hs : c₁ ^ 2 + c₂ ^ 2 = 1)
    {T₀ : ℝ} {n : ℕ} (hn : n * h ≤ T₀) {κ : ℝ≥0∞} {μ : Measure (Phase E)} [SFinite μ] (hμ : μ ≤ κ • (law U).prod (unif E)) :
    ∫⁻ q, ∫⁻ ω, ENNReal.ofReal (gap (run (rayP s h √(2 * (c₁ ^ 2 * γ) / h) (c₂ * (√(2 * γ * h) / √dd))) q.1 ω n)
        (run (refP s γ h c₁ c₂) (start q) ω n)) ∂draws ((stdGaussian E).prod (stdGaussian E)) ∂μ.prod (stdGaussian E) ≤
      κ * ENNReal.ofReal (csb (c2 (lam M γ)) M T₀ * (1 / dd + h ^ 2)) :=
  GelPrRun.main T hD (rayP_meas T.cont) (refP_meas T.fld) (refP_pres T g0 h0.le hs) (speed h0.le) (step_gap T.fld hD g0 h0 h1 hc hs)
    (by have := (lam_facts T.M0.le g0).1; unfold c2; positivity) h0 h1 hn hμ

end RTS.GelPrRay
