import RTS.Adjusted.FarStarts.RandomListInvariance
import RTS.Adjusted.FarStarts.KdkFarTrajectories
import RTS.Bias.RadialTargets.DoeblinRadial
import RTS.Bias.RadialTargets.ErgodicityRadial

/-!
# A common part of a few steps for radial targets and one palindromic list (paper: `prop:kdk-ergodic`)

For a radial target in dimension `D ≥ 3` and every length `S > 0` a fixed number of steps of the unadjusted chain has a common
part on a ball, if every trajectory uses the same palindromic list of sub-moves (`minor_one`). The constants do not depend on the
list, so there is no restriction on the number of steps.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal

namespace RTS.KergRad

open Sampler Existence FlowMap FlowSteps ShadowThm ShadowDensity BiasKernel BiasMain BiasTame BiasSource BiasRun BiasDrift
  BiasEqui
  BiasShoot BiasDoeblin BiasRadial MixtWord KergFar KergRev

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [Nontrivial E] {L : E → ℝ} {m b M Γ γ : ℝ}

section equi

variable {ι : Type*} [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]

/-- The unadjusted kernel commutes with rotations. -/
theorem equi_w (h : Tame L m b M Γ γ) (hs : Rot (scr L)) (P : Measure ι) [IsProbabilityMeasure P] (T : ι → List Sub) :
    Equi (ker ((unif E).prod P) (wF L T)) := fun g x => by
  have mm := (meas_w h T).1
  have mr : Measurable (rotD g : Dir E → Dir E) := (g.continuous.comp continuous_subtype_val).measurable.subtype_mk
  have mp : MeasurePreserving (Prod.map (rotD g : Dir E → Dir E) (id : ι → ι)) ((unif E).prod P) ((unif E).prod P) :=
    (⟨mr, LargeSquare.unif_rot g⟩ : MeasurePreserving (rotD g) (unif E) (unif E)).prod (MeasurePreserving.id _)
  have mx : ∀ x : E, Measurable fun θ : Dir E × ι => wF L T (x, θ) := fun x => mm.comp measurable_prodMk_left
  rw [ker_apply mm, ker_apply mm, Measure.map_map g.continuous.measurable (mx x)]
  conv_rhs => rw [← mp.map_eq]
  rw [Measure.map_map (mx (g x)) mp.measurable]
  congr 1
  funext θ
  change g (st (fld (scr L)) (T θ.2) (x, θ.1)).1 = (st (fld (scr L)) (T θ.2) (rotS g (x, θ.1))).1
  rw [st_rot g (G := fld (scr L)) (fun y => by unfold fld; rw [hs, map_smul])]; rfl

end equi

/-- The bound for the dependence of a trajectory on its start. -/
def Lp (L : E → ℝ) (S Λ B : ℝ) : Prop := ∀ T : List Sub, darc T ≤ S → karc T ≤ S → ∀ z z' : Phase E, ‖z.1‖ ≤ B → ‖z'.1‖ ≤ B →
  ‖(st (fld (scr L)) T z).1 - (st (fld (scr L)) T z').1‖ ≤ Λ * (‖z.1 - z'.1‖ + ‖(z.2 : E) - z'.2‖)

/-- Trajectories that are close to reference trajectories `Y`. -/
theorem minor_near (h : Tame L m b M Γ γ) (hs : Rot (scr L)) (hD : 3 ≤ Module.finrank ℝ E) {S r Λ : ℝ} (S0 : 0 < S) (r0 : 0 ≤ r)
    (L1 : 1 ≤ Λ) (hL : Lp L S Λ (r + 5 * S)) : ∃ ϵ : ℝ, 0 < ϵ ∧ ∃ (n₀ : ℕ) (ε : ℝ), 1 ≤ n₀ ∧ 0 < ε ∧ ∀ (ι : Type u)
      [MeasurableSpace ι]
      [Countable ι] [MeasurableSingletonClass ι] (P : Measure ι) [IsProbabilityMeasure P] (T : ι → List Sub) (Y : E → Dir E → E),
        (∀ i, darc (T i) ≤ S ∧ karc (T i) ≤ S) → Shoot Y S Λ (r + 5 * S) →
          (∀ i x u, ‖x‖ ≤ r + 5 * S → ‖(st (fld (scr L)) (T i) (x, u)).1 - Y x u‖ ≤ ϵ) →
            ∃ ν : Measure E, ENNReal.ofReal ε ≤ ν univ ∧ ∀ x, ‖x‖ ≤ r → ν ≤ (ker ((unif E).prod P) (wF L T) ^ n₀) x := by
  obtain ⟨ϵ, ϵ0, n₀, n1, η, η0, ηt, dob⟩ := doeblin (E := E) hD S0 L1 r0 le_rfl
  refine ⟨ϵ, ϵ0, n₀, (η univ).toReal, n1, ENNReal.toReal_pos η0 ηt, fun ι _ _ _ P _ T Y hT hY hc => ⟨η,
    (ENNReal.ofReal_toReal ηt).le, ?_⟩⟩
  refine dob (Q := P) (X := fun x θ => wF L T (x, θ)) hY ⟨(meas_w h T).1, fun x u hx => ?_, univ,
    by simp, fun i _ x u u' hx => ?_⟩
    (equi_w h hs P T)
  · have : {i : ι | ϵ < ‖wF L T (x, (u, i)) - Y x u‖} = ∅ := by
      ext i; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_lt]; exact hc i x u hx
    rw [this, measure_empty]; exact zero_le
  · have := hL (T i) (hT i).1 (hT i).2 (x, u) (x, u') hx hx
    rwa [sub_self, norm_zero, zero_add] at this

/-- The field of a radial target points along the ray. -/
theorem fld_par (hs : Rot (scr L)) (c : ℝ) (u : Dir E) : ∃ k : ℝ, fld (scr L) (c • (u : E)) = k • (u : E) :=
  ⟨(cod E : ℝ)⁻¹ * ⟪(u : E), scr L (c • (u : E))⟫, by
    unfold fld
    conv_lhs => rw [hs.par c u]
    rw [smul_smul]⟩

/-- **A common part for one palindromic list.** The constants are the same for all lists, so the number of steps is not
restricted. -/
theorem minor_one (hrot : ∀ (g : E ≃ₗᵢ[ℝ] E) x, L (g x) = L x) (h : Tame L m b M Γ γ) (hD : 3 ≤ Module.finrank ℝ E) {S r : ℝ}
    (S0 : 0 < S) (r0 : 0 ≤ r) : ∃ (n₀ : ℕ) (ε : ℝ), 1 ≤ n₀ ∧ 0 < ε ∧ ∀ (ι : Type u) [MeasurableSpace ι] [Countable ι]
      [MeasurableSingletonClass ι] (P : Measure ι) [IsProbabilityMeasure P] (T : ι → List Sub) (T₁ : List Sub), (∀ i, T i = T₁) →
        Traj S T₁ → dsum T₁ = S → T₁.reverse = T₁ →
          ∃ ν : Measure E, ENNReal.ofReal ε ≤ ν univ ∧ ∀ x, ‖x‖ ≤ r → ν ≤ (ker ((unif E).prod P) (wF L T) ^ n₀) x := by
  have hs : Rot (scr L) := scr_rot (h.smooth.differentiable (by norm_num)) hrot
  obtain ⟨Λ, L1, hL⟩ := st_lip h (B := r + 5 * S) (by positivity) S0.le
  obtain ⟨ϵ, ϵ0, n₀, ε, n1, ε0, H⟩ := minor_near h hs hD S0 r0 L1 hL
  refine ⟨n₀, ε, n1, ε0, fun ι _ _ _ P _ T T₁ hT tr dT rT => ?_⟩
  obtain ⟨d1, d2, -⟩ := tr.len
  rw [dT] at d1 d2
  refine H ι P T (fun x u => (st (fld (scr L)) T₁ (x, u)).1) (fun i => by rw [hT]; exact ⟨d1.le, d2.le⟩)
    ⟨fun x x' u u' hx hx' => ?_,
    fun c u => ?_, fun x u => ?_, fun x u => ?_⟩ fun i x u _ => by rw [hT, sub_self, norm_zero]; exact ϵ0.le
  · exact hL T₁ d1.le d2.le (x, u) (x', u') hx hx'
  · rw [st_ray (fld_par hs) T₁ c u, dT]
  · rw [← d1]; exact st_move _ T₁ (x, u)
  · have := st_flip (fld (scr L)) T₁ (x, u)
    rw [rT] at this
    exact ⟨-(st (fld (scr L)) T₁ (x, u)).2, congrArg Prod.fst this⟩

end RTS.KergRad
