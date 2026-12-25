import RTS.Optimality.LowerBound.BoundValue
import RTS.Accuracy.TwoSided.TwoSidedValue
import RTS.Directional.MiniBatchBias.MiniBatchTorusSpace

/-!
# The value of the information bound for every function in the class (paper: `thm:info`(i), `prop:two-sided`)

`DuoValue.value L f` is the number `𝒱(f)` of `prop:two-sided`: the supremum of `(E_π [(f - E_π f) u])² / E_π |∇u|²` over the functions `u(x)` of the
class `𝒮`. For every target of class (b) and every `f(x)` in `𝒮`, without a solution of the overdamped Poisson equation:

* `cov_le_value`: `𝒱(f)` is finite, and `Cov_π (f, u)² ≤ 𝒱(f) E_π |∇u|²`. The common bound of the quotients comes from the Poisson equation of
  kinetic Langevin dynamics, which has a solution for every `f` in `𝒮`.
* `V_value`: the value of the information bound for errors with covariance `σ₁² I` is `σ₁² 𝒱(f)`. So the supremum over the smooth functions
  with compact support is the same number.
* `value_solution`: `𝒱(f) = E_π |∇w|²` if `Δw + s · ∇w = f - E_π f`.
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology Finset
open scoped RealInnerProductSpace ENNReal NNReal

namespace RTS.InfoValue.Target

open InfoTilt InfoDirection InfoCutoff InfoMain StepExpansion
open GrowExpand (Nz)
open ExplSize (quadN)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {L : E → ℝ} {s : E → E} {u w f : E → ℝ} {a : ℝ}

/-- The covariance as an integral with the centered function. -/
theorem cov_eq (T : Target L s) (hf : Pos f) (hu : Pos u) : cov[f, u; volume.tilted fun x => -L x] =
    ∫ x, (f x - ∫ y, f y ∂volume.tilted fun x => -L x) * u x ∂volume.tilted fun x => -L x := by
  have := T.prob
  have f2 := T.mem hf
  have u2 := T.mem hu
  have i : Integrable (fun x => f x * u x) (volume.tilted fun x => -L x) := f2.integrable_mul u2
  have k : ∀ c : ℝ, ∫ x, (f x - c) * u x ∂(volume.tilted fun x => -L x) =
      ∫ x, f x * u x ∂(volume.tilted fun x => -L x) - c * ∫ x, u x ∂volume.tilted fun x => -L x := fun c => by
    simp only [sub_mul]
    rw [integral_sub i ((u2.integrable one_le_two).const_mul c), integral_const_mul]
  rw [covariance_eq_sub f2 u2, k]
  rfl

/-- The quotients have a common bound. It comes from a solution of the Poisson equation of kinetic Langevin dynamics. -/
theorem cov_bound (T : Target L s) (hf : Pos f) : ∃ K, 0 ≤ K ∧ ∀ u, Pos u →
    cov[f, u; volume.tilted fun x => -L x] ^ 2 ≤ K * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂volume.tilted fun x => -L x := by
  have := T.prob
  obtain ⟨S, hs⟩ := T.force
  obtain ⟨α, ζ, α0, inw⟩ := T.inward
  obtain ⟨φ, t, e⟩ := MinibatchInstances.poisson_space one_pos T.smooth T.grad hs α0 inw _ hf
  refine ⟨∫ z, ‖ExplGrad.gv φ z‖ ^ 2 ∂(volume.tilted fun x => -L x).prod (stdGaussian E), integral_nonneg fun _ => sq_nonneg _,
    fun u hu => ?_⟩
  rw [T.cov_eq hf hu]
  exact DuoBound.low_bound quadN T.prd T.scs (fun g hg x => by rw [Set.mem_singleton_iff.mp hg, add_zero]) t
    (fun z => by rw [e, ExplGrad.mean_fst T.prd f]) hu

/-- **The number `𝒱(f)` bounds every quotient.** It is finite for every target of class (b) and every `f` in the class. -/
theorem cov_le_value (T : Target L s) (hf : Pos f) (hu : Pos u) : cov[f, u; volume.tilted fun x => -L x] ^ 2 ≤
    DuoValue.value L f * ∫ x, ‖gradient u x‖ ^ 2 ∂volume.tilted fun x => -L x := by
  obtain ⟨K, K0, hK⟩ := T.cov_bound hf
  have G0 : 0 ≤ ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂volume.tilted fun x => -L x := integral_nonneg fun _ => sq_nonneg _
  simp only [norm_gradient]
  rcases G0.eq_or_lt with z | z
  · have := hK u hu
    rw [← z, mul_zero] at this ⊢
    exact this
  · rw [← div_le_iff₀ z]
    refine le_csSup ⟨K, ?_⟩ ⟨u, hu, by rw [T.cov_eq hf hu]⟩
    rintro q ⟨u', hu', rfl⟩
    rw [← T.cov_eq hf hu']
    exact div_le_of_le_mul₀ (integral_nonneg fun _ => sq_nonneg _) K0 (hK u' hu')

/-- **The value of the information bound for every `f` in the class** (`thm:info`(i)). For errors with covariance `σ₁² I` and a target of
class (b) it is `σ₁² 𝒱(f)`. -/
theorem V_value (T : Target L s) (hf : Pos f) {σ₁ : ℝ} (σ0 : 0 < σ₁) :
    V (fun _ => σ₁ • (1 : E →L[ℝ] E)) L f = ENNReal.ofReal (σ₁ ^ 2 * DuoValue.value L f) := by
  have := T.prob
  have inf : ∀ ψ : E → ℝ, ∫ x, info (fun _ => σ₁ • (1 : E →L[ℝ] E)) ψ x ∂(volume.tilted fun x => -L x) =
      σ₁⁻¹ ^ 2 * ∫ x, ‖gradient ψ x‖ ^ 2 ∂volume.tilted fun x => -L x := fun ψ => by
    simp only [info_iso σ0]; rw [integral_const_mul]
  have s0 : 0 < σ₁⁻¹ ^ 2 := by positivity
  have ratio : ∀ p q : ℝ, p / (σ₁⁻¹ ^ 2 * q) = σ₁ ^ 2 * (p / q) := fun p q => by field_simp
  refine le_antisymm (iSup₂_le fun ψ h => ENNReal.ofReal_le_ofReal ?_) ?_
  · have J0 := h.2.2
    rw [inf] at J0 ⊢
    rw [ratio]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ ((mul_pos_iff_of_pos_left s0).mp J0)).mpr
      (T.cov_le_value hf (pos_compact h.1 h.2.1))) (sq_nonneg _)
  · rcases eq_or_ne (V (fun _ => σ₁ • (1 : E →L[ℝ] E)) L f) ⊤ with top | top
    · rw [top]; exact le_top
    rw [← ENNReal.ofReal_toReal top]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← le_div_iff₀' (by positivity)]
    refine DuoValue.value_le (by positivity) fun u hu => ?_
    rw [← T.cov_eq hf hu]
    have G0 : 0 ≤ ∫ x, ‖gradient u x‖ ^ 2 ∂volume.tilted fun x => -L x := integral_nonneg fun _ => sq_nonneg _
    simp only [← norm_gradient]
    rcases G0.eq_or_lt with z | z
    · have := T.cov_le_value hf hu
      rw [← z, mul_zero] at this ⊢
      exact this
    · -- the quotient of `u` is a limit of quotients of functions with compact support
      obtain ⟨ψ, cψ, sψ, l1, l2⟩ := approx (Pos.smooth hu) (T.mem hu) (T.mem_gradient hu) (T.mem hf)
        (B := fun _ => ContinuousLinearMap.id ℝ E) continuous_const (K := 1) fun _ => ContinuousLinearMap.norm_id_le
      simp only [ContinuousLinearMap.id_apply] at l2
      refine (div_le_iff₀ z).mp (le_of_tendsto ((l1.pow 2).div l2 z.ne') ((l2.eventually (lt_mem_nhds z)).mono fun n h => ?_))
      rw [Pi.div_apply, le_div_iff₀' (by positivity), ← ratio, ← inf]
      exact (ENNReal.ofReal_le_iff_le_toReal top).mp (le_iSup₂_of_le (ψ n) ⟨cψ n, sψ n, by rw [inf]; positivity⟩ le_rfl)

/-- The right side of the Poisson equation lies in the class. -/
theorem pos_right (T : Target L s) (hw : Pos w) (e : ∀ x, OverStep.gen s w x = f x - a) : Pos f := by
  have ef : f = fun x => OverStep.gen s w x + a := funext fun x => by rw [e]; ring
  rw [ef]
  exact ⟨(T.gen_pos hw).1.add (SC.const (quadN (E := E)).nonneg a), fun g hg z => by
    rw [Set.mem_singleton_iff.mp hg, Prod.mk_zero_zero, add_zero]⟩

/-- **The value of a solution**: `𝒱(f) = E_π |∇w|²` if `Δw + s · ∇w = f - a`. -/
theorem value_solution (T : Target L s) (hw : Pos w) (e : ∀ x, OverStep.gen s w x = f x - a) :
    DuoValue.value L f = ∫ x, ‖gradient w x‖ ^ 2 ∂volume.tilted fun x => -L x := by
  have h := (T.V_value (T.pos_right hw e) one_pos).symm.trans (T.V_iso hw e one_pos)
  rw [one_pow, one_mul, one_mul] at h
  exact (ENNReal.ofReal_eq_ofReal_iff DuoValue.value_nonneg (integral_nonneg fun _ => sq_nonneg _)).mp h

end RTS.InfoValue.Target
