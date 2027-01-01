import RTS.Accuracy.TwoSided.TwoSidedValue
import RTS.Optimality.LowerBound.IndependentPointsAttain

/-!
# The largest error for sequences of methods (paper: `thm:info`)

The method with the number `n` uses about `n` data, and `n` tends to infinity.

* `worst`: `n` times the largest mean squared error over the targets `π_ε ∝ exp (-L - ε ψ)` with `|ε| ≤ c / √n`.
* `better`: for independent points with a density proportional to `|∇w|` with respect to `π` the upper limit of `worst` is at most
  `σ₁² (E_π |∇w|)²`.
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology Finset
open scoped RealInnerProductSpace ENNReal NNReal

namespace RTS.InfoLimit

open InfoOracle InfoTilt InfoDirection InfoValue InfoMain InfoDesign CostSequential

universe u v

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {L ψ f w : E → ℝ} {A : E → E →L[ℝ] E} {s : E → E} {a σ₁ : ℝ}

/-- The noisy scores of the target `π ∝ exp (-L)` itself. -/
noncomputable def base (cL : ContDiff ℝ 1 L) (cA : Continuous A) (iA : ∀ x, IsUnit (A x)) : Family E :=
  oracle cL (ψ := fun _ => 0) contDiff_const cA iA

/-- `n` times the largest mean squared error over the targets `π_ε ∝ exp (-L - ε ψ)` with `|ε| ≤ c / √n`. -/
noncomputable def worst (cL : ContDiff ℝ 1 L) (cψ : ContDiff ℝ 1 ψ) (cA : Continuous A) (iA : ∀ x, IsUnit (A x)) (f : E → ℝ) (c : ℝ) (n : ℕ)
    (M : Method.{u, v} E) : ℝ≥0∞ :=
  n * ⨆ (ε : ℝ) (_ : |ε| ≤ c / √(n : ℝ)), M.mse (oracle cL cψ cA iA) ε (∫ x, f x ∂volume.tilted fun x => -(L x + ε * ψ x))

theorem cast_mul {n : ℕ} (hn : 0 < n) (r : ℝ) : (n : ℝ≥0∞) * ENNReal.ofReal (r / n) = ENNReal.ofReal r := by
  have np : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul np.le, mul_div_cancel₀ _ np.ne']

/-! ### Independent points -/

/-- An upper bound for the upper limit of the largest error. -/
theorem limsup_worst (cL : ContDiff ℝ 1 L) (cψ : ContDiff ℝ 1 ψ) (cA : Continuous A) (iA : ∀ x, IsUnit (A x)) {c r : ℝ} (r0 : 0 ≤ r)
    {M : ℕ → Method.{u, v} E} (h : ∀ η > 0, ∃ N₀ > 0, ∀ n : ℕ, N₀ ≤ n → ∀ ε : ℝ, |ε| ≤ c / √(n : ℝ) →
      (M n).mse (oracle cL cψ cA iA) ε (∫ x, f x ∂volume.tilted fun x => -(L x + ε * ψ x)) ≤ ENNReal.ofReal ((r + η) / n)) :
    limsup (fun n : ℕ => worst cL cψ cA iA f c n (M n)) atTop ≤ ENNReal.ofReal r := by
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
  obtain ⟨N₀, n0, h⟩ := h η (NNReal.coe_pos.mpr hη)
  refine limsup_le_of_le (by isBoundedDefault) ((eventually_ge_atTop N₀).mono fun n hn => ?_)
  rw [← ENNReal.ofReal_coe_nnreal (p := η), ← ENNReal.ofReal_add r0 η.coe_nonneg, ← cast_mul (by omega : 0 < n)]
  exact mul_le_mul' le_rfl (iSup₂_le fun ε hε => h n hn ε hε)

/-- **Points that are chosen for `f` can do better.** Let `E_π |∇w| > 0`. There are methods that ask for one datum at each of `n` independent points,
whose density with respect to `π` is proportional to `|∇w|`, such that the upper limit is at most `σ₁² (E_π |∇w|)²` for every direction `ψ` and
every `c > 0`. The method with the number `n` uses `n` data. -/
theorem better (T : Target L s) (hw : Pos w) (e : ∀ x, OverStep.gen s w x = f x - a) (σ0 : 0 < σ₁)
    (D0 : 0 < ∫ x, ‖gradient w x‖ ∂volume.tilted fun x => -L x) :
    ∃ ν : Measure E, ν = ((volume.tilted fun x => -L x).withDensity fun x =>
      ENNReal.ofReal (‖gradient w x‖ / ∫ y, ‖gradient w y‖ ∂volume.tilted fun x => -L x)) ∧
      ∃ _ : IsProbabilityMeasure ν, ∃ F : E → E, ∃ mF : Measurable F, ∃ M : ℕ → Method.{u, u} E,
      (∀ n, M n = design ν (base (T.smooth.of_le (by simp)) continuous_const fun _ => isUnit_iso (E := E) σ0) mF a n) ∧
      (∀ n ω, (M n).used (base (T.smooth.of_le (by simp)) continuous_const fun _ => isUnit_iso (E := E) σ0) (fun _ => 1) 0 ω = n) ∧
      ∀ (ψ : E → ℝ) (cψ : ContDiff ℝ (⊤ : ℕ∞) ψ), HasCompactSupport ψ → ∀ c > 0,
        limsup (fun n : ℕ => worst (T.smooth.of_le (by simp)) (cψ.of_le (by simp)) continuous_const (fun _ => isUnit_iso σ0) f c n (M n)) atTop ≤
          ENNReal.ofReal (σ₁ ^ 2 * (∫ x, ‖gradient w x‖ ∂volume.tilted fun x => -L x) ^ 2) := by
  obtain ⟨ν, hν, pν, F, mF, h⟩ := InfoSharp.better T hw e σ0 D0
  refine ⟨ν, hν, pν, F, mF, _, fun n => rfl, fun n ω => ?_, fun ψ cψ sψ c hc => ?_⟩
  · refine (InfoSharp.design_used mF a n (fun _ => zero_le_one) 0 ω).trans ?_
    simp
  · exact limsup_worst _ _ _ _ (by positivity) fun η hη => h ψ cψ sψ (cψ.of_le (by simp)) c hc η hη

end RTS.InfoLimit
