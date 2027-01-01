import RTS.Bias.AveragedStep.NoisyKickOnDensities
import RTS.Bias.Shadow.RayTracerFlows

/-!
# The density of a step with averaged gradient noise (paper: `eq:onestep-G`, `thm:averaged`, `res:schemes`)

A word is a list of sub-moves `(m, r)`. A kick with entry `(kick a, r)` uses the field
`c (s(x) + σ r ζ)` with its own `ζ ~ N(0, I)`, so `r` is the ratio of the noise arc and the kick arc.

* `trf m ρ`: the density after one sub-move that starts with density `ρ` relative to `dx ⊗ Unif`.
* `dens l ρ`: the density after a word.
* `dkd h`: the word of one DKD step.
-/

open Real MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace ENNReal Nat ContDiff

namespace RTS.AvgStep

open Sampler AvgKick AvgTaylor AvgGauss AvgExpand AvgRay AvgMean AvgKickMean AvgNoise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]

local notation "nn" => (cod E : ℝ)

variable [MeasurableSpace E] [BorelSpace E]

/-! ### Densities -/

/-- Densities that are measurable, nonnegative and bounded over bounded sets of positions. -/
structure Good (ρ : Phase E → ℝ) : Prop where
  meas : Measurable ρ
  nonneg : ∀ z, 0 ≤ ρ z
  bdd : ∀ R : ℝ, ∃ B : ℝ, ∀ z : Phase E, ‖z.1‖ ≤ R → ρ z ≤ B

/-- The mean of `f (K^w u) Z_w(u)^{-(D-1)}` over `w = W + t ζ` for a function on the sphere. -/
noncomputable def mkD (t : ℝ) (W : E) (u : Dir E) (f : Dir E → ℝ) : ℝ :=
  ∫ ζ, f (KK (W + t • ζ) u) * jac (W + t • ζ) u ∂stdGaussian E

theorem mk_eq (t : ℝ) (W : E) (u : Dir E) (f : E → ℝ) : mk t W u f = mkD t W u fun U => f U := rfl

/-- The density after one sub-move with averaged noise. -/
noncomputable def trf (c σ : ℝ) (s : E → E) : Sub × ℝ → (Phase E → ℝ) → Phase E → ℝ
  | (.drift a, _), ρ, z => ρ (z.1 - a • (z.2 : E), z.2)
  | (.kick a, r), ρ, z => mkD (a * c * (σ * r)) (-(a * c) • s z.1) z.2 fun U => ρ (z.1, U)

/-- The density after a word. -/
noncomputable def dens (c σ : ℝ) (s : E → E) (l : List (Sub × ℝ)) (ρ : Phase E → ℝ) : Phase E → ℝ :=
  l.foldl (fun ρ m => trf c σ s m ρ) ρ

/-- Measurability of a function of two arguments along measurable maps. -/
theorem meas2 {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    {F : B → C → D} {f : A → B} {g : A → C} (hF : Measurable fun p : B × C => F p.1 p.2) (hf : Measurable f)
    (hg : Measurable g) : Measurable fun a => F (f a) (g a) := hF.comp (hf.prodMk hg)

theorem measurable_jac2 : Measurable fun p : E × Dir E => jac p.1 p.2 :=
  (((measurable_ZK (E := E)).log.const_mul nn).neg).exp

theorem measurable_integrand {A : Type*} [MeasurableSpace A] {F : A → Dir E → ℝ}
    (hF : Measurable fun p : A × Dir E => F p.1 p.2) {w : A → E} (hw : Measurable w) {u : A → Dir E}
    (hu : Measurable u) : Measurable fun a => F a (KK (w a) (u a)) * jac (w a) (u a) :=
  (meas2 hF measurable_id (meas2 (F := KK) measurable_KK hw hu)).mul (meas2 (F := jac) measurable_jac2 hw hu)

theorem measurable_section (t : ℝ) (W : E) (u : Dir E) {f : Dir E → ℝ} (hf : Measurable f) :
    Measurable fun ζ : E => f (KK (W + t • ζ) u) * jac (W + t • ζ) u :=
  measurable_integrand (F := fun _ : E => f) (hf.comp measurable_snd) (by fun_prop) measurable_const

theorem measurable_mkD {A : Type*} [MeasurableSpace A] {F : A → Dir E → ℝ}
    (hF : Measurable fun p : A × Dir E => F p.1 p.2) (t : ℝ) {W : A → E} (hW : Measurable W) {u : A → Dir E}
    (hu : Measurable u) : Measurable fun a => mkD t (W a) (u a) (F a) := by
  have h1 : Measurable fun p : (A × E) × Dir E => F p.1.1 p.2 :=
    meas2 (F := F) hF (measurable_fst.comp measurable_fst) measurable_snd
  have h2 : Measurable fun p : A × E => W p.1 + t • p.2 := by fun_prop
  have h3 := measurable_integrand (F := fun p : A × E => F p.1) h1 h2 (hu.comp measurable_fst)
  exact h3.stronglyMeasurable.integral_prod_right'.measurable

theorem bound_mkD (t : ℝ) (W : E) (u : Dir E) {f : Dir E → ℝ} {B : ℝ} (hB : ∀ v, |f v| ≤ B) (ζ : E) :
    ‖f (KK (W + t • ζ) u) * jac (W + t • ζ) u‖ ≤ B * exp (nn * ‖W‖) * exp (nn * |t| * ‖ζ‖) := by
  have B0 : 0 ≤ B := (abs_nonneg _).trans (hB u)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (jac_pos _ _), mul_assoc]
  exact mul_le_mul (hB _) (jac_noise_le t W u ζ) (jac_pos _ _).le B0

theorem integrable_mkD (t : ℝ) (W : E) (u : Dir E) {f : Dir E → ℝ} (hf : Measurable f) {B : ℝ}
    (hB : ∀ v, |f v| ≤ B) :
    Integrable (fun ζ : E => f (KK (W + t • ζ) u) * jac (W + t • ζ) u) (stdGaussian E) :=
  ((integrable_exp_norm (E := E) (nn * |t|)).const_mul (B * exp (nn * ‖W‖))).mono'
    (measurable_section t W u hf).aestronglyMeasurable (.of_forall (bound_mkD t W u hB))

variable (E) in
/-- The exponential moment that bounds the mean. -/
noncomputable def em (T : ℝ) : ℝ := ∫ ζ : E, exp (nn * T * ‖ζ‖) ∂stdGaussian E

theorem em_nonneg (T : ℝ) : 0 ≤ em E T := integral_nonneg fun ζ => (exp_pos _).le

theorem mkD_le {t T : ℝ} (ht : |t| ≤ T) {W : E} {R : ℝ} (hW : ‖W‖ ≤ R) (u : Dir E) {f : Dir E → ℝ} {B : ℝ}
    (hB : ∀ v, |f v| ≤ B) : |mkD t W u f| ≤ B * exp (nn * R) * em E T := by
  have B0 : 0 ≤ B := (abs_nonneg _).trans (hB u)
  have h := norm_integral_le_of_norm_le (f := fun ζ : E => f (KK (W + t • ζ) u) * jac (W + t • ζ) u)
    ((integrable_exp_norm (E := E) (nn * T)).const_mul (B * exp (nn * R))) (.of_forall fun ζ => by
      refine (bound_mkD t W u hB ζ).trans ?_
      gcongr)
  rwa [integral_const_mul] at h

theorem bdd_field {s : E → E} (hs : Continuous s) (R : ℝ) : ∃ B, 0 ≤ B ∧ ∀ x, ‖x‖ ≤ R → ‖s x‖ ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn hs.continuousOn
  exact ⟨|B|, abs_nonneg _, fun x hx => (hB x (by simpa using hx)).trans (le_abs_self B)⟩

theorem trf_drift (c σ : ℝ) (s : E → E) (a r : ℝ) (ρ : Phase E → ℝ) (z : Phase E) :
    trf c σ s (.drift a, r) ρ z = ρ (z.1 - a • (z.2 : E), z.2) := rfl

theorem trf_kick (c σ : ℝ) (s : E → E) (a r : ℝ) (ρ : Phase E → ℝ) (z : Phase E) :
    trf c σ s (.kick a, r) ρ z = mkD (a * c * (σ * r)) (-(a * c) • s z.1) z.2 fun U => ρ (z.1, U) := rfl

theorem mkD_nonneg (t : ℝ) (W : E) (u : Dir E) {f : Dir E → ℝ} (hf : ∀ v, 0 ≤ f v) : 0 ≤ mkD t W u f :=
  integral_nonneg fun ζ => mul_nonneg (hf _) (jac_pos _ _).le

theorem measurable_trf (c σ : ℝ) {s : E → E} (hs : Measurable s) (m : Sub × ℝ) {ρ : Phase E → ℝ}
    (h : Measurable ρ) : Measurable (trf c σ s m ρ) := by
  have h0 : Measurable fun p : E × Dir E => ρ (p.1, p.2) := h
  obtain ⟨⟨a⟩ | ⟨a⟩, r⟩ := m
  · have h1 : Measurable fun z : Phase E => z.1 - a • (z.2 : E) :=
      measurable_fst.sub ((measurable_subtype_coe.comp measurable_snd).const_smul a)
    have h2 := meas2 (F := fun (x : E) (u : Dir E) => ρ (x, u)) h0 h1 measurable_snd
    exact h2
  · have h1 : Measurable fun p : Phase E × Dir E => ρ (p.1.1, p.2) :=
      meas2 (F := fun (x : E) (u : Dir E) => ρ (x, u)) h0 (measurable_fst.comp measurable_fst) measurable_snd
    have h2 : Measurable fun z : Phase E => -(a * c) • s z.1 := (hs.comp measurable_fst).const_smul _
    have h3 := measurable_mkD (F := fun (z : Phase E) U => ρ (z.1, U)) h1 (a * c * (σ * r)) h2 measurable_snd
    exact h3

theorem good_trf (c σ : ℝ) {s : E → E} (hs : Continuous s) (m : Sub × ℝ) {ρ : Phase E → ℝ} (h : Good ρ) :
    Good (trf c σ s m ρ) := by
  refine ⟨measurable_trf c σ hs.measurable m h.meas, ?_, ?_⟩
  · obtain ⟨⟨a⟩ | ⟨a⟩, r⟩ := m
    · intro z; rw [trf_drift]; exact h.nonneg _
    · intro z; rw [trf_kick]; exact mkD_nonneg _ _ _ fun v => h.nonneg _
  · obtain ⟨⟨a⟩ | ⟨a⟩, r⟩ := m
    · intro R
      obtain ⟨B, hB⟩ := h.bdd (R + |a|)
      refine ⟨B, fun z hz => ?_⟩
      rw [trf_drift]
      refine hB _ ((norm_sub_le _ _).trans ?_)
      rw [norm_smul, norm_dir, mul_one, Real.norm_eq_abs]
      linarith
    · intro R
      obtain ⟨B, hB⟩ := h.bdd R
      obtain ⟨S, S0, hS⟩ := bdd_field hs R
      refine ⟨B * exp (nn * (|a * c| * S)) * em E |a * c * (σ * r)|, fun z hz => ?_⟩
      rw [trf_kick]
      refine (le_abs_self _).trans (mkD_le le_rfl ?_ z.2 fun v => ?_)
      · rw [norm_smul, norm_neg, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hS _ hz) (abs_nonneg _)
      · rw [abs_of_nonneg (h.nonneg _)]
        exact hB _ hz

/-! ### One DKD step -/

/-- The word of one DKD step. -/
noncomputable def dkd (h : ℝ) : List (Sub × ℝ) := (DKD h).map fun m => (m, 1)

end RTS.AvgStep
