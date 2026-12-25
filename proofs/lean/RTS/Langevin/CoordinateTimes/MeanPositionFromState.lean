import RTS.Concentration.FixedStep.RotationalSymmetry
import RTS.Basics.LinearChains.ObservableLimits
import RTS.Langevin.CoordinateTimes.FixedDirectionStep

/-!
# The mean of the position from a fixed state (paper: `thm:chain-times`)

`cm k s` is the mean of `X_k = x_k/√D` from the state `s = (X, u)`. The chain commutes with isometries, and the reflection that
fixes the plane of `X` and `u` fixes the state, so `cm k s` lies in this plane (`cm_mem`). `gram` bounds a fixed coordinate of a
vector in the plane by the coordinates of `X` and `u` when `(|X|², X·u)` is close to `(R, 0)`. `cm_add` is the Markov property.
-/

open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

set_option linter.unusedSectionVars false

namespace RTS.IatSpan

open Sampler NoisyStep StepMoments Existence TextNoiseSym CoordPath IatPath IatNear

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {h σ d κ ν : ℝ}

/-- The chain commutes with isometries. -/
theorem run_rot (g : E ≃ₗᵢ[ℝ] E) (s : E × Dir E) (ω : ℕ → E × E) (k : ℕ) :
    run (Φ h σ d κ ν) (rotS g s) (fun n => Prod.map g g (ω n)) k = rotS g (run (Φ h σ d κ ν) s ω k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change step h σ d κ ν (run (Φ h σ d κ ν) (rotS g s) (fun n => Prod.map g g (ω n)) k) (g (ω k).1, g (ω k).2) = _
    rw [ih, step_rot]
    rfl

/-- **Coordinates in the plane of the state.** If `(|X|², X·u)` is close to `(R, 0)` then `X` and `u` are almost orthogonal, and
the coordinate of a vector `v` of their plane is at most a constant times `|v|` times the coordinates of `X` and `u`. -/
theorem gram {R η : ℝ} (hR : 0 < R) (h1 : η ≤ R / 4) (h2 : η ≤ 1 / 2) {s : E × Dir E} (hs : dist (obs s) (R, 0) < η) {v : E}
    (hv : v ∈ Submodule.span ℝ {s.1, (s.2 : E)}) (w : E) :
    |⟪w, v⟫| ≤ (2 + 4 / R) * ‖v‖ * (|⟪w, s.1⟫| + |⟪w, (s.2 : E)⟫|) := by
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hv
  obtain ⟨r, hr⟩ : ∃ r, r = ‖s.1‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = ⟪s.1, (s.2 : E)⟫ := ⟨_, rfl⟩
  have eo : obs s = (r, q) := by rw [hr, hq]; rfl
  rw [eo, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero] at hs
  obtain ⟨s1, s2⟩ := max_lt_iff.mp hs
  have r1 : 3 * R / 4 ≤ r := by linarith [(abs_lt.mp s1).1]
  have q1 : 4 * q ^ 2 ≤ r := by
    have := sq_abs q
    nlinarith [abs_nonneg q]
  obtain ⟨n, hn⟩ : ∃ n, n = ‖a • s.1 + b • (s.2 : E)‖ := ⟨_, rfl⟩
  have n0 : 0 ≤ n := by rw [hn]; exact norm_nonneg _
  have n2 : n ^ 2 = a ^ 2 * r + 2 * (a * b * q) + b ^ 2 := by
    rw [hn, norm_add_sq_real, norm_smul, norm_smul, norm_dir, inner_smul_left, inner_smul_right, mul_pow, mul_pow,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, hr, hq]
    simp only [conj_trivial]; ring
  have k : a ^ 2 * r + b ^ 2 ≤ 2 * n ^ 2 := by
    nlinarith [sq_nonneg (b + 2 * a * q), mul_le_mul_of_nonneg_left q1 (sq_nonneg a)]
  obtain ⟨c, hc⟩ : ∃ c, c = 4 / R := ⟨_, rfl⟩
  have c0 : 0 < c := by rw [hc]; positivity
  have cR : c * R = 4 := by rw [hc]; field_simp
  rw [← hc, ← hn]
  have a2 : a ^ 2 ≤ c * n ^ 2 := by
    have : a ^ 2 * (3 * R / 4) ≤ 2 * n ^ 2 := (mul_le_mul_of_nonneg_left r1 (sq_nonneg a)).trans (by linarith [sq_nonneg b])
    have t := mul_le_mul_of_nonneg_left this c0.le
    have : c * (a ^ 2 * (3 * R / 4)) = 3 * a ^ 2 := by
      calc _ = (c * R) * (3 / 4 * a ^ 2) := by ring
        _ = _ := by rw [cR]; ring
    nlinarith [mul_nonneg c0.le (sq_nonneg n)]
  have p1 : 0 ≤ n ^ 2 := sq_nonneg n
  have p2 : 0 ≤ c * n ^ 2 := by positivity
  have p3 : 0 ≤ c ^ 2 * n ^ 2 := by positivity
  have p4 : 0 ≤ a ^ 2 * r := mul_nonneg (sq_nonneg a) (by linarith)
  have e2 : ((2 + c) * n) ^ 2 = 4 * n ^ 2 + 4 * (c * n ^ 2) + c ^ 2 * n ^ 2 := by ring
  have cn : 0 ≤ (2 + c) * n := by positivity
  have ha : |a| ≤ (2 + c) * n := abs_le_of_sq_le_sq (by rw [e2]; linarith) cn
  have hb : |b| ≤ (2 + c) * n := abs_le_of_sq_le_sq (by rw [e2]; linarith) cn
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right ha (abs_nonneg _)) (mul_le_mul_of_nonneg_right hb (abs_nonneg _))

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The mean of the position `X_k` from the state `s`. -/
noncomputable def cm (h σ d κ ν : ℝ) (k : ℕ) (s : E × Dir E) : E := ∫ ω, (run (Φ h σ d κ ν) s ω k).1 ∂seqL (NL E)

theorem integrable_run (h0 : 0 < h) (s : E × Dir E) (k : ℕ) :
    Integrable (fun ω => (run (Φ h σ d κ ν) s ω k).1) (seqL (NL E)) :=
  .of_bound (measurable_fst.comp (measurable_from measurable_Φ s k)).aestronglyMeasurable (‖s.1‖ + k * h)
    (.of_forall fun ω => run_radius h0 s ω k)

theorem cm_norm (h0 : 0 < h) (k : ℕ) (s : E × Dir E) : ‖cm h σ d κ ν k s‖ ≤ ‖s.1‖ + k * h := by
  refine (norm_integral_le_of_norm_le_const (.of_forall fun ω => run_radius h0 s ω k)).trans ?_
  simp

theorem measurable_cm (k : ℕ) : StronglyMeasurable (cm (E := E) h σ d κ ν k) :=
  (measurable_fst.comp (measurable_run measurable_Φ k)).stronglyMeasurable.integral_prod_right'

/-- The mean from a rotated state is the rotated mean. -/
theorem cm_rot (h0 : 0 < h) (g : E ≃ₗᵢ[ℝ] E) (k : ℕ) (s : E × Dir E) :
    cm h σ d κ ν k (rotS g s) = g (cm h σ d κ ν k s) := by
  have mg : Measurable (Prod.map g g : E × E → E × E) := (noise_inv g).measurable
  have e := CoordWeak.input_law (N := NL E) mg (noise_inv g).map_eq
  have mm : Measurable fun (ω : ℕ → E × E) n => Prod.map g g (ω n) :=
    measurable_pi_iff.mpr fun n => mg.comp (measurable_pi_apply n)
  have mr : Measurable fun ω : ℕ → E × E => (run (Φ h σ d κ ν) (rotS g s) ω k).1 :=
    measurable_fst.comp (measurable_from measurable_Φ _ k)
  have c := integral_map (μ := seqL (NL E)) mm.aemeasurable (f := fun ω => (run (Φ h σ d κ ν) (rotS g s) ω k).1)
    mr.aestronglyMeasurable
  rw [e] at c
  unfold cm
  rw [c]
  simp only [run_rot]
  exact g.toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm (integrable_run h0 s k)

/-- **The mean of the position lies in the plane of the state.** -/
theorem cm_mem (h0 : 0 < h) (k : ℕ) (s : E × Dir E) : cm h σ d κ ν k s ∈ Submodule.span ℝ {s.1, (s.2 : E)} := by
  obtain ⟨K, hK⟩ : ∃ K, K = Submodule.span ℝ {s.1, (s.2 : E)} := ⟨_, rfl⟩
  have a : s.1 ∈ K := by rw [hK]; exact Submodule.subset_span (by simp)
  have b : (s.2 : E) ∈ K := by rw [hK]; exact Submodule.subset_span (by simp)
  have e : rotS K.reflection s = s :=
    Prod.ext (Submodule.reflection_mem_subspace_eq_self a) (Subtype.ext (Submodule.reflection_mem_subspace_eq_self b))
  have t := cm_rot (σ := σ) (d := d) (κ := κ) (ν := ν) h0 K.reflection k s
  rw [e] at t
  rw [← hK, ← Submodule.reflection_eq_self_iff]
  exact t.symm

/-- **Markov property** for the means. -/
theorem cm_add (h0 : 0 < h) (m k : ℕ) (s : E × Dir E) :
    cm h σ d κ ν (m + k) s = ∫ ω, cm h σ d κ ν k (run (Φ h σ d κ ν) s ω m) ∂seqL (NL E) := by
  have mF : StronglyMeasurable fun p : (E × Dir E) × (ℕ → E × E) => (run (Φ h σ d κ ν) p.1 p.2 k).1 :=
    (measurable_fst.comp (measurable_run measurable_Φ k)).stronglyMeasurable
  have e : ∀ ω, (run (Φ h σ d κ ν) s ω (m + k)).1 =
      (run (Φ h σ d κ ν) (run (Φ h σ d κ ν) s ω m) (shift m ω) k).1 := fun ω => by
    rw [run_add]; rfl
  have i := integrable_run (σ := σ) (d := d) (κ := κ) (ν := ν) h0 s (m + k)
  unfold cm
  simp only [e] at i ⊢
  exact int_split measurable_Φ s m mF i

end RTS.IatSpan
