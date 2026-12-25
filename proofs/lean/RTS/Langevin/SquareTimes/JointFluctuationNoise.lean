import RTS.Langevin.RadialOscillator.NoisyStepNormal
import RTS.HighDim.ExactGradients.LinearProcesses

/-!
# The noise of one step along a vector (ray tracer paper, online appendix, lemma on the linear recursion, part (i))

The normal vector `ζ` of the turn enters the four fluctuations through the number `ζ·w + c (|ζ|²/√D - √D)` with a vector `w`, and the normal
vector `ξ` of the refresh enters them through a number `ξ·v`.

* `cf_first`: the characteristic function of the first number depends on `w` only through its length.
* `first_limit`: for `D → ∞` and `|w| → α` the characteristic function tends to `exp (-(α² + 2 c²)/2)`.
* `cf_second`: the characteristic function of the second number is `exp (-|v|²/2)`.
* `mean_small`: a bounded family that vanishes in probability vanishes in the mean.
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace

namespace RTS.JointFluctuationNoise

open RadiusNormal CoordProb Sampler

section one

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every vector is a nonnegative multiple of a unit vector `p`, and there is a unit vector that is orthogonal to `p`. -/
theorem exists_pair (h2 : 2 ≤ Module.finrank ℝ E) (w : E) : ∃ p q : E, ‖p‖ = 1 ∧ ‖q‖ = 1 ∧ ⟪p, q⟫ = 0 ∧ w = ‖w‖ • p := by
  let b := stdOrthonormalBasis ℝ E
  obtain ⟨e₁, e₂, h1, h2, h12⟩ : ∃ e₁ e₂ : E, ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫ = 0 :=
    ⟨b ⟨0, by omega⟩, b ⟨1, by omega⟩, b.orthonormal.1 _, b.orthonormal.1 _, b.orthonormal.2 (by simp)⟩
  obtain ⟨p, hp, hw⟩ : ∃ p : E, ‖p‖ = 1 ∧ w = ‖w‖ • p := by
    rcases eq_or_ne w 0 with rfl | hw
    · exact ⟨e₁, h1, by simp⟩
    · exact ⟨‖w‖⁻¹ • w, by simp [norm_smul, hw], by rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw), one_smul]⟩
  let u : Dir E := ⟨p, mem_sphere_zero_iff_norm.mpr hp⟩
  obtain ⟨n1, n2, -⟩ := nn_spec h1 h2 h12 w u
  exact ⟨p, nn e₁ e₂ w u, hp, n1, n2, hw⟩

variable [MeasurableSpace E] [BorelSpace E]

/-- **The noise of the turn.** The characteristic function of `ζ·w + c (|ζ|²/√D - √D)`. -/
theorem cf_first {d : ℝ} (hd : 0 < d) (hD : d ^ 2 = Module.finrank ℝ E) (h2 : 2 ≤ Module.finrank ℝ E) (w : E) (c : ℝ) :
    ∫ ζ, Complex.exp (((⟪ζ, w⟫ + c * (‖ζ‖ ^ 2 / d - d) : ℝ) : ℂ) * Complex.I) ∂stdGaussian E =
      phi ‖w‖ (c / d) * phi 0 (c / d) * phi 0 (c / d) ^ (Module.finrank ℝ E - 2) := by
  obtain ⟨p, q, hp, hq, hpq, hw⟩ := exists_pair h2 w
  rw [← noise_cf hp hq hpq hd hD ‖w‖ 0 c]
  refine integral_congr_ae (.of_forall fun ζ => ?_)
  have e : ⟪ζ, w⟫ = ‖w‖ * ⟪ζ, p⟫ := by nth_rewrite 1 [hw]; rw [inner_smul_right]
  simp only [e, zero_mul, add_zero]

/-- **The noise of the refresh.** The characteristic function of `ξ·v`. -/
theorem cf_second (v : E) :
    ∫ ξ, Complex.exp (((⟪ξ, v⟫ : ℝ) : ℂ) * Complex.I) ∂stdGaussian E = ((exp (-(‖v‖ ^ 2 / 2)) : ℝ) : ℂ) := by
  have h := charFun_stdGaussian v
  rw [charFun_apply] at h
  rw [h]; push_cast; ring_nf

end one

/-- `phi` is continuous at `(a₀, 0)`. -/
theorem phi_lim_two {a s : ℕ → ℝ} {a₀ : ℝ} (ha : Tendsto a atTop (𝓝 a₀)) (hs : Tendsto s atTop (𝓝 0)) :
    Tendsto (fun i => phi (a i) (s i)) atTop (𝓝 (phi a₀ 0)) := by
  obtain ⟨F, hF⟩ : ∃ F : ℝ × ℝ → ℝ → ℂ, F = fun q z => Complex.exp (((q.1 * z + q.2 * (z ^ 2 - 1) : ℝ) : ℂ) * Complex.I) := ⟨_, rfl⟩
  have e : ∀ x y, phi x y = ∫ z, F (x, y) z ∂gaussianReal 0 1 := fun x y => by rw [hF, phi]
  have m : ∀ q, AEStronglyMeasurable (F q) (gaussianReal 0 1) := fun q => by rw [hF]; fun_prop
  have b : ∀ q z, ‖F q z‖ ≤ 1 := fun q z => by rw [hF]; exact (Complex.norm_exp_ofReal_mul_I _).le
  have c : ∀ z, Tendsto (fun i => F (a i, s i) z) atTop (𝓝 (F (a₀, 0) z)) := fun z => by
    have c : Continuous fun q : ℝ × ℝ => F q z := by rw [hF]; fun_prop
    exact (c.tendsto (a₀, 0)).comp (ha.prodMk_nhds hs)
  simp only [e]
  exact tendsto_integral_of_dominated_convergence (fun _ => 1) (fun i => m _) (integrable_const _) (fun i => .of_forall fun z => b _ z)
    (.of_forall c)

/-- **The noise of the turn in high dimension**, for vectors with convergent lengths. -/
theorem first_limit {D : ℕ → ℕ} (hD : Tendsto D atTop atTop) {a : ℕ → ℝ} {a₀ : ℝ} (ha : Tendsto a atTop (𝓝 a₀)) (c : ℝ) :
    Tendsto (fun i => phi (a i) (c / √(D i)) * phi 0 (c / √(D i)) * phi 0 (c / √(D i)) ^ (D i - 2)) atTop
      (𝓝 ((exp (-((a₀ ^ 2 + 2 * c ^ 2) / 2)) : ℝ) : ℂ)) := by
  have s0 : Tendsto (fun i => c / √(D i : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hD))
  have l0 := noise_lim hD 0 0 c
  have l1 := phi_lim_two ha s0
  have l2 := phi_lim 0 s0
  have z : phi 0 0 = 1 := by rw [phi_zero]; simp
  rw [z] at l2
  have k := l1.mul (l0.div l2 one_ne_zero)
  have e : phi a₀ 0 * (Complex.exp ((-(0 ^ 2 + 0 ^ 2 + 2 * c ^ 2) / 2 : ℝ)) / 1) = ((exp (-((a₀ ^ 2 + 2 * c ^ 2) / 2)) : ℝ) : ℂ) := by
    rw [phi_zero, div_one, ← Complex.exp_add, Complex.ofReal_exp]
    congr 1; push_cast; ring
  rw [e] at k
  refine k.congr' ?_
  filter_upwards [l2.eventually_ne one_ne_zero] with i hi
  simp only [Pi.div_apply]
  field_simp

/-- A bounded family that vanishes in probability vanishes in the mean. -/
theorem mean_small {Ω : ℕ → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {X : ∀ i, Ω i → ℝ} (mX : ∀ i, Measurable (X i)) (hX : ∀ i ω, |X i ω| ≤ 1) (h : Small atTop P X) :
    Tendsto (fun i => ∫ ω, |X i ω| ∂P i) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun b hb => .of_forall fun i => hb.trans_le (integral_nonneg fun p => abs_nonneg _), fun b hb => ?_⟩
  have ev := (tendsto_order.mp (h (b / 4) (by positivity))).2 (ENNReal.ofReal (b / 4)) (ENNReal.ofReal_pos.mpr (by positivity))
  filter_upwards [ev] with i hi
  have mA : MeasurableSet {ω | b / 4 ≤ ‖X i ω‖} := measurableSet_le measurable_const (mX i).norm
  have ptw : ∀ ω, |X i ω| ≤ b / 4 + {ω | b / 4 ≤ ‖X i ω‖}.indicator (fun _ => (1 : ℝ)) ω := fun ω => by
    by_cases hp : b / 4 ≤ ‖X i ω‖
    · rw [Set.indicator_of_mem (by exact hp)]
      linarith [hX i ω]
    · rw [Set.indicator_of_notMem (by exact hp), add_zero]
      rw [not_le] at hp
      exact hp.le
  have I1 : Integrable (fun ω => |X i ω|) (P i) :=
    Integrable.of_bound (mX i).abs.aestronglyMeasurable 1 (.of_forall fun ω => by rw [norm_eq_abs, abs_abs]; exact hX i ω)
  have I2 : Integrable (fun ω => b / 4 + {ω | b / 4 ≤ ‖X i ω‖}.indicator (fun _ => (1 : ℝ)) ω) (P i) :=
    (integrable_const _).add ((integrable_const _).indicator mA)
  refine (integral_mono I1 I2 ptw).trans_lt ?_
  rw [integral_add (integrable_const _) ((integrable_const _).indicator mA), integral_indicator_const _ mA]
  have : (P i).real {ω | b / 4 ≤ ‖X i ω‖} ≤ b / 4 := ENNReal.toReal_le_of_le_ofReal (by positivity) hi.le
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, mul_one]
  linarith

/-- The exponential function is Lipschitz on the negative half line. -/
theorem exp_neg_lip {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : |exp (-a) - exp (-b)| ≤ |a - b| := by
  have key : ∀ {a b : ℝ}, 0 ≤ a → exp (-a) - exp (-b) ≤ |a - b| := fun {a b} ha => by
    have h1 := add_one_le_exp (a - b)
    have h2 : exp (-b) = exp (-a) * exp (a - b) := by rw [← exp_add]; ring_nf
    have h3 : exp (-a) ≤ 1 := by rw [exp_le_one_iff]; linarith
    have h4 := exp_pos (-a)
    rw [h2]
    have h5 : exp (-a) - exp (-a) * exp (a - b) ≤ exp (-a) * |a - b| := by
      have : -(a - b) ≤ |a - b| := neg_le_abs _
      nlinarith
    exact h5.trans (mul_le_of_le_one_left (abs_nonneg _) h3)
  rw [abs_le]
  constructor
  · have := key (b := a) hb
    rw [abs_sub_comm] at this; linarith
  · exact key ha

end RTS.JointFluctuationNoise
