import RTS.Basics.Analysis.BochnerEvenFunction
import RTS.Dynamics.Flow.CollectiveFrequency
import RTS.Dynamics.GaussianEnergy.EnergyIdentity

/-!
# The collective frequency of a measure-preserving flow (paper: `thm:omega-L`)

`φ` is a measurable flow that preserves a probability measure `ρ`. The functions `f₀, f₁, f₂, f₃` are
square integrable and each is the derivative of the previous one along orbits. The autocorrelation of
`f₀` is twice differentiable with second derivative minus the autocorrelation of `f₁`. This gives the
expansion with its remainder, and with Bochner's theorem the spectral measure and its moments.
-/

open MeasureTheory ProbabilityTheory Real Filter Set
open scoped Topology ENNReal

namespace RTS.FlowFrequency

open RTS.FlowBochner

variable {Z : Type*} [MeasurableSpace Z]

/-- A measurable flow that preserves `ρ`. -/
structure Flow (φ : ℝ → Z → Z) (ρ : Measure Z) : Prop where
  zero : ∀ z, φ 0 z = z
  add : ∀ s t z, φ (s + t) z = φ t (φ s z)
  mp : ∀ t, MeasurePreserving (φ t) ρ ρ
  meas : Measurable fun p : ℝ × Z => φ p.1 p.2

/-- `f'` is the derivative of `f` along orbits, and both are square integrable. -/
structure Step (φ : ℝ → Z → Z) (ρ : Measure Z) (f f' : Z → ℝ) : Prop where
  deriv : ∀ z t, HasDerivAt (fun t => f (φ t z)) (f' (φ t z)) t
  cont : ∀ z, Continuous fun t => f' (φ t z)
  mem : MemLp f 2 ρ
  mem' : MemLp f' 2 ρ

/-- The correlation `E[g(z) f(φ_t z)]`. -/
noncomputable def cor (φ : ℝ → Z → Z) (ρ : Measure Z) (g f : Z → ℝ) (t : ℝ) : ℝ :=
  ∫ z, g z * f (φ t z) ∂ρ

variable {φ : ℝ → Z → Z} {ρ : Measure Z} [IsProbabilityMeasure ρ] {f f' g g' : Z → ℝ}

instance (a b : ℝ) : IsFiniteMeasure ((volume : Measure ℝ).restrict (uIoc a b)) := by
  unfold uIoc; infer_instance

theorem skew (hφ : Flow φ ρ) (a b : ℝ) :
    MeasurePreserving (fun p : ℝ × Z => (p.1, φ p.1 p.2)) ((volume.restrict (uIoc a b)).prod ρ)
      ((volume.restrict (uIoc a b)).prod ρ) :=
  (MeasurePreserving.id _).skew_product (g := fun t z => φ t z) hφ.meas
    (.of_forall fun t => (hφ.mp t).map_eq)

theorem integrable_orbit (hφ : Flow φ ρ) (hg : MemLp g 2 ρ) (hf : MemLp f 2 ρ) (a b : ℝ) :
    Integrable (fun p : ℝ × Z => g p.2 * f (φ p.1 p.2)) ((volume.restrict (uIoc a b)).prod ρ) :=
  MemLp.integrable_mul (p := 2) (q := 2) (hg.comp_snd _)
    ((hf.comp_snd (volume.restrict (uIoc a b))).comp_measurePreserving (skew hφ a b))

theorem integrable_orbit_one (hφ : Flow φ ρ) (hf : Integrable f ρ) (a b : ℝ) :
    Integrable (fun p : ℝ × Z => f (φ p.1 p.2)) ((volume.restrict (uIoc a b)).prod ρ) :=
  (skew hφ a b).integrable_comp_of_integrable (hf.comp_snd (volume.restrict (uIoc a b)))

theorem intervalIntegrable_cor (hφ : Flow φ ρ) (hg : MemLp g 2 ρ) (hf : MemLp f 2 ρ) (a b : ℝ) :
    IntervalIntegrable (cor φ ρ g f) volume a b :=
  intervalIntegrable_iff.mpr (integrable_orbit hφ hg hf a b).integral_prod_left

theorem integrable_pair (hφ : Flow φ ρ) (hg : MemLp g 2 ρ) (hf : MemLp f 2 ρ) (t : ℝ) :
    Integrable (fun z => g z * f (φ t z)) ρ :=
  MemLp.integrable_mul (p := 2) (q := 2) hg (hf.comp_measurePreserving (hφ.mp t))

/-- The correlation is the integral of the correlation with the orbit derivative. -/
theorem cor_ftc (hφ : Flow φ ρ) (hg : MemLp g 2 ρ) (h : Step φ ρ f f') (t : ℝ) :
    cor φ ρ g f t = cor φ ρ g f 0 + ∫ s in (0:ℝ)..t, cor φ ρ g f' s := by
  have e : ∀ z, g z * f (φ t z) - g z * f (φ 0 z) = ∫ s in (0:ℝ)..t, g z * f' (φ s z) := fun z => by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => h.deriv z s) ((h.cont z).intervalIntegrable _ _)]
    ring
  have := intervalIntegral_integral_swap (f := fun s z => g z * f' (φ s z))
    (integrable_orbit hφ hg h.mem' 0 t)
  unfold cor
  rw [this, ← integral_congr_ae (.of_forall e), integral_sub (integrable_pair hφ hg h.mem t)
    (integrable_pair hφ hg h.mem 0)]
  ring

/-- The mean of an orbit derivative is zero. -/
theorem mean_deriv (hφ : Flow φ ρ) (hd : ∀ z t, HasDerivAt (fun t => f (φ t z)) (f' (φ t z)) t)
    (hc : ∀ z, Continuous fun t => f' (φ t z)) (hf : Integrable f ρ) (hf' : Integrable f' ρ) :
    ∫ z, f' z ∂ρ = 0 := by
  have e : ∀ z, f (φ 1 z) - f (φ 0 z) = ∫ s in (0:ℝ)..1, f' (φ s z) := fun z => by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd z s)
      ((hc z).intervalIntegrable _ _)]
  have inv : ∀ (t : ℝ) {f : Z → ℝ}, Integrable f ρ → ∫ z, f (φ t z) ∂ρ = ∫ z, f z ∂ρ :=
    fun t f hf => by
      conv_rhs => rw [← (hφ.mp t).map_eq]
      rw [integral_map (hφ.mp t).aemeasurable (by rw [(hφ.mp t).map_eq]; exact hf.1)]
  have := intervalIntegral_integral_swap (f := fun s z => f' (φ s z))
    (integrable_orbit_one hφ hf' 0 1)
  have i : ∀ t, Integrable (fun z => f (φ t z)) ρ := fun t =>
    (hφ.mp t).integrable_comp_of_integrable hf
  rw [← integral_congr_ae (.of_forall e), integral_sub (i 1) (i 0)] at this
  simp_rw [fun s => inv s hf', fun s => inv s hf] at this
  simpa using this

theorem cor_shift (hφ : Flow φ ρ) (hg : MemLp g 2 ρ) (hf : MemLp f 2 ρ) (s t : ℝ) :
    ∫ z, g (φ s z) * f (φ t z) ∂ρ = cor φ ρ g f (t - s) := by
  have e : ∀ z, g (φ s z) * f (φ t z) = (fun z => g z * f (φ (t - s) z)) (φ s z) := fun z => by
    simp only [← hφ.add, add_sub_cancel]
  simp_rw [e]
  unfold cor
  conv_rhs => rw [← (hφ.mp s).map_eq]
  rw [integral_map (hφ.mp s).aemeasurable
    (by rw [(hφ.mp s).map_eq]; exact (integrable_pair hφ hg hf (t - s)).1)]

theorem cor_neg (hφ : Flow φ ρ) (hg : MemLp g 2 ρ) (hf : MemLp f 2 ρ) (t : ℝ) :
    cor φ ρ f g (-t) = cor φ ρ g f t := by
  rw [← zero_sub, ← cor_shift hφ hf hg]
  unfold cor
  simp only [hφ.zero, mul_comm]

theorem cor_zero (hφ : Flow φ ρ) (g f : Z → ℝ) : cor φ ρ g f 0 = ∫ z, g z * f z ∂ρ := by
  unfold cor; simp only [hφ.zero]

/-- The derivative may be moved to the left factor with a change of sign. -/
theorem cor_ftc_left (hφ : Flow φ ρ) (hg : Step φ ρ g g') (hf : MemLp f 2 ρ) (t : ℝ) :
    cor φ ρ g f t = cor φ ρ g f 0 - ∫ s in (0:ℝ)..t, cor φ ρ g' f s := by
  have := cor_ftc hφ hf hg (-t)
  rw [cor_neg hφ hg.mem hf] at this
  rw [this]
  have e : cor φ ρ f g 0 = cor φ ρ g f 0 := by
    rw [cor_zero hφ, cor_zero hφ]; simp only [mul_comm]
  have e2 : ∫ s in (0:ℝ)..(-t), cor φ ρ f g' s = -∫ s in (0:ℝ)..t, cor φ ρ g' f s := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := t) fun s => cor φ ρ f g' s
    rw [neg_zero] at this
    rw [intervalIntegral.integral_symm, ← this]
    simp_rw [cor_neg hφ hg.mem' hf]
  rw [e, e2]; ring

theorem abs_cor_le (hφ : Flow φ ρ) (hf : MemLp f 2 ρ) (t : ℝ) :
    |cor φ ρ f f t| ≤ ∫ z, f z ^ 2 ∂ρ := by
  have i1 := hf.integrable_sq
  have h2 := hf.comp_measurePreserving (hφ.mp t)
  have i2 : Integrable (fun z => f (φ t z) ^ 2) ρ := h2.integrable_sq
  have e : ∫ z, f (φ t z) ^ 2 ∂ρ = ∫ z, f z ^ 2 ∂ρ := by
    conv_rhs => rw [← (hφ.mp t).map_eq]
    rw [integral_map (hφ.mp t).aemeasurable (by rw [(hφ.mp t).map_eq]; exact i1.1)]
  have : ∫ z, |f z * f (φ t z)| ∂ρ ≤ ∫ z, (f z ^ 2 / 2 + f (φ t z) ^ 2 / 2) ∂ρ := by
    refine integral_mono (integrable_pair hφ hf hf t).abs ((i1.div_const 2).add (i2.div_const 2))
      fun z => ?_
    simp only [abs_mul]
    nlinarith [sq_nonneg (|f z| - |f (φ t z)|), sq_abs (f z), sq_abs (f (φ t z))]
  rw [integral_add (i1.div_const 2) (i2.div_const 2), integral_div, integral_div, e] at this
  exact (abs_integral_le_integral_abs.trans this).trans_eq (by ring)

/-- The first derivative of the autocorrelation, and its representation by the autocorrelation of the
orbit derivative. -/
theorem second (hφ : Flow φ ρ) (h : Step φ ρ f f') :
    (∀ t, cor φ ρ f f' t = -∫ s in (0:ℝ)..t, cor φ ρ f' f' s) ∧ Continuous (cor φ ρ f f') ∧
      ∀ t, HasDerivAt (cor φ ρ f f) (cor φ ρ f f' t) t := by
  have z0 : cor φ ρ f f' 0 = 0 := by
    rw [cor_zero hφ]
    have := mean_deriv (f := fun z => f z ^ 2 / 2) (f' := fun z => f z * f' z) hφ
      (fun z t => (((h.deriv z t).pow 2).div_const 2).congr_deriv (by push_cast; ring))
      (fun z => (continuous_iff_continuousAt.mpr fun t => (h.deriv z t).continuousAt).mul (h.cont z))
      (h.mem.integrable_sq.div_const 2) (MemLp.integrable_mul (p := 2) (q := 2) h.mem h.mem')
    exact this
  have a : ∀ t, cor φ ρ f f' t = -∫ s in (0:ℝ)..t, cor φ ρ f' f' s := fun t => by
    rw [cor_ftc_left hφ h h.mem' t, z0, zero_sub]
  have c : Continuous (cor φ ρ f f') := by
    rw [funext a]
    exact (intervalIntegral.continuous_primitive
      (fun a b => intervalIntegrable_cor hφ h.mem' h.mem' a b) 0).neg
  refine ⟨a, c, fun t => ?_⟩
  rw [funext (cor_ftc hφ h.mem h)]
  exact (intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _)
    (c.stronglyMeasurableAtFilter _ _) c.continuousAt).const_add _

theorem continuous_cor (hφ : Flow φ ρ) (h : Step φ ρ f f') : Continuous (cor φ ρ f f) :=
  continuous_iff_continuousAt.mpr fun t => ((second hφ h).2.2 t).continuousAt

theorem hasDerivAt_cor' (hφ : Flow φ ρ) {f'' : Z → ℝ} (h : Step φ ρ f f') (h' : Step φ ρ f' f'')
    (t : ℝ) : HasDerivAt (cor φ ρ f f') (-cor φ ρ f' f' t) t := by
  have c := continuous_cor hφ h'
  rw [funext (second hφ h).1]
  exact (intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _)
    (c.stronglyMeasurableAtFilter _ _) c.continuousAt).neg

variable {f₀ f₁ f₂ f₃ : Z → ℝ}

theorem cor_self_zero (hφ : Flow φ ρ) (f : Z → ℝ) : cor φ ρ f f 0 = ∫ z, f z ^ 2 ∂ρ := by
  rw [cor_zero hφ]; simp only [sq]

theorem even_cor (hφ : Flow φ ρ) (hf : MemLp f 2 ρ) (t : ℝ) : cor φ ρ f f (-t) = cor φ ρ f f t :=
  cor_neg hφ hf hf t

/-- `thm:omega-L`(i) for a measure-preserving flow: only three orbit derivatives are used. -/
theorem expansion (hφ : Flow φ ρ) (h0 : Step φ ρ f₀ f₁) (h1 : Step φ ρ f₁ f₂) (h2 : Step φ ρ f₂ f₃)
    (S : ℝ) :
    |cor φ ρ f₀ f₀ S - (∫ z, f₀ z ^ 2 ∂ρ - (∫ z, f₁ z ^ 2 ∂ρ) * S ^ 2 / 2 +
      (∫ z, f₂ z ^ 2 ∂ρ) * S ^ 4 / 24)| ≤ S ^ 6 * (∫ z, f₃ z ^ 2 ∂ρ) / 720 := by
  set a := ∫ z, f₀ z ^ 2 ∂ρ
  set b := ∫ z, f₁ z ^ 2 ∂ρ
  set c := ∫ z, f₂ z ^ 2 ∂ρ
  set d := ∫ z, f₃ z ^ 2 ∂ρ
  -- it suffices to treat nonnegative arcs
  suffices H : ∀ S : ℝ, 0 ≤ S → |cor φ ρ f₀ f₀ S - (a - b * S ^ 2 / 2 + c * S ^ 4 / 24)| ≤
      S ^ 6 * d / 720 by
    rcases le_total 0 S with hS | hS
    · exact H S hS
    · have := H (-S) (by linarith)
      rw [even_cor hφ h0.mem] at this
      have e2 : (-S) ^ 2 = S ^ 2 := by ring
      have e4 : (-S) ^ 4 = S ^ 4 := by ring
      have e6 : (-S) ^ 6 = S ^ 6 := by ring
      rwa [e2, e4, e6] at this
  have m2 : ∀ s, 0 ≤ s → |cor φ ρ f₂ f₃ s| ≤ d * s ^ 1 := fun s hs => by
    rw [(second hφ h2).1, abs_neg]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := s)
      (f := cor φ ρ f₃ f₃) (C := d) fun x _ => abs_cor_le hφ h2.mem' x
    rw [sub_zero, abs_of_nonneg hs] at this
    rw [pow_one]; exact this
  have k2 : ∀ s, 0 ≤ s → |cor φ ρ f₂ f₂ s - c| ≤ d / 2 * s ^ 2 := fun s hs => by
    have := EnergyIdentity.abs_le_of_deriv (g := fun s => cor φ ρ f₂ f₂ s - c)
      (g' := cor φ ρ f₂ f₃) (by simp [cor_self_zero hφ, c])
      (fun s => ((second hφ h2).2.2 s).sub_const c) m2 hs
    norm_num at this ⊢; linarith
  have m1 : ∀ s, 0 ≤ s → |cor φ ρ f₁ f₂ s + c * s| ≤ d / 6 * s ^ 3 := fun s hs => by
    have z0 : cor φ ρ f₁ f₂ 0 = 0 := by rw [(second hφ h1).1]; simp
    have := EnergyIdentity.abs_le_of_deriv (g := fun s => cor φ ρ f₁ f₂ s + c * s)
      (g' := fun s => -(cor φ ρ f₂ f₂ s - c)) (by simp [z0])
      (fun s => ((hasDerivAt_cor' hφ h1 h2 s).fun_add ((hasDerivAt_id' s).const_mul c)).congr_deriv
        (by ring)) (fun s hs => by rw [abs_neg]; exact k2 s hs) hs
    norm_num at this ⊢; linarith
  have k1 : ∀ s, 0 ≤ s → |cor φ ρ f₁ f₁ s - b + c * s ^ 2 / 2| ≤ d / 24 * s ^ 4 := fun s hs => by
    have := EnergyIdentity.abs_le_of_deriv (g := fun s => cor φ ρ f₁ f₁ s - b + c * s ^ 2 / 2)
      (g' := fun s => cor φ ρ f₁ f₂ s + c * s) (by simp [cor_self_zero hφ, b])
      (fun s => (((second hφ h1).2.2 s).sub_const b).fun_add
        ((((hasDerivAt_pow 2 s).const_mul c).div_const 2).congr_deriv (by push_cast; ring))) m1 hs
    norm_num at this ⊢; linarith
  have m0 : ∀ s, 0 ≤ s → |cor φ ρ f₀ f₁ s + b * s - c * s ^ 3 / 6| ≤ d / 120 * s ^ 5 := fun s hs => by
    have z0 : cor φ ρ f₀ f₁ 0 = 0 := by rw [(second hφ h0).1]; simp
    have := EnergyIdentity.abs_le_of_deriv
      (g := fun s => cor φ ρ f₀ f₁ s + b * s - c * s ^ 3 / 6)
      (g' := fun s => -(cor φ ρ f₁ f₁ s - b + c * s ^ 2 / 2)) (by simp [z0])
      (fun s => (((hasDerivAt_cor' hφ h0 h1 s).fun_add ((hasDerivAt_id' s).const_mul b)).fun_sub
        (((hasDerivAt_pow 3 s).const_mul c).div_const 6)).congr_deriv (by push_cast; ring))
      (fun s hs => by rw [abs_neg]; exact k1 s hs) hs
    norm_num at this ⊢; linarith
  intro S hS
  have := EnergyIdentity.abs_le_of_deriv
    (g := fun s => cor φ ρ f₀ f₀ s - (a - b * s ^ 2 / 2 + c * s ^ 4 / 24))
    (g' := fun s => cor φ ρ f₀ f₁ s + b * s - c * s ^ 3 / 6) (by simp [cor_self_zero hφ, a])
    (fun s => (((second hφ h0).2.2 s).fun_sub
      ((((hasDerivAt_const s a).fun_sub (((hasDerivAt_pow 2 s).const_mul b).div_const 2)).fun_add
        (((hasDerivAt_pow 4 s).const_mul c).div_const 24)))).congr_deriv (by push_cast; ring)) m0 hS
  norm_num at this ⊢; linarith

theorem posDef_cor (hφ : Flow φ ρ) (hf : MemLp f 2 ρ) {V : ℝ} (hV : 0 ≤ V) :
    PosDef fun t => cor φ ρ f f t / V where
  even t := by rw [even_cor hφ hf]
  nonneg N h a := by
    have m : ∀ j : ℕ, MemLp (fun z => a j * f (φ (j * h) z)) 2 ρ := fun j =>
      (hf.comp_measurePreserving (hφ.mp _)).const_mul _
    have i : ∀ j k : ℕ, Integrable (fun z => (a j * f (φ (j * h) z)) * (a k * f (φ (k * h) z))) ρ :=
      fun j k => MemLp.integrable_mul (p := 2) (q := 2) (m j) (m k)
    have e : ∀ j k : ℕ, a j * a k * (cor φ ρ f f (((j : ℤ) - k : ℤ) * h) / V) =
        (∫ z, (a j * f (φ (j * h) z)) * (a k * f (φ (k * h) z)) ∂ρ) / V := fun j k => by
      have : ∀ z, (a j * f (φ (j * h) z)) * (a k * f (φ (k * h) z)) =
          a j * a k * (f (φ (k * h) z) * f (φ (j * h) z)) := fun z => by ring
      simp_rw [this]
      rw [integral_const_mul, cor_shift hφ hf hf]
      push_cast; rw [sub_mul]; ring
    simp_rw [e, ← Finset.sum_div]
    refine div_nonneg ?_ hV
    have : ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
        ∫ z, (a j * f (φ (j * h) z)) * (a k * f (φ (k * h) z)) ∂ρ =
        ∫ z, (∑ j ∈ Finset.range N, a j * f (φ (j * h) z)) ^ 2 ∂ρ := by
      simp_rw [sq, Finset.sum_mul_sum]
      rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => i j k]
      exact Finset.sum_congr rfl fun j _ => (integral_finsetSum _ fun k _ => i j k).symm
    rw [this]
    exact integral_nonneg fun z => sq_nonneg _

/-- The second and fourth difference quotients at zero of a function with a sixth-order remainder. -/
theorem limits {C : ℝ → ℝ} {a b c : ℝ}
    (hC : ∀ t, |C t - (1 - a * t ^ 2 / 2 + b * t ^ 4 / 24)| ≤ c * t ^ 6) :
    Tendsto (fun n : ℕ => 2 * (1 - C ((n : ℝ) + 1)⁻¹) / (((n : ℝ) + 1)⁻¹) ^ 2) atTop (𝓝 a) ∧
      Tendsto (fun n : ℕ => (6 - 8 * C ((n : ℝ) + 1)⁻¹ + 2 * C (2 * ((n : ℝ) + 1)⁻¹)) /
        (((n : ℝ) + 1)⁻¹) ^ 4) atTop (𝓝 b) := by
  have u : Tendsto (fun M : ℕ => ((M : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have b1 : ∀ t : ℝ, t ≠ 0 → |2 * (1 - C t) / t ^ 2 - a| ≤ |b| / 12 * t ^ 2 + 2 * c * t ^ 4 := by
    intro t ht
    have t2 : 0 < t ^ 2 := by positivity
    have e : 2 * (1 - C t) / t ^ 2 - a = -(b / 12 * t ^ 2) -
        2 * (C t - (1 - a * t ^ 2 / 2 + b * t ^ 4 / 24)) / t ^ 2 := by field_simp; ring
    rw [e]
    refine (abs_sub _ _).trans (add_le_add (le_of_eq ?_) ?_)
    · rw [abs_neg, abs_mul, abs_div, abs_of_pos t2]; norm_num
    · rw [abs_div, abs_of_pos t2, div_le_iff₀ t2, abs_mul, abs_two]
      nlinarith [hC t]
  have b2 : ∀ t : ℝ, t ≠ 0 → |(6 - 8 * C t + 2 * C (2 * t)) / t ^ 4 - b| ≤ 136 * c * t ^ 2 := by
    intro t ht
    have t4 : 0 < t ^ 4 := by positivity
    have e : (6 - 8 * C t + 2 * C (2 * t)) / t ^ 4 - b =
        (2 * (C (2 * t) - (1 - a * (2 * t) ^ 2 / 2 + b * (2 * t) ^ 4 / 24)) -
          8 * (C t - (1 - a * t ^ 2 / 2 + b * t ^ 4 / 24))) / t ^ 4 := by field_simp; ring
    rw [e, abs_div, abs_of_pos t4, div_le_iff₀ t4]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_two, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    have h1 := hC t
    have h2 := hC (2 * t)
    have h3 : (2 * t) ^ 6 = 64 * t ^ 6 := by ring
    rw [h3] at h2
    have h4 : 136 * c * t ^ 2 * t ^ 4 = 136 * (c * t ^ 6) := by ring
    rw [h4]; linarith
  have ne : ∀ n : ℕ, ((n : ℝ) + 1)⁻¹ ≠ 0 := fun n => by positivity
  constructor
  · rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => (b1 _ (ne n))) ?_
    simpa using ((u.pow 2).const_mul (|b| / 12)).add ((u.pow 4).const_mul (2 * c))
  · rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => (b2 _ (ne n))) ?_
    simpa using (u.pow 2).const_mul (136 * c)

/-- `thm:omega-L`(ii) for a measure-preserving flow. The symmetric spectral measure exists and is
unique, and its second and fourth moments are the normalised means of `f₁²` and `f₂²`. -/
theorem spectral_measure (hφ : Flow φ ρ) (h0 : Step φ ρ f₀ f₁) (h1 : Step φ ρ f₁ f₂)
    (h2 : Step φ ρ f₂ f₃) (hV : 0 < ∫ z, f₀ z ^ 2 ∂ρ) :
    (∃! ν : Measure ℝ, IsProbabilityMeasure ν ∧ ν.map (fun ω => -ω) = ν ∧
      ∀ S, ∫ ω, cos (ω * S) ∂ν = cor φ ρ f₀ f₀ S / ∫ z, f₀ z ^ 2 ∂ρ) ∧
    ∀ ν : Measure ℝ, IsProbabilityMeasure ν →
      (∀ S, ∫ ω, cos (ω * S) ∂ν = cor φ ρ f₀ f₀ S / ∫ z, f₀ z ^ 2 ∂ρ) →
      Integrable (fun ω : ℝ => ω ^ 4) ν ∧
      ∫ ω, ω ^ 2 ∂ν = (∫ z, f₁ z ^ 2 ∂ρ) / ∫ z, f₀ z ^ 2 ∂ρ ∧
      ∫ ω, ω ^ 4 ∂ν = (∫ z, f₂ z ^ 2 ∂ρ) / ∫ z, f₀ z ^ 2 ∂ρ := by
  refine ⟨spectral (posDef_cor hφ h0.mem hV.le) (by rw [cor_self_zero hφ, div_self hV.ne'])
    ((continuous_cor hφ h0).div_const _), fun ν hν h => ?_⟩
  have lim := limits (C := fun S => cor φ ρ f₀ f₀ S / ∫ z, f₀ z ^ 2 ∂ρ)
    (a := (∫ z, f₁ z ^ 2 ∂ρ) / ∫ z, f₀ z ^ 2 ∂ρ) (b := (∫ z, f₂ z ^ 2 ∂ρ) / ∫ z, f₀ z ^ 2 ∂ρ)
    (c := (∫ z, f₃ z ^ 2 ∂ρ) / 720 / ∫ z, f₀ z ^ 2 ∂ρ) fun t => by
      have := expansion hφ h0 h1 h2 t
      have e : cor φ ρ f₀ f₀ t / (∫ z, f₀ z ^ 2 ∂ρ) -
          (1 - (∫ z, f₁ z ^ 2 ∂ρ) / (∫ z, f₀ z ^ 2 ∂ρ) * t ^ 2 / 2 +
            (∫ z, f₂ z ^ 2 ∂ρ) / (∫ z, f₀ z ^ 2 ∂ρ) * t ^ 4 / 24) =
          (cor φ ρ f₀ f₀ t - (∫ z, f₀ z ^ 2 ∂ρ - (∫ z, f₁ z ^ 2 ∂ρ) * t ^ 2 / 2 +
            (∫ z, f₂ z ^ 2 ∂ρ) * t ^ 4 / 24)) / ∫ z, f₀ z ^ 2 ∂ρ := by field_simp
      rw [e, abs_div, abs_of_pos hV, div_le_iff₀ hV]
      refine this.trans_eq ?_
      field_simp
  obtain ⟨-, m2⟩ := second_moment h lim.1
  obtain ⟨i4, m4⟩ := fourth_moment h lim.2
  exact ⟨i4, m2, m4⟩

/-- `thm:omega-L`(iii) for a measure-preserving flow. -/
theorem harmonic_bounds (hφ : Flow φ ρ) (h0 : Step φ ρ f₀ f₁) (h1 : Step φ ρ f₁ f₂)
    (h2 : Step φ ρ f₂ f₃) (hV : 0 < ∫ z, f₀ z ^ 2 ∂ρ) {Ω κ : ℝ} (hΩ : 0 < Ω)
    (e2 : Ω ^ 2 = (∫ z, f₁ z ^ 2 ∂ρ) / ∫ z, f₀ z ^ 2 ∂ρ)
    (e4 : κ = (∫ z, f₂ z ^ 2 ∂ρ) / (∫ z, f₀ z ^ 2 ∂ρ) / Ω ^ 4) :
    (∀ S, |cor φ ρ f₀ f₀ S / (∫ z, f₀ z ^ 2 ∂ρ) - cos (Ω * S)| ≤ Ω * |S| * √(κ - 1)) ∧
      1 - cor φ ρ f₀ f₀ (2 * π / Ω) / (∫ z, f₀ z ^ 2 ∂ρ) ≤ 2 * π ^ 2 * (κ - 1) := by
  obtain ⟨⟨ν, ⟨hν, -, h⟩, -⟩, H⟩ := spectral_measure hφ h0 h1 h2 hV
  obtain ⟨i4, m2, m4⟩ := H ν hν h
  obtain ⟨a, b⟩ := Frequency.frequency_bounds i4 hΩ (by rw [m2, e2])
  rw [m4, ← e4] at a b
  rw [h] at b
  refine ⟨fun S => ?_, b⟩
  have := a |S| (abs_nonneg S)
  rw [h] at this
  rcases abs_cases S with ⟨hS, -⟩ | ⟨hS, -⟩
  · rw [hS] at this ⊢; exact this
  · rw [hS] at this ⊢
    rwa [even_cor hφ h0.mem, mul_neg Ω S, cos_neg, ← mul_neg] at this

end RTS.FlowFrequency
