import RTS.LargeData.ReferencePath.FourthMomentStep

/-!
# Fourth moments along a run (paper: `thm:large-data`)

The main theorem `moments`: over `k ≤ T / e ^ 2` steps the fourth moments of the position of the reference chain in units of `e`, of its velocity, and of the velocity of
the chain stay bounded. The bound depends on the constants `C`, `α`, `T`, on the fourth moments of the start and on the dimension, and not on `e` or on the data.

`drift` is the proof for one step: the sum of the fourth power of the corrected position and of `Λ e ^ 2 ‖v‖ ^ 4` grows by a factor `1 + c e ^ 2`. The damping of the velocity
absorbs the term `e ^ 2 ‖v‖ ^ 4` of the position if `Λ` is large. The modules `BigIter`, `BigCorr` and `BigMomStep` contain the recursion, the corrected position and the
moments after one step.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal

namespace RTS.BigMom

open BigDefs BigCorr BigMomStep GrowRuns
open ChainStep (mid)

universe u

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section step

variable {B : Type*} [Fintype B] {p : B → ℝ} {H : E →L[ℝ] E} {s : E → E} {n : B → E → E} {K : B → E → E →L[ℝ] E} {m q₀ : E} {h c σ e C α κ : ℝ}

/-- The position and the corrected position have comparable fourth powers. -/
theorem compare (D : Cmp p H s n K m q₀ h c σ e C α) (hκ : κ = 2 * C ^ 2 / α) (z : E × E) :
    (‖mid h z - m‖ / e) ^ 4 ≤ 8 * ‖P0 p K m q₀ h c e z‖ ^ 4 + 8 * κ ^ 4 * (e ^ 4 * ‖z.2‖ ^ 4) ∧
      ‖P0 p K m q₀ h c e z‖ ^ 4 ≤ 8 * (‖mid h z - m‖ / e) ^ 4 + 8 * κ ^ 4 * (e ^ 4 * ‖z.2‖ ^ 4) := by
  have e0 := D.e0
  have a0 := D.α0
  have C1 := D.C1
  have k0 : ‖gs h c e • Psi p K c q₀ z.2‖ ≤ κ * e * ‖z.2‖ := (corr_le D q₀ z.2).trans (by
    have : C / α ≤ κ := by rw [hκ]; exact div_le_div_of_nonneg_right (by nlinarith) a0.le
    gcongr)
  have k1 : ‖e⁻¹ • (mid h z - m)‖ = ‖mid h z - m‖ / e := by rw [norm_smul, norm_inv, norm_eq_abs, abs_of_pos e0]; ring
  have k2 : e⁻¹ • (mid h z - m) = P0 p K m q₀ h c e z - gs h c e • Psi p K c q₀ z.2 := by rw [P0]; abel
  have x0 : 0 ≤ ‖mid h z - m‖ / e := by positivity
  have r : (κ * e * ‖z.2‖) ^ 4 = κ ^ 4 * (e ^ 4 * ‖z.2‖ ^ 4) := by ring
  constructor
  · have j : ‖mid h z - m‖ / e ≤ ‖P0 p K m q₀ h c e z‖ + κ * e * ‖z.2‖ := by
      rw [← k1, k2]; exact (norm_sub_le _ _).trans (by linarith)
    have := (pow_le_pow_left₀ x0 j 4).trans (quart8 _ _)
    linarith
  · have j : ‖P0 p K m q₀ h c e z‖ ≤ ‖mid h z - m‖ / e + κ * e * ‖z.2‖ := by
      rw [← k1, P0]; exact (norm_add_le _ _).trans (by linarith)
    have := (pow_le_pow_left₀ (norm_nonneg _) j 4).trans (quart8 _ _)
    linarith

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace B] [MeasurableSingletonClass B] {ν : Measure B} [IsProbabilityMeasure ν] {c₂ : ℝ}

/-- The velocities of both chains, with one constant. -/
theorem vels (D : Cmp p H s n K m q₀ h c σ e C α) (hν : ∀ b, ν.real {b} = p b)
    (h₂ : c₂ = 8 * (1 + 6 / α) ^ 3 * (16 * C ^ 4 + Module.finrank ℝ E * (Module.finrank ℝ E + 2))) (z : E × E) :
    ∫⁻ w, ENNReal.ofReal (‖(F0 H n K m q₀ h c σ z w).2‖ ^ 4) ∂ν.prod (stdGaussian E) ≤
        ENNReal.ofReal ((1 - α / 4) * ‖z.2‖ ^ 4 + c₂ * (1 + e ^ 4 * (‖mid h z - m‖ / e) ^ 4)) ∧
      ∫⁻ w, ENNReal.ofReal (‖(F1 s n K h c σ z w).2‖ ^ 4) ∂ν.prod (stdGaussian E) ≤ ENNReal.ofReal ((1 - α / 4) * ‖z.2‖ ^ 4 + c₂ * 1) := by
  have e0 := D.e0
  have a0 := D.α0
  have N0 : (0 : ℝ) ≤ Module.finrank ℝ E * (Module.finrank ℝ E + 2) := by positivity
  obtain ⟨L, hL⟩ : ∃ L, L = 8 * (1 + 6 / α) ^ 3 := ⟨_, rfl⟩
  have L0 : 0 ≤ L := by rw [hL]; positivity
  constructor
  · refine (vel0 D hν z).trans (ENNReal.ofReal_le_ofReal ?_)
    have k1 : e ^ 4 * (‖mid h z - m‖ / e) ^ 4 = ‖mid h z - m‖ ^ 4 := by field_simp
    have k2 : (C * (‖mid h z - m‖ + 1)) ^ 4 ≤ 8 * C ^ 4 * (1 + ‖mid h z - m‖ ^ 4) := by
      rw [mul_pow]
      have := mul_le_mul_of_nonneg_left (quart8 ‖mid h z - m‖ 1) (show 0 ≤ C ^ 4 by positivity)
      linarith
    rw [k1, h₂, ← hL]
    have k3 : 0 ≤ ‖mid h z - m‖ ^ 4 := by positivity
    have k4 : (C * (‖mid h z - m‖ + 1)) ^ 4 + Module.finrank ℝ E * (Module.finrank ℝ E + 2) ≤
        (16 * C ^ 4 + Module.finrank ℝ E * (Module.finrank ℝ E + 2)) * (1 + ‖mid h z - m‖ ^ 4) := by
      nlinarith [mul_nonneg N0 k3, mul_nonneg (show 0 ≤ C ^ 4 by positivity) k3, show 0 ≤ C ^ 4 by positivity]
    have := mul_le_mul_of_nonneg_left k4 L0
    linarith
  · refine (vel1 D hν z).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    rw [h₂]; ring

/-- **One step of the reference chain.** The fourth power of the corrected position, plus `Λ e ^ 2` times that of the velocity, grows by a factor `1 + c₃ e ^ 2` and by
`c₃ e ^ 2`. -/
theorem drift (D : Cmp p H s n K m q₀ h c σ e C α) (hν : ∀ b, ν.real {b} = p b) (hκ : κ = 2 * C ^ 2 / α)
    (h₂ : c₂ = 8 * (1 + 6 / α) ^ 3 * (16 * C ^ 4 + Module.finrank ℝ E * (Module.finrank ℝ E + 2))) {c₁ Λ c₃ : ℝ}
    (h₁ : c₁ = 1600 * κ ^ 4) (hΛ : Λ = 4 * c₁ * (1 + 8 * κ ^ 4) / α)
    (h₃ : c₃ = 9 * c₁ + 8 * Λ * c₂ + 8 * κ ^ 4 * c₂ + c₁ * (1 + Module.finrank ℝ E * (Module.finrank ℝ E + 2)) + Λ * c₂) (z : E × E) :
    ∫⁻ w, ENNReal.ofReal (‖P0 p K m q₀ h c e (F0 H n K m q₀ h c σ z w)‖ ^ 4 + Λ * e ^ 2 * ‖(F0 H n K m q₀ h c σ z w).2‖ ^ 4) ∂ν.prod (stdGaussian E) ≤
      ENNReal.ofReal ((1 + c₃ * e ^ 2) * (‖P0 p K m q₀ h c e z‖ ^ 4 + Λ * e ^ 2 * ‖z.2‖ ^ 4) + c₃ * e ^ 2 * 1) := by
  have e0 := D.e0
  have e1 := D.e1
  have a0 := D.α0
  have a1 := D.α1
  have C1 := D.C1
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = Module.finrank ℝ E * (Module.finrank ℝ E + 2) := ⟨_, rfl⟩
  have N0 : 0 ≤ N := by rw [hN]; positivity
  have κ0 : 0 ≤ κ := by rw [hκ]; positivity
  have c10 : 0 ≤ c₁ := by rw [h₁]; positivity
  have c20 : 0 ≤ c₂ := by rw [h₂, ← hN]; positivity
  have Λ0 : 0 ≤ Λ := by rw [hΛ]; positivity
  have pp := pos D hν z hκ
  have vv := (vels D hν h₂ z).1
  obtain ⟨cp, -⟩ := compare D hκ z
  rw [← h₁, ← hN] at pp
  obtain ⟨P, hP⟩ : ∃ P, P = ‖P0 p K m q₀ h c e z‖ ^ 4 := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = ‖z.2‖ ^ 4 := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = (‖mid h z - m‖ / e) ^ 4 := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = e ^ 2 := ⟨_, rfl⟩
  rw [← hP, ← hV, ← hA, ← hg] at pp
  rw [← hV, ← hA, show e ^ 4 = g ^ 2 by rw [hg]; ring] at vv
  rw [← hP, ← hV, ← hA, show e ^ 4 = g ^ 2 by rw [hg]; ring] at cp
  rw [← hP, ← hV, ← hg]
  have P0' : 0 ≤ P := by rw [hP]; positivity
  have V0 : 0 ≤ V := by rw [hV]; positivity
  have A0 : 0 ≤ A := by rw [hA]; positivity
  have g0 : 0 ≤ g := by rw [hg]; positivity
  have g1 : g ≤ 1 := by rw [hg]; exact pow_le_one₀ e0.le e1
  have mV : Measurable fun w : B × E => ENNReal.ofReal (‖(F0 H n K m q₀ h c σ z w).2‖ ^ 4) :=
    ((F0_meas (m := m) (h := h) (c := c) (σ := σ) (H := H) (n := n) (K := K) (q₀ := q₀)).comp measurable_prodMk_left).snd.norm.pow_const 4 |>.ennreal_ofReal
  have sum : ∀ w : B × E, ENNReal.ofReal (‖P0 p K m q₀ h c e (F0 H n K m q₀ h c σ z w)‖ ^ 4 + Λ * g * ‖(F0 H n K m q₀ h c σ z w).2‖ ^ 4) =
      ENNReal.ofReal (‖P0 p K m q₀ h c e (F0 H n K m q₀ h c σ z w)‖ ^ 4) + ENNReal.ofReal (Λ * g) * ENNReal.ofReal (‖(F0 H n K m q₀ h c σ z w).2‖ ^ 4) := fun w => by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  simp only [sum]
  rw [lintegral_add_right _ (mV.const_mul _), lintegral_const_mul _ mV]
  have v1 : 0 ≤ (1 - α / 4) * V + c₂ * (1 + g ^ 2 * A) := add_nonneg (mul_nonneg (by linarith) V0) (by positivity)
  refine (add_le_add pp (mul_le_mul_right vv _)).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (mul_nonneg (by positivity) v1)]
  refine ENNReal.ofReal_le_ofReal ?_
  -- the damping absorbs the velocity in the bound of the position
  have ab : Λ * (α / 4) = c₁ * (1 + 8 * κ ^ 4) := by rw [hΛ]; field_simp
  have g2 : g ^ 2 ≤ g := by nlinarith
  have g2' : g ^ 2 ≤ 1 := g2.trans g1
  have k4 : 0 ≤ κ ^ 4 := by positivity
  have A1 : A ≤ 8 * P + 8 * κ ^ 4 * V := cp.trans (by have := mul_le_mul_of_nonneg_right g2' V0; have := mul_le_mul_of_nonneg_left this k4; linarith)
  have A2 : g ^ 2 * A ≤ 8 * P + 8 * κ ^ 4 * (g * V) := by
    have j1 : g ^ 2 * A ≤ g ^ 2 * (8 * P) + g ^ 2 * (8 * κ ^ 4 * V) := by have := mul_le_mul_of_nonneg_left A1 (sq_nonneg g); linarith
    have j2 : g ^ 2 * (8 * P) ≤ 1 * (8 * P) := by gcongr
    have j3 : g ^ 2 * (8 * κ ^ 4 * V) ≤ g * (8 * κ ^ 4 * V) := by gcongr
    linarith
  have t1 : c₁ * g * (1 + V + A + N) ≤ c₁ * g * (1 + V + (8 * P + 8 * κ ^ 4 * V) + N) := by gcongr
  have t2 : Λ * g * (c₂ * (1 + g ^ 2 * A)) ≤ Λ * g * (c₂ * (1 + (8 * P + 8 * κ ^ 4 * (g * V)))) := by gcongr
  have t3 : Λ * g * ((1 - α / 4) * V) = Λ * g * V - c₁ * (1 + 8 * κ ^ 4) * g * V := by rw [← ab]; ring
  have t4 : c₁ * g * (1 + V + (8 * P + 8 * κ ^ 4 * V) + N) = 8 * c₁ * g * P + c₁ * (1 + N) * g + c₁ * (1 + 8 * κ ^ 4) * g * V := by ring
  have t5 : (1 + c₃ * g) * (P + Λ * g * V) + c₃ * g * 1 = P + Λ * g * V + c₃ * g * P + c₃ * g * (Λ * g * V) + c₃ * g := by ring
  have r1 : (9 * c₁ + 8 * Λ * c₂) * (g * P) ≤ c₃ * (g * P) := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have : 0 ≤ 8 * κ ^ 4 * c₂ + c₁ * (1 + N) + Λ * c₂ := by positivity
    rw [h₃, ← hN]; linarith
  have r2 : 8 * κ ^ 4 * c₂ * (g * (Λ * g * V)) ≤ c₃ * (g * (Λ * g * V)) := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have : 0 ≤ 9 * c₁ + 8 * Λ * c₂ + c₁ * (1 + N) + Λ * c₂ := by positivity
    rw [h₃, ← hN]; linarith
  have r3 : (c₁ * (1 + N) + Λ * c₂) * g ≤ c₃ * g := by
    refine mul_le_mul_of_nonneg_right ?_ g0
    have : 0 ≤ 9 * c₁ + 8 * Λ * c₂ + 8 * κ ^ 4 * c₂ := by positivity
    rw [h₃, ← hN]; linarith
  rw [t5]
  have e1' : Λ * g * ((1 - α / 4) * V + c₂ * (1 + g ^ 2 * A)) = Λ * g * ((1 - α / 4) * V) + Λ * g * (c₂ * (1 + g ^ 2 * A)) := by ring
  rw [e1', t3]
  linarith

end step

variable [MeasurableSpace E] [BorelSpace E]

/-- **The fourth moments along a run stay bounded over `T / e ^ 2` steps**: the position of the reference chain in units of `e`, its velocity, and the velocity of the chain.
The bound `M` depends on the constants of the comparison, on the fourth moments of the start and on the dimension. It does not depend on `e`, on the step or on the scores. -/
theorem moments {C α T C₀ : ℝ} (α0 : 0 < α) : ∃ M, 0 ≤ M ∧ ∀ {B : Type u} [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    {p : B → ℝ} {H : E →L[ℝ] E} {s : E → E} {n : B → E → E} {K : B → E → E →L[ℝ] E} {m q₀ : E} {h c σ e : ℝ}, Cmp p H s n K m q₀ h c σ e C α →
    ∀ (ν : Measure B) [IsProbabilityMeasure ν], (∀ b, ν.real {b} = p b) → ∀ (μ : Measure (E × E)) [IsProbabilityMeasure μ],
    ∫⁻ z, ENNReal.ofReal ((‖mid h z - m‖ / e) ^ 4 + ‖z.2‖ ^ 4) ∂μ ≤ ENNReal.ofReal C₀ → ∀ k : ℕ, k * e ^ 2 ≤ T →
    ∫⁻ o, ENNReal.ofReal ((‖mid h (run (F0 H n K m q₀ h c σ) o.1 o.2 k) - m‖ / e) ^ 4 + ‖(run (F0 H n K m q₀ h c σ) o.1 o.2 k).2‖ ^ 4 +
      ‖(run (F1 s n K h c σ) o.1 o.2 k).2‖ ^ 4) ∂paths μ ν ≤ ENNReal.ofReal M := by
  -- the constants
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = 2 * C ^ 2 / α := ⟨_, rfl⟩
  obtain ⟨c₂, h₂⟩ : ∃ c₂ : ℝ, c₂ = 8 * (1 + 6 / α) ^ 3 * (16 * C ^ 4 + Module.finrank ℝ E * (Module.finrank ℝ E + 2)) := ⟨_, rfl⟩
  obtain ⟨c₁, h₁⟩ : ∃ c₁, c₁ = 1600 * κ ^ 4 := ⟨_, rfl⟩
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = 4 * c₁ * (1 + 8 * κ ^ 4) / α := ⟨_, rfl⟩
  obtain ⟨c₃, h₃⟩ : ∃ c₃ : ℝ, c₃ = 9 * c₁ + 8 * Λ * c₂ + 8 * κ ^ 4 * c₂ + c₁ * (1 + Module.finrank ℝ E * (Module.finrank ℝ E + 2)) + Λ * c₂ := ⟨_, rfl⟩
  have κ0 : 0 ≤ κ := by rw [hκ]; positivity
  have c10 : 0 ≤ c₁ := by rw [h₁]; positivity
  have c20 : 0 ≤ c₂ := by rw [h₂]; positivity
  have Λ0 : 0 ≤ Λ := by rw [hΛ]; positivity
  have c30 : 0 ≤ c₃ := by rw [h₃]; positivity
  obtain ⟨S, hS⟩ : ∃ S, S = max C₀ 0 := ⟨_, rfl⟩
  have S0 : 0 ≤ S := by rw [hS]; exact le_max_right _ _
  obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = exp (c₃ * |T|) * ((8 + 8 * κ ^ 4 + Λ) * S + c₃ * |T|) := ⟨_, rfl⟩
  have M10 : 0 ≤ M₁ := by rw [hM₁]; positivity
  obtain ⟨M₂, hM₂⟩ : ∃ M₂, M₂ = 1 + (8 + 8 * κ ^ 4) * M₁ := ⟨_, rfl⟩
  have M20 : 0 ≤ M₂ := by rw [hM₂]; positivity
  refine ⟨(8 + 8 * κ ^ 4) * M₁ + (S + c₂ * M₂ / (α / 4)) + (S + c₂ * 1 / (α / 4)), by positivity, ?_⟩
  intro B _ _ _ p H s n K m q₀ h c σ e D ν _ hν μ _ start k hk
  have e0 := D.e0
  have e1 := D.e1
  have a1 := D.α1
  have C1 := D.C1
  have κ1 : 1 ≤ κ := by rw [hκ, le_div_iff₀ α0]; nlinarith
  have Λ1 : 1 ≤ Λ := by
    have : 1 ≤ κ ^ 4 := one_le_pow₀ κ1
    rw [hΛ, le_div_iff₀ α0, h₁]; nlinarith
  have T0 : 0 ≤ T := le_trans (by positivity) hk
  rw [abs_of_nonneg T0] at hM₁
  have start' : ∫⁻ z, ENNReal.ofReal ((‖mid h z - m‖ / e) ^ 4 + ‖z.2‖ ^ 4) ∂μ ≤ ENNReal.ofReal S :=
    start.trans (ENNReal.ofReal_le_ofReal (by rw [hS]; exact le_max_left _ _))
  have m0 : Measurable fun q : (E × E) × (B × E) => F0 H n K m q₀ h c σ q.1 q.2 := F0_meas
  have m1 := F1_meas D
  have mr0 : ∀ j, Measurable fun o : (E × E) × (ℕ → B × E) => run (F0 H n K m q₀ h c σ) o.1 o.2 j := fun j => BigIter.run_meas2 m0 measurable_id j
  have mr1 : ∀ j, Measurable fun o : (E × E) × (ℕ → B × E) => run (F1 s n K h c σ) o.1 o.2 j := fun j => BigIter.run_meas2 m1 measurable_id j
  have mP : Measurable (P0 p K m q₀ h c e) := P0_cont.measurable
  have mA : Measurable fun z : E × E => (‖mid h z - m‖ / e) ^ 4 := (((mid_cont.sub continuous_const).norm.div_const e).pow 4).measurable
  have mV : Measurable fun z : E × E => ‖z.2‖ ^ 4 := (continuous_snd.norm.pow 4).measurable
  have e4 : e ^ 4 ≤ 1 := pow_le_one₀ e0.le e1
  have mS : Measurable fun z : E × E => ENNReal.ofReal ((‖mid h z - m‖ / e) ^ 4 + ‖z.2‖ ^ 4) := (mA.add mV).ennreal_ofReal
  have mΦ : ∀ j, Measurable fun o : (E × E) × (ℕ → B × E) => ENNReal.ofReal (‖P0 p K m q₀ h c e (run (F0 H n K m q₀ h c σ) o.1 o.2 j)‖ ^ 4 +
      Λ * e ^ 2 * ‖(run (F0 H n K m q₀ h c σ) o.1 o.2 j).2‖ ^ 4) := fun j =>
    (((mP.comp (mr0 j)).norm.pow_const 4).add ((mV.comp (mr0 j)).const_mul _)).ennreal_ofReal
  have mA' : Measurable fun o : (E × E) × (ℕ → B × E) => ENNReal.ofReal ((‖mid h (run (F0 H n K m q₀ h c σ) o.1 o.2 k) - m‖ / e) ^ 4) :=
    (mA.comp (mr0 k)).ennreal_ofReal
  have mV' : Measurable fun o : (E × E) × (ℕ → B × E) => ENNReal.ofReal (‖(run (F0 H n K m q₀ h c σ) o.1 o.2 k).2‖ ^ 4) := (mV.comp (mr0 k)).ennreal_ofReal
  have mAV : Measurable fun o : (E × E) × (ℕ → B × E) => ENNReal.ofReal ((‖mid h (run (F0 H n K m q₀ h c σ) o.1 o.2 k) - m‖ / e) ^ 4) +
      ENNReal.ofReal (‖(run (F0 H n K m q₀ h c σ) o.1 o.2 k).2‖ ^ 4) := mA'.add mV'
  -- the corrected position
  have pos : ∀ j : ℕ, j ≤ k → ∫⁻ o, ENNReal.ofReal (‖P0 p K m q₀ h c e (run (F0 H n K m q₀ h c σ) o.1 o.2 j)‖ ^ 4 +
      Λ * e ^ 2 * ‖(run (F0 H n K m q₀ h c σ) o.1 o.2 j).2‖ ^ 4) ∂paths μ ν ≤ ENNReal.ofReal M₁ := fun j hj => by
    have i := BigIter.iter (ρ := ν.prod (stdGaussian E)) (F := F0 H n K m q₀ h c σ) (F' := F0 H n K m q₀ h c σ) m0 m0 (μ := μ)
      (G := fun q => ‖P0 p K m q₀ h c e q.1‖ ^ 4 + Λ * e ^ 2 * ‖q.1.2‖ ^ 4) (R := fun _ => 1) (a := c₃ * e ^ 2) (b := c₃ * e ^ 2)
      (G₀ := (8 + 8 * κ ^ 4 + Λ) * S) (M := 1)
      (((mP.comp measurable_fst).norm.pow_const 4).add ((mV.comp measurable_fst).const_mul _)) measurable_const (fun q => by positivity) (fun _ => zero_le_one)
      (by positivity) (by positivity) (by positivity) zero_le_one (fun z _ => drift D hν hκ h₂ h₁ hΛ h₃ z) (by
        refine (lintegral_mono fun z => ENNReal.ofReal_le_ofReal (?_ : _ ≤ (8 + 8 * κ ^ 4 + Λ) * ((‖mid h z - m‖ / e) ^ 4 + ‖z.2‖ ^ 4))).trans ?_
        · obtain ⟨-, cp⟩ := compare D hκ z
          have v0 : 0 ≤ ‖z.2‖ ^ 4 := by positivity
          have x0 : 0 ≤ (‖mid h z - m‖ / e) ^ 4 := by positivity
          have r1 : κ ^ 4 * (e ^ 4 * ‖z.2‖ ^ 4) ≤ κ ^ 4 * (1 * ‖z.2‖ ^ 4) := by gcongr
          have r2 : Λ * e ^ 2 * ‖z.2‖ ^ 4 ≤ Λ * 1 * ‖z.2‖ ^ 4 := by gcongr; exact pow_le_one₀ e0.le e1
          have r3 : 0 ≤ (8 * κ ^ 4 + Λ) * (‖mid h z - m‖ / e) ^ 4 := by positivity
          nlinarith
        · simp only [ENNReal.ofReal_mul (show 0 ≤ 8 + 8 * κ ^ 4 + Λ by positivity)]
          rw [lintegral_const_mul _ mS]
          gcongr) j (fun i _ => by simp)
    refine i.trans (ENNReal.ofReal_le_ofReal ?_)
    have jk : (j : ℝ) * e ^ 2 ≤ T := le_trans (by gcongr) hk
    have r1 : c₃ * e ^ 2 * j ≤ c₃ * T := by
      calc _ = c₃ * (j * e ^ 2) := by ring
        _ ≤ _ := by gcongr
    have r2 : (j : ℝ) * (c₃ * e ^ 2) * 1 ≤ c₃ * T := by linarith
    rw [hM₁]
    gcongr
  have posA : ∀ j : ℕ, j ≤ k → ∫⁻ o, ENNReal.ofReal ((‖mid h (run (F0 H n K m q₀ h c σ) o.1 o.2 j) - m‖ / e) ^ 4) ∂paths μ ν ≤
      ENNReal.ofReal ((8 + 8 * κ ^ 4) * M₁) := fun j hj => by
    rw [ENNReal.ofReal_mul (show 0 ≤ 8 + 8 * κ ^ 4 by positivity)]
    refine le_trans ?_ (mul_le_mul_right (pos j hj) _)
    rw [← lintegral_const_mul _ (mΦ j)]
    refine lintegral_mono fun o => ?_
    rw [← ENNReal.ofReal_mul (show 0 ≤ 8 + 8 * κ ^ 4 by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    obtain ⟨z, hz⟩ : ∃ z, z = run (F0 H n K m q₀ h c σ) o.1 o.2 j := ⟨_, rfl⟩
    rw [← hz]
    obtain ⟨cp, -⟩ := compare D hκ z
    have v0 : 0 ≤ ‖z.2‖ ^ 4 := by positivity
    have r1 : κ ^ 4 * (e ^ 4 * ‖z.2‖ ^ 4) ≤ κ ^ 4 * (Λ * e ^ 2 * ‖z.2‖ ^ 4) := by
      have : e ^ 4 ≤ Λ * e ^ 2 := by nlinarith [mul_nonneg (sq_nonneg e) (sub_nonneg.2 (pow_le_one₀ e0.le e1 : e ^ 2 ≤ 1)), mul_nonneg (sub_nonneg.2 Λ1) (sq_nonneg e)]
      gcongr
    have r2 : 0 ≤ κ ^ 4 * ‖P0 p K m q₀ h c e z‖ ^ 4 := by positivity
    have r3 : 0 ≤ Λ * e ^ 2 * ‖z.2‖ ^ 4 := by positivity
    linarith
  -- the velocities
  have startV : ∫⁻ z : E × E, ENNReal.ofReal (‖z.2‖ ^ 4) ∂μ ≤ ENNReal.ofReal S :=
    (lintegral_mono fun z => ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (by positivity))).trans start'
  have velA : ∫⁻ o, ENNReal.ofReal (‖(run (F0 H n K m q₀ h c σ) o.1 o.2 k).2‖ ^ 4) ∂paths μ ν ≤ ENNReal.ofReal (S + c₂ * M₂ / (α / 4)) :=
    BigIter.iter_sub (ρ := ν.prod (stdGaussian E)) (F := F0 H n K m q₀ h c σ) (F' := F0 H n K m q₀ h c σ) m0 m0 (μ := μ)
      (G := fun q => ‖q.1.2‖ ^ 4) (R := fun q => 1 + (‖mid h q.1 - m‖ / e) ^ 4) (mV.comp measurable_fst) (measurable_const.add (mA.comp measurable_fst))
      (fun q => by positivity) (fun q => by positivity) (by linarith) (by linarith) c20 S0 M20
      (fun z _ => (vels D hν h₂ z).1.trans (ENNReal.ofReal_le_ofReal (by
        have x0 : 0 ≤ (‖mid h z - m‖ / e) ^ 4 := by positivity
        have : e ^ 4 * (‖mid h z - m‖ / e) ^ 4 ≤ 1 * (‖mid h z - m‖ / e) ^ 4 := by gcongr
        have := mul_le_mul_of_nonneg_left this c20
        linarith))) startV k fun j hj => by
      have : ∀ o : (E × E) × (ℕ → B × E), ENNReal.ofReal (1 + (‖mid h (run (F0 H n K m q₀ h c σ) o.1 o.2 j) - m‖ / e) ^ 4) =
          1 + ENNReal.ofReal ((‖mid h (run (F0 H n K m q₀ h c σ) o.1 o.2 j) - m‖ / e) ^ 4) := fun o => by
        rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one]
      simp only [this]
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, hM₂, ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one]
      gcongr
      exact posA j hj.le
  have velB : ∫⁻ o, ENNReal.ofReal (‖(run (F1 s n K h c σ) o.1 o.2 k).2‖ ^ 4) ∂paths μ ν ≤ ENNReal.ofReal (S + c₂ * 1 / (α / 4)) :=
    BigIter.iter_sub (ρ := ν.prod (stdGaussian E)) (F := F1 s n K h c σ) (F' := F1 s n K h c σ) m1 m1 (μ := μ)
      (G := fun q => ‖q.1.2‖ ^ 4) (R := fun _ => 1) (mV.comp measurable_fst) measurable_const
      (fun q => by positivity) (fun _ => zero_le_one) (by linarith) (by linarith) c20 S0 zero_le_one (fun z _ => (vels D hν h₂ z).2) startV k fun j _ => by simp
  -- the sum
  have split : ∀ o : (E × E) × (ℕ → B × E), ENNReal.ofReal ((‖mid h (run (F0 H n K m q₀ h c σ) o.1 o.2 k) - m‖ / e) ^ 4 +
      ‖(run (F0 H n K m q₀ h c σ) o.1 o.2 k).2‖ ^ 4 + ‖(run (F1 s n K h c σ) o.1 o.2 k).2‖ ^ 4) =
        ENNReal.ofReal ((‖mid h (run (F0 H n K m q₀ h c σ) o.1 o.2 k) - m‖ / e) ^ 4) + ENNReal.ofReal (‖(run (F0 H n K m q₀ h c σ) o.1 o.2 k).2‖ ^ 4) +
          ENNReal.ofReal (‖(run (F1 s n K h c σ) o.1 o.2 k).2‖ ^ 4) := fun o => by
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]
  simp only [split]
  rw [lintegral_add_left mAV, lintegral_add_left mA', ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add (add_le_add (posA k le_rfl) velA) velB

end RTS.BigMom
