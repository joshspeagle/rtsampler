import RTS.Bias.SmallArcs.SmallArcTaylor
import RTS.Dynamics.GaussianPlane.RefreshedCosineLaw

/-!
# Moments of `(R, q)` under `π ⊗ unif` (paper: `res:clean-series`)

The mean of a derivative along the flow is zero (`int_lie`). Applied to `Rⁿ q` and to `q^{2k+1}` this gives `E R^{n+1}
= (D + 2n) E Rⁿ` (`mom_succ`) and `(D + 2k) E ω^{2k+2} = (2k + 1) E ω^{2k}` (`dirM_succ`) for the refreshed cosine
`ω`.
-/

open Real Set MeasureTheory Measure Filter Topology ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.CleanSeriesMoments

open Sampler FlowMap RadialChain CleanSeriesPath CleanSeriesLip CleanSeriesGap CleanSeriesTaylor ReversibleChain RadialLaw
open ProductStart (dir)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {c : ℝ}

variable (E) in
/-- The moments `E |x|^{2n}` of `N(0, I_D)`. -/
noncomputable def mom (n : ℕ) : ℝ := ∫ x : E, (‖x‖ ^ 2) ^ n ∂stdGaussian E

variable (E) in
/-- The even moments of the refreshed cosine. -/
noncomputable def dirM (k : ℕ) : ℝ := ∫ t, t ^ (2 * k) ∂cosLaw (Module.finrank ℝ E)

variable [Nontrivial E]

theorem dir_even (hD : 2 ≤ Module.finrank ℝ E) (x : E) (k : ℕ) :
    ∫ u : Dir E, ⟪x, (u : E)⟫ ^ (2 * k) ∂unif E = dirM E k * (‖x‖ ^ 2) ^ k := by
  obtain ⟨e⟩ := SphereMoments.dir_nonempty (E := E)
  have h := law_cosine hD (e := (dir e x : E)) (norm_dir _)
  have m1 : Measurable fun u : Dir E => ⟪(u : E), (dir e x : E)⟫ := by fun_prop
  have e1 : ∀ u : Dir E, ⟪x, (u : E)⟫ ^ (2 * k) = (‖x‖ ^ 2) ^ k * ⟪(u : E), (dir e x : E)⟫ ^ (2 * k) := fun u => by
    nth_rewrite 1 [← SphereMoments.norm_smul_dir e x]
    rw [real_inner_smul_left, mul_pow, pow_mul, real_inner_comm]
  simp only [e1]
  rw [integral_const_mul, dirM, ← h, integral_map m1.aemeasurable (by fun_prop), mul_comm]

theorem dir_odd {f : Dir E → ℝ} (h : ∀ u, f (-u) = -f u) : ∫ u, f u ∂unif E = 0 := by
  have h1 := unif_neg (E := E)
  have h2 : ∫ u, f (-u) ∂unif E = ∫ u, f u ∂unif E := by
    have := h1.integral_comp (MeasurableEquiv.measurableEmbedding
      ⟨Equiv.neg (Dir E), h1.measurable, h1.measurable⟩) f
    exact this
  simp only [h, integral_neg] at h2
  linarith

theorem int_mono (a : ℝ) (i j : ℕ) : Integrable (fun z : Phase E => a * (‖z.1‖ ^ 2) ^ i * ⟪z.1, (z.2 : E)⟫ ^ j) (gp E) := by
  refine ((ev_memLp (E := E) [(a, i, j)]).integrable (by norm_num)).congr (.of_forall fun z => ?_)
  simp [ev, evL]

/-- The mean of `Rⁱ qʲ` for even `j`. -/
theorem mix_even (hD : 2 ≤ Module.finrank ℝ E) (i : ℕ) {j k : ℕ} (hj : j = 2 * k) :
    ∫ z : Phase E, (‖z.1‖ ^ 2) ^ i * ⟪z.1, (z.2 : E)⟫ ^ j ∂gp E = dirM E k * mom E (i + k) := by
  subst hj
  have i1 : Integrable (fun z : Phase E => (‖z.1‖ ^ 2) ^ i * ⟪z.1, (z.2 : E)⟫ ^ (2 * k)) ((stdGaussian E).prod (unif E)) := by
    have := int_mono (E := E) 1 i (2 * k)
    simp only [one_mul] at this
    exact this
  rw [gp, integral_prod _ i1, mom, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only
  rw [integral_const_mul, dir_even hD, pow_add]; ring

/-- The mean of a polynomial is the sum of the means of its monomials. -/
theorem int_ev (l : List (ℝ × ℕ × ℕ)) : ∫ z : Phase E, ev l z ∂gp E =
    (l.map fun m => m.1 * ∫ z : Phase E, (‖z.1‖ ^ 2) ^ m.2.1 * ⟪z.1, (z.2 : E)⟫ ^ m.2.2 ∂gp E).sum := by
  induction l with
  | nil => simp [ev, evL]
  | cons m l ih =>
    have e : ∀ z : Phase E, ev (m :: l) z = m.1 * (‖z.1‖ ^ 2) ^ m.2.1 * ⟪z.1, (z.2 : E)⟫ ^ m.2.2 + ev l z :=
        fun z => evL_cons _ _ _ _
    simp only [e]
    rw [integral_add (int_mono _ _ _) ((ev_memLp l).integrable (by norm_num)), ih, List.map_cons, List.sum_cons]
    simp only [mul_assoc, integral_const_mul]

theorem mom_zero : mom E 0 = 1 := by simp [mom]

theorem dirM_zero (hD : 2 ≤ Module.finrank ℝ E) : dirM E 0 = 1 := by
  have := dir_even hD (0 : E) 0
  simpa using this.symm

theorem dirM_one (hD : 2 ≤ Module.finrank ℝ E) : dirM E 1 = 1 / Module.finrank ℝ E := by
  obtain ⟨e⟩ := SphereMoments.dir_nonempty (E := E)
  have h1 := dir_even hD (e : E) 1
  have h2 := SphereMoments.second (e : E)
  simp only [real_inner_comm] at h1 h2
  rw [norm_dir] at h1 h2
  norm_num at h1 h2
  rw [← h1, h2]; simp

section

variable (hc : c * ((Module.finrank ℝ E : ℝ) - 1) = 1) (hD : 2 ≤ Module.finrank ℝ E)

include hc hD

theorem mom_succ (n : ℕ) : mom E (n + 1) = (Module.finrank ℝ E + 2 * n) * mom E n := by
  have D0 : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast (by omega : 0 < Module.finrank ℝ E)
  have h := int_lie hc hD [(1, n, 1)]
  rw [int_ev] at h
  simp only [lieL, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil] at h
  rw [mix_even hD (n - 1) (k := 1) rfl, mix_even hD n (k := 0) rfl, mix_even hD (n + 1) (k := 0) rfl, mix_even hD n (k := 1) rfl,
    dirM_zero hD, dirM_one hD] at h
  have e2 : (2 : ℝ) * 1 * n * (1 / Module.finrank ℝ E * mom E (n - 1 + 1)) = 2 * n * (1 / Module.finrank ℝ E * mom E n) := by
    rcases n with _ | n
    · simp
    · simp
  rw [e2, add_zero, add_zero, add_zero] at h
  push_cast at h
  have hc' : c = 1 / ((Module.finrank ℝ E : ℝ) - 1) := eq_one_div_of_mul_eq_one_left hc
  have D1 : (Module.finrank ℝ E : ℝ) - 1 ≠ 0 := fun h0 => by rw [h0, mul_zero] at hc; exact zero_ne_one hc
  rw [hc'] at h
  field_simp at h
  have h' : ((Module.finrank ℝ E : ℝ) - 1) * mom E (n + 1) =
      ((Module.finrank ℝ E : ℝ) - 1) * ((Module.finrank ℝ E + 2 * n) * mom E n) := by
    linarith
  exact mul_left_cancel₀ D1 h'

theorem mom_pos (n : ℕ) : 0 < mom E n := by
  have D0 : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast (by omega : 0 < Module.finrank ℝ E)
  induction n with
  | zero => rw [mom_zero]; exact one_pos
  | succ n ih => rw [mom_succ hc hD]; positivity

theorem dirM_succ (k : ℕ) : (Module.finrank ℝ E + 2 * k) * dirM E (k + 1) = (2 * k + 1) * dirM E k := by
  have h := int_lie hc hD [(1, 0, 2 * k + 1)]
  rw [int_ev] at h
  simp only [lieL, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil] at h
  rw [mix_even hD 0 (j := 2 * k + 1 - 1) (k := k) rfl, mix_even hD (0 + 1) (j := 2 * k + 1 - 1) (k := k) rfl,
    mix_even hD 0 (j := 2 * k + 1 + 1) (k := k + 1) rfl, zero_add, zero_add, add_comm 1 k, mom_succ hc hD k] at h
  have p := mom_pos hc hD k
  have D1 : (Module.finrank ℝ E : ℝ) - 1 ≠ 0 := fun h0 => by rw [h0, mul_zero] at hc; exact zero_ne_one hc
  have q : (0 : ℝ) < 2 * k + 1 := by positivity
  have h2 : (2 * k + 1) * mom E k * (((Module.finrank ℝ E : ℝ) - 1) * dirM E k -
      (c * ((Module.finrank ℝ E : ℝ) - 1)) * ((Module.finrank ℝ E + 2 * k) * (dirM E k - dirM E (k + 1)))) = 0 := by
    push_cast at h
    linear_combination ((Module.finrank ℝ E : ℝ) - 1) * h
  rw [hc, mul_eq_zero] at h2
  rcases h2 with h2 | h2
  · exact absurd h2 (by positivity)
  · linarith

end

end RTS.CleanSeriesMoments
