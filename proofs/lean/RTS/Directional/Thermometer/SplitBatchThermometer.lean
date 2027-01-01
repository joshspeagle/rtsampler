import Mathlib

/-!
# The reading of the thermometer and the temperature along one direction
(paper: `prop:thermometer`(i), `prop:temperatures`(i), (ii))

`reading_mean`: the mean reading is an average of the directional temperatures, with the second moments of the noise direction as weights.
`temperature`: the temperature along one direction solves the Lyapunov equation.
-/

open MeasureTheory ProbabilityTheory Finset

local notation "⟪" x ", " y "⟫" => inner ℝ x y

namespace RTS.Thermometer

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Averages `(u·n)²` over a direction `n` with second moment `diag w`. -/
theorem second_moment {κ : Measure (ι → ℝ)} {w : ι → ℝ}
    (hi : ∀ i j, Integrable (fun n => n i * n j) κ)
    (hG : ∀ i j, ∫ n, n i * n j ∂κ = if i = j then w i else 0) (u : ι → ℝ) :
    ∫ n, (∑ i, u i * n i) ^ 2 ∂κ = ∑ i, w i * u i ^ 2 := by
  have e : ∀ n : ι → ℝ, (∑ i, u i * n i) ^ 2 = ∑ i, ∑ j, u i * u j * (n i * n j) := fun n => by
    rw [sq, sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  simp_rw [e]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hi i j).const_mul _]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (hi i j).const_mul _]
  simp_rw [integral_const_mul, hG]
  simp; ring

/-- `prop:thermometer`(i): given `x`, let `u ∼ κu x` and `n ∼ κn x` be independent, with
`E[n nᵀ | x] = diag w` the same for all `x`. Then `E T = ∑ wᵢ Tᵢ`, where `Tᵢ = D E uᵢ²`. -/
theorem reading_mean {X : Type*} [MeasurableSpace X] {π : Measure X}
    {κu κn : X → Measure (ι → ℝ)} {w : ι → ℝ} (D : ℝ)
    (hi : ∀ x i j, Integrable (fun n => n i * n j) (κn x))
    (hG : ∀ x i j, ∫ n, n i * n j ∂κn x = if i = j then w i else 0)
    (hu : ∀ x i, Integrable (fun u => u i ^ 2) (κu x))
    (hux : ∀ i, Integrable (fun x => ∫ u, u i ^ 2 ∂κu x) π) :
    ∫ x, ∫ u, ∫ n, D * (∑ i, u i * n i) ^ 2 ∂κn x ∂κu x ∂π =
      ∑ i, w i * (D * ∫ x, ∫ u, u i ^ 2 ∂κu x ∂π) := by
  simp_rw [integral_const_mul, second_moment (hi _) (hG _)]
  have e : ∀ x, ∫ u, ∑ i, w i * u i ^ 2 ∂κu x = ∑ i, w i * ∫ u, u i ^ 2 ∂κu x := fun x => by
    rw [integral_finsetSum _ fun i _ => (hu x i).const_mul _]
    simp_rw [integral_const_mul]
  simp_rw [e]
  rw [integral_finsetSum _ fun i _ => (hux i).const_mul _, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_const_mul]; ring

/-- `prop:temperatures`(i), (ii): the matrix `T I` solves the Lyapunov equation
`Γ Σ + Σ Γᵀ + Q = 0` of
`x' = v`, `v' = -x - (γₙ + γᵣ) v` with noise `2 (C γₙ + γᵣ)`, and `T = 1 + α Υ`. -/
theorem temperature {γn γr C : ℝ} (h : 0 < γn + γr) :
    let T := (C * γn + γr) / (γn + γr)
    let Γ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, -(γn + γr)]
    Γ * !![T, 0; 0, T] + !![T, 0; 0, T] * !![0, -1; 1, -(γn + γr)] + !![0, 0; 0, 2 * (C * γn + γr)] = 0 ∧
      T = 1 + (C - 1) * (γn / (γn + γr)) := by
  intro T Γ
  have hT : T * (γn + γr) = C * γn + γr := div_mul_cancel₀ _ h.ne'
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Γ, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith
  · simp only [T]; field_simp; ring

end RTS.Thermometer
