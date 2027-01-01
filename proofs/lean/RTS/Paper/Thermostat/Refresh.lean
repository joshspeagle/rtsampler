import RTS.Paper.Thermostat.Lemmas
import RTS.Directional.Midpoint.NoiseAsRefresh

/-!
# Matched directional noise acts as a velocity refresh (`prop:refresh`, Proposition 2)

The paper:

> **Proposition 2 (Matched directional noise acts as a velocity refresh).** Suppose the batch-mean error `ζ̄(y) = ḡ(y) - s(y)` is Gaussian with
> known covariance `Z(y)/h²`. Then the kick (13) has the same conditional distribution as three exact-score operations: a half kick
> `v ← v + (h/2) s(y)`, a partial Gaussian refresh `v ← K v + (I - K²)^{1/2} ξ` with `K = (I - (1/4) Z(y))(I + (1/4) Z(y))⁻¹` and
> `ξ ~ N(0, I_D)`, and a second half kick. For every target posterior, the mini-batch chain equals an exact-score chain in distribution.

The kick (13), `eq:midpoint`, is defined by `(I + Z/4) v⁺ = (I - Z/4) v + h ḡ(y)`.

**Where to look.** `balancedKick` is the kick (13), and `balancedKick_iff` says that it is the only solution of the equation. `threeMoves`
are the three moves. `refresh` is the proposition: part 1 compares the kicks, and part 2 compares the distributions of the whole chains.

**Notation.** `ℝ^D` is a Euclidean space `E`, a matrix is a linear map `E →L[ℝ] E`, `1` is the identity matrix, and `Ring.inverse A` is
the inverse of the matrix `A`. `gbar y s` is the estimate `ḡ(y)` of the score at `y`, computed from the random draw `s`, whose
distribution is `ρ`. For a function `X` of a random draw with the distribution `ρ`, the distribution of `X` is written `ρ.map X`.

**Differences from the paper.**
* The matrix `Z(y)` is defined by the covariance matrix of `ḡ(y)`, which is `Z(y)/h²`. It is symmetric and positive semidefinite for this
  reason, so this is not an assumption.
* Lean asks that `ḡ(y)` is a measurable function of the position and of the draw.
* Both chains also contain the last line of Algorithm 1, the refresh with the friction `γ`. The case `γ = 0` is allowed.
-/

open MeasureTheory ProbabilityTheory Finset Real Filter Topology
open scoped RealInnerProductSpace

namespace RTS.Paper.Thermostat

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Ω : Type*}

/-! ### Definitions -/

/-- **The kick (13)**, solved for the new velocity: `v⁺ = (I + Z/4)⁻¹ ((I - Z/4) v + h g)`. Here `g` is the estimated score. -/
noncomputable def balancedKick (h : ℝ) (Z : E →L[ℝ] E) (g v : E) : E :=
  Ring.inverse (1 + (1 / 4 : ℝ) • Z) ((1 - (1 / 4 : ℝ) • Z) v + h • g)

/-- The matrix `K = (I - Z/4) (I + Z/4)⁻¹` of the partial refresh. -/
noncomputable def balancedDamping (Z : E →L[ℝ] E) : E →L[ℝ] E := (1 - (1 / 4 : ℝ) • Z) * Ring.inverse (1 + (1 / 4 : ℝ) • Z)

/-- One step of the mini-batch chain with the kick (13). The random numbers are the draw `u.1` of the batch and the vector `u.2` of the last
refresh. -/
noncomputable def balancedStep (h γ : ℝ) (Z : E → E →L[ℝ] E) (gbar : E → Ω → E) (z : State E) (u : Ω × E) : State E :=
  driftRefresh h γ (mid h z) (balancedKick h (Z (mid h z)) (gbar (mid h z) u.1) z.2) u.2

variable [FiniteDimensional ℝ E]

/-- The square root `A^{1/2}` of a symmetric positive semidefinite matrix. It has the eigenvectors of `A` and the square roots of the
eigenvalues. -/
noncomputable def squareRoot (A : E →L[ℝ] E) : E →L[ℝ] E := ∑ i, √(eigenvalue A i) • outer (eigenvector A i)

/-- **The three moves** with the full score `s`: half a kick, the partial refresh `v ← K v + (I - K²)^{1/2} ξ`, and half a kick. -/
noncomputable def threeMoves (h : ℝ) (Z : E →L[ℝ] E) (s v ξ : E) : E :=
  let K := balancedDamping Z
  (K (v + (h / 2) • s) + squareRoot (1 - K ^ 2) ξ) + (h / 2) • s

/-- One step of the chain with full scores. The random numbers are the vector `u.1` of the partial refresh and the vector `u.2` of the last
refresh. -/
noncomputable def fullScoreStep (h γ : ℝ) (Z : E → E →L[ℝ] E) (score : E → E) (z : State E) (u : E × E) : State E :=
  driftRefresh h γ (mid h z) (threeMoves h (Z (mid h z)) (score (mid h z)) z.2 u.1) u.2

/-! ### These definitions are those of the archive -/

section Bridge

theorem squareRoot_sym (A : E →L[ℝ] E) (x y : E) : ⟪squareRoot A x, y⟫ = ⟪x, squareRoot A y⟫ := CutRule.diag_sym _ _ x y

theorem squareRoot_nonneg (A : E →L[ℝ] E) (x : E) : 0 ≤ ⟪squareRoot A x, x⟫ := by
  change 0 ≤ ⟪CutRule.diag (AlgoTwo.eb A) (fun i => √(AlgoTwo.ev A i)) x, x⟫
  rw [CutRule.diag_form]; exact sum_nonneg fun i _ => mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)

/-- The square of the square root. -/
theorem squareRoot_sq {A : E →L[ℝ] E} (sA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) (A0 : ∀ x, 0 ≤ ⟪A x, x⟫) (x : E) :
    squareRoot A (squareRoot A x) = A x := by
  have s2 : ∀ x y, ⟪(squareRoot A * squareRoot A) x, y⟫ = ⟪x, (squareRoot A * squareRoot A) y⟫ := fun x y => by
    change ⟪squareRoot A (squareRoot A x), y⟫ = ⟪x, squareRoot A (squareRoot A y)⟫
    rw [squareRoot_sym, squareRoot_sym]
  have : squareRoot A * squareRoot A = A := ext_of_form s2 sA fun x => by
    change ⟪squareRoot A (squareRoot A x), x⟫ = _
    rw [squareRoot_sym, real_inner_self_eq_norm_sq]
    change ‖CutRule.diag (AlgoTwo.eb A) (fun i => √(AlgoTwo.ev A i)) x‖ ^ 2 = _
    rw [CutRule.diag_norm]
    simp only [Real.sq_sqrt (AlgoTwo.ev_nonneg sA A0 _)]
    rw [← CutRule.diag_form, AlgoTwo.spec sA]
  exact congrArg (· x) this

/-- The square root depends on the matrix continuously, because `‖A^{1/2} - B^{1/2}‖² ≤ ‖A - B‖`. -/
theorem squareRoot_dist {A B : E →L[ℝ] E} (sA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) (A0 : ∀ x, 0 ≤ ⟪A x, x⟫)
    (sB : ∀ x y, ⟪B x, y⟫ = ⟪x, B y⟫) (B0 : ∀ x, 0 ≤ ⟪B x, x⟫) : ‖squareRoot A - squareRoot B‖ ^ 2 ≤ ‖A - B‖ := by
  obtain ⟨R, hR⟩ : ∃ R, R = squareRoot A := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = squareRoot B := ⟨_, rfl⟩
  have sR : ∀ x y, ⟪R x, y⟫ = ⟪x, R y⟫ := by rw [hR]; exact squareRoot_sym A
  have sT : ∀ x y, ⟪T x, y⟫ = ⟪x, T y⟫ := by rw [hT]; exact squareRoot_sym B
  have R0 : ∀ x, 0 ≤ ⟪R x, x⟫ := by rw [hR]; exact squareRoot_nonneg A
  have T0 : ∀ x, 0 ≤ ⟪T x, x⟫ := by rw [hT]; exact squareRoot_nonneg B
  have R2 : ∀ x, R (R x) = A x := by rw [hR]; exact squareRoot_sq sA A0
  have T2 : ∀ x, T (T x) = B x := by rw [hT]; exact squareRoot_sq sB B0
  rw [← hR, ← hT]
  have sD : ∀ x y, ⟪(R - T) x, y⟫ = ⟪x, (R - T) y⟫ := fun x y => by
    change ⟪R x - T x, y⟫ = ⟪x, R y - T y⟫
    rw [inner_sub_left, inner_sub_right, sR, sT]
  -- every eigenvalue `l` of `R - T` satisfies `l² ≤ ‖A - B‖`
  have key : ∀ i, |AlgoTwo.ev (R - T) i| ≤ √‖A - B‖ := fun i => by
    obtain ⟨e, he⟩ : ∃ e, e = AlgoTwo.eb (R - T) i := ⟨_, rfl⟩
    obtain ⟨l, hl⟩ : ∃ l, l = AlgoTwo.ev (R - T) i := ⟨_, rfl⟩
    have ne : ‖e‖ = 1 := by rw [he]; exact (AlgoTwo.eb (R - T)).orthonormal.1 i
    have eg : R e - T e = l • e := by rw [he, hl]; exact AlgoTwo.eig sD i
    have q1 : ⟪R e, e⟫ - ⟪T e, e⟫ = l := by
      rw [← inner_sub_left, eg, real_inner_smul_left, real_inner_self_eq_norm_sq, ne]; ring
    have q2 : ⟪(A - B) e, e⟫ = l * (⟪R e, e⟫ + ⟪T e, e⟫) := by
      change ⟪A e - B e, e⟫ = _
      have a1 : ⟪R e - T e, R e + T e⟫ = l * (⟪R e, e⟫ + ⟪T e, e⟫) := by
        rw [eg, real_inner_smul_left, inner_add_right, real_inner_comm, real_inner_comm (T e)]
      rw [← a1, ← R2, ← T2, inner_sub_left, sR, sT, inner_sub_left, inner_add_right, inner_add_right, real_inner_comm (R e) (T e)]
      ring
    have q3 : ⟪(A - B) e, e⟫ ≤ ‖A - B‖ := by
      have := (real_inner_le_norm ((A - B) e) e).trans (mul_le_mul_of_nonneg_right ((A - B).le_opNorm e) (norm_nonneg e))
      rwa [ne, mul_one, mul_one] at this
    have q3' : -‖A - B‖ ≤ ⟪(A - B) e, e⟫ := by
      have := (abs_real_inner_le_norm ((A - B) e) e).trans (mul_le_mul_of_nonneg_right ((A - B).le_opNorm e) (norm_nonneg e))
      rw [ne, mul_one, mul_one] at this
      exact (abs_le.mp this).1
    rw [← hl]
    refine Real.abs_le_sqrt ?_
    have r0 := R0 e
    have t0 := T0 e
    rcases le_total 0 l with c | c
    · nlinarith
    · nlinarith
  have bd : ‖R - T‖ ≤ √‖A - B‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
    have h1 : ‖(R - T) x‖ ^ 2 ≤ (√‖A - B‖ * ‖x‖) ^ 2 := by
      rw [← AlgoTwo.spec sD x, CutRule.diag_norm, mul_pow, ← (AlgoTwo.eb (R - T)).sum_sq_inner_right x, mul_sum]
      refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (key i) 2
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h1
  calc ‖R - T‖ ^ 2 ≤ √‖A - B‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) bd 2
    _ = _ := Real.sq_sqrt (norm_nonneg _)

theorem squareRoot_continuous :
    ContinuousOn (squareRoot : (E →L[ℝ] E) → E →L[ℝ] E) {A | (∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) ∧ ∀ x, 0 ≤ ⟪A x, x⟫} := by
  refine Metric.continuousOn_iff.mpr fun B hB ε ε0 => ⟨ε ^ 2, by positivity, fun A hA hAB => ?_⟩
  rw [dist_eq_norm] at hAB ⊢
  have := (squareRoot_dist hA.1 hA.2 hB.1 hB.2).trans_lt hAB
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) ε0.le two_ne_zero).mp this

variable [MeasurableSpace E] [BorelSpace E] {Z P : E →L[ℝ] E}

/-- The inverse of `I + Z/4` in the archive. -/
theorem inverse_eq (D : MidpointLaw.Damp Z P) : Ring.inverse (1 + (1 / 4 : ℝ) • Z) = P := by
  have h1 : P * (1 + (1 / 4 : ℝ) • Z) = 1 := by ext x; exact D.inv x
  have h2 : (1 + (1 / 4 : ℝ) • Z) * P = 1 := by ext x; exact D.inv' x
  exact Ring.inverse_unit ⟨1 + (1 / 4 : ℝ) • Z, P, h2, h1⟩

theorem friction_eq (D : MidpointLaw.Damp Z P) (x : E) : balancedDamping Z x = (2 : ℝ) • P x - x := by
  rw [balancedDamping, inverse_eq D]
  change P x - (1 / 4 : ℝ) • Z (P x) = _
  calc P x - (1 / 4 : ℝ) • Z (P x) = (2 : ℝ) • P x - (P x + (1 / 4 : ℝ) • Z (P x)) := by module
    _ = _ := by rw [D.inv']

theorem kick_solves (D : MidpointLaw.Damp Z P) (h : ℝ) (g v : E) : balancedKick h Z g v = ((2 : ℝ) • P v - v) + h • P g := by
  rw [balancedKick, inverse_eq D]
  have a := (D.solve h v g (((2 : ℝ) • P v - v) + h • P g)).mpr rfl
  change P (v - (1 / 4 : ℝ) • Z v + h • g) = _
  rw [← a, D.inv]

/-- The covariance matrix of the noise is symmetric and positive semidefinite, so `I + Z/4` has an inverse. -/
theorem damp (h0 : 0 ≤ Z) : ∃ P, MidpointLaw.Damp Z P :=
  MidpointLaw.Damp.exists Z (sym_of_nonneg h0) fun x => by
    have := form_of_le h0 x
    rw [real_inner_comm]; simpa using this

theorem root_arg (D : MidpointLaw.Damp Z P) (x : E) :
    (1 - balancedDamping Z ^ 2 : E →L[ℝ] E) x = x - ((2 : ℝ) • P ((2 : ℝ) • P x - x) - ((2 : ℝ) • P x - x)) := by
  rw [pow_two]
  change x - balancedDamping Z (balancedDamping Z x) = _
  rw [friction_eq D, friction_eq D]

theorem root_arg_sym (D : MidpointLaw.Damp Z P) (x y : E) :
    ⟪(1 - balancedDamping Z ^ 2 : E →L[ℝ] E) x, y⟫ = ⟪x, (1 - balancedDamping Z ^ 2 : E →L[ℝ] E) y⟫ := by
  rw [root_arg D, root_arg D]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, map_sub, map_smul, D.symP]

theorem root_arg_nonneg (D : MidpointLaw.Damp Z P) (x : E) : 0 ≤ ⟪(1 - balancedDamping Z ^ 2 : E →L[ℝ] E) x, x⟫ := by
  have b := D.balance x
  have p := D.pos (P x)
  have e : ⟪(1 - balancedDamping Z ^ 2 : E →L[ℝ] E) x, x⟫ = ‖x‖ ^ 2 - ‖(2 : ℝ) • P x - x‖ ^ 2 := by
    rw [root_arg D, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, map_sub, map_smul, D.symP]
    ring
  rw [e]; linarith

/-- A normal vector with the mean `m` and the covariance matrix `C` in the archive. -/
theorem isN_of_gaussian {μ : Measure E} [IsGaussian μ] : GaussOp.IsN μ (∫ x, x ∂μ) fun t => ⟪covMatrix μ (fun x => x) t, t⟫ := by
  have m2 : MemLp (fun x : E => x) 2 μ := IsGaussian.memLp_two_id
  refine ⟨inferInstance, fun t => ?_⟩
  have a : ⟪covMatrix μ (fun x => x) t, t⟫ = Var[fun x => ⟪t, x⟫; μ] := by rw [real_inner_comm, covMatrix_form m2]
  have b : ⟪∫ x, x ∂μ, t⟫ = ∫ x, ⟪t, x⟫ ∂μ := by rw [real_inner_comm, integral_inner (m2.integrable one_le_two)]
  rw [IsGaussian.charFun_eq t, a, b, integral_complex_ofReal]

/-- A function that is continuous on a set `s`, applied to a measurable function with values in `s`. -/
theorem measurable_comp_of_continuousOn {X Y W : Type*} [MeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [TopologicalSpace W] [MeasurableSpace W] [BorelSpace W] {f : Y → W} {s : Set Y} (hf : ContinuousOn f s) {A : X → Y} (mA : Measurable A)
    (hA : ∀ x, A x ∈ s) : Measurable fun x => f (A x) :=
  (continuousOn_iff_continuous_domRestrict.mp hf).measurable.comp (mA.subtype_mk (h := hA))

theorem measurable_apply {X : Type*} [MeasurableSpace X] {A : X → E →L[ℝ] E} {v : X → E} (mA : Measurable A) (mv : Measurable v) :
    Measurable fun x => A x (v x) := ContinuousLinearMap.measurable_apply₂.comp (mA.prodMk mv)

theorem driftRefresh_measurable {X : Type*} [MeasurableSpace X] {h γ : ℝ} {a b c : X → E} (ma : Measurable a) (mb : Measurable b)
    (mc : Measurable c) : Measurable fun x => driftRefresh h γ (a x) (b x) (c x) := by unfold driftRefresh; fun_prop

end Bridge

/-- The kick (13) is the only solution of the equation that defines it. -/
theorem balancedKick_iff {Z : E →L[ℝ] E} (hZ : 0 ≤ Z) (h : ℝ) (g v w : E) :
    (1 + (1 / 4 : ℝ) • Z) w = (1 - (1 / 4 : ℝ) • Z) v + h • g ↔ w = balancedKick h Z g v := by
  borelize E
  obtain ⟨P, D⟩ := damp hZ
  rw [kick_solves D]
  exact D.solve h v g w

/-! ### The proposition -/

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω]

/-- **Proposition 2** (`prop:refresh`). The distributions in part 2 are distributions of sequences of states. -/
theorem refresh {ρ : Measure Ω} [IsProbabilityMeasure ρ] {score : E → E} {gbar : E → Ω → E} {Z : E → E →L[ℝ] E} {h : ℝ} (hh : 0 < h)
    -- the estimate `ḡ(y)` is normal with the mean `s(y)` and the covariance matrix `Z(y)/h²`
    (measurable : Measurable fun q : E × Ω => gbar q.1 q.2) (normal : ∀ y, IsGaussian (ρ.map (gbar y)))
    (unbiased : ∀ y, ∫ s, gbar y s ∂ρ = score y) (known : ∀ y, covMatrix ρ (gbar y) = (1 / h ^ 2) • Z y) :
    -- 1. From every midpoint `y` and every velocity `v` the kick has the distribution of the three moves.
    (∀ y v, ρ.map (fun s => balancedKick h (Z y) (gbar y s) v) = (stdGaussian E).map fun ξ => threeMoves h (Z y) (score y) v ξ) ∧
    -- 2. The two chains have the same distribution, for every refresh friction and every distribution of the start.
    ∀ (γ : ℝ) (start : Measure (State E)) [IsProbabilityMeasure start],
      (start.prod (Measure.infinitePi fun _ : ℕ => ρ.prod (stdGaussian E))).map (fun ω k => path (balancedStep h γ Z gbar) ω.1 ω.2 k) =
      (start.prod (Measure.infinitePi fun _ : ℕ => (stdGaussian E).prod (stdGaussian E))).map
        (fun ω k => path (fullScoreStep h γ Z score) ω.1 ω.2 k) := by
  have my : ∀ y, Measurable (gbar y) := fun y => measurable.comp (measurable_const.prodMk measurable_id)
  have m2 : ∀ y, MemLp (gbar y) 2 ρ := fun y =>
    (memLp_map_measure_iff (g := fun x : E => x) (measurable_id.aestronglyMeasurable) (my y).aemeasurable).mp IsGaussian.memLp_two_id
  have Zc : ∀ y, Z y = h ^ 2 • covMatrix ρ (gbar y) := fun y => by
    rw [known, smul_smul]; field_simp; simp
  have Z0 : ∀ y, 0 ≤ Z y := fun y => by
    refine le_of_form (fun x y => by simp) (fun a b => ?_) fun x => ?_
    · rw [Zc]
      change ⟪h ^ 2 • covMatrix ρ (gbar y) a, b⟫ = ⟪a, h ^ 2 • covMatrix ρ (gbar y) b⟫
      rw [real_inner_smul_left, real_inner_smul_right, covMatrix_sym (m2 y)]
    · rw [Zc]
      change ⟪x, (0 : E →L[ℝ] E) x⟫ ≤ ⟪x, h ^ 2 • covMatrix ρ (gbar y) x⟫
      rw [real_inner_smul_right, covMatrix_form (m2 y)]
      simp only [_root_.zero_apply, inner_zero_right]
      exact mul_nonneg (sq_nonneg _) (variance_nonneg _ _)
  choose P D using fun y => damp (Z0 y)
  -- the kicks
  have kick : ∀ y v, ρ.map (fun s => balancedKick h (Z y) (gbar y s) v) =
      (stdGaussian E).map fun ξ => threeMoves h (Z y) (score y) v ξ := fun y v => by
    have g := isN_of_gaussian (μ := ρ.map (gbar y))
    have me : ∫ x, x ∂ρ.map (gbar y) = score y := by
      rw [integral_map (f := fun x : E => x) (my y).aemeasurable (by fun_prop), unbiased]
    have cv : covMatrix (ρ.map (gbar y)) (fun x => x) = covMatrix ρ (gbar y) := by
      rw [covMatrix, me, integral_map (my y).aemeasurable, covMatrix, unbiased]
      exact (continuous_outer.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
    rw [me, cv] at g
    -- the error `ḡ(y) - s(y)`
    have er : GaussOp.IsN (ρ.map fun s => gbar y s - score y) 0 fun t => ⟪Z y t, t⟫ / h ^ 2 := by
      have a := g.affine (ContinuousLinearMap.id ℝ E) id (fun _ _ => rfl) (-score y)
      rw [Measure.map_map (by fun_prop) (my y)] at a
      have e0 : (fun s => gbar y s - score y) = (fun x => ContinuousLinearMap.id ℝ E x + -score y) ∘ gbar y :=
        funext fun s => sub_eq_add_neg _ _
      rw [e0]
      refine a.congr (by simp) fun t => ?_
      rw [Zc]
      change ⟪covMatrix ρ (gbar y) t, t⟫ = ⟪h ^ 2 • covMatrix ρ (gbar y) t, t⟫ / h ^ 2
      rw [real_inner_smul_left]; field_simp
    have k := MidpointLaw.kick_law (D y) hh.ne' er (squareRoot_sym (1 - balancedDamping (Z y) ^ 2)) (fun x => by
      rw [squareRoot_sq (root_arg_sym (D y)) (root_arg_nonneg (D y)), root_arg (D y)]) v (score y)
    rw [Measure.map_map (by fun_prop) ((my y).sub_const _)] at k
    have e1 : (fun s => balancedKick h (Z y) (gbar y s) v) =
        (fun n => ((2 : ℝ) • P y v - v) + h • P y (score y + n)) ∘ fun s => gbar y s - score y := by
      funext s; rw [kick_solves (D y)]; simp only [Function.comp_apply, add_sub_cancel]
    have e2 : (fun ξ => threeMoves h (Z y) (score y) v ξ) = fun ξ => (((2 : ℝ) • P y (v + (h / 2) • score y) - (v + (h / 2) • score y)) +
        squareRoot (1 - balancedDamping (Z y) ^ 2) ξ) + (h / 2) • score y := by
      funext ξ; simp only [threeMoves, friction_eq (D y)]
    rw [e1, e2, k]
  refine ⟨kick, fun γ start _ => ?_⟩
  -- the covariance and the score are measurable functions of the position
  have mg : StronglyMeasurable (Function.uncurry gbar) := measurable.stronglyMeasurable
  have ms : Measurable score := by
    rw [← funext unbiased]; exact mg.integral_prod_right.measurable
  have mZ : Measurable Z := by
    have : StronglyMeasurable (Function.uncurry fun y s => outer (gbar y s - score y)) :=
      (continuous_outer.measurable.comp (measurable.sub (ms.comp measurable_fst))).stronglyMeasurable
    have c : Z = fun y => h ^ 2 • ∫ s, outer (gbar y s - score y) ∂ρ := funext fun y => by rw [Zc, covMatrix, unbiased]
    rw [c]; exact this.integral_prod_right.measurable.const_smul (h ^ 2)
  have mP : Measurable fun y => Ring.inverse (1 + (1 / 4 : ℝ) • Z y) := by
    refine measurable_comp_of_continuousOn (f := Ring.inverse) (s := {x | IsUnit x}) (fun x hx => ?_)
      ((mZ.const_smul (1 / 4 : ℝ)).const_add 1) fun y => ?_
    · obtain ⟨u, rfl⟩ := hx
      exact (NormedRing.inverse_continuousAt u).continuousWithinAt
    · have h1 : P y * (1 + (1 / 4 : ℝ) • Z y) = 1 := by ext x; exact (D y).inv x
      have h2 : (1 + (1 / 4 : ℝ) • Z y) * P y = 1 := by ext x; exact (D y).inv' x
      exact ⟨⟨_, P y, h2, h1⟩, rfl⟩
  have mK : Measurable fun y => balancedDamping (Z y) := ((mZ.const_smul (1 / 4 : ℝ)).const_sub 1).mul mP
  have mR : Measurable fun y => squareRoot (1 - balancedDamping (Z y) ^ 2) :=
    measurable_comp_of_continuousOn squareRoot_continuous ((mK.pow_const 2).const_sub 1) fun y =>
      ⟨root_arg_sym (D y), root_arg_nonneg (D y)⟩
  have mm : Measurable fun q : State E × (Ω × E) => mid h q.1 := by unfold mid; fun_prop
  have mm' : Measurable fun q : State E × (E × E) => mid h q.1 := by unfold mid; fun_prop
  have mF : Measurable fun q : State E × (Ω × E) => balancedStep h γ Z gbar q.1 q.2 := by
    refine driftRefresh_measurable mm (measurable_apply (mP.comp mm) (Measurable.add ?_ (Measurable.const_smul ?_ h)))
      (measurable_snd.comp measurable_snd)
    · exact measurable_apply (((mZ.comp mm).const_smul (1 / 4 : ℝ)).const_sub 1) (measurable_snd.comp measurable_fst)
    · exact measurable.comp (mm.prodMk (measurable_fst.comp measurable_snd))
  have mG : Measurable fun q : State E × (E × E) => fullScoreStep h γ Z score q.1 q.2 := by
    have half : Measurable fun q : State E × (E × E) => (h / 2) • score (mid h q.1) := (ms.comp mm').const_smul _
    refine driftRefresh_measurable mm' (Measurable.add (Measurable.add (measurable_apply (mK.comp mm') (Measurable.add ?_ half))
      (measurable_apply (mR.comp mm') ?_)) half) (measurable_snd.comp measurable_snd)
    · exact measurable_snd.comp measurable_fst
    · exact measurable_fst.comp measurable_snd
  -- the steps have the same distribution from every state, and so have the chains
  refine path_law_congr mF mG (fun z => ?_) start
  obtain ⟨y, hy⟩ : ∃ y, y = mid h z := ⟨_, rfl⟩
  have mD : Measurable fun q : E × E => driftRefresh h γ y q.1 q.2 := driftRefresh_measurable measurable_const measurable_fst measurable_snd
  have mk : Measurable fun s => balancedKick h (Z y) (gbar y s) z.2 := by
    unfold balancedKick; have := my y; fun_prop
  have mt : Measurable fun ξ => threeMoves h (Z y) (score y) z.2 ξ := by unfold threeMoves; fun_prop
  have e1 : balancedStep h γ Z gbar z = (fun q : E × E => driftRefresh h γ y q.1 q.2) ∘
      Prod.map (fun s => balancedKick h (Z y) (gbar y s) z.2) id := by funext u; rw [hy]; rfl
  have e2 : fullScoreStep h γ Z score z = (fun q : E × E => driftRefresh h γ y q.1 q.2) ∘
      Prod.map (fun ξ => threeMoves h (Z y) (score y) z.2 ξ) id := by funext u; rw [hy]; rfl
  rw [e1, e2, ← Measure.map_map mD (mk.prodMap measurable_id), ← Measure.map_map mD (mt.prodMap measurable_id),
    ← Measure.map_prod_map _ _ mk measurable_id, ← Measure.map_prod_map _ _ mt measurable_id, kick y z.2]

end RTS.Paper.Thermostat
