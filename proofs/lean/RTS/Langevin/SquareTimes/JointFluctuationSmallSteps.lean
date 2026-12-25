import RTS.Langevin.SquareTimes.JointFluctuationLimit
import RTS.Langevin.RadialOscillator.RadialLimitSmallSteps
import RTS.Concentration.GeneralCovariance.FixedPointRate

/-!
# The linear recursion for small steps (ray tracer paper, online appendix, lemma on the linear recursion, part (ii))

The parameters are those of the paper, `σ² h = 2 γ_n` and `ν² D = 2 γ_r h`, and `R = R(h)` is the radius of the fixed point.

* `block_one`, `noise_one`: the blocks of `J_h` and `N_h` for the pair of the radius.
* `block_two`, `noise_two`: the blocks for the pair of a fixed direction.
* `radius_block`: the block of `J_h` for the pair of the radius is the derivative of the map `F_h` of `(R, Q)` at its fixed point.
* `small_steps`: `(J_h - I)/h` and `N_h/h` converge as `h → 0`.
* `linear_recursion`: parts (i) and (ii) of the lemma together, for the sampler of the paper.
* `starts_exist`: there are states with vanishing fluctuations in every dimension `D ≥ 16`, so the statement is not empty.
-/

open MeasureTheory Filter Topology Matrix Real ProbabilityTheory
open scoped BoundedContinuousFunction RealInnerProductSpace

namespace RTS.JointFluctuationSmallSteps

open LimitLinear RadiusKick RadiusOscLaw NoisyStep StepMoments StepDrift Sampler JointFluctuationStep

/-- The size `σ` of the noise in the units of the proofs, `σ² h = 2 γ_n`. -/
noncomputable def sg (γn h : ℝ) : ℝ := √(2 * γn / h)

variable {γn γr : ℝ}

theorem sg_pos {h : ℝ} (hγ : 0 < γn) (h0 : 0 < h) : 0 < sg γn h := sqrt_pos.mpr (by positivity)

theorem sg_sq {h : ℝ} (hγ : 0 < γn) (h0 : 0 < h) : sg γn h ^ 2 * h = 2 * γn := by
  rw [sg, sq_sqrt (by positivity)]; field_simp

/-- The refresh multiplies the velocity by `1 - γ_r h + o(h)`. -/
theorem refresh_lim (γr : ℝ) : Tendsto (fun t => (1 - rf (2 * γr * t)) / t) (𝓝[≠] 0) (𝓝 γr) := by
  have a : HasDerivAt (fun t : ℝ => 1 + 2 * γr * t) (2 * γr) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 * γr)).const_add 1
  have b : HasDerivAt (fun t : ℝ => rf (2 * γr * t)) (-γr) 0 := by
    have c := (a.sqrt (by simp)).fun_inv (by simp)
    refine (c.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun t => ?_)
    · simp
    · simp [rf]
  have k := (hasDerivAt_iff_tendsto_slope_zero.mp b).neg
  rw [neg_neg] at k
  refine k.congr fun t => ?_
  have : rf (2 * γr * 0) = 1 := by simp [rf]
  rw [zero_add, this, smul_eq_mul, div_eq_mul_inv]; ring

/-- Steps `h → 0` and radii `R → 1`. -/
structure Steps (γn γr : ℝ) (h R : ℕ → ℝ) : Prop where
  γ0 : 0 < γn
  r0 : 0 ≤ γr
  h_pos : ∀ j, 0 < h j
  h_lim : Tendsto h atTop (𝓝 0)
  R_pos : ∀ j, 0 < R j
  R_lim : Tendsto R atTop (𝓝 1)

section seq

variable {h R : ℕ → ℝ}

/-- Without the refresh, the parameters are those of the limits in the archive. -/
theorem Steps.plain (H : Steps γn γr h R) : LimitLinear.Regime γn 0 h (fun j => sg γn (h j)) (fun _ => 0) R :=
  ⟨H.h_pos, H.h_lim, fun j => sg_pos H.γ0 (H.h_pos j), fun j => sg_sq H.γ0 (H.h_pos j), fun _ => le_rfl, fun j => by simp [rf], H.R_pos,
    H.R_lim⟩

theorem Steps.refresh (H : Steps γn γr h R) : Tendsto (fun j => (1 - rf (2 * γr * h j)) / h j) atTop (𝓝 γr) :=
  (refresh_lim γr).comp (tendsto_nhdsWithin_iff.mpr ⟨H.h_lim, .of_forall fun j => (H.h_pos j).ne'⟩)

theorem Steps.factor (H : Steps γn γr h R) : Tendsto (fun j => rf (2 * γr * h j)) atTop (𝓝 1) := by
  have := (H.refresh.mul H.h_lim).const_sub 1
  rw [mul_zero, sub_zero] at this
  refine this.congr fun j => ?_
  rw [div_mul_cancel₀ _ (H.h_pos j).ne', sub_sub_cancel]

theorem Steps.T0 (H : Steps γn γr h R) (j : ℕ) : 0 ≤ 2 * γr * h j := by
  have := H.r0; have := H.h_pos j; positivity

/-- The block of `J_h` for the pair of the radius. -/
theorem block_one (H : Steps γn γr h R) : Tendsto (fun j => (h j)⁻¹ • (J1 (h j) (sg γn (h j)) (2 * γr * h j) (R j) - 1)) atTop
    (𝓝 !![0, 1; -2, -(γn + γr)]) := by
  obtain ⟨l1, l2, -, -, -⟩ := coeff_limits H.plain
  have hl := H.h_lim
  have lr := H.factor
  have hp : ∀ j, h j ≠ 0 := fun j => (H.h_pos j).ne'
  refine tendsto_two ?_ ?_ ?_ ?_
  · have := l1.mul hl
    refine conv this (by simp) fun j => ?_
    have := hp j
    simp [J1]; field_simp
  · have := ((RadiusOscSmall.cQ_lim H.plain).const_add 1).div_const 2
    refine conv this (by simp) fun j => ?_
    have := hp j
    simp [J1]; field_simp
  · have := (lr.mul l1).const_mul 2
    refine conv this (by simp) fun j => ?_
    have := hp j
    simp [J1]; field_simp
  · have := (lr.mul l2).sub H.refresh
    refine conv this (by simp; ring) fun j => ?_
    have := hp j
    simp [J1]; field_simp; ring

/-- The block of `J_h` for the pair of a fixed direction. -/
theorem block_two (H : Steps γn γr h R) : Tendsto (fun j => (h j)⁻¹ • (M (h j) (sg γn (h j)) (2 * γr * h j) (R j) - 1)) atTop
    (𝓝 !![0, 1; -1, -(γn + γr)]) := by
  obtain ⟨l1, l2, l3, l4⟩ := limits H.plain
  have hl := H.h_lim
  have lr := H.factor
  have hp : ∀ j, h j ≠ 0 := fun j => (H.h_pos j).ne'
  refine tendsto_two ?_ ?_ ?_ ?_
  · have := (l4.div_const 2).neg
    refine conv this (by simp) fun j => ?_
    have := hp j
    simp [M]; field_simp
  · have := ((l3.const_add 1).sub (l4.mul (hl.div_const 2))).div_const 2
    refine conv this (by simp) fun j => ?_
    have := hp j
    simp [M]; field_simp
  · have := (lr.mul l2).neg
    refine conv this (by simp) fun j => ?_
    have := hp j
    simp [M]; field_simp
  · have := ((H.refresh.neg.mul l3).add l1).sub ((lr.mul l4).div_const 2)
    refine conv this (by simp) fun j => ?_
    have := hp j
    simp [M]; field_simp; ring

/-- The square of the root `B1`. -/
theorem B1_sq (h σ T R : ℝ) (hT : 0 ≤ T) (hR : 0 ≤ R) : B1 h σ T R * (B1 h σ T R)ᵀ =
    !![h / 2 * (h / 2) * (sn h σ R * sn h σ R), h / 2 * rf T * (sn h σ R * sn h σ R);
      h / 2 * rf T * (sn h σ R * sn h σ R), rf T ^ 2 * (sn h σ R * sn h σ R) + rf T ^ 2 * (T * R)] := by
  have t2 : √T * √T = T := mul_self_sqrt hT
  have q2 : √R * √R = R := mul_self_sqrt hR
  ext i j
  fin_cases i <;> fin_cases j <;> simp [B1, Matrix.mul_apply, Fin.sum_univ_two] <;>
    first | ring1 | linear_combination rf T ^ 2 * (√R * √R) * t2 + rf T ^ 2 * T * q2

/-- The block of `N_h` for the pair of the radius. -/
theorem noise_one (H : Steps γn γr h R) : Tendsto (fun j => (h j)⁻¹ • (B1 (h j) (sg γn (h j)) (2 * γr * h j) (R j) *
    (B1 (h j) (sg γn (h j)) (2 * γr * h j) (R j))ᵀ)) atTop (𝓝 !![0, 0; 0, 2 * (γn + γr)]) := by
  obtain ⟨-, -, l3, l4, l5⟩ := coeff_limits H.plain
  have hl := H.h_lim
  have lr := H.factor
  have hp : ∀ j, h j ≠ 0 := fun j => (H.h_pos j).ne'
  have ls : Tendsto (fun j => sn (h j) (sg γn (h j)) (R j) * sn (h j) (sg γn (h j)) (R j) / h j) atTop (𝓝 (2 * γn)) := by
    have := (l3.add l4).add (l5.const_mul 2)
    refine conv this (by ring) fun j => ?_
    rw [RadiusOscSmall.sn_sq]; ring
  simp only [fun j => B1_sq (h j) (sg γn (h j)) (2 * γr * h j) (R j) (H.T0 j) (H.R_pos j).le]
  refine tendsto_two ?_ ?_ ?_ ?_
  · have := ((hl.div_const 2).mul (hl.div_const 2)).mul ls
    refine conv this (by simp) fun j => ?_
    simp; ring
  · have := ((hl.div_const 2).mul lr).mul ls
    refine conv this (by simp) fun j => ?_
    simp; ring
  · have := ((hl.div_const 2).mul lr).mul ls
    refine conv this (by simp) fun j => ?_
    simp; ring
  · have := ((lr.pow 2).mul ls).add ((lr.pow 2).mul (H.R_lim.const_mul (2 * γr)))
    refine conv this (by simp; ring) fun j => ?_
    have := hp j
    simp; field_simp

/-- The block of `N_h` for the pair of a fixed direction. -/
theorem noise_two (H : Steps γn γr h R) : Tendsto (fun j => (h j)⁻¹ • (N (h j) (sg γn (h j)) (2 * γr * h j) (R j) 1 *
    (N (h j) (sg γn (h j)) (2 * γr * h j) (R j) 1)ᵀ)) atTop (𝓝 !![0, 0; 0, 2 * (γn + γr)]) := by
  obtain ⟨-, l2, -, -⟩ := limits H.plain
  have hl := H.h_lim
  have lr := H.factor
  have hp : ∀ j, h j ≠ 0 := fun j => (H.h_pos j).ne'
  have lq : Tendsto (fun j => (bv (h j) (sg γn (h j)) (R j) / h j) ^ 2 * (2 * γn)) atTop (𝓝 (2 * γn)) := by
    simpa using (l2.pow 2).mul_const (2 * γn)
  have eq : ∀ j, (bv (h j) (sg γn (h j)) (R j) / h j) ^ 2 * (2 * γn) = (h j)⁻¹ * (bv (h j) (sg γn (h j)) (R j) * sg γn (h j)) ^ 2 :=
    fun j => by
      have := hp j
      rw [← sg_sq H.γ0 (H.h_pos j)]; field_simp
  have en : ∀ j, N (h j) (sg γn (h j)) (2 * γr * h j) (R j) 1 * (N (h j) (sg γn (h j)) (2 * γr * h j) (R j) 1)ᵀ =
      !![(h j / 2) ^ 2 * (bv (h j) (sg γn (h j)) (R j) * sg γn (h j)) ^ 2,
          h j / 2 * rf (2 * γr * h j) * (bv (h j) (sg γn (h j)) (R j) * sg γn (h j)) ^ 2;
         h j / 2 * rf (2 * γr * h j) * (bv (h j) (sg γn (h j)) (R j) * sg γn (h j)) ^ 2,
          rf (2 * γr * h j) ^ 2 * (bv (h j) (sg γn (h j)) (R j) * sg γn (h j)) ^ 2 + (1 - rf (2 * γr * h j) ^ 2)] := fun j => by
    have := Real.mul_self_sqrt (sub_nonneg.mpr (rf_sq (2 * γr * h j) (H.T0 j)))
    rw [N, transpose_two, Matrix.mul_fin_two]
    ext a b
    fin_cases a <;> fin_cases b
    · simp; ring
    · simp; ring
    · simp; ring
    · simp only [Fin.mk_one, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one]; linear_combination this
  simp only [en]
  refine tendsto_two ?_ ?_ ?_ ?_
  · have := ((hl.div_const 2).pow 2).mul lq
    refine conv this (by simp) fun j => ?_
    rw [eq]; simp; ring
  · have := ((hl.div_const 2).mul lr).mul lq
    refine conv this (by simp) fun j => ?_
    rw [eq]; simp; ring
  · have := ((hl.div_const 2).mul lr).mul lq
    refine conv this (by simp) fun j => ?_
    rw [eq]; simp; ring
  · have := ((lr.pow 2).mul lq).add (H.refresh.mul (lr.const_add 1))
    refine conv this (by simp; ring) fun j => ?_
    have h1 := hp j
    rw [eq]; simp; field_simp; ring

/-- Blocks that converge give a convergent matrix. -/
theorem blocks_lim {A B : ℕ → Matrix (Fin 2) (Fin 2) ℝ} {A₀ B₀ : Matrix (Fin 2) (Fin 2) ℝ} (hA : Tendsto A atTop (𝓝 A₀))
    (hB : Tendsto B atTop (𝓝 B₀)) : Tendsto (fun j => blockDiagonal ![A j, B j]) atTop (𝓝 (blockDiagonal ![A₀, B₀])) := by
  have c : Continuous fun A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ => blockDiagonal A := continuous_id.matrix_blockDiagonal
  refine (c.tendsto ![A₀, B₀]).comp (tendsto_pi_nhds.mpr fun k => ?_)
  fin_cases k
  · exact hA
  · exact hB

theorem seq_matrix (H : Steps γn γr h R) : Tendsto (fun j => (h j)⁻¹ • (Jh (h j) (sg γn (h j)) (2 * γr * h j) (R j) - 1)) atTop
    (𝓝 (blockDiagonal ![!![0, 1; -2, -(γn + γr)], !![0, 1; -1, -(γn + γr)]])) := by
  refine (blocks_lim (block_one H) (block_two H)).congr fun j => ?_
  rw [Jh, ← blockDiagonal_one, ← blockDiagonal_sub, ← blockDiagonal_smul]
  congr 1; funext k; fin_cases k <;> rfl

theorem seq_noise (H : Steps γn γr h R) : Tendsto (fun j => (h j)⁻¹ • Nh (h j) (sg γn (h j)) (2 * γr * h j) (R j)) atTop
    (𝓝 (blockDiagonal ![!![0, 0; 0, 2 * (γn + γr)], !![0, 0; 0, 2 * (γn + γr)]])) := by
  refine (blocks_lim (noise_one H) (noise_two H)).congr fun j => ?_
  rw [Nh, ← blockDiagonal_smul]
  congr 1; funext k; fin_cases k <;> rfl

end seq

/-- **The block for the radius is the derivative of the limit map** `F_h` at its fixed point, in the coordinates `(R/2, Q)`. -/
theorem radius_block {h σ T R : ℝ} (h0 : 0 < h) (hσ : 0 < σ) (hR : 0 < R) (fix : Fl h σ T (R, 0) = (R, 0)) :
    ∃ L : ℝ × ℝ →L[ℝ] ℝ × ℝ, HasFDerivAt (Fl h σ T) L (R, 0) ∧
      ∀ r q : ℝ, J1 h σ T R *ᵥ ![r / 2, q] = ![(L (r, q)).1 / 2, (L (r, q)).2] := by
  obtain ⟨K, hK, eK⟩ := total h0 hσ hR (ee_fix h0 fix)
  obtain ⟨A, hA⟩ : ∃ A : ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ × ℝ × ℝ × ℝ, A = (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (0 : ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ × ℝ)) := ⟨_, rfl⟩
  have dA : HasFDerivAt (fun z : ℝ × ℝ => ((z.1, z.2, 0, 0, 1, 1) : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ)) A (R, 0) := by
    rw [hA]; exact hasFDerivAt_fst.prodMk (hasFDerivAt_snd.prodMk (hasFDerivAt_const _ _))
  have k : HasFDerivAt (fun z : ℝ × ℝ => eS h σ (z.1, z.2, 0, 0, 1, 1)) (K.comp A) (R, 0) :=
    HasFDerivAt.comp (g := eS h σ) (R, 0) hK dA
  -- without noise the kick is the limit map
  have ev : (fun z : ℝ × ℝ => LyapunovStep.ee h (σ ^ 2 * h ^ 2) z.1 z.2) =ᶠ[𝓝 (R, 0)] fun z => eS h σ (z.1, z.2, 0, 0, 1, 1) := by
    have c : Continuous fun z : ℝ × ℝ => z.1 - z.2 ^ 2 := by fun_prop
    filter_upwards [(c.tendsto (R, 0)).eventually (lt_mem_nhds (by simpa using hR : (0 : ℝ) < R - 0 ^ 2))] with z hz
    exact (PlanarStep.eD_limit h0 hσ hz.le).symm
  have dk := k.congr_of_eventuallyEq ev
  have f1 := hasFDerivAt_fst (𝕜 := ℝ) (p := ((R, 0) : ℝ × ℝ))
  have f2 := hasFDerivAt_snd (𝕜 := ℝ) (p := ((R, 0) : ℝ × ℝ))
  have D1 : HasFDerivAt (fun z : ℝ × ℝ => LyapunovStep.F1 h (σ ^ 2 * h ^ 2) z.1 z.2) _ (R, 0) :=
    (((f1.add (f2.const_mul h)).add_const (h ^ 2 / 4)).add (dk.const_mul h)).add_const (h ^ 2 / 4)
  have D2 : HasFDerivAt (fun z : ℝ × ℝ => LyapunovStep.F2 h (σ ^ 2 * h ^ 2) (1 / √(1 + T)) z.1 z.2) _ (R, 0) :=
    (dk.add_const (h / 2)).const_mul (1 / √(1 + T))
  have e : ∀ r q : ℝ, K (A (r, q)) = cR h σ R * r + cQ h σ R * q := fun r q => by
    rw [hA]; change K (r, q, 0, 0, 0, 0) = _
    rw [eK]; ring
  obtain ⟨L, hL, l1, l2⟩ : ∃ L : ℝ × ℝ →L[ℝ] ℝ × ℝ, HasFDerivAt (Fl h σ T) L (R, 0) ∧
      (∀ r q, (L (r, q)).1 = r + h * q + h * (cR h σ R * r + cQ h σ R * q)) ∧
        ∀ r q, (L (r, q)).2 = rf T * (cR h σ R * r + cQ h σ R * q) :=
    ⟨_, D1.prodMk D2, fun r q => by rw [← e]; rfl, fun r q => by rw [← e]; rfl⟩
  refine ⟨L, hL, fun r q => ?_⟩
  rw [l1, l2]
  ext i
  fin_cases i <;> simp [J1, mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- **The limits for small steps**, for every radius `R(h) → 1`. -/
theorem small_steps (hγ : 0 < γn) (hr : 0 ≤ γr) {R : ℝ → ℝ} (R0 : ∀ᶠ h in 𝓝[>] 0, 0 < R h) (Rl : Tendsto R (𝓝[>] 0) (𝓝 1)) :
    Tendsto (fun h => h⁻¹ • (Jh h (sg γn h) (2 * γr * h) (R h) - 1)) (𝓝[>] 0)
        (𝓝 (blockDiagonal ![!![0, 1; -2, -(γn + γr)], !![0, 1; -1, -(γn + γr)]])) ∧
      Tendsto (fun h => h⁻¹ • Nh h (sg γn h) (2 * γr * h) (R h)) (𝓝[>] 0)
        (𝓝 (blockDiagonal ![!![0, 0; 0, 2 * (γn + γr)], !![0, 0; 0, 2 * (γn + γr)]])) := by
  have key : ∀ x : ℕ → ℝ, Tendsto x atTop (𝓝[>] 0) → ∃ n, Steps γn γr (fun j => x (j + n)) fun j => R (x (j + n)) := fun x hx => by
    obtain ⟨n, hn⟩ := eventually_atTop.mp ((hx.eventually R0).and (hx.eventually self_mem_nhdsWithin))
    have s := (tendsto_add_atTop_iff_nat n).mpr hx
    exact ⟨n, hγ, hr, fun j => (hn _ (Nat.le_add_left n j)).2, s.mono_right nhdsWithin_le_nhds, fun j => (hn _ (Nat.le_add_left n j)).1,
      Rl.comp s⟩
  constructor
  · refine tendsto_of_seq_tendsto fun x hx => ?_
    obtain ⟨n, S⟩ := key x hx
    exact (tendsto_add_atTop_iff_nat n).mp (seq_matrix S)
  · refine tendsto_of_seq_tendsto fun x hx => ?_
    obtain ⟨n, S⟩ := key x hx
    exact (tendsto_add_atTop_iff_nat n).mp (seq_noise S)

/-- **The linear recursion for the sampler of the paper.** For small `h` the map of `(R, Q)` has a fixed point `(Rs h, 0)`. (i) For every
bound `C` the distribution of `y(s₁) - J_h y(s)` given `s` converges to `N(0, N_h)` as `D → ∞`, uniformly over the unit vectors `e` and the
states with `|y(s)| ≤ C`. (ii) The matrices `(J_h - I)/h` and `N_h/h` converge as `h → 0`. -/
theorem linear_recursion (hγ : 0 < γn) (hr : 0 ≤ γr) : ∃ (h₀ : ℝ) (Rs : ℝ → ℝ), 0 < h₀ ∧ Tendsto Rs (𝓝[>] 0) (𝓝 1) ∧
    (∀ h, 0 < h → h ≤ h₀ → 0 < Rs h ∧ Fl h (sg γn h) (2 * γr * h) (Rs h, 0) = (Rs h, 0) ∧
      ∀ (C : ℝ) (f : R4 →ᵇ ℝ) (ε : ℝ), 0 < ε → ∃ D₀ : ℝ, ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (d κ ν : ℝ), Par E h (sg γn h) (2 * γr * h) d κ ν →
          ν ^ 2 * d ^ 2 = 2 * γr * h → D₀ ≤ d → ∀ e : E, ‖e‖ = 1 → ∀ s : E × Dir E, ‖fluct d (Rs h) e s‖ ≤ C →
            |∫ ω, f (fluct d (Rs h) e (step h (sg γn h) d κ ν s ω) -
                WithLp.toLp 2 (Jh h (sg γn h) (2 * γr * h) (Rs h) *ᵥ (fluct d (Rs h) e s).ofLp)) ∂NL E -
              ∫ z, f z ∂multivariateGaussian 0 (Nh h (sg γn h) (2 * γr * h) (Rs h))| ≤ ε) ∧
    Tendsto (fun h => h⁻¹ • (Jh h (sg γn h) (2 * γr * h) (Rs h) - 1)) (𝓝[>] 0)
      (𝓝 (blockDiagonal ![!![0, 1; -2, -(γn + γr)], !![0, 1; -1, -(γn + γr)]])) ∧
    Tendsto (fun h => h⁻¹ • Nh h (sg γn h) (2 * γr * h) (Rs h)) (𝓝[>] 0)
      (𝓝 (blockDiagonal ![!![0, 0; 0, 2 * (γn + γr)], !![0, 0; 0, 2 * (γn + γr)]])) := by
  obtain ⟨r, h₁, C₁, Rs, r0, r1, h10, h11, C10, Cr, H⟩ := FixedPointRate.limit_map hγ hr
  obtain ⟨h₀, hh⟩ : ∃ h₀, h₀ = min h₁ (1 / (2 * (C₁ + 1))) := ⟨_, rfl⟩
  have h00 : 0 < h₀ := by rw [hh]; positivity
  have b : ∀ h, 0 < h → h ≤ h₀ → |Rs h - 1| ≤ C₁ * h ∧ 0 < Rs h := fun h h0 hle => by
    have k := (H h h0 (hle.trans (by rw [hh]; exact min_le_left _ _))).1
    have k2 : h ≤ 1 / (2 * (C₁ + 1)) := hle.trans (by rw [hh]; exact min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at k2
    refine ⟨k, ?_⟩
    have := (abs_le.mp k).1
    nlinarith
  have ev : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h ∧ h ≤ h₀ := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iic_mem_nhds h00)] with x a b using ⟨a, b⟩
  have Rl : Tendsto Rs (𝓝[>] 0) (𝓝 1) := by
    have l : Tendsto (fun h : ℝ => C₁ * h) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun h : ℝ => C₁ * h) (𝓝 0) (𝓝 (C₁ * 0)) := (continuous_const.mul continuous_id).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ l)
    filter_upwards [ev] with h hx using (b h hx.1 hx.2).1
  obtain ⟨L1, L2⟩ := small_steps hγ hr (ev.mono fun h hx => (b h hx.1 hx.2).2) Rl
  refine ⟨h₀, Rs, h00, Rl, fun h h0 hle => ?_, L1, L2⟩
  have fix := ((H h h0 (hle.trans (by rw [hh]; exact min_le_left _ _))).2.2 (sg γn h) (2 * γr * h) (sg_sq hγ h0)).1
  refine ⟨(b h h0 hle).2, fix, fun C f ε hε => ?_⟩
  obtain ⟨D₀, δ, δ0, K⟩ := JointFluctuationLimit.one_step (b h h0 hle).2 fix C f hε
  exact ⟨D₀, fun E _ _ _ _ _ d κ ν P hν hd e he s hs => K E d κ ν P hd (by rw [hν, sub_self, abs_zero]; exact δ0.le) e he s hs⟩

/-- **The statement is not empty.** In every dimension `D ≥ 16` the parameters exist, and there are a unit vector and a state whose four
fluctuations vanish. -/
theorem starts_exist {h σ T R : ℝ} (h0 : 0 < h) (hσ : 0 < σ) (hT : 0 ≤ T) (hR : 0 ≤ R) {D : ℕ} (hD : 16 ≤ D) : ∃ d κ ν : ℝ, d = √D ∧
    Par (EuclideanSpace ℝ (Fin D)) h σ T d κ ν ∧ ν ^ 2 * d ^ 2 = T ∧
      ∃ (e : EuclideanSpace ℝ (Fin D)) (s : EuclideanSpace ℝ (Fin D) × Dir (EuclideanSpace ℝ (Fin D))), ‖e‖ = 1 ∧ fluct d R e s = 0 := by
  have D0 : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have d0 : 0 < √(D : ℝ) := sqrt_pos.mpr D0
  have e2 : (√T / √(D : ℝ)) ^ 2 * √(D : ℝ) ^ 2 = T := by rw [div_pow, div_mul_cancel₀ _ (by positivity), sq_sqrt hT]
  refine ⟨√D, √(D : ℝ) ^ 2 / (√(D : ℝ) ^ 2 - 1), √T / √D, rfl, ⟨h0, hσ, hT, d0.le, by rw [sq_sqrt D0.le, finrank_euclideanSpace_fin],
    by rw [finrank_euclideanSpace_fin]; exact hD, rfl, by positivity, by rw [e2, sub_self, abs_zero]; exact zero_le_one⟩, e2, ?_⟩
  let b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin D))
  have fr : Module.finrank ℝ (EuclideanSpace ℝ (Fin D)) = D := finrank_euclideanSpace_fin
  let i0 : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin D))) := ⟨0, by omega⟩
  let i1 : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin D))) := ⟨1, by omega⟩
  let i2 : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin D))) := ⟨2, by omega⟩
  have o01 : ⟪b i0, b i1⟫ = 0 := b.orthonormal.2 (by simp [i0, i1])
  have o20 : ⟪b i2, b i0⟫ = 0 := b.orthonormal.2 (by simp [i0, i2])
  have o21 : ⟪b i2, b i1⟫ = 0 := b.orthonormal.2 (by simp [i1, i2])
  refine ⟨b i2, (√R • b i0, ⟨b i1, mem_sphere_zero_iff_norm.mpr (b.orthonormal.1 _)⟩), b.orthonormal.1 _, ?_⟩
  have n0 : ‖√R • b i0‖ ^ 2 = R := by rw [norm_smul, b.orthonormal.1, mul_one, norm_eq_abs, sq_abs, sq_sqrt hR]
  ext ⟨i, j⟩
  fin_cases i <;> fin_cases j
  · change √(D : ℝ) * (‖√R • b i0‖ ^ 2 - R) / 2 = 0
    rw [n0]; ring
  · change √(D : ℝ) * ⟪b i2, √R • b i0⟫ = 0
    rw [inner_smul_right, o20]; ring
  · change √(D : ℝ) * ⟪√R • b i0, b i1⟫ = 0
    rw [real_inner_smul_left, o01]; ring
  · change √(D : ℝ) * ⟪b i2, b i1⟫ = 0
    rw [o21]; ring

end RTS.JointFluctuationSmallSteps
