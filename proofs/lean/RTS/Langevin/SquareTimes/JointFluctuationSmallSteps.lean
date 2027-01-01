import RTS.Langevin.SquareTimes.JointFluctuationLimit
import RTS.Langevin.RadialOscillator.RadialLimitSmallSteps
import RTS.Concentration.GeneralCovariance.FixedPointRate

/-!
# The linear recursion for small steps (ray tracer paper, online appendix, lemma on the linear recursion, part (ii))

The parameters are those of the paper, `σ² h = 2 γ_n` and `ν² D = 2 γ_r h`, and `R = R(h)` is the radius of the fixed point.

* `block_one`, `noise_one`: the blocks of `J_h` and `N_h` for the pair of the radius.
* `LimitLinear.matrix_limit`, `LimitLinear.noise_limit`: the blocks for the pair of a fixed direction.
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

/-- These parameters are in the regime of the limit chain. -/
theorem Steps.regime (H : Steps γn γr h R) : LimitLinear.Regime γn γr h (fun j => sg γn (h j)) (fun j => 2 * γr * h j) R :=
  ⟨H.h_pos, H.h_lim, fun j => sg_pos H.γ0 (H.h_pos j), fun j => sg_sq H.γ0 (H.h_pos j),
    fun j => by have := H.r0; have := H.h_pos j; positivity, RefreshFactor.Near.tendsto H.h_pos H.h_lim fun j => .of_level H.r0 (H.h_pos j) rfl, H.R_pos, H.R_lim⟩

/-- The block of `J_h` for the pair of the radius. It is the matrix `JJ` in the coordinates `(R/2, Q)`. -/
theorem block_one (H : Steps γn γr h R) : Tendsto (fun j => (h j)⁻¹ • (J1 (h j) (sg γn (h j)) (2 * γr * h j) (R j) - 1)) atTop
    (𝓝 !![0, 1; -2, -(γn + γr)]) := by
  have l := LinChainLimit.entry (RadiusOscSmall.J_lim H.regime)
  refine tendsto_two (conv (l 0 0) ?_ fun j => ?_) (conv ((l 0 1).div_const 2) ?_ fun j => ?_) (conv ((l 1 0).const_mul 2) ?_ fun j => ?_)
    (conv (l 1 1) ?_ fun j => ?_) <;> simp [J1, JJ, RadiusOscSmall.AA] <;> ring

/-- The block of `N_h` for the pair of the radius. -/
theorem noise_one (H : Steps γn γr h R) : Tendsto (fun j => (h j)⁻¹ • (B1 (h j) (sg γn (h j)) (2 * γr * h j) (R j) *
    (B1 (h j) (sg γn (h j)) (2 * γr * h j) (R j))ᵀ)) atTop (𝓝 !![0, 0; 0, 2 * (γn + γr)]) := by
  have l := LinChainLimit.entry (RadiusOscSmall.N_lim H.regime)
  refine tendsto_two (conv ((l 0 0).div_const 4) (by simp) fun j => ?_) (conv ((l 0 1).div_const 2) (by simp) fun j => ?_)
    (conv ((l 1 0).div_const 2) (by simp) fun j => ?_) (conv (l 1 1) rfl fun j => rfl) <;>
    simp only [B1, NN, transpose_two, Matrix.mul_fin_two] <;> simp <;> ring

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
  refine (blocks_lim (block_one H) (matrix_limit H.regime)).congr fun j => ?_
  rw [Jh, ← blockDiagonal_one, ← blockDiagonal_sub, ← blockDiagonal_smul]
  congr 1; funext k; fin_cases k <;> rfl

theorem seq_noise (H : Steps γn γr h R) : Tendsto (fun j => (h j)⁻¹ • Nh (h j) (sg γn (h j)) (2 * γr * h j) (R j)) atTop
    (𝓝 (blockDiagonal ![!![0, 0; 0, 2 * (γn + γr)], !![0, 0; 0, 2 * (γn + γr)]])) := by
  refine (blocks_lim (noise_one H) (by simpa using LimitLinear.noise_limit H.regime 1)).congr fun j => ?_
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
