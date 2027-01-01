import RTS.Paper.RayTracer.Lemmas
import RTS.Concentration.Coordinates.CoordinatesToLangevin
import RTS.Concentration.FixedStep.OrbitRadiusExpansion

/-!
# The normal law of a coordinate at a fixed step

This file contains steps of the proof of `prop:temperatures` (`Temperatures.lean`). For `D → ∞` at a fixed step the pair `(x·w, v·w)` follows a linear chain with
normal input. The variance of the part of the input that comes from the gradient noise is multiplied by the noise share `c = w·Cw`, and the variance of the part that
comes from the refresh is not. The covariance matrix `Σ` of the stationary law solves the linear equation `Σ = M Σ Mᵀ + N Nᵀ`, so it is affine in `c`.

**Where to look.** `normalPair S` is the normal distribution of a pair with the covariance matrix `S`, `covariance_affine` is the affine formula, and `shares` collects
the facts for all small steps.
-/

open MeasureTheory ProbabilityTheory Real Filter Topology Matrix
open scoped RealInnerProductSpace ENNReal

namespace RTS.Paper.RayTracer

/-- **The normal distribution of a pair** with the mean zero and the covariance matrix `S`. -/
noncomputable def normalPair (S : Matrix (Fin 2) (Fin 2) ℝ) : ProbabilityMeasure (ℝ × ℝ) :=
  ⟨(multivariateGaussian 0 S).map fun w => (w 0, w 1), (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance⟩

/-! ### Normal pairs -/

section Normal

/-- The normal law of the archive for a linear map `b` of standard normal numbers is the normal law with the covariance `b bᵀ`. -/
theorem block_eq {r : ℕ} (b : Matrix (Fin 2) (Fin r) ℝ) :
    (LinearLaw.block ℝ b).map (fun z => WithLp.toLp 2 z) = multivariateGaussian 0 (b * bᵀ) := by
  have ps : (b * bᵀ).PosSemidef := by
    have := Matrix.posSemidef_self_mul_conjTranspose b
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have m : Measurable fun z : Fin 2 → ℝ => WithLp.toLp 2 z := by fun_prop
  have : IsProbabilityMeasure ((LinearLaw.block ℝ b).map fun z => WithLp.toLp 2 z) := (Measure.isProbabilityMeasure_map_iff m.aemeasurable).mpr inferInstance
  refine Measure.ext_of_charFun (funext fun t => ?_)
  let L : StrongDual ℝ (Fin 2 → ℝ) := ∑ i, t i • ContinuousLinearMap.proj i
  have hL : ∀ z, L z = ∑ i, t i * z i := fun z => by simp [L]
  have hr : ∀ i, LinearLaw.rep L i = t i := fun i => by
    have h : ⟪LinearLaw.rep L i, (1 : ℝ)⟫ = L (Pi.single i 1) := by
      rw [LinearLaw.rep, InnerProductSpace.toDual_symm_apply]; rfl
    rw [hL] at h
    simpa [Pi.single_apply] using h
  have e : charFun ((LinearLaw.block ℝ b).map fun z => WithLp.toLp 2 z) t = charFunDual (LinearLaw.block ℝ b) L := by
    rw [charFun_apply, integral_map m.aemeasurable (by fun_prop), charFunDual_apply]
    refine integral_congr_ae (.of_forall fun z => ?_)
    beta_reduce
    rw [hL, PiLp.inner_apply]
    congr 3
  rw [e, LinearLaw.charFunDual_block, charFun_multivariateGaussian ps]
  simp only [hr, inner_zero_right]
  congr 1
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  ring

theorem normalPair_block {r : ℕ} (b : Matrix (Fin 2) (Fin r) ℝ) :
    (LinearLaw.block ℝ b).map (fun z => (z 0, z 1)) = (normalPair (b * bᵀ) : Measure (ℝ × ℝ)) := by
  change _ = (multivariateGaussian 0 (b * bᵀ)).map fun w => (w 0, w 1)
  rw [← block_eq, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- Normal pairs converge if their covariance matrices converge. -/
theorem normalPair_tendsto {S : ℕ → Matrix (Fin 2) (Fin 2) ℝ} {S₀ : Matrix (Fin 2) (Fin 2) ℝ} (h : ∀ j, (S j).PosSemidef) (h0 : S₀.PosSemidef)
    (hl : Tendsto S atTop (𝓝 S₀)) : Tendsto (fun j => normalPair (S j)) atTop (𝓝 (normalPair S₀)) := by
  let G : Matrix (Fin 2) (Fin 2) ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)) := fun S => ⟨multivariateGaussian 0 S, inferInstance⟩
  have k : Tendsto (fun j => G (S j)) atTop (𝓝 (G S₀)) := by
    refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr fun t => ?_
    simp only [G, ProbabilityMeasure.coe_mk, charFun_multivariateGaussian (h _), charFun_multivariateGaussian h0]
    refine (Complex.continuous_exp.tendsto _).comp (tendsto_const_nhds.sub (Tendsto.div_const ?_ _))
    refine (Complex.continuous_ofReal.tendsto _).comp ?_
    have c : Continuous fun S : Matrix (Fin 2) (Fin 2) ℝ => t ⬝ᵥ S *ᵥ t := by fun_prop
    exact (c.tendsto _).comp hl
  exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ k (f := fun w : EuclideanSpace ℝ (Fin 2) => (w 0, w 1)) (by fun_prop)

end Normal

/-! ### The stationary covariance of the linear chain -/

section Covariance

open LimitLinear

variable {h σ T R : ℝ}

/-- Powers of a stable matrix go to zero. -/
theorem pow_zero_of {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : ∀ z ∈ spectrum ℂ (A.map ((↑) : ℝ → ℂ)), ‖z‖ < 1) : Tendsto (fun k => A ^ k) atTop (𝓝 0) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  have k := (tendsto_pi_nhds.mp (LinearLaw.act_tendsto hA (Pi.single j (1 : ℝ)))) i
  refine k.congr fun n => ?_
  rw [LinearLaw.act_pow, LinearLaw.act_apply]
  simp [Pi.single_apply]

/-- The equation `X = A X Aᵀ` with a stable matrix `A` has only the solution zero. -/
theorem fixed_zero {A X : Matrix (Fin 2) (Fin 2) ℝ} (hA : ∀ z ∈ spectrum ℂ (A.map ((↑) : ℝ → ℂ)), ‖z‖ < 1) (hX : A * X * Aᵀ = X) : X = 0 := by
  have it : ∀ k : ℕ, A ^ k * X * (A ^ k)ᵀ = X := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Matrix.transpose_mul]
      calc A ^ k * A * X * (Aᵀ * (A ^ k)ᵀ) = A ^ k * (A * X * Aᵀ) * (A ^ k)ᵀ := by simp only [Matrix.mul_assoc]
        _ = X := by rw [hX, ih]
  have l := pow_zero_of hA
  have l2 : Tendsto (fun k : ℕ => A ^ k * X * (A ^ k)ᵀ) atTop (𝓝 (0 * X * 0ᵀ)) :=
    (l.mul_const X).mul ((Continuous.matrix_transpose continuous_id).tendsto _ |>.comp l)
  simp only [it, Matrix.zero_mul] at l2
  exact tendsto_nhds_unique tendsto_const_nhds l2

/-- The input splits into the part of the gradient noise and the part of the refresh. -/
theorem noise_affine (s : ℝ) : N h σ T R s * (N h σ T R s)ᵀ =
    s ^ 2 • (N h σ T R 1 * (N h σ T R 1)ᵀ) + (1 - s ^ 2) • (N h σ T R 0 * (N h σ T R 0)ᵀ) := by
  simp only [N, transpose_two, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- **The stationary covariance is affine in the noise share** `c = s²`: it is `c` times the covariance for isotropic noise plus `1 - c` times the covariance `S`
without gradient noise in this direction. -/
theorem covariance_affine (hs : ∀ z ∈ spectrum ℂ ((M h σ T R).map ((↑) : ℝ → ℂ)), ‖z‖ < 1) {I S X : Matrix (Fin 2) (Fin 2) ℝ} (s : ℝ)
    (hI : M h σ T R * I * (M h σ T R)ᵀ + N h σ T R 1 * (N h σ T R 1)ᵀ = I) (hS : M h σ T R * S * (M h σ T R)ᵀ + N h σ T R 0 * (N h σ T R 0)ᵀ = S)
    (hX : M h σ T R * X * (M h σ T R)ᵀ + N h σ T R s * (N h σ T R s)ᵀ = X) : X = s ^ 2 • I + (1 - s ^ 2) • S := by
  refine sub_eq_zero.mp (fixed_zero hs ?_)
  rw [noise_affine] at hX
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  nth_rewrite 2 [← hX, ← hI, ← hS]
  module

end Covariance

/-! ### All small steps -/

section Shares

open LimitLinear
open NoisyStep (Fl)

variable {γn γr : ℝ}

/-- The covariance matrix `c diag(R, 1) + (1 - c) S` of a pair with the noise share `c`. -/
noncomputable def pairCov (R : ℝ) (S : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := c • Matrix.diagonal ![R, 1] + (1 - c) • S

/-- The facts about the step `h` with the size `σ` of the errors: the radius `R`, the covariance `S` without gradient noise, and the stationary laws for all noise
shares. -/
structure AtStep (γr h σ R : ℝ) (S : Matrix (Fin 2) (Fin 2) ℝ) : Prop where
  pos : 0 < R
  orbit : Fl h σ (2 * γr * h) (R, 0) = (R, 0)
  law : ∀ s, ∃ (r : ℕ) (b : Matrix (Fin 2) (Fin r) ℝ), b * bᵀ = pairCov R S (s ^ 2) ∧
    M h σ (2 * γr * h) R * (b * bᵀ) * (M h σ (2 * γr * h) R)ᵀ + N h σ (2 * γr * h) R s * (N h σ (2 * γr * h) R s)ᵀ = b * bᵀ ∧
    CoordPath.Stat (CoordChain.nx h σ (2 * γr * h) R s) CoordChain.γ2 (LinearLaw.block ℝ b)
  quiet : γr = 0 → S = 0

theorem AtStep.posSemidef {h σ R : ℝ} {S : Matrix (Fin 2) (Fin 2) ℝ} (H : AtStep γr h σ R S) {c : ℝ} (hc : 0 ≤ c) : (pairCov R S c).PosSemidef := by
  obtain ⟨r, b, e, -, -⟩ := H.law √c
  rw [sq_sqrt hc] at e
  have := Matrix.posSemidef_self_mul_conjTranspose b
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial, e] at this

/-- **One step.** At a fixed point `R` of the limit map these facts hold with one matrix `S`. -/
theorem atStep {h σ R : ℝ} (h0 : 0 < h) (hσ : 0 < σ) (gr : 0 ≤ γr) (R0 : 0 < R) (fix : Fl h σ (2 * γr * h) (R, 0) = (R, 0)) :
    ∃ S, AtStep γr h σ R S := by
  have hT : 0 ≤ 2 * γr * h := by positivity
  have hs := CoordStable.stable h0 R0 hσ hT fix
  obtain ⟨r₀, b₀, e₀, -⟩ := CoordChain.exists_stat_nx hs 0
  have d : !![R, 0; 0, 1] = Matrix.diagonal ![R, 1] := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  refine ⟨b₀ * b₀ᵀ, R0, fix, fun s => ?_, fun g => ?_⟩
  · obtain ⟨r, b, e, st⟩ := CoordChain.exists_stat_nx hs s
    exact ⟨r, b, covariance_affine hs s (by have := LimitLinear.stationary h0 R0 hσ hT fix; rwa [d] at this) e₀ e, e, st⟩
  · refine fixed_zero hs ?_
    have n0 : N h σ (2 * γr * h) R 0 = 0 := by
      rw [N, g]; ext i j; fin_cases i <;> fin_cases j <;> simp [rf]
    rw [n0, Matrix.zero_mul, add_zero] at e₀
    exact e₀

/-- **All small steps.** The radius is `1 + γ_n h/6 + O(h²)`, and `S` converges to `γ_r/(γ_r + γ_n) I`. -/
theorem shares (gn : 0 < γn) (gr : 0 ≤ γr) : ∃ (h₀ C : ℝ) (R : ℝ → ℝ) (S : ℝ → Matrix (Fin 2) (Fin 2) ℝ), 0 < h₀ ∧
    (∀ h σ, 0 < h → h ≤ h₀ → 0 < σ → noiseFriction σ h = γn → AtStep γr h σ (R h) (S h)) ∧
    (∀ h, 0 < h → h ≤ h₀ → |R h - (1 + γn * h / 6)| ≤ C * h ^ 2) ∧
    ∀ c, 0 ≤ c → Tendsto (fun h => pairCov (R h) (S h) c) (𝓝[>] 0) (𝓝 (((γr + γn * c) / (γr + γn)) • 1)) := by
  obtain ⟨h₁, h10, C₁, C10, H⟩ := AdaptedDistance.halving gn gr
  obtain ⟨h₂, h20, C, -, ser⟩ := NfxRadius.limit_radius gn.le C10
  have sig : ∀ h, 0 < h → 0 < √(2 * γn / h) ∧ √(2 * γn / h) ^ 2 * h = 2 * γn := fun h h0 =>
    ⟨sqrt_pos.mpr (by positivity), by rw [sq_sqrt (by positivity), div_mul_cancel₀ _ h0.ne']⟩
  have ex : ∀ h, ∃ (R : ℝ) (S : Matrix (Fin 2) (Fin 2) ℝ), 0 < h → h ≤ min h₁ h₂ → AtStep γr h √(2 * γn / h) R S ∧ |R - 1| ≤ C₁ * h := fun h => by
    by_cases hh : 0 < h ∧ h ≤ min h₁ h₂
    · obtain ⟨s0, sq⟩ := sig h hh.1
      obtain ⟨R, R0, R1, fix, -⟩ := H h _ (2 * γr * h) hh.1 (hh.2.trans (min_le_left _ _)) s0 sq (mul_nonneg (by positivity) hh.1.le) (.of_level gr hh.1 rfl)
      obtain ⟨S, hS⟩ := atStep hh.1 s0 gr R0 fix
      exact ⟨R, S, fun _ _ => ⟨hS, R1⟩⟩
    · exact ⟨0, 0, fun a b => absurd ⟨a, b⟩ hh⟩
  choose R S A using ex
  refine ⟨min h₁ h₂, C, R, S, lt_min h10 h20, fun h σ h0 hh s0 e => ?_, fun h h0 hh => ?_, fun c c0 => ?_⟩
  · rw [size_of_friction h0 s0.le e]; exact (A h h0 hh).1
  · obtain ⟨a, r1⟩ := A h h0 hh
    exact (ser h _ _ (R h) h0 (hh.trans (min_le_right _ _)) (sig h h0).2 r1 a.orbit).1
  · refine tendsto_of_seq_tendsto fun h hh => ?_
    obtain ⟨h0, hp⟩ := tendsto_nhdsWithin_iff.mp hh
    obtain ⟨J, hJ⟩ := eventually_atTop.mp (hp.and (h0.eventually (ge_mem_nhds (lt_min h10 h20))))
    rw [← tendsto_add_atTop_iff_nat J]
    have a := fun j => A (h (j + J)) (hJ _ (Nat.le_add_left J j)).1 (hJ _ (Nat.le_add_left J j)).2
    have hl : Tendsto (fun j => h (j + J)) atTop (𝓝 0) := (tendsto_add_atTop_iff_nat J).mpr h0
    have sg := fun j => sig (h (j + J)) (hJ _ (Nat.le_add_left J j)).1
    have G : LimitLinear.Regime γn γr (fun j => h (j + J)) (fun j => √(2 * γn / h (j + J))) (fun j => 2 * γr * h (j + J)) fun j => R (h (j + J)) := by
      have hp := fun j => (hJ _ (Nat.le_add_left J j)).1
      refine ⟨hp, hl, fun j => (sg j).1, fun j => (sg j).2, fun j => mul_nonneg (by positivity) (le_of_lt (hp j)),
        RefreshFactor.Near.tendsto hp hl fun j => .of_level gr (hp j) rfl, fun j => (a j).1.pos, ?_⟩
      refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) (fun j => (a j).2) ?_)
      simpa using hl.const_mul C₁
    choose r b e1 e2 _ using fun j => (a j).1.law √c
    have L := LangevinLimit.covariance_limit G (by linarith) e2
    have t : LangevinLimit.temp γn γr √c = (γr + γn * c) / (γr + γn) := by rw [LangevinLimit.temp, sq_sqrt c0, mul_comm c, add_comm, add_comm γn]
    simp only [e1, sq_sqrt c0] at L
    rwa [t] at L

end Shares

end RTS.Paper.RayTracer
