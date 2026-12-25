import RTS.Collapse.RankTwoThree.StrongScoreModel
import RTS.Collapse.RankTwoThree.VanishingErrorTests
import RTS.Collapse.RankTwoThree.CollapseRankThreeSemigroup

/-!
# Collapse for noise of rank `k ≥ 3` and an unbounded data score (paper: `res:collapse-three`)

Both potentials satisfy `m |y|² ≤ -y·s(x₀ + y)` and `|Ds| ≤ M`, as Gaussian factors do (`RankStrongGen.Model`). If
`γ_𝓜 ≥ 10⁵ (k (M / m)²)² √(c M)`, then every finite law that the generator annihilates is carried by `𝓜` (`collapse`), and so is every weak limit
of stationary laws of the chain (`collapse_limit`). `RankStrongSemigroup` has the limit semigroup and the Gaussian example.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace RTS.RankStrongCollapse

open Sampler AnisoKick AnisoGenerator AnisoStationary AnisoInvariance AnisoForm AnisoCollapse AnisoIso AnisoModes
  AnisoTransverse AnisoCarried RankStrongReal RankStrongStar RankStrongFactor RankStrongGen RankStrongTest RankStrongModel RankFamily

section real
variable {U δ β e a : ℝ}

/-- The factor in front of `U` for `V = U + δ` is at least its value for `δ = 1`. -/
theorem factor_low (U0 : 0 ≤ U) (δ0 : 0 < δ) (δ1 : δ ≤ 1) (β0 : 0 ≤ β) (β1 : β ≤ 1) (e0 : 0 ≤ e) :
    ((1 + (U + 1) ^ β * (1 + e)) ^ 2)⁻¹ * (U + 1) ^ (β - 1) ≤ ((1 + (U + δ) ^ β * (1 + e)) ^ 2)⁻¹ * (U + δ) ^ (β - 1) := by
  have V0 : 0 < U + δ := by linarith
  have h1 : (U + δ) ^ β ≤ (U + 1) ^ β := Real.rpow_le_rpow V0.le (by linarith) β0
  have h2 : (U + 1) ^ (β - 1) ≤ (U + δ) ^ (β - 1) := Real.rpow_le_rpow_of_nonpos V0 (by linarith) (by linarith)
  have p : 0 ≤ (U + δ) ^ β := Real.rpow_nonneg V0.le _
  have h3 : (1 + (U + δ) ^ β * (1 + e)) ^ 2 ≤ (1 + (U + 1) ^ β * (1 + e)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by have := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ 1 + e); linarith) 2
  exact mul_le_mul (inv_anti₀ (by positivity) h3) h2 (Real.rpow_nonneg (by linarith) _) (by positivity)

/-- The error is bounded and tends to zero with `δ`. -/
theorem error_le (U0 : 0 ≤ U) (δ0 : 0 < δ) (β1 : β ≤ 1) (e0 : 0 ≤ e) :
    ((1 + (U + δ) ^ β * (1 + e)) ^ 2)⁻¹ * ((U + δ) ^ (β - 1) * ((1 + e) * δ)) ≤ 1 ∧
      ((1 + (U + δ) ^ β * (1 + e)) ^ 2)⁻¹ * ((U + δ) ^ (β - 1) * ((1 + e) * δ)) ≤ δ ^ β * (1 + e) := by
  have V0 : 0 < U + δ := by linarith
  have p : 0 < (U + δ) ^ β := Real.rpow_pos_of_pos V0 _
  have p1 : 0 < (U + δ) ^ (β - 1) := Real.rpow_pos_of_pos V0 _
  have h1 : (U + δ) ^ (β - 1) * δ ≤ (U + δ) ^ β := by
    rw [Real.rpow_sub_one V0.ne', div_mul_eq_mul_div, div_le_iff₀ V0]
    exact mul_le_mul_of_nonneg_left (by linarith) p.le
  have h2 : (U + δ) ^ (β - 1) * δ ≤ δ ^ β := by
    have h3 := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos δ0 (by linarith : δ ≤ U + δ) (by linarith : β - 1 ≤ 0)) δ0.le
    rwa [Real.rpow_sub_one δ0.ne' β, div_mul_cancel₀ _ δ0.ne'] at h3
  obtain ⟨f, hf⟩ : ∃ f, f = (U + δ) ^ β * (1 + e) := ⟨_, rfl⟩
  have f0 : 0 ≤ f := by rw [hf]; positivity
  rw [← hf]
  have g1 : 1 ≤ (1 + f) ^ 2 := by nlinarith
  constructor
  · rw [inv_mul_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ 1 + e)
    nlinarith
  · have h4 := mul_le_mul_of_nonneg_right h2 (by linarith : 0 ≤ 1 + e)
    refine le_trans ?_ h4
    refine (mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ g1)).trans (le_of_eq (by ring))

end real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {V : Submodule ℝ E} {Ld : V → ℝ} {sd : V → V} {xd : V} {Ln : Vᗮ → ℝ} {sn : Vᗮ → Vᗮ} {x₀ : Vᗮ} {c τ r m M : ℝ}

/-- **`res:collapse-three` for `k ≥ 3` and strong noise, unbounded data score.** -/
theorem collapse (H : Model V Ld sd xd Ln sn x₀ c τ r m M) {μ : Measure (Phase E)} [IsFiniteMeasure μ]
    (h : ∀ f : E × E → ℝ, ContDiff ℝ 3 f → HasCompactSupport f →
      ∫ z, gen (1 / 2) c τ (score V sd sn) (fun _ => r • V.starProjection) f (up z) ∂μ = 0) : ∀ᵐ z ∂μ, z ∈ man V sn := by
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = Module.finrank ℝ V := ⟨_, rfl⟩
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = M / m := ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε, ε = qe c τ r M := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = ε ^ 2 / 360 := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = ε ^ 2 / 360 * (ε ^ 2 / (8 * (k * Λ ^ 2))) / 2 := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : Phase E → ℝ, U = fun z => fU V c τ r sd Ln sn x₀ (up z) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : Phase E → ℝ, e = fun z => eta k Λ ε * Real.exp (1 / 48 * fΨ V c τ r Ld sd xd Ln sn x₀ (up z)) := ⟨_, rfl⟩
  have γ0 := H.γ0
  have pt := fun z => by have h := H.pt z; rw [← hk, ← hΛ, ← hε] at h; exact h
  -- the estimate at a point
  have low : ∀ z : Phase E, (k * qPn V c Ln x₀ z.1 + qd Vᗮ (z.2 : E)) / 4 ≤ U z ∧ ∀ δ, 0 < δ →
      rate c τ r * (((1 + (U z + δ) ^ β * (1 + e z)) ^ 2)⁻¹ * ((U z + δ) ^ (β - 1) * ((1 + e z) * (g * U z - δ)))) ≤
      gen (1 / 2) c τ (score V sd sn) (fun _ => r • V.starProjection)
        (tst β δ (eta k Λ ε) (fU V c τ r sd Ln sn x₀) (fΨ V c τ r Ld sd xd Ln sn x₀)) (up z) := fun z => by
    have key := fun δ (δ0 : 0 < δ) => RankStrongModel.lower H z hk hΛ hε rfl rfl rfl rfl rfl rfl δ0
    obtain ⟨a1, a2, a3, -⟩ := key 1 one_pos
    have b1 : U z = _ := (congrFun hU z).trans a1
    have b2 : e z = _ := (congrFun he z).trans (by rw [show up z = (z.1, (z.2 : E)) from rfl, a2])
    rw [b1, b2]
    refine ⟨a3, fun δ δ0 => ?_⟩
    obtain ⟨-, -, -, a4⟩ := key δ δ0
    rw [hβ, hg]; exact a4
  by_cases ne : Nonempty (Phase E)
  swap
  · exact .of_forall fun z => absurd ⟨z⟩ ne
  obtain ⟨z₁⟩ := ne
  have ε0 := (pt z₁).ε0
  have k3 := (pt z₁).hk
  have y3 := (pt z₁).y3
  have ε1 : ε ≤ 1 := by have := (pt z₁).eps.2.1; linarith
  have β0 : 0 < β := by rw [hβ]; positivity
  have β1 : β ≤ 1 := by rw [hβ]; nlinarith
  have g0 : 0 < g := by rw [hg]; positivity
  have η0 : 0 < eta k Λ ε := by
    have : 0 < k - 1 := by linarith
    rw [eta]; positivity
  have U0 : ∀ z, 0 ≤ U z := fun z => le_trans (by have := (pt z).pn0; have := (pt z).b0; positivity) (low z).1
  have e0 : ∀ z, 0 ≤ e z := fun z => by rw [he]; positivity
  have cU : Continuous U := by rw [hU]; exact (contDiff_fU H).continuous.comp continuous_up
  have cΨ : Continuous fun z : Phase E => fΨ V c τ r Ld sd xd Ln sn x₀ (up z) := (contDiff_fΨ H).continuous.comp continuous_up
  have ce : Continuous e := by rw [he]; exact continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul cΨ))
  have cr : ∀ δ : ℝ, 0 < δ → ∀ p : ℝ, Continuous fun z => (U z + δ) ^ p := fun δ δ0 p => by
    refine Continuous.rpow_const (f := fun z => U z + δ) (cU.fun_add continuous_const) fun z => Or.inl ?_
    have := U0 z
    positivity
  have ci : ∀ δ : ℝ, 0 < δ → Continuous fun z => ((1 + (U z + δ) ^ β * (1 + e z)) ^ 2)⁻¹ := fun δ δ0 => by
    have h2 : Continuous fun z => 1 + e z := continuous_const.fun_add ce
    have h3 : Continuous fun z => 1 + (U z + δ) ^ β * (1 + e z) := continuous_const.fun_add ((cr δ δ0 β).fun_mul h2)
    refine Continuous.fun_inv₀ (h3.fun_pow 2) fun z => ?_
    have : 0 ≤ (U z + δ) ^ β := Real.rpow_nonneg (by linarith [U0 z]) _
    have := e0 z
    positivity
  have cp : ∀ δ : ℝ, 0 < δ → ∀ F : Phase E → ℝ, Continuous F → Continuous fun z =>
      rate c τ r * (((1 + (U z + δ) ^ β * (1 + e z)) ^ 2)⁻¹ * ((U z + δ) ^ (β - 1) * ((1 + e z) * F z))) := fun δ δ0 F cF =>
    continuous_const.fun_mul ((ci δ δ0).fun_mul ((cr δ δ0 (β - 1)).fun_mul ((continuous_const.fun_add ce).fun_mul cF)))
  have cs : Continuous (score V sd sn) := (contDiff_score H.sd3 H.sn3).continuous
  have d0 : ∀ i : ℕ, (0 : ℝ) < 1 / ((i : ℝ) + 1) := fun i => by positivity
  have d1 : ∀ i : ℕ, 1 / ((i : ℝ) + 1) ≤ 1 := fun i => by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  have key := null_of_family (lam := 1 / 2) (c := c) (τ := τ) cs (continuous_const (y := r • V.starProjection)) h
    (W := fun z => rate c τ r * (((1 + (U z + 1) ^ β * (1 + e z)) ^ 2)⁻¹ * ((U z + 1) ^ (β - 1) * ((1 + e z) * (g * U z)))))
    (cp 1 one_pos (fun z => g * U z) (continuous_const.fun_mul cU))
    (fun z => by
      have := U0 z; have := e0 z
      have : 0 ≤ (U z + 1) ^ (β - 1) := Real.rpow_nonneg (by linarith) _
      positivity)
    (e := fun i z => rate c τ r * (((1 + (U z + 1 / ((i : ℝ) + 1)) ^ β * (1 + e z)) ^ 2)⁻¹ *
      ((U z + 1 / ((i : ℝ) + 1)) ^ (β - 1) * ((1 + e z) * (1 / ((i : ℝ) + 1))))))
    (fun i => cp _ (d0 i) (fun _ => 1 / ((i : ℝ) + 1)) continuous_const)
    (fun i z => by
      have := U0 z; have := e0 z; have := d0 i
      have : 0 ≤ (U z + 1 / ((i : ℝ) + 1)) ^ (β - 1) := Real.rpow_nonneg (by linarith) _
      positivity)
    (D := rate c τ r * 1) (fun i z => mul_le_mul_of_nonneg_left (error_le (U0 z) (d0 i) β1 (e0 z)).1 γ0.le)
    (fun z => by
      have t1 : Tendsto (fun i : ℕ => rate c τ r * ((1 / ((i : ℝ) + 1)) ^ β * (1 + e z))) atTop (𝓝 (rate c τ r * ((0 : ℝ) ^ β * (1 + e z)))) :=
        ((tendsto_one_div_add_atTop_nhds_zero_nat.rpow_const (Or.inr β0.le)).mul_const _).const_mul _
      rw [Real.zero_rpow β0.ne', zero_mul, mul_zero] at t1
      refine squeeze_zero (fun i => ?_) (fun i => mul_le_mul_of_nonneg_left (error_le (U0 z) (d0 i) β1 (e0 z)).2 γ0.le) t1
      have := U0 z; have := e0 z; have := d0 i
      have : 0 ≤ (U z + 1 / ((i : ℝ) + 1)) ^ (β - 1) := Real.rpow_nonneg (by linarith) _
      positivity)
    fun i => ⟨tst β (1 / ((i : ℝ) + 1)) (eta k Λ ε) (fU V c τ r sd Ln sn x₀) (fΨ V c τ r Ld sd xd Ln sn x₀),
      contDiff_tst (d0 i) η0.le (contDiff_fU H) (contDiff_fΨ H), ⟨1, fun z => tst_bound (d0 i) η0.le _ _ _⟩, fun z => by
        refine le_trans ?_ ((low z).2 _ (d0 i))
        have h1 := factor_low (U0 z) (d0 i) (d1 i) β0.le β1 (e0 z)
        have h2 := mul_le_mul_of_nonneg_right h1 (by have := U0 z; have := e0 z; positivity : 0 ≤ (1 + e z) * (g * U z))
        have h3 := mul_le_mul_of_nonneg_left h2 γ0.le
        linarith⟩
  filter_upwards [key] with z hz
  have h1 := U0 z
  have h2 := e0 z
  have p1 : 0 < (U z + 1) ^ (β - 1) := Real.rpow_pos_of_pos (by linarith) _
  have p2 : 0 ≤ (U z + 1) ^ β := Real.rpow_nonneg (by linarith) _
  have p3 : 0 < rate c τ r * (((1 + (U z + 1) ^ β * (1 + e z)) ^ 2)⁻¹ * ((U z + 1) ^ (β - 1) * ((1 + e z) * g))) := by positivity
  have h3 : U z = 0 := by
    have h5 : rate c τ r * (((1 + (U z + 1) ^ β * (1 + e z)) ^ 2)⁻¹ * ((U z + 1) ^ (β - 1) * ((1 + e z) * g))) * U z = 0 :=
      Eq.trans (by ring) hz
    exact (mul_eq_zero.mp h5).resolve_left p3.ne'
  have h4 := (low z).1
  rw [h3] at h4
  have b0 := (pt z).b0
  have n0 := (pt z).pn0
  have kp : 0 ≤ k * qPn V c Ln x₀ z.1 := mul_nonneg (by linarith) n0
  have b1 : qd Vᗮ (z.2 : E) = 0 := by linarith
  have n1 : qPn V c Ln x₀ z.1 = 0 := by
    have : k * qPn V c Ln x₀ z.1 = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left (by linarith)
  constructor
  · rw [qd_eq] at b1
    have h5 : Vᗮ.starProjection (z.2 : E) = 0 := norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp b1)
    have h6 := Submodule.starProjection_add_starProjection_orthogonal (K := V) (z.2 : E)
    rw [h5, add_zero] at h6
    rw [← h6]; exact (V.orthogonalProjectionOnto _).2
  · have h5 := (pt z).n1
    rw [n1, mul_zero] at h5
    have h6 : qSn V c τ r sn z.1 = 0 := pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h5 (sq_nonneg _))
    rw [qSn] at h6
    have h7 := (mul_eq_zero.mp h6).resolve_left (div_pos H.c0 γ0).ne'
    exact norm_eq_zero.mp ((norm_em sn z.1).symm.trans h7)

/-- The same for weak limits of stationary laws of the chain as the step size tends to zero. -/
theorem collapse_limit (H : Model V Ld sd xd Ln sn x₀ c τ r m M) {ι : Type*} {l : Filter ι} [NeBot l] {h : ι → ℝ}
    (h0 : ∀ᶠ i in l, 0 < h i) (hl : Tendsto h l (𝓝 0)) {μ : ι → ProbabilityMeasure (Phase E)} {ν : ProbabilityMeasure (Phase E)}
    (st : ∀ᶠ i in l, Stat (step KK (score V sd sn) (fun _ => r • V.starProjection) c τ (h i))
      (μ i : Measure (Phase E))) (lim : Tendsto μ l (𝓝 ν)) : ∀ᵐ z ∂(ν : Measure (Phase E)), z ∈ man V sn :=
  collapse H fun _ hf kf => weak_limit measurable_KK shear_KK (contDiff_score H.sd3 H.sn3).continuous continuous_const c τ h0 hl st lim hf kf

end RTS.RankStrongCollapse
