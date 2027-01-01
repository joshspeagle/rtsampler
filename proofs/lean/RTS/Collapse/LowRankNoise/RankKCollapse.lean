import RTS.Collapse.LimitProcess.GeneratorCovarianceForm

/-!
# Collapse under rank-`k` noise (paper: `prop:collapse`)

The target is a product over a subspace `V` and its orthogonal complement, and the noise matrix is
`r P_V`, so that `C = r² P_V`. On the manifold `𝓜` of directions in `V` and vanishing null score, one step
of the chain is, for every step size, one step of the ray tracer on `V` with isotropic noise `r² I`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace RTS.AnisoCollapse

open Sampler AnisoKick AnisoGenerator AnisoStationary AnisoInvariance AnisoForm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (V : Submodule ℝ E)

/-- A direction inside `V` as a direction of `E`. -/
def incl (u : Dir V) : Dir E := ⟨((u : V) : E), mem_sphere_zero_iff_norm.mpr (norm_dir u)⟩

/-- The phase point of `E` over a phase point of `V`, at the null position `x₀`. -/
def emb (x₀ : E) (z : Phase V) : Phase E := (x₀ + ((z.1 : V) : E), incl V z.2)

/-- The same map on pairs of vectors. -/
def embE (x₀ : E) (z : V × V) : E × E := (x₀ + (z.1 : E), (z.2 : E))

theorem KK_incl (w : V) (u : Dir V) : KK (w : E) (incl V u) = incl V (KK w u) := by
  ext
  simp [KK, kick, Z, incl]

variable [FiniteDimensional ℝ E]

/-- The score of the product target: `s_data` at the part in `V` plus `s_null` at the part in `Vᗮ`. -/
noncomputable def score (sd : V → V) (sn : Vᗮ → Vᗮ) (x : E) : E :=
  (sd (V.orthogonalProjectionOnto x) : E) + (sn (Vᗮ.orthogonalProjectionOnto x) : E)

/-- `score` is the score of `π = π_data ⊗ π_null`, that is `- ∇ (L_data (x_data) + L_null (x_null))`. -/
theorem score_grad {Ld : V → ℝ} {Ln : Vᗮ → ℝ} {sd : V → V} {sn : Vᗮ → Vᗮ} (hd : ContDiff ℝ 1 Ld)
    (hn : ContDiff ℝ 1 Ln) (gd : ∀ x w, fderiv ℝ Ld x w = -⟪sd x, w⟫) (gn : ∀ x w, fderiv ℝ Ln x w = -⟪sn x, w⟫)
    (x w : E) : fderiv ℝ (fun x : E => Ld (V.orthogonalProjectionOnto x) + Ln (Vᗮ.orthogonalProjectionOnto x)) x w =
      -⟪score V sd sn x, w⟫ := by
  have h1 := ((hd.differentiable one_ne_zero) (V.orthogonalProjectionOnto x)).hasFDerivAt.comp x
    (V.orthogonalProjectionOnto).hasFDerivAt
  have h2 := ((hn.differentiable one_ne_zero) (Vᗮ.orthogonalProjectionOnto x)).hasFDerivAt.comp x
    (Vᗮ.orthogonalProjectionOnto).hasFDerivAt
  have h3 : fderiv ℝ (fun x : E => Ld (V.orthogonalProjectionOnto x) + Ln (Vᗮ.orthogonalProjectionOnto x)) x = _ :=
    (h1.add h2).fderiv
  rw [h3]
  change fderiv ℝ Ld _ (V.orthogonalProjectionOnto w) + fderiv ℝ Ln _ (Vᗮ.orthogonalProjectionOnto w) = _
  rw [gd, gn, score, inner_add_left, neg_add]
  congr 2
  · exact V.inner_orthogonalProjectionOnto_eq_of_mem_left (sd _) w
  · exact Vᗮ.inner_orthogonalProjectionOnto_eq_of_mem_left (sn _) w

/-- The manifold `𝓜`: no velocity outside `V`, and no null score. -/
def man (sn : Vᗮ → Vᗮ) : Set (Phase E) :=
  {z | (z.2 : E) ∈ V ∧ sn (Vᗮ.orthogonalProjectionOnto z.1) = 0}

variable {V}

theorem proj_data (x₀ : Vᗮ) (v : V) : V.orthogonalProjectionOnto ((x₀ : E) + (v : E)) = v := by
  rw [map_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
    Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal x₀.2, zero_add]

theorem proj_null (x₀ : Vᗮ) (v : V) : Vᗮ.orthogonalProjectionOnto ((x₀ : E) + (v : E)) = x₀ := by
  rw [map_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
    Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal, add_zero]
  exact Submodule.le_orthogonal_orthogonal V v.2

/-- The points of `𝓜` are the phase points over `V` at the null positions with vanishing null score. -/
theorem mem_man {sn : Vᗮ → Vᗮ} {z : Phase E} :
    z ∈ man V sn ↔ ∃ x₀ : Vᗮ, sn x₀ = 0 ∧ ∃ w : Phase V, z = emb V x₀ w := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨Vᗮ.orthogonalProjectionOnto z.1, h2, (V.orthogonalProjectionOnto z.1, ⟨⟨z.2, h1⟩, ?_⟩), ?_⟩
    · have := norm_dir z.2
      simpa using this
    · refine Prod.ext ?_ rfl
      change z.1 = _ + (V.orthogonalProjectionOnto z.1 : E)
      rw [add_comm]
      exact (Submodule.starProjection_add_starProjection_orthogonal z.1).symm
  · rintro ⟨x₀, h0, w, rfl⟩
    refine ⟨(w.2 : V).2, ?_⟩
    change sn (Vᗮ.orthogonalProjectionOnto ((x₀ : E) + (w.1 : E))) = 0
    rw [proj_null, h0]

/-- `prop:collapse`: on `𝓜` one step of the chain with noise matrix `r P_V` is one step of the ray tracer on
`V` with noise matrix `r I`, driven by the projected noise, for every step size. -/
theorem step_emb {sd : V → V} {sn : Vᗮ → Vᗮ} {x₀ : Vᗮ} (h0 : sn x₀ = 0) (r c τ h : ℝ) (z : Phase V) (ζ : E) :
    step KK (score V sd sn) (fun _ => r • V.starProjection) c τ h (emb V x₀ z) ζ =
      emb V x₀ (step KK sd (fun _ => r • ContinuousLinearMap.id ℝ V) c τ h z (V.orthogonalProjectionOnto ζ)) := by
  obtain ⟨y, hy⟩ : ∃ y : V, y = z.1 + (h / 2) • (z.2 : V) := ⟨_, rfl⟩
  have e1 : (emb V x₀ z).1 + (h / 2) • ((emb V x₀ z).2 : E) = (x₀ : E) + (y : E) := by
    rw [hy]
    change (x₀ : E) + ((z.1 : V) : E) + (h / 2) • (((z.2 : V)) : E) = _
    push_cast; rw [add_assoc]
  have e2 : score V sd sn ((x₀ : E) + (y : E)) = (sd y : E) := by
    rw [score, proj_data, proj_null, h0]; simp
  have e3 : kv (sd y : E) (r • V.starProjection) c τ h ζ =
      ((kv (sd y) (r • ContinuousLinearMap.id ℝ V) c τ h (V.orthogonalProjectionOnto ζ) : V) : E) := by
    rfl
  have e4 : ∀ w : V, KK (w : E) (emb V x₀ z).2 = incl V (KK w z.2) := fun w => KK_incl V w z.2
  simp only [step, stepG, stepF, e1, e2, e3, e4, ← hy]
  refine Prod.ext ?_ rfl
  change (x₀ : E) + (y : E) + (h / 2) • (((KK _ z.2 : Dir V) : V) : E) = (x₀ : E) + _
  push_cast
  rw [add_assoc]

/-- `prop:collapse`(i): `𝓜` is invariant for the chain, for every step size and every value of the noise. The
null position does not move. -/
theorem man_invariant {sn : Vᗮ → Vᗮ} (sd : V → V) (r c τ h : ℝ) {z : Phase E} (hz : z ∈ man V sn) (ζ : E) :
    step KK (score V sd sn) (fun _ => r • V.starProjection) c τ h z ζ ∈ man V sn ∧
      Vᗮ.orthogonalProjectionOnto (step KK (score V sd sn) (fun _ => r • V.starProjection) c τ h z ζ).1 =
        Vᗮ.orthogonalProjectionOnto z.1 := by
  obtain ⟨x₀, h0, w, rfl⟩ := mem_man.mp hz
  rw [step_emb h0]
  refine ⟨mem_man.mpr ⟨x₀, h0, _, rfl⟩, ?_⟩
  exact (proj_null x₀ _).trans (proj_null x₀ _).symm

variable [MeasurableSpace E] [BorelSpace E]

/-- The projection of a standard Gaussian vector is a standard Gaussian vector of the subspace. -/
theorem gauss_proj : (stdGaussian E).map V.orthogonalProjectionOnto = stdGaussian V := by
  have : IsProbabilityMeasure ((stdGaussian E).map V.orthogonalProjectionOnto) :=
    (Measure.isProbabilityMeasure_map_iff V.orthogonalProjectionOnto.continuous.aemeasurable).mpr inferInstance
  refine Measure.ext_of_charFun ?_
  funext t
  have h1 : charFun ((stdGaussian E).map V.orthogonalProjectionOnto) t = charFun (stdGaussian E) (t : E) := by
    rw [charFun_apply, charFun_apply, integral_map V.orthogonalProjectionOnto.continuous.aemeasurable (by fun_prop)]
    refine integral_congr_ae (.of_forall fun ζ => ?_)
    beta_reduce
    rw [← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right t ζ]
  rw [h1, charFun_stdGaussian, charFun_stdGaussian]
  simp

theorem closed_embE (x₀ : Vᗮ) : IsClosedEmbedding (embE V (x₀ : E)) := by
  have h1 : IsClosedEmbedding fun v : V => (v : E) :=
    (Submodule.closed_of_finiteDimensional V).isClosedEmbedding_subtypeVal
  exact ((Homeomorph.addLeft (x₀ : E)).isClosedEmbedding.comp h1).prodMap h1

end RTS.AnisoCollapse
