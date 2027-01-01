import RTS.Paper.RayTracer.TemperatureLaw

/-!
# Directional temperatures (`prop:temperatures`, Proposition 8)

The paper:

> `T_i = (γ_r + γ_n C_i)/(γ_r + γ_n)`. (25)
>
> **Proposition 8 (Directional temperatures).** Let `π = N(0, I)` with Gaussian gradient errors of covariance `σ² C`, where `C` has trace `D` and uniformly
> bounded eigenvalues. Run Algorithm 1 without full refreshment at fixed `γ_n > 0` and `γ_r ≥ 0`. Let `w` be a unit vector whose noise share `w·Cw` converges
> to `c` as `D → ∞`. For all small `h` stationary distributions exist in all large dimensions. Taking `D → ∞` followed by `h → 0`, `(w·x, w·v)` converges in
> distribution under them to `N(0, T I)` with `T = (γ_r + γ_n c)/(γ_r + γ_n)`. (26)
>
> For finitely many orthonormal vectors `w_a` with `w_a·C w_b = 0` for `a ≠ b`, the pairs `(w_a·x, w_a·v)` become independent. If `γ_r = 0`, the limit `D → ∞`
> at a fixed small `h` is already Gaussian, and `w·x` has variance `c R_h` with `R_h = 1 + γ_n h/6 + O(h²)`.

**Where to look.** `noisyMatrix` is the score with these errors, `NoiseMatrix` contains the conditions on `C`, `temperature` is `T`, `pairs` reads the pairs
`(w_a·x, w_a·v)` from a state, `normalPair S` in `TemperatureLaw.lean` is the normal law with the covariance `S`, and `temperatures` is the proposition.
Algorithm 1 and its stationary distributions are in `Algorithm.lean`.

**Notation.** `EuclideanSpace ℝ (Fin D)` is `ℝ^D`. One pass through the loop of Algorithm 1 is `pass h γr ŝ`. If `z` has the distribution `μ`, then
`f(z)` has the distribution `μ.map f`. The matrix `S h` is `Σ_h(0)`. Convergence in `ProbabilityMeasure` is the convergence in distribution. `ProbabilityMeasure.pi` is the product of
distributions, so the limit says that the `k` pairs are independent.

**Differences from the paper.**
* The noise is `K ζ` with any matrix `K` and a standard normal `ζ`, and `C = K Kᵀ`. The number `w·Cw` is `|Kᵀ w|²`, and `w_a·C w_b` is the inner product of
  `Kᵀ w_a` and `Kᵀ w_b`.
* The directions and the matrices may change with `D`.
* The limit `D → ∞` at a fixed `h ≤ h₀` is given for every `γ_r ≥ 0`. It is the centered normal law with the covariance `Σ_h(c) = c diag(R_h, 1) + (1 - c) Σ_h(0)`, where `h₀`, `R_h`
  and `Σ_h(0)` depend only on `γ_n`, `γ_r` and `h`, and `Σ_h(0) = 0` if `γ_r = 0`. These matrices are positive semidefinite and converge to `T I` as `h → 0`.

**The conditions can hold.** `noiseMatrix_diagonal` shows it for the diagonal matrices with bounded entries whose average is one.
-/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.Paper.RayTracer

/-! ### Definitions for the statement -/

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The score of `N(0, I)` with errors of the covariance `σ² K Kᵀ`**: `ŝ(y) = -y + σ K ζ`. -/
noncomputable def noisyMatrix (σ : ℝ) (K : E →L[ℝ] E) (ζ y : E) : E := -y + σ • K ζ

/-- **The conditions on the matrix `C = K Kᵀ`**: its trace is `D`, and `‖K‖²`, which is the largest eigenvalue of `C`, is at most `A`. -/
structure NoiseMatrix [FiniteDimensional ℝ E] (A : ℝ) (K : E →L[ℝ] E) : Prop where
  trace : LinearMap.trace ℝ E ((K ∘L K.adjoint : E →L[ℝ] E) : E →ₗ[ℝ] E) = dim E
  bound : ‖K‖ ^ 2 ≤ A

/-- **The temperature** `T = (γ_r + γ_n c)/(γ_r + γ_n)` of equation (25) for the noise share `c`. -/
noncomputable def temperature (γn γr c : ℝ) : ℝ := (γr + γn * c) / (γr + γn)

/-- **The pairs `(w_a·x, w_a·v)`** of a state `z = (x, v)` for the `k` directions `w_a = w a`. -/
noncomputable def pairs {k : ℕ} (w : Fin k → E) (z : State E) (a : Fin k) : ℝ × ℝ := (⟪w a, z.1⟫, ⟪w a, z.2⟫)

end Definitions

/-! ### From the archive to these definitions -/

section Bridge

set_option linter.unusedSectionVars false

open CoordDrift (stepK)
open CoordLangevin (HighDim)

theorem pairs_meas {D k : ℕ} (w : Fin k → EuclideanSpace ℝ (Fin D)) : Measurable (pairs w) := by unfold pairs; fun_prop

/-- The parameters of the paper in the units of the archive. -/
theorem scaled_of {γn γr h σ : ℝ} (gr : 0 ≤ γr) (h0 : 0 < h) (hσ : 0 < σ) (e : noiseFriction σ h = γn) :
    PaperRefresh.Scaled γn γr h σ (2 * γr * h) := ⟨h0, hσ, sq_of_friction e, by positivity, rfl⟩

/-- The pairs from the records of the archive at one time. -/
def readPairs {k : ℕ} (q : Fin k → Fin 1 → Fin 2 → ℝ) (a : Fin k) : ℝ × ℝ := (q a 0 0, q a 0 1)

theorem readPairs_cont {k : ℕ} : Continuous (readPairs (k := k)) := by unfold readPairs; fun_prop

theorem NoiseMatrix.nrm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {A : ℝ} {K : E →L[ℝ] E} (H : NoiseMatrix A K) :
    CoordNoise.Nrm K A := by
  refine ⟨?_, H.bound⟩
  exact (LinearMap.trace_mul_comm ℝ (K.adjoint : E →ₗ[ℝ] E) (K : E →ₗ[ℝ] E)).trans H.trace

/-- Orthogonal vectors are multiples of orthonormal vectors, also if some of them are zero. -/
theorem directions {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {k : ℕ} (hk : k ≤ Module.finrank ℝ E) (g : Fin k → E)
    (hg : ∀ a b, a ≠ b → ⟪g a, g b⟫ = 0) : ∃ f : Fin k → E, Orthonormal ℝ f ∧ ∀ a, g a = ‖g a‖ • f a := by
  let v : Fin k ⊕ Fin (Module.finrank ℝ E - k) → E := Sum.elim (fun a => ‖g a‖⁻¹ • g a) 0
  have on : Orthonormal ℝ (Set.domRestrict {i | ∃ a, i = Sum.inl a ∧ g a ≠ 0} v) := by
    refine ⟨?_, ?_⟩
    · rintro ⟨_, a, rfl, ha⟩
      change ‖‖g a‖⁻¹ • g a‖ = 1
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha)]
    · rintro ⟨_, a, rfl, _⟩ ⟨_, b, rfl, _⟩ ab
      change ⟪‖g a‖⁻¹ • g a, ‖g b‖⁻¹ • g b⟫ = 0
      rw [real_inner_smul_left, real_inner_smul_right, hg a b fun e => ab (by subst e; rfl), mul_zero, mul_zero]
  obtain ⟨b, hb⟩ := on.exists_orthonormalBasis_extension_of_card_eq (by simp; omega)
  refine ⟨fun a => b (Sum.inl a), b.orthonormal.comp _ Sum.inl_injective, fun a => ?_⟩
  by_cases ha : g a = 0
  · rw [ha, norm_zero, zero_smul]
  · change g a = ‖g a‖ • b (Sum.inl a)
    rw [hb (Sum.inl a) ⟨a, rfl, ha⟩]
    change g a = ‖g a‖ • ‖g a‖⁻¹ • g a
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr ha), one_smul]

/-- Stationary distributions of the paper as stationary distributions of the archive. -/
theorem stationary_matrix {D : ℕ} (hD : 2 ≤ D) {h : ℝ} (h0 : 0 < h) (γr σ : ℝ) (K : EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin D))
    {μ : Measure (State (EuclideanSpace ℝ (Fin D)))} :
    StationaryLaw (pass h γr (noisyMatrix σ K)) (normalDraws (EuclideanSpace ℝ (Fin D))) μ ↔
      ∃ μ' : Measure (Sampler.Phase (EuclideanSpace ℝ (Fin D))), IsProbabilityMeasure μ' ∧
        CoordPath.Stat (stepK h σ √(dim (EuclideanSpace ℝ (Fin D))) (dim (EuclideanSpace ℝ (Fin D)) / (dim (EuclideanSpace ℝ (Fin D)) - 1))
          √(2 * γr * h / dim (EuclideanSpace ℝ (Fin D))) K) (StepMoments.NL (EuclideanSpace ℝ (Fin D))) μ' ∧ μ = μ'.map ofScaled :=
  stationary_scaled (E := EuclideanSpace ℝ (Fin D)) (by rw [finrank_euclideanSpace_fin]; exact hD) h0 γr σ (K := K) K.continuous.measurable

/-- **The limit `D → ∞` at a fixed step** for the pairs of the paper. -/
theorem high_dimension {h σ γr : ℝ} (h0 : 0 < h) (hσ : 0 < σ) (gr : 0 ≤ γr) {k : ℕ} {c : Fin k → ℝ} {ρ : ProbabilityMeasure (Fin k → Fin 1 → Fin 2 → ℝ)}
    (H : HighDim h σ (2 * γr * h) (fun a => √(c a)) (fun _ : Fin 1 => 0) ρ) {A : ℝ} {D : ℕ → ℕ}
    {K : ∀ n, EuclideanSpace ℝ (Fin (D n)) →L[ℝ] EuclideanSpace ℝ (Fin (D n))} {w : ∀ n, Fin k → EuclideanSpace ℝ (Fin (D n))}
    {μ : ∀ n, ProbabilityMeasure (State (EuclideanSpace ℝ (Fin (D n))))} (hD : Tendsto D atTop atTop) (hK : ∀ n, NoiseMatrix A (K n))
    (hw : ∀ n, Orthonormal ℝ (w n)) (ho : ∀ n a b, a ≠ b → ⟪(K n).adjoint (w n a), (K n).adjoint (w n b)⟫ = 0)
    (hc : ∀ a, Tendsto (fun n => ‖(K n).adjoint (w n a)‖ ^ 2) atTop (𝓝 (c a)))
    (st : ∀ n, StationaryLaw (pass h γr (noisyMatrix σ (K n))) (normalDraws _) (μ n : Measure (State (EuclideanSpace ℝ (Fin (D n)))))) :
    Tendsto (fun n => (μ n).map (pairs (w n))) atTop (𝓝 (ρ.map readPairs)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hD.eventually_ge_atTop 16)
  rw [← tendsto_add_atTop_iff_nat N]
  have D16 : ∀ n, 16 ≤ D (n + N) := fun n => hN _ (Nat.le_add_left N n)
  have fr : ∀ n, Module.finrank ℝ (EuclideanSpace ℝ (Fin (D (n + N)))) = D (n + N) := fun n => finrank_euclideanSpace_fin
  choose μ' p st' e using fun n => (stationary_matrix (by have := D16 n; omega) h0 γr σ (K (n + N))).mp (st (n + N))
  let E : ℕ → Type := fun n => EuclideanSpace ℝ (Fin (D (n + N)))
  have dl : Tendsto (fun n => √(dim (E n))) atTop atTop := by
    refine Real.tendsto_sqrt_atTop.comp ?_
    have : Tendsto (fun n => ((D (n + N) : ℕ) : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp (hD.comp (tendsto_add_atTop_nat N))
    exact this.congr fun n => by rw [dim, fr]
  have ch : CoordNoisy.Chains h σ (2 * γr * h) A E (fun n => √(dim (E n))) (fun n => dim (E n) / (dim (E n) - 1)) (fun n => √(2 * γr * h / dim (E n)))
      (fun n => K (n + N)) μ' :=
    ⟨p, fun n => par_of (E := E n) (by rw [fr]; exact D16 n) h0 hσ gr rfl, fun n => (hK (n + N)).nrm, dl,
      tendsto_const_nhds.congr fun n => (refresh_level (E := E n) (by rw [fr]; have := D16 n; omega) h0 gr).symm, st'⟩
  choose f hf gf using fun n => directions (by simpa using (hw (n + N)).linearIndependent.fintype_card_le_finrank)
    (fun a => (K (n + N)).adjoint (w (n + N) a)) (ho (n + N))
  have L := H A E _ _ _ _ μ' ch (fun n => w (n + N)) f (fun n => hw (n + N)) hf (fun n a => ‖(K (n + N)).adjoint (w (n + N) a)‖) gf
    fun a => (((Real.continuous_sqrt.tendsto _).comp ((hc a).comp (tendsto_add_atTop_nat N)))).congr fun n => sqrt_sq (norm_nonneg _)
  refine (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ L readPairs_cont).congr fun n => Subtype.ext ?_
  have mJ : Measurable fun (q : Sampler.Phase (E n) × (ℕ → E n × E n)) (a : Fin k) (_ : Fin 1) => CoordStep.co √(dim (E n)) (w (n + N) a) q.1 := by
    refine measurable_pi_iff.mpr fun a => measurable_pi_iff.mpr fun _ => ?_
    exact (CoordMoment.measurable_co (E := E n)).comp measurable_fst
  change (((μ' n).prod (CoordPath.seqL (StepMoments.NL (E n)))).map fun q a (_ : Fin 1) =>
    CoordStep.co √(dim (E n)) (w (n + N) a) q.1).map readPairs = (μ (n + N) : Measure _).map (pairs (w (n + N)))
  rw [e n, Measure.map_map readPairs_cont.measurable mJ, Measure.map_map (pairs_meas _) ofScaled_meas]
  have q : (readPairs ∘ fun (q : Sampler.Phase (E n) × (ℕ → E n × E n)) (a : Fin k) (_ : Fin 1) =>
      CoordStep.co √(dim (E n)) (w (n + N) a) q.1) = (pairs (w (n + N)) ∘ ofScaled) ∘ Prod.fst := by
    funext q a
    simp only [Function.comp, readPairs, pairs, ofScaled, CoordStep.co, real_inner_smul_right]
    rfl
  rw [q, ← Measure.map_map ((pairs_meas _).comp ofScaled_meas) measurable_fst, (measurePreserving_fst (μ := μ' n)).map_eq]

/-- **Diagonal matrices**: if the entries of `C` are between zero and `A` and have the average one, then `K = C^{1/2}` satisfies the conditions, and the noise share of
the coordinate `i` is `C i`. So the conditions of the proposition can hold with different shares, for example `2` in one half of the coordinates and `0` in the
other. -/
theorem noiseMatrix_diagonal {D : ℕ} (hD : 0 < D) {A : ℝ} {C : Fin D → ℝ} (nonneg : ∀ i, 0 ≤ C i) (le : ∀ i, C i ≤ A) (average : ∑ i, C i = D) :
    NoiseMatrix A (CoordLangevin.dg fun i => √(C i)) ∧ ∀ i, (CoordLangevin.dg fun i => √(C i)).adjoint (EuclideanSpace.basisFun (Fin D) ℝ i) =
      √(C i) • EuclideanSpace.basisFun (Fin D) ℝ i := by
  obtain ⟨n, a⟩ := CoordLangevin.diag_noise nonneg le average ((nonneg ⟨0, hD⟩).trans (le _))
  exact ⟨⟨(LinearMap.trace_mul_comm ℝ _ _).trans n.tr, n.op⟩, a⟩

end Bridge

/-! ### The proposition -/

/-- **Proposition 8 (Directional temperatures).** -/
theorem temperatures {γn γr : ℝ} (gn : 0 < γn) (gr : 0 ≤ γr) :
    -- There are a radius `R h` and a matrix `S h` for every step, which depend only on `γ_n` and `γ_r`, such that the following holds.
    ∃ (h₀ C : ℝ) (R : ℝ → ℝ) (S : ℝ → Matrix (Fin 2) (Fin 2) ℝ), 0 < h₀ ∧
    -- For every step `h ≤ h₀` there are stationary distributions in all large dimensions.
    (∀ h σ A : ℝ, 0 < h → h ≤ h₀ → 0 < σ → noiseFriction σ h = γn → ∃ D₀ : ℕ, ∀ (D : ℕ) (K : EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin D)),
      D₀ ≤ D → NoiseMatrix A K → ∃ μ, StationaryLaw (pass h γr (noisyMatrix σ K)) (normalDraws (EuclideanSpace ℝ (Fin D))) μ) ∧
    -- (i) At a fixed step let `D → ∞`, and let `w_1, …, w_k` be orthonormal with `w_a·C w_b = 0` for `a ≠ b` and `w_a·C w_a → c_a`.
    (∀ h σ A : ℝ, 0 < h → h ≤ h₀ → 0 < σ → noiseFriction σ h = γn → ∀ (k : ℕ) (c : Fin k → ℝ) (D : ℕ → ℕ)
        (K : ∀ n, EuclideanSpace ℝ (Fin (D n)) →L[ℝ] EuclideanSpace ℝ (Fin (D n))) (w : ∀ n, Fin k → EuclideanSpace ℝ (Fin (D n)))
        (μ : ∀ n, ProbabilityMeasure (State (EuclideanSpace ℝ (Fin (D n))))), Tendsto D atTop atTop → (∀ n, NoiseMatrix A (K n)) →
      (∀ n, Orthonormal ℝ (w n)) → (∀ n a b, a ≠ b → ⟪(K n).adjoint (w n a), (K n).adjoint (w n b)⟫ = 0) →
      (∀ a, Tendsto (fun n => ‖(K n).adjoint (w n a)‖ ^ 2) atTop (𝓝 (c a))) →
      (∀ n, StationaryLaw (pass h γr (noisyMatrix σ (K n))) (normalDraws _) (μ n : Measure (State (EuclideanSpace ℝ (Fin (D n)))))) →
        -- The pairs `(w_a·x, w_a·v)` become independent and normal with the covariances `Σ_h(c_a) = c_a diag(R_h, 1) + (1 - c_a) S_h`.
        Tendsto (fun n => (μ n).map (pairs (w n))) atTop (𝓝 (ProbabilityMeasure.pi fun a => normalPair (c a • Matrix.diagonal ![R h, 1] + (1 - c a) • S h)))) ∧
    -- The radius is `1 + γ_n h/6 + O(h²)`, without refreshes `S = 0`, and the matrices `Σ_h(c)` are covariance matrices.
    (∀ h, 0 < h → h ≤ h₀ → |R h - (1 + γn * h / 6)| ≤ C * h ^ 2 ∧ (γr = 0 → S h = 0) ∧
      ∀ c : ℝ, 0 ≤ c → (c • Matrix.diagonal ![R h, 1] + (1 - c) • S h).PosSemidef) ∧
    -- (ii) As `h → 0`, the covariance `Σ_h(c)` converges to `T I`, and the normal laws converge.
    ∀ c : ℝ, 0 ≤ c → Tendsto (fun h => c • Matrix.diagonal ![R h, 1] + (1 - c) • S h) (𝓝[>] 0) (𝓝 (temperature γn γr c • 1)) ∧
      Tendsto (fun h => normalPair (c • Matrix.diagonal ![R h, 1] + (1 - c) • S h)) (𝓝[>] 0) (𝓝 (normalPair (temperature γn γr c • 1))) := by
  obtain ⟨h₁, h10, H⟩ := PaperRefresh.coordinates gn gr
  obtain ⟨h₂, C, R, S, h20, st, rad, lim⟩ := shares gn gr
  obtain ⟨h₃, h30, C₀, -, X⟩ := PaperRefresh.concentrates gn gr
  have l2 : min h₁ (min h₂ h₃) ≤ h₂ := (min_le_right _ _).trans (min_le_left _ _)
  -- The facts about every small step.
  have at_step : ∀ h, 0 < h → h ≤ h₂ → AtStep γr h √(2 * γn / h) (R h) (S h) := fun h h0 hh =>
    st h _ h0 hh (sqrt_pos.mpr (by positivity)) (by rw [noiseFriction, sq_sqrt (by positivity)]; field_simp)
  refine ⟨min h₁ (min h₂ h₃), C, R, S, lt_min h10 (lt_min h20 h30), fun h σ A h0 hh hσ hn => ?_,
    fun h σ A h0 hh hσ hn k c D K w μ hD hK hw ho hc stat => ?_, fun h h0 hh => ⟨rad h h0 (hh.trans l2),
      (at_step h h0 (hh.trans l2)).quiet, fun _ c0 => (at_step h h0 (hh.trans l2)).posSemidef c0⟩, fun c c0 => ⟨lim c c0, ?_⟩⟩
  · obtain ⟨⟨R, R0, fix⟩, Y⟩ := X h σ _ (scaled_of gr h0 hσ hn) (hh.trans ((min_le_right _ _).trans (min_le_right _ _)))
    obtain ⟨-, -, Y⟩ := Y R R0 fix
    obtain ⟨⟨D₀, ex⟩, -⟩ := Y A
    refine ⟨max 16 ⌈D₀ ^ 2⌉₊, fun D K hD hK => ?_⟩
    have D16 : 16 ≤ D := (le_max_left _ _).trans hD
    have fr : Module.finrank ℝ (EuclideanSpace ℝ (Fin D)) = D := finrank_euclideanSpace_fin
    have big : D₀ ≤ √(dim (EuclideanSpace ℝ (Fin D))) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [dim, fr]
      exact (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hD)
    obtain ⟨μ, p, st⟩ := ex (EuclideanSpace ℝ (Fin D)) _ _ _ _ (par_of (by rw [fr]; exact D16) h0 hσ gr rfl) hK.nrm big
    exact ⟨_, (stationary_matrix (by omega) h0 γr σ K).mpr ⟨μ, p, st, rfl⟩⟩
  · have F := st h σ h0 (hh.trans l2) hσ hn
    have c0 : ∀ a, 0 ≤ c a := fun a => ge_of_tendsto' (hc a) fun n => sq_nonneg _
    choose r b e1 _ e3 using fun a => F.law √(c a)
    have key := high_dimension (c := c) h0 hσ gr (ρ := ProbabilityMeasure.pi fun a => CoordNoisy.lawAt (CoordChain.nx h σ (2 * γr * h) (R h) √(c a)) CoordChain.γ2
      (LinearLaw.block ℝ (b a)) fun _ : Fin 1 => 0) (fun A' E _ _ _ _ _ d κ ν K' μ' _ ch e f he hf s hs hl =>
        H h σ _ (scaled_of gr h0 hσ hn) (hh.trans (min_le_left _ _)) (R h) F.pos F.orbit A' E d κ ν K' μ' ch k e f he hf s _ hs hl _ e3 1 _) hD hK hw ho hc stat
    refine (congrArg (fun ρ => Tendsto (fun n => (μ n).map (pairs (w n))) atTop (𝓝 ρ)) (Subtype.ext ?_)).mp key
    have mw : Measurable fun q : Fin 1 → Fin 2 → ℝ => (q 0 0, q 0 1) := by fun_prop
    have one : ∀ a, ((CoordNoisy.lawAt (CoordChain.nx h σ (2 * γr * h) (R h) √(c a)) CoordChain.γ2 (LinearLaw.block ℝ (b a)) fun _ : Fin 1 => 0 :
        ProbabilityMeasure (Fin 1 → Fin 2 → ℝ)) : Measure (Fin 1 → Fin 2 → ℝ)).map (fun q => (q 0 0, q 0 1)) =
        (normalPair (c a • Matrix.diagonal ![R h, 1] + (1 - c a) • S h) : Measure (ℝ × ℝ)) := fun a => by
      have e := e1 a
      rw [sq_sqrt (c0 a)] at e
      rw [← pairCov, ← e, ← normalPair_block]
      have f := (measurePreserving_fst (μ := LinearLaw.block ℝ (b a)) (ν := CoordPath.seqL CoordChain.γ2)).map_eq
      refine (Measure.map_map mw (measurable_pi_iff.mpr fun _ => measurable_fst)).trans ?_
      refine Eq.trans ?_ (congrArg (Measure.map fun z : Fin 2 → ℝ => (z 0, z 1)) f)
      rw [Measure.map_map (by fun_prop) measurable_fst]
      rfl
    have pr : ∀ a, IsProbabilityMeasure (((CoordNoisy.lawAt (CoordChain.nx h σ (2 * γr * h) (R h) √(c a)) CoordChain.γ2 (LinearLaw.block ℝ (b a))
        fun _ : Fin 1 => 0 : ProbabilityMeasure (Fin 1 → Fin 2 → ℝ)) : Measure (Fin 1 → Fin 2 → ℝ)).map fun q => (q 0 0, q 0 1)) := fun a =>
      (Measure.isProbabilityMeasure_map_iff mw.aemeasurable).mpr inferInstance
    refine (Measure.pi_map_pi (f := fun _ : Fin k => fun q : Fin 1 → Fin 2 → ℝ => (q 0 0, q 0 1)) fun _ => mw.aemeasurable).trans ?_
    exact congrArg Measure.pi (funext one)
  · refine tendsto_of_seq_tendsto fun h hh => ?_
    obtain ⟨J, hJ⟩ := eventually_atTop.mp ((tendsto_nhdsWithin_iff.mp hh).2.and ((tendsto_nhdsWithin_iff.mp hh).1.eventually (ge_mem_nhds h20)))
    rw [← tendsto_add_atTop_iff_nat J]
    have hp : ∀ j, 0 < h (j + J) := fun j => (hJ _ (Nat.le_add_left J j)).1
    have T0 : 0 ≤ temperature γn γr c := div_nonneg (add_nonneg gr (mul_nonneg gn.le c0)) (add_nonneg gr gn.le)
    refine normalPair_tendsto (fun j => ?_) (Matrix.PosSemidef.one.smul T0) ((tendsto_add_atTop_iff_nat J).mpr ((lim c c0).comp hh))
    exact (at_step _ (hp j) (hJ _ (Nat.le_add_left J j)).2).posSemidef c0

end RTS.Paper.RayTracer
