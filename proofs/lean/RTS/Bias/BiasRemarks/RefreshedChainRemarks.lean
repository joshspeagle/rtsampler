import RTS.Dynamics.Flow.FrequencyLaplacian
import RTS.Dynamics.GaussianEnergy.KdkGeneralStatement
import RTS.Bias.Shadow.UniformTaylorExpansions

/-!
# Statements of the running text on the refreshed chain (paper: Sections 2.3, 3.2 and 3.4)

* `expansion`: for a target with `L ∈ C⁴` the transfer operator `(P_S f)(x) = E_u f(x_S)` of the refreshed flow satisfies
  `P_S f = f + S²/(2D) (Δf + s·∇f) + O(S⁴)` for `f ∈ C⁴`, uniformly on compact sets.
* `static_solution`: when `φ` does not depend on `u`, the boundary Poisson equation has the solution `-φ + E_π φ`.
* `common_variance`: a rotation-invariant position law has mean zero and the same variance `E|x|²/D` in every direction.
-/

open Real MeasureTheory Measure ProbabilityTheory Set Filter Topology InnerProductSpace
open scoped ENNReal RealInnerProductSpace Laplacian

namespace RTS.TextCleanMisc

open Sampler FlowMap FlowLaplace
open FlowOmega (lieN fld)

/-! ### Taylor's bound for a chain of derivatives -/

theorem chain (n : ℕ) : ∀ (g : ℕ → ℝ → ℝ) {M t : ℝ}, 0 ≤ M → (∀ i < n, ∀ u, HasDerivAt (g i) (g (i + 1) u) u) →
    (∀ u, |u| ≤ |t| → |g n u| ≤ M) → |g 0 t - ∑ i ∈ Finset.range n, g i 0 / i.factorial * t ^ i| ≤ M * |t| ^ n := by
  induction n with
  | zero => intro g M t _ _ hb; simpa using hb t le_rfl
  | succ n ih =>
    intro g M t hM hd hb
    refine ShadowTaylor.gain_abs (f := g 0) (p := fun t => ∑ i ∈ Finset.range (n + 1), g i 0 / i.factorial * t ^ i)
      (f' := g 1) (p' := fun t => ∑ i ∈ Finset.range n, g (i + 1) 0 / i.factorial * t ^ i) n hM
      (fun u _ => hd 0 (by omega) u) (fun u => ?_) ?_
      (fun u hu => ih (fun i => g (i + 1)) hM (fun i hi => hd (i + 1) (by omega)) (fun v hv => hb v (hv.trans hu)))
    · simp only [Finset.sum_range_succ' _ n]
      have : HasDerivAt (fun t : ℝ => ∑ i ∈ Finset.range n, g (i + 1) 0 / (i + 1).factorial * t ^ (i + 1))
          (∑ i ∈ Finset.range n, g (i + 1) 0 / i.factorial * u ^ i) u := by
        refine HasDerivAt.fun_sum fun k _ => ?_
        refine ((hasDerivAt_pow (k + 1) u).const_mul _).congr_deriv ?_
        have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
        have hk' : (k.factorial : ℝ) ≠ 0 := by positivity
        rw [Nat.factorial_succ]
        push_cast
        field_simp
      simpa using this.add_const (g 0 0 / (0 : ℕ).factorial * u ^ 0)
    · simp [Finset.sum_range_succ']

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Derivatives along the flow of any order -/

theorem contDiff_field {n : ℕ} {F : E → E} (hF : ContDiff ℝ n F) : ContDiff ℝ n (field F) := by
  have a : ContDiff ℝ n fun z : E × E => F z.1 := hF.comp contDiff_fst
  exact contDiff_snd.prodMk (a.sub ((contDiff_snd.inner ℝ a).smul contDiff_snd))

theorem contDiff_lieN {n : ℕ} {F : E → E} (hF : ContDiff ℝ n F) {g : E × E → ℝ} (hg : ContDiff ℝ (n + 1 : ℕ) g) :
    ∀ k ≤ n + 1, ContDiff ℝ ((n + 1 - k : ℕ) : WithTop ℕ∞) (lieN F g k)
  | 0, _ => hg
  | k + 1, hk => by
    have ih := contDiff_lieN hF hg k (by omega)
    have h1 : ((n + 1 - (k + 1) : ℕ) : WithTop ℕ∞) + 1 ≤ ((n + 1 - k : ℕ) : WithTop ℕ∞) := by
      have : n + 1 - (k + 1) + 1 = n + 1 - k := by omega
      rw [← this]; push_cast; exact le_rfl
    have h2 : ((n + 1 - (k + 1) : ℕ) : WithTop ℕ∞) ≤ n := by
      have : n + 1 - (k + 1) ≤ n := by omega
      exact_mod_cast this
    exact (ih.fderiv_right h1).clm_apply ((contDiff_field hF).of_le h2)

variable [FiniteDimensional ℝ E]

theorem lie_deriv {n : ℕ} {F : E → E} (hl : LocallyLipschitz F) (hF : ContDiff ℝ n F) {g : E × E → ℝ} (hg : ContDiff ℝ (n + 1 : ℕ) g) {k : ℕ}
    (hk : k < n + 1) (z : Phase E) (t : ℝ) :
    HasDerivAt (fun t => lieN F g k (emb (flow F t z))) (lieN F g (k + 1) (emb (flow F t z))) t := by
  have d : Differentiable ℝ (lieN F g k) := (contDiff_lieN hF hg k hk.le).differentiable (by
    have : n + 1 - k ≠ 0 := by omega
    exact_mod_cast this)
  exact (d (emb (flow F t z))).hasFDerivAt.comp_hasDerivAt t ((isRay_flow hl z).emb t)

/-- Reversal symmetry: derivatives of odd order of a function of the position are odd in the direction. -/
theorem parity {n : ℕ} {F : E → E} (hl : LocallyLipschitz F) (hF : ContDiff ℝ n F) {f : E → ℝ} (hf : ContDiff ℝ (n + 1 : ℕ) f) (z : Phase E) :
    ∀ k ≤ n + 1, ∀ t, lieN F (fun p => f p.1) k (emb (flow F t (Sampler.flip z))) =
      (-1) ^ k * lieN F (fun p => f p.1) k (emb (flow F (-t) z))
  | 0, _ => fun t => by
    rw [flow_neg hl t z, pow_zero, one_mul]; rfl
  | k + 1, hk => fun t => by
    have hg : ContDiff ℝ (n + 1 : ℕ) fun p : E × E => f p.1 := hf.comp contDiff_fst
    have ih := parity hl hF hf z k (by omega)
    have h1 := lie_deriv hl hF hg (k := k) (by omega) (Sampler.flip z) t
    have h2 := ((lie_deriv hl hF hg (k := k) (by omega) z (-t)).scomp t (hasDerivAt_neg t)).const_mul ((-1 : ℝ) ^ k)
    have e : (fun t => lieN F (fun p => f p.1) k (emb (flow F t (Sampler.flip z)))) =
        fun t => (-1) ^ k * lieN F (fun p => f p.1) k (emb (flow F (-t) z)) := funext ih
    rw [e] at h1
    rw [h1.unique h2, pow_succ]; simp

variable [MeasurableSpace E] [BorelSpace E]

/-- A function that is odd in the direction has mean zero over a refresh. -/
theorem odd_mean {h : Dir E → ℝ} (ho : ∀ u, h (-u) = -h u) : ∫ u, h u ∂unif E = 0 := by
  have := (unif_neg (E := E)).integral_comp' (f := MeasurableEquiv.neg (Dir E)) h
  have e : ∫ u : Dir E, h ((MeasurableEquiv.neg (Dir E)) u) ∂unif E = -∫ u, h u ∂unif E := by
    rw [← integral_neg]; exact integral_congr_ae (.of_forall fun u => ho u)
  rw [e] at this; linarith

/-- The mean over the direction of the second derivative of `f` along the flow is `(Δf + s·∇f)/D`. -/
theorem generator {L f : E → ℝ} (hf : ContDiff ℝ 3 f) (hD : 2 ≤ Module.finrank ℝ E) (x : E) :
    ∫ u : Dir E, lieN (fld L) (fun p => f p.1) 2 (emb (x, u)) ∂unif E = (Δ f x + ⟪-(gradient L x), gradient f x⟫) / Module.finrank ℝ E := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have D2 : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hD
  have c : (cod E : ℝ) = Module.finrank ℝ E - 1 := by rw [cod, Nat.cast_sub (by omega)]; simp
  have e : ∀ u : Dir E, lieN (fld L) (fun p => f p.1) 2 (emb (x, u)) = fderiv ℝ (fderiv ℝ f) x u u +
      ((cod E : ℝ)⁻¹ * ⟪-(gradient L x), gradient f x⟫ - (cod E : ℝ)⁻¹ * (⟪(u : E), -(gradient L x)⟫ * ⟪(u : E), gradient f x⟫)) := fun u => by
    rw [lieN_two hf]
    simp only [emb, tang, fld, fderiv_grad, inner_sub_right, real_inner_smul_right]
    rw [real_inner_comm (-(gradient L x)) (gradient f x), real_inner_comm (u : E) (gradient f x)]; ring
  have i1 : Integrable (fun u : Dir E => fderiv ℝ (fderiv ℝ f) x u u) (unif E) := SphereMoments.integrable_dir (by fun_prop)
  have i2 : Integrable (fun u : Dir E => (cod E : ℝ)⁻¹ * (⟪(u : E), -(gradient L x)⟫ * ⟪(u : E), gradient f x⟫)) (unif E) :=
    SphereMoments.integrable_dir (by fun_prop)
  have i3 : Integrable (fun u : Dir E => (cod E : ℝ)⁻¹ * ⟪-(gradient L x), gradient f x⟫ -
      (cod E : ℝ)⁻¹ * (⟪(u : E), -(gradient L x)⟫ * ⟪(u : E), gradient f x⟫)) (unif E) := (integrable_const _).sub i2
  simp only [e]
  rw [integral_add i1 i3, integral_sub (integrable_const _) i2, integral_const, probReal_univ, one_smul, integral_const_mul,
    SphereMoments.second_pair, avg_bilin, ← laplacian_eq, c]
  have d1 : (Module.finrank ℝ E : ℝ) - 1 ≠ 0 := by linarith
  have d0 : (Module.finrank ℝ E : ℝ) ≠ 0 := by linarith
  field_simp

/-- **Section 3.4.** `P_S f = f + S²/(2D) (Δf + s·∇f) + O(S⁴)` with `s = -∇L`, uniformly on compact sets of positions. -/
theorem expansion {L f : E → ℝ} (hL : ContDiff ℝ 4 L) (hf : ContDiff ℝ 4 f) (hD : 2 ≤ Module.finrank ℝ E) {K : Set E} (hK : IsCompact K) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ K, ∀ S : ℝ, |S| ≤ 1 →
      |∫ u : Dir E, f (flow (fld L) S (x, u)).1 ∂unif E -
        (f x + S ^ 2 / (2 * Module.finrank ℝ E) * (Δ f x + ⟪-(gradient L x), gradient f x⟫))| ≤ C * S ^ 4 := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  haveI : ProperSpace E := FiniteDimensional.proper_real E
  set F := fld L with hFd
  have hF : ContDiff ℝ (3 : ℕ) F := by
    have h1 := hL.fderiv_right (m := 3) (by norm_num)
    have h2 : ContDiff ℝ 3 fun x => gradient L x := (toDual ℝ E).symm.contDiff.comp h1
    have h3 : ContDiff ℝ 3 fun x => (cod E : ℝ)⁻¹ • -(gradient L x) := contDiff_const.smul h2.neg
    exact_mod_cast h3
  have hl : LocallyLipschitz F := (hF.of_le (by norm_num)).locallyLipschitz
  have hf4 : ContDiff ℝ (3 + 1 : ℕ) f := by exact_mod_cast hf
  set g : E × E → ℝ := fun p => f p.1 with hg
  have cg : ContDiff ℝ (3 + 1 : ℕ) g := hf4.comp contDiff_fst
  have cont : ∀ k ≤ 4, Continuous (lieN F g k) := fun k hk => (contDiff_lieN hF cg k hk).continuous
  have cemb : Continuous (emb : Phase E → E × E) := isometry_emb.continuous
  -- a bound for the fourth derivative
  have hQ : IsCompact ((fun p : ℝ × Phase E => emb (flow F p.1 p.2)) '' (Icc (-1 : ℝ) 1 ×ˢ (K ×ˢ (univ : Set (Dir E))))) :=
    (isCompact_Icc.prod (hK.prod isCompact_univ)).image (cemb.comp (continuous_flow hl))
  obtain ⟨M, hM⟩ := hQ.exists_bound_of_continuousOn (cont 4 le_rfl).continuousOn
  refine ⟨max M 0, le_max_right _ _, fun x hx S hS => ?_⟩
  have rem : ∀ u : Dir E, |f (flow F S (x, u)).1 - ∑ i ∈ Finset.range 4, lieN F g i (emb (x, u)) / i.factorial * S ^ i| ≤
      max M 0 * |S| ^ 4 := by
    intro u
    have h := chain 4 (fun i t => lieN F g i (emb (flow F t (x, u)))) (M := max M 0) (t := S) (le_max_right _ _)
      (fun i hi t => lie_deriv hl hF cg hi (x, u) t) (fun t ht => ?_)
    · simp only [flow_zero hl] at h; exact h
    · refine (hM _ ⟨(t, (x, u)), ⟨abs_le.mp (ht.trans hS), hx, mem_univ _⟩, rfl⟩).trans (le_max_left _ _)
  have ck : ∀ k ≤ 4, Integrable (fun u : Dir E => lieN F g k (emb (x, u))) (unif E) := fun k hk =>
    SphereMoments.integrable_dir ((cont k hk).comp (cemb.comp (by fun_prop)))
  have c0 : Integrable (fun u : Dir E => f (flow F S (x, u)).1) (unif E) :=
    SphereMoments.integrable_dir (hf.continuous.comp (continuous_fst.comp ((continuous_flow_right hl S).comp (by fun_prop))))
  have odd : ∀ k ≤ 4, Odd k → ∫ u : Dir E, lieN F g k (emb (x, u)) ∂unif E = 0 := fun k hk ho => by
    refine odd_mean fun u => ?_
    have := parity hl hF hf4 (x, u) k hk 0
    rw [neg_zero, flow_zero hl, flow_zero hl, ho.neg_one_pow] at this
    rw [neg_one_mul] at this; exact this
  have sum : ∫ u : Dir E, ∑ i ∈ Finset.range 4, lieN F g i (emb (x, u)) / i.factorial * S ^ i ∂unif E =
      f x + S ^ 2 / (2 * Module.finrank ℝ E) * (Δ f x + ⟪-(gradient L x), gradient f x⟫) := by
    have i : ∀ k ∈ Finset.range 4, Integrable (fun u : Dir E => lieN F g k (emb (x, u)) / k.factorial * S ^ k) (unif E) :=
      fun k hk => ((ck k (Finset.mem_range.mp hk).le).div_const _).mul_const _
    rw [integral_finsetSum _ i]
    simp only [integral_mul_const, integral_div, Finset.sum_range_succ, Finset.sum_range_zero]
    rw [odd 1 (by norm_num) odd_one, odd 3 (by norm_num) (by decide), generator (hf.of_le (by norm_num)) hD x]
    have z0 : ∫ u : Dir E, lieN F g 0 (emb (x, u)) ∂unif E = f x := by
      change ∫ _u : Dir E, f x ∂unif E = f x
      rw [integral_const, probReal_univ, one_smul]
    rw [z0]
    have d0 : (Module.finrank ℝ E : ℝ) ≠ 0 := by have : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hD
                                                 linarith
    norm_num [Nat.factorial]
    field_simp
  rw [← sum, ← integral_sub c0 (integrable_finsetSum _ fun k hk => ((ck k (Finset.mem_range.mp hk).le).div_const _).mul_const _)]
  have hS4 : |S| ^ 4 = S ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
  rw [← hS4, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (.of_forall fun u => rem u)).trans ?_
  rw [probReal_univ, mul_one]

/-! ### The boundary Poisson equation without a directional part -/

/-- **Section 3.2.** If `φ(x, u) = g(x)`, the boundary Poisson equation has the solution `-g + m`, which has mean zero for `m = ∫ g dμ`. -/
theorem static_solution [Nontrivial E] {Φ : Phase E → Phase E} {g : E → ℝ} (hi : ∀ x, Integrable (fun u : Dir E => g (Φ (x, u)).1) (unif E))
    {μ : Measure E} [IsProbabilityMeasure μ] (hg : Integrable g μ) :
    (∃ φ : Phase E → ℝ, (∀ z, φ z = g z.1) ∧ KdkGeneral.Solves Φ φ fun x => -g x + ∫ y, g y ∂μ) ∧ ∫ x, (-g x + ∫ y, g y ∂μ) ∂μ = 0 := by
  have i1 : ∀ x, Integrable (fun u : Dir E => -g (Φ (x, u)).1) (unif E) := fun x => (hi x).neg
  have i2 : Integrable (fun x => -g x) μ := hg.neg
  refine ⟨⟨fun z => g z.1, fun _ => rfl, ⟨fun x => ?_, fun x => hi x, fun x => ?_, fun x => ?_⟩⟩, ?_⟩
  · exact (i1 x).add (integrable_const (∫ y, g y ∂μ))
  · exact integrable_const (g x)
  · have h : ∫ u : Dir E, (-g (Φ (x, u)).1 + ∫ y, g y ∂μ) ∂unif E = -(∫ u : Dir E, g (Φ (x, u)).1 ∂unif E) + ∫ y, g y ∂μ := by
      rw [integral_add (i1 x) (integrable_const _), integral_neg, integral_const, probReal_univ, one_smul]
    have h0 : ∫ _u : Dir E, g x ∂unif E = g x := by rw [integral_const, probReal_univ, one_smul]
    change -g x + ∫ y, g y ∂μ - ∫ u : Dir E, (-g (Φ (x, u)).1 + ∫ y, g y ∂μ) ∂unif E = _ - ∫ _u : Dir E, g x ∂unif E
    rw [h, h0]; ring
  · rw [integral_add i2 (integrable_const _), integral_neg, integral_const, probReal_univ, one_smul]; ring

/-! ### Rotation-invariant laws -/

/-- Two unit vectors are exchanged by a linear isometry. -/
theorem exists_swap (a b : E) (h : ‖a‖ = ‖b‖) : ∃ g : E ≃ₗᵢ[ℝ] E, g a = b := ⟨_, Submodule.reflection_sub h⟩

/-- **Section 2.3.** A rotation-invariant law with a finite second moment has mean zero and variance `E|x|²/D` in every direction. -/
theorem common_variance [Nontrivial E] {μ : Measure E} [IsProbabilityMeasure μ] (hμ : ∀ g : E ≃ₗᵢ[ℝ] E, μ.map g = μ)
    (h2 : Integrable (fun x => ‖x‖ ^ 2) μ) {e : E} (he : ‖e‖ = 1) :
    ∫ x, ⟪x, e⟫ ∂μ = 0 ∧ Var[fun x => ⟪x, e⟫; μ] = (∫ x, ‖x‖ ^ 2 ∂μ) / Module.finrank ℝ E := by
  have mp : ∀ (g : E ≃ₗᵢ[ℝ] E) (f : E → ℝ), ∫ x, f (g x) ∂μ = ∫ x, f x ∂μ := fun g f => by
    conv_rhs => rw [← hμ g]
    exact (integral_map_equiv g.toHomeomorph.toMeasurableEquiv f).symm
  have mean : ∫ x, ⟪x, e⟫ ∂μ = 0 := by
    have h := mp (LinearIsometryEquiv.neg ℝ) fun x => ⟪x, e⟫
    simp only [LinearIsometryEquiv.coe_neg, inner_neg_left, integral_neg] at h
    linarith
  have same : ∀ {a b : E}, ‖a‖ = ‖b‖ → ∫ x, ⟪x, a⟫ ^ 2 ∂μ = ∫ x, ⟪x, b⟫ ^ 2 ∂μ := fun {a b} h => by
    obtain ⟨g, hg⟩ := exists_swap a b h
    rw [← mp g fun x => ⟪x, b⟫ ^ 2]
    simp only [← hg, LinearIsometryEquiv.inner_map_map]
  set B := stdOrthonormalBasis ℝ E
  have ib : ∀ a : E, Integrable (fun x => ⟪x, a⟫ ^ 2) μ := fun a => by
    refine (h2.mul_const (‖a‖ ^ 2)).mono' (by fun_prop) (.of_forall fun x => ?_)
    rw [norm_of_nonneg (sq_nonneg _), ← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x a) 2
  have hs : ∫ x, ‖x‖ ^ 2 ∂μ = Module.finrank ℝ E * ∫ x, ⟪x, e⟫ ^ 2 ∂μ := by
    have h : ∀ x : E, ‖x‖ ^ 2 = ∑ i, ⟪x, B i⟫ ^ 2 := fun x => (B.sum_sq_inner_left x).symm
    simp only [h]
    rw [integral_finsetSum _ fun i _ => ib _, Finset.sum_congr rfl fun i _ => same (a := B i) (b := e) (by rw [B.norm_eq_one, he])]
    simp
  refine ⟨mean, ?_⟩
  have d0 : (Module.finrank ℝ E : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  rw [variance_eq_integral (by fun_prop), mean, hs]
  simp only [sub_zero]
  field_simp

end RTS.TextCleanMisc
