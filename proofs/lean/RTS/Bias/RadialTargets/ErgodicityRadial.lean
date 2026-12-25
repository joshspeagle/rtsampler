import RTS.Bias.RadialTargets.RadialTargetSymmetry

/-!
# Uniform geometric ergodicity for radial targets (paper: `thm:gauss-clean`(i), `prop:gc-ergodic`)

* `drift_flow`: the chain with exact trajectories has a drift condition, for every target of the class `Tame` and every length `S`.
* `erg_radial`: for a radial target in dimension `D ≥ 3` the discrete chains with noise are geometrically ergodic, with constants that do not depend
  on the number of steps, on the noise and on the multiplier. The stationary law is invariant under rotations.
* `erg_flow`: the same for the chain with exact trajectories, whose stationary law is the target.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal

namespace RTS.BiasErgodic

open Sampler Existence FlowMap FlowSteps ShadowThm ShadowDensity BiasHarris BiasAbstract BiasKernel BiasMain BiasTame BiasSource BiasRun BiasDrift BiasPath
  BiasEqui BiasShoot BiasDoeblin BiasRadial

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The kernel of the chain with exact trajectories of length `S`. -/
noncomputable def Pk (L : E → ℝ) (S : ℝ) : Kernel E E := ker (unif E) (fend (fld (scr L)) S)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- If the field does not depend on the noise, the trajectory does not either. -/
theorem run_same {B : Type*} {g : B → E → E} {F : E → E} (hg : ∀ ζ, g ζ = F) (T : List Sub) (K : ℕ) (ω : Fin K → B) (z : Phase E) :
    run g (moves T ω) z = (st F T)^[K] z := by
  induction K generalizing z with
  | zero => rw [moves_zero]; rfl
  | succ K ih => rw [(run_succ (g := g) T ω z).1, hg, ih, Function.iterate_succ_apply]

omit [MeasurableSpace E] [BorelSpace E] in
theorem nF_clean (L : E → ℝ) (l : List Sub) (S : ℝ) (K : ℕ) (x : E) (θ : Dir E × (Fin K → E)) :
    nF (scr L) (fun _ => 0) 1 l S K (x, θ) = cF L l S K (x, θ.1) := by
  have h : ∀ ζ : E, gn (scr L) (fun _ => 0) 1 ζ = fld (scr L) := fun ζ => by
    funext x; unfold gn fld; rw [zero_smul, add_zero, one_mul]
  change (run (gn (scr L) (fun _ => 0) 1) (moves (l.map (scale (S / K))) θ.2) (x, θ.1)).1 = _
  rw [run_same h]; rfl

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem lint_fst {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] {α : Measure A} {β : Measure B} [IsProbabilityMeasure β] {f : A → ℝ≥0∞}
    (hf : Measurable f) : ∫⁻ p, f p.1 ∂(α.prod β) = ∫⁻ x, f x ∂α := by
  have m : Measurable fun p : A × B => f p.1 := hf.comp measurable_fst
  rw [lintegral_prod _ m.aemeasurable]
  exact lintegral_congr fun x => by simp only [lintegral_const, measure_univ, mul_one]

variable [Nontrivial E] {L : E → ℝ} {m b M Γ γ : ℝ}

theorem meas_fend (h : Tame L m b M Γ γ) (S : ℝ) : Measurable (fend (fld (scr L)) S) := (measurable_flow_right (fld_lip h) S).fst

theorem markov_Pk (h : Tame L m b M Γ γ) (S : ℝ) : IsMarkovKernel (Pk L S) := markov_ker (meas_fend h S)

/-- The chain with exact trajectories has a drift condition. -/
theorem drift_flow (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {S lam : ℝ} (S0 : 0 < S) (l0 : 0 < lam) :
    ∃ q K₁ : ℝ, 0 ≤ q ∧ q < 1 ∧ 0 < K₁ ∧ Drift (Pk L S) (wt lam) q K₁ := by
  obtain ⟨q, K₁, q0, q1, k1, K₀, H⟩ := drift h pos_DKD DKD_sums.1 DKD_sums.2 hD S0 le_rfl l0 (sb := 0)
  refine ⟨q, K₁, q0, q1, k1, meas_wt lam, one_le_wt l0.le, q0, q1, k1, fun z => ?_⟩
  have mw : Measurable fun y : E => ENNReal.ofReal (wt lam y) := (meas_wt lam).ennreal_ofReal
  have mc : ∀ K, Measurable (cF L (DKD 1) S K) := fun K => (meas_wend h (DKD 1) S K).1.fst
  have mK : ∀ K, Measurable fun u : Dir E => ENNReal.ofReal (wt lam (cF L (DKD 1) S K (z, u))) := fun K => mw.comp ((mc K).comp measurable_prodMk_left)
  have bd : ∀ K ≥ K₀, ∫⁻ u, ENNReal.ofReal (wt lam (cF L (DKD 1) S K (z, u))) ∂unif E ≤ ENNReal.ofReal (q * wt lam z + K₁) := fun K hK => by
    have D := (H K hK (fun _ => 0) measurable_const (fun _ => by simp) 1 (by norm_num) (by norm_num)).drift z
    rw [lintegral_ker (meas_nF h.contScr.continuous.measurable measurable_const 1 (DKD 1) S K) mw] at D
    simp only [nF_clean] at D
    rwa [lint_fst (mK K)] at D
  have lim : ∀ u : Dir E, Tendsto (fun K : ℕ => ENNReal.ofReal (wt lam (cF L (DKD 1) S K (z, u)))) atTop
      (𝓝 (ENNReal.ofReal (wt lam (fend (fld (scr L)) S (z, u))))) := fun u => by
    have c : Continuous fun y : E => ENNReal.ofReal (wt lam y) := by
      refine ENNReal.continuous_ofReal.comp ?_
      unfold wt; fun_prop
    exact (c.tendsto _).comp ((continuous_fst.tendsto _).comp (wend_tendsto h DKD_sums.1 DKD_sums.2 S0 (z, u)))
  rw [Pk, lintegral_ker (meas_fend h S) mw]
  calc ∫⁻ u, ENNReal.ofReal (wt lam (fend (fld (scr L)) S (z, u))) ∂unif E
      = ∫⁻ u, liminf (fun K : ℕ => ENNReal.ofReal (wt lam (cF L (DKD 1) S K (z, u)))) atTop ∂unif E := lintegral_congr fun u => (lim u).liminf_eq.symm
    _ ≤ liminf (fun K : ℕ => ∫⁻ u, ENNReal.ofReal (wt lam (cF L (DKD 1) S K (z, u))) ∂unif E) atTop := lintegral_liminf_le mK
    _ ≤ _ := by
        refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
        filter_upwards [eventually_ge_atTop K₀] with K hK using bd K hK

/-- The target is stationary for the chain with exact trajectories. -/
theorem stat_flow (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S : ℝ) : Pk L S ∘ₘ pos L = pos L := by
  haveI := h.prob
  haveI := markov_Pk h S
  have R := rev_flow h.score hD S
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [Measure.lintegral_bind (Pk L S).measurable.aemeasurable hf.aemeasurable]
  have e : ∀ x, ∫⁻ y, f y ∂Pk L S x = ∫⁻ u, f (fend (fld (scr L)) S (x, u)) ∂unif E := fun x => by rw [Pk, lintegral_ker (meas_fend h S) hf]
  simp only [e]
  have m1 : Measurable fun p : E × Dir E => f (fend (fld (scr L)) S p) := hf.comp (meas_fend h S)
  rw [← lintegral_prod _ m1.aemeasurable]
  have s := R.sym (fun p => f p.2) (hf.comp measurable_snd)
  simp only [neg_zero, exp_zero, ENNReal.ofReal_one, mul_one] at s
  exact s.trans (lint_fst hf)

omit [Nontrivial E] in
/-- The image of a stationary law under a rotation is stationary. -/
theorem stat_rot {T : Kernel E E} [IsMarkovKernel T] (hT : Equi T) {μ : Measure E} (st : T ∘ₘ μ = μ) (g : E ≃ₗᵢ[ℝ] E) : T ∘ₘ (μ.map g) = μ.map g := by
  have mg := g.continuous.measurable
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have mFg : Measurable fun y => F (g y) := hF.comp mg
  rw [Measure.lintegral_bind T.measurable.aemeasurable hF.aemeasurable, lintegral_map hF.lintegral_kernel mg, lintegral_map hF mg]
  simp only [equi_lint hT g _ hF]
  conv_rhs => rw [← st]
  rw [Measure.lintegral_bind T.measurable.aemeasurable mFg.aemeasurable]

/-- The sublevel sets of the weight are balls. -/
theorem wt_ball {lam R : ℝ} (l0 : 0 < lam) (R1 : 1 ≤ R) {z : E} (hz : wt lam z ≤ R) : ‖z‖ ≤ log R / lam := by
  rw [le_div_iff₀ l0, mul_comm, Real.le_log_iff_exp_le (by linarith)]; exact hz

variable (hrot : ∀ (g : E ≃ₗᵢ[ℝ] E) x, L (g x) = L x)

include hrot

/-- Uniform geometric ergodicity of the discrete chains for a radial target. -/
theorem erg_radial (h : Tame L m b M Γ γ) (hD : 3 ≤ Module.finrank ℝ E) {l : List Sub} (hl : Pos l) (hr : l.reverse = l) (hd : dsum l = 1) (hk : ksum l = 1)
    {S sb Ls lam : ℝ} (S0 : 0 < S) (sb0 : 0 ≤ sb) (Ls0 : 0 ≤ Ls) (l0 : 0 < lam) :
    ∃ q K₁ C ρ M' : ℝ, ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ sg : E → ℝ, Lev sg sb Ls → (∀ (g : E ≃ₗᵢ[ℝ] E) x, sg (g x) = sg x) → ∀ a : ℝ, 1 / 2 ≤ a → a ≤ 2 →
      Drift (ker ((unif E).prod (noise E K)) (nF (scr L) sg a l S K)) (wt lam) q K₁ ∧
      ∃ μ, Erg (ker ((unif E).prod (noise E K)) (nF (scr L) sg a l S K)) (wt lam) C ρ M' μ ∧ ∀ g : E ≃ₗᵢ[ℝ] E, μ.map g = μ := by
  have hD2 : 2 ≤ Module.finrank ℝ E := by omega
  obtain ⟨q, K₁, q0, q1, k1, K₀, H⟩ := drift h hl hd hk hD2 S0 sb0 l0
  have p1 : 0 < 1 - q := by linarith
  obtain ⟨R, hR⟩ : ∃ R, R = 4 * (K₁ / (1 - q)) / (1 - q) + 1 := ⟨_, rfl⟩
  have R1 : 1 ≤ R := by rw [hR]; have : 0 ≤ 4 * (K₁ / (1 - q)) / (1 - q) := by positivity
                        linarith
  have R0' : 0 ≤ log R / lam := div_nonneg (Real.log_nonneg R1) l0.le
  obtain ⟨Λ, Λ1, hΛ⟩ := near_nF h hD2 l (B := log R / lam + 5 * S) S0 sb0 Ls0 (by positivity)
  obtain ⟨ϵ, ϵ0, n₀, n1, η, η0, ηt, dob⟩ := doeblin (E := E) hD S0 Λ1 R0' le_rfl
  obtain ⟨K₂, k2, hK₂⟩ := hΛ ϵ ϵ0
  obtain ⟨C, ρ, erg⟩ := erg_of (X := E) q0 q1 k1 (ENNReal.toReal_pos η0 ηt) n1 hR.symm.le
  have ms := h.contScr.continuous.measurable
  have hs : Rot (scr L) := scr_rot (h.smooth.differentiable (by norm_num)) hrot
  refine ⟨q, K₁, C, ρ, K₁ / (1 - q), max K₀ K₂, fun K hK sg hsg rsg a a1 a2 => ?_⟩
  have D := H K ((le_max_left _ _).trans hK) sg hsg.meas hsg.bd a a1 a2
  obtain ⟨lip, near⟩ := hK₂ K ((le_max_right _ _).trans hK) sg hsg a (by linarith) a2
  have K0 : 0 < K := lt_of_lt_of_le k2 ((le_max_right _ _).trans hK)
  have sh := shoot_nF hs sg a hl hr hd S0 K0 lip
  have eq : Equi (kr (Xn (scr L) sg a l S K) (noise E K)) := by rw [kr_Xn]; exact equi_nF ms hs hsg.meas rsg a l S K
  have mk := dob sh near eq
  haveI : IsMarkovKernel (ker ((unif E).prod (noise E K)) (nF (scr L) sg a l S K)) := markov_ker (meas_nF ms hsg.meas a l S K)
  obtain ⟨μ, hμ⟩ := erg _ _ D ⟨η, (ENNReal.ofReal_toReal ηt).le, fun z hz => mk z (wt_ball l0 R1 hz)⟩
  refine ⟨D, μ, hμ, fun g => ?_⟩
  haveI := hμ.prob
  have mg := g.continuous.measurable
  exact hμ.uniq _ ((Measure.isProbabilityMeasure_map_iff mg.aemeasurable).mpr inferInstance) (stat_rot (T := ker ((unif E).prod (noise E K)) (nF (scr L) sg a l S K)) eq hμ.stat g)

/-- Geometric ergodicity of the chain with exact trajectories for a radial target. -/
theorem erg_flow (h : Tame L m b M Γ γ) (hD : 3 ≤ Module.finrank ℝ E) {S lam : ℝ} (S0 : 0 < S) (l0 : 0 < lam) :
    ∃ q K₁ C ρ M' : ℝ, Drift (Pk L S) (wt lam) q K₁ ∧ Erg (Pk L S) (wt lam) C ρ M' (pos L) := by
  have hD2 : 2 ≤ Module.finrank ℝ E := by omega
  haveI := markov_Pk h S
  haveI := h.prob
  obtain ⟨q, K₁, q0, q1, k1, D⟩ := drift_flow h hD2 S0 l0
  have p1 : 0 < 1 - q := by linarith
  obtain ⟨R, hR⟩ : ∃ R, R = 4 * (K₁ / (1 - q)) / (1 - q) + 1 := ⟨_, rfl⟩
  have R1 : 1 ≤ R := by rw [hR]; have : 0 ≤ 4 * (K₁ / (1 - q)) / (1 - q) := by positivity
                        linarith
  have R0' : 0 ≤ log R / lam := div_nonneg (Real.log_nonneg R1) l0.le
  have hs : Rot (scr L) := scr_rot (h.smooth.differentiable (by norm_num)) hrot
  have par : ∀ (c : ℝ) (u : Dir E), ∃ k : ℝ, fld (scr L) (c • (u : E)) = k • (u : E) := fun c u =>
    ⟨(cod E : ℝ)⁻¹ * ⟪(u : E), scr L (c • (u : E))⟫, by
      unfold fld
      conv_lhs => rw [hs.par c u]
      rw [smul_smul]⟩
  obtain ⟨Λ, Λ1, hΛ⟩ := shoot_flow (B := log R / lam + 5 * S) (fld_lip h) par S0
  have sh := hΛ Λ le_rfl
  obtain ⟨ϵ, ϵ0, n₀, n1, η, η0, ηt, dob⟩ := doeblin (E := E) hD S0 Λ1 R0' le_rfl
  let X : E → Dir E × (Fin 0 → E) → E := fun x θ => (flow (fld (scr L)) S (x, θ.1)).1
  have mX : Measurable fun p : E × (Dir E × (Fin 0 → E)) => X p.1 p.2 :=
    (meas_fend h S).comp (f := fun p : E × (Dir E × (Fin 0 → E)) => (p.1, p.2.1)) (by fun_prop)
  have near : Near X (fun x u => (flow (fld (scr L)) S (x, u)).1) (noise E 0) ϵ Λ (log R / lam + 5 * S) := by
    refine ⟨mX, fun x u _ => ?_, univ, by simp, fun ω _ x u u' hx => ?_⟩
    · have : {ω : Fin 0 → E | ϵ < ‖X x (u, ω) - (flow (fld (scr L)) S (x, u)).1‖} = ∅ := by
        ext ω; simp only [X, sub_self, norm_zero, mem_setOf_eq, mem_empty_iff_false, iff_false, not_lt]; exact ϵ0.le
      rw [this, measure_empty]; exact zero_le
    · have := sh.lip x x u u' hx hx
      rwa [sub_self, norm_zero, zero_add] at this
  have ek : kr X (noise E 0) = Pk L S := by
    ext1 x
    rw [kr, Pk, ker_apply mX, ker_apply (meas_fend h S)]
    have mf : Measurable fun u : Dir E => fend (fld (scr L)) S (x, u) := (meas_fend h S).comp measurable_prodMk_left
    have e2 : (fun θ : Dir E × (Fin 0 → E) => X x θ) = (fun u : Dir E => fend (fld (scr L)) S (x, u)) ∘ Prod.fst := rfl
    rw [e2, ← Measure.map_map mf measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
  have eq : Equi (Pk L S) := fun g x => by
    have mr : Measurable (rotD g : Dir E → Dir E) := (g.continuous.comp continuous_subtype_val).measurable.subtype_mk
    have mf : ∀ x : E, Measurable fun u : Dir E => fend (fld (scr L)) S (x, u) := fun x => (meas_fend h S).comp measurable_prodMk_left
    rw [Pk, ker_apply (meas_fend h S), ker_apply (meas_fend h S), Measure.map_map g.continuous.measurable (mf x)]
    conv_rhs => rw [← LargeSquare.unif_rot g]
    rw [Measure.map_map (mf (g x)) mr]
    congr 1
    funext u
    have ray : IsRay (fld (scr L)) fun t => rotS g (flow (fld (scr L)) t (x, u)) := fun t => by
      obtain ⟨h1, h2⟩ := isRay_flow (F := fld (scr L)) (fld_lip h) (x, u) t
      have Lg : ∀ x : E, HasFDerivAt (g : E → E) (g.toContinuousLinearEquiv : E →L[ℝ] E) x := fun x => (g.toContinuousLinearEquiv : E →L[ℝ] E).hasFDerivAt
      refine ⟨(Lg _).comp_hasDerivAt t h1, ((Lg _).comp_hasDerivAt t h2).congr_deriv ?_⟩
      change g (tang (fld (scr L) (flow (fld (scr L)) t (x, u)).1) (flow (fld (scr L)) t (x, u)).2) =
        tang (fld (scr L) (g (flow (fld (scr L)) t (x, u)).1)) (g ((flow (fld (scr L)) t (x, u)).2 : E))
      have e3 : fld (scr L) (g (flow (fld (scr L)) t (x, u)).1) = g (fld (scr L) (flow (fld (scr L)) t (x, u)).1) := by
        unfold fld; rw [hs, map_smul]
      rw [e3, tang, tang, g.inner_map_map, map_sub, map_smul]
    have := ray.eq_flow (fld_lip h) S
    simp only [flow_zero (fld_lip h)] at this
    exact congrArg Prod.fst this
  have mk := dob sh near (by rw [ek]; exact eq)
  rw [ek] at mk
  obtain ⟨C, ρ, erg⟩ := erg_of (X := E) q0 q1 k1 (ENNReal.toReal_pos η0 ηt) n1 hR.symm.le
  obtain ⟨μ, hμ⟩ := erg _ _ D ⟨η, (ENNReal.ofReal_toReal ηt).le, fun z hz => mk z (wt_ball l0 R1 hz)⟩
  have : pos L = μ := hμ.uniq _ h.prob (stat_flow h hD2 S)
  rw [← this] at hμ
  exact ⟨q, K₁, C, ρ, _, D, hμ⟩

end RTS.BiasErgodic
