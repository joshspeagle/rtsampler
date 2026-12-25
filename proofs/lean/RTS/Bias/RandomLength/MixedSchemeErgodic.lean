import RTS.Bias.RandomLength.MixedSchemeDrift

/-!
# Uniform geometric ergodicity for steps with different schemes (paper: `prop:random-scheme`, compare `prop:gc-ergodic`)

`erg_mix`: for a radial target in dimension `D ≥ 3` the refreshed chains in which every step draws its scheme independently
are geometrically ergodic, with constants that do not depend on the number of steps. The trajectories are close to the flow
for every word (`conv_mix`), so that the minorization of `BiasDoeblin.doeblin` applies with the flow as the reference.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal

namespace RTS.MixtErg

open Sampler Existence FlowMap FlowSteps ShadowThm ShadowDensity BiasHarris BiasAbstract BiasKernel BiasMain BiasTame
    BiasSource BiasRun BiasDrift
  BiasEqui BiasShoot BiasDoeblin BiasRadial BiasErgodic MixtWord MixtDrift

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {J : Type} [MeasurableSpace J]

/-- The refreshed chain with `K` steps of size `S/K`, each with a scheme that is drawn from `P` independently of everything
else. -/
noncomputable def Mk (L : E → ℝ) (l : J → List Sub) (P : Measure J) (S : ℝ) (K : ℕ) : Kernel E E :=
  ker ((unif E).prod (Measure.pi fun _ : Fin K => P)) (mF L l S K)

variable [Fintype J] [MeasurableSingletonClass J] {L : E → ℝ} {l : J → List Sub} {m b M Γ γ : ℝ}

/-- The trajectories with the choices `ω`, as a family over a type in the universe of `E`. -/
noncomputable def Xm (L : E → ℝ) (l : J → List Sub) (S : ℝ) (K : ℕ) : E → Dir E × ULift.{u} (Fin K → J) → E :=
    fun x θ => mF L l S K (x, (θ.1, θ.2.down))

theorem meas_Xm (h : Tame L m b M Γ γ) (l : J → List Sub) (S : ℝ) (K : ℕ) :
    Measurable fun p : E × (Dir E × ULift.{u} (Fin K → J)) => Xm L l S K p.1 p.2 :=
  (meas_mix h l S K).1.comp (f := fun p : E × (Dir E × ULift.{u} (Fin K → J)) => (p.1, (p.2.1, p.2.2.down)))
    (measurable_fst.prodMk
        ((measurable_fst.comp measurable_snd).prodMk (measurable_down.comp (measurable_snd.comp measurable_snd))))

variable [Nontrivial E] (P : Measure J) [IsProbabilityMeasure P]

theorem markov_Mk (h : Tame L m b M Γ γ) (l : J → List Sub) (S : ℝ) (K : ℕ) : IsMarkovKernel (Mk L l P S K) :=
    markov_ker (meas_mix h l S K).1

theorem kr_Xm (h : Tame L m b M Γ γ) (l : J → List Sub) (S : ℝ) (K : ℕ) :
    kr (Xm L l S K) ((Measure.pi fun _ : Fin K => P).map ULift.up) = Mk L l P S K := by
  have m1 := (meas_mix h l S K).1
  have m2 := meas_Xm h l S K
  haveI : IsProbabilityMeasure ((Measure.pi fun _ : Fin K => P).map (ULift.up : (Fin K → J) → ULift.{u} (Fin K → J))) :=
    (Measure.isProbabilityMeasure_map_iff measurable_up.aemeasurable).mpr inferInstance
  ext1 x
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [kr, Mk, lintegral_ker m2 hf, lintegral_ker m1 hf]
  have mp : MeasurePreserving (Prod.map (id : Dir E → Dir E) (ULift.up : (Fin K → J) → ULift.{u} (Fin K → J)))
      ((unif E).prod (Measure.pi fun _ : Fin K => P)) ((unif E).prod ((Measure.pi fun _ : Fin K => P).map ULift.up)) :=
    (MeasurePreserving.id (unif E)).prod ⟨measurable_up, rfl⟩
  have m3 : Measurable fun θ : Dir E × ULift.{u} (Fin K → J) => f (Xm L l S K x θ) := hf.comp (m2.comp measurable_prodMk_left)
  exact (mp.lintegral_comp m3).symm

/-- Uniform geometric ergodicity of the discrete chains with random schemes for a radial target. -/
theorem erg_mix (hrot : ∀ (g : E ≃ₗᵢ[ℝ] E) x, L (g x) = L x) (h : Tame L m b M Γ γ) (hD : 3 ≤ Module.finrank ℝ E)
    (hl : ∀ j, Pos (l j))
    (hd : ∀ j, dsum (l j) = 1) (hk : ∀ j, ksum (l j) = 1) {S lam : ℝ} (S0 : 0 < S) (l0 : 0 < lam) :
    ∃ q K₁ C ρ M' : ℝ, ∃ K₀ : ℕ, ∀ K ≥ K₀, Drift (Mk L l P S K) (wt lam) q K₁ ∧
      ∃ μ, Erg (Mk L l P S K) (wt lam) C ρ M' μ ∧ ∀ g : E ≃ₗᵢ[ℝ] E, μ.map g = μ := by
  have hD2 : 2 ≤ Module.finrank ℝ E := by omega
  have ha : ∀ j, darc (l j) = 1 := fun j => by rw [(hl j).dsum, hd]
  have hk' : ∀ j, karc (l j) = 1 := fun j => by rw [karc_pos (hl j), hk]
  obtain ⟨q, K₁, q0, q1, k1, K₀, H⟩ := drift_mix P h hl hd hk hD2 S0 l0
  have p1 : 0 < 1 - q := by linarith
  obtain ⟨R, hR⟩ : ∃ R, R = 4 * (K₁ / (1 - q)) / (1 - q) + 1 := ⟨_, rfl⟩
  have R1 : 1 ≤ R := by rw [hR]; have : 0 ≤ 4 * (K₁ / (1 - q)) / (1 - q) := by positivity
                        linarith
  have R0' : 0 ≤ log R / lam := div_nonneg (Real.log_nonneg R1) l0.le
  have B0 : 0 ≤ log R / lam + 5 * S := by positivity
  have hs : Rot (scr L) := scr_rot (h.smooth.differentiable (by norm_num)) hrot
  have par : ∀ (c : ℝ) (u : Dir E), ∃ k : ℝ, fld (scr L) (c • (u : E)) = k • (u : E) := fun c u =>
    ⟨(cod E : ℝ)⁻¹ * ⟪(u : E), scr L (c • (u : E))⟫, by
      unfold fld
      conv_lhs => rw [hs.par c u]
      rw [smul_smul]⟩
  obtain ⟨Λ₁, Λ1, hΛ₁⟩ := shoot_flow (B := log R / lam + 5 * S) (fld_lip h) par S0
  obtain ⟨Λ₂, Λ2, hΛ₂⟩ := st_lip h B0 S0.le
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = max Λ₁ Λ₂ := ⟨_, rfl⟩
  have L1 : 1 ≤ Λ := by rw [hΛ]; exact Λ1.trans (le_max_left _ _)
  have sh := hΛ₁ Λ (by rw [hΛ]; exact le_max_left _ _)
  obtain ⟨ϵ, ϵ0, n₀, n1, η, η0, ηt, dob⟩ := doeblin (E := E) hD S0 L1 R0' le_rfl
  obtain ⟨C₀, C00, hC₀⟩ := conv_mix (fld_lip h) hd hk ha (log R / lam + 5 * S) S0.le
  obtain ⟨K₂, hK₂⟩ := exists_nat_ge (max S (C₀ * S / ϵ))
  obtain ⟨C, ρ, erg⟩ := erg_of (X := E) q0 q1 k1 (ENNReal.toReal_pos η0 ηt) n1 hR.symm.le
  refine ⟨q, K₁, C, ρ, K₁ / (1 - q), max K₀ (K₂ + 1), fun K hK => ?_⟩
  have D : Drift (Mk L l P S K) (wt lam) q K₁ := H K ((le_max_left _ _).trans hK)
  have hK' : K₂ + 1 ≤ K := (le_max_right _ _).trans hK
  have K0 : 0 < K := by omega
  have K0' : (0 : ℝ) < K := by exact_mod_cast K0
  have KK₂ : (K₂ : ℝ) ≤ K := by exact_mod_cast (show K₂ ≤ K by omega)
  have SK : S ≤ K := (le_max_left _ _).trans (hK₂.trans KK₂)
  have KC : C₀ * S / ϵ ≤ K := (le_max_right _ _).trans (hK₂.trans KK₂)
  have t0 : 0 ≤ S / K := by positivity
  have t1 : S / K ≤ 1 := by rw [div_le_one K0']; exact SK
  haveI : IsProbabilityMeasure ((Measure.pi fun _ : Fin K => P).map (ULift.up : (Fin K → J) → ULift.{u} (Fin K → J))) :=
    (Measure.isProbabilityMeasure_map_iff measurable_up.aemeasurable).mpr inferInstance
  have near : Near (Xm L l S K) (fun x u => (flow (fld (scr L)) S (x, u)).1) ((Measure.pi fun _ : Fin K => P).map ULift.up) ϵ Λ
      (log R / lam + 5 * S) := by
    refine ⟨meas_Xm h l S K, fun x u hx => ?_, univ, by simp, fun ω _ x u u' hx => ?_⟩
    · have : {ω : ULift.{u} (Fin K → J) | ϵ < ‖Xm L l S K x (u, ω) - (flow (fld (scr L)) S (x, u)).1‖} = ∅ := by
        ext ω
        simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_lt]
        have len : ((List.ofFn ω.down).length : ℝ) * (S / K) = S := by rw [List.length_ofFn]; field_simp
        have c := hC₀ (S / K) t0 t1 (List.ofFn ω.down) len.le (x, u) hx
        rw [len, Prod.dist_eq] at c
        have c1 := (le_max_left _ _).trans c
        rw [dist_eq_norm] at c1
        refine c1.trans ?_
        rw [div_le_iff₀ ϵ0] at KC
        rw [mul_div_assoc', div_le_iff₀ K0']; linarith
      rw [this, measure_empty]; exact zero_le
    · have len := len_mul S0.le ω.down
      have := hΛ₂ (mw l (S / K) (List.ofFn ω.down)) (by rw [darc_mw t0 ha]; exact len) (by rw [karc_mw t0 hk']; exact len)
          (x, u) (x, u') hx hx
      rw [sub_self, norm_zero, zero_add] at this
      refine this.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      rw [hΛ]; exact le_max_right _ _
  have ek := kr_Xm P h l S K
  have eq : Equi (Mk L l P S K) := equi_mix P h hs l S K
  have mk := dob sh near (by rw [ek]; exact eq)
  rw [ek] at mk
  haveI : IsMarkovKernel (Mk L l P S K) := markov_Mk P h l S K
  obtain ⟨μ, hμ⟩ := erg _ _ D ⟨η, (ENNReal.ofReal_toReal ηt).le, fun z hz => mk z (wt_ball l0 R1 hz)⟩
  refine ⟨D, μ, hμ, fun g => ?_⟩
  haveI := hμ.prob
  have mg := g.continuous.measurable
  exact hμ.uniq _ ((Measure.isProbabilityMeasure_map_iff mg.aemeasurable).mpr inferInstance)
      (stat_rot (T := Mk L l P S K) eq hμ.stat g)

end RTS.MixtErg
