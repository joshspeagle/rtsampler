import RTS.Bias.NoisySchemes.NoisyRandomStepErgodic

/-!
# Uniform ergodicity of the chain with noisy scores and random steps (paper: `prop:noisy-scheme`(i), compare `prop:gc-ergodic`)

`near_x`: with a probability close to one the noisy trajectories are close to the flow and Lipschitz in the first velocity.
`erg_x`: for a radial target in dimension `D ≥ 3` the refreshed chains are geometrically ergodic with constants that do not
depend on the number of steps and on the noise level.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal

namespace RTS.NmixMinor

open Sampler Existence FlowMap FlowSteps ShadowThm ShadowDensity BiasKernel BiasMain BiasTame BiasSource BiasRun BiasDrift
    MixtWord
open BiasHarris BiasAbstract BiasShoot BiasDoeblin BiasErgodic
open NmixWord NmixMerge NmixSum NmixChain NmixErg BiasEqui BiasRadial
open BiasPath (N2 N2_nonneg ex arcs run_dev)
open CoordPath (seqL cons cons_law measurable_cons)
open BiasExp (em em_nonneg)

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem ex_pn (A Λ Sg : ℝ) (l : List Sub) : ∀ ω : ℕ → E, ex (fun ζ : E => A + Sg * ‖ζ‖) (fun _ => Λ) (pn l ω) =
    darc l + karc l * (2 * A + Λ) + 2 * Sg * ns l ω := by
  induction l with
  | nil => intro ω; simp [pn, ex, darc, karc, ns]
  | cons s l ih =>
    intro ω
    cases s with
    | drift a => simp only [pn, ex, darc, karc, ns, ih (sh ω), abs_nonneg]; ring
    | kick a => simp only [pn, ex, darc, karc, ns, ih (sh ω)]; ring

theorem arcs_pn (l : List Sub) : ∀ ω : ℕ → E, arcs (pn l ω) = darc l := by
  induction l with
  | nil => intro ω; rfl
  | cons s l ih => intro ω; cases s <;> simp only [pn, arcs, darc, ih (sh ω)]

variable [MeasurableSpace E] [BorelSpace E] {L : E → ℝ} {m b M Γ γ : ℝ}

/-- The dependence of a trajectory on the start, if the sum of the noises is bounded. -/
theorem lip_rn (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {S B Sg c₁ : ℝ} (S0 : 0 ≤ S) (B0 : 0 ≤ B) (Sg0 : 0 ≤ Sg)
    (c0 : 0 ≤ c₁) :
    ∃ Λ, 1 ≤ Λ ∧ ∀ σ, |σ| ≤ Sg → ∀ l, Ad S l → ∀ ω : ℕ → E, ns l ω ≤ c₁ → ∀ z z' : Phase E, ‖z.1‖ ≤ B → ‖z'.1‖ ≤ B →
      ‖(rn L σ l ω z).1 - (rn L σ l ω z').1‖ ≤ Λ * (‖z.1 - z'.1‖ + ‖(z.2 : E) - z'.2‖) := by
  have M0 := h.M0
  obtain ⟨A, hA⟩ : ∃ A, A = ‖scr L 0‖ + M * (B + S) := ⟨_, rfl⟩
  have A0 : 0 ≤ A := by rw [hA]; positivity
  have ci : 0 ≤ (cod E : ℝ)⁻¹ := by positivity
  have ci1 : (cod E : ℝ)⁻¹ ≤ 1 := BiasPath.cod_inv hD
  refine ⟨exp (S + S * (2 * A + M) + 2 * Sg * c₁), one_le_exp (by positivity), fun σ hσ l hl ω hω z z' hz hz' => ?_⟩
  have hG : ∀ ζ y : E, ‖y - 0‖ ≤ B + S → ‖nf L σ ζ y‖ ≤ A + Sg * ‖ζ‖ := fun ζ y hy => by
    rw [sub_zero] at hy
    rw [nf, norm_smul, Real.norm_of_nonneg ci]
    refine (mul_le_of_le_one_left (norm_nonneg _) ci1).trans ((norm_add_le _ _).trans (add_le_add ?_ ?_))
    · rw [hA]; exact (h.growth y).trans (by have := mul_le_mul_of_nonneg_left hy M0.le; linarith)
    · rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right hσ (norm_nonneg _)
  have hL : ∀ ζ y y' : E, ‖y - 0‖ ≤ B + S → ‖y' - 0‖ ≤ B + S → ‖nf L σ ζ y - nf L σ ζ y'‖ ≤ M * ‖y - y'‖ :=
      fun ζ y y' _ _ => by
    rw [nf, nf, ← smul_sub, add_sub_add_right_eq_sub, norm_smul, Real.norm_of_nonneg ci]
    exact (mul_le_of_le_one_left (norm_nonneg _) ci1).trans (h.lip y y')
  have dz : ∀ y : Phase E, ‖y.1‖ ≤ B → ‖y.1 - 0‖ + arcs (pn l ω) ≤ B + S := fun y hy => by
    rw [sub_zero, arcs_pn]; exact add_le_add hy hl.d
  have r :=
      (run_dev (g := nf L σ) (G := fun ζ : E => A + Sg * ‖ζ‖) (Λ := fun _ => M) (fun ζ => by positivity) (fun _ => M0.le) hG hL
          (pn l ω)
    z z' (dz z hz) (dz z' hz')).1
  refine (le_trans (le_add_of_nonneg_right (norm_nonneg _)) r).trans
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (by positivity))
  rw [ex_pn]
  have h1 : karc l * (2 * A + M) ≤ S * (2 * A + M) := mul_le_mul_of_nonneg_right hl.k (by positivity)
  have h2 : 2 * Sg * ns l ω ≤ 2 * Sg * c₁ := mul_le_mul_of_nonneg_left hω (by positivity)
  have := hl.d
  linarith

section near

variable {J : Type} [MeasurableSpace J] [Finite J] [MeasurableSingletonClass J] {α : J → ℝ} {T : J → List Sub} (P : Measure J)
    [IsProbabilityMeasure P]

/-- **The noisy trajectories are close to the flow and Lipschitz** with a probability close to one. -/
theorem near_x (h : Tame L m b M Γ γ) (hT : ∀ j, Stp (α j) (T j)) (hD : 2 ≤ Module.finrank ℝ E) {S Sg B : ℝ} (S0 : 0 < S)
    (Sg0 : 0 ≤ Sg)
    (B0 : 0 ≤ B) : ∃ Λ₂, 1 ≤ Λ₂ ∧ ∀ ϵ, 0 < ϵ → ∃ K₀ : ℕ, 0 < K₀ ∧ ∀ K ≥ K₀, ∀ σ, |σ| ≤ Sg → ∀ Λ, Λ₂ ≤ Λ →
      Near (fun x θ => xF L α T S K σ (x, θ)) (fun x u => (flow (fld (scr L)) S (x, u)).1)
          ((seqL P).prod (seqL (stdGaussian E))) ϵ Λ B := by
  obtain ⟨C₂, hC₂⟩ : ∃ C₂, C₂ = exp ((S + 1) * em E 1) := ⟨_, rfl⟩
  have C20 : 0 < C₂ := by rw [hC₂]; exact exp_pos _
  obtain ⟨Λ₂, L2, hΛ⟩ := lip_rn h hD (S := S + 1) (B := B) (Sg := Sg) (c₁ := 4 * C₂) (by linarith) B0 Sg0 (by positivity)
  obtain ⟨C, C0, hC⟩ := NmixNear.near_traj (α := α) (T := T) h hD hT B0 S0.le Sg0
  refine ⟨Λ₂, L2, fun ϵ ϵ0 => ?_⟩
  obtain ⟨K₂, hK₂⟩ := exists_nat_ge (max S (8 * C * S / ϵ ^ 2))
  refine ⟨K₂ + 1, by omega, fun K hK σ hσ Λ hΛ2 => ?_⟩
  have K0 : 0 < K := by omega
  have K0' : (0 : ℝ) < K := by exact_mod_cast K0
  have KK₂ : (K₂ : ℝ) ≤ K := by exact_mod_cast (show K₂ ≤ K by omega)
  have KS : S ≤ K := (le_max_left _ _).trans (hK₂.trans KK₂)
  have KC : 8 * C * S / ϵ ^ 2 ≤ K := (le_max_right _ _).trans (hK₂.trans KK₂)
  have t0 : 0 ≤ S / K := by positivity
  have t1 : S / K ≤ 1 := by rw [div_le_one K0']; exact KS
  have eS : (K : ℝ) * (S / K) = S := by field_simp
  obtain ⟨mE, mF, -⟩ := meas_x h α T S K σ
  refine ⟨mF, fun x u hx => ?_, {q | ns (xw α T S K q.1) q.2 ≤ 4 * C₂}, ?_, fun q hq x u u' hx => ?_⟩
  · -- close to the flow
    have mN : ∀ l, Measurable fun ω : ℕ → E => N2 (rn L σ l ω (x, u)) (fl L S (x, u)) := fun l =>
      BiasPath.meas_N2 ((meas_rn h σ l).1.comp (f := fun ω : ℕ → E => ((x, u), ω)) (measurable_const.prodMk measurable_id))
          measurable_const
    obtain ⟨m1, b1⟩ := pair_bd P α T S K (g := fun l ω => N2 (rn L σ l ω (x, u)) (fl L S (x, u))) mN (C := C * (S / K))
        fun c => by
      have := (hC σ hσ (S / K) t0 t1 (ch K c) (by rw [ch_len, eS]) (x, u) hx).1
      rw [ch_len, eS] at this
      exact this
    have mk := markov m1 (Q := ϵ ^ 2) (η := 1 / 8) (by positivity) b1 (by
      rw [div_le_iff₀ (by positivity)] at KC
      rw [mul_div_assoc', div_le_iff₀ K0']; linarith)
    refine (measure_mono fun q hq => ?_).trans mk
    rw [mem_setOf_eq] at hq ⊢
    have h1 : ϵ ^ 2 < ‖xF L α T S K σ (x, (u, q)) - (flow (fld (scr L)) S (x, u)).1‖ ^ 2 :=
        pow_lt_pow_left₀ hq ϵ0.le (by norm_num)
    refine h1.trans_le ?_
    unfold N2
    exact le_add_of_nonneg_right (sq_nonneg _)
  · -- the set of the small noises
    obtain ⟨m1, b1⟩ := pair_bd P α T S K (g := fun l (ω : ℕ → E) => ns l ω) meas_ns (C := C₂) fun c => by
      have ad := xw_ad (α := α) (T := T) hT K0 S0.le KS c
      refine (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ?_).trans
          ((ns_mom 1 _ ad.s).trans (ENNReal.ofReal_le_ofReal ?_))
      · rw [one_mul]; have := add_one_le_exp (ns (xw α T S K c) ω); linarith
      · rw [hC₂]; exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right ad.k (em_nonneg _))
    have mk := markov m1 (Q := 4 * C₂) (η := 1 / 4) (by positivity) b1 (by linarith)
    refine (measure_mono fun q hq => ?_).trans mk
    rw [mem_compl_iff, mem_setOf_eq, not_le] at hq
    exact hq
  · -- the Lipschitz bound
    have ad := xw_ad (α := α) (T := T) hT K0 S0.le KS q.1
    have := hΛ σ hσ _ ad q.2 hq (x, u) (x, u') hx hx
    rw [sub_self, norm_zero, zero_add] at this
    exact this.trans (mul_le_mul_of_nonneg_right hΛ2 (norm_nonneg _))

variable [Nontrivial E]

/-- **Uniform geometric ergodicity** of the chains with noisy scores and random steps for a radial target. -/
theorem erg_x (hrot : ∀ (g : E ≃ₗᵢ[ℝ] E) x, L (g x) = L x) (h : Tame L m b M Γ γ) (hD : 3 ≤ Module.finrank ℝ E)
    (hT : ∀ j, Stp (α j) (T j)) {S Sg lam : ℝ} (S0 : 0 < S) (Sg0 : 0 ≤ Sg) (l0 : 0 < lam) :
    ∃ q K₁ C ρ M' : ℝ, ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ σ, |σ| ≤ Sg → Drift (Xk L α T S K σ P) (wt lam) q K₁ ∧
      ∃ μ, Erg (Xk L α T S K σ P) (wt lam) C ρ M' μ ∧ ∀ g : E ≃ₗᵢ[ℝ] E, μ.map g = μ := by
  have hD2 : 2 ≤ Module.finrank ℝ E := by omega
  obtain ⟨q, K₁, q0, q1, k1, K₀, H⟩ := drift_x (Sg := Sg) P h hT hD2 S0 l0
  have p1 : 0 < 1 - q := by linarith
  obtain ⟨R, hR⟩ : ∃ R, R = 4 * (K₁ / (1 - q)) / (1 - q) + 1 := ⟨_, rfl⟩
  have R1 : 1 ≤ R := by
    rw [hR]; have : 0 ≤ 4 * (K₁ / (1 - q)) / (1 - q) := by positivity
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
  obtain ⟨Λ₂, Λ2, hΛ₂⟩ := near_x P h hT hD2 S0 Sg0 B0
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = max Λ₁ Λ₂ := ⟨_, rfl⟩
  have L1 : 1 ≤ Λ := by rw [hΛ]; exact Λ1.trans (le_max_left _ _)
  have sh := hΛ₁ Λ (by rw [hΛ]; exact le_max_left _ _)
  obtain ⟨ϵ, ϵ0, n₀, n1, η, η0, ηt, dob⟩ := doeblin (E := E) hD S0 L1 R0' le_rfl
  obtain ⟨K₂, k2, hK₂⟩ := hΛ₂ ϵ ϵ0
  obtain ⟨C, ρ, erg⟩ := erg_of (X := E) q0 q1 k1 (ENNReal.toReal_pos η0 ηt) n1 hR.symm.le
  refine ⟨q, K₁, C, ρ, K₁ / (1 - q), max K₀ K₂, fun K hK σ hσ => ?_⟩
  have D : Drift (Xk L α T S K σ P) (wt lam) q K₁ := H K ((le_max_left _ _).trans hK) σ hσ
  have near := hK₂ K ((le_max_right _ _).trans hK) σ hσ Λ (by rw [hΛ]; exact le_max_right _ _)
  have ek : kr (fun x θ => xF L α T S K σ (x, θ)) ((seqL P).prod (seqL (stdGaussian E))) = Xk L α T S K σ P := rfl
  have eq : Equi (Xk L α T S K σ P) := equi_x P h hs α T S K σ
  have mk := dob sh near (by rw [ek]; exact eq)
  rw [ek] at mk
  haveI : IsMarkovKernel (Xk L α T S K σ P) := markov_x P h α T S K σ
  obtain ⟨μ, hμ⟩ := erg _ _ D ⟨η, (ENNReal.ofReal_toReal ηt).le, fun z hz => mk z (wt_ball l0 R1 hz)⟩
  refine ⟨D, μ, hμ, fun g => ?_⟩
  haveI := hμ.prob
  have mg := g.continuous.measurable
  exact hμ.uniq _ ((Measure.isProbabilityMeasure_map_iff mg.aemeasurable).mpr inferInstance)
    (stat_rot (T := Xk L α T S K σ P) eq hμ.stat g)

end near

end RTS.NmixMinor
