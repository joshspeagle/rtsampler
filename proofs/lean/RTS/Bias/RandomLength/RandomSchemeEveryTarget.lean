import RTS.Bias.NoisySchemes.NoisyErgodicEveryTarget
import RTS.Bias.RandomLength.RandomScheme
import RTS.Bias.EveryLength.BiasEveryLength
import RTS.Bias.ShortTrajectories.MixturesLogisticRegular

/-!
# A random scheme for every step, for every regular target (paper: `prop:random-scheme`)

Every statement holds for every regular target in dimension `D ≥ 2` and every trajectory length `S > 0`.

* `mix_any`: geometric ergodicity uniformly in the number of steps, for finitely many compositions of drifts and exact kicks
  with nonnegative arcs. If the target is radial, then the stationary laws are invariant under rotations.
* `pot_any`, `pot_same`: the equation for the function `a` of a composition has exactly one solution with the growth bound and
  mean zero.
* `random_any`: parts (i) and (ii). `random_gauss_any`: part (iii) on the standard Gaussian in every dimension `D ≥ 2`.
* `coin_any`, `gauss_coin_any`, `rdkd_any`, `rdkd_second_any`: DKD with probability `p` and KDK with probability `1 - p`.
* `logistic_coin`: the same on logistic regression with a Gaussian prior, a target without any symmetry.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal

namespace RTS.NanyMix

open FlowSteps hiding Pot
open Sampler FlowMap ShadowThm ShadowDensity ShadowWord ShadowGauss BiasHarris BiasAbstract BiasKernel BiasMain BiasTame
  BiasSource BiasRun BiasErgodic BiasDrift BiasGauss BiasEqui BiasRadial BiasPot BiasExp GaussianStart MixtWord MixtDrift MixtErg
  MixtBias MixtMain
open ClasDoeb ClasNear
open BiasNoise (Pot)
open ZigNoise (Reg)

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {J : Type} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J] {L : E → ℝ} {l : J → List Sub} {m b M Γ γ S lam : ℝ}

/-! ### Ergodicity -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem ns_zero (l : List Sub) : NmixWord.ns l (fun _ : ℕ => (0 : E)) = 0 := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    have e : NmixWord.sh (fun _ : ℕ => (0 : E)) = fun _ => 0 := rfl
    rw [NmixWord.ns, e, ih, norm_zero, mul_zero, add_zero]

/-- **First and second differences of clean trajectories.** The bound depends on the list of the sub-moves only through the
bound `S` of the arcs. -/
theorem st_reg (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {R : ℝ} (R0 : 0 ≤ R) (S0 : 0 ≤ S) :
    ∃ C, 1 ≤ C ∧ ∀ l, NmixWord.Ad S l → Reg (st (fld (scr L)) l) R C := by
  obtain ⟨C, C1, H⟩ := NanyReg.rn_reg h hD (N := 0) (Sg := 0) R0 S0 le_rfl le_rfl
  refine ⟨C, C1, fun l hl => ?_⟩
  have := H 0 (by simp) l hl (fun _ => 0) (ns_zero l).le
  have e : NmixWord.rn L 0 l (fun _ => (0 : E)) = st (fld (scr L)) l := funext fun z => (NmixWord.rn_clean l _ z).1
  rwa [e] at this

variable (P : Measure J) [IsProbabilityMeasure P]

/-- **Uniform geometric ergodicity** of the chains that draw a scheme for every step, for every regular target. -/
theorem mix_any [Nontrivial E] (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (hl : ∀ j, Pos (l j))
    (hd : ∀ j, dsum (l j) = 1) (hk : ∀ j, ksum (l j) = 1) (S0 : 0 < S) (l0 : 0 < lam) :
    ∃ q K₁ C ρ M' : ℝ, ∃ K₀ : ℕ, ∀ K ≥ K₀, Drift (Mk L l P S K) (wt lam) q K₁ ∧
      ∃ μ, Erg (Mk L l P S K) (wt lam) C ρ M' μ ∧
        ((∀ (g : E ≃ₗᵢ[ℝ] E) x, L (g x) = L x) → ∀ g : E ≃ₗᵢ[ℝ] E, μ.map g = μ) := by
  have hF := fld_lip h
  have ha : ∀ j, darc (l j) = 1 := fun j => by rw [(hl j).dsum, hd]
  have hk' : ∀ j, karc (l j) = 1 := fun j => by rw [karc_pos (hl j), hk]
  obtain ⟨q, K₁, q0, q1, k1, K₂, D⟩ := drift_mix P h hl hd hk hD S0 l0
  obtain ⟨R, r, hR, -, hr⟩ := GapErg.radius (E := E) q1 k1 l0
  have pth : ∀ z, ‖(fl L S z).1 - z.1‖ ≤ S := fun z => (disp_flow hF S z).trans (by rw [abs_of_pos S0])
  obtain ⟨R₀, R00, dob⟩ := doeblin_fix (continuous_flow_right hF S) (flow_flip_flow hF S) S0.le pth (far_all h hD S0)
  obtain ⟨Cr, Cr1, HC⟩ := st_reg h hD (R := R₀) R00 S0.le
  obtain ⟨Cf, Cf1, HF⟩ := ZigErg.flow_reg h hD R00 S0.le
  obtain ⟨δ₂, δ20, dob⟩ := dob (max Cr Cf) (le_max_of_le_left (by linarith))
    (ClasErg.reg_mono (HF S S0.le le_rfl) (le_max_right _ _))
  obtain ⟨n, R₁, δ₁, n1, R10, δ10, dob⟩ := dob r
  obtain ⟨ε, ε0, dob⟩ := dob 1 one_pos
  obtain ⟨C₀, C00, hC₀⟩ := conv_mix hF hd hk ha (max R₀ R₁) S0.le
  obtain ⟨K₃, hK₃⟩ := exists_nat_ge (max S (C₀ * S / min δ₁ δ₂))
  obtain ⟨C, ρ, e⟩ := erg_of (X := E) q0 q1 k1 ε0 n1 hR
  refine ⟨q, K₁, C, ρ, K₁ / (1 - q), max K₂ (K₃ + 1), fun K hK => ?_⟩
  have d : Drift (Mk L l P S K) (wt lam) q K₁ := D K ((le_max_left _ _).trans hK)
  have hK' : K₃ + 1 ≤ K := (le_max_right _ _).trans hK
  have K0 : 0 < K := by omega
  have K0' : (0 : ℝ) < K := by exact_mod_cast K0
  have KK : (K₃ : ℝ) ≤ K := by exact_mod_cast (show K₃ ≤ K by omega)
  have SK : S ≤ K := (le_max_left _ _).trans (hK₃.trans KK)
  have KC : C₀ * S / min δ₁ δ₂ ≤ K := (le_max_right _ _).trans (hK₃.trans KK)
  have δ0 : 0 < min δ₁ δ₂ := lt_min δ10 δ20
  have t0 : 0 ≤ S / K := by positivity
  have t1 : S / K ≤ 1 := by rw [div_le_one K0']; exact SK
  haveI : IsMarkovKernel (Mk L l P S K) := markov_Mk P h l S K
  haveI : IsProbabilityMeasure ((Measure.pi fun _ : Fin K => P).map (ULift.up : (Fin K → J) → ULift.{u} (Fin K → J))) :=
    (Measure.isProbabilityMeasure_map_iff measurable_up.aemeasurable).mpr inferInstance
  -- the trajectories are close to the flow for all choices
  have near : ∀ ω : ULift.{u} (Fin K → J), ∀ z : Phase E, ‖z.1‖ ≤ max R₀ R₁ →
      ‖(st (fld (scr L)) (mw l (S / K) (List.ofFn ω.down)) z).1 - (fl L S z).1‖ ≤ min δ₁ δ₂ := fun ω z hz => by
    have len : ((List.ofFn ω.down).length : ℝ) * (S / K) = S := by rw [List.length_ofFn]; field_simp
    have c := hC₀ (S / K) t0 t1 (List.ofFn ω.down) len.le z hz
    rw [len, Prod.dist_eq] at c
    have c1 := (le_max_left _ _).trans c
    rw [dist_eq_norm] at c1
    refine c1.trans ?_
    rw [div_le_iff₀ δ0] at KC
    rw [mul_div_assoc', div_le_iff₀ K0']; linarith
  -- the arcs of a trajectory
  have ad : ∀ ω : ULift.{u} (Fin K → J), NmixWord.Ad S (mw l (S / K) (List.ofFn ω.down)) := fun ω => by
    have len := len_mul S0.le ω.down
    refine ⟨by rw [darc_mw t0 ha]; exact len, by rw [karc_mw t0 hk']; exact len, fun s hs => ?_⟩
    rw [mw, List.mem_flatMap] at hs
    obtain ⟨j, -, hs⟩ := hs
    rw [List.mem_map] at hs
    obtain ⟨s', hs', rfl⟩ := hs
    have a1 : karc [s'] ≤ karc (l j) := NmixMerge.karc_mem hs'
    rw [hk' j] at a1
    have a2 : karc [scale (S / K) s'] = S / K * karc [s'] := by
      have := karc_scale t0 [s']
      simpa using this
    rw [a2]
    exact mul_le_one₀ t1 (karc_nonneg _) a1
  have mY : Measurable fun p : Phase E × ULift.{u} (Fin K → J) =>
      st (fld (scr L)) (mw l (S / K) (List.ofFn p.2.down)) p.1 :=
    (meas_steps (l := l) h (S / K) K).comp (f := fun p : Phase E × ULift.{u} (Fin K → J) => (p.1, p.2.down))
      (measurable_fst.prodMk (measurable_down.comp measurable_snd))
  obtain ⟨ζ, ζ1, ζ2⟩ := dob (ULift.{u} (Fin K → J)) ((Measure.pi fun _ : Fin K => P).map ULift.up)
    (fun ω z => st (fld (scr L)) (mw l (S / K) (List.ofFn ω.down)) z) univ univ mY (by simp) MeasurableSet.univ (by simp)
    (fun ω _ z hz => (near ω z (hz.trans (le_max_right _ _))).trans (min_le_left _ _))
    (fun ω _ => ⟨ClasErg.reg_mono (HC _ (ad ω)) (le_max_left _ _), fun z hz =>
      (near ω z (hz.trans (le_max_left _ _))).trans (min_le_right _ _)⟩)
  have ek : GapNoiseDoeblin.kn ((Measure.pi fun _ : Fin K => P).map ULift.up)
      (ZigRev.fs fun (ω : ULift.{u} (Fin K → J)) (z : Phase E) => st (fld (scr L)) (mw l (S / K) (List.ofFn ω.down)) z) =
        Mk L l P S K := kr_Xm P h l S K
  rw [ek] at ζ2
  obtain ⟨μ, hμ⟩ := e (Mk L l P S K) _ d ⟨ζ, ζ1, fun z hz => ζ2 z (hr z hz)⟩
  refine ⟨d, μ, hμ, fun hrot g => ?_⟩
  haveI := hμ.prob
  have eq : Equi (Mk L l P S K) := equi_mix P h (scr_rot (h.smooth.differentiable (by norm_num)) hrot) l S K
  exact hμ.uniq _ ((Measure.isProbabilityMeasure_map_iff g.continuous.measurable.aemeasurable).mpr inferInstance)
    (stat_rot (T := Mk L l P S K) eq hμ.stat g)

/-! ### The function of a composition -/

/-- The equation for the function `a` of a composition has a solution, at every length. -/
theorem pot_any (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {l₀ : List Sub} (hl : Scheme L l₀) (S0 : 0 < S)
    (l0 : 0 < lam) : ∃ a, Pot L S lam (src L l₀ S) a := by
  obtain ⟨-, -, -, -, -, a, -, -, a1, a2, a3, a4, -⟩ := ClasMain.clean_every h hD hl S0 l0
  exact ⟨a, a1, a2, a3, a4⟩

/-- The solution is determined by the equation, the growth bound and the mean. -/
theorem pot_same (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S0 : 0 < S) (l0 : 0 < lam) {q a a' : E → ℝ}
    (ha : Pot L S lam q a) (ha' : Pot L S lam q a') : a = a' := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨_, _, _, _, _, D, Er⟩ := ClasUErg.erg_flow_every h hD S0 l0
  exact ha.unique h D Er ha'

/-- On the Gaussian the function of a composition is `12 β₂` times that of DKD. -/
theorem pot_gauss (hD : 2 ≤ Module.finrank ℝ E) (S0 : 0 < S) (l0 : 0 < lam) {l₀ : List Sub} {a a' : E → ℝ}
    (ha : Pot (L0 : E → ℝ) S lam (src L0 (DKD 1) S) a) (ha' : Pot (L0 : E → ℝ) S lam (src L0 l₀ S) a') :
    a' = fun x => 12 * beta l₀ * a x := by
  refine pot_same tame_L0 hD S0 l0 ha' ⟨continuous_const.mul ha.cont, ?_, fun x => ?_, ?_⟩
  · obtain ⟨A, hA⟩ := ha.bd
    refine ⟨|12 * beta l₀| * A, fun x => ?_⟩
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hA x) (abs_nonneg _)
  · rw [integral_const_mul, src_gauss l₀, ← ha.eq x]; ring
  · rw [integral_const_mul, ha.mean, mul_zero]

/-! ### The theorem -/

/-- **`prop:random-scheme`(i), (ii)** for every regular target in dimension `D ≥ 2` and every `S > 0`. Every step draws its
composition `l j` with probability `P {j}`, independently of everything else. The last clause is the invariance under rotations
for radial targets. -/
theorem random_any (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (hp : ∀ j, Pos (l j)) (hl : ∀ j, (l j).reverse = l j)
    (hd : ∀ j, dsum (l j) = 1) (hk : ∀ j, ksum (l j) = 1) (S0 : 0 < S) (l0 : 0 < lam) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → Measure E, ∃ a : J → E → ℝ,
      (∀ K ≥ K₀, Erg (Mk L l P S K) (wt lam) C ρ M' (μ K)) ∧
      (∀ j, Pot L S lam (src L (l j) S) (a j)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ K : ℕ in atTop, ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ y, f y ∂μ K - ∫ y, f y ∂pos L - (S / K) ^ 2 * ∑ j, P.real {j} * ∫ x, a j x * f x ∂pos L| ≤ ε * (S / K) ^ 2) ∧
      ((∀ (g : E ≃ₗᵢ[ℝ] E) x, L (g x) = L x) → ∀ K ≥ K₀, ∀ g : E ≃ₗᵢ[ℝ] E, (μ K).map g = μ K) := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hs : ∀ j, Scheme L (l j) := fun j => GapWord.scheme h hD (hp j) (hl j) (hd j) (hk j)
  obtain ⟨q, K₁, C, ρ, M₁, K₀, H⟩ := mix_any P h hD hp hd hk S0 l0
  choose! μ hμ using fun K hK => (H K hK).2
  choose a ha using fun j => pot_any h hD (hs j) S0 l0
  exact ⟨C, ρ, M₁, K₀, μ, a, fun K hK => (hμ K hK).1, ha, fun ε ε0 =>
    bias_mix P h hD hs S0 l0 (eventually_atTop.mpr ⟨K₀, fun K hK => (H K hK).1⟩)
      (eventually_atTop.mpr ⟨K₀, fun K hK => (hμ K hK).1⟩) ha ε0, fun hrot K hK g => (hμ K hK).2 hrot g⟩

/-- **`prop:random-scheme`(iii)** in every dimension `D ≥ 2`. On the Gaussian the coefficient is the mean of `12 β₂` times that
of DKD, for every `S > 0`. The laws `ν K` are invariant under rotations. -/
theorem random_gauss_any (hD : 2 ≤ Module.finrank ℝ E) (hp : ∀ j, Pos (l j)) (hl : ∀ j, (l j).reverse = l j)
    (hd : ∀ j, dsum (l j) = 1) (hk : ∀ j, ksum (l j) = 1) (S0 : 0 < S) (l0 : 0 < lam) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ ν : ℕ → Measure E, ∃ a : E → ℝ,
      (∀ K ≥ K₀, Erg (Tk L0 (DKD 1) S K) (wt lam) C ρ M' (μ K) ∧ Erg (Mk L0 l P S K) (wt lam) C ρ M' (ν K) ∧
        ∀ g : E ≃ₗᵢ[ℝ] E, (ν K).map g = ν K) ∧
      Pot (L0 : E → ℝ) S lam (src L0 (DKD 1) S) a ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ K : ℕ in atTop, ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ y, f y ∂μ K - ∫ y, f y ∂stdGaussian E - (S / K) ^ 2 * ∫ x, a x * f x ∂stdGaussian E| ≤ ε * (S / K) ^ 2 ∧
        |∫ y, f y ∂ν K - ∫ y, f y ∂stdGaussian E -
          (S / K) ^ 2 * ((∑ j, P.real {j} * (12 * beta (l j))) * ∫ x, a x * f x ∂stdGaussian E)| ≤ ε * (S / K) ^ 2 := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨C, ρ, M', K₀, ν, b, e1, e2, e3, e4⟩ := random_any (L := (L0 : E → ℝ)) P tame_L0 hD hp hl hd hk S0 l0
  obtain ⟨C₁, ρ₁, M₁, K₁, μ, a, -, d1, d3, d4, d5, d6, -, d7⟩ :=
    ClasMain.clean_every (L := (L0 : E → ℝ)) tame_L0 hD (scheme_DKD tame_L0 hD) S0 l0
  have pa : Pot (L0 : E → ℝ) S lam (src L0 (DKD 1) S) a := ⟨d3, d4, d5, d6⟩
  have eb : ∀ j, b j = fun x => 12 * beta (l j) * a x := fun j => pot_gauss hD S0 l0 pa (e2 j)
  refine ⟨max C₁ C, max ρ₁ ρ, max M₁ M', max K₁ K₀, μ, ν, a, fun K hK => ?_, pa, fun ε ε0 => ?_⟩
  · have h1 := d1 K ((le_max_left _ _).trans hK)
    have h2 := e1 K ((le_max_right _ _).trans hK)
    have r : max ρ₁ ρ < 1 := max_lt h1.r1 h2.r1
    exact ⟨ClasUErg.erg_up h1 (le_max_left _ _) (le_max_left _ _) r (le_max_left _ _),
      ClasUErg.erg_up h2 (le_max_right _ _) (le_max_right _ _) r (le_max_right _ _),
      e4 rot_L0 K ((le_max_right _ _).trans hK)⟩
  · filter_upwards [d7 ε ε0, e3 ε ε0] with K h1 h2 f mf hf
    have g1 := h1 f mf hf
    have g2 := h2 f mf hf
    rw [pos_L0] at g1 g2
    refine ⟨g1, ?_⟩
    have e : ∑ j, P.real {j} * ∫ x, b j x * f x ∂stdGaussian E =
        (∑ j, P.real {j} * (12 * beta (l j))) * ∫ x, a x * f x ∂stdGaussian E := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [eb j]
      simp only [mul_assoc]
      rw [integral_const_mul, integral_const_mul]
    rwa [e] at g2

/-! ### DKD or KDK -/

/-- The sums and the shape of DKD and KDK. -/
theorem dk_spec (c : Bool) : Pos (dk c) ∧ (dk c).reverse = dk c ∧ dsum (dk c) = 1 ∧ ksum (dk c) = 1 := by
  cases c
  · exact ⟨pos_KDK, rfl, KDK_sums.1, KDK_sums.2⟩
  · exact ⟨pos_DKD, rfl, DKD_sums.1, DKD_sums.2⟩

/-- **`prop:random-scheme`(i), (ii)**: DKD with probability `p` and KDK with probability `1 - p`, for every regular target. -/
theorem coin_any {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S0 : 0 < S)
    (l0 : 0 < lam) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → Measure E, ∃ a a' : E → ℝ,
      (∀ K ≥ K₀, Erg (Mk L dk (coin p) S K) (wt lam) C ρ M' (μ K)) ∧
      Pot L S lam (src L (DKD 1) S) a ∧ Pot L S lam (src L (KDK 1) S) a' ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ K : ℕ in atTop, ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ y, f y ∂μ K - ∫ y, f y ∂pos L -
          (S / K) ^ 2 * (p * ∫ x, a x * f x ∂pos L + (1 - p) * ∫ x, a' x * f x ∂pos L)| ≤ ε * (S / K) ^ 2) ∧
      ((∀ (g : E ≃ₗᵢ[ℝ] E) x, L (g x) = L x) → ∀ K ≥ K₀, ∀ g : E ≃ₗᵢ[ℝ] E, (μ K).map g = μ K) := by
  haveI := coin_prob p0 p1
  obtain ⟨C, ρ, M', K₀, μ, a, e1, e2, e3, e4⟩ := random_any (coin p) h hD (fun c => (dk_spec c).1) (fun c => (dk_spec c).2.1)
    (fun c => (dk_spec c).2.2.1) (fun c => (dk_spec c).2.2.2) S0 l0
  refine ⟨C, ρ, M', K₀, μ, a true, a false, e1, by simpa [dk] using e2 true, by simpa [dk] using e2 false, fun ε ε0 => ?_, e4⟩
  filter_upwards [e3 ε ε0] with K hK f mf hf
  have := hK f mf hf
  rwa [Fintype.sum_bool, (coin_true p0).1, (coin_true p0).2 p1] at this

/-- **`prop:random-scheme`(iii)**: on the Gaussian in dimension `D ≥ 2` the coefficient of `h²` is `(3p - 1)/2` times that of
DKD, at every `S > 0`. -/
theorem gauss_coin_any {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (hD : 2 ≤ Module.finrank ℝ E) (S0 : 0 < S) (l0 : 0 < lam) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ ν : ℕ → Measure E, ∃ a : E → ℝ,
      (∀ K ≥ K₀, Erg (Tk L0 (DKD 1) S K) (wt lam) C ρ M' (μ K) ∧ Erg (Mk L0 dk (coin p) S K) (wt lam) C ρ M' (ν K) ∧
        ∀ g : E ≃ₗᵢ[ℝ] E, (ν K).map g = ν K) ∧ Pot (L0 : E → ℝ) S lam (src L0 (DKD 1) S) a ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ K : ℕ in atTop, ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ y, f y ∂μ K - ∫ y, f y ∂stdGaussian E - (S / K) ^ 2 * ∫ x, a x * f x ∂stdGaussian E| ≤ ε * (S / K) ^ 2 ∧
        |∫ y, f y ∂ν K - ∫ y, f y ∂stdGaussian E -
          (S / K) ^ 2 * ((3 * p - 1) / 2 * ∫ x, a x * f x ∂stdGaussian E)| ≤ ε * (S / K) ^ 2 := by
  haveI := coin_prob p0 p1
  obtain ⟨C, ρ, M', K₀, μ, ν, a, e1, e2, e3⟩ := random_gauss_any (E := E) (coin p) hD (fun c => (dk_spec c).1)
    (fun c => (dk_spec c).2.1) (fun c => (dk_spec c).2.2.1) (fun c => (dk_spec c).2.2.2) S0 l0
  refine ⟨C, ρ, M', K₀, μ, ν, a, e1, e2, fun ε ε0 => ?_⟩
  have e : ∑ c, (coin p).real {c} * (12 * beta (dk c)) = (3 * p - 1) / 2 := by
    rw [Fintype.sum_bool, (coin_true p0).1, (coin_true p0).2 p1]
    simp only [dk, if_true, Bool.false_eq_true, if_false, const_DKD.2, const_KDK.2]; ring
  filter_upwards [e3 ε ε0] with K hK f mf hf
  have := hK f mf hf
  rwa [e] at this

/-- **RDKD**: with a fair coin the coefficient of `h²` is `1/4` of that of DKD, in every dimension `D ≥ 2`. -/
theorem rdkd_any (hD : 2 ≤ Module.finrank ℝ E) (S0 : 0 < S) (l0 : 0 < lam) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ ν : ℕ → Measure E, ∃ a : E → ℝ,
      (∀ K ≥ K₀, Erg (Tk L0 (DKD 1) S K) (wt lam) C ρ M' (μ K) ∧ Erg (Mk L0 dk (coin (1 / 2)) S K) (wt lam) C ρ M' (ν K) ∧
        ∀ g : E ≃ₗᵢ[ℝ] E, (ν K).map g = ν K) ∧ Pot (L0 : E → ℝ) S lam (src L0 (DKD 1) S) a ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ K : ℕ in atTop, ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ y, f y ∂μ K - ∫ y, f y ∂stdGaussian E - (S / K) ^ 2 * ∫ x, a x * f x ∂stdGaussian E| ≤ ε * (S / K) ^ 2 ∧
        |∫ y, f y ∂ν K - ∫ y, f y ∂stdGaussian E -
          (S / K) ^ 2 * (1 / 4 * ∫ x, a x * f x ∂stdGaussian E)| ≤ ε * (S / K) ^ 2 := by
  have := gauss_coin_any (E := E) (p := 1 / 2) (by norm_num) (by norm_num) hD S0 l0
  rwa [show (3 * (1 / 2 : ℝ) - 1) / 2 = 1 / 4 by norm_num] at this

/-- **The entry of the table** in every dimension `D ≥ 2`: the biases of `E|x|²/D` of DKD and of RDKD, divided by `h²`, converge
to `β` and to `β/4`, where `β` is the coefficient of `res:clean-series`. -/
theorem rdkd_second_any (hD : 2 ≤ Module.finrank ℝ E) (S0 : 0 < S) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ ν : ℕ → Measure E, ∃ a : E → ℝ,
      (∀ K ≥ K₀, Erg (Tk L0 (DKD 1) S K) (wt 1) C ρ M' (μ K) ∧ Erg (Mk L0 dk (coin (1 / 2)) S K) (wt 1) C ρ M' (ν K)) ∧
      Pot (L0 : E → ℝ) S 1 (src L0 (DKD 1) S) a ∧
      Tendsto (fun K : ℕ => (∫ y, ‖y‖ ^ 2 / Module.finrank ℝ E ∂μ K - 1) / (S / K) ^ 2) atTop (𝓝 (CleanSeries.bias a)) ∧
      Tendsto (fun K : ℕ => (∫ y, ‖y‖ ^ 2 / Module.finrank ℝ E ∂ν K - 1) / (S / K) ^ 2) atTop
          (𝓝 (1 / 4 * CleanSeries.bias a)) := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨C, ρ, M', K₀, μ, ν, a, e1, e2, e3⟩ := rdkd_any (E := E) hD S0 one_pos
  have D0 : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast (by omega : 0 < Module.finrank ℝ E)
  have D1 : (1 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast (by omega : 1 ≤ Module.finrank ℝ E)
  obtain ⟨A, A0, hA⟩ := quad_wt (E := E) one_pos
  have mf : Measurable fun y : E => ‖y‖ ^ 2 / (Module.finrank ℝ E : ℝ) := by fun_prop
  have hf : ∀ y : E, |‖y‖ ^ 2 / (Module.finrank ℝ E : ℝ)| ≤ A * wt 1 y := fun y => by
    rw [abs_of_nonneg (by positivity)]
    refine le_trans ?_ (hA y)
    have := norm_nonneg y
    calc ‖y‖ ^ 2 / (Module.finrank ℝ E : ℝ) ≤ ‖y‖ ^ 2 := div_le_self (sq_nonneg _) D1
      _ ≤ _ := by nlinarith
  have mean : ∫ y, ‖y‖ ^ 2 / (Module.finrank ℝ E : ℝ) ∂stdGaussian E = 1 := by
    rw [integral_div, SphereMoments.norm_moments.1, div_self D0.ne']
  have hb : ∫ x, a x * (‖x‖ ^ 2 / (Module.finrank ℝ E : ℝ)) ∂stdGaussian E = CleanSeries.bias a := by
    have g : ∀ x : E, |A⁻¹ * (‖x‖ ^ 2 / (Module.finrank ℝ E : ℝ))| ≤ wt 1 x := fun x => by
      rw [abs_mul, abs_of_pos (inv_pos.mpr A0), inv_mul_le_iff₀ A0]; exact hf x
    obtain ⟨i1, i2⟩ := pot_int tame_L0 e2 (mf.const_mul A⁻¹) g
    have i3 : Integrable (fun x : E => a x * ‖x‖ ^ 2) (pos L0) := by
      refine (i2.const_mul (A * Module.finrank ℝ E)).congr (.of_forall fun x => ?_)
      simp only; field_simp
    have m0 := e2.mean
    rw [pos_L0] at i1 i3 m0
    have e : ∀ x : E, a x * (‖x‖ ^ 2 - Module.finrank ℝ E) = a x * ‖x‖ ^ 2 - a x * Module.finrank ℝ E := fun x => by ring
    rw [CleanSeries.bias]
    simp only [e, ← mul_div_assoc]
    rw [integral_div, integral_sub i3 (i1.mul_const _), integral_mul_const, m0, zero_mul, sub_zero]
  refine ⟨C, ρ, M', K₀, μ, ν, a, fun K hK => ⟨(e1 K hK).1, (e1 K hK).2.1⟩, e2, ?_, ?_⟩
  · have := lim_of (r := 1) (a := a) S0 (fun ε ε0 => (e3 ε ε0).mono fun K h f mf hf => by have := (h f mf hf).1; rwa [one_mul])
        mf A0 hf
    rwa [mean, hb, one_mul] at this
  · have := lim_of (r := 1 / 4) (a := a) S0 (fun ε ε0 => (e3 ε ε0).mono fun K h f mf hf => (h f mf hf).2) mf A0 hf
    rwa [mean, hb] at this

/-- **DKD or KDK on logistic regression with a Gaussian prior**: `L x = ⟨x, A x⟩/2 + ∑ log(1 + e^{⟨v_i, x⟩}) + C₀` for a symmetric
positive definite `A` and any vectors `v_i`. This is a regular target, in general without any symmetry. -/
theorem logistic_coin (hD : 2 ≤ Module.finrank ℝ E) {A : E →L[ℝ] E} (sA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) {lm : ℝ} (lm0 : 0 < lm)
    (hA : ∀ x, lm * ‖x‖ ^ 2 ≤ ⟪x, A x⟫) {ι : Type*} [Fintype ι] (v : ι → E) {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) :
    ∃ L : E → ℝ, (∃ C₀ : ℝ, ∀ x, L x = ⟪x, A x⟫ / 2 + ∑ i, log (1 + exp ⟪v i, x⟫) + C₀) ∧ IsProbabilityMeasure (pos L) ∧
      ∀ S lam : ℝ, 0 < S → 0 < lam →
        ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → Measure E, ∃ a a' : E → ℝ,
          (∀ K ≥ K₀, Erg (Mk L dk (coin p) S K) (wt lam) C ρ M' (μ K)) ∧
          Pot L S lam (src L (DKD 1) S) a ∧ Pot L S lam (src L (KDK 1) S) a' ∧
          ∀ ε : ℝ, 0 < ε → ∀ᶠ K : ℕ in atTop, ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
            |∫ y, f y ∂μ K - ∫ y, f y ∂pos L -
              (S / K) ^ 2 * (p * ∫ x, a x * f x ∂pos L + (1 - p) * ∫ x, a' x * f x ∂pos L)| ≤ ε * (S / K) ^ 2 := by
  obtain ⟨C₀, m, b, M, Γ, γ, h⟩ := GapMix.logistic sA lm0 hA v
  refine ⟨_, ⟨C₀, fun x => by simp only [add_zero]⟩, h.prob, fun S lam S0 l0 => ?_⟩
  obtain ⟨C, ρ, M', K₀, μ, a, a', h1, h2, h3, h4, -⟩ := coin_any p0 p1 h hD S0 l0
  exact ⟨C, ρ, M', K₀, μ, a, a', h1, h2, h3, h4⟩

end RTS.NanyMix
