import RTS.Bias.EveryLength.CommonPartOfChain
import RTS.Bias.RandomLength.RandomLengthBiasGeneral

/-!
# Geometric ergodicity at every trajectory length (paper: `thm:every-length`)

The number of steps of a trajectory is fixed or random. The laws of the lengths converge to a law `ν` that is not the point mass at zero.

* `steps_close`: the noisy trajectories are near the flow at a time in the support of `ν` with a fixed positive probability.
* `erg_any`: the chains with noisy scores are geometrically ergodic, with constants that depend on none of the number `K` of steps, the noise level and the factor of the scores.
* `erg_any_flow`: the same for the chain with exact trajectories, with the stationary law `π`.
* `ergo_any`: both together, as the hypothesis of the theorems on the bias.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory Metric
open scoped ENNReal RealInnerProductSpace NNReal

namespace RTS.ClasErg

open Sampler FlowMap FlowSteps ShadowThm ShadowDensity BiasHarris BiasAbstract BiasKernel BiasMain BiasTame BiasSource BiasPath BiasRun BiasDrift BiasRadial BiasErgodic BiasGauss
  BiasPot GapErg GapSteer GapNoise GapNoisePath GapNoiseDoeblin VaryMix VaryShort VaryDrift VaryErg VaryBias ZigRev ZigSec ZigLan ZigNoise ZigErg
    ZigBias ClasVisit ClasDoeb ClasNear CommonPartOfChain

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
variable {L : E → ℝ} {m b M Γ γ : ℝ} {S : ℝ} {p : ℕ → ℕ → ℝ} {ν : Measure ℝ}

/-- **Noisy trajectories with a random number of steps are near the flow** at a time `T` in the support of the limit of the lengths, on every ball, if the
factor `a` of the scores is close to one. -/
theorem steps_close (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {R sb Ls Gs : ℝ} (S0 : 0 < S) (sb0 : 0 ≤ sb) (Ls0 : 0 ≤ Ls) (Gs0 : 0 ≤ Gs)
    (H : Law S p ν) {T : ℝ} (Ts : T ∈ ν.support) (R0 : 0 ≤ R) :
    ∃ C, ∀ δ, 0 < δ → ∃ (g a₀ : ℝ) (K₀ : ℕ), 0 < g ∧ 0 < a₀ ∧ a₀ ≤ 1 / 2 ∧ ∀ K ≥ K₀, ∀ sg : E → ℝ, Lev2 sg sb Ls Gs →
      ∀ a : ℝ, |a - 1| ≤ a₀ → Near L T R C δ g (tl (p K) K) (Yt L sg a (S / K)) := by
  classical
  obtain ⟨C, -, HC, HN⟩ := good_steps h hD (R := R) (S := S) R0 S0.le sb0 Ls0 Gs0
  refine ⟨C, fun δ δ0 => ?_⟩
  obtain ⟨η, a₀, K₂, η0, a00, a01, k2, nf⟩ := near_flow h hD (R := R) (S := S) (δ := δ / 2) R0 S0 (by positivity)
  obtain ⟨g, g0, -, -, K₃, -, W⟩ := H.near Ts η0
  obtain ⟨K₄, -, HN⟩ := HN (δ / 2) (by positivity)
  refine ⟨g * (1 / 4), a₀, max K₂ (max K₃ K₄), by positivity, a00, a01, fun K hK sg hsg a ha => ?_⟩
  obtain ⟨hK2, hK3, hK4⟩ : K₂ ≤ K ∧ K₃ ≤ K ∧ K₄ ≤ K := by simpa using hK
  have K1 : 1 ≤ K := k2.trans hK2
  have K0 : (0 : ℝ) < K := by exact_mod_cast K1
  have a1 := abs_le.mp (ha.trans a01)
  have a0 : 0 ≤ a := by linarith [a1.1]
  have a2 : a ≤ 2 := by linarith [a1.2]
  have t0 : 0 ≤ S / K := by positivity
  -- the good events, also for zero steps
  have ev : ∀ k ≤ K, ∃ Gd : Set (Fin k → E), MeasurableSet Gd ∧ ENNReal.ofReal (1 / 4) ≤ noise E k Gd ∧ ∀ ω ∈ Gd, Reg (Fn L sg a (S / K) ω) R C ∧
      ∀ z : Phase E, ‖z.1‖ ≤ R → ‖(Fn L sg a (S / K) ω z).1 - (Fn L sg a (S / K) (fun _ : Fin k => 0) z).1‖ +
        ‖((Fn L sg a (S / K) ω z).2 : E) - (Fn L sg a (S / K) (fun _ : Fin k => 0) z).2‖ ≤ δ / 2 := fun k hk => by
    rcases Nat.eq_zero_or_pos k with rfl | k0
    · refine ⟨univ, MeasurableSet.univ, ?_, fun ω _ => ?_⟩
      · rw [measure_univ, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)
      · rw [Subsingleton.elim ω fun _ => 0]
        exact ⟨HC sg hsg a a0 a2 _ t0 0 (by simpa using S0.le), fun z _ => by simp only [sub_self, norm_zero, add_zero]; positivity⟩
    · exact HN K hK4 sg hsg a a0 a2 k k0 hk
  choose! G mG pG hG using ev
  have wk : ∀ {k : ℕ}, k ∈ wd (S / K) (T - η) (T + η) K → k ≤ K ∧ T - η ≤ k * (S / K) ∧ k * (S / K) ≤ T + η := fun {k} hk => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hk
    exact ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp h1), h2⟩
  obtain ⟨m1, l1⟩ := tl_low (W := wd (S / K) (T - η) (T + η) K) (c := 1 / 4) (Finset.filter_subset _ _) (H.wts K K1).nn (by norm_num) (W K hK3) (G := G)
    (fun k hk => mG k (wk hk).1) (fun k hk => pG k (wk hk).1)
  refine ⟨_, m1, l1, fun ⟨k, ω⟩ ⟨w1, g1⟩ => ?_⟩
  obtain ⟨u1, u2, u3⟩ := wk w1
  obtain ⟨b1, b2⟩ := hG k u1 ω g1
  refine ⟨b1, fun z hz => ?_⟩
  have x1 := (le_add_of_nonneg_right (norm_nonneg _)).trans (b2 z hz)
  have x2 := nf K hK2 sg a ha k u1 T (abs_le.mpr ⟨by linarith, by linarith⟩) z hz
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add x1 x2).trans (by linarith))

/-- **Geometric ergodicity for every law of the lengths other than the point mass at zero.** The constants do not depend on the number `K`, on the admissible noise level and on the
factor `a` of the scores with `|a - 1| ≤ a₀`. -/
theorem erg_any (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {sb Ls Gs lam : ℝ} (S0 : 0 < S) (sb0 : 0 ≤ sb) (Ls0 : 0 ≤ Ls) (Gs0 : 0 ≤ Gs) (l0 : 0 < lam)
    (H : Law S p ν) {T : ℝ} (Ts : T ∈ ν.support) (T0 : 0 < T) :
    ∃ q K₁ C ρ M' a₀ : ℝ, ∃ K₀ : ℕ, 0 < a₀ ∧ a₀ ≤ 1 / 2 ∧ ∀ K ≥ K₀, ∀ sg : E → ℝ, Lev2 sg sb Ls Gs → ∀ a : ℝ, |a - 1| ≤ a₀ →
      Drift (Vk L sg a (S / K) (p K) K) (wt lam) q K₁ ∧ ∃ μ, Erg (Vk L sg a (S / K) (p K) K) (wt lam) C ρ M' μ := by
  obtain ⟨g, g0, g1, -, K₂, k2, W⟩ := H.near Ts (show 0 < T / 2 by positivity)
  obtain ⟨q, K₁, tt, q0, q1, k1, tt0, D⟩ := drift_Vk h hD S0 sb0 l0 (s := T - T / 2) (by linarith) g0 g1
  choose! C hC using fun R (R0 : 0 ≤ R) => steps_close h hD S0 sb0 Ls0 Gs0 H Ts R0
  obtain ⟨R₀, R₁, δ, R00, R10, δ0, E₀⟩ := erg_near_flow h hD T0 q0 q1 k1 l0 C
  obtain ⟨g₁, a₁, K₃, g10, a10, a11, N₀⟩ := hC R₀ R00 δ δ0
  obtain ⟨g₂, a₂, K₄, g20, a20, -, N₁⟩ := hC R₁ R10 δ δ0
  obtain ⟨C', ρ, E₀⟩ := E₀ g₁ g₂ g10 g20
  obtain ⟨K₅, hK₅⟩ := eventually_atTop.mp ((step_tendsto (S := S)).eventually (ge_mem_nhds tt0))
  refine ⟨q, K₁, C', ρ, K₁ / (1 - q), min a₁ a₂, max (max K₂ K₃) (max K₄ K₅), lt_min a10 a20, (min_le_left _ _).trans a11, fun K hK sg hsg a ha => ?_⟩
  obtain ⟨hK2, hK3, hK4, hK5⟩ : K₂ ≤ K ∧ K₃ ≤ K ∧ K₄ ≤ K ∧ K₅ ≤ K := by simpa using hK
  obtain ⟨ha1, ha2⟩ := le_min_iff.mp ha
  have K0 : (0 : ℝ) < K := by exact_mod_cast k2.trans hK2
  have P := H.wts K (k2.trans hK2)
  have a1 := abs_le.mp (ha1.trans a11)
  have := prob_tl (E := E) P
  have d := D (S / K) (by positivity) (hK₅ K hK5) K (p K) (mul_div_cancel₀ _ K0.ne').le P ((W K hK2).trans (wd_le P.nn _ _ _)) sg hsg.lev.meas
    hsg.lev.bd a (by linarith [a1.1]) (by linarith [a1.2])
  exact ⟨d, E₀ (Trj E) (tl (p K) K) (Yt L sg a (S / K)) (meas_Yt h hsg.lev.meas a (S / K)) (N₀ K hK3 sg hsg a ha1) (N₁ K hK4 sg hsg a ha2) d⟩

/-! ### Exact trajectories -/

/-- **The chain with exact trajectories** is geometrically ergodic for every law of the length on `[0, S]` other than the point mass at zero, and the target is its stationary law. -/
theorem erg_any_flow (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {lam : ℝ} (S0 : 0 < S) (l0 : 0 < lam) (H : Law S p ν) {T : ℝ} (Ts : T ∈ ν.support) (T0 : 0 < T) :
    ∃ q K₁ C ρ M' : ℝ, Drift (Pv L ν) (wt lam) q K₁ ∧ Erg (Pv L ν) (wt lam) C ρ M' (pos L) := by
  haveI := h.prob
  haveI := H.prob
  haveI := markov_Pv h ν
  have hF := fld_lip h
  have TS : T ≤ S := (H.sub Ts).2
  obtain ⟨g₁, g10, g11, G₁, -⟩ := H.near Ts (show 0 < T / 2 by positivity)
  obtain ⟨q, K₁, q0, q1, k1, D⟩ := drift_Pv h hD S0 l0 (s := T - T / 2) (by linarith) g10 ν H.supp (G₁.trans (measure_mono Icc_subset_Ici_self))
  choose! C _ HF using fun R (R0 : 0 ≤ R) => flow_reg h hD R0 S0.le
  obtain ⟨R₀, R₁, δ, R00, R10, δ0, e⟩ := erg_near_flow h hD T0 q0 q1 k1 l0 C
  obtain ⟨g₂, g20, -, G₂, -⟩ := H.near Ts δ0
  obtain ⟨C', ρ, e⟩ := e g₂ g₂ g20 g20
  have mu : Measurable (ULift.up.{u} : ℝ → ULift.{u} ℝ) := measurable_up
  have md : Measurable (ULift.down : ULift.{u} ℝ → ℝ) := measurable_down
  haveI : IsProbabilityMeasure (ν.map (ULift.up.{u} : ℝ → ULift.{u} ℝ)) := ⟨by rw [Measure.map_apply mu MeasurableSet.univ, preimage_univ, measure_univ]⟩
  let Y : ULift.{u} ℝ → Phase E → Phase E := fun ω z => fl L ω.down z
  have mY : Measurable fun q : Phase E × ULift.{u} ℝ => Y q.2 q.1 :=
    (measurable_flow (fld_lip h)).comp (f := fun q : Phase E × ULift.{u} ℝ => (q.2.down, q.1)) ((md.comp measurable_snd).prodMk measurable_fst)
  have mX := meas_fs mY
  have ek : Pv L ν = kn (ν.map (ULift.up.{u} : ℝ → ULift.{u} ℝ)) (fs Y) := by
    ext1 x
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    have m1 : Measurable fun r : ULift.{u} ℝ × Dir E => f (fs Y r.1 x r.2) :=
      hf.comp (mX.comp (f := fun r : ULift.{u} ℝ × Dir E => (x, (r.2, r.1))) (by fun_prop))
    rw [lint_Pv h ν hf, kn_lint mX hf, lintegral_map m1.lintegral_prod_right' mu]
    refine lintegral_congr fun T => ?_
    rw [Pk, lintegral_ker (meas_fend h T) hf]; rfl
  have near : ∀ R, 0 ≤ R → Near L T R (C R) δ g₂ (ν.map (ULift.up.{u} : ℝ → ULift.{u} ℝ)) Y := fun R R0 => by
    have mGd : MeasurableSet (ULift.down.{u} ⁻¹' (Icc (T - δ) (T + δ) ∩ Icc 0 S)) := md (measurableSet_Icc.inter measurableSet_Icc)
    refine ⟨_, mGd, ?_, fun ω ⟨⟨a1, a2⟩, a3⟩ => ⟨HF R R0 ω.down a3.1 a3.2, fun z _ => ?_⟩⟩
    · rw [Measure.map_apply mu mGd]
      refine G₂.trans (le_of_eq (measure_congr ?_))
      filter_upwards [H.supp] with T' hT'
      exact ⟨fun h => ⟨h, hT'⟩, fun h => h.1⟩
    · have e2 : fl L ω.down z = fl L (ω.down - T) (fl L T z) := by
        have := flow_add hF T (ω.down - T) z
        rwa [add_sub_cancel] at this
      change ‖(fl L ω.down z).1 - _‖ ≤ _
      rw [e2]; exact (disp_flow hF _ _).trans (abs_le.mpr ⟨by linarith, by linarith⟩)
  obtain ⟨μ₀, E₀⟩ := e _ (ν.map ULift.up) Y mY (near R₀ R00) (near R₁ R10) (by rw [← ek]; exact D)
  rw [← ek] at E₀
  have : pos L = μ₀ := E₀.uniq _ h.prob (stat_Pv h hD ν)
  rw [← this] at E₀
  exact ⟨q, K₁, C', ρ, _, D, E₀⟩

/-- **Uniform geometric ergodicity at every trajectory length**, for every law of the lengths other than the point mass at zero, and a noise level with a bounded and Lipschitz gradient. -/
theorem ergo_any {g : E → ℝ} {sb Ls Gs Sg X lam : ℝ} (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S0 : 0 < S) (l0 : 0 < lam) (Sg0 : 0 ≤ Sg) (X0 : 0 ≤ X) (sb0 : 0 ≤ sb) (Ls0 : 0 ≤ Ls)
    (Gs0 : 0 ≤ Gs) (hg : Lev2 g sb Ls Gs) (H : Law S p ν) {T : ℝ} (Ts : T ∈ ν.support) (T0 : 0 < T) : Ergo L g S p ν Sg X lam := by
  refine ⟨erg_any_flow h hD S0 l0 H Ts T0, ?_⟩
  obtain ⟨q₁, K₂, C₁, ρ₁, M₁, a₀, K₀, a00, -, hE⟩ := erg_any h hD (sb := Sg * sb) (Ls := Sg * Ls) (Gs := Sg * Gs) S0 (mul_nonneg Sg0 sb0) (mul_nonneg Sg0 Ls0) (mul_nonneg Sg0 Gs0) l0 H Ts T0
  obtain ⟨K₃, H3⟩ := factor (X := X) S a00
  exact ⟨q₁, K₂, C₁, ρ₁, M₁, max K₀ K₃, fun K hK σ χ hσ hχ => hE K ((le_max_left _ _).trans hK) _ (lev2_mul hg hσ) _ (H3 K ((le_max_right _ _).trans hK) χ hχ)⟩

end RTS.ClasErg
