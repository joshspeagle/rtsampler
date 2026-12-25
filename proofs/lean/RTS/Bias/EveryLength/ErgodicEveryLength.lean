import RTS.Bias.EveryLength.FixedLengthInputs
import RTS.Bias.RandomLength.RandomLengthBiasGeneral

/-!
# Geometric ergodicity at every trajectory length (paper: `thm:every-length`)

The number of steps of a trajectory is fixed or random. The laws of the lengths converge to a law `ν` that is not the point mass at zero.

* `erg_any`: the chains with noisy scores are geometrically ergodic, with constants that depend on none of the number `K` of steps, the noise level and the factor of the scores.
* `erg_any_flow`: the same for the chain with exact trajectories, with the stationary law `π`.
* `ergo_any`: both together, as the hypothesis of the theorems on the bias.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory Metric
open scoped ENNReal RealInnerProductSpace NNReal

namespace RTS.ClasErg

open Sampler FlowMap FlowSteps ShadowThm ShadowDensity BiasHarris BiasAbstract BiasKernel BiasMain BiasTame BiasSource BiasPath BiasRun BiasDrift BiasRadial BiasErgodic BiasGauss
  BiasPot GapErg GapSteer GapNoise GapNoisePath GapNoiseDoeblin VaryMix VaryShort VaryDrift VaryErg VaryBias ZigRev ZigSec ZigLan ZigNoise ZigErg ZigBias ClasVisit ClasDoeb ClasNear

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
variable {L : E → ℝ} {m b M Γ γ : ℝ} {S : ℝ} {p : ℕ → ℕ → ℝ} {ν : Measure ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
theorem reg_mono {F : Phase E → Phase E} {R C C' : ℝ} (H : ZigNoise.Reg F R C) (hC : C ≤ C') : ZigNoise.Reg F R C' :=
  ⟨fun z z' hz hz' => (H.lip z z' hz hz').trans (mul_le_mul_of_nonneg_right hC (by positivity)),
    fun lm l0 z₀ z₁ z₂ h0 h1 h2 => (H.sd lm l0 z₀ z₁ z₂ h0 h1 h2).trans (mul_le_mul_of_nonneg_right hC (Ph_nonneg l0 _ _ _))⟩

/-- **Geometric ergodicity for every law of the lengths other than the point mass at zero.** The constants do not depend on the number `K`, on the admissible noise level and on the
factor `a` of the scores with `|a - 1| ≤ a₀`. -/
theorem erg_any (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {sb Ls Gs lam : ℝ} (S0 : 0 < S) (sb0 : 0 ≤ sb) (Ls0 : 0 ≤ Ls) (Gs0 : 0 ≤ Gs) (l0 : 0 < lam)
    (H : Law S p ν) {T : ℝ} (Ts : T ∈ ν.support) (T0 : 0 < T) :
    ∃ q K₁ C ρ M' a₀ : ℝ, ∃ K₀ : ℕ, 0 < a₀ ∧ a₀ ≤ 1 / 2 ∧ ∀ K ≥ K₀, ∀ sg : E → ℝ, Lev2 sg sb Ls Gs → ∀ a : ℝ, |a - 1| ≤ a₀ →
      Drift (Vk L sg a (S / K) (p K) K) (wt lam) q K₁ ∧ ∃ μ, Erg (Vk L sg a (S / K) (p K) K) (wt lam) C ρ M' μ := by
  classical
  have hF := fld_lip h
  -- the drift and the radius
  obtain ⟨g₁, g10, g11, -, K₁', k1', W₁⟩ := H.near Ts (show 0 < T / 2 by positivity)
  obtain ⟨q, K₁, tt, q0, q1, k1, tt0, D⟩ := drift_Vk h hD S0 sb0 l0 (s := T - T / 2) (by linarith) g10 g11
  obtain ⟨R, r, hR, r2, hr⟩ := radius (E := E) q1 k1 l0
  -- the Doeblin condition for maps near the flow at time `T`
  have pth : ∀ z, ‖(fl L T z).1 - z.1‖ ≤ T := fun z => (disp_flow hF T z).trans (by rw [abs_of_pos T0])
  obtain ⟨R₀, R00, dob⟩ := doeblin_fix (continuous_flow_right hF T) (flow_flip_flow hF T) T0.le pth (far_all h hD T0)
  obtain ⟨C, C1, HC, HN⟩ := good_steps h hD (R := R₀) (S := S) R00 S0.le sb0 Ls0 Gs0
  obtain ⟨C', C1', HF⟩ := flow_reg h hD R00 T0.le
  obtain ⟨δ₂, δ20, dob⟩ := dob (max C C') (le_max_of_le_left (by linarith)) (reg_mono (HF T T0.le le_rfl) (le_max_right _ _))
  obtain ⟨n, R₁, δ₁, n1, R10, δ10, dob⟩ := dob r
  -- the lengths near `T`, the factors near `1` and the steps
  obtain ⟨η, a₀, K₂, η0, a00, a01, k2, nf⟩ := near_flow h hD (R := max R₀ R₁) (S := S) (δ := min δ₁ δ₂ / 2) (le_max_of_le_left R00) S0 (by positivity)
  obtain ⟨g₂, g20, g21, -, K₃, k3, W₂⟩ := H.near Ts η0
  obtain ⟨ε, ε0, dob⟩ := dob (g₂ * (1 / 4)) (by positivity)
  obtain ⟨C₀, C01, -, HN'⟩ := good_steps h hD (R := R₁) (S := S) R10 S0.le sb0 Ls0 Gs0
  obtain ⟨K₄, k4, HN⟩ := HN (min δ₁ δ₂ / 2) (by positivity)
  obtain ⟨K₅, k5, HN'⟩ := HN' (min δ₁ δ₂ / 2) (by positivity)
  obtain ⟨C'', ρ, e⟩ := erg_of (X := E) q0 q1 k1 ε0 n1 hR
  obtain ⟨K₆, hK₆⟩ := eventually_atTop.mp ((step_tendsto (S := S)).eventually (ge_mem_nhds tt0))
  refine ⟨q, K₁, C'', ρ, K₁ / (1 - q), a₀, max (max (max K₁' K₂) (max K₃ K₄)) (max K₅ K₆), a00, a01, fun K hK sg hsg a ha => ?_⟩
  have hK1 : K₁' ≤ K := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hK
  have hK2 : K₂ ≤ K := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hK
  have hK3 : K₃ ≤ K := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hK
  have hK4 : K₄ ≤ K := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hK
  have hK5 : K₅ ≤ K := ((le_max_left _ _).trans (le_max_right _ _)).trans hK
  have hK6 : K₆ ≤ K := ((le_max_right _ _).trans (le_max_right _ _)).trans hK
  have K0 : (0 : ℝ) < K := by exact_mod_cast k1'.trans hK1
  have P := H.wts K (k1'.trans hK1)
  obtain ⟨a1, a2⟩ : 1 / 2 ≤ a ∧ a ≤ 2 := by
    have := abs_le.mp (ha.trans a01)
    constructor <;> linarith [this.1, this.2]
  have a0 : 0 ≤ a := by linarith
  have ms := h.contScr.continuous.measurable
  have HN := HN K hK4 sg hsg a a0 a2
  have HN' := HN' K hK5 sg hsg a a0 a2
  have nf := nf K hK2 sg a ha
  have W₁ := W₁ K hK1
  have W₂ := W₂ K hK3
  obtain ⟨t, ht⟩ : ∃ t, t = S / K := ⟨_, rfl⟩
  have t0 : 0 < t := by rw [ht]; positivity
  have Kt : K * t = S := by rw [ht, mul_div_cancel₀ _ K0.ne']
  rw [← ht] at W₁ W₂ HN HN' nf
  have dr := D t t0 (by rw [ht]; exact hK₆ K hK6) K (p K) Kt.le P (W₁.trans (wd_le P.nn _ _ _)) sg hsg.lev.meas hsg.lev.bd a a1 a2
  rw [← ht]
  haveI := prob_tl (E := E) P
  haveI := markov_Vk ms hsg.lev.meas a t P
  have kS : ∀ {k : ℕ}, k ≤ K → k * t ≤ S := fun {k} hk => by
    have : (k : ℝ) ≤ K := by exact_mod_cast hk
    rw [← Kt]; exact mul_le_mul_of_nonneg_right this t0.le
  -- the good events, also for zero steps
  have ev : ∀ k ≤ K, ∃ Gd : Set (Fin k → E), MeasurableSet Gd ∧ ENNReal.ofReal (1 / 4) ≤ noise E k Gd ∧ ∀ ω ∈ Gd, Reg (Fn L sg a t ω) R₀ C ∧
      ∀ z : Phase E, ‖z.1‖ ≤ R₀ → ‖(Fn L sg a t ω z).1 - (Fn L sg a t (fun _ : Fin k => 0) z).1‖ +
        ‖((Fn L sg a t ω z).2 : E) - (Fn L sg a t (fun _ : Fin k => 0) z).2‖ ≤ min δ₁ δ₂ / 2 := fun k hk => by
    rcases Nat.eq_zero_or_pos k with rfl | k0
    · refine ⟨univ, MeasurableSet.univ, ?_, fun ω _ => ?_⟩
      · rw [measure_univ, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)
      · have : ω = fun _ => 0 := Subsingleton.elim _ _
        rw [this]
        exact ⟨HC sg hsg a a0 a2 t t0.le 0 (kS hk), fun z _ => by simp only [sub_self, norm_zero, add_zero]; positivity⟩
    · exact HN k k0 hk
  have ev' : ∀ k ≤ K, ∃ Gd : Set (Fin k → E), MeasurableSet Gd ∧ ENNReal.ofReal (1 / 4) ≤ noise E k Gd ∧ ∀ ω ∈ Gd,
      ∀ z : Phase E, ‖z.1‖ ≤ R₁ → ‖(Fn L sg a t ω z).1 - (Fn L sg a t (fun _ : Fin k => 0) z).1‖ +
        ‖((Fn L sg a t ω z).2 : E) - (Fn L sg a t (fun _ : Fin k => 0) z).2‖ ≤ min δ₁ δ₂ / 2 := fun k hk => by
    rcases Nat.eq_zero_or_pos k with rfl | k0
    · refine ⟨univ, MeasurableSet.univ, ?_, fun ω _ => ?_⟩
      · rw [measure_univ, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)
      · have : ω = fun _ => 0 := Subsingleton.elim _ _
        rw [this]
        exact fun z _ => by simp only [sub_self, norm_zero, add_zero]; positivity
    · obtain ⟨Gd, x1, x2, x3⟩ := HN' k k0 hk
      exact ⟨Gd, x1, x2, fun ω hω => (x3 ω hω).2⟩
  choose! G mG pG hG using ev
  choose! G' mG' pG' hG' using ev'
  have wk : ∀ {a' b' : ℝ} {k : ℕ}, k ∈ wd t a' b' K → k ≤ K ∧ a' ≤ k * t ∧ k * t ≤ b' := fun {a' b' k} hk => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hk
    exact ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp h1), h2⟩
  obtain ⟨m1, l1⟩ := tl_low (W := wd t (T - η) (T + η) K) (c := 1 / 4) (Finset.filter_subset _ _) P.nn (by norm_num) W₂ (G := G) (fun k hk => mG k (wk hk).1) (fun k hk => pG k (wk hk).1)
  obtain ⟨m2, l2⟩ := tl_low (W := wd t (T - η) (T + η) K) (c := 1 / 4) (Finset.filter_subset _ _) P.nn (by norm_num) W₂ (G := G') (fun k hk => mG' k (wk hk).1) (fun k hk => pG' k (wk hk).1)
  have dd := min_le_left δ₁ δ₂
  have dd' := min_le_right δ₁ δ₂
  obtain ⟨ζ, ζ1, ζ2⟩ := dob (Trj E) (tl (p K) K) (Yt L sg a t) _ _ (meas_Yt h hsg.lev.meas a t) l2 m1 l1
    (fun ω hω z hz => by
      obtain ⟨k, ω⟩ := ω
      obtain ⟨w1, g1⟩ := hω
      obtain ⟨u1, u2, u3⟩ := wk w1
      simp only at u1 u2 u3 g1
      have x1 := (le_add_of_nonneg_right (norm_nonneg _)).trans (hG' k u1 ω g1 z hz)
      have x2 := nf k u1 T (abs_le.mpr ⟨by linarith, by linarith⟩) z (hz.trans (le_max_right _ _))
      refine (norm_sub_le_norm_sub_add_norm_sub _ (Fn L sg a t (fun _ : Fin k => 0) z).1 _).trans ((add_le_add x1 x2).trans (by linarith)))
    (fun ω hω => by
      obtain ⟨k, ω⟩ := ω
      obtain ⟨w1, g1⟩ := hω
      obtain ⟨u1, u2, u3⟩ := wk w1
      simp only at u1 u2 u3 g1
      obtain ⟨b1, b2⟩ := hG k u1 ω g1
      refine ⟨reg_mono b1 (le_max_left _ _), fun z hz => ?_⟩
      have x1 := (le_add_of_nonneg_right (norm_nonneg _)).trans (b2 z hz)
      have x2 := nf k u1 T (abs_le.mpr ⟨by linarith, by linarith⟩) z (hz.trans (le_max_left _ _))
      refine (norm_sub_le_norm_sub_add_norm_sub _ (Fn L sg a t (fun _ : Fin k => 0) z).1 _).trans ((add_le_add x1 x2).trans (by linarith)))
  exact ⟨dr, e (Vk L sg a t (p K) K) _ dr ⟨ζ, ζ1, fun z hz => ζ2 z (hr z hz)⟩⟩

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
  obtain ⟨R, r, hR, r2, hr⟩ := radius (E := E) q1 k1 l0
  have pth : ∀ z, ‖(fl L T z).1 - z.1‖ ≤ T := fun z => (disp_flow hF T z).trans (by rw [abs_of_pos T0])
  obtain ⟨R₀, R00, dob⟩ := doeblin_fix (continuous_flow_right hF T) (flow_flip_flow hF T) T0.le pth (far_all h hD T0)
  obtain ⟨C, C1, HF⟩ := flow_reg h hD R00 S0.le
  obtain ⟨δ₂, δ20, dob⟩ := dob C (by linarith) (HF T T0.le TS)
  obtain ⟨n, R₁, δ₁, n1, R10, δ10, dob⟩ := dob r
  obtain ⟨g₂, g20, g21, G₂, -⟩ := H.near Ts (show 0 < min δ₁ δ₂ by positivity)
  obtain ⟨ε, ε0, dob⟩ := dob g₂ g20
  obtain ⟨C', ρ, e⟩ := erg_of (X := E) q0 q1 k1 ε0 n1 hR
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
  obtain ⟨Gd, hGd⟩ : ∃ Gd : Set (ULift.{u} ℝ), Gd = ULift.down ⁻¹' (Icc (T - min δ₁ δ₂) (T + min δ₁ δ₂) ∩ Icc 0 S) := ⟨_, rfl⟩
  have mGd : MeasurableSet Gd := by rw [hGd]; exact md (measurableSet_Icc.inter measurableSet_Icc)
  have low : ENNReal.ofReal g₂ ≤ ν.map (ULift.up.{u} : ℝ → ULift.{u} ℝ) Gd := by
    rw [Measure.map_apply mu mGd, hGd]
    refine G₂.trans (le_of_eq (measure_congr ?_))
    filter_upwards [H.supp] with T' hT'
    exact ⟨fun h => ⟨h, hT'⟩, fun h => h.1⟩
  have near : ∀ ω ∈ Gd, ∀ z, ‖(Y ω z).1 - (fl L T z).1‖ ≤ min δ₁ δ₂ := fun ω hω z => by
    rw [hGd] at hω
    obtain ⟨⟨a1, a2⟩, -⟩ := hω
    have e2 : fl L ω.down z = fl L (ω.down - T) (fl L T z) := by
      have := flow_add hF T (ω.down - T) z
      rwa [add_sub_cancel] at this
    change ‖(fl L ω.down z).1 - _‖ ≤ _
    rw [e2]; exact (disp_flow hF _ _).trans (abs_le.mpr ⟨by linarith, by linarith⟩)
  obtain ⟨ζ, ζ1, ζ2⟩ := dob (ULift.{u} ℝ) (ν.map ULift.up) Y Gd Gd mY low mGd low (fun ω hω z _ => (near ω hω z).trans (min_le_left _ _))
    (fun ω hω => ⟨by rw [hGd] at hω; exact HF ω.down hω.2.1 hω.2.2, fun z _ => (near ω hω z).trans (min_le_right _ _)⟩)
  rw [← ek] at ζ2
  obtain ⟨μ₀, E₀⟩ := e (Pv L ν) _ D ⟨ζ, ζ1, fun z hz => ζ2 z (hr z hz)⟩
  have : pos L = μ₀ := E₀.uniq _ h.prob (stat_Pv h hD ν)
  rw [← this] at E₀
  exact ⟨q, K₁, C', ρ, _, D, E₀⟩

/-- **Uniform geometric ergodicity at every trajectory length**, for every law of the lengths other than the point mass at zero, and a noise level with a bounded and Lipschitz gradient. -/
theorem ergo_any {g : E → ℝ} {sb Ls Gs Sg X lam : ℝ} (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S0 : 0 < S) (l0 : 0 < lam) (Sg0 : 0 ≤ Sg) (X0 : 0 ≤ X) (sb0 : 0 ≤ sb) (Ls0 : 0 ≤ Ls)
    (Gs0 : 0 ≤ Gs) (hg : Lev2 g sb Ls Gs) (H : Law S p ν) {T : ℝ} (Ts : T ∈ ν.support) (T0 : 0 < T) : Ergo L g S p ν Sg X lam := by
  refine ⟨erg_any_flow h hD S0 l0 H Ts T0, ?_⟩
  obtain ⟨q₁, K₂, C₁, ρ₁, M₁, a₀, K₀, a00, -, hE⟩ := erg_any h hD (sb := Sg * sb) (Ls := Sg * Ls) (Gs := Sg * Gs) S0 (mul_nonneg Sg0 sb0) (mul_nonneg Sg0 Ls0) (mul_nonneg Sg0 Gs0) l0 H Ts T0
  have lim : Tendsto (fun K : ℕ => X * (S / K) ^ 2) atTop (𝓝 (X * 0 ^ 2)) := ((tendsto_const_div_atTop_nhds_zero_nat S).pow 2).const_mul X
  rw [zero_pow two_ne_zero, mul_zero] at lim
  obtain ⟨K₃, H3⟩ := eventually_atTop.mp (lim.eventually (ge_mem_nhds a00))
  refine ⟨q₁, K₂, C₁, ρ₁, M₁, max K₀ K₃, fun K hK σ χ hσ hχ => ?_⟩
  refine hE K ((le_max_left _ _).trans hK) _ (lev2_mul hg hσ) _ ?_
  have : 1 + χ * (S / K) ^ 2 - 1 = χ * (S / K) ^ 2 := by ring
  rw [this, abs_mul, abs_of_nonneg (sq_nonneg (S / (K : ℝ)))]
  exact (mul_le_mul_of_nonneg_right hχ (sq_nonneg _)).trans (H3 K ((le_max_right _ _).trans hK))

end RTS.ClasErg
