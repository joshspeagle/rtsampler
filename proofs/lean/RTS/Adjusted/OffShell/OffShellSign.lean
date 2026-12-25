import RTS.Adjusted.OffShell.OffShellEnergy
import RTS.Adjusted.OffShell.TurningPointFlow
import RTS.Adjusted.OffShell.BlockKdkDkdKdk
import RTS.Bias.GaussianRemainder.BiasDensityRegularity

/-!
# The sign of the energy error in the plane (paper: `prop:off-shell`(ii))

The `K` steps are palindromic compositions with nonnegative arcs, `θ = K h` is fixed and `h → 0`. Let `m` be `|x|² - (x·u)²` along
the flow in the plane from `|x| = r`, `x·u = 0`.

* `list`: `w2 = h² ∑ₖ β₂⁽ᵏ⁾ (m((k-1)h) - m(kh)) + o(h²)`, uniformly in the list of compositions, where `β₂⁽ᵏ⁾` is the constant of
  the `k`-th step.
* `one`: `w2 = h² β₂ (r² - m(θ)) + o(h²)` if all steps have the same constant.
* `pos_of`, `neg_of`: the sign of `w2` for small steps.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.ShelSign

open Sampler FlowSteps ShadowThm ShadowDensity ShadowGauss MixtWord MixtLimit ShelPlane ShelLim ShelFlow
open BiasDrift (Pos)
open BiasGauss (Scheme tame_L0)
open BiasSource (fl)
open RadialChain (flowR)
open GaussianStart (L0)

/-- A palindromic composition with nonnegative arcs whose drifts and whose kicks sum to one. -/
structure Comp (l : List Sub) : Prop where
  pos : Pos l
  pal : l.reverse = l
  ds : dsum l = 1
  ks : ksum l = 1

theorem comp_DKD : Comp (DKD 1) := ⟨BiasDrift.pos_DKD, rfl, DKD_sums.1, DKD_sums.2⟩
theorem comp_KDK : Comp (KDK 1) := ⟨BiasDrift.pos_KDK, rfl, KDK_sums.1, KDK_sums.2⟩
theorem comp_block : Comp ShelBlock.block :=
  ⟨ShelBlock.pos_block, ShelBlock.pal_block, ShelBlock.dsum_block, ShelBlock.ksum_block⟩

theorem fin_P2 : Module.finrank ℝ P2 = 2 := by simp

theorem Comp.scheme {l : List Sub} (h : Comp l) : Scheme (L0 : P2 → ℝ) l :=
  GapWord.scheme tame_L0 fin_P2.ge h.pos h.pal h.ds h.ks

/-! ### Along the flow -/

theorem red_flow (r t : ℝ) : RadialChain.red (fl (L0 : P2 → ℝ) t (ps r 0)) = flowR 1 t (r ^ 2, 0) := by
  have e : RadialChain.red (ps r 0) = (r ^ 2, 0) := by
    refine Prod.ext (ps_norm r 0) ?_
    have := ps_inner r (q := 0) (by simp)
    rwa [mul_zero] at this
  rw [CausticSol.red_fl, cod_P2, e]; simp

/-- The third-order coefficient of one step on the Gaussian. -/
theorem Fc_L0 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (l : List Sub) (z : Phase E) :
    Fc (L0 : E → ℝ) l z = -(ShadowWord.beta l * (2 * (cod E : ℝ)⁻¹ ^ 2 * ⟪z.1, (z.2 : E)⟫ * (‖z.1‖ ^ 2 - ⟪z.1, (z.2 : E)⟫ ^ 2))) := by
  have hf : fderiv ℝ (scr (L0 : E → ℝ)) = fun _ => -ContinuousLinearMap.id ℝ E := funext fun x => by
    rw [scr_L0]; exact (hasFDerivAt_id x).neg.fderiv
  have a : q11 (scr (L0 : E → ℝ)) z.1 z.2 = 0 := by
    rw [q11, hf, fderiv_fun_const]
    change ⟪(0 : E), (z.2 : E)⟫ = 0
    rw [inner_zero_left]
  have uu : ⟪(z.2 : E), (z.2 : E)⟫ = 1 := by rw [real_inner_self_eq_norm_sq, norm_dir]; norm_num
  have hv : ∀ v : E, (-ContinuousLinearMap.id ℝ E) v = -v := fun v => rfl
  have b : q12 (scr (L0 : E → ℝ)) z.1 z.2 = 0 := by
    rw [q12, hf, scr_L0]
    simp only [hv, inner_neg_left, inner_neg_right, uu, real_inner_comm z.1 (z.2 : E)]
    ring
  rw [Fc, a, b, q22, scr_L0]
  simp only [inner_neg_left, norm_neg]
  ring

theorem Fc_flow (l : List Sub) (r t : ℝ) :
    Fc (L0 : P2 → ℝ) l (fl L0 t (ps r 0)) = -(ShadowWord.beta l * (2 * qq r t * mt r t)) := by
  have e := red_flow r t
  have e1 : ‖(fl (L0 : P2 → ℝ) t (ps r 0)).1‖ ^ 2 = (flowR 1 t (r ^ 2, 0)).1 := congrArg Prod.fst e
  have e2 : ⟪(fl (L0 : P2 → ℝ) t (ps r 0)).1, ((fl (L0 : P2 → ℝ) t (ps r 0)).2 : P2)⟫ = (flowR 1 t (r ^ 2, 0)).2 := congrArg Prod.snd e
  rw [Fc_L0, e1, e2, cod_P2, ShelFlow.qq, ShelFlow.mt]; simp

/-- The increments of `m` over short times. -/
theorem riem (r : ℝ) {θ : ℝ} {ε : ℝ} (ε0 : 0 < ε) : ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ h, 0 ≤ h → h ≤ t₀ → ∀ s, 0 ≤ s → s + h ≤ θ →
    |h * (2 * qq r s * mt r s) - (mt r (s + h) - mt r s)| ≤ ε * h := by
  have c : Continuous fun t => 2 * qq r t * mt r t :=
    (continuous_const.mul (continuous_iff_continuousAt.mpr fun t => (dq r t).continuousAt)).mul
      (continuous_iff_continuousAt.mpr fun t => (dm r t).continuousAt)
  obtain ⟨η, η0, hη⟩ := Metric.uniformContinuousOn_iff.mp ((isCompact_Icc (a := 0) (b := θ)).uniformContinuousOn_of_continuous
    c.continuousOn) ε ε0
  refine ⟨η / 2, by positivity, fun h h0 h1 s s0 hs => ?_⟩
  have d : ∀ t ∈ Icc s (s + h), HasDerivWithinAt (fun t => mt r t - t * (2 * qq r s * mt r s))
      (2 * qq r t * mt r t - 2 * qq r s * mt r s) (Icc s (s + h)) t := fun t _ => by
    have := (dm r t).sub ((hasDerivAt_id t).mul_const (2 * qq r s * mt r s))
    rw [one_mul] at this
    exact this.hasDerivWithinAt
  have b : ∀ t ∈ Icc s (s + h), ‖2 * qq r t * mt r t - 2 * qq r s * mt r s‖ ≤ ε := fun t ht => by
    have := hη t ⟨s0.trans ht.1, ht.2.trans hs⟩ s ⟨s0, by linarith⟩ (by
      rw [Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]; linarith [ht.2])
    rw [Real.dist_eq] at this
    exact this.le
  have := (convex_Icc s (s + h)).norm_image_sub_le_of_norm_hasDerivWithin_le d b (left_mem_Icc.mpr (by linarith))
    (right_mem_Icc.mpr (by linarith))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, show s + h - s = h by ring, abs_of_nonneg h0] at this
  rw [abs_sub_comm]
  refine le_trans (le_of_eq ?_) this
  congr 1; ring

/-! ### Lists of compositions -/

/-- The sub-moves of the steps `l (ω 0), l (ω 1), …`. -/
def steps {J : Type*} (l : J → List Sub) {K : ℕ} (ω : Fin K → J) : List Sub := (List.ofFn ω).flatMap l

theorem steps_scale {J : Type*} (l : J → List Sub) {K : ℕ} (ω : Fin K → J) (t : ℝ) :
    (steps l ω).map (scale t) = mw l t (List.ofFn ω) := by rw [steps, mw, List.map_flatMap]

variable {J : Type*} [Fintype J] {l : J → List Sub}

/-- **Any list of compositions.** The energy error in the plane is `h² ∑ₖ β₂⁽ᵏ⁾ (m((k-1)h) - m(kh)) + o(h²)`, uniformly in the
list. -/
theorem list (hl : ∀ j, Comp (l j)) {r θ : ℝ} (r0 : 0 ≤ r) (θ0 : 0 < θ) {ε : ℝ} (ε0 : 0 < ε) : ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K →
    ∀ ω : Fin K → J, |w2 (steps l ω) r (θ / K) -
      (θ / K) ^ 2 * ∑ k : Fin K, ShadowWord.beta (l (ω k)) * (mt r (k * (θ / K)) - mt r ((k + 1) * (θ / K)))| ≤ ε * (θ / K) ^ 2 := by
  obtain ⟨B, hB⟩ : ∃ B, B = ∑ j, |ShadowWord.beta (l j)| := ⟨_, rfl⟩
  have B0 : 0 ≤ B := by rw [hB]; exact Finset.sum_nonneg fun j _ => abs_nonneg _
  have Bj : ∀ j, |ShadowWord.beta (l j)| ≤ B := fun j => by
    rw [hB]; exact Finset.single_le_sum (f := fun j => |ShadowWord.beta (l j)|) (fun j _ => abs_nonneg _) (Finset.mem_univ j)
  obtain ⟨t₀, h0, -, H⟩ := en_riemann (tame_L0 (E := P2)) fin_P2.ge (fun j => (hl j).scheme) θ0 r (half_pos ε0)
  obtain ⟨t₁, h1, H1⟩ := riem r (θ := θ) (show 0 < ε / (2 * (B + 1) * θ) by positivity)
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (ev_small θ0 (lt_min h0 h1))
  refine ⟨K₀, fun K hK ω => ?_⟩
  obtain ⟨K0, t0, ht⟩ := hK₀ K hK
  have K0' : (0 : ℝ) < K := by exact_mod_cast K0
  obtain ⟨h, hh⟩ : ∃ h, h = θ / K := ⟨_, rfl⟩
  have Kh : K * h = θ := by rw [hh]; field_simp
  rw [← hh] at t0 ht ⊢
  have a := H h t0.le (ht.trans (min_le_left _ _)) K ω Kh.le (ps r 0) (by
    rw [ps, norm_smul, norm_e0, mul_one, Real.norm_of_nonneg r0])
  rw [w2, steps_scale]
  simp only [Fc_flow] at a
  have b : |∑ k : Fin K, h * -(ShadowWord.beta (l (ω k)) * (2 * qq r (k * h) * mt r (k * h))) -
      ∑ k : Fin K, ShadowWord.beta (l (ω k)) * (mt r (k * h) - mt r ((k + 1) * h))| ≤ ε / 2 := by
    rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ k : Fin K, |h * -(ShadowWord.beta (l (ω k)) * (2 * qq r (k * h) * mt r (k * h))) -
          ShadowWord.beta (l (ω k)) * (mt r (k * h) - mt r ((k + 1) * h))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin K, B * (ε / (2 * (B + 1) * θ) * h) := Finset.sum_le_sum fun k _ => by
        have k1 : ((k : ℕ) : ℝ) + 1 ≤ K := by exact_mod_cast k.2
        have c := H1 h t0.le (ht.trans (min_le_right _ _)) (k * h) (by positivity) (by nlinarith)
        rw [show h * -(ShadowWord.beta (l (ω k)) * (2 * qq r (k * h) * mt r (k * h))) -
            ShadowWord.beta (l (ω k)) * (mt r (k * h) - mt r ((k + 1) * h)) =
            -(ShadowWord.beta (l (ω k)) * (h * (2 * qq r (k * h) * mt r (k * h)) - (mt r (k * h + h) - mt r (k * h)))) by
          rw [show ((k : ℕ) + 1 : ℝ) * h = k * h + h by ring]; ring, abs_neg, abs_mul]
        exact mul_le_mul (Bj _) c (abs_nonneg _) B0
      _ = B / (B + 1) * (ε / 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Kh]
        have := t0.ne'
        have : B + 1 ≠ 0 := by positivity
        field_simp
      _ ≤ 1 * (ε / 2) := by
        gcongr
        rw [div_le_one (by positivity)]; linarith
      _ = ε / 2 := one_mul _
  have t2 : 0 < h ^ 2 := by positivity
  calc _ ≤ |en L0 (mw l h (List.ofFn ω)) (ps r 0) -
        h ^ 2 * ∑ k : Fin K, h * -(ShadowWord.beta (l (ω k)) * (2 * qq r (k * h) * mt r (k * h)))| +
        |h ^ 2 * ∑ k : Fin K, h * -(ShadowWord.beta (l (ω k)) * (2 * qq r (k * h) * mt r (k * h))) -
          h ^ 2 * ∑ k : Fin K, ShadowWord.beta (l (ω k)) * (mt r (k * h) - mt r ((k + 1) * h))| := abs_sub_le _ _ _
    _ ≤ ε / 2 * h ^ 2 + h ^ 2 * (ε / 2) := by
      refine add_le_add a ?_
      rw [← mul_sub, abs_mul, abs_of_pos t2]
      exact mul_le_mul_of_nonneg_left b t2.le
    _ = ε * h ^ 2 := by ring

/-- **Steps with the same constant.** `w2 = h² β₂ (r² - m(θ)) + o(h²)`, uniformly in the list. -/
theorem one (hl : ∀ j, Comp (l j)) {β : ℝ} (hβ : ∀ j, ShadowWord.beta (l j) = β) {r θ : ℝ} (r0 : 0 ≤ r) (θ0 : 0 < θ) {ε : ℝ}
    (ε0 : 0 < ε) : ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → ∀ ω : Fin K → J,
      |w2 (steps l ω) r (θ / K) - (θ / K) ^ 2 * (β * (r ^ 2 - mt r θ))| ≤ ε * (θ / K) ^ 2 := by
  obtain ⟨K₀, H⟩ := list hl r0 θ0 ε0
  refine ⟨max K₀ 1, fun K hK ω => ?_⟩
  have K0 : (0 : ℝ) < K := by exact_mod_cast (le_max_right _ _).trans hK
  have := H K ((le_max_left _ _).trans hK) ω
  have e : ∑ k : Fin K, ShadowWord.beta (l (ω k)) * (mt r (k * (θ / K)) - mt r ((k + 1) * (θ / K))) = β * (r ^ 2 - mt r θ) := by
    simp only [hβ]
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k : ℕ => mt r (k * (θ / K)) - mt r ((k + 1) * (θ / K))) K]
    have := Finset.sum_range_sub' (fun k : ℕ => mt r (k * (θ / K))) K
    push_cast at this
    rw [this, zero_mul, (at_zero r).2, show (K : ℝ) * (θ / K) = θ by field_simp]
  rwa [e] at this

/-- The error in the plane is positive for small steps if `β₂ (r² - m(θ)) > 0`. -/
theorem pos_of (hl : ∀ j, Comp (l j)) {β : ℝ} (hβ : ∀ j, ShadowWord.beta (l j) = β) {r θ : ℝ} (r0 : 0 ≤ r) (θ0 : 0 < θ)
    (hs : 0 < β * (r ^ 2 - mt r θ)) : ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → ∀ ω : Fin K → J, 0 < w2 (steps l ω) r (θ / K) := by
  obtain ⟨K₀, H⟩ := one hl hβ r0 θ0 (half_pos hs)
  refine ⟨max K₀ 1, fun K hK ω => ?_⟩
  have K0 : (0 : ℝ) < K := by exact_mod_cast (le_max_right _ _).trans hK
  have a := (abs_le.mp (H K ((le_max_left _ _).trans hK) ω)).1
  have t0 : 0 < (θ / K) ^ 2 := by positivity
  nlinarith

/-- The error in the plane is negative for small steps if `β₂ (r² - m(θ)) < 0`. -/
theorem neg_of (hl : ∀ j, Comp (l j)) {β : ℝ} (hβ : ∀ j, ShadowWord.beta (l j) = β) {r θ : ℝ} (r0 : 0 ≤ r) (θ0 : 0 < θ)
    (hs : β * (r ^ 2 - mt r θ) < 0) : ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → ∀ ω : Fin K → J, w2 (steps l ω) r (θ / K) < 0 := by
  obtain ⟨K₀, H⟩ := one hl hβ r0 θ0 (show 0 < -(β * (r ^ 2 - mt r θ)) / 2 by linarith)
  refine ⟨max K₀ 1, fun K hK ω => ?_⟩
  have K0 : (0 : ℝ) < K := by exact_mod_cast (le_max_right _ _).trans hK
  have a := (abs_le.mp (H K ((le_max_left _ _).trans hK) ω)).2
  have t0 : 0 < (θ / K) ^ 2 := by positivity
  nlinarith

end RTS.ShelSign
