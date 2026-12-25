import RTS.Adjusted.OffShell.OffShellRandomSteps
import RTS.Adjusted.OffShell.AdjustedChainFromMode

/-!
# Small steps in high dimension for every list of compositions (paper: `prop:off-shell`(iii))

The steps are palindromic compositions with nonnegative arcs and may have different constants `β₂⁽ᵏ⁾`. For a list of `K` steps of
size `t` in the plane let `kap = ∑ₖ β₂⁽ᵏ⁾ (m((k-1)t) - m(kt))`.

* `near`, `joint`: `W/h²` is close to `kap` with probability close to one, uniformly over all lists, if `D` is large, `h/√D` small,
  `|x|/√D` close to `r` and `K h/√D ≤ θ`.
* `lln`: if the steps are drawn independently, `kap` is close to `β̄ (r² - m(θ))` with probability close to one.
* `rand`: then `W/h² → β̄ (r² - m(θ))` in probability over the velocity and the choices.
* `formula`, `low`, `high`: the acceptance rate of trajectories with independent choices.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.ShelList

open Sampler FlowSteps ShadowThm ShadowDensity ShadowGauss MixtWord MixtLimit ShelPlane ShelLim ShelFlow ShelSign ShelScale ShelRand
open BiasSource (fl fld_lip)
open BiasGauss (tame_L0)
open GaussianStart (L0 mm)

variable {J : Type*} [Fintype J] {l : J → List Sub}

/-- The sum in `ShelSign.list`. -/
noncomputable def kap (l : J → List Sub) (r t : ℝ) {K : ℕ} (ω : Fin K → J) : ℝ :=
  ∑ k : Fin K, ShadowWord.beta (l (ω k)) * (ShelFlow.mt r (k * t) - ShelFlow.mt r ((k + 1) * t))

/-- `kap` for one common constant. -/
theorem kap_one {β : ℝ} (hβ : ∀ j, ShadowWord.beta (l j) = β) (r t : ℝ) {K : ℕ} (ω : Fin K → J) :
    kap l r t ω = β * (r ^ 2 - ShelFlow.mt r (K * t)) := by
  simp only [kap, hβ]
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k : ℕ => ShelFlow.mt r (k * t) - ShelFlow.mt r ((k + 1) * t)) K]
  have := Finset.sum_range_sub' (fun k : ℕ => ShelFlow.mt r (k * t)) K
  push_cast at this
  rw [this, zero_mul, (at_zero r).2]

/-- `2 (x·u) m` in the plane. -/
noncomputable def GG (z : Phase P2) : ℝ := 2 * ⟪z.1, (z.2 : P2)⟫ * (‖z.1‖ ^ 2 - ⟪z.1, (z.2 : P2)⟫ ^ 2)

theorem cont_GG : Continuous GG := by unfold GG; fun_prop

theorem Fc_GG (l : List Sub) (z : Phase P2) : Fc (L0 : P2 → ℝ) l z = -(ShadowWord.beta l * GG z) := by
  rw [Fc_L0, cod_P2, GG]; simp

theorem GG_flow (r t : ℝ) : GG (fl (L0 : P2 → ℝ) t (ps r 0)) = 2 * qq r t * ShelFlow.mt r t := by
  have e := red_flow r t
  have e1 : ‖(fl (L0 : P2 → ℝ) t (ps r 0)).1‖ ^ 2 = (RadialChain.flowR 1 t (r ^ 2, 0)).1 := congrArg Prod.fst e
  have e2 : ⟪(fl (L0 : P2 → ℝ) t (ps r 0)).1, ((fl (L0 : P2 → ℝ) t (ps r 0)).2 : P2)⟫ = (RadialChain.flowR 1 t (r ^ 2, 0)).2 :=
    congrArg Prod.snd e
  rw [GG, e1, e2, qq, ShelFlow.mt]

/-- **The plane.** The energy error of every list of small steps near the start `(r, 0)`. -/
theorem near (hl : ∀ j, Comp (l j)) (r : ℝ) {S : ℝ} (S0 : 0 < S) {ε : ℝ} (ε0 : 0 < ε) : ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧
    ∀ (K : ℕ) (ω : Fin K → J) (t ρ q : ℝ), 0 < t → t < d → |ρ - r| < d → |q| < d → K * t ≤ S →
      |en L0 ((steps l ω).map (scale t)) (ps ρ q) / t ^ 2 - kap l r t ω| < ε := by
  obtain ⟨B, hB⟩ : ∃ B, B = ∑ j, |ShadowWord.beta (l j)| := ⟨_, rfl⟩
  have B0 : 0 ≤ B := by rw [hB]; exact Finset.sum_nonneg fun j _ => abs_nonneg _
  have Bj : ∀ j, |ShadowWord.beta (l j)| ≤ B := fun j => by
    rw [hB]; exact Finset.single_le_sum (f := fun j => |ShadowWord.beta (l j)|) (fun j _ => abs_nonneg _) (Finset.mem_univ j)
  have hF := fld_lip (tame_L0 (E := P2))
  obtain ⟨e₁, he₁⟩ : ∃ e₁, e₁ = ε / (4 * (B + 1) * S) := ⟨_, rfl⟩
  have e10 : 0 < e₁ := by rw [he₁]; positivity
  obtain ⟨t₀, h0, h01, H⟩ := en_riemann (tame_L0 (E := P2)) fin_P2.ge (fun j => (hl j).scheme) S0 (|r| + 1) (show 0 < ε / 4 by positivity)
  obtain ⟨t₁, h1, H1⟩ := riem r (θ := S) e10
  have cG : Continuous fun p : ℝ × ℝ × ℝ => GG (fl (L0 : P2 → ℝ) p.1 (ps p.2.1 p.2.2)) :=
    cont_GG.comp ((FlowMap.continuous_flow hF).comp (continuous_fst.prodMk (cont_ps.comp continuous_snd)))
  obtain ⟨δ, δ0, hδ⟩ := Metric.uniformContinuousOn_iff.mp (((isCompact_Icc (a := (0 : ℝ)) (b := S)).prod
    ((isCompact_Icc (a := r - 1) (b := r + 1)).prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1)))).uniformContinuousOn_of_continuous
      cG.continuousOn) e₁ e10
  refine ⟨min (min t₀ t₁) (min δ 1), by positivity, (min_le_right _ _).trans (min_le_right _ _), fun K ω t ρ q p0 pd hρ hq hK => ?_⟩
  have d0 := pd.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have d1 := pd.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have d2 : min (min t₀ t₁) (min δ 1) ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have d3 : min (min t₀ t₁) (min δ 1) ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have t2 : 0 < t ^ 2 := by positivity
  have a := H t p0.le d0 K ω hK (ps ρ q) (by
    rw [ps, norm_smul, norm_e0, mul_one, Real.norm_eq_abs]
    have := abs_sub_abs_le_abs_sub ρ r
    linarith)
  rw [steps_scale]
  have b : |∑ k : Fin K, t * Fc L0 (l (ω k)) (fl L0 (k * t) (ps ρ q)) - kap l r t ω| ≤ ε / 2 := by
    rw [kap, ← Finset.sum_sub_distrib]
    calc _ ≤ ∑ k : Fin K, |t * Fc L0 (l (ω k)) (fl L0 (k * t) (ps ρ q)) -
          ShadowWord.beta (l (ω k)) * (ShelFlow.mt r (k * t) - ShelFlow.mt r ((k + 1) * t))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin K, B * (2 * e₁ * t) := Finset.sum_le_sum fun k _ => by
        have k1 : ((k : ℕ) : ℝ) + 1 ≤ K := by exact_mod_cast k.2
        have k0 : (0 : ℝ) ≤ k * t := by positivity
        have k2 : (k : ℝ) * t + t ≤ S := by nlinarith
        have c := H1 t p0.le d1 (k * t) k0 k2
        have c' := hδ ((k : ℝ) * t, ρ, q) ⟨⟨k0, by linarith⟩, by
            have := abs_lt.mp (hρ.trans_le d3)
            constructor <;> linarith [this.1, this.2], by
            have := abs_lt.mp (hq.trans_le d3)
            constructor <;> linarith [this.1, this.2]⟩ ((k : ℝ) * t, r, 0) ⟨⟨k0, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by norm_num, by norm_num⟩⟩ (by
          rw [Prod.dist_eq, Prod.dist_eq, dist_self, max_lt_iff, max_lt_iff]
          exact ⟨δ0, by rw [Real.dist_eq]; exact hρ.trans_le d2, by rw [Real.dist_eq, sub_zero]; exact hq.trans_le d2⟩)
        rw [Real.dist_eq] at c'
        simp only [GG_flow] at c'
        rw [Fc_GG, show t * -(ShadowWord.beta (l (ω k)) * GG (fl L0 (k * t) (ps ρ q))) -
            ShadowWord.beta (l (ω k)) * (ShelFlow.mt r (k * t) - ShelFlow.mt r ((k + 1) * t)) =
            -(ShadowWord.beta (l (ω k)) * (t * (GG (fl L0 (k * t) (ps ρ q)) - 2 * qq r (k * t) * ShelFlow.mt r (k * t)) +
              (t * (2 * qq r (k * t) * ShelFlow.mt r (k * t)) - (ShelFlow.mt r (k * t + t) - ShelFlow.mt r (k * t))))) by
          rw [show ((k : ℕ) + 1 : ℝ) * t = k * t + t by ring]; ring, abs_neg, abs_mul]
        refine mul_le_mul (Bj _) ((abs_add_le _ _).trans ?_) (abs_nonneg _) B0
        rw [abs_mul, abs_of_pos p0]
        nlinarith
      _ = 2 * (B * e₁) * (K * t) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ 2 * (B * e₁) * S := mul_le_mul_of_nonneg_left hK (by positivity)
      _ = B / (B + 1) * (ε / 2) := by rw [he₁]; field_simp; ring
      _ ≤ 1 * (ε / 2) := by
        gcongr
        rw [div_le_one (by positivity)]; linarith
      _ = ε / 2 := one_mul _
  obtain ⟨A, hA⟩ : ∃ A, A = ∑ k : Fin K, t * Fc L0 (l (ω k)) (fl L0 (k * t) (ps ρ q)) := ⟨_, rfl⟩
  rw [← hA] at a b
  have a' : |en L0 (mw l t (List.ofFn ω)) (ps ρ q) / t ^ 2 - A| ≤ ε / 4 := by
    have : en L0 (mw l t (List.ofFn ω)) (ps ρ q) / t ^ 2 - A = (en L0 (mw l t (List.ofFn ω)) (ps ρ q) - t ^ 2 * A) / t ^ 2 := by
      field_simp
    rw [this, abs_div, abs_of_pos t2, div_le_iff₀ t2]; exact a
  calc _ ≤ |en L0 (mw l t (List.ofFn ω)) (ps ρ q) / t ^ 2 - A| + |A - kap l r t ω| := abs_sub_le _ _ _
    _ < ε := by linarith

/-- **The joint limit for every list.** -/
theorem joint (hl : ∀ j, Comp (l j)) (r : ℝ) {θ : ℝ} (θ0 : 0 < θ) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∃ D₀ : ℕ, 2 ≤ D₀ ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
      D₀ ≤ Module.finrank ℝ E → ∀ (K : ℕ) (ω : Fin K → J) (x : E) (h : ℝ), 0 < h → h / √(Module.finrank ℝ E : ℝ) ≤ d →
        |‖x‖ / √(Module.finrank ℝ E : ℝ) - r| ≤ d → K * h / √(Module.finrank ℝ E : ℝ) ≤ θ →
          unif E {u : Dir E | ε ≤ |en L0 ((steps l ω).map (scale h)) (x, u) / h ^ 2 - kap l r (h / √(cod E : ℝ)) ω|} ≤
            ENNReal.ofReal ε := by
  obtain ⟨d, d0, d1, H⟩ := near hl r (show 0 < 2 * θ by positivity) ε0
  have B0 : 0 < |r| + 1 := by positivity
  have ev1 := ratio.eventually (Metric.ball_mem_nhds 1 (show 0 < min 1 (d / (4 * (|r| + 1))) by positivity))
  have ev2 : ∀ᶠ D : ℕ in atTop, 1 / (d ^ 2 * ε) ≤ (D : ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  obtain ⟨D₀, hD₀⟩ := eventually_atTop.mp (ev1.and ev2)
  refine ⟨d / 8, by positivity, max D₀ 2, le_max_right _ _, ?_⟩
  intro E _ _ _ _ _ hD K ω x h h0 h1 hx hK
  have hD2 : 2 ≤ Module.finrank ℝ E := (le_max_right _ _).trans hD
  haveI := FarRate.nontriv hD2
  have n0 := FarRate.cod_pos hD2
  obtain ⟨q1, q2⟩ := hD₀ _ ((le_max_left _ _).trans hD)
  have D0 : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast (by omega : 0 < Module.finrank ℝ E)
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = √(Module.finrank ℝ E : ℝ) / √(cod E : ℝ) := ⟨_, rfl⟩
  have q1' : |κ - 1| < min 1 (d / (4 * (|r| + 1))) := by rw [hκ]; exact q1
  have k1 : |κ - 1| < 1 := q1'.trans_le (min_le_left _ _)
  have k2 : |κ - 1| * (|r| + 1) < d / 4 := by
    have := q1'.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at this
    linarith
  have sD : 0 < √(Module.finrank ℝ E : ℝ) := sqrt_pos.mpr D0
  have sn : 0 < √(cod E : ℝ) := sqrt_pos.mpr n0
  have κ0 : 0 < κ := by rw [hκ]; positivity
  have κ2 : κ ≤ 2 := by linarith [(abs_lt.mp k1).2]
  have tr : ∀ b : ℝ, b / √(cod E : ℝ) = b / √(Module.finrank ℝ E : ℝ) * κ := fun b => by rw [hκ]; field_simp
  have c1 : |‖x‖ / √(cod E : ℝ) - r| < d := by
    have e : ‖x‖ / √(cod E : ℝ) - r = (‖x‖ / √(Module.finrank ℝ E : ℝ) - r) * κ + r * (κ - 1) := by rw [tr]; ring
    rw [e]
    calc _ ≤ |(‖x‖ / √(Module.finrank ℝ E : ℝ) - r) * κ| + |r * (κ - 1)| := abs_add_le _ _
      _ ≤ d / 8 * 2 + (|r| + 1) * |κ - 1| := by
        rw [abs_mul, abs_mul, abs_of_pos κ0]
        gcongr
        linarith
      _ < d := by linarith
  have c2 : K * (h / √(cod E : ℝ)) ≤ 2 * θ := by
    rw [← mul_div_assoc, tr]
    calc _ ≤ θ * 2 := mul_le_mul hK κ2 κ0.le θ0.le
      _ = 2 * θ := by ring
  have t0 : 0 < h / √(cod E : ℝ) := by positivity
  have c3 : h / √(cod E : ℝ) < d := by
    rw [tr]
    calc _ ≤ d / 8 * 2 := mul_le_mul h1 κ2 κ0.le (by positivity)
      _ < d := by linarith
  -- the comparison with the plane
  have key : ∀ (u : Dir E) (q : ℝ), |q| < d → ⟪x, (u : E)⟫ = ‖x‖ * q →
      |en L0 ((steps l ω).map (scale h)) (x, u) / h ^ 2 - kap l r (h / √(cod E : ℝ)) ω| < ε := by
    intro u q hq hxu
    have p := plane n0 cod_P2 (steps l ω) h (x, u) (ps (‖x‖ / √(cod E : ℝ)) q)
      (by rw [ps_norm, div_pow, sq_sqrt n0.le]) (by rw [ps_inner _ (hq.le.trans d1), hxu]; ring)
    have e : en L0 ((steps l ω).map (scale h)) (x, u) / h ^ 2 =
        en L0 ((steps l ω).map (scale (h / √(cod E : ℝ)))) (ps (‖x‖ / √(cod E : ℝ)) q) / (h / √(cod E : ℝ)) ^ 2 := by
      rw [p, div_pow, sq_sqrt n0.le]; field_simp
    rw [e]
    exact H K ω _ _ q t0 c3 c1 hq c2
  rcases eq_or_ne x 0 with rfl | hx0
  · have : {u : Dir E | ε ≤ |en L0 ((steps l ω).map (scale h)) ((0 : E), u) / h ^ 2 - kap l r (h / √(cod E : ℝ)) ω|} = ∅ := by
      refine eq_empty_of_forall_notMem fun u hu => ?_
      exact absurd (key u 0 (by simpa using d0) (by simp)) (not_lt.mpr hu)
    rw [this, measure_empty]; exact zero_le
  · have xp : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have he : ‖‖x‖⁻¹ • x‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ xp.ne']
    refine le_trans (measure_mono fun u hu => ?_) ((cheb he d0).trans (ENNReal.ofReal_le_ofReal ?_))
    · by_contra hc
      have hc' : |⟪(u : E), ‖x‖⁻¹ • x⟫| < d := not_le.mp hc
      refine absurd (key u _ hc' ?_) (not_lt.mpr hu)
      rw [inner_smul_right, real_inner_comm]; field_simp
    · rw [div_le_iff₀ (by positivity)] at q2 ⊢
      linarith

/-! ### Independent choices -/

variable [MeasurableSpace J] [MeasurableSingletonClass J] (P : Measure J) [IsProbabilityMeasure P]

theorem mean_kap (l : J → List Sub) (r t : ℝ) (K : ℕ) :
    ∫ ω, kap l r t ω ∂(Measure.pi fun _ : Fin K => P) = bbar P l * (r ^ 2 - ShelFlow.mt r (K * t)) := by
  simp only [kap]
  rw [integral_finsetSum _ fun k _ => Integrable.of_finite]
  have : ∀ k : Fin K, ∫ ω : Fin K → J, ShadowWord.beta (l (ω k)) * (ShelFlow.mt r (k * t) - ShelFlow.mt r ((k + 1) * t))
      ∂(Measure.pi fun _ : Fin K => P) = bbar P l * (ShelFlow.mt r (k * t) - ShelFlow.mt r ((k + 1) * t)) := fun k => by
    rw [coin_mean P k fun j => ShadowWord.beta (l j) * (ShelFlow.mt r (k * t) - ShelFlow.mt r ((k + 1) * t)), bbar, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [this]
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k : ℕ => ShelFlow.mt r (k * t) - ShelFlow.mt r ((k + 1) * t)) K]
  have := Finset.sum_range_sub' (fun k : ℕ => ShelFlow.mt r (k * t)) K
  push_cast at this
  rw [this, zero_mul, (at_zero r).2]

/-- **The law of large numbers for `kap`.** -/
theorem lln (l : J → List Sub) (r : ℝ) {θ : ℝ} (θ0 : 0 < θ) {ε : ℝ} (ε0 : 0 < ε) : ∃ d : ℝ, 0 < d ∧ ∀ (K : ℕ) (t : ℝ), 0 < t → t < d →
    |K * t - θ| < d → (Measure.pi fun _ : Fin K => P) {ω | ε ≤ |kap l r t ω - bbar P l * (r ^ 2 - ShelFlow.mt r θ)|} ≤
      ENNReal.ofReal ε := by
  obtain ⟨C, C0, hC⟩ := lip_m r (θ + 1)
  obtain ⟨B, hB⟩ : ∃ B, B = ∑ j, |ShadowWord.beta (l j)| := ⟨_, rfl⟩
  have B0 : 0 ≤ B := by rw [hB]; exact Finset.sum_nonneg fun j _ => abs_nonneg _
  have Bj : ∀ j, |ShadowWord.beta (l j)| ≤ B := fun j => by
    rw [hB]; exact Finset.single_le_sum (f := fun j => |ShadowWord.beta (l j)|) (fun j _ => abs_nonneg _) (Finset.mem_univ j)
  obtain ⟨A, hA⟩ : ∃ A, A = B ^ 2 * C ^ 2 * (θ + 1) + 1 := ⟨_, rfl⟩
  have A0 : 0 < A := by rw [hA]; positivity
  have cm : ContinuousAt (fun s => bbar P l * (r ^ 2 - ShelFlow.mt r s)) θ :=
    (continuousAt_const.sub (dm r θ).continuousAt).const_mul _
  obtain ⟨δ, δ0, hδ⟩ := Metric.continuousAt_iff.mp cm (ε / 2) (half_pos ε0)
  refine ⟨min (min δ 1) (ε ^ 3 / (4 * A)), by positivity, fun K t t0 td hK => ?_⟩
  have d1 := td.trans_le (min_le_right _ _)
  have d2 := hK.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have d3 := hK.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have Kt : K * t ≤ θ + 1 := by linarith [(abs_lt.mp d3).2]
  let X : Fin K → J → ℝ := fun k j => ShadowWord.beta (l j) * (ShelFlow.mt r (k * t) - ShelFlow.mt r ((k + 1) * t))
  have Xb : ∀ k j, |X k j| ≤ B * (C * t) := fun k j => by
    have k1 : ((k : ℕ) : ℝ) + 1 ≤ K := by exact_mod_cast k.2
    have := hC (k * t) t (by positivity) t0.le (by nlinarith)
    rw [show ((k : ℕ) : ℝ) * t + t = (k + 1) * t by ring] at this
    simp only [X, abs_mul]
    exact mul_le_mul (Bj j) this (abs_nonneg _) B0
  have mX : ∀ k, MemLp (X k) 2 P := fun k => MemLp.of_discrete
  have mS : MemLp (∑ k, fun ω : Fin K → J => X k (ω k)) 2 (Measure.pi fun _ : Fin K => P) := MemLp.of_discrete
  have var : Var[∑ k, fun ω : Fin K → J => X k (ω k); Measure.pi fun _ : Fin K => P] ≤ A * t := by
    rw [variance_sum_pi mX]
    calc _ ≤ ∑ _k : Fin K, (B * (C * t)) ^ 2 := Finset.sum_le_sum fun k _ => by
          refine (variance_le_expectation_sq (measurable_of_countable _).aestronglyMeasurable).trans ?_
          calc ∫ j, (X k ^ 2) j ∂P ≤ ∫ _, (B * (C * t)) ^ 2 ∂P := by
                refine integral_mono Integrable.of_finite (integrable_const _) fun j => ?_
                simp only [Pi.pow_apply]
                rw [← sq_abs (X k j)]
                exact pow_le_pow_left₀ (abs_nonneg _) (Xb k j) 2
            _ = _ := by simp
      _ = B ^ 2 * C ^ 2 * (K * t) * t := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ B ^ 2 * C ^ 2 * (θ + 1) * t := by gcongr
      _ ≤ A * t := by gcongr; rw [hA]; linarith
  have es : (∑ k, fun ω : Fin K → J => X k (ω k)) = fun ω => kap l r t ω := by funext ω; simp [kap, X]
  have ch := meas_ge_le_variance_div_sq mS (half_pos ε0)
  rw [es] at ch var
  rw [mean_kap] at ch
  have dd := hδ (x := K * t) (by rw [Real.dist_eq]; exact d2)
  rw [Real.dist_eq] at dd
  refine le_trans (measure_mono fun ω hω => ?_) (ch.trans (ENNReal.ofReal_le_ofReal ?_))
  · rw [mem_setOf_eq] at hω ⊢
    have := abs_sub_le (kap l r t ω) (bbar P l * (r ^ 2 - ShelFlow.mt r (K * t))) (bbar P l * (r ^ 2 - ShelFlow.mt r θ))
    linarith
  · rw [div_le_iff₀ (by positivity)]
    refine var.trans ?_
    rw [lt_div_iff₀ (by positivity)] at d1
    nlinarith

/-- The set of the pairs of choices and velocities with a deviation is measurable. -/
theorem meas_dev {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K : ℕ} (h κ ε : ℝ) (x : E) :
    MeasurableSet {p : (Fin K → J) × Dir E | ε ≤ |en L0 ((steps l p.1).map (scale h)) (x, p.2) / h ^ 2 - κ|} := by
  refine measurableSet_le measurable_const ((Measurable.sub_const (Measurable.div_const ?_ _) _).abs)
  exact measurable_from_prod_countable_right fun ω => meas_en (steps l ω) h x

/-- **Independent choices.** `W/h²` is close to `β̄ (r² - m(θ))` with probability close to one, over the choices and the velocity. -/
theorem rand (hl : ∀ j, Comp (l j)) (r : ℝ) {θ : ℝ} (θ0 : 0 < θ) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∃ D₀ : ℕ, 2 ≤ D₀ ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
      D₀ ≤ Module.finrank ℝ E → ∀ (K : ℕ) (x : E) (h : ℝ), 0 < h → h / √(Module.finrank ℝ E : ℝ) ≤ d →
        |‖x‖ / √(Module.finrank ℝ E : ℝ) - r| ≤ d → |K * h / √(Module.finrank ℝ E : ℝ) - θ| ≤ d →
          ((Measure.pi fun _ : Fin K => P).prod (unif E)) {p : (Fin K → J) × Dir E |
            ε ≤ |en L0 ((steps l p.1).map (scale h)) (x, p.2) / h ^ 2 - bbar P l * (r ^ 2 - ShelFlow.mt r θ)|} ≤ ENNReal.ofReal ε := by
  obtain ⟨d₁, d10, D₁, hD₁, H1⟩ := joint hl r (show 0 < θ + 1 by positivity) (half_pos ε0)
  obtain ⟨d₂, d20, H2⟩ := lln P l r θ0 (half_pos ε0)
  have ev1 := ratio.eventually (Metric.ball_mem_nhds 1 (show 0 < min 1 (d₂ / (4 * (θ + 1))) by positivity))
  obtain ⟨D₂, hD₂⟩ := eventually_atTop.mp ev1
  refine ⟨min d₁ (min 1 (d₂ / 8)), by positivity, max D₁ D₂, hD₁.trans (le_max_left _ _), ?_⟩
  intro E _ _ _ _ _ hD K x h h0 h1 hx hK
  have hD2 : 2 ≤ Module.finrank ℝ E := hD₁.trans ((le_max_left _ _).trans hD)
  haveI := FarRate.nontriv hD2
  have n0 := FarRate.cod_pos hD2
  have D0 : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast (by omega : 0 < Module.finrank ℝ E)
  have q1 := hD₂ _ ((le_max_right _ _).trans hD)
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = √(Module.finrank ℝ E : ℝ) / √(cod E : ℝ) := ⟨_, rfl⟩
  have q1' : |κ - 1| < min 1 (d₂ / (4 * (θ + 1))) := by rw [hκ]; exact q1
  have k1 : |κ - 1| < 1 := q1'.trans_le (min_le_left _ _)
  have k2 : |κ - 1| * (θ + 1) < d₂ / 4 := by
    have := q1'.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at this
    linarith
  have sD : 0 < √(Module.finrank ℝ E : ℝ) := sqrt_pos.mpr D0
  have sn : 0 < √(cod E : ℝ) := sqrt_pos.mpr n0
  have κ0 : 0 < κ := by rw [hκ]; positivity
  have κ2 : κ ≤ 2 := by linarith [(abs_lt.mp k1).2]
  have tr : ∀ b : ℝ, b / √(cod E : ℝ) = b / √(Module.finrank ℝ E : ℝ) * κ := fun b => by rw [hκ]; field_simp
  have m1 : min d₁ (min 1 (d₂ / 8)) ≤ d₁ := min_le_left _ _
  have m2 : min d₁ (min 1 (d₂ / 8)) ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have m3 : min d₁ (min 1 (d₂ / 8)) ≤ d₂ / 8 := (min_le_right _ _).trans (min_le_right _ _)
  have b2 := H2 K (h / √(cod E : ℝ)) (by positivity) (by
      rw [tr]
      calc _ ≤ d₂ / 8 * 2 := mul_le_mul (h1.trans m3) κ2 κ0.le (by positivity)
        _ < d₂ := by linarith) (by
      have e : K * (h / √(cod E : ℝ)) - θ = (K * h / √(Module.finrank ℝ E : ℝ) - θ) * κ + θ * (κ - 1) := by
        rw [← mul_div_assoc, tr]; ring
      rw [e]
      calc _ ≤ |(K * h / √(Module.finrank ℝ E : ℝ) - θ) * κ| + |θ * (κ - 1)| := abs_add_le _ _
        _ ≤ d₂ / 8 * 2 + (θ + 1) * |κ - 1| := by
          rw [abs_mul, abs_mul, abs_of_pos κ0, abs_of_pos θ0]
          gcongr
          · exact hK.trans m3
          · linarith
        _ < d₂ := by linarith)
  have b1 := fun ω : Fin K → J => H1 E ((le_max_left _ _).trans hD) K ω x h h0 (h1.trans m1) (hx.trans m1)
    (by linarith [(abs_le.mp (hK.trans m2)).2])
  obtain ⟨κ', hk⟩ : ∃ κ', κ' = bbar P l * (r ^ 2 - ShelFlow.mt r θ) := ⟨_, rfl⟩
  rw [← hk] at b2 ⊢
  obtain ⟨A, hA⟩ : ∃ A : Set (Fin K → J), A = {ω | ε / 2 ≤ |kap l r (h / √(cod E : ℝ)) ω - κ'|} := ⟨_, rfl⟩
  have mA : MeasurableSet A := Set.toFinite A |>.measurableSet
  rw [← hA] at b2
  rw [Measure.prod_apply (meas_dev h κ' ε x)]
  calc _ ≤ ∫⁻ ω, (A.indicator 1 ω + ENNReal.ofReal (ε / 2)) ∂(Measure.pi fun _ : Fin K => P) := by
        refine lintegral_mono fun ω => ?_
        by_cases hω : ω ∈ A
        · rw [indicator_of_mem hω]; exact prob_le_one.trans le_self_add
        · rw [indicator_of_notMem hω, zero_add]
          refine le_trans (measure_mono fun u hu => ?_) (b1 ω)
          rw [hA, mem_setOf_eq, not_le] at hω
          change ε ≤ |en L0 ((steps l ω).map (scale h)) (x, u) / h ^ 2 - κ'| at hu
          rw [mem_setOf_eq]
          have := abs_sub_le (en L0 ((steps l ω).map (scale h)) (x, u) / h ^ 2) (kap l r (h / √(cod E : ℝ)) ω) κ'
          linarith
    _ = (Measure.pi fun _ : Fin K => P) A + ENNReal.ofReal (ε / 2) := by
      rw [lintegral_add_right _ measurable_const, lintegral_indicator_one mA]; simp
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := by gcongr
    _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

end RTS.ShelList
