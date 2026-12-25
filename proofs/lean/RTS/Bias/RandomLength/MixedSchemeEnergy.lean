import RTS.Bias.RandomLength.MixedSchemeErgodic

/-!
# The energy error of steps with different schemes to first order (paper: `prop:random-scheme`)

The energy error of one step of the scheme `l j` from `z` is `h³ Fc (l j) z + O(h⁴)` on bounded sets (`one_third`). The
trajectories follow the flow for every word, so that the energy error of a trajectory with the schemes `ω` is `h² ∑ h Fc (l
(ω k)) (z_{kh}) + o(h²)`, uniformly in `ω` (`en_riemann`). If all steps use the scheme `l j`, the sum converges to
`-(φ_j(z_S) - φ_j(z_0))` by `thm:shadow` (`sum_tendsto`). The mean over independent choices is linear in the summands, and
therefore `E (e^{-W} - 1)/h² → ∑ p_j (φ_j(z_S) - φ_j(z_0))` (`dens_coin`). `dens_mix` and `adj_mix` are the limits of the
density and of the adjoint, which `BiasMain.main` needs.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal

namespace RTS.MixtLimit

open Sampler FlowMap FlowSteps ShadowThm ShadowDensity ShadowWord ShadowMain ShadowSmooth BiasKernel BiasMain BiasTame
    BiasSource BiasDrift BiasPot BiasGauss
  MixtWord

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {L : E → ℝ} {m b M Γ γ : ℝ}

/-! ### One step -/

omit [MeasurableSpace E] [BorelSpace E] in
/-- The coefficient of `h³` in the energy error of one step of the scheme `l`. -/
noncomputable def Fc (L : E → ℝ) (l : List Sub) (z : Phase E) : ℝ :=
  alpha l * q11 (scr L) z.1 z.2 + (alpha l - beta l) * q12 (scr L) z.1 z.2 - beta l * q22 (scr L) z.1 z.2

theorem Fc_cont (h : Tame L m b M Γ γ) (l : List Sub) : Continuous (Fc L l) := by
  have cd := (tgt h.smooth).cd
  exact ((continuous_const.mul (c_q11 cd)).add (continuous_const.mul (c_q12 cd))).sub (continuous_const.mul (c_q22 cd))

/-- The energy error of one step, uniformly on bounded sets. -/
theorem one_third (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {l : List Sub} (hl : Scheme L l) (R : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ t, 0 ≤ t → t ≤ 1 → ∀ z : Phase E, ‖z.1‖ ≤ R →
        |en L (l.map (scale t)) z - t ^ 3 * Fc L l z| ≤ C * t ^ 4 := by
  have hs : ContDiff ℝ 4 (scr L) := contDiff_score h.smooth (by norm_num)
  have p1 := (path_sums l).1.trans hl.ds
  have p2 := (path_sums l).2.trans hl.ks
  obtain ⟨C, hC, hb⟩ := energy_bound (pr (tgt h.smooth) (cod_ne hD)) (l := l) p1 p2 (half_of_palindrome hl.pal p1 p2)
    (exp_eng (tgt h.smooth) (cod_ne hD) (n := 4) (h.smooth.of_le (by norm_num)) hs l
      ((isCompact_closedBall (0 : E) R).prod (isCompact_univ (X := Dir E))))
  refine ⟨C, hC, fun t t0 t1 z hz => ?_⟩
  have := hb z ⟨by simpa using hz, mem_univ _⟩ t (by rwa [abs_of_nonneg t0])
  rw [(ShadowMain.run_eq (tgt h.smooth) (cod_ne hD) t l z).2, abs_of_nonneg t0] at this
  rw [mul_comm (t ^ 3)]
  exact this

variable {J : Type*} [Fintype J] {l : J → List Sub}

theorem Fc_unif (h : Tame L m b M Γ γ) (l : J → List Sub) (R : ℝ) {δ : ℝ} (δ0 : 0 < δ) : ∃ η : ℝ,
    0 < η ∧ ∀ (j : J) (y y' : Phase E), ‖y.1‖ ≤ R → ‖y'.1‖ ≤ R →
    dist y y' < η → |Fc L (l j) y - Fc L (l j) y'| ≤ δ := by
  have c : Continuous fun z : Phase E => fun j : J => Fc L (l j) z := continuous_pi fun j => Fc_cont h (l j)
  have u := ((isCompact_closedBall (0 : E) R).prod (isCompact_univ (X := Dir E))).uniformContinuousOn_of_continuous
      c.continuousOn
  obtain ⟨η, η0, hη⟩ := Metric.uniformContinuousOn_iff.mp u δ δ0
  refine ⟨η, η0, fun j y y' hy hy' d => ?_⟩
  have := hη y ⟨by simpa using hy, mem_univ _⟩ y' ⟨by simpa using hy', mem_univ _⟩ d
  rw [← Real.dist_eq]
  exact (dist_le_pi_dist (fun j : J => Fc L (l j) y) (fun j : J => Fc L (l j) y') j).trans this.le

/-! ### A trajectory -/

/-- The energy error of a trajectory, uniformly in the choices of the schemes. -/
theorem en_riemann (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (hl : ∀ j, Scheme L (l j)) {S : ℝ} (S0 : 0 < S) (R : ℝ)
    {ε : ℝ} (ε0 : 0 < ε) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 ∧ ∀ t, 0 ≤ t → t ≤ t₀ → ∀ (n : ℕ) (ω : Fin n → J), n * t ≤ S → ∀ z : Phase E, ‖z.1‖ ≤ R →
      |en L (mw l t (List.ofFn ω)) z - t ^ 2 * ∑ k : Fin n, t * Fc L (l (ω k)) (fl L (k * t) z)| ≤ ε * t ^ 2 := by
  have ha : ∀ j, darc (l j) = 1 := fun j => by rw [(hl j).pos.dsum, (hl j).ds]
  choose C C0 hC using fun j => one_third h hD (hl j) (R + S)
  have CC : 0 ≤ ∑ j, C j := Finset.sum_nonneg fun j _ => C0 j
  obtain ⟨C₁, C10, hC₁⟩ := conv_mix (fld_lip h) (fun j => (hl j).ds) (fun j => (hl j).ks) ha R S0.le
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = ε / (2 * S) := ⟨_, rfl⟩
  have δ0 : 0 < δ := by rw [hδ]; positivity
  obtain ⟨η, η0, hη⟩ := Fc_unif h l (R + S) δ0
  refine ⟨min 1 (min (η / (2 * (C₁ + 1))) (δ / (∑ j, C j + 1))), lt_min one_pos (lt_min (by positivity) (by positivity)),
      min_le_left _ _,
    fun t t0 ht => ?_⟩
  have t1 : t ≤ 1 := ht.trans (min_le_left _ _)
  have t2 : t ≤ η / (2 * (C₁ + 1)) := ht.trans ((min_le_right _ _).trans (min_le_left _ _))
  have t3 : t ≤ δ / (∑ j, C j + 1) := ht.trans ((min_le_right _ _).trans (min_le_right _ _))
  rw [le_div_iff₀ (by positivity)] at t2 t3
  have t2' : C₁ * t < η := by nlinarith
  have t3' : (∑ j, C j) * t ≤ δ := by nlinarith
  have key : ∀ (n : ℕ) (ω : Fin n → J), n * t ≤ S → ∀ z : Phase E, ‖z.1‖ ≤ R →
      |en L (mw l t (List.ofFn ω)) z - t ^ 2 * ∑ k : Fin n, t * Fc L (l (ω k)) (fl L (k * t) z)| ≤ n * (t ^ 3 * (2 * δ)) := by
    intro n
    induction n with
    | zero => intro ω _ z _; simp [mw_nil, en_nil]
    | succ n ih =>
      intro ω hn z hz
      push_cast at hn ⊢
      have n0 : 0 ≤ (n : ℝ) * t := by positivity
      have hn' : (n : ℝ) * t ≤ S := by linarith
      have i := ih (fun k => ω k.castSucc) hn' z hz
      rw [List.ofFn_succ', List.concat_eq_append, mw_append, mw_one, en_append, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      obtain ⟨y, hy⟩ : ∃ y, y = st (fld (scr L)) (mw l t (List.ofFn fun k => ω k.castSucc)) z := ⟨_, rfl⟩
      rw [← hy]
      have len : ((List.ofFn fun k : Fin n => ω k.castSucc).length : ℝ) = n := by rw [List.length_ofFn]
      have y1 : ‖y.1‖ ≤ R + S := by
        have := st_move (fld (scr L)) (mw l t (List.ofFn fun k => ω k.castSucc)) z
        rw [darc_mw t0 ha, len, ← hy] at this
        have := norm_sub_norm_le y.1 z.1
        linarith
      have y2 : ‖(fl L (n * t) z).1‖ ≤ R + S := by
        have := norm_flow_le (fld_lip h) (n * t) z
        rw [abs_of_nonneg n0] at this
        change ‖(flow (fld (scr L)) (n * t) z).1‖ ≤ R + S; linarith
      have d : dist y (fl L (n * t) z) < η := by
        have := hC₁ t t0 t1 (List.ofFn fun k => ω k.castSucc) (by rw [len]; exact hn') z hz
        rw [len, ← hy] at this
        exact this.trans_lt t2'
      have a1 := hC (ω (Fin.last n)) t t0 t1 y y1
      have a2 : C (ω (Fin.last n)) * t ^ 4 ≤ t ^ 3 * δ := by
        have := Finset.single_le_sum (fun j _ => C0 j) (Finset.mem_univ (ω (Fin.last n)))
        calc C (ω (Fin.last n)) * t ^ 4 ≤ (∑ j, C j) * t ^ 4 := mul_le_mul_of_nonneg_right this (by positivity)
          _ = t ^ 3 * ((∑ j, C j) * t) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left t3' (by positivity)
      have a3 := mul_le_mul_of_nonneg_left (hη (ω (Fin.last n)) y (fl L (n * t) z) y1 y2 d) (by positivity : 0 ≤ t ^ 3)
      rw [← abs_of_nonneg (by positivity : 0 ≤ t ^ 3), ← abs_mul, abs_of_nonneg (by positivity : 0 ≤ t ^ 3)] at a3
      have e : ∀ a b c d f g : ℝ, a + b - t ^ 2 * (c + t * d) = (a - t ^ 2 * c) + (b - t ^ 3 * f) + t ^ 3 * (f - d) :=
          fun a b c d f g => by ring
      rw [e _ _ _ _ (Fc L (l (ω (Fin.last n))) y) 0]
      refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
      linarith
  intro n ω hn z hz
  refine (key n ω hn z hz).trans ?_
  have e2 : (n : ℝ) * (t ^ 3 * (2 * δ)) = (n * t) * (ε / S) * t ^ 2 := by rw [hδ]; field_simp
  rw [e2]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg t)
  calc (n : ℝ) * t * (ε / S) ≤ S * (ε / S) := mul_le_mul_of_nonneg_right hn (by positivity)
    _ = ε := by field_simp

omit [Fintype J] in
/-- If all steps use the same scheme, the trajectory is that of the fixed composition. -/
theorem werr_eq (j : J) (S : ℝ) (K : ℕ) (z : Phase E) : en L (mw l (S / K) (List.ofFn fun _ : Fin K => j)) z = werr L (l j) S K
    z := by
  have e : ∀ (t : ℝ) (n : ℕ), (moves ((l j).map (scale t)) fun _ : Fin n => ()) = (mw l t (List.ofFn fun _ : Fin n => j)).map
      fun m => (m, ()) := fun t n => by
    induction n with
    | zero => simp [moves, mw_nil]
    | succ n ih =>
      have e1 : (moves ((l j).map (scale t)) fun _ : Fin (n + 1) => ()) = (((l j).map (scale t)).map fun m => (m, ())) ++ moves
          ((l j).map (scale t)) fun _ : Fin n => () := by
        simp [moves, List.ofFn_succ]
      rw [e1, ih, List.ofFn_succ, mw_cons, List.map_append]
  rw [werr, e]; rfl

theorem to_zero {f : ℕ → ℝ} (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ K in atTop, |f K| ≤ ε) : Tendsto f atTop (𝓝 0) :=
  Metric.tendsto_nhds.mpr fun ε ε0 => (h (ε / 2) (half_pos ε0)).mono fun K hK => by rw [Real.dist_eq, sub_zero]; linarith

/-- Step sizes become small. -/
theorem ev_small {S t₀ : ℝ} (S0 : 0 < S) (h0 : 0 < t₀) : ∀ᶠ K : ℕ in atTop, 0 < K ∧ 0 < S / (K : ℝ) ∧ S / (K : ℝ) ≤ t₀ := by
  filter_upwards [eventually_gt_atTop 0, (step_tendsto (S := S)).eventually (Iic_mem_nhds h0)] with K hK h1
  have K0 : (0 : ℝ) < K := by exact_mod_cast hK
  exact ⟨hK, by positivity, h1⟩

/-- The sums along the flow for one scheme. -/
theorem sum_tendsto (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (hl : ∀ j, Scheme L (l j)) {S : ℝ} (S0 : 0 < S)
    (j : J) (z : Phase E) :
    Tendsto (fun K : ℕ => ∑ k : Fin K, S / K * Fc L (l j) (fl L (k * (S / K)) z)) atTop
        (𝓝 (-(ph L (l j) (fl L S z) - ph L (l j) z))) := by
  have t1 := (werr_tendsto h hD (hl j).pal (hl j).ds (hl j).ks S0 z).neg
  refine tendsto_of_tendsto_of_dist t1 (to_zero fun ε ε0 => ?_)
  obtain ⟨t₀, h0, -, H⟩ := en_riemann h hD hl S0 ‖z.1‖ ε0
  filter_upwards [ev_small S0 h0] with K hK
  obtain ⟨K0, k0, k1⟩ := hK
  have K0' : (0 : ℝ) < K := by exact_mod_cast K0
  have := H (S / K) k0.le k1 K (fun _ => j) (le_of_eq (by field_simp)) z le_rfl
  rw [werr_eq] at this
  rw [abs_of_nonneg dist_nonneg, Real.dist_eq]
  have e : -(-werr L (l j) S K z / (S / K) ^ 2) - ∑ k : Fin K, S / K * Fc L (l j) (fl L (k * (S / K)) z) =
      (werr L (l j) S K z - (S / K) ^ 2 * ∑ k : Fin K, S / K * Fc L (l j) (fl L (k * (S / K)) z)) / (S / K) ^ 2 := by
        field_simp
  rw [e, abs_div, abs_of_pos (by positivity : 0 < (S / K : ℝ) ^ 2), div_le_iff₀ (by positivity)]
  exact this

/-! ### The mean over the choices -/

variable [MeasurableSpace J] [MeasurableSingletonClass J] (P : Measure J) [IsProbabilityMeasure P]

/-- The mean of a function of one choice. -/
theorem coin_mean {K : ℕ} (k : Fin K) (f : J → ℝ) : ∫ ω, f (ω k) ∂(Measure.pi fun _ : Fin K => P) = ∑ j, P.real {j} * f j := by
  have mp := measurePreserving_eval (fun _ : Fin K => P) k
  have e : ∫ j, f j ∂P = ∑ j, P.real {j} * f j := by rw [integral_fintype Integrable.of_finite]; simp only [smul_eq_mul]
  have e2 : ∫ j, f j ∂((Measure.pi fun _ : Fin K => P).map (Function.eval k)) = ∫ ω,
      f (ω k) ∂(Measure.pi fun _ : Fin K => P) :=
    integral_map mp.measurable.aemeasurable (measurable_of_countable f).aestronglyMeasurable
  rw [← e, ← e2, mp.map_eq]

/-- Means converge if the integrands are uniformly close. -/
theorem coin_tendsto {G H : ∀ K : ℕ, (Fin K → J) → ℝ} {r : ℝ} (h1 : ∀ ε : ℝ, 0 < ε → ∀ᶠ K in atTop, ∀ ω, |G K ω - H K ω| ≤ ε)
    (h2 : Tendsto (fun K => ∫ ω, H K ω ∂Measure.pi fun _ : Fin K => P) atTop (𝓝 r)) :
    Tendsto (fun K => ∫ ω, G K ω ∂Measure.pi fun _ : Fin K => P) atTop (𝓝 r) := by
  refine tendsto_of_tendsto_of_dist h2 (to_zero fun ε ε0 => ?_)
  filter_upwards [h1 ε ε0] with K hK
  rw [abs_of_nonneg dist_nonneg, dist_comm, Real.dist_eq, ← integral_sub Integrable.of_finite Integrable.of_finite]
  have := norm_integral_le_of_norm_le_const (μ := Measure.pi fun _ : Fin K => P) (f := fun ω => G K ω - H K ω) (C := ε)
      (.of_forall hK)
  simpa using this

/-- The mean weight of the trajectories from `z`, to first order. -/
theorem dens_coin (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (hl : ∀ j, Scheme L (l j)) {S : ℝ} (S0 : 0 < S)
    (z : Phase E) :
    Tendsto (fun K : ℕ => ∫ ω : Fin K → J, (exp (-en L (mw l (S / K) (List.ofFn ω)) z) - 1) / (S / K) ^ 2
        ∂Measure.pi fun _ : Fin K => P) atTop
      (𝓝 (∑ j, P.real {j} * (ph L (l j) (fl L S z) - ph L (l j) z))) := by
  have ha : ∀ j, darc (l j) = 1 := fun j => by rw [(hl j).pos.dsum, (hl j).ds]
  obtain ⟨A, B, A0, B0, hA⟩ := en_dom (fun j => (hl j).bd) ha S0.le
  obtain ⟨D, hD'⟩ : ∃ D, D = A * exp (B * ‖z.1‖) := ⟨_, rfl⟩
  have D0 : 0 ≤ D := by rw [hD']; positivity
  refine coin_tendsto P (H := fun K ω => -∑ k : Fin K, S / K * Fc L (l (ω k)) (fl L (k * (S / K)) z)) (fun ε ε0 => ?_) ?_
  · obtain ⟨t₀, h0, h01, H⟩ := en_riemann h hD hl S0 ‖z.1‖ (half_pos ε0)
    filter_upwards [ev_small S0 h0, ev_small S0 (by positivity : 0 < 1 / (D + 1)),
        ev_small S0 (by positivity : 0 < ε / (2 * (D ^ 2 + 1)))] with K hK hK2 hK3 ω
    obtain ⟨K0, k0, k1⟩ := hK
    have k2 := hK2.2.2
    have k3 := hK3.2.2
    have K0' : (0 : ℝ) < K := by exact_mod_cast K0
    have KS : (K : ℝ) * (S / K) = S := by field_simp
    have a1 := H (S / K) k0.le k1 K ω KS.le z le_rfl
    have a2 := hA (S / K) k0.le (k1.trans h01) (List.ofFn ω) (len_mul S0.le ω) z
    rw [← hD'] at a2
    obtain ⟨t, ht⟩ : ∃ t, t = S / (K : ℝ) := ⟨_, rfl⟩
    rw [← ht] at k0 k1 k2 k3 a1 a2 ⊢
    obtain ⟨W, hW⟩ : ∃ W, W = en L (mw l t (List.ofFn ω)) z := ⟨_, rfl⟩
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = ∑ k : Fin K, t * Fc L (l (ω k)) (fl L (k * t) z) := ⟨_, rfl⟩
    rw [← hW] at a1 a2 ⊢
    rw [← hQ] at a1 ⊢
    have t2 : 0 < t ^ 2 := by positivity
    have t1 : t ≤ 1 := k1.trans h01
    have tt : t ^ 2 ≤ t := by nlinarith
    rw [le_div_iff₀ (by positivity)] at k2 k3
    have w1 : |W| ≤ 1 := a2.trans (by nlinarith)
    have w2 := Real.abs_exp_sub_one_sub_id_le (x := -W) (by rwa [abs_neg])
    have w3 : W ^ 2 ≤ ε / 2 * t ^ 2 := by
      have h1 : W ^ 2 ≤ (t ^ 2 * D) ^ 2 := by rw [← sq_abs W]; exact pow_le_pow_left₀ (abs_nonneg _) a2 2
      have h2 : t ^ 2 * D ^ 2 ≤ ε / 2 := by nlinarith [sq_nonneg D]
      calc W ^ 2 ≤ (t ^ 2 * D) ^ 2 := h1
        _ = (t ^ 2 * D ^ 2) * t ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h2 t2.le
    have e : (exp (-W) - 1) / t ^ 2 - -Q = ((exp (-W) - 1 - -W) - (W - t ^ 2 * Q)) / t ^ 2 := by field_simp; ring
    rw [e, abs_div, abs_of_pos t2, div_le_iff₀ t2]
    refine (abs_sub _ _).trans ?_
    rw [neg_sq] at w2
    linarith
  · have e : ∀ K : ℕ, ∫ ω : Fin K → J, -∑ k : Fin K, S / K * Fc L (l (ω k)) (fl L (k * (S / K)) z)
        ∂(Measure.pi fun _ : Fin K => P) =
        ∑ j, P.real {j} * -∑ k : Fin K, S / K * Fc L (l j) (fl L (k * (S / K)) z) := fun K => by
      rw [integral_neg, integral_finsetSum _ fun k _ => Integrable.of_finite]
      have : ∀ k : Fin K, ∫ ω : Fin K → J, S / K * Fc L (l (ω k)) (fl L (k * (S / K)) z) ∂(Measure.pi fun _ : Fin K => P) =
          ∑ j, P.real {j} * (S / K * Fc L (l j) (fl L (k * (S / K)) z)) := fun k => coin_mean P k fun j =>
              S / K * Fc L (l j) (fl L (k * (S / K)) z)
      simp only [this, mul_neg, Finset.mul_sum, Finset.sum_neg_distrib]
      rw [Finset.sum_comm]
    simp only [e]
    refine tendsto_finsetSum _ fun j _ => Tendsto.const_mul _ ?_
    have := (sum_tendsto h hD hl S0 j z).neg
    rwa [neg_neg] at this

/-! ### Bounds and limits for the chain -/

/-- A common bound for `|e^{-W} - 1|/h²` and `e^{-W}`. -/
theorem exp_mix (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (hl : ∀ j, Scheme L (l j)) {S : ℝ} (S0 : 0 < S) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ᶠ K : ℕ in atTop, ∀ p : E × (Dir E × (Fin K → J)),
        |(exp (-mW L l S K p) - 1) / (S / K) ^ 2| ≤ A * exp (B * ‖p.1‖) ∧
      exp (-mW L l S K p) ≤ A * exp (B * ‖p.1‖) := by
  have ha : ∀ j, darc (l j) = 1 := fun j => by rw [(hl j).pos.dsum, (hl j).ds]
  have hk : ∀ j, karc (l j) = 1 := fun j => by rw [karc_pos (hl j).pos, (hl j).ks]
  obtain ⟨A, B, A0, B0, hA⟩ := en_dom (fun j => (hl j).bd) ha S0.le
  obtain ⟨C, C0, hC⟩ := en_crude h hD S0.le
  refine ⟨(A + 1) * exp C, B + C, by positivity, by positivity, ?_⟩
  filter_upwards [ev_small S0 one_pos] with K hK p
  obtain ⟨K1, t0, t1⟩ := hK
  have t2 : 0 < (S / K : ℝ) ^ 2 := by positivity
  have len := len_mul S0.le p.2.2
  have w1 : |mW L l S K p| ≤ (S / K) ^ 2 * (A * exp (B * ‖p.1‖)) := hA (S / K) t0.le t1 (List.ofFn p.2.2) len (p.1, p.2.1)
  have w2 : |mW L l S K p| ≤ C * (1 + ‖p.1‖) :=
    hC (mw l (S / K) (List.ofFn p.2.2)) (by rw [darc_mw t0.le ha]; exact len) (by rw [karc_mw t0.le hk]; exact len)
        (p.1, p.2.1)
  obtain ⟨W, hW⟩ : ∃ W, W = mW L l S K p := ⟨_, rfl⟩
  rw [← hW] at w1 w2 ⊢
  have e2 : exp |W| ≤ exp C * exp (C * ‖p.1‖) := by
    rw [← exp_add]; exact exp_le_exp.mpr (by linarith)
  have eB : 1 ≤ exp (B * ‖p.1‖) := one_le_exp (by positivity)
  have ee : exp ((B + C) * ‖p.1‖) = exp (B * ‖p.1‖) * exp (C * ‖p.1‖) := by rw [← exp_add]; congr 1; ring
  rw [ee]
  constructor
  · rw [abs_div, abs_of_pos t2, div_le_iff₀ t2]
    have := exp_sub_one (-W)
    rw [abs_neg] at this
    refine this.trans ?_
    calc _ ≤ (S / K) ^ 2 * (A * exp (B * ‖p.1‖)) * (exp C * exp (C * ‖p.1‖)) := mul_le_mul w1 e2 (exp_pos _).le (by positivity)
      _ = A * exp C * (exp (B * ‖p.1‖) * exp (C * ‖p.1‖)) * (S / K) ^ 2 := by ring
      _ ≤ _ := by gcongr; linarith
  · have : exp (-W) ≤ exp |W| := exp_le_exp.mpr (neg_le_abs _)
    calc _ ≤ 1 * exp C * (1 * exp (C * ‖p.1‖)) := by rw [one_mul, one_mul]; exact this.trans e2
      _ ≤ _ := by gcongr; linarith

variable [Nontrivial E]

/-- Means over the velocity and the choices. -/
theorem mean_tendsto {G : ∀ K : ℕ, Dir E × (Fin K → J) → ℝ} (mG : ∀ K, Measurable (G K)) {B : ℝ}
    (hB : ∀ᶠ K in atTop, ∀ θ, |G K θ| ≤ B) {g : Dir E → ℝ}
    (hg : ∀ u, Tendsto (fun K => ∫ ω, G K (u, ω) ∂Measure.pi fun _ : Fin K => P) atTop (𝓝 (g u))) :
    Tendsto (fun K => ∫ θ, G K θ ∂(unif E).prod (Measure.pi fun _ : Fin K => P)) atTop (𝓝 (∫ u, g u ∂unif E)) := by
  have e : ∀ᶠ K in atTop, ∫ u, ∫ ω, G K (u, ω) ∂(Measure.pi fun _ : Fin K => P) ∂unif E = ∫ θ,
      G K θ ∂(unif E).prod (Measure.pi fun _ : Fin K => P) := by
    filter_upwards [hB] with K hK
    exact (integral_prod _ (Integrable.of_bound (mG K).aestronglyMeasurable B (.of_forall hK))).symm
  refine Tendsto.congr' e ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => B) (.of_forall fun K => ?_) ?_ (integrable_const _)
      (.of_forall hg)
  · exact ((mG K).stronglyMeasurable.integral_prod_right').aestronglyMeasurable
  · filter_upwards [hB] with K hK
    refine .of_forall fun u => ?_
    have := norm_integral_le_of_norm_le_const (μ := Measure.pi fun _ : Fin K => P) (f := fun ω => G K (u, ω)) (C := B)
        (.of_forall fun ω => hK (u, ω))
    simpa using this

theorem mean_bound {K : ℕ} {G : Dir E × (Fin K → J) → ℝ} {B : ℝ} (hB : ∀ θ, |G θ| ≤ B) : |∫ θ,
    G θ ∂(unif E).prod (Measure.pi fun _ : Fin K => P)| ≤ B := by
  have := norm_integral_le_of_norm_le_const (μ := (unif E).prod (Measure.pi fun _ : Fin K => P)) (f := G) (C := B)
      (.of_forall hB)
  simpa using this

/-- The density of `π T` as a mean. -/
theorem dn_mix (h : Tame L m b M Γ γ) {S : ℝ} {K : ℕ} {x : E} {B : ℝ}
    (hB : ∀ θ : Dir E × (Fin K → J), exp (-mW L l S K (x, θ)) ≤ B) :
    (dn ((unif E).prod (Measure.pi fun _ : Fin K => P)) (mW L l S K) x - 1) / (S / K) ^ 2 =
      ∫ θ, (exp (-mW L l S K (x, θ)) - 1) / (S / K) ^ 2 ∂(unif E).prod (Measure.pi fun _ : Fin K => P) := by
  have me : Measurable fun θ : Dir E × (Fin K → J) => exp (-mW L l S K (x, θ)) :=
      (((meas_mix h l S K).2.comp measurable_prodMk_left).neg).exp
  have i : Integrable (fun θ : Dir E × (Fin K → J) => exp (-mW L l S K (x, θ)))
      ((unif E).prod (Measure.pi fun _ : Fin K => P)) :=
    Integrable.of_bound me.aestronglyMeasurable B (.of_forall fun θ => by rw [Real.norm_of_nonneg (exp_pos _).le]; exact hB θ)
  rw [integral_div, integral_sub i (integrable_const _)]
  simp [dn]

/-- The density of `π T` to first order. -/
theorem dens_mix (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (hl : ∀ j, Scheme L (l j)) {S : ℝ} (S0 : 0 < S) (x : E) :
    Tendsto (fun K : ℕ => (dn ((unif E).prod (Measure.pi fun _ : Fin K => P)) (mW L l S K) x - 1) / (S / K) ^ 2) atTop
      (𝓝 (∑ j, P.real {j} * src L (l j) S x)) := by
  obtain ⟨A, B, A0, B0, hA⟩ := exp_mix h hD hl S0
  have t := mean_tendsto (E := E) P (G := fun K θ => (exp (-mW L l S K (x, θ)) - 1) / (S / K) ^ 2) (B := A * exp (B * ‖x‖))
    (fun K => ((((meas_mix h l S K).2.comp measurable_prodMk_left).neg).exp.sub_const 1).div_const _)
        (hA.mono fun K hK θ => (hK (x, θ)).1)
    (fun u => dens_coin P h hD hl S0 (x, u))
  have e : ∫ u, ∑ j, P.real {j} * (ph L (l j) (fl L S (x, u)) - ph L (l j) (x, u)) ∂unif E = ∑ j,
      P.real {j} * src L (l j) S x := by
    have c : ∀ j, Continuous fun u : Dir E => ph L (l j) (fl L S (x, u)) - ph L (l j) (x, u) := fun j =>
      (((phi_cont h (l j)).comp (cont_fl h S)).comp (Continuous.prodMk_right x)).sub
          ((phi_cont h (l j)).comp (Continuous.prodMk_right x))
    have i : ∀ j, Integrable (fun u : Dir E => ph L (l j) (fl L S (x, u)) - ph L (l j) (x, u)) (unif E) := fun j => by
      obtain ⟨N, hN⟩ := (isCompact_univ (X := Dir E)).exists_bound_of_continuousOn (c j).continuousOn
      exact Integrable.of_bound (c j).aestronglyMeasurable N (.of_forall fun u => hN u (mem_univ u))
    rw [integral_finsetSum _ fun j _ => (i j).const_mul _]
    exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
  rw [← e]
  refine t.congr' ?_
  filter_upwards [hA] with K hK
  exact (dn_mix P h (B := A * exp (B * ‖x‖)) fun θ => (hK (x, θ)).2).symm

theorem dens_mix_bound (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (hl : ∀ j, Scheme L (l j)) {S : ℝ} (S0 : 0 < S) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ᶠ K : ℕ in atTop, ∀ x : E,
      |(dn ((unif E).prod (Measure.pi fun _ : Fin K => P)) (mW L l S K) x - 1) / (S / K) ^ 2| ≤ A * exp (B * ‖x‖) := by
  obtain ⟨A, B, A0, B0, hA⟩ := exp_mix h hD hl S0
  refine ⟨A, B, A0, B0, hA.mono fun K hK x => ?_⟩
  rw [dn_mix P h (B := A * exp (B * ‖x‖)) fun θ => (hK (x, θ)).2]
  exact mean_bound P fun θ => (hK (x, θ)).1

/-- The adjoint of the chain on a continuous function converges to the chain with exact trajectories. -/
theorem adj_mix (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (hl : ∀ j, Scheme L (l j)) {S : ℝ} (S0 : 0 < S)
    {a : E → ℝ} (ca : Continuous a)
    {A' B' : ℝ} (B0' : 0 ≤ B') (hab : ∀ x, |a x| ≤ A' * exp (B' * ‖x‖)) (x : E) :
    Tendsto (fun K : ℕ => adj ((unif E).prod (Measure.pi fun _ : Fin K => P)) (mF L l S K) (mW L l S K) a x) atTop
        (𝓝 (∫ u, a (fl L S (x, u)).1 ∂unif E)) := by
  have ha : ∀ j, darc (l j) = 1 := fun j => by rw [(hl j).pos.dsum, (hl j).ds]
  obtain ⟨A, B, A0, B0, hA⟩ := exp_mix h hD hl S0
  have A0' : 0 ≤ A' := by have := (abs_nonneg _).trans (hab 0); simpa using this
  refine mean_tendsto (E := E) P (G := fun K θ => a (mF L l S K (x, θ)) * exp (-mW L l S K (x, θ)))
      (B := A' * exp (B' * (‖x‖ + S)) * (A * exp (B * ‖x‖)))
    (fun K => ?_) (hA.mono fun K hK θ => ?_) fun u => ?_
  · obtain ⟨m1, m2⟩ := meas_mix h l S K
    exact (ca.measurable.comp (m1.comp measurable_prodMk_left)).mul ((m2.comp measurable_prodMk_left).neg).exp
  · rw [abs_mul, abs_of_pos (exp_pos _)]
    refine mul_le_mul ((hab _).trans ?_) (hK (x, θ)).2 (exp_pos _).le (by positivity)
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (path_mix ha S0.le K (x, θ)).2 B0')) A0'
  · obtain ⟨A₁, B₁, A1, B1, hW⟩ := en_dom (fun j => (hl j).bd) ha S0.le
    obtain ⟨C₁, C10, hC₁⟩ := conv_mix (fld_lip h) (fun j => (hl j).ds) (fun j => (hl j).ks) ha ‖x‖ S0.le
    obtain ⟨D, hD'⟩ : ∃ D, D = A₁ * exp (B₁ * ‖x‖) := ⟨_, rfl⟩
    have D0 : 0 ≤ D := by rw [hD']; positivity
    -- the function `a(y) e^{-w}` is continuous at `(z_S, 0)`
    have c : Continuous fun q : E × ℝ => a q.1 * exp (-q.2) := by fun_prop
    refine coin_tendsto P (H := fun _ _ => a (fl L S (x, u)).1) (fun ε ε0 => ?_) (by simp)
    obtain ⟨η, η0, hη⟩ := Metric.continuous_iff.mp c ((fl L S (x, u)).1, 0) ε ε0
    filter_upwards [ev_small S0 one_pos, ev_small S0 (by positivity : 0 < η / (2 * (C₁ + 1))),
        ev_small S0 (by positivity : 0 < η / (2 * (D + 1)))]
      with K hK hK2 hK3 ω
    obtain ⟨K0, t0, t1⟩ := hK
    have k2 := hK2.2.2
    have k3 := hK3.2.2
    have K0' : (0 : ℝ) < K := by exact_mod_cast K0
    have len : ((List.ofFn ω).length : ℝ) * (S / K) = S := by rw [List.length_ofFn]; field_simp
    have a1 := hC₁ (S / K) t0.le t1 (List.ofFn ω) len.le (x, u) le_rfl
    have a2 : |mW L l S K (x, (u, ω))| ≤ (S / K) ^ 2 * D := by
      have := hW (S / K) t0.le t1 (List.ofFn ω) len.le (x, u)
      rwa [← hD'] at this
    rw [len, Prod.dist_eq] at a1
    rw [le_div_iff₀ (by positivity)] at k2 k3
    have tt : (S / K : ℝ) ^ 2 ≤ S / K := by nlinarith
    have b1 : dist (mF L l S K (x, (u, ω))) (fl L S (x, u)).1 < η := lt_of_le_of_lt ((le_max_left _ _).trans a1) (by nlinarith)
    have b2 : dist (mW L l S K (x, (u, ω))) 0 < η := by
      rw [Real.dist_eq, sub_zero]
      refine lt_of_le_of_lt a2 ?_
      have := mul_le_mul_of_nonneg_right tt D0
      nlinarith
    have := hη (mF L l S K (x, (u, ω)), mW L l S K (x, (u, ω))) (by rw [Prod.dist_eq]; exact max_lt b1 b2)
    rw [Real.dist_eq] at this
    simpa using this.le

theorem adj_mix_bound (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (hl : ∀ j, Scheme L (l j)) {S : ℝ} (S0 : 0 < S)
    {a : E → ℝ} {A' B' : ℝ} (B0' : 0 ≤ B')
    (hab : ∀ x, |a x| ≤ A' * exp (B' * ‖x‖)) : ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ᶠ K : ℕ in atTop, ∀ x : E,
      |adj ((unif E).prod (Measure.pi fun _ : Fin K => P)) (mF L l S K) (mW L l S K) a x| ≤ A * exp (B * ‖x‖) := by
  have ha : ∀ j, darc (l j) = 1 := fun j => by rw [(hl j).pos.dsum, (hl j).ds]
  obtain ⟨A, B, A0, B0, hA⟩ := exp_mix h hD hl S0
  have A0' : 0 ≤ A' := by have := (abs_nonneg _).trans (hab 0); simpa using this
  refine ⟨A' * exp (B' * S) * A, B' + B, by positivity, by positivity, hA.mono fun K hK x => ?_⟩
  have e : A' * exp (B' * S) * A * exp ((B' + B) * ‖x‖) = A' * exp (B' * (‖x‖ + S)) * (A * exp (B * ‖x‖)) := by
    have e1 : exp ((B' + B) * ‖x‖) = exp (B' * ‖x‖) * exp (B * ‖x‖) := by rw [← exp_add]; congr 1; ring
    have e2 : exp (B' * (‖x‖ + S)) = exp (B' * ‖x‖) * exp (B' * S) := by rw [← exp_add]; congr 1; ring
    rw [e1, e2]; ring
  rw [e]
  refine mean_bound P fun θ => ?_
  rw [abs_mul, abs_of_pos (exp_pos _)]
  refine mul_le_mul ((hab _).trans ?_) (hK (x, θ)).2 (exp_pos _).le (by positivity)
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (path_mix ha S0.le K (x, θ)).2 B0')) A0'

end RTS.MixtLimit
