import RTS.Bias.RandomLength.MixedSchemeTrajectories

/-!
# The energy error of steps with different schemes to first order (paper: `prop:random-scheme`)

The energy error of one step of the scheme `l j` from `z` is `h³ Fc (l j) z + O(h⁴)` on bounded sets (`one_third`). The
trajectories follow the flow for every word, so that the energy error of a trajectory with the schemes `ω` is `h² ∑ h Fc (l
(ω k)) (z_{kh}) + o(h²)`, uniformly in `ω` (`en_riemann`). If all steps use the scheme `l j`, the sum converges to
`-(φ_j(z_S) - φ_j(z_0))` by `thm:shadow` (`sum_tendsto`). The mean of a function `f` of one of the independent choices is
`∑ p_j f(j)` (`coin_mean`).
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

end RTS.MixtLimit
