import RTS.Bias.NoisyChain.TrajectoryWeights

/-!
# Noisy trajectories follow the flow in the weighted mean (paper: `thm:gauss`, `res:tempering`)

* `conv_pert`: iterates of a map that agrees with the flow up to `O(t²)` per step stay within `O(t)` of the flow.
* `avg_conv`: `E[e^{-W_k} f(z_k)] → f(z(k t))` for every continuous `f` of exponential growth, uniformly in the number of steps `k ≤ K`, in the start on
  bounded sets, in the noise level below a bound and in the score factor `1 + O(t²)`.
* `riemann`: Riemann sums of a continuous function along the flow converge, uniformly on bounded sets and in the number of terms.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal

set_option linter.unusedSectionVars false

namespace RTS.BiasExp

open Sampler FlowMap FlowSteps ShadowThm ShadowDensity BiasKernel BiasTame BiasOne BiasRun BiasPath AvgGauss BiasSource

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem conv_pert {F : E → E} (hF : LocallyLipschitz F) (R : ℝ) {S : ℝ} (S0 : 0 ≤ S) {C₀ : ℝ} (C0 : 0 ≤ C₀) : ∃ C, 0 ≤ C ∧
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ Φ : Phase E → Phase E, (∀ z, ‖(Φ z).1‖ ≤ ‖z.1‖ + t) →
      (∀ z, ‖z.1‖ ≤ R + S → dist (Φ z) (flow F t z) ≤ C₀ * t ^ 2) → ∀ z, ‖z.1‖ ≤ R → ∀ k : ℕ, k * t ≤ S →
        dist (Φ^[k] z) (flow F (k * t) z) ≤ C * t := by
  obtain ⟨Λ, hΛ⟩ := lipschitz_flow hF (R + S) 1
  refine ⟨S * C₀ * exp (Λ * S), by positivity, fun t t0 t1 Φ hd hs z hz k hk => ?_⟩
  have key : ∀ k : ℕ, k * t ≤ S → ‖(Φ^[k] z).1‖ ≤ ‖z.1‖ + k * t ∧ dist (Φ^[k] z) (flow F (k * t) z) ≤ k * (C₀ * t ^ 2) * exp (Λ * (k * t)) := by
    intro k
    induction k with
    | zero => intro _; simp [flow_zero hF]
    | succ k ih =>
      intro hk'
      push_cast at hk' ⊢
      have kS : (k : ℝ) * t ≤ S := by linarith
      obtain ⟨i1, i2⟩ := ih kS
      have b2 : ‖(flow F (k * t) z).1‖ ≤ R + S := by
        have := norm_flow_le hF (k * t) z
        rw [abs_of_nonneg (by positivity)] at this
        linarith
      rw [Function.iterate_succ_apply', show ((k : ℝ) + 1) * t = k * t + t by ring, flow_add hF]
      have t1' := hs _ (i1.trans (by linarith))
      have t2 := hΛ t (by rwa [abs_of_nonneg t0]) _ _ (i1.trans (by linarith)) b2
      rw [abs_of_nonneg t0] at t2
      refine ⟨(hd _).trans (by linarith), (dist_triangle _ (flow F t (Φ^[k] z)) _).trans ?_⟩
      have t3 : exp (Λ * t) * dist (Φ^[k] z) (flow F (k * t) z) ≤ k * (C₀ * t ^ 2) * exp (Λ * (k * t + t)) := by
        refine (mul_le_mul_of_nonneg_left i2 (exp_pos _).le).trans (le_of_eq ?_)
        rw [mul_add, exp_add]; ring
      have t4 : C₀ * t ^ 2 ≤ C₀ * t ^ 2 * exp (Λ * (k * t + t)) := le_mul_of_one_le_right (by positivity) (one_le_exp (by positivity))
      have t5 : (k + 1) * (C₀ * t ^ 2) * exp (Λ * (k * t + t)) = k * (C₀ * t ^ 2) * exp (Λ * (k * t + t)) + C₀ * t ^ 2 * exp (Λ * (k * t + t)) := by ring
      rw [t5]; linarith
  refine (key k hk).2.trans ?_
  calc (k : ℝ) * (C₀ * t ^ 2) * exp (Λ * (k * t)) = (k * t) * C₀ * exp (Λ * (k * t)) * t := by ring
    _ ≤ S * C₀ * exp (Λ * S) * t := by gcongr

theorem kick_close (w w' : E) (u : Dir E) : ‖(KK w u : E) - KK w' u‖ ≤ exp (2 * ‖w‖) * ‖w - w'‖ := by
  have h := KK_dev w w' u u
  rw [sub_self, sub_zero, norm_zero, mul_zero, zero_add] at h
  exact h

theorem dist_phase (p q : Phase E) : dist p q ≤ ‖p.1 - q.1‖ + ‖(p.2 : E) - q.2‖ := by
  rw [Prod.dist_eq, dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
  exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))

theorem dist_sq_le (p q : Phase E) : dist p q ^ 2 ≤ N2 p q := by
  rw [Prod.dist_eq, dist_eq_norm, Subtype.dist_eq, dist_eq_norm, N2]
  rcases max_choice ‖p.1 - q.1‖ ‖(p.2 : E) - q.2‖ with h | h <;> rw [h]
  · exact le_add_of_nonneg_right (sq_nonneg _)
  · exact le_add_of_nonneg_left (sq_nonneg _)

theorem N2_le_dist (p q : Phase E) : N2 p q ≤ 2 * dist p q ^ 2 := by
  have h1 : ‖p.1 - q.1‖ ≤ dist p q := by rw [← dist_eq_norm, Prod.dist_eq]; exact le_max_left _ _
  have h2 : ‖(p.2 : E) - q.2‖ ≤ dist p q := by rw [← dist_eq_norm, ← Subtype.dist_eq, Prod.dist_eq]; exact le_max_right _ _
  have h3 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h4 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  rw [N2]; linarith

theorem N2_tri (p q r : Phase E) : N2 p q ≤ 2 * N2 p r + 2 * N2 r q := by
  have key : ∀ x y v : E, ‖x - y‖ ^ 2 ≤ 2 * ‖x - v‖ ^ 2 + 2 * ‖v - y‖ ^ 2 := fun x y v => by
    have h := norm_add_le (x - v) (v - y)
    rw [sub_add_sub_cancel] at h
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    nlinarith [sq_nonneg (‖x - v‖ - ‖v - y‖)]
  have h1 := key p.1 q.1 r.1
  have h2 := key p.2 q.2 r.2
  simp only [N2]; linarith

variable [MeasurableSpace E] [BorelSpace E]

local notation "nn" => (cod E : ℝ)

variable {L : E → ℝ} {sg : E → ℝ} {a t : ℝ} {m b M Γ γ sb Ls : ℝ}

/-- A step without noise and with the score factor `a = 1 + O(t²)` agrees with the flow up to `O(t²)`. -/
theorem step_pert (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (R : ℝ) {X : ℝ} (X0 : 0 ≤ X) : ∃ C, 0 ≤ C ∧ ∀ (sg : E → ℝ) (a t : ℝ),
    0 ≤ t → t ≤ 1 → |a - 1| ≤ X * t ^ 2 → ∀ z : Phase E, ‖z.1‖ ≤ R → dist (sp L sg a t 0 z) (fl L t z) ≤ C * t ^ 2 := by
  obtain ⟨C, C0, hC⟩ := one_step (fld_lip h) (l := DKD 1) DKD_sums.1 DKD_sums.2 R
  obtain ⟨c0, cp, c1, cc⟩ := cod_facts (E := E) hD
  have M0 := h.M0
  have s0 := norm_nonneg (scr L 0)
  obtain ⟨B, hB⟩ : ∃ B, B = ‖scr L 0‖ + M * (|R| + 1) := ⟨_, rfl⟩
  have B0 : 0 ≤ B := by rw [hB]; positivity
  refine ⟨2 * (exp (2 * B) * (X * B)) + C, by positivity, fun sg a t t0 t1 ha z hz => ?_⟩
  obtain ⟨x, u⟩ := z
  obtain ⟨y, hy⟩ : ∃ y : E, y = x + (t / 2) • (u : E) := ⟨_, rfl⟩
  have k := hC t t0 t1 (x, u) hz
  rw [← DKD_scale] at k
  have sy : ‖scr L y‖ ≤ B := by
    refine (h.growth y).trans ?_
    have : ‖y‖ ≤ |R| + 1 := by
      rw [hy]; refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_dir, mul_one, Real.norm_of_nonneg (by linarith)]
      have : ‖x‖ ≤ R := hz
      linarith [le_abs_self R]
    rw [hB]; gcongr
  obtain ⟨w, hw⟩ : ∃ w : E, w = t • fld (scr L) y := ⟨_, rfl⟩
  obtain ⟨w', hw'⟩ : ∃ w' : E, w' = t • ((a * nn⁻¹) • scr L y) := ⟨_, rfl⟩
  have e1 : sp L sg a t 0 (x, u) = (y + (t / 2) • (KK w' u : E), KK w' u) := by
    simp only [sp, st, DKD, List.map, run, act, gn, smul_zero, add_zero, ← hy, ← hw']
  have e2 : st (fld (scr L)) (DKD t) (x, u) = (y + (t / 2) • (KK w u : E), KK w u) := by
    simp only [st, DKD, List.map, run, act, ← hy, ← hw]
  have nw : ‖w‖ ≤ B := by
    rw [hw, fld, norm_smul, norm_smul, Real.norm_of_nonneg t0, Real.norm_of_nonneg cp.le]
    calc t * (nn⁻¹ * ‖scr L y‖) ≤ 1 * (1 * B) := by gcongr
      _ = B := by ring
  have dw : ‖w - w'‖ ≤ X * B * t ^ 2 := by
    have e : w - w' = (t * nn⁻¹ * -(a - 1)) • scr L y := by rw [hw, hw', fld]; module
    rw [e, norm_smul, norm_mul, norm_mul, norm_neg, Real.norm_of_nonneg t0, Real.norm_of_nonneg cp.le, Real.norm_eq_abs]
    calc t * nn⁻¹ * |a - 1| * ‖scr L y‖ ≤ 1 * 1 * (X * t ^ 2) * B := by gcongr
      _ = _ := by ring
  have dk : ‖(KK w u : E) - KK w' u‖ ≤ exp (2 * B) * (X * B * t ^ 2) := (kick_close w w' u).trans (by gcongr)
  have d1 : dist (sp L sg a t 0 (x, u)) (st (fld (scr L)) (DKD t) (x, u)) ≤ 2 * (exp (2 * B) * (X * B)) * t ^ 2 := by
    rw [e1, e2, dist_comm]
    refine (dist_phase _ _).trans ?_
    have e3 : y + (t / 2) • (KK w u : E) - (y + (t / 2) • (KK w' u : E)) = (t / 2) • ((KK w u : E) - KK w' u) := by module
    simp only [e3]
    rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    have : t / 2 * ‖(KK w u : E) - KK w' u‖ ≤ 1 * (exp (2 * B) * (X * B * t ^ 2)) := mul_le_mul (by linarith) dk (norm_nonneg _) zero_le_one
    linarith
  refine (dist_triangle _ _ _).trans ((add_le_add d1 k).trans (le_of_eq ?_))
  ring

/-- From a bound of a lower integral to a bound of the integral. -/
theorem of_lint {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {g : Ω → ℝ} (mg : Measurable g) (g0 : ∀ ω, 0 ≤ g ω) {c : ℝ} (c0 : 0 ≤ c)
    (h : ∫⁻ ω, ENNReal.ofReal (g ω) ∂P ≤ ENNReal.ofReal c) : Integrable g P ∧ ∫ ω, g ω ∂P ≤ c := by
  have hi : Integrable g P := by
    refine ⟨mg.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall g0)]
    exact h.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall g0)] at h
  exact (ENNReal.ofReal_le_ofReal_iff c0).mp h

/-- The mean square distance of a noisy trajectory from the flow. -/
theorem near_flow (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {S X R : ℝ} (S0 : 0 < S) (X0 : 0 ≤ X) (R0 : 0 ≤ R) (sb0 : 0 ≤ sb)
    (Ls0 : 0 ≤ Ls) : ∃ C, 0 ≤ C ∧ ∀ K : ℕ, 0 < K → S ≤ K → ∀ sg a, Par (E := E) sg a (S / K) sb Ls → |a - 1| ≤ X * (S / K) ^ 2 → ∀ k ≤ K,
      ∀ z : Phase E, ‖z.1‖ ≤ R → Integrable (fun ω => N2 (rn L sg a (S / K) k ω z) (fl L (k * (S / K)) z)) (noise E k) ∧
        ∫ ω, N2 (rn L sg a (S / K) k ω z) (fl L (k * (S / K)) z) ∂noise E k ≤ C * (S / K) := by
  obtain ⟨C₁, C10, h1⟩ := near_end h hD (DKD 1) (R := R) (S := S) (sb := sb) (Ls := Ls) R0 S0.le sb0 Ls0
  obtain ⟨C₂, C20, h2⟩ := step_pert h hD (R + S) X0
  obtain ⟨C₃, C30, h3⟩ := conv_pert (fld_lip h) R S0.le C20
  refine ⟨2 * C₁ + 4 * C₃ ^ 2, by positivity, fun K K0 KS sg a p ha k hk z hz => ?_⟩
  have K0' : (0 : ℝ) < K := by exact_mod_cast K0
  obtain ⟨t, ht⟩ : ∃ t, t = S / K := ⟨_, rfl⟩
  have h1' := h1 K K0 KS sg p.lev a (by linarith [(abs_le.mp p.a1).1]) (by linarith [(abs_le.mp p.a1).2]) z hz k hk
  rw [← DKD_scale] at h1'
  have kS : (k : ℝ) * t ≤ S := by
    rw [ht]
    calc (k : ℝ) * (S / K) ≤ K * (S / K) := by gcongr
      _ = S := by field_simp
  rw [← ht] at h1' p ha ⊢
  have t0 := p.t0
  have t1 := p.t1
  obtain ⟨r, hr⟩ : ∃ r : Phase E, r = run (gn (scr L) sg a) (moves (DKD t) fun _ : Fin k => 0) z := ⟨_, rfl⟩
  rw [← hr] at h1'
  have er : r = (sp L sg a t 0)^[k] z := by rw [hr, run_rep]; rfl
  have d := h3 t t0 t1 (sp L sg a t 0) (fun z => disp_step t0 0 z) (fun z hz => h2 sg a t t0 t1 ha z hz) z hz k kS
  rw [← er] at d
  have mr : Measurable fun ω : Fin k → E => rn L sg a t k ω z :=
    (meas_run2 h.smooth.continuous.measurable h.contScr.continuous.measurable p.lev.meas k).1.comp measurable_prodMk_left
  obtain ⟨i1, i2⟩ := of_lint (P := noise E k) (g := fun ω => N2 (rn L sg a t k ω z) r) (meas_N2 mr measurable_const) (fun ω => N2_nonneg _ _) (by positivity) h1'
  have pt : ∀ ω : Fin k → E, N2 (rn L sg a t k ω z) (fl L (k * t) z) ≤ 2 * N2 (rn L sg a t k ω z) r + 4 * C₃ ^ 2 * t := fun ω => by
    refine (N2_tri _ _ r).trans (add_le_add le_rfl ?_)
    have h5 := N2_le_dist r (fl L (k * t) z)
    have h6 := pow_le_pow_left₀ dist_nonneg d 2
    have h7 : (C₃ * t) ^ 2 ≤ C₃ ^ 2 * t := by
      rw [mul_pow]; refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      nlinarith
    have h8 : dist r (fl L (k * t) z) ^ 2 ≤ (C₃ * t) ^ 2 := h6
    linarith
  have i3 : Integrable (fun ω : Fin k → E => 2 * N2 (rn L sg a t k ω z) r + 4 * C₃ ^ 2 * t) (noise E k) := (i1.const_mul 2).add (integrable_const _)
  have i4 : Integrable (fun ω => N2 (rn L sg a t k ω z) (fl L (k * t) z)) (noise E k) :=
    i3.mono' (meas_N2 mr measurable_const).aestronglyMeasurable (.of_forall fun ω => by rw [Real.norm_of_nonneg (N2_nonneg _ _)]; exact pt ω)
  refine ⟨i4, (integral_mono i4 i3 pt).trans ?_⟩
  have e4 : ∫ ω, (2 * N2 (rn L sg a t k ω z) r + 4 * C₃ ^ 2 * t) ∂noise E k = 2 * ∫ ω, N2 (rn L sg a t k ω z) r ∂noise E k + 4 * C₃ ^ 2 * t := by
    rw [integral_add (i1.const_mul 2) (integrable_const _), integral_const_mul, integral_const, probReal_univ, one_smul]
  rw [e4]; linarith

theorem amgm {η x y : ℝ} (η0 : 0 < η) : x * y ≤ η / 2 * x ^ 2 + y ^ 2 / (2 * η) := by
  have h : 0 ≤ (η * x - y) ^ 2 / (2 * η) := by positivity
  have e : (η * x - y) ^ 2 / (2 * η) = η / 2 * x ^ 2 + y ^ 2 / (2 * η) - x * y := by field_simp; ring
  linarith

/-- **Averages along noisy trajectories converge to values along the flow.** -/
theorem avg_conv (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {S X R : ℝ} (S0 : 0 < S) (X0 : 0 ≤ X) (R0 : 0 ≤ R) (sb0 : 0 ≤ sb)
    (Ls0 : 0 ≤ Ls) {f : Phase E → ℝ} (cf : Continuous f) (gf : Gr f) {ε : ℝ} (ε0 : 0 < ε) : ∃ K₀ : ℕ, 1 ≤ K₀ ∧ S ≤ K₀ ∧ ∀ K ≥ K₀, ∀ sg a,
      Par (E := E) sg a (S / K) sb Ls → |a - 1| ≤ X * (S / K) ^ 2 → ∀ k ≤ K, ∀ z : Phase E, ‖z.1‖ ≤ R →
        |EW L sg a (S / K) k f z - f (fl L (k * (S / K)) z)| ≤ ε := by
  obtain ⟨C, C0, hN⟩ := near_flow h hD S0 X0 R0 sb0 Ls0
  obtain ⟨A₂, B₂, A20, B20, hM⟩ := mom h hD sb0 Ls S0.le (p := 2) zero_le_two
  obtain ⟨A, B', A0, B0', hW⟩ := weight_bound h hD sb0 Ls S0.le X0
  obtain ⟨B, B0, hB⟩ := phase_bdd cf (R + S)
  have cU : IsCompact (Metric.closedBall (0 : E) (R + S) ×ˢ (univ : Set (Dir E))) := (isCompact_closedBall _ _).prod isCompact_univ
  have uc := cU.uniformContinuousOn_of_continuous cf.continuousOn
  obtain ⟨M₂, hM₂⟩ : ∃ M₂, M₂ = A₂ * exp (B₂ * R) := ⟨_, rfl⟩
  have M20 : 0 ≤ M₂ := by rw [hM₂]; positivity
  obtain ⟨η, hη⟩ : ∃ η, η = ε / (2 * (M₂ + 1)) := ⟨_, rfl⟩
  have η0 : 0 < η := by rw [hη]; positivity
  have ηM : η / 2 * M₂ ≤ ε / 4 := by
    rw [hη]
    have : ε / (2 * (M₂ + 1)) / 2 * M₂ = ε / 4 * (M₂ / (M₂ + 1)) := by field_simp; ring
    rw [this]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
  obtain ⟨ε₁, hε₁⟩ : ∃ ε₁, ε₁ = √(ε * η / 2) := ⟨_, rfl⟩
  have ε10 : 0 < ε₁ := by rw [hε₁]; exact Real.sqrt_pos.mpr (by positivity)
  have ε1sq : ε₁ ^ 2 = ε * η / 2 := by rw [hε₁]; exact Real.sq_sqrt (by positivity)
  obtain ⟨δ, δ0, hδ⟩ := Metric.uniformContinuousOn_iff.mp uc ε₁ ε10
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = 4 * B ^ 2 / δ ^ 2 := ⟨_, rfl⟩
  have c10 : 0 ≤ c₁ := by rw [hc₁]; positivity
  obtain ⟨A₃, hA₃⟩ : ∃ A₃, A₃ = B * (A * exp (B' * R)) := ⟨_, rfl⟩
  have A30 : 0 ≤ A₃ := by rw [hA₃]; positivity
  -- the choice of the number of steps
  obtain ⟨K₁, hK₁⟩ := exists_nat_ge (max S (S * (c₁ * C / (2 * η) + A₃) / (ε / 4)))
  refine ⟨K₁ + 1, by omega, by push_cast; linarith [(le_max_left _ _).trans hK₁], fun K hK sg a p ha k hk z hz => ?_⟩
  have K0 : 0 < K := by omega
  have K0' : (0 : ℝ) < K := by exact_mod_cast K0
  have KK1 : (K₁ : ℝ) ≤ K := by exact_mod_cast (by omega : K₁ ≤ K)
  have KS : S ≤ K := ((le_max_left _ _).trans hK₁).trans KK1
  have small : S / K * (c₁ * C / (2 * η) + A₃) ≤ ε / 4 := by
    have h1 := ((le_max_right _ _).trans hK₁).trans KK1
    rw [div_le_iff₀ (by positivity)] at h1
    rw [div_mul_eq_mul_div, div_le_iff₀ K0']; linarith
  have kS : (k : ℝ) * (S / K) ≤ S := by
    calc (k : ℝ) * (S / K) ≤ K * (S / K) := by gcongr
      _ = S := by field_simp
  obtain ⟨i1, i2⟩ := hN K K0 KS sg a p ha k hk z hz
  obtain ⟨t, ht⟩ : ∃ t, t = S / K := ⟨_, rfl⟩
  rw [← ht] at i1 i2 p ha small kS ⊢
  have t0 := p.t0
  have t1 := p.t1
  obtain ⟨j1, j2⟩ := hM sg a t p k kS z
  have w2 := (hW sg a t p ha k kS z).2
  obtain ⟨q, hq⟩ : ∃ q : Phase E, q = fl L (k * t) z := ⟨_, rfl⟩
  rw [← hq] at i1 i2 ⊢
  have qR : ‖q.1‖ ≤ R + S := by
    have := norm_flow_le (fld_lip h) (k * t) z
    rw [abs_of_nonneg (by positivity)] at this
    rw [hq]; exact this.trans (by linarith)
  have I1 := EW_int h hD p sb0 k gf z
  have I2 := EW_int h hD p sb0 k gr_one z
  have e : EW L sg a t k f z - f q = (∫ ω, exp (-we L sg a t k ω z) * (f (rn L sg a t k ω z) - f q) ∂noise E k) +
      f q * (EW L sg a t k (fun _ => 1) z - 1) := by
    have e1 : ∫ ω, exp (-we L sg a t k ω z) * (f (rn L sg a t k ω z) - f q) ∂noise E k = EW L sg a t k f z - f q * EW L sg a t k (fun _ => 1) z := by
      rw [EW, EW, ← integral_const_mul, ← integral_sub I1 (I2.const_mul _)]
      exact integral_congr_ae (.of_forall fun ω => by simp only []; ring)
    rw [e1]; ring
  rw [e]
  have pt : ∀ ω : Fin k → E, ‖exp (-we L sg a t k ω z) * (f (rn L sg a t k ω z) - f q)‖ ≤
      η / 2 * exp (2 * |we L sg a t k ω z|) + (ε₁ ^ 2 / (2 * η) + c₁ / (2 * η) * N2 (rn L sg a t k ω z) q) := fun ω => by
    obtain ⟨y, hy⟩ : ∃ y : Phase E, y = rn L sg a t k ω z := ⟨_, rfl⟩
    have yR : ‖y.1‖ ≤ R + S := by rw [hy]; exact (disp_run t0 k ω z).trans (by linarith)
    rw [← hy, norm_mul, Real.norm_of_nonneg (exp_pos _).le, Real.norm_eq_abs]
    refine (amgm η0).trans (add_le_add ?_ ?_)
    · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← exp_nat_mul]
      refine exp_le_exp.mpr ?_
      push_cast; linarith [neg_le_abs (we L sg a t k ω z)]
    · have n0 := N2_nonneg y q
      have h1 : |f y - f q| ^ 2 ≤ ε₁ ^ 2 + c₁ * N2 y q := by
        rcases lt_or_ge (dist y q) δ with hd | hd
        · have := hδ y ⟨by rwa [Metric.mem_closedBall, dist_zero_right], mem_univ _⟩ q ⟨by rwa [Metric.mem_closedBall, dist_zero_right], mem_univ _⟩ hd
          rw [Real.dist_eq] at this
          have h2 := pow_le_pow_left₀ (abs_nonneg _) this.le 2
          have : 0 ≤ c₁ * N2 y q := by positivity
          linarith
        · have h2 : |f y - f q| ≤ 2 * B := by
            refine (abs_sub _ _).trans ?_
            linarith [hB y yR, hB q qR]
          have h3 := pow_le_pow_left₀ (abs_nonneg _) h2 2
          have h4 := (pow_le_pow_left₀ δ0.le hd 2).trans (dist_sq_le y q)
          have h5 : (2 * B) ^ 2 ≤ c₁ * N2 y q := by
            rw [hc₁, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
            calc (2 * B) ^ 2 * δ ^ 2 = 4 * B ^ 2 * δ ^ 2 := by ring
              _ ≤ _ := by gcongr
          linarith [sq_nonneg ε₁]
      calc |f y - f q| ^ 2 / (2 * η) ≤ (ε₁ ^ 2 + c₁ * N2 y q) / (2 * η) := by gcongr
        _ = _ := by ring
  have i6 : Integrable (fun ω : Fin k → E => ε₁ ^ 2 / (2 * η) + c₁ / (2 * η) * N2 (rn L sg a t k ω z) q) (noise E k) :=
    (integrable_const _).add (i1.const_mul (c₁ / (2 * η)))
  have i5 : Integrable (fun ω : Fin k → E => η / 2 * exp (2 * |we L sg a t k ω z|) + (ε₁ ^ 2 / (2 * η) + c₁ / (2 * η) * N2 (rn L sg a t k ω z) q))
      (noise E k) := (j1.const_mul (η / 2)).add i6
  have b1 := norm_integral_le_of_norm_le i5 (.of_forall pt)
  have e5 : ∫ ω, (η / 2 * exp (2 * |we L sg a t k ω z|) + (ε₁ ^ 2 / (2 * η) + c₁ / (2 * η) * N2 (rn L sg a t k ω z) q)) ∂noise E k =
      η / 2 * ∫ ω, exp (2 * |we L sg a t k ω z|) ∂noise E k + (ε₁ ^ 2 / (2 * η) + c₁ / (2 * η) * ∫ ω, N2 (rn L sg a t k ω z) q ∂noise E k) := by
    rw [integral_add (j1.const_mul (η / 2)) i6, integral_add (integrable_const _) (i1.const_mul _),
      integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]
  rw [e5, Real.norm_eq_abs] at b1
  have hz2 : A₂ * exp (B₂ * ‖z.1‖) ≤ M₂ := by rw [hM₂]; gcongr
  have b2 : η / 2 * ∫ ω, exp (2 * |we L sg a t k ω z|) ∂noise E k ≤ ε / 4 := (mul_le_mul_of_nonneg_left (j2.trans hz2) (by positivity)).trans ηM
  have b3 : ε₁ ^ 2 / (2 * η) = ε / 4 := by rw [ε1sq]; field_simp; ring
  have b4 : c₁ / (2 * η) * ∫ ω, N2 (rn L sg a t k ω z) q ∂noise E k ≤ t * (c₁ * C / (2 * η)) := by
    calc _ ≤ c₁ / (2 * η) * (C * t) := mul_le_mul_of_nonneg_left i2 (by positivity)
      _ = _ := by ring
  have b5 : |f q * (EW L sg a t k (fun _ => 1) z - 1)| ≤ t * A₃ := by
    rw [abs_mul]
    have h1 : t ^ 2 * (A * exp (B' * ‖z.1‖)) ≤ t * (A * exp (B' * R)) := by
      have : t ^ 2 ≤ t := by nlinarith
      gcongr
    calc _ ≤ B * (t * (A * exp (B' * R))) := mul_le_mul (hB q qR) (w2.trans h1) (abs_nonneg _) B0
      _ = _ := by rw [hA₃]; ring
  refine (abs_add_le _ _).trans ?_
  have b6 : t * (c₁ * C / (2 * η)) + t * A₃ ≤ ε / 4 := by rw [← mul_add]; exact small
  linarith

/-- **Riemann sums along the flow**, uniformly on bounded sets and in the number `k ≤ K` of steps. -/
theorem riemann (h : Tame L m b M Γ γ) {S : ℝ} (S0 : 0 < S) (R : ℝ) {f : Phase E → ℝ} (cf : Continuous f) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∀ K ≥ K₀, ∀ n ≤ K, ∀ z : Phase E, ‖z.1‖ ≤ R →
      |S / K * ∑ k ∈ Finset.range n, f (fl L (k * (S / K)) z) - ∫ r in (0 : ℝ)..(n * (S / K)), f (fl L r z)| ≤ ε := by
  have cG : Continuous fun p : ℝ × Phase E => f (fl L p.1 p.2) := cf.comp (continuous_flow (fld_lip h))
  have cU : IsCompact ((Icc 0 S) ×ˢ (Metric.closedBall (0 : E) R ×ˢ (univ : Set (Dir E)))) := isCompact_Icc.prod ((isCompact_closedBall _ _).prod isCompact_univ)
  have uc := cU.uniformContinuousOn_of_continuous cG.continuousOn
  obtain ⟨δ, δ0, hδ⟩ := Metric.uniformContinuousOn_iff.mp uc (ε / S) (by positivity)
  obtain ⟨K₁, hK₁⟩ := exists_nat_gt (S / δ)
  refine ⟨K₁ + 1, by omega, fun K hK n hn z hz => ?_⟩
  have K0' : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have KK1 : (K₁ : ℝ) ≤ K := by exact_mod_cast (by omega : K₁ ≤ K)
  have nK : (n : ℝ) ≤ K := by exact_mod_cast hn
  obtain ⟨t, ht⟩ : ∃ t, t = S / K := ⟨_, rfl⟩
  have t0 : 0 < t := by rw [ht]; positivity
  have tδ : t < δ := by
    rw [ht, div_lt_iff₀ K0']
    have := (div_lt_iff₀ δ0).mp (hK₁.trans_le KK1)
    linarith
  have Kt : (K : ℝ) * t = S := by rw [ht]; field_simp
  rw [← ht]
  have cg : Continuous fun r : ℝ => f (fl L r z) := cG.comp (by fun_prop : Continuous fun r : ℝ => (r, z))
  have ii : ∀ a b : ℝ, IntervalIntegrable (fun r : ℝ => f (fl L r z)) volume a b := fun a b => cg.intervalIntegrable a b
  have adj := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := fun r : ℝ => f (fl L r z)) (a := fun k : ℕ => (k : ℝ) * t) (n := n)
    fun k _ => ii _ _
  simp only [Nat.cast_zero, zero_mul] at adj
  rw [← adj, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have one : ∀ k ∈ Finset.range n, |t * f (fl L (k * t) z) - ∫ r in ((k : ℝ) * t)..(((k + 1 : ℕ) : ℝ) * t), f (fl L r z)| ≤ ε / S * t := fun k hk => by
    have kK : ((k + 1 : ℕ) : ℝ) * t ≤ S := by
      rw [← Kt]; refine mul_le_mul_of_nonneg_right ?_ t0.le
      exact_mod_cast (Finset.mem_range.mp hk).trans_le hn
    push_cast at kK ⊢
    have k0 : (0 : ℝ) ≤ k * t := by positivity
    have e : t * f (fl L (k * t) z) = ∫ _ in ((k : ℝ) * t)..(((k : ℝ) + 1) * t), f (fl L (k * t) z) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [e, ← intervalIntegral.integral_sub intervalIntegrable_const (ii _ _), ← Real.norm_eq_abs]
    have b := intervalIntegral.norm_integral_le_of_norm_le_const (a := (k : ℝ) * t) (b := ((k : ℝ) + 1) * t) (C := ε / S)
      (f := fun r => f (fl L (k * t) z) - f (fl L r z)) fun r hr => by
        rw [uIoc_of_le (by linarith)] at hr
        have := hδ (k * t, z) ⟨⟨k0, by linarith⟩, by rwa [Metric.mem_closedBall, dist_zero_right], mem_univ _⟩ (r, z)
          ⟨⟨by linarith [hr.1], by linarith [hr.2]⟩, by rwa [Metric.mem_closedBall, dist_zero_right], mem_univ _⟩ (by
            rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [hr.1])]
            linarith [hr.2])
        rw [Real.dist_eq] at this
        rw [Real.norm_eq_abs]; exact this.le
    refine b.trans (le_of_eq ?_)
    rw [show ((k : ℝ) + 1) * t - k * t = t by ring, abs_of_pos t0]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum one).trans ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc (n : ℝ) * (ε / S * t) ≤ K * (ε / S * t) := by gcongr
    _ = ε / S * (K * t) := by ring
    _ = ε := by rw [Kt]; field_simp

end RTS.BiasExp
