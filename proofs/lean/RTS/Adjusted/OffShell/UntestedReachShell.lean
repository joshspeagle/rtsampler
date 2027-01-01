import RTS.Adjusted.OffShell.OffShellLimitPath
import RTS.HighDim.ExactGradients.ReducedFlowNoReturn
import RTS.HighDim.ExactGradients.LimitMapFollowsFlow

/-!
# Trajectories without the test bring the chain to the shell (paper: `prop:off-shell`(vi))

`TT θ R` is the squared radius after one trajectory of the flow from `(R, 0)`.

* `conv`: for `0 < θ ≤ π/√2` the iterates of `TT θ` tend to `1` from every `R ≥ 0`.
* `free`: one trajectory with a full refresh and without the test, seen in the position.
* `warm`: for `0 < θ ≤ π/√2` and every start at `|x| ≈ r √D`, among them the mode, the chain without the test is at
  `|x| ≈ √D` after `n ≥ n₀` trajectories with probability close to one, in high dimension.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.ShelWarm

open Sampler FlowSteps ShadowThm ShadowDensity ShadowGauss MixtWord MixtLimit ShelPlane ShelLim ShelFlow ShelSign ShelRand ShelList ShelChain ShelNext ShelPath
open GaussianStart (L0)

/-! ### The map of the squared radius -/

/-- The squared radius after the time `θ` from `(R, 0)`. -/
noncomputable def TT (θ R : ℝ) : ℝ := (RadiusFlow.Phi θ R).1

theorem Rt_TT (r θ : ℝ) : Rt r θ = TT θ (r ^ 2) := rfl

theorem TT_nonneg {θ R : ℝ} (h : 0 ≤ R) : 0 ≤ TT θ R := (sq_nonneg _).trans (RadiusFlow.Phi_mem h θ).1

theorem iter_nonneg {θ R : ℝ} (h : 0 ≤ R) (n : ℕ) : 0 ≤ (TT θ)^[n] R := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply']; exact TT_nonneg ih

/-- `R e^{-R}` does not decrease. -/
theorem W_step {θ R : ℝ} (h : 0 ≤ R) (θ0 : 0 < θ) (hθ : θ * √2 ≤ π) : RadiusFlow.W R ≤ RadiusFlow.W (TT θ R) := by
  rcases eq_or_ne R 1 with rfl | h1
  · have : TT θ 1 = 1 := by unfold TT; rw [RadiusMap.Phi_one]
    rw [this]
  · exact (RadiusFlow.drop h h1 θ0 hθ).le

theorem W_lt {R : ℝ} (h1 : R ≠ 1) : RadiusFlow.W R < RadiusFlow.W 1 := by
  unfold RadiusFlow.W
  have h := add_one_lt_exp (sub_ne_zero.mpr h1)
  have e : exp (-1) = exp (R - 1) * exp (-R) := by rw [← exp_add]; congr 1; ring
  rw [one_mul, e]
  exact mul_lt_mul_of_pos_right (by linarith) (exp_pos _)

/-- `R e^{-R} ≤ 2/R`. -/
theorem W_tail {R : ℝ} (h : 0 < R) : RadiusFlow.W R ≤ 2 / R := by
  unfold RadiusFlow.W
  have q := quadratic_le_exp_of_nonneg h.le
  rw [exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (exp_pos _) h]
  nlinarith

/-- **The iterates tend to the shell.** -/
theorem conv {θ R : ℝ} (hR : 0 ≤ R) (θ0 : 0 < θ) (hθ : θ * √2 ≤ π) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, |(TT θ)^[n] R - 1| ≤ ε := by
  obtain ⟨S, hS⟩ : ∃ S : ℕ → ℝ, S = fun n => (TT θ)^[n] R := ⟨_, rfl⟩
  have S0 : ∀ n, 0 ≤ S n := fun n => by rw [hS]; exact iter_nonneg hR n
  have Ss : ∀ n, S (n + 1) = TT θ (S n) := fun n => by rw [hS]; exact Function.iterate_succ_apply' _ _ _
  have mono : Monotone fun n => RadiusFlow.W (S n) := monotone_nat_of_le_succ fun n => by
    simp only [Ss]; exact W_step (S0 n) θ0 hθ
  -- the first iterate is not at the origin
  have w0 : 0 < RadiusFlow.W (S 1) := by
    rw [Ss]
    rcases eq_or_ne (S 0) 1 with h | h
    · refine lt_of_lt_of_le ?_ (W_step (S0 0) θ0 hθ)
      rw [h]; unfold RadiusFlow.W; positivity
    · exact lt_of_le_of_lt (RadiusFlow.W_nonneg (S0 0)) (RadiusFlow.drop (S0 0) h θ0 hθ)
  obtain ⟨B, hB⟩ : ∃ B, B = 2 / RadiusFlow.W (S 1) := ⟨_, rfl⟩
  have bd : ∀ n, 1 ≤ n → S n ≤ B := by
    intro n hn
    rcases (S0 n).eq_or_lt with h | h
    · rw [← h, hB]; positivity
    · have a : RadiusFlow.W (S 1) ≤ 2 / S n := (mono hn).trans (W_tail h)
      rw [hB, le_div_iff₀ w0]
      rw [le_div_iff₀ h] at a
      linarith
  -- near the maximum of `W` the argument is near `1`
  obtain ⟨η, η0, hη⟩ : ∃ η, 0 < η ∧ ∀ x, 0 ≤ x → x ≤ B → RadiusFlow.W 1 - η < RadiusFlow.W x → |x - 1| < ε := by
    have hc : IsCompact (Icc 0 B ∩ {x : ℝ | ε ≤ |x - 1|}) :=
      isCompact_Icc.inter_right (isClosed_le continuous_const (by fun_prop))
    rcases (Icc 0 B ∩ {x : ℝ | ε ≤ |x - 1|}).eq_empty_or_nonempty with he | hne
    · refine ⟨1, one_pos, fun x h0 h1 _ => ?_⟩
      by_contra hx
      rw [not_lt] at hx
      have : x ∈ Icc 0 B ∩ {x : ℝ | ε ≤ |x - 1|} := ⟨⟨h0, h1⟩, hx⟩
      rw [he] at this
      exact this
    · obtain ⟨y, hy, hm⟩ := hc.exists_isMaxOn hne RadiusFlow.W_continuous.continuousOn
      have y1 : y ≠ 1 := fun h => by
        have := hy.2
        rw [mem_setOf_eq, h, sub_self, abs_zero] at this
        linarith
      refine ⟨RadiusFlow.W 1 - RadiusFlow.W y, sub_pos.mpr (W_lt y1), fun x h0 h1 hx => ?_⟩
      by_contra hx'
      rw [not_lt] at hx'
      have : RadiusFlow.W x ≤ RadiusFlow.W y := hm ⟨⟨h0, h1⟩, hx'⟩
      linarith
  obtain ⟨ρ, ρ0, hρ⟩ := Metric.continuousAt_iff.mp (RadiusFlow.W_continuous.continuousAt (x := 1)) η η0
  obtain ⟨δ, δ0, hδ⟩ := RadiusFlow.uniform_drop (ϑ₀ := θ) (ϑ₁ := θ) (r := ρ) B θ0 hθ ρ0
  -- one iterate is close to `1`
  obtain ⟨n₁, h1, h2⟩ : ∃ n₁, 1 ≤ n₁ ∧ |S n₁ - 1| < ρ := by
    by_contra hc
    push Not at hc
    have up : ∀ n : ℕ, n * δ ≤ RadiusFlow.W (S (1 + n)) := by
      intro n
      induction n with
      | zero => simpa using w0.le
      | succ n ih =>
        have := hδ θ (S (1 + n)) le_rfl le_rfl (S0 _) (bd _ (by omega)) (hc _ (by omega))
        rw [show 1 + (n + 1) = (1 + n) + 1 by ring, Ss]
        push_cast
        unfold TT
        linarith
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
    have a := up n
    have b := RadiusFlow.W_le_one (S0 (1 + n))
    rw [div_lt_iff₀ δ0] at hn
    linarith
  refine ⟨n₁, fun n hn => ?_⟩
  have a : RadiusFlow.W 1 - η < RadiusFlow.W (S n₁) := by
    have := hρ (x := S n₁) (by rw [Real.dist_eq]; exact h2)
    rw [Real.dist_eq, abs_lt] at this
    linarith [this.1]
  have := hη (S n) (S0 n) (bd n (h1.trans hn)) (a.trans_le (mono hn))
  rw [hS] at this
  exact this.le

/-! ### The chain without the test -/

section chain

variable {J : Type*} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J] (l : J → List Sub) (K : ℕ)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (Ξ : Measure (Fin K → J)) [IsProbabilityMeasure Ξ]

/-- One trajectory after a full refresh, seen in the position. Every trajectory is accepted. -/
noncomputable def free (h : ℝ) : Kernel E E :=
  ExactChain.draw ((unif E).prod Ξ) (fun _ => 1) (fin l K h) Prod.fst measurable_const (meas_fin l K h) measurable_fst

theorem free_markov (hD : 2 ≤ Module.finrank ℝ E) (h : ℝ) : IsMarkovKernel (free (E := E) l K Ξ h) := by
  haveI := FarRate.nontriv hD
  exact ExactChain.markov_draw _ _ _ fun _ => le_rfl

/-- `free` is the law of the end of the trajectory. -/
theorem free_apply (hD : 2 ≤ Module.finrank ℝ E) (h : ℝ) (x : E) {S : Set E} (hS : MeasurableSet S) :
    free l K Ξ h x S = ((unif E).prod Ξ) {q | (st (fld (scr (L0 : E → ℝ))) ((steps l q.2).map (scale h)) (x, q.1)).1 ∈ S} := by
  haveI := FarRate.nontriv hD
  have mf : Measurable fun q : Dir E × (Fin K → J) => fin l K h (x, q) := (meas_fin l K h).comp measurable_prodMk_left
  rw [← lintegral_indicator_one hS, free, ExactChain.lintegral_draw _ _ _ (measurable_one.indicator hS)]
  simp only [one_mul, tsub_self, zero_mul, add_zero]
  have e : (fun q : Dir E × (Fin K → J) => S.indicator (1 : E → ℝ≥0∞) (fin l K h (x, q))) =
      ((fun q : Dir E × (Fin K → J) => fin l K h (x, q)) ⁻¹' S).indicator 1 := by
    funext q; simp only [indicator, Pi.one_apply]; rfl
  rw [e, lintegral_indicator_one (mf hS)]
  rfl

end chain

variable {J : Type*} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J] (P : Measure J) [IsProbabilityMeasure P]
  {l : J → List Sub}

/-- One trajectory. -/
theorem free_follow (hl : ∀ j, Comp (l j)) (r : ℝ) {θ : ℝ} (θ0 : 0 < θ) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∃ D₀ : ℕ, 2 ≤ D₀ ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
      D₀ ≤ Module.finrank ℝ E → ∀ (K : ℕ) (x : E) (h : ℝ), 0 < h → h / √(Module.finrank ℝ E : ℝ) ≤ d →
        x ∈ shell E r d → |K * h / √(Module.finrank ℝ E : ℝ) - θ| ≤ d →
          1 - ENNReal.ofReal ε ≤ free l K (Measure.pi fun _ : Fin K => P) h x (shell E √(Rt r θ) ε) := by
  obtain ⟨d, d0, D₀, hD₀, H⟩ := end_norm hl r θ0 ε0
  refine ⟨d, d0, D₀, hD₀, ?_⟩
  intro E _ _ _ _ _ hD K x h h0 h1 hx hK
  have hD2 : 2 ≤ Module.finrank ℝ E := hD₀.trans hD
  haveI := FarRate.nontriv hD2
  have b := fun ω => H E hD K ω x h h0 h1 hx hK
  have mS := meas_shell E √(Rt r θ) ε
  have mf : Measurable fun q : Dir E × (Fin K → J) => fin l K h (x, q) := (meas_fin l K h).comp measurable_prodMk_left
  have mG : MeasurableSet {q : Dir E × (Fin K → J) | fin l K h (x, q) ∈ shell E √(Rt r θ) ε} := mf mS
  have c : ((unif E).prod (Measure.pi fun _ : Fin K => P)) {q | fin l K h (x, q) ∈ shell E √(Rt r θ) ε}ᶜ ≤ ENNReal.ofReal ε := by
    rw [Measure.prod_apply_symm mG.compl]
    calc _ ≤ ∫⁻ _ω, ENNReal.ofReal ε ∂(Measure.pi fun _ : Fin K => P) := lintegral_mono fun ω => by
          refine le_trans (measure_mono fun u hu => ?_) (b ω)
          have hu' : ¬ |‖fin l K h (x, (u, ω))‖ / √(Module.finrank ℝ E : ℝ) - √(Rt r θ)| ≤ ε := hu
          rw [not_le] at hu'
          exact hu'
      _ = ENNReal.ofReal ε := by rw [lintegral_const, measure_univ, mul_one]
  have a := free_apply l K (Measure.pi fun _ : Fin K => P) hD2 h x mS
  have a' : free l K (Measure.pi fun _ : Fin K => P) h x (shell E √(Rt r θ) ε) =
      ((unif E).prod (Measure.pi fun _ : Fin K => P)) {q | fin l K h (x, q) ∈ shell E √(Rt r θ) ε} := a
  rw [a', ← compl_compl {q : Dir E × (Fin K → J) | fin l K h (x, q) ∈ shell E √(Rt r θ) ε}, prob_compl_eq_one_sub mG.compl]
  exact tsub_le_tsub_left c 1

/-- `n` trajectories. -/
theorem free_path (hl : ∀ j, Comp (l j)) {θ : ℝ} (θ0 : 0 < θ) (n : ℕ) : ∀ (r : ℕ → ℝ), (∀ j < n, r (j + 1) = √(Rt (r j) θ)) →
    ∀ {ε : ℝ}, 0 < ε → ∃ d : ℝ, 0 < d ∧ ∃ D₀ : ℕ, 2 ≤ D₀ ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
      D₀ ≤ Module.finrank ℝ E → ∀ (K : ℕ) (x : E) (h : ℝ), 0 < h → h / √(Module.finrank ℝ E : ℝ) ≤ d →
        x ∈ shell E (r 0) d → |K * h / √(Module.finrank ℝ E : ℝ) - θ| ≤ d →
          1 - ENNReal.ofReal ε ≤ (free l K (Measure.pi fun _ : Fin K => P) h ^ n) x (shell E (r n) ε) := by
  induction n with
  | zero =>
    intro r _ ε ε0
    refine ⟨ε, ε0, 2, le_rfl, ?_⟩
    intro E _ _ _ _ _ _ K x h _ _ hx _
    rw [pow_zero]
    change 1 - ENNReal.ofReal ε ≤ (Kernel.id : Kernel E E) x (shell E (r 0) ε)
    rw [Kernel.id_apply, dirac_apply' _ (meas_shell E (r 0) ε), indicator_of_mem hx, Pi.one_apply]
    exact tsub_le_self
  | succ n ih =>
    intro r hr ε ε0
    obtain ⟨d₁, d1, D₁, hD₁, A⟩ := ih (fun j => r (j + 1)) (fun j hj => hr (j + 1) (by omega)) (half_pos ε0)
    obtain ⟨d₂, d2, D₂, hD₂, B⟩ := free_follow P hl (r 0) θ0 (lt_min d1 (half_pos ε0))
    refine ⟨min d₁ d₂, lt_min d1 d2, max D₁ D₂, hD₁.trans (le_max_left _ _), ?_⟩
    intro E _ _ _ _ _ hD K x h h0 h1 hx hK
    have hD2 : 2 ≤ Module.finrank ℝ E := (hD₁.trans (le_max_left _ _)).trans hD
    haveI := free_markov (E := E) l K (Measure.pi fun _ : Fin K => P) hD2 h
    have b := B E ((le_max_right _ _).trans hD) K x h h0 (h1.trans (min_le_right _ _)) (shell_mono hx (min_le_right _ _))
      (hK.trans (min_le_right _ _))
    rw [← hr 0 (by omega), zero_add] at b
    have a := fun y hy => A E ((le_max_left _ _).trans hD) K y h h0 (h1.trans (min_le_left _ _)) hy (hK.trans (min_le_left _ _))
    simp only [zero_add] at a
    have mS := meas_shell E (r (n + 1)) ε
    have mT := meas_shell E (r 1) (min d₁ (ε / 2))
    have mono : shell E (r (n + 1)) (ε / 2) ⊆ shell E (r (n + 1)) ε := fun y hy => shell_mono hy (by linarith)
    rw [show n + 1 = 1 + n by omega, Kernel.pow_add_apply_eq_lintegral _ 1 n x (by rw [show 1 + n = n + 1 by omega]; exact mS), pow_one,
      show 1 + n = n + 1 by omega]
    calc 1 - ENNReal.ofReal ε ≤ (1 - ENNReal.ofReal (ε / 2)) * (1 - ENNReal.ofReal (ε / 2)) := by
          rcases le_or_gt ε 2 with h' | h'
          · rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ ε0.le, ← ENNReal.ofReal_sub _ (half_pos ε0).le,
              ← ENNReal.ofReal_mul (by linarith)]
            exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg ε])
          · rw [tsub_eq_zero_of_le (ENNReal.one_le_ofReal.mpr (by linarith))]; exact zero_le
      _ ≤ (1 - ENNReal.ofReal (ε / 2)) * free l K (Measure.pi fun _ : Fin K => P) h x (shell E (r 1) (min d₁ (ε / 2))) := by
          gcongr
          exact (tsub_le_tsub_left (ENNReal.ofReal_le_ofReal (min_le_right _ _)) 1).trans b
      _ = ∫⁻ _y in shell E (r 1) (min d₁ (ε / 2)), (1 - ENNReal.ofReal (ε / 2)) ∂free l K (Measure.pi fun _ : Fin K => P) h x := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ y in shell E (r 1) (min d₁ (ε / 2)), (free l K (Measure.pi fun _ : Fin K => P) h ^ n) y (shell E (r (n + 1)) ε)
          ∂free l K (Measure.pi fun _ : Fin K => P) h x := by
          refine setLIntegral_mono' mT fun y hy => ?_
          exact (a y (shell_mono hy (min_le_left _ _))).trans (measure_mono mono)
      _ ≤ _ := setLIntegral_le_lintegral _ _

/-- **Warm-up without the test.** Let `0 < θ ≤ π/√2`. For every `r ≥ 0` and every `ρ > 0` there is an `n₀` such that for every
`n ≥ n₀` the chain from `|x| ≈ r √D` is within `ρ √D` of `|x| = √D` after `n` trajectories, with a probability that tends to
one. -/
theorem warm (hl : ∀ j, Comp (l j)) {θ : ℝ} (θ0 : 0 < θ) (hθ : θ * √2 ≤ π) {r : ℝ} (r0 : 0 ≤ r) {ρ : ℝ} (ρ0 : 0 < ρ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ {ε : ℝ}, 0 < ε → ∃ d : ℝ, 0 < d ∧ ∃ D₀ : ℕ, 2 ≤ D₀ ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
      D₀ ≤ Module.finrank ℝ E → ∀ (K : ℕ) (x : E) (h : ℝ), 0 < h → h / √(Module.finrank ℝ E : ℝ) ≤ d →
        |‖x‖ / √(Module.finrank ℝ E : ℝ) - r| ≤ d → |K * h / √(Module.finrank ℝ E : ℝ) - θ| ≤ d →
          1 - ENNReal.ofReal ε ≤ (free l K (Measure.pi fun _ : Fin K => P) h ^ n) x
            {y : E | |‖y‖ / √(Module.finrank ℝ E : ℝ) - 1| ≤ ρ} := by
  obtain ⟨n₀, hn₀⟩ := conv (sq_nonneg r) θ0 hθ (half_pos ρ0)
  refine ⟨n₀, fun n hn ε ε0 => ?_⟩
  obtain ⟨d, d0, D₀, hD₀, H⟩ := free_path P hl θ0 n (fun j => √((TT θ)^[j] (r ^ 2))) (fun j _ => by
    rw [Rt_TT, sq_sqrt (iter_nonneg (sq_nonneg r) j), Function.iterate_succ_apply']) (lt_min (half_pos ρ0) ε0)
  refine ⟨d, d0, D₀, hD₀, ?_⟩
  intro E _ _ _ _ _ hD K x h h0 h1 hx hK
  refine (tsub_le_tsub_left (ENNReal.ofReal_le_ofReal (min_le_right (ρ / 2) ε)) 1).trans ((H E hD K x h h0 h1 (by
    rw [shell, mem_setOf_eq, Function.iterate_zero, id, sqrt_sq r0]; exact hx) hK).trans (measure_mono fun y hy => ?_))
  have a := hn₀ n hn
  have R0 := iter_nonneg (θ := θ) (sq_nonneg r) n
  obtain ⟨R, hR⟩ : ∃ R, R = (TT θ)^[n] (r ^ 2) := ⟨_, rfl⟩
  have hy' : |‖y‖ / √(Module.finrank ℝ E : ℝ) - √((TT θ)^[n] (r ^ 2))| ≤ ρ / 2 :=
    le_trans (show |‖y‖ / √(Module.finrank ℝ E : ℝ) - √((TT θ)^[n] (r ^ 2))| ≤ min (ρ / 2) ε from hy) (min_le_left _ _)
  rw [← hR] at a R0 hy'
  have b : |√R - 1| ≤ |R - 1| := by
    have e : R - 1 = (√R - 1) * (√R + 1) := by nlinarith [sq_sqrt R0]
    rw [e, abs_mul, abs_of_pos (by positivity : 0 < √R + 1)]
    nlinarith [abs_nonneg (√R - 1), sqrt_nonneg R]
  rw [mem_setOf_eq]
  have c := abs_sub_le (‖y‖ / √(Module.finrank ℝ E : ℝ)) (√R) 1
  linarith

/-- The same from the mode. -/
theorem warm_mode (hl : ∀ j, Comp (l j)) {θ : ℝ} (θ0 : 0 < θ) (hθ : θ * √2 ≤ π) {ρ : ℝ} (ρ0 : 0 < ρ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ {ε : ℝ}, 0 < ε → ∃ d : ℝ, 0 < d ∧ ∃ D₀ : ℕ, 2 ≤ D₀ ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
      D₀ ≤ Module.finrank ℝ E → ∀ (K : ℕ) (h : ℝ), 0 < h → h / √(Module.finrank ℝ E : ℝ) ≤ d →
        |K * h / √(Module.finrank ℝ E : ℝ) - θ| ≤ d →
          1 - ENNReal.ofReal ε ≤ (free l K (Measure.pi fun _ : Fin K => P) h ^ n) (0 : E)
            {y : E | |‖y‖ / √(Module.finrank ℝ E : ℝ) - 1| ≤ ρ} := by
  obtain ⟨n₀, H⟩ := warm P hl θ0 hθ le_rfl ρ0
  refine ⟨n₀, fun n hn ε ε0 => ?_⟩
  obtain ⟨d, d0, D₀, hD₀, A⟩ := H n hn ε0
  refine ⟨d, d0, D₀, hD₀, ?_⟩
  intro E _ _ _ _ _ hD K h h0 h1 hK
  exact A E hD K 0 h h0 h1 (by rw [norm_zero, zero_div, sub_zero, abs_zero]; exact d0.le) hK

/-- An instance: DKD steps with quarter turns from the mode. -/
theorem warm_dkd {ρ : ℝ} (ρ0 : 0 < ρ) : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ {ε : ℝ}, 0 < ε → ∃ d : ℝ, 0 < d ∧ ∃ D₀ : ℕ, 2 ≤ D₀ ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
      D₀ ≤ Module.finrank ℝ E → ∀ (K : ℕ) (h : ℝ), 0 < h → h / √(Module.finrank ℝ E : ℝ) ≤ d →
        |K * h / √(Module.finrank ℝ E : ℝ) - π / 2| ≤ d →
          1 - ENNReal.ofReal ε ≤ (free (fun _ : Unit => DKD 1) K (Measure.pi fun _ : Fin K => (dirac () : Measure Unit)) h ^ n) (0 : E)
            {y : E | |‖y‖ / √(Module.finrank ℝ E : ℝ) - 1| ≤ ρ} := by
  refine warm_mode (dirac ()) (fun _ => comp_DKD) (by positivity) ?_ ρ0
  have : √(2 : ℝ) < 2 := by rw [sqrt_lt' (by norm_num)]; norm_num
  nlinarith [pi_pos]

end RTS.ShelWarm
