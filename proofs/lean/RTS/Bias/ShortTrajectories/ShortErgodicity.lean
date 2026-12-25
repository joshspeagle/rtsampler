import RTS.Bias.ShortTrajectories.ShortTrajectoryBounds
import RTS.Bias.ShortTrajectories.ShortLengthsFromOne

/-!
# Geometric ergodicity for regular targets and short trajectories (paper: `thm:clean-general`, `res:poisson`)

For a target of the class `Tame` in dimension `D ≥ 2`, without any symmetry:

* `erg_small`: for every short length `S` the discrete chains with `K ≥ K₀` steps are geometrically ergodic with constants that do not depend on `K`, and
  the chain with exact trajectories is geometrically ergodic with the target as its stationary law.
* `gap`: `‖f(x_S) - f(x_0)‖ ≥ c S ‖f‖` in `L²` for every `f` of mean zero and every short length, with a constant `c` that does not depend on `S`.
* `clean_small`: the leading bias of the stationary law of the discrete chain, for every short length.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal

namespace RTS.GapErg

open Sampler FlowMap FlowSteps ShadowThm ShadowDensity BiasHarris BiasAbstract BiasKernel BiasLimit BiasMain BiasTame BiasSource BiasPath BiasRun BiasDrift BiasErgodic
  BiasPot BiasClean BiasGauss GapL2 GapSmall GapSteer GapInward

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
variable {L : E → ℝ} {m b M Γ γ : ℝ}

/-- The radius of the ball that carries the common part. -/
theorem radius {q K₁ lam : ℝ} (q1 : q < 1) (k1 : 0 < K₁) (l0 : 0 < lam) : ∃ R r : ℝ, 4 * (K₁ / (1 - q)) / (1 - q) + 1 ≤ R ∧ 2 ≤ r ∧
    ∀ z : E, wt lam z ≤ R → ‖z‖ ≤ r := by
  have p1 : 0 < 1 - q := by linarith
  have R1 : 1 ≤ 4 * (K₁ / (1 - q)) / (1 - q) + 1 := by
    have : 0 ≤ 4 * (K₁ / (1 - q)) / (1 - q) := by positivity
    linarith
  exact ⟨_, max 2 (log (4 * (K₁ / (1 - q)) / (1 - q) + 1) / lam), le_rfl, le_max_left _ _, fun z hz => (wt_ball l0 R1 hz).trans (le_max_right _ _)⟩

/-- The drift condition for nearby lengths. -/
theorem drift_near (h : Tame L m b M Γ γ) {S₁ lam q K₁ q' : ℝ} (l0 : 0 < lam) (k1 : 0 < K₁) (D : Drift (Pk L S₁) (wt lam) q K₁) (hq : q < q') (q1' : q' < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ S, S₁ ≤ S → S ≤ S₁ + δ → Drift (Pk L S) (wt lam) q' (2 * K₁) := by
  have q0 := D.lam0
  have t : Tendsto (fun δ : ℝ => exp (lam * δ)) (𝓝[>] 0) (𝓝 1) := by
    have : Continuous fun δ : ℝ => exp (lam * δ) := by fun_prop
    have := this.tendsto 0
    simp only [mul_zero, exp_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have e1 : ∀ᶠ δ : ℝ in 𝓝[>] 0, exp (lam * δ) * q ≤ q' := by
    have := t.mul_const q
    rw [one_mul] at this
    exact (this.eventually (gt_mem_nhds hq)).mono fun _ h => le_of_lt h
  have e2 : ∀ᶠ δ : ℝ in 𝓝[>] 0, exp (lam * δ) ≤ 2 := t.eventually (ge_mem_nhds (by norm_num))
  obtain ⟨δ, ⟨h1, h2⟩, h3⟩ := ((e1.and e2).and self_mem_nhdsWithin).exists
  have δ0 : 0 < δ := h3
  refine ⟨δ, δ0, fun S hS hS' => ⟨meas_wt lam, one_le_wt l0.le, q0.trans hq.le, q1', by positivity, fun z => ?_⟩⟩
  have mw : Measurable fun y : E => ENNReal.ofReal (wt lam y) := (meas_wt lam).ennreal_ofReal
  have d := D.drift z
  rw [Pk, lintegral_ker (meas_fend h S₁) mw] at d
  rw [Pk, lintegral_ker (meas_fend h S) mw]
  have pt : ∀ u : Dir E, ENNReal.ofReal (wt lam (fend (fld (scr L)) S (z, u))) ≤ ENNReal.ofReal (exp (lam * δ)) * ENNReal.ofReal (wt lam (fend (fld (scr L)) S₁ (z, u))) := fun u => by
    rw [← ENNReal.ofReal_mul (exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have a := fl_add h S₁ (S - S₁) (z, u)
    have b := norm_flow_le (fld_lip h) (S - S₁) (fl L S₁ (z, u))
    have e : S₁ + (S - S₁) = S := by ring
    rw [e] at a
    rw [abs_of_nonneg (by linarith)] at b
    unfold wt
    rw [← exp_add]
    refine exp_le_exp.mpr ?_
    have b' : ‖(fl L S (z, u)).1‖ ≤ ‖(fl L S₁ (z, u)).1‖ + δ := by rw [a]; exact b.trans (by linarith)
    calc lam * ‖(fl L S (z, u)).1‖ ≤ lam * (‖(fl L S₁ (z, u)).1‖ + δ) := by gcongr
      _ = lam * δ + lam * ‖(fl L S₁ (z, u)).1‖ := by ring
  refine (lintegral_mono pt).trans ?_
  have m1 : Measurable fun u : Dir E => ENNReal.ofReal (wt lam (fend (fld (scr L)) S₁ (z, u))) := mw.comp ((meas_fend h S₁).comp measurable_prodMk_left)
  rw [lintegral_const_mul _ m1]
  refine (mul_le_mul' le_rfl d).trans ?_
  rw [← ENNReal.ofReal_mul (exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have w0 : 0 < wt lam z := exp_pos _
  calc exp (lam * δ) * (q * wt lam z + K₁) = exp (lam * δ) * q * wt lam z + exp (lam * δ) * K₁ := by ring
    _ ≤ q' * wt lam z + 2 * K₁ := by gcongr

/-- **Geometric ergodicity for short trajectories**, without symmetry of the target. The constants do not depend on the number of steps. -/
theorem erg_small (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {l : List Sub} (hl : Scheme L l) :
    ∃ S₀, 0 < S₀ ∧ S₀ ≤ 1 ∧ ∀ S, 0 < S → S ≤ S₀ → ∀ lam, 0 < lam →
      ∃ q K₁ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → Measure E, Drift (Pk L S) (wt lam) q K₁ ∧ Erg (Pk L S) (wt lam) C ρ M' (pos L) ∧
        ∀ K ≥ K₀, Drift (Tk L l S K) (wt lam) q K₁ ∧ Erg (Tk L l S K) (wt lam) C ρ M' (μ K) := by
  haveI := h.prob
  obtain ⟨κ, κ0, κ8, dob⟩ := doeblin (E := E) hD
  obtain ⟨S₁, S10, S11, H₁⟩ := short_flow h hD κ0
  obtain ⟨S₂, S20, S21, H₂⟩ := short_word h hD hl.ds hl.ks κ0
  refine ⟨min S₁ S₂, lt_min S10 S20, (min_le_left _ _).trans S11, fun S S0 hS lam l0 => ?_⟩
  have S1 : S ≤ 1 := (hS.trans (min_le_left _ _)).trans S11
  obtain ⟨q₁, K₁, q0, q1, k1, D₁⟩ := drift_flow h hD S0 l0
  obtain ⟨q₂, K₂, q0', q1', k1', K₀, D₂⟩ := drift h hl.pos hl.ds hl.ks hD S0 (sb := 0) le_rfl l0
  obtain ⟨q, hq⟩ : ∃ q, q = max q₁ q₂ := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = max K₁ K₂ := ⟨_, rfl⟩
  have qq : q < 1 := by rw [hq]; exact max_lt q1 q1'
  have qq0 : 0 ≤ q := by rw [hq]; exact le_max_of_le_left q0
  have N0 : 0 < N := by rw [hN]; exact lt_max_of_lt_left k1
  have up : ∀ {T : Kernel E E} {q' K' : ℝ}, q' ≤ q → K' ≤ N → Drift T (wt lam) q' K' → Drift T (wt lam) q N := fun h1 h2 D =>
    ⟨D.meas, D.one, qq0, qq, N0, fun z => (D.drift z).trans (ENNReal.ofReal_le_ofReal (add_le_add (mul_le_mul_of_nonneg_right h1 (zero_le_one.trans (D.one z))) h2))⟩
  obtain ⟨R, r, hR, r2, hr⟩ := radius (E := E) qq N0 l0
  obtain ⟨η₁, δ₁, η10, δ10, F⟩ := H₁ S S0 r (by linarith)
  obtain ⟨η₂, δ₂, η20, δ20, K₃, K30, W⟩ := H₂ S S0 (hS.trans (min_le_right _ _)) r (by linarith)
  obtain ⟨n₁, ε₁, n1, ε10, dob₁⟩ := dob r η₁ δ₁ (by linarith) η10 δ10
  obtain ⟨n₂, ε₂, n2, ε20, dob₂⟩ := dob r η₂ δ₂ (by linarith) η20 δ20
  obtain ⟨C₁, ρ₁, e₁⟩ := erg_of (X := E) qq0 qq N0 ε10 n1 hR
  obtain ⟨C₂, ρ₂, e₂⟩ := erg_of (X := E) qq0 qq N0 ε20 n2 hR
  -- the chain with exact trajectories
  haveI := markov_Pk h S
  have DP : Drift (Pk L S) (wt lam) q N := up (by rw [hq]; exact le_max_left _ _) (by rw [hN]; exact le_max_left _ _) D₁
  obtain ⟨ν, ν1, ν2⟩ := dob₁ S _ S0 (by linarith) (F S le_rfl (hS.trans (min_le_left _ _)))
  obtain ⟨μ₀, E₀⟩ := e₁ (Pk L S) _ DP ⟨ν, ν1, fun z hz => ν2 z (hr z hz)⟩
  have : pos L = μ₀ := E₀.uniq _ h.prob (stat_flow h hD S)
  rw [← this] at E₀
  -- the discrete chains
  have DT : ∀ K ≥ max K₀ K₃, Drift (Tk L l S K) (wt lam) q N ∧ ∃ μ, Erg (Tk L l S K) (wt lam) C₂ ρ₂ (N / (1 - q)) μ := fun K hK => by
    haveI := markov_Tk h l S K
    have d := D₂ K ((le_max_left _ _).trans hK) (fun _ => 0) measurable_const (fun _ => by simp) 1 (by norm_num) (by norm_num)
    rw [ker_clean h l S K] at d
    have d' : Drift (Tk L l S K) (wt lam) q N := up (by rw [hq]; exact le_max_right _ _) (by rw [hN]; exact le_max_right _ _) d
    obtain ⟨ν, ν1, ν2⟩ := dob₂ S _ S0 (by linarith) (W K ((le_max_right _ _).trans hK))
    exact ⟨d', e₂ (Tk L l S K) _ d' ⟨ν, ν1, fun z hz => ν2 z (hr z hz)⟩⟩
  choose! μ hμ using fun K => fun hK : K ≥ max K₀ K₃ => (DT K hK).2
  have V1 := one_le_wt (E := E) l0.le
  have ρm : max ρ₁ ρ₂ < 1 := max_lt E₀.r1 (hμ _ le_rfl).r1
  exact ⟨q, N, max C₁ C₂, max ρ₁ ρ₂, N / (1 - q), max K₀ K₃, μ, DP, weaken V1 E₀ (le_max_left _ _) (le_max_left _ _) ρm le_rfl, fun K hK =>
    ⟨(DT K hK).1, weaken V1 (hμ K hK) (le_max_right _ _) (le_max_right _ _) ρm le_rfl⟩⟩

/-- **The gap of the short chains.** There is `c > 0` with `‖f(x_S) - f(x_0)‖ ≥ c S ‖f‖` in `L²(ρ₀)` for all short lengths `S` and all `f` of mean zero. -/
theorem gap (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) : ∃ c S₀ : ℝ, 0 < c ∧ 0 < S₀ ∧ ∀ S, 0 < S → S ≤ S₀ → Gp L S (c * S) := by
  haveI := h.prob
  obtain ⟨κ, κ0, κ8, dob⟩ := doeblin (E := E) hD
  obtain ⟨S₂, S20, S21, H⟩ := short_flow h hD κ0
  obtain ⟨S₁, hS₁⟩ : ∃ S₁, S₁ = S₂ / 2 := ⟨_, rfl⟩
  have S10 : 0 < S₁ := by linarith
  obtain ⟨q₁, K₁, q0, q1, k1, D₁⟩ := drift_flow h hD S10 one_pos
  obtain ⟨δ', δ0', D⟩ := drift_near h one_pos k1 D₁ (show q₁ < (1 + q₁) / 2 by linarith) (by linarith)
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min δ' S₁ := ⟨_, rfl⟩
  have δ0 : 0 < δ := by rw [hδ]; positivity
  obtain ⟨R, r, hR, r2, hr⟩ := radius (E := E) (show (1 + q₁) / 2 < 1 by linarith) (show 0 < 2 * K₁ by positivity) one_pos
  obtain ⟨η, θ, η0, θ0, F⟩ := H S₁ S10 r (by linarith)
  obtain ⟨n, ε, n1, ε0, dob'⟩ := dob r η θ (by linarith) η0 θ0
  obtain ⟨C, ρ, e⟩ := erg_of (X := E) (show 0 ≤ (1 + q₁) / 2 by linarith) (by linarith) (show 0 < 2 * K₁ by positivity) ε0 n1 hR
  have Er : ∀ S, S₁ < S → S ≤ S₁ + δ → Erg (Pk L S) (wt 1) C ρ (2 * K₁ / (1 - (1 + q₁) / 2)) (pos L) := fun S hS hS' => by
    haveI := markov_Pk h S
    have d1 : δ ≤ δ' := by rw [hδ]; exact min_le_left _ _
    have d2 : δ ≤ S₁ := by rw [hδ]; exact min_le_right _ _
    have S2 : S ≤ S₂ := by linarith
    obtain ⟨ν, ν1, ν2⟩ := dob' S _ (by linarith) (by linarith) (F S hS.le S2)
    obtain ⟨μ₀, E₀⟩ := e (Pk L S) _ (D S hS.le (by linarith)) ⟨ν, ν1, fun z hz => ν2 z (hr z hz)⟩
    have : pos L = μ₀ := E₀.uniq _ h.prob (stat_flow h hD S)
    rwa [← this] at E₀
  have E1 := Er (S₁ + δ) (by linarith) le_rfl
  obtain ⟨c, c0, hc⟩ := gap_small h hD S10.le δ0 (sqrt_pos.mpr (show 0 < 1 - ρ by linarith [E1.r1])) fun S hS hS' =>
    gap_of_contract h hD E1.r0.le E1.r1 fun f hf f0 => flow_contract h hD zero_le_one (Er S hS hS') hf f0
  exact ⟨c, δ, c0, δ0, hc⟩

/-- **The leading bias of the discrete chain for a regular target and a short length.** The stationary law of the chain with `K` steps of size `h = S/K`
differs from the target by `h² a` up to `o(h²)`, uniformly over the test functions that the weight bounds, and `a` solves the Poisson equation. -/
theorem clean_small (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {l : List Sub} (hl : Scheme L l) :
    ∃ S₀, 0 < S₀ ∧ S₀ ≤ 1 ∧ ∀ S, 0 < S → S ≤ S₀ → ∀ lam, 0 < lam →
      ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → Measure E, ∃ a : E → ℝ, Erg (Pk L S) (wt lam) C ρ M' (pos L) ∧
        (∀ K ≥ K₀, Erg (Tk L l S K) (wt lam) C ρ M' (μ K)) ∧
        Continuous a ∧ (∃ A, ∀ x, |a x| ≤ A * wt lam x) ∧ (∀ x, a x - ∫ y, a y ∂Pk L S x = src L l S x) ∧ ∫ x, a x ∂pos L = 0 ∧
        (∀ x, HasSum (fun n => ∫ y, src L l S y ∂(Pk L S ^ n) x) (a x)) ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ K : ℕ in atTop, ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
          |∫ y, f y ∂μ K - ∫ y, f y ∂pos L - (S / K) ^ 2 * ∫ x, a x * f x ∂pos L| ≤ ε * (S / K) ^ 2 := by
  obtain ⟨S₀, S0, S1, H⟩ := erg_small h hD hl
  refine ⟨S₀, S0, S1, fun S s0 hS lam l0 => ?_⟩
  obtain ⟨q, K₁, C, ρ, M', K₀, μ, D, Er, HK⟩ := H S s0 hS lam l0
  obtain ⟨a, h1, h2, h3, h4, h5, h6⟩ := clean_bias h hD hl.bd hl.pal hl.ds hl.ks s0 l0 D Er
    (eventually_atTop.mpr ⟨K₀, fun K hK => (HK K hK).1⟩) (eventually_atTop.mpr ⟨K₀, fun K hK => (HK K hK).2⟩)
  exact ⟨C, ρ, M', K₀, μ, a, Er, fun K hK => (HK K hK).2, h1, h2, h3, h4, h5, h6⟩

end RTS.GapErg
