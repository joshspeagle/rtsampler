import RTS.Bias.ShortTrajectories.RecordLaws
import RTS.Bias.ShortTrajectories.ShortCleanBias

/-!
# The Poisson equation of the refreshed chain (paper: `res:poisson`, and `thm:clean-general`(ii) for the average over a trajectory)

* `poisson`: for every regular target and every short length the Poisson equation has exactly one solution of mean zero, and it gives the law of the stationary
  chain at every record of a trajectory, uniformly over the records.
* `poisson_radial`: the same for radial targets in dimension `D ≥ 3` at every length `S > 0`.
* `rec_pair`: `⟨a_t, f⟩ - ⟨a, f⟩ = E [(a + φ)(z_0) (f(x_t) - f(x_0))]`.
* `powers`: `(1/K) Σ ((k/K)⁴ - (k/K)²) → -2/15`.
* `average`: the mean over the `K` records of a trajectory differs from the value at its end by `-(S⁴/180) E [(a₀ + φ) X⁴ f] h² + O(S⁶ h²)`.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal

namespace RTS.GapPoisson

open Sampler FlowMap FlowSteps ShadowThm ShadowWord ShadowDensity BiasHarris BiasAbstract BiasKernel BiasLimit BiasMain BiasTame BiasSource BiasErgodic BiasPot BiasGauss
  GapSmall GapGrow GapExp GapFirst GapSecond GapBias GapClean GapRecord

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
variable {L : E → ℝ} {m b M Γ γ : ℝ} {l : List Sub}

/-- **The Poisson equation of the refreshed chain** (`res:poisson`), for every regular target, both splittings and every short length. The equation
`a - P_S a = E_u[φ(z_S) - φ(z_0)]` has exactly one solution of mean zero with at most exponential growth. For stationary laws `μ_K` of the discrete chains
the law after `k` of the `K` steps of a trajectory has the leading bias `P_{kh} a + E_u[φ(z_{kh}) - φ(z_0)]`, uniformly in `k ≤ K` and over `|f| ≤ e^{lam |x|}`. -/
theorem poisson (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (hl : Scheme L l) :
    ∃ S₀, 0 < S₀ ∧ S₀ ≤ 1 ∧ ∀ S, 0 < S → S ≤ S₀ → ∃ a, Sol L l S a ∧ (∀ a', Sol L l S a' → a' = a) ∧
      (∀ᶠ K : ℕ in atTop, ∃! μ : Measure E, IsProbabilityMeasure μ ∧ Tk L l S K ∘ₘ μ = μ) ∧
      ∀ μ : ℕ → Measure E, (∀ᶠ K : ℕ in atTop, IsProbabilityMeasure (μ K) ∧ Tk L l S K ∘ₘ μ K = μ K) → ∀ lam, 0 < lam → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ K : ℕ in atTop, ∀ k ≤ K, ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
          |∫ x, ∫ y, f y ∂Tk L l (k * (S / K)) k x ∂μ K - ∫ y, f y ∂pos L - (S / K) ^ 2 * ∫ x, rl L l a (k * (S / K)) x * f x ∂pos L| ≤ ε * (S / K) ^ 2 := by
  obtain ⟨S₁, S10, S11, H⟩ := GapErg.clean_small h hD hl
  obtain ⟨S₂, S20, S21, H'⟩ := bias_small h hD hl
  refine ⟨min S₁ S₂, lt_min S10 S20, (min_le_left _ _).trans S11, fun S S0 Sm => ?_⟩
  have H := H S S0 (Sm.trans (min_le_left _ _))
  obtain ⟨a, ha, ua, B⟩ := H' S S0 (Sm.trans (min_le_right _ _))
  refine ⟨a, ha, ua, (B (fun _ => 0) ⟨continuous_const, 0, 0, le_rfl, le_rfl, by simp⟩).law, fun ν hν lam l0 ε ε0 => ?_⟩
  obtain ⟨C, ρ, M', K₀, μ, a', -, Er, ca, ⟨A, hA⟩, eqa, ma, -, lim⟩ := H lam l0
  have A0 : 0 ≤ A := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hA 0)) (wt_pos lam _)
  have e : a' = a := ua a' ⟨⟨ca, A, lam, A0, l0.le, hA⟩, eqa, ma⟩
  subst e
  filter_upwards [record h hD hl S0 l0 ca hA lim ε0, hν, eventually_ge_atTop K₀] with K h1 h2 h3
  rw [(Er K h3).uniq _ h2.1 h2.2]
  exact h1

/-- **`res:poisson` at every length for radial targets** in dimension `D ≥ 3`. -/
theorem poisson_radial (hrot : ∀ (g : E ≃ₗᵢ[ℝ] E) x, L (g x) = L x) (h : Tame L m b M Γ γ) (hD : 3 ≤ Module.finrank ℝ E) (hl : Scheme L l) {S : ℝ} (S0 : 0 < S) :
    ∃ a, Sol L l S a ∧ (∀ a', Sol L l S a' → a' = a) ∧
      (∀ᶠ K : ℕ in atTop, ∃! μ : Measure E, IsProbabilityMeasure μ ∧ Tk L l S K ∘ₘ μ = μ) ∧
      ∀ μ : ℕ → Measure E, (∀ᶠ K : ℕ in atTop, IsProbabilityMeasure (μ K) ∧ Tk L l S K ∘ₘ μ K = μ K) → ∀ lam, 0 < lam → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ K : ℕ in atTop, ∀ k ≤ K, ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
          |∫ x, ∫ y, f y ∂Tk L l (k * (S / K)) k x ∂μ K - ∫ y, f y ∂pos L - (S / K) ^ 2 * ∫ x, rl L l a (k * (S / K)) x * f x ∂pos L| ≤ ε * (S / K) ^ 2 := by
  have hD2 : 2 ≤ Module.finrank ℝ E := by omega
  haveI := markov_Pk h S
  obtain ⟨C₁, ρ₁, M₁, K₁, μ₁, a, E₁, -, ca, ⟨A, hA⟩, eqa, ma, -, -⟩ := radial_clean hrot h hD hl S0 one_pos
  have A0 : 0 ≤ A := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hA 0)) (wt_pos 1 _)
  have ha : Sol L l S a := ⟨⟨ca, A, 1, A0, zero_le_one, hA⟩, eqa, ma⟩
  have ua : ∀ a', Sol L l S a' → a' = a := fun a' ha' => by
    obtain ⟨ca', A', B', A0', B0', hA'⟩ := ha'.eg
    obtain ⟨q, K, C, ρ, M', Dr, Er⟩ := erg_flow hrot h hD S0 (lam := max 1 B') (lt_max_of_lt_left one_pos)
    exact solve_unique Er Dr ca'.measurable ca.measurable (eg_wt A0' hA' (le_max_right _ _)) (eg_wt (B := 1) A0 hA (le_max_left _ _)) ha'.eq eqa ha'.mean ma
  refine ⟨a, ha, ua, ?_, fun ν hν lam l0 ε ε0 => ?_⟩
  · filter_upwards [eventually_ge_atTop K₁] with K hK
    exact ⟨μ₁ K, ⟨(E₁ K hK).1.prob, (E₁ K hK).1.stat⟩, fun ν hν => (E₁ K hK).1.uniq _ hν.1 hν.2⟩
  · obtain ⟨C, ρ, M', K₀, μ, a', Er, -, ca', ⟨A', hA'⟩, eqa', ma', -, lim⟩ := radial_clean hrot h hD hl S0 l0
    have A0' : 0 ≤ A' := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hA' 0)) (wt_pos lam _)
    have e : a' = a := ua a' ⟨⟨ca', A', lam, A0', l0.le, hA'⟩, eqa', ma'⟩
    subst e
    filter_upwards [record h hD2 hl S0 l0 ca' hA' lim ε0, hν, eventually_ge_atTop K₀] with K h1 h2 h3
    rw [(Er K h3).1.uniq _ h2.1 h2.2]
    exact h1

omit [Nontrivial E] in
/-- At the end of the trajectory the leading bias is the solution itself. -/
theorem rl_end {S : ℝ} {a : E → ℝ} (s : Sol L l S a) (x : E) : rl L l a S x = a x := by
  have := s.eq x
  unfold rl; linarith

/-- The leading bias of a record, relative to the end of the trajectory. -/
theorem rec_pair (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {a : E → ℝ} (ea : Eg a) {f : E → ℝ} (hf : Eg f) (t : ℝ) :
    ∫ x, rl L l a t x * f x ∂pos L - ∫ x, a x * f x ∂pos L = ∫ z, (a z.1 + ph L l z) * f (fl L t z).1 ∂rho L - ∫ z, (a z.1 + ph L l z) * f z.1 ∂rho L := by
  haveI := h.prob
  have ep := ex_phi h l
  have ew : Ex fun z : Phase E => a z.1 + ph L l z := ea.fst.add ep
  have r := rev_id h hD t ew hf.fst (fun z => by rw [phi_even z]; rfl) (ev_fst f)
  have i1 : Integrable (fun z : Phase E => (a (fl L t z).1 + ph L l (fl L t z)) * f z.1) (rho L) := ((ew.comp_fl h t).mul hf.fst).int h
  have i2 : Integrable (fun z : Phase E => ph L l z * f z.1) (rho L) := (ep.mul hf.fst).int h
  have i3 : Integrable (fun z : Phase E => a z.1 * f z.1) (rho L) := (ea.fst.mul hf.fst).int h
  have e1 : ∫ x, a x * f x ∂pos L = ∫ z, a z.1 * f z.1 ∂rho L := (int_fst (g := fun x => a x * f x) (ea.1.mul hf.1).aestronglyMeasurable).symm
  have e2 : ∫ z, (a z.1 + ph L l z) * f z.1 ∂rho L = ∫ z, a z.1 * f z.1 ∂rho L + ∫ z, ph L l z * f z.1 ∂rho L := by
    rw [← integral_add i3 i2]; exact integral_congr_ae (.of_forall fun z => by simp only; ring)
  have i4 : Integrable (fun z : Phase E => (a (fl L t z).1 + ph L l (fl L t z)) * f z.1 - ph L l z * f z.1) (rho L) := i1.sub i2
  have e3 : ∫ x, rl L l a t x * f x ∂pos L = ∫ z, ((a (fl L t z).1 + ph L l (fl L t z)) * f z.1 - ph L l z * f z.1) ∂rho L := by
    rw [int_split h i4]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only
    have c1 : Continuous fun u : Dir E => a (fl L t (x, u)).1 := (ea.1.comp (continuous_fst.comp (cont_fl h t))).comp (Continuous.prodMk_right x)
    have c2 : Continuous fun u : Dir E => ph L l (fl L t (x, u)) - ph L l (x, u) := (((phi_cont h l).comp (cont_fl h t)).sub (phi_cont h l)).comp (Continuous.prodMk_right x)
    haveI : CompactSpace (Dir E) := inferInstance
    have j1 : Integrable (fun u : Dir E => a (fl L t (x, u)).1) (unif E) := c1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have j2 : Integrable (fun u : Dir E => ph L l (fl L t (x, u)) - ph L l (x, u)) (unif E) := c2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [rl, int_Pk h t ea.1.measurable, src, ← integral_add j1 j2, ← integral_mul_const]
    exact integral_congr_ae (.of_forall fun u => by simp only; ring)
  rw [e3, integral_sub i1 i2, r, e1, e2]; ring

/-- The Riemann sums of `s⁴ - s²` on `[0, 1]`. -/
theorem powers : Tendsto (fun K : ℕ => (∑ k ∈ Finset.range K, (((k + 1 : ℕ) / K : ℝ) ^ 4 - ((k + 1 : ℕ) / K : ℝ) ^ 2)) / K) atTop (𝓝 (-(2 / 15))) := by
  have cl : ∀ K : ℕ, ∑ k ∈ Finset.range K, (((k + 1 : ℕ) : ℝ) ^ 4) = K * (K + 1) * (2 * K + 1) * (3 * K ^ 2 + 3 * K - 1) / 30 ∧
      ∑ k ∈ Finset.range K, (((k + 1 : ℕ) : ℝ) ^ 2) = K * (K + 1) * (2 * K + 1) / 6 := fun K => by
    induction K with
    | zero => simp
    | succ K ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih.1, ih.2]; push_cast; constructor <;> ring
  have t : Tendsto (fun K : ℕ => (K : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have g : Tendsto (fun x : ℝ => (1 + x) * (2 + x) * (3 + 3 * x - x ^ 2) / 30 - (1 + x) * (2 + x) / 6) (𝓝 0) (𝓝 (-(2 / 15))) := by
    have : Continuous fun x : ℝ => (1 + x) * (2 + x) * (3 + 3 * x - x ^ 2) / 30 - (1 + x) * (2 + x) / 6 := by fun_prop
    have := this.tendsto 0
    convert this using 2
    norm_num
  refine (g.comp t).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with K hK
  have K0 : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  simp only [Function.comp, div_pow]
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div, (cl K).1, (cl K).2]
  field_simp

/-- **The average over the records of a trajectory** (`thm:clean-general`(ii), second part). For all large `K` the mean of `f` over the `K` records of a trajectory
of the stationary chain is `E_π f + h² (⟨a_S, f⟩ - (S⁴/180) E[(a₀ + φ) X⁴ f])` up to `C S⁶ h²`. -/
theorem average (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (hL : Gx 6 L) (hl : Scheme L l) : ∃ S₀, 0 < S₀ ∧ S₀ ≤ 1 ∧ ∀ a₀ : E → ℝ, Lim L l a₀ →
    ∀ f : E → ℝ, Gx 6 f → ∃ C : ℝ, ∀ S, 0 < S → S ≤ S₀ → ∀ a, Sol L l S a →
      ∀ μ : ℕ → Measure E, (∀ᶠ K : ℕ in atTop, IsProbabilityMeasure (μ K) ∧ Tk L l S K ∘ₘ μ K = μ K) → ∀ᶠ K : ℕ in atTop,
        |(∑ k ∈ Finset.range K, ∫ x, ∫ y, f y ∂Tk L l ((k + 1 : ℕ) * (S / K)) (k + 1) x ∂μ K) / K - ∫ y, f y ∂pos L -
          (S / K) ^ 2 * (∫ x, a x * f x ∂pos L - S ^ 4 / 180 * ∫ z, (a₀ z.1 + ph L l z) * Xk L (fun p => f p.1) 4 z ∂rho L)| ≤ C * S ^ 6 * (S / K) ^ 2 := by
  obtain ⟨S₁, S10, S11, H⟩ := poisson h hD hl
  obtain ⟨c, S₂, S20, G⟩ := short h hD
  refine ⟨min S₁ S₂, lt_min S10 S20, (min_le_left _ _).trans S11, fun a₀ h0 f hf => ?_⟩
  obtain ⟨C, C0, HC⟩ := along h hD hL G h0 hf
  have ef : Eg f := eg_of hf
  obtain ⟨cf, A, B, A0, B0, hA⟩ := id ef
  refine ⟨C + 2, fun S S0 Sm a s μ hμ => ?_⟩
  have S1 : S ≤ 1 := (Sm.trans (min_le_left _ _)).trans S11
  obtain ⟨a', s', ua, -, HR⟩ := H S S0 (Sm.trans (min_le_left _ _))
  have e := ua a s
  subst e
  have HC := HC S S0 (Sm.trans (min_le_right _ _)) a s
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = ∫ z, (a₀ z.1 + ph L l z) * Xk L (fun p => f p.1) 4 z ∂rho L := ⟨_, rfl⟩
  obtain ⟨I, hI⟩ : ∃ I, I = ∫ x, a x * f x ∂pos L := ⟨_, rfl⟩
  simp only [← hQ, ← hI] at HC ⊢
  have AA : 0 < A + 1 := by linarith
  have R := HR μ hμ (B + 1) (by linarith) (S ^ 6 / (A + 1)) (by positivity)
  have P : ∀ᶠ K : ℕ in atTop, |(∑ k ∈ Finset.range K, (((k + 1 : ℕ) / K : ℝ) ^ 4 - ((k + 1 : ℕ) / K : ℝ) ^ 2)) / K - -(2 / 15)| ≤ S ^ 2 / (|Q| + 1) :=
    (tendsto_iff_norm_sub_tendsto_zero.mp powers).eventually (ge_mem_nhds (show 0 < S ^ 2 / (|Q| + 1) by positivity))
  filter_upwards [R, P, ev_step (S := S)] with K r p hK
  obtain ⟨K1, KS⟩ := hK
  have K0 : (0 : ℝ) < K := by exact_mod_cast K1
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = (S / (K:ℝ)) ^ 2 := ⟨_, rfl⟩
  have κ0 : 0 < κ := by rw [hκ]; positivity
  rw [← hκ] at r ⊢
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℝ, F = fun k => ∫ x, ∫ y, f y ∂Tk L l ((k + 1 : ℕ) * (S / K)) (k + 1) x ∂μ K := ⟨_, rfl⟩
  obtain ⟨p0, hp0⟩ : ∃ p0, p0 = ∫ y, f y ∂pos L := ⟨_, rfl⟩
  -- one record
  have one : ∀ k ∈ Finset.range K, |F k - (p0 + κ * (I + S ^ 4 * Q / 24 * (((k + 1 : ℕ) / K : ℝ) ^ 4 - ((k + 1 : ℕ) / K : ℝ) ^ 2)))| ≤ κ * ((C + 1) * S ^ 6) := fun k hk => by
    have hk' : k + 1 ≤ K := Finset.mem_range.mp hk
    obtain ⟨T0, TS⟩ := rec_len S0 K1 hk'
    have r1 := r (k + 1) hk' (fun x => (A + 1)⁻¹ * f x) (cf.measurable.const_mul _) fun x => by
      rw [abs_mul, abs_of_pos (inv_pos.mpr AA), inv_mul_le_iff₀ AA]
      refine (eg_wt A0 hA (show B ≤ B + 1 by linarith) x).trans ?_
      have := wt_pos (B + 1) x
      gcongr; linarith
    have q1 := HC _ T0 TS
    rw [← rec_pair h hD s.eg ef, ← hI] at q1
    have m1 : ∀ g : E → ℝ, ∫ x, g x * ((A + 1)⁻¹ * f x) ∂pos L = (A + 1)⁻¹ * ∫ x, g x * f x ∂pos L := fun g => by
      rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun x => by simp only; ring)
    simp only [integral_const_mul, m1] at r1
    have r2 : |F k - p0 - κ * ∫ x, rl L l a ((k + 1 : ℕ) * (S / K)) x * f x ∂pos L| ≤ S ^ 6 * κ := by
      have e : (A + 1)⁻¹ * (F k) - (A + 1)⁻¹ * p0 - κ * ((A + 1)⁻¹ * ∫ x, rl L l a ((k + 1 : ℕ) * (S / K)) x * f x ∂pos L) =
          (A + 1)⁻¹ * (F k - p0 - κ * ∫ x, rl L l a ((k + 1 : ℕ) * (S / K)) x * f x ∂pos L) := by ring
      rw [hF, hp0] at e ⊢
      simp only at e ⊢
      rw [e, abs_mul, abs_of_pos (inv_pos.mpr AA), inv_mul_le_iff₀ AA] at r1
      refine r1.trans (le_of_eq ?_)
      field_simp
    obtain ⟨J, hJ⟩ : ∃ J, J = ∫ x, rl L l a ((k + 1 : ℕ) * (S / K)) x * f x ∂pos L := ⟨_, rfl⟩
    rw [← hJ] at r2 q1
    obtain ⟨T, hT⟩ : ∃ T, T = ((k + 1 : ℕ) : ℝ) * (S / K) := ⟨_, rfl⟩
    rw [← hT] at q1 T0 TS
    have pT : T ^ 2 * (T ^ 2 - S ^ 2) / 24 * Q = S ^ 4 * Q / 24 * (((k + 1 : ℕ) / K : ℝ) ^ 4 - ((k + 1 : ℕ) / K : ℝ) ^ 2) := by rw [hT]; field_simp
    rw [pT] at q1
    have q2 : C * (T ^ 2 * S ^ 4) ≤ C * S ^ 6 := by
      have : T ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ T0 TS 2
      calc C * (T ^ 2 * S ^ 4) ≤ C * (S ^ 2 * S ^ 4) := by gcongr
        _ = _ := by ring
    obtain ⟨V, hV⟩ : ∃ V, V = S ^ 4 * Q / 24 * (((k + 1 : ℕ) / K : ℝ) ^ 4 - ((k + 1 : ℕ) / K : ℝ) ^ 2) := ⟨_, rfl⟩
    rw [← hV] at q1 ⊢
    have e : F k - (p0 + κ * (I + V)) = (F k - p0 - κ * J) + κ * (J - I - V) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul κ, abs_of_pos κ0]
    have := mul_le_mul_of_nonneg_left (q1.trans q2) κ0.le
    linarith
  -- the average
  obtain ⟨W, hW⟩ : ∃ W, W = (∑ k ∈ Finset.range K, (((k + 1 : ℕ) / K : ℝ) ^ 4 - ((k + 1 : ℕ) / K : ℝ) ^ 2)) / K := ⟨_, rfl⟩
  rw [← hW] at p
  have av : |(∑ k ∈ Finset.range K, F k) / K - (p0 + κ * (I + S ^ 4 * Q / 24 * W))| ≤ κ * ((C + 1) * S ^ 6) := by
    have e : (∑ k ∈ Finset.range K, F k) / K - (p0 + κ * (I + S ^ 4 * Q / 24 * W)) =
        (∑ k ∈ Finset.range K, (F k - (p0 + κ * (I + S ^ 4 * Q / 24 * (((k + 1 : ℕ) / K : ℝ) ^ 4 - ((k + 1 : ℕ) / K : ℝ) ^ 2))))) / K := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, hW]
      field_simp
    rw [e, abs_div, abs_of_pos K0, div_le_iff₀ K0]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum one).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have w : |S ^ 4 * Q / 24 * W - -(S ^ 4 / 180 * Q)| ≤ S ^ 6 := by
    have e : S ^ 4 * Q / 24 * W - -(S ^ 4 / 180 * Q) = S ^ 4 / 24 * Q * (W - -(2 / 15)) := by ring
    rw [e, abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ S ^ 4 / 24 by positivity)]
    calc S ^ 4 / 24 * |Q| * |W - -(2 / 15)| ≤ S ^ 4 / 1 * (|Q| + 1) * (S ^ 2 / (|Q| + 1)) := by gcongr <;> linarith
      _ = S ^ 6 := by field_simp
  change |(∑ k ∈ Finset.range K, ∫ x, ∫ y, f y ∂Tk L l ((k + 1 : ℕ) * (S / K)) (k + 1) x ∂μ K) / K - ∫ y, f y ∂pos L - κ * (I - S ^ 4 / 180 * Q)| ≤ _
  have e0 : ∑ k ∈ Finset.range K, ∫ x, ∫ y, f y ∂Tk L l ((k + 1 : ℕ) * (S / K)) (k + 1) x ∂μ K = ∑ k ∈ Finset.range K, F k := by rw [hF]
  rw [e0, ← hp0]
  have e : (∑ k ∈ Finset.range K, F k) / K - p0 - κ * (I - S ^ 4 / 180 * Q) =
      ((∑ k ∈ Finset.range K, F k) / K - (p0 + κ * (I + S ^ 4 * Q / 24 * W))) + κ * (S ^ 4 * Q / 24 * W - -(S ^ 4 / 180 * Q)) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul κ, abs_of_pos κ0]
  have := mul_le_mul_of_nonneg_left w κ0.le
  linarith

end RTS.GapPoisson
