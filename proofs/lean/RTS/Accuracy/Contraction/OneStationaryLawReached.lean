import RTS.Accuracy.Contraction.CoupledChainsLaw

/-!
# One stationary law, reached from every start (paper: `thm:contraction`)

`F (z, ω)` is one step of the chain. `V` has a drift towards bounded sets and the cost `G` of a pair of coupled
copies shrinks by the factor `ρ`.
-/

open MeasureTheory Measure ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace RTS.RateStationary

open RandomStep RateTransport

variable {Z Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Z × Ω → Z}

/-- Integrals against a composed law. -/
theorem int_comp (P : Kernel Z Z) [IsMarkovKernel P] (a : Measure Z) [IsProbabilityMeasure a] {f : Z → ℝ}
    (hf : Integrable f (P ∘ₘ a)) : ∫ y, f y ∂(P ∘ₘ a) = ∫ z, ∫ y, f y ∂P z ∂a := by
  rw [Measure.comp_eq_comp_const_apply] at hf ⊢
  rw [Kernel.integral_comp hf, Kernel.const_apply]

/-- The mean of `V` after `n` steps. -/
theorem drift_pow {P : Kernel Z Z} [IsMarkovKernel P] {V : Z → ℝ} (mV : Measurable V) (V0 : ∀ z, 0 ≤ V z) {r C : ℝ}
    (r0 : 0 ≤ r) (r1 : r < 1) (C0 : 0 ≤ C)
    (drift : ∀ z, ∫⁻ w, ENNReal.ofReal (V w) ∂P z ≤ ENNReal.ofReal (r * V z + C)) (n : ℕ) (z : Z) :
    ∫⁻ w, ENNReal.ofReal (V w) ∂(P ^ n) z ≤ ENNReal.ofReal (r ^ n * V z + C * (1 - r ^ n) / (1 - r)) := by
  have mv : Measurable fun w => ENNReal.ofReal (V w) := mV.ennreal_ofReal
  have d0 : 0 < 1 - r := by linarith
  have q : ∀ n : ℕ, 0 ≤ C * (1 - r ^ n) / (1 - r) := fun n => by
    have : r ^ n ≤ 1 := pow_le_one₀ r0 r1.le
    have : 0 ≤ 1 - r ^ n := by linarith
    positivity
  induction n generalizing z with
  | zero => rw [lint_pow_zero _ mv]; simp
  | succ n ih =>
    have rn : 0 ≤ r ^ n := pow_nonneg r0 n
    rw [lint_pow_succ _ _ mv]
    calc _ ≤ ∫⁻ w, (ENNReal.ofReal (r ^ n) * ENNReal.ofReal (V w) + ENNReal.ofReal (C * (1 - r ^ n) / (1 - r))) ∂P z :=
          lintegral_mono fun w => (ih w).trans (by
            rw [← ENNReal.ofReal_mul rn, ← ENNReal.ofReal_add (mul_nonneg rn (V0 w)) (q n)])
      _ = ENNReal.ofReal (r ^ n) * ∫⁻ w, ENNReal.ofReal (V w) ∂P z + ENNReal.ofReal (C * (1 - r ^ n) / (1 - r)) := by
          rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ mv, lintegral_const, measure_univ, mul_one]
      _ ≤ ENNReal.ofReal (r ^ n) * ENNReal.ofReal (r * V z + C) + ENNReal.ofReal (C * (1 - r ^ n) / (1 - r)) := by
          gcongr; exact drift z
      _ = _ := by
          have : 0 ≤ r * V z + C := add_nonneg (mul_nonneg r0 (V0 z)) C0
          rw [← ENNReal.ofReal_mul rn, ← ENNReal.ofReal_add (mul_nonneg rn this) (q n)]
          congr 1; field_simp; ring

theorem inv_pow {P : Kernel Z Z} {π : Measure Z} (h : P ∘ₘ π = π) (n : ℕ) : (P ^ n : Kernel Z Z) ∘ₘ π = π := by
  induction n with
  | zero => rw [pow_zero]; exact Measure.id_comp
  | succ n ih =>
    rw [pow_succ]
    have : ((P ^ n * P : Kernel Z Z)) ∘ₘ π = (P ^ n : Kernel Z Z) ∘ₘ (P ∘ₘ π) := Measure.comp_assoc.symm
    rw [this, h, ih]

variable [NormedAddCommGroup Z] [BorelSpace Z] [SecondCountableTopology Z] [ProperSpace Z]

/-- **Existence, uniqueness and convergence.** The mean of `V` under the stationary law is at most
`C / (1 - r)`, and after `n` steps from `z` the transport cost to the stationary law is at most `ρⁿ` times a
constant that depends on `z`. The condition `Gd` says that a small cost means a small distance. -/
theorem stationary (hF : Measurable F) (cF : ∀ ω, Continuous fun z => F (z, ω)) {V : Z → ℝ} (cV : Continuous V)
    (V0 : ∀ z, 0 ≤ V z) (Vc : ∀ R, ∃ r, ∀ z, V z ≤ R → ‖z‖ ≤ r) {r C : ℝ} (r0 : 0 ≤ r) (r1 : r < 1) (C0 : 0 ≤ C)
    (drift : ∀ z, ∫⁻ w, ENNReal.ofReal (V w) ∂rk μ F z ≤ ENNReal.ofReal (r * V z + C))
    {G : Z × Z → ℝ≥0∞} (mG : Measurable G)
    (Gd : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ p, ‖p.1 - p.2‖ₑ ≤ ENNReal.ofReal ε + K * G p) {ρ : ℝ≥0∞} (ρ1 : ρ < 1)
    (hG : ∀ p, ∫⁻ q, G q ∂rk μ (twin F) p ≤ ρ * G p) {A : Z → ℝ≥0∞} (hA : ∀ z, A z ≠ ⊤)
    (GV : ∀ w z, G (w, z) ≤ ENNReal.ofReal (V w + 1) * A z) :
    ∃ π : Measure Z, IsProbabilityMeasure π ∧ rk μ F ∘ₘ π = π ∧
      ∫⁻ w, ENNReal.ofReal (V w) ∂π ≤ ENNReal.ofReal (C / (1 - r)) ∧
      (∀ π' : Measure Z, IsProbabilityMeasure π' → rk μ F ∘ₘ π' = π' → π' = π) ∧
      ∀ z n, ∃ Q ∈ Cpl π ((rk μ F ^ n) z), ∫⁻ p, G p ∂Q ≤ ρ ^ n * (ENNReal.ofReal (C / (1 - r) + 1) * A z) := by
  have mk : IsMarkovKernel (rk μ F) := rk_markov hF
  have mkn : ∀ n, IsMarkovKernel (rk μ F ^ n) := pow_markov _
  have mv : Measurable fun w => ENNReal.ofReal (V w) := cV.measurable.ennreal_ofReal
  have mv1 : Measurable fun w => ENNReal.ofReal (V w + 1) := (cV.measurable.add_const 1).ennreal_ofReal
  have d0 : 0 < 1 - r := by linarith
  have mom := drift_pow cV.measurable V0 r0 r1 C0 drift
  have rn1 : ∀ n : ℕ, r ^ n ≤ 1 := fun n => pow_le_one₀ r0 r1.le
  have mom' : ∀ n z, ∫⁻ w, ENNReal.ofReal (V w) ∂(rk μ F ^ n) z ≤ ENNReal.ofReal (r ^ n * V z + C / (1 - r)) :=
    fun n z => (mom n z).trans (ENNReal.ofReal_le_ofReal (by
      gcongr; have := pow_nonneg r0 n; nlinarith))
  -- the means of `V + 1`
  have one : ∀ (a : Measure Z) [IsProbabilityMeasure a] (B : ℝ), 0 ≤ B → ∫⁻ w, ENNReal.ofReal (V w) ∂a ≤ ENNReal.ofReal B →
      ∫⁻ w, ENNReal.ofReal (V w + 1) ∂a ≤ ENNReal.ofReal (B + 1) := fun a _ B B0 h => by
    have : ∀ w, ENNReal.ofReal (V w + 1) = ENNReal.ofReal (V w) + 1 := fun w => by
      rw [ENNReal.ofReal_add (V0 w) zero_le_one, ENNReal.ofReal_one]
    simp only [this]
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
      ENNReal.ofReal_add B0 zero_le_one, ENNReal.ofReal_one]
    gcongr
  -- the coupling started from a law and a point
  have cpl : ∀ (a : Measure Z) [IsProbabilityMeasure a] (B : ℝ), 0 ≤ B → ∫⁻ w, ENNReal.ofReal (V w) ∂a ≤ ENNReal.ofReal B →
      ∀ z n, ∃ Q ∈ Cpl ((rk μ F ^ n : Kernel Z Z) ∘ₘ a) ((rk μ F ^ n) z),
        ∫⁻ p, G p ∂Q ≤ ρ ^ n * (ENNReal.ofReal (B + 1) * A z) := fun a _ B B0 h z n => by
    have m : Measurable fun w : Z => (w, z) := measurable_prodMk_right
    have hQ : a.map (fun w => (w, z)) ∈ Cpl a (dirac z) := by
      constructor
      · rw [Measure.map_map measurable_fst m]; exact Measure.map_id
      · rw [Measure.map_map measurable_snd m]
        have : (Prod.snd ∘ fun w : Z => (w, z)) = fun _ => z := rfl
        rw [this, Measure.map_const, measure_univ, one_smul]
    refine ⟨(rk μ (twin F) ^ n : Kernel (Z × Z) (Z × Z)) ∘ₘ a.map (fun w => (w, z)), ?_,
      (cost_cpl_pow mG hG n _).trans ?_⟩
    · have := cpl_pow (μ := μ) hF hQ n
      rwa [Measure.dirac_bind (Kernel.measurable _)] at this
    · gcongr
      rw [lintegral_map mG m]
      calc _ ≤ ∫⁻ w, ENNReal.ofReal (V w + 1) * A z ∂a := lintegral_mono fun w => GV w z
        _ = (∫⁻ w, ENNReal.ofReal (V w + 1) ∂a) * A z := lintegral_mul_const _ mv1
        _ ≤ _ := by gcongr; exact one a B B0 h
  -- Lipschitz functions along a sequence of couplings
  have lipb : ∀ {a b : ℕ → Measure Z} (_ : ∀ n, IsProbabilityMeasure (a n)) (_ : ∀ n, IsProbabilityMeasure (b n)) {K : ℝ≥0∞}, K ≠ ⊤ →
      (∀ n, ∃ Q ∈ Cpl (a n) (b n), ∫⁻ p, G p ∂Q ≤ ρ ^ n * K) → ∀ {f : Z → ℝ} {L : ℝ≥0}, LipschitzWith L f →
        (∃ C : ℝ, ∀ x y, dist (f x) (f y) ≤ C) → Tendsto (fun n => ∫ y, f y ∂a n - ∫ y, f y ∂b n) atTop (𝓝 0) := by
    intro a b pa pb K hK hQ f L Lf ⟨D, hD⟩
    have bd : ∀ (a : Measure Z) [IsProbabilityMeasure a], Integrable f a := fun a _ => by
      refine Integrable.of_bound Lf.continuous.aestronglyMeasurable (|f 0| + D) (.of_forall fun x => ?_)
      have := hD x 0
      rw [Real.dist_eq] at this
      rw [Real.norm_eq_abs]
      calc |f x| = |(f x - f 0) + f 0| := by ring_nf
        _ ≤ |f x - f 0| + |f 0| := abs_add_le _ _
        _ ≤ _ := by linarith
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = ε / (2 * ((L : ℝ) + 1)) := ⟨_, rfl⟩
    have L1 : 0 < (L : ℝ) + 1 := by have := L.2; positivity
    have δ0 : 0 < δ := by rw [hδ]; positivity
    obtain ⟨K', K1, hK'⟩ := Gd δ δ0
    have h1 : Tendsto (fun n : ℕ => ρ ^ n * (K * K')) atTop (𝓝 (0 * (K * K'))) :=
      ENNReal.Tendsto.mul_const (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one ρ1) (.inr (ENNReal.mul_ne_top hK K1))
    rw [zero_mul] at h1
    obtain ⟨N, hN⟩ := eventually_atTop.mp (h1.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr δ0)))
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨Q, hQ, hc⟩ := hQ n
    have pQ := cpl_prob hQ
    have b1 : ∫⁻ p, ‖p.1 - p.2‖ₑ ∂Q ≤ ENNReal.ofReal (2 * δ) := by
      calc _ ≤ ∫⁻ p, (ENNReal.ofReal δ + K' * G p) ∂Q := lintegral_mono hK'
        _ = ENNReal.ofReal δ + K' * ∫⁻ p, G p ∂Q := by
            rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, lintegral_const_mul _ mG]
        _ ≤ ENNReal.ofReal δ + K' * (ρ ^ n * K) := by gcongr
        _ ≤ ENNReal.ofReal δ + ENNReal.ofReal δ := by
            gcongr
            have := (hN n hn).le
            rwa [show K' * (ρ ^ n * K) = ρ ^ n * (K * K') by ring]
        _ = _ := by rw [← ENNReal.ofReal_add δ0.le δ0.le]; congr 1; ring
    have b2 := lip_cpl1 hQ L.2 (fun x y => by
      have := Lf.dist_le_mul x y
      rwa [Real.dist_eq, dist_eq_norm] at this) Lf.continuous (bd (a n)) (bd (b n)) (by positivity) b1
    rw [Real.dist_eq, sub_zero]
    refine b2.trans_lt ?_
    have e : ((L : ℝ) + 1) * (2 * δ) = ε := by rw [hδ]; field_simp
    have e' : ((L : ℝ) + 1) * (2 * δ) = L * (2 * δ) + 2 * δ := by ring
    show (L : ℝ) * (2 * δ) < ε
    linarith
  -- the laws of the chain started at `0`
  let m : ℕ → Measure Z := fun n => (rk μ F ^ n) 0
  have pm : ∀ n, IsProbabilityMeasure (m n) := fun n => (mkn n).isProbabilityMeasure 0
  let W : ℕ → ProbabilityMeasure Z := fun n => ⟨m n, pm n⟩
  have B0 : 0 ≤ V 0 + C / (1 - r) := add_nonneg (V0 0) (by positivity)
  have mb : ∀ n, ∫⁻ w, ENNReal.ofReal (V w) ∂m n ≤ ENNReal.ofReal (V 0 + C / (1 - r)) := fun n =>
    (mom' n 0).trans (ENNReal.ofReal_le_ofReal (by have := rn1 n; have := V0 0; nlinarith))
  have tight : IsTightMeasureSet {((μ : ProbabilityMeasure Z) : Measure Z) | μ ∈ Set.range W} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt (ENNReal.div_ne_top (ENNReal.ofReal_ne_top (r := V 0 + C / (1 - r))) hε.ne')
    have N0 : (N : ℝ≥0∞) ≠ 0 := (lt_of_le_of_lt zero_le hN).ne'
    obtain ⟨R, hR⟩ := Vc N
    refine ⟨Metric.closedBall 0 R, isCompact_closedBall _ _, ?_⟩
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    have sub : (Metric.closedBall (0 : Z) R)ᶜ ⊆ {w | (N : ℝ≥0∞) ≤ ENNReal.ofReal (V w)} := fun w hw => by
      have hw : R < ‖w‖ := by simpa using hw
      show (N : ℝ≥0∞) ≤ _
      rw [← ENNReal.ofReal_natCast]
      refine ENNReal.ofReal_le_ofReal ?_
      by_contra h
      exact absurd (hR w (not_le.mp h).le) (not_le.mpr hw)
    calc m n _ ≤ m n {w | (N : ℝ≥0∞) ≤ ENNReal.ofReal (V w)} := measure_mono sub
      _ ≤ (∫⁻ w, ENNReal.ofReal (V w) ∂m n) / N := meas_ge_le_lintegral_div mv.aemeasurable N0 (ENNReal.natCast_ne_top _)
      _ ≤ ENNReal.ofReal (V 0 + C / (1 - r)) / N := by gcongr; exact mb n
      _ ≤ ε := by
          rw [ENNReal.div_le_iff N0 (ENNReal.natCast_ne_top _), mul_comm]
          exact (ENNReal.div_le_iff_le_mul (.inl hε.ne') (.inr N0)).mp hN.le
  obtain ⟨π, -, lim⟩ := (isCompact_closure_of_isTightMeasureSet tight).ultrafilter_le_nhds
    ((hyperfilter ℕ).map W) (by
      rw [le_principal_iff]
      exact Filter.mem_of_superset (Filter.range_mem_map) subset_closure)
  have lim : Tendsto W (hyperfilter ℕ : Filter ℕ) (𝓝 π) := lim
  have hy : (hyperfilter ℕ : Filter ℕ) ≤ atTop := by
    rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite
  have li : ∀ f : Z →ᵇ ℝ, Tendsto (fun n => ∫ w, f w ∂m n) (hyperfilter ℕ : Filter ℕ) (𝓝 (∫ w, f w ∂(π : Measure Z))) :=
    fun f => ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp lim f
  -- the chain acts on bounded continuous functions
  have act : ∀ (a : Measure Z) [IsProbabilityMeasure a] (f : Z →ᵇ ℝ),
      ∫ w, f w ∂(rk μ F ∘ₘ a) = ∫ z, ∫ ω, f (F (z, ω)) ∂μ ∂a := fun a _ f => by
    rw [int_comp _ _ (f.integrable _)]
    exact integral_congr_ae (.of_forall fun z => int_rk hF f.continuous.measurable z)
  let Pf : (Z →ᵇ ℝ) → Z →ᵇ ℝ := fun f => BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z => ∫ ω, f (F (z, ω)) ∂μ)
    (continuous_of_dominated (fun z => (f.continuous.measurable.comp (hF.comp measurable_prodMk_left)).aestronglyMeasurable)
      (fun z => .of_forall fun ω => f.norm_coe_le_norm _) (integrable_const ‖f‖)
      (.of_forall fun ω => f.continuous.comp (cF ω))) ‖f‖
    (fun z => by simpa using norm_integral_le_of_norm_le_const (μ := μ) (.of_forall fun ω => f.norm_coe_le_norm (F (z, ω))))
  have ms : ∀ n, m (n + 1) = rk μ F ∘ₘ m n := fun n => by
    refine Measure.ext_of_lintegral _ fun f mf => ?_
    rw [lint_comp _ _ mf]
    show ∫⁻ y, f y ∂(rk μ F ^ (n + 1)) 0 = _
    rw [pow_succ']; exact Kernel.lintegral_comp _ _ _ mf
  -- consecutive laws are close
  have near : ∀ {f : Z → ℝ} {L : ℝ≥0}, LipschitzWith L f → (∃ C : ℝ, ∀ x y, dist (f x) (f y) ≤ C) →
      Tendsto (fun n => ∫ w, f w ∂m (n + 1) - ∫ w, f w ∂m n) atTop (𝓝 0) := by
    intro f L Lf hD
    have K : ENNReal.ofReal (V 0 + C / (1 - r) + 1) * A 0 ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hA 0)
    refine lipb (fun n => pm (n + 1)) pm K (fun n => ?_) Lf hD
    obtain ⟨Q, hQ, hc⟩ := cpl (m 1) _ B0 (mb 1) 0 n
    refine ⟨Q, ?_, hc⟩
    have : m (n + 1) = (rk μ F ^ n : Kernel Z Z) ∘ₘ m 1 := by
      refine Measure.ext_of_lintegral _ fun f mf => ?_
      rw [lint_comp _ _ mf]
      show ∫⁻ y, f y ∂(rk μ F ^ (n + 1)) 0 = ∫⁻ z, ∫⁻ y, f y ∂(rk μ F ^ n) z ∂(rk μ F ^ 1) 0
      rw [lint_pow_succ _ _ mf, pow_one]
    rwa [this]
  have inv : rk μ F ∘ₘ (π : Measure Z) = π := by
    refine eq_of_lip fun f hD ⟨L, Lf⟩ => ?_
    obtain ⟨D, hD'⟩ := hD
    let g : Z →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨f, Lf.continuous⟩ D hD'
    have e1 := act (π : Measure Z) g
    have l1 := li (Pf g)
    have l2 := li g
    have l3 := (near Lf ⟨D, hD'⟩).mono_left hy
    have e2 : ∀ n, ∫ w, Pf g w ∂m n = ∫ w, f w ∂m (n + 1) := fun n => by
      rw [ms]; exact (act (m n) g).symm
    simp only [e2] at l1
    have := tendsto_nhds_unique (l1.sub l2) l3
    show ∫ y, g y ∂(rk μ F ∘ₘ (π : Measure Z)) = ∫ y, g y ∂(π : Measure Z)
    rw [e1]
    exact sub_eq_zero.mp this
  -- the mean of `V`
  have Cr : 0 ≤ C / (1 - r) := by positivity
  have Vm : ∫⁻ w, ENNReal.ofReal (V w) ∂(π : Measure Z) ≤ ENNReal.ofReal (C / (1 - r)) := by
    have tr : ∀ N : ℕ, ∫⁻ w, ENNReal.ofReal (min (V w) N) ∂(π : Measure Z) ≤ ENNReal.ofReal (C / (1 - r)) := fun N => by
      have cN : Continuous fun w => min (V w) (N : ℝ) := cV.min continuous_const
      have n0 : ∀ w, 0 ≤ min (V w) (N : ℝ) := fun w => le_min (V0 w) N.cast_nonneg
      let g : Z →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun w => min (V w) (N : ℝ)) cN N fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg (n0 w)]; exact min_le_right _ _
      have b : ∀ n, ∫ w, g w ∂m n ≤ r ^ n * V 0 + C / (1 - r) := fun n => by
        have p0 : 0 ≤ r ^ n * V 0 + C / (1 - r) := add_nonneg (mul_nonneg (pow_nonneg r0 n) (V0 0)) Cr
        have e : ∫ w, g w ∂m n = (∫⁻ w, ENNReal.ofReal (min (V w) (N : ℝ)) ∂m n).toReal :=
          integral_eq_lintegral_of_nonneg_ae (.of_forall n0) cN.aestronglyMeasurable
        rw [e]
        refine ENNReal.toReal_le_of_le_ofReal p0 (le_trans (lintegral_mono fun w => ?_) (mom' n 0))
        exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
      have l4 : Tendsto (fun n : ℕ => r ^ n * V 0 + C / (1 - r)) (hyperfilter ℕ : Filter ℕ) (𝓝 (0 * V 0 + C / (1 - r))) :=
        (((tendsto_pow_atTop_nhds_zero_of_lt_one r0 r1).mul_const _).add_const _).mono_left hy
      have := le_of_tendsto_of_tendsto' (li g) l4 b
      rw [zero_mul, zero_add] at this
      have e : ENNReal.ofReal (∫ w, g w ∂(π : Measure Z)) = ∫⁻ w, ENNReal.ofReal (min (V w) (N : ℝ)) ∂(π : Measure Z) :=
        ofReal_integral_eq_lintegral_ofReal (g.integrable _) (.of_forall n0)
      rw [← e]
      exact ENNReal.ofReal_le_ofReal this
    have mono : Monotone fun (N : ℕ) (w : Z) => ENNReal.ofReal (min (V w) (N : ℝ)) := fun N N' h w =>
      ENNReal.ofReal_le_ofReal (min_le_min_left _ (by exact_mod_cast h))
    have sup : ∀ w, ⨆ N : ℕ, ENNReal.ofReal (min (V w) (N : ℝ)) = ENNReal.ofReal (V w) := fun w => by
      refine le_antisymm (iSup_le fun N => ENNReal.ofReal_le_ofReal (min_le_left _ _)) ?_
      obtain ⟨N, hN⟩ := exists_nat_ge (V w)
      exact le_iSup_of_le N (by rw [min_eq_left hN])
    calc _ = ∫⁻ w, ⨆ N : ℕ, ENNReal.ofReal (min (V w) (N : ℝ)) ∂(π : Measure Z) := by simp only [sup]
      _ = ⨆ N : ℕ, ∫⁻ w, ENNReal.ofReal (min (V w) (N : ℝ)) ∂(π : Measure Z) :=
          lintegral_iSup (fun N => (cV.min continuous_const).measurable.ennreal_ofReal) mono
      _ ≤ _ := iSup_le tr
  -- convergence from every start
  have conv : ∀ z n, ∃ Q ∈ Cpl (π : Measure Z) ((rk μ F ^ n) z),
      ∫⁻ p, G p ∂Q ≤ ρ ^ n * (ENNReal.ofReal (C / (1 - r) + 1) * A z) := fun z n => by
    have := cpl (π : Measure Z) _ Cr Vm z n
    rwa [inv_pow inv] at this
  refine ⟨π, inferInstance, inv, Vm, fun π' pπ inv' => ?_, conv⟩
  refine eq_of_lip fun f hD ⟨L, Lf⟩ => ?_
  obtain ⟨D, hD'⟩ := hD
  let g : Z →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨f, Lf.continuous⟩ D hD'
  have e : ∀ n, ∫ y, g y ∂π' = ∫ z, ∫ y, g y ∂(rk μ F ^ n) z ∂π' := fun n => by
    conv_lhs => rw [← inv_pow inv' n]
    exact int_comp _ _ (g.integrable _)
  have pt : ∀ z, Tendsto (fun n => ∫ y, g y ∂(rk μ F ^ n) z) atTop (𝓝 (∫ y, g y ∂(π : Measure Z))) := fun z => by
    have K : ENNReal.ofReal (C / (1 - r) + 1) * A z ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hA z)
    have := (lipb (fun _ => inferInstance) (fun n => (mkn n).isProbabilityMeasure z) K (conv z) Lf ⟨D, hD'⟩).const_sub
      (∫ y, g y ∂(π : Measure Z))
    simpa [g] using this
  have dom : Tendsto (fun n => ∫ z, ∫ y, g y ∂(rk μ F ^ n) z ∂π') atTop (𝓝 (∫ _, ∫ y, g y ∂(π : Measure Z) ∂π')) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖g‖) (fun n => ?_) (integrable_const _)
      (fun n => .of_forall fun z => ?_) (.of_forall pt)
    · exact (g.continuous.stronglyMeasurable.integral_kernel).aestronglyMeasurable
    · simpa using norm_integral_le_of_norm_le_const (μ := (rk μ F ^ n) z) (.of_forall fun y => g.norm_coe_le_norm y)
  simp only [← e] at dom
  have := tendsto_nhds_unique tendsto_const_nhds dom
  show ∫ y, g y ∂π' = ∫ y, g y ∂(π : Measure Z)
  rw [this, integral_const, probReal_univ, one_smul]

end RTS.RateStationary
