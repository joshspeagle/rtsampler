import RTS.Concentration.Coordinates.CoordinateSecondMoments
import RTS.Concentration.Coordinates.IndependentCopies

/-!
# The coordinates of the noisy chain in high dimension (paper: `thm:limit`(i), `ass:C`(iii), `prop:temperatures`)

`limit_of`: along any sequence of dimensions the joint law of finitely many coordinates `(√D x·e_j, √D u·e_j)` over finitely many
steps of the stationary chain converges weakly to the law of independent stationary copies of the chain `e:limitchain`. The
directions `e_j` are orthonormal with `Kᵀ e_j = s_j f_j`, so the copy number `j` has gradient noise scaled by `s_j`.
-/

open MeasureTheory Measure Real ProbabilityTheory Matrix Filter Topology
open scoped RealInnerProductSpace ENNReal

set_option linter.unusedSectionVars false

namespace RTS.CoordChain

open Sampler NoisyStep StepMoments StepDrift CoordNoise CoordProb CoordPath CoordWeak CoordInput CoordDrift CoordConcentration
  LimitLinear CoordStable CoordStep CoordMoment

section limitchain

variable {h σ T R s : ℝ}

/-- Two independent standard normal variables, the input of one step of the limit chain. -/
noncomputable def γ2 : Measure (Fin 2 → ℝ) := Measure.pi fun _ => gaussianReal 0 1

instance : IsProbabilityMeasure γ2 := by unfold γ2; infer_instance

/-- One step of `e:limitchain` for a coordinate with noise scale `s`, as a map of the state and the input. -/
noncomputable def nx (h σ T R s : ℝ) (p : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : Fin 2 → ℝ := next h σ T R s p.1 p.2

theorem measurable_nx : Measurable (nx h σ T R s) := by
  have e : nx h σ T R s = fun p => M h σ T R *ᵥ p.1 + N h σ T R s *ᵥ p.2 := funext fun p => next_eq _ _ _ _ _ _ _
  rw [e]
  exact ((Continuous.matrix_mulVec continuous_const continuous_fst).add
    (Continuous.matrix_mulVec continuous_const continuous_snd)).measurable

theorem nx_sub (z z' t : Fin 2 → ℝ) : nx h σ T R s (z, t) - nx h σ T R s (z', t) = M h σ T R *ᵥ (z - z') := by
  simp only [nx, next_eq, Matrix.mulVec_sub]; abel

theorem run_nx_sub (z z' : Fin 2 → ℝ) (t : ℕ → Fin 2 → ℝ) (m : ℕ) :
    run (nx h σ T R s) z t m - run (nx h σ T R s) z' t m = (M h σ T R ^ m) *ᵥ (z - z') := by
  induction m with
  | zero => rw [pow_zero, Matrix.one_mulVec]; rfl
  | succ m ih =>
    change nx h σ T R s (run (nx h σ T R s) z t m, t m) - nx h σ T R s (run (nx h σ T R s) z' t m, t m) = _
    rw [nx_sub, ih, Matrix.mulVec_mulVec, ← pow_succ']

/-- The chain on laws is the linear chain of `LinearLaw`. -/
theorem law_nx (l : Measure (Fin 2 → ℝ)) [IsProbabilityMeasure l] : law (nx h σ T R s) γ2 l =
    LinearLaw.step (LinearLaw.act (M h σ T R)) (LinearLaw.block ℝ (N h σ T R s)) l := by
  have ma : Measurable (LinearLaw.act (E := ℝ) (N h σ T R s)) := (LinearLaw.act (N h σ T R s)).continuous.measurable
  have e1 : l.prod (LinearLaw.block ℝ (N h σ T R s)) = (l.prod γ2).map (Prod.map id (LinearLaw.act (N h σ T R s))) := by
    rw [← Measure.map_prod_map _ _ measurable_id ma, Measure.map_id, LinearLaw.block, γ2, std_real]
  rw [LinearLaw.step, e1, Measure.map_map (by fun_prop) (measurable_id.prodMap ma), law]
  congr 1
  funext p
  funext i
  fin_cases i <;> simp [nx, next_eq, LinearLaw.act_apply, Matrix.mulVec, dotProduct]

/-- The stationary law of the limit chain is normal and unique. -/
theorem stat_nx_iff (hs : ∀ z ∈ spectrum ℂ ((M h σ T R).map ((↑) : ℝ → ℂ)), ‖z‖ < 1) {r : ℕ} {b : Matrix (Fin 2) (Fin r) ℝ}
    (hb : M h σ T R * (b * bᵀ) * (M h σ T R)ᵀ + N h σ T R s * (N h σ T R s)ᵀ = b * bᵀ) (l : Measure (Fin 2 → ℝ))
    [IsProbabilityMeasure l] : Stat (nx h σ T R s) γ2 l ↔ l = LinearLaw.block ℝ b := by
  rw [Stat, law_nx]
  exact LinearLaw.stationary_iff hs hb l

/-- The limit chain has a stationary law for every noise scale. -/
theorem exists_stat_nx (hs : ∀ z ∈ spectrum ℂ ((M h σ T R).map ((↑) : ℝ → ℂ)), ‖z‖ < 1) (s : ℝ) :
    ∃ (r : ℕ) (b : Matrix (Fin 2) (Fin r) ℝ), M h σ T R * (b * bᵀ) * (M h σ T R)ᵀ + N h σ T R s * (N h σ T R s)ᵀ = b * bᵀ ∧
      Stat (nx h σ T R s) γ2 (LinearLaw.block ℝ b) := by
  obtain ⟨r, b, hb⟩ := LinChainLimit.exists_stationary hs (N h σ T R s)
  exact ⟨r, b, hb, (stat_nx_iff hs hb _).mpr rfl⟩

end limitchain

section joint

variable {k : ℕ} {S Ω F Θ : Type*} [MeasurableSpace S] [MeasurableSpace Ω] [MeasurableSpace F] [MeasurableSpace Θ]

/-- The joint law of `k` observables at the times `0, …, n`. -/
noncomputable def joint (Φ : S × Ω → S) (a : Fin k → S → F) (N : Measure Ω) (μ : Measure S) [IsProbabilityMeasure N]
    [IsProbabilityMeasure μ] (n : ℕ) : ProbabilityMeasure (Fin k → Fin (n + 1) → F) :=
  ⟨(μ.prod (seqL N)).map fun p j m => a j (run Φ p.1 p.2 m), inferInstance⟩

/-- The law of `k` independent chains at the times `0, …, n`. Chain `j` moves by `g j` and starts from the law `l j`. -/
noncomputable def indep (g : Fin k → F × Θ → F) (κ : Measure Θ) (l : Fin k → Measure F) [IsProbabilityMeasure κ]
    [∀ j, IsProbabilityMeasure (l j)] (n : ℕ) : ProbabilityMeasure (Fin k → Fin (n + 1) → F) :=
  ⟨Measure.pi fun j => ((l j).prod (seqL κ)).map (path (g j) id n), inferInstance⟩

/-- Exchange of time and component. -/
def swap (n : ℕ) (x : Fin (n + 1) → Fin k → F) (j : Fin k) (m : Fin (n + 1)) : F := x m j

theorem measurable_swap' (n : ℕ) : Measurable (swap (k := k) (F := F) n) :=
  measurable_pi_iff.mpr fun j => measurable_pi_iff.mpr fun m => (measurable_pi_apply j).comp (measurable_pi_apply m)

theorem joint_eq {Φ : S × Ω → S} (hΦ : Measurable Φ) {a : Fin k → S → F} (ma : Measurable fun s j => a j s) (N : Measure Ω)
    (μ : Measure S) [IsProbabilityMeasure N] [IsProbabilityMeasure μ] (n : ℕ) :
    joint Φ a N μ n = (fdd hΦ ma N μ n).map (swap n) := by
  refine Subtype.ext ?_
  change _ = ((μ.prod (seqL N)).map (path Φ (fun s j => a j s) n)).map (swap n)
  rw [Measure.map_map (measurable_swap' n) (measurable_path hΦ ma n)]
  rfl

theorem indep_eq {g : Fin k → F × Θ → F} (mg : ∀ j, Measurable (g j)) (κ : Measure Θ) (l : Fin k → Measure F)
    [IsProbabilityMeasure κ]
    [∀ j, IsProbabilityMeasure (l j)] (n : ℕ) :
    indep g κ l n = (fdd (measurable_prodG mg) measurable_id (Measure.pi fun _ => κ) (Measure.pi l) n).map (swap n) := by
  refine Subtype.ext ?_
  change (Measure.pi fun j => ((l j).prod (seqL κ)).map (path (g j) id n)) =
    (((Measure.pi l).prod (seqL (Measure.pi fun _ => κ))).map (path (prodG g) id n)).map (swap n)
  rw [Measure.map_map (measurable_swap' n) (measurable_path (measurable_prodG mg) measurable_id n), ← paths_prod mg n]
  rfl

end joint

/-! ### The limit -/

theorem sq_le_exp (x : ℝ) : x ^ 2 ≤ 2 * exp |x| := by
  have := Real.pow_div_factorial_le_exp |x| (abs_nonneg x) 2
  rw [show ((Nat.factorial 2 : ℕ) : ℝ) = 2 by norm_num [Nat.factorial], div_le_iff₀ (by norm_num), sq_abs] at this
  linarith

section family

variable {h σ T R c : ℝ} {E : ℕ → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  [∀ i, FiniteDimensional ℝ (E i)] [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] {d κ ν : ℕ → ℝ}
  {K : ∀ i, E i →L[ℝ] E i} {μ : ∀ i, Measure (E i × Dir (E i))} [∀ i, IsProbabilityMeasure (μ i)]

theorem measurable_er {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {d κ ν : ℝ} {K : E →L[ℝ] E} {e : E} : Measurable (er h σ T R d κ ν K e) := by
  have m1 : Measurable fun q => co d e (stepK h σ d κ ν K q) := measurable_co.comp measurable_stepK
  have m2 : Measurable fun q : (E × Dir E) × (E × E) => lin h σ (c0 h σ T R) (co d e q.1) (inp K e q.2) := by
    simp only [lin_eq]
    have l1 : Measurable fun z : Fin 2 → ℝ => M h σ T R *ᵥ z :=
      (Continuous.matrix_mulVec (A := fun _ : Fin 2 → ℝ => M h σ T R) continuous_const continuous_id).measurable
    have l2 : Measurable fun z : Fin 2 → ℝ => N h σ T R 1 *ᵥ z :=
      (Continuous.matrix_mulVec (A := fun _ : Fin 2 → ℝ => N h σ T R 1) continuous_const continuous_id).measurable
    exact (l1.comp (measurable_co.comp measurable_fst)).add (l2.comp (measurable_inp.comp measurable_snd))
  exact (m1.sub m2).norm

/-- What is used of the laws of the states: moments of the radius and the deviation probabilities of the scalars. -/
structure Conc (R : ℝ) (B : ℝ) (d : ℕ → ℝ) (μ : ∀ i, Measure (E i × Dir (E i))) : Prop where
  mom : ∀ᶠ i in atTop, ∫⁻ s, ENNReal.ofReal ((1 + ‖s.1‖) ^ 4) ∂μ i ≤ ENNReal.ofReal B
  dev : ∀ η : ℝ, 0 < η → ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ᶠ i in atTop, μ i {s | η ≤ dist (obs s) (R, 0)} ≤ ENNReal.ofReal
    (C₁ * (1 / d i) ^ 6)

/-- One step of a coordinate follows the limit chain in probability when its second moments are bounded. -/
theorem er_small (h0 : 0 < h) (hσ : 0 < σ) (hT : 0 ≤ T) (hR : 0 < R) {B : ℝ} (B0 : 0 ≤ B)
    (P : ∀ i, Par (E i) h σ T (d i) (κ i) (ν i)) (hK : ∀ i, Nrm (K i) c) (hd : Tendsto d atTop atTop)
    (hν : Tendsto (fun i => ν i ^ 2 * d i ^ 2) atTop (𝓝 T)) (hC : Conc R B d μ) {e : ∀ i, E i} (he : ∀ i, ‖e i‖ = 1) {B₂ : ℝ}
    (B20 : 0 ≤ B₂) (hB : ∀ᶠ i in atTop, ∫⁻ s, ENNReal.ofReal (‖co (d i) (e i) s‖ ^ 2) ∂μ i ≤ ENNReal.ofReal B₂) :
    Small atTop (fun i => (μ i).prod (NL (E i))) fun i q => er h σ T R (d i) (κ i) (ν i) (K i) (e i) q := by
  refine small_of_lintegral two_ne_zero (fun i => measurable_er.norm.aemeasurable) ?_
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  rcases eq_or_ne δ ∞ with rfl | hδ'
  · exact .of_forall fun _ => le_top
  have δ0 : 0 < δ.toReal := ENNReal.toReal_pos hδ.ne' hδ'
  obtain ⟨ε, hε⟩ : ∃ ε, ε = δ.toReal / (B₂ + 1) := ⟨_, rfl⟩
  have ε0 : 0 < ε := by rw [hε]; positivity
  obtain ⟨η, η0, H⟩ := err_L2 h0 hσ hT hR c B0 ε0
  obtain ⟨C₁, C10, hC₁⟩ := hC.dev η η0
  obtain ⟨D₀, H⟩ := H C₁ C10
  have hν' : ∀ᶠ i in atTop, |ν i ^ 2 * d i ^ 2 - T| ≤ η := by
    filter_upwards [(Metric.tendsto_nhds.mp hν) η η0] with i hi
    rw [Real.dist_eq] at hi; exact hi.le
  filter_upwards [hC₁, hC.mom, hν', hd.eventually_ge_atTop D₀, hB] with i a1 a2 a3 a4 a5
  have b := H (E i) (d i) (κ i) (ν i) (K i) (P i) (hK i) a4 a3 (μ i) inferInstance a2 a1 (e i) (he i)
  have ab : ∀ q, ‖er h σ T R (d i) (κ i) (ν i) (K i) (e i) q‖ ^ 2 = er h σ T R (d i) (κ i) (ν i) (K i) (e i) q ^ 2 := fun q => by
    rw [Real.norm_eq_abs, sq_abs]
  simp only [ab]
  refine b.trans ((add_le_add_left (mul_le_mul_right a5 _) _).trans (le_of_eq ?_))
  rw [← ENNReal.ofReal_mul ε0.le, ← ENNReal.ofReal_add (by positivity) ε0.le, hε]
  conv_rhs => rw [← ENNReal.ofReal_toReal hδ']
  congr 1
  field_simp

/-- **The coordinates converge to independent stationary copies of the limit chain** (`thm:limit`(i)). -/
theorem limit_of (h0 : 0 < h) (hσ : 0 < σ) (hT : 0 ≤ T) (hR : 0 < R) (fix : Fl h σ T (R, 0) = (R, 0)) {B : ℝ} (B0 : 0 ≤ B)
    (P : ∀ i, Par (E i) h σ T (d i) (κ i) (ν i)) (hK : ∀ i, Nrm (K i) c) (hd : Tendsto d atTop atTop)
    (hν : Tendsto (fun i => ν i ^ 2 * d i ^ 2) atTop (𝓝 T)) (hC : Conc R B d μ)
    (hμ : ∀ i, Stat (stepK h σ (d i) (κ i) (ν i) (K i)) (NL (E i)) (μ i)) {k : ℕ} {e f : ∀ i, Fin k → E i}
    (he : ∀ i, Orthonormal ℝ (e i)) (hf : ∀ i, Orthonormal ℝ (f i)) {s : ℕ → Fin k → ℝ}
    (hs : ∀ i j, (K i).adjoint (e i j) = s i j • f i j) {s₀ : Fin k → ℝ} (hs₀ : ∀ j, Tendsto (fun i => s i j) atTop (𝓝 (s₀ j)))
    {l : Fin k → Measure (Fin 2 → ℝ)} [∀ j, IsProbabilityMeasure (l j)] (hl : ∀ j, Stat (nx h σ T R (s₀ j)) γ2 (l j)) (n : ℕ) :
    Tendsto (fun i => joint (stepK h σ (d i) (κ i) (ν i) (K i)) (fun j => co (d i) (e i j)) (NL (E i)) (μ i) n) atTop
      (𝓝 (indep (fun j => nx h σ T R (s₀ j)) γ2 l n)) := by
  have st := stable h0 hR hσ hT fix
  -- the second moments of the coordinates
  obtain ⟨η, η0, B₂, B20, H⟩ := second_moment h0 hσ hT hR fix c B0
  obtain ⟨C₁, C10, hC₁⟩ := hC.dev η η0
  obtain ⟨D₀, H⟩ := H C₁ C10
  have hν' : ∀ᶠ i in atTop, |ν i ^ 2 * d i ^ 2 - T| ≤ η := by
    filter_upwards [(Metric.tendsto_nhds.mp hν) η η0] with i hi
    rw [Real.dist_eq] at hi; exact hi.le
  have M2 : ∀ j, ∀ᶠ i in atTop, ∫⁻ s, ENNReal.ofReal (‖co (d i) (e i j) s‖ ^ 2) ∂μ i ≤ ENNReal.ofReal B₂ := fun j => by
    filter_upwards [hC₁, hC.mom, hν', hd.eventually_ge_atTop D₀] with i a1 a2 a3 a4
    exact H (E i) (d i) (κ i) (ν i) (K i) (P i) (hK i) a4 a3 (μ i) inferInstance (hμ i) a2 a1 (e i j) ((he i).1 j)
  have mg : ∀ j : Fin k, Measurable (nx h σ T R (s₀ j)) := fun j => measurable_nx
  have ma : ∀ i, Measurable fun (s : E i × Dir (E i)) (j : Fin k) => co (d i) (e i j) s := fun i =>
    measurable_pi_iff.mpr fun j => measurable_co
  have mθ : ∀ i, Measurable fun (ω : E i × E i) (j : Fin k) => (![⟪f i j, ω.1⟫, ⟪e i j, ω.2⟫] : Fin 2 → ℝ) := fun i =>
    measurable_pi_iff.mpr fun j => vec_meas (by fun_prop) (by fun_prop)
  have L := CoordWeak.limit (l := atTop) (Φ := fun i => stepK h σ (d i) (κ i) (ν i) (K i)) (N := fun i => NL (E i)) (μ := μ)
    (a := fun i s j => co (d i) (e i j) s) (θ := fun i ω j => ![⟪f i j, ω.1⟫, ⟪e i j, ω.2⟫])
    (G := prodG fun j => nx h σ T R (s₀ j)) (κ := Measure.pi fun _ : Fin k => γ2) (ν := Measure.pi l)
    (Λ := CoordStable.rate (M h σ T R) 1) (r := CoordStable.rate (M h σ T R)) (fun i => measurable_stepK) hμ
      (measurable_prodG mg)
    (fun z z' t => ?_) ma mθ (fun i => inputs_law (hf i) (he i)) ?_ ?_ (rate_tendsto st) (fun z z' t m => ?_) (stat_prod mg hl) n
  · have C := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ L (f := swap n)
      (continuous_pi fun j => continuous_pi fun m => (continuous_apply j).comp (continuous_apply m))
    rw [indep_eq mg]
    refine C.congr fun i => ?_
    exact (joint_eq measurable_stepK (ma i) _ _ n).symm
  · refine (pi_norm_le_iff_of_nonneg (mul_nonneg (CoordStable.rate_nonneg _ _) (norm_nonneg _))).mpr fun j => ?_
    change ‖nx h σ T R (s₀ j) (z j, t j) - nx h σ T R (s₀ j) (z' j, t j)‖ ≤ _
    rw [nx_sub]
    refine (mulVec_le' _ _).trans (mul_le_mul_of_nonneg_left ?_ (CoordStable.rate_nonneg _ _))
    exact norm_le_pi_norm (z - z') j
  · -- one step
    refine small_pi fun j => ?_
    have s1 := er_small h0 hσ hT hR B0 P hK hd hν hC (e := fun i => e i j) (fun i => (he i).1 j) B20 (M2 j)
    have t1 : Tight atTop (fun i => (μ i).prod (NL (E i))) fun i q => ⟪f i j, q.2.1⟫ := by
      refine tight_of_lintegral (B := ENNReal.ofReal 2 * ENNReal.ofReal (2 * exp (4 * 1)))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) (fun i => by fun_prop) (.of_forall fun i => ?_)
      have m1 : Measurable fun ζ : E i => ENNReal.ofReal (exp |⟪f i j, ζ⟫|) := by fun_prop
      refine le_trans (lintegral_mono (g := fun q => ENNReal.ofReal 2 * ENNReal.ofReal (exp |⟪f i j, q.2.1⟫|)) fun q => ?_) ?_
      · beta_reduce
        rw [← ENNReal.ofReal_mul (by norm_num), Real.norm_eq_abs, sq_abs]
        exact ENNReal.ofReal_le_ofReal (sq_le_exp _)
      · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine mul_le_mul_right ?_ _
        refine int_le (μ i) (NL (E i)) (f := fun q => ENNReal.ofReal (exp |⟪f i j, q.2.1⟫|)) (by fun_prop) fun s => ?_
        exact (int_fst m1).trans_le (exp_one_inner ((hf i).1 j))
    have d1 : Small atTop (fun i => (μ i).prod (NL (E i))) fun i _ => s i j - s₀ j :=
      small_det (by simpa using (hs₀ j).sub_const (s₀ j))
    have s2 := (d1.mul_tight t1).const_mul (CoordStable.rate (N h σ T R 1) 1)
    have s3 := (small_norm.mpr s1).add (small_norm.mpr s2)
    refine s3.of_le (.of_forall fun i q => ?_)
    have ek : ⟪e i j, K i q.2.1⟫ = s i j * ⟪f i j, q.2.1⟫ := by
      rw [← ContinuousLinearMap.adjoint_inner_left, hs, inner_smul_left]; simp
    have e1 : co (d i) (e i j) (stepK h σ (d i) (κ i) (ν i) (K i) q) -
        nx h σ T R (s₀ j) (co (d i) (e i j) q.1, ![⟪f i j, q.2.1⟫, ⟪e i j, q.2.2⟫]) =
        (co (d i) (e i j) (stepK h σ (d i) (κ i) (ν i) (K i) q) -
          lin h σ (c0 h σ T R) (co (d i) (e i j) q.1) (inp (K i) (e i j) q.2)) +
          N h σ T R 1 *ᵥ ![(s i j - s₀ j) * ⟪f i j, q.2.1⟫, 0] := by
      have e2 : (![(s i j - s₀ j) * ⟪f i j, q.2.1⟫, 0] : Fin 2 → ℝ) = inp (K i) (e i j) q.2 -
          ![s₀ j * ⟪f i j, q.2.1⟫, ⟪e i j, q.2.2⟫] := by
        funext m
        fin_cases m
        · simp [inp, ek]; ring
        · simp [inp]
      rw [e2, Matrix.mulVec_sub, nx, next_lin, lin_eq, lin_eq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      abel
    change ‖co (d i) (e i j) (stepK h σ (d i) (κ i) (ν i) (K i) q) -
        nx h σ T R (s₀ j) (co (d i) (e i j) q.1, ![⟪f i j, q.2.1⟫, ⟪e i j, q.2.2⟫])‖ ≤ _
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    have a0 : 0 ≤ ‖er h σ T R (d i) (κ i) (ν i) (K i) (e i j) q‖ + ‖CoordStable.rate (N h σ T R 1) 1 *
        ((s i j - s₀ j) * ⟪f i j, q.2.1⟫)‖ := by positivity
    rw [Real.norm_of_nonneg a0]
    refine add_le_add ?_ ?_
    · rw [er, norm_norm]
    · refine (mulVec_le' _ _).trans ?_
      rw [two_norm, abs_zero, max_eq_left (abs_nonneg _), norm_mul, Real.norm_of_nonneg (CoordStable.rate_nonneg _ _),
        Real.norm_eq_abs]
  · exact tight_pi fun j => tight_of_lintegral ENNReal.ofReal_ne_top (fun i => measurable_co.norm.aemeasurable) (M2 j)
  · refine (pi_norm_le_iff_of_nonneg (mul_nonneg (CoordStable.rate_nonneg _ _) (norm_nonneg _))).mpr fun j => ?_
    rw [Pi.sub_apply, run_prodG, run_prodG, run_nx_sub]
    refine (mulVec_le _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (CoordStable.rate_nonneg _ _))
    exact norm_le_pi_norm (z - z') j

end family

end RTS.CoordChain
