import RTS.Concentration.FixedStep.RealMoments
import RTS.Concentration.FixedStep.NoisyJointLimit
import RTS.Concentration.FixedStep.OrbitRadiusExpansion
import RTS.Concentration.FixedStep.RotationalSymmetry

/-!
# Concentration along sequences of chains (paper: `thm:concentration`(ii), `cor:joint`, `res:finiteD`(ii))

`Seq` is a sequence of chains as in the theorem: state spaces of dimension `D → ∞`, refresh levels with `ν² D → T`, and any
stationary laws. `concentration` says that `(|x|²/D, x·u/√D) → (R_σ, 0)` in probability and in `L^p` for every real `p > 0`,
that `E|x|²/D → R_σ`, that every coordinate of `x` has variance `→ R_σ` if the laws are invariant under rotations, and that
`R_σ = 1 + γn h/6 - h²/6 - γn² h²/180 + O(h³)`. `exists_seq` gives such sequences. `joint` is the last sentence of
`cor:joint`, for steps `h → 0`, and `exists_joint` gives sequences that satisfy its conditions. -/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.NfxConc

open Sampler NoisyStep StepMoments StepDrift Existence

/-- A sequence of chains as in `thm:concentration`. States are `(x/√D, u)`, and for large `n` the law `μ n` is stationary for
the step with `d = √D` and `κ = D / (D - 1)`. -/
structure Seq (h σ T : ℝ) (E : ℕ → Type) [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]
    [∀ n, FiniteDimensional ℝ (E n)] [∀ n, MeasurableSpace (E n)] [∀ n, BorelSpace (E n)] (ν : ℕ → ℝ)
    (μ : ∀ n, Measure (E n × Dir (E n))) : Prop where
  dim : Tendsto (fun n => Module.finrank ℝ (E n)) atTop atTop
  nonneg : ∀ n, 0 ≤ ν n
  refr : Tendsto (fun n => ν n ^ 2 * (Module.finrank ℝ (E n) : ℝ)) atTop (𝓝 T)
  law : ∀ᶠ n in atTop, IsProbabilityMeasure (μ n) ∧ Stationary h σ √(Module.finrank ℝ (E n) : ℝ)
    ((Module.finrank ℝ (E n) : ℝ) / ((Module.finrank ℝ (E n) : ℝ) - 1)) (ν n) (μ n)

section one

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The parameters of one chain of dimension `D ≥ 16`. -/
theorem par {h σ T ν : ℝ} (h0 : 0 < h) (hσ : 0 < σ) (hT : 0 ≤ T) (hD : 16 ≤ Module.finrank ℝ E) (hν : 0 ≤ ν)
    (c : |ν ^ 2 * (Module.finrank ℝ E : ℝ) - T| ≤ 1) :
    Par E h σ T √(Module.finrank ℝ E : ℝ) ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 1)) ν := by
  have sq : √(Module.finrank ℝ E : ℝ) ^ 2 = Module.finrank ℝ E := sq_sqrt (Nat.cast_nonneg _)
  exact ⟨h0, hσ, hT, sqrt_nonneg _, sq, hD, by rw [sq], hν, by rwa [sq]⟩

/-- Under a law that is invariant under rotations the coordinate `x·e = √D (x/√D)·e` has variance `E |x|² / D`. -/
theorem var_coord [Nontrivial E] {μ : Measure (E × Dir E)} [IsProbabilityMeasure μ] (hμ : Inv μ)
    (h2 : Integrable (fun s : E × Dir E => ‖s.1‖ ^ 2) μ) {e : E} (he : ‖e‖ = 1) :
    Var[fun s : E × Dir E => √(Module.finrank ℝ E : ℝ) * ⟪s.1, e⟫; μ] = ∫ s, ‖s.1‖ ^ 2 ∂μ := by
  have m1 : AEMeasurable (Prod.fst : E × Dir E → E) μ := measurable_fst.aemeasurable
  have pr : IsProbabilityMeasure (μ.map Prod.fst) := (Measure.isProbabilityMeasure_map_iff m1).mpr inferInstance
  have rot : ∀ g : E ≃ₗᵢ[ℝ] E, (μ.map Prod.fst).map g = μ.map Prod.fst := fun g => by
    conv_rhs => rw [← hμ g]
    rw [Measure.map_map g.continuous.measurable measurable_fst, Measure.map_map measurable_fst (continuous_rotS g).measurable]
    rfl
  have i : Integrable (fun x : E => ‖x‖ ^ 2) (μ.map Prod.fst) :=
    (integrable_map_measure (by fun_prop) m1).mpr h2
  have k := (TextNoiseSym.coord_moments rot i he).2.2
  rw [variance_map (by fun_prop) m1, integral_map m1 (by fun_prop)] at k
  rw [variance_const_mul, sq_sqrt (Nat.cast_nonneg _)]
  change _ * Var[(fun x : E => ⟪x, e⟫) ∘ Prod.fst; μ] = _
  have D0 : (Module.finrank ℝ E : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  rw [k]; field_simp

end one

section seq

variable {h σ T : ℝ} {E : ℕ → Type} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]
  [∀ n, FiniteDimensional ℝ (E n)] [∀ n, MeasurableSpace (E n)] [∀ n, BorelSpace (E n)] {ν : ℕ → ℝ}
  {μ : ∀ n, Measure (E n × Dir (E n))}

theorem Seq.sqrt_dim (S : Seq h σ T E ν μ) : Tendsto (fun n => √(Module.finrank ℝ (E n) : ℝ)) atTop atTop :=
  tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp S.dim)

/-- The error in `ν² D` tends to zero. -/
theorem Seq.err (S : Seq h σ T E ν μ) :
    Tendsto (fun n => |ν n ^ 2 * √(Module.finrank ℝ (E n) : ℝ) ^ 2 - T|) atTop (𝓝 0) := by
  have := (S.refr.sub_const T).abs
  rw [sub_self, abs_zero] at this
  refine this.congr fun n => ?_
  rw [sq_sqrt (Nat.cast_nonneg _)]

/-- For large `n` the hypotheses of the theorems for one chain hold. -/
theorem Seq.par (S : Seq h σ T E ν μ) (h0 : 0 < h) (hσ : 0 < σ) (hT : 0 ≤ T) (D₀ : ℝ) : ∀ᶠ n in atTop,
    Par (E n) h σ T √(Module.finrank ℝ (E n) : ℝ) ((Module.finrank ℝ (E n) : ℝ) / ((Module.finrank ℝ (E n) : ℝ) - 1)) (ν n) ∧
      D₀ ≤ √(Module.finrank ℝ (E n) : ℝ) := by
  filter_upwards [S.dim.eventually_ge_atTop 16, S.sqrt_dim.eventually_ge_atTop D₀, S.err.eventually_le_const one_pos]
    with n a b c
  rw [sq_sqrt (Nat.cast_nonneg _)] at c
  exact ⟨NfxConc.par h0 hσ hT a (S.nonneg n) c, b⟩

end seq

/-- **Concentration along sequences of chains**: `thm:concentration`(ii) and `res:finiteD`(ii). -/
theorem concentration {γn γr : ℝ} (hγ : 0 < γn) (hr : 0 ≤ γr) :
    ∃ h0, 0 < h0 ∧ ∃ C, 0 ≤ C ∧ ∀ h σ T : ℝ, 0 < h → h ≤ h0 → 0 < σ → σ ^ 2 * h = 2 * γn → 0 ≤ T → 1 / √(1 + T) = 1 - γr * h →
      ∃ Rs, 0 < Rs ∧ Fl h σ T (Rs, 0) = (Rs, 0) ∧
        |Rs - (1 + γn * h / 6 - h ^ 2 / 6 - γn ^ 2 * h ^ 2 / 180)| ≤ C * h ^ 3 ∧
        ∀ (E : ℕ → Type) [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)] [∀ n, FiniteDimensional ℝ (E n)]
          [∀ n, MeasurableSpace (E n)] [∀ n, BorelSpace (E n)] (ν : ℕ → ℝ) (μ : ∀ n, Measure (E n × Dir (E n))),
            Seq h σ T E ν μ →
          (∀ p : ℝ, 0 < p → Tendsto (fun n => ∫⁻ s, ENNReal.ofReal (dist (obs s) (Rs, 0) ^ p) ∂μ n) atTop (𝓝 0)) ∧
          (∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {s | ε ≤ dist (obs s) (Rs, 0)}) atTop (𝓝 0)) ∧
          Tendsto (fun n => ∫ s, ‖s.1‖ ^ 2 ∂μ n) atTop (𝓝 Rs) ∧
          ((∀ᶠ n in atTop, Inv (μ n)) → ∀ e : ∀ n, E n, (∀ n, ‖e n‖ = 1) →
            Tendsto (fun n => Var[fun s : E n × Dir (E n) => √(Module.finrank ℝ (E n) : ℝ) * ⟪s.1, e n⟫; μ n])
              atTop (𝓝 Rs)) := by
  obtain ⟨h0, h00, C₀, C00, H⟩ := ConcentrationTheorem.concentration hγ hr
  obtain ⟨h₂, h20, C, C0, L⟩ := NfxRadius.limit_radius hγ.le C00
  refine ⟨min h0 h₂, lt_min h00 h20, C, C0, fun h σ T hh hh0 hσ hσγ hT hTγ => ?_⟩
  obtain ⟨Rs, R0, R1, fix, -, -, H4, C₁, -, D₁, HM⟩ := H h σ T hh (hh0.trans (min_le_left _ _)) hσ hσγ hT (.of_eq hTγ)
  refine ⟨Rs, R0, fix, (L h σ T Rs hh (hh0.trans (min_le_right _ _)) hσγ R1 fix).2.1, ?_⟩
  intro E _ _ _ _ _ ν μ S
  have inv0 : Tendsto (fun n => 1 / √(Module.finrank ℝ (E n) : ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop S.sqrt_dim
  have rate0 : Tendsto (fun n => 1 / √(Module.finrank ℝ (E n) : ℝ) + |ν n ^ 2 * √(Module.finrank ℝ (E n) : ℝ) ^ 2 - T|) atTop
      (𝓝 0) := by simpa using inv0.add S.err
  have Lp : ∀ p : ℝ, 0 < p → Tendsto (fun n => ∫⁻ s, ENNReal.ofReal (dist (obs s) (Rs, 0) ^ p) ∂μ n)
      atTop (𝓝 0) := fun p hp => by
    obtain ⟨Cp, C0, D₀, HC⟩ := H4 ⌈p⌉₊ (Nat.ceil_pos.mpr hp).ne'
    have l := (rate0.rpow_const (p := p) (Or.inr hp.le)).const_mul (Cp ^ (p / ⌈p⌉₊))
    rw [zero_rpow hp.ne', mul_zero] at l
    have l2 := ENNReal.tendsto_ofReal l
    rw [ENNReal.ofReal_zero] at l2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds l2 (.of_forall fun _ => zero_le) ?_
    filter_upwards [S.par hh hσ hT D₀, S.law] with n P l
    obtain ⟨iμ, hμ⟩ := l
    exact RealExponent.lower (μ := μ n) (measurable_obs.dist measurable_const) (fun _ => dist_nonneg) hp (Nat.le_ceil p) C0
      (by positivity) (HC (E n) _ _ _ P.1 P.2 (μ n) iμ hμ)
  have mean : Tendsto (fun n => ∫ s, ‖s.1‖ ^ 2 ∂μ n) atTop (𝓝 Rs) := by
    have r : Tendsto (fun n => C₁ * (1 / √(Module.finrank ℝ (E n) : ℝ) ^ 2 +
        |ν n ^ 2 * √(Module.finrank ℝ (E n) : ℝ) ^ 2 - T|)) atTop (𝓝 0) := by
      have := ((inv0.pow 2).add S.err).const_mul C₁
      simpa [one_div, inv_pow] using this
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ r
    filter_upwards [S.par hh hσ hT D₁, S.law] with n P l
    rw [Real.dist_eq]
    exact HM (E n) _ _ _ P.1 P.2 (μ n) l.1 l.2
  refine ⟨Lp, fun ε hε => ?_, mean, fun hI e he => ?_⟩
  · have l := ENNReal.Tendsto.div_const (Lp 1 one_pos) (b := ENNReal.ofReal ε) (Or.inr (by simpa using hε))
    rw [ENNReal.zero_div] at l
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds l (fun _ => zero_le) fun n => ?_
    have m : Measurable fun s : E n × Dir (E n) => ENNReal.ofReal (dist (obs s) (Rs, 0) ^ (1 : ℝ)) :=
      ((measurable_obs.dist measurable_const).pow_const _).ennreal_ofReal
    refine le_trans (measure_mono fun s hs => ?_) (meas_ge_le_lintegral_div m.aemeasurable
      (by simpa using hε) ENNReal.ofReal_ne_top)
    change ENNReal.ofReal ε ≤ ENNReal.ofReal (dist (obs s) (Rs, 0) ^ (1 : ℝ))
    rw [rpow_one]
    exact ENNReal.ofReal_le_ofReal hs
  · refine mean.congr' ?_
    have fin := (Lp 1 one_pos).eventually_lt_const ENNReal.zero_lt_top
    filter_upwards [S.par hh hσ hT 0, S.law, hI, fin] with n P l iν f
    have := l.1
    have nt : Nontrivial (E n) := Module.finrank_pos_iff.mp (lt_of_lt_of_le (by norm_num) P.1.h16)
    have md : Measurable fun s : E n × Dir (E n) => dist (obs s) (Rs, 0) := measurable_obs.dist measurable_const
    have i1 : Integrable (fun s : E n × Dir (E n) => dist (obs s) (Rs, 0)) (μ n) := by
      refine (lintegral_ofReal_ne_top_iff_integrable md.aestronglyMeasurable (.of_forall fun _ => dist_nonneg)).mp ?_
      simpa only [rpow_one] using f.ne
    have i2 : Integrable (fun s : E n × Dir (E n) => ‖s.1‖ ^ 2) (μ n) := by
      refine (i1.add (integrable_const Rs)).mono' (by fun_prop) (.of_forall fun s => ?_)
      have a : dist (‖s.1‖ ^ 2) Rs ≤ dist (obs s) (Rs, 0) := by rw [Prod.dist_eq]; exact le_max_left _ _
      rw [Real.dist_eq] at a
      rw [norm_eq_abs, abs_of_nonneg (by positivity), Pi.add_apply]
      linarith [le_abs_self (‖s.1‖ ^ 2 - Rs)]
    exact (var_coord iν i2 (he n)).symm

/-- **Such sequences exist** for every step, noise level and refresh level, with stationary laws that are invariant under
rotations. -/
theorem exists_seq {h σ T : ℝ} (h0 : 0 < h) (hσ : 0 < σ) (hT : 0 ≤ T) :
    ∃ (ν : ℕ → ℝ) (μ : ∀ n, Measure (EuclideanSpace ℝ (Fin n) × Dir (EuclideanSpace ℝ (Fin n)))),
      Seq h σ T (fun n => EuclideanSpace ℝ (Fin n)) ν μ ∧ ∀ᶠ n in atTop, Inv (μ n) := by
  obtain ⟨D₀, H⟩ := exists_stationary h0 hσ hT
  have f : ∀ n : ℕ, Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := fun n => finrank_euclideanSpace_fin
  have e : ∀ n : ℕ, 0 < n → √(T / n) ^ 2 * (n : ℝ) = T := fun n hn => by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    rw [sq_sqrt (by positivity)]; field_simp
  have K : ∀ n : ℕ, ∃ μ : Measure (EuclideanSpace ℝ (Fin n) × Dir (EuclideanSpace ℝ (Fin n))), 16 ≤ n → D₀ ≤ √(n : ℝ) →
      IsProbabilityMeasure μ ∧ Stationary h σ √(n : ℝ) ((n : ℝ) / ((n : ℝ) - 1)) √(T / n) μ ∧ Inv μ := fun n => by
    by_cases c : 16 ≤ n ∧ D₀ ≤ √(n : ℝ)
    · have P := par (E := EuclideanSpace ℝ (Fin n)) (ν := √(T / n)) h0 hσ hT (by rw [f]; exact c.1) (sqrt_nonneg _)
        (by rw [f, e n (by omega)]; simp)
      rw [f] at P
      obtain ⟨μ, a⟩ := H _ _ _ _ P c.2
      exact ⟨μ, fun _ _ => a⟩
    · exact ⟨0, fun a b => absurd ⟨a, b⟩ c⟩
  choose μ hμ using K
  have large : ∀ᶠ n : ℕ in atTop, 16 ≤ n ∧ D₀ ≤ √(n : ℝ) :=
    (eventually_ge_atTop 16).and ((tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop D₀)
  refine ⟨fun n => √(T / n), μ, ⟨?_, fun n => sqrt_nonneg _, ?_, ?_⟩, large.mono fun n c => (hμ n c.1 c.2).2.2⟩
  · simp only [f]; exact tendsto_id
  · simp only [f]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (e n hn).symm
  · filter_upwards [large] with n c
    rw [f]
    exact ⟨(hμ n c.1 c.2).1, (hμ n c.1 c.2).2.1⟩

/-! ### The joint limit -/

/-- The noise level and the refresh level are functions of the step. -/
theorem levels {γn γr h σ T : ℝ} (hh : 0 < h) (hσ : 0 < σ) (hσγ : σ ^ 2 * h = 2 * γn) (hT : 0 ≤ T)
    (hTγ : 1 / √(1 + T) = 1 - γr * h) : σ = √(2 * γn / h) ∧ T = 1 / (1 - γr * h) ^ 2 - 1 := by
  constructor
  · rw [← hσγ, mul_div_assoc, div_self hh.ne', mul_one, sqrt_sq hσ.le]
  · rw [← hTγ, div_pow, sq_sqrt (by positivity)]; simp

/-- **The last sentence of `cor:joint`.** There is a function `Ds` of the step such that `(|x|²/D, x·u/√D) → (1, 0)` in `L^p`
along every sequence of chains with `h → 0`, `√D ≥ Ds(h)` and `|ν² D - T| ≤ 1 / Ds(h)`, for all stationary laws. Before the
limit the `p`-th moment is at most `C hᵖ`. -/
theorem joint {γn γr : ℝ} (hγ : 0 < γn) (hr : 0 ≤ γr) {p : ℕ} (hp : p ≠ 0) :
    ∃ h0, 0 < h0 ∧ ∃ C, 0 ≤ C ∧ ∃ Ds : ℝ → ℝ, (∀ h, 0 < Ds h) ∧
      ∀ (E : ℕ → Type) [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)] [∀ n, FiniteDimensional ℝ (E n)]
        [∀ n, MeasurableSpace (E n)] [∀ n, BorelSpace (E n)] (h σ T d κ ν : ℕ → ℝ) (μ : ∀ n, Measure (E n × Dir (E n))),
        (∀ n, h n ≤ h0 ∧ σ n ^ 2 * h n = 2 * γn ∧ 1 / √(1 + T n) = 1 - γr * h n) →
        (∀ n, Par (E n) (h n) (σ n) (T n) (d n) (κ n) (ν n)) → (∀ n, Ds (h n) ≤ d n ∧ |ν n ^ 2 * d n ^ 2 - T n| ≤ 1 / Ds (h n)) →
        (∀ n, IsProbabilityMeasure (μ n) ∧ Stationary (h n) (σ n) (d n) (κ n) (ν n) (μ n)) →
          (∀ n, ∫⁻ s, ENNReal.ofReal (dist (obs s) (1, 0) ^ p) ∂μ n ≤ ENNReal.ofReal (C * h n ^ p)) ∧
          (Tendsto h atTop (𝓝 0) → Tendsto (fun n => ∫⁻ s, ENNReal.ofReal (dist (obs s) (1, 0) ^ p) ∂μ n) atTop (𝓝 0)) := by
  classical
  obtain ⟨h0, h00, C, C0, H⟩ := JointLimit.joint hγ hr hp
  -- the dimension as a function of the step
  let good : ℝ → Prop := fun h => 0 < h ∧ h ≤ h0 ∧ 0 < √(2 * γn / h) ∧ √(2 * γn / h) ^ 2 * h = 2 * γn ∧
    0 ≤ 1 / (1 - γr * h) ^ 2 - 1 ∧ 1 / √(1 + (1 / (1 - γr * h) ^ 2 - 1)) = 1 - γr * h
  let Ds : ℝ → ℝ := fun h => if g : good h then
    (H h √(2 * γn / h) (1 / (1 - γr * h) ^ 2 - 1) g.1 g.2.1 g.2.2.1 g.2.2.2.1 g.2.2.2.2.1 g.2.2.2.2.2).choose else 1
  refine ⟨h0, h00, C, C0, Ds, fun h => ?_, ?_⟩
  · by_cases g : good h
    · simp only [Ds, dif_pos g]
      exact (H h √(2 * γn / h) (1 / (1 - γr * h) ^ 2 - 1) g.1 g.2.1 g.2.2.1 g.2.2.2.1 g.2.2.2.2.1 g.2.2.2.2.2).choose_spec.1
    · simp only [Ds, dif_neg g]; exact one_pos
  intro E _ _ _ _ _ h σ T d κ ν μ c P hD S
  have bd : ∀ n, ∫⁻ s, ENNReal.ofReal (dist (obs s) (1, 0) ^ p) ∂μ n ≤ ENNReal.ofReal (C * h n ^ p) := fun n => by
    obtain ⟨c1, c2, c3⟩ := c n
    have Pn := P n
    obtain ⟨e1, e2⟩ := levels Pn.h0 Pn.hσ c2 Pn.hT c3
    have g : good (h n) := by
      refine ⟨Pn.h0, c1, ?_, ?_, ?_, ?_⟩
      · rw [← e1]; exact Pn.hσ
      · rw [← e1]; exact c2
      · rw [← e2]; exact Pn.hT
      · rw [← e2]; exact c3
    have s := (H (h n) √(2 * γn / h n) (1 / (1 - γr * h n) ^ 2 - 1) g.1 g.2.1 g.2.2.1 g.2.2.2.1 g.2.2.2.2.1
      g.2.2.2.2.2).choose_spec.2
    obtain ⟨b1, b2⟩ := hD n
    simp only [Ds, dif_pos g] at b1 b2
    rw [e2] at b2
    have P' : Par (E n) (h n) √(2 * γn / h n) (1 / (1 - γr * h n) ^ 2 - 1) (d n) (κ n) (ν n) := by rw [← e1, ← e2]; exact Pn
    exact s (E n) (d n) (κ n) (ν n) P' b1 b2 (μ n) (S n).1 (by rw [← e1]; exact (S n).2)
  refine ⟨bd, fun h1 => ?_⟩
  have l := (h1.pow p).const_mul C
  rw [zero_pow hp, mul_zero] at l
  have l2 := ENNReal.tendsto_ofReal l
  rw [ENNReal.ofReal_zero] at l2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds l2 (fun _ => zero_le) bd

/-- **Such chains exist** at every step `h` with `γr h < 1`, for every requirement `D₁` on the dimension, with `ν² D = T`
exactly. -/
theorem exists_joint {γn γr h : ℝ} (hγ : 0 < γn) (hr : 0 ≤ γr) (hh : 0 < h) (h1 : γr * h < 1) (D₁ : ℝ) :
    ∃ (σ T : ℝ) (N : ℕ) (ν : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin N) × Dir (EuclideanSpace ℝ (Fin N)))),
      σ ^ 2 * h = 2 * γn ∧ 1 / √(1 + T) = 1 - γr * h ∧
      Par (EuclideanSpace ℝ (Fin N)) h σ T √(N : ℝ) ((N : ℝ) / ((N : ℝ) - 1)) ν ∧ D₁ ≤ √(N : ℝ) ∧ ν ^ 2 * √(N : ℝ) ^ 2 - T = 0 ∧
      IsProbabilityMeasure μ ∧ Stationary h σ √(N : ℝ) ((N : ℝ) / ((N : ℝ) - 1)) ν μ ∧ Inv μ := by
  have p : 0 < 1 - γr * h := by linarith
  have p1 : (1 - γr * h) ^ 2 ≤ 1 := pow_le_one₀ p.le (by nlinarith)
  have hσ : 0 < √(2 * γn / h) := sqrt_pos.mpr (by positivity)
  have hT : 0 ≤ 1 / (1 - γr * h) ^ 2 - 1 := by
    rw [sub_nonneg, le_div_iff₀ (by positivity), one_mul]; exact p1
  obtain ⟨D₀, H⟩ := exists_stationary hh hσ hT
  obtain ⟨N, a, b⟩ : ∃ N : ℕ, 16 ≤ N ∧ max D₀ D₁ ≤ √(N : ℝ) :=
    ((eventually_ge_atTop 16).and ((tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (max D₀ D₁))).exists
  have f : Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = N := finrank_euclideanSpace_fin
  have N0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  obtain ⟨T, eT⟩ : ∃ T, T = 1 / (1 - γr * h) ^ 2 - 1 := ⟨_, rfl⟩
  rw [← eT] at hT H
  have e : √(T / N) ^ 2 * (N : ℝ) = T := by rw [sq_sqrt (by positivity)]; field_simp
  have P := par (E := EuclideanSpace ℝ (Fin N)) (ν := √(T / N)) hh hσ hT (by rw [f]; exact a)
    (sqrt_nonneg _) (by rw [f, e]; simp)
  rw [f] at P
  obtain ⟨μ, q1, q2, q3⟩ := H _ _ _ _ P ((le_max_left _ _).trans b)
  refine ⟨_, T, N, _, μ, ?_, ?_, P, (le_max_right _ _).trans b, by rw [sq_sqrt N0.le, e, sub_self], q1, q2, q3⟩
  · rw [sq_sqrt (by positivity)]; field_simp
  · rw [eT, add_sub_cancel, sqrt_div (by norm_num), sqrt_sq p.le]; simp

end RTS.NfxConc
