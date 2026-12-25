import RTS.Concentration.FullRefreshes.CycleSecondMoments
import RTS.Concentration.Coordinates.AffineMeanSquareChains
import RTS.Dynamics.ProductTargets.ProductStartLaw

/-!
# A trajectory of a coordinate in high dimension (paper: `ass:F`)

`traj_small`: from a position with bounded second moment, a fresh direction and the kick noise, a coordinate of the trajectory
follows the linear chain with a standard normal start velocity and standard normal inputs, in probability as `D → ∞`.
-/

open MeasureTheory Measure Real ProbabilityTheory Matrix Filter Topology
open scoped RealInnerProductSpace ENNReal

set_option linter.unusedSectionVars false

namespace RTS.CoordRefreshTraj

open Sampler NoisyStep StepMoments StepDrift CoordNoise CoordProb CoordPath CoordDrift CoordConcentration LimitLinear CoordStable
  CoordStep CoordMoment CoordChain CoordCycleChain CoordRefreshEntry CoordRefreshStep CoordRefreshMoment CoordRecord

/-! ### The limit chain without partial refreshes -/

/-- One step of `e:limitchain` with `γᵣ = 0`. The input is the component of the kick noise. -/
noncomputable def n0 (h σ R s : ℝ) (p : (Fin 2 → ℝ) × ℝ) : Fin 2 → ℝ := nx h σ 0 R s (p.1, ![p.2, 0])

section n0
variable {h σ R s : ℝ}

theorem rf_zero : rf 0 = 1 := by simp [rf]

theorem N_zero (w : Fin 2 → ℝ) : N h σ 0 R s *ᵥ w = N h σ 0 R 1 *ᵥ ![s * w 0, 0] := by
  funext i
  fin_cases i <;> simp [N, rf_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

theorem n0_eq (z : Fin 2 → ℝ) (w : ℝ) : n0 h σ R s (z, w) = M h σ 0 R *ᵥ z + N h σ 0 R 1 *ᵥ ![s * w, 0] := by
  rw [n0, nx, next_eq, N_zero]; rfl

theorem measurable_n0 : Measurable (n0 h σ R s) := by
  have m : Measurable fun p : (Fin 2 → ℝ) × ℝ => (p.1, (![p.2, 0] : Fin 2 → ℝ)) :=
    measurable_fst.prodMk (CoordInput.vec_meas measurable_snd measurable_const)
  exact measurable_nx.comp m

theorem run_n0 (z : Fin 2 → ℝ) (w : ℕ → ℝ) (m : ℕ) : run (n0 h σ R s) z w m = run (nx h σ 0 R s) z (fun n => ![w n, 0]) m :=
  run_map (Φ := nx h σ 0 R s) (T := fun w : ℝ => (![w, 0] : Fin 2 → ℝ)) z w m

theorem run_n0_sub (z z' : Fin 2 → ℝ) (w : ℕ → ℝ) (m : ℕ) :
    run (n0 h σ R s) z w m - run (n0 h σ R s) z' w m = (M h σ 0 R ^ m) *ᵥ (z - z') := by
  rw [run_n0, run_n0, run_nx_sub]

end n0

section small

variable {ι : Type*} {l : Filter ι} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}

/-- A linear recursion with small inputs and a small start. -/
theorem small_rec {F F' : Type*} [SeminormedAddCommGroup F] [SeminormedAddCommGroup F'] {D : ℕ → ∀ i, Ω i → F}
    {u : ℕ → ∀ i, Ω i → F'}
    {A B : ℝ} (h0 : Small l P (D 0)) (hu : ∀ j, Small l P (u j))
    (hr : ∀ j i ω, ‖D (j + 1) i ω‖ ≤ A * ‖D j i ω‖ + B * ‖u j i ω‖) (j : ℕ) : Small l P (D j) := by
  induction j with
  | zero => exact h0
  | succ j ih =>
    exact (((small_norm.mpr ih).const_mul A).add ((small_norm.mpr (hu j)).const_mul B)).of_le
      (.of_forall fun i ω => (hr j i ω).trans (le_abs_self _))

/-- The linear chains with nearby starts and nearby noise factors. -/
theorem lin_close {h σ R s₀ : ℝ} {z z' : ∀ i, Ω i → Fin 2 → ℝ} {t : ∀ i, Ω i → ℕ → Fin 2 → ℝ} {w : ∀ i, Ω i → ℕ → ℝ} {s : ι → ℝ}
    (hz : Small l P fun i ω => z i ω - z' i ω) (ht : ∀ i ω n, t i ω n 0 = s i * w i ω n) (hs : Tendsto s l (𝓝 s₀))
    (tw : ∀ n, Tight l P fun i ω => w i ω n) (j : ℕ) :
    Small l P fun i ω => run (nx h σ 0 R 1) (z i ω) (t i ω) j - run (n0 h σ R s₀) (z' i ω) (w i ω) j := by
  have d1 : Small l P fun i _ => s i - s₀ := small_det (by simpa using hs.sub_const s₀)
  refine small_rec (A := CoordStable.rate (M h σ 0 R) 1) (B := CoordStable.rate (N h σ 0 R 1) 1)
    (D := fun j i ω => run (nx h σ 0 R 1) (z i ω) (t i ω) j - run (n0 h σ R s₀) (z' i ω) (w i ω) j)
    (u := fun j i ω => (s i - s₀) * w i ω j) hz (fun j => d1.mul_tight (tw j)) (fun j i ω => ?_) j
  obtain ⟨x, hx⟩ : ∃ x, x = run (nx h σ 0 R 1) (z i ω) (t i ω) j := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = run (n0 h σ R s₀) (z' i ω) (w i ω) j := ⟨_, rfl⟩
  change ‖nx h σ 0 R 1 (run (nx h σ 0 R 1) (z i ω) (t i ω) j, t i ω j) - n0 h σ R s₀ (run (n0 h σ R s₀) (z' i ω) (w i ω) j,
    w i ω j)‖ ≤ _
  rw [← hx, ← hy, n0_eq, nx, next_eq, N_zero]
  have e : M h σ 0 R *ᵥ x + N h σ 0 R 1 *ᵥ ![1 * t i ω j 0, 0] - (M h σ 0 R *ᵥ y + N h σ 0 R 1 *ᵥ ![s₀ * w i ω j, 0]) =
      M h σ 0 R *ᵥ (x - y) + N h σ 0 R 1 *ᵥ ![(s i - s₀) * w i ω j, 0] := by
    have e2 : (![(s i - s₀) * w i ω j, 0] : Fin 2 → ℝ) = ![1 * t i ω j 0, 0] - ![s₀ * w i ω j, 0] := by
      rw [ht]; funext a; fin_cases a <;> simp; ring
    rw [e2, Matrix.mulVec_sub, Matrix.mulVec_sub]; abel
  change ‖M h σ 0 R *ᵥ x + N h σ 0 R 1 *ᵥ ![1 * t i ω j 0, 0] - (M h σ 0 R *ᵥ y + N h σ 0 R 1 *ᵥ ![s₀ * w i ω j, 0])‖ ≤ _
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add (mulVec_le' _ _) ((mulVec_le' _ _).trans (le_of_eq ?_)))
  rw [two_norm, abs_zero, max_eq_left (abs_nonneg _), Real.norm_eq_abs]

end small

section coord

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Second moment of a coordinate after a refresh. -/
theorem co_sq [Nontrivial E] {d : ℝ} (hd : 0 < d) (hD : d ^ 2 = Module.finrank ℝ E) {e : E} (he : ‖e‖ = 1) (μ : Measure E)
    [IsProbabilityMeasure μ] {B : ℝ≥0∞} (hB : ∫⁻ X, ENNReal.ofReal ((d * ⟪e, X⟫) ^ 2) ∂μ ≤ B) :
    ∫⁻ s, ENNReal.ofReal (‖co d e s‖ ^ 2) ∂μ.prod (unif E) ≤ B + ENNReal.ofReal √(RadiusCos.mN 2) := by
  have pt : ∀ s : E × Dir E, ENNReal.ofReal (‖co d e s‖ ^ 2) ≤ ENNReal.ofReal ((d * ⟪e, s.1⟫) ^ 2) +
      ENNReal.ofReal ((d * ⟪e, (s.2 : E)⟫) ^ 2) := fun s => by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), co, two_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases max_choice |d * ⟪e, s.1⟫| |d * ⟪e, (s.2 : E)⟫| with h | h <;> rw [h, sq_abs]
    · exact le_add_of_nonneg_right (by positivity)
    · exact le_add_of_nonneg_left (by positivity)
  refine (lintegral_mono pt).trans ?_
  have mX : Measurable fun X : E => ENNReal.ofReal ((d * ⟪e, X⟫) ^ 2) := by fun_prop
  have m1 : Measurable fun s : E × Dir E => ENNReal.ofReal ((d * ⟪e, s.1⟫) ^ 2) := mX.comp measurable_fst
  have m2 : Measurable fun u : Dir E => ENNReal.ofReal ((d * ⟪e, (u : E)⟫) ^ 2) := by fun_prop
  rw [lintegral_add_left m1, int_fstS μ (unif E) mX]
  refine add_le_add hB ?_
  rw [lintegral_prod (fun s : E × Dir E => ENNReal.ofReal ((d * ⟪e, (s.2 : E)⟫) ^ 2)) (m2.comp measurable_snd).aemeasurable]
  exact sup_int fun X => fresh_sq hd hD he

/-- The coordinate of a fresh direction and the coordinate of the Gaussian vector that gives the direction. -/
theorem dir_moment [Nontrivial E] {d : ℝ} (hd : 0 < d) (hD : d ^ 2 = Module.finrank ℝ E) (h16 : 16 ≤ Module.finrank ℝ E) {e : E}
    (he : ‖e‖ = 1) (x₀ : Dir E) : ∫⁻ ζ, ENNReal.ofReal (‖d * ⟪e, (ProductStart.dir x₀ ζ : E)⟫ - ⟪e, ζ⟫‖ ^ 1) ∂stdGaussian E ≤
      ENNReal.ofReal ((√(RadiusCos.mN 2) + 2 * (6 * exp 4)) * (1 / d)) := by
  have md := ProductStart.dir_meas x₀
  have pt : ∀ ζ : E, ENNReal.ofReal (‖d * ⟪e, (ProductStart.dir x₀ ζ : E)⟫ - ⟪e, ζ⟫‖ ^ 1) ≤
      ENNReal.ofReal (1 / d) * ENNReal.ofReal ((d * ⟪e, (ProductStart.dir x₀ ζ : E)⟫) ^ 2) +
        ENNReal.ofReal (1 / d * 2) * ENNReal.ofReal (J3 d e e ζ) := fun ζ => by
    have J0 : 0 ≤ J3 d e e ζ := by unfold J3; positivity
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
      (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    obtain ⟨u, hu⟩ : ∃ u, u = ⟪e, (ProductStart.dir x₀ ζ : E)⟫ := ⟨_, rfl⟩
    have e1 : ⟪e, ζ⟫ = ‖ζ‖ * u := by
      conv_lhs => rw [← SphereMoments.norm_smul_dir x₀ ζ, inner_smul_right]
      rw [hu]
    have n0 := norm_nonneg ζ
    have y1 : |d - ‖ζ‖| ≤ |StepNoise.Yn d ζ| := by
      rw [StepNoise.Yn, abs_div, abs_of_pos hd, le_div_iff₀ hd, show ‖ζ‖ ^ 2 - d ^ 2 =
        -((d - ‖ζ‖) * (d + ‖ζ‖)) by ring, abs_neg, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ d + ‖ζ‖)]
      exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    have y2 : StepNoise.Yn d ζ ^ 2 ≤ 2 * J3 d e e ζ := by
      refine (sq_le_exp _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      unfold J3; linarith [exp_pos |⟪e, ζ⟫|]
    have y3 : (d - ‖ζ‖) ^ 2 ≤ 2 * J3 d e e ζ := by
      refine le_trans ?_ y2
      rw [← sq_abs (d - ‖ζ‖), ← sq_abs (StepNoise.Yn d ζ)]
      exact pow_le_pow_left₀ (abs_nonneg _) y1 2
    rw [← hu, e1, pow_one, Real.norm_eq_abs, show d * u - ‖ζ‖ * u = u * (d - ‖ζ‖) by ring, abs_mul]
    have a1 : 2 * (|u| * |d - ‖ζ‖|) ≤ d * u ^ 2 + 1 / d * (d - ‖ζ‖) ^ 2 := by
      have : 0 ≤ 1 / d * (d * |u| - |d - ‖ζ‖|) ^ 2 := by positivity
      have e2 : 1 / d * (d * |u| - |d - ‖ζ‖|) ^ 2 = d * |u| ^ 2 - 2 * (|u| * |d - ‖ζ‖|) + 1 / d * |d - ‖ζ‖| ^ 2 :=
        by field_simp; ring
      rw [e2, sq_abs, sq_abs] at this; linarith
    have a2 : 1 / d * (d * u) ^ 2 = d * u ^ 2 := by field_simp
    have a3 := mul_le_mul_of_nonneg_left y3 (by positivity : 0 ≤ 1 / d)
    have a4 : 0 ≤ d * u ^ 2 := by positivity
    have a5 : 0 ≤ 1 / d * (d - ‖ζ‖) ^ 2 := by positivity
    rw [a2]; nlinarith
  refine (lintegral_mono pt).trans ?_
  have m1 : Measurable fun ζ : E => ENNReal.ofReal (1 / d) * ENNReal.ofReal ((d * ⟪e, (ProductStart.dir x₀ ζ : E)⟫) ^ 2) := by
    have : Measurable fun u : Dir E => ENNReal.ofReal ((d * ⟪e, (u : E)⟫) ^ 2) := by fun_prop
    exact (this.comp md).const_mul _
  have fr := fresh_sq hd hD he
  have m2 : Measurable fun u : Dir E => ENNReal.ofReal ((d * ⟪e, (u : E)⟫) ^ 2) := by fun_prop
  rw [← ProductStart.dir_law x₀, lintegral_map m2 md] at fr
  rw [lintegral_add_left m1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (add_le_add (mul_le_mul_right fr _) (mul_le_mul_right (lintegral_J3 hd.le hD h16 he he) _)).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
    (by positivity)]
  congr 1; ring

end coord

section family

variable {h σ R c : ℝ} {E : ℕ → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  [∀ i, FiniteDimensional ℝ (E i)] [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] [∀ i, Nontrivial (E i)] {d κ : ℕ → ℝ}
  {K : ∀ i, E i →L[ℝ] E i} {μ : ∀ i, Measure (E i)} [∀ i, IsProbabilityMeasure (μ i)]

/-- The coordinate follows the linear chain with the same start. -/
theorem follow (h0 : 0 < h) (hσ : 0 < σ) (hR : 0 < R) {B C₆ B₂ : ℝ} (B0 : 0 ≤ B) (C60 : 0 ≤ C₆) (B20 : 0 ≤ B₂)
    (P : ∀ i, Par (E i) h σ 0 (d i) (κ i) 0) (hK : ∀ i, Nrm (K i) c) (hd : Tendsto d atTop atTop) {J : ℕ}
    (hN : ∀ᶠ i in atTop, Near h σ R B C₆ (d i) (κ i) (K i) J ((μ i).prod (unif (E i)))) {e : ∀ i, E i} (he : ∀ i, ‖e i‖ = 1)
    (h2 : ∀ᶠ i in atTop, ∫⁻ X, ENNReal.ofReal ((d i * ⟪e i, X⟫) ^ 2) ∂μ i ≤ ENNReal.ofReal B₂) {j : ℕ} (hj : j ≤ J) :
    Small atTop (fun i => ((μ i).prod (unif (E i))).prod (seqL (NL (E i)))) fun i p =>
      co (d i) (e i) (run (stepK h σ (d i) (κ i) 0 (K i)) p.1 p.2 j) - lc h σ R (K i) (e i) (co (d i) (e i)) p j := by
  refine small_of_lintegral two_ne_zero (fun i => ?_) ?_
  · exact ((measurable_co.comp (measurable_run measurable_stepK j)).sub (measurable_lc measurable_co j)).norm.aemeasurable
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  rcases eq_or_ne δ ∞ with rfl | hδ'
  · exact .of_forall fun _ => le_top
  have δ0 : 0 < δ.toReal := ENNReal.toReal_pos hδ.ne' hδ'
  obtain ⟨V₀, hV⟩ : ∃ V₀, V₀ = √(RadiusCos.mN 2) := ⟨_, rfl⟩
  have V0 : 0 ≤ V₀ := by rw [hV]; positivity
  obtain ⟨ε, hε⟩ : ∃ ε, ε = δ.toReal / (1 + (B₂ + V₀)) := ⟨_, rfl⟩
  have ε0 : 0 < ε := by rw [hε]; positivity
  obtain ⟨D₀, H⟩ := compare h0 hσ hR c B0 C60 j ε ε0
  filter_upwards [hN, h2, hd.eventually_ge_atTop D₀] with i a1 a2 a3
  have b := H (E i) (d i) (κ i) (K i) (P i) (hK i) a3 ((μ i).prod (unif (E i))) (a1.le hj) (e i) (he i)
  have c1 := co_sq (by linarith [(P i).d4]) (P i).hD (he i) (μ i) a2
  rw [← hV] at c1
  refine b.trans ((mul_le_mul_right (add_le_add_right c1 1) _).trans (le_of_eq ?_))
  rw [← ENNReal.ofReal_add B20 V0, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity),
    ← ENNReal.ofReal_mul ε0.le, hε,
    div_mul_cancel₀ _ (by positivity), ENNReal.ofReal_toReal hδ']

variable {A : Type} [MeasurableSpace A] {Λ : Measure A} [IsProbabilityMeasure Λ]

/-- The noise of a trajectory: control, a Gaussian vector whose direction is the fresh direction, and the kick noise. -/
noncomputable def gN (Λ : Measure A) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] : Measure (A × (E × (ℕ → E × E))) := Λ.prod ((stdGaussian E).prod (seqL (NL E)))

instance {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    IsProbabilityMeasure (gN Λ E) := by unfold gN; infer_instance

/-- The direction instead of the vector. -/
noncomputable def toDir {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x₀ : Dir E) (q : A × (E × (ℕ → E × E))) :
    A × (Dir E × (ℕ → E × E)) := (q.1, (ProductStart.dir x₀ q.2.1, q.2.2))

theorem measurable_toDir {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (x₀ : Dir E) : Measurable (toDir (A := A) x₀) := by
  have := ProductStart.dir_meas x₀
  exact measurable_fst.prodMk ((this.comp (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd))

theorem toDir_law {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [Nontrivial E] (x₀ : Dir E) : (gN Λ E).map (toDir x₀) = cycN Λ E := by
  have md := ProductStart.dir_meas x₀
  have e : (toDir x₀ : A × (E × (ℕ → E × E)) → _) = Prod.map id (Prod.map (ProductStart.dir x₀) id) := rfl
  rw [e, gN, ← Measure.map_prod_map _ _ measurable_id (md.prodMap measurable_id), ← Measure.map_prod_map _ _ md measurable_id,
    Measure.map_id, Measure.map_id, ProductStart.dir_law]
  rfl

/-- The start and the kick noise of the trajectory. -/
theorem start_law (i : ℕ) (x₀ : Dir (E i)) :
    ((μ i).prod (gN Λ (E i))).map (fun p => ((p.1, ProductStart.dir x₀ p.2.2.1), p.2.2.2)) =
      ((μ i).prod (unif (E i))).prod (seqL (NL (E i))) := by
  have g := regroup (μ i) Λ (unif (E i)) (seqL (NL (E i)))
  have m2 : Measurable fun p : E i × (A × (Dir (E i) × (ℕ → E i × E i))) => (p.2.1, ((p.1, p.2.2.1), p.2.2.2)) := by fun_prop
  have e : (fun p : E i × (A × (E i × (ℕ → E i × E i))) => ((p.1, ProductStart.dir x₀ p.2.2.1), p.2.2.2)) =
      Prod.snd ∘ (fun p : E i × (A × (Dir (E i) × (ℕ → E i × E i))) => (p.2.1, ((p.1, p.2.2.1), p.2.2.2))) ∘ Prod.map id
        (toDir x₀) := rfl
  have t : (gN Λ (E i)).map (toDir x₀) = Λ.prod ((unif (E i)).prod (seqL (NL (E i)))) := toDir_law x₀
  rw [e, ← Measure.map_map measurable_snd (m2.comp (measurable_id.prodMap (measurable_toDir x₀))),
    ← Measure.map_map m2 (measurable_id.prodMap (measurable_toDir x₀)), ← Measure.map_prod_map _ _ measurable_id
      (measurable_toDir x₀),
    Measure.map_id, t, g, Measure.map_snd_prod, measure_univ, one_smul]

/-- **A trajectory of a coordinate** follows the limit chain from the start `(√D x·e, N(0, 1))`. -/
theorem traj_small (h0 : 0 < h) (hσ : 0 < σ) (hR : 0 < R) {B C₆ B₂ : ℝ} (B0 : 0 ≤ B) (C60 : 0 ≤ C₆) (B20 : 0 ≤ B₂)
    (P : ∀ i, Par (E i) h σ 0 (d i) (κ i) 0) (hK : ∀ i, Nrm (K i) c) (hd : Tendsto d atTop atTop) {J : ℕ}
    (hN : ∀ᶠ i in atTop, Near h σ R B C₆ (d i) (κ i) (K i) J ((μ i).prod (unif (E i)))) {e f : ∀ i, E i} (he : ∀ i, ‖e i‖ = 1)
    (hf : ∀ i, ‖f i‖ = 1) {s : ℕ → ℝ} {s₀ : ℝ} (hs : ∀ i, (K i).adjoint (e i) = s i • f i) (hs₀ : Tendsto s atTop (𝓝 s₀))
    (h2 : ∀ᶠ i in atTop, ∫⁻ X, ENNReal.ofReal ((d i * ⟪e i, X⟫) ^ 2) ∂μ i ≤ ENNReal.ofReal B₂) (x₀ : ∀ i, Dir (E i)) {j : ℕ}
      (hj : j ≤ J) :
    Small atTop (fun i => (μ i).prod (gN Λ (E i))) fun i p =>
      co (d i) (e i) (run (stepK h σ (d i) (κ i) 0 (K i)) (p.1, ProductStart.dir (x₀ i) p.2.2.1) p.2.2.2 j) -
        run (n0 h σ R s₀) ![d i * ⟪e i, p.1⟫, ⟪e i, p.2.2.1⟫] (fun n => ⟪f i, (p.2.2.2 n).1⟫) j := by
  have md := fun i => ProductStart.dir_meas (x₀ i)
  have mT : ∀ i, Measurable fun p : E i × (A × (E i × (ℕ → E i × E i))) => ((p.1, ProductStart.dir (x₀ i) p.2.2.1), p.2.2.2) :=
    fun i => by
    have := md i
    exact (measurable_fst.prodMk (this.comp (by fun_prop))).prodMk (by fun_prop)
  have s1 := (follow h0 hσ hR B0 C60 B20 P hK hd hN he h2 hj).comp (P := fun i => (μ i).prod (gN Λ (E i))) mT
    (.of_forall fun i => start_law i (x₀ i))
  -- the fresh velocity
  have s2 : Small atTop (fun i => (μ i).prod (gN Λ (E i))) fun i p =>
      d i * ⟪e i, (ProductStart.dir (x₀ i) p.2.2.1 : E i)⟫ - ⟪e i, p.2.2.1⟫ := by
    have k : Small atTop (fun i => stdGaussian (E i)) fun i ζ => d i * ⟪e i, (ProductStart.dir (x₀ i) ζ : E i)⟫ - ⟪e i, ζ⟫ := by
      refine small_of_lintegral one_ne_zero (fun i => ?_) ?_
      · have := md i
        have m1 : Measurable fun u : Dir (E i) => d i * ⟪e i, (u : E i)⟫ := by fun_prop
        have m2 : Measurable fun ζ : E i => ⟪e i, ζ⟫ := by fun_prop
        exact ((m1.comp this).sub m2).norm.aemeasurable
      · have t : Tendsto (fun i => ENNReal.ofReal ((√(RadiusCos.mN 2) + 2 * (6 * exp 4)) * (1 / d i))) atTop (𝓝 0) := by
          have := (tendsto_inv_atTop_zero.comp hd).const_mul (√(RadiusCos.mN 2) + 2 * (6 * exp 4))
          rw [mul_zero] at this
          have := ENNReal.tendsto_ofReal this
          rw [ENNReal.ofReal_zero] at this
          exact this.congr fun i => by rw [Function.comp_apply, one_div]
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t (fun _ => zero_le) fun i =>
          dir_moment (by linarith [(P i).d4]) (P i).hD (P i).h16 (he i) (x₀ i)
    refine k.comp (T := fun i (p : E i × (A × (E i × (ℕ → E i × E i)))) => p.2.2.1) (fun i => by fun_prop) (.of_forall fun i =>
      ?_)
    have e1 : (fun p : E i × (A × (E i × (ℕ → E i × E i))) => p.2.2.1) = Prod.fst ∘ Prod.snd ∘ Prod.snd := rfl
    rw [e1, ← Measure.map_map measurable_fst (by fun_prop), ← Measure.map_map measurable_snd measurable_snd,
      Measure.map_snd_prod,
      measure_univ, one_smul, gN, Measure.map_snd_prod, measure_univ, one_smul, Measure.map_fst_prod, measure_univ, one_smul]
  have s3 : Small atTop (fun i => (μ i).prod (gN Λ (E i))) fun i p =>
      co (d i) (e i) (p.1, ProductStart.dir (x₀ i) p.2.2.1) - ![d i * ⟪e i, p.1⟫, ⟪e i, p.2.2.1⟫] := by
    refine small_pi fun a => ?_
    fin_cases a
    · exact (CoordProb.small_zero (F := ℝ)).of_le (.of_forall fun i p => by simp [co])
    · exact s2.of_le (.of_forall fun i p => by simp [co])
  -- the inputs
  have tw : ∀ n, Tight atTop (fun i => (μ i).prod (gN Λ (E i))) fun i p => ⟪f i, (p.2.2.2 n).1⟫ := fun n => by
    have k : Tight atTop (fun i => stdGaussian (E i)) fun i ζ => ⟪f i, ζ⟫ := by
      refine tight_of_lintegral (B := ENNReal.ofReal 2 * ENNReal.ofReal (2 * exp (4 * 1)))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) (fun i => by fun_prop) (.of_forall fun i => ?_)
      refine le_trans (lintegral_mono (g := fun ζ => ENNReal.ofReal 2 * ENNReal.ofReal (exp |⟪f i, ζ⟫|)) fun ζ => ?_) ?_
      · beta_reduce
        rw [← ENNReal.ofReal_mul (by norm_num), Real.norm_eq_abs, sq_abs]
        exact ENNReal.ofReal_le_ofReal (sq_le_exp _)
      · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul_right (exp_one_inner (hf i)) _
    refine k.comp (T := fun i (p : E i × (A × (E i × (ℕ → E i × E i)))) => (p.2.2.2 n).1) (fun i => by fun_prop)
      (.of_forall fun i => ?_)
    have m1 : Measurable fun ω : ℕ → E i × E i => ω n := measurable_pi_apply n
    have e1 : (fun p : E i × (A × (E i × (ℕ → E i × E i))) => (p.2.2.2 n).1) = Prod.fst ∘ (fun ω : ℕ → E i × E i => ω n) ∘
        Prod.snd ∘ Prod.snd ∘ Prod.snd := rfl
    have e2 : (seqL (NL (E i))).map (fun ω : ℕ → E i × E i => ω n) = NL (E i) := Measure.infinitePi_map_eval
      (fun _ : ℕ => NL (E i)) n
    rw [e1, ← Measure.map_map measurable_fst (by fun_prop), ← Measure.map_map m1 (by fun_prop),
      ← Measure.map_map measurable_snd (by fun_prop),
      ← Measure.map_map measurable_snd measurable_snd, Measure.map_snd_prod, measure_univ, one_smul, gN, Measure.map_snd_prod,
        measure_univ,
      one_smul, Measure.map_snd_prod, measure_univ, one_smul, e2, NL, Measure.map_fst_prod, measure_univ, one_smul]
  have s4 := lin_close (h := h) (σ := σ) (R := R) (s₀ := s₀) (s := s) (P := fun i => (μ i).prod (gN Λ (E i)))
    (z := fun i p => co (d i) (e i) (p.1, ProductStart.dir (x₀ i) p.2.2.1)) (z' := fun i p => ![d i * ⟪e i, p.1⟫, ⟪e i,
      p.2.2.1⟫])
    (t := fun i p n => inp (K i) (e i) (p.2.2.2 n)) (w := fun i p n => ⟪f i, (p.2.2.2 n).1⟫) s3 (fun i p n => ?_) hs₀ tw j
  · refine (s1.add s4).of_le (.of_forall fun i p => le_of_eq ?_)
    congr 1
    exact (sub_add_sub_cancel _ _ _).symm
  · change ⟪e i, K i (p.2.2.2 n).1⟫ = _
    rw [← ContinuousLinearMap.adjoint_inner_left, hs, inner_smul_left]; simp

end family

end RTS.CoordRefreshTraj
