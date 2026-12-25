import RTS.Langevin.FixedDimension.DirectionSumsFillBall
import RTS.Langevin.FixedDimension.AbsorbingSets
/-!
# One stationary law on the full state space (part of `res:finiteD`(i))

For every `h > 0`, every friction and every `D ≥ 2` the chain without refreshment has at most one stationary law (`unique`), so a
stationary law is invariant under rotations (`inv_of_stationary`). From a point of an absorbing set `A` the next midpoint is
`z + h a/|a|` for almost every `a`. After two steps the good midpoints fill a ball up to a null set (`ball0`), and further steps
carry the ball to every place (`all_balls`). So two absorbing sets meet.
-/
open MeasureTheory Measure Real ProbabilityTheory Metric Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.FinDUniq
open Sampler NoisyStep FinDBase FinDNull FinDSum

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {h τ b : ℝ} {u₀ : Dir E} {A : Set (E × Dir E)}

/-- Almost every arrival from the midpoint `z` lies in `A`. -/
def Q (h : ℝ) (u₀ : Dir E) (A : Set (E × Dir E)) (z : E) : Prop :=
  ∀ᵐ a ∂(volume : Measure E), (z + (h / 2) • (nrm u₀ a : E), nrm u₀ a) ∈ A

theorem measurable_N (u₀ : Dir E) : Measurable fun a : E => nrm u₀ a :=
  StepMoments.measurable_nrm.comp (measurable_const.prodMk measurable_id)

theorem measurable_Q (h : ℝ) (u₀ : Dir E) (mA : MeasurableSet A) : MeasurableSet {z | Q h u₀ A z} := by
  have m2 : Measurable fun w : E × E => nrm u₀ w.2 := (measurable_N u₀).comp measurable_snd
  have m1 : Measurable fun w : E × E => ((w.1 + (h / 2) • (nrm u₀ w.2 : E), nrm u₀ w.2) : E × Dir E) :=
    (measurable_fst.add ((measurable_subtype_coe.comp m2).const_smul (h / 2))).prodMk m2
  exact measurable_measure_prodMk_left (ν := (volume : Measure E)) (m1 mA.compl) (measurableSet_singleton 0)

/-- The midpoint that follows a point of an absorbing set. -/
theorem start (hE : 2 ≤ Module.finrank ℝ E) (τ0 : τ ≠ 0) (mA : MeasurableSet A) (hA : ∀ s ∈ A, PK E h τ b s Aᶜ = 0) (u₀ : Dir E)
    {s : E × Dir E} (hs : s ∈ A) : Q h u₀ A (md h s) := by
  have m1 : Measurable fun ζ : E => stp h τ b s ζ := (measurable_stp h τ b).comp measurable_prodMk_left
  have h1 : ∀ᵐ ζ ∂stdGaussian E, stp h τ b s ζ ∈ A := by
    have h2 := hA s hs
    rw [← lintegral_indicator_one mA.compl, lint_PK _ _ _ (measurable_one.indicator mA.compl)] at h2
    have m2 : Measurable fun ζ : E => (Aᶜ).indicator (1 : E × Dir E → ℝ≥0∞) (stp h τ b s ζ) :=
        (measurable_one.indicator mA.compl).comp m1
    filter_upwards [(lintegral_eq_zero_iff m2).mp h2] with ζ hζ
    by_contra hn
    have hn : stp h τ b s ζ ∈ Aᶜ := hn
    have hζ : (Aᶜ).indicator (1 : E × Dir E → ℝ≥0∞) (stp h τ b s ζ) = 0 := hζ
    rw [Set.indicator_of_mem hn] at hζ
    exact one_ne_zero hζ
  exact ae_noise hE τ0 (-(b • md h s)) u₀ s.2 (p := fun u' => (md h s + (h / 2) • (u' : E), u') ∈ A) h1

/-- The next midpoint. -/
theorem next (hE : 2 ≤ Module.finrank ℝ E) (τ0 : τ ≠ 0) (mA : MeasurableSet A) (hA : ∀ s ∈ A, PK E h τ b s Aᶜ = 0) {z : E}
    (hQ : Q h u₀ A z) : ∀ᵐ a ∂(volume : Measure E), Q h u₀ A (z + h • dr a) := by
  have nt : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  filter_upwards [hQ, Measure.ae_ne volume (0 : E)] with a ha a0
  have h1 := start hE τ0 mA hA u₀ ha
  have e : md h (z + (h / 2) • (nrm u₀ a : E), nrm u₀ a) = z + h • dr a := by
    rw [md]; simp only
    rw [add_assoc, ← add_smul, add_halves, nrm_coe a0]; rfl
  rwa [e] at h1

/-- The good midpoints fill a ball. -/
theorem ball0 (hE : 2 ≤ Module.finrank ℝ E) (h0 : 0 < h) (τ0 : τ ≠ 0) (mA : MeasurableSet A) (hA : ∀ s ∈ A, PK E h τ b s Aᶜ = 0)
    (nA : A.Nonempty) (u₀ : Dir E) : ∃ c ρ, 0 < ρ ∧ ∀ᵐ z ∂(volume : Measure E).restrict (ball c ρ), Q h u₀ A z := by
  obtain ⟨s, hs⟩ := nA
  exact ball_of_dirs hE (measurable_Q h u₀ mA) h0.ne' ((next hE τ0 mA hA (start hE τ0 mA hA u₀ hs)).mono fun a ha =>
      next hE τ0 mA hA ha)

/-- One step moves the ball by a vector of length `h`. -/
theorem shift_ball (hE : 2 ≤ Module.finrank ℝ E) (τ0 : τ ≠ 0) (mA : MeasurableSet A) (hA : ∀ s ∈ A, PK E h τ b s Aᶜ = 0) {c : E}
    {ρ ρ' : ℝ} (hQ : ∀ᵐ z ∂(volume : Measure E).restrict (ball c ρ), Q h u₀ A z) (hρ : ρ' < ρ) {v : E} (hv : ‖v‖ = 1) :
    ∀ᵐ z ∂(volume : Measure E).restrict (ball (c + h • v) ρ'), Q h u₀ A z := by
  have v0 : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv]; exact one_ne_zero)
  have h1 : ∀ᵐ z ∂(volume : Measure E).restrict (ball c ρ), ∀ᵐ a ∂(volume : Measure E), Q h u₀ A (z + h • dr a) :=
    hQ.mono fun z hz => next hE τ0 mA hA hz
  have m1 : Measurable fun w : E × E => w.1 + h • dr w.2 := measurable_fst.add ((measurable_dr.comp measurable_snd).const_smul h)
  have h2 := (Measure.ae_ae_comm (m1 (measurable_Q h u₀ mA))).mp h1
  have ev : ∀ᶠ a in 𝓝 v, dist (h • dr a) (h • v) < ρ - ρ' := by
    have c1 : ContinuousAt (fun a : E => h • dr a) v := (cd_dr v0).continuousAt.const_smul h
    have e : h • dr v = h • v := by rw [dr, hv, inv_one, one_smul]
    have := Metric.tendsto_nhds.mp c1 (ρ - ρ') (by linarith)
    simpa only [e] using this
  obtain ⟨a, ha, hd⟩ := (Measure.dense_of_ae h2).inter_nhds_nonempty ev
  have ha : ∀ᵐ z ∂(volume : Measure E).restrict (ball c ρ), Q h u₀ A (z + h • dr a) := ha
  have hd : dist (h • dr a) (h • v) < ρ - ρ' := hd
  rw [ae_restrict_iff' measurableSet_ball] at ha
  have h3 : ∀ᵐ z ∂(volume : Measure E), z - h • dr a ∈ ball c ρ → Q h u₀ A z := by
    refine (eventually_add_right_iff (volume : Measure E) (h • dr a) (p := fun z => z - h • dr a ∈ ball c ρ → Q h u₀ A z)).mp ?_
    filter_upwards [ha] with z hz
    rwa [add_sub_cancel_right]
  rw [ae_restrict_iff' measurableSet_ball]
  filter_upwards [h3] with z hz hzb
  refine hz ?_
  rw [mem_ball] at hzb ⊢
  calc dist (z - h • dr a) c = dist z (c + h • dr a) := by rw [dist_eq_norm, dist_eq_norm]; congr 1; abel
    _ ≤ dist z (c + h • v) + dist (c + h • v) (c + h • dr a) := dist_triangle _ _ _
    _ < ρ' + (ρ - ρ') := by
      refine add_lt_add hzb ?_
      rwa [dist_add_left, dist_comm]
    _ = ρ := by ring

omit [MeasurableSpace E] [BorelSpace E] in
/-- A vector of length at most `2` is a sum of two unit vectors. -/
theorem pair_sum (hE : 2 ≤ Module.finrank ℝ E) {d : E} (hd : ‖d‖ ≤ 2) : ∃ v w : E, ‖v‖ = 1 ∧ ‖w‖ = 1 ∧ v + w = d := by
  have nt : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨u, hu, du⟩ : ∃ u : E, ‖u‖ = 1 ∧ d = ‖d‖ • u := by
    by_cases d0 : d = 0
    · obtain ⟨u, hu⟩ := exists_norm_eq E zero_le_one
      exact ⟨u, hu, by rw [d0, norm_zero, zero_smul]⟩
    · have := norm_pos_iff.mpr d0
      exact ⟨‖d‖⁻¹ • d, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ this.ne'],
        by rw [smul_smul, mul_inv_cancel₀ this.ne', one_smul]⟩
  obtain ⟨n, hn, hun, -⟩ := exists_normal hE (0 : E) ⟨u, by simpa using hu⟩
  have hun : ⟪u, n⟫ = 0 := hun
  obtain ⟨m, hm⟩ : ∃ m, m = ‖d‖ := ⟨_, rfl⟩
  rw [← hm] at hd du
  have m0 : 0 ≤ m := by rw [hm]; exact norm_nonneg d
  have p : 0 ≤ 1 - (m / 2) ^ 2 := by nlinarith
  obtain ⟨r, hr⟩ : ∃ r, r = √(1 - (m / 2) ^ 2) := ⟨_, rfl⟩
  have r2 : r ^ 2 = 1 - (m / 2) ^ 2 := by rw [hr, sq_sqrt p]
  have key : ∀ r' : ℝ, r' ^ 2 = 1 - (m / 2) ^ 2 → ‖(m / 2) • u + r' • n‖ = 1 := fun r' h' => by
    have : ‖(m / 2) • u + r' • n‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, hu, hn, inner_smul_left, inner_smul_right, hun, mul_one, mul_one,
          Real.norm_eq_abs,
        Real.norm_eq_abs, sq_abs, sq_abs, h']
      simp
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp this
  refine ⟨(m / 2) • u + r • n, (m / 2) • u + (-r) • n, key r r2, key (-r) (by rw [neg_sq, r2]), ?_⟩
  rw [du, neg_smul]
  have : (m / 2) • u + (m / 2) • u = m • u := by rw [← add_smul, add_halves]
  rw [← this]; abel

/-- **The good midpoints fill every ball.** -/
theorem all_balls (hE : 2 ≤ Module.finrank ℝ E) (h0 : 0 < h) (τ0 : τ ≠ 0) (mA : MeasurableSet A) (hA : ∀ s ∈ A, PK E h τ b s Aᶜ =
    0) {c : E}
    {ρ : ℝ} (hQ : ∀ᵐ z ∂(volume : Measure E).restrict (ball c ρ), Q h u₀ A z) (c' : E) {ρ' : ℝ} (hρ : ρ' < ρ) :
    ∀ᵐ z ∂(volume : Measure E).restrict (ball c' ρ'), Q h u₀ A z := by
  have key : ∀ m : ℕ, ∀ c' : E, ‖c' - c‖ ≤ 2 * h * m → ∀ ρ' < ρ, ∀ᵐ z ∂(volume : Measure E).restrict (ball c' ρ'),
      Q h u₀ A z := by
    intro m
    induction m with
    | zero =>
      intro c' hc ρ' hρ
      have : c' = c := by
        rw [Nat.cast_zero, mul_zero] at hc
        exact sub_eq_zero.mp (norm_le_zero_iff.mp hc)
      rw [this]
      exact ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hρ.le) hQ
    | succ m ih =>
      intro c' hc ρ' hρ
      push_cast at hc
      obtain ⟨ρ₁, r1, r2⟩ := exists_between hρ
      obtain ⟨ρ₂, r3, r4⟩ := exists_between r1
      have m0 : (0 : ℝ) < m + 1 := by positivity
      have mc : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      obtain ⟨v, w, hv, hw, e⟩ := pair_sum hE (d := (h⁻¹ * (m + 1 : ℝ)⁻¹) • (c' - c)) (by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        calc _ ≤ h⁻¹ * (m + 1 : ℝ)⁻¹ * (2 * h * (m + 1)) := by gcongr
          _ = 2 := by field_simp)
      have i1 := ih (c + (m * (m + 1 : ℝ)⁻¹) • (c' - c)) (by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
        calc _ ≤ m * (m + 1 : ℝ)⁻¹ * (2 * h * (m + 1)) := by gcongr
          _ = _ := by field_simp) ρ₁ r2
      have i2 := shift_ball hE τ0 mA hA (shift_ball hE τ0 mA hA i1 r4 hv) r3 hw
      have e2 : c + (m * (m + 1 : ℝ)⁻¹) • (c' - c) + h • v + h • w = c' := by
        rw [add_assoc, ← smul_add, e, smul_smul, add_assoc, ← add_smul]
        have : (m * (m + 1 : ℝ)⁻¹ + h * (h⁻¹ * (m + 1 : ℝ)⁻¹)) = 1 := by field_simp
        rw [this, one_smul]; abel
      rwa [e2] at i2
  refine key ⌈‖c' - c‖ / (2 * h)⌉₊ c' ?_ ρ' hρ
  have := Nat.le_ceil (‖c' - c‖ / (2 * h))
  rwa [div_le_iff₀' (by positivity)] at this

/-- **At most one stationary law on the full state space.** -/
theorem unique (hE : 2 ≤ Module.finrank ℝ E) (h0 : 0 < h) (τ0 : τ ≠ 0) (b : ℝ) {α β : Measure (E × Dir E)}
    [IsProbabilityMeasure α]
    [IsProbabilityMeasure β] (hα : PK E h τ b ∘ₘ α = α) (hβ : PK E h τ b ∘ₘ β = β) : α = β := by
  by_contra hne
  have nt : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨u₀⟩ : Nonempty (Dir E) := (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype
  obtain ⟨A, B, mA, mB, nA, nB, dis, hA, hB⟩ := FinDAbsorb.two hα hβ hne
  obtain ⟨c₁, ρ₁, r1, h1⟩ := ball0 hE h0 τ0 mA hA nA u₀
  obtain ⟨c₂, ρ₂, r2, h2⟩ := ball0 hE h0 τ0 mB hB nB u₀
  have m0 : 0 < min ρ₁ ρ₂ / 2 := by positivity
  have k1 := all_balls hE h0 τ0 mA hA h1 0 (ρ' := min ρ₁ ρ₂ / 2) (by linarith [min_le_left ρ₁ ρ₂])
  have k2 := all_balls hE h0 τ0 mB hB h2 0 (ρ' := min ρ₁ ρ₂ / 2) (by linarith [min_le_right ρ₁ ρ₂])
  have nb : (ae ((volume : Measure E).restrict (ball 0 (min ρ₁ ρ₂ / 2)))).NeBot :=
    ae_restrict_neBot.mpr (measure_ball_pos _ _ m0).ne'
  obtain ⟨z, z1, z2⟩ := (k1.and k2).exists
  obtain ⟨a, a1, a2⟩ := (Filter.Eventually.and z1 z2).exists
  have : (z + (h / 2) • (nrm u₀ a : E), nrm u₀ a) ∈ A ∩ B := ⟨a1, a2⟩
  rw [dis] at this; exact this

/-- A stationary law is invariant under rotations. -/
theorem inv_of_stationary (hE : 2 ≤ Module.finrank ℝ E) (h0 : 0 < h) (τ0 : τ ≠ 0) (b : ℝ) {α : Measure (E × Dir E)}
    [IsProbabilityMeasure α]
    (hα : PK E h τ b ∘ₘ α = α) : Existence.Inv α := by
  intro g
  have mg := (Existence.continuous_rotS g).measurable
  have : IsProbabilityMeasure (α.map (Existence.rotS g)) :=
      (Measure.isProbabilityMeasure_map_iff mg.aemeasurable).mpr inferInstance
  refine unique hE h0 τ0 b ?_ hα
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have m1 : Measurable fun s => f (Existence.rotS g s) := hf.comp mg
  conv_rhs => rw [← hα]
  rw [lintegral_bind (Kernel.aemeasurable _) hf.aemeasurable, lintegral_map hf.lintegral_kernel mg, lintegral_map hf mg,
    lintegral_bind (Kernel.aemeasurable _) m1.aemeasurable]
  refine lintegral_congr fun s => ?_
  rw [PK_inv, lintegral_map hf mg]

end RTS.FinDUniq
