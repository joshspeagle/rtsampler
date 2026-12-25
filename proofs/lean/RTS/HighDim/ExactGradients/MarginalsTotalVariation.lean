import RTS.HighDim.ExactGradients.RadialMapTotalVariation
import RTS.HighDim.ExactGradients.GaussianHighDim
import RTS.HighDim.ExactGradients.LimitScalars

/-!
# Marginals of rotation-invariant laws in total variation (paper: `thm:limit-chain`(ii))

If `μ_i` is rotation-invariant in dimension `D_i → ∞` and `|x|²/D_i → R > 0` in probability, then the law of `k` coordinates
converges to `N(0, R I_k)` in total variation (`marginal`). The coordinates have the law of `ψ_{a,b}(t)` with `t ∼ N(0, I_k)`
independent of `(a, b) = (|x|/√s, 1/s)`, where `s` is the squared length of the other `D - k` components of a standard normal
vector (`RadiusGauss.split`), and `(a, b) → (√R, 0)` in probability.
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.RadiusMarginal

open RadialChain RadiusPolar RadiusTV RadiusGauss RadiusLimit CoordProb ProductStart

section single

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {k : ℕ}

theorem co_smul (f : Fin k → E) (c : ℝ) (g : E) : co f (c • g) = c • co f g := by
  unfold co
  rw [← WithLp.toLp_smul]
  congr 1
  funext j
  simp [real_inner_smul_right]

/-- The coordinates of `|x| g/|g|`. -/
theorem co_dir (f : Fin k → E) (e : Dir E) (x : E) {g : E} (hs : 0 < rest f g) :
    co f (‖x‖ • (dir e g : E)) = psi (‖x‖ / √(rest f g), (rest f g)⁻¹) (co f g) := by
  have g2 : ‖g‖ ^ 2 = rest f g + ‖co f g‖ ^ 2 := by unfold rest; ring
  have g0 : g ≠ 0 := by
    rintro rfl
    rw [norm_zero] at g2
    nlinarith [sq_nonneg ‖co f (0 : E)‖]
  have n0 : 0 < ‖g‖ := norm_pos_iff.mpr g0
  have w0 := sqrt_pos.mpr hs
  have e1 : 1 + (rest f g)⁻¹ * ‖co f g‖ ^ 2 = (‖g‖ / √(rest f g)) ^ 2 := by
    rw [div_pow, sq_sqrt hs.le, g2]; field_simp
  rw [psi, e1, sqrt_sq (by positivity), dir_of e g0, smul_smul, co_smul]
  congr 1
  field_simp

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The event on which the parameters are not close to `(a₀, 0)`. -/
def bad (f : Fin k → E) (a₀ η : ℝ) : Set (E × E) :=
  {p | ¬ (0 < rest f p.2 ∧ |‖p.1‖ / √(rest f p.2) - a₀| < η ∧ (rest f p.2)⁻¹ < η)}

theorem bad_meas (f : Fin k → E) (a₀ η : ℝ) : MeasurableSet (bad f a₀ η) := by
  have m : Measurable fun p : E × E => rest f p.2 := (rest_meas f).comp measurable_snd
  have e : bad f a₀ η = ({p : E × E | 0 < rest f p.2} ∩ ({p : E × E | |‖p.1‖ / √(rest f p.2) - a₀| < η} ∩
      {p : E × E | (rest f p.2)⁻¹ < η}))ᶜ := rfl
  rw [e]
  refine MeasurableSet.compl (MeasurableSet.inter (measurableSet_lt measurable_const m) (MeasurableSet.inter ?_ ?_))
  · exact measurableSet_lt (f := fun p : E × E => |‖p.1‖ / √(rest f p.2) - a₀|) (by fun_prop) measurable_const
  · exact measurableSet_lt (f := fun p : E × E => (rest f p.2)⁻¹) (by fun_prop) measurable_const

/-- The law of the coordinates is a mixture of the laws of `ψ_{a,b}(t)`. -/
theorem marginal_le [Nontrivial E] {f : Fin k → E} (hf : Orthonormal ℝ f) {μ : Measure E} [IsProbabilityMeasure μ] (rot : Rot μ)
    (e : Dir E) {a₀ ε η : ℝ} (ε0 : 0 ≤ ε)
    (near : ∀ a b : ℝ, |a - a₀| < η → 0 ≤ b → b < η → ∀ A : Set (EuclideanSpace ℝ (Fin k)), MeasurableSet A →
      |((stdGaussian (EuclideanSpace ℝ (Fin k))).map (psi (a, b))).real A -
        ((stdGaussian (EuclideanSpace ℝ (Fin k))).map (psi (a₀, 0))).real A| ≤ ε)
    {A : Set (EuclideanSpace ℝ (Fin k))} (hA : MeasurableSet A) :
    μ.map (co f) A ≤ (stdGaussian (EuclideanSpace ℝ (Fin k))).map (psi (a₀, 0)) A + ENNReal.ofReal ε +
      (μ.prod (stdGaussian E)) (bad f a₀ η) := by
  have pp : ∀ q : ℝ × ℝ, IsProbabilityMeasure ((stdGaussian (EuclideanSpace ℝ (Fin k))).map (psi q)) := fun q =>
    (Measure.isProbabilityMeasure_map_iff (psi_meas q).aemeasurable).mpr inferInstance
  have mi : Measurable (A.indicator (1 : EuclideanSpace ℝ (Fin k) → ℝ≥0∞)) := measurable_one.indicator hA
  let H : E → EuclideanSpace ℝ (Fin k) × ℝ → ℝ≥0∞ := fun x q =>
    if 0 < q.2 then A.indicator (1 : EuclideanSpace ℝ (Fin k) → ℝ≥0∞) (psi (‖x‖ / √q.2, q.2⁻¹) q.1) else 1
  have mH : ∀ x, Measurable (H x) := fun x => by
    refine Measurable.ite (measurableSet_lt measurable_const measurable_snd) (mi.comp ?_) measurable_const
    unfold psi
    fun_prop
  have mb := bad_meas f a₀ η
  have s1 : μ.map (co f) A = ∫⁻ x, ∫⁻ g, A.indicator (1 : EuclideanSpace ℝ (Fin k) → ℝ≥0∞) (co f (‖x‖ • (dir e g : E)))
      ∂stdGaussian E ∂μ := by
    have mc : Measurable fun x : E => A.indicator (1 : EuclideanSpace ℝ (Fin k) → ℝ≥0∞) (co f x) := mi.comp (co_meas f)
    rw [← lintegral_indicator_one hA, lintegral_map mi (co_meas f)]
    conv_lhs => rw [← rot_spin rot]
    rw [lint_spin mc]
    refine lintegral_congr fun x => ?_
    have mu : Measurable fun u : Dir E => A.indicator (1 : EuclideanSpace ℝ (Fin k) → ℝ≥0∞) (co f (‖x‖ • (u : E))) :=
      mc.comp (by fun_prop)
    rw [← dir_law e, lintegral_map mu (dir_meas e)]
  have s4 : ∀ x g, ∫⁻ t, H x (t, rest f g) ∂stdGaussian (EuclideanSpace ℝ (Fin k)) ≤
      (stdGaussian (EuclideanSpace ℝ (Fin k))).map (psi (a₀, 0)) A + ENNReal.ofReal ε + (bad f a₀ η).indicator 1 (x, g) :=
          fun x g => by
    by_cases hb : (x, g) ∈ bad f a₀ η
    · rw [Set.indicator_of_mem hb]
      refine le_trans ?_ le_add_self
      refine (lintegral_mono (g := fun _ => 1) fun t => ?_).trans (by simp)
      simp only [H]
      split_ifs
      · exact Set.indicator_le_self' (fun _ _ => bot_le) _
      · exact le_rfl
    · have good := not_not.mp hb
      obtain ⟨g1, g2, g3⟩ := good
      simp only at g1 g2 g3
      rw [Set.indicator_of_notMem hb, add_zero]
      have e1 : ∫⁻ t, H x (t, rest f g) ∂stdGaussian (EuclideanSpace ℝ (Fin k)) =
          (stdGaussian (EuclideanSpace ℝ (Fin k))).map (psi (‖x‖ / √(rest f g), (rest f g)⁻¹)) A := by
        rw [← lintegral_indicator_one hA, lintegral_map mi (psi_meas _)]
        refine lintegral_congr fun t => ?_
        simp only [H, if_pos g1]
      rw [e1]
      have h := (abs_le.mp (near _ _ g2 (inv_nonneg.mpr g1.le) g3 A hA)).2
      rw [← ofReal_measureReal, ← ofReal_measureReal (μ := (stdGaussian (EuclideanSpace ℝ (Fin k))).map (psi (a₀, 0))),
        ← ENNReal.ofReal_add measureReal_nonneg ε0]
      exact ENNReal.ofReal_le_ofReal (by linarith)
  rw [s1]
  calc ∫⁻ x, ∫⁻ g, A.indicator (1 : EuclideanSpace ℝ (Fin k) → ℝ≥0∞) (co f (‖x‖ • (dir e g : E))) ∂stdGaussian E ∂μ
      ≤ ∫⁻ x, ∫⁻ g, H x (co f g, rest f g) ∂stdGaussian E ∂μ := by
        refine lintegral_mono fun x => lintegral_mono fun g => ?_
        simp only [H]
        split_ifs with hs
        · rw [co_dir f e x hs]
        · exact Set.indicator_le_self' (fun _ _ => bot_le) _
    _ = ∫⁻ x, ∫⁻ g, ∫⁻ t, H x (t, rest f g) ∂stdGaussian (EuclideanSpace ℝ (Fin k)) ∂stdGaussian E ∂μ :=
        lintegral_congr fun x => lint_split hf (mH x)
    _ ≤ ∫⁻ x, ∫⁻ g, ((stdGaussian (EuclideanSpace ℝ (Fin k))).map (psi (a₀, 0)) A + ENNReal.ofReal ε +
          (bad f a₀ η).indicator 1 (x, g)) ∂stdGaussian E ∂μ := lintegral_mono fun x => lintegral_mono fun g => s4 x g
    _ = ∫⁻ p, ((stdGaussian (EuclideanSpace ℝ (Fin k))).map (psi (a₀, 0)) A + ENNReal.ofReal ε +
          (bad f a₀ η).indicator 1 p) ∂μ.prod (stdGaussian E) :=
        (lintegral_prod _ (measurable_const.add (measurable_one.indicator mb)).aemeasurable).symm
    _ = _ := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, lintegral_indicator_one mb]

end single

variable {E : ℕ → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
  [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] [∀ i, Nontrivial (E i)] {μ : ∀ i, Measure (E i)}
  [∀ i, IsProbabilityMeasure (μ i)] {R : ℝ} {k : ℕ}

/-- The squared length of the other components is `D (1 + o(1))`. -/
theorem rest_small (dim : Tendsto (fun i => (Module.finrank ℝ (E i) : ℝ)) atTop atTop) {f : ∀ i, Fin k → E i}
    (hf : ∀ i, Orthonormal ℝ (f i)) :
    Small atTop (fun i => stdGaussian (E i)) fun i g => rest (f i) g / Module.finrank ℝ (E i) - 1 := by
  have a := gauss_norm (E := E) dim
  have inv : Tendsto (fun i => (Module.finrank ℝ (E i) : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp dim
  have b : Small atTop (fun i => stdGaussian (E i)) fun i g => ∑ j : Fin k,
      (Module.finrank ℝ (E i) : ℝ)⁻¹ * (⟪f i j, g⟫ * ⟪f i j, g⟫) :=
    small_sum _ fun j _ => by
      have t := gauss_tight (l := atTop) (e := fun i => f i j) fun i => (hf i).1 j
      exact (small_det (P := fun i => stdGaussian (E i)) inv).mul_tight (t.mul t)
  refine (a.sub b).of_le (.of_forall fun i g => le_of_eq ?_)
  congr 1
  rw [rest, co_sq, sub_div, ← Finset.mul_sum, div_eq_inv_mul (∑ j, _)]
  simp only [sq]
  ring

/-- The parameters of the mixture converge in probability to `(√R, 0)`. -/
theorem bad_lim (c : Conc μ R) (R0 : 0 ≤ R) {f : ∀ i, Fin k → E i} (hf : ∀ i, Orthonormal ℝ (f i)) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun i => ((μ i).prod (stdGaussian (E i))) (bad (f i) √R η)) atTop (𝓝 0) := by
  have m1 : ∀ i, ((μ i).prod (stdGaussian (E i))).map Prod.fst = μ i := fun i => by
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have m2 : ∀ i, ((μ i).prod (stdGaussian (E i))).map Prod.snd = stdGaussian (E i) := fun i => by
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have r1 : Small atTop (fun i => (μ i).prod (stdGaussian (E i))) fun i z => ‖z.1‖ ^ 2 / Module.finrank ℝ (E i) - R :=
    Small.comp (P := fun i => (μ i).prod (stdGaussian (E i))) (T := fun i => (Prod.fst : E i × E i → E i)) c.rad
      (fun i => measurable_fst) (.of_forall m1)
  have r2 : Small atTop (fun i => (μ i).prod (stdGaussian (E i))) fun i z => rest (f i) z.2 / Module.finrank ℝ (E i) - 1 :=
    Small.comp (P := fun i => (μ i).prod (stdGaussian (E i))) (T := fun i => (Prod.snd : E i × E i → E i)) (rest_small c.dim hf)
      (fun i => measurable_snd) (.of_forall m2)
  have r12 : Small atTop (fun i => (μ i).prod (stdGaussian (E i))) fun i z =>
      (‖z.1‖ ^ 2 / Module.finrank ℝ (E i), rest (f i) z.2 / Module.finrank ℝ (E i)) - (R, (1 : ℝ)) :=
    (small_prod r1 r2).of_le (.of_forall fun i z => le_rfl)
  have q1 : Small atTop (fun i => (μ i).prod (stdGaussian (E i))) fun i z => ‖z.1‖ / √(rest (f i) z.2) - √R := by
    have cc : ContinuousAt (fun q : ℝ × ℝ => √(q.1 / q.2)) (R, 1) :=
      continuous_sqrt.continuousAt.comp (continuousAt_fst.div continuousAt_snd one_ne_zero)
    refine (r12.cont cc).of_le (.of_forall fun i z => le_of_eq ?_)
    have D0 : (Module.finrank ℝ (E i) : ℝ) ≠ 0 := by linarith [dim_pos (E i)]
    simp only [div_one]
    rw [div_div_div_cancel_right₀ D0, sqrt_div (sq_nonneg _), sqrt_sq (norm_nonneg _)]
  have q2 : Small atTop (fun i => (μ i).prod (stdGaussian (E i))) fun i z => (rest (f i) z.2)⁻¹ := by
    have h1 := r2.cont (g := fun x : ℝ => x⁻¹) (continuousAt_inv₀ one_ne_zero)
    have inv : Tendsto (fun i => (Module.finrank ℝ (E i) : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp c.dim
    refine ((small_det (P := fun i => (μ i).prod (stdGaussian (E i))) inv).mul_tight (small_tight h1)).of_le
      (.of_forall fun i z => le_of_eq ?_)
    have D0 : (Module.finrank ℝ (E i) : ℝ) ≠ 0 := by linarith [dim_pos (E i)]
    congr 1
    rw [inv_div]; field_simp
  have q := small_prod (small_prod q1 q2) r2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (q (min η 1) (lt_min hη one_pos)) (fun _ => bot_le)
      fun i => ?_
  refine measure_mono fun z hz => ?_
  by_contra hc
  rw [Set.mem_setOf_eq, not_le, Prod.norm_mk, Prod.norm_mk, max_lt_iff, max_lt_iff] at hc
  obtain ⟨⟨h1, h2⟩, h3⟩ := hc
  refine hz ⟨?_, h1.trans_le (min_le_left _ _), (le_abs_self _).trans_lt (h2.trans_le (min_le_left _ _))⟩
  have h4 := (abs_lt.mp (h3.trans_le (min_le_right _ _))).1
  have D0 : 0 < (Module.finrank ℝ (E i) : ℝ) := by linarith [dim_pos (E i)]
  have : 0 < rest (f i) z.2 / Module.finrank ℝ (E i) := by linarith
  exact (div_pos_iff_of_pos_right D0).mp this

/-- **`thm:limit-chain`(ii)**: `k` coordinates of a rotation-invariant law with `|x|²/D → R` converge to `N(0, R I_k)` in total
variation. -/
theorem marginal (c : Conc μ R) (R0 : 0 < R) (rot : ∀ i, Rot (μ i)) {f : ∀ i, Fin k → E i} (hf : ∀ i, Orthonormal ℝ (f i)) :
    Tendsto (fun i => tvDist ((μ i).map (co (f i))) ((stdGaussian (EuclideanSpace ℝ (Fin k))).map fun t => √R • t)) atTop
        (𝓝 0) := by
  have ez : (fun t : EuclideanSpace ℝ (Fin k) => √R • t) = psi (√R, 0) := funext fun t => (psi_zero _ t).symm
  rw [ez]
  have pp : ∀ q : ℝ × ℝ, IsProbabilityMeasure ((stdGaussian (EuclideanSpace ℝ (Fin k))).map (psi q)) := fun q =>
    (Measure.isProbabilityMeasure_map_iff (psi_meas q).aemeasurable).mpr inferInstance
  have pm : ∀ i, IsProbabilityMeasure ((μ i).map (co (f i))) := fun i =>
    (Measure.isProbabilityMeasure_map_iff (co_meas (f i)).aemeasurable).mpr inferInstance
  refine tendsto_order.mpr ⟨fun a ha => .of_forall fun i => ha.trans_le ENNReal.toReal_nonneg, fun a ha => ?_⟩
  obtain ⟨η, η0, near⟩ := tv_near (V := EuclideanSpace ℝ (Fin k)) (sqrt_pos.mpr R0) (ε := a / 8) (by positivity)
  have ev := (tendsto_order.mp (bad_lim c R0.le hf η0)).2 (ENNReal.ofReal (a / 8)) (ENNReal.ofReal_pos.mpr (by positivity))
  filter_upwards [ev] with i hi
  obtain ⟨e⟩ : Nonempty (Dir (E i)) := by
    obtain ⟨v, hv⟩ := exists_norm_eq (E i) (zero_le_one' ℝ)
    exact ⟨⟨v, by simpa using hv⟩⟩
  have one : ∀ A : Set (EuclideanSpace ℝ (Fin k)), MeasurableSet A →
      ((μ i).map (co (f i))).real A ≤ ((stdGaussian (EuclideanSpace ℝ (Fin k))).map (psi (√R, 0))).real A + a / 4 :=
          fun A hA => by
    have h := (marginal_le (hf i) (rot i) e (by positivity) near hA).trans (add_le_add le_rfl hi.le)
    rw [← ofReal_measureReal, ← ofReal_measureReal (μ := (stdGaussian (EuclideanSpace ℝ (Fin k))).map (psi (√R, 0))),
      ← ENNReal.ofReal_add measureReal_nonneg (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
    linarith
  refine (tvDist_le_of_sets _ _ (ε := a / 4) fun A hA => ?_).trans_lt (by linarith)
  have h1 := one A hA
  have h2 := one Aᶜ hA.compl
  rw [measureReal_compl hA, measureReal_compl hA, probReal_univ, probReal_univ] at h2
  rw [abs_le]; constructor <;> linarith

end RTS.RadiusMarginal
