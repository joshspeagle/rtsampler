import RTS.Concentration.UnequalScales.EquilibriumStart
import RTS.Concentration.UnequalScales.FixedPointExpansion
import RTS.Concentration.UnequalScales.MomentsConverge
import RTS.Concentration.UnequalScales.Symmetry

/-!
# The bias of the steps for unequal curvatures

This file belongs to `prop:f-unequal-steps`, the bias of the steps for unequal curvatures, in the second online appendix of the constant-speed
paper. It contains the main theorem, `bias_of_steps`, and an example with two groups of coordinates (`two_groups`).

The sampler runs on the normal target `π ∝ exp (-Σ_i ω_i² x_i² / 2)`, the scores have normal errors with the variance `σ² = 2 γn / h`, and a partial refresh with
the friction `γr` follows every step. The coordinates belong to finitely many groups with the scales `ω g`, and the fractions of the groups tend to `p g` as
the dimension tends to infinity. The definitions `path` and `runLaw` repeat those of the paper word for word.
-/

open Filter Topology Set Real MeasureTheory ProbabilityTheory
open scoped ENNReal Gradient
open RTS.CoordProb RTS.CoordPath

namespace RTS.UnequalScales

/-! ### The run of the sampler -/

section run

variable {S Ω : Type*}

/-- **The states of a chain.** The state after `k` steps, if the chain starts at `z` and the step `k + 1` uses the random numbers `ω k`. -/
def path (F : S → Ω → S) (z : S) (ω : ℕ → Ω) : ℕ → S
  | 0 => z
  | k + 1 => F (path F z ω k) (ω k)

variable [MeasurableSpace S] [MeasurableSpace Ω]

/-- **The law of all random numbers of a run**: a start with the law `start`, and independent random numbers of the law `ρ` for every
step. -/
noncomputable def runLaw (start : Measure S) (ρ : Measure Ω) [IsProbabilityMeasure ρ] : Measure (S × (ℕ → Ω)) :=
  start.prod (Measure.infinitePi fun _ => ρ)

omit [MeasurableSpace S] [MeasurableSpace Ω] in
theorem path_eq (F : S → Ω → S) (z : S) (ω : ℕ → Ω) (n : ℕ) : path F z ω n = run (fun q => F q.1 q.2) z ω n := by
  induction n with
  | zero => rfl
  | succ n ih => change F (path F z ω n) (ω n) = F (run (fun q => F q.1 q.2) z ω n) (ω n); rw [ih]

theorem path_meas {F : S → Ω → S} (hF : Measurable fun q : S × Ω => F q.1 q.2) (n : ℕ) :
    Measurable fun q : S × (ℕ → Ω) => path F q.1 q.2 n := by
  simp only [path_eq]; exact measurable_run hF n

/-- The law of the state after `n` steps. -/
theorem path_law {F : S → Ω → S} (hF : Measurable fun q : S × Ω => F q.1 q.2) (start : Measure S) [IsProbabilityMeasure start] (ρ : Measure Ω)
    [IsProbabilityMeasure ρ] (n : ℕ) : (runLaw start ρ).map (fun q => path F q.1 q.2 n) = (law (fun q => F q.1 q.2) ρ)^[n] start := by
  have p : IsProbabilityMeasure ((law (fun q : S × Ω => F q.1 q.2) ρ)^[n] start) := prob_iter hF n
  have k : Measurable fun q : S × (ℕ → Ω) => (run (fun q => F q.1 q.2) q.1 q.2 n, q.2 n) :=
    (measurable_run hF n).prodMk ((measurable_pi_apply n).comp measurable_snd)
  have e : (fun q : S × (ℕ → Ω) => path F q.1 q.2 n) = Prod.fst ∘ fun q => (run (fun q => F q.1 q.2) q.1 q.2 n, q.2 n) :=
    funext fun q => path_eq F q.1 q.2 n
  have r := run_law (μ := start) (N := ρ) hF n
  change (start.prod (seqL ρ)).map _ = _
  rw [e, ← Measure.map_map measurable_fst k, r, Measure.map_fst_prod, measure_univ, one_smul]

end run

/-! ### The limit of the variances -/

/-- **Convergence of means.** If `X j` converges in probability to `a` and the second moments are bounded, then the means converge to `a`. -/
theorem tendsto_mean {J : Type*} {l : Filter J} {Ω : J → Type*} [∀ j, MeasurableSpace (Ω j)] {P : ∀ j, Measure (Ω j)} [∀ j, IsProbabilityMeasure (P j)]
    {X : ∀ j, Ω j → ℝ} (mX : ∀ j, Measurable (X j)) {a : ℝ} (h : Small l P fun j ω => X j ω - a) {K : ℝ}
    (hK : ∀ᶠ j in l, ∫⁻ ω, ENNReal.ofReal (X j ω ^ 2) ∂P j ≤ ENNReal.ofReal K) : Tendsto (fun j => ∫ ω, X j ω ∂P j) l (𝓝 a) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨M, hM⟩ : ∃ M, M = 2 * max K 0 + 2 * a ^ 2 + 1 := ⟨_, rfl⟩
  have K0 := le_max_right K 0
  have M0 : 0 < M := by rw [hM]; positivity
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = ε / (4 * M) := ⟨_, rfl⟩
  have δ0 : 0 < δ := by rw [hδ]; positivity
  have small : ∀ᶠ j in l, P j {ω | ε / 4 ≤ ‖X j ω - a‖} ≤ ENNReal.ofReal (ε * δ / 4) :=
    (ENNReal.tendsto_nhds_zero.mp (h (ε / 4) (by positivity))) _ (ENNReal.ofReal_pos.mpr (by positivity))
  filter_upwards [hK, small] with j h1 h2
  have i2 : Integrable (fun ω => X j ω ^ 2) (P j) :=
    (lintegral_ofReal_ne_top_iff_integrable ((mX j).pow_const 2).aestronglyMeasurable (.of_forall fun ω => sq_nonneg _)).mp
      (h1.trans_lt ENNReal.ofReal_lt_top).ne
  have i1 : Integrable (X j) (P j) := ((memLp_two_iff_integrable_sq (mX j).aestronglyMeasurable).mpr i2).integrable one_le_two
  have b2 : ∫ ω, X j ω ^ 2 ∂P j ≤ max K 0 := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun ω => sq_nonneg _) ((mX j).pow_const 2).aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal K0 (h1.trans (ENNReal.ofReal_le_ofReal (le_max_left K 0)))
  have ms : MeasurableSet {ω | ε / 4 ≤ ‖X j ω - a‖} := measurableSet_le measurable_const ((mX j).sub_const a).norm
  have b3 : (P j).real {ω | ε / 4 ≤ ‖X j ω - a‖} ≤ ε * δ / 4 := ENNReal.toReal_le_of_le_ofReal (by positivity) h2
  have i3 : Integrable ({ω | ε / 4 ≤ ‖X j ω - a‖}.indicator fun _ => (1 : ℝ)) (P j) := (integrable_const 1).indicator ms
  -- The elementary bound of `|X - a|` by a constant, a multiple of the square and an indicator.
  have key : ∀ ω, ‖X j ω - a‖ ≤ ε / 4 + δ * (X j ω ^ 2 + a ^ 2) + 1 / (2 * δ) * {ω | ε / 4 ≤ ‖X j ω - a‖}.indicator (fun _ => (1 : ℝ)) ω := fun ω => by
    by_cases hω : ω ∈ {ω | ε / 4 ≤ ‖X j ω - a‖}
    · rw [indicator_of_mem hω, mul_one]
      have s : ‖X j ω - a‖ ^ 2 ≤ 2 * (X j ω ^ 2 + a ^ 2) := by rw [norm_eq_abs, sq_abs]; nlinarith [sq_nonneg (X j ω + a)]
      have t : ‖X j ω - a‖ ≤ δ / 2 * ‖X j ω - a‖ ^ 2 + 1 / (2 * δ) := by
        have : 0 ≤ (δ * ‖X j ω - a‖ - 1) ^ 2 / (2 * δ) := by positivity
        have e : (δ * ‖X j ω - a‖ - 1) ^ 2 / (2 * δ) = δ / 2 * ‖X j ω - a‖ ^ 2 + 1 / (2 * δ) - ‖X j ω - a‖ := by field_simp; ring
        linarith
      nlinarith [mul_le_mul_of_nonneg_left s (by positivity : 0 ≤ δ / 2)]
    · rw [indicator_of_notMem hω, mul_zero, add_zero]
      have : ‖X j ω - a‖ < ε / 4 := not_le.mp hω
      have : 0 ≤ δ * (X j ω ^ 2 + a ^ 2) := by positivity
      linarith
  have ic : Integrable (fun ω => δ * (X j ω ^ 2 + a ^ 2)) (P j) := (i2.add (integrable_const _)).const_mul δ
  have ib : Integrable (fun ω => ε / 4 + δ * (X j ω ^ 2 + a ^ 2)) (P j) := (integrable_const _).add ic
  rw [dist_eq_norm]
  calc ‖∫ ω, X j ω ∂P j - a‖ = ‖∫ ω, (X j ω - a) ∂P j‖ := by rw [integral_sub i1 (integrable_const a), integral_const]; simp
    _ ≤ ∫ ω, ‖X j ω - a‖ ∂P j := norm_integral_le_integral_norm _
    _ ≤ ∫ ω, (ε / 4 + δ * (X j ω ^ 2 + a ^ 2) + 1 / (2 * δ) * {ω | ε / 4 ≤ ‖X j ω - a‖}.indicator (fun _ => (1 : ℝ)) ω) ∂P j :=
        integral_mono (i1.sub (integrable_const a)).norm (ib.add (i3.const_mul _)) key
    _ = ε / 4 + δ * (∫ ω, X j ω ^ 2 ∂P j + a ^ 2) + 1 / (2 * δ) * (P j).real {ω | ε / 4 ≤ ‖X j ω - a‖} := by
        rw [integral_add ib (i3.const_mul _), integral_add (integrable_const _) ic, integral_const_mul δ, integral_add i2 (integrable_const _),
          integral_const_mul (1 / (2 * δ)), integral_indicator_const _ ms]
        simp
    _ ≤ ε / 4 + δ * (max K 0 + a ^ 2) + 1 / (2 * δ) * (ε * δ / 4) := by gcongr
    _ < ε := by
        have e1 : 1 / (2 * δ) * (ε * δ / 4) = ε / 8 := by field_simp; ring
        have e2 : δ * M = ε / 4 := by rw [hδ]; field_simp
        have e3 : δ * (max K 0 + a ^ 2) ≤ δ * M := mul_le_mul_of_nonneg_left (by rw [hM]; nlinarith [sq_nonneg a]) δ0.le
        rw [e1]; linarith

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The variances in high dimension.** The variance of a coordinate of the group `g` after `n` passes converges to the iterate of the recursion, divided by
the fraction of the group. -/
theorem tendsto_variance {m : Groups ι} {J : Type*} {l : Filter J} {D : J → ℕ} {grp : ∀ j, Fin (D j) → ι} (H : Fractions m l D grp) {h : ℝ} (h0 : 0 < h)
    (orb : ∀ n : ℕ, (h, (next m h)^[n] (start m)) ∈ good m ∧ ∑ g, ((next m h)^[n] (start m)).2.2 g = 1) (n : ℕ) {g : ι} {i : ∀ j, Fin (D j)}
    (hi : ∀ j, grp j (i j) = g) :
    Tendsto (fun j => Var[fun z : State (EuclideanSpace ℝ (Fin (D j))) => z.1 (i j); stateLaw m h (grp j) n]) l
      (𝓝 (((next m h)^[n] (start m)).1 g / m.p g)) := by
  have p : ∀ j, IsProbabilityMeasure (stateLaw m h (grp j) n) := fun j => stateLaw_prob m h (grp j) n
  have d0 : ∀ j, 0 < D j := fun j => Fin.pos (i j)
  have s : Small l (fun j => stateLaw m h (grp j) n) fun j z => av (grp j) z.1 z.1 g - ((next m h)^[n] (start m)).1 g :=
    (conv H h0 orb n).of_le (.of_forall fun j z => (norm_le_pi_norm (f := (mo (grp j) z - (next m h)^[n] (start m)).1) g).trans (norm_fst_le _))
  have t := tendsto_mean (fun j => measurable_av measurable_fst measurable_fst (grp j) g) s
    (.of_forall fun j => av_sq_size m (d0 j) h0.le (grp j) n g)
  refine (t.div (H.frac g) (m.p_pos g).ne').congr fun j => ?_
  have c0 : 0 < ((Finset.univ.filter fun k => grp j k = g).card : ℝ) / D j :=
    div_pos (by exact_mod_cast Finset.card_pos.mpr ⟨i j, by simp [hi j]⟩) (by exact_mod_cast d0 j)
  change (∫ z, av (grp j) z.1 z.1 g ∂stateLaw m h (grp j) n) / (((Finset.univ.filter fun k => grp j k = g).card : ℝ) / D j) = _
  rw [← variance_eq m (d0 j) h0.le (grp j) n (hi j), mul_div_cancel_right₀ _ c0.ne']

/-! ### The main theorem -/

/-- **The variance of the steps is at most `M h² / 4`**, for every division of the friction between the noise and the refreshes. -/
theorem coefficient_le {G M w x : ℝ} (w0 : 0 ≤ w) (w1 : w ≤ 1) (G0 : 0 ≤ G) (GM : G ≤ M) (x0 : 0 ≤ x) (xM : x ≤ M) :
    |G / 12 - x / 4 + w / 4 * (x - G)| ≤ M / 4 := by
  have a := mul_nonneg (sub_nonneg.mpr w1) (sub_nonneg.mpr xM)
  have b := mul_nonneg w0 (sub_nonneg.mpr GM)
  have c := mul_nonneg w0 G0
  have d := mul_nonneg (sub_nonneg.mpr w1) x0
  rw [abs_le]; constructor <;> nlinarith

/-- **The bias of the steps for unequal curvatures.** The target is normal with the variances `1 / ω_i²`, where the coordinates belong to finitely many groups with the
scales `ω g > 0`, and the fraction of the group `g` tends to `p g > 0`. The scores have normal errors with the variance `σ² = 2 γn / h`, and a partial refresh with
the friction `γr` follows every step. At least one of the frictions `γn, γr ≥ 0` is positive. The chain starts in equilibrium. Then there are `h₀, C, c > 0` such that
for all `0 < h ≤ h₀` there are numbers `A n g` and `A' g` with the following properties.

1. For every number `n` of steps, the variance of a coordinate of the group `g` after `n` steps tends to `A n g` as the dimension `D` tends to infinity.
2. `A n g` tends to `A' g` for `n → ∞`, and the difference is at most `C h exp (-c n h)`.
3. `ω² A' = 1 + σ² h² / 12 - σ⁴ h⁴ / 720 + h² (G / 12 - ω² / 4 + (w / 4) (ω² - G))` up to `C h³`, where `G = Σ p ω²` and `w = γn / (γn + γr)`.
4. Apart from the heat of the noise `σ² h² / 12 - σ⁴ h⁴ / 720`, which is the same in all directions, the steps change the variance of a coordinate by at most the
fraction `M h² / 4 + C h³`, where `M` is the largest `ω²`. -/
theorem bias_of_steps {ω p : ι → ℝ} (hω : ∀ g, 0 < ω g) (hp : ∀ g, 0 < p g) (sp : ∑ g, p g = 1) {γn γr : ℝ} (hn : 0 ≤ γn) (hr : 0 ≤ γr) (hγ : 0 < γn + γr)
    {G w M : ℝ} (hG : G = ∑ g, p g * ω g ^ 2) (hw : w = γn / (γn + γr)) (hM : ∀ g, ω g ^ 2 ≤ M) :
    ∃ h₀ C c : ℝ, 0 < h₀ ∧ 0 < C ∧ 0 < c ∧ ∀ h, 0 < h → h ≤ h₀ → ∀ σ, 0 ≤ σ → σ ^ 2 = 2 * γn / h → ∃ (A : ℕ → ι → ℝ) (A' : ι → ℝ),
      (∀ (D : ℕ → ℕ) (grp : ∀ j, Fin (D j) → ι), Tendsto D atTop atTop →
        (∀ g, Tendsto (fun j => ((Finset.univ.filter fun i => grp j i = g).card : ℝ) / D j) atTop (𝓝 (p g))) →
        ∀ (n : ℕ) (g : ι) (i : ∀ j, Fin (D j)), (∀ j, grp j (i j) = g) →
          Tendsto (fun j => Var[fun q => (path (pass h γr (noisy (fun x => -∇ (potential (fun g => ω g ^ 2) (grp j)) x) σ)) q.1 q.2 n).1 (i j);
            runLaw (equilibrium (potential (fun g => ω g ^ 2) (grp j))) (normalDraws (EuclideanSpace ℝ (Fin (D j))))]) atTop (𝓝 (A n g))) ∧
      (∀ (n : ℕ) (g : ι), |A n g - A' g| ≤ C * h * exp (-(c * n * h))) ∧
      (∀ g, |ω g ^ 2 * A' g - (1 + σ ^ 2 * h ^ 2 / 12 - σ ^ 4 * h ^ 4 / 720 + h ^ 2 * (G / 12 - ω g ^ 2 / 4 + w / 4 * (ω g ^ 2 - G)))| ≤ C * h ^ 3) ∧
      ∀ g, |ω g ^ 2 * A' g - (1 + σ ^ 2 * h ^ 2 / 12 - σ ^ 4 * h ^ 4 / 720)| ≤ M * h ^ 2 / 4 + C * h ^ 3 := by
  obtain ⟨m, ml, mp, mn, mr⟩ : ∃ m : Groups ι, m.l = (fun g => ω g ^ 2) ∧ m.p = p ∧ m.γn = γn ∧ m.γr = γr :=
    ⟨⟨fun g => ω g ^ 2, p, γn, γr, fun g => pow_pos (hω g) 2, hp, sp, hn, hr, hγ⟩, rfl, rfl, rfl, rfl⟩
  have eG : mean m = G := by rw [mean, hG, ml, mp]
  obtain ⟨h₁, C₁, q, h1, C1, q0, orb⟩ := orbit m
  -- The fixed points form a family as in `FixedPointExpansion.lean`.
  have ex : ∀ h, 0 < h → h ≤ h₁ → ∃ zs : Moments ι, ∑ g, zs.2.2 g = 1 ∧ (h, zs) ∈ good m ∧ next m h zs = zs ∧ ‖zs - start m‖ ≤ C₁ * h ∧
      ∀ n : ℕ, ‖(next m h)^[n] (start m) - zs‖ ≤ C₁ * h * exp (-(q * h * n)) := fun h a b => (orb h a b).2
  choose! z hz using ex
  have near : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h ∧ h ≤ h₁ := Ioc_mem_nhdsGT h1
  have F : Family m z := ⟨near.mono fun h a => (hz h a.1 a.2).2.2.1, near.mono fun h a => (hz h a.1 a.2).1, near.mono fun h a => (hz h a.1 a.2).2.1,
    C₁, near.mono fun h a => (hz h a.1 a.2).2.2.2.1⟩
  choose B hB using fun g => (expansion F g).bound
  obtain ⟨h₂, h2, sub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (eventually_all.mpr hB)
  obtain ⟨P, hP⟩ : ∃ P, P = ∑ g, 1 / p g := ⟨_, rfl⟩
  have P0 : 0 ≤ P := by rw [hP]; exact Finset.sum_nonneg fun g _ => (one_div_pos.mpr (hp g)).le
  have Pg : ∀ g, 1 / p g ≤ P := fun g => by
    rw [hP]; exact Finset.single_le_sum (f := fun g => 1 / p g) (fun g _ => (one_div_pos.mpr (hp g)).le) (Finset.mem_univ g)
  have Bg : ∀ g, B g ≤ ∑ k, |B k| := fun g => (le_abs_self _).trans (Finset.single_le_sum (f := fun k => |B k|) (fun k _ => abs_nonneg _) (Finset.mem_univ g))
  have B0 : 0 ≤ ∑ k, |B k| := Finset.sum_nonneg fun k _ => abs_nonneg _
  obtain ⟨C, hC⟩ : ∃ C, C = C₁ * P + ∑ k, |B k| + 1 := ⟨_, rfl⟩
  have CP : 0 ≤ C₁ * P := mul_nonneg C1 P0
  refine ⟨min h₁ h₂, C, q, lt_min h1 h2, by rw [hC]; linarith, q0, fun h h0 hh σ σ0 hσ => ?_⟩
  obtain ⟨-, -, -, -, rate⟩ := hz h h0 (hh.trans (min_le_left _ _))
  have orb' := (orb h h0 (hh.trans (min_le_left _ _))).1
  have es : σ = sig m h := by rw [sig, mn, ← hσ, sqrt_sq σ0]
  have s2 : σ ^ 2 * h ^ 2 = 2 * γn * h := by rw [hσ]; field_simp
  have s4 : σ ^ 4 * h ^ 4 = 4 * γn ^ 2 * h ^ 2 := by rw [show σ ^ 4 * h ^ 4 = (σ ^ 2 * h ^ 2) ^ 2 by ring, s2]; ring
  -- The expansion of the fixed point.
  have third : ∀ g, |ω g ^ 2 * ((z h).1 g / p g) - (1 + σ ^ 2 * h ^ 2 / 12 - σ ^ 4 * h ^ 4 / 720 + h ^ 2 * (G / 12 - ω g ^ 2 / 4 + w / 4 * (ω g ^ 2 - G)))| ≤
      C * h ^ 3 := fun g => by
    have b := sub ⟨h0, hh.trans (min_le_right _ _)⟩ g
    simp only [norm_eq_abs, abs_of_pos (pow_pos h0 3), ml, mp, mn, mr, eG] at b
    have e : ω g ^ 2 * ((z h).1 g / p g) - (1 + σ ^ 2 * h ^ 2 / 12 - σ ^ 4 * h ^ 4 / 720 + h ^ 2 * (G / 12 - ω g ^ 2 / 4 + w / 4 * (ω g ^ 2 - G))) =
        ω g ^ 2 * (z h).1 g / p g - 1 - γn * h / 6 + γn ^ 2 * h ^ 2 / 180 - h ^ 2 * (G / 12 - ω g ^ 2 / 4 + γn / (γn + γr) / 4 * (ω g ^ 2 - G)) := by
      rw [hw, s2, s4]; ring
    rw [e]
    exact b.trans (mul_le_mul_of_nonneg_right (by rw [hC]; linarith [Bg g]) (pow_pos h0 3).le)
  refine ⟨fun n g => ((next m h)^[n] (start m)).1 g / p g, fun g => (z h).1 g / p g, fun D grp hD hf n g i hi => ?_, fun n g => ?_, third, fun g => ?_⟩
  · -- The limit `D → ∞`.
    have H : Fractions m atTop D grp := ⟨hD, by rw [mp]; exact hf⟩
    have t := tendsto_variance H h0 orb' n hi
    rw [mp] at t
    refine t.congr fun j => ?_
    have d0 : 0 < D j := Fin.pos (i j)
    have mpass : Measurable fun q : State (EuclideanSpace ℝ (Fin (D j))) × (EuclideanSpace ℝ (Fin (D j)) × EuclideanSpace ℝ (Fin (D j))) =>
        pass h γr (noisy (score m.l (grp j)) σ) q.1 q.2 := pass_meas h γr σ (score_meas m.l (grp j))
    have law : (runLaw (startLaw m.l (grp j)) (normalDraws (EuclideanSpace ℝ (Fin (D j))))).map
        (fun q => path (pass h γr (noisy (score m.l (grp j)) σ)) q.1 q.2 n) = stateLaw m h (grp j) n := by
      rw [path_law mpass, es, ← mr]; rfl
    have mc : Measurable fun z : State (EuclideanSpace ℝ (Fin (D j))) => z.1 (i j) := by fun_prop
    rw [← ml, score_eq, equilibrium_eq m.l_pos d0, ← law, variance_map mc.aemeasurable (path_meas mpass n).aemeasurable]
    rfl
  · -- The limit `n → ∞`.
    have r := (norm_le_pi_norm (f := ((next m h)^[n] (start m) - z h).1) g).trans ((norm_fst_le _).trans (rate n))
    have e : (((next m h)^[n] (start m) - z h).1 g : ℝ) = ((next m h)^[n] (start m)).1 g - (z h).1 g := rfl
    rw [e, norm_eq_abs] at r
    change |((next m h)^[n] (start m)).1 g / p g - (z h).1 g / p g| ≤ C * h * exp (-(q * n * h))
    rw [← sub_div, abs_div, abs_of_pos (hp g), div_eq_mul_one_div, show -(q * n * h) = -(q * h * n) by ring]
    have k0 : 0 ≤ C₁ * h * exp (-(q * h * n)) := by positivity
    calc _ ≤ C₁ * h * exp (-(q * h * n)) * P := mul_le_mul r (Pg g) (one_div_pos.mpr (hp g)).le k0
      _ = C₁ * P * (h * exp (-(q * h * n))) := by ring
      _ ≤ C * (h * exp (-(q * h * n))) := mul_le_mul_of_nonneg_right (by rw [hC]; linarith) (by positivity)
      _ = _ := by ring
  · -- The bound for every division of the friction.
    have w0 : 0 ≤ w := by rw [hw]; positivity
    have w1 : w ≤ 1 := by rw [hw, div_le_one hγ]; linarith
    have G0 : 0 ≤ G := by rw [hG]; exact Finset.sum_nonneg fun g _ => mul_nonneg (hp g).le (sq_nonneg _)
    have GM : G ≤ M := by
      rw [hG, ← one_mul M, ← sp, Finset.sum_mul]; exact Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (hM g) (hp g).le
    have c := mul_le_mul_of_nonneg_left (coefficient_le w0 w1 G0 GM (sq_nonneg (ω g)) (hM g)) (sq_nonneg h)
    rw [← abs_of_nonneg (sq_nonneg h), ← abs_mul, abs_of_nonneg (sq_nonneg h)] at c
    have t := third g
    change |ω g ^ 2 * ((z h).1 g / p g) - (1 + σ ^ 2 * h ^ 2 / 12 - σ ^ 4 * h ^ 4 / 720)| ≤ M * h ^ 2 / 4 + C * h ^ 3
    rw [abs_le] at c t ⊢
    constructor <;> linarith [c.1, c.2, t.1, t.2]

/-! ### An example -/

/-- Two groups of equal size: the first half and the second half of `2 j` coordinates. -/
def halves (j : ℕ) (i : Fin (j + j)) : Fin 2 := if (i : ℕ) < j then 0 else 1

theorem halves_card (j : ℕ) (g : Fin 2) : (Finset.univ.filter fun i => halves j i = g).card = j := by
  rw [Finset.card_filter, Fin.sum_univ_add]
  fin_cases g <;> simp [halves]

/-- **The hypotheses can hold.** For two groups of equal size with the scales `1` and `2` and the frictions `γn = γr = 1`, the variance of the first coordinate
after `n` steps in the dimension `2 (j + 1)` converges for `j → ∞`, and the limits converge for `n → ∞` to `1 + σ² h² / 12 - σ⁴ h⁴ / 720 - (11 / 48) h²`, up to
`C h³`. -/
theorem two_groups : ∃ h₀ C c : ℝ, 0 < h₀ ∧ 0 < C ∧ 0 < c ∧ ∀ h, 0 < h → h ≤ h₀ → ∃ (A : ℕ → ℝ) (A' : ℝ),
    (∀ n : ℕ, Tendsto (fun j : ℕ => Var[fun q => (path (pass h 1 (noisy (fun x => -∇ (potential (fun g => (![1, 2] : Fin 2 → ℝ) g ^ 2) (halves (j + 1))) x)
        √(2 * 1 / h))) q.1 q.2 n).1 ⟨0, by omega⟩;
      runLaw (equilibrium (potential (fun g => (![1, 2] : Fin 2 → ℝ) g ^ 2) (halves (j + 1))))
        (normalDraws (EuclideanSpace ℝ (Fin (j + 1 + (j + 1)))))]) atTop (𝓝 (A n))) ∧
    (∀ n : ℕ, |A n - A'| ≤ C * h * exp (-(c * n * h))) ∧
    |A' - (1 + √(2 * 1 / h) ^ 2 * h ^ 2 / 12 - √(2 * 1 / h) ^ 4 * h ^ 4 / 720 - 11 / 48 * h ^ 2)| ≤ C * h ^ 3 := by
  obtain ⟨h₀, C, c, a1, a2, a3, main⟩ := bias_of_steps (ι := Fin 2) (ω := ![1, 2]) (p := ![1 / 2, 1 / 2]) (γn := 1) (γr := 1) (G := 5 / 2) (w := 1 / 2) (M := 4)
    (fun g => by fin_cases g <;> norm_num) (fun g => by fin_cases g <;> norm_num) (by rw [Fin.sum_univ_two]; norm_num) zero_le_one zero_le_one (by norm_num)
    (by rw [Fin.sum_univ_two]; norm_num) (by norm_num) (fun g => by fin_cases g <;> norm_num)
  refine ⟨h₀, C, c, a1, a2, a3, fun h h0 hh => ?_⟩
  obtain ⟨A, A', lim, rate, third, -⟩ := main h h0 hh √(2 * 1 / h) (sqrt_nonneg _) (sq_sqrt (by positivity))
  refine ⟨fun n => A n 0, A' 0, fun n => ?_, fun n => rate n 0, ?_⟩
  · refine lim (fun j => j + 1 + (j + 1)) (fun j => halves (j + 1)) ?_ (fun g => ?_) n 0 (fun j => ⟨0, by omega⟩) (fun j => by simp [halves])
    · exact tendsto_atTop_mono (fun j => show j ≤ j + 1 + (j + 1) by omega) tendsto_id
    · have e : ∀ j : ℕ, ((Finset.univ.filter fun i => halves (j + 1) i = g).card : ℝ) / ((j + 1 + (j + 1) : ℕ) : ℝ) = (![1 / 2, 1 / 2] : Fin 2 → ℝ) g := fun j => by
        have j0 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
        rw [halves_card]; push_cast
        fin_cases g <;> simp <;> field_simp <;> ring
      simp only [e]; exact tendsto_const_nhds
  · have t := third 0
    have e : (![1, 2] : Fin 2 → ℝ) 0 ^ 2 * A' 0 - (1 + √(2 * 1 / h) ^ 2 * h ^ 2 / 12 - √(2 * 1 / h) ^ 4 * h ^ 4 / 720 +
        h ^ 2 * (5 / 2 / 12 - (![1, 2] : Fin 2 → ℝ) 0 ^ 2 / 4 + 1 / 2 / 4 * ((![1, 2] : Fin 2 → ℝ) 0 ^ 2 - 5 / 2))) =
        A' 0 - (1 + √(2 * 1 / h) ^ 2 * h ^ 2 / 12 - √(2 * 1 / h) ^ 4 * h ^ 4 / 720 - 11 / 48 * h ^ 2) := by
      simp only [Matrix.cons_val_zero]; ring
    rwa [e] at t

end RTS.UnequalScales
