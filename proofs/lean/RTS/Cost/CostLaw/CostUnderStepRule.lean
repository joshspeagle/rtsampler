import RTS.Cost.CostLaw.CostTwoHalves
import RTS.Directional.StepRule.StepRuleStatement
import RTS.Directional.GaussianNoise.GaussianByCovariance

/-!
# The cost law under the step rule of the algorithm (paper: `thm:cost-law`)

`cost_law` is the statement of the paper for `CutSharp.algo2`, with the conditions as in `HalvesRule.step_rule`: for every
noise, under the step rule, with fourth moments of the scores, and for small steps. The cost is the number of datum-gradients
times the mean square error of the average of the positions that the algorithm records, in units of the variance of the target.
The midpoints have a cost with the same bounds. `lower` is the bound for every method that uses datum-gradients with Gaussian
errors of the same covariance. -/

open Real Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace RTS.CostRule

open BatchVar CutSharp HalvesRule
open CostHalves (Within Limit Law lam law3)
open CostLinear (Fin3)
open CostLaw (unit)
open NoiseLimit (Fin2 lin)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] {w : ι → ℝ} {ξ : ι → E} {H : E →L[ℝ] E} {m : E}
    {h γ : ℝ}

omit [MeasurableSpace E] [BorelSpace E] in
/-- A bound of the quadratic form bounds the largest eigenvalue. -/
theorem lmax_le_of {R : E →L[ℝ] E} (sR : ∀ x y, ⟪R x, y⟫ = ⟪x, R y⟫) {c : ℝ} (c0 : 0 ≤ c)
    (hR : ∀ x, ⟪R x, x⟫ ≤ c * ‖x‖ ^ 2) : lmax R ≤ c :=
  Real.iSup_le (fun i => by
    rw [AlgoTwo.ev_form sR]
    have := hR (AlgoTwo.eb R i)
    rwa [(AlgoTwo.eb R).orthonormal.1 i, one_pow, mul_one] at this) c0

/-- A start of the chain with finite second moments and an empty sum. -/
theorem start {X : Measure (E × E)} (hX : Fin2 m X) : Fin3 m (X.prod (Measure.dirac 0)) := by
  have := hX.1
  refine ⟨inferInstance, fun z w => ?_⟩
  have mi : Measurable fun x : E × E => (x, (0 : E)) := by fun_prop
  rw [Measure.prod_dirac, memLp_map_measure_iff (NoiseCost.fn_meas z w).aestronglyMeasurable mi.aemeasurable]
  exact (hX.2 z).ae_eq (.of_forall fun x => by simp [NoiseCost.fn])

/-- From every start `X` of the position and the velocity with finite second moments, the bias of the average of the first `k`
points along `u` is at most `C / k`, and its cost tends to `κ u` with an error of at most `C / √k`. The points are the positions
that the algorithm records for `mid = false`, and the midpoints for `mid = true`. -/
def Tends (J : Type*) [Fintype J] [DecidableEq J] (w : ι → ℝ) (ξ : ι → E) (H I : E →L[ℝ] E) (m : E) (h γ : ℝ)
    (κ : Bool → E → ℝ) : Prop :=
  ∀ mid (X : Measure (E × E)), Fin2 m X → ∀ u, u ≠ 0 → ∃ C, 0 ≤ C ∧ ∀ k : ℕ, 0 < k →
    |∫ x, ⟪u, (k : ℝ)⁻¹ • x.2⟫ ∂law3 mid J w ξ (3 / 2) H m h γ (X.prod (Measure.dirac 0)) k| ≤ C / k ∧
      |CostHalves.cost mid J w ξ (3 / 2) H I m h γ (X.prod (Measure.dirac 0)) u k - κ mid u| ≤ C / √k

/-- The scores of `ι` with the weights `w` have fourth moments with the constant `κ`. -/
def Fourth (w : ι → ℝ) (ξ : ι → E) (κ : ℝ) : Prop := ∀ e, ∑ x, w x * (‖ξ x‖ ^ 2 * ⟪ξ x, e⟫ ^ 2) ≤ κ * tr w ξ * ⟪Cv w ξ e, e⟫

/-- **`thm:cost-law`.** For every step with `h² H ≤ 0.16` the cost of one effective sample along `u` has a limit `κ u`, from
every start. (a) For every noise it is within the first bounds. (b) Under the step rule the factors are `1.361` and `0.707`. (c)
The fourth moments give a smaller factor. (d) For small steps the factor is `1 + ρ h²`. `Within` contains every direction, the
sum over uncorrelated coordinates and the worst direction. -/
theorem cost_law (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∑ x, w x • ξ x = 0) (hN : 2 ≤ Fintype.card J)
    (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (hγ : 0 < γ) :
    ∃ I : E →L[ℝ] E, (∀ x, H (I x) = x) ∧
      (∀ h, 0 < h → (∀ x, h ^ 2 * ⟪H x, x⟫ ≤ 0.16 * ‖x‖ ^ 2) → ∃ κ : Bool → E → ℝ, Tends J w ξ H I m h γ κ ∧ ∀ mid,
        Within (Cv w ξ) H I (lam J h γ) (1 + 0.514 * max 1.485 (1 + 0.944 * (exc J w ξ h / tanh (γ * h / 2)))) 0.264 (κ mid) ∧
        (Rule J w ξ γ h → Within (Cv w ξ) H I (lam J h γ) 1.361 0.707 (κ mid)) ∧
        ∀ z κ₄ σ, 0 < z → z ≤ 0.4 → h ^ 2 * ∑ b : (J → ι) × (J → ι), pp (pr w) b * both ξ b ≤ z → 0 ≤ κ₄ → Fourth w ξ κ₄ →
          σ = z + StepRule.zeta J κ₄ (2 * z) → σ < 6 →
          Within (Cv w ξ) H I (lam J h γ) (1 + 0.241 * ((1 - σ / 6)⁻¹ * min σ (3 / 2))) 0.707 (κ mid)) ∧
      ∃ h₀ ρ, 0 < h₀ ∧ 0 ≤ ρ ∧ ∀ h, 0 < h → h ≤ h₀ → ∃ κ : Bool → E → ℝ, Tends J w ξ H I m h γ κ ∧
        ∀ mid, Within (Cv w ξ) H I (lam J h γ) (1 + ρ * h ^ 2) 0.707 (κ mid) := by
  obtain ⟨I, hI, -⟩ := NoiseLimit.inverse H posH
  have uniq : ∀ I' : E →L[ℝ] E, (∀ x, H (I' x) = x) → I' = I := fun I' h' => by
    ext x
    by_contra k
    have := posH _ (sub_ne_zero.mpr k)
    rw [map_sub, h', hI, sub_self, inner_zero_left] at this
    exact lt_irrefl _ this
  have tends : ∀ {h : ℝ} {κ : Bool → E → ℝ}, Limit J w ξ H I m h γ κ → Tends J w ξ H I m h γ κ :=
    fun L mid X hX u hu => L mid (X.prod (Measure.dirac 0)) (start hX) u hu
  have same : ∀ {h f l₀ : ℝ} {κ : Bool → E → ℝ}, Limit J w ξ H I m h γ κ → Law J w ξ H m h γ f l₀ → ∀ mid,
      Within (Cv w ξ) H I (lam J h γ) f l₀ (κ mid) := fun {h f l₀ κ} L K mid => by
    obtain ⟨I', h', κ', L', B⟩ := K
    obtain rfl := uniq I' h'
    exact Within.of sH posH hI fun u hu => by rw [L.unique L' mid hu]; exact (B mid).1 u hu
  have scale : ∀ (h : ℝ) (b : (J → ι) × (J → ι)), lmax (pool (fun β : J → ι => Rb ξ h β) b) ≤ h ^ 2 * both ξ b := fun h b => by
    refine lmax_le_of ((half_batch (h := h) w0 w1 hξ hN).pool_sym b) (mul_nonneg (sq_nonneg _) (both_nonneg w0 w1 hξ hN b)) ?_
    exact pool_top w0 w1 hξ hN h b
  refine ⟨I, hI, fun h h0 hH => ?_, ?_⟩
  · have ex : ∀ (β : J → ι) (x : E), ⟪Rb ξ h β x, x⟫ ≤ (3 / 2 + max (h ^ 2 * top ξ β - 3 / 2) 0) * ‖x‖ ^ 2 := fun β x =>
      (half_top h β x).trans (by
        have := le_max_left (h ^ 2 * top ξ β - 3 / 2) 0
        gcongr; linarith)
    have every := CostHalves.algo2_every (m := m) (J := J) w0 w1 hξ hN sH posH h0 hγ hH
      (l := fun β => max (h ^ 2 * top ξ β - 3 / 2) 0) (fun β => le_max_right _ _) ex
    obtain ⟨I', h', κ, L, B⟩ := every
    obtain rfl := uniq I' h'
    have pull : ∀ {z : ℝ}, h ^ 2 * ∑ b : (J → ι) × (J → ι), pp (pr w) b * both ξ b ≤ z →
        ∑ b : (J → ι) × (J → ι), pp (pr w) b * lmax (pool (fun β : J → ι => Rb ξ h β) b) ≤ z := fun {z} hz => by
      refine le_trans ?_ hz
      rw [mul_sum]
      refine sum_le_sum fun b _ => ?_
      have := mul_le_mul_of_nonneg_left (scale h b) (mul_nonneg (pr_nonneg w0 b.1) (pr_nonneg w0 b.2))
      exact this.trans (le_of_eq (by rw [pp]; ring))
    refine ⟨κ, tends L, fun mid => ⟨B mid, fun hr => same L ?_ mid, fun z κ₄ σ z0 z1 hz k0 hk hσ hs => same L ?_ mid⟩⟩
    · have hz : ∀ e, ⟪(h ^ 2 / (2 * Fintype.card J) : ℝ) • Cv w ξ e, e⟫ ≤ 0.4 * ‖e‖ ^ 2 := fun e => by
        rw [← half_cov w0 w1 hξ hN]; exact (half_batch (h := h) w0 w1 hξ hN).rule_mean (pull hr.1) e
      have K := CostHalves.algo2_excess (m := m) (J := J) w0 w1 hξ hN sH posH h0 hγ hH hz
        (l := fun β => max (h ^ 2 * top ξ β - 3 / 2) 0) (fun β => le_max_right _ _) ex
      refine CostHalves.Law.mono w0 sH posH ?_ K
      have th : 0 < tanh (γ * h / 2) := by
        rw [CostHalves.tanh_half]
        have : exp (-γ * h) < 1 := by rw [exp_lt_one_iff]; nlinarith [mul_pos hγ h0]
        exact div_pos (by linarith) (by positivity)
      have r : (∑ β : J → ι, pr w β * max (h ^ 2 * top ξ β - 3 / 2) 0) / tanh (γ * h / 2) ≤ 0.41 := (div_le_iff₀ th).mpr hr.2
      have : max 1.146 (1 + 0.354 * ((∑ β : J → ι, pr w β * max (h ^ 2 * top ξ β - 3 / 2) 0) / tanh (γ * h / 2))) ≤ 1.146 :=
        max_le le_rfl (by linarith)
      linarith
    · exact CostHalves.algo2_moments w0 w1 hξ hN sH posH h0 hγ.le (Or.inl hγ) hH k0 z0 z1 (pull hz) hk hσ hs
  · obtain ⟨h₀, ρ, h1, ρ0, K⟩ := CostHalves.algo2_small (m := m) (J := J) w0 w1 hξ hN sH posH
    refine ⟨h₀, ρ, h1, ρ0, fun h h0 hh => ?_⟩
    have K' := K h γ h0 hh hγ.le (Or.inl hγ)
    obtain ⟨I', h', κ, L, B⟩ := K'
    obtain rfl := uniq I' h'
    exact ⟨κ, tends L, B⟩

/-! ### No method does better -/

/-- The covariance of the scores is the covariance of a linear image of standard Gaussian noise. -/
theorem root (w0 : ∀ i, 0 ≤ w i) : ∃ S : E →L[ℝ] E, ∀ x, S (S.adjoint x) = Cv w ξ x := by
  obtain ⟨S, sS, hS⟩ := GaussOp.exists_sqrt (Cv w ξ) (fun x y => by
    rw [Cv_apply, Cv_apply, sum_inner, inner_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm x (ξ i)]; ring) fun x => by
      rw [Cv_form]; exact sum_nonneg fun i _ => mul_nonneg (w0 i) (sq_nonneg _)
  have a : S.adjoint = S := by
    refine ContinuousLinearMap.ext fun x => ext_inner_left ℝ fun y => ?_
    rw [ContinuousLinearMap.adjoint_inner_right]; exact sS y x
  exact ⟨S, fun x => by rw [a]; exact hS x⟩

open CostSequential CostGaussian in
/-- **`thm:cost-law`(iv).** Datum-gradients have Gaussian errors with covariance `C = S S*`. A method chooses points and batch
sizes from its start and the earlier answers, and it stops when it likes. If its estimate of `⟪w, c⟫` has a mean squared error
of at most `⟪w, H⁻¹ w⟫ / k` for every center `c`, as for `k` independent samples, then it uses at least `k c(w)` datum-gradients
on average. -/
theorem lower {C H S I : E →L[ℝ] E} (hS : ∀ x, S (S.adjoint x) = C x) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (HI : ∀ x, H (I x) = x)
    (sI : ∀ x y, ⟪I x, y⟫ = ⟪x, I y⟫) {w : E} (hw : w ≠ 0) {W : Type*} [MeasurableSpace W]
    {μ : Measure W} [IsProbabilityMeasure μ] {rule : ℕ → W × (ℕ → E) → E × ℕ} (mr : ∀ k, Measurable (rule k)) {B : ℕ → ℝ}
    (hB : ∀ n c x ζ, used rule (batchAns H S c) 0 (fun q => (q.2 : ℝ)) n x ζ ≤ B n) {st : ℕ → Set (W × (ℕ → E))}
    (mst : ∀ n, MeasurableSet (st n)) {T : ℕ → W × (ℕ → E) → ℝ} (mT : ∀ n, Measurable (T n)) {X : E → W × (ℕ → ℕ → E) → ℝ}
    (mX : Measurable fun q : E × (W × (ℕ → ℕ → E)) => X q.1 q.2)
    (hX : ∀ n c x ζ, (x, run rule (batchAns H S c) 0 x ζ n) ∈ st n → T n (x, run rule (batchAns H S c) 0 x ζ n) = X c (x, ζ))
    (stop : ∀ c, ∀ᵐ ω : W × (ℕ → ℕ → E) ∂μ.prod (draws (draws (stdGaussian E))), ∀ᶠ n in atTop,
        (ω.1, run rule (batchAns H S c) 0 ω.1 ω.2 n) ∈ st n)
    {k N : ℝ} (k0 : 0 < k) (h2 : ∀ c, MemLp (fun ω => X c ω - ⟪w, c⟫) 2 (μ.prod (draws (draws (stdGaussian E)))))
    (hV : ∀ c, ∫ ω, (X c ω - ⟪w, c⟫) ^ 2 ∂μ.prod (draws (draws (stdGaussian E))) ≤ ⟪w, I w⟫ / k)
    (hN : ∀ c n, ∫ ω : W × (ℕ → ℕ → E), used rule (batchAns H S c) 0 (fun q =>
        (q.2 : ℝ)) n ω.1 ω.2 ∂μ.prod (draws (draws (stdGaussian E))) ≤ N) :
    k * unit I C w ≤ N := by
  have e : S ∘L S.adjoint = C := ContinuousLinearMap.ext hS
  have a := CostLaw.needed HI sI w mr hB mst mT mX hX stop h2 hV hN
  have b := CostLaw.needed_unit posH HI hw k0 a
  rwa [e] at b

end RTS.CostRule
