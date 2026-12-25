import RTS.Paper.Thermostat.NormalPosterior

/-!
# The mean and the covariance of the states on a normal posterior

Nothing in this file is needed to read the statements. The archive proves that the second moments of the state around the mode `m`
converge. The paper speaks of covariance matrices. This file shows that the mean of the state converges to the mode, so the two limits
agree.
-/

open MeasureTheory ProbabilityTheory Finset Real Filter Topology
open scoped RealInnerProductSpace

namespace RTS.Paper.Thermostat

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem damping_Xm (X₁ X₂ : E →L[ℝ] E) : damping X₁ X₂ = 1 - (1 / 2 : ℝ) • CutSharp.Xm X₁ X₂ := by
  ext v
  rw [damping_apply]
  change _ = v - (1 / 2 : ℝ) • CutSharp.Xm X₁ X₂ v
  rw [CutSharp.Xm_apply]
  simp only [map_sub, smul_add, smul_sub, smul_smul]
  module

/-- The matrix `X` in the damping matrix `I - X/2` lies between `0` and `3/2`. -/
theorem Xm_bounds {X₁ X₂ : E →L[ℝ] E} (a₁ : 0 ≤ X₁) (b₁ : X₁ ≤ (3 / 2 : ℝ) • 1) (a₂ : 0 ≤ X₂) (b₂ : X₂ ≤ (3 / 2 : ℝ) • 1) (x : E) :
    0 ≤ ⟪CutSharp.Xm X₁ X₂ x, x⟫ ∧ ⟪CutSharp.Xm X₁ X₂ x, x⟫ ≤ 3 / 2 * ‖x‖ ^ 2 := by
  obtain ⟨lo, hi⟩ := friction_bounds a₁ b₁ a₂ b₂
  have f := form_of_le lo x
  have g := form_of_le hi x
  rw [damping_Xm] at f g
  change ⟪x, (1 / 4 : ℝ) • x⟫ ≤ ⟪x, x - (1 / 2 : ℝ) • CutSharp.Xm X₁ X₂ x⟫ at f
  change ⟪x, x - (1 / 2 : ℝ) • CutSharp.Xm X₁ X₂ x⟫ ≤ ⟪x, x⟫ at g
  rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at f
  rw [inner_sub_right, real_inner_smul_right] at g
  rw [real_inner_comm]
  constructor <;> linarith

/-- The square of a mean is at most the mean of the squares. -/
theorem sq_mean_le {B : Type*} [Fintype B] {p : B → ℝ} (p0 : ∀ b, 0 ≤ p b) (p1 : ∑ b, p b = 1) (l : B → ℝ) :
    (∑ b, p b * l b) ^ 2 ≤ ∑ b, p b * l b ^ 2 := by
  have := (even_two.convexOn_pow (𝕜 := ℝ)).map_sum_le (t := univ) (w := p) (p := l) (fun b _ => p0 b) p1 (fun _ _ => Set.mem_univ _)
  simpa only [smul_eq_mul] using this

/-- A sequence tends to zero if its squares do. -/
theorem tendsto_of_sq {l : ℕ → ℝ} (h : Tendsto (fun k => l k ^ 2) atTop (𝓝 0)) : Tendsto l atTop (𝓝 0) := by
  have := (Real.continuous_sqrt.tendsto 0).comp h
  rw [Real.sqrt_zero] at this
  exact (tendsto_zero_iff_abs_tendsto_zero l).mpr (this.congr fun k => Real.sqrt_sq_eq_abs _)

/-- Geometric convergence, in the form of the archive. -/
theorem tendsto_of_geometric {x : ℕ → ℝ} {l G ρ B : ℝ} (ρ0 : 0 < ρ) (ρ1 : ρ < 1) (h : ∀ k, |x k - l| ≤ G * ρ ^ k * B) :
    Tendsto x atTop (𝓝 l) := by
  have : Tendsto (fun k : ℕ => ρ ^ k) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one ρ0.le ρ1
  have g : Tendsto (fun k : ℕ => G * ρ ^ k * B) atTop (𝓝 0) := by simpa using (this.const_mul G).mul_const B
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) (fun k => (Real.norm_eq_abs _).trans_le (h k)) g)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {J ι : Type*} [Fintype J] [DecidableEq J] [Fintype ι]

/-- **The mean of the state converges to the mode**, for the distribution of the archive. -/
theorem mean_converges {w : ι → ℝ} {ζ : ι → E} {H : E →L[ℝ] E} {m : E} {h γ : ℝ} (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1)
    (mean0 : ∑ i, w i • ζ i = 0) (hB : 2 ≤ Fintype.card J) (symm : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (pos : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫)
    (h0 : 0 < h) (hγ : 0 < γ) (hh : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ ‖x‖ ^ 2) {X : Measure (E × E)} (hX : NoiseLimit.Fin2 m X)
    (z : E × E) : Tendsto (fun k => ∫ q, NoiseLimit.lin m z q ∂HalvesRule.run J w ζ H m h γ X k) atTop (𝓝 0) := by
  have T := CutSharp.half_batch (J := J) (h := h) w0 w1 mean0 hB
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : (J → ι) × (J → ι) → E →L[ℝ] E, C₁ = fun b => CutSharp.cutm (3 / 2) (CutSharp.Rb ζ h b.1) := ⟨_, rfl⟩
  obtain ⟨C₂, hC₂⟩ : ∃ C₂ : (J → ι) × (J → ι) → E →L[ℝ] E, C₂ = fun b => CutSharp.cutm (3 / 2) (CutSharp.Rb ζ h b.2) := ⟨_, rfl⟩
  obtain ⟨pb, hpb⟩ : ∃ pb, pb = CutSharp.pp (BatchVar.pr (J := J) w) := ⟨_, rfl⟩
  have p0 : ∀ b, 0 ≤ pb b := fun b => by rw [hpb]; exact mul_nonneg (T.p0 _) (T.p0 _)
  have p1 : ∑ b, pb b = 1 := by
    rw [hpb, Fintype.sum_prod_type]
    simp only [CutSharp.pp, ← mul_sum, T.p1, mul_one]
  have c₁ : ∀ b, 0 ≤ C₁ b ∧ C₁ b ≤ (3 / 2 : ℝ) • 1 := fun b => by rw [hC₁]; exact cut_bounds (T.sym _) (T.nn _)
  have c₂ : ∀ b, 0 ≤ C₂ b ∧ C₂ b ≤ (3 / 2 : ℝ) • 1 := fun b => by rw [hC₂]; exact cut_bounds (T.sym _) (T.nn _)
  have bd := fun b x => Xm_bounds (c₁ b).1 (c₁ b).2 (c₂ b).1 (c₂ b).2 x
  have sZ : ∀ b x y, ⟪CutSharp.Xm (C₁ b) (C₂ b) x, y⟫ = ⟪x, CutSharp.Xm (C₁ b) (C₂ b) y⟫ := fun b x y => by
    have s₁ := sym_of_nonneg (c₁ b).1
    have s₂ := sym_of_nonneg (c₂ b).1
    simp only [CutSharp.Xm_apply, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, s₁, s₂]
    ring
  have hZ : ∀ e, ∑ b, pb b • CutSharp.Xm (C₁ b) (C₂ b) e = CutSharp.XM pb C₁ C₂ e := fun e => (CutSharp.XM_apply e).symm
  have fZ : ∀ e, ⟪CutSharp.XM pb C₁ C₂ e, e⟫ = ∑ b, pb b * ⟪CutSharp.Xm (C₁ b) (C₂ b) e, e⟫ := fun e => by
    rw [← hZ, sum_inner]; exact sum_congr rfl fun b _ => real_inner_smul_left _ _ _
  have Z0 : ∀ e, 0 ≤ ⟪CutSharp.XM pb C₁ C₂ e, e⟫ := fun e => by rw [fZ]; exact sum_nonneg fun b _ => mul_nonneg (p0 b) (bd b e).1
  have Z1 : ∀ e, ⟪CutSharp.XM pb C₁ C₂ e, e⟫ ≤ 3 / 2 * ‖e‖ ^ 2 := fun e => by
    rw [fZ]
    calc _ ≤ ∑ b, pb b * (3 / 2 * ‖e‖ ^ 2) := sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (bd b e).2 (p0 b)
      _ = _ := by rw [← sum_mul, p1, one_mul]
  obtain ⟨cs1, s0⟩ := AlgoTwo.refresh hγ h0
  obtain ⟨I, V, D⟩ := NoiseLimit.mk (q := 5 / 2) p0 p1 symm pos h0 cs1 hZ sZ Z0 (by norm_num)
    (fun x => by linarith [Z1 x, hh x]) (by norm_num)
  -- the fluctuations of the friction are small compared with its mean
  have hχ : ∀ e, 0 ≤ 2 * ⟪e - (ContinuousLinearMap.id ℝ E - (1 / 2 : ℝ) • CutSharp.XM pb C₁ C₂) e, e⟫ -
      DampCov.chi pb (fun b => ContinuousLinearMap.id ℝ E - (1 / 2 : ℝ) • CutSharp.Xm (C₁ b) (C₂ b))
        (ContinuousLinearMap.id ℝ E - (1 / 2 : ℝ) • CutSharp.XM pb C₁ C₂) e / (1 - 5 / 2 / 4) := fun e => by
    have sp := NoiseLimit.spread_of_max p0 p1 (by norm_num : (0 : ℝ) < 3 / 2) hZ sZ (fun b x => (bd b x).1) (fun b x => (bd b x).2) e
    have ce : 4 * DampCov.chi pb (fun b => ContinuousLinearMap.id ℝ E - (1 / 2 : ℝ) • CutSharp.Xm (C₁ b) (C₂ b))
        (ContinuousLinearMap.id ℝ E - (1 / 2 : ℝ) • CutSharp.XM pb C₁ C₂) e =
        ∑ b, pb b * ‖CutSharp.Xm (C₁ b) (C₂ b) e - CutSharp.XM pb C₁ C₂ e‖ ^ 2 := by
      have := CutSharp.chi_eq (p := pb) (C₁ := C₁) (C₂ := C₂) e
      rw [← hZ]; exact this
    rw [NoiseLimit.dA, sub_nonneg, div_le_iff₀ (by norm_num)]
    linarith [Z0 e]
  obtain ⟨κ, κ0, κ1, two⟩ := DampLimit.two_steps D s0 hχ
  -- the squares of the means decay
  have law : ∀ k, HalvesRule.run J w ζ H m h γ X k = NoiseLimit.law pb (fun b => ContinuousLinearMap.id ℝ E - (1 / 2 : ℝ) •
      CutSharp.Xm (C₁ b) (C₂ b)) H (CutSharp.nv (BatchVar.av ζ)) m h (exp (-γ * h)) √(1 - exp (-2 * γ * h)) X k := fun k => by
    rw [HalvesRule.run_eq hB, hpb, hC₁, hC₂]; rfl
  have f2 := fun k => NfxForm.fin2_law (K := fun b => ContinuousLinearMap.id ℝ E - (1 / 2 : ℝ) • CutSharp.Xm (C₁ b) (C₂ b)) (H := H)
    (n := CutSharp.nv (BatchVar.av ζ)) (h := h) (c := exp (-γ * h)) (s := √(1 - exp (-2 * γ * h))) p0 p1 hX k
  have hn : ∑ b, pb b • CutSharp.nv (BatchVar.av (J := J) ζ) b = 0 := by rw [hpb]; exact T.noise_mean
  obtain ⟨M, M0, hM⟩ := NoiseLimit.quad_bound D (NoiseLimit.second_cont hX) fun t z => by
    simp only [NoiseLimit.lin_smul, mul_pow]; exact integral_const_mul _ _
  obtain ⟨G, G0, dec⟩ := DampLimit.decay D hχ (κ := κ ^ 4) (δ := κ ^ 2) (R := 0) (D := M) two (by positivity) le_rfl M0
    (pow_le_one₀ κ0.le κ1.le) (.inr ⟨by ring_nf; exact le_rfl, rfl⟩)
    (F := fun k z => (∫ q, NoiseLimit.lin m z q ∂NoiseLimit.law pb (fun b => ContinuousLinearMap.id ℝ E - (1 / 2 : ℝ) •
      CutSharp.Xm (C₁ b) (C₂ b)) H (CutSharp.nv (BatchVar.av ζ)) m h (exp (-γ * h)) √(1 - exp (-2 * γ * h)) X k) ^ 2)
    (fun z => (NoiseLimit.mean_sq_le hX z).trans ((le_abs_self _).trans (hM z))) fun k z => by
      have := (NoiseLimit.moments D hn (f2 k)).2.1 z
      simp only [NoiseLimit.law, Function.iterate_succ_apply'] at this ⊢
      rw [this, zero_mul, zero_mul, add_zero]
      exact sq_mean_le p0 p1 _
  simp only [law]
  refine tendsto_of_sq (squeeze_zero (fun k => sq_nonneg _) (fun k => dec k z) ?_)
  have : Tendsto (fun k : ℕ => (κ ^ 2) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (pow_lt_one₀ κ0.le κ1 two_ne_zero)
  simpa using (this.const_mul G).mul_const (DampCov.Gs I V z)

variable [MeasurableSpace ι] [MeasurableSingletonClass ι] {p : Measure ι} [IsProbabilityMeasure p] {H Hinv : E →L[ℝ] E} {ζ : ι → E}
  {γ h : ℝ} {m : E}

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- A start with finite second moments. -/
theorem fin2 {X : Measure (E × E)} [IsProbabilityMeasure X] (hX : MemLp id 2 X) : NoiseLimit.Fin2 m X :=
  ⟨inferInstance, fun z => ((hX.fst.sub (memLp_const m)).const_inner z.1).add (hX.snd.const_inner z.2)⟩

/-- **From second moments to covariance matrices.** If the second moments of the positions around the mode converge to `S`, then so do their
covariance matrices. -/
theorem covConverges_of_second_moments (A : Setting J p H Hinv ζ γ) (h0 : 0 < h) (hh : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ ‖x‖ ^ 2)
    {S : E →L[ℝ] E} (sS : ∀ x y, ⟪S x, y⟫ = ⟪x, S y⟫) (start : Measure (State E)) [IsProbabilityMeasure start] (hs : MemLp id 2 start)
    (conv : ∀ a, Tendsto (fun k => ∫ z, ⟪a, z.1 - m⟫ ^ 2 ∂HalvesRule.run J (fun i => p.real {i}) ζ H m h γ start k) atTop
      (𝓝 ⟪a, S a⟫)) :
    CovConverges (runLaw J p start) (fun k ω => (state h γ (normalScore H m ζ) k ω).1) S := by
  have w0 : ∀ i, 0 ≤ p.real {i} := fun i => measureReal_nonneg
  have T := CutSharp.half_batch (J := J) (h := h) w0 weights_sum A.mean0 A.batch
  have p0 : ∀ b, 0 ≤ CutSharp.pp (BatchVar.pr (J := J) fun i => p.real {i}) b := fun b => mul_nonneg (T.p0 _) (T.p0 _)
  have p1 : ∑ b, CutSharp.pp (BatchVar.pr (J := J) fun i => p.real {i}) b = 1 := by
    rw [Fintype.sum_prod_type]; simp only [CutSharp.pp, ← mul_sum, T.p1, mul_one]
  have f2 : ∀ k, NoiseLimit.Fin2 m (HalvesRule.run J (fun i => p.real {i}) ζ H m h γ start k) := fun k => by
    rw [HalvesRule.run_eq A.batch]; exact NfxForm.fin2_law p0 p1 (fin2 hs) k
  have ms : ∀ k, Measurable (state (J := J) h γ (normalScore H m ζ) k) := fun k =>
    path_measurable (step_measurable normalScore_measurable h γ) k
  have l : ∀ (a : E) (q : E × E), NoiseLimit.lin m (a, 0) q = ⟪a, q.1 - m⟫ := fun a q => by simp [NoiseLimit.lin]
  have L : ∀ k a, MemLp (fun ω => ⟪a, (state h γ (normalScore H m ζ) k ω).1 - m⟫) 2 (runLaw J p start) := fun k a => by
    have := (f2 k).2 (a, 0)
    rw [← normal_law, memLp_map_measure_iff (NoiseLimit.lin_meas _).aestronglyMeasurable (ms k).aemeasurable] at this
    exact this.congr_norm (((by fun_prop : Measurable fun q : E × E => ⟪a, q.1 - m⟫).comp (ms k)).aestronglyMeasurable)
      (.of_forall fun ω => by rw [Function.comp_apply, l])
  have L' : ∀ k a, MemLp (fun ω => ⟪a, (state h γ (normalScore H m ζ) k ω).1⟫) 2 (runLaw J p start) := fun k a => by
    refine ((L k a).add (memLp_const ⟪a, m⟫)).congr_norm ((by fun_prop : Measurable fun q : E × E => ⟪a, q.1⟫).comp (ms k)).aestronglyMeasurable
      (.of_forall fun ω => ?_)
    rw [Pi.add_apply, ← inner_add_right, sub_add_cancel]
  refine covConverges_of_variance (fun k => memLp_of_forms (L' k)) sS fun a => ?_
  have v : ∀ k, Var[fun ω => ⟪a, (state h γ (normalScore H m ζ) k ω).1⟫; runLaw J p start] =
      ∫ z, ⟪a, z.1 - m⟫ ^ 2 ∂HalvesRule.run J (fun i => p.real {i}) ζ H m h γ start k -
        (∫ q, NoiseLimit.lin m (a, 0) q ∂HalvesRule.run J (fun i => p.real {i}) ζ H m h γ start k) ^ 2 := fun k => by
    have e : (fun ω => ⟪a, (state (J := J) h γ (normalScore H m ζ) k ω).1⟫) =
        fun ω => ⟪a, (state h γ (normalScore H m ζ) k ω).1 - m⟫ + ⟪a, m⟫ := funext fun ω => by
      rw [← inner_add_right, sub_add_cancel]
    rw [e, variance_add_const (L k a).aestronglyMeasurable, variance_eq_sub (L k a), ← normal_law,
      integral_map (ms k).aemeasurable (by fun_prop), integral_map (ms k).aemeasurable (NoiseLimit.lin_meas _).aestronglyMeasurable]
    simp only [l]; rfl
  simp only [v]
  have := (mean_converges (J := J) (m := m) w0 weights_sum A.mean0 A.batch A.symm A.pos' h0 A.friction hh (fin2 hs) (a, 0)).pow 2
  simpa using (conv a).sub this

end RTS.Paper.Thermostat
