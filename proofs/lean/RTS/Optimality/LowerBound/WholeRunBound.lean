import RTS.Optimality.LowerBound.VanTreesRun

/-!
# The information bound for a whole run (paper: `thm:info`)

`Method.trees` concerns estimates from the first `n` answers. Here the estimate may use all answers, so the method can stop at any time
that depends on the past. `Method.mse` is the mean squared error, and `Method.spent g` is the mean of `∑ b_k g(x_k)` over all questions
`(x_k, b_k)`, so `Method.spent 1` is the mean number of datum-gradients.

* `Method.bayes`: the van Trees inequality for the whole run. The estimate is replaced by its conditional means given the first `n`
  answers, which converge by the martingale convergence theorem.
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology Finset
open scoped RealInnerProductSpace ENNReal NNReal

namespace RTS.InfoOracle

open CostSequential CostOracle CostGaussian

section filtration
variable {W A : Type*} [MeasurableSpace W] [MeasurableSpace A] [Zero A]

/-- The start and the first `n` answers, followed by zeros. -/
def cut (n : ℕ) (x : W × (ℕ → A)) : W × (ℕ → A) := (x.1, fun j => if j < n then x.2 j else 0)

theorem measurable_cut (n : ℕ) : Measurable (cut n : W × (ℕ → A) → W × (ℕ → A)) := by
  refine measurable_fst.prodMk (measurable_pi_iff.mpr fun j => ?_)
  split_ifs
  · fun_prop
  · exact measurable_const

omit [MeasurableSpace W] [MeasurableSpace A] in
theorem cut_cut {m n : ℕ} (h : m ≤ n) : (cut m ∘ cut n : W × (ℕ → A) → W × (ℕ → A)) = cut m := by
  funext x
  refine Prod.ext rfl (funext fun j => ?_)
  by_cases hj : j < m
  · simp [cut, hj, lt_of_lt_of_le hj h]
  · simp [cut, hj]

variable (W A) in
/-- The information in the start and the first `n` answers. -/
def filt : Filtration ℕ (inferInstance : MeasurableSpace (W × (ℕ → A))) where
  seq n := MeasurableSpace.comap (cut n) inferInstance
  mono' m n h := by
    change MeasurableSpace.comap (cut m) _ ≤ MeasurableSpace.comap (cut n) _
    rw [← cut_cut h, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_cut m).comap_le
  le' n := (measurable_cut n).comap_le

theorem measurable_of_cut {𝓧 : Type*} [MeasurableSpace 𝓧] {f : 𝓧 → W × (ℕ → A)}
    (c : ∀ n, Measurable fun x => cut n (f x)) : Measurable f := by
  have h1 : Measurable fun x => (f x).1 := by
    have := measurable_fst.comp (c 0)
    exact this
  have h2 : Measurable fun x => (f x).2 := measurable_pi_iff.mpr fun j => by
    have := ((measurable_pi_apply j).comp measurable_snd).comp (c (j + 1))
    simpa [cut, Function.comp_def] using this
  exact h1.prodMk h2

theorem iSup_filt : ⨆ n, filt W A n = (inferInstance : MeasurableSpace (W × (ℕ → A))) := by
  refine le_antisymm (iSup_le fun n => (filt W A).le n) fun s hs => ?_
  have c : ∀ n, Measurable[⨆ n, filt W A n] (cut n : W × (ℕ → A) → W × (ℕ → A)) := fun n =>
    (comap_measurable (cut n)).mono (le_iSup (fun n => (filt W A n : MeasurableSpace (W × (ℕ → A)))) n) le_rfl
  exact (@measurable_of_cut W A _ _ _ (W × (ℕ → A)) (⨆ n, filt W A n) id c) hs

end filtration

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

namespace Method
variable (M : Method E) (O : Family E)

/-- What the method knows at the end: the start and all answers. -/
noncomputable def record (ε : ℝ) (ω : M.W × (ℕ → E)) : M.W × (ℕ → E) := (ω.1, M.answers O ε ω)

theorem measurable_record : Measurable fun p : ℝ × (M.W × (ℕ → E)) => M.record O p.1 p.2 :=
  (by fun_prop : Measurable fun p : ℝ × (M.W × (ℕ → E)) => p.2.1).prodMk (M.measurable_answers O)

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem cut_record (ε : ℝ) (n : ℕ) (ω : M.W × (ℕ → E)) : cut n (M.record O ε ω) = (ω.1, M.hist O ε n ω) := by
  rw [hist_eq]; rfl

/-- The mean squared error of the estimate as an estimate of the number `y`, if the parameter is `ε`. -/
noncomputable def mse (ε y : ℝ) : ℝ≥0∞ := ∫⁻ ω, ENNReal.ofReal ((M.est (M.record O ε ω) - y) ^ 2) ∂M.P

/-- The mean of `∑ b_k g(x_k)` over all questions `(x_k, b_k)` of the run at the parameter `ε`. For `g = 1` it is the mean number of
datum-gradients. -/
noncomputable def spent (g : E → ℝ) (ε : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ∑' k, ((M.ask O ε k ω).2 : ℝ≥0∞) * ENNReal.ofReal (g (M.ask O ε k ω).1) ∂M.P

/-- The information of the first `n` answers is at most the information of all answers. -/
theorem gained_le (ε : ℝ) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (M.gained O ε n ω) ∂M.P ≤ M.spent O (fun x => ‖O.u x‖ ^ 2) ε := by
  refine lintegral_mono fun ω => ?_
  rw [gained, ENNReal.ofReal_sum_of_nonneg fun _ _ => O.gain_nonneg _]
  refine le_trans (le_of_eq (sum_congr rfl fun k _ => ?_)) (ENNReal.sum_le_tsum (range n))
  rw [Family.gain, ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]

/-- **The van Trees inequality for the whole run.** The parameter has the prior density `q²` on `[-δ, δ]`. The mean squared error is
that of an arbitrary estimate from the start and all answers. The last factor contains the Fisher information `4 ∫ q'²` of the prior
and the mean information `b |u(x)|²` of the answers. -/
theorem bayes {δ : ℝ} (hδ : 0 ≤ δ) {q q' m m' : ℝ → ℝ} (hq : Root δ q q') (hm : ∀ ε, HasDerivAt m (m' ε) ε) (cm : Continuous m')
    (fin : ∫⁻ ε in Set.Icc (-δ) δ, (ENNReal.ofReal ((2 * q' ε) ^ 2) +
      ENNReal.ofReal (q ε ^ 2) * M.spent O (fun x => ‖O.u x‖ ^ 2) ε) ≠ ∞) :
    ‖∫ ε in Set.Icc (-δ) δ, m' ε * q ε ^ 2‖ₑ ^ 2 ≤
      (∫⁻ ε in Set.Icc (-δ) δ, ENNReal.ofReal (q ε ^ 2) * M.mse O ε (m ε)) *
      ∫⁻ ε in Set.Icc (-δ) δ, (ENNReal.ofReal ((2 * q' ε) ^ 2) +
        ENNReal.ofReal (q ε ^ 2) * M.spent O (fun x => ‖O.u x‖ ^ 2) ε) := by
  have mq := hq.cont.measurable
  have c0 : Continuous m := continuous_iff_continuousAt.mpr fun ε => (hm ε).continuousAt
  have mm := c0.measurable
  obtain ⟨K, hK⟩ : ∃ K, K = ∫⁻ ε in Set.Icc (-δ) δ, (ENNReal.ofReal ((2 * q' ε) ^ 2) +
      ENNReal.ofReal (q ε ^ 2) * M.spent O (fun x => ‖O.u x‖ ^ 2) ε) := ⟨_, rfl⟩
  rw [← hK] at fin ⊢
  -- the joint law of the parameter and the run
  obtain ⟨I, hI⟩ : ∃ I, I = (volume : Measure ℝ).restrict (Set.Icc (-δ) δ) := ⟨_, rfl⟩
  have fI : IsFiniteMeasure I := by rw [hI]; infer_instance
  obtain ⟨ν, hν⟩ : ∃ ν, ν = I.withDensity fun ε => ENNReal.ofReal (q ε ^ 2) := ⟨_, rfl⟩
  have fν : IsFiniteMeasure ν := by
    rw [hν]
    refine isFiniteMeasure_withDensity_ofReal ?_
    have i : Integrable (fun ε => q ε ^ 2) I := by
      rw [hI]; exact (hq.cont.pow 2).continuousOn.integrableOn_Icc
    exact i.2
  have mX := M.measurable_record O
  obtain ⟨X, hX⟩ : ∃ X : ℝ × (M.W × (ℕ → E)) → M.W × (ℕ → E), X = fun p => M.record O p.1 p.2 := ⟨_, rfl⟩
  rw [← hX] at mX
  obtain ⟨R, hR⟩ : ∃ R, R = (ν.prod M.P).map X := ⟨_, rfl⟩
  have fR : IsFiniteMeasure R := by rw [hR]; infer_instance
  have split : ∀ {F : ℝ × (M.W × (ℕ → E)) → ℝ≥0∞}, Measurable F →
      ∫⁻ p, F p ∂ν.prod M.P = ∫⁻ ε in Set.Icc (-δ) δ, ENNReal.ofReal (q ε ^ 2) * ∫⁻ ω, F (ε, ω) ∂M.P := fun {F} hF => by
    rw [lintegral_prod _ hF.aemeasurable, hν, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hF.lintegral_prod_right', hI]
    rfl
  -- a bounded estimate
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (-δ) δ) c0.continuousOn
  have B0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨by linarith, hδ⟩)
  obtain ⟨g, hg⟩ : ∃ g : M.W × (ℕ → E) → ℝ, g = fun x => max (-B) (min B (M.est x)) := ⟨_, rfl⟩
  have mg : Measurable g := by have := M.me; rw [hg]; fun_prop
  have bg : ∀ x, |g x| ≤ B := fun x => by
    rw [hg, abs_le]; exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have ig : Integrable g R := (integrable_const B).mono' mg.aestronglyMeasurable (.of_forall fun x => by rw [norm_eq_abs]; exact bg x)
  have clip : ∀ x y, |y| ≤ B → (g x - y) ^ 2 ≤ (M.est x - y) ^ 2 := fun x y hy => by
    rw [abs_le] at hy
    rw [hg, sq_le_sq]
    beta_reduce
    rcases le_total (M.est x) (-B) with h | h
    · rw [min_eq_right (by linarith), max_eq_left h, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    · rcases le_total B (M.est x) with h' | h'
      · rw [min_eq_left h', max_eq_right (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
      · rw [min_eq_right h', max_eq_right h]
  -- its conditional means
  have conv : ∀ᵐ x ∂R, Tendsto (fun n => (R[g | filt M.W E n]) x) atTop (𝓝 (g x)) := by
    refine ig.tendsto_ae_condExp ?_
    rw [iSup_filt]; exact mg.stronglyMeasurable
  have bdd : ∀ᵐ x ∂R, ∀ n, |(R[g | filt M.W E n]) x| ≤ B := ae_all_iff.mpr fun n =>
    ae_bdd_abs_condExp_of_ae_bdd_abs (.of_forall bg)
  have fact : ∀ n, ∃ h : M.W × (ℕ → E) → ℝ, Measurable h ∧ R[g | filt M.W E n] = h ∘ cut n := fun n =>
    Measurable.exists_eq_measurable_comp (f := cut n) (stronglyMeasurable_condExp (m := filt M.W E n)).measurable
  choose h mh eh using fact
  have hm' : ∀ᵐ p ∂ν.prod M.P, |m p.1| ≤ B := by
    have a : ∀ᵐ ε ∂ν, |m ε| ≤ B := by
      rw [hν]
      refine (withDensity_absolutelyContinuous _ _).ae_le ?_
      rw [hI]
      exact (ae_restrict_iff' measurableSet_Icc).mpr (.of_forall fun ε hε => hB ε hε)
    exact Measure.quasiMeasurePreserving_fst.ae a
  -- the inequality for the conditional means
  have step : ∀ n, ‖∫ ε in Set.Icc (-δ) δ, m' ε * q ε ^ 2‖ₑ ^ 2 ≤
      (∫⁻ p, ENNReal.ofReal ((h n (cut n (X p)) - m p.1) ^ 2) ∂ν.prod M.P) * K := fun n => by
    refine (M.trees O hδ hq hm cm n (mh n)).trans ?_
    have m1 : Measurable fun p => h n (cut n (X p)) := (mh n).comp ((measurable_cut n).comp mX)
    rw [split (F := fun p => ENNReal.ofReal ((h n (cut n (X p)) - m p.1) ^ 2))
      ((m1.sub (mm.comp measurable_fst)).pow_const 2).ennreal_ofReal, hK]
    refine mul_le_mul' (le_of_eq (lintegral_congr fun ε => ?_)) (lintegral_mono fun ε => ?_)
    · congr 1
      refine lintegral_congr fun ω => ?_
      rw [hX]; beta_reduce; rw [cut_record]
    · exact add_le_add le_rfl (mul_le_mul' le_rfl (M.gained_le O ε n))
  have lim : Tendsto (fun n => ∫⁻ p, ENNReal.ofReal ((h n (cut n (X p)) - m p.1) ^ 2) ∂ν.prod M.P) atTop
      (𝓝 (∫⁻ p, ENNReal.ofReal ((g (X p) - m p.1) ^ 2) ∂ν.prod M.P)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun _ => ENNReal.ofReal ((2 * B) ^ 2)) (fun n => ?_) (fun n => ?_) ?_ ?_
    · have m1 : Measurable fun p => h n (cut n (X p)) := (mh n).comp ((measurable_cut n).comp mX)
      exact ((m1.sub (mm.comp measurable_fst)).pow_const 2).ennreal_ofReal
    · filter_upwards [hm', ae_of_ae_map mX.aemeasurable (hR ▸ bdd)] with p h1 h2
      have h2 := h2 n
      rw [← hR, eh n] at h2
      refine ENNReal.ofReal_le_ofReal (sq_le_sq' ?_ ?_)
      · have := (abs_le.mp h1).2; have := (abs_le.mp h2).1; simp only [Function.comp_apply] at this; linarith
      · have := (abs_le.mp h1).1; have := (abs_le.mp h2).2; simp only [Function.comp_apply] at this; linarith
    · rw [lintegral_const]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    · filter_upwards [ae_of_ae_map mX.aemeasurable (hR ▸ conv)] with p hp
      rw [← hR] at hp
      refine (ENNReal.continuous_ofReal.tendsto _).comp (((hp.congr fun n => ?_).sub_const _).pow 2)
      rw [eh n]; rfl
  refine (ge_of_tendsto' (ENNReal.Tendsto.mul_const lim (Or.inr fin)) step).trans ?_
  gcongr
  have m2 : Measurable fun p => M.est (X p) := M.me.comp mX
  calc ∫⁻ p, ENNReal.ofReal ((g (X p) - m p.1) ^ 2) ∂ν.prod M.P
      ≤ ∫⁻ p, ENNReal.ofReal ((M.est (X p) - m p.1) ^ 2) ∂ν.prod M.P :=
        lintegral_mono_ae (hm'.mono fun p hp => ENNReal.ofReal_le_ofReal (clip _ _ hp))
    _ = _ := by
        rw [split (F := fun p => ENNReal.ofReal ((M.est (X p) - m p.1) ^ 2))
          ((m2.sub (mm.comp measurable_fst)).pow_const 2).ennreal_ofReal, hX]; rfl

end Method

end RTS.InfoOracle
