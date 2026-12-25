import RTS.Dynamics.PolarGaussian.ShiftedGaussianNoise
import RTS.Basics.Gaussian.ChiSquareAdaptiveRun
import RTS.Cost.AdaptiveRuns.EfficiencyBound

/-!
# The sequential Gaussian oracle model (paper: `sec:cost-bound`, `lem:chi2`, `prop:cramer-rao`(i))

A sampler chooses the query point and the batch size of query `k + 1` from its start and auxiliary
randomness `w` and from the past answers. The oracle answers `-(y - c) + (σ / √B) ζ` with a fresh
standard Gaussian vector `ζ`. A batch size of zero means that the run has stopped.
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology Finset
open scoped RealInnerProductSpace ENNReal

namespace RTS.Oracle

open ShiftedNoise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {W : Type*} [MeasurableSpace W]

/-- Query points and batch sizes as functions of `w` and the past answers (zero beyond the first `k`). -/
structure Sampler (W E : Type*) [MeasurableSpace W] [MeasurableSpace E] where
  query : ℕ → W × (ℕ → E) → E
  batch : ℕ → W × (ℕ → E) → ℝ
  mq : ∀ k, Measurable (query k)
  mb : ∀ k, Measurable (batch k)
  b0 : ∀ k z, 0 ≤ batch k z

/-- The oracle's answer to query `k + 1` for the center `c`. -/
noncomputable def answer (S : Sampler W E) (σ : ℝ) (c : E) (k : ℕ) (w : W) (a : ℕ → E) (z : E) : E :=
  if S.batch k (w, a) = 0 then 0 else -(S.query k (w, a) - c) + (σ / √(S.batch k (w, a))) • z

/-- The answers after `n` queries. -/
noncomputable def run (S : Sampler W E) (σ : ℝ) (c : E) (w : W) (ζ : ℕ → E) : ℕ → (ℕ → E)
  | 0 => 0
  | k + 1 => Function.update (run S σ c w ζ k) k (answer S σ c k w (run S σ c w ζ k) (ζ k))

/-- The number of datum-gradients used. -/
noncomputable def grads (S : Sampler W E) (σ : ℝ) (c : E) (n : ℕ) (w : W) (ζ : ℕ → E) : ℝ :=
  ∑ k ∈ range n, S.batch k (w, run S σ c w ζ k)

/-- The precision of query `k + 1`. -/
noncomputable def prec (S : Sampler W E) (σ : ℝ) (c : E) (k : ℕ) (w : W) (ζ : ℕ → E) : ℝ :=
  √(S.batch k (w, run S σ c w ζ k)) / σ

variable {S : Sampler W E} {σ : ℝ}

theorem run_succ (c : E) (w : W) (ζ : ℕ → E) (k : ℕ) : run S σ c w ζ (k + 1) =
    Function.update (run S σ c w ζ k) k (answer S σ c k w (run S σ c w ζ k) (ζ k)) := rfl

theorem measurable_answer {𝓧 : Type*} {m : MeasurableSpace 𝓧} {c : 𝓧 → E} {w : 𝓧 → W} {a : 𝓧 → ℕ → E} {z : 𝓧 → E}
    (hc : Measurable c) (hw : Measurable w) (ha : Measurable a) (hz : Measurable z) (k : ℕ) :
    Measurable fun x => answer S σ (c x) k (w x) (a x) (z x) := by
  have h1 := (S.mb k).comp (hw.prodMk ha)
  have h2 := (S.mq k).comp (hw.prodMk ha)
  unfold answer
  refine Measurable.ite (h1 (measurableSet_singleton 0)) measurable_const ?_
  exact ((h2.sub hc).neg).add ((measurable_const.div h1.sqrt).smul hz)

theorem measurable_run {𝓧 : Type*} {m : MeasurableSpace 𝓧} {c : 𝓧 → E} {w : 𝓧 → W} {ζ : 𝓧 → ℕ → E}
    (hc : Measurable c) (hw : Measurable w) (n : ℕ) (hz : ∀ j < n, Measurable fun x => ζ x j) :
    Measurable fun x => run S σ (c x) (w x) (ζ x) n := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have ih := ih fun j hj => hz j (hj.trans n.lt_succ_self)
    have h1 := measurable_answer (S := S) (σ := σ) hc hw ih (hz n n.lt_succ_self) n
    refine measurable_pi_iff.mpr fun j => ?_
    by_cases hj : j = n
    · subst hj; simpa [run] using h1
    · simpa [run, hj, Function.comp_def] using (measurable_pi_apply j).comp ih

theorem measurable_prec {𝓧 : Type*} {m : MeasurableSpace 𝓧} {c : 𝓧 → E} {w : 𝓧 → W} {ζ : 𝓧 → ℕ → E}
    (hc : Measurable c) (hw : Measurable w) (n : ℕ) (hz : ∀ j < n, Measurable fun x => ζ x j) :
    Measurable fun x => prec S σ (c x) n (w x) (ζ x) :=
  (((S.mb n).comp (hw.prodMk (measurable_run hc hw n hz))).sqrt).div_const σ

theorem prec_sq (σ0 : 0 < σ) (c : E) (k : ℕ) (w : W) (ζ : ℕ → E) :
    prec S σ c k w ζ ^ 2 = S.batch k (w, run S σ c w ζ k) / σ ^ 2 := by
  rw [prec, div_pow, sq_sqrt (S.b0 _ _)]

/-- Moving the center by `t e` amounts to moving the next noise vector by `t` times the precision. -/
theorem answer_shift (σ0 : 0 < σ) (c e : E) (t : ℝ) (k : ℕ) (w : W) (a : ℕ → E) (z : E) :
    answer S σ (c + t • e) k w a (z + (-(t * (√(S.batch k (w, a)) / σ))) • e) = answer S σ c k w a z := by
  unfold answer
  split_ifs with h
  · rfl
  · have p : √(S.batch k (w, a)) ≠ 0 := (sqrt_pos.mpr (lt_of_le_of_ne (S.b0 _ _) (Ne.symm h))).ne'
    have : (σ / √(S.batch k (w, a))) • (z + (-(t * (√(S.batch k (w, a)) / σ))) • e) =
        (σ / √(S.batch k (w, a))) • z - t • e := by
      rw [smul_add, smul_smul, sub_eq_add_neg, ← neg_smul]
      congr 2; field_simp
    rw [this]; abel

/-- One query: the likelihood ratio of the answers for the centers `c + t e` and `c`. -/
theorem one_shift (σ0 : 0 < σ) (c : E) {e : E} (he : ‖e‖ = 1) (t : ℝ) (k : ℕ) (w : W) (a : ℕ → E) {F : E → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ z, F (answer S σ (c + t • e) k w a z) ∂stdGaussian E = ∫⁻ z, F (answer S σ c k w a z) *
      ENNReal.ofReal (exp (t * (√(S.batch k (w, a)) / σ) * ⟪z, e⟫ - (t * (√(S.batch k (w, a)) / σ)) ^ 2 / 2)) ∂stdGaussian E := by
  have hf : Measurable fun z => F (answer S σ (c + t • e) k w a z) :=
    hF.comp (measurable_answer (c := fun _ => c + t • e) (w := fun _ => w) (a := fun _ => a) (z := fun z => z)
      measurable_const measurable_const measurable_const measurable_id k)
  have := lintegral_shift ((-(t * (√(S.batch k (w, a)) / σ))) • e) hf
  rw [← this]
  refine lintegral_congr fun z => ?_
  simp only [answer_shift σ0]
  rw [mul_comm]
  congr 2
  rw [ShiftedNoise.dens, real_inner_smul_right, norm_smul, he, mul_one, norm_eq_abs, sq_abs]
  congr 1; ring

/-- Averaging over the next noise vector, against a weight that depends on the past. -/
theorem fold_next {n : ℕ} {A : (ℕ → E) → ℕ → E} (hA : Measurable[past E n] A) {M : (ℕ → E) → ℝ≥0∞}
    (hM : Measurable[past E n] M) {H : (ℕ → E) × E → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ ζ, (∫⁻ z, H (A ζ, z) ∂stdGaussian E) * M ζ ∂PN E = ∫⁻ ζ, H (A ζ, ζ n) * M ζ ∂PN E := by
  have := lintegral_next (hM.prodMk hA) (f := fun q : (ℝ≥0∞ × (ℕ → E)) × E => H (q.1.2, q.2) * q.1.1)
    ((hH.comp (measurable_fst.snd.prodMk measurable_snd)).mul measurable_fst.fst)
  rw [this]
  refine lintegral_congr fun ζ => ?_
  exact (lintegral_mul_const _ (hH.comp (measurable_const.prodMk measurable_id))).symm

/-- The likelihood ratio of two centers that differ by `t e`, at a fixed start `w`. -/
theorem shift_run (σ0 : 0 < σ) (c : E) {e : E} (he : ‖e‖ = 1) (t : ℝ) (w : W) (n : ℕ) {F : (ℕ → E) → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ ζ, F (run S σ (c + t • e) w ζ n) ∂PN E = ∫⁻ ζ, F (run S σ c w ζ n) *
      ENNReal.ofReal (mart (fun k ζ => prec S σ c k w ζ) (fun k ζ => ⟪ζ k, e⟫) n t ζ) ∂PN E := by
  induction n generalizing F with
  | zero => simp [run, mart]
  | succ n ih =>
    have mr : ∀ c' : E, Measurable[past E n] fun ζ : ℕ → E => run S σ c' w ζ n := fun c' =>
      measurable_run (S := S) (σ := σ) (m := past E n) (c := fun _ => c') (w := fun _ => w) (ζ := fun ζ => ζ)
        measurable_const measurable_const n fun j hj => measurable_noise hj
    have mu : ∀ c' : E, Measurable fun p : (ℕ → E) × E => F (Function.update p.1 n (answer S σ c' n w p.1 p.2)) := fun c' => by
      refine hF.comp (measurable_pi_iff.mpr fun j => ?_)
      by_cases hj : j = n
      · subst hj
        simpa using measurable_answer (S := S) (σ := σ) (c := fun _ : (ℕ → E) × E => c') (w := fun _ => w)
          measurable_const measurable_const measurable_fst measurable_snd j
      · simpa [hj, Function.comp_def] using (measurable_pi_apply j).comp (measurable_fst (α := ℕ → E) (β := E))
    let p : (ℕ → E) → ℝ := fun a => √(S.batch n (w, a)) / σ
    have mp : Measurable p := (((S.mb n).comp (measurable_const.prodMk measurable_id)).sqrt).div_const σ
    let G : (ℕ → E) → ℝ≥0∞ := fun a => ∫⁻ z, F (Function.update a n (answer S σ c n w a z)) *
      ENNReal.ofReal (exp (t * p a * ⟪z, e⟫ - (t * p a) ^ 2 / 2)) ∂stdGaussian E
    have mH : Measurable fun q : (ℕ → E) × E => F (Function.update q.1 n (answer S σ c n w q.1 q.2)) *
        ENNReal.ofReal (exp (t * p q.1 * ⟪q.2, e⟫ - (t * p q.1) ^ 2 / 2)) := (mu c).mul (by fun_prop)
    have mG : Measurable G := mH.lintegral_prod_right'
    -- the shift of one Gaussian vector
    have eG : ∀ a, ∫⁻ z, F (Function.update a n (answer S σ (c + t • e) n w a z)) ∂stdGaussian E = G a := fun a =>
      one_shift σ0 c he t n w a (F := fun x => F (Function.update a n x)) (hF.comp (measurable_update a))
    have a1 := lintegral_next (mr (c + t • e))
      (f := fun p => F (Function.update p.1 n (answer S σ (c + t • e) n w p.1 p.2))) (mu (c + t • e))
    simp only [eG] at a1
    simp only [run_succ]
    rw [a1, ih mG]
    clear a1 ih eG mG mu
    have mM : Measurable[past E n] fun ζ : ℕ → E =>
        ENNReal.ofReal (mart (fun k ζ => prec S σ c k w ζ) (fun k ζ => ⟪ζ k, e⟫) n t ζ) := by
      refine Measurable.ennreal_ofReal ?_
      unfold mart
      refine Finset.measurable_fun_prod _ fun k hk => ?_
      have hk := mem_range.mp hk
      have h1 : Measurable[past E n] fun ζ : ℕ → E => prec S σ c k w ζ :=
        measurable_prec (S := S) (σ := σ) (m := past E n) (c := fun _ => c) (w := fun _ => w) (ζ := fun ζ => ζ)
          measurable_const measurable_const k fun j hj => measurable_noise (hj.trans hk)
      have h2 : Measurable[past E n] fun ζ : ℕ → E => ⟪ζ k, e⟫ := (measurable_noise hk).inner_const
      exact measurable_exp.comp (((h1.const_mul t).mul h2).sub (((h1.const_mul t).pow_const 2).div_const 2))
    refine (fold_next (mr c) mM mH).trans (lintegral_congr fun ζ => ?_)
    have : mart (fun k ζ => prec S σ c k w ζ) (fun k ζ => ⟪ζ k, e⟫) (n + 1) t ζ =
        mart (fun k ζ => prec S σ c k w ζ) (fun k ζ => ⟪ζ k, e⟫) n t ζ *
          exp (t * prec S σ c n w ζ * ⟪ζ n, e⟫ - (t * prec S σ c n w ζ) ^ 2 / 2) := prod_range_succ _ _
    rw [this, ENNReal.ofReal_mul (mart_pos _ _ _).le, mul_assoc]
    exact congrArg _ (mul_comm _ _)

/-! ### The run on `W × (ℕ → E)` as an adaptive run -/

variable (E W) in
/-- The start and the first `k` noise vectors. -/
def filt : Filtration ℕ (inferInstance : MeasurableSpace (W × (ℕ → E))) where
  seq k := MeasurableSpace.prod ‹MeasurableSpace W› (past E k)
  mono' _ _ h := sup_le_sup le_rfl (MeasurableSpace.comap_mono (past_mono h))
  le' k := sup_le_sup le_rfl (MeasurableSpace.comap_mono (past_le k))

theorem indep_past (k : ℕ) : Indep (past E k) (MeasurableSpace.comap (fun ζ : ℕ → E => ζ k) inferInstance) (PN E) := by
  have ind : iIndepFun (fun i (ω : ℕ → E) => ω i) (PN E) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => stdGaussian E) (X := fun _ x => x) fun _ => measurable_id
  have i1 := indep_iSup_of_disjoint (S := Set.Iio k) (T := {k})
    (fun i => (measurable_pi_apply i).comap_le) ((iIndepFun_iff_iIndep _ _ _).mp ind) (by simp)
  exact indep_of_indep_of_le_right i1 (le_iSup₂_of_le (f := fun i (_ : i ∈ ({k} : Set ℕ)) =>
    MeasurableSpace.comap (fun ω : ℕ → E => ω i) inferInstance) k rfl le_rfl)

/-- The run satisfies the hypotheses of `lem:chi2`. The center may depend on the start `w`. -/
theorem adaptive {μ : Measure W} [IsProbabilityMeasure μ] {C : W → E} (hC : Measurable C) {e : E} (he : ‖e‖ = 1) :
    AdaptiveRun (μ.prod (PN E)) (filt E W) (fun k ω => prec S σ (C ω.1) k ω.1 ω.2) fun k ω => ⟪ω.2 k, e⟫ where
  pred k := by
    have m1 : Measurable[filt E W k] (Prod.fst : W × (ℕ → E) → W) := @measurable_fst W (ℕ → E) _ (past E k)
    have m2 : ∀ j < k, Measurable[filt E W k] fun ω : W × (ℕ → E) => ω.2 j := fun j hj =>
      (measurable_noise hj).comp (@measurable_snd W (ℕ → E) _ (past E k))
    exact measurable_prec (S := S) (σ := σ) (m := filt E W k) (c := fun ω : W × (ℕ → E) => C ω.1) (w := Prod.fst)
      (ζ := Prod.snd) (hC.comp m1) m1 k m2
  adapt k := by
    have : Measurable[filt E W (k + 1)] fun ω : W × (ℕ → E) => ω.2 k :=
      (measurable_noise k.lt_succ_self).comp (@measurable_snd W (ℕ → E) _ (past E (k + 1)))
    exact this.inner_const
  law k := by
    have h1 : (μ.prod (PN E)).map (fun ω : W × (ℕ → E) => ω.2 k) = stdGaussian E := by
      rw [show (fun ω : W × (ℕ → E) => ω.2 k) = (fun ζ : ℕ → E => ζ k) ∘ Prod.snd from rfl,
        ← Measure.map_map (measurable_pi_apply k) measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]
      exact infinitePi_map_eval (fun _ : ℕ => stdGaussian E) k
    rw [show (fun ω : W × (ℕ → E) => ⟪ω.2 k, e⟫) = (fun z : E => ⟪z, e⟫) ∘ fun ω => ω.2 k from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop), h1]
    refine Measure.ext_of_charFun ?_
    ext u
    rw [charFun_apply, integral_map (by fun_prop) (by fun_prop), charFun_gaussianReal]
    have := charFun_stdGaussian (E := E) (t := u • e)
    rw [charFun_apply] at this
    simp only [real_inner_smul_right] at this
    have e1 : ∀ z : E, ((⟪(⟪z, e⟫ : ℝ), u⟫ : ℝ) : ℂ) = ((u * ⟪z, e⟫ : ℝ) : ℂ) := fun z => by simp
    simp only [e1]
    rw [this, norm_smul, he, mul_one, norm_eq_abs, ← Complex.ofReal_pow, sq_abs]
    congr 1; push_cast; ring
  indep k := by
    rw [Indep_iff]
    rintro A _ hA ⟨D, hD, rfl⟩
    have hA' : MeasurableSet A := (filt E W).le k A hA
    have hD' : MeasurableSet ((fun ω : W × (ℕ → E) => ⟪ω.2 k, e⟫) ⁻¹' D) :=
      (show Measurable fun ω : W × (ℕ → E) => ⟪ω.2 k, e⟫ by fun_prop) hD
    have hD2 : MeasurableSet ((fun ζ : ℕ → E => ⟪ζ k, e⟫) ⁻¹' D) :=
      (show Measurable fun ζ : ℕ → E => ⟪ζ k, e⟫ by fun_prop) hD
    have pD : (μ.prod (PN E)) ((fun ω : W × (ℕ → E) => ⟪ω.2 k, e⟫) ⁻¹' D) = PN E ((fun ζ : ℕ → E => ⟪ζ k, e⟫) ⁻¹' D) := by
      have : (fun ω : W × (ℕ → E) => ⟪ω.2 k, e⟫) ⁻¹' D = Set.univ ×ˢ ((fun ζ : ℕ → E => ⟪ζ k, e⟫) ⁻¹' D) := by ext; simp
      rw [this, Measure.prod_prod, measure_univ, one_mul]
    rw [pD, Measure.prod_apply (hA'.inter hD'), Measure.prod_apply hA', ← lintegral_mul_const _ (measurable_measure_prodMk_left hA')]
    refine lintegral_congr fun w => ?_
    have sec : MeasurableSet[past E k] (Prod.mk w ⁻¹' A) := (@measurable_prodMk_left W (ℕ → E) _ (past E k) w) hA
    have := (Indep_iff _ _ _).mp (indep_past (E := E) k) (Prod.mk w ⁻¹' A) ((fun ζ : ℕ → E => ⟪ζ k, e⟫) ⁻¹' D) sec
      ⟨(fun z : E => ⟪z, e⟫) ⁻¹' D, (show Measurable fun z : E => ⟪z, e⟫ by fun_prop) hD, rfl⟩
    rw [← this]; rfl

theorem cost_eq (σ0 : 0 < σ) (C : W → E) (n : ℕ) (ω : W × (ℕ → E)) :
    cost (fun k (ω : W × (ℕ → E)) => prec S σ (C ω.1) k ω.1 ω.2) n ω = grads S σ (C ω.1) n ω.1 ω.2 / σ ^ 2 := by
  unfold cost grads
  rw [sum_div]
  exact sum_congr rfl fun k _ => prec_sq σ0 _ _ _ _

/-- An identity for all `F ≥ 0` gives the identity for real functions. -/
theorem integral_of_lintegral {Ω 𝓨 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓨] {P : Measure Ω} {X Y : Ω → 𝓨}
    (mX : Measurable X) (mY : Measurable Y) {L : Ω → ℝ} (L0 : ∀ ω, 0 ≤ L ω) (mL : Measurable L)
    (h : ∀ F : 𝓨 → ℝ≥0∞, Measurable F → ∫⁻ ω, F (X ω) ∂P = ∫⁻ ω, F (Y ω) * ENNReal.ofReal (L ω) ∂P) {T : 𝓨 → ℝ}
    (mT : Measurable T) : ∫ ω, T (X ω) ∂P = ∫ ω, T (Y ω) * L ω ∂P := by
  have e : P.map X = (P.withDensity fun ω => ENNReal.ofReal (L ω)).map Y := by
    refine Measure.ext_of_lintegral _ fun F hF => ?_
    rw [lintegral_map hF mX, lintegral_map hF mY, h F hF]
    refine Eq.trans ?_ (lintegral_withDensity_eq_lintegral_mul P mL.ennreal_ofReal (hF.comp mY)).symm
    exact lintegral_congr fun ω => mul_comm _ _
  rw [← integral_map mX.aemeasurable mT.aestronglyMeasurable, e, integral_map mY.aemeasurable mT.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul mL.ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  simp only [ENNReal.toReal_ofReal (L0 ω), smul_eq_mul]; ring

/-- `prop:cramer-rao`(i): a start that does not depend on the center `c`. `T` is any statistic of the start, the
auxiliary randomness and the answers, and `d` is the derivative of its mean along `e`. -/
theorem cramer_rao (σ0 : 0 < σ) {μ : Measure W} [IsProbabilityMeasure μ] (c : E) {e : E} (he : ‖e‖ = 1) (n : ℕ) {B : ℝ}
    (hB : ∀ w ζ, grads S σ c n w ζ ≤ B) {T : W × (ℕ → E) → ℝ} (mT : Measurable T)
    (hT : MemLp (fun ω : W × (ℕ → E) => T (ω.1, run S σ c ω.1 ω.2 n)) 2 (μ.prod (PN E))) {d : ℝ}
    (hd : HasDerivAt (fun u : ℝ => ∫ ω : W × (ℕ → E), T (ω.1, run S σ (c + u • e) ω.1 ω.2 n) ∂μ.prod (PN E)) d 0) :
    σ ^ 2 * d ^ 2 ≤ Var[fun ω : W × (ℕ → E) => T (ω.1, run S σ c ω.1 ω.2 n); μ.prod (PN E)] *
      ∫ ω : W × (ℕ → E), grads S σ c n ω.1 ω.2 ∂μ.prod (PN E) := by
  have A := adaptive (S := S) (σ := σ) (μ := μ) (C := fun _ => c) measurable_const he
  have mr : ∀ c' : E, Measurable fun ω : W × (ℕ → E) => (ω.1, run S σ c' ω.1 ω.2 n) := fun c' =>
    measurable_fst.prodMk (measurable_run (S := S) (σ := σ) (c := fun _ : W × (ℕ → E) => c') (w := Prod.fst) (ζ := Prod.snd)
      measurable_const measurable_fst n fun j _ => by fun_prop)
  have key : ∀ t : ℝ, ∫ ω : W × (ℕ → E), T (ω.1, run S σ (c + t • e) ω.1 ω.2 n) ∂μ.prod (PN E) =
      ∫ ω : W × (ℕ → E), T (ω.1, run S σ c ω.1 ω.2 n) *
        mart (fun k (ω : W × (ℕ → E)) => prec S σ c k ω.1 ω.2) (fun k ω => ⟪ω.2 k, e⟫) n t ω ∂μ.prod (PN E) := fun t => by
    have mM : Measurable (mart (fun k (ω : W × (ℕ → E)) => prec S σ c k ω.1 ω.2) (fun k ω => ⟪ω.2 k, e⟫) n t) :=
      (A.measurable_mart n t).mono ((filt E W).le n) le_rfl
    refine integral_of_lintegral (mr _) (mr _) (fun ω => (mart_pos _ _ _).le) mM (fun F hF => ?_) mT
    refine (lintegral_prod _ (hF.comp (mr _)).aemeasurable).trans (Eq.trans ?_
      (lintegral_prod _ ((hF.comp (mr c)).mul mM.ennreal_ofReal).aemeasurable).symm)
    exact lintegral_congr fun w => shift_run σ0 c he t w n (F := fun a => F (w, a)) (hF.comp (measurable_const.prodMk measurable_id))
  have ce : ∀ ω, cost (fun k (ω : W × (ℕ → E)) => prec S σ c k ω.1 ω.2) n ω = grads S σ c n ω.1 ω.2 / σ ^ 2 :=
    fun ω => cost_eq σ0 (fun _ => c) n ω
  have hc := A.cramer_rao n (B := B / σ ^ 2) (fun ω => (ce ω).le.trans (div_le_div_of_nonneg_right (hB _ _) (by positivity)))
    (r := fun _ _ => 1) (fun _ => measurable_const) (fun _ _ => zero_le_one) (fun _ => memLp_const 1) (fun _ => by simp)
    (I₀ := 0) (by simp) hT (d := d) (by
      have := hasDerivAt_iff_tendsto_slope_zero.mp hd
      refine this.congr fun t => ?_
      simp only [zero_add, one_mul, zero_smul, add_zero, smul_eq_mul]
      rw [key t]; ring)
  simp only [ce, zero_add] at hc
  rw [integral_div, ← variance_eq_integral hT.aestronglyMeasurable.aemeasurable] at hc
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)] at hc
  linarith

end RTS.Oracle
