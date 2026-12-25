import RTS.Bias.EveryLength.CompositionTrajectories
import RTS.Bias.NoisyChain.NoiseTempers

/-!
# Uniform ergodicity at every trajectory length (paper: `thm:every-length`)

* `erg_near`: geometric ergodicity for a fixed number of steps of a composition with nonnegative arcs, for factors of the scores near one.
* `tame_scale`: a multiple of the potential of a regular target is, up to a constant, the potential of a regular target.
* `erg_word`: geometric ergodicity for all factors of the scores in `[1/2, 2]`.
* `erg_flow_every`: the chain with exact trajectories of a fixed length.
* `uerg_every`: hence `BiasSigma.UErgN` holds for every regular target at every length `S > 0`, for the noise levels with common bounds of the level, of its gradient and of the Lipschitz
  constant of the gradient.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal

namespace RTS.ClasUErg

open Sampler FlowMap FlowSteps ShadowThm ShadowDensity BiasHarris BiasAbstract BiasKernel BiasMain BiasTame BiasSource BiasPath BiasRun BiasDrift BiasRadial BiasErgodic BiasGauss
  BiasPot BiasNoise GapErg GapSteer GapNoise GapNoisePath GapNoiseDoeblin VaryMix VaryErg ZigRev ZigSec ZigLan ZigNoise ZigErg ClasVisit ClasDoeb ClasNear ClasErg ClasWord

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {L : E → ℝ} {m b M Γ γ : ℝ}

/-! ### Factors of the scores near one -/

/-- **Geometric ergodicity for a fixed number of steps**, every regular target and every trajectory length `S > 0`. The constants do not depend on the number of steps, on the
admissible noise level and on the factor `a` of the scores with `|a - 1| ≤ a₀`. -/
theorem erg_near [Nontrivial E] (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {l : List Sub} (hl : Pos l) (hd : dsum l = 1) (hk : ksum l = 1) {S sb Ls Gs lam : ℝ} (S0 : 0 < S) (sb0 : 0 ≤ sb)
    (Ls0 : 0 ≤ Ls) (Gs0 : 0 ≤ Gs) (l0 : 0 < lam) :
    ∃ q K₁ C ρ M' a₀ : ℝ, ∃ K₀ : ℕ, 0 < a₀ ∧ ∀ K ≥ K₀, ∀ sg : E → ℝ, Lev2 sg sb Ls Gs → ∀ a : ℝ, |a - 1| ≤ a₀ →
      Drift (ker ((unif E).prod (noise E K)) (nF (scr L) sg a l S K)) (wt lam) q K₁ ∧
        ∃ μ, Erg (ker ((unif E).prod (noise E K)) (nF (scr L) sg a l S K)) (wt lam) C ρ M' μ := by
  have hF := fld_lip h
  obtain ⟨q, K₁, q0, q1, k1, K₂, D⟩ := drift h hl hd hk hD S0 sb0 l0
  obtain ⟨R, r, hR, r2, hr⟩ := radius (E := E) q1 k1 l0
  have pth : ∀ z, ‖(fl L S z).1 - z.1‖ ≤ S := fun z => (disp_flow hF S z).trans (by rw [abs_of_pos S0])
  obtain ⟨R₀, R00, dob⟩ := doeblin_fix (continuous_flow_right hF S) (flow_flip_flow hF S) S0.le pth (far_all h hD S0)
  obtain ⟨C, C1, -, HN⟩ := word_good h hD hl hd (R := R₀) (S := S) R00 S0.le sb0 Ls0 Gs0
  obtain ⟨C', C1', HF⟩ := flow_reg h hD R00 S0.le
  obtain ⟨δ₂, δ20, dob⟩ := dob (max C C') (le_max_of_le_left (by linarith)) (reg_mono (HF S S0.le le_rfl) (le_max_right _ _))
  obtain ⟨n, R₁, δ₁, n1, R10, δ10, dob⟩ := dob r
  obtain ⟨ε, ε0, dob⟩ := dob (1 / 4) (by norm_num)
  obtain ⟨a₀, K₃, a00, a01, k3, nf⟩ := word_near h hD hl hd hk (R := max R₀ R₁) (S := S) (δ := min δ₁ δ₂ / 2) (le_max_of_le_left R00) S0 (by positivity)
  obtain ⟨C₀, C01, -, HN'⟩ := word_good h hD hl hd (R := R₁) (S := S) R10 S0.le sb0 Ls0 Gs0
  obtain ⟨K₄, k4, HN⟩ := HN (min δ₁ δ₂ / 2) (by positivity)
  obtain ⟨K₅, k5, HN'⟩ := HN' (min δ₁ δ₂ / 2) (by positivity)
  obtain ⟨C'', ρ, e⟩ := erg_of (X := E) q0 q1 k1 ε0 n1 hR
  refine ⟨q, K₁, C'', ρ, K₁ / (1 - q), a₀, max (max K₂ K₃) (max K₄ K₅), a00, fun K hK sg hsg a ha => ?_⟩
  have hK2 : K₂ ≤ K := ((le_max_left _ _).trans (le_max_left _ _)).trans hK
  have hK3 : K₃ ≤ K := ((le_max_right _ _).trans (le_max_left _ _)).trans hK
  have hK4 : K₄ ≤ K := ((le_max_left _ _).trans (le_max_right _ _)).trans hK
  have hK5 : K₅ ≤ K := ((le_max_right _ _).trans (le_max_right _ _)).trans hK
  have K0 : 0 < K := k3.trans hK3
  obtain ⟨a1, a2⟩ : 1 / 2 ≤ a ∧ a ≤ 2 := by
    have := abs_le.mp (ha.trans a01)
    constructor <;> linarith [this.1, this.2]
  have a0 : 0 ≤ a := by linarith
  have d := D K hK2 sg hsg.lev.meas hsg.lev.bd a a1 a2
  have mF : Measurable (nF (scr L) sg a l S K) := meas_nF h.contScr.continuous.measurable hsg.lev.meas a l S K
  haveI : IsMarkovKernel (ker ((unif E).prod (noise E K)) (nF (scr L) sg a l S K)) := markov_ker mF
  obtain ⟨G, mG, pG, hG⟩ := HN K hK4 sg hsg a a0 a2 K K0 le_rfl
  obtain ⟨G', mG', pG', hG'⟩ := HN' K hK5 sg hsg a a0 a2 K K0 le_rfl
  have nf := nf K hK3 sg a ha
  have dd := min_le_left δ₁ δ₂
  have dd' := min_le_right δ₁ δ₂
  obtain ⟨ζ, ζ1, ζ2⟩ := dob (Fin K → E) (noise E K) (Wn L sg a l (S / K)) G' G (meas_Wn h hsg.lev.meas a l (S / K) K) pG' mG pG
    (fun ω hω z hz => by
      have x1 := (le_add_of_nonneg_right (norm_nonneg _)).trans ((hG' ω hω).2 z hz)
      have x2 := nf z (hz.trans (le_max_right _ _))
      refine (norm_sub_le_norm_sub_add_norm_sub _ (Wn L sg a l (S / K) (fun _ : Fin K => 0) z).1 _).trans ((add_le_add x1 x2).trans (by linarith)))
    (fun ω hω => by
      obtain ⟨b1, b2⟩ := hG ω hω
      refine ⟨reg_mono b1 (le_max_left _ _), fun z hz => ?_⟩
      have x1 := (le_add_of_nonneg_right (norm_nonneg _)).trans (b2 z hz)
      have x2 := nf z (hz.trans (le_max_left _ _))
      refine (norm_sub_le_norm_sub_add_norm_sub _ (Wn L sg a l (S / K) (fun _ : Fin K => 0) z).1 _).trans ((add_le_add x1 x2).trans (by linarith)))
  exact ⟨d, e _ _ d ⟨ζ, ζ1, fun z hz => ζ2 z (hr z hz)⟩⟩

/-! ### Multiples of a potential -/

omit [MeasurableSpace E] [BorelSpace E] in
theorem grad_scale {L : E → ℝ} (hL : Differentiable ℝ L) (a C : ℝ) : gradient (fun x => a * L x + C) = fun x => a • gradient L x := by
  funext x
  unfold gradient
  rw [fderiv_add_const, fderiv_const_mul (hL x), map_smul]

/-- **A multiple of the potential of a regular target** is, up to a constant, the potential of a regular target. -/
theorem tame_scale (h : Tame L m b M Γ γ) {a : ℝ} (a0 : 0 < a) : ∃ C : ℝ, Tame (fun x => a * L x + C) (a * m) (a * b) (a * M) (a * Γ) γ := by
  have m0 := h.m0
  obtain ⟨C₀, low⟩ := h.lower
  have fin : ∫⁻ x, ENNReal.ofReal (exp (-(a * L x))) ≠ ⊤ := by
    have i : Integrable (fun x : E => exp (a * C₀) * exp (0 * ‖x‖ - a * m / 4 * ‖x‖ ^ 2)) := (expint_aux (E := E) (show 0 < a * m / 4 by positivity) 0).const_mul _
    refine ne_top_of_le_ne_top i.lintegral_lt_top.ne (lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_)
    rw [← exp_add]
    refine exp_le_exp.mpr ?_
    have := mul_le_mul_of_nonneg_left (low x) a0.le
    linarith
  obtain ⟨C, hC⟩ := GapClass.norm_const (F := fun x => a * L x) (h.smooth.continuous.const_mul a) fin
  have eg := grad_scale (h.smooth.differentiable (by norm_num)) a C
  have eH : ∀ x, Hess (fun x => a * L x + C) x = a • Hess L x := fun x => by
    unfold Hess; rw [eg, fderiv_fun_const_smul (GapClass.grad_diff h.smooth x)]
  refine ⟨C, (contDiff_const.mul h.smooth).add contDiff_const, by positivity, mul_nonneg a0.le h.b0, mul_pos a0 h.M0, mul_nonneg a0.le h.G0, h.g0, fun x => ?_, fun x => ?_, fun x y hy => ?_, hC⟩
  · rw [eg]; simp only [inner_smul_right]
    have := mul_le_mul_of_nonneg_left (h.diss x) a0.le
    linarith
  · rw [eH, norm_smul, Real.norm_of_nonneg a0.le]; exact mul_le_mul_of_nonneg_left (h.hess x) a0.le
  · rw [eH, eH, ← smul_sub, norm_smul, Real.norm_of_nonneg a0.le]
    calc _ ≤ a * (Γ * exp (γ * ‖x‖) * ‖y - x‖) := mul_le_mul_of_nonneg_left (h.third x y hy) a0.le
      _ = _ := by ring

/-- The kicks for the scores of `L` with the factor `a` are the kicks for the scores of `a₁ L` with the factor `a / a₁`. -/
theorem gn_scale (h : Tame L m b M Γ γ) (sg : E → ℝ) (a C : ℝ) {a₁ : ℝ} (a10 : a₁ ≠ 0) : gn (scr L) sg a = gn (scr fun x => a₁ * L x + C) (fun x => a₁ * sg x) (a / a₁) := by
  funext ζ x
  have e : scr (fun x => a₁ * L x + C) x = a₁ • scr L x := by
    unfold scr; rw [grad_scale (h.smooth.differentiable (by norm_num)) a₁ C, smul_neg]
  unfold gn
  rw [e, mul_smul a₁ (sg x) ζ, ← smul_add, smul_smul]
  congr 1; field_simp

/-! ### All factors of the scores -/

section mono

variable {X : Type*} [MeasurableSpace X]

theorem drift_up {T : Kernel X X} {V : X → ℝ} {q q' K₁ K₂ : ℝ} (D : Drift T V q K₁) (hq : q ≤ q') (q1 : q' < 1) (hK : K₁ ≤ K₂) : Drift T V q' K₂ :=
  ⟨D.meas, D.one, D.lam0.trans hq, q1, D.K0.trans_le hK, fun z =>
    (D.drift z).trans (ENNReal.ofReal_le_ofReal (add_le_add (mul_le_mul_of_nonneg_right hq (zero_le_one.trans (D.one z))) hK))⟩

theorem erg_up {T : Kernel X X} {V : X → ℝ} {C C' ρ ρ' M₁ M₂ : ℝ} {μ : Measure X} (D : Erg T V C ρ M₁ μ) (hC : C ≤ C') (hρ : ρ ≤ ρ') (r1 : ρ' < 1) (hM : M₁ ≤ M₂) : Erg T V C' ρ' M₂ μ where
  prob := D.prob
  stat := D.stat
  uniq := D.uniq
  int := D.int
  mom := D.mom.trans hM
  C0 := D.C0.trans_le hC
  r0 := D.r0.trans_le hρ
  r1 := r1
  dec f mf hf n z := by
    have V0 : 0 ≤ V z := (abs_nonneg _).trans (hf z)
    have r0 := D.r0.le
    have c0 := D.C0.le
    refine (D.dec f mf hf n z).trans (mul_le_mul_of_nonneg_right ?_ V0)
    exact mul_le_mul hC (pow_le_pow_left₀ r0 hρ n) (by positivity) (c0.trans hC)

end mono

/-- **Geometric ergodicity at every trajectory length**, for every regular target in dimension `D ≥ 2` and every composition with nonnegative arcs. The constants do not depend on the number of
steps, on the admissible noise level and on the factor `a ∈ [1/2, 2]` of the scores. -/
theorem erg_word (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {l : List Sub} (hl : Pos l) (hd : dsum l = 1) (hk : ksum l = 1) {S sb Ls Gs lam : ℝ} (S0 : 0 < S) (sb0 : 0 ≤ sb)
    (Ls0 : 0 ≤ Ls) (Gs0 : 0 ≤ Gs) (l0 : 0 < lam) :
    ∃ q K₁ C ρ M' : ℝ, ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ sg : E → ℝ, Lev2 sg sb Ls Gs → ∀ a : ℝ, 1 / 2 ≤ a → a ≤ 2 →
      Drift (ker ((unif E).prod (noise E K)) (nF (scr L) sg a l S K)) (wt lam) q K₁ ∧
        ∃ μ, Erg (ker ((unif E).prod (noise E K)) (nF (scr L) sg a l S K)) (wt lam) C ρ M' μ := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have loc : ∀ a₁ ∈ Icc (1 / 2 : ℝ) 2, ∃ q K₁ C ρ M' a₀ : ℝ, ∃ K₀ : ℕ, 0 < a₀ ∧ (∀ K ≥ K₀, ∀ sg : E → ℝ, Lev2 sg sb Ls Gs → ∀ a : ℝ, |a / a₁ - 1| ≤ a₀ →
      Drift (ker ((unif E).prod (noise E K)) (nF (scr L) sg a l S K)) (wt lam) q K₁ ∧
        ∃ μ, Erg (ker ((unif E).prod (noise E K)) (nF (scr L) sg a l S K)) (wt lam) C ρ M' μ) := fun a₁ ha₁ => by
    have p1 : 0 < a₁ := by linarith [ha₁.1]
    obtain ⟨C₀, h₁⟩ := tame_scale h p1
    obtain ⟨q, K₁, C, ρ, M', a₀, K₀, a00, H⟩ := erg_near h₁ hD hl hd hk (sb := a₁ * sb) (Ls := a₁ * Ls) (Gs := a₁ * Gs) S0 (by positivity) (by positivity) (by positivity) l0
    refine ⟨q, K₁, C, ρ, M', a₀, K₀, a00, fun K hK sg hsg a ha => ?_⟩
    have e : nF (scr L) sg a l S K = nF (scr fun x => a₁ * L x + C₀) (fun x => a₁ * sg x) (a / a₁) l S K := by
      unfold nF; rw [gn_scale h sg a C₀ p1.ne']
    rw [e]
    exact H K hK _ (lev2_mul hsg (by rw [abs_of_pos p1])) _ ha
  choose! q K₁ C ρ M' a₀ K₀ a00 H using loc
  obtain ⟨t, tB, ht⟩ := (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 2)).elim_nhds_subcover (fun a₁ => {a : ℝ | |a / a₁ - 1| < a₀ a₁}) fun a₁ ha₁ => by
    have p1 : a₁ ≠ 0 := by have := ha₁.1; intro h0; rw [h0] at this; norm_num at this
    refine (isOpen_lt (by fun_prop) continuous_const).mem_nhds ?_
    change |a₁ / a₁ - 1| < a₀ a₁
    rw [div_self p1, sub_self, abs_zero]; exact a00 a₁ ha₁
  have tn : t.Nonempty := by
    obtain ⟨i, hi, -⟩ := mem_iUnion₂.mp (ht (show (1 : ℝ) ∈ Icc (1 / 2 : ℝ) 2 by constructor <;> norm_num))
    exact ⟨i, hi⟩
  obtain ⟨i, it, hi⟩ := t.exists_mem_eq_sup' tn q
  obtain ⟨j, jt, hj⟩ := t.exists_mem_eq_sup' tn ρ
  have cst : Lev2 (fun _ : E => (0 : ℝ)) sb Ls Gs :=
    ⟨⟨measurable_const, fun _ => by simpa using sb0, fun _ _ => by simp only [sub_self, abs_zero]; positivity⟩,
      fun _ => 0, fun x => by simpa using hasGradientAt_const x (0 : ℝ), fun _ _ => by simp only [sub_self, norm_zero]; positivity⟩
  have own : ∀ a₁ ∈ Icc (1 / 2 : ℝ) 2, |a₁ / a₁ - 1| ≤ a₀ a₁ := fun a₁ ha₁ => by
    have p1 : a₁ ≠ 0 := by have := ha₁.1; intro h0; rw [h0] at this; norm_num at this
    rw [div_self p1, sub_self, abs_zero]; exact (a00 a₁ ha₁).le
  have qq : t.sup' tn q < 1 := by rw [hi]; exact (H i (tB i it) (K₀ i) le_rfl _ cst i (own i (tB i it))).1.lam1
  have rr : t.sup' tn ρ < 1 := by rw [hj]; exact (H j (tB j jt) (K₀ j) le_rfl _ cst j (own j (tB j jt))).2.choose_spec.r1
  refine ⟨t.sup' tn q, t.sup' tn K₁, t.sup' tn C, t.sup' tn ρ, t.sup' tn M', t.sup' tn K₀, fun K hK sg hsg a a1 a2 => ?_⟩
  obtain ⟨a₁, ha₁, ha⟩ := mem_iUnion₂.mp (ht ⟨a1, a2⟩)
  obtain ⟨d, μ, e⟩ := H a₁ (tB a₁ ha₁) K ((Finset.le_sup' K₀ ha₁).trans hK) sg hsg a (le_of_lt ha)
  exact ⟨drift_up d (Finset.le_sup' q ha₁) qq (Finset.le_sup' K₁ ha₁), μ, erg_up e (Finset.le_sup' C ha₁) (Finset.le_sup' ρ ha₁) rr (Finset.le_sup' M' ha₁)⟩

/-! ### A fixed number of steps -/

/-- A fixed number of steps per trajectory. -/
noncomputable def fixp (K k : ℕ) : ℝ := if k = K then 1 else 0

theorem law_fix {S : ℝ} (S0 : 0 < S) : Law S fixp (dirac S) where
  prob := inferInstance
  supp := (ae_dirac_iff measurableSet_Icc).mpr ⟨S0.le, le_rfl⟩
  wts K _ := ⟨fun k => by unfold fixp; split_ifs <;> norm_num, by
    unfold fixp; rw [Finset.sum_ite_eq' (Finset.range (K + 1)) K fun _ => (1 : ℝ), if_pos (Finset.mem_range.mpr (Nat.lt_succ_self K))]⟩
  conv G cG := by
    rw [integral_dirac' _ _ cG.stronglyMeasurable]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with K hK
    have K0 : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
    have e : ∀ k ∈ Finset.range (K + 1), fixp K k * G (k * (S / K)) = if k = K then G (k * (S / K)) else 0 := fun k _ => by unfold fixp; split_ifs <;> simp
    rw [Finset.sum_congr rfl e, Finset.sum_ite_eq' (Finset.range (K + 1)) K fun k => G (k * (S / K)), if_pos (Finset.mem_range.mpr (Nat.lt_succ_self K)), mul_div_cancel₀ _ K0]

theorem supp_fix (S : ℝ) : S ∈ (dirac S).support := (mem_support_iff_forall S).mpr fun U hU => by
  rw [dirac_apply_of_mem (mem_of_mem_nhds hU)]; exact one_pos

/-- **The chain with exact trajectories of the length `S`** is geometrically ergodic for every regular target and every `S > 0`, and the target is its stationary law. -/
theorem erg_flow_every (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {S lam : ℝ} (S0 : 0 < S) (l0 : 0 < lam) :
    ∃ q K₁ C ρ M' : ℝ, Drift (Pk L S) (wt lam) q K₁ ∧ Erg (Pk L S) (wt lam) C ρ M' (pos L) := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have e : Pv L (dirac S) = Pk L S := by
    ext1 x
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    rw [lint_Pv h _ hf, lintegral_dirac]
  have := erg_any_flow h hD S0 l0 (law_fix S0) (supp_fix S) S0
  rwa [e] at this

/-- **Uniform ergodicity at every trajectory length** for the whole class of regular targets in dimension `D ≥ 2`. The noise levels are bounded, and their gradients are bounded and Lipschitz with
common constants. -/
theorem uerg_every (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {S sb Ls Gs lam : ℝ} (S0 : 0 < S) (sb0 : 0 ≤ sb) (Ls0 : 0 ≤ Ls) (Gs0 : 0 ≤ Gs) (l0 : 0 < lam) :
    UErgN L S lam fun sg => Lev2 sg sb Ls Gs :=
  ⟨erg_flow_every h hD S0 l0, erg_word h hD pos_DKD DKD_sums.1 DKD_sums.2 S0 sb0 Ls0 Gs0 l0⟩

end RTS.ClasUErg
