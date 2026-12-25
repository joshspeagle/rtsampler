import RTS.Bias.RadialTargets.CleanBiasGaussian
import RTS.Bias.SmallArcs.SmallArcGap

/-!
# The refreshed flow contracts the mean-zero functions of `L²(π)` (paper: `thm:gauss-clean`(i), `thm:clean-general`)

* `contract`: a reversible kernel whose means decay geometrically in a weighted norm contracts `L²(π)` on the functions of mean zero, with the
  same rate and with the constant one. The norms of `Pⁿ f` are log-convex, so no spectral theorem is needed.
* `reversible_Pk`: the chain with exact trajectories is reversible with respect to the target.
* `flow_contract`: for a target of the class `Tame` whose chain is geometrically ergodic, `‖P_S f‖ ≤ ρ ‖f‖` for every `f ∈ L²(π)` of mean zero.
* `radial_contract`, `gauss_contract`: radial targets and the Gaussian, `D ≥ 3`, every `S > 0`.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal

namespace RTS.GapL2

open Sampler FlowMap FlowSteps ShadowThm ShadowDensity BiasHarris BiasAbstract BiasKernel BiasMain BiasTame BiasSource BiasErgodic BiasPot ReversibleChain
  CleanSeriesGap StepBias

section abstract_kernel

variable {X : Type*} [MeasurableSpace X] {P : Kernel X X} [IsMarkovKernel P] {pr : Measure X} [IsProbabilityMeasure pr]

theorem bdd_int {μ : Measure X} [IsProbabilityMeasure μ] {f : X → ℝ} (mf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    Integrable f μ ∧ |∫ y, f y ∂μ| ≤ B := by
  refine ⟨Integrable.of_bound mf.aestronglyMeasurable B (.of_forall fun x => (hB x : ‖f x‖ ≤ B)), ?_⟩
  have := norm_integral_le_of_norm_le (μ := μ) (f := f) (g := fun _ => B) (integrable_const B) (.of_forall fun x => hB x)
  rwa [integral_const, probReal_univ, one_smul] at this

/-- The iterates of the operator average over the state after `n` steps. -/
theorem op_pow (h : P.Invariant pr) {f : X → ℝ} (mf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) {g : Lp ℝ 2 pr} (hg : g =ᵐ[pr] f) (n : ℕ) :
    ((op h) ^ n) g =ᵐ[pr] fun x => ∫ y, f y ∂(P ^ n) x := by
  induction n with
  | zero =>
    filter_upwards [hg] with x hx
    change g x = _
    have e : (P ^ 0) x = Measure.dirac x := Kernel.id_apply x
    rw [hx, e, integral_dirac' _ _ mf.stronglyMeasurable]
  | succ n ih =>
    have e : ((op h) ^ (n + 1)) g = op h (((op h) ^ n) g) := by rw [pow_succ']; rfl
    rw [e]
    have a1 := op_apply h (((op h) ^ n) g)
    have a2 : ∀ᵐ x ∂pr, ∀ᵐ y ∂P x, (((op h) ^ n) g) y = ∫ z, f z ∂(P ^ n) y := by
      have : ∀ᵐ y ∂(pr.bind P), (((op h) ^ n) g) y = ∫ z, f z ∂(P ^ n) y := by rw [h]; exact ih
      exact Measure.ae_ae_of_ae_bind P.measurable.aemeasurable this
    filter_upwards [a1, a2] with x h1 h2
    rw [h1, integral_congr_ae h2, BiasHarris.pow_apply]
    exact (comp_int (k := P ^ n) (μ := P x) (by rw [← BiasHarris.pow_apply]; exact (bdd_int mf hB).1)).2.symm

/-- The mean of a function on `L²`. -/
theorem mean_op (h : P.Invariant pr) (g : Lp ℝ 2 pr) : ∫ x, op h g x ∂pr = ∫ x, g x ∂pr := by
  have ig : Integrable g pr := (Lp.memLp g).integrable (by norm_num)
  have ig' : Integrable g (P ∘ₘ pr) := by
    have e : P ∘ₘ pr = pr := h
    rw [e]; exact ig
  rw [integral_congr_ae (op_apply h g), ← (comp_int ig').2]
  have e : P ∘ₘ pr = pr := h
  rw [e]

variable (pr) in
/-- The classes of bounded functions of mean zero. -/
noncomputable def Bz : Submodule ℝ (Lp ℝ 2 pr) where
  carrier := {g | ∃ f : X → ℝ, Measurable f ∧ (∃ B, ∀ x, |f x| ≤ B) ∧ ∫ x, f x ∂pr = 0 ∧ g =ᵐ[pr] f}
  zero_mem' := ⟨fun _ => 0, measurable_const, ⟨0, by simp⟩, by simp, Lp.coeFn_zero _ _ _⟩
  add_mem' := by
    rintro g g' ⟨f, m, ⟨B, hB⟩, h0, e⟩ ⟨f', m', ⟨B', hB'⟩, h0', e'⟩
    refine ⟨fun x => f x + f' x, m.add m', ⟨B + B', fun x => (abs_add_le _ _).trans (add_le_add (hB x) (hB' x))⟩, ?_, ?_⟩
    · rw [integral_add (bdd_int m hB).1 (bdd_int m' hB').1, h0, h0', add_zero]
    · filter_upwards [Lp.coeFn_add g g', e, e'] with x a b c
      rw [a, Pi.add_apply, b, c]
  smul_mem' := by
    rintro k g ⟨f, m, ⟨B, hB⟩, h0, e⟩
    refine ⟨fun x => k * f x, m.const_mul k, ⟨|k| * B, fun x => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hB x) (abs_nonneg k)⟩, ?_, ?_⟩
    · rw [integral_const_mul, h0, mul_zero]
    · filter_upwards [Lp.coeFn_smul k g, e] with x a b
      rw [a, Pi.smul_apply, b, smul_eq_mul]

/-- The mean is at most the norm. -/
theorem mean_le (g : Lp ℝ 2 pr) : |∫ x, g x ∂pr| ≤ ‖g‖ := by
  have h1 := norm_integral_le_lintegral_norm (μ := pr) (g : X → ℝ)
  have ig : MemLp g 2 pr := Lp.memLp g
  have h2 : (∫ x, g x ∂pr) ^ 2 ≤ ∫ x, g x ^ 2 ∂pr := by
    have v := variance_nonneg (g : X → ℝ) pr
    rw [variance_eq_sub ig] at v
    simp only [Pi.pow_apply] at v
    linarith
  rw [norm_sq] at h2
  exact abs_le_of_sq_le_sq h2 (norm_nonneg _)

/-- The bounded functions of mean zero are dense among the functions of mean zero. -/
theorem dense_Bz (g : Lp ℝ 2 pr) (g0 : ∫ x, g x ∂pr = 0) : g ∈ (Bz pr).topologicalClosure := by
  change g ∈ closure (Bz pr : Set (Lp ℝ 2 pr))
  refine Metric.mem_closure_iff.mpr fun ε ε0 => ?_
  obtain ⟨s, hs, ms⟩ := (Lp.memLp g).exists_simpleFunc_eLpNorm_sub_lt (by norm_num) (ε := ENNReal.ofReal (ε / 2)) (by simpa using ε0)
  obtain ⟨B, hB⟩ : ∃ B, ∀ x, |s x| ≤ B := by
    obtain ⟨B, hB⟩ := s.exists_forall_norm_le
    exact ⟨B, hB⟩
  let c := ∫ x, s x ∂pr
  have m2 : MemLp (fun x => s x - c) 2 pr := ms.sub (memLp_const c)
  have d1 : ‖g - ms.toLp s‖ < ε / 2 := by
    have : ‖g - ms.toLp s‖ = (eLpNorm (fun x => g x - s x) 2 pr).toReal := by
      rw [Lp.norm_def]
      congr 1
      refine eLpNorm_congr_ae ?_
      filter_upwards [Lp.coeFn_sub g (ms.toLp s), ms.coeFn_toLp] with x a b
      rw [a, Pi.sub_apply, b]
    rw [this]
    exact (ENNReal.toReal_lt_of_lt_ofReal hs)
  have d2 : |c| ≤ ‖g - ms.toLp s‖ := by
    have e : ∫ x, (g - ms.toLp s) x ∂pr = -c := by
      have : ∫ x, (g - ms.toLp s) x ∂pr = ∫ x, (g x - s x) ∂pr := by
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub g (ms.toLp s), ms.coeFn_toLp] with x a b
        rw [a, Pi.sub_apply, b]
      rw [this, integral_sub ((Lp.memLp g).integrable (by norm_num)) (ms.integrable (by norm_num)), g0, zero_sub]
    have := mean_le (pr := pr) (g - ms.toLp s)
    rwa [e, abs_neg] at this
  refine ⟨m2.toLp _, ⟨fun x => s x - c, s.measurable.sub_const c, ⟨B + |c|, fun x => (abs_sub _ _).trans (add_le_add (hB x) le_rfl)⟩, ?_,
    m2.coeFn_toLp⟩, ?_⟩
  · rw [integral_sub (ms.integrable (by norm_num)) (integrable_const _)]; simp [c]
  · have e : g - m2.toLp _ = (g - ms.toLp s) + (memLp_const c : MemLp (fun _ : X => c) 2 pr).toLp _ := by
      have : m2.toLp (fun x => s x - c) = ms.toLp s - (memLp_const c : MemLp (fun _ : X => c) 2 pr).toLp _ := (ms.toLp_sub (memLp_const c)).symm ▸ rfl
      rw [this]; abel
    rw [dist_eq_norm, e]
    have n3 : ‖(memLp_const c : MemLp (fun _ : X => c) 2 pr).toLp _‖ = |c| := by
      rw [Lp.norm_toLp, eLpNorm_const _ (by norm_num) (IsProbabilityMeasure.ne_zero pr)]; simp
    calc _ ≤ ‖g - ms.toLp s‖ + ‖(memLp_const c : MemLp (fun _ : X => c) 2 pr).toLp _‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := by rw [n3]; linarith
      _ = ε := by ring

variable {V : X → ℝ} {C ρ M : ℝ}

/-- **Contraction in `L²(π)`.** If `P` is reversible with respect to `π` and its means decay like `ρⁿ` for functions bounded by a weight
`V ∈ L²(π)`, then `‖P f‖ ≤ ρ ‖f‖` for every `f ∈ L²(π)` of mean zero. -/
theorem contract (Er : Erg P V C ρ M pr) (V1 : ∀ z, 1 ≤ V z) (mV : Measurable V) (hV : MemLp V 2 pr) (h : P.Invariant pr) (hr : P.IsReversible pr)
    (g : Lp ℝ 2 pr) (g0 : ∫ x, g x ∂pr = 0) : ‖op h g‖ ≤ ρ * ‖g‖ := by
  refine (closure_step (P := op h) (op_symm h hr) Er.r0.le (N := Bz pr) ?_ ?_ (dense_Bz g g0)).1
  · rintro g ⟨f, mf, ⟨B, hB⟩, f0, e⟩
    refine ⟨fun x => ∫ y, f y ∂P x, (mf.stronglyMeasurable.integral_kernel (κ := P)).measurable, ⟨B, fun x => (bdd_int mf hB).2⟩, ?_, ?_⟩
    · have := op_pow h mf hB e 1
      simp only [pow_one] at this
      rw [← integral_congr_ae this, mean_op, integral_congr_ae e, f0]
    · have := op_pow h mf hB e 1
      simpa only [pow_one] using this
  · rintro g ⟨f, mf, ⟨B, hB⟩, f0, e⟩
    refine ⟨(|B| + 1) * C * ‖hV.toLp V‖, fun n => ?_⟩
    have B0 : 0 < |B| + 1 := by positivity
    have d : ∀ x, |∫ y, f y ∂(P ^ n) x| ≤ (|B| + 1) * (C * ρ ^ n * V x) := fun x => by
      have := BiasLimit.dec_mul Er mf B0 (fun z => (hB z).trans (by nlinarith [le_abs_self B, V1 z, abs_nonneg B])) n x
      rwa [f0, sub_zero] at this
    have c0 : 0 ≤ (|B| + 1) * C * ρ ^ n := by have := Er.C0; have := Er.r0; positivity
    have := Lp.norm_le_mul_norm_of_ae_le_mul (f := ((op h) ^ n) g) (g := hV.toLp V) (c := (|B| + 1) * C * ρ ^ n) (by
      filter_upwards [op_pow h mf hB e n, hV.coeFn_toLp] with x a b
      rw [a, b, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans (V1 x))]
      refine (d x).trans (le_of_eq (by ring)))
    refine this.trans (le_of_eq (by ring))

end abstract_kernel

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
variable {L : E → ℝ} {m b M Γ γ : ℝ}

/-- The target is stationary. -/
theorem inv_Pk (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S : ℝ) : (Pk L S).Invariant (pos L) := stat_flow h hD S

/-- **The chain with exact trajectories is reversible** with respect to the target. -/
theorem reversible_Pk (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S : ℝ) : (Pk L S).IsReversible (pos L) := by
  haveI := h.prob
  haveI := markov_Pk h S
  have R := rev_flow h.score hD S
  have key : ∀ A B : Set E, MeasurableSet A → MeasurableSet B → ∫⁻ x in A, Pk L S x B ∂pos L =
      ∫⁻ p, (A ×ˢ B).indicator 1 (p.1, fend (fld (scr L)) S p) ∂((pos L).prod (unif E)) := fun A B hA hB => by
    have m1 : Measurable fun p : E × Dir E => (A ×ˢ B).indicator (1 : E × E → ℝ≥0∞) (p.1, fend (fld (scr L)) S p) :=
      (measurable_one.indicator (hA.prod hB)).comp (measurable_fst.prodMk (meas_fend h S))
    rw [lintegral_prod _ m1.aemeasurable, ← lintegral_indicator hA]
    refine lintegral_congr fun x => ?_
    have e1 : Pk L S x B = ∫⁻ u, B.indicator 1 (fend (fld (scr L)) S (x, u)) ∂unif E := by
      rw [← lintegral_indicator_one hB, Pk, lintegral_ker (meas_fend h S) (measurable_one.indicator hB)]
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx, e1]
      refine lintegral_congr fun u => ?_
      by_cases hy : fend (fld (scr L)) S (x, u) ∈ B <;> simp [hx, hy, indicator]
    · rw [indicator_of_notMem hx]
      symm
      refine (lintegral_congr fun u => ?_).trans lintegral_zero
      simp [hx, indicator]
  intro A B hA hB
  rw [key A B hA hB, key B A hB hA]
  have s := R.sym (fun p => (A ×ˢ B).indicator 1 p) (measurable_one.indicator (hA.prod hB))
  simp only [neg_zero, exp_zero, ENNReal.ofReal_one, mul_one] at s
  refine Eq.trans s (lintegral_congr fun p => ?_)
  change (A ×ˢ B).indicator (1 : E × E → ℝ≥0∞) (fend (fld (scr L)) S p, p.1) = (B ×ˢ A).indicator (1 : E × E → ℝ≥0∞) (p.1, fend (fld (scr L)) S p)
  by_cases h1 : p.1 ∈ B <;> by_cases h2 : fend (fld (scr L)) S p ∈ A <;> simp [h1, h2, indicator]

theorem memLp_wt (h : Tame L m b M Γ γ) (lam : ℝ) : MemLp (wt lam) 2 (pos L) := by
  haveI := h.prob
  rw [memLp_two_iff_integrable_sq (meas_wt lam).aestronglyMeasurable]
  refine (h.expint (2 * lam)).congr (.of_forall fun x => ?_)
  simp only [wt]
  rw [← exp_nat_mul]; congr 1; push_cast; ring

/-- **The refreshed flow contracts the mean-zero functions of `L²(π)`**, for every target of the class whose chain is geometrically ergodic. -/
theorem flow_contract (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {S lam C ρ M' : ℝ} (l0 : 0 ≤ lam)
    (Er : Erg (Pk L S) (wt lam) C ρ M' (pos L)) {f : E → ℝ} (hf : MemLp f 2 (pos L)) (f0 : ∫ x, f x ∂pos L = 0) :
    ∫ x, (∫ u, f (fl L S (x, u)).1 ∂unif E) ^ 2 ∂pos L ≤ ρ ^ 2 * ∫ x, f x ^ 2 ∂pos L := by
  haveI := h.prob
  haveI := markov_Pk h S
  have g0 : ∫ x, hf.toLp f x ∂pos L = 0 := by rw [integral_congr_ae hf.coeFn_toLp, f0]
  have c := contract Er (one_le_wt l0) (meas_wt lam) (memLp_wt h lam) (inv_Pk h hD S) (reversible_Pk h hD S) (hf.toLp f) g0
  have c2 := pow_le_pow_left₀ (norm_nonneg _) c 2
  rw [mul_pow, ← norm_sq, ← norm_sq] at c2
  have e1 : ∫ x, hf.toLp f x ^ 2 ∂pos L = ∫ x, f x ^ 2 ∂pos L := integral_congr_ae (by filter_upwards [hf.coeFn_toLp] with x hx; rw [hx])
  have e2 : ∫ x, op (inv_Pk h hD S) (hf.toLp f) x ^ 2 ∂pos L = ∫ x, (∫ u, f (fl L S (x, u)).1 ∂unif E) ^ 2 ∂pos L := by
    refine integral_congr_ae ?_
    -- replace the class by a measurable representative
    obtain ⟨f', mf', ff'⟩ := hf.aestronglyMeasurable.aemeasurable
    have a2 : ∀ᵐ x ∂pos L, ∀ᵐ y ∂Pk L S x, hf.toLp f y = f' y := by
      have : ∀ᵐ y ∂((pos L).bind (Pk L S)), hf.toLp f y = f' y := by
        rw [inv_Pk h hD S]; filter_upwards [hf.coeFn_toLp, ff'] with y h1 h2; rw [h1, h2]
      exact Measure.ae_ae_of_ae_bind (Pk L S).measurable.aemeasurable this
    have a3 : ∀ᵐ x ∂pos L, ∀ᵐ y ∂Pk L S x, f y = f' y := by
      have : ∀ᵐ y ∂((pos L).bind (Pk L S)), f y = f' y := by rw [inv_Pk h hD S]; exact ff'
      exact Measure.ae_ae_of_ae_bind (Pk L S).measurable.aemeasurable this
    filter_upwards [op_apply (inv_Pk h hD S) (hf.toLp f), a2, a3] with x h1 h2 h3
    rw [h1, integral_congr_ae h2, int_Pk h S mf' x]
    congr 1
    have mx : Measurable fun u : Dir E => (fl L S (x, u)).1 := (meas_fend h S).comp measurable_prodMk_left
    have e3 : (Pk L S x) = (unif E).map fun u => (fl L S (x, u)).1 := by rw [Pk, ker_apply (meas_fend h S)]; rfl
    rw [e3] at h3
    refine integral_congr_ae ?_
    filter_upwards [ae_of_ae_map mx.aemeasurable h3] with u hu using hu.symm
  rwa [e1, e2] at c2

/-- Radial targets, every length. -/
theorem radial_contract (hrot : ∀ (g : E ≃ₗᵢ[ℝ] E) x, L (g x) = L x) (h : Tame L m b M Γ γ) (hD : 3 ≤ Module.finrank ℝ E) {S : ℝ} (S0 : 0 < S) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ f : E → ℝ, MemLp f 2 (pos L) → ∫ x, f x ∂pos L = 0 →
      ∫ x, (∫ u, f (fl L S (x, u)).1 ∂unif E) ^ 2 ∂pos L ≤ ρ ^ 2 * ∫ x, f x ^ 2 ∂pos L := by
  obtain ⟨q, K₁, C, ρ, M', -, Er⟩ := erg_flow hrot h hD S0 one_pos
  exact ⟨ρ, Er.r0, Er.r1, fun f hf f0 => flow_contract h (by omega) zero_le_one Er hf f0⟩

/-- **`thm:gauss-clean`(i), the claim in `L²(π)`.** On the Gaussian with `D ≥ 3` and for every `S > 0` there is `ρ < 1` with
`‖P_S f‖ ≤ ρ ‖f‖` for every `f ∈ L²(π)` of mean zero, radial or not. -/
theorem gauss_contract (hD : 3 ≤ Module.finrank ℝ E) {S : ℝ} (S0 : 0 < S) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ f : E → ℝ, MemLp f 2 (stdGaussian E) → ∫ x, f x ∂stdGaussian E = 0 →
      ∫ x, (∫ u, f (fl GaussianStart.L0 S (x, u)).1 ∂unif E) ^ 2 ∂stdGaussian E ≤ ρ ^ 2 * ∫ x, f x ^ 2 ∂stdGaussian E := by
  have := radial_contract BiasGauss.rot_L0 (BiasGauss.tame_L0 (E := E)) hD S0
  rwa [BiasGauss.pos_L0] at this

end RTS.GapL2
