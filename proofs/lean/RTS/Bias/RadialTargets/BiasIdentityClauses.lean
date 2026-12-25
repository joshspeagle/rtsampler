import RTS.Bias.RadialTargets.CleanBiasGaussian

/-!
# Three clauses of the section on the Gaussian as named theorems (paper: `lem:gc-identity`, `prop:gc-source`(i), `lem:gc-reduction`(iv))

* `identity`: the exact identity for the bias, for every kernel with an energy error `W` and geometric decay. `chain_identity` is the form of the paper
  for the chain with noise, and `gauss_identity` applies it to the chain without noise on the Gaussian. No drift condition is needed: a transition moves
  the position by at most its arc length, so the weight stays integrable (`grow_int`), and `poisson` is the equation for the sum of the decaying means.
* `src_quad`: the source of the Poisson equation is at most `C (1 + |x|)²`.
* `equi_Pk`: for a radial target the kernel of the chain with exact trajectories commutes with orthogonal maps.
* `flow_lip`: the end point of the flow is Lipschitz in the start on bounded sets, for every regular target.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal

namespace RTS.RevBClean

open Sampler Existence FlowMap FlowSteps ShadowThm ShadowDensity BiasHarris BiasAbstract BiasKernel BiasLimit BiasMain BiasTame BiasSource BiasErgodic
  BiasPot BiasClean BiasRun BiasDrift BiasPath BiasEqui BiasRadial BiasGauss GaussianStart

section growth
variable {X : Type*} [MeasurableSpace X] {T : Kernel X X} [IsMarkovKernel T] {V : X → ℝ} {C ρ M : ℝ} {μ : Measure X}

/-- If one transition increases the mean of `V` by at most a factor, then `V` stays integrable after every number of transitions. -/
theorem grow_int (mV : Measurable V) (V1 : ∀ z, 1 ≤ V z) {c : ℝ} (c0 : 0 ≤ c)
    (hc : ∀ z, ∫⁻ y, ENNReal.ofReal (V y) ∂T z ≤ ENNReal.ofReal (c * V z)) (n : ℕ) (z : X) : Integrable V ((T ^ n) z) := by
  have V0 : ∀ z, 0 ≤ V z := fun z => zero_le_one.trans (V1 z)
  have p : ∀ n : ℕ, ∫⁻ y, ENNReal.ofReal (V y) ∂(T ^ n) z ≤ ENNReal.ofReal (c ^ n * V z) := by
    intro n
    induction n with
    | zero =>
      have : (T ^ 0) z = Measure.dirac z := Kernel.id_apply z
      rw [this, lintegral_dirac' _ mV.ennreal_ofReal, pow_zero, one_mul]
    | succ n ih =>
      rw [BiasHarris.pow_apply', Measure.lintegral_bind T.aemeasurable mV.ennreal_ofReal.aemeasurable]
      calc _ ≤ ∫⁻ y, ENNReal.ofReal c * ENNReal.ofReal (V y) ∂(T ^ n) z := lintegral_mono fun y => (hc y).trans_eq (ENNReal.ofReal_mul c0)
        _ = ENNReal.ofReal c * ∫⁻ y, ENNReal.ofReal (V y) ∂(T ^ n) z := lintegral_const_mul _ mV.ennreal_ofReal
        _ ≤ ENNReal.ofReal c * ENNReal.ofReal (c ^ n * V z) := by gcongr
        _ = _ := by rw [← ENNReal.ofReal_mul c0]; congr 1; ring
  exact ⟨mV.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (.of_forall V0)).mpr ((p n).trans_lt ENNReal.ofReal_lt_top)⟩

/-- The Poisson equation of the kernel, from the decay and the integrability of the weight. -/
theorem poisson (E : Erg T V C ρ M μ) (iT : ∀ n z, Integrable V ((T ^ n) z)) {f : X → ℝ} (mf : Measurable f) (hf : ∀ z, |f z| ≤ V z) (z : X) :
    pot T μ f z - ∫ y, pot T μ f y ∂T z = f z - ∫ y, f y ∂μ := by
  have T1 : T ^ 1 = T := pow_one T
  have iV : Integrable V (T z) := by have := iT 1 z; rwa [T1] at this
  let F : ℕ → X → ℝ := fun n x => ∫ y, f y ∂(T ^ n) x - ∫ y, f y ∂μ
  have mF : ∀ n, Measurable (F n) := fun n => ((mf.stronglyMeasurable.integral_kernel).measurable).sub_const _
  have iF : ∀ n, Integrable (F n) (T z) := fun n =>
    (iV.const_mul (C * ρ ^ n)).mono' (mF n).aestronglyMeasurable (.of_forall fun x => E.dec f mf hf n x)
  have sF : Summable fun n => ∫ x, ‖F n x‖ ∂T z := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun x => norm_nonneg _) (fun n => ?_)
      ((((summable_geometric_of_lt_one E.r0.le E.r1).mul_left C).mul_right (∫ x, V x ∂T z)))
    rw [← integral_const_mul]
    exact integral_mono (iF n).norm (iV.const_mul _) fun x => E.dec f mf hf n x
  have e1 : ∫ y, pot T μ f y ∂T z = ∑' n, ∫ x, F n x ∂T z := (integral_tsum_of_summable_integral_norm iF sF).symm
  have e2 : ∀ n, ∫ x, F n x ∂T z = F (n + 1) z := fun n => by
    have i : Integrable f ((T ^ n : Kernel X X) ∘ₘ T z) := by
      rw [← BiasHarris.pow_apply]; exact (iT _ z).mono' mf.aestronglyMeasurable (.of_forall hf)
    obtain ⟨i1, i2⟩ := StepBias.comp_int (k := T ^ n) (μ := T z) i
    simp only [F]
    rw [integral_sub i1 (integrable_const _), ← i2, ← BiasHarris.pow_apply]; simp
  rw [e1]
  simp only [e2]
  have h0 := (E.summ mf hf z).tsum_eq_zero_add
  have e0 : ∫ y, f y ∂(T ^ 0) z = f z := by
    have : (T ^ 0) z = Measure.dirac z := Kernel.id_apply z
    rw [this, integral_dirac' _ _ mf.stronglyMeasurable]
  change ∑' n, F n z - ∑' n, F (n + 1) z = _
  change ∑' n, F n z = F 0 z + ∑' n, F (n + 1) z at h0
  rw [h0]
  simp only [F, e0]; ring

end growth

section abs
variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ] {pr : Measure X} [IsProbabilityMeasure pr] {ν : Measure Θ} [IsProbabilityMeasure ν]
  {F : X × Θ → X} {W : X × Θ → ℝ} {V : X → ℝ} {C ρ M : ℝ} {μ : Measure X}

/-- **The exact identity for the bias.** `dn` is the density of `π T`, `adj` the adjoint of `T` in `L²(π)`, and `pot` the sum of the decaying means of `f`. -/
theorem identity (R : Rev pr ν F W) (Er : Erg (ker ν F) V C ρ M μ) (mV : Measurable V) (V1 : ∀ z, 1 ≤ V z)
    (iT : ∀ n z, Integrable V ((ker ν F ^ n) z)) (iV2 : Integrable (fun z => V z * V z) pr)
    (iVV : Integrable (fun p => V p.1 * V (F p)) (pr.prod ν)) {a g f : X → ℝ} {A B : ℝ} (ma : Measurable a) (ha : ∀ z, |a z| ≤ A * V z)
    (mg : Measurable g) (hg : ∀ z, |g z| ≤ B * V z) (a0 : ∫ z, a z ∂pr = 0) (mf : Measurable f) (hf : ∀ z, |f z| ≤ V z) (κ : ℝ) :
    ∫ y, f y ∂μ - ∫ y, f y ∂pr - κ * ∫ z, a z * f z ∂pr =
      ∫ z, (dn ν W z - 1 - κ * g z) * pot (ker ν F) μ f z ∂pr + κ * ∫ z, (adj ν F W a z - (a z - g z)) * pot (ker ν F) μ f z ∂pr := by
  haveI := markov_ker (ν := ν) R.mF
  obtain ⟨G, hG⟩ : ∃ G, G = pot (ker ν F) μ f := ⟨_, rfl⟩
  have mG : Measurable G := hG ▸ Er.pot_meas mf hf
  have bG : ∀ z, |G z| ≤ C / (1 - ρ) * V z := hG ▸ Er.pot_le mf hf
  have pG : ∀ z, G z - ∫ y, G y ∂ker ν F z = f z - ∫ y, f y ∂μ := hG ▸ poisson Er iT mf hf
  rw [← hG]
  have V0 : ∀ z, 0 ≤ V z := fun z => zero_le_one.trans (V1 z)
  have hf1 : ∀ z, |f z| ≤ 1 * V z := fun z => by rw [one_mul]; exact hf z
  have mul : ∀ {p q : X → ℝ} {A B : ℝ}, Measurable p → Measurable q → (∀ z, |p z| ≤ A * V z) → (∀ z, |q z| ≤ B * V z) → Integrable (fun z => p z * q z) pr :=
    fun {p q A B} mp mq hp hq => (iV2.const_mul (A * B)).mono' (mp.mul mq).aestronglyMeasurable (.of_forall fun z => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      calc |p z| * |q z| ≤ (A * V z) * (B * V z) := mul_le_mul (hp z) (hq z) (abs_nonneg _) ((abs_nonneg _).trans (hp z))
        _ = _ := by ring)
  have iV : Integrable V pr := by
    refine iV2.mono' mV.aestronglyMeasurable (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (V0 z)]; exact le_mul_of_one_le_left (V0 z) (V1 z)
  have if' : Integrable f pr := iV.mono' mf.aestronglyMeasurable (.of_forall hf)
  have iG : Integrable G pr := (iV.const_mul _).mono' mG.aestronglyMeasurable (.of_forall bG)
  have ia : Integrable a pr := (iV.const_mul _).mono' ma.aestronglyMeasurable (.of_forall ha)
  have iaf := mul ma mf ha hf1
  have iaG := mul ma mG ha bG
  have igG := mul mg mG hg bG
  obtain ⟨⟨w1, w2⟩, a1, a2, a3⟩ := R.pairing mV V1 iVV ma ha mG bG
  have iTG : Integrable (fun z => ∫ y, G y ∂ker ν F z) pr := by
    have e : (fun z => ∫ y, G y ∂ker ν F z) = fun z => G z - f z + ∫ y, f y ∂μ := by funext z; linarith [pG z]
    rw [e]; exact (iG.sub if').add (integrable_const _)
  have h1 : ∫ z, G z ∂pr - ∫ z, dn ν W z * G z ∂pr = ∫ z, f z ∂pr - ∫ y, f y ∂μ := by
    rw [← w2, ← integral_sub iG iTG]
    simp only [pG]
    rw [integral_sub if' (integrable_const _)]; simp
  have h2 : ∫ z, a z * G z ∂pr - ∫ z, adj ν F W a z * G z ∂pr = ∫ z, a z * f z ∂pr := by
    rw [← a3, ← integral_sub iaG a1]
    have e : ∀ z, a z * G z - a z * ∫ y, G y ∂ker ν F z = a z * f z - a z * ∫ y, f y ∂μ := fun z => by
      rw [← mul_sub, pG z, mul_sub]
    simp only [e]
    rw [integral_sub iaf (ia.mul_const _), integral_mul_const, a0]; ring
  have e1 : ∫ z, (dn ν W z - 1 - κ * g z) * G z ∂pr = ∫ z, dn ν W z * G z ∂pr - ∫ z, G z ∂pr - κ * ∫ z, g z * G z ∂pr := by
    have pt : ∀ z, (dn ν W z - 1 - κ * g z) * G z = dn ν W z * G z - G z - κ * (g z * G z) := fun z => by ring
    have j : Integrable (fun z => dn ν W z * G z - G z) pr := w1.sub iG
    simp only [pt]
    rw [integral_sub j (igG.const_mul κ), integral_sub w1 iG, integral_const_mul]
  have e2 : ∫ z, (adj ν F W a z - (a z - g z)) * G z ∂pr = ∫ z, adj ν F W a z * G z ∂pr - ∫ z, a z * G z ∂pr + ∫ z, g z * G z ∂pr := by
    have pt : ∀ z, (adj ν F W a z - (a z - g z)) * G z = adj ν F W a z * G z - a z * G z + g z * G z := fun z => by ring
    have j : Integrable (fun z => adj ν F W a z * G z - a z * G z) pr := a2.sub iaG
    simp only [pt]
    rw [integral_add j igG, integral_sub a2 iaG]
  rw [e1, e2]
  linear_combination h1 + κ * h2

end abs

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {L : E → ℝ} {m b M Γ γ : ℝ}

/-- **`lem:gc-identity`** for the chain with the scores `α (s(x) + σ(x) ζ)`, a palindromic scheme and a regular target. `G` is the sum of the decaying
means of `f`. The function `q` is the source, and the density of `π T` is `dn`. -/
theorem chain_identity (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {l : List Sub} (hl : l.reverse = l) {sg : E → ℝ} (mg : Measurable sg) (α : ℝ)
    {S lam : ℝ} (S0 : 0 ≤ S) (l0 : 0 ≤ lam) (K : ℕ) {C ρ M' : ℝ} {μ : Measure E}
    (Er : Erg (ker ((unif E).prod (noise E K)) (nF (scr L) sg α l S K)) (wt lam) C ρ M' μ) {a q f : E → ℝ} {A B : ℝ} (ma : Measurable a)
    (ha : ∀ x, |a x| ≤ A * wt lam x) (mq : Measurable q) (hq : ∀ x, |q x| ≤ B * wt lam x) (ea : ∀ x, a x - ∫ y, a y ∂Pk L S x = q x)
    (a0 : ∫ x, a x ∂pos L = 0) (mf : Measurable f) (hf : ∀ x, |f x| ≤ wt lam x) :
    ∃ G : E → ℝ, (∀ x, HasSum (fun n => ∫ y, f y ∂(ker ((unif E).prod (noise E K)) (nF (scr L) sg α l S K) ^ n) x - ∫ y, f y ∂μ) (G x)) ∧
      (∀ x, |G x| ≤ C / (1 - ρ) * wt lam x) ∧ ∀ κ : ℝ, ∫ y, f y ∂μ - ∫ y, f y ∂pos L - κ * ∫ x, a x * f x ∂pos L =
        ∫ x, (dn ((unif E).prod (noise E K)) (nW L (scr L) sg α l S K) x - 1 - κ * q x) * G x ∂pos L +
          κ * ∫ x, (adj ((unif E).prod (noise E K)) (nF (scr L) sg α l S K) (nW L (scr L) sg α l S K) a x - ∫ y, a y ∂Pk L S x) * G x ∂pos L := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  haveI := h.prob
  have Fm := fam (E := E) (L := L) h.smooth.continuous.measurable (s := scr L) h.contScr.continuous.measurable (sg := fun _ => sg) (fun _ => mg) (fun _ => α) hl S0
  have R := Fm.rev K
  haveI := markov_ker (ν := (unif E).prod (noise E K)) R.mF
  have mV : Measurable (wt lam : E → ℝ) := meas_wt lam
  have iV2 : Integrable (fun x : E => wt lam x * wt lam x) (pos L) := by
    refine (h.expint (2 * lam)).congr (.of_forall fun x => ?_)
    simp only [wt]; rw [← exp_add]; congr 1; ring
  have iVV : Integrable (fun p : E × (Dir E × (Fin K → E)) => wt lam p.1 * wt lam (nF (scr L) sg α l S K p)) ((pos L).prod ((unif E).prod (noise E K))) := by
    have i := ((h.expint (2 * lam)).const_mul (exp (lam * (S * darc l)))).comp_fst ((unif E).prod (noise E K))
    refine i.mono' ((mV.comp measurable_fst).mul (mV.comp R.mF)).aestronglyMeasurable (.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (mul_pos (wt_pos _ _) (wt_pos _ _)).le]
    simp only [wt]
    rw [← exp_add, ← exp_add]
    refine exp_le_exp.mpr ?_
    have := mul_le_mul_of_nonneg_left (Fm.path K p) l0
    linarith
  have V1 : ∀ x : E, 1 ≤ wt lam x := fun x => by simp only [wt]; exact one_le_exp (mul_nonneg l0 (norm_nonneg x))
  have iT := grow_int (T := ker ((unif E).prod (noise E K)) (nF (scr L) sg α l S K)) mV V1 (exp_pos (lam * (S * darc l))).le fun x => by
    rw [lintegral_ker R.mF mV.ennreal_ofReal]
    refine (lintegral_mono (g := fun _ => ENNReal.ofReal (exp (lam * (S * darc l)) * wt lam x)) fun θ => ENNReal.ofReal_le_ofReal ?_).trans_eq (by simp)
    simp only [wt]
    rw [← exp_add]
    refine exp_le_exp.mpr ?_
    have := mul_le_mul_of_nonneg_left (Fm.path K (x, θ)) l0
    linarith
  refine ⟨pot (ker ((unif E).prod (noise E K)) (nF (scr L) sg α l S K)) μ f, fun x => (Er.summ mf hf x).hasSum, Er.pot_le mf hf, fun κ => ?_⟩
  rw [identity R Er mV V1 iT iV2 iVV ma ha mq hq a0 mf hf κ]
  have e : ∀ x, a x - q x = ∫ y, a y ∂Pk L S x := fun x => by linarith [ea x]
  simp only [e]

/-- **The identity on the Gaussian**: the chain without noise, `D ≥ 3`, every `S > 0` and every `κ`. All hypotheses of `chain_identity` hold. -/
theorem gauss_identity (hD : 3 ≤ Module.finrank ℝ E) {S lam : ℝ} (S0 : 0 < S) (l0 : 0 < lam) :
    ∃ K₀ : ℕ, ∃ μ : ℕ → Measure E, ∃ a : E → ℝ, ∃ Λ : ℝ, Continuous a ∧ (∀ x, a x - ∫ y, a y ∂Pk L0 S x = src L0 (DKD 1) S x) ∧
      ∫ x, a x ∂stdGaussian E = 0 ∧ ∀ K ≥ K₀, IsProbabilityMeasure (μ K) ∧ Tk (L0 : E → ℝ) (DKD 1) S K ∘ₘ μ K = μ K ∧
        ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) → ∃ G : E → ℝ, (∀ x, |G x| ≤ Λ * wt lam x) ∧
          (∀ x, G x - ∫ y, G y ∂Tk (L0 : E → ℝ) (DKD 1) S K x = f x - ∫ y, f y ∂μ K) ∧
          ∀ κ : ℝ, ∫ y, f y ∂μ K - ∫ y, f y ∂stdGaussian E - κ * ∫ x, a x * f x ∂stdGaussian E =
            ∫ x, (dn (unif E) (werr L0 (DKD 1) S K) x - 1 - κ * src L0 (DKD 1) S x) * G x ∂stdGaussian E +
              κ * ∫ x, (adj (unif E) (cF L0 (DKD 1) S K) (werr L0 (DKD 1) S K) a x - ∫ y, a y ∂Pk L0 S x) * G x ∂stdGaussian E := by
  have h := tame_L0 (E := E)
  have hD2 : 2 ≤ Module.finrank ℝ E := by omega
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨C, ρ, M', K₀, μ, a, Er, -, ca, ⟨A, ba⟩, ea, a0, -, -⟩ := gauss_clean (E := E) hD (Or.inl rfl) S0 l0
  have sch := scheme_DKD (E := E) tame_L0 hD2
  obtain ⟨r, K₁, C', ρ', M₁, K₂, H⟩ := erg_radial (E := E) rot_L0 tame_L0 hD sch.pos sch.pal sch.ds sch.ks S0 le_rfl le_rfl l0 (sb := 0) (Ls := 0)
  obtain ⟨B, B0, hB⟩ := src_growth h (DKD 1) S0.le l0
  refine ⟨max K₀ K₂, μ, a, C / (1 - ρ), ca, ea, a0, fun K hK => ?_⟩
  have E1 := (Er K ((le_max_left _ _).trans hK)).1
  have D1 : Drift (Tk (L0 : E → ℝ) (DKD 1) S K) (wt lam) r K₁ := by
    have := (H K ((le_max_right _ _).trans hK) (fun _ => 0) lev_zero (fun _ _ => rfl) 1 (by norm_num) (by norm_num)).1
    rwa [ker_clean tame_L0 (DKD 1) S K] at this
  haveI := markov_Tk (E := E) h (DKD 1) S K
  refine ⟨E1.prob, E1.stat, fun f mf hf => ⟨pot (Tk L0 (DKD 1) S K) (μ K) f, E1.pot_le mf hf, E1.poisson D1 mf hf, fun κ => ?_⟩⟩
  have R := rev_clean (E := E) h sch.pal S K
  rw [pos_L0] at R
  have hT : ∀ C : ℝ, Integrable (fun x : E => exp (C * ‖x‖)) (stdGaussian E) := fun C => by rw [← pos_L0]; exact h.expint C
  have mV : Measurable (wt lam : E → ℝ) := meas_wt lam
  have iV2 : Integrable (fun x : E => wt lam x * wt lam x) (stdGaussian E) := by
    refine (hT (2 * lam)).congr (.of_forall fun x => ?_)
    simp only [wt]; rw [← exp_add]; congr 1; ring
  have iVV : Integrable (fun p : E × Dir E => wt lam p.1 * wt lam (cF L0 (DKD 1) S K p)) ((stdGaussian E).prod (unif E)) := by
    have i := ((hT (2 * lam)).const_mul (exp (lam * (S * darc (DKD 1))))).comp_fst (unif E)
    refine i.mono' ((mV.comp measurable_fst).mul (mV.comp R.mF)).aestronglyMeasurable (.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (mul_pos (wt_pos _ _) (wt_pos _ _)).le]
    simp only [wt]
    rw [← exp_add, ← exp_add]
    refine exp_le_exp.mpr ?_
    have := mul_le_mul_of_nonneg_left (path_clean h (DKD 1) S0.le K p) l0.le
    linarith
  have e : ∀ x, a x - src L0 (DKD 1) S x = ∫ y, a y ∂Pk L0 S x := fun x => by linarith [ea x]
  have k := identity R E1 mV D1.one (fun n z => (D1.int n z).1) iV2 iVV ca.measurable ba (src_cont h (DKD 1) S).measurable hB a0 mf hf κ
  simp only [e] at k
  exact k

/-- **`prop:gc-source`(i)**: the source grows at most quadratically. -/
theorem src_quad (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (l : List Sub) {S : ℝ} (S0 : 0 ≤ S) : ∃ C, 0 ≤ C ∧ ∀ x, |src L l S x| ≤ C * (1 + ‖x‖) ^ 2 := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨A, A0, hA⟩ := phi_quad h l
  refine ⟨A * ((1 + S) ^ 2 + 1), by positivity, fun x => ?_⟩
  have nx := norm_nonneg x
  have b : ∀ u : Dir E, |ph L l (fl L S (x, u)) - ph L l (x, u)| ≤ A * ((1 + S) ^ 2 + 1) * (1 + ‖x‖) ^ 2 := fun u => by
    refine (abs_sub _ _).trans ?_
    have h1 := hA (fl L S (x, u))
    have h2 := hA (x, u)
    have h3 : (1 + ‖(fl L S (x, u)).1‖) ^ 2 ≤ ((1 + S) * (1 + ‖x‖)) ^ 2 := by
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      have := fl_norm h S0 (x, u)
      nlinarith [mul_nonneg S0 nx]
    calc |ph L l (fl L S (x, u))| + |ph L l (x, u)| ≤ A * ((1 + S) * (1 + ‖x‖)) ^ 2 + A * (1 + ‖x‖) ^ 2 :=
          add_le_add (h1.trans (mul_le_mul_of_nonneg_left h3 A0)) h2
      _ = _ := by ring
  have mm : Measurable fun u : Dir E => ph L l (fl L S (x, u)) - ph L l (x, u) :=
    ((((phi_cont h l).comp (cont_fl h S)).sub (phi_cont h l)).measurable).comp measurable_prodMk_left
  exact (int_dir mm b).2

/-- **`lem:gc-reduction`(iv)** for the chain with exact trajectories: it commutes with orthogonal maps if the target is radial. -/
theorem equi_Pk (hrot : ∀ (g : E ≃ₗᵢ[ℝ] E) x, L (g x) = L x) (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S : ℝ) : Equi (Pk L S) := fun g x => by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hs : Rot (scr L) := scr_rot (h.smooth.differentiable (by norm_num)) hrot
  have mr : Measurable (rotD g : Dir E → Dir E) := (g.continuous.comp continuous_subtype_val).measurable.subtype_mk
  have mf : ∀ x : E, Measurable fun u : Dir E => fend (fld (scr L)) S (x, u) := fun x => (meas_fend h S).comp measurable_prodMk_left
  rw [Pk, ker_apply (meas_fend h S), ker_apply (meas_fend h S), Measure.map_map g.continuous.measurable (mf x)]
  conv_rhs => rw [← LargeSquare.unif_rot g]
  rw [Measure.map_map (mf (g x)) mr]
  congr 1
  funext u
  have ray : IsRay (fld (scr L)) fun t => rotS g (flow (fld (scr L)) t (x, u)) := fun t => by
    obtain ⟨h1, h2⟩ := isRay_flow (F := fld (scr L)) (fld_lip h) (x, u) t
    have Lg : ∀ x : E, HasFDerivAt (g : E → E) (g.toContinuousLinearEquiv : E →L[ℝ] E) x := fun x => (g.toContinuousLinearEquiv : E →L[ℝ] E).hasFDerivAt
    refine ⟨(Lg _).comp_hasDerivAt t h1, ((Lg _).comp_hasDerivAt t h2).congr_deriv ?_⟩
    change g (tang (fld (scr L) (flow (fld (scr L)) t (x, u)).1) (flow (fld (scr L)) t (x, u)).2) =
      tang (fld (scr L) (g (flow (fld (scr L)) t (x, u)).1)) (g ((flow (fld (scr L)) t (x, u)).2 : E))
    have e3 : fld (scr L) (g (flow (fld (scr L)) t (x, u)).1) = g (fld (scr L) (flow (fld (scr L)) t (x, u)).1) := by
      unfold fld; rw [hs, map_smul]
    rw [e3, tang, tang, g.inner_map_map, map_sub, map_smul]
  have := ray.eq_flow (fld_lip h) S
  simp only [flow_zero (fld_lip h)] at this
  exact congrArg Prod.fst this

omit [MeasurableSpace E] [BorelSpace E] in
/-- **`lem:gc-tv`(i)** for the flow: on every ball the end point is Lipschitz in the start, for every regular target. -/
theorem flow_lip [MeasurableSpace E] [BorelSpace E] (h : Tame L m b M Γ γ) (R S : ℝ) : ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ (x x' : E) (u u' : Dir E), ‖x‖ ≤ R → ‖x'‖ ≤ R →
    ‖(fl L S (x, u)).1 - (fl L S (x', u')).1‖ ≤ Λ * (‖x - x'‖ + ‖(u : E) - u'‖) := by
  obtain ⟨N, hN⟩ := lipschitz_flow (fld_lip h) R |S|
  refine ⟨exp (N * |S|), one_le_exp (by positivity), fun x x' u u' hx hx' => ?_⟩
  have H := hN S le_rfl (x, u) (x', u') hx hx'
  have h1 : ‖(fl L S (x, u)).1 - (fl L S (x', u')).1‖ ≤ dist (flow (fld (scr L)) S (x, u)) (flow (fld (scr L)) S (x', u')) := by
    rw [← dist_eq_norm, Prod.dist_eq]; exact le_max_left _ _
  have h2 : dist ((x, u) : Phase E) (x', u') ≤ ‖x - x'‖ + ‖(u : E) - u'‖ := by
    rw [Prod.dist_eq, dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  exact h1.trans (H.trans (mul_le_mul_of_nonneg_left h2 (exp_pos _).le))

end RTS.RevBClean
