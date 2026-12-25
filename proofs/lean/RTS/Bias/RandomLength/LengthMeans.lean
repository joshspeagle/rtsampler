import RTS.Bias.RandomLength.RandomLengthErgodic
import RTS.Bias.NoisyChain.NoiseTempers

/-!
# Means over the length of a trajectory (paper: `prop:random-length`(ii))

The kernel `Pv L ν` of the chain with exact trajectories of a random length is the mean over the length `T` of the kernels of the lengths `T` (`int_Pv`). It maps continuous
functions to continuous functions (`feller_Pv`). The means `srv` and `nsv` over `T` of the sources of the length `T` are continuous, they are bounded by the weight, and they
have mean zero under the target. So the Poisson equation `a - Pv a = q` has exactly one solution of mean zero for these sources (`potv`, `Potv.unique`). For a constant noise
level the solution is the centred energy (`potv_L`).
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal

namespace RTS.VaryAvg

open Sampler FlowMap FlowSteps ShadowThm ShadowDensity BiasHarris BiasAbstract BiasKernel BiasLimit BiasMain BiasTame BiasSource BiasPath BiasRun BiasDrift BiasErgodic BiasGauss
  BiasPot BiasExp VaryMix VaryErg

universe u

/-! ### Means of continuous functions -/

section mean

variable {S : ℝ} {ν : Measure ℝ}

theorem avg_cont {X : Type*} [TopologicalSpace X] [FirstCountableTopology X] [LocallyCompactSpace X] [IsFiniteMeasure ν] (supp : ∀ᵐ T ∂ν, T ∈ Icc 0 S)
    {F : X × ℝ → ℝ} (cF : Continuous F) : Continuous fun x => ∫ T, F (x, T) ∂ν := by
  have := continuous_parametric_integral_of_continuous (μ := ν) (f := fun (x : X) (T : ℝ) => F (x, T)) cF (isCompact_Icc (a := (0 : ℝ)) (b := S))
  simpa only [Measure.restrict_eq_self_of_ae_mem supp] using this

theorem avg_int [IsFiniteMeasure ν] (supp : ∀ᵐ T ∂ν, T ∈ Icc 0 S) {F : ℝ → ℝ} (cF : Continuous F) : Integrable F ν := by
  obtain ⟨A, hA⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := S)).exists_bound_of_continuousOn cF.continuousOn
  exact (integrable_const A).mono' cF.aestronglyMeasurable (supp.mono fun T hT => hA T hT)

theorem avg_bd [IsProbabilityMeasure ν] (supp : ∀ᵐ T ∂ν, T ∈ Icc 0 S) {F : ℝ → ℝ} {A : ℝ} (hF : ∀ T, 0 ≤ T → T ≤ S → |F T| ≤ A) : |∫ T, F T ∂ν| ≤ A := by
  have b : ∀ᵐ T ∂ν, ‖F T‖ ≤ A := supp.mono fun T hT => hF T hT.1 hT.2
  have := norm_integral_le_of_norm_le_const b
  rwa [probReal_univ, mul_one, Real.norm_eq_abs] at this

end mean

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {L : E → ℝ} {m b M Γ γ : ℝ} {S lam : ℝ} {ν : Measure ℝ}

/-- The flow is continuous in the length, the start and the direction. -/
theorem flow_jc (h : Tame L m b M Γ γ) : Continuous fun q : (E × ℝ) × Dir E => fl L q.1.2 (q.1.1, q.2) :=
  (continuous_flow (fld_lip h)).comp (f := fun q : (E × ℝ) × Dir E => (q.1.2, ((q.1.1, q.2) : Phase E))) (by fun_prop)

variable [Nontrivial E]

theorem mean_jc {f : (E × ℝ) × Dir E → ℝ} (hf : Continuous f) : Continuous fun q : E × ℝ => ∫ u, f (q, u) ∂unif E := by
  have := continuous_parametric_integral_of_continuous (μ := unif E) (f := fun (q : E × ℝ) (u : Dir E) => f (q, u)) hf (isCompact_univ (X := Dir E))
  simpa only [Measure.restrict_univ] using this

theorem src_jc (h : Tame L m b M Γ γ) (l : List Sub) : Continuous fun q : E × ℝ => src L l q.2 q.1 :=
  mean_jc (f := fun q => ph L l (fl L q.1.2 (q.1.1, q.2)) - ph L l (q.1.1, q.2))
    (((phi_cont h l).comp (flow_jc h)).sub ((phi_cont h l).comp (f := fun q : (E × ℝ) × Dir E => ((q.1.1, q.2) : Phase E)) (by fun_prop)))

theorem nsrc_jc (h : Tame L m b M Γ γ) {g : E → ℝ} (cg : Continuous g) : Continuous fun q : E × ℝ => nsrc L q.2 g q.1 := by
  refine mean_jc (f := fun q => along L q.1.2 (pw L g) (q.1.1, q.2)) ?_
  have c : Continuous (Function.uncurry fun (q : (E × ℝ) × Dir E) (r : ℝ) => pw L g (fl L r (q.1.1, q.2))) :=
    (pw_cont h cg).comp ((continuous_flow (fld_lip h)).comp (f := fun q : ((E × ℝ) × Dir E) × ℝ => (q.2, ((q.1.1.1, q.1.2) : Phase E))) (by fun_prop))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous c (continuous_snd.comp continuous_fst)

theorem Pk_jc (h : Tame L m b M Γ γ) {f : E → ℝ} (cf : Continuous f) : Continuous fun q : E × ℝ => ∫ y, f y ∂Pk L q.2 q.1 := by
  simp only [int_Pk h _ cf.measurable]
  exact mean_jc (f := fun q => f (fl L q.1.2 (q.1.1, q.2)).1) (cf.comp (continuous_fst.comp (flow_jc h)))

/-- **The mean over the length.** -/
theorem int_Pv (h : Tame L m b M Γ γ) [IsProbabilityMeasure ν] (supp : ∀ᵐ T ∂ν, T ∈ Icc 0 S) {f : E → ℝ} (cf : Continuous f) (x : E) :
    ∫ y, f y ∂Pv L ν x = ∫ T, ∫ y, f y ∂Pk L T x ∂ν := by
  have c : Continuous fun θ : Dir E × ℝ => f (fl L θ.2 (x, θ.1)).1 :=
    cf.comp (continuous_fst.comp ((flow_jc h).comp (f := fun θ : Dir E × ℝ => ((x, θ.2), θ.1)) (by fun_prop)))
  obtain ⟨A, hA⟩ := ((isCompact_univ (X := Dir E)).prod (isCompact_Icc (a := (0 : ℝ)) (b := S))).exists_bound_of_continuousOn c.continuousOn
  have s2 : ∀ᵐ θ ∂(unif E).prod ν, θ.2 ∈ Icc 0 S := Measure.quasiMeasurePreserving_snd.ae supp
  have i : Integrable (fun θ : Dir E × ℝ => f (fl L θ.2 (x, θ.1)).1) ((unif E).prod ν) :=
    (integrable_const A).mono' c.aestronglyMeasurable (s2.mono fun θ hθ => hA θ ⟨mem_univ _, hθ⟩)
  rw [Pv, integral_ker (meas_Pv h) cf.measurable]
  refine (integral_prod_symm _ i).trans (integral_congr_ae (.of_forall fun T => ?_))
  simp only [int_Pk h T cf.measurable]

/-- The kernel maps continuous functions to continuous functions. -/
theorem feller_Pv (h : Tame L m b M Γ γ) [IsProbabilityMeasure ν] (supp : ∀ᵐ T ∂ν, T ∈ Icc 0 S) {f : E → ℝ} (cf : Continuous f) :
    Continuous fun x => ∫ y, f y ∂Pv L ν x := by
  simp only [int_Pv h supp cf]
  exact avg_cont supp (Pk_jc h cf)

theorem Pv_bd (h : Tame L m b M Γ γ) [IsProbabilityMeasure ν] (supp : ∀ᵐ T ∂ν, T ∈ Icc 0 S) (l0 : 0 ≤ lam) {f : E → ℝ} (cf : Continuous f) {c : ℝ} (c0 : 0 ≤ c)
    (hf : ∀ x, |f x| ≤ c * wt lam x) (x : E) : |∫ y, f y ∂Pv L ν x| ≤ c * (exp (lam * S) * wt lam x) := by
  rw [int_Pv h supp cf]
  exact avg_bd supp fun T T0 hT => BiasNoise.Pk_bd h T0 hT l0 cf.measurable c0 hf x

/-! ### The mean sources -/

/-- The mean over the length of the source of the clean chain. -/
noncomputable def srv (L : E → ℝ) (ν : Measure ℝ) (x : E) : ℝ := ∫ T, src L (DKD 1) T x ∂ν

/-- The mean over the length of the source of the noise. -/
noncomputable def nsv (L : E → ℝ) (ν : Measure ℝ) (g : E → ℝ) (x : E) : ℝ := ∫ T, nsrc L T g x ∂ν

/-- The mean over the length of the leading term of the density. -/
noncomputable def qv (L : E → ℝ) (ν : Measure ℝ) (g : E → ℝ) (θ χ : ℝ) (x : E) : ℝ :=
  srv L ν x + θ * nsv L ν (fun x => g x ^ 2) x - χ * nsv L ν (fun _ => 1) x

theorem srv_cont (h : Tame L m b M Γ γ) [IsProbabilityMeasure ν] (supp : ∀ᵐ T ∂ν, T ∈ Icc 0 S) : Continuous (srv L ν) := avg_cont supp (src_jc h (DKD 1))

theorem nsv_cont (h : Tame L m b M Γ γ) [IsProbabilityMeasure ν] (supp : ∀ᵐ T ∂ν, T ∈ Icc 0 S) {g : E → ℝ} (cg : Continuous g) : Continuous (nsv L ν g) :=
  avg_cont supp (nsrc_jc h cg)

theorem qv_cont (h : Tame L m b M Γ γ) [IsProbabilityMeasure ν] (supp : ∀ᵐ T ∂ν, T ∈ Icc 0 S) {g : E → ℝ} (cg : Continuous g) (θ χ : ℝ) :
    Continuous (qv L ν g θ χ) :=
  ((srv_cont h supp).add ((nsv_cont h supp (cg.pow 2)).const_mul θ)).sub ((nsv_cont h supp continuous_const).const_mul χ)

theorem sec_cont {F : E × ℝ → ℝ} (cF : Continuous F) (x : E) : Continuous fun T => F (x, T) := cF.comp (by fun_prop)

theorem qv_eq (h : Tame L m b M Γ γ) [IsProbabilityMeasure ν] (supp : ∀ᵐ T ∂ν, T ∈ Icc 0 S) {g : E → ℝ} (cg : Continuous g) (θ χ : ℝ) (x : E) :
    qv L ν g θ χ x = ∫ T, qn L T g θ χ x ∂ν := by
  have i1 : Integrable (fun T => src L (DKD 1) T x) ν := avg_int supp (sec_cont (src_jc h (DKD 1)) x)
  have i2 : Integrable (fun T => θ * nsrc L T (fun x => g x ^ 2) x) ν := (avg_int supp (sec_cont (nsrc_jc h (cg.pow 2)) x)).const_mul θ
  have i3 : Integrable (fun T => χ * nsrc L T (fun _ => 1) x) ν := (avg_int supp (sec_cont (nsrc_jc h (continuous_const (y := (1 : ℝ)))) x)).const_mul χ
  have i12 : Integrable (fun T => src L (DKD 1) T x + θ * nsrc L T (fun x => g x ^ 2) x) ν := i1.add i2
  unfold qn
  rw [integral_sub i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul]
  rfl

theorem src_gr (h : Tame L m b M Γ γ) (hS : 0 ≤ S) (l0 : 0 < lam) : ∃ A, 0 < A ∧ ∀ T, 0 ≤ T → T ≤ S → ∀ x, |src L (DKD 1) T x| ≤ A * wt lam x := by
  obtain ⟨A, A0, H⟩ := BiasNoise.qn_growth h hS l0 (g := fun _ => 0) (sb := 0) (Ls := 0) ⟨measurable_const, by simp, by simp⟩ 0 0 le_rfl le_rfl
  refine ⟨A, A0, fun T T0 hT x => ?_⟩
  simpa [qn] using H T T0 hT 0 0 (by simp) (by simp) x

theorem nsrc_gr (h : Tame L m b M Γ γ) (hS : 0 ≤ S) (l0 : 0 < lam) {g : E → ℝ} {sb Ls : ℝ} (hg : Lev g sb Ls) :
    ∃ A, 0 < A ∧ ∀ T, 0 ≤ T → T ≤ S → ∀ x, |nsrc L T (fun x => g x ^ 2) x| ≤ A * wt lam x := by
  obtain ⟨A, A0, H⟩ := BiasNoise.qn_growth h hS l0 hg 1 0 zero_le_one le_rfl
  refine ⟨2 * A, by positivity, fun T T0 hT x => ?_⟩
  have h1 := H T T0 hT 1 0 (by simp) (by simp) x
  have h0 := H T T0 hT 0 0 (by simp) (by simp) x
  have e : nsrc L T (fun x => g x ^ 2) x = qn L T g 1 0 x - qn L T g 0 0 x := by simp [qn]
  rw [e]
  refine (abs_sub _ _).trans ?_
  linarith

/-- The mean over the length of functions with mean zero under the target. -/
theorem mean_avg (h : Tame L m b M Γ γ) [IsProbabilityMeasure ν] (supp : ∀ᵐ T ∂ν, T ∈ Icc 0 S) {F : E × ℝ → ℝ} (cF : Continuous F) {A : ℝ}
    (hF : ∀ T, 0 ≤ T → T ≤ S → ∀ x, |F (x, T)| ≤ A * wt lam x) (h0 : ∀ T, 0 ≤ T → T ≤ S → ∫ x, F (x, T) ∂pos L = 0) :
    ∫ x, ∫ T, F (x, T) ∂ν ∂pos L = 0 := by
  haveI := h.prob
  have s2 : ∀ᵐ q ∂(pos L).prod ν, q.2 ∈ Icc 0 S := Measure.quasiMeasurePreserving_snd.ae supp
  have i : Integrable F ((pos L).prod ν) :=
    (((h.expint lam).const_mul A).comp_fst ν).mono' cF.aestronglyMeasurable (s2.mono fun q hq => hF q.2 hq.1 hq.2 q.1)
  rw [integral_integral_swap (f := fun x T => F (x, T)) i, integral_congr_ae (g := fun _ => (0 : ℝ)) (supp.mono fun T hT => h0 T hT.1 hT.2), integral_zero]

theorem srv_mean (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) [IsProbabilityMeasure ν] (supp : ∀ᵐ T ∂ν, T ∈ Icc 0 S) (hS : 0 ≤ S) :
    ∫ x, srv L ν x ∂pos L = 0 := by
  obtain ⟨A, -, hA⟩ := src_gr h hS (lam := 1) one_pos
  have c := src_jc h (DKD 1)
  have z : ∀ T, 0 ≤ T → T ≤ S → ∫ x, src L (DKD 1) T x ∂pos L = 0 := fun T _ _ => src_mean h hD (DKD 1) T
  unfold srv
  generalize DKD 1 = l at hA c z ⊢
  exact mean_avg h supp (F := fun q => src L l q.2 q.1) (lam := 1) c hA z

theorem nsv_mean (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) [IsProbabilityMeasure ν] (supp : ∀ᵐ T ∂ν, T ∈ Icc 0 S) (hS : 0 ≤ S) {g : E → ℝ} {sb Ls : ℝ}
    (hg : Lev g sb Ls) (cg : Continuous g) : ∫ x, nsv L ν (fun x => g x ^ 2) x ∂pos L = 0 := by
  obtain ⟨A, -, hA⟩ := nsrc_gr h hS (lam := 1) one_pos hg
  have hg2 : ∀ x, |g x ^ 2| ≤ sb ^ 2 := fun x => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hg.bd x) 2
  exact mean_avg h supp (F := fun q => nsrc L q.2 (fun x => g x ^ 2) q.1) (lam := 1) (nsrc_jc h (cg.pow 2)) hA fun T T0 _ => nsrc_mean h hD T0 (cg.pow 2) hg2

/-! ### The Poisson equation -/

/-- A solution of the Poisson equation `a - Pv a = q` with the properties that the paper uses. -/
structure Potv (L : E → ℝ) (ν : Measure ℝ) (lam : ℝ) (q a : E → ℝ) : Prop where
  cont : Continuous a
  bd : ∃ A, ∀ x, |a x| ≤ A * wt lam x
  eq : ∀ x, a x - ∫ y, a y ∂Pv L ν x = q x
  mean : ∫ x, a x ∂pos L = 0

/-- **The solution of the Poisson equation** exists, and it is the sum of the means of the source along the chain. -/
theorem potv (h : Tame L m b M Γ γ) [IsProbabilityMeasure ν] (supp : ∀ᵐ T ∂ν, T ∈ Icc 0 S) {q₀ K₁ C ρ M' : ℝ} (D : Drift (Pv L ν) (wt lam) q₀ K₁)
    (Er : Erg (Pv L ν) (wt lam) C ρ M' (pos L)) {q : E → ℝ} (cq : Continuous q) {A : ℝ} (A0 : 0 < A) (hq : ∀ x, |q x| ≤ A * wt lam x)
    (q0 : ∫ x, q x ∂pos L = 0) :
    ∃ a : E → ℝ, Potv L ν lam q a ∧ (∀ x, |a x| ≤ A * (C / (1 - ρ)) * wt lam x) ∧ ∀ x, HasSum (fun n => ∫ y, q y ∂(Pv L ν ^ n) x) (a x) := by
  haveI := markov_Pv h ν
  obtain ⟨a, -, ba, ea, a0, hs⟩ := solve Er D cq.measurable A0 hq q0
  have cV : Continuous (wt lam : E → ℝ) := by unfold wt; fun_prop
  exact ⟨a, ⟨continuous_solution Er cV (fun f cf _ => feller_Pv h supp cf) D cq A0 hq q0 hs, ⟨_, ba⟩, ea, a0⟩, ba, hs⟩

theorem Potv.unique (h : Tame L m b M Γ γ) [IsProbabilityMeasure ν] {q₀ K₁ C ρ M' : ℝ} (D : Drift (Pv L ν) (wt lam) q₀ K₁)
    (Er : Erg (Pv L ν) (wt lam) C ρ M' (pos L)) {q a a' : E → ℝ} (ha : Potv L ν lam q a) (ha' : Potv L ν lam q a') : a = a' := by
  haveI := markov_Pv h ν
  obtain ⟨A, hA⟩ := ha.bd
  obtain ⟨A', hA'⟩ := ha'.bd
  exact solve_unique Er D ha.cont.measurable ha'.cont.measurable hA hA' ha.eq ha'.eq ha.mean ha'.mean

/-- The mean source of a constant noise level is `L - Pv L`. -/
theorem nsv_one (h : Tame L m b M Γ γ) [IsProbabilityMeasure ν] (supp : ∀ᵐ T ∂ν, T ∈ Icc 0 S) (x : E) :
    nsv L ν (fun _ => 1) x = L x - ∫ y, L y ∂Pv L ν x := by
  have cL := h.smooth.continuous
  have i := avg_int supp (sec_cont (Pk_jc h cL) x)
  rw [int_Pv h supp cL, nsv]
  simp only [nsrc_one h]
  rw [integral_sub (integrable_const _) i, integral_const, probReal_univ, one_smul]

/-- Means of a difference to a constant. -/
theorem int_sub_const (h : Tame L m b M Γ γ) [IsProbabilityMeasure ν] (supp : ∀ᵐ T ∂ν, T ∈ Icc 0 S) {f : E → ℝ} (cf : Continuous f) (c : ℝ) (x : E) :
    ∫ y, (f y - c) ∂Pv L ν x = ∫ y, f y ∂Pv L ν x - c := by
  haveI := markov_Pk h
  have cf' : Continuous fun y => f y - c := cf.sub continuous_const
  have e : ∀ T, ∫ y, (f y - c) ∂Pk L T x = ∫ y, f y ∂Pk L T x - c := fun T => by
    have i : Integrable (fun u : Dir E => f (fl L T (x, u)).1) (unif E) :=
      int_cont (f := fun z => f (fl L T z).1) (cf.comp (continuous_fst.comp (cont_fl h T))) x
    rw [int_Pk h T cf'.measurable, int_Pk h T cf.measurable, integral_sub i (integrable_const _), integral_const, probReal_univ, one_smul]
  rw [int_Pv h supp cf', int_Pv h supp cf]
  simp only [e]
  rw [integral_sub (avg_int supp (sec_cont (Pk_jc h cf) x)) (integrable_const _), integral_const, probReal_univ, one_smul]

/-- **The centred energy solves the equation for a constant noise level**, for every law of the length. -/
theorem potv_L (h : Tame L m b M Γ γ) [IsProbabilityMeasure ν] (supp : ∀ᵐ T ∂ν, T ∈ Icc 0 S) (l0 : 0 < lam) :
    Potv L ν lam (nsv L ν fun _ => 1) fun x => L x - ∫ y, L y ∂pos L := by
  haveI := h.prob
  obtain ⟨B, B0, hB⟩ := BiasNoise.L0_growth h l0
  obtain ⟨B', B0', hB'⟩ := BiasNoise.L_growth h l0
  have cL := h.smooth.continuous
  have iL := BiasNoise.pos_int h cL.measurable hB'
  refine ⟨cL.sub continuous_const, ⟨B, hB⟩, fun x => ?_, ?_⟩
  · rw [nsv_one h supp, int_sub_const h supp cL]; ring
  · rw [integral_sub iL (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]

end RTS.VaryAvg
