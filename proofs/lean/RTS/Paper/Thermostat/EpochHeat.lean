import RTS.Paper.Thermostat.EpochChain
import RTS.Accuracy.Epochs.HeatOtherTargets
import RTS.Dynamics.LinearLangevin.LangevinAutocorrelation
import RTS.Basics.LinearChains.BrownianMotionExists

/-!
# The heat that shuffled epochs retain

This file has the definitions for part (iii) of Proposition 5 (`prop:epochs`), which is in `Epochs.lean`, and it shows that they agree with the
archive. The heat of a chain is the amount by which the errors of the batches increase the variance of a number `w · x`, compared with the chain
with exact scores.

* `epochVariance` is the mean of the variance of `w · x` over the steps of an epoch. The state after the first `j` steps of an epoch is
  `epochUpTo` in `EpochChain.lean`.
* `heatFraction γ h m B` is the fraction of the heat that remains for epochs of `m` batches of `B` observations at the step size `h`.
* `Autocorrelation γ ρ` says that `ρ` is the autocorrelation function of a coordinate of the Langevin equation with the friction `γ`.
-/

open MeasureTheory Measure ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal NNReal

namespace RTS.Paper.Thermostat

section Definitions

/-- **The mean over the steps of an epoch** of the variance of `w · x`. The state before the epoch has the distribution `μ`, and the
mean goes over the states after `0, 1, …, m - 1` steps. -/
noncomputable def epochVariance {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {J ι : Type*} [Fintype J] (m : ℕ) (S : State E → Draws J ι E → State E) (μ : Measure (State E)) (w : E) : ℝ :=
  (m : ℝ)⁻¹ * ∑ j ∈ range m, Var[fun q : State E × (Order m J ι × (Fin m → E)) => ⟪w, (epochUpTo S j q.1 q.2).1⟫; μ.prod (epochLaw m J ι E)]

/-- **The fraction of the heat that remains** when epochs of `m` batches of `B` observations pass through the data in random orders, at the
step size `h` and for the target `N(0, I)`. The theorem `shuffled_heat` in `Epochs.lean` determines this number. Its formula is
`(N - B) / (N - 1) · (1 - A)` with `N = m B`, where `A` is the mean of `r(|i - j|)` over all pairs `i ≠ j` of steps of an epoch, and `r` is the
autocorrelation function of the position of a chain that is driven by the errors of independent batches alone. -/
noncomputable def heatFraction (γ h : ℝ) (m B : ℕ) : ℝ := EpoHeat.share γ h m B

/-- **`ρ` is the autocorrelation function of a coordinate `x(t)` of the Langevin equation (3)** for the target `N(0, I)`. The coordinate and its
velocity solve `dx = v dt`, `dv = -x dt - γ v dt + √(2γ) dW` with a Brownian motion `W`. Here `Z z ω t` is the pair `(x(t), v(t))` for the start
`z` and the Brownian path `ω`, the start has the stationary distribution `N(0, I₂)`, and `ρ(t)` is the correlation of `x(0)` and
`x(t)`. -/
def Autocorrelation (γ : ℝ) (ρ : ℝ → ℝ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ) (Z : (Fin 2 → ℝ) → Ω → ℝ → Fin 2 → ℝ),
    IsProbabilityMeasure P ∧ IsBrownianReal W P ∧ Langevin.IsSolution γ √(2 * γ) W P Z ∧
    ∀ t, 0 ≤ t → ρ t = Langevin.corr ((Langevin.therm 1).prod P) (fun p => Z p.1 p.2 0 0) fun p => Z p.1 p.2 t 0

end Definitions

/-! ### The autocorrelation function and the limit of the fraction -/

section Limit

/-- The autocorrelation function exists. -/
theorem autocorrelation_exists (γ : ℝ) : ∃ ρ, Autocorrelation γ ρ := by
  obtain ⟨Ω, mΩ, P, B, pP, hB⟩ := BrownianExists.exists_brownian
  obtain ⟨Z, hZ⟩ := Langevin.exists_isSolution γ √(2 * γ) hB
  exact ⟨_, Ω, mΩ, P, B, Z, pP, hB, hZ, fun t _ => rfl⟩

/-- It is the function `C` of the archive, which is the solution of `ρ'' + γ ρ' + ρ = 0` with `ρ(0) = 1` and `ρ'(0) = 0`. -/
theorem Autocorrelation.eq {γ : ℝ} (hγ : 0 ≤ γ) {ρ : ℝ → ℝ} (hρ : Autocorrelation γ ρ) {t : ℝ} (ht : 0 ≤ t) : ρ t = Langevin.C γ t := by
  obtain ⟨Ω, mΩ, P, B, Z, pP, hB, hZ, H⟩ := hρ
  rw [H t ht]
  exact (Langevin.corr_solution hγ one_pos (by rw [Real.sq_sqrt (by positivity), mul_one]) hB hZ ht).1

/-- **The limit of the fraction** for small steps and epochs of the duration `m h → τ`, and its bound. -/
theorem fraction_limit {γ : ℝ} (hγ : 0 < γ) {ρ : ℝ → ℝ} (hρ : Autocorrelation γ ρ) {h : ℕ → ℝ} {m B : ℕ → ℕ} {τ : ℝ} (τ0 : 0 < τ)
    (pos : ∀ n, 0 < h n) (small : Tendsto h atTop (𝓝 0)) (duration : Tendsto (fun n => m n * h n) atTop (𝓝 τ)) (hB : ∀ n, 1 ≤ B n) :
    Tendsto (fun n => heatFraction γ (h n) (m n) (B n)) atTop (𝓝 (1 - 2 / τ ^ 2 * ∫ t in (0 : ℝ)..τ, (τ - t) * ρ t)) ∧
      1 - 2 / τ ^ 2 * ∫ t in (0 : ℝ)..τ, (τ - t) * ρ t ≤ τ ^ 2 / 12 := by
  have e : 1 - 2 / τ ^ 2 * ∫ t in (0 : ℝ)..τ, (τ - t) * ρ t = EpoHeat.left γ τ := by
    rw [EpoHeat.left]
    congr 2
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le τ0.le] at ht
    rw [hρ.eq hγ.le ht.1]
  rw [e]
  exact ⟨EpoHeat.share_limit hγ pos small τ0 duration hB, (EpoHeat.left_short hγ.le τ0).2⟩

end Limit

/-! ### The chains are those of the archive -/

section Bridge

/-- The distribution of the next state, for a kernel and for a step with independent random numbers. -/
theorem bind_eq {X U : Type*} [MeasurableSpace X] [MeasurableSpace U] {T : X → U → X} (mT : Measurable fun q : X × U => T q.1 q.2)
    {ρ : Measure U} [IsProbabilityMeasure ρ] {k : Kernel X X} (hk : ∀ z, k z = ρ.map (T z)) (μ : Measure X) :
    k ∘ₘ μ = (μ.prod ρ).map fun q => T q.1 q.2 := by
  refine Measure.ext fun A mA => ?_
  rw [Measure.bind_apply mA k.aemeasurable, Measure.map_apply mT mA, Measure.prod_apply (mT mA)]
  exact lintegral_congr fun z => by
    have m : Measurable (T z) := mT.comp measurable_prodMk_left
    rw [hk, Measure.map_apply m mA]; rfl

/-- A stationary distribution stays the same for any number of steps. -/
theorem iterate_stationary {X : Type*} [MeasurableSpace X] {k : Kernel X X} {μ : Measure X} (h : k ∘ₘ μ = μ) (t : ℕ) :
    (fun μ : Measure X => k ∘ₘ μ)^[t] μ = μ := Function.iterate_fixed (f := fun μ : Measure X => k ∘ₘ μ) h t

/-- The mean of a periodic sequence is the limit of its averages. -/
theorem mean_of_limit {m : ℕ} (m0 : 0 < m) {V : ℕ → ℝ} {L : ℝ}
    (H : Tendsto (fun T : ℕ => (T : ℝ)⁻¹ * ∑ t ∈ range T, V (t % m)) atTop (𝓝 L)) : (m : ℝ)⁻¹ * ∑ j ∈ range m, V j = L := by
  have s : ∀ k : ℕ, ∑ t ∈ range (m * k), V (t % m) = k * ∑ j ∈ range m, V j := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have e : ∑ j ∈ range m, V ((m * k + j) % m) = ∑ j ∈ range m, V j :=
        sum_congr rfl fun j hj => by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (mem_range.mp hj)]
      rw [Nat.mul_succ, sum_range_add, ih, e]; push_cast; ring
  have g : Tendsto (fun k : ℕ => m * (k + 1)) atTop atTop :=
    tendsto_atTop_mono (fun k => (Nat.le_succ k).trans (Nat.le_mul_of_pos_left _ m0)) tendsto_id
  refine tendsto_nhds_unique (tendsto_const_nhds.congr fun k => ?_) (H.comp g)
  have m1 : (m : ℝ) ≠ 0 := by exact_mod_cast m0.ne'
  have k1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  simp only [Function.comp, s]
  push_cast
  field_simp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {J ι : Type*} [Fintype J] [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] {p : Measure ι} [IsProbabilityMeasure p] {m : ℕ}

omit [MeasurableSpace E] [BorelSpace E] in
/-- The covariance matrix of errors with mean zero. -/
theorem cov_form {ζ : ι → E} (mean0 : ∑ i, p.real {i} • ζ i = 0) (u : E) :
    ⟪u, covMatrix p ζ u⟫ = ∑ i, p.real {i} * ⟪ζ i, u⟫ ^ 2 := by
  have z : ∫ i, ζ i ∂p = 0 := by rw [integral_fintype Integrable.of_finite]; exact mean0
  have e : covMatrix p ζ = BatchVar.Cv (fun i => p.real {i}) ζ := by
    rw [covMatrix, integral_fintype Integrable.of_finite]; simp only [z, sub_zero]; rfl
  rw [e, real_inner_comm, BatchVar.Cv_form]

variable [Nonempty J] {s : E → E} {ζ : ι → E} {g : ι → E → E}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace ι] [MeasurableSingletonClass ι] [Fintype ι] [FiniteDimensional ℝ E] in
/-- One step with the undamped kick, where the whole batch is one function on `J ⊕ J`. -/
theorem undampedStep_whole (hg : ∀ i x, g i x = s x + ζ i) (h γ : ℝ) (b : J ⊕ J → ι) (z : State E) (ξ : E) :
    undampedStep h γ g z ((fun j => b (Sum.inl j), fun j => b (Sum.inr j)), ξ) =
      KineticRefresh.mv (ChainStep.GG s (fun (b : J ⊕ J → ι) _ => BatchVar.av ζ b) (fun _ _ _ => 1) h b z) (RefreshExpansion.ca γ h)
        (RefreshExpansion.cs γ h) ξ :=
  undampedStep_mv (n := fun (b : J ⊕ J → ι) _ => BatchVar.av ζ b) (b := b) (ξ := fun i _ => ζ i) hg (fun _ => av_sum ζ b) h γ z ξ

/-- The distribution of the state after the first `j` steps of an epoch. -/
theorem stage_law [DecidableEq J] [DecidableEq ι] [Nonempty (Order m J ι)] (cs : Continuous s) (hg : ∀ i x, g i x = s x + ζ i) (h γ : ℝ)
    (j : ℕ) (μ : Measure (State E)) :
    EpoRec.stage s (fun (b : J ⊕ J → ι) _ => BatchVar.av ζ b) (fun _ _ _ => 1) γ (EpoData.pe m (J ⊕ J) ι)
      (fun σ => List.ofFn (EpoShuffle.blk σ)) h j μ = (μ.prod (epochLaw m J ι E)).map fun q => epochUpTo (undampedStep h γ g) j q.1 q.2 := by
  have cg : ∀ i, Continuous (g i) := fun i => (cs.add continuous_const).congr fun x => (hg i x).symm
  have M : GrowKernel.Msr s (fun (b : J ⊕ J → ι) (_ : E) => BatchVar.av ζ b) (fun (_ : J ⊕ J → ι) (_ : E) => (1 : E →L[ℝ] E)) :=
    ⟨cs.measurable, fun _ => measurable_const, fun _ => measurable_snd⟩
  have mT : ∀ b : J ⊕ J → ι, Measurable fun q : State E × E =>
      undampedStep h γ g q.1 ((fun j => b (Sum.inl j), fun j => b (Sum.inr j)), q.2) := fun b => undampedStep_measurable cg h γ _
  have mU : Measurable fun q : State E × (Order m J ι × (Fin m → E)) => epochUpTo (undampedStep h γ g) j q.1 q.2 :=
    upTo_measurable (T := fun (b : J ⊕ J → ι) z ξ => undampedStep h γ g z ((fun j => b (Sum.inl j), fun j => b (Sum.inr j)), ξ)) mT
      (fun σ e k => σ (e, k)) (fun _ _ _ _ => rfl) j
  refine bind_eq mU (fun z => ?_) μ
  exact upTo_kernel (T := fun (b : J ⊕ J → ι) z ξ => undampedStep h γ g z ((fun j => b (Sum.inl j), fun j => b (Sum.inr j)), ξ)) mT
    (fun b z => fixed_kernel (Kh := fun _ _ _ => 1) M γ b (mT b) (fun z ξ => undampedStep_whole hg h γ b z ξ) z)
    (fun σ e k => σ (e, k)) (fun _ _ _ _ => rfl) j z

/-- The mean over the steps of an epoch in the archive. -/
theorem epochVariance_eq [DecidableEq J] [DecidableEq ι] [Nonempty (Order m J ι)] (cs : Continuous s) (hg : ∀ i x, g i x = s x + ζ i)
    (h γ : ℝ) (μ : Measure (State E)) (w : E) : epochVariance m (undampedStep (J := J) h γ g) μ w =
      (m : ℝ)⁻¹ * ∑ j ∈ range m, Var[fun z : E × E => ⟪w, z.1⟫; EpoRec.stage s (fun (b : J ⊕ J → ι) _ => BatchVar.av ζ b) (fun _ _ _ => 1) γ
        (EpoData.pe m (J ⊕ J) ι) (fun σ => List.ofFn (EpoShuffle.blk σ)) h j μ] := by
  have cg : ∀ i, Continuous (g i) := fun i => (cs.add continuous_const).congr fun x => (hg i x).symm
  rw [epochVariance]
  refine congrArg _ (sum_congr rfl fun j _ => ?_)
  have mU : Measurable fun q : State E × (Order m J ι × (Fin m → E)) => epochUpTo (undampedStep h γ g) j q.1 q.2 :=
    upTo_measurable (T := fun (b : (J → ι) × (J → ι)) z ξ => undampedStep h γ g z (b, ξ)) (fun b => undampedStep_measurable cg h γ b)
      (fun σ e => batchOf σ e) (fun _ _ _ _ => rfl) j
  rw [stage_law cs hg, variance_map (by fun_prop) mU.aemeasurable]; rfl

omit [Nonempty J] [MeasurableSingletonClass ι] in
/-- The probability of a batch, as a function on `J ⊕ J`. -/
theorem whole_prob (b : J ⊕ J → ι) : (Measure.pi fun _ : J ⊕ J => p) {b} =
    batchLaw J p {(fun j => b (Sum.inl j), fun j => b (Sum.inr j))} := by
  have e : ({(fun j => b (Sum.inl j), fun j => b (Sum.inr j))} : Set ((J → ι) × (J → ι))) =
      {fun j => b (Sum.inl j)} ×ˢ {fun j => b (Sum.inr j)} := by rw [Set.singleton_prod_singleton]
  rw [e, batchLaw, Measure.prod_prod, Measure.pi_singleton, Measure.pi_singleton, Measure.pi_singleton, Fintype.prod_sum_type]

/-- One step with an independent batch. -/
theorem whole_kernel (cs : Continuous s) (hg : ∀ i x, g i x = s x + ζ i) (h γ : ℝ) (z : State E) :
    ChainStep.Pk s (fun (b : J ⊕ J → ι) _ => BatchVar.av ζ b) (Measure.pi fun _ => p) (fun _ _ _ => 1) γ h z =
      (drawLaw J E p).map (undampedStep h γ g z) := by
  classical
  have cg : ∀ i, Continuous (g i) := fun i => (cs.add continuous_const).congr fun x => (hg i x).symm
  have M : GrowKernel.Msr s (fun (b : J ⊕ J → ι) (_ : E) => BatchVar.av ζ b) (fun (_ : J ⊕ J → ι) (_ : E) => (1 : E →L[ℝ] E)) :=
    ⟨cs.measurable, fun _ => measurable_const, fun _ => measurable_snd⟩
  have me : Measurable (undampedStep (J := J) h γ g z) := (measurable_of_batches (undampedStep_measurable cg h γ)).comp measurable_prodMk_left
  refine Measure.ext_of_lintegral _ fun f mf => ?_
  have mm : Measurable fun u : Draws J ι E => f (undampedStep h γ g z u) := mf.comp me
  rw [lintegral_map mf me, GrowKernel.lint_Pk (Kh := fun _ _ _ => 1) M γ mf, drawLaw, lintegral_prod _ mm.aemeasurable, lintegral_fintype]
  refine Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow J J ι) _ _ fun b => ?_
  rw [whole_prob b]
  congr 1
  exact lintegral_congr fun ξ => by rw [← undampedStep_whole hg]; rfl

omit [Nonempty J] in
theorem plain_measurable (cs : Continuous s) (hg : ∀ i x, g i x = s x + ζ i) (h γ : ℝ) :
    Measurable fun q : State E × Draws J ι E => undampedStep h γ g q.1 q.2 :=
  measurable_of_batches (undampedStep_measurable (fun i => (cs.add continuous_const).congr fun x => (hg i x).symm) h γ)

/-- Stationary distributions of the epochs, in both forms. -/
theorem epoch_stationary [DecidableEq J] [DecidableEq ι] [Nonempty (Order m J ι)] (cs : Continuous s) (hg : ∀ i x, g i x = s x + ζ i)
    (h γ : ℝ) (μ : Measure (State E)) : Stationary (epoch (undampedStep h γ g)) (epochLaw m J ι E) μ ↔
      EpoLaw.epoch s (fun (b : J ⊕ J → ι) _ => BatchVar.av ζ b) (fun _ _ _ => 1) γ (EpoData.pe m (J ⊕ J) ι)
        (fun σ => List.ofFn (EpoShuffle.blk σ)) h ∘ₘ μ = μ := by
  have t : ∀ σ : Fin m × (J ⊕ J) ≃ ι, (List.ofFn (EpoShuffle.blk σ)).take m = List.ofFn (EpoShuffle.blk σ) := fun σ =>
    List.take_of_length_le (by simp)
  have e := stage_law (m := m) (J := J) cs hg h γ m μ
  rw [EpoRec.stage, upTo_all] at e
  simp only [t] at e
  rw [e]; exact Iff.rfl

/-- Stationary distributions of the chain with independent batches, in both forms. -/
theorem whole_stationary (cs : Continuous s) (hg : ∀ i x, g i x = s x + ζ i) (h γ : ℝ) (μ : Measure (State E)) :
    Stationary (undampedStep h γ g) (drawLaw J E p) μ ↔
      ChainStep.Pk s (fun (b : J ⊕ J → ι) _ => BatchVar.av ζ b) (Measure.pi fun _ => p) (fun _ _ _ => 1) γ h ∘ₘ μ = μ := by
  rw [bind_eq (plain_measurable cs hg h γ) (whole_kernel cs hg h γ) μ]; exact Iff.rfl

end Bridge

/-! ### The heat for one step size -/

section Heat

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {J ι : Type*} [Fintype J] [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] {p : Measure ι} [IsProbabilityMeasure p] {m : ℕ}
  {ζ : ι → E} {γ h : ℝ}

omit [MeasurableSingletonClass ι] in
/-- The numbers of observations, steps and places. -/
theorem epoch_counts (p : Measure ι) [IsProbabilityMeasure p] (steps : Fintype.card ι = m * (2 * Fintype.card J)) :
    Fintype.card ι = m * Fintype.card (J ⊕ J) ∧ 0 < m ∧ Nonempty J ∧ Nonempty (Order m J ι) := by
  classical
  have : Nonempty ι := nonempty_of_isProbabilityMeasure p
  have n0 : 0 < Fintype.card ι := Fintype.card_pos
  have d : Fintype.card ι = m * Fintype.card (J ⊕ J) := by rw [steps, Fintype.card_sum, two_mul]
  rw [steps] at n0
  exact ⟨d, Nat.pos_of_ne_zero fun c => by simp [c] at n0, Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero fun c => by simp [c] at n0),
    ⟨Fintype.equivOfCardEq (by rw [Fintype.card_prod, Fintype.card_fin, d])⟩⟩

/-- **The stationary distributions for the target `N(0, I)`**, for every step size `h < 2`: there is exactly one for the shuffled
epochs and exactly one for independent batches, and both have second moments. -/
theorem heat_laws (hγ : 0 < γ) (h0 : 0 < h) (h2 : h < 2) (steps : Fintype.card ι = m * (2 * Fintype.card J)) (ζ : ι → E) :
    (∃ μ, OnlyStationary (epoch (undampedStep h γ fun i x => -x + ζ i)) (epochLaw m J ι E) μ ∧ MemLp id 2 μ) ∧
      ∃ ν, OnlyStationary (undampedStep h γ fun i x => -x + ζ i) (drawLaw J E p) ν ∧ MemLp id 2 ν := by
  classical
  obtain ⟨hD, m0, nJ, nO⟩ := epoch_counts (J := J) p steps
  have cs : Continuous fun x : E => -x := continuous_neg
  constructor
  · obtain ⟨μ, ⟨pμ, sμ, M⟩, un⟩ := EpoHeat.stationary_law (a := BatchVar.av (J := J ⊕ J) ζ) (p := EpoData.pe m (J ⊕ J) ι) (v := EpoShuffle.blk)
      hγ h0 h2 (EpoData.pe_wt hD) m0
    have e := fun ρ => epoch_stationary (m := m) (J := J) (g := fun i x => -x + ζ i) cs (fun _ _ => rfl) h γ ρ
    exact ⟨μ, ⟨pμ, fun ρ hρ => ⟨fun t => un ρ hρ ((e ρ).mp t), fun t => by rw [t]; exact (e μ).mpr sμ⟩⟩, M⟩
  · obtain ⟨ν, ⟨pν, sν, M⟩, un⟩ := EpoHeat.stationary_law (a := BatchVar.av (J := J ⊕ J) ζ)
      (p := fun b => (Measure.pi fun _ : J ⊕ J => p).real {b}) (v := fun b (_ : Fin 1) => b) hγ h0 h2 EpoOne.wt_real one_pos
    rw [EpoHeat.epo_one] at sν un
    have e := fun ρ => whole_stationary (p := p) (J := J) (g := fun i x => -x + ζ i) cs (fun _ _ => rfl) h γ ρ
    exact ⟨ν, ⟨pν, fun ρ hρ => ⟨fun t => un ρ hρ ((e ρ).mp t), fun t => by rw [t]; exact (e ν).mpr sν⟩⟩, M⟩

/-- **The heat along a principal axis** `w` of the target `N(0, Λ⁻¹)` with the standard deviation `σ`, for every step size `h < 2σ` and any
stationary distributions with second moments: `μ` of the shuffled epochs, `ν` of the chain with independent batches, and `ν₀` of the chain with exact
scores. -/
theorem heat_axis {Λ : E →L[ℝ] E} (sym : ∀ x y, ⟪Λ x, y⟫ = ⟪x, Λ y⟫) {w : E} (hw : ‖w‖ = 1) {σ : ℝ} (σ0 : 0 < σ) (axis : Λ w = (σ ^ 2)⁻¹ • w)
    (mean_zero : ∑ i, ζ i = 0) (uniform : ∀ i, p.real {i} = 1 / Fintype.card ι) (hγ : 0 < γ) (h0 : 0 < h) (h2 : h < 2 * σ) (two : 2 ≤ m)
    (steps : Fintype.card ι = m * (2 * Fintype.card J)) {μ ν ν₀ : Measure (State E)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ν₀] (M : MemLp id 2 μ) (N : MemLp id 2 ν) (N₀ : MemLp id 2 ν₀)
    (hμ : Stationary (epoch (undampedStep h γ fun i x => -Λ x + ζ i)) (epochLaw m J ι E) μ)
    (hν : Stationary (undampedStep h γ fun i x => -Λ x + ζ i) (drawLaw J E p) ν)
    (hν₀ : Stationary (undampedStep h γ fun _ x => -Λ x) (drawLaw J E p) ν₀) :
    epochVariance m (undampedStep (J := J) h γ fun i x => -Λ x + ζ i) μ w - Var[fun z : State E => ⟪w, z.1⟫; ν₀] =
        heatFraction (γ * σ) (h / σ) m (2 * Fintype.card J) * (Var[fun z : State E => ⟪w, z.1⟫; ν] - Var[fun z : State E => ⟪w, z.1⟫; ν₀]) ∧
      (⟪w, covMatrix p ζ w⟫ ≠ 0 → Var[fun z : State E => ⟪w, z.1⟫; ν₀] < Var[fun z : State E => ⟪w, z.1⟫; ν]) := by
  classical
  obtain ⟨hD, m0, nJ, nO⟩ := epoch_counts (J := J) p steps
  have cs : Continuous fun x => -Λ x := Λ.continuous.neg
  have hs : ∀ x, ⟪w, -Λ x⟫ = -((σ ^ 2)⁻¹ * ⟪w, x⟫) := EpoHeat.score_gauss sym axis
  have pb : ∀ b : J ⊕ J → ι, (Measure.pi fun _ : J ⊕ J => p).real {b} = BatchVar.pr (BatchNoReplace.un ι) b := fun b => by
    rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod, BatchVar.pr]
    exact prod_congr rfl fun j _ => by rw [← measureReal_def, uniform, BatchNoReplace.un, one_div]
  have A := fun (ρ : Measure (State E)) (_ : IsProbabilityMeasure ρ) (S : EpoHeat.Sec w ρ) =>
    EpoHeat.epoch_heat_direction (ξ := ζ) (m := m) pb cs.measurable hs hw σ0 hγ h0 h2 two hD mean_zero ρ S
  -- the chain with exact scores
  have v0 : Var[fun z : State E => ⟪w, z.1⟫; ν₀] = σ ^ 2 - h ^ 2 / 4 := by
    have l := (A ν₀ inferInstance (EpoHeat.sec_of_memLp N₀ w)).1
    have f := (whole_stationary (ζ := fun _ => 0) cs (fun _ _ => (add_zero _).symm) h γ ν₀).mp hν₀
    have z : (fun (b : J ⊕ J → ι) (_ : E) => BatchVar.av (fun _ : ι => (0 : E)) b) = fun _ _ => 0 := by funext b x; simp [BatchVar.av]
    rw [z] at f
    refine tendsto_nhds_unique (tendsto_const_nhds.congr fun t => ?_) l
    rw [iterate_stationary f t]
  -- independent batches
  have v1 : Var[fun z : State E => ⟪w, z.1⟫; ν] =
      σ ^ 2 - h ^ 2 / 4 + σ ^ 4 * EpoHeat.heat (γ * σ) (h / σ) (Fintype.card (J ⊕ J)) ζ w := by
    have l := (A ν inferInstance (EpoHeat.sec_of_memLp N w)).2.1
    have f := (whole_stationary cs (fun _ _ => rfl) h γ ν).mp hν
    refine tendsto_nhds_unique (tendsto_const_nhds.congr fun t => ?_) l
    rw [iterate_stationary f t]
  -- shuffled epochs
  have v2 : epochVariance m (undampedStep (J := J) h γ fun i x => -Λ x + ζ i) μ w = σ ^ 2 - h ^ 2 / 4 +
      EpoHeat.share (γ * σ) (h / σ) m (Fintype.card (J ⊕ J)) * (σ ^ 4 * EpoHeat.heat (γ * σ) (h / σ) (Fintype.card (J ⊕ J)) ζ w) := by
    have f := (epoch_stationary (m := m) cs (fun _ _ => rfl) h γ μ).mp hμ
    rw [epochVariance_eq cs (fun _ _ => rfl)]
    refine mean_of_limit m0 ((A μ inferInstance (EpoHeat.sec_of_memLp M w)).2.2.congr fun T => ?_)
    refine congrArg _ (sum_congr rfl fun t _ => ?_)
    rw [EpoHeat.lawOn, iterate_stationary f]
  have cJ : Fintype.card (J ⊕ J) = 2 * Fintype.card J := by rw [Fintype.card_sum, two_mul]
  rw [cJ] at v1 v2
  rw [v0, v1, v2, heatFraction]
  refine ⟨by ring, fun ne => ?_⟩
  have nι : Nonempty ι := nonempty_of_isProbabilityMeasure p
  have z : ∑ i, p.real {i} • ζ i = 0 := by simp only [uniform, ← smul_sum, mean_zero, smul_zero]
  have c : ⟪w, covMatrix p ζ w⟫ = EpoHeat.var1 ζ w := by
    rw [cov_form z, EpoHeat.var1, mul_sum]
    exact sum_congr rfl fun i _ => by rw [uniform, one_div, real_inner_comm]
  have v : 0 < EpoHeat.var1 ζ w := lt_of_le_of_ne EpoHeat.var1_nonneg (Ne.symm (c ▸ ne))
  have R := EpoHeat.lag_pos ((EpoHeat.stable_iff (mul_pos hγ σ0) (div_pos h0 σ0)).mpr ((div_lt_iff₀ σ0).mpr h2)) (div_pos h0 σ0)
  have J1 : 0 < Fintype.card J := Fintype.card_pos
  have n0 : (0 : ℝ) < ((2 * Fintype.card J : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * Fintype.card J)
  have H : 0 < EpoHeat.heat (γ * σ) (h / σ) (2 * Fintype.card J) ζ w := by
    unfold EpoHeat.heat; exact mul_pos (div_pos v n0) R
  linarith [mul_pos (pow_pos σ0 4) H]

end Heat

end RTS.Paper.Thermostat
