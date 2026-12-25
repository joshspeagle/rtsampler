import RTS.Accuracy.Epochs.DataPasses

/-!
# The algorithm on shuffled data (paper: `thm:epochs`)

`shuffled` is the theorem for steps without damping on batches that are blocks of a list of the data, in any order. `algo2` is
the theorem for the damping of the algorithm with two halves and a cut. With a uniformly random order of the data the mean of
the estimates is `N / (N - 1)` times the covariance `Σ₁ / B` of the error for independent draws (`mean_shuffle`), so the
coefficient of `h` is `½ N / (N - 1) E (Σ₁/B v)·∇ᵥφ` (`cool_uniform`). The noise of an epoch is zero, and this damping cools.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.EpoData

open StepLyap ChainLyap ChainStep StepSplitting SplitStep KineticRefresh RefreshExpansion StepExpansion StepBias ChainDecay
  ChainBounds ChainPoisson ChainGenerator StationaryLaw BiasFormula MinibatchTheorem MinibatchInstances EpoWord EpoCoeff
  EpoLaw EpoBias EpoMain EpoCases BatchVar BatchNoReplace
open CutSharp (BD unif Rb Kx bd_av bd_Rb batch_ok half_batch law_batch pp)
open NfxBias (One Order2)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {D K J : Type*} [Fintype D] [DecidableEq D] [Fintype K] [DecidableEq K] [Fintype J] [DecidableEq J] {m : ℕ}

section uniform

/-- All orders of the data are equally likely. -/
noncomputable def pe (m : ℕ) (K D : Type*) [Fintype D] [DecidableEq D] [Fintype K] [DecidableEq K] : (Fin m × K ≃ D) → ℝ :=
  fun _ => (Fintype.card (Fin m × K ≃ D) : ℝ)⁻¹

theorem pe_wt (hD : Fintype.card D = m * Fintype.card K) : Wt (pe m K D) := by
  have : Nonempty (Fin m × K ≃ D) := ⟨Fintype.equivOfCardEq (by simp [hD])⟩
  have h : (Fintype.card (Fin m × K ≃ D) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  exact ⟨fun _ => by unfold pe; positivity, by simp [pe, h]⟩

/-- The law of a random order does not change under a permutation of the data. -/
theorem pe_sym : Sym (pe m K D) fun σ a => σ a :=
  fun τ => ⟨Equiv.equivCongr (Equiv.refl _) τ, fun _ => rfl, fun _ _ => rfl⟩

variable {ξ : D → E}

/-- **The mean of the estimate from a block** of `card J ≥ 2` places of a uniformly random list of the data. -/
theorem mean_block (hJ : 2 ≤ Fintype.card J) (hN : 2 ≤ Fintype.card D) (hD : Fintype.card D = m * Fintype.card K)
    (z : ∑ d, ξ d = 0) (g : J → Fin m × K) (hg : Function.Injective g) (h : ℝ) (e : E) :
    ∑ σ, pe m K D σ • Zh ξ h (fun j => σ (g j)) e =
      (h ^ 2 / Fintype.card J * (Fintype.card D / (Fintype.card D - 1)) : ℝ) • Cv (un D) ξ e := by
  have N2 : (2 : ℝ) ≤ Fintype.card D := by exact_mod_cast hN
  have n0 : (Fintype.card D : ℝ) ≠ 0 := by linarith
  have n1 : (Fintype.card D : ℝ) - 1 ≠ 0 := by linarith
  have B2 : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hJ
  have b0 : (Fintype.card J : ℝ) ≠ 0 := by linarith
  have b1 : (Fintype.card J : ℝ) - 1 ≠ 0 := by linarith
  have ap : ∀ i j : J, ∑ σ : Fin m × K ≃ D, pe m K D σ * (if σ (g i) = σ (g j) then (0 : ℝ) else 1) = if i = j then 0 else 1 :=
    fun i j => by
    by_cases k : i = j
    · subst k; simp
    · have : ∀ σ : Fin m × K ≃ D, σ (g i) ≠ σ (g j) := fun σ h => k (hg (σ.injective h))
      simp only [if_neg (this _), if_neg k, mul_one]
      exact (pe_wt hD).one
  have k : ∀ i j, ∑ σ, pe m K D σ • dif ξ e (σ (g i)) (σ (g j)) =
      ((Fintype.card D * (Fintype.card D - 1) : ℝ)⁻¹ * if i = j then 0 else 1) • ∑ x, ∑ y, dif ξ e x y := fun i j => by
    have := (pe_sym (m := m) (K := K) (D := D)).pair (dif ξ e) (fun a => by simp [dif]) (g i) (g j)
    rw [ap] at this
    rw [mul_smul, ← this, smul_smul, inv_mul_cancel₀ (mul_ne_zero n0 n1), one_smul]
  have l : ∑ σ : Fin m × K ≃ D, pe m K D σ • ∑ i, ∑ j, dif ξ e (σ (g i)) (σ (g j)) =
      ∑ i, ∑ j, ∑ σ : Fin m × K ≃ D, pe m K D σ • dif ξ e (σ (g i)) (σ (g j)) := by
    simp only [smul_sum]
    rw [Finset.sum_comm]; exact sum_congr rfl fun i _ => Finset.sum_comm
  simp only [Zh_pairs hJ, smul_comm (pe m K D _), ← smul_sum]
  rw [l]
  simp only [k, ← sum_smul, ← mul_sum, off]
  rw [all_pairs (by omega) z, smul_smul, smul_smul]
  congr 1
  field_simp

variable {ξ : D → E → E}

/-- **The mean of the estimates of an epoch** for a uniformly random order: `N / (N - 1)` times `Σ₁ / B`, where
`B = 2 card J` is the size of a batch. -/
theorem mean_shuffle (m0 : 0 < m) (hJ : 2 ≤ Fintype.card J) (hN : 2 ≤ Fintype.card D)
    (hD : Fintype.card D = m * Fintype.card (J ⊕ J)) (z : ∀ x, ∑ d, ξ d x = 0) (x v : E) :
    mS m (pe m (J ⊕ J) D) halves (fun (b : (J → D) × (J → D)) x =>
      (1 / 2 : ℝ) • (Rb (fun i => ξ i x) 1 b.1 + Rb (fun i => ξ i x) 1 b.2)) x v =
      ((Fintype.card D : ℝ) / (Fintype.card D - 1) * (2 * Fintype.card J : ℝ)⁻¹) • Cv (un D) (fun i => ξ i x) v := by
  have m1 : (m : ℝ) ≠ 0 := by exact_mod_cast m0.ne'
  let ζ : D → E := fun i => ξ i x
  let c : ℝ := 1 ^ 2 / Fintype.card J * (Fintype.card D / (Fintype.card D - 1))
  have a1 : ∀ e : Fin m, ∑ σ, pe m (J ⊕ J) D σ • Zh ζ 1 (fun j => σ (e, Sum.inl j)) v = c • Cv (un D) ζ v := fun e =>
    mean_block hJ hN hD (z x) (fun j => (e, Sum.inl j)) (fun i j h => by simpa using h) 1 v
  have a2 : ∀ e : Fin m, ∑ σ, pe m (J ⊕ J) D σ • Zh ζ 1 (fun j => σ (e, Sum.inr j)) v = c • Cv (un D) ζ v := fun e =>
    mean_block hJ hN hD (z x) (fun j => (e, Sum.inr j)) (fun i j h => by simpa using h) 1 v
  have s : ∀ σ : Fin m × (J ⊕ J) ≃ D, sS (fun (b : (J → D) × (J → D)) x =>
      (1 / 2 : ℝ) • (Rb (fun i => ξ i x) 1 b.1 + Rb (fun i => ξ i x) 1 b.2)) (halves σ) x v =
      ∑ e : Fin m, ((1 / 4 : ℝ) • Zh ζ 1 (fun j => σ (e, Sum.inl j)) v + (1 / 4 : ℝ) • Zh ζ 1 (fun j => σ (e, Sum.inr j)) v) :=
    fun σ => by
    rw [sS, halves, List.map_ofFn, List.sum_ofFn, _root_.sum_apply]
    refine sum_congr rfl fun e _ => ?_
    change (1 / 2 : ℝ) • ((1 / 2 : ℝ) • Zh ζ 1 (fun j => σ (e, Sum.inl j)) v + (1 / 2 : ℝ) • Zh ζ 1 (fun j => σ (e, Sum.inr j)) v) = _
    module
  change (m : ℝ)⁻¹ • (∑ σ, pe m (J ⊕ J) D σ • sS _ (halves σ) x) v = _
  rw [_root_.sum_apply]
  simp only [smul_apply, s, smul_sum]
  rw [Finset.sum_comm]
  have t : ∀ e : Fin m, ∑ σ, pe m (J ⊕ J) D σ • ((1 / 4 : ℝ) • Zh ζ 1 (fun j => σ (e, Sum.inl j)) v +
      (1 / 4 : ℝ) • Zh ζ 1 (fun j => σ (e, Sum.inr j)) v) = (1 / 2 * c) • Cv (un D) ζ v := fun e => by
    simp only [smul_add, sum_add_distrib, smul_comm (pe m (J ⊕ J) D _) (1 / 4 : ℝ)]
    rw [← smul_sum, ← smul_sum, a1, a2]; module
  simp only [← smul_sum]
  simp only [t]
  rw [sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul]
  congr 1
  have B2 : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hJ
  have b0 : (Fintype.card J : ℝ) ≠ 0 := by linarith
  have hc : c = 1 ^ 2 / Fintype.card J * (Fintype.card D / (Fintype.card D - 1)) := rfl
  rw [hc]
  field_simp

end uniform

section target
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} {N : E × E → ℝ}
  {Γ : Set E} {pr : Measure E} {s : E → E} {γ κ : ℝ} {ξ : D → E → E}

section free
variable [MeasurableSpace (K → D)] [MeasurableSingletonClass (K → D)]

/-- **Shuffled data without damping.** `σ i` is a list of all data points in `m` blocks, drawn with the weight `p i` for every
epoch, and `ξ d` is the error of the score from the data point `d`. The bias is of order `h²`. The law of the order is
arbitrary, for example uniform or concentrated on one order. -/
theorem shuffled (G : Target N Γ pr s γ) (hξ : ∀ d, BD (ξ d)) (pξ : ∀ d, ∀ g ∈ Γ, ∀ x, ξ d (x + g) = ξ d x)
    (z : ∀ x, ∑ d, ξ d x = 0) (hp : Wt p) (m0 : 0 < m) (σ : Ω → (Fin m × K ≃ D)) :
    Second N Γ pr (epoch s (fun (b : K → D) x => av (fun d => ξ d x) b) (fun _ _ _ => 1) γ p
      fun i => pass (σ i)) :=
  undamped G (fun b => bd_av hξ b) (fun b g hg x => by simp only [pξ _ g hg]) hp m0 (fun i => pass_len _)
    fun i x => pass_sum z _ x

/-- **Forward and backward.** An epoch passes through the blocks of a list and then through the same blocks in the opposite
order. -/
theorem forward_backward (G : Target N Γ pr s γ) (hξ : ∀ d, BD (ξ d)) (pξ : ∀ d, ∀ g ∈ Γ, ∀ x, ξ d (x + g) = ξ d x)
    (z : ∀ x, ∑ d, ξ d x = 0) (hp : Wt p) (m0 : 0 < m) (σ : Ω → (Fin m × K ≃ D)) :
    Second N Γ pr (epoch s (fun (b : K → D) x => av (fun d => ξ d x) b) (fun _ _ _ => 1) γ p
      fun i => pass (σ i) ++ (pass (σ i)).reverse) :=
  undamped G (fun b => bd_av hξ b) (fun b g hg x => by simp only [pξ _ g hg]) hp (by omega : 0 < m + m)
    (fun i => by rw [List.length_append, List.length_reverse, pass_len]) fun i x => back_sum (pass_sum z _ x)

end free

/-- The error of the mean score of a batch with two halves. -/
noncomputable def nA (ξ : D → E → E) (b : (J → D) × (J → D)) (x : E) : E := CutSharp.nv (av fun i => ξ i x) b

/-- The estimate of the covariance from the two halves, for the step size one. -/
noncomputable def SA (ξ : D → E → E) (b : (J → D) × (J → D)) (x : E) : E →L[ℝ] E :=
  (1 / 2 : ℝ) • (Rb (fun i => ξ i x) 1 b.1 + Rb (fun i => ξ i x) 1 b.2)

/-- The damping of the algorithm with the cut `κ`. By `CutSharp.algo2_step` a step with this damping is a step of the
algorithm. -/
noncomputable def KA (κ : ℝ) (ξ : D → E → E) : ℝ → (J → D) × (J → D) → E → E →L[ℝ] E := Kx κ fun a x => Rb (fun i => ξ i x) 1 a

omit [MeasurableSpace E] [BorelSpace E] in
theorem bat_algo [Nonempty D] (hJ : 2 ≤ Fintype.card J) (κ0 : 0 < κ) (hξ : ∀ d, BD (ξ d))
    (pξ : ∀ d, ∀ g ∈ Γ, ∀ x, ξ d (x + g) = ξ d x) (z : ∀ x, ∑ d, ξ d x = 0) :
    ∃ M h₀ R, Bat Γ (nA (J := J) ξ) (SA ξ) (KA κ ξ) M h₀ R := by
  let _ : MeasurableSpace (J → D) := ⊤
  have : MeasurableSingletonClass (J → D) := ⟨fun _ => trivial⟩
  have N1 : 1 ≤ Fintype.card D := Fintype.card_pos
  have w1 := un_sum N1
  have pr0 : ∀ b : (J → D) × (J → D), 0 ≤ pp (pr (un D)) b := fun b =>
    mul_nonneg (pr_nonneg un_nonneg _) (pr_nonneg un_nonneg _)
  have pr1 : ∑ b : (J → D) × (J → D), pp (pr (un D)) b = 1 := by
    simp only [pp, Fintype.sum_prod_type, ← mul_sum, pr_sum w1, mul_one]
  obtain ⟨ν, hν, h⟩ := law_batch pr0 pr1
  obtain ⟨M, h₀, R, B⟩ := batch_ok (Γ := Γ) (S := fun (a : J → D) x => Rb (fun i => ξ i x) 1 a)
    (v := fun a x => av (fun i => ξ i x) a)
    (fun x => half_batch (h := 1) un_nonneg w1 (by simp only [un, ← smul_sum, z, smul_zero]) hJ) κ0 (fun a => bd_av hξ a)
    (fun a => bd_Rb hξ a) (fun a g hg x => by simp only [pξ _ g hg]) (fun a g hg x => by simp only [pξ _ g hg]) h
  exact ⟨M, h₀, R, Bat.of_batchP B⟩

variable [MeasurableSpace (J → D)] [MeasurableSingletonClass ((J → D) × (J → D))]

/-- **The algorithm on shuffled data**, for any order of the data. The coefficient of `h` is `cool`. -/
theorem algo2 [Nonempty D] (G : Target N Γ pr s γ) (hJ : 2 ≤ Fintype.card J) (κ0 : 0 < κ) (hξ : ∀ d, BD (ξ d))
    (pξ : ∀ d, ∀ g ∈ Γ, ∀ x, ξ d (x + g) = ξ d x) (z : ∀ x, ∑ d, ξ d x = 0) (hp : Wt p) (m0 : 0 < m)
    (σ : Ω → (Fin m × (J ⊕ J) ≃ D)) :
    Statement N Γ pr s (nA ξ) (SA ξ) (KA κ ξ) γ m p fun i => halves (σ i) := by
  obtain ⟨M, h₀, R, B⟩ := bat_algo (J := J) (Γ := Γ) hJ κ0 hξ pξ z
  exact epochs G B hp m0 (fun i => halves_len _) fun x => by
    refine sum_eq_zero fun i _ => ?_
    rw [show nS (nA ξ) (halves (σ i)) x = 0 from halves_sum z (σ i) x, smul_zero]

/-- **The coefficient of `h` of the algorithm on uniformly shuffled data.** The error of an epoch is zero, and the damping
removes the covariance `Σ₁ / B` of independent draws times `N / (N - 1)`. Here `B = 2 card J` and `N = card D`. -/
theorem cool_uniform (m0 : 0 < m) (hJ : 2 ≤ Fintype.card J) (hD : Fintype.card D = m * Fintype.card (J ⊕ J))
    (z : ∀ x, ∑ d, ξ d x = 0) (pr : Measure E) (φ : E × E → ℝ) :
    cool pr m (pe m (J ⊕ J) D) halves (nA ξ) (SA ξ) φ = 1 / 2 * ((Fintype.card D : ℝ) / (Fintype.card D - 1)) *
      ∫ y, fderiv ℝ φ y (0, (2 * Fintype.card J : ℝ)⁻¹ • Cv (un D) (fun i => ξ i y.1) y.2) ∂pr.prod (stdGaussian E) := by
  have hN : 2 ≤ Fintype.card D := by
    rw [hD, Fintype.card_sum]; nlinarith
  rw [cool_zero (n := nA ξ) (fun σ x => halves_sum z σ x) m0]
  have e : ∀ y : E × E, fderiv ℝ φ y (0, mS m (pe m (J ⊕ J) D) halves (SA ξ) y.1 y.2) =
      (Fintype.card D : ℝ) / (Fintype.card D - 1) *
        fderiv ℝ φ y (0, (2 * Fintype.card J : ℝ)⁻¹ • Cv (un D) (fun i => ξ i y.1) y.2) := fun y => by
    have : ((0 : E), mS m (pe m (J ⊕ J) D) halves (SA ξ) y.1 y.2) = ((Fintype.card D : ℝ) / (Fintype.card D - 1)) •
        ((0 : E), (2 * Fintype.card J : ℝ)⁻¹ • Cv (un D) (fun i => ξ i y.1) y.2) := by
      rw [show mS m (pe m (J ⊕ J) D) halves (SA ξ) y.1 y.2 = _ from mean_shuffle m0 hJ hN hD z y.1 y.2, mul_smul]; simp
    rw [this, map_smul, smul_eq_mul]
  simp only [e, integral_const_mul]
  ring

end target

end RTS.EpoData
