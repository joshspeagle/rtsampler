import RTS.Accuracy.Epochs.EpochTheorem
import RTS.Directional.StepRule.BatchesWithoutReplacement

/-!
# Passing through the data (paper: `thm:epochs`)

The batches of an epoch are the consecutive blocks of a list of all data points (`pass`, and `halves` for batches with two
halves). Their errors add up to zero, whatever the order is (`pass_sum`, `halves_sum`). Then `gap` is minus the sum of the
estimates (`cool_zero`). Without damping the coefficient of `h` vanishes (`undamped`), with damping it is half the mean of
`(S v)·∇ᵥφ` with the mean `S` of the estimates.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.EpoCases

open StepLyap ChainLyap ChainStep StepSplitting SplitStep KineticRefresh RefreshExpansion StepExpansion StepBias ChainDecay
  ChainBounds ChainPoisson ChainGenerator StationaryLaw BiasFormula MinibatchTheorem MinibatchInstances EpoWord EpoCoeff
  EpoLaw EpoBias EpoMain BatchVar
open CutSharp (BD unif nv Rb Kx)
open NfxBias (One Order2)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section zero
variable {β Ω : Type*} {Γ : Set E} {n : β → E → E} {Sh : β → E → E →L[ℝ] E} [Fintype Ω] {p : Ω → ℝ} {w : Ω → List β} {m : ℕ}

/-- The mean of the estimates over the `m` steps of an epoch. -/
noncomputable def mS (m : ℕ) (p : Ω → ℝ) (w : Ω → List β) (Sh : β → E → E →L[ℝ] E) (x : E) : E →L[ℝ] E :=
  (m : ℝ)⁻¹ • ∑ i, p i • sS Sh (w i) x

theorem gap_zero (z : ∀ i x, nS n (w i) x = 0) (m0 : 0 < m) (x v : E) :
    gap p w n Sh x v = (-(m : ℝ)) • mS m p w Sh x v := by
  have m1 : (m : ℝ) ≠ 0 := by exact_mod_cast m0.ne'
  have e : (∑ i, p i • sS Sh (w i) x) v = ∑ i, p i • sS Sh (w i) x v := by simp [_root_.sum_apply]
  change _ = (-(m : ℝ)) • ((m : ℝ)⁻¹ • (∑ i, p i • sS Sh (w i) x) v)
  rw [e, smul_smul, show -(m : ℝ) * (m : ℝ)⁻¹ = -1 by field_simp, neg_one_smul, gap, ← sum_neg_distrib]
  exact sum_congr rfl fun i _ => by rw [z, smul_zero, zero_sub, smul_neg]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **The coefficient of `h` when the errors of every epoch add up to zero.** -/
theorem cool_zero (z : ∀ i x, nS n (w i) x = 0) (m0 : 0 < m) (pr : Measure E) (φ : E × E → ℝ) :
    cool pr m p w n Sh φ = 1 / 2 * ∫ z, fderiv ℝ φ z (0, mS m p w Sh z.1 z.2) ∂pr.prod (stdGaussian E) := by
  have m1 : (m : ℝ) ≠ 0 := by exact_mod_cast m0.ne'
  have e : ∀ y : E × E, fderiv ℝ φ y (0, gap p w n Sh y.1 y.2) = (-(m : ℝ)) * fderiv ℝ φ y (0, mS m p w Sh y.1 y.2) := fun y => by
    have : ((0 : E), gap p w n Sh y.1 y.2) = (-(m : ℝ)) • ((0 : E), mS m p w Sh y.1 y.2) := by rw [gap_zero z m0]; simp
    rw [this, map_smul, smul_eq_mul]
  simp only [cool, e, integral_const_mul]
  field_simp

theorem cool_free (z : ∀ i x, nS n (w i) x = 0) (m0 : 0 < m) (pr : Measure E) (φ : E × E → ℝ) :
    cool pr m p w n (fun _ _ => 0) φ = 0 := by
  have : ∀ x, mS m p w (fun (_ : β) (_ : E) => (0 : E →L[ℝ] E)) x = 0 := fun x => by simp [mS, sS]
  have k : ∀ y : E × E, fderiv ℝ φ y ((0 : E), (0 : E)) = 0 := fun y => map_zero _
  rw [cool_zero z m0]; simp only [this, zero_apply, k, integral_zero, mul_zero]

variable [Fintype β]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Steps without damping satisfy the conditions for every bounded smooth error. -/
theorem bat_free (hn : ∀ b, BD (n b)) (pn : ∀ b, ∀ g ∈ Γ, ∀ x, n b (x + g) = n b x) :
    ∃ M, Bat Γ n (fun _ _ => 0) (fun _ _ _ => 1) M 1 0 := by
  have h : ∀ k : ℕ, ∃ c, 0 ≤ c ∧ ∀ b x, ‖iteratedFDeriv ℝ k (n b) x‖ ≤ c := fun k =>
    unif (P := fun b c => ∀ x, ‖iteratedFDeriv ℝ k (n b) x‖ ≤ c) (fun a c c' hc h x => (h x).trans hc) fun b => by
      obtain ⟨c, hc⟩ := (hn b).2 k
      exact ⟨c, (norm_nonneg _).trans (hc 0), hc⟩
  choose M M0 hM using h
  refine ⟨M, one_pos, le_rfl, fun b => (hn b).1, fun b => contDiff_const, fun b k x => hM k b x, fun b k x => ?_, pn,
    fun _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl, fun h _ _ b x => ?_, fun h _ _ b x y => ?_⟩
  · rw [iteratedFDeriv_fun_zero]; exact norm_zero.le.trans (M0 k)
  · simp
  · simp

variable [MeasurableSpace β] [MeasurableSingletonClass β] {N : E × E → ℝ} {r : E → E} {μ₀ : Measure E} {U : E → ℝ} {s : E → E}
  {γ : ℝ}

/-- For every small step size the kernel `k h` has exactly one stationary law, and the mean of `f(x)` under it is
`E f + h² b + O(h³)`. -/
def Second (N : E × E → ℝ) (Γ : Set E) (pr : Measure E) (k : ℝ → Kernel (E × E) (E × E)) : Prop :=
  ∃ h₁, 0 < h₁ ∧ (∀ h, 0 < h → h ≤ h₁ → One Γ (k h)) ∧
    ∀ f : E → ℝ, Test N Γ (fun z : E × E => f z.1) → ∃ b, Order2 Γ pr k h₁ f b

/-- **Epochs without damping.** If the errors of the batches of every epoch add up to zero, then the bias is of order `h²`,
although the step does nothing about the noise. The order of the batches can be fixed or random. -/
theorem undamped {pr : Measure E} (G : Target N Γ pr s γ) (hn : ∀ b, BD (n b)) (pn : ∀ b, ∀ g ∈ Γ, ∀ x, n b (x + g) = n b x) (hp : Wt p)
    (m0 : 0 < m) (hm : ∀ i, (w i).length = m) (z : ∀ i x, nS n (w i) x = 0) :
    Second N Γ pr (epoch s n (fun _ _ _ => 1) γ p w) := by
  obtain ⟨M, B⟩ := bat_free hn pn
  obtain ⟨h₁, h10, F1, F2⟩ := epochs G B hp m0 hm fun x => by simp [z]
  refine ⟨h₁, h10, F1, fun f hf => ?_⟩
  obtain ⟨⟨φ, t, e⟩, F⟩ := F2 f hf
  obtain ⟨⟨v, tv, ev⟩, F⟩ := F φ t e
  have := F v tv ev
  rw [cool_free z m0] at this
  exact ⟨_, this.order2⟩

end zero

section data
variable {D K J : Type*} [Fintype K] [Fintype J] {m : ℕ}

/-- **A pass through the data.** `σ` lists the data points in `m` blocks, and every block is a batch. -/
def pass (σ : Fin m × K ≃ D) : List (K → D) := List.ofFn fun e k => σ (e, k)

/-- A pass through the data with batches of two halves. -/
def halves (σ : Fin m × (J ⊕ J) ≃ D) : List ((J → D) × (J → D)) :=
  List.ofFn fun e => (fun j => σ (e, Sum.inl j), fun j => σ (e, Sum.inr j))

omit [Fintype K] in
theorem pass_len (σ : Fin m × K ≃ D) : (pass σ).length = m := List.length_ofFn
omit [Fintype J] in
theorem halves_len (σ : Fin m × (J ⊕ J) ≃ D) : (halves σ).length = m := List.length_ofFn

variable [Fintype D] {ξ : D → E → E}

/-- **The errors of a pass through the data add up to zero.** -/
theorem pass_sum (z : ∀ x, ∑ d, ξ d x = 0) (σ : Fin m × K ≃ D) (x : E) :
    nS (fun (b : K → D) x => av (fun d => ξ d x) b) (pass σ) x = 0 := by
  rw [nS, pass, List.map_ofFn, List.sum_ofFn]
  change ∑ e, (Fintype.card K : ℝ)⁻¹ • ∑ k, ξ (σ (e, k)) x = 0
  rw [← smul_sum, ← Fintype.sum_prod_type' fun e k => ξ (σ (e, k)) x, Equiv.sum_comp σ fun d => ξ d x, z, smul_zero]

theorem halves_sum (z : ∀ x, ∑ d, ξ d x = 0) (σ : Fin m × (J ⊕ J) ≃ D) (x : E) :
    nS (fun (b : (J → D) × (J → D)) x => nv (av fun d => ξ d x) b) (halves σ) x = 0 := by
  rw [nS, halves, List.map_ofFn, List.sum_ofFn]
  have e : ∀ e : Fin m, nv (av fun d => ξ d x) (fun j => σ (e, Sum.inl j), fun j => σ (e, Sum.inr j)) =
      ((1 / 2 : ℝ) * (Fintype.card J : ℝ)⁻¹) • ∑ k, ξ (σ (e, k)) x := fun e => by
    rw [CutSharp.nv, av, av, Fintype.sum_sum_type]; module
  change ∑ e : Fin m, nv (av fun d => ξ d x) (fun j => σ (e, Sum.inl j), fun j => σ (e, Sum.inr j)) = 0
  simp only [e]
  rw [← smul_sum, ← Fintype.sum_prod_type' fun e k => ξ (σ (e, k)) x, Equiv.sum_comp σ fun d => ξ d x, z, smul_zero]

/-- Forward and backward through the same batches. -/
theorem back_sum {β : Type*} {n : β → E → E} {u : List β} {x : E} (h : nS n u x = 0) : nS n (u ++ u.reverse) x = 0 := by
  have : nS n u.reverse x = nS n u x := ((List.reverse_perm u).map fun b => n b x).sum_eq
  have e : nS n (u ++ u.reverse) x = nS n u x + nS n u.reverse x := by rw [nS, List.map_append, List.sum_append]; rfl
  rw [e, this, h, add_zero]

end data

end RTS.EpoCases
