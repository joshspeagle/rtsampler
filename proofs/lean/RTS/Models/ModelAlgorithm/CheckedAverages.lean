import RTS.Models.ModelAlgorithm.CheckedBias

/-!
# Averages along the second chain (paper: `thm:models`)

`Averages` states the two bounds of `thm:averages` for a family of kernels `k h`: one for a stationary start and one for every start
with an exponential moment. `averages` proves them for the second chain. `solve_zero` gives a solution of the Poisson equation with
mean zero.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.MdlRunAve

open MdlDefs StepExpansion StepBias ChainGenerator ChainPoisson KineticRefresh BiasFormula ExplGrad MdlRunVel MdlRunAlg MdlRunLevel
  MdlRunReset MdlRunRegion MdlRunChain MdlRunExpand MdlRunWeight MdlRunDrift MdlRunFall MdlRunLaw MdlRunKit
open CurveTaylor (dir contDiff_dir)
open MinibatchInstances (Solvable test_swap slow_swap)
open MinibatchBias (T0)
open TavgSpace (Full full_space grad_test)
open TavgPack (degenerate dir_zero)
open NfxBias (Order2)
open ReversibleChain (Chain)

universe w

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The generator of a square, for a weight of any growth. -/
theorem gen_sq {V : E × E → ℝ} (V0 : ∀ z, 0 ≤ V z) {ψ : E × E → ℝ} (h : SC V ψ) (s : E → E) (γ : ℝ) (z : E × E) :
    gen s γ (fun y => ψ y ^ 2) z =
      2 * ψ z * gen s γ ψ z + 2 * γ * ∑ i, dir (0, stdOrthonormalBasis ℝ E i) ψ z ^ 2 := by
  have sq : SC V fun y => ψ y ^ 2 := (test_sq (Γ := ∅) V0 ⟨h, fun g hg => hg.elim⟩).1
  have a : along (Yg s γ) (fun y => ψ y ^ 2) z = 2 * (ψ z * along (Yg s γ) ψ z) := dir_sq h.1 (Yg s γ z) z
  have l : lap (fun y => ψ y ^ 2) z =
      2 * ψ z * lap ψ z + 2 * ∑ i, dir (0, stdOrthonormalBasis ℝ E i) ψ z ^ 2 := by
    rw [lap, lap, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    let c : E × E := (0, stdOrthonormalBasis ℝ E i)
    change dir c (dir c fun y => ψ y ^ 2) z = 2 * ψ z * dir c (dir c ψ) z + 2 * dir c ψ z ^ 2
    have e : dir c (fun y => ψ y ^ 2) = fun y => 2 * (ψ y * dir c ψ y) := funext fun y => dir_sq h.1 c y
    have d : HasFDerivAt ψ (fderiv ℝ ψ z) z := (h.1.differentiable (by simp)).differentiableAt.hasFDerivAt
    have d' : HasFDerivAt (dir c ψ) (fderiv ℝ (dir c ψ) z) z :=
      ((contDiff_dir c h.1).differentiable (by simp)).differentiableAt.hasFDerivAt
    have dd : HasFDerivAt (fun y => 2 * (ψ y * dir c ψ y)) _ z := (d.mul d').const_mul 2
    rw [e, dir, dd.fderiv]
    simp only [_root_.smul_apply, _root_.add_apply, smul_eq_mul, dir]; ring
  rw [gen_eq V0 sq, gen_eq V0 h, a, l]; ring

variable [MeasurableSpace E] [BorelSpace E]

/-- **The error of averages** along chains with the kernels `k h`, `h ≤ h₁`, for a function `f` of the position with the solution `φ`
of the Poisson equation and the bias coefficient `b`. `pr` is the target, and `N` measures growth. The chain `x` is any Markov
chain with the kernel `k h`, on any probability space and with any filtration. With `T = n h` the average over `n` steps differs
from `E f` in `L²` by at most

* `(2 γ E|∇_v φ|² / T)^(1/2) + (2 / T) (E φ²)^(1/2) + h² |b| + C (h / √T + h / T + h³)` for a stationary start,
* `(2 γ E|∇_v φ|² / T)^(1/2) + h² |b| + C B₀ (1 / T + h / √T + h³)` for a start with `∫ exp (θ N) ≤ B₀`, for every `θ > 0`. -/
def Averages (N : E × E → ℝ) (pr : Measure E) (γ : ℝ) (k : ℝ → Kernel (E × E) (E × E)) (h₁ : ℝ) (f : E → ℝ) (φ : E × E → ℝ)
    (b : ℝ) : Prop :=
  (∃ C, 0 ≤ C ∧ ∀ h, 0 < h → h ≤ h₁ → ∀ {Ω : Type w} {m0 : MeasurableSpace Ω} (Q : Measure Ω) [IsProbabilityMeasure Q]
    (ℱ : Filtration ℕ m0) (x : ℕ → Ω → E × E) (μ : Measure (E × E)), IsProbabilityMeasure μ →
    Stat {0} (k h) μ → Chain Q ℱ (k h) μ x → ∀ n : ℕ, 0 < n →
    MemLp (fun o => (∑ i ∈ range n, f (x (i + 1) o).1) / n - ∫ y, f y ∂pr) 2 Q ∧
    √(∫ o, ((∑ i ∈ range n, f (x (i + 1) o).1) / n - ∫ y, f y ∂pr) ^ 2 ∂Q) ≤
      √(2 * γ * (∫ z, ‖gv φ z‖ ^ 2 ∂pr.prod (stdGaussian E)) / (n * h)) +
        2 / (n * h) * √(∫ z, φ z ^ 2 ∂pr.prod (stdGaussian E)) + h ^ 2 * |b| +
        C * (h / √(n * h) + h / (n * h) + h ^ 3)) ∧
  ∀ θ, 0 < θ → ∃ C, 0 ≤ C ∧ ∀ h, 0 < h → h ≤ h₁ → ∀ {Ω : Type w} {m0 : MeasurableSpace Ω} (Q : Measure Ω)
    [IsProbabilityMeasure Q] (ℱ : Filtration ℕ m0) (x : ℕ → Ω → E × E) (p₀ : Measure (E × E)),
    Chain Q ℱ (k h) p₀ x → ∀ B₀ : ℝ, 1 ≤ B₀ →
    ∫⁻ z, ENNReal.ofReal (exp (θ * N z)) ∂p₀ ≤ ENNReal.ofReal B₀ → ∀ n : ℕ, 0 < n →
    MemLp (fun o => (∑ i ∈ range n, f (x (i + 1) o).1) / n - ∫ y, f y ∂pr) 2 Q ∧
    √(∫ o, ((∑ i ∈ range n, f (x (i + 1) o).1) / n - ∫ y, f y ∂pr) ^ 2 ∂Q) ≤
      √(2 * γ * (∫ z, ‖gv φ z‖ ^ 2 ∂pr.prod (stdGaussian E)) / (n * h)) + h ^ 2 * |b| +
        C * B₀ * (1 / (n * h) + h / √(n * h) + h ^ 3)

variable {β : Type*} [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
  {L M : E → ℝ} {F s : E → E} {n : β → E → E} {S : β → E → E →L[ℝ] E} {ν : Measure β} [IsProbabilityMeasure ν]
  {Kh : ℝ → β → E → E →L[ℝ] E} {A : E → ℝ} {κ : ℝ} {γ ℓ C α a ε h₀ : ℝ} {l : ℝ → ℝ} {z₀ : E × E}

/-- The Poisson equation of a function of the position has a solution with mean zero. -/
theorem solve_zero (h : Model L F) (gr : ∀ x w, fderiv ℝ L x w = -⟪s x, w⟫) (cs : Continuous s)
    (hS : Solvable (Nm L) {0} (volume.tilted fun x => -L x) s γ) {f : E → ℝ} (hf : Test (Nm L) {0} fun z : E × E => f z.1) :
    ∃ φ, Test (Nm L) {0} φ ∧ (∀ z, gen s γ φ z = f z.1 - ∫ x, f x ∂volume.tilted fun x => -L x) ∧
      ∫ z, φ z ∂(volume.tilted fun x => -L x).prod (stdGaussian E) = 0 := by
  have P := prd h gr cs
  have pp := P.prob
  have V0 := MdlCutLaw.Nm_nonneg h.one
  obtain ⟨φ, t, q⟩ := hS _ hf
  refine ⟨fun z => φ z + -(∫ y, φ y ∂(volume.tilted fun x => -L x).prod (stdGaussian E)),
    ⟨t.1.add (SC.const V0 _), fun g hg z => by simp only [t.2 g hg z]⟩, fun z => ?_, ?_⟩
  · have dd : ∀ (c' : E × E) (k : ℝ), dir c' (fun z => φ z + k) = dir c' φ := fun c' k =>
      funext fun z => by simp only [dir, fderiv_add_const]
    rw [← mean_fst P f, ← q z]
    simp only [gen_split V0 (t.1.add (SC.const V0 _)), gen_split V0 t.1, gO, lap, along, dd, fderiv_add_const]
  · rw [integral_add (P.int φ t.1) (integrable_const _), integral_const, probReal_univ, one_smul, add_neg_cancel]

/-- **Averages along the second chain.** -/
theorem averages (D : Data L M F s n S ν Kh A κ) (W : Wgt L F γ ℓ C α a) (g : 0 < γ) (e1 : ε ≤ 1 / 100) (e2 : ε * Big E γ ℓ α a ≤ 1)
    (X : Lev L M F s n S Kh A l z₀ ε h₀) (X' : Lev L M F s n S Kh A l z₀ (1 / 100) h₀) (cs : Continuous s)
    (hS : Solvable (Nm L) {0} (volume.tilted fun x => -L x) s γ) {f : E → ℝ} {φ : E × E → ℝ} (t : Test (Nm L) {0} φ)
    (q : ∀ z, gen s γ φ z = f z.1 - ∫ x, f x ∂volume.tilted fun x => -L x) {b : ℝ}
    (O : Order2 {0} (volume.tilted fun x => -L x) (Pr s n ν Kh D.sM.continuous l z₀ γ) h₀ f b) :
    Averages.{w} (Nm L) (volume.tilted fun x => -L x) γ (Pr s n ν Kh D.sM.continuous l z₀ γ) h₀ f φ b := by
  have K := kit D W g e1 e2 X X' hS
  have P := prd D.model D.grad cs
  have pp := P.prob
  obtain ⟨V0, q1, q2⟩ := Vh_two W D.model.one
  have t' := test_swap (by norm_num : (0 : ℝ) < 4) q2 t
  have int : ∀ {f : E × E → ℝ}, Test (Vh L F a) {0} f → Integrable f ((volume.tilted fun x => -L x).prod (stdGaussian E)) :=
    fun hf => P.int _ (test_swap (by norm_num : (0 : ℝ) < 4) q1 hf).1
  have full : Full {0} ((volume.tilted fun x => -L x).prod (stdGaussian E)) := full_space (MdlCutLaw.int_one D.model)
  obtain ⟨M, M0, hM⟩ := O
  -- the ingredients of the abstract theorem
  have tG := grad_test V0 t'
  have eG : ∀ z, gen s γ (fun y => φ y ^ 2) z - 2 * φ z * gen s γ φ z = 2 * γ * ‖gv φ z‖ ^ 2 := fun z => by
    rw [gen_sq V0 t'.1 s γ z, gv_norm]; simp only [dir]; ring
  have hb2 : ∀ h, 0 < h → h ≤ h₀ → ∀ μ : Measure (E × E), IsProbabilityMeasure μ →
      Stat {0} (Pr s n ν Kh D.sM.continuous l z₀ γ h) μ → |∫ z, gen s γ φ z ∂μ - h ^ 2 * b| ≤ M * h ^ 3 :=
    fun h k1 k2 μ hμ sμ => by
      obtain ⟨i, j⟩ := hM h k1 k2 μ hμ sμ
      simp only [q]
      rw [integral_sub i (integrable_const _), integral_const, probReal_univ, one_smul, sub_sub]
      exact j
  have d1 : ∫ z, ‖gv φ z‖ ^ 2 ∂(volume.tilted fun x => -L x).prod (stdGaussian E) = 0 → ∀ z, gen s γ φ z = 0 := fun h0 z => by
    have := degenerate (s := s) (γ := γ) V0 t'.1 (full _ tG.1.1.continuous (fun z => sq_nonneg _) tG.2 (int tG) h0) z.1
    rw [q] at this ⊢
    exact this
  have tq : Test (Vh L F a) {0} fun z => φ z ^ 2 := test_sq V0 t'
  have d2 : ∫ z, φ z ^ 2 ∂(volume.tilted fun x => -L x).prod (stdGaussian E) = 0 →
      ∫ z, ‖gv φ z‖ ^ 2 ∂(volume.tilted fun x => -L x).prod (stdGaussian E) = 0 := fun h0 => by
    have z0 := full _ tq.1.1.continuous (fun z => sq_nonneg _) tq.2 (int tq) h0
    have z1 : ∀ z, ‖gv φ z‖ ^ 2 = 0 := fun z => by
      rw [gv_norm]
      exact sum_eq_zero fun i _ => by
        have : fderiv ℝ φ z (0, stdOrthonormalBasis ℝ E i) = 0 := dir_zero (fun y => by simpa using z0 y) z
        rw [this]; norm_num
    simp only [z1, integral_zero]
  -- the average of `gen φ` is the centred average of `f`
  have av : ∀ {Ω : Type w} (x : ℕ → Ω → E × E) (k : ℕ), 0 < k → (fun o => (∑ i ∈ range k, gen s γ φ (x (i + 1) o)) / k) =
      fun o => (∑ i ∈ range k, f (x (i + 1) o).1) / k - ∫ y, f y ∂volume.tilted fun x => -L x := fun {Ω} x k hk => by
    funext o
    have k0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    simp only [q]
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ k0]
  refine ⟨?_, fun θ θ0 => ?_⟩
  · obtain ⟨C, C0, H⟩ := K.stationary (b := b) (D := M) g t' tG (fun z => sq_nonneg _) eG hb2 d1 d2
    refine ⟨C, C0, fun h k1 k2 {Ω m0} Q _ ℱ x μ hμ sμ hC k hk => ?_⟩
    have := H h k1 k2 Q ℱ x μ hμ sμ hC k hk
    rw [av x k hk] at this
    exact this
  · have θc : 0 < θ / 4 := by positivity
    obtain ⟨C, C0, H⟩ := K.anystart (b := b) (D := M) g t' tG (fun z => sq_nonneg _) eG hb2 d1 θc
    refine ⟨C * exp θ, by positivity, fun h k1 k2 {Ω m0} Q _ ℱ x p₀ hC B₀ B1 hB k hk => ?_⟩
    have e1 : 1 ≤ exp θ := one_le_exp θ0.le
    have st : ∫⁻ z, ENNReal.ofReal (exp (θ / 4 * Vh L F a z)) ∂p₀ ≤ ENNReal.ofReal (exp θ * B₀) := by
      rw [ENNReal.ofReal_mul (exp_pos _).le]
      refine le_trans ?_ (mul_le_mul_right hB _)
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun z => ?_
      rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
      refine ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)
      calc θ / 4 * Vh L F a z ≤ θ / 4 * (4 * (1 + Nm L z)) := mul_le_mul_of_nonneg_left (q1 z) θc.le
        _ = θ + θ * Nm L z := by ring
    have := H h k1 k2 Q ℱ x p₀ hC (exp θ * B₀) (by nlinarith) st k hk
    rw [av x k hk] at this
    exact ⟨this.1, this.2.trans (le_of_eq (by ring))⟩

end RTS.MdlRunAve
