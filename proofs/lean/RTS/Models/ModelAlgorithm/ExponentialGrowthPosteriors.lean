import RTS.Models.ModelAlgorithm.UncheckedAverages
import RTS.Models.Posteriors.PosteriorScores

/-!
# Posteriors with exponential growth (paper: `thm:models`)

`Ge f` says that `f` is smooth and that each of its derivatives is at most `C e^{C |x|}` for some `C`. The class contains the functions
of temperate growth and the exponentials of linear functions. It is closed under sums, products and compositions with functions of
temperate growth. `models_ge` is the theorem `MdlRun.models` for scores in this class. `posterior` applies it to a potential
`c + ∑ s, ℓ s + R`, where `ℓ s` is the loss of the data point `s` and `R` the part of the prior, if the losses and `R` belong to the
class. The score of a data point is `score`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset InnerProductSpace
open scoped RealInnerProductSpace ContDiff Nat

namespace RTS.MdlRunGrow

open DerivNorm MdlDefs MdlNetBase MdlNetScore CutSharp BatchVar MdlRunBatch MdlRunMain MdlRunRadius

section functions

variable {Z : Type*} [NormedAddCommGroup Z] {u v : Z → ℝ}

/-- `u` grows at most exponentially. -/
def El (u : Z → ℝ) : Prop := ∃ C, 0 ≤ C ∧ ∀ x, |u x| ≤ C * exp (C * ‖x‖)

theorem El.of {a b : ℝ} (a0 : 0 ≤ a) (h : ∀ x, |u x| ≤ a * exp (b * ‖x‖)) : El u := by
  refine ⟨a + |b|, by positivity, fun x => (h x).trans ?_⟩
  have h1 := le_abs_self b
  have h2 := abs_nonneg b
  exact mul_le_mul (by linarith) (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg x))) (exp_pos _).le
    (by linarith)

theorem El.mono (h : El v) (hu : ∀ x, |u x| ≤ |v x|) : El u := by
  obtain ⟨C, C0, hC⟩ := h
  exact ⟨C, C0, fun x => (hu x).trans (hC x)⟩

theorem El.const (c : ℝ) : El fun _ : Z => c :=
  ⟨|c|, abs_nonneg c, fun x => le_mul_of_one_le_right (abs_nonneg c) (one_le_exp (by positivity))⟩

theorem El.add (hu : El u) (hv : El v) : El fun x => u x + v x := by
  obtain ⟨A, A0, hA⟩ := hu
  obtain ⟨B, B0, hB⟩ := hv
  refine ⟨A + B, by positivity, fun x => (abs_add_le _ _).trans ((add_le_add (hA x) (hB x)).trans ?_)⟩
  rw [add_mul]
  gcongr <;> linarith

theorem El.mul (hu : El u) (hv : El v) : El fun x => u x * v x := by
  obtain ⟨A, A0, hA⟩ := hu
  obtain ⟨B, B0, hB⟩ := hv
  refine El.of (a := A * B) (b := A + B) (by positivity) fun x => ?_
  rw [abs_mul, add_mul, exp_add]
  calc _ ≤ A * exp (A * ‖x‖) * (B * exp (B * ‖x‖)) := mul_le_mul (hA x) (hB x) (abs_nonneg _) (by positivity)
    _ = _ := by ring

theorem El.pow (hu : El u) (n : ℕ) : El fun x => u x ^ n := by
  induction n with
  | zero => simpa using El.const (Z := Z) 1
  | succ n ih => simpa only [pow_succ] using ih.mul hu

theorem El.sum {ι : Type*} (s : Finset ι) {u : ι → Z → ℝ} (h : ∀ i ∈ s, El (u i)) : El fun x => ∑ i ∈ s, u i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using El.const (Z := Z) 0
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self i s)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem El.norm : El fun x : Z => ‖x‖ := El.of (a := 1) (b := 1) zero_le_one fun x => by
  rw [abs_norm, one_mul, one_mul]; linarith [add_one_le_exp ‖x‖]

end functions

section smooth

variable {Z G H : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- **`f` is smooth, and each of its derivatives grows at most exponentially.** -/
def Ge (f : Z → G) : Prop := ContDiff ℝ ∞ f ∧ ∀ k, El (dn k f)

theorem Ge.iter {f : Z → G} (hf : Ge f) (i : ℕ) : El fun x => ‖iteratedFDeriv ℝ i f x‖ := (hf.2 i).mono fun x => by
  rw [abs_norm, abs_of_nonneg (dn_nonneg _ _ _)]; exact le_dn le_rfl f x

theorem Ge.of_iter {f : Z → G} (hf : ContDiff ℝ ∞ f) (h : ∀ i, El fun x => ‖iteratedFDeriv ℝ i f x‖) : Ge f :=
  ⟨hf, fun k => El.sum _ fun i _ => h i⟩

theorem Ge.add {f g : Z → G} (hf : Ge f) (hg : Ge g) : Ge fun x => f x + g x :=
  ⟨hf.1.add hg.1, fun k => ((hf.2 k).add (hg.2 k)).mono fun x => by
    rw [abs_of_nonneg (dn_nonneg _ _ _)]
    exact (dn_add hf.1 hg.1 k x).trans (le_abs_self _)⟩

theorem Ge.mul {f g : Z → ℝ} (hf : Ge f) (hg : Ge g) : Ge fun x => f x * g x :=
  ⟨hf.1.mul hg.1, fun k => ((El.const ((k + 1) * 2 ^ k)).mul ((hf.2 k).mul (hg.2 k))).mono fun x => by
    rw [abs_of_nonneg (dn_nonneg _ _ _)]
    exact (dn_mul hf.1 hg.1 k x).trans (le_abs_self _)⟩

/-- Functions of temperate growth. -/
theorem Ge.of_temp {f : Z → G} (h : f.HasTemperateGrowth) : Ge f := Ge.of_iter h.1 fun i => by
  obtain ⟨k, C, hC⟩ := h.2 i
  refine ((El.const C).mul (((El.const 1).add El.norm).pow k)).mono fun x => ?_
  rw [abs_norm]
  exact (hC x).trans (le_abs_self _)

theorem Ge.const (c : G) : Ge fun _ : Z => c := Ge.of_temp (.const c)

/-- Composition, if the derivatives of `g` at the point `f x` grow at most exponentially in `x`. -/
theorem Ge.comp {g : G → H} {f : Z → G} (hg : ContDiff ℝ ∞ g) (hf : Ge f) (h : ∀ i, El fun x => ‖iteratedFDeriv ℝ i g (f x)‖) :
    Ge fun x => g (f x) := by
  refine Ge.of_iter (hg.comp hf.1) fun n => ?_
  have h1 : El fun x => dn n g (f x) := El.sum _ fun i _ => h i
  refine (((El.const (n ! : ℝ)).mul h1).mul (((El.const 1).add (hf.2 n)).pow n)).mono fun x => ?_
  have h2 := dn_nonneg n f x
  have h3 := norm_iteratedFDeriv_comp_le hg hf.1 (n := n) (mod_cast le_top) x (C := dn n g (f x)) (D := 1 + dn n f x)
    (fun i hi => le_dn hi g (f x)) fun i h1 hi => (le_dn hi f x).trans
      ((by linarith : dn n f x ≤ 1 + dn n f x).trans (le_self_pow₀ (by linarith) (by omega)))
  rw [abs_norm]
  exact h3.trans (le_abs_self _)

/-- Composition with a function of temperate growth. -/
theorem Ge.temp {g : G → H} (hg : g.HasTemperateGrowth) {f : Z → G} (hf : Ge f) : Ge fun x => g (f x) := by
  refine Ge.comp hg.1 hf fun i => ?_
  obtain ⟨k, C, hC⟩ := hg.2 i
  have h0 : El fun x => ‖f x‖ := by simpa only [norm_iteratedFDeriv_zero] using hf.iter 0
  refine ((El.const C).mul (((El.const 1).add h0).pow k)).mono fun x => ?_
  rw [abs_norm]
  exact (hC (f x)).trans (le_abs_self _)

/-- Composition with a linear map. -/
theorem Ge.lin {f : G → H} (hf : Ge f) (T : Z →L[ℝ] G) : Ge fun x => f (T x) :=
  Ge.comp hf.1 (Ge.of_temp T.hasTemperateGrowth) fun i => by
    obtain ⟨C, C0, hC⟩ := hf.iter i
    refine El.of (b := C * ‖T‖) C0 fun x => (hC (T x)).trans ?_
    rw [mul_assoc]
    gcongr
    exact T.le_opNorm x

theorem Ge.sum {ι : Type*} (s : Finset ι) {f : ι → Z → G} (h : ∀ i ∈ s, Ge (f i)) : Ge fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Ge.const (Z := Z) (0 : G)
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self i s)).add (ih fun j hj => h j (mem_insert_of_mem hj))

/-- **Exponentials of linear functions.** -/
theorem Ge.exp (T : Z →L[ℝ] ℝ) : Ge fun x => Real.exp (T x) := by
  refine Ge.comp contDiff_exp (Ge.of_temp T.hasTemperateGrowth) fun i => El.of (a := 1) (b := ‖T‖) zero_le_one fun x => ?_
  rw [abs_norm, norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, iter_deriv_exp, norm_eq_abs, abs_exp, one_mul]
  exact exp_le_exp.mpr ((le_abs_self _).trans (T.le_opNorm x))

end smooth

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The gradient of a function in the class. -/
theorem Ge.gradient [CompleteSpace E] {f : E → ℝ} (hf : Ge f) : Ge (gradient f) := by
  have h1 : Ge (fderiv ℝ f) := Ge.of_iter (hf.1.fderiv_right (by simp)) fun i => by
    simpa only [norm_iteratedFDeriv_fderiv] using hf.iter (i + 1)
  let T : StrongDual ℝ E →L[ℝ] E := LinearMap.mkContinuous
    { toFun := (toDual ℝ E).symm, map_add' := map_add _, map_smul' := fun r y => by simp } 1 fun y => by simp
  exact Ge.temp T.hasTemperateGrowth h1

variable {S : Type*}

/-- **The score of the data point** `s`, which is drawn with the probability `w s`. The part `R` of the prior enters with the weight
one and the loss `ℓ s` of the data point with the weight `1 / w s`. -/
noncomputable def score [CompleteSpace E] (R : E → ℝ) (ℓ : S → E → ℝ) (w : S → ℝ) (s : S) (x : E) : E :=
  -gradient R x - (w s)⁻¹ • gradient (ℓ s) x

theorem Ge.score [CompleteSpace E] {R : E → ℝ} {ℓ : S → E → ℝ} (hR : Ge R) (hℓ : ∀ s, Ge (ℓ s)) (w : S → ℝ) (s : S) :
    Ge (score R ℓ w s) := by
  have a := (Ge.temp ((-1 : ℝ) • ContinuousLinearMap.id ℝ E).hasTemperateGrowth hR.gradient).add
    (Ge.temp ((-(w s)⁻¹) • ContinuousLinearMap.id ℝ E).hasTemperateGrowth (hℓ s).gradient)
  refine (congrArg Ge ?_).mp a
  funext x
  simp [MdlRunGrow.score, sub_eq_add_neg]

variable [FiniteDimensional ℝ E] [Fintype S] {L R : E → ℝ} {F : E → E} {ℓ : S → E → ℝ} {w : S → ℝ} {c : ℝ}

/-- The scores of the data points of a model. -/
theorem split (h : Model L F) (hL : ∀ x, L x = c + ∑ s, ℓ s x + R x) (hℓ : ∀ s, Sm L (ℓ s)) (w0 : ∀ s, 0 < w s)
    (w1 : ∑ s, w s = 1) : Split L F w (score R ℓ w) :=
  have H := scores h hL hℓ w0 w1
  ⟨h, fun s => (w0 s).le, w1, H.1, fun s => (H.2 s).1, fun s => (H.2 s).2⟩

universe v

section works

variable [MeasurableSpace E] [BorelSpace E] {J : Type*} [Fintype J] [DecidableEq J] [MeasurableSpace (J → S)]
  [MeasurableSingletonClass ((J → S) × (J → S))] {ν : Measure ((J → S) × (J → S))} [IsProbabilityMeasure ν]
  {ρ C γ κ K : ℝ}

/-- **Algorithm 2 with the explicit check**, for a model that grows at least quadratically, if the derivatives of the scores of the data
points grow at most exponentially. -/
theorem models_ge {g : S → E → E} (P : Split L F w g) (eg : ∀ s, Ge (g s)) (ρ0 : 0 < ρ) (low : ∀ x, ρ * ‖x‖ ^ 2 ≤ L x + C)
    (hN : 2 ≤ Fintype.card J) (hν : ∀ b, ν.real {b} = pp (pr w) b) (γ0 : 0 < γ) (κ0 : 0 < κ) (K0 : 0 < K) (z₀ : E × E) :
    Works.{v} L (fun x => ‖x‖ ^ 2) w g ν γ κ (radius K) z₀ := by
  choose A A0 hA using fun s => (eg s).2 1
  have A1 : ∀ s, A s ≤ ∑ s, A s := fun s => single_le_sum (fun i _ => A0 i) (mem_univ s)
  have B : ∀ s x, dn 1 (g s) x ≤ (∑ s, A s) * exp ((∑ s, A s) * ‖x‖) := fun s x =>
    ((le_abs_self _).trans (hA s x)).trans (mul_le_mul (A1 s) (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (A1 s) (norm_nonneg x)))
      (exp_pos _).le (sum_nonneg fun s _ => A0 s))
  refine MdlRun.models (G := ∑ s, A s) P ρ0 (C := C) (fun x => by linarith [low x]) (sum_nonneg fun s _ => A0 s) (fun s x => ?_)
    (fun s x => ?_) hN hν γ0 κ0 K0 z₀
  · refine le_trans (le_of_eq ?_) ((le_dn (zero_le_one) (g s) x).trans (B s x))
    rw [norm_iteratedFDeriv_zero]
  · refine le_trans (le_of_eq ?_) ((le_dn le_rfl (g s) x).trans (B s x))
    rw [norm_iteratedFDeriv_one]

/-- **Algorithm 2 for posteriors.** The potential is `L = c + ∑ s, ℓ s + R` with the losses `ℓ s` of the data points and the part `R`
of the prior. It is a model, it grows at least quadratically, the losses have slow derivatives relative to `L`, and the derivatives of
the losses and of `R` grow at most exponentially. The algorithm draws the data point `s` with the probability `w s > 0`. Then the
algorithm with the check `|x|² + |v|² ≤ K log (1 / h) ^ (3 / 2)` has all properties in `MdlRunMain.Works`. -/
theorem posterior (h : Model L F) (hL : ∀ x, L x = c + ∑ s, ℓ s x + R x) (hℓ : ∀ s, Sm L (ℓ s)) (eR : Ge R) (eℓ : ∀ s, Ge (ℓ s))
    (ρ0 : 0 < ρ) (low : ∀ x, ρ * ‖x‖ ^ 2 ≤ L x + C) (w0 : ∀ s, 0 < w s) (w1 : ∑ s, w s = 1)
    (hN : 2 ≤ Fintype.card J) (hν : ∀ b, ν.real {b} = pp (pr w) b) (γ0 : 0 < γ) (κ0 : 0 < κ) (K0 : 0 < K) (z₀ : E × E) :
    Works.{v} L (fun x => ‖x‖ ^ 2) w (score R ℓ w) ν γ κ (radius K) z₀ :=
  models_ge (split h hL hℓ w0 w1) (fun s => eR.score eℓ w s) ρ0 low hN hν γ0 κ0 K0 z₀

end works

end RTS.MdlRunGrow
