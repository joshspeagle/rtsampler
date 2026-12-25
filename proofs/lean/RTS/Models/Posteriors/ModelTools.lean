import RTS.Models.PoissonModels.ModelDefs

/-!
# Tools for models: slow functions, and four facts that give `MdlDefs.Model`

The modules `MdlNet*` and `MdlHier*` show that the posteriors of generalized linear models, hierarchical models and fully connected
networks belong to the class `MdlDefs.Model`.
* `Sl V u`: the function `u` grows more slowly than `exp (θ V)` for every `θ > 0`.
* `Sm V f`: the map `f` is smooth, and all its derivatives are of this kind. The class is closed under sums, products,
  composition with maps of temperate growth and, under a condition on the size, with the exponential function.
* `model_of`: a potential is a model with the field `F` if `|F x|² ≤ ⟪x, F x⟫`, if `⟪x, F x⟫` tends to infinity, and if
  the derivative of the potential along `F` is at least `c ⟪x, F x⟫ - C`.
-/

open Real Finset Filter Topology
open scoped RealInnerProductSpace ContDiff Nat

namespace RTS.MdlNetBase

open DerivNorm MdlDefs

section slow
variable {Z : Type*} {V u w : Z → ℝ}

/-- `u` grows more slowly than every exponential of `V`. -/
def Sl (V u : Z → ℝ) : Prop := ∀ θ : ℝ, 0 < θ → ∃ A, 0 ≤ A ∧ ∀ x, |u x| ≤ A * exp (θ * V x)

theorem Sl.mono (h : Sl V w) (hu : ∀ x, |u x| ≤ |w x|) : Sl V u := fun θ hθ => by
  obtain ⟨A, A0, hA⟩ := h θ hθ
  exact ⟨A, A0, fun x => (hu x).trans (hA x)⟩

theorem Sl.add (hu : Sl V u) (hw : Sl V w) : Sl V fun x => u x + w x := fun θ hθ => by
  obtain ⟨A, A0, hA⟩ := hu θ hθ
  obtain ⟨B, B0, hB⟩ := hw θ hθ
  exact ⟨A + B, by positivity, fun x => (abs_add_le _ _).trans (by linarith [hA x, hB x])⟩

theorem Sl.mul (hu : Sl V u) (hw : Sl V w) : Sl V fun x => u x * w x := fun θ hθ => by
  obtain ⟨A, A0, hA⟩ := hu (θ / 2) (by positivity)
  obtain ⟨B, B0, hB⟩ := hw (θ / 2) (by positivity)
  refine ⟨A * B, by positivity, fun x => ?_⟩
  rw [abs_mul]
  refine (mul_le_mul (hA x) (hB x) (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
  rw [show θ * V x = θ / 2 * V x + θ / 2 * V x by ring, exp_add]
  ring

theorem Sl.const (hV : ∀ x, 0 ≤ V x) (c : ℝ) : Sl V fun _ => c := fun θ hθ =>
  ⟨|c|, abs_nonneg _, fun x => le_mul_of_one_le_right (abs_nonneg _) (one_le_exp (by have := hV x; positivity))⟩

theorem Sl.pow (hV : ∀ x, 0 ≤ V x) (hu : Sl V u) (n : ℕ) : Sl V fun x => u x ^ n := by
  induction n with
  | zero => simpa using Sl.const hV 1
  | succ n ih => simpa only [pow_succ] using ih.mul hu

theorem Sl.sum {ι : Type*} (s : Finset ι) (hV : ∀ x, 0 ≤ V x) {u : ι → Z → ℝ} (h : ∀ i ∈ s, Sl V (u i)) :
    Sl V fun x => ∑ i ∈ s, u i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Sl.const hV 0
  | insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

/-- `V` itself is slow. -/
theorem Sl.self (hV : ∀ x, 0 ≤ V x) : Sl V V := fun θ hθ => ⟨θ⁻¹, by positivity, fun x => by
  rw [abs_of_nonneg (hV x), inv_mul_eq_div, le_div_iff₀ hθ]
  linarith [add_one_le_exp (θ * V x)]⟩

/-- An exponential is slow if its exponent is below `θ V + C` for every `θ > 0`. -/
theorem Sl.exp (h : ∀ θ : ℝ, 0 < θ → ∃ C, ∀ x, u x ≤ θ * V x + C) : Sl V fun x => exp (u x) := fun θ hθ => by
  obtain ⟨C, hC⟩ := h θ hθ
  refine ⟨Real.exp C, (exp_pos _).le, fun x => ?_⟩
  rw [abs_of_pos (exp_pos _), ← exp_add]
  exact exp_le_exp.2 (by linarith [hC x])

/-- A function whose square is at most a multiple of `V + C` is slow. -/
theorem Sl.of_sq (hV : ∀ x, 0 ≤ V x) {c C : ℝ} (c0 : 0 < c) (h : ∀ x, c * u x ^ 2 ≤ V x + C) : Sl V u := by
  refine (((Sl.self hV).add (Sl.const hV (C + c))).mul (Sl.const hV c⁻¹)).mono fun x => ?_
  have h1 := h x
  have h2 : |u x| ≤ u x ^ 2 + 1 := by nlinarith [sq_abs (u x), sq_nonneg (|u x| - 1), abs_nonneg (u x)]
  refine h2.trans ((le_of_eq ?_).trans ((mul_le_mul_of_nonneg_right (show c * u x ^ 2 + c ≤ V x + (C + c) by linarith)
    (inv_pos.2 c0).le).trans (le_abs_self _)))
  field_simp

/-- The exponential of such a function is slow. -/
theorem Sl.exp_of_sq {c C : ℝ} (c0 : 0 < c) (h : ∀ x, c * u x ^ 2 ≤ V x + C) (k : ℝ) : Sl V fun x => Real.exp (k * u x) :=
  Sl.exp fun θ hθ => ⟨θ * C + k ^ 2 / (4 * θ * c), fun x => by
    have h1 := mul_le_mul_of_nonneg_left (h x) hθ.le
    have h2 : k * u x ≤ θ * (c * u x ^ 2) + k ^ 2 / (4 * θ * c) := by
      have h3 : θ * (c * u x ^ 2) + k ^ 2 / (4 * θ * c) - k * u x = (2 * θ * c * u x - k) ^ 2 / (4 * θ * c) := by
        field_simp; ring
      have h4 : 0 ≤ (2 * θ * c * u x - k) ^ 2 / (4 * θ * c) := by positivity
      linarith
    linarith⟩

end slow

section smooth
variable {Z G H : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H] {V : Z → ℝ}

/-- `f` is smooth, and its derivatives of all orders grow more slowly than every exponential of `V`. -/
def Sm (V : Z → ℝ) (f : Z → G) : Prop := ContDiff ℝ ∞ f ∧ ∀ k, Sl V (dn k f)

theorem Sm.norm {f : Z → G} (hf : Sm V f) : Sl V fun x => ‖f x‖ := (hf.2 0).mono fun x => by
  rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (dn_nonneg _ _ _)]
  exact norm_le_dn 0 f x

theorem Sm.iter {f : Z → G} (hf : Sm V f) (i : ℕ) : Sl V fun x => ‖iteratedFDeriv ℝ i f x‖ := (hf.2 i).mono fun x => by
  rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (dn_nonneg _ _ _)]
  exact le_dn le_rfl f x

theorem Sm.of_iter (hV : ∀ x, 0 ≤ V x) {f : Z → G} (hf : ContDiff ℝ ∞ f) (h : ∀ i, Sl V fun x => ‖iteratedFDeriv ℝ i f x‖) :
    Sm V f := ⟨hf, fun k => Sl.sum _ hV fun i _ => h i⟩

theorem Sm.add {f g : Z → G} (hf : Sm V f) (hg : Sm V g) : Sm V fun x => f x + g x :=
  ⟨hf.1.add hg.1, fun k => ((hf.2 k).add (hg.2 k)).mono fun x => by
    rw [abs_of_nonneg (dn_nonneg _ _ _), abs_of_nonneg (add_nonneg (dn_nonneg _ _ _) (dn_nonneg _ _ _))]
    exact dn_add hf.1 hg.1 k x⟩

theorem Sm.mul (hV : ∀ x, 0 ≤ V x) {f g : Z → ℝ} (hf : Sm V f) (hg : Sm V g) : Sm V fun x => f x * g x :=
  ⟨hf.1.mul hg.1, fun k => ((Sl.const hV ((k + 1) * 2 ^ k)).mul ((hf.2 k).mul (hg.2 k))).mono fun x => by
    rw [abs_of_nonneg (dn_nonneg _ _ _)]
    exact (dn_mul hf.1 hg.1 k x).trans (le_abs_self _)⟩

/-- **Composition.** `g ∘ f` is slow if `f` is and if the derivatives of `g` at the point `f x` are slow. -/
theorem Sm.comp (hV : ∀ x, 0 ≤ V x) {g : G → H} {f : Z → G} (hg : ContDiff ℝ ∞ g) (hf : Sm V f)
    (h : ∀ i, Sl V fun x => ‖iteratedFDeriv ℝ i g (f x)‖) : Sm V fun x => g (f x) := by
  refine Sm.of_iter hV (hg.comp hf.1) fun n => ?_
  have h1 : Sl V fun x => dn n g (f x) := Sl.sum _ hV fun i _ => h i
  refine (((Sl.const hV (n ! : ℝ)).mul h1).mul (((Sl.const hV 1).add (hf.2 n)).pow hV n)).mono fun x => ?_
  have h2 := dn_nonneg n f x
  have h3 := norm_iteratedFDeriv_comp_le hg hf.1 (n := n) (mod_cast le_top) x (C := dn n g (f x)) (D := 1 + dn n f x)
    (fun i hi => le_dn hi g (f x)) fun i h1 hi => (le_dn hi f x).trans
      ((by linarith : dn n f x ≤ 1 + dn n f x).trans (le_self_pow₀ (by linarith) (by omega)))
  rw [abs_of_nonneg (norm_nonneg _)]
  exact h3.trans (le_abs_self _)

/-- Composition with a map of temperate growth. -/
theorem Sm.temp (hV : ∀ x, 0 ≤ V x) {g : G → H} (hg : g.HasTemperateGrowth) {f : Z → G} (hf : Sm V f) :
    Sm V fun x => g (f x) := by
  refine Sm.comp hV hg.1 hf fun i => ?_
  obtain ⟨k, C, hC⟩ := hg.2 i
  refine ((Sl.const hV C).mul (((Sl.const hV 1).add hf.norm).pow hV k)).mono fun x => ?_
  rw [abs_of_nonneg (norm_nonneg _)]
  exact (hC (f x)).trans (le_abs_self _)

theorem Sm.clm (hV : ∀ x, 0 ≤ V x) (T : G →L[ℝ] H) {f : Z → G} (hf : Sm V f) : Sm V fun x => T (f x) :=
  Sm.temp hV T.hasTemperateGrowth hf

theorem Sm.const (hV : ∀ x, 0 ≤ V x) (c : G) : Sm V fun _ : Z => c :=
  Sm.of_iter hV contDiff_const fun i => by
    rcases i with _ | i
    · simpa using Sl.const hV ‖c‖
    · simpa [iteratedFDeriv_const_of_ne (𝕜 := ℝ) (E := Z) (Nat.succ_ne_zero i) c] using Sl.const hV 0

theorem Sm.sum {ι : Type*} (s : Finset ι) (hV : ∀ x, 0 ≤ V x) {f : ι → Z → G} (h : ∀ i ∈ s, Sm V (f i)) :
    Sm V fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Sm.const hV (0 : G)
  | insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

/-- A map into a finite product is slow if its components are. -/
theorem Sm.pi {ι : Type*} [Fintype ι] (hV : ∀ x, 0 ≤ V x) {f : Z → ι → ℝ} (h : ∀ i, Sm V fun x => f x i) : Sm V f := by
  classical
  have h1 := Sm.sum univ hV fun i _ => (h i).clm hV (ContinuousLinearMap.single ℝ (fun _ : ι => ℝ) i)
  have e : (fun x => ∑ i, ContinuousLinearMap.single ℝ (fun _ : ι => ℝ) i (f x i)) = f := by
    funext x j
    simp [Finset.sum_apply, Pi.single_apply]
  rwa [e] at h1

/-- Continuous linear maps are slow if the distance from the origin is. -/
theorem Sm.lin (hV : ∀ x, 0 ≤ V x) (hn : Sl V fun x : Z => ‖x‖) (T : Z →L[ℝ] G) : Sm V fun x => T x :=
  ⟨T.contDiff, fun k => ((Sl.const hV ‖T‖).mul ((Sl.const hV 1).add hn)).mono fun x => by
    rw [abs_of_nonneg (dn_nonneg _ _ _)]
    exact (dn_linear T k x).trans (le_abs_self _)⟩

/-- The exponential of a slow function, if its values are slow. -/
theorem Sm.exp (hV : ∀ x, 0 ≤ V x) {f : Z → ℝ} (hf : Sm V f) (h : Sl V fun x => Real.exp (f x)) :
    Sm V fun x => Real.exp (f x) :=
  Sm.comp hV contDiff_exp hf fun i => by
    simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, iter_deriv_exp, norm_eq_abs, abs_exp] using h

end smooth

section model
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A function tends to infinity if its sublevel sets are bounded. -/
theorem tendsto_of_sublevel [FiniteDimensional ℝ E] {f : E → ℝ} (h : ∀ K, ∃ R, ∀ x, f x ≤ K → ‖x‖ ≤ R) :
    Tendsto f (cocompact E) atTop := by
  haveI : ProperSpace E := FiniteDimensional.proper_real E
  refine tendsto_atTop.2 fun K => ?_
  obtain ⟨R, hR⟩ := h K
  filter_upwards [(tendsto_norm_cocompact_atTop (E := E)).eventually_gt_atTop R] with x hx
  by_contra hc
  exact absurd (hR x (not_le.1 hc).le) (not_le.2 hx)

/-- **Four facts that make a model.** The potential `L ≥ 1` is smooth with slow derivatives and grows at least quadratically.
The field `F` is Lipschitz with `|F x|² ≤ ⟪x, F x⟫`, the function `⟪x, F x⟫` tends to infinity, and the derivative of `L`
along `F` is at least `c ⟪x, F x⟫ - C`. -/
theorem model_of [FiniteDimensional ℝ E] {L : E → ℝ} {F : E → E} (sm : Sm L L) (one : ∀ x, 1 ≤ L x) {c C : ℝ} (c0 : 0 < c)
    (low : ∀ x, c * ‖x‖ ^ 2 ≤ L x + C) (lip : ∃ ℓ : ℝ, ∀ x y, ‖F x - F y‖ ≤ ℓ * ‖x - y‖)
    (size : ∀ x, ‖F x‖ ^ 2 ≤ ⟪x, F x⟫) (grow : ∀ K, ∃ R, ∀ x, ⟪x, F x⟫ ≤ K → ‖x‖ ≤ R)
    (desc : ∀ x, c * ⟪x, F x⟫ ≤ fderiv ℝ L x (F x) + C) : Model L F := by
  have hV : ∀ x, 0 ≤ L x := fun x => zero_le_one.trans (one x)
  have nF : ∀ x, ‖F x‖ ≤ ‖x‖ := fun x => by
    by_contra h
    rw [not_le] at h
    have h1 := (size x).trans (real_inner_le_norm x (F x))
    nlinarith [norm_nonneg x, norm_nonneg (F x)]
  refine ⟨sm.1, one, fun i θ hθ => ?_, fun θ hθ => ?_, lip, ⟨(1 + |C|) / c, fun x => ?_⟩, ⟨c / 2, by positivity, ?_⟩,
    ⟨1 / 2, by norm_num, ?_⟩⟩
  · obtain ⟨A, -, hA⟩ := sm.iter i θ hθ
    exact ⟨A, fun x => (le_abs_self _).trans (hA x)⟩
  · obtain ⟨A, -, hA⟩ := Sl.of_sq hV (u := fun x : E => ‖x‖) c0 low θ hθ
    exact ⟨A, fun x => (le_abs_self _).trans (hA x)⟩
  · have h1 := pow_le_pow_left₀ (norm_nonneg _) (nF x) 2
    have h2 := low x
    have h3 : |C| ≤ |C| * L x := le_mul_of_one_le_right (abs_nonneg _) (one x)
    rw [div_mul_eq_mul_div, le_div_iff₀ c0]
    nlinarith [le_abs_self C]
  · have h1 : Tendsto (fun x => c / 2 * ⟪x, F x⟫ - C) (cocompact E) atTop :=
      tendsto_atTop_add_const_right _ _ ((tendsto_of_sublevel grow).const_mul_atTop (by positivity))
    refine tendsto_atTop_mono (fun x => ?_) h1
    nlinarith [desc x, size x]
  · refine tendsto_atTop_mono (fun x => ?_) ((tendsto_of_sublevel grow).const_mul_atTop (show (0 : ℝ) < 1 / 2 by norm_num))
    linarith [size x]

end model

end RTS.MdlNetBase
