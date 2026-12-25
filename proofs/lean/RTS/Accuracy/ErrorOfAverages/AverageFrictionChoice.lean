import RTS.Accuracy.TwoSided.TwoSidedValue

/-!
# The friction and the error of averages (paper: `thm:averages`, `prop:two-sided`)

The leading term of the squared error of an average over the time `T` is `2 γ E |∇_v φ|² / T`. With `V = E_π |∇ψ|²` and
`H = E_π |∇²ψ|²`:
* `lead_two`: `2 γ V ≤ 2 γ E |∇_v φ|² ≤ 2 γ V + 2 H / γ`.
* `choice_min`: the upper bound is smallest at `g = (H / V)^(1/2)`, and its value there is `4 (V H)^(1/2)`.
* `choice_sq`: `g² ≤ Var f / V - η ≤ E_π |∇f|² / Var f - η`.
* `choice_ratio`: `E |∇_v φ|² ≤ (1 + (R - η) / γ²) V` with `R = E_π |∇f|² / Var f`.
* `choice_large`: every friction above `2 g` gives a larger leading term than `g`.
* `value_choice`, `value_large`: the same with `V(f)` as a supremum and `Var f - η V(f)` in the place of `H`. These versions hold for
  every `f` in the class.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.DuoChoice

open StepExpansion ExplGrad HypoBoch HypoSize DuoSpace DuoValue
open ChainGenerator (gen)

/-- **The friction that minimizes the upper bound.** -/
theorem choice_min {V H : ℝ} (V0 : 0 < V) (H0 : 0 < H) : (∀ γ, 0 < γ → 4 * √(V * H) ≤ 2 * γ * V + 2 * H / γ) ∧
    2 * √(H / V) * V + 2 * H / √(H / V) = 4 * √(V * H) := by
  have a0 : 0 < √V := sqrt_pos.mpr V0
  have b0 : 0 < √H := sqrt_pos.mpr H0
  have a2 : √V ^ 2 = V := sq_sqrt V0.le
  have b2 : √H ^ 2 = H := sq_sqrt H0.le
  constructor
  · intro γ γ0
    rw [sqrt_mul V0.le]
    have k : 2 * γ * V + 2 * H / γ - 4 * (√V * √H) = 2 * (γ * √V - √H) ^ 2 / γ := by
      nth_rewrite 1 [← a2]; nth_rewrite 1 [← b2]; field_simp; ring
    have : 0 ≤ 2 * (γ * √V - √H) ^ 2 / γ := by positivity
    linarith
  · rw [sqrt_mul V0.le, sqrt_div H0.le]
    nth_rewrite 2 [← a2]; nth_rewrite 2 [← b2]; field_simp; ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {U : E → ℝ} {s : E → E} {η lam γ g : ℝ} {φ φ' : E × E → ℝ} {f ψ : E → ℝ} {c c' : ℝ}

/-- **The leading term of the error of averages between two bounds**, at every friction. -/
theorem lead_two (T : Target U s η lam) (γ0 : 0 < γ) (h : Test (fun z : E × E => ‖z‖ ^ 2) {0} φ)
    (e : ∀ z, gen s γ φ z = f z.1 - c) (t : Test (fun z : E × E => ‖z‖ ^ 2) {0} fun z : E × E => ψ z.1)
    (l : ∀ x, OverStep.gen s ψ x = f x - c) :
    2 * γ * ∫ x, ‖fderiv ℝ ψ x‖ ^ 2 ∂(volume.tilted fun x => -U x) ≤
        2 * γ * ∫ z, ‖gv φ z‖ ^ 2 ∂(volume.tilted fun x => -U x).prod (stdGaussian E) ∧
      2 * γ * ∫ z, ‖gv φ z‖ ^ 2 ∂(volume.tilted fun x => -U x).prod (stdGaussian E) ≤
        2 * γ * ∫ x, ‖fderiv ℝ ψ x‖ ^ 2 ∂(volume.tilted fun x => -U x) +
          2 * (∫ x, hs2 ψ x ∂(volume.tilted fun x => -U x)) / γ := by
  obtain ⟨a, b, -⟩ := two_sided T γ0 h e t l
  refine ⟨by gcongr, ?_⟩
  calc _ ≤ 2 * γ * (∫ x, ‖fderiv ℝ ψ x‖ ^ 2 ∂(volume.tilted fun x => -U x) +
        (∫ x, hs2 ψ x ∂(volume.tilted fun x => -U x)) / γ ^ 2) := by gcongr
    _ = _ := by field_simp

/-- **The size of the friction that minimizes the upper bound.** Its square is at most `Var f / V - η`, and this is at most
`E_π |∇f|² / Var f - η`. -/
theorem choice_sq (T : Target U s η lam) (t : Test (fun z : E × E => ‖z‖ ^ 2) {0} fun z : E × E => ψ z.1)
    (l : ∀ x, OverStep.gen s ψ x = f x - c) (tf : Test (fun z : E × E => ‖z‖ ^ 2) {0} fun z : E × E => f z.1)
    (F0 : 0 < ∫ x, (f x - ∫ y, f y ∂volume.tilted fun x => -U x) ^ 2 ∂(volume.tilted fun x => -U x)) :
    0 < ∫ x, ‖fderiv ℝ ψ x‖ ^ 2 ∂(volume.tilted fun x => -U x) ∧
    (∫ x, hs2 ψ x ∂(volume.tilted fun x => -U x)) / ∫ x, ‖fderiv ℝ ψ x‖ ^ 2 ∂(volume.tilted fun x => -U x) ≤
      (∫ x, (f x - ∫ y, f y ∂volume.tilted fun x => -U x) ^ 2 ∂(volume.tilted fun x => -U x)) /
        (∫ x, ‖fderiv ℝ ψ x‖ ^ 2 ∂(volume.tilted fun x => -U x)) - η ∧
    (∫ x, (f x - ∫ y, f y ∂volume.tilted fun x => -U x) ^ 2 ∂(volume.tilted fun x => -U x)) /
        (∫ x, ‖fderiv ℝ ψ x‖ ^ 2 ∂(volume.tilted fun x => -U x)) - η ≤
      (∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂(volume.tilted fun x => -U x)) /
        (∫ x, (f x - ∫ y, f y ∂volume.tilted fun x => -U x) ^ 2 ∂(volume.tilted fun x => -U x)) - η := by
  -- any friction gives the bound for the second derivatives, so take a solution at friction one
  obtain ⟨S, hs⟩ := T.force
  obtain ⟨α, ζ, α0, inw⟩ := T.inward
  obtain ⟨φ, tφ, e⟩ := MinibatchInstances.poisson_space one_pos T.smooth T.grad hs α0 inw _ tf
  have e' : ∀ z, gen s 1 φ z = f z.1 - c := fun z => by
    rw [e, mean_fst (setting T).1 f, mean_right T t l]
  obtain ⟨-, -, hH, -⟩ := two_sided T one_pos tφ e' t l
  obtain ⟨-, mx⟩ := dual_max T t l
  have k := mx f tf
  have q : ∫ x, (f x - c) * f x ∂(volume.tilted fun x => -U x) =
      ∫ x, (f x - ∫ y, f y ∂volume.tilted fun x => -U x) ^ 2 ∂(volume.tilted fun x => -U x) := by
    have P := (setting T).1
    have := P.prob
    have V0 := (ExplSize.quadN (E := E)).nonneg
    have mf := int1 P tf.1
    have cf := mean_right T t l
    have i1 : Integrable (fun x => (f x - c) * f x) (volume.tilted fun x => -U x) :=
      int1 P (F := fun x => (f x - c) * f x) (SC_mul V0 (tf.1.add (SC.const V0 (-c))) tf.1)
    have i2 : Integrable (fun x => (f x - c) * c) (volume.tilted fun x => -U x) := (mf.sub (integrable_const c)).mul_const c
    have r : ∀ x, (f x - c) ^ 2 = (f x - c) * f x - (f x - c) * c := fun x => by ring
    simp only [cf, r]
    rw [integral_sub i1 i2, integral_mul_const, integral_sub mf (integrable_const _), cf]
    simp
  rw [q] at k
  obtain ⟨F, hF⟩ : ∃ F, F = ∫ x, (f x - ∫ y, f y ∂volume.tilted fun x => -U x) ^ 2 ∂(volume.tilted fun x => -U x) := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = ∫ x, ‖fderiv ℝ ψ x‖ ^ 2 ∂(volume.tilted fun x => -U x) := ⟨_, rfl⟩
  have Vn : 0 ≤ V := by rw [hV]; exact integral_nonneg fun _ => by positivity
  rw [← hF] at F0 k hH
  rw [← hV] at k hH
  rw [← hF, ← hV]
  have V0 : 0 < V := by
    rcases Vn.eq_or_lt with a | a
    · rw [← a, zero_mul] at k; nlinarith
    · exact a
  refine ⟨V0, ?_, ?_⟩
  · rw [div_le_iff₀ V0, sub_mul, div_mul_cancel₀ _ V0.ne']; exact hH
  · have : F / V ≤ (∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂(volume.tilted fun x => -U x)) / F := by
      rw [div_le_div_iff₀ V0 F0]; linarith
    linarith

/-- **The ratio to the lower bound.** With `R = E_π |∇f|² / Var f` one has `E |∇_v φ|² ≤ (1 + (R - η) / γ²) V`. -/
theorem choice_ratio (T : Target U s η lam) (γ0 : 0 < γ) (h : Test (fun z : E × E => ‖z‖ ^ 2) {0} φ)
    (e : ∀ z, gen s γ φ z = f z.1 - c) (t : Test (fun z : E × E => ‖z‖ ^ 2) {0} fun z : E × E => ψ z.1)
    (l : ∀ x, OverStep.gen s ψ x = f x - c) (tf : Test (fun z : E × E => ‖z‖ ^ 2) {0} fun z : E × E => f z.1)
    (F0 : 0 < ∫ x, (f x - ∫ y, f y ∂volume.tilted fun x => -U x) ^ 2 ∂(volume.tilted fun x => -U x)) :
    ∫ z, ‖gv φ z‖ ^ 2 ∂(volume.tilted fun x => -U x).prod (stdGaussian E) ≤
      (1 + ((∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂(volume.tilted fun x => -U x)) /
          (∫ x, (f x - ∫ y, f y ∂volume.tilted fun x => -U x) ^ 2 ∂(volume.tilted fun x => -U x)) - η) / γ ^ 2) *
        ∫ x, ‖fderiv ℝ ψ x‖ ^ 2 ∂(volume.tilted fun x => -U x) := by
  obtain ⟨-, b, -⟩ := two_sided T γ0 h e t l
  obtain ⟨V0, k1, k2⟩ := choice_sq T t l tf F0
  have k := (div_le_iff₀ V0).mp (k1.trans k2)
  refine b.trans ?_
  rw [add_mul, one_mul, div_mul_eq_mul_div]
  gcongr

/-- **A large friction is worse.** Let `g² V = H`, so that `g` minimizes the upper bound. Every friction `γ > 2 g` has a larger leading
term than `g`. -/
theorem choice_large (T : Target U s η lam) (g0 : 0 < g) (hg : 2 * g < γ)
    (h : Test (fun z : E × E => ‖z‖ ^ 2) {0} φ) (e : ∀ z, gen s γ φ z = f z.1 - c)
    (h' : Test (fun z : E × E => ‖z‖ ^ 2) {0} φ') (e' : ∀ z, gen s g φ' z = f z.1 - c)
    (t : Test (fun z : E × E => ‖z‖ ^ 2) {0} fun z : E × E => ψ z.1) (l : ∀ x, OverStep.gen s ψ x = f x - c)
    (V0 : 0 < ∫ x, ‖fderiv ℝ ψ x‖ ^ 2 ∂(volume.tilted fun x => -U x))
    (gH : g ^ 2 * ∫ x, ‖fderiv ℝ ψ x‖ ^ 2 ∂(volume.tilted fun x => -U x) = ∫ x, hs2 ψ x ∂(volume.tilted fun x => -U x)) :
    2 * g * ∫ z, ‖gv φ' z‖ ^ 2 ∂(volume.tilted fun x => -U x).prod (stdGaussian E) <
      2 * γ * ∫ z, ‖gv φ z‖ ^ 2 ∂(volume.tilted fun x => -U x).prod (stdGaussian E) := by
  have γ0 : 0 < γ := by linarith
  have a := (lead_two T γ0 h e t l).1
  have b := (lead_two T g0 h' e' t l).2
  rw [← gH] at b
  have k : 2 * (g ^ 2 * ∫ x, ‖fderiv ℝ ψ x‖ ^ 2 ∂(volume.tilted fun x => -U x)) / g =
      2 * g * ∫ x, ‖fderiv ℝ ψ x‖ ^ 2 ∂(volume.tilted fun x => -U x) := by field_simp
  rw [k] at b
  nlinarith

/-- **The friction that minimizes the upper bound, for every `f` in the class.** Let `V = V(f) > 0` and `g² V = Var f - η V`. The upper bound
`2 γ V + 2 (Var f - η V) / γ` of the leading term is at least `4 g V` for every `γ`, it has this value at `γ = g`, and
`g² ≤ E_π |∇f|² / Var f - η`. -/
theorem value_choice (T : Target U s η lam) (tf : Test (fun z : E × E => ‖z‖ ^ 2) {0} fun z : E × E => f z.1) (V0 : 0 < value U f)
    (g0 : 0 < g) (hg : g ^ 2 * value U f =
      ∫ x, (f x - ∫ y, f y ∂volume.tilted fun x => -U x) ^ 2 ∂(volume.tilted fun x => -U x) - η * value U f) :
    (∀ γ, 0 < γ → 4 * g * value U f ≤ 2 * γ * value U f +
      2 * (∫ x, (f x - ∫ y, f y ∂volume.tilted fun x => -U x) ^ 2 ∂(volume.tilted fun x => -U x) - η * value U f) / γ) ∧
    2 * g * value U f +
      2 * (∫ x, (f x - ∫ y, f y ∂volume.tilted fun x => -U x) ^ 2 ∂(volume.tilted fun x => -U x) - η * value U f) / g = 4 * g * value U f ∧
    g ^ 2 ≤ (∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂(volume.tilted fun x => -U x)) /
      (∫ x, (f x - ∫ y, f y ∂volume.tilted fun x => -U x) ^ 2 ∂(volume.tilted fun x => -U x)) - η := by
  have k1 := var_le_value T tf
  have k2 := value_le_var T tf
  obtain ⟨F, hF⟩ : ∃ F, F = ∫ x, (f x - ∫ y, f y ∂volume.tilted fun x => -U x) ^ 2 ∂(volume.tilted fun x => -U x) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = value U f := ⟨_, rfl⟩
  rw [← hW] at V0
  rw [← hF, ← hW] at k1 k2 hg ⊢
  have F0 : 0 < F := by
    rw [le_div_iff₀ T.pos] at k2
    have := T.pos
    exact lt_of_lt_of_le (by positivity) k2
  rw [← hg]
  refine ⟨fun γ γ0 => ?_, by field_simp; ring, ?_⟩
  · have k : 2 * γ * W + 2 * (g ^ 2 * W) / γ - 4 * g * W = 2 * W * (γ - g) ^ 2 / γ := by field_simp; ring
    have : 0 ≤ 2 * W * (γ - g) ^ 2 / γ := by positivity
    linarith
  · have a : g ^ 2 = F / W - η := by field_simp; linarith
    have b : F / W ≤ (∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂(volume.tilted fun x => -U x)) / F := by
      rw [div_le_div_iff₀ V0 F0]; linarith
    rw [a]; linarith

/-- **A large friction is worse, for every `f` in the class.** With the friction `g` of `value_choice`, every friction `γ > 2 g` has a larger
leading term than `g`. -/
theorem value_large (T : Target U s η lam) (tf : Test (fun z : E × E => ‖z‖ ^ 2) {0} fun z : E × E => f z.1) (V0 : 0 < value U f)
    (g0 : 0 < g) (hg : g ^ 2 * value U f =
      ∫ x, (f x - ∫ y, f y ∂volume.tilted fun x => -U x) ^ 2 ∂(volume.tilted fun x => -U x) - η * value U f) (hγ : 2 * g < γ)
    (h : Test (fun z : E × E => ‖z‖ ^ 2) {0} φ) (e : ∀ z, gen s γ φ z = f z.1 - c)
    (h' : Test (fun z : E × E => ‖z‖ ^ 2) {0} φ') (e' : ∀ z, gen s g φ' z = f z.1 - c') :
    2 * g * ∫ z, ‖gv φ' z‖ ^ 2 ∂(volume.tilted fun x => -U x).prod (stdGaussian E) <
      2 * γ * ∫ z, ‖gv φ z‖ ^ 2 ∂(volume.tilted fun x => -U x).prod (stdGaussian E) := by
  have a := (value_lead T (by linarith) h e tf).1
  have b := (value_lead T g0 h' e' tf).2
  rw [(value_choice T tf V0 g0 hg).2.1] at b
  nlinarith

end RTS.DuoChoice
