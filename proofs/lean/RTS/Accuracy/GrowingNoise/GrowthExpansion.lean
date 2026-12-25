import RTS.Accuracy.GrowingNoise.GrowthKernels
import RTS.Accuracy.GrowingNoise.GrowthBiasFormula

/-!
# The expansion of the step for score noise of linear growth (paper: `thm:minibatch`)

The fields of the step may depend on the step size, and they agree with fixed smooth fields where `h (1 + |z|²)` is small.
Farther out every term is at most a power of `h (1 + |z|²)` times a slow function, so the expansion holds on the whole space.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.GrowExpand

open DerivNorm ChainPoisson StepExpansion CurveTaylor RandomStep StepSplitting SplitStep KineticRefresh RefreshExpansion
    GrowKernel
  GrowTerm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {V : E × E → ℝ} {Γ : Set E}
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {β : Type*} [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]

/-- The fields of a random step. The second-order field may grow like the third power of the first. -/
structure GF (V : E × E → ℝ) (Γ : Set E) (N : Submodule ℝ (E × E)) (A B : β → E × E → E × E) (R : ℝ) : Prop where
  R0 : 0 ≤ R
  scA : ∀ b, SC V (A b)
  scB : ∀ b, SC V (B b)
  invA : ∀ b, ∀ g ∈ Γ, ∀ z : E × E, A b (z + (g, 0)) = A b z
  invB : ∀ b, ∀ g ∈ Γ, ∀ z : E × E, B b (z + (g, 0)) = B b z
  memA : ∀ b z, A b z ∈ N
  memB : ∀ b z, B b z ∈ N
  froz : ∀ b z, ∀ w ∈ N, A b (z + w) = A b z
  sizeA : ∀ b z, ‖A b z‖ ^ 2 ≤ R * (1 + V z)
  sizeB : ∀ b z, ‖B b z‖ ^ 2 ≤ R * (1 + V z) ^ 3

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Fintype β] [MeasurableSpace β]
  [MeasurableSingletonClass β] in
theorem frozen {N : Submodule ℝ (E × E)} {A B : β → E × E → E × E} {R : ℝ}
    (hF : GF V Γ N A B R) {φ : E × E → ℝ} (hφ : SC V φ) (b : β) (z : E × E) :
    dir (A b z) φ z = along (A b) φ z ∧ dir (B b z) φ z = along (B b) φ z ∧
    dir (A b z) (dir (A b z) φ) z = along (A b) (along (A b) φ) z ∧
    dir (A b z) (dir (A b z) (dir (A b z) φ)) z = along (A b) (along (A b) (along (A b) φ)) z ∧
    dir (B b z) (dir (A b z) φ) z = along (B b) (along (A b) φ) z := by
  have d : ∀ {f : E × E → ℝ}, ContDiff ℝ ∞ f → Differentiable ℝ f := fun h => h.differentiable (by simp)
  have a1 := hφ.along (hF.scA b)
  have a2 := a1.along (hF.scA b)
  have s1 := contDiff_dir (A b z) hφ.1
  have s2 := contDiff_dir (A b z) s1
  have k1 : ∀ w ∈ N, dir (A b z) φ (z + w) = along (A b) φ (z + w) := fun w hw => by
    rw [dir, along, hF.froz b z w hw]
  have k2 : ∀ w ∈ N, dir (A b z) (dir (A b z) φ) (z + w) = along (A b) (along (A b) φ) (z + w) :=
    fun w hw => by
      rw [dir, along, hF.froz b z w hw]
      exact freeze (d s1) (d a1.1) k1 hw (hF.memA b z)
  have z0 : z + 0 = z := add_zero z
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · have := k2 0 N.zero_mem; rwa [z0] at this
  · have := freeze (d s2) (d a2.1) k2 N.zero_mem (hF.memA b z)
    rw [z0] at this; exact this
  · have := freeze (d s1) (d a1.1) k1 N.zero_mem (hF.memB b z)
    rw [z0] at this; exact this

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem slow_one (hV : ∀ z, 0 ≤ V z) : Slow V fun z => 1 + V z := (Slow.const hV 1).add fun θ hθ =>
  ⟨1 / θ, by positivity, fun z => by
    rw [abs_of_nonneg (hV z), div_mul_eq_mul_div, le_div_iff₀ hθ, one_mul]
    linarith [add_one_le_exp (θ * V z)]⟩

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem slow_abs {f : E × E → ℝ} (hf : Slow V f) : Slow V fun z => |f z| := hf.mono fun z => by rw [abs_abs]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- Two moves in sequence. -/
theorem two_moves (a b : E × E) : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

set_option maxHeartbeats 1000000 in
omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Fintype β] [MeasurableSpace β]
  [MeasurableSingletonClass β] in
/-- One label, where the fields are the smooth ones. -/
theorem near {N : Submodule ℝ (E × E)} {A B : β → E × E → E × E} {R : ℝ}
    (hV : ∀ z, 0 ≤ V z) {Cv : ℝ} (Cv0 : 0 ≤ Cv)
    (slow : ∀ z w, V (z + w) ≤ 2 * V z + Cv * (1 + ‖w‖ ^ 2)) (hF : GF V Γ N A B R)
    {φ : E × E → ℝ} (hφ : SC V φ) {θ : ℝ} (hθ : 0 < θ) : ∃ C, 0 ≤ C ∧ ∀ h, 0 < h → h ≤ 1 → ∀ z b w,
      h * (1 + V z) ≤ 1 → ‖w - (z + (h • A b z + h ^ 2 • B b z))‖ ^ 2 ≤ (h ^ 4) ^ 2 * (R * (1 + V z) ^ 5) →
      |φ w - (φ z + h * along (A b) φ z + h ^ 2 * (1 / 2 * along (A b) (along (A b) φ) z + along (B b) φ z) +
        h ^ 3 * (1 / 6 * along (A b) (along (A b) (along (A b) φ)) z + along (B b) (along (A b) φ) z))| ≤
        C * h ^ 4 * exp (θ * V z) := by
  have R0 := hF.R0
  obtain ⟨A₁, A10, hA₁⟩ := Slow.shift (hφ.2 4) hV Cv0 (by positivity : 0 ≤ 10 * R) slow (half_pos hθ)
  obtain ⟨c, hc⟩ : ∃ c, c = 1 + R := ⟨_, rfl⟩
  have c1 : 1 ≤ c := by rw [hc]; linarith
  obtain ⟨A₂, A20, hA₂⟩ := (((slow_one hV).pow hV 6).const_mul (c ^ 2 * 21)).add (((slow_one hV).pow hV 3).const_mul c) (θ / 2)
    (half_pos hθ)
  refine ⟨A₁ * A₂, by positivity, fun h h0 h1 z b w hW err => ?_⟩
  have v := hV z
  obtain ⟨W, hWd⟩ : ∃ W, W = 1 + V z := ⟨_, rfl⟩
  have W1 : 1 ≤ W := by rw [hWd]; linarith
  have W0 : 0 < W := by linarith
  rw [← hWd] at hW err
  have hF1 := hF.sizeA b z
  have hF2 := hF.sizeB b z
  rw [← hWd] at hF1 hF2
  have hW0 : 0 ≤ h * W := by positivity
  have p2 : (h * W) ^ 2 ≤ 1 := pow_le_one₀ hW0 hW
  have p4 : (h * W) ^ 4 ≤ 1 := pow_le_one₀ hW0 hW
  -- moves
  have move : ∀ u : ℝ, 0 ≤ u → u ≤ h → ‖u • A b z + u ^ 2 • B b z‖ ^ 2 ≤ 4 * R * W := fun u u0 uh => by
    have u1 : u ≤ 1 := uh.trans h1
    refine (two_moves _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg u0, abs_of_nonneg (by positivity)]
    have k1 : (u * ‖A b z‖) ^ 2 ≤ R * W := by
      rw [mul_pow]; exact (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ u0 u1)).trans hF1
    have k2 : (u ^ 2 * ‖B b z‖) ^ 2 ≤ R * W := by
      calc _ = (u ^ 2) ^ 2 * ‖B b z‖ ^ 2 := by ring
        _ ≤ (h ^ 2) ^ 2 * (R * W ^ 3) := by gcongr
        _ = R * W * ((h * W) ^ 2 * h ^ 2) := by ring
        _ ≤ R * W * (1 * 1) := by gcongr; exact pow_le_one₀ h0.le h1
        _ = _ := by ring
    linarith
  let D : E × E := w - (z + (h • A b z + h ^ 2 • B b z))
  have ew : w = z + ((h • A b z + h ^ 2 • B b z) + D) := by simp only [D]; abel
  have nD2 : ‖D‖ ^ 2 ≤ R * W := by
    refine err.trans ?_
    calc _ = R * W * ((h * W) ^ 4 * h ^ 4) := by ring
      _ ≤ R * W * (1 * 1) := by gcongr; exact pow_le_one₀ h0.le h1
      _ = _ := by ring
  have full : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖(h • A b z + h ^ 2 • B b z) + t • D‖ ^ 2 ≤ 10 * R * W := fun t ht => by
    refine (two_moves _ _).trans ?_
    have a := move h h0.le le_rfl
    have : ‖t • D‖ ^ 2 ≤ R * W := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1, mul_pow]
      exact (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ ht.1 ht.2)).trans nD2
    linarith
  -- the curve
  obtain ⟨f1, f2, f3, f4, f5⟩ := frozen hF hφ b z
  obtain ⟨m, hm⟩ : ∃ m, m = √(c * W ^ 3) := ⟨_, rfl⟩
  have cw : 1 ≤ c * W ^ 3 := by nlinarith [one_le_pow₀ W1 (n := 3)]
  have m2 : m ^ 2 = c * W ^ 3 := by rw [hm]; exact sq_sqrt (by linarith)
  have m1 : 1 ≤ m := by rw [hm]; exact one_le_sqrt.mpr cw
  have Rc : R ≤ c := by rw [hc]; linarith
  have ma : ‖A b z‖ ≤ m := by
    rw [hm]; refine le_sqrt_of_sq_le (hF1.trans ?_)
    exact mul_le_mul Rc (le_self_pow₀ W1 (by norm_num)) W0.le (by linarith)
  have mb : ‖B b z‖ ≤ m := by rw [hm]; exact le_sqrt_of_sq_le (hF2.trans (by gcongr))
  have c4 := curve4 hφ.1 (z := z) (a := A b z) (b := B b z) h0.le h1 ma mb m1
    (N := m ^ 4 * (A₁ * exp (θ / 2 * V z))) (fun u hu => by
      have := hA₁ z (u • A b z + u ^ 2 • B b z) ((move u hu.1 hu.2).trans (by
        rw [← hWd]; have : 0 ≤ R * W := by positivity
        linarith))
      rw [abs_of_nonneg (dn_nonneg _ _ _)] at this
      exact mul_le_mul_of_nonneg_left this (by positivity))
  rw [f1, f2, f3, f4, f5] at c4
  -- the error term
  have e4 : |φ w - φ (z + (h • A b z + h ^ 2 • B b z))| ≤ A₁ * exp (θ / 2 * V z) * (h ^ 4 * (c * W ^ 3)) := by
    have dl : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt
        (fun t : ℝ => φ (z + ((h • A b z + h ^ 2 • B b z) + t • D)))
        (fderiv ℝ φ (z + ((h • A b z + h ^ 2 • B b z) + t • D)) D) (Set.Icc 0 1) t :=
      fun t _ => by
        have k : HasDerivAt (fun t : ℝ => z + ((h • A b z + h ^ 2 • B b z) + t • D)) D t := by
          simpa using (((hasDerivAt_id t).smul_const D).const_add
            (h • A b z + h ^ 2 • B b z)).const_add z
        exact (((hφ.1.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt t
          k).hasDerivWithinAt
    have nD : ‖D‖ ≤ h ^ 4 * (c * W ^ 3) := by
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      refine err.trans ?_
      calc (h ^ 4) ^ 2 * (R * W ^ 5) ≤ (h ^ 4) ^ 2 * (c ^ 2 * W ^ 6) := by
            have a : R ≤ c ^ 2 := by nlinarith
            have b : W ^ 5 ≤ W ^ 6 := pow_le_pow_right₀ W1 (by norm_num)
            gcongr
        _ = _ := by ring
    have := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le dl
      (C := A₁ * exp (θ / 2 * V z) * (h ^ 4 * (c * W ^ 3))) (fun t ht => by
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        have q := hA₁ z _ ((full t ht).trans (le_of_eq (by rw [← hWd])))
        rw [abs_of_nonneg (dn_nonneg _ _ _)] at q
        have q' := (le_dn (by norm_num : 1 ≤ 4) φ _).trans q
        rw [← ChainGenerator.norm_fderiv1] at q'
        exact mul_le_mul q' nD (norm_nonneg _) (by positivity))
      (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    simp only [zero_smul, add_zero, one_smul, sub_zero, norm_one, mul_one] at this
    rw [ew]; exact this
  have tot : 21 * (m ^ 4 * (A₁ * exp (θ / 2 * V z))) * h ^ 4 + A₁ * exp (θ / 2 * V z) * (h ^ 4 * (c * W ^ 3)) ≤
      A₁ * A₂ * h ^ 4 * exp (θ * V z) := by
    have a2 := (le_abs_self _).trans (hA₂ z)
    beta_reduce at a2
    rw [← hWd] at a2
    have m4 : m ^ 4 = c ^ 2 * W ^ 6 := by rw [show m ^ 4 = (m ^ 2) ^ 2 by ring, m2]; ring
    have ee : exp (θ * V z) = exp (θ / 2 * V z) * exp (θ / 2 * V z) := by
      rw [← exp_add]; congr 1; ring
    calc _ = A₁ * exp (θ / 2 * V z) * h ^ 4 * (c ^ 2 * 21 * W ^ 6 + c * W ^ 3) := by rw [m4]; ring
      _ ≤ A₁ * exp (θ / 2 * V z) * h ^ 4 * (A₂ * exp (θ / 2 * V z)) := by gcongr
      _ = _ := by rw [ee]; ring
  have := abs_add_le (φ w - φ (z + (h • A b z + h ^ 2 • B b z)))
    (φ (z + (h • A b z + h ^ 2 • B b z)) - (φ z + h * along (A b) φ z +
    h ^ 2 * (1 / 2 * along (A b) (along (A b) φ) z + along (B b) φ z) +
    h ^ 3 * (1 / 6 * along (A b) (along (A b) (along (A b) φ)) z + along (B b) (along (A b) φ) z)))
  rw [sub_add_sub_cancel] at this
  linarith

set_option maxHeartbeats 1000000 in
/-- **Expansion of a random step** whose map is close to `z + h A z + h² B z` only where `h (1 + V z) ≤ r`, and moves by at most
`√(R (1 + V z))` everywhere. -/
theorem curve_expands {N : Submodule ℝ (E × E)} {A B : β → E × E → E × E} {R r : ℝ}
    (hV : ∀ z, 0 ≤ V z) (mV : Measurable V) {Cv : ℝ} (Cv0 : 0 ≤ Cv)
    (slow : ∀ z w, V (z + w) ≤ 2 * V z + Cv * (1 + ‖w‖ ^ 2)) (hF : GF V Γ N A B R)
    {ν : Measure β} [IsProbabilityMeasure ν] {F : ℝ → (E × E) × β → E × E} (mF : ∀ h, Measurable (F h))
    {h₀ : ℝ} (hh : h₀ ≤ 1) (r0 : 0 < r) (r1 : r ≤ 1)
    (mov : ∀ h, 0 < h → h ≤ h₀ → ∀ z b, ‖F h (z, b) - z‖ ^ 2 ≤ R * (1 + V z))
    (err : ∀ h, 0 < h → h ≤ h₀ → ∀ z b, h * (1 + V z) ≤ r →
      ‖F h (z, b) - (z + (h • A b z + h ^ 2 • B b z))‖ ^ 2 ≤ (h ^ 4) ^ 2 * (R * (1 + V z) ^ 5)) :
    Expands V Γ h₀ (fun h => rk ν (F h)) (q₁ ν A) (q₂ ν A B) (q₃ ν A B) := by
  have R0 := hF.R0
  have addT : ∀ {f g : E × E → ℝ}, Test V Γ f → Test V Γ g → Test V Γ fun z => f z + g z :=
    fun hf hg => ⟨hf.1.add hg.1, fun c hc z => by simp only [hf.2 c hc z, hg.2 c hc z]⟩
  have smulT : ∀ {f : E × E → ℝ} (c : ℝ), Test V Γ f → Test V Γ fun z => c • f z :=
    fun c hf => ⟨hf.1.smul c, fun a ha z => by simp only [hf.2 a ha z]⟩
  have sumT : ∀ {f : β → E × E → ℝ}, (∀ b, Test V Γ (f b)) → Test V Γ fun z => ∑ b, f b z :=
    fun hf => ⟨SC.sum _ hV fun b _ => (hf b).1, fun a ha z => sum_congr rfl fun b _ => (hf b).2 a ha z⟩
  have alA : ∀ b {f : E × E → ℝ}, Test V Γ f → Test V Γ (along (A b) f) := fun b f hf =>
    ⟨hf.1.along (hF.scA b), along_inv hf.2 (hF.invA b)⟩
  have alB : ∀ b {f : E × E → ℝ}, Test V Γ f → Test V Γ (along (B b) f) := fun b f hf =>
    ⟨hf.1.along (hF.scB b), along_inv hf.2 (hF.invB b)⟩
  have eF : ∀ h b z, F h (z, b) = z + (F h (z, b) - z) := fun h b z => by abel
  have mass : ∑ b, ν.real {b} = 1 := by
    have := integral_fintype (μ := ν) (f := fun _ : β => (1 : ℝ)) (by simp)
    simpa using this.symm
  refine ⟨fun θ hθ => ?_, fun φ hφ => sumT fun b => smulT _ (alA b hφ),
    fun φ hφ => sumT fun b => smulT _ (addT (smulT _ (alA b (alA b hφ))) (alB b hφ)),
    fun φ hφ => sumT fun b => smulT _ (addT (smulT _ (alA b (alA b (alA b hφ)))) (alB b (alA b hφ))),
    fun φ hφ θ hθ => ?_⟩
  · -- tame
    have p : 0 < 2 + Cv * (1 + R) := by positivity
    refine ⟨θ / (2 + Cv * (1 + R)), exp θ, by positivity, (exp_pos _).le, fun h h0 h1 z => ?_⟩
    rw [lint_rk (mF h) (by fun_prop)]
    calc _ ≤ ∫⁻ _ : β, ENNReal.ofReal (exp θ * exp (θ * V z)) ∂ν := by
          refine lintegral_mono fun b => ENNReal.ofReal_le_ofReal ?_
          rw [← exp_add]
          refine exp_le_exp.mpr ?_
          have f := mov h h0 h1 z b
          rw [eF, div_mul_eq_mul_div, div_le_iff₀ p]
          have v := hV z
          have s1 := slow z (F h (z, b) - z)
          have s2 := mul_le_mul_of_nonneg_left f Cv0
          have h2 : V (z + (F h (z, b) - z)) ≤ (2 + Cv * (1 + R)) * (1 + V z) := by
            have : 0 ≤ Cv * V z := by positivity
            linarith
          have := mul_le_mul_of_nonneg_left h2 hθ.le
          linarith
      _ = _ := by simp
  · -- remainder
    obtain ⟨C, C0, hC⟩ := near hV Cv0 slow hF hφ.1 hθ
    obtain ⟨A₃, A30, hA₃⟩ := Slow.shift hφ.1.slow' hV Cv0 R0 slow (half_pos hθ)
    let a1 : β → E × E → ℝ := fun b => along (A b) φ
    let a2 : β → E × E → ℝ := fun b z => 1 / 2 * along (A b) (along (A b) φ) z + along (B b) φ z
    let a3 : β → E × E → ℝ := fun b z => 1 / 6 * along (A b) (along (A b) (along (A b) φ)) z + along (B b) (along (A b) φ) z
    have sG : Slow V fun z => |φ z| + ∑ b, (|a1 b z| + |a2 b z| + |a3 b z|) := by
      refine (slow_abs hφ.1.slow').add (Slow.sum _ hV fun b _ => ((slow_abs ?_).add (slow_abs ?_)).add (slow_abs ?_))
      · exact (alA b hφ).1.slow'
      · exact ((alA b (alA b hφ)).1.slow'.const_mul _).add (alB b hφ).1.slow'
      · exact ((alA b (alA b (alA b hφ))).1.slow'.const_mul _).add (alB b (alA b hφ)).1.slow'
    obtain ⟨A₄, A40, hA₄⟩ := (((slow_one hV).pow hV 4).mul ((Slow.const hV 1).add sG)) (θ / 2) (half_pos hθ)
    obtain ⟨A₅, A50, hA₅⟩ := ((slow_one hV).pow hV 4) (θ / 2) (half_pos hθ)
    refine ⟨C + (A₃ * A₅ + A₄) / r ^ 4, by positivity, fun h h0 h1 z => ?_⟩
    have v := hV z
    have h1' := h1.trans hh
    have each : ∀ b, |φ (F h (z, b)) - (φ z + h * a1 b z + h ^ 2 * a2 b z + h ^ 3 * a3 b z)| ≤
        (C + (A₃ * A₅ + A₄) / r ^ 4) * h ^ 4 * exp (θ * V z) := by
      intro b
      rcases le_or_gt (h * (1 + V z)) r with hr | hr
      · refine (hC h h0 h1' z b _ (hr.trans r1) (err h h0 h1 z b hr)).trans ?_
        have : 0 ≤ (A₃ * A₅ + A₄) / r ^ 4 := by positivity
        gcongr; linarith
      · -- far out every term is small
        obtain ⟨W, hWd⟩ : ∃ W, W = 1 + V z := ⟨_, rfl⟩
        have W1 : 1 ≤ W := by rw [hWd]; linarith
        rw [← hWd] at hr
        have big : 1 ≤ h ^ 4 * W ^ 4 / r ^ 4 := by
          rw [le_div_iff₀ (by positivity), one_mul, ← mul_pow]; gcongr
        have b1 : |φ (F h (z, b))| ≤ A₃ * exp (θ / 2 * V z) := by
          rw [eF]; exact hA₃ z _ (mov h h0 h1 z b)
        have b5 := (le_abs_self _).trans (hA₅ z)
        have b4 := (le_abs_self _).trans (hA₄ z)
        beta_reduce at b4 b5
        rw [← hWd] at b4 b5
        have b2 : |φ z + h * a1 b z + h ^ 2 * a2 b z + h ^ 3 * a3 b z| ≤ 1 + (|φ z| + ∑ b, (|a1 b z| + |a2 b z| + |a3 b z|)) :=
            by
          have s := single_le_sum (f := fun b => |a1 b z| + |a2 b z| + |a3 b z|) (fun b _ => by positivity) (mem_univ b)
          beta_reduce at s
          have k : ∀ (j : ℕ) (x : ℝ), |h ^ j * x| ≤ |x| := fun j x => by
            rw [abs_mul, abs_of_nonneg (by positivity)]
            exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ h0.le h1')
          have k1 := k 1 (a1 b z)
          rw [pow_one] at k1
          have k2 := k 2 (a2 b z)
          have k3 := k 3 (a3 b z)
          have t1 := abs_add_le (φ z + h * a1 b z + h ^ 2 * a2 b z) (h ^ 3 * a3 b z)
          have t2 := abs_add_le (φ z + h * a1 b z) (h ^ 2 * a2 b z)
          have t3 := abs_add_le (φ z) (h * a1 b z)
          linarith
        have ee : exp (θ * V z) = exp (θ / 2 * V z) * exp (θ / 2 * V z) := by
          rw [← exp_add]; congr 1; ring
        obtain ⟨X, hX⟩ : ∃ X, X = exp (θ / 2 * V z) := ⟨_, rfl⟩
        have X1 : 1 ≤ X := by rw [hX]; exact one_le_exp (by positivity)
        rw [← hX] at b1 b4 b5 ee
        obtain ⟨T, hT⟩ : ∃ T, T = 1 + (|φ z| + ∑ b, (|a1 b z| + |a2 b z| + |a3 b z|)) := ⟨_, rfl⟩
        rw [← hT] at b2 b4
        have T0 : 0 ≤ T := by rw [hT]; positivity
        calc _ ≤ A₃ * X + T := (abs_sub _ _).trans (add_le_add b1 b2)
          _ ≤ (A₃ * X + T) * (h ^ 4 * W ^ 4 / r ^ 4) := le_mul_of_one_le_right (by positivity) big
          _ = (A₃ * X * W ^ 4 + W ^ 4 * T) * (h ^ 4 / r ^ 4) := by ring
          _ ≤ (A₃ * X * (A₅ * X) + A₄ * X * X) * (h ^ 4 / r ^ 4) := by
              refine mul_le_mul_of_nonneg_right (add_le_add (by gcongr) ?_) (by positivity)
              exact b4.trans (le_mul_of_one_le_right (by positivity) X1)
          _ = (A₃ * A₅ + A₄) / r ^ 4 * h ^ 4 * exp (θ * V z) := by rw [ee]; ring
          _ ≤ _ := by gcongr; linarith
    have e : act (rk ν (F h)) φ z - (φ z + h * q₁ ν A φ z + h ^ 2 * q₂ ν A B φ z + h ^ 3 * q₃ ν A B φ z) =
        ∑ b, ν.real {b} * (φ (F h (z, b)) - (φ z + h * a1 b z + h ^ 2 * a2 b z + h ^ 3 * a3 b z)) := by
      rw [act, int_rk (mF h) hφ.1.1.continuous.measurable, integral_fintype (.of_finite)]
      simp only [q₁, q₂, q₃, a1, a2, a3, smul_eq_mul, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, mul_sum]
      rw [← sum_mul, mass, one_mul]
      have r : ∀ (c : ℝ) (f : β → ℝ), ∑ b, ν.real {b} * (c * f b) = ∑ b, c * (ν.real {b} * f b) :=
        fun c f => sum_congr rfl fun b _ => by ring
      simp only [r]
    beta_reduce
    rw [e]
    calc _ ≤ ∑ b, ν.real {b} * ((C + (A₃ * A₅ + A₄) / r ^ 4) * h ^ 4 * exp (θ * V z)) := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => ?_)
          rw [abs_mul, abs_of_nonneg measureReal_nonneg]
          exact mul_le_mul_of_nonneg_left (each b) measureReal_nonneg
      _ = _ := by rw [← sum_mul, mass, one_mul]

/-! ### The kick and the palindromic step -/

variable {s₀ : E → E} {n₀ : β → E → E} {S : β → E → E →L[ℝ] E} {ν : Measure β} {s : ℝ → E → E} {n : ℝ → β → E → E}
  {Kh : ℝ → β → E → E →L[ℝ] E} {h₀ R r γ : ℝ}

/-- The fields of the chain are the smooth ones where `h (1 + |y|²) ≤ r`, and they grow at most linearly everywhere. -/
structure Near (s₀ : E → E) (n₀ : β → E → E) (S : β → E → E →L[ℝ] E) (s : ℝ → E → E) (n : ℝ → β → E → E)
    (Kh : ℝ → β → E → E →L[ℝ] E) (h₀ R r : ℝ) : Prop where
  R0 : 0 ≤ R
  h1 : h₀ ≤ 1
  r0 : 0 < r
  r1 : r ≤ 1
  msr : ∀ h, Msr (s h) (n h) (Kh h)
  es : ∀ h, 0 < h → h ≤ h₀ → ∀ y, h * (1 + ‖y‖ ^ 2) ≤ r → s h y = s₀ y
  en : ∀ h, 0 < h → h ≤ h₀ → ∀ b y, h * (1 + ‖y‖ ^ 2) ≤ r → n h b y = n₀ b y
  eK : ∀ h, 0 < h → h ≤ h₀ → ∀ b y, h * (1 + ‖y‖ ^ 2) ≤ r →
    ‖Kh h b y - (1 - (h ^ 2 / 2) • S b y)‖ ≤ R * h ^ 4 * (1 + ‖y‖ ^ 2) ^ 2
  grow : ∀ h, 0 < h → h ≤ h₀ → ∀ b y, ‖s h y + n h b y‖ ^ 2 ≤ R * (1 + ‖y‖ ^ 2)
  con : ∀ h, 0 < h → h ≤ h₀ → ∀ b y w, ‖Kh h b y w‖ ≤ ‖w‖
  grow₀ : ∀ b y, ‖s₀ y + n₀ b y‖ ^ 2 ≤ R * (1 + ‖y‖ ^ 2)
  growS : ∀ b y, ‖S b y‖ ≤ R * (1 + ‖y‖ ^ 2)

/-- The squared norm of the state. -/
def Nz (z : E × E) : ℝ := ‖z‖ ^ 2

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem fst_le (z : E × E) : ‖z.1‖ ^ 2 ≤ Nz z := by unfold Nz; gcongr; exact norm_fst_le z

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem snd_le (z : E × E) : ‖z.2‖ ^ 2 ≤ Nz z := by unfold Nz; gcongr; exact norm_snd_le z

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem quadN : Quad (Nz : E × E → ℝ) 2 := by
  refine ⟨by unfold Nz; fun_prop, fun z => sq_nonneg _, by norm_num, fun z w => ?_, fun z => ?_⟩
  · have := two_moves z w
    unfold Nz; linarith
  · have := snd_le z
    have : 0 ≤ Nz z := sq_nonneg _
    linarith

theorem kick_expands (H : Near s₀ n₀ S s n Kh h₀ R r) (A : Alg Nz Γ s₀ n₀ S ν) [IsProbabilityMeasure ν] :
    Expands Nz Γ h₀ (fun h => kK (s h) (n h) ν Kh h) (tK s₀ n₀ S ν).1 (tK s₀ n₀ S ν).2.1 (tK s₀ n₀ S ν).2.2 := by
  have Q := quadN (E := E)
  have R0 := H.R0
  have N0 : ∀ z : E × E, 0 ≤ Nz z := fun z => sq_nonneg _
  have F : GF Nz Γ (velN E) (ka s₀ n₀) (kb S) (8 + 2 * R + R ^ 2) := by
    refine ⟨by positivity, fun b => (fld_ka Q.nonneg A b).sc, fun b => (fld_kb Q A b).sc,
      fun b => (fld_ka Q.nonneg A b).inv, fun b => (fld_kb Q A b).inv, fun b z => rfl, fun b z => rfl,
      fun b z w hw => ?_, fun b z => ?_, fun b z => ?_⟩
    · have : w.1 = 0 := hw
      simp [ka, this]
    · rw [ka, norm_up]
      have a := H.grow₀ b z.1
      have b := fst_le z
      have c := N0 z
      calc _ ≤ R * (1 + ‖z.1‖ ^ 2) := a
        _ ≤ R * (1 + Nz z) := by gcongr
        _ ≤ _ := by gcongr; nlinarith
    · rw [kb, norm_up, norm_smul]
      have a := H.growS b z.1
      have c := N0 z
      have e : ‖(-(1 / 2 : ℝ))‖ ≤ 1 := by norm_num
      calc _ ≤ (1 * (R * (1 + ‖z.1‖ ^ 2) * ‖z.2‖)) ^ 2 := by
            gcongr
            exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)
        _ = R ^ 2 * (1 + ‖z.1‖ ^ 2) ^ 2 * ‖z.2‖ ^ 2 := by ring
        _ ≤ R ^ 2 * (1 + Nz z) ^ 2 * (1 + Nz z) := by
            gcongr
            · exact fst_le z
            · exact (snd_le z).trans (by linarith)
        _ = R ^ 2 * (1 + Nz z) ^ 3 := by ring
        _ ≤ _ := by gcongr; linarith
  refine curve_expands (r := r) (R := 8 + 2 * R + R ^ 2) Q.nonneg Q.cont.measurable Q.C0 Q.slow F (fun h => kF_meas (H.msr h))
      H.h1 H.r0
    H.r1 (fun h h0 h1 z b => ?_) (fun h h0 h1 z b hr => ?_)
  · -- the size of the move
    have h1' := h1.trans H.h1
    have e : kF (s h) (n h) Kh h (z, b) - z = (0, (Kh h b z.1 z.2 - z.2) + h • (s h z.1 + n h b z.1)) := by
      refine Prod.ext ?_ ?_
      · simp [kF]
      · simp only [kF, Prod.snd_sub]; abel
    rw [e, norm_up]
    have a := H.grow h h0 h1 b z.1
    have k := H.con h h0 h1 b z.1 z.2
    have c := N0 z
    have t1 : ‖Kh h b z.1 z.2 - z.2‖ ≤ 2 * ‖z.2‖ := (norm_sub_le _ _).trans (by linarith)
    have t2 : ‖h • (s h z.1 + n h b z.1)‖ ≤ ‖s h z.1 + n h b z.1‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos h0]; exact mul_le_of_le_one_left (norm_nonneg _) h1'
    calc _ ≤ (2 * ‖z.2‖ + ‖s h z.1 + n h b z.1‖) ^ 2 := by gcongr; exact (norm_add_le _ _).trans (add_le_add t1 t2)
      _ ≤ 8 * ‖z.2‖ ^ 2 + 2 * ‖s h z.1 + n h b z.1‖ ^ 2 := by nlinarith [sq_nonneg (2 * ‖z.2‖ - ‖s h z.1 + n h b z.1‖)]
      _ ≤ 8 * (1 + Nz z) + 2 * (R * (1 + Nz z)) := by
          gcongr
          · exact (snd_le z).trans (by linarith)
          · exact a.trans (by gcongr; exact fst_le z)
      _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg R) (by linarith : 0 ≤ 1 + Nz z)]
  · have hr' : h * (1 + ‖z.1‖ ^ 2) ≤ r := le_trans (by gcongr; exact fst_le z) hr
    have e := kF_err (s h) (n h) S Kh h z b
    have e2 : ka (s h) (n h) b z = ka s₀ n₀ b z := by simp only [ka, H.es h h0 h1 _ hr', H.en h h0 h1 b _ hr']
    rw [e2] at e
    rw [e, norm_up]
    have c := N0 z
    calc _ ≤ (R * h ^ 4 * (1 + ‖z.1‖ ^ 2) ^ 2 * ‖z.2‖) ^ 2 := by
          gcongr
          exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; exact H.eK h h0 h1 b z.1 hr')
      _ = (h ^ 4) ^ 2 * (R ^ 2 * (1 + ‖z.1‖ ^ 2) ^ 4 * ‖z.2‖ ^ 2) := by ring
      _ ≤ (h ^ 4) ^ 2 * (R ^ 2 * (1 + Nz z) ^ 4 * (1 + Nz z)) := by
          gcongr
          · exact fst_le z
          · exact (snd_le z).trans (by linarith)
      _ = (h ^ 4) ^ 2 * (R ^ 2 * (1 + Nz z) ^ 5) := by ring
      _ ≤ _ := by gcongr; linarith

/-- **The expansion of the palindromic step.** -/
theorem Q_expands (H : Near s₀ n₀ S s n Kh h₀ R r) (A : Alg Nz Γ s₀ n₀ S ν) [IsProbabilityMeasure ν] (g : 0 < γ) :
    Expands Nz Γ h₀ (fun h => Qk (s h) (n h) ν Kh γ h) (palF (tO γ) tA (tK s₀ n₀ S ν)).1 (palF (tO γ) tA (tK s₀ n₀ S ν)).2.1
      (palF (tO γ) tA (tK s₀ n₀ S ν)).2.2 := by
  have Q := quadN (E := E)
  have mV := Q.cont.measurable
  have hh := H.h1
  have i1 : ∀ h, IsMarkovKernel (drK E h) := fun h => rk_markov (drF_meas h)
  have i2 : ∀ h, IsMarkovKernel (kK (s h) (n h) ν Kh h) := fun h => rk_markov (kF_meas (H.msr h))
  have eO := refresh_expands Q (half_pos g) Γ (h₀ := h₀)
  have eA := dr_expands (Γ := Γ) Q hh
  have eK := kick_expands H A
  have c1 := eO.comp hh mV eA
  have c2 := c1.comp hh mV eK
  have c3 := c2.comp hh mV eA
  exact c3.comp hh mV eO

end RTS.GrowExpand
