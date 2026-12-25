import RTS.Directional.GaussianNoise.TaylorAlongCurve
import RTS.Directional.MiniBatchStep.StepExpansions

/-!
# Kicks and drifts with finitely many random fields (paper: `thm:minibatch`)

`rk ν F` is the kernel of `z ↦ F (z, o)` with `o ~ ν`. `curve_expands` gives the expansion of the step
`z + h A_b(z) + h² B_b(z) + O(h⁴)` with a random label `b` from a finite set, for fields that do not
change along the directions of the step.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.RandomStep

open DerivNorm ChainPoisson StepExpansion CurveTaylor

section kernel
variable {Z Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω]

/-- The kernel of a random map. -/
noncomputable def rk (ν : Measure Ω) (F : Z × Ω → Z) : Kernel Z Z :=
  (Kernel.id ×ₖ Kernel.const Z ν).map F

variable {ν : Measure Ω} [IsProbabilityMeasure ν] {F : Z × Ω → Z}

theorem rk_apply (hF : Measurable F) (z : Z) : rk ν F z = ν.map fun o => F (z, o) := by
  rw [rk, Kernel.map_apply _ hF, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, dirac_prod,
    Measure.map_map hF measurable_prodMk_left]
  rfl

theorem rk_markov (hF : Measurable F) : IsMarkovKernel (rk ν F) := by
  rw [rk]; exact Kernel.IsMarkovKernel.map _ hF

theorem lint_rk (hF : Measurable F) {f : Z → ℝ≥0∞} (hf : Measurable f) (z : Z) :
    ∫⁻ y, f y ∂rk ν F z = ∫⁻ o, f (F (z, o)) ∂ν := by
  have m : Measurable fun o => F (z, o) := hF.comp measurable_prodMk_left
  rw [rk_apply hF, lintegral_map hf m]

theorem int_rk (hF : Measurable F) {f : Z → ℝ} (hf : Measurable f) (z : Z) :
    ∫ y, f y ∂rk ν F z = ∫ o, f (F (z, o)) ∂ν := by
  have m : Measurable fun o => F (z, o) := hF.comp measurable_prodMk_left
  rw [rk_apply hF, integral_map m.aemeasurable hf.aestronglyMeasurable]

end kernel

/-- Functions that agree on `z + N` have the same derivatives there in the directions of `N`. -/
theorem freeze {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {N : Submodule ℝ F} {z : F}
    {f g : F → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (h : ∀ w ∈ N, f (z + w) = g (z + w)) {w n : F} (hw : w ∈ N) (hn : n ∈ N) :
    fderiv ℝ f (z + w) n = fderiv ℝ g (z + w) n := by
  rw [← (hf (z + w)).lineDeriv_eq_fderiv, ← (hg (z + w)).lineDeriv_eq_fderiv, lineDeriv, lineDeriv]
  congr 1
  funext t
  have := h (w + t • n) (N.add_mem hw (N.smul_mem t hn))
  rwa [← add_assoc] at this

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {V : E × E → ℝ}

/-- Moves of moderate size keep slow functions slow. -/
theorem Slow.shift {f : E × E → ℝ} (hf : Slow V f) (hV : ∀ z, 0 ≤ V z) {Cv R : ℝ} (Cv0 : 0 ≤ Cv)
    (R0 : 0 ≤ R) (slow : ∀ z w, V (z + w) ≤ 2 * V z + Cv * (1 + ‖w‖ ^ 2)) {θ : ℝ} (h0 : 0 < θ) :
    ∃ A, 0 ≤ A ∧ ∀ z w, ‖w‖ ^ 2 ≤ R * (1 + V z) → |f (z + w)| ≤ A * exp (θ * V z) := by
  have p : 0 < 2 + Cv * (1 + R) := by positivity
  obtain ⟨A, A0, hA⟩ := hf (θ / (2 + Cv * (1 + R))) (by positivity)
  refine ⟨A * exp θ, by positivity, fun z w hw => (hA _).trans ?_⟩
  rw [mul_assoc, ← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) A0
  rw [div_mul_eq_mul_div, div_le_iff₀ p]
  have h1 : V (z + w) ≤ (2 + Cv * (1 + R)) * (1 + V z) := by
    have := mul_le_mul_of_nonneg_left hw Cv0
    have v := hV z
    have : 0 ≤ Cv * V z := by positivity
    linarith [slow z w]
  have := mul_le_mul_of_nonneg_left h1 h0.le
  linarith

theorem along_inv {Γ : Set E} {φ : E × E → ℝ} {X : E × E → E × E} (hφ : ChainDecay.Inv Γ φ)
    (hX : ∀ g ∈ Γ, ∀ z : E × E, X (z + (g, 0)) = X z) : ChainDecay.Inv Γ (along X φ) := fun g hg z => by
  have e : (fun y => φ (y + (g, 0))) = φ := funext fun y => hφ g hg y
  rw [along, along, hX g hg, ← fderiv_comp_add_right, e]

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {β : Type*} [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]

/-- The fields of a random step. -/
structure Fields (V : E × E → ℝ) (Γ : Set E) (N : Submodule ℝ (E × E)) (A B : β → E × E → E × E)
    (R : ℝ) : Prop where
  R0 : 0 ≤ R
  scA : ∀ b, SC V (A b)
  scB : ∀ b, SC V (B b)
  invA : ∀ b, ∀ g ∈ Γ, ∀ z : E × E, A b (z + (g, 0)) = A b z
  invB : ∀ b, ∀ g ∈ Γ, ∀ z : E × E, B b (z + (g, 0)) = B b z
  memA : ∀ b z, A b z ∈ N
  memB : ∀ b z, B b z ∈ N
  froz : ∀ b z, ∀ w ∈ N, A b (z + w) = A b z
  sizeA : ∀ b z, ‖A b z‖ ^ 2 ≤ R * (1 + V z)
  sizeB : ∀ b z, ‖B b z‖ ^ 2 ≤ R * (1 + V z)

/-- The coefficients of the expansion of a random step. -/
noncomputable def q₁ (ν : Measure β) (A : β → E × E → E × E) (φ : E × E → ℝ) (z : E × E) : ℝ :=
  ∑ b, ν.real {b} • along (A b) φ z

noncomputable def q₂ (ν : Measure β) (A B : β → E × E → E × E) (φ : E × E → ℝ) (z : E × E) : ℝ :=
  ∑ b, ν.real {b} • ((1 / 2 : ℝ) • along (A b) (along (A b) φ) z + along (B b) φ z)

noncomputable def q₃ (ν : Measure β) (A B : β → E × E → E × E) (φ : E × E → ℝ) (z : E × E) : ℝ :=
  ∑ b, ν.real {b} • ((1 / 6 : ℝ) • along (A b) (along (A b) (along (A b) φ)) z + along (B b) (along (A b) φ) z)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Fintype β] [MeasurableSpace β]
  [MeasurableSingletonClass β] in
theorem frozen {Γ : Set E} {N : Submodule ℝ (E × E)} {A B : β → E × E → E × E} {R : ℝ}
    (hF : Fields V Γ N A B R) {φ : E × E → ℝ} (hφ : SC V φ) (b : β) (z : E × E) :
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

/-- **Expansion of a random step.** -/
theorem curve_expands {Γ : Set E} {N : Submodule ℝ (E × E)} {A B : β → E × E → E × E} {R : ℝ}
    (hV : ∀ z, 0 ≤ V z) (mV : Measurable V) {Cv : ℝ} (Cv0 : 0 ≤ Cv)
    (slow : ∀ z w, V (z + w) ≤ 2 * V z + Cv * (1 + ‖w‖ ^ 2)) (hF : Fields V Γ N A B R)
    {ν : Measure β} [IsProbabilityMeasure ν] {F : ℝ → (E × E) × β → E × E} (mF : ∀ h, Measurable (F h))
    {h₀ : ℝ} (hh : h₀ ≤ 1)
    (err : ∀ h, 0 < h → h ≤ h₀ → ∀ z b,
      ‖F h (z, b) - (z + (h • A b z + h ^ 2 • B b z))‖ ^ 2 ≤ (h ^ 4) ^ 2 * (R * (1 + V z))) :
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
  -- the size of the moves
  have move : ∀ b z (u : ℝ), 0 ≤ u → u ≤ 1 → ‖u • A b z + u ^ 2 • B b z‖ ^ 2 ≤ 9 * R * (1 + V z) := by
    intro b z u u0 u1
    have a := hF.sizeA b z
    have c := hF.sizeB b z
    have n : ‖u • A b z + u ^ 2 • B b z‖ ≤ ‖A b z‖ + ‖B b z‖ := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg u0]; exact mul_le_of_le_one_left (norm_nonneg _) u1
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ u0 u1)
    have v := hV z
    calc _ ≤ (‖A b z‖ + ‖B b z‖) ^ 2 := by gcongr
      _ ≤ 2 * (‖A b z‖ ^ 2 + ‖B b z‖ ^ 2) := by nlinarith [sq_nonneg (‖A b z‖ - ‖B b z‖)]
      _ ≤ 2 * (R * (1 + V z) + R * (1 + V z)) := by gcongr
      _ ≤ _ := by have : 0 ≤ R * (1 + V z) := by positivity
                  linarith
  -- the error
  let D : ℝ → β → E × E → E × E := fun h b z => F h (z, b) - (z + (h • A b z + h ^ 2 • B b z))
  have eF : ∀ h b z, F h (z, b) = z + ((h • A b z + h ^ 2 • B b z) + D h b z) := fun h b z => by
    simp only [D]; abel
  have full : ∀ h, 0 < h → h ≤ h₀ → ∀ z b, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖(h • A b z + h ^ 2 • B b z) + t • D h b z‖ ^ 2 ≤ 20 * R * (1 + V z) := by
    intro h h0 h1 z b t ht
    have a := move b z h h0.le (h1.trans hh)
    have c := err h h0 h1 z b
    have v := hV z
    have p : 0 ≤ R * (1 + V z) := by positivity
    have c' : ‖D h b z‖ ^ 2 ≤ R * (1 + V z) := c.trans (mul_le_of_le_one_left p
      (pow_le_one₀ (by positivity) (pow_le_one₀ h0.le (h1.trans hh))))
    have n : ‖(h • A b z + h ^ 2 • B b z) + t • D h b z‖ ≤ ‖h • A b z + h ^ 2 • B b z‖ + ‖D h b z‖ := by
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]; exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    calc _ ≤ (‖h • A b z + h ^ 2 • B b z‖ + ‖D h b z‖) ^ 2 := by gcongr
      _ ≤ 2 * (‖h • A b z + h ^ 2 • B b z‖ ^ 2 + ‖D h b z‖ ^ 2) := by
          nlinarith [sq_nonneg (‖h • A b z + h ^ 2 • B b z‖ - ‖D h b z‖)]
      _ ≤ 2 * (9 * R * (1 + V z) + R * (1 + V z)) := by gcongr
      _ = _ := by ring
  refine ⟨fun θ hθ => ?_, fun φ hφ => sumT fun b => smulT _ (alA b hφ),
    fun φ hφ => sumT fun b => smulT _ (addT (smulT _ (alA b (alA b hφ))) (alB b hφ)),
    fun φ hφ => sumT fun b => smulT _ (addT (smulT _ (alA b (alA b (alA b hφ)))) (alB b (alA b hφ))),
    fun φ hφ θ hθ => ?_⟩
  · -- tame
    have p : 0 < 2 + Cv * (1 + 20 * R) := by positivity
    refine ⟨θ / (2 + Cv * (1 + 20 * R)), exp θ, by positivity, (exp_pos _).le, fun h h0 h1 z => ?_⟩
    rw [lint_rk (mF h) (by fun_prop)]
    calc _ ≤ ∫⁻ _ : β, ENNReal.ofReal (exp θ * exp (θ * V z)) ∂ν := by
          refine lintegral_mono fun b => ENNReal.ofReal_le_ofReal ?_
          rw [← exp_add]
          refine exp_le_exp.mpr ?_
          have f := full h h0 h1 z b 1 (by simp)
          rw [one_smul] at f
          rw [eF, div_mul_eq_mul_div, div_le_iff₀ p]
          have v := hV z
          have s1 := slow z ((h • A b z + h ^ 2 • B b z) + D h b z)
          have s2 := mul_le_mul_of_nonneg_left f Cv0
          have h2 : V (z + ((h • A b z + h ^ 2 • B b z) + D h b z)) ≤
              (2 + Cv * (1 + 20 * R)) * (1 + V z) := by
            have : 0 ≤ Cv * V z := by positivity
            linarith
          have := mul_le_mul_of_nonneg_left h2 hθ.le
          linarith
      _ = _ := by simp
  · -- remainder
    obtain ⟨A₁, A10, hA₁⟩ := Slow.shift (hφ.1.2 4) hV Cv0 (by positivity : 0 ≤ 20 * R) slow
      (half_pos hθ)
    obtain ⟨c, hc⟩ : ∃ c, c = 1 + 2 * R := ⟨_, rfl⟩
    have c0 : 0 < c := by rw [hc]; positivity
    -- `m⁴ ≤ C exp`
    have vsl : Slow V fun z => 1 + V z := (Slow.const hV 1).add fun θ hθ =>
      ⟨1 / θ, by positivity, fun z => by
        rw [abs_of_nonneg (hV z), div_mul_eq_mul_div, le_div_iff₀ hθ, one_mul]
        linarith [add_one_le_exp (θ * V z)]⟩
    obtain ⟨A₂, A20, hA₂⟩ := (((vsl.mul vsl).const_mul (c ^ 2 * 21)).add (vsl.const_mul c)) (θ / 2)
      (half_pos hθ)
    refine ⟨A₁ * A₂, by positivity, fun h h0 h1 z => ?_⟩
    have v := hV z
    have each : ∀ b, |φ (F h (z, b)) - (φ z + h * along (A b) φ z +
        h ^ 2 * (1 / 2 * along (A b) (along (A b) φ) z + along (B b) φ z) +
        h ^ 3 * (1 / 6 * along (A b) (along (A b) (along (A b) φ)) z + along (B b) (along (A b) φ) z))| ≤
        A₁ * A₂ * h ^ 4 * exp (θ * V z) := by
      intro b
      obtain ⟨f1, f2, f3, f4, f5⟩ := frozen hF hφ.1 b z
      obtain ⟨m, hm⟩ : ∃ m, m = √(c * (1 + V z)) := ⟨_, rfl⟩
      have cv1 : 1 ≤ c * (1 + V z) := by rw [hc]; nlinarith [mul_nonneg R0 v]
      have m2 : m ^ 2 = c * (1 + V z) := by rw [hm]; exact sq_sqrt (by linarith)
      have m1 : 1 ≤ m := by rw [hm]; exact one_le_sqrt.mpr cv1
      have rv : R * (1 + V z) ≤ c * (1 + V z) := by rw [hc]; gcongr; linarith
      have ma : ‖A b z‖ ≤ m := by rw [hm]; exact le_sqrt_of_sq_le ((hF.sizeA b z).trans rv)
      have mb : ‖B b z‖ ≤ m := by rw [hm]; exact le_sqrt_of_sq_le ((hF.sizeB b z).trans rv)
      have c4 := curve4 hφ.1.1 (z := z) (a := A b z) (b := B b z) h0.le (h1.trans hh) ma mb m1
        (N := m ^ 4 * (A₁ * exp (θ / 2 * V z))) (fun u hu => by
          have := hA₁ z (u • A b z + u ^ 2 • B b z) ((move b z u hu.1 (hu.2.trans (h1.trans hh))).trans
            (by have : 0 ≤ R * (1 + V z) := by positivity
                linarith))
          rw [abs_of_nonneg (dn_nonneg _ _ _)] at this
          exact mul_le_mul_of_nonneg_left this (by positivity))
      rw [f1, f2, f3, f4, f5] at c4
      -- the error term
      have e4 : |φ (F h (z, b)) - φ (z + (h • A b z + h ^ 2 • B b z))| ≤
          A₁ * exp (θ / 2 * V z) * (h ^ 4 * m) := by
        have dl : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt
            (fun t : ℝ => φ (z + ((h • A b z + h ^ 2 • B b z) + t • D h b z)))
            (fderiv ℝ φ (z + ((h • A b z + h ^ 2 • B b z) + t • D h b z)) (D h b z)) (Set.Icc 0 1) t :=
          fun t _ => by
            have k : HasDerivAt (fun t : ℝ => z + ((h • A b z + h ^ 2 • B b z) + t • D h b z)) (D h b z) t := by
              simpa using (((hasDerivAt_id t).smul_const (D h b z)).const_add
                (h • A b z + h ^ 2 • B b z)).const_add z
            exact (((hφ.1.1.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt t
              k).hasDerivWithinAt
        have nD : ‖D h b z‖ ≤ h ^ 4 * m := by
          refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
          rw [mul_pow, m2]
          exact (err h h0 h1 z b).trans (by gcongr)
        have := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le dl
          (C := A₁ * exp (θ / 2 * V z) * (h ^ 4 * m)) (fun t ht => by
            refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
            have q := hA₁ z _ (full h h0 h1 z b t ht)
            rw [abs_of_nonneg (dn_nonneg _ _ _)] at q
            have q' := (le_dn (by norm_num : 1 ≤ 4) φ _).trans q
            rw [← ChainGenerator.norm_fderiv1] at q'
            exact mul_le_mul q' nD (norm_nonneg _) (by positivity))
          (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
        simp only [zero_smul, add_zero, one_smul, sub_zero, norm_one, mul_one] at this
        rw [eF]; exact this
      have tot : 21 * (m ^ 4 * (A₁ * exp (θ / 2 * V z))) * h ^ 4 + A₁ * exp (θ / 2 * V z) * (h ^ 4 * m) ≤
          A₁ * A₂ * h ^ 4 * exp (θ * V z) := by
        have a2 := (le_abs_self _).trans (hA₂ z)
        have m4 : m ^ 4 = c ^ 2 * ((1 + V z) * (1 + V z)) := by
          rw [show m ^ 4 = (m ^ 2) ^ 2 by ring, m2]; ring
        have mm : m ≤ c * (1 + V z) := by rw [← m2]; nlinarith
        have ee : exp (θ * V z) = exp (θ / 2 * V z) * exp (θ / 2 * V z) := by
          rw [← exp_add]; congr 1; ring
        calc _ = A₁ * exp (θ / 2 * V z) * h ^ 4 * (21 * m ^ 4 + m) := by ring
          _ ≤ A₁ * exp (θ / 2 * V z) * h ^ 4 * (A₂ * exp (θ / 2 * V z)) := by
              gcongr; rw [m4]; linarith
          _ = _ := by rw [ee]; ring
      have := abs_add_le (φ (F h (z, b)) - φ (z + (h • A b z + h ^ 2 • B b z)))
        (φ (z + (h • A b z + h ^ 2 • B b z)) - (φ z + h * along (A b) φ z +
        h ^ 2 * (1 / 2 * along (A b) (along (A b) φ) z + along (B b) φ z) +
        h ^ 3 * (1 / 6 * along (A b) (along (A b) (along (A b) φ)) z + along (B b) (along (A b) φ) z)))
      rw [sub_add_sub_cancel] at this
      linarith
    have mass : ∑ b, ν.real {b} = 1 := by
      have := integral_fintype (μ := ν) (f := fun _ : β => (1 : ℝ)) (by simp)
      simpa using this.symm
    have e : act (rk ν (F h)) φ z - (φ z + h * q₁ ν A φ z + h ^ 2 * q₂ ν A B φ z + h ^ 3 * q₃ ν A B φ z) =
        ∑ b, ν.real {b} * (φ (F h (z, b)) - (φ z + h * along (A b) φ z +
        h ^ 2 * (1 / 2 * along (A b) (along (A b) φ) z + along (B b) φ z) +
        h ^ 3 * (1 / 6 * along (A b) (along (A b) (along (A b) φ)) z + along (B b) (along (A b) φ) z))) := by
      rw [act, int_rk (mF h) hφ.1.1.continuous.measurable, integral_fintype (.of_finite)]
      simp only [q₁, q₂, q₃, smul_eq_mul, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, mul_sum]
      rw [← sum_mul, mass, one_mul]
      have r : ∀ (c : ℝ) (f : β → ℝ), ∑ b, ν.real {b} * (c * f b) = ∑ b, c * (ν.real {b} * f b) :=
        fun c f => sum_congr rfl fun b _ => by ring
      simp only [r]
    beta_reduce
    rw [e]
    calc _ ≤ ∑ b, ν.real {b} * (A₁ * A₂ * h ^ 4 * exp (θ * V z)) := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => ?_)
          rw [abs_mul, abs_of_nonneg measureReal_nonneg]
          exact mul_le_mul_of_nonneg_left (each b) measureReal_nonneg
      _ = _ := by rw [← sum_mul, mass, one_mul]

end RTS.RandomStep
