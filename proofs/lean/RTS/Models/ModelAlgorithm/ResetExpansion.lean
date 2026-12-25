import RTS.Models.ModelAlgorithm.ModelVelocityRefresh

/-!
# The expansion of a random step after a restart (paper: `thm:models`)

For fields of any growth no explicit step has an expansion with a remainder that is small everywhere. `restart U l z₀` leaves a state
`z` with `U z ≤ l` where it is and moves every other state to the fixed state `z₀`. `reset_expands` shows that a random step after
such a restart has the expansion of the step itself, with the remainder `O(h⁴)` on the whole space, for functions that grow more
slowly than `exp (θ V)` for every `θ > 0`. On the region `U ≤ l h` this is Taylor's formula. Outside the region all terms are bounded
by slow functions, and the powers of `h` that are missing are made up for by the growth of `exp (θ V)` (`MdlRunRegion.out`).
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.MdlRunReset

open DerivNorm ChainPoisson StepExpansion CurveTaylor RandomStep

section restart
variable {Z : Type*} {V : Z → ℝ} {l : ℝ} {z₀ z : Z}

/-- States with `V ≤ l` stay, all others move to `z₀`. -/
noncomputable def restart (V : Z → ℝ) (l : ℝ) (z₀ z : Z) : Z := if V z ≤ l then z else z₀

theorem restart_in (h : V z ≤ l) : restart V l z₀ z = z := if_pos h

theorem restart_out (h : l < V z) : restart V l z₀ z = z₀ := if_neg (not_le.mpr h)

theorem restart_le (h : V z₀ ≤ l) (z : Z) : V (restart V l z₀ z) ≤ l := by
  rcases le_or_gt (V z) l with a | a
  · rwa [restart_in a]
  · rwa [restart_out a]

/-- A restart raises a nonnegative function by at most its value at `z₀`. -/
theorem restart_add {W : Z → ℝ} (W0 : ∀ z, 0 ≤ W z) (z : Z) : W (restart V l z₀ z) ≤ W z + W z₀ := by
  rcases le_or_gt (V z) l with a | a
  · rw [restart_in a]; linarith [W0 z₀]
  · rw [restart_out a]; linarith [W0 z]

theorem restart_meas [MeasurableSpace Z] (mV : Measurable V) (l : ℝ) (z₀ : Z) : Measurable (restart V l z₀) :=
  Measurable.ite (measurableSet_le mV measurable_const) measurable_id measurable_const

end restart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {V : E × E → ℝ} {Γ : Set E} {β : Type*}

/-- Smooth slow fields with values in `W`, the first of which does not change along `W`. -/
structure Flds (V : E × E → ℝ) (Γ : Set E) (W : Submodule ℝ (E × E)) (A B : β → E × E → E × E) : Prop where
  scA : ∀ b, SC V (A b)
  scB : ∀ b, SC V (B b)
  invA : ∀ b, ∀ g ∈ Γ, ∀ z : E × E, A b (z + (g, 0)) = A b z
  invB : ∀ b, ∀ g ∈ Γ, ∀ z : E × E, B b (z + (g, 0)) = B b z
  memA : ∀ b z, A b z ∈ W
  memB : ∀ b z, B b z ∈ W
  froz : ∀ b z, ∀ w ∈ W, A b (z + w) = A b z

theorem slow_abs {f : E × E → ℝ} (hf : Slow V f) : Slow V fun z => |f z| := hf.mono fun z => by rw [abs_abs]

/-- A function that is slow for a weight is slow for every larger weight. -/
theorem sc_le {V' : E × E → ℝ} (le : ∀ z, V z ≤ V' z) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E × E → G}
    (h : SC V f) : SC V' f := ⟨h.1, fun k θ hθ => by
  obtain ⟨C, C0, hC⟩ := h.2 k θ hθ
  exact ⟨C, C0, fun z => (hC z).trans (by gcongr; exact le z)⟩⟩

/-- Derivatives with the fields frozen at a point are the iterated derivatives along the fields. -/
theorem frozen [Fintype β] {W : Submodule ℝ (E × E)} {A B : β → E × E → E × E} (hV : ∀ z, 0 ≤ V z) (hF : Flds V Γ W A B)
    {φ : E × E → ℝ} (hφ : SC V φ) (b : β) (z : E × E) :
    dir (A b z) φ z = along (A b) φ z ∧ dir (B b z) φ z = along (B b) φ z ∧
    dir (A b z) (dir (A b z) φ) z = along (A b) (along (A b) φ) z ∧
    dir (A b z) (dir (A b z) (dir (A b z) φ)) z = along (A b) (along (A b) (along (A b) φ)) z ∧
    dir (B b z) (dir (A b z) φ) z = along (B b) (along (A b) φ) z := by
  -- the size conditions of `RandomStep.frozen` hold for a larger weight
  let V' : E × E → ℝ := fun z => V z + ∑ b, (‖A b z‖ ^ 2 + ‖B b z‖ ^ 2)
  have s0 : ∀ z, 0 ≤ ∑ b, (‖A b z‖ ^ 2 + ‖B b z‖ ^ 2) := fun z => sum_nonneg fun _ _ => by positivity
  have le : ∀ z, V z ≤ V' z := fun z => le_add_of_nonneg_right (s0 z)
  have one : ∀ b z, ‖A b z‖ ^ 2 + ‖B b z‖ ^ 2 ≤ 1 * (1 + V' z) := fun b z => by
    have := single_le_sum (f := fun b => ‖A b z‖ ^ 2 + ‖B b z‖ ^ 2) (fun _ _ => by positivity) (mem_univ b)
    have v := hV z
    simp only [V']; linarith
  exact RandomStep.frozen (V := V') (Γ := Γ) (N := W) (R := 1) ⟨zero_le_one, fun b => sc_le le (hF.scA b), fun b => sc_le le (hF.scB b),
    hF.invA, hF.invB, hF.memA, hF.memB, hF.froz, fun b z => by have := one b z; linarith [sq_nonneg ‖B b z‖],
    fun b z => by have := one b z; linarith [sq_nonneg ‖A b z‖]⟩ (sc_le le hφ) b z

/-- What the step `f h` has to satisfy on the region `U ≤ l h`: the curve `z + u A z + u² B z`, `u ≤ h`, and the segment from its
end to the new state raise `V` by at most one, and the new state is within `h⁴ G z` of the end of the curve. Outside the region
`h ^ 4` is made up for by every exponential of `V`. -/
structure Local (V U : E × E → ℝ) (A B : β → E × E → E × E) (f : ℝ → (E × E) × β → E × E) (l : ℝ → ℝ) (z₀ : E × E)
    (G : E × E → ℝ) (h₀ : ℝ) : Prop where
  far : ∀ θ : ℝ, 0 < θ → ∃ C : ℝ, 0 ≤ C ∧ ∀ h, 0 < h → h ≤ h₀ → ∀ z, l h < U z → 1 ≤ C * h ^ 4 * exp (θ * V z)
  start : ∀ h, 0 < h → h ≤ h₀ → U z₀ ≤ l h
  curve : ∀ h, 0 < h → h ≤ h₀ → ∀ z b, U z ≤ l h → ∀ u ∈ Set.Icc 0 h, V (crv z (A b z) (B b z) u) ≤ V z + 1
  seg : ∀ h, 0 < h → h ≤ h₀ → ∀ z b, U z ≤ l h → ∀ t ∈ Set.Icc (0 : ℝ) 1,
    V (crv z (A b z) (B b z) h + t • (f h (z, b) - crv z (A b z) (B b z) h)) ≤ V z + 1
  err : ∀ h, 0 < h → h ≤ h₀ → ∀ z b, U z ≤ l h → ‖f h (z, b) - crv z (A b z) (B b z) h‖ ≤ h ^ 4 * G z

theorem Local.step {U : E × E → ℝ} {A B : β → E × E → E × E} {f : ℝ → (E × E) × β → E × E} {l : ℝ → ℝ} {z₀ : E × E}
    {G : E × E → ℝ} {h₀ h : ℝ} (R : Local V U A B f l z₀ G h₀) (h0 : 0 < h) (h1 : h ≤ h₀) {z : E × E} (hz : U z ≤ l h) (b : β) :
    V (f h (z, b)) ≤ V z + 1 := by
  have := R.seg h h0 h1 z b hz 1 ⟨zero_le_one, le_rfl⟩
  rwa [one_smul, add_sub_cancel] at this

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Fintype β] [MeasurableSpace β]
  [MeasurableSingletonClass β]

set_option maxHeartbeats 1000000 in
/-- **Expansion of a random step after a restart.** -/
theorem reset_expands {U : E × E → ℝ} (mU : Measurable U) {W : Submodule ℝ (E × E)} {A B : β → E × E → E × E}
    (hV : ∀ z, 0 ≤ V z) (mV : Measurable V)
    (hF : Flds V Γ W A B) {ν : Measure β} [IsProbabilityMeasure ν] {f : ℝ → (E × E) × β → E × E} (mf : ∀ h, Measurable (f h))
    {h₀ : ℝ} (hh : h₀ ≤ 1) {l : ℝ → ℝ} {z₀ : E × E} {G : E × E → ℝ} (sG : Slow V G) (R : Local V U A B f l z₀ G h₀) :
    Expands V Γ h₀ (fun h => rk ν fun p : (E × E) × β => f h (restart U (l h) z₀ p.1, p.2)) (q₁ ν A) (q₂ ν A B) (q₃ ν A B) := by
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
  have mass : ∑ b, ν.real {b} = 1 := by
    have := integral_fintype (μ := ν) (f := fun _ : β => (1 : ℝ)) (by simp)
    simpa using this.symm
  have mF : ∀ h, Measurable fun p : (E × E) × β => f h (restart U (l h) z₀ p.1, p.2) := fun h =>
    (mf h).comp (((restart_meas mU (l h) z₀).comp measurable_fst).prodMk measurable_snd)
  refine ⟨fun θ hθ => ?_, fun φ hφ => sumT fun b => smulT _ (alA b hφ),
    fun φ hφ => sumT fun b => smulT _ (addT (smulT _ (alA b (alA b hφ))) (alB b hφ)),
    fun φ hφ => sumT fun b => smulT _ (addT (smulT _ (alA b (alA b (alA b hφ)))) (alB b (alA b hφ))),
    fun φ hφ θ hθ => ?_⟩
  · -- the weight grows by a constant factor
    refine ⟨θ, exp (θ * (1 + V z₀)), hθ, (exp_pos _).le, fun h h0 h1 z => ?_⟩
    rw [lint_rk (mF h) (by fun_prop)]
    calc _ ≤ ∫⁻ _ : β, ENNReal.ofReal (exp (θ * (1 + V z₀)) * exp (θ * V z)) ∂ν := by
          refine lintegral_mono fun b => ENNReal.ofReal_le_ofReal ?_
          rw [← exp_add]
          refine exp_le_exp.mpr ?_
          have a := R.step h0 h1 (restart_le (R.start h h0 h1) z) b
          have c := restart_add (V := U) (l := l h) (z₀ := z₀) hV z
          have := mul_le_mul_of_nonneg_left (a.trans (add_le_add c le_rfl)) hθ.le
          linarith
      _ = _ := by simp
  -- the remainder
  have θ2 := half_pos hθ
  let m : E × E → ℝ := fun z => 1 + ∑ b, (‖A b z‖ + ‖B b z‖)
  have sm : Slow V m := (Slow.const hV 1).add (Slow.sum _ hV fun b _ => (hF.scA b).slow.add (hF.scB b).slow)
  let a1 : β → E × E → ℝ := fun b => along (A b) φ
  let a2 : β → E × E → ℝ := fun b z => 1 / 2 * along (A b) (along (A b) φ) z + along (B b) φ z
  let a3 : β → E × E → ℝ := fun b z => 1 / 6 * along (A b) (along (A b) (along (A b) φ)) z + along (B b) (along (A b) φ) z
  have sT : Slow V fun z => |φ z| + ∑ b, (|a1 b z| + |a2 b z| + |a3 b z|) := by
    refine (slow_abs hφ.1.slow').add (Slow.sum _ hV fun b _ => ((slow_abs ?_).add (slow_abs ?_)).add (slow_abs ?_))
    · exact (alA b hφ).1.slow'
    · exact ((alA b (alA b hφ)).1.slow'.const_mul _).add (alB b hφ).1.slow'
    · exact ((alA b (alA b (alA b hφ))).1.slow'.const_mul _).add (alB b (alA b hφ)).1.slow'
  obtain ⟨A₁, A10, hA₁⟩ := hφ.1.2 4 (θ / 2) θ2
  obtain ⟨A₂, A20, hA₂⟩ := (((sm.pow hV 4).const_mul 21).add (slow_abs sG)) (θ / 2) θ2
  obtain ⟨A₃, A30, hA₃⟩ := hφ.1.slow' 1 one_pos
  obtain ⟨A₄, A40, hA₄⟩ := ((Slow.const hV (A₃ * exp (V z₀ + 1))).add sT) (θ / 2) θ2
  obtain ⟨C, C0, hC⟩ := R.far (θ / 2) θ2
  refine ⟨A₁ * exp (θ / 2) * A₂ + A₄ * C, by positivity, fun h h0 h1 z => ?_⟩
  have h1' := h1.trans hh
  have ee : exp (θ * V z) = exp (θ / 2 * V z) * exp (θ / 2 * V z) := by rw [← exp_add]; congr 1; ring
  obtain ⟨X, hX⟩ : ∃ X, X = exp (θ / 2 * V z) := ⟨_, rfl⟩
  have X0 : 0 < X := by rw [hX]; exact exp_pos _
  have each : ∀ b, |φ (f h (restart U (l h) z₀ z, b)) - (φ z + h * a1 b z + h ^ 2 * a2 b z + h ^ 3 * a3 b z)| ≤
      (A₁ * exp (θ / 2) * A₂ + A₄ * C) * h ^ 4 * exp (θ * V z) := by
    intro b
    rcases le_or_gt (U z) (l h) with hz | hz
    · -- on the region: Taylor's formula and the distance to the curve
      rw [restart_in hz]
      obtain ⟨f1, f2, f3, f4, f5⟩ := frozen hV hF hφ.1 b z
      obtain ⟨K, hK⟩ : ∃ K, K = A₁ * exp (θ / 2) * X := ⟨_, rfl⟩
      have K0 : 0 ≤ K := by rw [hK]; positivity
      have bd : ∀ y, V y ≤ V z + 1 → dn 4 φ y ≤ K := fun y hy => by
        have := hA₁ y
        rw [abs_of_nonneg (dn_nonneg _ _ _)] at this
        refine this.trans ?_
        rw [hK, hX, mul_assoc, ← exp_add]
        gcongr
        nlinarith
      have mb := single_le_sum (f := fun b => ‖A b z‖ + ‖B b z‖) (fun _ _ => by positivity) (mem_univ b)
      beta_reduce at mb
      have m1 : 1 ≤ m z := le_add_of_nonneg_right (sum_nonneg fun _ _ => by positivity)
      have c4 := curve4 hφ.1.1 (z := z) (a := A b z) (b := B b z) h0.le h1' (m := m z)
        (by simp only [m]; linarith [norm_nonneg (B b z)]) (by simp only [m]; linarith [norm_nonneg (A b z)]) m1
        (N := m z ^ 4 * K) (fun u hu => by gcongr; exact bd _ (R.curve h h0 h1 z b hz u hu))
      rw [f1, f2, f3, f4, f5] at c4
      change |φ (crv z (A b z) (B b z) h) - _| ≤ _ at c4
      have e4 : |φ (f h (z, b)) - φ (crv z (A b z) (B b z) h)| ≤ K * (h ^ 4 * |G z|) := by
        have := (convex_segment (𝕜 := ℝ) (crv z (A b z) (B b z) h) (f h (z, b))).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
          (f := φ) (C := K) (fun y _ => (hφ.1.1.differentiable (by simp)).differentiableAt) (fun y hy => ?_)
          (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
        · refine this.trans (mul_le_mul_of_nonneg_left ((R.err h h0 h1 z b hz).trans ?_) K0)
          gcongr; exact le_abs_self _
        · rw [segment_eq_image'] at hy
          obtain ⟨t, ht, rfl⟩ := hy
          rw [ChainGenerator.norm_fderiv1]
          exact (le_dn (by norm_num : 1 ≤ 4) φ _).trans (bd _ (R.seg h h0 h1 z b hz t ht))
      have a2' := (le_abs_self _).trans (hA₂ z)
      beta_reduce at a2'
      rw [← hX] at a2'
      have := abs_add_le (φ (f h (z, b)) - φ (crv z (A b z) (B b z) h)) (φ (crv z (A b z) (B b z) h) -
        (φ z + h * along (A b) φ z + h ^ 2 * (1 / 2 * along (A b) (along (A b) φ) z + along (B b) φ z) +
          h ^ 3 * (1 / 6 * along (A b) (along (A b) (along (A b) φ)) z + along (B b) (along (A b) φ) z)))
      rw [sub_add_sub_cancel] at this
      calc _ ≤ K * (h ^ 4 * |G z|) + 21 * (m z ^ 4 * K) * h ^ 4 := this.trans (add_le_add e4 c4)
        _ = K * h ^ 4 * (21 * m z ^ 4 + |G z|) := by ring
        _ ≤ K * h ^ 4 * (A₂ * X) := by gcongr
        _ = A₁ * exp (θ / 2) * A₂ * h ^ 4 * exp (θ * V z) := by rw [hK, ee, ← hX]; ring
        _ ≤ _ := by gcongr; linarith [mul_nonneg A40 C0]
    · -- outside the region: all terms are slow
      rw [restart_out hz]
      have b1 : |φ (f h (z₀, b))| ≤ A₃ * exp (V z₀ + 1) := by
        refine (hA₃ _).trans ?_
        rw [one_mul]
        gcongr
        exact R.step h0 h1 (R.start h h0 h1) b
      have b2 : |φ z + h * a1 b z + h ^ 2 * a2 b z + h ^ 3 * a3 b z| ≤ |φ z| + ∑ b, (|a1 b z| + |a2 b z| + |a3 b z|) := by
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
      have b4 := (le_abs_self _).trans (hA₄ z)
      beta_reduce at b4
      have big := hC h h0 h1 z hz
      rw [← hX] at b4 big
      calc _ ≤ A₃ * exp (V z₀ + 1) + (|φ z| + ∑ b, (|a1 b z| + |a2 b z| + |a3 b z|)) := (abs_sub _ _).trans (add_le_add b1 b2)
        _ ≤ A₄ * X := b4
        _ ≤ A₄ * X * (C * h ^ 4 * X) := le_mul_of_one_le_right (by positivity) big
        _ = A₄ * C * h ^ 4 * exp (θ * V z) := by rw [ee, ← hX]; ring
        _ ≤ _ := by gcongr; have : 0 ≤ A₁ * exp (θ / 2) * A₂ := by positivity
                    linarith
  have e : act (rk ν fun p : (E × E) × β => f h (restart U (l h) z₀ p.1, p.2)) φ z -
      (φ z + h * q₁ ν A φ z + h ^ 2 * q₂ ν A B φ z + h ^ 3 * q₃ ν A B φ z) =
      ∑ b, ν.real {b} * (φ (f h (restart U (l h) z₀ z, b)) - (φ z + h * a1 b z + h ^ 2 * a2 b z + h ^ 3 * a3 b z)) := by
    rw [act, int_rk (mF h) hφ.1.1.continuous.measurable, integral_fintype (.of_finite)]
    simp only [q₁, q₂, q₃, a1, a2, a3, smul_eq_mul, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, mul_sum]
    rw [← sum_mul, mass, one_mul]
    have r : ∀ (c : ℝ) (f : β → ℝ), ∑ b, ν.real {b} * (c * f b) = ∑ b, c * (ν.real {b} * f b) :=
      fun c f => sum_congr rfl fun b _ => by ring
    simp only [r]
  beta_reduce
  rw [e]
  calc _ ≤ ∑ b, ν.real {b} * ((A₁ * exp (θ / 2) * A₂ + A₄ * C) * h ^ 4 * exp (θ * V z)) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => ?_)
        rw [abs_mul, abs_of_nonneg measureReal_nonneg]
        exact mul_le_mul_of_nonneg_left (each b) measureReal_nonneg
    _ = _ := by rw [← sum_mul, mass, one_mul]

end RTS.MdlRunReset
