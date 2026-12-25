import RTS.Optimality.BoundAttained.NearTargetsDefs

/-!
# One step on truncated functions at all targets near a given one (paper: `thm:optimal`)

The target `π_t ∝ exp (-U - t ψ)` has the score `s - t p` with `p = ∇ψ`, and the generator at `π_t` is `G + t H` with `H = Hp p`. As in `StrnCut`
a test function is cut to zero where `e² V > 1`. The bounds of this module hold for one step of the kernel `k t e` with constants that do not
depend on `t`.
* `Hp_sq`: `H (φ²) = 2 φ H φ`, so `H` does not contribute to the variance.
* `step`: the mean of `φ` after one step changes by `e² (G φ + t H φ)` up to `O(e ^ (2 + j))`.
* `var`: the variance of `φ` after one step is `e² (G φ² - 2 φ G φ)` up to `O(e ^ (2 + j))`.
The module `LamKit` uses them for averages along a chain.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal ContDiff

namespace RTS.LamKitCut

open StepExpansion GrowWeight GrowBias StrnCut LamDefs ExplGrad
open TavgChain (vc)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {V : E × E → ℝ} {p : E → E} {φ : E × E → ℝ}

/-- `H` is a derivation: `H (φ²) = 2 φ H φ`. -/
theorem Hp_sq (h : ContDiff ℝ ∞ φ) (z : E × E) : Hp p (fun y => φ y ^ 2) z = 2 * φ z * Hp p φ z := by
  have g : gv (fun y => φ y ^ 2) z = (2 * φ z) • gv φ z := by
    refine ext_inner_right ℝ fun u => ?_
    have d : fderiv ℝ (fun y => φ y ^ 2) z (0, u) = 2 * (φ z * fderiv ℝ φ z (0, u)) := dir_sq h _ z
    rw [gv_inner, d, real_inner_smul_left, gv_inner]; ring
  rw [Hp, g, inner_smul_right, Hp]; ring

/-- The variance `X - Y²` for `X = a² + h q + r₁` and `Y = a + h b + r₂`. -/
theorem var_alg {a b q h u w r₁ r₂ A B C₁ C₂ : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (u0 : 0 ≤ u) (u1 : u ≤ 1) (hu : h ^ 2 ≤ u) (w0 : 0 ≤ w)
    (A0 : 0 ≤ A) (B0 : 0 ≤ B) (C0 : 0 ≤ C₂) (ha : |a| ≤ A * w) (hb : |b| ≤ B * w) (k₁ : |r₁| ≤ C₁ * u * w ^ 2) (k₂ : |r₂| ≤ C₂ * u * w) :
    |a ^ 2 + h * q + r₁ - (a + h * b + r₂) ^ 2 - h * (q - 2 * a * b)| ≤ (C₁ + B ^ 2 + 2 * (A + B) * C₂ + C₂ ^ 2) * u * w ^ 2 := by
  have t : a ^ 2 + h * q + r₁ - (a + h * b + r₂) ^ 2 - h * (q - 2 * a * b) = r₁ - h ^ 2 * b ^ 2 - 2 * (a + h * b) * r₂ - r₂ ^ 2 := by ring
  rw [t]
  have y1 : |h ^ 2 * b ^ 2| ≤ B ^ 2 * u * w ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity), abs_pow]
    calc _ ≤ u * (B * w) ^ 2 := by gcongr
      _ = _ := by ring
  have y2 : |2 * (a + h * b) * r₂| ≤ 2 * (A + B) * C₂ * u * w ^ 2 := by
    have : |a + h * b| ≤ (A + B) * w := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg h0]
      calc _ ≤ A * w + 1 * (B * w) := by gcongr
        _ = _ := by ring
    rw [abs_mul, abs_mul, abs_two]
    calc _ ≤ 2 * ((A + B) * w) * (C₂ * u * w) := by gcongr
      _ = _ := by ring
  have y3 : |r₂ ^ 2| ≤ C₂ ^ 2 * u * w ^ 2 := by
    rw [abs_pow]
    calc _ ≤ (C₂ * u * w) ^ 2 := by gcongr
      _ = C₂ ^ 2 * (u * u) * w ^ 2 := by ring
      _ ≤ C₂ ^ 2 * (u * 1) * w ^ 2 := by gcongr
      _ = _ := by ring
  have z1 := abs_sub (r₁ - h ^ 2 * b ^ 2 - 2 * (a + h * b) * r₂) (r₂ ^ 2)
  have z2 := abs_sub (r₁ - h ^ 2 * b ^ 2) (2 * (a + h * b) * r₂)
  have z3 := abs_sub r₁ (h ^ 2 * b ^ 2)
  linarith

variable [MeasurableSpace E] [BorelSpace E] {ρ : Measure (E × E)} {k : ℝ → ℝ → Kernel (E × E) (E × E)} {G : (E × E → ℝ) → E × E → ℝ}
  {e₀ θ : ℝ} {j : ℕ}

/-- The growth condition for a fixed `t`. -/
theorem tame_at (K : KitP V ρ k G p e₀ j) {t : ℝ} (ht : |t| ≤ 1) : Tame V e₀ (k t) := fun θ θ0 => by
  obtain ⟨η, A, η0, A0, h⟩ := K.tame θ θ0
  exact ⟨η, A, η0, A0, h t ht⟩

/-- **The mean of a truncated function after one step**, uniformly in `t`. -/
theorem step (K : KitP V ρ k G p e₀ j) (hφ : Test V {0} φ) (θ0 : 0 < θ) :
    ∃ C, 0 ≤ C ∧ ∀ t, |t| ≤ 1 → ∀ e, 0 < e → e ≤ e₀ → ∀ z,
      |act (k t e) (tr V e φ) z - (tr V e φ z + e ^ 2 * (tr V e (G φ) z + t * tr V e (Hp p φ) z))| ≤ C * e ^ (2 + j) * wt θ (e ^ 2) (V z) := by
  have mk := K.markov
  have V0 := K.V0
  have mV := K.cV.measurable
  have mφ : Measurable φ := hφ.1.1.continuous.measurable
  have sφ := hφ.1.slow'
  obtain ⟨η, B, η0, B0, hB⟩ := K.tame (θ / 2) (half_pos θ0)
  obtain ⟨A₁, A10, h₁⟩ := sφ (η / 2) (half_pos η0)
  obtain ⟨A₂, A20, h₂⟩ := sφ (θ / 4) (by positivity)
  obtain ⟨A, A0, hA⟩ := K.ex φ hφ (θ / 2) (half_pos θ0)
  obtain ⟨c₁, hc₁⟩ : ∃ c, c = (Nat.factorial 2 : ℝ) / (η / 2) ^ 2 := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c, c = (Nat.factorial 2 : ℝ) / (θ / 4) ^ 2 := ⟨_, rfl⟩
  have c10 : 0 ≤ c₁ := by rw [hc₁]; positivity
  have c20 : 0 ≤ c₂ := by rw [hc₂]; positivity
  refine ⟨A + A₁ * B * c₁ + A₂ * c₂, by positivity, fun t ht e e0 he z => ?_⟩
  have h0 : 0 < e ^ 2 := by positivity
  have v := V0 z
  have pw : (e ^ 2) ^ 2 ≤ e ^ (2 + j) := by
    rw [← pow_mul]; exact pow_le_pow_of_le_one e0.le (he.trans K.e1) (by have := K.hj; omega)
  have s1 := exp_small (half_pos η0) 2 h0
  have s2 := exp_small (by positivity : 0 < θ / 4) 2 h0
  rw [← hc₁] at s1
  rw [← hc₂] at s2
  have w0 := (wt_pos (θ := θ) h0 v).le
  have iφ := slow_integrable (tame_at K ht) mφ mV sφ e0 he z
  have mt := tr_meas mV mφ e
  have it : Integrable (tr V e φ) (k t e z) := iφ.mono mt.aestronglyMeasurable (.of_forall fun y => tr_abs e φ y)
  by_cases hz : e ^ 2 * V z ≤ 1
  · have near := wt_near h0 θ0.le v ((le_inv e0).mp hz)
    rw [tr_near hz, tr_near hz, tr_near hz]
    obtain ⟨ie, le⟩ := of_lint (w := fun y => exp (η * V y)) (by fun_prop) (fun y => (exp_pos _).le) (by positivity) (hB t ht e e0 he z)
    have d : |∫ y, (φ y - tr V e φ y) ∂k t e z| ≤ A₁ * exp (-(η / 2 / e ^ 2)) * (B * exp (θ / 2 * V z)) := by
      have pt : ∀ y, ‖φ y - tr V e φ y‖ ≤ A₁ * exp (-(η / 2 / e ^ 2)) * exp (η * V y) := fun y => by
        by_cases hy : e ^ 2 * V y ≤ 1
        · rw [tr_near hy, sub_self, norm_zero]; positivity
        · rw [tr_far hy, sub_zero, Real.norm_eq_abs, mul_assoc, ← exp_add]
          refine (h₁ y).trans ?_
          gcongr
          have a : 1 / e ^ 2 ≤ V y := (not_le.mp fun h => hy ((le_inv e0).mpr h)).le
          have : η / 2 * (1 / e ^ 2) ≤ η / 2 * V y := by gcongr
          have q : η / 2 / e ^ 2 = η / 2 * (1 / e ^ 2) := by ring
          rw [q]; linarith
      refine (norm_integral_le_of_norm_le (ie.const_mul _) (.of_forall pt)).trans ?_
      rw [integral_const_mul]; gcongr
    have eq : act (k t e) (tr V e φ) z = act (k t e) φ z - ∫ y, (φ y - tr V e φ y) ∂k t e z := by
      rw [integral_sub iφ it, act, act]; ring
    rw [eq]
    have a := hA t ht e e0 he z
    have x : act (k t e) φ z - ∫ y, (φ y - tr V e φ y) ∂k t e z - (φ z + e ^ 2 * (G φ z + t * Hp p φ z)) =
        (act (k t e) φ z - (φ z + e ^ 2 * (G φ z + t * Hp p φ z))) - ∫ y, (φ y - tr V e φ y) ∂k t e z := by ring
    rw [x]
    refine (abs_sub _ _).trans ((add_le_add a d).trans ?_)
    have a1 : A * e ^ (2 + j) * exp (θ / 2 * V z) ≤ A * e ^ (2 + j) * wt θ (e ^ 2) (V z) := by gcongr
    have a2 : A₁ * exp (-(η / 2 / e ^ 2)) * (B * exp (θ / 2 * V z)) ≤ A₁ * B * c₁ * e ^ (2 + j) * wt θ (e ^ 2) (V z) := by
      calc _ ≤ A₁ * (c₁ * e ^ (2 + j)) * (B * wt θ (e ^ 2) (V z)) := by gcongr; exact s1.trans (by gcongr)
        _ = _ := by ring
    have a3 : 0 ≤ A₂ * c₂ * e ^ (2 + j) * wt θ (e ^ 2) (V z) := by positivity
    linarith
  · have a : 1 / e ^ 2 ≤ V z := (not_le.mp fun h => hz ((le_inv e0).mpr h)).le
    have far := wt_far h0 θ0.le v le_rfl a
    rw [tr_far hz, tr_far hz, tr_far hz, mul_zero, add_zero, mul_zero, add_zero, sub_zero]
    have b : |act (k t e) (tr V e φ) z| ≤ A₂ * exp (θ / 4 / e ^ 2) := by
      have := norm_integral_le_of_norm_le_const (μ := k t e z) (f := tr V e φ)
        (.of_forall fun y => (Real.norm_eq_abs _).trans_le (tr_bd e0 (by positivity) A20 h₂ y))
      rw [probReal_univ, mul_one, Real.norm_eq_abs] at this
      exact this
    have x : exp (θ / 4 / e ^ 2) = exp (-(θ / 4 / e ^ 2)) * exp (θ / 2 * 1 / e ^ 2) := by rw [← exp_add]; congr 1; ring
    have a1 : A₂ * exp (θ / 4 / e ^ 2) ≤ A₂ * c₂ * e ^ (2 + j) * wt θ (e ^ 2) (V z) := by
      calc _ ≤ A₂ * ((c₂ * e ^ (2 + j)) * wt θ (e ^ 2) (V z)) := by rw [x]; gcongr; exact s2.trans (by gcongr)
        _ = _ := by ring
    have a2 : 0 ≤ (A + A₁ * B * c₁) * e ^ (2 + j) * wt θ (e ^ 2) (V z) := by positivity
    linarith

/-- **The variance of a truncated function after one step**, uniformly in `t`. The leading term does not depend on `t`. -/
theorem var (K : KitP V ρ k G p e₀ j) (hφ : Test V {0} φ) (θ0 : 0 < θ) :
    ∃ C, 0 ≤ C ∧ ∀ t, |t| ≤ 1 → ∀ e, 0 < e → e ≤ e₀ → ∀ z,
      |vc (k t e) (tr V e φ) z - e ^ 2 * tr V e (fun y => G (fun y => φ y ^ 2) y - 2 * φ y * G φ y) z| ≤ C * e ^ (2 + j) * wt θ (e ^ 2) (V z) := by
  have V0 := K.V0
  have tq : Test V {0} fun z => φ z ^ 2 := test_sq V0 hφ
  obtain ⟨C₁, C10, h₁⟩ := step K tq θ0
  obtain ⟨C₂, C20, h₂⟩ := step K hφ (half_pos θ0)
  obtain ⟨A, A0, hA⟩ := hφ.1.slow' (θ / 2 / 2) (by positivity)
  obtain ⟨B, B0, hB⟩ := (K.tG φ hφ).1.slow' (θ / 2 / 2) (by positivity)
  obtain ⟨B', B0', hB'⟩ := (K.tH φ hφ).1.slow' (θ / 2 / 2) (by positivity)
  refine ⟨C₁ + (B + B') ^ 2 + 2 * (A + (B + B')) * C₂ + C₂ ^ 2, by positivity, fun t ht e e0 he z => ?_⟩
  have h0 : 0 < e ^ 2 := by positivity
  have e1 := he.trans K.e1
  have w2 := wt_half (θ := θ) h0 (V0 z)
  have w0 := (wt_pos (θ := θ / 2) h0 (V0 z)).le
  have b0 : |tr V e (G φ) z + t * tr V e (Hp p φ) z| ≤ (B + B') * wt (θ / 2) (e ^ 2) (V z) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, add_mul]
    refine add_le_add (tr_le V0 e0 (half_pos θ0).le B0 hB z) ?_
    calc _ ≤ 1 * (B' * wt (θ / 2) (e ^ 2) (V z)) := by gcongr; exact tr_le V0 e0 (half_pos θ0).le B0' hB' z
      _ = _ := one_mul _
  have sq : ∫ y, tr V e φ y ^ 2 ∂k t e z = act (k t e) (tr V e fun y => φ y ^ 2) z := integral_congr_ae (.of_forall fun y => tr_sq e φ y)
  have ta : tr V e (fun y => φ y ^ 2) z = tr V e φ z ^ 2 := (tr_sq e φ z).symm
  have tb : tr V e (fun y => G (fun y => φ y ^ 2) y - 2 * φ y * G φ y) z =
      tr V e (G fun y => φ y ^ 2) z - 2 * tr V e φ z * tr V e (G φ) z := by unfold tr; split_ifs <;> simp
  have tc : tr V e (Hp p fun y => φ y ^ 2) z = 2 * tr V e φ z * tr V e (Hp p φ) z := by
    unfold tr; split_ifs
    · exact Hp_sq hφ.1.1 z
    · simp
  have r1 := h₁ t ht e e0 he z
  have r2 := h₂ t ht e e0 he z
  rw [ta, tc, ← w2] at r1
  rw [vc, sq, tb, ← w2]
  change |_ - (act (k t e) (tr V e φ) z) ^ 2 - _| ≤ _
  have := var_alg (q := tr V e (G fun y => φ y ^ 2) z + t * (2 * tr V e φ z * tr V e (Hp p φ) z)) h0.le (pow_le_one₀ e0.le e1)
    (by positivity : 0 ≤ e ^ (2 + j)) (pow_le_one₀ e0.le e1)
    (by rw [← pow_mul]; exact pow_le_pow_of_le_one e0.le e1 (by have := K.hj; omega)) w0 A0 (by positivity) C20
    (tr_le V0 e0 (half_pos θ0).le A0 hA z) b0 r1 r2
  refine (le_of_eq (congrArg _ ?_)).trans this
  ring

end RTS.LamKitCut
