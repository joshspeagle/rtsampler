import RTS.Optimality.BoundAttained.NearTargetsTaylorMeans

/-!
# One step with random kicks: the expansion of the kernel (paper: `thm:optimal`)

`expand`: for kicks that satisfy `LamDefs.KickM` the kernel of one step acts on a smooth function `φ` whose derivatives grow more slowly than every `exp (θ V)` as
`φ + e² (genM s G φ + t Hp p φ) + O(e⁴)`, uniformly in the targets `|t| ≤ 1` and in the steps `0 < e ≤ e₀`. The proof has three parts.
* `tay_mean`: the mean of the Taylor polynomial of `LamStepForm.taylor` is `φ + e² gat`, where `gat` is the generator with the coefficients at the midpoint.
* `rem_mean`: the remainder of the Taylor formula has the mean `O(e⁴)`, by the bounds of `LamTame` for the energy along the step.
* `LamStepForm.gat_lip`: the coefficients at the midpoint may be replaced by those at the position, at the cost `O(e⁴)`.
`Coef` collects the bounds for the coefficients, and `coef` proves them for a Lipschitz score and for a shift and a friction matrix with bounded derivatives.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.LamStep

open LamDefs LamTame LamStepForm LamStepMean DerivNorm StepExpansion DuoMatrix
open CovaStep (hv lv)
open ChainStep (mid)
open CutSharp (BD)

section coefficients

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {s p : E → E} {G : E → E →L[ℝ] E} {L t e : ℝ}

/-- **Bounds for the coefficients.** The number `L` is a Lipschitz constant of the score `s`, the shift `p` and the friction matrix `G`, and it bounds `p`, `G` and
the score at the origin. -/
structure Coef (s p : E → E) (G : E → E →L[ℝ] E) (L : ℝ) : Prop where
  L0 : 0 ≤ L
  ls : ∀ x y, ‖s x - s y‖ ≤ L * ‖x - y‖
  lp : ∀ x y, ‖p x - p y‖ ≤ L * ‖x - y‖
  lG : ∀ x y, ‖G x - G y‖ ≤ L * ‖x - y‖
  s0 : ‖s 0‖ ≤ L
  bp : ∀ x, ‖p x‖ ≤ L
  bG : ∀ x, ‖G x‖ ≤ L

theorem coef {L₀ : ℝ} (Ls : ∀ x y, ‖s x - s y‖ ≤ L₀ * ‖x - y‖) (bp : BD p) (bG : BD G) : ∃ L, Coef s p G L := by
  obtain ⟨a, a0, ha⟩ := bp.bound
  obtain ⟨b, b0, hb⟩ := bG.bound
  obtain ⟨c, c0, hc⟩ := bp.lip
  obtain ⟨d, d0, hd⟩ := bG.lip
  have s0 := norm_nonneg (s 0)
  have l0 := abs_nonneg L₀
  obtain ⟨L, hL⟩ : ∃ L, L = |L₀| + a + b + c + d + ‖s 0‖ := ⟨_, rfl⟩
  have up : ∀ {x y : E} {u m : ℝ}, u ≤ m * ‖x - y‖ → m ≤ L → u ≤ L * ‖x - y‖ := fun h k => h.trans (by gcongr)
  exact ⟨L, by rw [hL]; positivity, fun x y => up (Ls x y) (by rw [hL]; linarith [le_abs_self L₀]), fun x y => up (hc x y) (by rw [hL]; linarith),
    fun x y => up (hd x y) (by rw [hL]; linarith), by rw [hL]; linarith, fun x => (ha x).trans (by rw [hL]; linarith), fun x => (hb x).trans (by rw [hL]; linarith)⟩

/-- The midpoint is close to the position. -/
theorem mid_near (z : E × E) : ‖mid (e ^ 2) z - z.1‖ ≤ e ^ 2 * nz z := by
  have v : ‖z.2‖ ≤ nz z := (norm_snd_le z).trans (norm_le_nz z)
  have a : 0 ≤ e ^ 2 * ‖z.2‖ := by positivity
  rw [mid, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc _ ≤ e ^ 2 * ‖z.2‖ := by linarith
    _ ≤ _ := by gcongr

/-- The drift at the midpoint grows at most linearly. -/
theorem drift_le (C : Coef s p G L) (ht : |t| ≤ 1) (e0 : 0 < e) (e1 : e ≤ 1) (z : E × E) :
    ‖s (mid (e ^ 2) z) - t • p (mid (e ^ 2) z) - G (mid (e ^ 2) z) z.2‖ ≤ 5 * L * nz z := by
  have L0 := C.L0
  have n1 := one_le_nz z
  have v : ‖z.2‖ ≤ nz z := (norm_snd_le z).trans (norm_le_nz z)
  have x : ‖z.1‖ ≤ nz z := (norm_fst_le z).trans (norm_le_nz z)
  obtain ⟨y, hy⟩ : ∃ y, y = mid (e ^ 2) z := ⟨_, rfl⟩
  have ny : ‖y‖ ≤ 2 * nz z := by
    have a := mid_near (e := e) z
    rw [← hy] at a
    have b : e ^ 2 * nz z ≤ nz z := mul_le_of_le_one_left (by linarith) (pow_le_one₀ e0.le e1)
    linarith [norm_le_norm_add_norm_sub' y z.1]
  rw [← hy]
  have a1 : ‖s y‖ ≤ 3 * L * nz z := by
    have a := C.ls y 0
    rw [sub_zero] at a
    have b := norm_le_norm_add_norm_sub' (s y) (s 0)
    have c := mul_le_mul_of_nonneg_left ny L0
    nlinarith [C.s0, mul_le_mul_of_nonneg_left n1 L0]
  have a2 : ‖t • p y‖ ≤ L * nz z := by
    rw [norm_smul, Real.norm_eq_abs]
    exact ((mul_le_of_le_one_left (norm_nonneg _) ht).trans (C.bp y)).trans (le_mul_of_one_le_right L0 n1)
  have a3 : ‖G y z.2‖ ≤ L * nz z := ((G y).le_opNorm _).trans (mul_le_mul (C.bG y) v (norm_nonneg _) L0)
  calc _ ≤ ‖s y‖ + ‖t • p y‖ + ‖G y z.2‖ := (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ _ := by linarith

end coefficients

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {s p : E → E} {G : E → E →L[ℝ] E} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {q : Ω → ℝ} {r₁ r₂ : ℝ → ℝ → E × E → Ω → E}
  {e₀ R l t e L c₀ C₀ : ℝ} {V φ : E × E → ℝ}

/-- The integral of a linear combination of five functions and a constant. -/
theorem int_five [IsProbabilityMeasure P] {f₁ f₂ f₃ f₄ f₅ : Ω → ℝ} (i₁ : Integrable f₁ P) (i₂ : Integrable f₂ P) (i₃ : Integrable f₃ P)
    (i₄ : Integrable f₄ P) (i₅ : Integrable f₅ P) (a b c : ℝ) :
    Integrable (fun w => a + (f₁ w + 1 / 2 * f₂ w + b * f₃ w + c * f₄ w + b * f₅ w)) P ∧
      ∫ w, (a + (f₁ w + 1 / 2 * f₂ w + b * f₃ w + c * f₄ w + b * f₅ w)) ∂P =
        a + (∫ w, f₁ w ∂P + 1 / 2 * ∫ w, f₂ w ∂P + b * ∫ w, f₃ w ∂P + c * ∫ w, f₄ w ∂P + b * ∫ w, f₅ w ∂P) := by
  have j₂ := i₁.add (i₂.const_mul (1 / 2))
  have j₃ := j₂.add (i₃.const_mul b)
  have j₄ := j₃.add (i₄.const_mul c)
  have j₅ := j₄.add (i₅.const_mul b)
  refine ⟨(integrable_const a).add j₅, ?_⟩
  have k₁ := integral_add (integrable_const a) j₅
  have k₂ := integral_add j₄ (i₅.const_mul b)
  have k₃ := integral_add j₃ (i₄.const_mul c)
  have k₄ := integral_add j₂ (i₃.const_mul b)
  have k₅ := integral_add i₁ (i₂.const_mul (1 / 2))
  simp only [Pi.add_apply, integral_const_mul, integral_const, probReal_univ, one_smul] at k₁ k₂ k₃ k₄ k₅
  rw [k₁, k₂, k₃, k₄, k₅]

/-- The constant of `tay_mean`. -/
noncomputable def ct (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (P : Measure Ω) (q : Ω → ℝ) (R L : ℝ) : ℝ :=
  3 * R + (Module.finrank ℝ E) ^ 2 * R + (Module.finrank ℝ E) ^ 3 * R + 5 * L + 2 * R ^ 2 * mom P q 2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem ct_nonneg (R0 : 0 ≤ R) (L0 : 0 ≤ L) : 0 ≤ ct E P q R L := by
  have := mom_nonneg P q 2
  unfold ct; positivity

/-- **The mean of the Taylor polynomial** is `φ + e² gat`, the generator with the coefficients at the midpoint, up to `O(e⁴)`. -/
theorem tay_mean (K : KickM P q r₁ r₂ s p G e₀ R l) (C : Coef s p G L) (ht : |t| ≤ 1) (e0 : 0 < e) (he : e ≤ e₀) (z : E × E)
    (h : ContDiff ℝ ∞ φ) : Integrable (fun w => tay φ e z (r₁ t e z w) (r₂ t e z w)) P ∧
    |∫ w, tay φ e z (r₁ t e z w) (r₂ t e z w) ∂P - (φ z + e ^ 2 * gat s p G t φ (mid (e ^ 2) z) z)| ≤
      dn 4 φ z * (ct E P q R L * e ^ 4 * nz z ^ 4) := by
  have := K.prob
  have R0 := K.R0
  have L0 := C.L0
  have n1 := one_le_nz z
  obtain ⟨k, hk⟩ : ∃ k, k = dn 4 φ z := ⟨_, rfl⟩
  have k0 : 0 ≤ k := by rw [hk]; exact dn_nonneg _ _ _
  have dl := drift_le C ht e0 (he.trans K.e1) z
  obtain ⟨j₁, m₁⟩ := mean_lin K ht e0 he z (lv φ z) k0 (by rw [hk]; exact lv_le φ z)
  obtain ⟨j₂, m₂⟩ := mean_sq K ht e0 he z (hv φ z) k0 (by rw [hk]; exact hv_le φ z)
  obtain ⟨j₃, m₃⟩ := mean_pos K ht e0 he z (lx φ z) k0 (by rw [hk]; exact lx_le φ z)
  obtain ⟨j₄, m₄⟩ := mean_cub K ht e0 he z h
  obtain ⟨j₅, m₅⟩ := mean_mix K ht e0 he z (mx φ z) k0 (by rw [hk]; exact mx_le φ z) dl
  obtain ⟨J, I⟩ := int_five j₁ j₂ j₃ j₄ j₅ (φ z) (e ^ 2) (1 / 6)
  refine ⟨J, ?_⟩
  rw [← hk] at m₄ ⊢
  simp only [tay]
  rw [I, gat]
  obtain ⟨I₁, h₁⟩ : ∃ I₁, I₁ = ∫ w, lv φ z (r₂ t e z w) ∂P := ⟨_, rfl⟩
  obtain ⟨I₂, h₂⟩ : ∃ I₂, I₂ = ∫ w, hv φ z (r₂ t e z w) (r₂ t e z w) ∂P := ⟨_, rfl⟩
  obtain ⟨I₃, h₃⟩ : ∃ I₃, I₃ = ∫ w, lx φ z (z.2 + (1 / 2 : ℝ) • r₁ t e z w) ∂P := ⟨_, rfl⟩
  obtain ⟨I₄, h₄⟩ : ∃ I₄, I₄ = ∫ w, cv φ z (r₂ t e z w) ∂P := ⟨_, rfl⟩
  obtain ⟨I₅, h₅⟩ : ∃ I₅, I₅ = ∫ w, mx φ z (z.2 + (1 / 2 : ℝ) • r₁ t e z w) (r₂ t e z w) ∂P := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = lv φ z (s (mid (e ^ 2) z) - t • p (mid (e ^ 2) z) - G (mid (e ^ 2) z) z.2) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = ∑ i, hv φ z (bs E i) (G (mid (e ^ 2) z) (bs E i)) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = nz z := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = Module.finrank ℝ E := ⟨_, rfl⟩
  have d0 : 0 ≤ d := by rw [hd]; positivity
  have M0 := mom_nonneg P q 2
  rw [← h₁, ← hg, ← hN] at m₁
  rw [← h₂, ← hu, ← hN, ← hd] at m₂
  rw [← h₃, ← hN] at m₃
  rw [← h₄, ← hN, ← hd] at m₄
  rw [← h₅, ← hN] at m₅
  rw [← hN] at n1 ⊢
  rw [← h₁, ← h₂, ← h₃, ← h₄, ← h₅, ← hg, ← hu, ct, ← hd]
  -- every power of `N` is at most `N⁴`
  have p1 : N ≤ N ^ 4 := le_self_pow₀ n1 (by norm_num)
  have p2 : N ^ 2 ≤ N ^ 4 := pow_le_pow_right₀ n1 (by norm_num)
  have p3 : N ^ 3 ≤ N ^ 4 := pow_le_pow_right₀ n1 (by norm_num)
  have e4 : 0 ≤ e ^ 4 := by positivity
  have b1 : |I₁ - e ^ 2 * g| ≤ k * R * e ^ 4 * N ^ 4 := m₁.trans (by
    calc k * (R * e ^ 4 * N) ≤ k * (R * e ^ 4 * N ^ 4) := by gcongr
      _ = _ := by ring)
  have b2 : |1 / 2 * (I₂ - 2 * e ^ 2 * u)| ≤ k * (d ^ 2 * R) * e ^ 4 * N ^ 4 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    calc _ ≤ 1 * (d ^ 2 * (k * (R * e ^ 4 * N ^ 2))) := by gcongr; norm_num
      _ ≤ 1 * (d ^ 2 * (k * (R * e ^ 4 * N ^ 4))) := by gcongr
      _ = _ := by ring
  have b3 : |e ^ 2 * (I₃ - lx φ z z.2)| ≤ k * R * e ^ 4 * N ^ 4 := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc _ ≤ e ^ 2 * (k * (R * e ^ 2 * N ^ 4)) := by gcongr; exact m₃.trans (by gcongr)
      _ = _ := by ring
  have b4 : |1 / 6 * I₄| ≤ k * (d ^ 3 * R) * e ^ 4 * N ^ 4 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)]
    calc _ ≤ 1 * (d ^ 3 * (k * (R * e ^ 4 * N ^ 3))) := by gcongr; norm_num
      _ ≤ 1 * (d ^ 3 * (k * (R * e ^ 4 * N ^ 4))) := by gcongr
      _ = _ := by ring
  have b5 : |e ^ 2 * I₅| ≤ k * (5 * L + R + 2 * R ^ 2 * mom P q 2) * e ^ 4 * N ^ 4 := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc _ ≤ e ^ 2 * (k * ((5 * L + R + 2 * R ^ 2 * mom P q 2) * e ^ 2 * N ^ 4)) := by gcongr; exact m₅.trans (by gcongr)
      _ = _ := by ring
  have x : φ z + (I₁ + 1 / 2 * I₂ + e ^ 2 * I₃ + 1 / 6 * I₄ + e ^ 2 * I₅) - (φ z + e ^ 2 * (lx φ z z.2 + g + u)) =
      (I₁ - e ^ 2 * g) + 1 / 2 * (I₂ - 2 * e ^ 2 * u) + e ^ 2 * (I₃ - lx φ z z.2) + 1 / 6 * I₄ + e ^ 2 * I₅ := by ring
  rw [x]
  have y1 := abs_add_le ((I₁ - e ^ 2 * g) + 1 / 2 * (I₂ - 2 * e ^ 2 * u) + e ^ 2 * (I₃ - lx φ z z.2) + 1 / 6 * I₄) (e ^ 2 * I₅)
  have y2 := abs_add_le ((I₁ - e ^ 2 * g) + 1 / 2 * (I₂ - 2 * e ^ 2 * u) + e ^ 2 * (I₃ - lx φ z z.2)) (1 / 6 * I₄)
  have y3 := abs_add_le ((I₁ - e ^ 2 * g) + 1 / 2 * (I₂ - 2 * e ^ 2 * u)) (e ^ 2 * (I₃ - lx φ z z.2))
  have y4 := abs_add_le (I₁ - e ^ 2 * g) (1 / 2 * (I₂ - 2 * e ^ 2 * u))
  calc _ ≤ k * R * e ^ 4 * N ^ 4 + k * (d ^ 2 * R) * e ^ 4 * N ^ 4 + k * R * e ^ 4 * N ^ 4 + k * (d ^ 3 * R) * e ^ 4 * N ^ 4 +
        k * (5 * L + R + 2 * R ^ 2 * mom P q 2) * e ^ 4 * N ^ 4 := by linarith
    _ = _ := by ring

/-- **The mean of the remainder** of the Taylor formula. -/
theorem rem_mean (K : KickM P q r₁ r₂ s p G e₀ R l) (H : En V s p G c₀ C₀) (C : Coef s p G L) (h : SC V φ) {θ : ℝ} (θ0 : 0 < θ) :
    ∃ A, 0 ≤ A ∧ ∀ t, |t| ≤ 1 → ∀ e, 0 < e → e ≤ e₀ → ∀ z,
      Integrable (fun w => φ (next e z (r₁ t e z w) (r₂ t e z w)) - tay φ e z (r₁ t e z w) (r₂ t e z w)) P ∧
      |∫ w, (φ (next e z (r₁ t e z w) (r₂ t e z w)) - tay φ e z (r₁ t e z w) (r₂ t e z w)) ∂P| ≤ A * e ^ 4 * nz z ^ 4 * exp (θ * V z) := by
  have R0 := K.R0
  obtain ⟨η, η0, hη⟩ := grow_exp H (by positivity : 0 ≤ 1 + 2 * R) θ0 (half_pos K.l0)
  obtain ⟨A₁, A10, hA₁⟩ := h.2 4 η η0
  obtain ⟨c, c0, hc⟩ := pow_exp (half_pos K.l0) 4
  obtain ⟨I, hI⟩ : ∃ I, I = ∫ w, exp (l * q w ^ 2) ∂P := ⟨_, rfl⟩
  have I0 : 0 ≤ I := by rw [hI]; exact integral_nonneg fun w => (exp_pos _).le
  refine ⟨21 * (1 + 2 * R) ^ 4 * (A₁ * exp θ) * c * I, by positivity, fun t ht e e0 he z => ?_⟩
  have e1 := he.trans K.e1
  have n1 := one_le_nz z
  have pt : ∀ w, ‖φ (next e z (r₁ t e z w) (r₂ t e z w)) - tay φ e z (r₁ t e z w) (r₂ t e z w)‖ ≤
      21 * (1 + 2 * R) ^ 4 * (A₁ * exp θ) * c * e ^ 4 * nz z ^ 4 * exp (θ * V z) * exp (l * q w ^ 2) := fun w => by
    obtain ⟨a, b⟩ := size_le K ht e0 he z w
    have Q1 : 1 ≤ 1 + q w ^ 2 := by linarith [sq_nonneg (q w)]
    have nQ : nz z ≤ nz z * (1 + q w ^ 2) := le_mul_of_one_le_right (by linarith) Q1
    have t1 : ‖z.2‖ + ‖r₁ t e z w‖ ≤ (1 + 2 * R) * nz z * (1 + q w ^ 2) := by
      have v : ‖z.2‖ ≤ nz z := (norm_snd_le z).trans (norm_le_nz z)
      have a' : 2 * R * nz z * e * (1 + q w ^ 2) ≤ 2 * R * nz z * 1 * (1 + q w ^ 2) := by gcongr
      calc _ ≤ nz z * (1 + q w ^ 2) + 2 * R * nz z * 1 * (1 + q w ^ 2) := add_le_add (v.trans nQ) (a.trans a')
        _ = _ := by ring
    have t2 : ‖r₂ t e z w‖ ≤ e * ((1 + 2 * R) * nz z * (1 + q w ^ 2)) := by
      refine b.trans ?_
      calc 2 * R * nz z * e * (1 + q w ^ 2) = e * (2 * R * nz z * (1 + q w ^ 2)) := by ring
        _ ≤ _ := by gcongr; linarith
    have t3 : 1 ≤ (1 + 2 * R) * nz z * (1 + q w ^ 2) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) n1) Q1
    have T := taylor h.1 (z := z) e0 e1 t3 t1 t2 (B := A₁ * (exp θ * exp (θ * V z) * exp (l / 2 * q w ^ 2))) fun d hd => by
      have := hA₁ (z + d)
      rw [abs_of_nonneg (dn_nonneg _ _ _)] at this
      exact this.trans (mul_le_mul_of_nonneg_left (hη z d (q w) (K.qn w) (hd.trans (cap_le K ht e0 he z w))) A10)
    rw [Real.norm_eq_abs]
    refine T.trans ?_
    have g := hc (q w ^ 2) (sq_nonneg _)
    have ee : exp (l * q w ^ 2) = exp (l / 2 * q w ^ 2) * exp (l / 2 * q w ^ 2) := by rw [← exp_add]; congr 1; ring
    calc _ = 21 * (1 + 2 * R) ^ 4 * (A₁ * exp θ) * e ^ 4 * nz z ^ 4 * exp (θ * V z) * ((1 + q w ^ 2) ^ 4 * exp (l / 2 * q w ^ 2)) := by ring
      _ ≤ 21 * (1 + 2 * R) ^ 4 * (A₁ * exp θ) * e ^ 4 * nz z ^ 4 * exp (θ * V z) * (c * exp (l / 2 * q w ^ 2) * exp (l / 2 * q w ^ 2)) := by gcongr
      _ = _ := by rw [ee]; ring
  have D := (W_int K).const_mul (21 * (1 + 2 * R) ^ 4 * (A₁ * exp θ) * c * e ^ 4 * nz z ^ 4 * exp (θ * V z))
  have m : AEStronglyMeasurable (fun w => φ (next e z (r₁ t e z w) (r₂ t e z w)) - tay φ e z (r₁ t e z w) (r₂ t e z w)) P :=
    (h.1.continuous.measurable.comp (step_meas K t e z)).aestronglyMeasurable.sub (tay_mean K C ht e0 he z h.1).1.aestronglyMeasurable
  refine ⟨D.mono' m (.of_forall pt), ?_⟩
  have := norm_integral_le_of_norm_le D (.of_forall pt)
  rw [Real.norm_eq_abs, integral_const_mul, ← hI] at this
  exact this.trans (le_of_eq (by ring))

/-- **The expansion of one step.** Let `φ` be smooth, with derivatives that grow more slowly than every `exp (θ V)`. For every `θ > 0` there is a constant `A`
such that `P φ = φ + e² (genM s G φ + t Hp p φ)` up to `A e⁴ exp (θ V)`, for all targets `|t| ≤ 1`, all steps `0 < e ≤ e₀` and all states. This is the field `ex` of
`LamDefs.KitP` with `j = 2`. -/
theorem expand [IsProbabilityMeasure P] (K : KickM P q r₁ r₂ s p G e₀ R l) (H : En V s p G c₀ C₀) (C : Coef s p G L) (h : SC V φ) {θ : ℝ}
    (θ0 : 0 < θ) : ∃ A, 0 ≤ A ∧ ∀ t, |t| ≤ 1 → ∀ e, 0 < e → e ≤ e₀ → ∀ z,
      |act (kern P e (r₁ t e) (r₂ t e)) φ z - (φ z + e ^ 2 * (genM s G φ z + t * Hp p φ z))| ≤ A * e ^ 4 * exp (θ * V z) := by
  have R0 := K.R0
  have L0 := C.L0
  have C0 := C0_nonneg H
  have ct0 : 0 ≤ ct E P q R L := ct_nonneg R0 L0
  obtain ⟨A₁, A10, hA₁⟩ := rem_mean K H C h (half_pos θ0)
  obtain ⟨A₂, A20, hA₂⟩ := h.2 4 (θ / 2) (half_pos θ0)
  obtain ⟨c, c0, hc⟩ := pow_exp (half_pos θ0) 2
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = Module.finrank ℝ E := ⟨_, rfl⟩
  have d0 : 0 ≤ d := by rw [hd]; positivity
  refine ⟨(A₁ + A₂ * (ct E P q R L + L * (3 + d))) * ((1 + C₀) ^ 2 * c), by positivity, fun t ht e e0 he z => ?_⟩
  have e1 := he.trans K.e1
  have n1 := one_le_nz z
  have v := H.V0 z
  obtain ⟨i₁, b₁⟩ := hA₁ t ht e e0 he z
  obtain ⟨i₂, b₂⟩ := tay_mean K C ht e0 he z h.1
  -- the action of the kernel
  have a : act (kern P e (r₁ t e) (r₂ t e)) φ z = ∫ w, (φ (next e z (r₁ t e z w) (r₂ t e z w)) - tay φ e z (r₁ t e z w) (r₂ t e z w)) ∂P +
      ∫ w, tay φ e z (r₁ t e z w) (r₂ t e z w) ∂P := by
    rw [act, kern_apply P (K.m₁ t e) (K.m₂ t e), integral_map (step_meas K t e z).aemeasurable h.1.continuous.aestronglyMeasurable, ← integral_add i₁ i₂]
    simp only [sub_add_cancel]
  -- the coefficients at the midpoint
  have b₃ : |e ^ 2 * (gat s p G t φ (mid (e ^ 2) z) z - gat s p G t φ z.1 z)| ≤ dn 4 φ z * (L * (3 + d) * e ^ 4 * nz z ^ 4) := by
    have x := gat_lip L0 C.ls C.lp C.lG ht φ (mid (e ^ 2) z) z.1 z
    rw [← hd] at x
    have y := mid_near (e := e) z
    have w : ‖z.2‖ ≤ nz z := (norm_snd_le z).trans (norm_le_nz z)
    have k0 := dn_nonneg 4 φ z
    have p2 : nz z ^ 2 ≤ nz z ^ 4 := pow_le_pow_right₀ n1 (by norm_num)
    have u : 2 + ‖z.2‖ + d ≤ (3 + d) * nz z := by nlinarith [mul_le_mul_of_nonneg_left n1 d0]
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc _ ≤ e ^ 2 * (dn 4 φ z * (L * (e ^ 2 * nz z) * ((3 + d) * nz z))) := by
          refine mul_le_mul_of_nonneg_left (x.trans ?_) (by positivity)
          gcongr
      _ = dn 4 φ z * (L * (3 + d) * e ^ 4 * nz z ^ 2) := by ring
      _ ≤ _ := by gcongr
  rw [a, ← gat_self H.V0 h t z]
  obtain ⟨X, hX⟩ : ∃ X, X = ∫ w, (φ (next e z (r₁ t e z w) (r₂ t e z w)) - tay φ e z (r₁ t e z w) (r₂ t e z w)) ∂P := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ∫ w, tay φ e z (r₁ t e z w) (r₂ t e z w) ∂P := ⟨_, rfl⟩
  rw [← hX] at b₁ ⊢
  rw [← hY] at b₂ ⊢
  have x : X + Y - (φ z + e ^ 2 * gat s p G t φ z.1 z) = X + (Y - (φ z + e ^ 2 * gat s p G t φ (mid (e ^ 2) z) z)) +
      e ^ 2 * (gat s p G t φ (mid (e ^ 2) z) z - gat s p G t φ z.1 z) := by ring
  rw [x]
  have y1 := abs_add_le (X + (Y - (φ z + e ^ 2 * gat s p G t φ (mid (e ^ 2) z) z))) (e ^ 2 * (gat s p G t φ (mid (e ^ 2) z) z - gat s p G t φ z.1 z))
  have y2 := abs_add_le X (Y - (φ z + e ^ 2 * gat s p G t φ (mid (e ^ 2) z) z))
  -- all terms in the energy
  obtain ⟨W, hW⟩ : ∃ W, W = exp (θ / 2 * V z) := ⟨_, rfl⟩
  have W0 : 0 < W := by rw [hW]; exact exp_pos _
  have W2 : exp (θ * V z) = W * W := by rw [hW, ← exp_add]; congr 1; ring
  have kW : dn 4 φ z ≤ A₂ * W := by have := hA₂ z; rwa [abs_of_nonneg (dn_nonneg _ _ _), ← hW] at this
  have n4 : nz z ^ 4 ≤ (1 + C₀) ^ 2 * c * W := by
    have a1 : nz z ^ 4 = (1 + ‖z‖ ^ 2) ^ 2 := by rw [show nz z ^ 4 = (nz z ^ 2) ^ 2 by ring, nz_sq]
    have a2 := hc (V z) v
    rw [← hW] at a2
    rw [a1]
    calc _ ≤ ((1 + C₀) * (1 + V z)) ^ 2 := pow_le_pow_left₀ (by positivity) (N_le H z) 2
      _ = (1 + C₀) ^ 2 * (1 + V z) ^ 2 := by ring
      _ ≤ (1 + C₀) ^ 2 * (c * W) := by gcongr
      _ = _ := by ring
  rw [← hW] at b₁
  rw [W2]
  have e4 : 0 ≤ e ^ 4 := by positivity
  calc _ ≤ A₁ * e ^ 4 * nz z ^ 4 * W + dn 4 φ z * (ct E P q R L * e ^ 4 * nz z ^ 4) + dn 4 φ z * (L * (3 + d) * e ^ 4 * nz z ^ 4) := by linarith
    _ ≤ A₁ * e ^ 4 * nz z ^ 4 * W + A₂ * W * (ct E P q R L * e ^ 4 * nz z ^ 4) + A₂ * W * (L * (3 + d) * e ^ 4 * nz z ^ 4) := by gcongr
    _ = (A₁ + A₂ * (ct E P q R L + L * (3 + d))) * e ^ 4 * W * nz z ^ 4 := by ring
    _ ≤ (A₁ + A₂ * (ct E P q R L + L * (3 + d))) * e ^ 4 * W * ((1 + C₀) ^ 2 * c * W) := by gcongr
    _ = _ := by ring

end RTS.LamStep
