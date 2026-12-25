import RTS.Concentration.FixedStep.StationaryExponentialMoments
import RTS.Concentration.LimitMap.AdaptedDistance
import RTS.Concentration.FixedStep.ConcentrationMomentRate

/-!
# Concentration of a one-dimensional statistic from attraction and a drift (paper: `hyp:L`, `ass:C`)

A Markov chain has a statistic `R ≥ 0` that follows a deterministic map `G` up to an error of order `ε` in `L^p` while `R ≤ M`.
When `G` halves the distance to `c` after `N` steps on `[0, M₁]`, every stationary law satisfies `E |R - c|^p ≤ C (ε^p + tail)`
with a constant that depends only on `M₁`, `N`, the Lipschitz constant of `G`, `p` and the constant of the error
(`abstract_rate`). The tail is controlled by an exponential moment (`exp_tail`), which follows from a drift (`drift_exp`).
-/

open MeasureTheory Measure Real ProbabilityTheory Set
open scoped ENNReal

namespace RTS.RadiusRate

open AdaptedDistance ConcentrationRate StepDrift

/-- Absorption of a finite term. -/
theorem absorb {A b : ℝ≥0∞} {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (hA : A ≠ ∞) (h : A ≤ ENNReal.ofReal ρ * A + b) :
    A ≤ ENNReal.ofReal (1 - ρ)⁻¹ * b := by
  have w : 0 < (1 - ρ)⁻¹ := inv_pos.mpr (by linarith)
  rcases eq_or_ne b ∞ with rfl | hb
  · rw [ENNReal.mul_top (by simpa using w)]; exact le_top
  · obtain ⟨a, ha⟩ : ∃ a, a = A.toReal := ⟨_, rfl⟩
    obtain ⟨b', hb'⟩ : ∃ b', b' = b.toReal := ⟨_, rfl⟩
    have a0 : 0 ≤ a := by rw [ha]; exact ENNReal.toReal_nonneg
    have b0 : 0 ≤ b' := by rw [hb']; exact ENNReal.toReal_nonneg
    have eA : A = ENNReal.ofReal a := by rw [ha, ENNReal.ofReal_toReal hA]
    have eb : b = ENNReal.ofReal b' := by rw [hb', ENNReal.ofReal_toReal hb]
    rw [eA, eb, ← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_add (by positivity) b0,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
    rw [eA, eb, ← ENNReal.ofReal_mul w.le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [inv_mul_eq_div, le_div_iff₀ (by linarith)]; linarith

variable {S : Type*} [MeasurableSpace S]

theorem invariant_lintegral {κ : Kernel S S} {μ : Measure S} (h : κ.Invariant μ) {f : S → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂μ = ∫⁻ x, ∫⁻ y, f y ∂κ x ∂μ := by
  have e : μ.bind κ = μ := h
  calc ∫⁻ x, f x ∂μ = ∫⁻ x, f x ∂(μ.bind κ) := by rw [e]
    _ = _ := lintegral_bind κ.aemeasurable hf.aemeasurable

/-- An exponential moment of a stationary law from a drift. -/
theorem drift_exp {κ : Kernel S S} [IsMarkovKernel κ] {μ : Measure S} [IsProbabilityMeasure μ] (hinv : κ.Invariant μ)
    {g : S → ℝ} (hg : Measurable g) {b : ℝ} (hb : 0 ≤ b) (h : ∀ x, ∫⁻ y, ENNReal.ofReal (exp (g y)) ∂κ x ≤
      ENNReal.ofReal (1 / 2) * ENNReal.ofReal (exp (g x)) + ENNReal.ofReal b) :
    ∫⁻ x, ENNReal.ofReal (exp (g x)) ∂μ ≤ ENNReal.ofReal (2 * b) := by
  have mG : Measurable fun x => ENNReal.ofReal (exp (g x)) := by fun_prop
  have := drift_stationary (μ := μ) mG (fun s => ENNReal.ofReal_ne_top) (q := ENNReal.ofReal (1 / 2)) (b := ENNReal.ofReal b)
    (by rw [ENNReal.ofReal_lt_one]; norm_num) ENNReal.ofReal_ne_top (fun N => by
      have mN : Measurable fun s => min (ENNReal.ofReal (exp (g s))) (N : ℝ≥0∞) := mG.min measurable_const
      rw [invariant_lintegral hinv mN]
      refine lintegral_mono fun x => le_min ?_ ?_
      · exact (lintegral_mono fun y => min_le_left _ _).trans (h x)
      · refine (lintegral_mono fun y => min_le_right _ _).trans ?_
        simp)
  refine this.trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num), ← ENNReal.ofReal_div_of_pos (by norm_num)]
  congr 1; ring

/-- The polynomial tail from an exponential moment. -/
theorem exp_tail {μ : Measure S} {R : S → ℝ} (h0 : ∀ x, 0 ≤ R x) (hR : Measurable R) {t M A : ℝ} {p : ℕ} (hp : p ≤ t)
    (h : ∫⁻ x, ENNReal.ofReal (exp (t * √(R x))) ∂μ ≤ ENNReal.ofReal A) :
    ∫⁻ x in {x | M < R x}, ENNReal.ofReal ((1 + R x) ^ p) ∂μ ≤
      ENNReal.ofReal (2 ^ p * exp (p * √M) * exp (-(t * √M))) * ENNReal.ofReal A := by
  have mS : MeasurableSet {x | M < R x} := measurableSet_lt measurable_const hR
  calc _ ≤ ∫⁻ x in {x | M < R x}, ENNReal.ofReal (2 ^ p * exp (p * √M) * exp (-(t * √M))) *
        ENNReal.ofReal (exp (t * √(R x))) ∂μ := by
        refine setLIntegral_mono' mS fun x hx => ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have a := poly_exp (sqrt_nonneg (R x)) p
        rw [sq_sqrt (h0 x)] at a
        refine a.trans ?_
        rw [mul_assoc, mul_assoc, ← exp_add, ← exp_add]
        gcongr
        have : √M ≤ √(R x) := sqrt_le_sqrt (le_of_lt hx)
        nlinarith
    _ ≤ ∫⁻ x, ENNReal.ofReal (2 ^ p * exp (p * √M) * exp (-(t * √M))) * ENNReal.ofReal (exp (t * √(R x))) ∂μ :=
        setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (2 ^ p * exp (p * √M) * exp (-(t * √M))) * ∫⁻ x, ENNReal.ofReal (exp (t * √(R x))) ∂μ :=
        lintegral_const_mul _ (by fun_prop)
    _ ≤ _ := by gcongr

/-- `e^{-x} ≤ p! / x^p`. -/
theorem exp_neg_le {x : ℝ} (hx : 0 < x) (p : ℕ) : exp (-x) ≤ p.factorial / x ^ p := by
  have := pow_div_factorial_le_exp x hx.le p
  rw [div_le_iff₀ (by positivity)] at this
  rw [exp_neg, inv_eq_one_div, div_le_div_iff₀ (exp_pos _) (by positivity)]
  linarith

set_option maxHeartbeats 1000000 in
/-- **The abstract rate.** The constant depends only on `M₁`, `Λ`, `N`, `C₁` and `p`. -/
theorem abstract_rate {M₁ Λ C₁ : ℝ} (hM₁ : 0 ≤ M₁) (Λ0 : 0 ≤ Λ) (C₁0 : 0 ≤ C₁) {N : ℕ} (hN : N ≠ 0) (p : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ (G : ℝ → ℝ) (c : ℝ), Measurable G → 0 ≤ c → c ≤ M₁ → (∀ R, 0 ≤ R → 0 ≤ G R) →
      (∀ R, 0 ≤ R → R ≤ M₁ → G R ≤ M₁) →
      (∀ R R', 0 ≤ R → R ≤ M₁ → 0 ≤ R' → R' ≤ M₁ → |G R - G R'| ≤ Λ * |R - R'|) →
      (∀ R, 0 ≤ R → R ≤ M₁ → |G^[N] R - c| ≤ 2⁻¹ * |R - c|) →
      ∀ (S : Type) [MeasurableSpace S] (κ : Kernel S S) [IsMarkovKernel κ] (μ : Measure S) [IsProbabilityMeasure μ] (R : S → ℝ)
        (M ε : ℝ), Measurable R → (∀ x, 0 ≤ R x) → κ.Invariant μ → M ≤ M₁ → 0 ≤ ε →
        (∀ x, R x ≤ M → ∀ᵐ y ∂κ x, R y ≤ M₁) →
        (∀ x, R x ≤ M → ∫⁻ y, ENNReal.ofReal (|R y - G (R x)| ^ p) ∂κ x ≤ ENNReal.ofReal (C₁ * ε ^ p)) →
        ∫⁻ x, ENNReal.ofReal (|R x - c| ^ p) ∂μ ≤
          ENNReal.ofReal C * (ENNReal.ofReal (ε ^ p) + ∫⁻ x in {x | M < R x}, ENNReal.ofReal ((1 + R x) ^ p) ∂μ) := by
  obtain ⟨r, hr⟩ : ∃ r, r = (2 : ℝ) ^ (1 / (N : ℝ)) := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr]; positivity
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = r⁻¹ := ⟨_, rfl⟩
  have ρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  have ρ1 : ρ < 1 := by rw [hρ, hr]; exact rate_lt hN
  have w0 : 0 < 1 - ρ := by linarith
  obtain ⟨S₁, hS₁⟩ : ∃ S₁, S₁ = ∑ k ∈ Finset.range N, r ^ k * M₁ := ⟨_, rfl⟩
  have S₁0 : 0 ≤ S₁ := by rw [hS₁]; positivity
  obtain ⟨L, hL⟩ : ∃ L, L = ∑ k ∈ Finset.range N, r ^ k * Λ ^ k := ⟨_, rfl⟩
  have L0 : 0 ≤ L := by rw [hL]; positivity
  obtain ⟨A1, hA1⟩ : ∃ A1, A1 = ((1 - ρ)⁻¹) ^ p * L ^ p := ⟨_, rfl⟩
  have A10 : 0 ≤ A1 := by rw [hA1]; positivity
  refine ⟨(1 - ρ)⁻¹ * (A1 * C₁ + S₁ ^ p) + (1 + M₁) ^ p, by positivity, ?_⟩
  intro G c mG c0 c1 hpos hinv hlip hhalve S _ κ _ μ _ R M ε mR R0 inv hM ε0 reg cls
  have orb : ∀ x, 0 ≤ x → x ≤ M₁ → ∀ n, 0 ≤ G^[n] x ∧ G^[n] x ≤ M₁ := fun x x0 x1 n => by
    induction n with
    | zero => exact ⟨x0, x1⟩
    | succ n ih => rw [Function.iterate_succ_apply']; exact ⟨hpos _ ih.1, hinv _ ih.1 ih.2⟩
  have lipn : ∀ x y, 0 ≤ x → x ≤ M₁ → 0 ≤ y → y ≤ M₁ → ∀ n, |G^[n] x - G^[n] y| ≤ Λ ^ n * |x - y| := fun x y x0 x1 y0 y1 n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have a := orb x x0 x1 n
      have b := orb y y0 y1 n
      calc _ ≤ Λ * (Λ ^ n * |x - y|) := (hlip _ _ a.1 a.2 b.1 b.2).trans (by gcongr)
        _ = _ := by rw [pow_succ]; ring
  obtain ⟨V, hV⟩ : ∃ V, V = VA G c N := ⟨_, rfl⟩
  have V0 : ∀ z, 0 ≤ V z := by rw [hV]; exact VA_nonneg
  have Vm : Measurable V := by
    rw [hV]; unfold VA
    exact Finset.measurable_sum _ fun k _ => ((mG.iterate k).dist measurable_const).const_mul _
  have VS : ∀ x, 0 ≤ x → x ≤ M₁ → V x ≤ S₁ := fun x x0 x1 => by
    rw [hV, hS₁]; unfold VA
    rw [← hr]
    refine Finset.sum_le_sum fun k _ => ?_
    have a := orb x x0 x1 k
    gcongr
    rw [Real.dist_eq, abs_le]; constructor <;> linarith [a.1, a.2]
  have VL : ∀ x y, 0 ≤ x → x ≤ M₁ → 0 ≤ y → y ≤ M₁ → V x ≤ V y + L * |x - y| := fun x y x0 x1 y0 y1 => by
    rw [hV, hL]; unfold VA
    rw [← hr, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    have a := lipn x y x0 x1 y0 y1 k
    have t := dist_triangle (G^[k] x) (G^[k] y) c
    rw [Real.dist_eq (G^[k] x) (G^[k] y)] at t
    have : 0 ≤ r ^ k := by positivity
    nlinarith [mul_le_mul_of_nonneg_left (t.trans (add_le_add_left a _)) this]
  have Vs : ∀ x, 0 ≤ x → x ≤ M₁ → V (G x) ≤ ρ * V x := fun x x0 x1 => by
    rw [hV, hρ, hr]; exact VA_step hN (by rw [Real.dist_eq, Real.dist_eq]; exact hhalve x x0 x1)
  obtain ⟨Vt, hVt⟩ : ∃ Vt : ℝ → ℝ, Vt = fun x => V (min x M₁) := ⟨_, rfl⟩
  have Vt1 : ∀ x, x ≤ M₁ → Vt x = V x := fun x hx => by rw [hVt]; simp only; rw [min_eq_left hx]
  have Vt0 : ∀ x, 0 ≤ Vt x := fun x => by rw [hVt]; exact V0 _
  have VtS : ∀ x, 0 ≤ x → Vt x ≤ S₁ := fun x x0 => by rw [hVt]; exact VS _ (le_min x0 hM₁) (min_le_right _ _)
  have Vtm : Measurable Vt := by rw [hVt]; exact Vm.comp (measurable_id.min measurable_const)
  have mI : Measurable fun x => ENNReal.ofReal (Vt (R x) ^ p) := ((Vtm.comp mR).pow_const p).ennreal_ofReal
  have mB : MeasurableSet {x | M < R x} := measurableSet_lt measurable_const mR
  obtain ⟨T, hT⟩ : ∃ T, T = ∫⁻ x in {x | M < R x}, ENNReal.ofReal ((1 + R x) ^ p) ∂μ := ⟨_, rfl⟩
  have T1 : μ {x | M < R x} ≤ T := by
    rw [hT, ← setLIntegral_one]
    refine setLIntegral_mono' mB fun x _ => ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_pow₀ (by linarith [R0 x]))
  obtain ⟨A, hA⟩ : ∃ A, A = ∫⁻ x, ENNReal.ofReal (Vt (R x) ^ p) ∂μ := ⟨_, rfl⟩
  have Afin : A ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal (S₁ ^ p)) ENNReal.ofReal_ne_top ?_
    rw [hA]
    calc _ ≤ ∫⁻ _, ENNReal.ofReal (S₁ ^ p) ∂μ :=
          lintegral_mono fun x => ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (Vt0 _) (VtS _ (R0 x)) p)
      _ = _ := by simp
  -- one step of the chain
  have stp : ∀ x, ∫⁻ y, ENNReal.ofReal (Vt (R y) ^ p) ∂κ x ≤ ENNReal.ofReal ρ * ENNReal.ofReal (Vt (R x) ^ p) +
      ENNReal.ofReal (A1 * C₁ * ε ^ p) + {x | M < R x}.indicator (fun _ => ENNReal.ofReal (S₁ ^ p)) x := by
    intro x
    rcases le_or_gt (R x) M with hx | hx
    · refine le_trans ?_ le_self_add
      have g0 := hpos _ (R0 x)
      have g1 := hinv _ (R0 x) (hx.trans hM)
      have pt : ∀ᵐ y ∂κ x, ENNReal.ofReal (Vt (R y) ^ p) ≤ ENNReal.ofReal (ρ * Vt (R x) ^ p) +
          ENNReal.ofReal A1 * ENNReal.ofReal (|R y - G (R x)| ^ p) := by
        filter_upwards [reg x hx] with y hy
        rw [← ENNReal.ofReal_mul A10, ← ENNReal.ofReal_add (mul_nonneg ρ0 (pow_nonneg (Vt0 _) p)) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Vt1 _ hy, Vt1 _ (hx.trans hM)]
        calc V (R y) ^ p ≤ (ρ * V (R x) + L * |R y - G (R x)|) ^ p :=
              pow_le_pow_left₀ (V0 _) ((VL _ _ (R0 y) hy g0 g1).trans
                (add_le_add (Vs _ (R0 x) (hx.trans hM)) le_rfl)) p
          _ ≤ _ := conv_pow ρ0 ρ1 (V0 _) (mul_nonneg L0 (abs_nonneg _)) p
          _ = _ := by rw [hA1, mul_pow L]; ring
      calc _ ≤ ∫⁻ y, (ENNReal.ofReal (ρ * Vt (R x) ^ p) + ENNReal.ofReal A1 * ENNReal.ofReal (|R y - G (R x)| ^ p)) ∂κ x :=
            lintegral_mono_ae pt
        _ = ENNReal.ofReal (ρ * Vt (R x) ^ p) + ENNReal.ofReal A1 * ∫⁻ y, ENNReal.ofReal (|R y - G (R x)| ^ p) ∂κ x := by
            rw [lintegral_add_left measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; simp
        _ ≤ ENNReal.ofReal (ρ * Vt (R x) ^ p) + ENNReal.ofReal A1 * ENNReal.ofReal (C₁ * ε ^ p) := by gcongr; exact cls x hx
        _ = _ := by rw [ENNReal.ofReal_mul ρ0, ← ENNReal.ofReal_mul A10, mul_assoc]
    · refine le_add_left ?_
      rw [indicator_of_mem (by exact hx)]
      calc _ ≤ ∫⁻ _, ENNReal.ofReal (S₁ ^ p) ∂κ x :=
            lintegral_mono fun y => ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (Vt0 _) (VtS _ (R0 y)) p)
        _ = _ := by simp
  have recu : A ≤ ENNReal.ofReal ρ * A + (ENNReal.ofReal (A1 * C₁ * ε ^ p) + ENNReal.ofReal (S₁ ^ p) * T) := by
    calc A = ∫⁻ x, ∫⁻ y, ENNReal.ofReal (Vt (R y) ^ p) ∂κ x ∂μ := by rw [hA]; exact invariant_lintegral inv mI
      _ ≤ ∫⁻ x, (ENNReal.ofReal ρ * ENNReal.ofReal (Vt (R x) ^ p) + ENNReal.ofReal (A1 * C₁ * ε ^ p) +
            {x | M < R x}.indicator (fun _ => ENNReal.ofReal (S₁ ^ p)) x) ∂μ := lintegral_mono stp
      _ = ENNReal.ofReal ρ * A + ENNReal.ofReal (A1 * C₁ * ε ^ p) + ENNReal.ofReal (S₁ ^ p) * μ {x | M < R x} := by
          rw [lintegral_add_right _ (measurable_const.indicator mB), lintegral_add_right _ measurable_const,
            lintegral_const_mul _ mI, lintegral_indicator_const mB, hA]
          simp
      _ ≤ ENNReal.ofReal ρ * A + ENNReal.ofReal (A1 * C₁ * ε ^ p) + ENNReal.ofReal (S₁ ^ p) * T := by gcongr
      _ = _ := by rw [add_assoc]
  have main := absorb ρ0 ρ1 Afin recu
  -- from the adapted distance to the distance
  have last : ∫⁻ x, ENNReal.ofReal (|R x - c| ^ p) ∂μ ≤ A + ENNReal.ofReal ((1 + M₁) ^ p) * T := by
    calc _ ≤ ∫⁻ x, (ENNReal.ofReal (Vt (R x) ^ p) + {x | M < R x}.indicator
            (fun x => ENNReal.ofReal ((1 + M₁) ^ p) * ENNReal.ofReal ((1 + R x) ^ p)) x) ∂μ := by
          refine lintegral_mono fun x => ?_
          rcases le_or_gt (R x) M₁ with hx | hx
          · refine le_trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) ?_ p)) le_self_add
            rw [Vt1 _ hx, hV, ← Real.dist_eq]; exact dist_le_VA hN _
          · refine le_add_left ?_
            rw [indicator_of_mem (show x ∈ {x | M < R x} from hM.trans_lt hx), ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
            refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) ?_ p)
            have := R0 x
            rw [abs_le]; constructor <;> nlinarith [mul_nonneg hM₁ this]
      _ = A + ENNReal.ofReal ((1 + M₁) ^ p) * T := by
          rw [lintegral_add_left mI, lintegral_indicator mB, lintegral_const_mul _ (by fun_prop), hA, hT]
  rw [← hT]
  refine last.trans ((add_le_add main le_rfl).trans ?_)
  have k0 : 0 ≤ (1 - ρ)⁻¹ := by positivity
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul k0,
      ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (p := A1 * C₁) (by positivity)]
  generalize ENNReal.ofReal (1 - ρ)⁻¹ = a
  generalize ENNReal.ofReal (A1 * C₁) = b
  generalize ENNReal.ofReal (S₁ ^ p) = s
  generalize ENNReal.ofReal ((1 + M₁) ^ p) = m
  generalize ENNReal.ofReal (ε ^ p) = e
  calc a * (b * e + s * T) + m * T ≤ a * (b * e + s * T) + m * T + (a * (b * T) + a * (s * e) + m * e) := le_self_add
    _ = _ := by ring

end RTS.RadiusRate
