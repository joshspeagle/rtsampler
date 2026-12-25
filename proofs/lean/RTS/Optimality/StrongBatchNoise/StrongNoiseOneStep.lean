import RTS.Accuracy.GrowingNoise.GrowthKernels

/-!
# One step with score noise of order `h ^ (-1/2)` (paper: `thm:strong-general`)

The batch noise of the score is `(c / e) n_b` at the step `h = e ^ 2`, so that `h` times its covariance is fixed. The damping of the
kick depends on `h` times the noise alone, and it is the damping of the noise `n_b` at the step `c e`. One step is therefore an
expansion in powers of `e`: the kick is `v ↦ v + e c n_b + e² (s - c²/2 S_b v) + O(e⁴)`. If the covariance of `n_b` is `q I`, the
noise and its damping act together as a friction `c² q / 2`, and `Sk_expands` gives

`P φ = φ + e² gen s (γ + c² q / 2) φ + e³ T3 φ + O(e⁴)`.

The term `T3` vanishes if the third moments of the batch vanish (`T3_symm`). The other modules of the group: `StrnDrift` (the
energy), `StrnCut` and `StrnMean` (averages), `StrnSpace`, `StrnAlgo` and `StrnCost` (the theorem for the algorithm).
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.StrnExpand

open DerivNorm ChainPoisson ChainGenerator StepExpansion CurveTaylor RandomStep GaussIBP StepBias KineticRefresh
  RefreshExpansion StepSplitting SplitStep BiasTerm BiasFormula MinibatchBias
open ChainStep (Pk)
open GrowKernel (Msr)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {V : E × E → ℝ} {Γ : Set E} {Cv : ℝ}
  {β : Type*} {s : E → E} {n : β → E → E} {S : β → E → E →L[ℝ] E} {Kh : ℝ → β → E → E →L[ℝ] E} {h₀ R c q γ : ℝ}

/-- The first and second-order fields of the kick in powers of `e`. -/
def sA (n : β → E → E) (c : ℝ) (b : β) (z : E × E) : E × E := c • nf n b z
noncomputable def sB (s : E → E) (S : β → E → E →L[ℝ] E) (c : ℝ) (b : β) (z : E × E) : E × E := kf s z + c ^ 2 • kb S b z

theorem test_zero (hV : ∀ z, 0 ≤ V z) (Γ : Set E) : Test V Γ fun _ => 0 := ⟨SC.const hV 0, fun _ _ _ => rfl⟩

theorem along_smul (X : E × E → E × E) (c : ℝ) (φ : E × E → ℝ) (z : E × E) :
    along (fun y => c • X y) φ z = c * along X φ z := by simp only [along, map_smul, smul_eq_mul]

theorem along_mul (X : E × E → E × E) (c : ℝ) {φ : E × E → ℝ} (h : ContDiff ℝ ∞ φ) (z : E × E) :
    along X (fun y => c * φ y) z = c * along X φ z := by
  have d := (h.differentiable (by simp)).differentiableAt (x := z)
  simp only [along]
  rw [show (fun y => c * φ y) = c • φ from rfl, fderiv_const_smul d]; rfl

theorem sA_eq (n : β → E → E) (c : ℝ) (b : β) : sA n c b = fun z => c • nf n b z := rfl

/-- The error of the second-order form of the kick is the error of the damping. -/
theorem kick_err (e : ℝ) (he : e ≠ 0) (z : E × E) (b : β) :
    kF s (fun b y => (c / e) • n b y) (fun _ => Kh (c * e)) (e ^ 2) (z, b) - (z + (e • sA n c b z + e ^ 2 • sB s S c b z)) =
      (0, (Kh (c * e) b z.1 - ((1 : E →L[ℝ] E) - ((c * e) ^ 2 / 2) • S b z.1)) z.2) := by
  obtain ⟨x, v⟩ := z
  have q : e ^ 2 * (c / e) = e * c := by field_simp
  simp only [kF, sA, sB, nf, kf, kb, Prod.smul_mk, Prod.mk_add_mk, Prod.mk_sub_mk, smul_zero, add_zero, sub_self,
    _root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, smul_add, smul_smul, q]
  congr 1
  module

/-- The third-order term of the step in powers of `e`. -/
noncomputable def T3 [Fintype β] [MeasurableSpace β] (s : E → E) (n : β → E → E) (S : β → E → E →L[ℝ] E) (ν : Measure β) (c : ℝ)
    (φ : E × E → ℝ) (z : E × E) : ℝ := q₃ ν (sA n c) (sB s S c) φ z

section kernels

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype β] [MeasurableSpace β]
  {ν : Measure β}

/-- The chain with the batch noise `(c / e) n_b` at the step `e ^ 2`. -/
noncomputable def Sk (s : E → E) (n : β → E → E) (ν : Measure β) (Kh : ℝ → β → E → E →L[ℝ] E) (c γ e : ℝ) :
    Kernel (E × E) (E × E) := Pk s (fun b y => (c / e) • n b y) ν (fun _ => Kh (c * e)) γ (e ^ 2)

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Expansions depend on their coefficients through the values on test functions. -/
theorem congr3 {k : ℝ → Kernel (E × E) (E × E)} {p₁ p₂ p₃ p₁' p₂' p₃' : (E × E → ℝ) → E × E → ℝ}
    (X : Expands V Γ h₀ k p₁ p₂ p₃) (e1 : ∀ φ, Test V Γ φ → p₁' φ = p₁ φ) (e2 : ∀ φ, Test V Γ φ → p₂' φ = p₂ φ)
    (e3 : ∀ φ, Test V Γ φ → p₃' φ = p₃ φ) : Expands V Γ h₀ k p₁' p₂' p₃' :=
  ⟨X.tame, fun φ h => by rw [e1 φ h]; exact X.test₁ φ h, fun φ h => by rw [e2 φ h]; exact X.test₂ φ h,
    fun φ h => by rw [e3 φ h]; exact X.test₃ φ h, fun φ h => by
      simp only [e1 φ h, e2 φ h, e3 φ h]; exact X.rem φ h⟩

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- An expansion in the step `h`, read as an expansion in `e` with `h = e ^ 2`. -/
theorem sq_expands (hV : ∀ z, 0 ≤ V z) {k : ℝ → Kernel (E × E) (E × E)} {p₁ p₂ p₃ : (E × E → ℝ) → E × E → ℝ} {e₀ : ℝ}
    (e1 : e₀ ≤ 1) (X : Expands V Γ 1 k p₁ p₂ p₃) :
    Expands V Γ e₀ (fun e => k (e ^ 2)) (fun _ _ => 0) p₁ (fun _ _ => 0) := by
  have sq1 : ∀ e : ℝ, 0 < e → e ≤ e₀ → e ^ 2 ≤ 1 := fun e h0 h1 => pow_le_one₀ h0.le (h1.trans e1)
  refine ⟨fun θ hθ => ?_, fun _ _ => test_zero hV Γ, X.test₁, fun _ _ => test_zero hV Γ, fun φ h θ hθ => ?_⟩
  · obtain ⟨η, A, η0, A0, hA⟩ := X.tame θ hθ
    exact ⟨η, A, η0, A0, fun e h0 h1 z => hA _ (by positivity) (sq1 e h0 h1) z⟩
  · obtain ⟨A, A0, hA⟩ := X.rem φ h θ hθ
    obtain ⟨A₂, A20, hA₂⟩ := (X.test₂ φ h).1.slow' θ hθ
    obtain ⟨A₃, A30, hA₃⟩ := (X.test₃ φ h).1.slow' θ hθ
    refine ⟨A + A₂ + A₃, by positivity, fun e h0 h1 z => ?_⟩
    have s1 := sq1 e h0 h1
    have a := hA _ (by positivity) s1 z
    have a2 := hA₂ z
    have a3 := hA₃ z
    obtain ⟨x, hx⟩ : ∃ x, x = exp (θ * V z) := ⟨_, rfl⟩
    have x0 : 0 < x := by rw [hx]; exact exp_pos _
    rw [← hx] at a a2 a3 ⊢
    beta_reduce at a
    have e4 : (e ^ 2) ^ 2 = e ^ 4 := by ring
    have p0 : 0 ≤ e ^ 4 := by positivity
    have b1 : A * (e ^ 2) ^ 4 * x ≤ A * e ^ 4 * x := by
      have : (e ^ 2) ^ 4 ≤ e ^ 4 := by
        rw [← e4]; exact pow_le_pow_of_le_one (by positivity) s1 (by norm_num)
      gcongr
    have b2 : |(e ^ 2) ^ 2 * p₂ φ z| ≤ A₂ * e ^ 4 * x := by
      rw [abs_mul, abs_of_nonneg (by positivity), e4]
      calc _ ≤ e ^ 4 * (A₂ * x) := by gcongr
        _ = _ := by ring
    have b3 : |(e ^ 2) ^ 3 * p₃ φ z| ≤ A₃ * e ^ 4 * x := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      have : (e ^ 2) ^ 3 ≤ e ^ 4 := by
        rw [← e4]; exact pow_le_pow_of_le_one (by positivity) s1 (by norm_num)
      calc _ ≤ e ^ 4 * (A₃ * x) := by gcongr
        _ = _ := by ring
    have t : act (k (e ^ 2)) φ z - (φ z + e * 0 + e ^ 2 * p₁ φ z + e ^ 3 * 0) =
        (act (k (e ^ 2)) φ z - (φ z + e ^ 2 * p₁ φ z + (e ^ 2) ^ 2 * p₂ φ z + (e ^ 2) ^ 3 * p₃ φ z)) +
          (e ^ 2) ^ 2 * p₂ φ z + (e ^ 2) ^ 3 * p₃ φ z := by ring
    beta_reduce
    rw [t]
    refine (abs_add_le _ _).trans ?_
    have := abs_add_le (act (k (e ^ 2)) φ z - (φ z + e ^ 2 * p₁ φ z + (e ^ 2) ^ 2 * p₂ φ z + (e ^ 2) ^ 3 * p₃ φ z))
      ((e ^ 2) ^ 2 * p₂ φ z)
    linarith

/-- Without friction the refresh does nothing. -/
theorem refresh_zero (h : ℝ) (z : E × E) : refresh E 0 h z = dirac z := by
  have e : (fun ξ : E => mv z (ca 0 h) (cs 0 h) ξ) = fun _ => z := by
    funext ξ; simp [mv, RefreshExpansion.ca, RefreshExpansion.cs]
  rw [refresh, rk_apply (mv_meas2 _ _)]
  change (stdGaussian E).map (fun ξ : E => mv z (ca 0 h) (cs 0 h) ξ) = _
  rw [e, Measure.map_const, measure_univ, one_smul]

/-- The refresh over the step `e ^ 2`, also without friction. -/
theorem ref_expands (Q : Quad V Cv) (g : 0 ≤ γ) {e₀ : ℝ} (e1 : e₀ ≤ 1) :
    Expands V Γ e₀ (fun e => refresh E γ (e ^ 2)) (fun _ _ => 0) (gO γ) (fun _ _ => 0) := by
  rcases g.eq_or_lt with rfl | g
  · refine ⟨fun θ hθ => ⟨θ, 1, hθ, zero_le_one, fun e h0 h1 z => ?_⟩, fun _ _ => test_zero Q.nonneg Γ,
      fun φ h => test_gO Q 0 h, fun _ _ => test_zero Q.nonneg Γ, fun φ h θ hθ => ⟨0, le_rfl, fun e h0 h1 z => ?_⟩⟩
    · rw [refresh_zero, lintegral_dirac, one_mul]
    · have : gO 0 φ z = 0 := by simp [gO]
      have a : act (refresh E 0 (e ^ 2)) φ z = φ z := by rw [act, refresh_zero, integral_dirac]
      beta_reduce
      rw [a, this]; simp
  · exact sq_expands Q.nonneg e1 (refresh_expands Q g Γ)

/-- Half a drift over the step `e ^ 2`. -/
theorem half_expands (Q : Quad V Cv) {e₀ : ℝ} (e1 : e₀ ≤ 1) :
    Expands V Γ e₀ (fun e => drK E (e ^ 2)) (fun _ _ => 0) (fun φ => along dr φ) (fun _ _ => 0) := by
  have D := fields_drift (Γ := Γ) Q
  have F : Fields V Γ (posN E) (fun _ : Unit => fun _ => (0 : E × E)) (fun _ => dr) Cv :=
    ⟨D.R0, D.scB, D.scA, D.invB, D.invA, D.memB, fun _ _ => rfl, fun _ _ _ _ => rfl, D.sizeB, D.sizeA⟩
  have w : (dirac () : Measure Unit).real {()} = 1 := by
    have : ({()} : Set Unit) = Set.univ := by ext; simp
    rw [this, probReal_univ]
  have z0 : ∀ φ : E × E → ℝ, along (fun _ => (0 : E × E)) φ = fun _ => 0 := fun φ => funext fun z => map_zero _
  have X := curve_expands (ν := dirac ()) (F := fun e => drF (e ^ 2)) (h₀ := e₀) Q.nonneg Q.cont.measurable Q.C0 Q.slow F
    (fun e => drF_meas _) e1 fun e h0 h1 z b => by
      have : drF (e ^ 2) (z, b) - (z + (e • (0 : E × E) + e ^ 2 • dr z)) = 0 := by
        refine Prod.ext ?_ ?_
        · change z.1 + (e ^ 2 / 2) • z.2 - (z.1 + (e • (0 : E) + e ^ 2 • (1 / 2 : ℝ) • z.2)) = 0
          module
        · change z.2 - (z.2 + (e • (0 : E) + e ^ 2 • (0 : E))) = 0
          module
      have v := Q.nonneg z
      have w := mul_nonneg Q.C0 (by linarith : 0 ≤ 1 + V z)
      rw [this]
      exact (by simp : ‖(0 : E × E)‖ ^ 2 = 0).le.trans (mul_nonneg (by positivity) w)
  have zz : ∀ (Y : E × E → E × E) (z : E × E), along Y (fun _ => (0 : ℝ)) z = 0 := fun Y z => by simp [along]
  refine congr3 X (fun φ _ => funext fun z => ?_) (fun φ _ => funext fun z => ?_) fun φ _ => funext fun z => ?_
  · simp only [q₁, Fintype.sum_unique]
    change _ = (dirac () : Measure Unit).real {()} • _
    rw [w, one_smul, z0]
  · simp only [q₂, Fintype.sum_unique]
    change _ = (dirac () : Measure Unit).real {()} • _
    rw [w, one_smul]; simp only [z0, zz]; simp
  · simp only [q₃, Fintype.sum_unique]
    change _ = (dirac () : Measure Unit).real {()} • _
    rw [w, one_smul]; simp only [z0, zz]; simp

variable [MeasurableSingletonClass β]

omit [MeasurableSingletonClass β] in
theorem msr_noise (H : Noise V Γ s n S ν Kh h₀ R) (c h : ℝ) : Msr s (fun b y => c • n b y) (Kh h) := by
  have i : Continuous fun x : E => ((x, 0) : E × E) := by fun_prop
  refine ⟨(H.scs.1.continuous.comp i).measurable, fun b => (((H.scn b).1.continuous.comp i).const_smul c).measurable,
    fun b => ?_⟩
  exact (((H.mK h b).comp continuous_fst).clm_apply continuous_snd).measurable

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSingletonClass β] in
theorem fields_s (Q : Quad V Cv) (H : Noise V Γ s n S ν Kh h₀ R) (c : ℝ) :
    Fields V Γ (velN E) (sA n c) (sB s S c) (c ^ 2 * R ^ 2 + 2 * R + 2 * c ^ 4 * R ^ 2 * Cv + (R * c ^ 4) ^ 2 * Cv) := by
  have R0 := H.R0
  have C0 := Q.C0
  have hV := Q.nonneg
  refine ⟨by positivity, fun b => (fld_nf hV H b).sc.smul c, fun b => (fld_kf hV H).sc.add ((fld_kb Q H b).sc.smul _),
    fun b g hg z => by simp only [sA, (fld_nf hV H b).inv g hg z],
    fun b g hg z => by simp only [sB, (fld_kf hV H).inv g hg z, (fld_kb Q H b).inv g hg z],
    fun b z => by change c • (0 : E) = 0; simp, fun b z => by change (0 : E) + c ^ 2 • (0 : E) = 0; simp,
    fun b z w hw => ?_, fun b z => ?_, fun b z => ?_⟩
  · have : w.1 = 0 := hw
    simp [sA, nf, this]
  · have v := hV z
    have : ‖sA n c b z‖ ≤ |c| * R := by
      rw [sA, norm_smul, Real.norm_eq_abs, nf, norm_up]; gcongr; exact H.bn b z.1
    have p : 0 ≤ 2 * R + 2 * c ^ 4 * R ^ 2 * Cv + (R * c ^ 4) ^ 2 * Cv := by positivity
    calc _ ≤ (|c| * R) ^ 2 := by gcongr
      _ = c ^ 2 * R ^ 2 := by rw [mul_pow, sq_abs]
      _ ≤ _ := by nlinarith [mul_nonneg (by positivity : 0 ≤ c ^ 2 * R ^ 2) v, mul_nonneg p (by linarith : 0 ≤ 1 + V z)]
  · have v := hV z
    have a := H.bs z
    have k := Q.vel z
    have e : sB s S c b z = (0, s z.1 + (c ^ 2 * (-(1 / 2 : ℝ))) • S b z.1 z.2) := by
      simp only [sB, kf, kb, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, smul_smul]
    have m : ‖(c ^ 2 * (-(1 / 2 : ℝ))) • S b z.1 z.2‖ ≤ c ^ 2 * (R * ‖z.2‖) := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg c), abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have := (ContinuousLinearMap.le_opNorm (S b z.1) z.2).trans (mul_le_mul_of_nonneg_right (H.bS b z.1) (norm_nonneg _))
      have c2 := sq_nonneg c
      nlinarith [norm_nonneg (S b z.1 z.2), mul_nonneg c2 (norm_nonneg (S b z.1 z.2)), mul_le_mul_of_nonneg_left this c2]
    rw [e, norm_up]
    calc _ ≤ (‖s z.1‖ + c ^ 2 * (R * ‖z.2‖)) ^ 2 := by gcongr; exact (norm_add_le _ _).trans (add_le_add le_rfl m)
      _ ≤ 2 * ‖s z.1‖ ^ 2 + 2 * (c ^ 4 * R ^ 2 * ‖z.2‖ ^ 2) := by nlinarith [sq_nonneg (‖s z.1‖ - c ^ 2 * (R * ‖z.2‖))]
      _ ≤ 2 * (R * (1 + V z)) + 2 * (c ^ 4 * R ^ 2 * (Cv * (1 + V z))) := by gcongr
      _ ≤ _ := by
        have p : 0 ≤ c ^ 2 * R ^ 2 + (R * c ^ 4) ^ 2 * Cv := by positivity
        nlinarith [mul_nonneg p (by linarith : 0 ≤ 1 + V z)]

variable [IsProbabilityMeasure ν]

/-- **The kick in powers of `e`.** -/
theorem kick_expands (Q : Quad V Cv) (H : Noise V Γ s n S ν Kh h₀ R) (c0 : 0 < c) {e₀ : ℝ} (e1 : e₀ ≤ 1) (ce : c * e₀ ≤ h₀) :
    Expands V Γ e₀ (fun e => kK s (fun b y => (c / e) • n b y) ν (fun _ => Kh (c * e)) (e ^ 2))
      (q₁ ν (sA n c)) (q₂ ν (sA n c) (sB s S c)) (q₃ ν (sA n c) (sB s S c)) :=
  curve_expands (F := fun e => kF s (fun b y => (c / e) • n b y) (fun _ => Kh (c * e)) (e ^ 2)) Q.nonneg Q.cont.measurable Q.C0
    Q.slow (fields_s Q H c) (fun e => GrowKernel.kF_meas (Kh := fun _ => Kh (c * e)) (msr_noise H (c / e) (c * e))) e1
    fun e h0 h1 z b => by
      have R0 := H.R0
      have C0 := Q.C0
      have v := Q.nonneg z
      rw [kick_err e h0.ne', norm_up]
      calc _ ≤ (R * (c * e) ^ 4 * ‖z.2‖) ^ 2 := by
            gcongr
            exact (ContinuousLinearMap.le_opNorm _ _).trans (by
              gcongr; exact H.damp (c * e) (by positivity) ((by gcongr : c * e ≤ c * e₀).trans ce) b z.1)
        _ = (e ^ 4) ^ 2 * ((R * c ^ 4) ^ 2 * ‖z.2‖ ^ 2) := by ring
        _ ≤ (e ^ 4) ^ 2 * ((R * c ^ 4) ^ 2 * (Cv * (1 + V z))) := by gcongr; exact Q.vel z
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have p : 0 ≤ c ^ 2 * R ^ 2 + 2 * R + 2 * c ^ 4 * R ^ 2 * Cv := by positivity
          nlinarith [mul_nonneg p (by linarith : 0 ≤ 1 + V z)]

end kernels

end RTS.StrnExpand
