import RTS.Bias.RadialTargets.BiasSourceTerm

/-!
# The bias theorem for a family of refreshed chains (paper: `thm:gauss-clean`(iii), `thm:gauss`)

The chains `T K` have the ends `F K` and the energy errors `W K`, and the pair of ends is exchangeable with the weight `e^{-W K}` (`Rev`).
Their drift and their minorization hold with constants that do not depend on `K`. If the density `E e^{-W K}` is `1 + κ (q + o(1))` at every
point, with a dominating exponential, if `a - P a = q`, and if the adjoint of `T K` on `a` converges to `P a` at every point in the same sense,
then the stationary laws satisfy `μ f = π f + κ (∫ a f dπ + o(1))`, uniformly over all measurable `f` with `|f| ≤ e^{λ|x|}` (`main`).
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace ContDiff

namespace RTS.BiasMain

open BiasHarris BiasAbstract BiasKernel BiasLimit BiasSource

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The weight `e^{λ|x|}`. -/
noncomputable def wt (lam : ℝ) (x : E) : ℝ := exp (lam * ‖x‖)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem meas_wt [NormedSpace ℝ E] (lam : ℝ) : Measurable (wt lam : E → ℝ) := by unfold wt; fun_prop

theorem one_le_wt {lam : ℝ} (l0 : 0 ≤ lam) (x : E) : 1 ≤ wt lam x := one_le_exp (by positivity)

theorem wt_pos (lam : ℝ) (x : E) : 0 < wt lam x := exp_pos _

/-- A family of refreshed chains on `E` with the reference law `pr`. -/
structure Fam (pr : Measure E) {Θ : ℕ → Type*} [∀ K, MeasurableSpace (Θ K)] (ν : ∀ K, Measure (Θ K)) (F : ∀ K, E × Θ K → E)
    (W : ∀ K, E × Θ K → ℝ) (S₀ : ℝ) : Prop where
  prob : ∀ K, IsProbabilityMeasure (ν K)
  rev : ∀ K, Rev pr (ν K) (F K) (W K)
  path : ∀ K p, ‖F K p‖ ≤ ‖p.1‖ + S₀

/-- Uniform drift and minorization. -/
structure UErg {X : Type*} [MeasurableSpace X] (T : ℕ → Kernel X X) (V : X → ℝ) (lam K₁ R ε : ℝ) (n₀ : ℕ) : Prop where
  l0 : 0 ≤ lam
  l1 : lam < 1
  K0 : 0 < K₁
  e0 : 0 < ε
  n1 : 1 ≤ n₀
  R0 : 4 * (K₁ / (1 - lam)) / (1 - lam) + 1 ≤ R
  drift : ∀ᶠ K in atTop, Drift (T K) V lam K₁
  minor : ∀ᶠ K in atTop, ∃ η : Measure X, ENNReal.ofReal ε ≤ η univ ∧ ∀ z, V z ≤ R → η ≤ (T K ^ n₀) z

/-- Uniform geometric ergodicity. -/
theorem UErg.erg {X : Type*} [MeasurableSpace X] [Nonempty X] {T : ℕ → Kernel X X} [∀ K, IsMarkovKernel (T K)] {V : X → ℝ} {lam K₁ R ε : ℝ}
    {n₀ : ℕ} (h : UErg T V lam K₁ R ε n₀) : ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧ ∃ μ : ℕ → Measure X,
      ∀ᶠ K in atTop, Erg (T K) V C ρ (K₁ / (1 - lam)) (μ K) := by
  obtain ⟨C, ρ, H⟩ := erg_of (X := X) h.l0 h.l1 h.K0 h.e0 h.n1 h.R0
  have H' : ∀ᶠ K in atTop, ∃ μ, Erg (T K) V C ρ (K₁ / (1 - lam)) μ := by
    filter_upwards [h.drift, h.minor] with K h1 h2
    exact H (T K) V h1 h2
  obtain ⟨K, μ, hμ⟩ := H'.exists
  classical
  refine ⟨C, ρ, hμ.C0, hμ.r0, hμ.r1, fun K => if h : ∃ μ, Erg (T K) V C ρ (K₁ / (1 - lam)) μ then h.choose else 0, ?_⟩
  filter_upwards [H'] with K hK
  rw [dif_pos hK]; exact hK.choose_spec

theorem main {pr : Measure E} [IsProbabilityMeasure pr] (hT : ∀ C : ℝ, Integrable (fun x => exp (C * ‖x‖)) pr) {lw : ℝ} (lw0 : 0 ≤ lw)
    {Θ : ℕ → Type*} [∀ K, MeasurableSpace (Θ K)] {ν : ∀ K, Measure (Θ K)} {F : ∀ K, E × Θ K → E}
    {W : ∀ K, E × Θ K → ℝ} {S₀ : ℝ} (hF : Fam pr ν F W S₀) {P : Kernel E E} [IsMarkovKernel P] {lam K₁ C ρ M : ℝ} {μ : ℕ → Measure E}
    (hdr : ∀ᶠ K in atTop, Drift (ker (ν K) (F K)) (wt lw) lam K₁)
    (herg : ∀ᶠ K in atTop, Erg (ker (ν K) (F K)) (wt lw) C ρ M (μ K)) {κ : ℕ → ℝ} (κ0 : ∀ᶠ K in atTop, 0 < κ K)
    {a q : ℕ → E → ℝ} (ma : ∀ K, Measurable (a K)) (mq : ∀ K, Measurable (q K)) {A : ℝ} (ba : ∀ K x, |a K x| ≤ A * wt lw x)
    (ha : ∀ K x, a K x - ∫ y, a K y ∂P x = q K x) (a0 : ∀ K, ∫ x, a K x ∂pr = 0)
    (d1 : ∀ x, Tendsto (fun K => (dn (ν K) (W K) x - 1) / κ K - q K x) atTop (𝓝 0)) {A₁ B₁ : ℝ}
    (b1 : ∀ᶠ K in atTop, ∀ x, |(dn (ν K) (W K) x - 1) / κ K - q K x| ≤ A₁ * exp (B₁ * ‖x‖))
    (d2 : ∀ x, Tendsto (fun K => adj (ν K) (F K) (W K) (a K) x - ∫ y, a K y ∂P x) atTop (𝓝 0)) {A₂ B₂ : ℝ}
    (b2 : ∀ᶠ K in atTop, ∀ x, |adj (ν K) (F K) (W K) (a K) x - ∫ y, a K y ∂P x| ≤ A₂ * exp (B₂ * ‖x‖)) {ε : ℝ} (ε0 : 0 < ε) :
    ∀ᶠ K in atTop, ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lw x) →
      |∫ y, f y ∂μ K - ∫ y, f y ∂pr - κ K * ∫ x, a K x * f x ∂pr| ≤ ε * κ K := by
  haveI := hF.prob
  haveI : ∀ K, IsMarkovKernel (ker (ν K) (F K)) := fun K => markov_ker (hF.rev K).mF
  have mV : Measurable (wt lw : E → ℝ) := meas_wt lw
  have V1 : ∀ x : E, 1 ≤ wt lw x := one_le_wt lw0
  have mw : ∀ K, Measurable (dn (ν K) (W K)) := fun K =>
    (((hF.rev K).mW.neg.exp).stronglyMeasurable.integral_prod_right').measurable
  have ma' : ∀ K, Measurable (adj (ν K) (F K) (W K) (a K)) := fun K =>
    ((((ma K).comp (hF.rev K).mF).mul (hF.rev K).mW.neg.exp).stronglyMeasurable.integral_prod_right').measurable
  have mb : ∀ K, Measurable fun x => ∫ y, a K y ∂P x := fun K => ((ma K).stronglyMeasurable.integral_kernel).measurable
  have VV : ∀ (C : ℝ) (x : E), exp (C * ‖x‖) * wt lw x = exp ((C + lw) * ‖x‖) := fun C x => by
    rw [wt, ← exp_add]; congr 1; ring
  have iVV : ∀ K, Integrable (fun p : E × Θ K => wt lw p.1 * wt lw (F K p)) (pr.prod (ν K)) := fun K => by
    have i := ((hT (2 * lw)).const_mul (exp (lw * S₀))).comp_fst (ν K)
    refine i.mono' ((mV.comp measurable_fst).mul (mV.comp (hF.rev K).mF)).aestronglyMeasurable (.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (mul_pos (wt_pos _ _) (wt_pos _ _)).le]
    simp only [wt]
    rw [← exp_add, ← exp_add]
    refine exp_le_exp.mpr ?_
    have := mul_le_mul_of_nonneg_left (hF.path K p) lw0
    linarith
  have ia : ∀ K, Integrable (fun x => |a K x| * wt lw x) pr := fun K => by
    refine ((hT (lw + lw)).const_mul A).mono' (((ma K).abs.mul mV).aestronglyMeasurable) (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (wt_pos _ _).le), ← VV, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (ba K x) (wt_pos _ _).le
  obtain ⟨t1, i1⟩ := weighted (g := fun _ => 0) hT lw (fun K => (((mw K).sub_const 1).div_const (κ K)).sub (mq K)) measurable_const b1 d1
  obtain ⟨t2, i2⟩ := weighted (g := fun _ => 0) hT lw (fun K => (ma' K).sub (mb K)) measurable_const b2 d2
  simp only [sub_zero] at t1 i1 t2 i2
  have e1 : ∀ K, 0 < κ K → ∀ x, |dn (ν K) (W K) x - 1 - κ K * q K x| * wt lw x =
      κ K * (|(dn (ν K) (W K) x - 1) / κ K - q K x| * exp (lw * ‖x‖)) := fun K hK x => by
    have : dn (ν K) (W K) x - 1 - κ K * q K x = κ K * ((dn (ν K) (W K) x - 1) / κ K - q K x) := by field_simp
    rw [this, abs_mul, abs_of_pos hK, wt]; ring
  refine limit_var (P := P) (T := fun K => ker (ν K) (F K)) (w := fun K => dn (ν K) (W K)) (a' := fun K => adj (ν K) (F K) (W K) (a K)) (hT lw) ma
    ha a0 ia mw ma' (lam' := lam) (K₁ := K₁) (C' := C) (ρ' := ρ) (M' := M) ?_ ?_ ?_ ε0
  · filter_upwards [κ0, hdr, herg, i1, i2] with K k0 h1 h2 j1 j2
    refine ⟨k0, h1, h2, fun G mG ⟨B, hG⟩ => ?_, fun G mG ⟨B, hG⟩ => ?_, ?_, j2⟩
    · exact ((hF.rev K).pairing mV V1 (iVV K) (ma K) (ba K) mG hG).1
    · exact ((hF.rev K).pairing mV V1 (iVV K) (ma K) (ba K) mG hG).2
    · exact (j1.const_mul (κ K)).congr (.of_forall fun x => (e1 K k0 x).symm)
  · refine t1.congr' ?_
    filter_upwards [κ0] with K k0
    rw [eq_div_iff k0.ne', mul_comm, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x => (e1 K k0 x).symm)
  · exact t2

end RTS.BiasMain
