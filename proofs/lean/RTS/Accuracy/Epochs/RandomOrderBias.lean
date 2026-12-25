import RTS.Accuracy.Epochs.GeneratorBetweenErrors

/-!
# Batches in random order: the bias with its coefficient (paper: `thm:epochs`)

`random_order` is the theorem for steps without damping when the errors of every epoch add up to zero and every batch has error
zero in the mean over the random order. Let `σ_j` be the sum of the errors of the first `j` batches of an epoch. The
coefficient of `h²` is the one of the full gradient, `-∫ T0 φ`, plus the mean of `((σ_j·∇ₓ) σ_j)·∇ᵥφ` over the `m` steps of an
epoch and over the order (`macc`). It is not changed by errors that do not depend on the position.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal

namespace RTS.EpoRand

open DerivNorm ChainPoisson ChainGenerator StepExpansion CurveTaylor RandomStep GaussIBP StepBias KineticRefresh
  RefreshExpansion StepSplitting SplitStep ChainStep BiasTerm BiasFormula MinibatchBias MinibatchTheorem MinibatchInstances
  StationaryLaw TargetLaw EpoStep EpoWord EpoExp EpoAlg EpoCoeff EpoLaw EpoMean EpoBias EpoMain EpoCases EpoThird EpoCoef
open CutSharp (BD)
open NfxBias (One Order2)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {V : E × E → ℝ} {Γ : Set E} {β Ω : Type*} {Cv : ℝ}
  {s : E → E} {n : β → E → E} {Kh : ℝ → β → E → E →L[ℝ] E} {h₀ R γ : ℝ} [Fintype Ω] {p : Ω → ℝ} {m : ℕ} {v : Ω → Fin m → β}

/-- **The mean of `(σ_j·∇) σ_j` over the steps `j` of an epoch and over the words**, where `σ_j` is the sum of the errors of the
first `j` batches. -/
noncomputable def macc (p : Ω → ℝ) (v : Ω → Fin m → β) (n : β → E → E) (x : E) : E :=
  ∑ ω, p ω • ((m : ℝ)⁻¹ • ∑ j ∈ range m, slf (nS n) ((List.ofFn (v ω)).take j) x)

theorem mean_lag {A : Type*} [Ring A] [Algebra ℝ A] {N : β → A} : ∀ {m : ℕ} {v : Ω → Fin m → β},
    (∀ i, ∑ ω, p ω • N (v ω i) = 0) → ∑ ω, p ω • lag N (List.ofFn (v ω)) = 0
  | 0, v, _ => by simp [lag]
  | m + 1, v, h => by
    have ih := mean_lag (v := fun ω i => v ω i.succ) fun i => h i.succ
    have is := mean_sum (X := fun _ : Ω => (1 : A)) (P := 0) (v := fun ω i => v ω i.succ) fun i => by simpa using h i.succ
    simp only [one_mul, smul_zero] at is
    simp only [List.ofFn_succ, lag, List.length_ofFn, smul_add, smul_sub, sum_add_distrib, sum_sub_distrib,
      smul_comm (p _) (m : ℝ)]
    rw [ih, is, ← smul_sum, h 0]; simp

variable [FiniteDimensional ℝ E] [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]

section ops
variable (Q : Quad V Cv) (H : Reg V Γ s n (fun _ _ => 0) Kh h₀ R)
include Q H

omit [Fintype Ω] [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] in
theorem kb_zero (b : β) : (Dop (H.kb Q b) : Module.End ℝ (TS Q.nonneg Γ)) = 0 := Dop_zero _ fun z => by simp [kb]

omit [Fintype Ω] [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] in
theorem Tb_free (b : β) : Tb Q H γ b = pal (ex (OO Q Γ (γ / 2))) (ex (Dop (fld_dr Q)))
    (ex (Dop (H.kf Q.nonneg) + Dop (fld_nf Q.nonneg H b))) := by
  have ad : (Dop (H.ka Q.nonneg b) : Module.End ℝ (TS Q.nonneg Γ)) = Dop (H.kf Q.nonneg) + Dop (fld_nf Q.nonneg H b) :=
    Dop_add _ _ _ fun z => by simp [ka, kf, nf]
  rw [Tb, kb_zero Q H, add_zero, zero_mul, add_zero, ad]; rfl

theorem rep_trd {w : Ω → List β} (φ : TS Q.nonneg Γ) : (EF s n (fun _ _ => 0) γ p w).2.2 φ.1 =
    ((∑ ω, p ω • (wt (Tb Q H γ) (w ω)).2.2 : Module.End ℝ (TS Q.nonneg Γ)) φ).1 := by
  funext z
  rw [sum_TS]
  exact sum_congr rfl fun ω _ => by rw [(rep_word Q H (w ω)).2.2 φ]; rfl

omit [Fintype Ω] [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] in
theorem rep_T0 (φ : TS Q.nonneg Γ) : T0 s γ φ.1 =
    ((pal (ex (OO Q Γ (γ / 2))) (ex (Dop (fld_dr Q))) (ex (Dop (H.kf Q.nonneg)))).2.2 φ).1 := by
  have a := rep_det (dirac ()) Q.nonneg (fld_dr (Γ := Γ) Q)
  have o := rep_O (Γ := Γ) Q γ
  have f := rep_det (dirac ()) Q.nonneg (H.kf Q.nonneg)
  exact ((((o.tr a).tr f).tr a).tr o).2.2 φ

omit [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] in
/-- A combination of errors that vanishes. -/
theorem comb_zero {ι : Type*} (u : Finset ι) (a : ι → ℝ) (b : ι → β) (h : ∀ x, ∑ i ∈ u, a i • n (b i) x = 0) :
    ∑ i ∈ u, a i • (Dop (fld_nf Q.nonneg H (b i)) : Module.End ℝ (TS Q.nonneg Γ)) = 0 := ext_TS fun ψ z => by
  rw [sum_TS]
  have l : ∀ i, a i • ((Dop (fld_nf Q.nonneg H (b i)) : Module.End ℝ (TS Q.nonneg Γ)) ψ).1 z =
      ((fderiv ℝ ψ.1 z).comp (ContinuousLinearMap.inr ℝ E E)) (a i • n (b i) z.1) := fun i => by rw [map_smul]; rfl
  simp only [l]
  rw [← _root_.map_sum, h, map_zero]; rfl

variable [MeasurableSpace E] [BorelSpace E] {pr : Measure E}

omit [Fintype Ω] [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] in
theorem slf_sc (u : List β) : SC V fun z : E × E => ((0 : E), slf (nS n) u z.1) := by
  have := (fld_slfw Q H u).sc.smul (-1)
  convert this using 2 with z
  simp

omit [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] in
theorem int_macc (P : Prd V Γ s pr) {φ : E × E → ℝ} (t : Test V Γ φ) :
    ∫ z, fderiv ℝ φ z (0, macc p v n z.1) ∂pr.prod (stdGaussian E) = (m : ℝ)⁻¹ *
      ∑ ω, p ω * ∑ j ∈ range m, ∫ z, fderiv ℝ φ z (0, slf (nS n) ((List.ofFn (v ω)).take j) z.1) ∂pr.prod (stdGaussian E) := by
  have i : ∀ u, Integrable (fun z : E × E => fderiv ℝ φ z (0, slf (nS n) u z.1)) (pr.prod (stdGaussian E)) := fun u =>
    P.int _ (SC.app t.1.fderiv (slf_sc Q H u))
  have g : ∀ z : E × E, fderiv ℝ φ z (0, macc p v n z.1) =
      (m : ℝ)⁻¹ * ∑ ω, p ω * ∑ j ∈ range m, fderiv ℝ φ z (0, slf (nS n) ((List.ofFn (v ω)).take j) z.1) := fun z => by
    change ((fderiv ℝ φ z).comp (ContinuousLinearMap.inr ℝ E E)) (macc p v n z.1) = _
    rw [macc, _root_.map_sum, mul_sum]
    refine sum_congr rfl fun ω _ => ?_
    rw [map_smul, map_smul, _root_.map_sum, smul_eq_mul, smul_eq_mul, mul_left_comm]; rfl
  simp only [g]
  rw [integral_const_mul, integral_finsetSum _ fun ω _ => (integrable_finsetSum _ fun j _ => i _).const_mul _]
  refine congrArg _ (sum_congr rfl fun ω _ => ?_)
  rw [integral_const_mul, integral_finsetSum _ fun j _ => i _]

/-- **The coefficients of the bias for a random order.** The solution `φ` of the Poisson equation has the corrector
`-½ gen φ`. -/
theorem coef (P : Prd V Γ s pr) (hp : Wt p) (m0 : 0 < m) (zero : ∀ ω x, ∑ i, n (v ω i) x = 0)
    (one : ∀ i x, ∑ ω, p ω • n (v ω i) x = 0) {φ : E × E → ℝ} (t : Test V Γ φ) {f : E → ℝ} {c : ℝ}
    (e : ∀ z, gen s γ φ z = f z.1 - c) :
    ∃ u, Test V Γ u ∧ Corr pr s n (fun _ _ => 0) γ m p (fun ω => List.ofFn (v ω)) φ u ∧
      hsq pr s n (fun _ _ => 0) γ m p (fun ω => List.ofFn (v ω)) φ u = -∫ z, T0 s γ φ z ∂pr.prod (stdGaussian E) +
        ∫ z, fderiv ℝ φ z (0, macc p v n z.1) ∂pr.prod (stdGaussian E) := by
  have mn : (m : ℝ) ≠ 0 := by exact_mod_cast m0.ne'
  obtain ⟨φ', hφ'⟩ : ∃ φ' : TS Q.nonneg Γ, φ'.1 = φ := ⟨⟨φ, t⟩, rfl⟩
  subst hφ'
  let N : β → Module.End ℝ (TS Q.nonneg Γ) := fun b => Dop (fld_nf Q.nonneg H b)
  have z0 : ∀ ω, ∑ i, N (v ω i) = 0 := fun ω => by
    have := comb_zero Q H univ (fun _ => (1 : ℝ)) (v ω) fun x => by simpa using zero ω x
    simpa only [one_smul] using this
  have z1 : ∀ i, ∑ ω, p ω • N (v ω i) = 0 := fun i => comb_zero Q H univ p (fun ω => v ω i) (one i)
  have sz : ∀ ω, ((List.ofFn (v ω)).map N).sum = 0 := fun ω => by rw [List.map_ofFn, List.sum_ofFn]; exact z0 ω
  -- the second-order coefficient is half the square of the first
  have sec : ∑ ω, p ω • (wt (Tb Q H γ) (List.ofFn (v ω))).2.1 = ((m : ℝ) ^ 2 / 2) • (L0 Q H γ * L0 Q H γ) := by
    rw [mean_op Q H hp (fun ω => List.length_ofFn) fun x => sum_eq_zero fun ω _ => by
      rw [nS, List.map_ofFn, List.sum_ofFn]; exact (congrArg _ (zero ω x)).trans (smul_zero _)]
    have l := mean_lag (A := Module.End ℝ (TS Q.nonneg Γ)) (N := N) z1
    have k : ∀ ω, ((List.ofFn (v ω)).map fun b => (Dop (H.kb Q b) : Module.End ℝ (TS Q.nonneg Γ))).sum = 0 := fun ω => by
      rw [List.map_ofFn, List.sum_ofFn]; exact sum_eq_zero fun i _ => kb_zero Q H _
    have r : ∀ ω, ((1 / 2 : ℝ) • (((List.ofFn (v ω)).map fun b => (Dop (fld_nf Q.nonneg H b) : Module.End ℝ (TS Q.nonneg Γ))).sum *
        ((List.ofFn (v ω)).map fun b => (Dop (fld_nf Q.nonneg H b) : Module.End ℝ (TS Q.nonneg Γ))).sum) +
        ((List.ofFn (v ω)).map fun b => (Dop (H.kb Q b) : Module.End ℝ (TS Q.nonneg Γ))).sum) = 0 := fun ω => by
      rw [k, show ((List.ofFn (v ω)).map fun b => (Dop (fld_nf Q.nonneg H b) : Module.End ℝ (TS Q.nonneg Γ))).sum = 0 from sz ω]
      simp
    simp only [r, smul_zero, sum_const_zero]
    rw [show ∑ ω, p ω • lag (fun b => (Dop (fld_nf Q.nonneg H b) : Module.End ℝ (TS Q.nonneg Γ))) (List.ofFn (v ω)) = 0 from l]
    simp only [mul_zero, zero_mul]; module
  have s2 : ∀ ψ : TS Q.nonneg Γ, ∀ z, (EF s n (fun _ _ => 0) γ p fun ω => List.ofFn (v ω)).2.1 ψ.1 z =
      (m : ℝ) ^ 2 / 2 * (L0 Q H γ (L0 Q H γ ψ)).1 z := fun ψ z => by rw [rep_two Q H ψ, sec]; rfl
  have i2 : ∀ ψ : TS Q.nonneg Γ, ∫ z, (L0 Q H γ ψ).1 z ∂pr.prod (stdGaussian E) = 0 := fun ψ => int_L0 Q P H γ ψ
  let u : TS Q.nonneg Γ := (-(1 / 2 : ℝ)) • L0 Q H γ φ'
  refine ⟨u.1, u.2, fun z => ?_, ?_⟩
  · simp only [s2, ← mul_assoc]
    rw [integral_const_mul, i2, rep_L0 Q H γ u]
    change (L0 Q H γ ((-(1 / 2 : ℝ)) • L0 Q H γ φ')).1 z = _
    rw [map_smul]
    change (-(1 / 2 : ℝ)) * (L0 Q H γ (L0 Q H γ φ')).1 z = _
    field_simp; ring
  -- the third-order coefficient
  obtain ⟨Λ, hΛ⟩ := functional Q H P φ'
  have k1 : ∀ X, L0 Q H γ * X ∈ LinearMap.ker Λ := fun X => (hΛ _).trans (int_L0 Q P H γ (X φ'))
  have k2 : ∀ X b, X * N b * L0 Q H γ ∈ LinearMap.ker Λ := fun X b => by
    refine (hΛ _).trans ?_
    change J Q P (X (N b (L0 Q H γ φ'))) = 0
    rw [show N b (L0 Q H γ φ') = 0 from kill Q H e b, map_zero, map_zero]
  have M := mean_three (T := Tb Q H γ) (N := N) (K := LinearMap.ker Λ) hp.one k1 k2 (Tb_one Q H)
    (fun b => by rw [Tb_two Q H, kb_zero Q H, add_zero])
    (fun b => by rw [Tb_free Q H, step_three _ _ _ _ (kick_com Q H b)]; rfl) (nf_comm Q.nonneg H) z0 z1
  have dg : ∀ u : List β, Λ ((u.map N).sum * L0 Q H γ * (u.map N).sum) =
      ∫ z, fderiv ℝ φ'.1 z (0, slf (nS n) u z.1) ∂pr.prod (stdGaussian E) := fun u => by
    have a1 : Λ ((u.map N).sum * (u.map N).sum * L0 Q H γ) = 0 :=
      LinearMap.mem_ker.mp (mem_sum (K := LinearMap.ker Λ) (N := N) (L := L0 Q H γ) k2 (u.map N).sum u)
    have a2 : Λ (L0 Q H γ * ((u.map N).sum * (u.map N).sum)) = 0 := k1 _
    have a3 : Λ (Dop (fld_slfw Q H u)) = -∫ z, fderiv ℝ φ'.1 z (0, slf (nS n) u z.1) ∂pr.prod (stdGaussian E) := by
      rw [hΛ, ← integral_neg]
      refine integral_congr_ae (.of_forall fun z => ?_)
      change fderiv ℝ φ'.1 z (0, -slf (nS n) u z.1) = -fderiv ℝ φ'.1 z (0, slf (nS n) u z.1)
      rw [← map_neg]; simp
    have l4 : ∀ X Y : Module.End ℝ (TS Q.nonneg Γ), Λ (X - Y) = Λ X - Λ Y := fun X Y => map_sub Λ X Y
    refine (congrArg Λ (sandwich_word Q H γ u)).trans ?_
    rw [l4, map_smul, map_add, a3]
    erw [a1, a2]
    simp
  have M' : ∫ z, (EF s n (fun _ _ => 0) γ p fun ω => List.ofFn (v ω)).2.2 φ'.1 z ∂pr.prod (stdGaussian E) =
      m * ∫ z, T0 s γ φ'.1 z ∂pr.prod (stdGaussian E) - ∑ ω, p ω * ∑ j ∈ range m,
        ∫ z, fderiv ℝ φ'.1 z (0, slf (nS n) ((List.ofFn (v ω)).take j) z.1) ∂pr.prod (stdGaussian E) := by
    have a : Λ _ = 0 := M
    rw [map_sub, map_sub, map_smul, sub_eq_zero] at a
    rw [rep_trd Q H φ', rep_T0 Q H φ']
    refine ((hΛ _).symm.trans a).trans ?_
    have ac : ∀ ω, Λ (EpoThird.acc (L0 Q H γ) N (List.ofFn (v ω))) = ∑ j ∈ range m,
        ∫ z, fderiv ℝ φ'.1 z (0, slf (nS n) ((List.ofFn (v ω)).take j) z.1) ∂pr.prod (stdGaussian E) := fun ω => by
      rw [EpoThird.acc, _root_.map_sum, List.length_ofFn]; exact sum_congr rfl fun j _ => dg _
    rw [_root_.map_sum]
    simp only [map_smul, ac, smul_eq_mul]
    rw [hΛ]; rfl
  have i3 : Integrable (fun z => (EF s n (fun _ _ => 0) γ p fun ω => List.ofFn (v ω)).2.2 φ'.1 z) (pr.prod (stdGaussian E)) := by
    rw [rep_trd Q H φ']; exact P.int _ (((∑ ω, p ω • (wt (Tb Q H γ) (List.ofFn (v ω))).2.2 : Module.End ℝ (TS Q.nonneg Γ)) φ')).2.1
  rw [hsq]
  simp only [s2]
  rw [integral_add (i3.const_mul _) (((P.int _ (L0 Q H γ (L0 Q H γ u)).2.1).const_mul _).const_mul _), integral_const_mul, M',
    integral_const_mul, integral_const_mul, i2, int_macc Q H P φ'.2]
  field_simp; ring

end ops

variable [MeasurableSpace E] [BorelSpace E] {pr : Measure E} {N : E × E → ℝ} {Sh : β → E → E →L[ℝ] E} {M : ℕ → ℝ}

omit [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] in
/-- What the target and the batches provide, with one growth function `V`. -/
theorem facts (T : Target N Γ pr s γ) (B : Bat Γ n Sh Kh M h₀ R) :
    ∃ (V : E × E → ℝ) (Cv : ℝ) (Kh' : ℝ → β → E → E →L[ℝ] E) (h₀' R' : ℝ) (_ : Quad V Cv), Reg V Γ s n Sh Kh' h₀' R' ∧
      Prd V Γ s pr ∧ (∀ f, Test N Γ f → Test V Γ f) ∧ ∀ f, Test V Γ f → Test N Γ f := by
  obtain ⟨r, μ₀, U, ⟨g, W, S, a, κ, K, L, C, c, T, hc, q1, q2⟩, rfl⟩ := T
  obtain ⟨κ', K', θ₀, Cv, n₀, Y⟩ := sys T
  obtain ⟨R', l, N, Li, hl⟩ := reg T B
  obtain ⟨θ', θ'0, iV⟩ := T.iV
  exact ⟨_, Cv, _, _, R', quad_of_sys Y, N, prd (quad_of_sys Y) T.base T.smooth T.grad T.pU T.iU (scs T) θ'0 iV,
    fun f hf => test_swap hc q2 hf, fun f hf => test_swap hc q1 hf⟩

/-- The kernel `k h` has one stationary law for small steps, and the mean of `f(x)` under it is `E f + h² b + O(h³)` with
`b = -∫ T0 φ + ∫ (a(x)·∇ᵥ) φ` for every solution `φ` of the Poisson equation of `f`. -/
def SecondWith (N : E × E → ℝ) (Γ : Set E) (pr : Measure E) (s : E → E) (γ : ℝ) (a : E → E)
    (k : ℝ → Kernel (E × E) (E × E)) : Prop :=
  ∃ h₁, 0 < h₁ ∧ (∀ h, 0 < h → h ≤ h₁ → One Γ (k h)) ∧ ∀ f : E → ℝ, Test N Γ (fun z : E × E => f z.1) →
    (∃ φ, Test N Γ φ ∧ ∀ z, gen s γ φ z = f z.1 - ∫ x, f x ∂pr) ∧
    ∀ φ, Test N Γ φ → (∀ z, gen s γ φ z = f z.1 - ∫ x, f x ∂pr) →
      Order2 Γ pr k h₁ f (-∫ z, T0 s γ φ z ∂pr.prod (stdGaussian E) + ∫ z, fderiv ℝ φ z (0, a z.1) ∂pr.prod (stdGaussian E))

/-- **Batches in random order, without damping.** The law of the word is arbitrary up to two conditions on the errors: their sum
over an epoch is zero, and every batch has error zero in the mean. The coefficient of `h²` is the one of the full gradient plus
the mean of the velocity derivative of `φ` along `(σ_j·∇) σ_j`, where `σ_j` is the sum of the errors of the first `j` batches
and the mean includes the `m` steps `j` of an epoch. -/
theorem random_order (G : Target N Γ pr s γ) (hn : ∀ b, BD (n b)) (pn : ∀ b, ∀ g ∈ Γ, ∀ x, n b (x + g) = n b x) (hp : Wt p)
    (m0 : 0 < m) (zero : ∀ ω x, ∑ i, n (v ω i) x = 0) (one : ∀ i x, ∑ ω, p ω • n (v ω i) x = 0) :
    SecondWith N Γ pr s γ (macc p v n) (epoch s n (fun _ _ _ => 1) γ p fun ω => List.ofFn (v ω)) := by
  obtain ⟨M, B⟩ := bat_free hn pn
  have z : ∀ ω x, nS n (List.ofFn (v ω)) x = 0 := fun ω x => by rw [nS, List.map_ofFn, List.sum_ofFn]; exact zero ω x
  obtain ⟨h₁, h10, F1, F2⟩ := epochs (w := fun ω => List.ofFn (v ω)) G B hp m0 (fun ω => List.length_ofFn)
    fun x => sum_eq_zero fun ω _ => by rw [z, smul_zero]
  obtain ⟨V, Cv, Kh', h₀', R', Q, H, P, q1, q2⟩ := facts G B
  refine ⟨h₁, h10, F1, fun f hf => ⟨(F2 f hf).1, fun φ t e => ?_⟩⟩
  obtain ⟨u, tu, cu, hu⟩ := coef Q H P hp m0 zero one (q1 _ t) e
  have := ((F2 f hf).2 φ t e).2 u (q2 _ tu) cu
  rw [cool_free z m0, hu] at this
  exact this.order2

end RTS.EpoRand
