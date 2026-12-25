import RTS.Optimality.FrictionMatrix.FrictionMatrixStepDerivative

/-!
# Families of functions along the chain, and their derivatives (paper: `lem:friction-matrix`)

`Tn N h Y` is the expectation of a finite family `Y` after one step, perturbed by a matrix `N` of small coefficients:
`(Tn N h Y)_i (z) = E [Y_i(z') + ∑_j N_ij(z, ζ) Y_j(z')]`. If `Y` follows this rule then the family `jet bs Y`, which consists of `Y` and its
derivatives in the coordinates, follows the same rule with another matrix `dN (Sk s Q) N` of small coefficients (`jet_Tn`). So a statement about
the first derivatives of such families gives the statement about derivatives of every order. The same formula holds with the derivatives of `Y` in
the directions `nb h` of the noise and with the coefficients `Sn`.

* `Tn_deriv`: the derivative passes under the expectation.
* `Tn_sc`: the class of smooth slow functions is preserved.
* `dn_succ`: the norms of the derivatives up to the order `k + 1` through those of the family of derivatives.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.FricJet

open FricDefs FricLight FricCoef FricChain StepExpansion CurveTaylor DerivNorm
open CutSharp (BD)

/-- The derivatives up to the order `k + 1` through the derivatives in the directions of a basis `b` with the coordinates `a`. -/
theorem dn_basis {Z K : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Fintype K] {b : K → Z} {a : K → Z →L[ℝ] ℝ} (ha : ∀ κ, ‖a κ‖ ≤ 1)
    (hb : ∀ w, ∑ κ, a κ w • b κ = w) {g : Z → ℝ} (hg : ContDiff ℝ ∞ g) (k : ℕ) (z : Z) :
    dn (k + 1) g z ≤ |g z| + ∑ κ, dn k (dir (b κ) g) z := by
  have e1 : dn (k + 1) g z = dn k (fderiv ℝ g) z + |g z| := by
    rw [dn, sum_range_succ', norm_iteratedFDeriv_zero, Real.norm_eq_abs, dn]
    simp only [norm_iteratedFDeriv_fderiv]
  let L : K → ℝ →L[ℝ] (Z →L[ℝ] ℝ) := fun κ => ContinuousLinearMap.toSpanSingleton ℝ (a κ)
  have nL : ∀ κ, ‖L κ‖ ≤ 1 := fun κ => by
    simp only [L, ContinuousLinearMap.norm_toSpanSingleton]; exact ha κ
  have e2 : fderiv ℝ g = fun z => ∑ κ, L κ (dir (b κ) g z) := by
    funext z
    refine ContinuousLinearMap.ext fun e => ?_
    conv_lhs => rw [← hb e]
    rw [_root_.map_sum, _root_.sum_apply]
    exact sum_congr rfl fun κ _ => by simp [dir, L, mul_comm]
  have sm : ∀ κ, ContDiff ℝ ∞ (dir (b κ) g) := fun κ => contDiff_dir _ hg
  have one : ∀ κ, dn k (fun z => L κ (dir (b κ) g z)) z ≤ dn k (dir (b κ) g) z := fun κ =>
    sum_le_sum fun _ _ => ((L κ).norm_iteratedFDeriv_comp_left (sm κ).contDiffAt (by exact_mod_cast le_top)).trans
      (mul_le_of_le_one_left (norm_nonneg _) (nL κ))
  rw [e1, e2, add_comm]
  exact add_le_add le_rfl ((dn_sum univ (fun κ _ => (L κ).contDiff.comp (sm κ)) k z).trans (sum_le_sum fun κ _ => one κ))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {U : E → ℝ} {s : E → E} {Q : E → F →L[ℝ] E} {R : E → E →L[ℝ] F} {S : ℕ → ℝ} {α ζ₀ : ℝ}
  {ι : Type} [Fintype ι] {N : ι → ι → ℝ → E × E → F → ℝ} {Y : ι → E × E → ℝ}

/-- The family after one step with the noise `ζ`. -/
noncomputable def Ig (s : E → E) (Q : E → F →L[ℝ] E) (N : ι → ι → ℝ → E × E → F → ℝ) (h : ℝ) (Y : ι → E × E → ℝ) (i : ι) (z : E × E) (ζ : F) : ℝ :=
  Y i (stQ s Q h z ζ) + ∑ j, N i j h z ζ * Y j (stQ s Q h z ζ)

/-- The derivative of `Ig` in the direction `e`. -/
theorem Ig_deriv (D : Data U s Q R S α ζ₀) (hN : ∀ i j, Sm (N i j)) (hY : ∀ i, Differentiable ℝ (Y i)) (h : ℝ) (i : ι) (z : E × E) (ζ : F) :
    DifferentiableAt ℝ (fun z => Ig s Q N h Y i z ζ) z ∧ ∀ e, fderiv ℝ (fun z => Ig s Q N h Y i z ζ) z e =
      fderiv ℝ (fun z => Y i (stQ s Q h z ζ)) z e + ∑ j, (fderiv ℝ (fun z => N i j h z ζ) z e * Y j (stQ s Q h z ζ) +
        N i j h z ζ * fderiv ℝ (fun z => Y j (stQ s Q h z ζ)) z e) := by
  have d1 : ∀ j, HasFDerivAt (fun z => Y j (stQ s Q h z ζ)) (fderiv ℝ (fun z => Y j (stQ s Q h z ζ)) z) z := fun j =>
    (chain D (hY j) h ζ z 0).1.hasFDerivAt
  have d2 : ∀ j, HasFDerivAt (fun z => N i j h z ζ) (fderiv ℝ (fun z => N i j h z ζ) z) z := fun j =>
    (((hN i j).smooth h ζ).differentiable (by simp)).differentiableAt.hasFDerivAt
  have d3 : HasFDerivAt (fun z => Ig s Q N h Y i z ζ) _ z := (d1 i).add (HasFDerivAt.fun_sum fun j (_ : j ∈ univ) => (d2 j).mul (d1 j))
  refine ⟨d3.differentiableAt, fun e => ?_⟩
  rw [d3.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, _root_.sum_apply, smul_eq_mul]
  exact congrArg _ (sum_congr rfl fun j _ => by ring)

/-- The matrix of small coefficients for the family of derivatives. -/
noncomputable def dN [DecidableEq ι] (σ : Cd E → Cd E → ℝ → E × E → F → ℝ) (N : ι → ι → ℝ → E × E → F → ℝ) :
    (ι ⊕ ι × Cd E) → (ι ⊕ ι × Cd E) → ℝ → E × E → F → ℝ
  | .inl i, .inl j => N i j
  | .inl _, .inr _ => fun _ _ _ => 0
  | .inr p, .inl j => fun h z ζ => fderiv ℝ (fun z => N p.1 j h z ζ) z (bs p.2)
  | .inr p, .inr q => fun h z ζ => (if p.1 = q.1 then σ p.2 q.2 h z ζ else 0) + (if p.2 = q.2 then N p.1 q.1 h z ζ else 0) +
      N p.1 q.1 h z ζ * σ p.2 q.2 h z ζ

variable {σ : Cd E → Cd E → ℝ → E × E → F → ℝ} {e : Cd E → E × E} {h : ℝ}

omit [Fintype ι] in
theorem dN_sm [DecidableEq ι] (hσ : ∀ κ κ', Sm (σ κ κ')) (hN : ∀ i j, Sm (N i j)) (p q : ι ⊕ ι × Cd E) : Sm (dN σ N p q) := by
  rcases p with i | p <;> rcases q with j | q
  · exact hN i j
  · exact Sm.zero
  · exact (hN p.1 j).deriv _
  · exact (((hσ p.2 q.2).ite (p.1 = q.1)).add ((hN p.1 q.1).ite (p.2 = q.2))).add ((hN p.1 q.1).mul (hσ p.2 q.2))

/-- The family together with its derivatives in the directions `e`. -/
noncomputable def jet (e : Cd E → E × E) (Y : ι → E × E → ℝ) : ι ⊕ ι × Cd E → E × E → ℝ
  | .inl i => Y i
  | .inr p => dir (e p.2) (Y p.1)

/-- The chain rule for one step, with the directions `e` and the coefficients `σ`. -/
def Ch (s : E → E) (Q : E → F →L[ℝ] E) (h : ℝ) (e : Cd E → E × E) (σ : Cd E → Cd E → ℝ → E × E → F → ℝ) : Prop :=
  ∀ f : E × E → ℝ, Differentiable ℝ f → ∀ ζ z κ, fderiv ℝ (fun z => f (stQ s Q h z ζ)) z (bs κ) =
    dir (e κ) f (stQ s Q h z ζ) + ∑ κ', σ κ κ' h z ζ * dir (e κ') f (stQ s Q h z ζ)

theorem ch_co (D : Data U s Q R S α ζ₀) (h : ℝ) : Ch s Q h bs (Sk s Q) := fun _ hf ζ z κ => chain_co D hf h ζ z κ

theorem ch_nb (D : Data U s Q R S α ζ₀) (h : ℝ) : Ch s Q h (nb h) (Sn s Q) := fun _ hf ζ z κ => chain_nb D hf h ζ z κ

variable [MeasurableSpace F] [BorelSpace F] {V : E × E → ℝ} {κ K c θ₀ h₀ : ℝ}

/-- **The expectation of a family after one step**, with small coefficients. -/
noncomputable def Tn (s : E → E) (Q : E → F →L[ℝ] E) (N : ι → ι → ℝ → E × E → F → ℝ) (h : ℝ) (Y : ι → E × E → ℝ) (i : ι) (z : E × E) : ℝ :=
  ∫ ζ, Ig s Q N h Y i z ζ ∂stdGaussian F

omit [Fintype ι] in
theorem jet_sc (H : Energy s Q V κ K c θ₀ h₀) (e : Cd E → E × E) (hY : ∀ i, SC V (Y i)) (p : ι ⊕ ι × Cd E) : SC V (jet e Y p) := by
  rcases p with i | p
  · exact hY i
  · refine ⟨contDiff_dir _ (hY p.1).1, fun k => (((hY p.1).2 (k + 1)).const_mul ‖e p.2‖).mono fun z => ?_⟩
    have a := dn_nonneg k (dir (e p.2) (Y p.1)) z
    have b := dn_nonneg (k + 1) (Y p.1) z
    change |dn k (dir (e p.2) (Y p.1)) z| ≤ _
    rw [abs_of_nonneg a, abs_of_nonneg (by positivity)]
    exact dn_dir _ (hY p.1).1 k z

theorem Ig_lg (D : Data U s Q R S α ζ₀) (H : Energy s Q V κ K c θ₀ h₀) (hN : ∀ i j, Sm (N i j)) (hY : ∀ i, SC V (Y i)) {h : ℝ} (h0 : 0 ≤ h)
    (h1 : h ≤ 1) (i : ι) : Lg (Ig s Q N h Y i) :=
  (lg_comp D H (hY i).1.continuous (hY i).slow' h0 h1).add
    (Lg.sum _ fun j _ => ((hN i j).lg h0 h1).mul (lg_comp D H (hY j).1.continuous (hY j).slow' h0 h1))

/-- The derivative of the integrand in the direction of a coordinate is the integrand of the family of derivatives. -/
theorem Ig_jet [DecidableEq ι] (D : Data U s Q R S α ζ₀) (ch : Ch s Q h e σ) (hN : ∀ i j, Sm (N i j)) (hY : ∀ i, ContDiff ℝ ∞ (Y i)) (i : ι)
    (κ : Cd E) (z : E × E) (ζ : F) : fderiv ℝ (fun z => Ig s Q N h Y i z ζ) z (bs κ) = Ig s Q (dN σ N) h (jet e Y) (.inr (i, κ)) z ζ := by
  have dY : ∀ i, Differentiable ℝ (Y i) := fun i => (hY i).differentiable (by simp)
  rw [(Ig_deriv D hN dY h i z ζ).2]
  simp only [ch _ (dY _) ζ z κ]
  obtain ⟨y, hy⟩ : ∃ y, y = stQ s Q h z ζ := ⟨_, rfl⟩
  have split : ∀ g : ι ⊕ ι × Cd E → ℝ, ∑ p, g p = ∑ j, g (.inl j) + ∑ j, ∑ κ', g (.inr (j, κ')) := fun g => by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  unfold Ig
  rw [split]
  simp only [dN, jet, ← hy]
  have e1 : ∑ j, ∑ κ', (if i = j then σ κ κ' h z ζ else 0) * dir (e κ') (Y j) y = ∑ κ', σ κ κ' h z ζ * dir (e κ') (Y i) y := by
    rw [Finset.sum_comm]
    refine sum_congr rfl fun κ' _ => ?_
    simp [ite_mul]
  have e2 : ∀ j, ∑ κ', (if κ = κ' then N i j h z ζ else 0) * dir (e κ') (Y j) y = N i j h z ζ * dir (e κ) (Y j) y := fun j => by
    simp [ite_mul]
  have e3 : ∀ j, ∑ κ', N i j h z ζ * σ κ κ' h z ζ * dir (e κ') (Y j) y = N i j h z ζ * ∑ κ', σ κ κ' h z ζ * dir (e κ') (Y j) y := fun j => by
    rw [mul_sum]; exact sum_congr rfl fun κ' _ => by ring
  simp only [add_mul, sum_add_distrib, e1, e2, e3, mul_add]
  ring

/-- **The derivative passes under the expectation.** -/
theorem Tn_deriv [DecidableEq ι] (D : Data U s Q R S α ζ₀) (H : Energy s Q V κ K c θ₀ h₀) (hN : ∀ i j, Sm (N i j)) (hY : ∀ i, SC V (Y i)) {h : ℝ}
    (h0 : 0 ≤ h) (h1 : h ≤ 1) (i : ι) : Differentiable ℝ (Tn s Q N h Y i) ∧
      ∀ z e, fderiv ℝ (Tn s Q N h Y i) z e = ∫ ζ, fderiv ℝ (fun z => Ig s Q N h Y i z ζ) z e ∂stdGaussian F := by
  have dY : ∀ i, Differentiable ℝ (Y i) := fun i => (hY i).1.differentiable (by simp)
  refine diff (Ig_lg D H hN hY h0 h1 i) (fun ζ z => (Ig_deriv D hN dY h i z ζ).1) fun e => ?_
  have k : (fun z ζ => fderiv ℝ (fun z => Ig s Q N h Y i z ζ) z e) = fun z ζ => ∑ κ, co κ e * Ig s Q (dN (Sk s Q) N) h (jet bs Y) (.inr (i, κ)) z ζ := by
    funext z ζ
    rw [clm_eq]
    exact sum_congr rfl fun κ _ => by rw [Ig_jet D (ch_co D h) hN (fun i => (hY i).1)]
  rw [k]
  exact Lg.sum _ fun κ _ => (Lg.const _).mul (Ig_lg D H (dN_sm (Sk_sm D) hN) (jet_sc H bs hY) h0 h1 _)

/-- **The family of derivatives follows the same rule.** -/
theorem jet_Tn [DecidableEq ι] (D : Data U s Q R S α ζ₀) (H : Energy s Q V κ K c θ₀ h₀) (ch : Ch s Q h e σ) (hN : ∀ i j, Sm (N i j))
    (hY : ∀ i, SC V (Y i)) (h0 : 0 ≤ h) (h1 : h ≤ 1) : jet bs (Tn s Q N h Y) = Tn s Q (dN σ N) h (jet e Y) := by
  funext p z
  rcases p with i | ⟨i, κ'⟩
  · change ∫ ζ, _ ∂_ = ∫ ζ, _ ∂_
    refine integral_congr_ae (.of_forall fun ζ => ?_)
    simp [Ig, Fintype.sum_sum_type, dN, jet]
  · change fderiv ℝ (Tn s Q N h Y i) z (bs κ') = _
    rw [(Tn_deriv D H hN hY h0 h1 i).2]
    exact integral_congr_ae (.of_forall fun ζ => Ig_jet D ch hN (fun i => (hY i).1) i κ' z ζ)

/-! ### Smoothness and slow growth -/

/-- A function of class `C^1` whose derivatives in the coordinates are of class `C^k`. -/
theorem contDiff_succ {k : ℕ} {g : E × E → ℝ} (d : Differentiable ℝ g) (h : ∀ κ, ContDiff ℝ k (dir (bs κ) g)) : ContDiff ℝ (k + 1 : ℕ) g := by
  push_cast
  refine contDiff_succ_iff_fderiv_apply.mpr ⟨d, by simp, fun e => ?_⟩
  have : (fun z => fderiv ℝ g z e) = fun z => ∑ κ, co κ e * dir (bs κ) g z := funext fun z => clm_eq _ _
  rw [this]
  exact ContDiff.sum fun κ _ => contDiff_const.mul (h κ)

/-- **The derivatives up to the order `k + 1`** through the derivatives in the coordinates. -/
theorem dn_succ {g : E × E → ℝ} (hg : ContDiff ℝ ∞ g) (k : ℕ) (z : E × E) :
    dn (k + 1) g z ≤ |g z| + ∑ κ, dn k (dir (bs κ) g) z :=
  dn_basis (fun κ => ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by rw [one_mul]; exact co_le κ w) sum_bs hg k z

theorem bs_norm (κ : Cd E) : ‖(bs κ : E × E)‖ ≤ 1 := by
  rcases κ with a | a <;> simp [bs, Prod.norm_def, (stdOrthonormalBasis ℝ E).norm_eq_one]

/-- The derivatives in the coordinates through the derivatives. -/
theorem dir_le {g : E × E → ℝ} (hg : ContDiff ℝ ∞ g) (k : ℕ) (κ : Cd E) (z : E × E) : dn k (dir (bs κ) g) z ≤ dn (k + 1) g z :=
  (dn_dir _ hg k z).trans (mul_le_of_le_one_left (dn_nonneg _ _ _) (bs_norm κ))

/-- The expectations are smooth. -/
theorem Tn_smooth (D : Data U s Q R S α ζ₀) (H : Energy s Q V κ K c θ₀ h₀) {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (k : ℕ) :
    ∀ {ι : Type} [Fintype ι] {N : ι → ι → ℝ → E × E → F → ℝ} {Y : ι → E × E → ℝ}, (∀ i j, Sm (N i j)) → (∀ i, SC V (Y i)) → ∀ i,
      ContDiff ℝ k (Tn s Q N h Y i) := by
  classical
  induction k with
  | zero => exact fun hN hY i => contDiff_zero.mpr (Tn_deriv D H hN hY h0 h1 i).1.continuous
  | succ k ih =>
    intro ι _ N Y hN hY i
    refine contDiff_succ (Tn_deriv D H hN hY h0 h1 i).1 fun κ' => ?_
    have := ih (dN_sm (Sk_sm D) hN) (jet_sc H bs hY) (.inr (i, κ'))
    rwa [← jet_Tn D H (ch_co D h) hN hY h0 h1] at this

/-- **The class of smooth slow functions is preserved.** -/
theorem Tn_sc (D : Data U s Q R S α ζ₀) (H : Energy s Q V κ K c θ₀ h₀) {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (hN : ∀ i j, Sm (N i j))
    (hY : ∀ i, SC V (Y i)) (i : ι) : SC V (Tn s Q N h Y i) := by
  classical
  have sm : ∀ {ι : Type} [Fintype ι] {N : ι → ι → ℝ → E × E → F → ℝ} {Y : ι → E × E → ℝ}, (∀ i j, Sm (N i j)) → (∀ i, SC V (Y i)) → ∀ i,
      ContDiff ℝ ∞ (Tn s Q N h Y i) := fun hN hY i => contDiff_infty.mpr fun k => Tn_smooth D H h0 h1 k hN hY i
  have sl : ∀ {ι : Type} [Fintype ι] {N : ι → ι → ℝ → E × E → F → ℝ} {Y : ι → E × E → ℝ}, (∀ i j, Sm (N i j)) → (∀ i, SC V (Y i)) → ∀ i,
      Slow V (Tn s Q N h Y i) := fun hN hY i => slow_of H fun ε hε => (Ig_lg D H hN hY h0 h1 i).bound hε
  refine ⟨sm hN hY i, fun k => ?_⟩
  have key : ∀ k : ℕ, ∀ {ι : Type} [Fintype ι] {N : ι → ι → ℝ → E × E → F → ℝ} {Y : ι → E × E → ℝ}, (∀ i j, Sm (N i j)) → (∀ i, SC V (Y i)) →
      ∀ i, Slow V (dn k (Tn s Q N h Y i)) := by
    intro k
    induction k with
    | zero => exact fun hN hY i => (sl hN hY i).mono fun z => by simp [dn]
    | succ k ih =>
      intro ι _ N Y hN hY i
      have a : Slow V fun z => |Tn s Q N h Y i z| + ∑ κ', dn k (dir (bs κ') (Tn s Q N h Y i)) z :=
        ((sl hN hY i).mono fun z => by rw [abs_abs]).add (Slow.sum _ H.nonneg fun κ' _ => by
          have := ih (dN_sm (Sk_sm D) hN) (jet_sc H bs hY) (.inr (i, κ'))
          rwa [← jet_Tn D H (ch_co D h) hN hY h0 h1] at this)
      refine a.mono fun z => ?_
      rw [abs_of_nonneg (dn_nonneg _ _ _)]
      exact (dn_succ (sm hN hY i) k z).trans (le_abs_self _)
  exact key k hN hY i

end RTS.FricJet
