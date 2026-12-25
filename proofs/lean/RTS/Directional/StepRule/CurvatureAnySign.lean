import RTS.Directional.StepRule.StepRulePowerIteration

/-!
# A curvature estimate for Hessians of any sign (paper: `lem:power`, `alg:directional`)

`lem:power` needs a positive semidefinite `H`. With negative eigenvalues the Rayleigh quotient at `Hᵏ u` can take any value in `[-1, 1]` although the largest
eigenvalue is one (`quotient_fails`), and the bound `h ≤ 0.4 r^(-1/2)` is then useless or undefined. The ratio `ρ = ‖Hᵏ⁺¹ u‖ / ‖Hᵏ u‖` comes from the same
products. It is never below the Rayleigh quotient, never above the largest absolute eigenvalue `Λ`, and `ρ ≥ α^(1/(2k+2)) Λ` for every symmetric `H`.
-/

open MeasureTheory ProbabilityTheory Finset Real
open RTS.PowerIter RTS.CutSharp RTS.NoiseLimit RTS.HalvesRule RTS.RevAPower
open scoped RealInnerProductSpace

namespace RTS.RevANorm

section symmetric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem pow_eig (H : E →ₗ[ℝ] E) {μ : ℝ} {e : E} (hHe : H e = μ • e) (j : ℕ) : (H ^ j) e = μ ^ j • e := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, hHe, smul_smul, pow_succ]

omit [FiniteDimensional ℝ E] in
theorem iter_inner (H : E →ₗ[ℝ] E) (hH : H.IsSymmetric) {μ : ℝ} {e : E} (hHe : H e = μ • e) (u : E) (j : ℕ) :
    ⟪(H ^ j) u, e⟫ = ⟪u, e⟫ * μ ^ j := by
  rw [(hH.pow j) u e, pow_eig H hHe, inner_smul_right]; ring

omit [FiniteDimensional ℝ E] in
/-- The iterates of a start with a component along `e` do not vanish. -/
theorem iter_ne (H : E →ₗ[ℝ] E) (hH : H.IsSymmetric) {μ : ℝ} {e : E} (hHe : H e = μ • e) (μ0 : μ ≠ 0) {u : E} (α0 : ⟪u, e⟫ ≠ 0) (j : ℕ) :
    (H ^ j) u ≠ 0 := fun k => by
  have q := iter_inner H hH hHe u j
  rw [k, inner_zero_left] at q
  exact mul_ne_zero α0 (pow_ne_zero j μ0) q.symm

/-- **Power iteration for every symmetric operator.** `Λ` is the largest absolute eigenvalue, `e` a unit eigenvector for it, `u` a unit start with
`Hᵏ u ≠ 0`, and `ρ = ‖Hᵏ⁺¹ u‖ / ‖Hᵏ u‖`. -/
theorem norm_ratio (H : E →ₗ[ℝ] E) (hH : H.IsSymmetric) {Λ : ℝ} (hΛ : ∀ μ x, x ≠ 0 → H x = μ • x → |μ| ≤ Λ) {μ : ℝ} {e u : E} (he : ‖e‖ = 1)
    (hHe : H e = μ • e) (hμ : |μ| = Λ) (hu : ‖u‖ = 1) (k : ℕ) (hk : (H ^ k) u ≠ 0) {ρ : ℝ} (hρ : ρ = ‖(H ^ (k + 1)) u‖ / ‖(H ^ k) u‖) :
    0 ≤ ρ ∧ ρ ≤ Λ ∧ ⟪u, e⟫ ^ 2 * Λ ^ (2 * k + 2) ≤ ρ ^ (2 * k + 2) := by
  obtain ⟨n, hn⟩ : ∃ n, Module.finrank ℝ E = n := ⟨_, rfl⟩
  let b := hH.eigenvectorBasis hn
  let l := hH.eigenvalues hn
  have hb : ∀ i, H (b i) = l i • b i := fun i => hH.apply_eigenvectorBasis hn i
  have bn : ∀ i, ‖b i‖ = 1 := fun i => b.orthonormal.1 i
  have b0 : ∀ i, b i ≠ 0 := fun i h => by have := bn i; rw [h, norm_zero] at this; norm_num at this
  have co : ∀ (k : ℕ) (x : E) i, ⟪b i, (H ^ k) x⟫ = l i ^ k * ⟪b i, x⟫ := fun k x i => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ← hH, hb, real_inner_smul_left, ih, pow_succ]; ring
  let a : Fin n → ℝ := fun i => ⟪b i, u⟫ ^ 2
  have a0 : ∀ i, 0 ≤ a i := fun i => sq_nonneg _
  have nrm : ∀ x : E, ‖x‖ ^ 2 = ∑ i, ⟪b i, x⟫ ^ 2 := fun x => (b.sum_sq_inner_right x).symm
  have a1 : ∑ i, a i = 1 := by
    have := nrm u
    rw [hu] at this
    simp only [a]; linarith
  have m : ∀ j, mom a (fun i => l i ^ 2) j = ‖(H ^ j) u‖ ^ 2 := fun j => by
    rw [nrm, mom]
    exact sum_congr rfl fun i _ => by rw [co]; simp only [a]; ring
  have l2 : ∀ i, 0 ≤ l i ^ 2 := fun i => sq_nonneg _
  have Λ0 : 0 ≤ Λ := hμ ▸ abs_nonneg μ
  have lΛ : ∀ i, l i ^ 2 ≤ Λ ^ 2 := fun i => by
    rw [← sq_abs (l i)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hΛ _ _ (b0 i) (hb i)) 2
  have hpos : 0 < mom a (fun i => l i ^ 2) k := by rw [m]; positivity
  obtain ⟨p1, -⟩ := power a0 a1 l2 k hpos lΛ
  have p2 := power_sum a0 a1 l2 k hpos
  have e2 : mom a (fun i => l i ^ 2) (k + 1) / mom a (fun i => l i ^ 2) k = ρ ^ 2 := by rw [m, m, hρ, div_pow]
  rw [e2] at p1 p2
  have ρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  refine ⟨ρ0, le_of_pow_le_pow_left₀ two_ne_zero Λ0 p1, ?_⟩
  have c1 : (⟪u, e⟫ * μ ^ (k + 1)) ^ 2 ≤ ‖(H ^ (k + 1)) u‖ ^ 2 := by
    rw [← iter_inner H hH hHe, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm _ _).trans (by rw [he, mul_one])) 2
  calc ⟪u, e⟫ ^ 2 * Λ ^ (2 * k + 2) = (⟪u, e⟫ * μ ^ (k + 1)) ^ 2 := by
        rw [← hμ, show 2 * k + 2 = 2 * (k + 1) by ring, pow_mul, sq_abs, mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 (k + 1)]
    _ ≤ _ := c1
    _ = mom a (fun i => l i ^ 2) (k + 1) := (m _).symm
    _ ≤ (ρ ^ 2) ^ (k + 1) := p2
    _ = _ := by rw [← pow_mul]; ring_nf

omit [FiniteDimensional ℝ E] in
/-- The Rayleigh quotient is at most the ratio of the norms. -/
theorem quotient_le (H : E →ₗ[ℝ] E) (x : E) : ⟪x, H x⟫ / ‖x‖ ^ 2 ≤ ‖H x‖ / ‖x‖ := by
  by_cases x0 : x = 0
  · simp [x0]
  have p : 0 < ‖x‖ := norm_pos_iff.mpr x0
  rw [div_le_div_iff₀ (by positivity) p]
  nlinarith [real_inner_le_norm x (H x)]

/-- **`lem:power` for every symmetric `H` that is not zero**, with `α = (u · e)² > 0`. -/
theorem ratio (H : E →ₗ[ℝ] E) (hH : H.IsSymmetric) {Λ : ℝ} (hΛ : ∀ μ x, x ≠ 0 → H x = μ • x → |μ| ≤ Λ) {μ : ℝ} {e u : E} (he : ‖e‖ = 1)
    (hHe : H e = μ • e) (hμ : |μ| = Λ) (μ0 : μ ≠ 0) (hu : ‖u‖ = 1) (α0 : ⟪u, e⟫ ≠ 0) (k : ℕ) :
    (⟪u, e⟫ ^ 2) ^ (1 / (2 * k + 2) : ℝ) * Λ ≤ ‖(H ^ (k + 1)) u‖ / ‖(H ^ k) u‖ ∧ ‖(H ^ (k + 1)) u‖ / ‖(H ^ k) u‖ ≤ Λ ∧
      ⟪(H ^ k) u, H ((H ^ k) u)⟫ / ‖(H ^ k) u‖ ^ 2 ≤ ‖(H ^ (k + 1)) u‖ / ‖(H ^ k) u‖ := by
  obtain ⟨h1, h2, h3⟩ := norm_ratio H hH hΛ he hHe hμ hu k (iter_ne H hH hHe μ0 α0 k) rfl
  refine ⟨le_of_pow_le_pow_left₀ (n := 2 * k + 2) (by omega) h1 (le_trans (le_of_eq ?_) h3), h2, ?_⟩
  · rw [mul_pow, ← rpow_natCast ((⟪u, e⟫ ^ 2) ^ (1 / (2 * k + 2) : ℝ)), ← rpow_mul (sq_nonneg _)]
    congr 1
    rw [show (1 / (2 * k + 2) : ℝ) * ((2 * k + 2 : ℕ) : ℝ) = 1 by push_cast; field_simp, rpow_one]
  · rw [pow_succ' H k, Module.End.mul_apply]
    exact quotient_le H _

/-- The largest absolute eigenvalue bounds the operator. -/
theorem norm_le (H : E →ₗ[ℝ] E) (hH : H.IsSymmetric) {Λ : ℝ} (hΛ : ∀ μ x, x ≠ 0 → H x = μ • x → |μ| ≤ Λ) {μ : ℝ} {e : E} (he : ‖e‖ = 1)
    (hHe : H e = μ • e) (hμ : |μ| = Λ) (x : E) : ‖H x‖ ≤ Λ * ‖x‖ := by
  by_cases x0 : x = 0
  · simp [x0]
  have p : 0 < ‖x‖ := norm_pos_iff.mpr x0
  have nu : ‖‖x‖⁻¹ • x‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) x0
  have u0 : ‖x‖⁻¹ • x ≠ 0 := fun k => by rw [k, norm_zero] at nu; exact zero_ne_one nu
  obtain ⟨-, h, -⟩ := norm_ratio H hH hΛ he hHe hμ nu 0 (by simpa using u0) rfl
  simp only [zero_add, pow_one, pow_zero, Module.End.one_apply, nu, div_one, map_smul, norm_smul, norm_inv, norm_norm] at h
  rwa [inv_mul_le_iff₀ p, mul_comm] at h

/-- With `h² ρ ≤ 0.16` after ten steps, `h² Λ ≤ 1.3` as soon as `α ≥ 10⁻²⁰`. -/
theorem far {α Λ ρ h : ℝ} (hα : (10 : ℝ)⁻¹ ^ 20 ≤ α) (ρ0 : 0 ≤ ρ) (hh : h ^ 2 * ρ ≤ 0.16) (hp : α * Λ ^ 22 ≤ ρ ^ 22) : h ^ 2 * Λ ≤ 1.3 := by
  by_contra hc
  rw [not_le] at hc
  have h1 : (1.3 : ℝ) ^ 22 ≤ (h ^ 2 * Λ) ^ 22 := pow_le_pow_left₀ (by norm_num) hc.le 22
  have h2 : (h ^ 2 * ρ) ^ 22 ≤ 0.16 ^ 22 := pow_le_pow_left₀ (by positivity) hh 22
  have h3 : α * (h ^ 2 * Λ) ^ 22 ≤ (h ^ 2 * ρ) ^ 22 := by
    calc _ = (h ^ 2) ^ 22 * (α * Λ ^ 22) := by ring
      _ ≤ (h ^ 2) ^ 22 * ρ ^ 22 := mul_le_mul_of_nonneg_left hp (by positivity)
      _ = _ := by ring
  have h4 : (10 : ℝ)⁻¹ ^ 20 * 1.3 ^ 22 ≤ α * (h ^ 2 * Λ) ^ 22 :=
    mul_le_mul hα h1 (by norm_num) ((by positivity : (0 : ℝ) ≤ 10⁻¹ ^ 20).trans hα)
  have h5 := (h4.trans h3).trans h2
  norm_num at h5

/-- **The cap on the step for a Hessian of any sign.** `ρ` is the ratio of the norms after ten steps. It is positive, so the cap `0.4 ρ^(-1/2)` is defined, and
every step below it satisfies `h² ‖H x‖ ≤ 1.3 ‖x‖`. -/
theorem cap (H : E →ₗ[ℝ] E) (hH : H.IsSymmetric) {Λ : ℝ} (hΛ : ∀ μ x, x ≠ 0 → H x = μ • x → |μ| ≤ Λ) {μ : ℝ} {e u : E} (he : ‖e‖ = 1)
    (hHe : H e = μ • e) (hμ : |μ| = Λ) (μ0 : μ ≠ 0) (hu : ‖u‖ = 1) (hα : (10 : ℝ)⁻¹ ^ 20 ≤ ⟪u, e⟫ ^ 2) {ρ : ℝ}
    (hρ : ρ = ‖(H ^ 11) u‖ / ‖(H ^ 10) u‖) : 0 < ρ ∧ ∀ h, h ^ 2 * ρ ≤ 0.16 → ∀ x, h ^ 2 * ‖H x‖ ≤ 1.3 * ‖x‖ := by
  have α0 : 0 < ⟪u, e⟫ ^ 2 := lt_of_lt_of_le (by positivity) hα
  have Λ0 : 0 < Λ := hμ ▸ abs_pos.mpr μ0
  have hk := iter_ne H hH hHe μ0 (u := u) (fun z => by rw [z] at α0; norm_num at α0) 10
  obtain ⟨ρ0, -, p⟩ := norm_ratio H hH hΛ he hHe hμ hu 10 hk hρ
  norm_num at p
  refine ⟨lt_of_le_of_ne ρ0 fun z => ?_, fun h hh x => ?_⟩
  · rw [← z] at p
    have : 0 < ⟪u, e⟫ ^ 2 * Λ ^ 22 := by positivity
    norm_num at p
    linarith
  · have a := far hα ρ0 hh p
    calc _ ≤ h ^ 2 * (Λ * ‖x‖) := mul_le_mul_of_nonneg_left (norm_le H hH hΛ he hHe hμ x) (sq_nonneg h)
      _ = h ^ 2 * Λ * ‖x‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right a (norm_nonneg x)

end symmetric

/-! ### The Rayleigh quotient with a negative eigenvalue -/

/-- The operator with the eigenvalue `1` on the real line and `-1` on the imaginary line. -/
noncomputable def cj : ℂ →ₗ[ℝ] ℂ := Complex.conjAe.toLinearMap

theorem cj_re (z : ℂ) : (cj z).re = z.re := by simp [cj]

theorem cj_im (z : ℂ) : (cj z).im = -z.im := by simp [cj]

theorem cj_form (z : ℂ) : ⟪z, cj z⟫ = z.re ^ 2 - z.im ^ 2 := by
  rw [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im, cj_re, cj_im]; ring

/-- **The Rayleigh quotient does not see the largest eigenvalue.** `cj` has the largest eigenvalue one. For every `ε` between `-1` and `1` there is a unit start for
which the Rayleigh quotient is `ε` after every number of steps, while the ratio of the norms is one. -/
theorem quotient_fails {ε : ℝ} (h1 : -1 ≤ ε) (h2 : ε ≤ 1) : cj 1 = 1 ∧ ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ k : ℕ,
    ⟪(cj ^ k) u, cj ((cj ^ k) u)⟫ / ‖(cj ^ k) u‖ ^ 2 = ε ∧ ‖(cj ^ (k + 1)) u‖ / ‖(cj ^ k) u‖ = 1 := by
  refine ⟨by simp [cj], ⟨√((1 + ε) / 2), √((1 - ε) / 2)⟩, ?_⟩
  obtain ⟨u, hu⟩ : ∃ u : ℂ, u = ⟨√((1 + ε) / 2), √((1 - ε) / 2)⟩ := ⟨_, rfl⟩
  rw [← hu]
  have s1 : u.re ^ 2 = (1 + ε) / 2 := by rw [hu]; exact sq_sqrt (by linarith)
  have s2 : u.im ^ 2 = (1 - ε) / 2 := by rw [hu]; exact sq_sqrt (by linarith)
  have c : ∀ k : ℕ, ((cj ^ k) u).re ^ 2 = (1 + ε) / 2 ∧ ((cj ^ k) u).im ^ 2 = (1 - ε) / 2 := fun k => by
    induction k with
    | zero => exact ⟨by simpa using s1, by simpa using s2⟩
    | succ k ih => rw [pow_succ' cj k, Module.End.mul_apply, cj_re, cj_im, neg_sq]; exact ih
  have n2 : ∀ k : ℕ, ‖(cj ^ k) u‖ ^ 2 = 1 := fun k => by
    rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq, (c k).1, (c k).2]; ring
  have n1 : ∀ k : ℕ, ‖(cj ^ k) u‖ = 1 := fun k => by
    have := n2 k
    nlinarith [norm_nonneg ((cj ^ k) u)]
  refine ⟨by simpa using n1 0, fun k => ⟨?_, by rw [n1, n1, div_one]⟩⟩
  rw [cj_form, n2, (c k).1, (c k).2]; ring

/-! ### The step rule with this estimate -/

section rule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] {w : ι → ℝ} {ξ : ι → E} {H : E →L[ℝ] E} {m : E} {h γ : ℝ}

/-- **The step rule on a Gaussian target with `ρ = ‖H¹¹ u‖ / ‖H¹⁰ u‖` in place of the Rayleigh quotient.** The start needs a squared component of `10⁻²⁰`. -/
theorem norm_rule (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∑ x, w x • ξ x = 0) (hN : 2 ≤ Fintype.card J)
    (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (h0 : 0 < h) (hγ : 0 < γ)
    {Λ ρ : ℝ} (hΛ : ∀ μ x, x ≠ 0 → H x = μ • x → μ ≤ Λ) {e u : E} (he : ‖e‖ = 1) (hHe : H e = Λ • e) (hu : ‖u‖ = 1)
    (hα : (10 : ℝ)⁻¹ ^ 20 ≤ ⟪u, e⟫ ^ 2) (hρ : ρ = ‖((H : E →ₗ[ℝ] E) ^ 11) u‖ / ‖((H : E →ₗ[ℝ] E) ^ 10) u‖)
    (hs : h ^ 2 * ρ ≤ 0.16) (hR : Rule J w ξ γ h) :
    ∃ I : E →L[ℝ] E, (∀ x, H (I x) = x) ∧ ∃ S : E → ℝ, (∀ y, 0.556 * ⟪y, I y⟫ ≤ S y ∧ S y ≤ 1.405 * ⟪y, I y⟫) ∧
      ∀ X : Measure (E × E), Fin2 m X → ∃ C r, 0 ≤ C ∧ 0 < r ∧ r < 1 ∧ ∀ k y,
        |∫ x, ⟪y, x.1 - m⟫ ^ 2 ∂run J w ξ H m h γ X k - S y| ≤ C * r ^ k * ⟪y, I y⟫ := by
  have ev : ∀ (μ : ℝ) (x : E), x ≠ 0 → H x = μ • x → 0 < μ := fun μ x x0 k => by
    have := posH x x0
    rw [k, real_inner_smul_left, real_inner_self_eq_norm_sq] at this
    exact (pos_iff_pos_of_mul_pos this).mpr (pow_pos (norm_pos_iff.mpr x0) 2)
  have e0 : e ≠ 0 := fun k => by rw [k, norm_zero] at he; exact zero_ne_one he
  have Λ0 := ev Λ e e0 hHe
  obtain ⟨-, c⟩ := cap (H : E →ₗ[ℝ] E) (fun x y => sH x y) (Λ := Λ) (fun μ x x0 k => by rw [abs_of_pos (ev μ x x0 k)]; exact hΛ μ x x0 k)
    he hHe (abs_of_pos Λ0) Λ0.ne' hu hα hρ
  refine rule_far w0 w1 hξ hN sH posH h0 hγ (fun x => ?_) hR
  have a := c h hs x
  have b := real_inner_le_norm (H x) x
  calc _ ≤ h ^ 2 * (‖H x‖ * ‖x‖) := mul_le_mul_of_nonneg_left b (sq_nonneg h)
    _ = h ^ 2 * ‖H x‖ * ‖x‖ := by ring
    _ ≤ 1.3 * ‖x‖ * ‖x‖ := mul_le_mul_of_nonneg_right a (norm_nonneg x)
    _ = _ := by ring

end rule

end RTS.RevANorm
