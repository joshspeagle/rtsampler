import RTS.Paper.Thermostat.NormalPosterior
import RTS.Directional.NoiseLimit.ScalarFriction

/-!
# The limits of SGHMC with a scalar friction (`prop:one-friction`, Proposition 1)

This file holds the matrices that `OneFriction.lean` names as the limits of SGHMC on a normal posterior `N(m, H⁻¹)`, and proves their
properties. It contains no random numbers.

**Where to look.** `heatRatio` is the matrix `M`, which compares the noise of a step with the friction, and `SghmcLimit` lists what is
known about the two limits `S` (midpoints) and `W` (velocities). `exists_limit` proves that they exist. `SghmcLimit.regression` is the
case of a noise that is proportional to the precision `H`.

**The idea.** One step removes `2Γh |e|²` from the comparison form of the step rule, where `e` is the direction of the kick, and the noise
adds `2Γh e · M e`. If `M` were the identity, the limit would be the comparison form itself, with the variances of the posterior. In
general the limit is the sum of the noise of all steps. In coordinates given by eigenvectors of `H` every entry of `S` is therefore the
same entry of `M` times a number that depends on the two eigenvalues alone (`positionFactor`).
-/

open MeasureTheory ProbabilityTheory Finset Real Filter Topology
open scoped RealInnerProductSpace

namespace RTS.Paper.Thermostat

open ScalarFriction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Definitions -/

/-- The matrix `M = I + (h/2Γ) (Σ - σ² I)`, the covariance matrix of all noise of one step divided by the part `2Γh` that the friction
removes. -/
noncomputable def heatRatio (h Γ σsq : ℝ) (noiseCov : E →L[ℝ] E) : E →L[ℝ] E := 1 + (h / (2 * Γ)) • (noiseCov - σsq • 1)

/-- The matrix `R = I - (2Γh I + h² H) / 4`. Without noise in the gradients the covariance matrix of the velocities is `R⁻¹`. -/
noncomputable def velocityPrecision (h Γ : ℝ) (H : E →L[ℝ] E) : E →L[ℝ] E := 1 - (1 / 4 : ℝ) • ((2 * Γ * h) • 1 + h ^ 2 • H)

/-- The common denominator of the two factors below, for the eigenvalues `l` and `m` of `H`. -/
noncomputable def mixing (h Γ l m : ℝ) : ℝ := (1 - Γ * h) * (l - m) ^ 2 + Γ ^ 2 * ((2 - Γ * h) * (l + m) - h ^ 2 * l * m)

/-- The factor between an entry of `M` and the same entry of the covariance matrix of the midpoints. It is `1 / l` for `l = m`. -/
noncomputable def positionFactor (h Γ l m : ℝ) : ℝ := Γ ^ 2 * (8 - 4 * Γ * h - h ^ 2 * (l + m)) / (2 * mixing h Γ l m)

/-- The factor between an entry of `M` and the same entry of the covariance matrix of the velocities. It is `1 / (1 - (2Γh + h² l) / 4)`
for `l = m`. -/
noncomputable def velocityFactor (h Γ l m : ℝ) : ℝ := 2 * Γ ^ 2 * (l + m) / mixing h Γ l m

/-- **The limits of SGHMC on the posterior `N(m, H⁻¹)`.** `S` is the covariance matrix of the midpoints, `W` that of the velocities, `Σ =
noiseCov` the covariance matrix of the errors and `σ² = σsq` the noise level that the algorithm assumes. -/
structure SghmcLimit [FiniteDimensional ℝ E] (h Γ σsq : ℝ) (H Hinv noiseCov S W : E →L[ℝ] E) : Prop where
  /-- The exact limits, entry by entry between eigenvectors of `H`. -/
  entries : ∀ u w l m, H u = l • u → H w = m • w → ⟪u, S w⟫ = positionFactor h Γ l m * ⟪u, heatRatio h Γ σsq noiseCov w⟫ ∧
    ⟪u, W w⟫ = velocityFactor h Γ l m * ⟪u, heatRatio h Γ σsq noiseCov w⟫
  /-- The average variance in units of the posterior depends on the average noise alone: `tr(H S) = D + (h/2Γ) (tr Σ - D σ²)`. -/
  trace : LinearMap.trace ℝ E (H * S : E →L[ℝ] E) =
    Module.finrank ℝ E + h / (2 * Γ) * (LinearMap.trace ℝ E noiseCov - Module.finrank ℝ E * σsq)
  /-- The same holds for the velocities: `tr(R W) = D + (h/2Γ) (tr Σ - D σ²)`. -/
  velocity_trace : LinearMap.trace ℝ E (velocityPrecision h Γ H * W : E →L[ℝ] E) =
    Module.finrank ℝ E + h / (2 * Γ) * (LinearMap.trace ℝ E noiseCov - Module.finrank ℝ E * σsq)
  /-- If `H` and `Σ` commute, then `S = H⁻¹ M` and `R W = M`. -/
  commute : H * noiseCov = noiseCov * H → S = Hinv * heatRatio h Γ σsq noiseCov ∧ velocityPrecision h Γ H * W = heatRatio h Γ σsq noiseCov
  /-- If every direction has at least the noise `lo`, then `S ≽ (1 + (h/2Γ) (lo - σ²)) H⁻¹`, and `W` is at least the same multiple of
  `R⁻¹`. -/
  lower : ∀ lo : ℝ, lo • 1 ≤ noiseCov → (1 + h / (2 * Γ) * (lo - σsq)) • Hinv ≤ S ∧
    ∀ V, velocityPrecision h Γ H * V = 1 → (1 + h / (2 * Γ) * (lo - σsq)) • V ≤ W
  /-- If every direction has at most the noise `up`, then `S ≼ (1 + (h/2Γ) (up - σ²)) H⁻¹`, and `W` is at most the same multiple of `R⁻¹`.
  -/
  upper : ∀ up : ℝ, noiseCov ≤ up • 1 → S ≤ (1 + h / (2 * Γ) * (up - σsq)) • Hinv ∧
    ∀ V, velocityPrecision h Γ H * V = 1 → W ≤ (1 + h / (2 * Γ) * (up - σsq)) • V

/-! ### The two factors -/

theorem mixing_eq (h Γ l m : ℝ) : (1 - Γ * h) * (h ^ 2 * l - h ^ 2 * m) ^ 2 +
    (Γ * h) ^ 2 * ((2 - Γ * h) * (h ^ 2 * l + h ^ 2 * m) - h ^ 2 * l * (h ^ 2 * m)) = mixing h Γ l m * h ^ 4 := by unfold mixing; ring

/-- The denominator of the factors is positive for all eigenvalues that the step size allows. -/
theorem mixing_pos {h Γ l m : ℝ} (hh : 0 < h) (hΓ : 0 < Γ) (l0 : 0 < l) (m0 : 0 < m) (hl : h ^ 2 * l + 2 * Γ * h < 4)
    (hm : h ^ 2 * m + 2 * Γ * h < 4) : 0 < mixing h Γ l m := by
  have := denominator_pos (a := Γ * h) (x := h ^ 2 * l) (y := h ^ 2 * m) (by positivity) (by positivity) (by positivity) (by linarith)
    (by linarith)
  rw [mixing_eq] at this
  exact pos_of_mul_pos_left this (by positivity)

/-- For equal eigenvalues the two factors are the variances of the chain without noise in the gradients. -/
theorem factors_self {h Γ l : ℝ} (hΓ : 0 < Γ) (l0 : 0 < l) (hl : h ^ 2 * l + 2 * Γ * h < 4) :
    positionFactor h Γ l l = 1 / l ∧ velocityFactor h Γ l l = 1 / (1 - (2 * Γ * h + h ^ 2 * l) / 4) := by
  have p : 4 - 2 * Γ * h - h ^ 2 * l ≠ 0 := by linarith
  have q : 1 - (2 * Γ * h + h ^ 2 * l) / 4 ≠ 0 := by intro; apply p; linarith
  have e : mixing h Γ l l = Γ ^ 2 * l * (4 - 2 * Γ * h - h ^ 2 * l) := by unfold mixing; ring
  constructor
  · rw [positionFactor, e, div_eq_div_iff (by positivity) l0.ne']; ring
  · rw [velocityFactor, e]; field_simp; ring

/-! ### The limits -/

variable [FiniteDimensional ℝ E] {H Hinv noiseCov S W : E →L[ℝ] E}

omit [FiniteDimensional ℝ E] in
theorem heatRatio_apply (h Γ σsq : ℝ) (x : E) : heatRatio h Γ σsq noiseCov x = x + (h / (2 * Γ)) • (noiseCov x - σsq • x) := rfl

/-- A right inverse of a matrix is a left inverse. -/
theorem left_inverse (inverse : H * Hinv = 1) : Hinv * H = 1 :=
  ContinuousLinearMap.coe_injective (mul_eq_one_comm.mp (congrArg (fun T : E →L[ℝ] E => (T : E →ₗ[ℝ] E)) inverse))

/-- **From entries to matrices.** `A` is a function `φ` of `H`, and the entries of `T` between eigenvectors of `H` are those of `M` times a
factor that is `1 / φ l` for equal eigenvalues `l`. Then `A T` has the trace of `M`, and `A T = M` if `M` commutes with `H`. -/
theorem of_entries (symm : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) {A T M : E →L[ℝ] E} (sA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) {φ : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (hA : ∀ u l, H u = l • u → A u = φ l • u) (hT : ∀ u w l m, H u = l • u → H w = m • w → ⟪u, T w⟫ = F l m * ⟪u, M w⟫)
    (one : ∀ u l, u ≠ 0 → H u = l • u → φ l * F l l = 1) :
    LinearMap.trace ℝ E (A * T : E →L[ℝ] E) = LinearMap.trace ℝ E M ∧ (H * M = M * H → A * T = M) := by
  obtain ⟨b, hb⟩ : ∃ b, b = AlgoTwo.eb H := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = AlgoTwo.ev H := ⟨_, rfl⟩
  have eg : ∀ i, H (b i) = l i • b i := fun i => by rw [hb, hl]; exact AlgoTwo.eig symm i
  have p : ∀ i j, ⟪b i, (A * T) (b j)⟫ = φ (l i) * F (l i) (l j) * ⟪b i, M (b j)⟫ := fun i j => by
    change ⟪b i, A (T (b j))⟫ = _
    rw [← sA, hA _ _ (eg i), real_inner_smul_left, hT _ _ _ _ (eg i) (eg j), mul_assoc]
  have o := fun i => one _ _ (b.orthonormal.ne_zero i) (eg i)
  refine ⟨?_, fun com => ?_⟩
  · refine (LinearMap.trace_eq_sum_inner _ b).trans (Eq.trans (sum_congr rfl fun i _ => ?_) (LinearMap.trace_eq_sum_inner _ b).symm)
    exact (p i i).trans (by rw [o, one_mul]; rfl)
  · refine ContinuousLinearMap.coe_injective (b.toBasis.ext fun j => InnerProductSpace.ext_inner_left_basis b.toBasis fun i => ?_)
    simp only [OrthonormalBasis.coe_toBasis]
    refine (p i j).trans ?_
    have same : l i * ⟪b i, M (b j)⟫ = l j * ⟪b i, M (b j)⟫ := by
      rw [← real_inner_smul_left, ← eg, symm, ← real_inner_smul_right, ← _root_.map_smul, ← eg]
      exact congrArg (fun S : E →L[ℝ] E => ⟪b i, S (b j)⟫) com
    rcases mul_eq_mul_right_iff.mp same with e | e
    · rw [← e, o, one_mul]; rfl
    · rw [e, mul_zero]; exact e.symm

/-- **The two limits.** `u k y` stands for the variance of the linear function `y` of the midpoint and the velocity after `k` steps. -/
theorem exists_limit (symm : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (pos : ∀ x, x ≠ 0 → 0 < ⟪x, H x⟫) (inverse : H * Hinv = 1)
    (sC : ∀ x y, ⟪noiseCov x, y⟫ = ⟪x, noiseCov y⟫) {h Γ : ℝ} (hh : 0 < h) (hΓ : 0 < Γ)
    (stable : h ^ 2 * largestEigenvalue H + 2 * Γ * h < 4) (σsq : ℝ) :
    ∃ S W : E →L[ℝ] E, SghmcLimit h Γ σsq H Hinv noiseCov S W ∧ (∀ x y, ⟪S x, y⟫ = ⟪x, S y⟫) ∧ (∀ x y, ⟪W x, y⟫ = ⟪x, W y⟫) ∧
      ∀ {u : ℕ → E × E → ℝ} {C : ℝ}, (∀ z, 0 ≤ u 0 z) → (∀ z, u 0 z ≤ C * ‖z‖ ^ 2) →
        (∀ k z, u (k + 1) z = u k (move H (Γ * h) h z) + 2 * (Γ * h) * ⟪kickDir h z, heatRatio h Γ σsq noiseCov (kickDir h z)⟫) →
        ∀ x, Tendsto (fun k => u k (x, 0)) atTop (𝓝 ⟪x, S x⟫) ∧ Tendsto (fun k => u k (0, x)) atTop (𝓝 ⟪x, W x⟫) := by
  have pos' : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫ := fun x hx => by rw [real_inner_comm]; exact pos x hx
  have HJ : ∀ x, H (Hinv x) = x := fun x => congrArg (fun T : E →L[ℝ] E => T x) inverse
  have top := form_le_largest symm (sq_nonneg h) (le_refl (h ^ 2 * largestEigenvalue H))
  have lam0 : 0 ≤ largestEigenvalue H := CutSharp.lmax_nonneg symm fun x => by
    by_cases hx : x = 0
    · simp [hx]
    · exact (pos' x hx).le
  obtain ⟨M, hM⟩ : ∃ M, M = heatRatio h Γ σsq noiseCov := ⟨_, rfl⟩
  have Me : ∀ x, M x = x + (h / (2 * Γ)) • (noiseCov x - σsq • x) := fun x => by rw [hM]; exact heatRatio_apply _ _ _ x
  have Mf : ∀ x, ⟪x, M x⟫ = ‖x‖ ^ 2 + h / (2 * Γ) * (⟪x, noiseCov x⟫ - σsq * ‖x‖ ^ 2) := fun x => by
    rw [Me, inner_add_right, real_inner_smul_right, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have sM : ∀ x y, ⟪M x, y⟫ = ⟪x, M y⟫ := fun x y => by
    simp only [Me, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right, sC]
  obtain ⟨S, W, V, sS, sW, hV, conv, lower, upper, products⟩ := limit symm pos' HJ hh (by positivity : 0 < Γ * h) (by positivity) top
    (by linarith) sM
  -- the eigenvalues of `H` satisfy the condition on the step size
  have ran : ∀ {l : ℝ} {u : E}, u ≠ 0 → H u = l • u → 0 < l ∧ h ^ 2 * l + 2 * Γ * h < 4 := fun {l u} u0 hu => by
    have n0 : 0 < ‖u‖ ^ 2 := by have := norm_pos_iff.mpr u0; positivity
    have p := pos' u u0
    have t := top u
    rw [hu, real_inner_smul_left, real_inner_self_eq_norm_sq] at p t
    refine ⟨pos_of_mul_pos_left p n0.le, ?_⟩
    have : h ^ 2 * l ≤ h ^ 2 * largestEigenvalue H := le_of_mul_le_mul_right (by linarith) n0
    linarith
  have entries : ∀ u w l m, H u = l • u → H w = m • w → ⟪u, S w⟫ = positionFactor h Γ l m * ⟪u, M w⟫ ∧
      ⟪u, W w⟫ = velocityFactor h Γ l m * ⟪u, M w⟫ := fun u w l m hu hw => by
    by_cases u0 : u = 0
    · simp [u0]
    by_cases w0 : w = 0
    · simp [w0]
    have d := (mixing_pos hh hΓ (ran u0 hu).1 (ran w0 hw).1 (ran u0 hu).2 (ran w0 hw).2).ne'
    have h4 : h ^ 4 ≠ 0 := by positivity
    obtain ⟨p, q⟩ := products hu hw
    rw [mixing_eq] at p q
    constructor
    · rw [positionFactor, div_mul_eq_mul_div, eq_div_iff (by positivity)]
      exact mul_right_cancel₀ h4 (by linear_combination p)
    · rw [velocityFactor, div_mul_eq_mul_div, eq_div_iff d]
      exact mul_right_cancel₀ h4 (by linear_combination q)
  -- the products `H S` and `R W`
  have Rs : ∀ x y, ⟪velocityPrecision h Γ H x, y⟫ = ⟪x, velocityPrecision h Γ H y⟫ := fun x y => by
    change ⟪x - (1 / 4 : ℝ) • ((2 * Γ * h) • x + h ^ 2 • H x), y⟫ = ⟪x, y - (1 / 4 : ℝ) • ((2 * Γ * h) • y + h ^ 2 • H y)⟫
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right, symm]
  have HS := of_entries symm symm (φ := fun l => l) (fun _ _ hu => hu) (fun u w l m hu hw => (entries u w l m hu hw).1) fun u l u0 hu => by
    rw [(factors_self hΓ (ran u0 hu).1 (ran u0 hu).2).1, mul_one_div_cancel (ran u0 hu).1.ne']
  have RW := of_entries symm Rs (φ := fun l => 1 - (2 * Γ * h + h ^ 2 * l) / 4) (fun u l hu => by
      change u - (1 / 4 : ℝ) • ((2 * Γ * h) • u + h ^ 2 • H u) = _
      rw [hu]; module) (fun u w l m hu hw => (entries u w l m hu hw).2) fun u l u0 hu => by
    rw [(factors_self hΓ (ran u0 hu).1 (ran u0 hu).2).2, mul_one_div_cancel (by linarith [(ran u0 hu).2])]
  have trM : LinearMap.trace ℝ E M =
      Module.finrank ℝ E + h / (2 * Γ) * (LinearMap.trace ℝ E noiseCov - Module.finrank ℝ E * σsq) := by
    rw [hM, heatRatio]
    simp [mul_comm σsq]
  -- quadratic forms of the matrices in the two bounds
  have r0 : 0 ≤ h / (2 * Γ) := by positivity
  have sq1 : ∀ (c : ℝ) (x : E), ⟪x, (c • (1 : E →L[ℝ] E)) x⟫ = c * ‖x‖ ^ 2 := fun c x => by
    change ⟪x, c • x⟫ = _
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
  have fm : ∀ {T : E →L[ℝ] E} (c : ℝ) (x : E), ⟪x, (c • T) x⟫ = c * ⟪x, T x⟫ := fun c x => real_inner_smul_right _ _ _
  have sm : ∀ {T : E →L[ℝ] E}, (∀ x y, ⟪T x, y⟫ = ⟪x, T y⟫) → ∀ (c : ℝ) (x y : E), ⟪(c • T) x, y⟫ = ⟪x, (c • T) y⟫ := fun {T} sT c x y => by
    change ⟪c • T x, y⟫ = ⟪x, c • T y⟫
    rw [real_inner_smul_left, real_inner_smul_right, sT]
  have sJ : ∀ x y, ⟪Hinv x, y⟫ = ⟪x, Hinv y⟫ := fun x y => by conv_lhs => rw [← HJ y, ← symm, HJ]
  have Vs : ∀ U, velocityPrecision h Γ H * U = 1 → U = V ∧ ∀ x y, ⟪U x, y⟫ = ⟪x, U y⟫ := fun U hU => by
    have i : ∀ x, velocityPrecision h Γ H (U x) = x := fun x => congrArg (fun T : E →L[ℝ] E => T x) hU
    refine ⟨?_, fun x y => by conv_lhs => rw [← i y, ← Rs, i]⟩
    ext x
    have := hV (U x)
    rw [← mul_assoc] at this
    exact this.symm.trans (congrArg V (i x))
  refine ⟨S, W, ⟨fun u w l m hu hw => hM ▸ entries u w l m hu hw, ?_, ?_, fun com => ?_, fun lo hlo => ?_, fun up hup => ?_⟩, sS, sW,
    hM ▸ conv⟩
  · rw [HS.1, trM]
  · rw [RW.1, trM]
  · have cM : H * M = M * H := by rw [hM, heatRatio]; simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, com,
      mul_one, one_mul]
    rw [← hM]
    exact ⟨by rw [← HS.2 cM, ← mul_assoc, left_inverse inverse, one_mul], RW.2 cM⟩
  · have e := lower (lo := 1 + h / (2 * Γ) * (lo - σsq)) fun x => by
      have k : lo * ‖x‖ ^ 2 ≤ ⟪x, noiseCov x⟫ := by rw [← sq1]; exact form_of_le hlo x
      rw [Mf]; nlinarith [mul_le_mul_of_nonneg_left k r0]
    exact ⟨le_of_form (sm sJ _) sS fun x => by rw [fm]; exact (e x).1, fun U hU => le_of_form (sm (Vs U hU).2 _) sW fun x => by
      rw [fm, (Vs U hU).1]; exact (e x).2⟩
  · have e := upper (up := 1 + h / (2 * Γ) * (up - σsq)) fun x => by
      have k : ⟪x, noiseCov x⟫ ≤ up * ‖x‖ ^ 2 := by rw [← sq1]; exact form_of_le hup x
      rw [Mf]; nlinarith [mul_le_mul_of_nonneg_left k r0]
    exact ⟨le_of_form sS (sm sJ _) fun x => by rw [fm]; exact (e x).1, fun U hU => le_of_form sW (sm (Vs U hU).2 _) fun x => by
      rw [fm, (Vs U hU).1]; exact (e x).2⟩

/-- **Noise proportional to the precision**, as in a well-specified model whose prior is negligible. If the covariance matrix of the noise is
`c H`, then `S = (1 - h σ²/(2Γ)) H⁻¹ + (h c/(2Γ)) I`. For `0 ≤ h σ² ≤ 2Γ` the noise pulls all variances towards one common value. -/
theorem SghmcLimit.regression {h Γ σsq c : ℝ} (L : SghmcLimit h Γ σsq H Hinv (c • H) S W) (inverse : H * Hinv = 1) :
    S = (1 - h * σsq / (2 * Γ)) • Hinv + (h * c / (2 * Γ)) • 1 := by
  rw [(L.commute (by simp)).1, heatRatio, mul_add, mul_one, mul_smul_comm, mul_sub, mul_smul_comm, mul_smul_comm,
    left_inverse inverse, mul_one]
  module

end RTS.Paper.Thermostat
