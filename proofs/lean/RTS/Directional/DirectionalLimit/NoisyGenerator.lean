import RTS.Directional.DirectionalLimit.KickShear
import RTS.Directional.PoissonEquation.KineticOneStep
import RTS.Dynamics.PolarGaussian.GaussianDirectionMoments

/-!
# The generator of the noisy ray tracer (paper: `thm:aniso`)

One step drifts by `h/2`, kicks along `c h s(y) + c τ √h K(y) ζ` at the midpoint `y` with `ζ` standard
Gaussian, and drifts by `h/2`. The covariance of the noise is `τ² h c² C(y)` with `C = K Kᵀ`. For every kick
of shear `λ` and every test function `f`, `(F_h f - f) / h` tends to `𝓛 f` uniformly on phase space.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace RTS.AnisoGenerator

open Sampler AnisoKick

/-! ### Test functions -/

section taylor
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A `C²` function whose first two derivatives are bounded by `M` and whose second derivative is
`M`-Lipschitz. -/
structure Tst (f : F → ℝ) (M : ℝ) : Prop where
  c2 : ContDiff ℝ 2 f
  nn : 0 ≤ M
  d1 : ∀ z, ‖fderiv ℝ f z‖ ≤ M
  d2 : ∀ z, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ M
  d3 : ∀ z z', ‖fderiv ℝ (fderiv ℝ f) z - fderiv ℝ (fderiv ℝ f) z'‖ ≤ M * ‖z - z'‖

theorem tst_of_lipschitz {f : F → ℝ} (hf : ContDiff ℝ 2 f) {M1 M2 M3 : NNReal} (h1 : LipschitzWith M1 f)
    (h2 : LipschitzWith M2 (fderiv ℝ f)) (h3 : LipschitzWith M3 (fderiv ℝ (fderiv ℝ f))) :
    Tst f (M1 + M2 + M3) := by
  have p1 : (0 : ℝ) ≤ M1 := M1.2
  have p2 : (0 : ℝ) ≤ M2 := M2.2
  have p3 : (0 : ℝ) ≤ M3 := M3.2
  refine ⟨hf, by positivity, fun z => ?_, fun z => ?_, fun z z' => ?_⟩
  · exact (norm_fderiv_le_of_lipschitz ℝ h1).trans (by linarith)
  · exact (norm_fderiv_le_of_lipschitz ℝ h2).trans (by linarith)
  · exact (h3.norm_sub_le z z').trans (by gcongr; linarith)

theorem c1_of_c2 {f : F → ℝ} (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (fderiv ℝ f) :=
  hf.fderiv_right one_add_one_eq_two.le

theorem c2_of_c3 {f : F → ℝ} (hf : ContDiff ℝ 3 f) : ContDiff ℝ 2 f ∧ ContDiff ℝ 2 (fderiv ℝ f) := by
  have k3 : (2 : WithTop ℕ∞) + 1 = 3 := by norm_num
  exact ⟨hf.of_le (by rw [← k3]; exact le_self_add), hf.fderiv_right k3.le⟩

theorem lip_second {f : F → ℝ} (cf : HasCompactSupport f) (c1 : ContDiff ℝ 2 (fderiv ℝ f)) :
    ∃ M, LipschitzWith M (fderiv ℝ (fderiv ℝ f)) := by
  have c2 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ f)) := c1.fderiv_right one_add_one_eq_two.le
  have s1 : HasCompactSupport (fderiv ℝ f) := cf.fderiv ℝ
  have s2 : HasCompactSupport (fderiv ℝ (fderiv ℝ f)) := s1.fderiv ℝ
  exact c2.lipschitzWith_of_hasCompactSupport s2 one_ne_zero

/-- Functions of class `C³` with compact support are test functions. -/
theorem tst_of_compact {f : F → ℝ} (hf : ContDiff ℝ 3 f) (cf : HasCompactSupport f) : ∃ M, Tst f M := by
  obtain ⟨M1, h1⟩ := hf.lipschitzWith_of_hasCompactSupport cf three_ne_zero
  obtain ⟨M2, h2⟩ := (c2_of_c3 hf).2.lipschitzWith_of_hasCompactSupport (cf.fderiv ℝ) two_ne_zero
  obtain ⟨M3, h3⟩ := lip_second cf (c2_of_c3 hf).2
  exact ⟨_, tst_of_lipschitz (c2_of_c3 hf).1 h1 h2 h3⟩

variable {f : F → ℝ} {M : ℝ}

theorem Tst.op (T : Tst f M) (z a b : F) : |fderiv ℝ (fderiv ℝ f) z a b| ≤ M * ‖a‖ * ‖b‖ := by
  rw [← Real.norm_eq_abs]
  have := T.d2 z
  exact (ContinuousLinearMap.le_opNorm₂ _ _ _).trans (by gcongr)

theorem Tst.taylor (T : Tst f M) (z Δ : F) :
    |f (z + Δ) - f z - fderiv ℝ f z Δ - 1 / 2 * fderiv ℝ (fderiv ℝ f) z Δ Δ| ≤ M * ‖Δ‖ ^ 3 := by
  have c1 : ContDiff ℝ 1 (fderiv ℝ f) := c1_of_c2 T.c2
  have dl : ∀ t : ℝ, HasDerivAt (fun t : ℝ => z + t • Δ) Δ t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const Δ).const_add z
  have d0 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => f (z + t • Δ)) (fderiv ℝ f (z + t • Δ) Δ) t := fun t =>
    ((T.c2.differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp_hasDerivAt t (dl t)
  have d1' : ∀ t : ℝ, HasDerivAt (fun t : ℝ => fderiv ℝ f (z + t • Δ))
      (fderiv ℝ (fderiv ℝ f) (z + t • Δ) Δ) t := fun t =>
    ((c1.differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp_hasDerivAt t (dl t)
  have d1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => fderiv ℝ f (z + t • Δ) Δ)
      (fderiv ℝ (fderiv ℝ f) (z + t • Δ) Δ Δ) t := fun t => by
    simpa using (d1' t).clm_apply (hasDerivAt_const t Δ)
  have C0 : 0 ≤ M * ‖Δ‖ ^ 3 := mul_nonneg T.nn (by positivity)
  have b2 : ∀ t : ℝ, 0 ≤ t → |fderiv ℝ (fderiv ℝ f) (z + t • Δ) Δ Δ - fderiv ℝ (fderiv ℝ f) z Δ Δ| ≤
      M * ‖Δ‖ ^ 3 * t ^ 1 := fun t t0 => by
    have h := T.d3 (z + t • Δ) z
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg t0] at h
    have e : fderiv ℝ (fderiv ℝ f) (z + t • Δ) Δ Δ - fderiv ℝ (fderiv ℝ f) z Δ Δ =
        (fderiv ℝ (fderiv ℝ f) (z + t • Δ) - fderiv ℝ (fderiv ℝ f) z) Δ Δ := rfl
    rw [e, ← Real.norm_eq_abs]
    refine (ContinuousLinearMap.le_opNorm₂ _ _ _).trans ?_
    calc _ ≤ M * (t * ‖Δ‖) * ‖Δ‖ * ‖Δ‖ := by gcongr
      _ = _ := by ring
  have b1 : ∀ t : ℝ, 0 ≤ t → |fderiv ℝ f (z + t • Δ) Δ -
      (fderiv ℝ f z Δ + t * fderiv ℝ (fderiv ℝ f) z Δ Δ)| ≤ M * ‖Δ‖ ^ 3 * t ^ 2 := fun t t0 =>
    gainV (f := fun t : ℝ => fderiv ℝ f (z + t • Δ) Δ)
      (p := fun t => fderiv ℝ f z Δ + t * fderiv ℝ (fderiv ℝ f) z Δ Δ)
      (p' := fun _ => fderiv ℝ (fderiv ℝ f) z Δ Δ) 1 t0 C0 d1
      (fun u => (hasDerivAt_mul_const (fderiv ℝ (fderiv ℝ f) z Δ Δ)).const_add _)
      (by simp) fun u hu => b2 u hu.1
  have b0 := gainV (f := fun t : ℝ => f (z + t • Δ))
    (p := fun t => f z + t * fderiv ℝ f z Δ + t ^ 2 / 2 * fderiv ℝ (fderiv ℝ f) z Δ Δ)
    (p' := fun t => fderiv ℝ f z Δ + t * fderiv ℝ (fderiv ℝ f) z Δ Δ) 2 zero_le_one C0 d0
    (fun u => by
      have q : HasDerivAt (fun t : ℝ => t ^ 2 / 2) u u := by
        simpa using ((hasDerivAt_id u).pow 2).div_const 2
      exact ((hasDerivAt_mul_const (fderiv ℝ f z Δ)).const_add (f z)).fun_add
        (q.mul_const (fderiv ℝ (fderiv ℝ f) z Δ Δ))) (by simp) fun u hu => b1 u hu.1
  simp only [one_smul, one_pow, one_mul, mul_one] at b0
  refine le_trans (le_of_eq ?_) b0
  congr 1; ring

/-- The change of a test function over `r ξ₁ + r² ξ₂ + Δ` with `Δ` of order `r³`. -/
theorem Tst.split (T : Tst f M) {r N : ℝ} (r0 : 0 ≤ r) (r1 : r ≤ 1) (N1 : 1 ≤ N) (z : F) {ξ₁ ξ₂ Δ : F}
    (n1 : ‖ξ₁‖ ≤ N) (n2 : ‖ξ₂‖ ≤ N ^ 2) (n3 : ‖Δ‖ ≤ r ^ 3 * N ^ 3) :
    |f (z + (r • ξ₁ + r ^ 2 • ξ₂ + Δ)) - f z - r * fderiv ℝ f z ξ₁ -
      r ^ 2 * (fderiv ℝ f z ξ₂ + 1 / 2 * fderiv ℝ (fderiv ℝ f) z ξ₁ ξ₁)| ≤ 32 * M * r ^ 3 * N ^ 9 := by
  have M0 := T.nn
  have N0 : 0 ≤ N := by linarith
  obtain ⟨Y, hY⟩ : ∃ Y, Y = r ^ 2 • ξ₂ + Δ := ⟨_, rfl⟩
  have nY : ‖Y‖ ≤ 2 * r ^ 2 * N ^ 3 := by
    have a : r ^ 3 ≤ r ^ 2 := pow_le_pow_of_le_one r0 r1 (by norm_num)
    have b : N ^ 2 ≤ N ^ 3 := pow_le_pow_right₀ N1 (by norm_num)
    calc ‖Y‖ ≤ r ^ 2 * ‖ξ₂‖ + ‖Δ‖ := by
          rw [hY]; refine (norm_add_le _ _).trans (le_of_eq ?_)
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      _ ≤ r ^ 2 * N ^ 3 + r ^ 2 * N ^ 3 := by
          gcongr
          · exact n2.trans b
          · exact n3.trans (by gcongr)
      _ = _ := by ring
  have eW : r • ξ₁ + r ^ 2 • ξ₂ + Δ = r • ξ₁ + Y := by rw [hY, add_assoc]
  have nW : ‖r • ξ₁ + Y‖ ≤ 3 * r * N ^ 3 := by
    have a : r ^ 2 ≤ r := by nlinarith
    have b : N ≤ N ^ 3 := by simpa using pow_le_pow_right₀ N1 (show 1 ≤ 3 by norm_num)
    calc _ ≤ r * ‖ξ₁‖ + ‖Y‖ := by
          refine (norm_add_le _ _).trans (le_of_eq ?_)
          rw [norm_smul, Real.norm_of_nonneg r0]
      _ ≤ r * N ^ 3 + 2 * r * N ^ 3 := by
          gcongr
          · exact n1.trans b
          · exact nY.trans (by gcongr)
      _ = _ := by ring
  have t := T.taylor z (r • ξ₁ + Y)
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = fderiv ℝ (fderiv ℝ f) z := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = fderiv ℝ f z := ⟨_, rfl⟩
  have nQ : ‖Q‖ ≤ M := hQ ▸ T.d2 z
  have nD : ‖D‖ ≤ M := hD ▸ T.d1 z
  rw [← hQ, ← hD] at t ⊢
  have e1 : D (r • ξ₁ + Y) = r * D ξ₁ + r ^ 2 * D ξ₂ + D Δ := by
    rw [hY, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
  have e2 : Q (r • ξ₁ + Y) (r • ξ₁ + Y) = r ^ 2 * Q ξ₁ ξ₁ + (r * Q ξ₁ Y + r * Q Y ξ₁ + Q Y Y) := by
    rw [Q.map_add₂, Q.map_smul₂]
    simp only [map_smul, map_add, smul_eq_mul]
    ring
  have op : ∀ a b : F, |Q a b| ≤ M * ‖a‖ * ‖b‖ := fun a b => by
    rw [← Real.norm_eq_abs]
    exact (ContinuousLinearMap.le_opNorm₂ _ _ _).trans (by gcongr)
  have q1 : |r * Q ξ₁ Y + r * Q Y ξ₁ + Q Y Y| ≤ 8 * M * r ^ 3 * N ^ 9 := by
    have a1 : |r * Q ξ₁ Y| ≤ r * (M * N * (2 * r ^ 2 * N ^ 3)) := by
      rw [abs_mul, abs_of_nonneg r0]; gcongr; exact (op _ _).trans (by gcongr)
    have a2 : |r * Q Y ξ₁| ≤ r * (M * (2 * r ^ 2 * N ^ 3) * N) := by
      rw [abs_mul, abs_of_nonneg r0]; gcongr; exact (op _ _).trans (by gcongr)
    have a3 : |Q Y Y| ≤ M * (2 * r ^ 2 * N ^ 3) * (2 * r ^ 2 * N ^ 3) := (op _ _).trans (by gcongr)
    have b1 : N ^ 4 ≤ N ^ 9 := pow_le_pow_right₀ N1 (by norm_num)
    have b2 : N ^ 6 ≤ N ^ 9 := pow_le_pow_right₀ N1 (by norm_num)
    have b3 : r ^ 4 ≤ r ^ 3 := pow_le_pow_of_le_one r0 r1 (by norm_num)
    calc _ ≤ r * (M * N * (2 * r ^ 2 * N ^ 3)) + r * (M * (2 * r ^ 2 * N ^ 3) * N) +
          M * (2 * r ^ 2 * N ^ 3) * (2 * r ^ 2 * N ^ 3) := (abs_add_three _ _ _).trans (by gcongr)
      _ = 4 * M * r ^ 3 * N ^ 4 + 4 * M * r ^ 4 * N ^ 6 := by ring
      _ ≤ 4 * M * r ^ 3 * N ^ 9 + 4 * M * r ^ 3 * N ^ 9 := by gcongr
      _ = _ := by ring
  have q2 : |D Δ| ≤ M * r ^ 3 * N ^ 9 := by
    have b1 : N ^ 3 ≤ N ^ 9 := pow_le_pow_right₀ N1 (by norm_num)
    rw [← Real.norm_eq_abs]
    calc _ ≤ ‖D‖ * ‖Δ‖ := D.le_opNorm Δ
      _ ≤ M * (r ^ 3 * N ^ 9) := by gcongr; exact n3.trans (by gcongr)
      _ = _ := by ring
  have q3 : M * ‖r • ξ₁ + Y‖ ^ 3 ≤ 27 * M * r ^ 3 * N ^ 9 := by
    calc _ ≤ M * (3 * r * N ^ 3) ^ 3 := by gcongr
      _ = _ := by ring
  rw [eW]
  rw [e1, e2] at t
  have e : f (z + (r • ξ₁ + Y)) - f z - r * D ξ₁ - r ^ 2 * (D ξ₂ + 1 / 2 * Q ξ₁ ξ₁) =
      (f (z + (r • ξ₁ + Y)) - f z - (r * D ξ₁ + r ^ 2 * D ξ₂ + D Δ) -
        1 / 2 * (r ^ 2 * Q ξ₁ ξ₁ + (r * Q ξ₁ Y + r * Q Y ξ₁ + Q Y Y))) + D Δ +
        1 / 2 * (r * Q ξ₁ Y + r * Q Y ξ₁ + Q Y Y) := by ring
  rw [e]
  have h3 : |1 / 2 * (r * Q ξ₁ Y + r * Q Y ξ₁ + Q Y Y)| ≤ 4 * M * r ^ 3 * N ^ 9 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
  refine (abs_add_three _ _ _).trans ?_
  linarith

end taylor

/-! ### One step -/

section step
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A phase point as a pair of vectors. -/
def up (z : Phase E) : E × E := (z.1, (z.2 : E))

/-- The kick vector `c h S + c τ √h K ζ`. -/
noncomputable def kv (S : E) (K : E →L[ℝ] E) (c τ h : ℝ) (ζ : E) : E := (c * h) • S + (c * τ * √h) • K ζ

/-- A step whose score `S` and noise matrix `K` are given. -/
noncomputable def stepF (κ : E → Dir E → Dir E) (S : E) (K : E →L[ℝ] E) (c τ h : ℝ) (z : Phase E) (ζ : E) :
    Phase E :=
  (z.1 + (h / 2) • (z.2 : E) + (h / 2) • (κ (kv S K c τ h ζ) z.2 : E), κ (kv S K c τ h ζ) z.2)

/-- One drift-kick-drift step whose score `S` and noise matrix `K` are functions of the midpoint and of the
direction before the kick. -/
noncomputable def stepG (κ : E → Dir E → Dir E) (S : E × E → E) (K : E × E → E →L[ℝ] E) (c τ h : ℝ) (z : Phase E)
    (ζ : E) : Phase E :=
  stepF κ (S (z.1 + (h / 2) • (z.2 : E), (z.2 : E))) (K (z.1 + (h / 2) • (z.2 : E), (z.2 : E))) c τ h z ζ

/-- One drift-kick-drift step with score `s` and noise matrix `K`, both taken at the midpoint. -/
noncomputable def step (κ : E → Dir E → Dir E) (s : E → E) (K : E → E →L[ℝ] E) (c τ h : ℝ) (z : Phase E)
    (ζ : E) : Phase E := stepG κ (fun p => s p.1) (fun p => K p.1) c τ h z ζ

/-- For the exact kick this is one DKD step of the sampler with the field `c (s + σ K ζ)`, `σ = τ / √h`. -/
theorem step_eq_run (s : E → E) (K : E → E →L[ℝ] E) (c τ : ℝ) {h : ℝ} (z : Phase E) (ζ : E) :
    step KK s K c τ h z ζ =
      run (fun ζ y => c • (s y + (τ / √h) • K y ζ)) ((DKD h).map fun m => (m, ζ)) z := by
  have e : ∀ y, h • c • (s y + (τ / √h) • K y ζ) = kv (s y) (K y) c τ h ζ := fun y => by
    have h1 : h * c * (τ / √h) = c * τ * √h := by
      rw [show h * c * (τ / √h) = c * τ * (h / √h) by ring, Real.div_sqrt]
    rw [kv, smul_add, smul_add, smul_smul, smul_smul, smul_smul, h1, mul_comm h c]
  simp only [step, stepG, stepF, DKD, List.map_cons, List.map_nil, run, act, e]

/-- The change of a phase point over one step, sorted by powers of `r = √h`. -/
theorem stepF_split {lam : ℝ} {κ : E → Dir E → Dir E} (hκ : IsShear lam κ) (c τ : ℝ) {A : ℝ} (A0 : 0 ≤ A) :
    ∃ N₀, 1 ≤ N₀ ∧ ∀ (S : E) (K : E →L[ℝ] E), ‖S‖ ≤ A → ‖K‖ ≤ A → ∀ r, 0 ≤ r → r ≤ 1 →
      ∀ (z : Phase E) (ζ : E), ∃ Δ : E × E,
      up (stepF κ S K c τ (r ^ 2) z ζ) = up z + (r • ((0 : E), proj (z.2 : E) ((c * τ) • K ζ)) +
        r ^ 2 • ((z.2 : E), c • proj (z.2 : E) S + quad lam (z.2 : E) ((c * τ) • K ζ)) + Δ) ∧
      ‖((0 : E), proj (z.2 : E) ((c * τ) • K ζ))‖ ≤ N₀ * (1 + ‖ζ‖) ∧
      ‖((z.2 : E), c • proj (z.2 : E) S + quad lam (z.2 : E) ((c * τ) • K ζ))‖ ≤ (N₀ * (1 + ‖ζ‖)) ^ 2 ∧
      ‖Δ‖ ≤ r ^ 3 * (N₀ * (1 + ‖ζ‖)) ^ 3 := by
  obtain ⟨L, L0, hL⟩ := hκ.near
  obtain ⟨C, C0, hC⟩ := hκ
  obtain ⟨A₁, hA₁⟩ : ∃ A₁, A₁ = (|c * τ| + |c|) * A := ⟨_, rfl⟩
  have A₁0 : 0 ≤ A₁ := by rw [hA₁]; positivity
  have lam0 := abs_nonneg lam
  obtain ⟨N₀, hN⟩ : ∃ N₀, N₀ = 1 + A₁ + L * A₁ + (1 + 2 * |lam|) * A₁ ^ 2 + C * A₁ ^ 3 := ⟨_, rfl⟩
  have t1 : 0 ≤ L * A₁ := by positivity
  have t2 : 0 ≤ (1 + 2 * |lam|) * A₁ ^ 2 := by positivity
  have t3 : 0 ≤ C * A₁ ^ 3 := by positivity
  have N1 : 1 ≤ N₀ := by rw [hN]; linarith
  have N0 : 0 ≤ N₀ := by linarith
  refine ⟨N₀, N1, fun S K hS hK r r0 r1 z ζ => ?_⟩
  obtain ⟨u, hu⟩ : ∃ u : E, u = z.2 := ⟨_, rfl⟩
  have nu : ‖u‖ = 1 := hu ▸ norm_dir z.2
  obtain ⟨q, hq⟩ : ∃ q, q = 1 + ‖ζ‖ := ⟨_, rfl⟩
  have q1 : 1 ≤ q := by rw [hq]; linarith [norm_nonneg ζ]
  have q0 : 0 ≤ q := by linarith
  obtain ⟨a, ha⟩ : ∃ a, a = (c * τ) • K ζ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = c • S := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = r • a + r ^ 2 • b := ⟨_, rfl⟩
  have ekv : kv S K c τ (r ^ 2) ζ = w := by
    rw [kv, Real.sqrt_sq r0, hw, ha, hb]; module
  have na : ‖a‖ ≤ |c * τ| * A * ‖ζ‖ := by
    rw [ha, norm_smul, Real.norm_eq_abs, mul_assoc]
    gcongr
    exact (K.le_opNorm ζ).trans (by gcongr)
  have nb : ‖b‖ ≤ |c| * A := by rw [hb, norm_smul, Real.norm_eq_abs]; gcongr
  have p1 : 0 ≤ |c * τ| * A := by positivity
  have p2 : 0 ≤ |c| * A := by positivity
  have hz : ‖ζ‖ = q - 1 := by rw [hq]; ring
  have nab : ‖a‖ + ‖b‖ ≤ A₁ * q := by
    rw [hz] at na
    rw [hA₁]
    nlinarith
  have na' : ‖a‖ ≤ A₁ * q := by linarith [norm_nonneg b]
  have nb' : ‖b‖ ≤ A₁ := by rw [hA₁]; nlinarith
  have nw : ‖w‖ ≤ r * (A₁ * q) := by
    have r2 : r ^ 2 ≤ r := by nlinarith
    calc ‖w‖ ≤ r * ‖a‖ + r ^ 2 * ‖b‖ := by
          rw [hw]; refine (norm_add_le _ _).trans (le_of_eq ?_)
          rw [norm_smul, norm_smul, Real.norm_of_nonneg r0, Real.norm_of_nonneg (by positivity)]
      _ ≤ r * ‖a‖ + r * ‖b‖ := by gcongr
      _ = r * (‖a‖ + ‖b‖) := by ring
      _ ≤ _ := by gcongr
  obtain ⟨u', hu'⟩ : ∃ u' : E, u' = κ w z.2 := ⟨_, rfl⟩
  have k1 := hL w z.2
  have k2 := hC w z.2
  rw [← hu, ← hu'] at k1 k2
  have k3 : ‖quad lam u w - r ^ 2 • quad lam u a‖ ≤ r ^ 3 * ((1 + 2 * |lam|) * A₁ ^ 2 * q) := by
    rw [← quad_smul]
    have e : w - r • a = r ^ 2 • b := by rw [hw]; abel
    refine (quad_sub_le lam nu _ _).trans ?_
    rw [e, norm_smul, norm_smul, Real.norm_of_nonneg r0, Real.norm_of_nonneg (by positivity)]
    calc _ ≤ (1 / 2 + |lam|) * (r ^ 2 * A₁) * (r * (A₁ * q) + r * (A₁ * q)) := by gcongr
      _ = _ := by ring
  have pw : proj u w = r • proj u a + r ^ 2 • (c • proj u S) := by
    rw [hw, proj_add, proj_smul, proj_smul, hb, proj_smul]
  refine ⟨((r ^ 2 / 2) • (u' - u), (quad lam u w - r ^ 2 • quad lam u a) + (u' - u - proj u w - quad lam u w)),
    ?_, ?_, ?_, ?_⟩
  · simp only [up, stepF]
    rw [ekv, ← hu', ← hu, ← ha]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, Prod.smul_fst]; module
    · simp only [Prod.snd_add, Prod.smul_snd]; rw [pw]; module
  · rw [← hu, ← ha, ← hq, Prod.norm_mk, norm_zero]
    refine max_le (by positivity) ((norm_proj_le nu a).trans (na'.trans ?_))
    gcongr; rw [hN]; linarith
  · rw [← hu, ← ha, ← hq, Prod.norm_mk, nu]
    have qq : 1 ≤ q ^ 2 := one_le_pow₀ q1
    have NN : N₀ ≤ N₀ ^ 2 := by nlinarith
    have key : 1 + A₁ + (1 + 2 * |lam|) * A₁ ^ 2 * q ^ 2 ≤ (N₀ * q) ^ 2 := by
      have : N₀ * q ^ 2 ≤ N₀ ^ 2 * q ^ 2 := by gcongr
      rw [mul_pow]
      refine le_trans ?_ this
      rw [hN]
      nlinarith [mul_nonneg t1 (sq_nonneg q), mul_nonneg t3 (sq_nonneg q)]
    refine max_le ?_ ?_
    · refine le_trans ?_ key
      have : 0 ≤ (1 + 2 * |lam|) * A₁ ^ 2 * q ^ 2 := by positivity
      linarith
    · refine le_trans ?_ key
      calc _ ≤ ‖c • proj u S‖ + ‖quad lam u a‖ := norm_add_le _ _
        _ ≤ A₁ + (1 / 2 + |lam|) * (A₁ * q) ^ 2 := by
            gcongr
            · rw [← proj_smul, ← hb]; exact (norm_proj_le nu b).trans nb'
            · exact (norm_quad_le lam nu a).trans (by gcongr)
        _ ≤ _ := by
            have : 0 ≤ (1 / 2 + |lam|) * (A₁ * q) ^ 2 := by positivity
            nlinarith
  · rw [← hq, Prod.norm_mk]
    have qq : q ≤ q ^ 3 := by simpa using pow_le_pow_right₀ q1 (show 1 ≤ 3 by norm_num)
    have NN : N₀ ≤ N₀ ^ 3 := by simpa using pow_le_pow_right₀ N1 (show 1 ≤ 3 by norm_num)
    have key : (L * A₁ + (1 + 2 * |lam|) * A₁ ^ 2 + C * A₁ ^ 3) * q ^ 3 ≤ (N₀ * q) ^ 3 := by
      rw [mul_pow]
      gcongr
      refine le_trans ?_ NN
      rw [hN]; linarith
    refine max_le ?_ ?_
    · calc _ = r ^ 2 / 2 * ‖u' - u‖ := by rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        _ ≤ r ^ 2 / 2 * (L * (r * (A₁ * q))) := by gcongr; exact k1.trans (by gcongr)
        _ = r ^ 3 * (L * A₁ * q / 2) := by ring
        _ ≤ r ^ 3 * ((L * A₁ + (1 + 2 * |lam|) * A₁ ^ 2 + C * A₁ ^ 3) * q ^ 3) := by
            gcongr
            have : L * A₁ * q ≤ L * A₁ * q ^ 3 := by gcongr
            have : 0 ≤ L * A₁ * q := by positivity
            nlinarith [mul_nonneg t2 (pow_nonneg q0 3), mul_nonneg t3 (pow_nonneg q0 3)]
        _ ≤ _ := by gcongr
    · calc _ ≤ ‖quad lam u w - r ^ 2 • quad lam u a‖ + ‖u' - u - proj u w - quad lam u w‖ := norm_add_le _ _
        _ ≤ r ^ 3 * ((1 + 2 * |lam|) * A₁ ^ 2 * q) + C * (r * (A₁ * q)) ^ 3 := by
            gcongr
            exact k2.trans (by gcongr)
        _ = r ^ 3 * ((1 + 2 * |lam|) * A₁ ^ 2 * q + C * A₁ ^ 3 * q ^ 3) := by ring
        _ ≤ r ^ 3 * ((L * A₁ + (1 + 2 * |lam|) * A₁ ^ 2 + C * A₁ ^ 3) * q ^ 3) := by
            gcongr
            have : (1 + 2 * |lam|) * A₁ ^ 2 * q ≤ (1 + 2 * |lam|) * A₁ ^ 2 * q ^ 3 := by gcongr
            nlinarith [mul_nonneg t1 (pow_nonneg q0 3)]
        _ ≤ _ := by gcongr

/-! ### The mean of one step -/

variable [FiniteDimensional ℝ E]

/-- The generator with score `S` and noise matrix `K`, for the basis `b`:
`Df(u, c P_u S + c² τ² ∑ Q_λ(u; K b_j)) + (c² τ² / 2) ∑ D²f((0, P_u K b_j), (0, P_u K b_j))`. -/
noncomputable def genF (lam c τ : ℝ) (S : E) (K : E →L[ℝ] E) (f : E × E → ℝ) (z : E × E) : ℝ :=
  fderiv ℝ f z (z.2, c • proj z.2 S + (c * τ) ^ 2 • ∑ j, quad lam z.2 (K (stdOrthonormalBasis ℝ E j))) +
    (c * τ) ^ 2 / 2 * ∑ j, fderiv ℝ (fderiv ℝ f) z (0, proj z.2 (K (stdOrthonormalBasis ℝ E j)))
      (0, proj z.2 (K (stdOrthonormalBasis ℝ E j)))

/-- `P_u` as a linear map. -/
noncomputable def projL (u : E) : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - (innerSL ℝ u).smulRight u

omit [FiniteDimensional ℝ E] in
theorem projL_apply (u w : E) : projL u w = proj u w := rfl

variable [MeasurableSpace E] [BorelSpace E]

/-- The mean over the noise of the terms of order `h`. -/
theorem mean_quad (lam c τ : ℝ) (D : E × E →L[ℝ] ℝ) (Q : E × E →L[ℝ] E × E →L[ℝ] ℝ) (u S : E) (K : E →L[ℝ] E) :
    Integrable (fun ζ => D (u, c • proj u S + quad lam u ((c * τ) • K ζ)) +
      1 / 2 * Q (0, proj u ((c * τ) • K ζ)) (0, proj u ((c * τ) • K ζ))) (stdGaussian E) ∧
    ∫ ζ, (D (u, c • proj u S + quad lam u ((c * τ) • K ζ)) +
      1 / 2 * Q (0, proj u ((c * τ) • K ζ)) (0, proj u ((c * τ) • K ζ))) ∂stdGaussian E =
      D (u, c • proj u S + (c * τ) ^ 2 • ∑ j, quad lam u (K (stdOrthonormalBasis ℝ E j))) +
        (c * τ) ^ 2 / 2 * ∑ j, Q (0, proj u (K (stdOrthonormalBasis ℝ E j)))
          (0, proj u (K (stdOrthonormalBasis ℝ E j))) := by
  let J : E →L[ℝ] E := (projL u).comp K
  let I : E →L[ℝ] E × E := (ContinuousLinearMap.inr ℝ E E).comp J
  let G : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  let G1 : E →L[ℝ] E →L[ℝ] ℝ := G.bilinearComp J J
  let G2 : E →L[ℝ] E →L[ℝ] ℝ := ((innerSL ℝ u).comp K).smulRight (D.comp I)
  let G3 : E →L[ℝ] E →L[ℝ] ℝ := Q.bilinearComp I I
  let B : E →L[ℝ] E →L[ℝ] ℝ := (-(1 / 2) * D (0, u)) • G1 + (-lam) • G2 + (1 / 2 : ℝ) • G3
  have hB : ∀ ζ, B ζ ζ = D (0, quad lam u (K ζ)) + 1 / 2 * Q (0, proj u (K ζ)) (0, proj u (K ζ)) := fun ζ => by
    have h1 : B ζ ζ = -(1 / 2) * D (0, u) * ⟪proj u (K ζ), proj u (K ζ)⟫ +
      -lam * (⟪u, K ζ⟫ * D (0, proj u (K ζ))) + 1 / 2 * Q (0, proj u (K ζ)) (0, proj u (K ζ)) := rfl
    have h2 : ((0 : E), quad lam u (K ζ)) = (-(‖proj u (K ζ)‖ ^ 2 / 2)) • ((0 : E), u) -
        (lam * ⟪u, K ζ⟫) • ((0 : E), proj u (K ζ)) := by
      refine Prod.ext ?_ ?_
      · simp
      · simp [quad]
    rw [h1, h2, map_sub, map_smul, map_smul, real_inner_self_eq_norm_sq, smul_eq_mul, smul_eq_mul]
    ring
  obtain ⟨g1, g2⟩ := ChainGenerator.gauss_second ((c * τ) ^ 2 • B)
  have e : ∀ ζ, D (u, c • proj u S + quad lam u ((c * τ) • K ζ)) +
      1 / 2 * Q (0, proj u ((c * τ) • K ζ)) (0, proj u ((c * τ) • K ζ)) =
      D (u, c • proj u S) + ((c * τ) ^ 2 • B) ζ ζ := fun ζ => by
    have h1 : ((c * τ) ^ 2 • B) ζ ζ = (c * τ) ^ 2 * B ζ ζ := rfl
    have h2 : (u, c • proj u S + quad lam u ((c * τ) • K ζ)) =
        (u, c • proj u S) + (c * τ) ^ 2 • ((0 : E), quad lam u (K ζ)) := by
      rw [quad_smul]; refine Prod.ext ?_ ?_ <;> simp
    have h3 : ((0 : E), proj u ((c * τ) • K ζ)) = (c * τ) • ((0 : E), proj u (K ζ)) := by
      rw [proj_smul]; refine Prod.ext ?_ ?_ <;> simp
    rw [h1, hB, h2, h3, map_add, map_smul, Q.map_smul₂, map_smul]
    simp only [smul_eq_mul]
    ring
  simp only [e]
  refine ⟨(integrable_const _).add g1, ?_⟩
  rw [integral_add (integrable_const _) g1, g2, integral_const, probReal_univ, one_smul]
  have h1 : ∀ j, ((c * τ) ^ 2 • B) (stdOrthonormalBasis ℝ E j) (stdOrthonormalBasis ℝ E j) =
      (c * τ) ^ 2 * B (stdOrthonormalBasis ℝ E j) (stdOrthonormalBasis ℝ E j) := fun j => rfl
  simp only [h1, hB]
  have h2 : (u, c • proj u S + (c * τ) ^ 2 • ∑ j, quad lam u (K (stdOrthonormalBasis ℝ E j))) =
      (u, c • proj u S) + (c * τ) ^ 2 • ∑ j, ((0 : E), quad lam u (K (stdOrthonormalBasis ℝ E j))) := by
    refine Prod.ext ?_ ?_
    · simp [Prod.fst_sum]
    · simp [Prod.snd_sum]
  rw [h2, map_add, map_smul, _root_.map_sum, smul_eq_mul]
  simp only [mul_add, sum_add_distrib, ← mul_sum]
  ring

theorem int_pow (k : ℕ) : Integrable (fun ζ : E => (1 + ‖ζ‖) ^ k) (stdGaussian E) := by
  simp only [add_pow]
  exact integrable_finsetSum _ fun i _ => ((ChiMoments.integrable_norm (k - i)).const_mul _).mul_const _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Tst.lip {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : F → ℝ} {M : ℝ} (T : Tst f M) (z z' : F) :
    |f z - f z'| ≤ M * ‖z - z'‖ :=
  convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun x _ => (T.c2.differentiable two_ne_zero) x)
    (fun x _ => T.d1 x) (Set.mem_univ z') (Set.mem_univ z)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem continuous_up : Continuous (up : Phase E → E × E) := by unfold up; fun_prop

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A step moves the position by at most `h` and the direction by at most `2`. -/
theorem stepF_move (κ : E → Dir E → Dir E) (S : E) (K : E →L[ℝ] E) (c τ : ℝ) {h : ℝ} (h0 : 0 ≤ h) (z : Phase E)
    (ζ : E) : ‖(stepF κ S K c τ h z ζ).1 - z.1‖ ≤ h ∧ ‖((stepF κ S K c τ h z ζ).2 : E) - z.2‖ ≤ 2 := by
  constructor
  · have e : (stepF κ S K c τ h z ζ).1 - z.1 = (h / 2) • (z.2 : E) + (h / 2) • (κ (kv S K c τ h ζ) z.2 : E) := by
      simp only [stepF]; abel
    rw [e]
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_smul, norm_smul, norm_dir, norm_dir, Real.norm_of_nonneg (by positivity)]; ring
  · refine (norm_sub_le _ _).trans (le_of_eq ?_)
    rw [norm_dir, norm_dir]; norm_num

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem stepF_near (κ : E → Dir E → Dir E) (S : E) (K : E →L[ℝ] E) (c τ : ℝ) {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1)
    (z : Phase E) (ζ : E) : ‖up (stepF κ S K c τ h z ζ) - up z‖ ≤ 2 := by
  obtain ⟨a, b⟩ := stepF_move κ S K c τ h0 z ζ
  rw [Prod.norm_def]
  exact max_le (a.trans (by linarith)) b

theorem measurable_stepF {κ : E → Dir E → Dir E} (mκ : Measurable fun p : E × Dir E => κ p.1 p.2) (S : E)
    (K : E →L[ℝ] E) (c τ h : ℝ) (z : Phase E) : Measurable (stepF κ S K c τ h z) := by
  have h1 : Measurable fun ζ => κ (kv S K c τ h ζ) z.2 :=
    mκ.comp ((by unfold kv; fun_prop : Measurable (kv S K c τ h)).prodMk measurable_const)
  unfold stepF
  exact ((h1.subtype_val.const_smul (h / 2)).const_add _).prodMk h1

theorem integrable_stepF {κ : E → Dir E → Dir E} (mκ : Measurable fun p : E × Dir E => κ p.1 p.2) (S : E)
    (K : E →L[ℝ] E) (c τ : ℝ) {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (z : Phase E) {f : E × E → ℝ} {M : ℝ}
    (T : Tst f M) : Integrable (fun ζ => f (up (stepF κ S K c τ h z ζ))) (stdGaussian E) := by
  refine (integrable_const (|f (up z)| + M * 2)).mono'
    ((T.c2.continuous.comp continuous_up).measurable.comp (measurable_stepF mκ S K c τ h z)).aestronglyMeasurable
    (.of_forall fun ζ => ?_)
  have a := T.lip (up (stepF κ S K c τ h z ζ)) (up z)
  have b : M * ‖up (stepF κ S K c τ h z ζ) - up z‖ ≤ M * 2 := by
    have := T.nn
    gcongr; exact stepF_near κ S K c τ h0 h1 z ζ
  have := abs_sub_abs_le_abs_sub (f (up (stepF κ S K c τ h z ζ))) (f (up z))
  rw [Real.norm_eq_abs]; linarith

/-- The mean change of a test function over one step with given score and noise matrix is
`h 𝓛 f + O(h^{3/2})`, uniformly in the starting point. -/
theorem frozen_bound {lam : ℝ} {κ : E → Dir E → Dir E} (mκ : Measurable fun p : E × Dir E => κ p.1 p.2)
    (hκ : IsShear lam κ) (c τ : ℝ) {A : ℝ} (A0 : 0 ≤ A) :
    ∃ B, 0 ≤ B ∧ ∀ (f : E × E → ℝ) (M : ℝ), Tst f M → ∀ (S : E) (K : E →L[ℝ] E), ‖S‖ ≤ A → ‖K‖ ≤ A →
      ∀ h, 0 ≤ h → h ≤ 1 → ∀ z : Phase E,
      |∫ ζ, f (up (stepF κ S K c τ h z ζ)) ∂stdGaussian E - f (up z) - h * genF lam c τ S K f (up z)| ≤
        M * B * (h * √h) := by
  obtain ⟨N₀, N1, H⟩ := stepF_split hκ c τ A0
  have iN : Integrable (fun ζ : E => (N₀ * (1 + ‖ζ‖)) ^ 9) (stdGaussian E) := by
    simp only [mul_pow]; exact (int_pow 9).const_mul _
  refine ⟨32 * ∫ ζ : E, (N₀ * (1 + ‖ζ‖)) ^ 9 ∂stdGaussian E, by positivity, fun f M T S K hS hK h h0 h1 z => ?_⟩
  obtain ⟨r, hr⟩ : ∃ r, r = √h := ⟨_, rfl⟩
  have r0 : 0 ≤ r := hr ▸ Real.sqrt_nonneg h
  have r1 : r ≤ 1 := by rw [hr]; exact Real.sqrt_le_one.mpr h1
  have hh : h = r ^ 2 := by rw [hr, Real.sq_sqrt h0]
  obtain ⟨D, hD⟩ : ∃ D, D = fderiv ℝ f (up z) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = fderiv ℝ (fderiv ℝ f) (up z) := ⟨_, rfl⟩
  obtain ⟨m1, m2⟩ := mean_quad lam c τ D Q (z.2 : E) S K
  have m2' : ∫ ζ, (D ((z.2 : E), c • proj (z.2 : E) S + quad lam (z.2 : E) ((c * τ) • K ζ)) +
      1 / 2 * Q (0, proj (z.2 : E) ((c * τ) • K ζ)) (0, proj (z.2 : E) ((c * τ) • K ζ))) ∂stdGaussian E =
      genF lam c τ S K f (up z) := by rw [m2, genF, hD, hQ]; rfl
  let l : E →L[ℝ] ℝ := D.comp ((ContinuousLinearMap.inr ℝ E E).comp ((projL (z.2 : E)).comp ((c * τ) • K)))
  have hl : ∀ ζ, l ζ = D ((0 : E), proj (z.2 : E) ((c * τ) • K ζ)) := fun ζ => rfl
  have il : Integrable (fun ζ => l ζ) (stdGaussian E) :=
    (l.comp_memLp' (IsGaussian.memLp_two_id (μ := stdGaussian E))).integrable one_le_two
  have l0 : ∫ ζ, l ζ ∂stdGaussian E = 0 := integral_strongDual_stdGaussian l
  have iF := integrable_stepF mκ S K c τ h0 h1 z T
  have e : ∫ ζ, f (up (stepF κ S K c τ h z ζ)) ∂stdGaussian E - f (up z) - h * genF lam c τ S K f (up z) =
      ∫ ζ, (f (up (stepF κ S K c τ h z ζ)) - f (up z) - r * l ζ -
        r ^ 2 * (D ((z.2 : E), c • proj (z.2 : E) S + quad lam (z.2 : E) ((c * τ) • K ζ)) +
          1 / 2 * Q (0, proj (z.2 : E) ((c * τ) • K ζ)) (0, proj (z.2 : E) ((c * τ) • K ζ)))) ∂stdGaussian E := by
    have i1 : Integrable (fun ζ => f (up (stepF κ S K c τ h z ζ)) - f (up z)) (stdGaussian E) :=
      iF.sub (integrable_const _)
    have i2 : Integrable (fun ζ => f (up (stepF κ S K c τ h z ζ)) - f (up z) - r * l ζ) (stdGaussian E) :=
      i1.sub (il.const_mul r)
    rw [integral_sub i2 (m1.const_mul _), integral_sub i1 (il.const_mul r), integral_sub iF (integrable_const _),
      integral_const_mul, integral_const_mul, l0, m2', integral_const, probReal_univ, one_smul, ← hh]
    ring
  have bd : ∀ ζ, ‖f (up (stepF κ S K c τ h z ζ)) - f (up z) - r * l ζ -
        r ^ 2 * (D ((z.2 : E), c • proj (z.2 : E) S + quad lam (z.2 : E) ((c * τ) • K ζ)) +
          1 / 2 * Q (0, proj (z.2 : E) ((c * τ) • K ζ)) (0, proj (z.2 : E) ((c * τ) • K ζ)))‖ ≤
      32 * M * r ^ 3 * (N₀ * (1 + ‖ζ‖)) ^ 9 := fun ζ => by
    obtain ⟨Δ, d0, d1, d2, d3⟩ := H S K hS hK r r0 r1 z ζ
    have q1 : 1 ≤ N₀ * (1 + ‖ζ‖) := by nlinarith [norm_nonneg ζ]
    have := T.split r0 r1 q1 (up z) d1 d2 d3
    rw [← d0, ← hh, ← hD, ← hQ] at this
    rw [hl, Real.norm_eq_abs, ← hh]
    exact this
  rw [e, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (iN.const_mul (32 * M * r ^ 3)) (.of_forall bd)).trans (le_of_eq ?_)
  rw [integral_const_mul, ← hr, hh]; ring

omit [MeasurableSpace E] [BorelSpace E] in
/-- The generator depends on the score and on the noise matrix in a Lipschitz way. -/
theorem genF_sub_le (lam c τ : ℝ) {A : ℝ} (A0 : 0 ≤ A) : ∃ G, 0 ≤ G ∧ ∀ (f : E × E → ℝ) (M : ℝ), Tst f M →
    ∀ (S S' : E) (K K' : E →L[ℝ] E), ‖K‖ ≤ A → ‖K'‖ ≤ A → ∀ z : Phase E,
      |genF lam c τ S K f (up z) - genF lam c τ S' K' f (up z)| ≤ M * G * (‖S - S'‖ + ‖K - K'‖) := by
  let b := stdOrthonormalBasis ℝ E
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = Fintype.card (Fin (Module.finrank ℝ E)) := ⟨_, rfl⟩
  have n0 : 0 ≤ n := by rw [hn]; positivity
  refine ⟨|c| + (c * τ) ^ 2 * (n * ((1 / 2 + |lam|) * (2 * A))) + (c * τ) ^ 2 / 2 * (n * (2 * A)), by positivity,
    fun f M T S S' K K' hK hK' z => ?_⟩
  have M0 := T.nn
  obtain ⟨u, hu⟩ : ∃ u : E, u = z.2 := ⟨_, rfl⟩
  have nu : ‖u‖ = 1 := hu ▸ norm_dir z.2
  obtain ⟨D, hD⟩ : ∃ D, D = fderiv ℝ f (up z) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = fderiv ℝ (fderiv ℝ f) (up z) := ⟨_, rfl⟩
  have nD : ‖D‖ ≤ M := hD ▸ T.d1 _
  have oQ : ∀ a b, |Q a b| ≤ M * ‖a‖ * ‖b‖ := fun a b => hQ ▸ T.op _ a b
  have nb : ∀ j, ‖b j‖ = 1 := fun j => b.norm_eq_one j
  have kb : ∀ (K : E →L[ℝ] E) j, ‖K (b j)‖ ≤ ‖K‖ := fun K j => by simpa [nb j] using K.le_opNorm (b j)
  have in2 : ∀ w : E, ‖((0 : E), w)‖ = ‖w‖ := fun w => by
    rw [Prod.norm_mk, norm_zero]; exact max_eq_right (norm_nonneg w)
  have e1 : ∀ j, |Q (0, proj u (K (b j))) (0, proj u (K (b j))) - Q (0, proj u (K' (b j))) (0, proj u (K' (b j)))| ≤
      M * (2 * A) * ‖K - K'‖ := fun j => by
    have k1 : ((0 : E), proj u (K (b j))) = (0, proj u ((K - K') (b j))) + (0, proj u (K' (b j))) := by
      refine Prod.ext (by simp) ?_
      change proj u (K (b j)) = proj u (K (b j) - K' (b j)) + proj u (K' (b j))
      rw [← proj_add]; congr 1; abel
    have k2 : Q (0, proj u (K (b j))) (0, proj u (K (b j))) - Q (0, proj u (K' (b j))) (0, proj u (K' (b j))) =
        Q (0, proj u ((K - K') (b j))) (0, proj u (K (b j))) +
          Q (0, proj u (K' (b j))) (0, proj u ((K - K') (b j))) := by
      conv_lhs => rw [k1]
      conv_rhs => rw [k1]
      rw [Q.map_add₂]; simp only [map_add]; ring
    have op : ∀ a b : E, |Q (0, a) (0, b)| ≤ M * ‖a‖ * ‖b‖ := fun a b => by
      have := oQ (0, a) (0, b)
      rwa [in2, in2] at this
    have a1 := (norm_proj_le nu ((K - K') (b j))).trans (kb (K - K') j)
    have a2 := (norm_proj_le nu (K (b j))).trans ((kb K j).trans hK)
    have a3 := (norm_proj_le nu (K' (b j))).trans ((kb K' j).trans hK')
    rw [k2]
    calc _ ≤ M * ‖K - K'‖ * A + M * A * ‖K - K'‖ := (abs_add_le _ _).trans (by
          gcongr
          · exact (op _ _).trans (by gcongr)
          · exact (op _ _).trans (by gcongr))
      _ = _ := by ring
  have e2 : ∀ j, ‖quad lam u (K (b j)) - quad lam u (K' (b j))‖ ≤ (1 / 2 + |lam|) * (2 * A) * ‖K - K'‖ := fun j => by
    refine (quad_sub_le lam nu _ _).trans ?_
    have a1 : ‖K (b j) - K' (b j)‖ ≤ ‖K - K'‖ := kb (K - K') j
    have a2 := (kb K j).trans hK
    have a3 := (kb K' j).trans hK'
    calc _ ≤ (1 / 2 + |lam|) * ‖K - K'‖ * (A + A) := by gcongr
      _ = _ := by ring
  have e3 : ((u, c • proj u S + (c * τ) ^ 2 • ∑ j, quad lam u (K (b j))) : E × E) -
      (u, c • proj u S' + (c * τ) ^ 2 • ∑ j, quad lam u (K' (b j))) =
      (0, c • proj u (S - S') + (c * τ) ^ 2 • ∑ j, (quad lam u (K (b j)) - quad lam u (K' (b j)))) := by
    refine Prod.ext (by simp) ?_
    have : proj u (S - S') = proj u S - proj u S' := by
      rw [sub_eq_add_neg, proj_add, ← neg_one_smul ℝ S', proj_smul]; module
    simp only [Prod.snd_sub, sum_sub_distrib, this]; module
  have e4 : genF lam c τ S K f (up z) - genF lam c τ S' K' f (up z) =
      D (0, c • proj u (S - S') + (c * τ) ^ 2 • ∑ j, (quad lam u (K (b j)) - quad lam u (K' (b j)))) +
      (c * τ) ^ 2 / 2 * ∑ j, (Q (0, proj u (K (b j))) (0, proj u (K (b j))) -
        Q (0, proj u (K' (b j))) (0, proj u (K' (b j)))) := by
    rw [← e3, map_sub, sum_sub_distrib, genF, genF, ← hD, ← hQ, show (up z).2 = u from hu.symm]
    ring
  have e5 : ‖c • proj u (S - S') + (c * τ) ^ 2 • ∑ j, (quad lam u (K (b j)) - quad lam u (K' (b j)))‖ ≤
      |c| * ‖S - S'‖ + (c * τ) ^ 2 * (n * ((1 / 2 + |lam|) * (2 * A) * ‖K - K'‖)) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _)]
    gcongr
    · exact norm_proj_le nu _
    · refine (norm_sum_le _ _).trans ((sum_le_sum fun j _ => e2 j).trans (le_of_eq ?_))
      rw [sum_const, card_univ, nsmul_eq_mul, hn]
  have e6 : |∑ j, (Q (0, proj u (K (b j))) (0, proj u (K (b j))) -
        Q (0, proj u (K' (b j))) (0, proj u (K' (b j))))| ≤ n * (M * (2 * A) * ‖K - K'‖) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => e1 j).trans (le_of_eq ?_))
    rw [sum_const, card_univ, nsmul_eq_mul, hn]
  rw [e4]
  calc _ ≤ M * (|c| * ‖S - S'‖ + (c * τ) ^ 2 * (n * ((1 / 2 + |lam|) * (2 * A) * ‖K - K'‖))) +
        (c * τ) ^ 2 / 2 * (n * (M * (2 * A) * ‖K - K'‖)) := by
        refine (abs_add_le _ _).trans ?_
        gcongr
        · rw [← Real.norm_eq_abs]
          refine (D.le_opNorm _).trans ?_
          rw [in2]; gcongr
        · rw [abs_mul, abs_of_nonneg (by positivity)]; gcongr
    _ ≤ _ := by
        have p1 : 0 ≤ |c| * ‖K - K'‖ := by positivity
        have p2 : 0 ≤ (c * τ) ^ 2 * (n * ((1 / 2 + |lam|) * (2 * A) * ‖S - S'‖)) := by positivity
        have p3 : 0 ≤ (c * τ) ^ 2 / 2 * (n * ((2 * A) * ‖S - S'‖)) := by positivity
        have := mul_nonneg M0 p1
        have := mul_nonneg M0 p2
        have := mul_nonneg M0 p3
        nlinarith

/-! ### The limit `h → 0` -/

/-- The averaged step `F_h f`. -/
noncomputable def avgG (κ : E → Dir E → Dir E) (S : E × E → E) (K : E × E → E →L[ℝ] E) (c τ h : ℝ) (f : E × E → ℝ)
    (z : Phase E) : ℝ := ∫ ζ, f (up (stepG κ S K c τ h z ζ)) ∂stdGaussian E

/-- The generator of the limit when score and noise matrix depend on the phase point. -/
noncomputable def genG (lam c τ : ℝ) (S : E × E → E) (K : E × E → E →L[ℝ] E) (f : E × E → ℝ) (z : E × E) : ℝ :=
  genF lam c τ (S z) (K z) f z

/-- The averaged step `F_h f` with score `s(x)` and noise matrix `K(x)`. -/
noncomputable def avg (κ : E → Dir E → Dir E) (s : E → E) (K : E → E →L[ℝ] E) (c τ h : ℝ) (f : E × E → ℝ)
    (z : Phase E) : ℝ := ∫ ζ, f (up (step κ s K c τ h z ζ)) ∂stdGaussian E

/-- The generator `𝓛` of the limit, with score `s(x)` and noise matrix `K(x)`. -/
noncomputable def gen (lam c τ : ℝ) (s : E → E) (K : E → E →L[ℝ] E) (f : E × E → ℝ) (z : E × E) : ℝ :=
  genF lam c τ (s z.1) (K z.1) f z

omit [MeasurableSpace E] [BorelSpace E] in
theorem genG_zero (lam c τ : ℝ) (S : E × E → E) (K : E × E → E →L[ℝ] E) {f : E × E → ℝ} {z : E × E}
    (hz : z ∉ tsupport f) : genG lam c τ S K f z = 0 := by
  have h1 : fderiv ℝ f z = 0 := fderiv_of_notMem_tsupport ℝ hz
  have h2 : fderiv ℝ (fderiv ℝ f) z = 0 := fderiv_of_notMem_tsupport ℝ fun h => hz (tsupport_fderiv_subset ℝ h)
  simp [genG, genF, h1, h2]

omit [MeasurableSpace E] [BorelSpace E] in
theorem gen_zero (lam c τ : ℝ) (s : E → E) (K : E → E →L[ℝ] E) {f : E × E → ℝ} {z : E × E} (hz : z ∉ tsupport f) :
    gen lam c τ s K f z = 0 := genG_zero lam c τ (fun p => s p.1) (fun p => K p.1) hz

/-- The limit of the generator, for a score and a noise matrix that depend continuously on the phase point. -/
theorem generator_limitG {lam : ℝ} {κ : E → Dir E → Dir E} (mκ : Measurable fun p : E × Dir E => κ p.1 p.2)
    (hκ : IsShear lam κ) {S : E × E → E} {K : E × E → E →L[ℝ] E} (hs : Continuous S) (hK : Continuous K) (c τ : ℝ)
    {f : E × E → ℝ} (hf : ContDiff ℝ 3 f) (cf : HasCompactSupport f) :
    TendstoUniformly (fun (h : ℝ) (z : Phase E) => (avgG κ S K c τ h f z - f (up z)) / h)
      (fun z => genG lam c τ S K f (up z)) (𝓝[>] 0) := by
  obtain ⟨M, T⟩ := tst_of_compact hf cf
  have M0 := T.nn
  obtain ⟨R, hR⟩ := cf.isCompact.isBounded.subset_closedBall (0 : E × E)
  have cB : IsCompact (Metric.closedBall (0 : E × E) (|R| + 2)) := isCompact_closedBall _ _
  obtain ⟨A1, hA1⟩ := cB.exists_bound_of_continuousOn hs.continuousOn
  obtain ⟨A2, hA2⟩ := cB.exists_bound_of_continuousOn hK.continuousOn
  obtain ⟨A, hA⟩ : ∃ A, A = |A1| + |A2| := ⟨_, rfl⟩
  have A0 : 0 ≤ A := by rw [hA]; positivity
  have bs : ∀ y ∈ Metric.closedBall (0 : E × E) (|R| + 2), ‖S y‖ ≤ A := fun y hy =>
    (hA1 y hy).trans (by rw [hA]; linarith [le_abs_self A1, abs_nonneg A2])
  have bK : ∀ y ∈ Metric.closedBall (0 : E × E) (|R| + 2), ‖K y‖ ≤ A := fun y hy =>
    (hA2 y hy).trans (by rw [hA]; linarith [le_abs_self A2, abs_nonneg A1])
  obtain ⟨B, B0, hB⟩ := frozen_bound mκ hκ c τ A0
  obtain ⟨G, G0, hG⟩ := genF_sub_le (E := E) lam c τ A0
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨ε₁, hε₁⟩ : ∃ ε₁, ε₁ = ε / (4 * (M * G + 1)) := ⟨_, rfl⟩
  have pMG : 0 < M * G + 1 := by positivity
  have ε₁0 : 0 < ε₁ := by rw [hε₁]; positivity
  have ε₁b : M * G * (ε₁ + ε₁) ≤ ε / 2 := by
    have h1 : (M * G + 1) * (ε₁ + ε₁) = ε / 2 := by rw [hε₁]; field_simp; ring
    nlinarith
  obtain ⟨δ1, d1, hδ1⟩ := Metric.uniformContinuousOn_iff.mp (cB.uniformContinuousOn_of_continuous hs.continuousOn) ε₁ ε₁0
  obtain ⟨δ2, d2, hδ2⟩ := Metric.uniformContinuousOn_iff.mp (cB.uniformContinuousOn_of_continuous hK.continuousOn) ε₁ ε₁0
  have lim : Tendsto (fun h : ℝ => M * B * √h) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun h : ℝ => M * B * √h) (𝓝 0) (𝓝 (M * B * √0)) := by
      exact ((Real.continuous_sqrt.const_mul (M * B)).tendsto 0)
    rw [Real.sqrt_zero, mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  filter_upwards [lim.eventually (gt_mem_nhds (half_pos hε)), self_mem_nhdsWithin,
    nhdsWithin_le_nhds (gt_mem_nhds d1), nhdsWithin_le_nhds (gt_mem_nhds d2),
    nhdsWithin_le_nhds (gt_mem_nhds (zero_lt_one' ℝ))] with h l1 h0 h1 h2 h3 z
  have h0' : 0 < h := h0
  have nz : ‖(z.2 : E)‖ = 1 := norm_dir z.2
  rcases le_or_gt ‖z.1‖ (R + 1) with hx | hx
  · -- the midpoint stays in the ball
    obtain ⟨y, hy⟩ : ∃ y : E × E, y = (z.1 + (h / 2) • (z.2 : E), (z.2 : E)) := ⟨_, rfl⟩
    have dy : ‖y - up z‖ = h / 2 := by
      have : y - up z = ((h / 2) • (z.2 : E), 0) := by
        rw [hy, up]; refine Prod.ext ?_ ?_
        · simp
        · simp
      rw [this, Prod.norm_mk, norm_zero, norm_smul, nz, Real.norm_of_nonneg (by positivity), mul_one]
      exact max_eq_left (by positivity)
    have xB : up z ∈ Metric.closedBall (0 : E × E) (|R| + 2) := by
      rw [mem_closedBall_zero_iff, up, Prod.norm_mk, nz]
      exact max_le (by linarith [le_abs_self R]) (by linarith [abs_nonneg R])
    have yB : y ∈ Metric.closedBall (0 : E × E) (|R| + 2) := by
      rw [mem_closedBall_zero_iff, hy, Prod.norm_mk, nz]
      have : ‖z.1 + (h / 2) • (z.2 : E)‖ ≤ ‖z.1‖ + h / 2 := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, nz, Real.norm_of_nonneg (by positivity), mul_one]
      exact max_le (by linarith [le_abs_self R]) (by linarith [abs_nonneg R])
    have dxy : dist y (up z) = h / 2 := by rw [dist_eq_norm, dy]
    have b1 := hB f M T (S y) (K y) (bs y yB) (bK y yB) h h0'.le h3.le z
    have b2 := hG f M T (S y) (S (up z)) (K y) (K (up z)) (bK y yB) (bK _ xB) z
    have b3 : ‖S y - S (up z)‖ ≤ ε₁ := by
      rw [← dist_eq_norm]; exact (hδ1 y yB _ xB (by rw [dxy]; linarith)).le
    have b4 : ‖K y - K (up z)‖ ≤ ε₁ := by
      rw [← dist_eq_norm]; exact (hδ2 y yB _ xB (by rw [dxy]; linarith)).le
    have ea : avgG κ S K c τ h f z = ∫ ζ, f (up (stepF κ (S y) (K y) c τ h z ζ)) ∂stdGaussian E := by
      rw [avgG, hy]; rfl
    rw [← ea] at b1
    have b5 : |(avgG κ S K c τ h f z - f (up z)) / h - genF lam c τ (S y) (K y) f (up z)| ≤ M * B * √h := by
      have e : (avgG κ S K c τ h f z - f (up z)) / h - genF lam c τ (S y) (K y) f (up z) =
          (avgG κ S K c τ h f z - f (up z) - h * genF lam c τ (S y) (K y) f (up z)) / h := by
        field_simp
      rw [e, abs_div, abs_of_pos h0', div_le_iff₀ h0']
      exact b1.trans (le_of_eq (by ring))
    have b6 : |genF lam c τ (S y) (K y) f (up z) - genG lam c τ S K f (up z)| ≤ ε / 2 := by
      refine (le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add b3 b4) (by positivity))).trans ε₁b
      exact b2
    rw [dist_comm, Real.dist_eq]
    calc _ = |((avgG κ S K c τ h f z - f (up z)) / h - genF lam c τ (S y) (K y) f (up z)) +
          (genF lam c τ (S y) (K y) f (up z) - genG lam c τ S K f (up z))| := by congr 1; ring
      _ ≤ M * B * √h + ε / 2 := (abs_add_le _ _).trans (add_le_add b5 b6)
      _ < ε := by linarith
  · -- the step stays outside the support
    have out : ∀ w : E × E, R < ‖w.1‖ → w ∉ tsupport f := fun w hw h => by
      have := mem_closedBall_zero_iff.mp (hR h)
      linarith [norm_fst_le w]
    have o1 : up z ∉ tsupport f := out _ (by change R < ‖z.1‖; linarith)
    have o2 : ∀ ζ, f (up (stepG κ S K c τ h z ζ)) = 0 := fun ζ => by
      refine image_eq_zero_of_notMem_tsupport (out _ ?_)
      have := (stepF_move κ (S (z.1 + (h / 2) • (z.2 : E), (z.2 : E))) (K (z.1 + (h / 2) • (z.2 : E), (z.2 : E))) c τ
        h0'.le z ζ).1
      have h5 : ‖z.1‖ ≤ ‖(stepG κ S K c τ h z ζ).1‖ + ‖(stepG κ S K c τ h z ζ).1 - z.1‖ := by
        have := norm_sub_le (stepG κ S K c τ h z ζ).1 ((stepG κ S K c τ h z ζ).1 - z.1)
        rwa [sub_sub_cancel] at this
      change R < ‖(stepG κ S K c τ h z ζ).1‖
      have h6 : ‖(stepG κ S K c τ h z ζ).1 - z.1‖ ≤ h := this
      linarith
    rw [genG_zero lam c τ S K o1, avgG, image_eq_zero_of_notMem_tsupport o1]
    simp only [o2, integral_zero, sub_zero, zero_div, dist_self]
    exact hε

/-- `thm:aniso`, the limit of the generator: `(F_h f - f) / h → 𝓛 f` uniformly on phase space, for every
kick of shear `λ`, every continuous score, every continuous noise matrix and every `f ∈ C³` with compact
support. -/
theorem generator_limit {lam : ℝ} {κ : E → Dir E → Dir E} (mκ : Measurable fun p : E × Dir E => κ p.1 p.2)
    (hκ : IsShear lam κ) {s : E → E} {K : E → E →L[ℝ] E} (hs : Continuous s) (hK : Continuous K) (c τ : ℝ)
    {f : E × E → ℝ} (hf : ContDiff ℝ 3 f) (cf : HasCompactSupport f) :
    TendstoUniformly (fun (h : ℝ) (z : Phase E) => (avg κ s K c τ h f z - f (up z)) / h)
      (fun z => gen lam c τ s K f (up z)) (𝓝[>] 0) :=
  generator_limitG mκ hκ (hs.comp continuous_fst) (hK.comp continuous_fst) c τ hf cf

end step

end RTS.AnisoGenerator
