import RTS.Optimality.BoundAttained.NearTargetsAverages
import RTS.Optimality.BoundAttained.NearTargetsMean
import RTS.Optimality.PositionCovariance.PositionCovAverages
import RTS.Optimality.PositionCovariance.PositionCovCost

/-!
# The mean squared error at all targets near a given one (paper: `thm:optimal`)

The kernels `k t e` have the properties `LamDefs.KitP` with the generator `genM s G` at the target `π ∝ exp (-U)` and the shift `p = ∇ψ` of the score.
* `core`: with `T = n h`, `m = T / a` and `|t| ≤ c / √m` the mean squared error of the average of `f` as an estimate of `E_{π_t} f` is at most
  `(2 E [∇_v φ · G ∇_v φ] / a + ε) / m`, for a small step `h`, a long time `T` and a small `T h²`.
* `high`: `E [∇_v φ · Σ ∇_v φ] ≤ val U f Σ⁻¹ + ε` for the friction matrix `γn Σ(x)` with `γn ≥ Γ(ε)`.
* `regime`, `finish`: the elementary estimates. `start`: the mean of the weight at the start.
The module `LamUp` applies them to the algorithm with normal errors.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.LamUpCore

open StepExpansion StepSplitting ExplGrad GrowWeight HypoBoch DuoMatrix InfoValue OptField LamDefs TavgChain CutSharp
open GrowExpand (Nz)
open ExplSize (quadN)
open OverDeriv (Cx)
open MinibatchInstances (test_swap)
open ReversibleChain (Chain)

universe w

/-- **The regime.** Let `m = T / a`. If `1/T` and `T h²` are at most `σ⁴` and `τ √m ≤ c`, then the error terms of `LamKit.main` are at most a multiple of
`σ / √m`. -/
theorem regime {T a h c σ τ : ℝ} (T0 : 0 < T) (a0 : 0 < a) (h0 : 0 < h) (c0 : 0 ≤ c) (σ0 : 0 < σ) (σ1 : σ ≤ 1) (k₁ : 1 ≤ σ ^ 4 * T)
    (k₂ : T * h ^ 2 ≤ σ ^ 4) (τ0 : 0 ≤ τ) (hτ : τ ≤ c / √(T / a)) :
    τ ≤ c * √a * σ ∧ √(T / a) * τ ≤ c ∧
      √(T / a) * (1 / T + h + τ ^ 2 + τ / √T + √(τ / T)) ≤ (2 / √a + c ^ 2 * √a + c + √(c * √a) / √a) * σ := by
  obtain ⟨w, hw⟩ : ∃ w, w = √T := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = √a := ⟨_, rfl⟩
  have w0 : 0 < w := by rw [hw]; positivity
  have b0 : 0 < b := by rw [hb]; positivity
  have w2 : T = w ^ 2 := by rw [hw, sq_sqrt T0.le]
  have e1 : √(T / a) = w / b := by rw [sqrt_div T0.le, ← hw, ← hb]
  have e2 : √(τ / T) = √τ / w := by rw [sqrt_div τ0, ← hw]
  have σ2 : σ ^ 2 ≤ σ := by nlinarith
  rw [e1] at hτ ⊢
  rw [e2, ← hw, ← hb]
  rw [w2] at k₁ k₂ ⊢
  have f1 : 1 / w ≤ σ ^ 2 := by
    rw [div_le_iff₀ w0]
    by_contra n
    push Not at n
    have : (σ ^ 2 * w) ^ 2 < 1 := pow_lt_one₀ (by positivity) n (by norm_num)
    nlinarith
  have f2 : w * h ≤ σ ^ 2 := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) (two_ne_zero)).mp ?_
    calc (w * h) ^ 2 = w ^ 2 * h ^ 2 := by ring
      _ ≤ σ ^ 4 := k₂
      _ = _ := by ring
  have t1 : τ ≤ c * b * σ ^ 2 := by
    calc τ ≤ c / (w / b) := hτ
      _ = c * b * (1 / w) := by field_simp
      _ ≤ _ := by gcongr
  have t2 : w / b * τ ≤ c := by
    calc w / b * τ ≤ w / b * (c / (w / b)) := by gcongr
      _ = c := by field_simp
  refine ⟨t1.trans (by gcongr), t2, ?_⟩
  have s1 : √τ ≤ √(c * b) * σ := by
    calc √τ ≤ √(c * b * σ ^ 2) := sqrt_le_sqrt t1
      _ = _ := by rw [sqrt_mul (by positivity), sqrt_sq σ0.le]
  have q1 : w / b * (1 / w ^ 2) ≤ 1 / b * σ := by
    calc _ = 1 / b * (1 / w) := by field_simp
      _ ≤ 1 / b * σ := by gcongr; exact f1.trans σ2
  have q2 : w / b * h ≤ 1 / b * σ := by
    calc _ = 1 / b * (w * h) := by ring
      _ ≤ 1 / b * σ := by gcongr; exact f2.trans σ2
  have q3 : w / b * τ ^ 2 ≤ c ^ 2 * b * σ := by
    calc _ = w / b * τ * τ := by ring
      _ ≤ c * (c * b * σ ^ 2) := by gcongr
      _ = c ^ 2 * b * σ ^ 2 := by ring
      _ ≤ _ := by gcongr
  have q4 : w / b * (τ / w) ≤ c * σ := by
    calc _ = τ / b := by field_simp
      _ ≤ c * b * σ ^ 2 / b := by gcongr
      _ = c * σ ^ 2 := by field_simp
      _ ≤ _ := by gcongr
  have q5 : w / b * (√τ / w) ≤ √(c * b) / b * σ := by
    calc _ = √τ / b := by field_simp
      _ ≤ √(c * b) * σ / b := by gcongr
      _ = _ := by ring
  calc _ = w / b * (1 / w ^ 2) + w / b * h + w / b * τ ^ 2 + w / b * (τ / w) + w / b * (√τ / w) := by ring
    _ ≤ 1 / b * σ + 1 / b * σ + c ^ 2 * b * σ + c * σ + √(c * b) / b * σ := by gcongr
    _ = _ := by ring

/-- From the norm to the square. -/
theorem finish {x y r ε : ℝ} (x0 : 0 ≤ x) (y0 : 0 ≤ y) (h : x ≤ √y + r) (r0 : 0 ≤ r) (r1 : r ≤ 1) (r2 : r * (2 * √y + 1) ≤ ε) : x ^ 2 ≤ y + ε := by
  have s := sqrt_nonneg y
  calc x ^ 2 ≤ (√y + r) ^ 2 := by gcongr
    _ = √y ^ 2 + (2 * √y * r + r * r) := by ring
    _ ≤ y + (2 * √y * r + r * 1) := by rw [sq_sqrt y0]; gcongr
    _ ≤ _ := by linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {U f ψ : E → ℝ} {s : E → E} {S P G : E → E →L[ℝ] E} {g₀ Λ : ℝ}

/-- **The leading term for a large friction.** For the friction matrix `γn Σ(x)` with `γn ≥ Γ(ε)` the mean of `∇_v φ · Σ ∇_v φ` is at most
`val U f Σ⁻¹ + ε`. -/
theorem high (T : Target U s) (C : Cov S P g₀ Λ) (hf : Cx f) {ε : ℝ} (ε0 : 0 < ε) : ∃ Γ : ℝ, 0 < Γ ∧ ∀ γn : ℝ, Γ ≤ γn → ∀ φ, Test (Nz : E × E → ℝ) {0} φ →
    (∀ z, genM s (fun x => γn • S x) φ z = f z.1 - ∫ y, f y ∂volume.tilted fun x => -U x) →
    ∫ z, ⟪gv φ z, S z.1 (gv φ z)⟫ ∂(volume.tilted fun x => -U x).prod (stdGaussian E) ≤ val U f P + ε := by
  have g0 := C.g0
  have V0 := (quadN (E := E)).nonneg
  obtain ⟨X, sX, l, hX⟩ := field T C hf (half_pos ε0)
  obtain ⟨b, hb⟩ : ∃ b, b = ∫ x, ∑ i, ‖fderiv ℝ X x (stdOrthonormalBasis ℝ E i)‖ ^ 2 ∂volume.tilted fun x => -U x := ⟨_, rfl⟩
  have b0 : 0 ≤ b := by rw [hb]; exact integral_nonneg fun x => by positivity
  refine ⟨√(2 * b / (g₀ * ε)) + 1, by positivity, fun γn hγ φ t e => ?_⟩
  have G0 : 0 < γn := lt_of_lt_of_le (by positivity) hγ
  have G2 : 2 * b / (g₀ * ε) ≤ γn ^ 2 := by
    have a : √(2 * b / (g₀ * ε)) ≤ γn := by linarith
    calc 2 * b / (g₀ * ε) = √(2 * b / (g₀ * ε)) ^ 2 := (sq_sqrt (by positivity)).symm
      _ ≤ γn ^ 2 := by gcongr
  have fe : ∀ x a, (γn • S x) a = γn • S x a := fun x a => rfl
  have hi := CovaCost.high quadN T.prd T.scs (per T) (CovaCost.SC_bd V0 (C.bS.smul γn))
    (fun x a b => by rw [fe, fe, inner_smul_right, inner_smul_right, C.sym]) (by positivity : 0 < γn * g₀)
    (fun x a => by rw [fe, inner_smul_right, mul_assoc]; exact mul_le_mul_of_nonneg_left (C.lo x a) G0.le) t e (test_cx hf).1 sX
    (fun g hg x => by rw [Set.mem_singleton_iff.mp hg, add_zero]) l
  rw [← hb] at hi
  simp only [fe, inner_smul_right, integral_const_mul] at hi
  have small : (γn * g₀)⁻¹ * b ≤ γn * (ε / 2) := by
    rw [inv_mul_le_iff₀ (by positivity)]
    have := (div_le_iff₀ (by positivity)).mp G2
    linarith
  refine le_of_mul_le_mul_left ?_ G0
  have := mul_le_mul_of_nonneg_left hX G0.le
  linarith

variable {V : E × E → ℝ} {k : ℝ → ℝ → Kernel (E × E) (E × E)} {p : E → E} {ρ : Measure (E × E)} {L : (E × E → ℝ) → E × E → ℝ} {e₀ d : ℝ} {j : ℕ}
  {p₀ : Measure (E × E)}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- **The start.** An exponential moment of `|z|²` bounds the means of the weights for all steps. -/
theorem start [IsProbabilityMeasure p₀] (V0 : ∀ z, 0 ≤ V z) (q1 : ∀ z, V z ≤ d * (1 + ‖z‖ ^ 2)) {θ θ' : ℝ} (θ0 : 0 < θ) (hθ : θ * d ≤ θ') (θ'0 : 0 < θ')
    (hp₀ : ∫⁻ z, ENNReal.ofReal (exp (θ' * ‖z‖ ^ 2)) ∂p₀ < ⊤) :
    ∃ B₀ : ℝ, 1 ≤ B₀ ∧ ∀ h, 0 < h → ∫⁻ z, ENNReal.ofReal (wt θ h (V z)) ∂p₀ ≤ ENNReal.ofReal B₀ := by
  obtain ⟨I, hI⟩ : ∃ I, I = ∫⁻ z, ENNReal.ofReal (exp (θ' * ‖z‖ ^ 2)) ∂p₀ := ⟨_, rfl⟩
  rw [← hI] at hp₀
  refine ⟨max 1 (exp θ' * I.toReal), le_max_left _ _, fun h h0 => ?_⟩
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  rw [ENNReal.ofReal_mul (exp_pos _).le, ENNReal.ofReal_toReal hp₀.ne, hI, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z => ?_
  rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
  refine ENNReal.ofReal_le_ofReal ((wt_le_exp h0 θ0.le (V0 z)).trans (exp_le_exp.mpr ?_))
  calc θ * V z ≤ θ * (d * (1 + ‖z‖ ^ 2)) := mul_le_mul_of_nonneg_left (q1 z) θ0.le
    _ = θ * d * (1 + ‖z‖ ^ 2) := by ring
    _ ≤ θ' * (1 + ‖z‖ ^ 2) := mul_le_mul_of_nonneg_right hθ (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
/-- **The mean squared error at all targets near a given one.** Let `m = n h / a`. For a small step `h`, a long time `n h` and a small `n h³` the
average of `f` along the chain at the target `π_t` with `|t| ≤ c / √m` estimates `E_{π_t} f` with a mean squared error of at most
`(2 E [∇_v φ · G ∇_v φ] / a + ε) / m`, where `φ` solves the kinetic Poisson equation at `π` with the friction matrix `G(x)`. -/
theorem core (T : Target U s) (hf : Cx f) {q : ℕ} {A₀ : ℝ} (hp : ∀ x, |f x| ≤ A₀ * (1 + ‖x‖ ^ 2) ^ q) (hψ : CS ψ) (bG : BD G)
    (pos : ∀ x b, 0 ≤ ⟪b, G x b⟫) (d0 : 0 < d) (q1 : ∀ z, V z ≤ d * (1 + ‖z‖ ^ 2)) (q2 : ∀ z, ‖z‖ ^ 2 ≤ d * (1 + V z))
    (K : KitP V ((volume.tilted fun x => -U x).prod (stdGaussian E)) k (genM s G) (gradient ψ) e₀ 2) {φ : E × E → ℝ}
    (tφ : Test (Nz : E × E → ℝ) {0} φ) (eφ : ∀ z, genM s G φ z = f z.1 - ∫ y, f y ∂volume.tilted fun x => -U x) [IsProbabilityMeasure p₀]
    (hp₀ : ∃ θ, 0 < θ ∧ ∫⁻ z, ENNReal.ofReal (exp (θ * ‖z‖ ^ 2)) ∂p₀ < ⊤) {a c ε : ℝ} (a0 : 0 < a) (c0 : 0 ≤ c) (ε0 : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < h → h ≤ δ → ∀ n : ℕ, 0 < n → 1 ≤ δ * (n * h) → n * h * h ^ 2 ≤ δ → ∀ t, |t| ≤ c / √(n * h / a) →
      ∀ {Ω : Type w} {m0 : MeasurableSpace Ω} (Q : Measure Ω) [IsProbabilityMeasure Q] (ℱ : Filtration ℕ m0) (z : ℕ → Ω → E × E),
        Chain Q ℱ (k t (√h)) p₀ z → MemLp (fun o => (∑ i ∈ range n, f (z (i + 1) o).1) / n) 2 Q ∧
        n * h / a * ∫ o, ((∑ i ∈ range n, f (z (i + 1) o).1) / n - ∫ y, f y ∂volume.tilted fun x => -(U x + t * ψ x)) ^ 2 ∂Q ≤
          2 * (∫ z, ⟪gv φ z, G z.1 (gv φ z)⟫ ∂(volume.tilted fun x => -U x).prod (stdGaussian E)) / a + ε := by
  have V0 := K.V0
  have N0 : ∀ z : E × E, 0 ≤ Nz z := (quadN (E := E)).nonneg
  have pr := T.prob
  -- the functions of the theorem on averages
  have tφ' : Test V {0} φ := test_swap d0 q2 tφ
  have sv := SC_gv V0 tφ'.1
  have tΘ : Test V {0} fun z => 2 * ⟪gv φ z, G z.1 (gv φ z)⟫ :=
    ⟨(SC_inner V0 sv (SC.app (CovaCost.SC_bd V0 bG) sv)).smul 2,
      fun g hg z => by rw [Set.mem_singleton_iff.mp hg, show ((0 : E), (0 : E)) = 0 from rfl, add_zero]⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ∫ z, 2 * ⟪gv φ z, G z.1 (gv φ z)⟫ ∂(volume.tilted fun x => -U x).prod (stdGaussian E) := ⟨_, rfl⟩
  have Z0 : 0 ≤ Z := by
    rw [hZ]; exact integral_nonneg fun z => by have := pos z.1 (gv φ z); positivity
  have A00 : 0 ≤ A₀ := by
    have := (abs_nonneg _).trans (hp 0)
    simpa using this
  have hp' : ∀ z : E × E, |f z.1| ≤ A₀ * (1 + ‖z‖ ^ 2) ^ q := fun z => (hp z.1).trans (by gcongr; exact norm_fst_le z)
  obtain ⟨F, hF⟩ : ∃ F, F = ∫ y, f y ∂volume.tilted fun x => -U x := ⟨_, rfl⟩
  rw [← hF] at eφ
  obtain ⟨F0, gr⟩ := StrnSpace.grow_swap (N := fun z : E × E => ‖z‖ ^ 2) (f := fun z : E × E => f z.1) (fun z => by positivity) V0 d0 q2 hp' F
  obtain ⟨θ₁, θ₁0, H⟩ := LamKit.main.{w} K tφ' tΘ (fun z => CovaStep.genM_sq V0 tφ'.1 s G z) (hZ ▸ Z0) F0 fun z => by rw [eφ]; exact gr z
  have cH := LamLocal.mean_Hp T hf (CovaCost.SC_bd N0 bG) tφ eφ hψ
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = cov[f, ψ; volume.tilted fun x => -U x] := ⟨_, rfl⟩
  rw [cH, ← hκ, ← hZ] at H
  -- the start
  obtain ⟨θ', θ'0, hθ'⟩ := hp₀
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = min θ₁ (θ' / d) := ⟨_, rfl⟩
  have θ0 : 0 < θ := by rw [hθ]; positivity
  have θd : θ * d ≤ θ' := by
    have : θ ≤ θ' / d := by rw [hθ]; exact min_le_right _ _
    exact (le_div_iff₀ d0).mp this
  obtain ⟨B₀, B1, hB⟩ := start V0 q1 θ0 θd θ'0 hθ'
  obtain ⟨e₂, e20, e21, D, D0, J⟩ := H θ θ0 (by rw [hθ]; exact min_le_left _ _)
  -- the small numbers
  obtain ⟨r, hr⟩ : ∃ r, r = min 1 (ε / (2 * √(Z / a) + 1)) := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr]; positivity
  have r1 : r ≤ 1 := by rw [hr]; exact min_le_left _ _
  have r2 : r * (2 * √(Z / a) + 1) ≤ ε := by
    rw [← le_div_iff₀ (by positivity), hr]; exact min_le_right _ _
  obtain ⟨η, hη⟩ : ∃ η, η = r / (2 * (c + 1)) := ⟨_, rfl⟩
  have η0 : 0 < η := by rw [hη]; positivity
  have η1 : η * c ≤ r / 2 := by
    calc η * c ≤ η * (c + 1) := by gcongr; linarith
      _ = r / 2 := by rw [hη]; field_simp
  obtain ⟨τ, τ0, near⟩ := LamLocal.mean_near T hf hψ η0
  rw [← hκ, ← hF] at near
  obtain ⟨c', hc'⟩ : ∃ c', c' = 2 / √a + c ^ 2 * √a + c + √(c * √a) / √a := ⟨_, rfl⟩
  have c'0 : 0 ≤ c' := by rw [hc']; positivity
  obtain ⟨M, hM⟩ : ∃ M, M = D * B₀ * c' := ⟨_, rfl⟩
  have B00 : 0 ≤ B₀ := by linarith
  have M0 : 0 ≤ M := by rw [hM]; positivity
  have ca : 0 ≤ c * √a := by positivity
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = min (min 1 e₂) (min (min 1 τ / (c * √a + 1)) (r / (2 * (M + 1)))) := ⟨_, rfl⟩
  have σ0 : 0 < σ := by rw [hσ]; positivity
  have σ1 : σ ≤ 1 := by rw [hσ]; exact (min_le_left _ _).trans (min_le_left _ _)
  have σ2 : σ ≤ e₂ := by rw [hσ]; exact (min_le_left _ _).trans (min_le_right _ _)
  have σ3 : c * √a * σ ≤ min 1 τ := by
    have : σ ≤ min 1 τ / (c * √a + 1) := by rw [hσ]; exact (min_le_right _ _).trans (min_le_left _ _)
    have := (le_div_iff₀ (by positivity)).mp this
    nlinarith
  have σ4 : M * σ ≤ r / 2 := by
    have : σ ≤ r / (2 * (M + 1)) := by rw [hσ]; exact (min_le_right _ _).trans (min_le_right _ _)
    have := (le_div_iff₀ (by positivity)).mp this
    nlinarith
  refine ⟨σ ^ 4, by positivity, fun h h0 hh n hn c1 c2 t ht {Ω m0} Q _ ℱ z hc => ?_⟩
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨T', hT'⟩ : ∃ T' : ℝ, T' = n * h := ⟨_, rfl⟩
  have T0 : 0 < T' := by rw [hT']; positivity
  rw [← hT'] at c1 c2 ht ⊢
  obtain ⟨t1, t2, t3⟩ := regime T0 a0 h0 c0 σ0 σ1 c1 c2 (abs_nonneg t) ht
  rw [← hc'] at t3
  have t4 := t1.trans σ3
  have se : √h ≤ e₂ := by
    rw [sqrt_le_left e20.le]
    calc h ≤ σ ^ 4 := hh
      _ = (σ ^ 2) ^ 2 := by ring
      _ ≤ e₂ ^ 2 := by gcongr; nlinarith
  have eh : (√h) ^ 2 = h := sq_sqrt h0.le
  have j1 := J t (t4.trans (min_le_left _ _)) (√h) (sqrt_pos.mpr h0) se Q ℱ z p₀ hc B₀ B1 (hB _ (by positivity)) n hn
  rw [eh, ← hT'] at j1
  have av : ∀ o, (∑ i ∈ range n, genM s G φ (z (i + 1) o)) / n = (∑ i ∈ range n, f (z (i + 1) o).1) / n - F := fun o => by
    simp only [eφ]
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ n0.ne']
  simp only [av] at j1
  obtain ⟨L1, b1⟩ := j1
  have L2 : MemLp (fun o => (∑ i ∈ range n, f (z (i + 1) o).1) / n) 2 Q :=
    (memLp_congr_ae (.of_forall fun o => by simp)).mp (L1.add (memLp_const F))
  refine ⟨L2, ?_⟩
  obtain ⟨Ft, hFt⟩ : ∃ Ft, Ft = ∫ y, f y ∂volume.tilted fun x => -(U x + t * ψ x) := ⟨_, rfl⟩
  have b2 := near t (t4.trans (min_le_right _ _))
  rw [← hFt] at b2 ⊢
  -- the norm of the error
  have L3 : MemLp (fun o => (∑ i ∈ range n, f (z (i + 1) o).1) / n - F + t * κ) 2 Q := L1.add (memLp_const _)
  have b3 : nm Q (fun o => (∑ i ∈ range n, f (z (i + 1) o).1) / n - Ft) ≤
      √(Z / T') + D * (B₀ * (1 / T' + h + t ^ 2 + |t| / √T' + √(|t| / T'))) + η * |t| := by
    have x := LamKitSum.nm_sub L3 (memLp_const (μ := Q) (p := 2) (Ft - F + t * κ))
    rw [nm_const] at x
    refine (le_of_eq (congrArg _ (funext fun o => ?_))).trans (x.trans (add_le_add b1 b2))
    ring
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = √(T' / a) := ⟨_, rfl⟩
  have μ0 : 0 ≤ μ := by rw [hμ]; positivity
  have μ2 : T' / a = μ ^ 2 := by rw [hμ, sq_sqrt (by positivity)]
  rw [← hμ] at t2 t3
  have b4 : μ * nm Q (fun o => (∑ i ∈ range n, f (z (i + 1) o).1) / n - Ft) ≤ √(Z / a) + r := by
    have y1 : μ * √(Z / T') = √(Z / a) := by
      rw [hμ, ← sqrt_mul (by positivity)]; congr 1; field_simp
    rw [sq_abs] at t3
    calc _ ≤ μ * (√(Z / T') + D * (B₀ * (1 / T' + h + t ^ 2 + |t| / √T' + √(|t| / T'))) + η * |t|) := by gcongr
      _ = μ * √(Z / T') + D * B₀ * (μ * (1 / T' + h + t ^ 2 + |t| / √T' + √(|t| / T'))) + η * (μ * |t|) := by ring
      _ ≤ √(Z / a) + D * B₀ * (c' * σ) + η * c := by rw [y1]; gcongr
      _ = √(Z / a) + M * σ + η * c := by rw [hM]; ring
      _ ≤ _ := by linarith
  have b5 := finish (mul_nonneg μ0 (nm_nonneg _ _)) (by positivity) b4 r0.le r1 r2
  rw [mul_pow, nm_sq, ← μ2, hZ, integral_const_mul] at b5
  exact b5

/-- **The speed along the chain** has bounded means, for every start with an exponential moment. -/
theorem speed (d0 : 0 < d) (q1 : ∀ z, V z ≤ d * (1 + ‖z‖ ^ 2)) (q2 : ∀ z, ‖z‖ ^ 2 ≤ d * (1 + V z)) (K : KitP V ρ k L p e₀ j) [IsProbabilityMeasure p₀]
    (hp₀ : ∃ θ, 0 < θ ∧ ∫⁻ z, ENNReal.ofReal (exp (θ * ‖z‖ ^ 2)) ∂p₀ < ⊤) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ h : ℝ, 0 < h → h ≤ δ → ∀ t : ℝ, |t| ≤ 1 → ∀ {Ω : Type w} {m0 : MeasurableSpace Ω} (Q : Measure Ω) [IsProbabilityMeasure Q]
      (ℱ : Filtration ℕ m0) (z : ℕ → Ω → E × E), Chain Q ℱ (k t (√h)) p₀ z → ∀ i, Integrable (fun o => ‖(z i o).2‖) Q ∧ ∫ o, ‖(z i o).2‖ ∂Q ≤ C₁ := by
  obtain ⟨θ₁, θ₁0, H⟩ := LamKit.moment.{w} K
  obtain ⟨θ', θ'0, hθ'⟩ := hp₀
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = min θ₁ (θ' / d) := ⟨_, rfl⟩
  have θ0 : 0 < θ := by rw [hθ]; positivity
  have θd : θ * d ≤ θ' := by
    have : θ ≤ θ' / d := by rw [hθ]; exact min_le_right _ _
    exact (le_div_iff₀ d0).mp this
  obtain ⟨B₀, B1, hB⟩ := start K.V0 q1 θ0 θd θ'0 hθ'
  obtain ⟨e₂, e20, e21, C, C1, J⟩ := H θ θ0 (by rw [hθ]; exact min_le_left _ _)
  refine ⟨e₂ ^ 2, by positivity, 1 + d * (1 + C * B₀), by positivity, fun h h0 hh t ht {Ω m0} Q _ ℱ z hc i => ?_⟩
  have se : √h ≤ e₂ := by rw [sqrt_le_left e20.le]; exact hh
  obtain ⟨iV, bV⟩ := (J t ht (√h) (sqrt_pos.mpr h0) se Q ℱ z p₀ hc B₀ B1 (hB _ (by positivity))).2 i
  have i1 : Integrable (fun o => 1 + d * (1 + V (z i o))) Q := (integrable_const _).add (((integrable_const _).add iV).const_mul d)
  have pt : ∀ o, ‖(z i o).2‖ ≤ 1 + d * (1 + V (z i o)) := fun o => by
    have a := norm_snd_le (z i o)
    have b := q2 (z i o)
    nlinarith [sq_nonneg (‖z i o‖ - 1), norm_nonneg (z i o)]
  have i2 : Integrable (fun o => ‖(z i o).2‖) Q :=
    i1.mono' ((meas hc i).snd.norm).aestronglyMeasurable (.of_forall fun o => by rw [norm_norm]; exact pt o)
  refine ⟨i2, (integral_mono i2 i1 pt).trans ?_⟩
  have i3 : Integrable (fun o => 1 + V (z i o)) Q := (integrable_const _).add iV
  rw [integral_add (integrable_const _) (i3.const_mul d), integral_const_mul, integral_add (integrable_const _) iV]
  simp only [integral_const, probReal_univ, one_smul]
  gcongr

end RTS.LamUpCore
