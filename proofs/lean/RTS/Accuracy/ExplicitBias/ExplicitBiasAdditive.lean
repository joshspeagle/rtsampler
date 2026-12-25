import RTS.Accuracy.ExplicitBias.StationaryBiasExplicit
import RTS.Accuracy.ExplicitBias.AlgorithmBatch
import RTS.Accuracy.Contraction.PositionDependentErrors
import RTS.Accuracy.Contraction.CleanContractionFactor

/-!
# The bias of the algorithm when the errors do not depend on the position (paper: `thm:explicit-bias`, setting of `thm:contraction`(i))

`bias_sq` is `NearBias.bias` for a squared cost. `core` applies it to the twisted distance of `RateMixing`. The final statements are
`additive` for errors of the scores that do not depend on the position and `exact` for the exact gradient. `D` is the dimension.
-/

open Finset Real MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.NearAdd

open AlgoTwo BatchVar RateForm RateTarget RatePair RateEnergy RateKernel RateDrift RateTransport RateMixing RateCut RateBatch RateAlgo RandomStep RefreshExpansion
open NearAvg NearStep NearBias
open ChainStep (mid)

section general

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {β : Type*} [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] {ν : Measure β} [IsProbabilityMeasure ν]
variable {n : β → E → E} {K : β → E → E →L[ℝ] E} {pr : Measure E}
variable {U : E → ℝ} {s : E → E} {Ds : E → E →L[ℝ] E} {m M M₃ h c σ Lx Lv η L ℓ : ℝ} {x₀ : E}

/-- **The bias from a contraction in mean square** with the rate `r`. -/
theorem bias_sq (Q : Pot U s Ds m M M₃ x₀) (hp : pr = volume.tilted fun x => -U x) (N : Btc (fun b => ν.real {b}) n K h η L ℓ)
    (h0 : 0 ≤ h) (hM : M * h ^ 2 ≤ 1 / 2) (hη : h * η ≤ 1) (c0 : 0 ≤ c) (c1 : c ≤ 1) (hσ : σ ^ 2 = 1 - c ^ 2)
    (D1 : (1 : ℝ) ≤ Module.finrank ℝ E) (x0 : 0 ≤ Lx) (v0 : 0 ≤ Lv) {V : (E × E) × (E × E) → ℝ} (mV : Measurable V) {r : ℝ} (r0 : 0 < r) (r1 : r ≤ 1)
    (con : ∀ p, ∫⁻ q, ENNReal.ofReal (V q) ∂rk (ν.prod (stdGaussian E)) (twin (Fs s n K h c σ)) p ≤ ENNReal.ofReal (1 - r) * ENNReal.ofReal (V p))
    (hi : ∀ p, V p ≤ (Lx * ‖mid h p.1 - mid h p.2‖ + Lv * ‖p.1.2 - p.2.2‖) ^ 2) (lo : ∀ p, ‖p.1.1 - p.2.1‖ ^ 2 ≤ V p)
    {μs : Measure (E × E)} [IsProbabilityMeasure μs]
    (lim : ∀ z, ∃ ρ C : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ 0 ≤ C ∧ ∀ j : ℕ, ∃ R ∈ Cpl μs ((rk (ν.prod (stdGaussian E)) (Fs s n K h c σ) ^ j :
      Kernel (E × E) (E × E)) z), ∫⁻ p, ENNReal.ofReal (‖p.1.1 - p.2.1‖ ^ 2) ∂R ≤ ENNReal.ofReal (ρ ^ j * C))
    {R₀ : ℝ} (i1 : ∫⁻ q, ENNReal.ofReal (‖q.1 - x₀‖ ^ 2) ∂μs ≤ ENNReal.ofReal R₀) {f : E → ℝ} (hf : ∀ x y, |f x - f y| ≤ ‖x - y‖) :
    |∫ z, f z.1 ∂μs - ∫ x, f x ∂pr| ≤ 2 / r * del M M₃ h η L ℓ (Module.finrank ℝ E) Lx Lv := by
  have V0 : ∀ p, 0 ≤ V p := fun p => (sq_nonneg _).trans (lo p)
  have mF := Fs_meas (h := h) (c := c) (σ := σ) Q.T.cont N.cn N.cK
  haveI : IsMarkovKernel (rk (ν.prod (stdGaussian E)) (twin (Fs s n K h c σ))) := rk_markov (twin_meas mF)
  have d0 := del_nonneg (M₃ := M₃) (Lx := Lx) (Lv := Lv) (D := Module.finrank ℝ E) Q.T.M0.le Q.M30 h0 N.η0 N.L0 N.ℓ0 (by linarith) x0 v0
  have s1 : √(1 - r) ≤ 1 - r / 2 := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith [sq_nonneg r]⟩
  have b := bias (k := 0) (ϑ := 0) (ε₁ := 0) Q hp N h0 hM hη c0 c1 hσ le_rfl (by norm_num) le_rfl (by norm_num) D1 le_rfl
    (fun b x => by simp) x0 v0 (G := fun p => √(V p)) mV.sqrt (q := √(1 - r)) (Real.sqrt_nonneg _) (by linarith)
    (fun p => by
      have A0 : 0 ≤ (1 - r) * V p := mul_nonneg (by linarith) (V0 p)
      have := lint_root mV V0 A0 (by rw [ENNReal.ofReal_mul (by linarith)]; exact con p)
      rwa [Real.sqrt_mul (by linarith), ENNReal.ofReal_mul (Real.sqrt_nonneg _)] at this)
    (fun p => by
      rw [zero_div, zero_mul, Real.exp_zero, mul_one]
      exact Real.sqrt_le_iff.mpr ⟨by positivity, hi p⟩)
    (fun p => Real.le_sqrt_of_sq_le (lo p)) (μs := μs)
    (fun z => by
      obtain ⟨ρ, C, ρ0, ρ1, C0, k⟩ := lim z
      refine ⟨√ρ, √C, Real.sqrt_nonneg _, by rw [Real.sqrt_lt' one_pos]; simpa using ρ1, Real.sqrt_nonneg _, fun j => ?_⟩
      obtain ⟨R, hR, b⟩ := k j
      haveI : IsProbabilityMeasure R := cpl_prob hR
      refine ⟨R, hR, ?_⟩
      have mg : Measurable fun p : (E × E) × (E × E) => ‖p.1.1 - p.2.1‖ ^ 2 := by fun_prop
      have := lint_root mg (fun _ => sq_nonneg _) (mul_nonneg (pow_nonneg ρ0 j) C0) b
      simp only [Real.sqrt_sq (norm_nonneg _)] at this
      have e : √(ρ ^ j) = √ρ ^ j := by
        rw [← Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg ρ) j), ← pow_mul, mul_comm, pow_mul, Real.sq_sqrt ρ0]
      rwa [Real.sqrt_mul (pow_nonneg ρ0 j), e] at this)
    (int_fst i1) hf
  refine b.trans ?_
  rw [mul_zero, zero_mul, mul_zero, add_zero, Real.exp_zero, one_mul]
  calc _ ≤ del M M₃ h η L ℓ (Module.finrank ℝ E) Lx Lv / (r / 2) := div_le_div_of_nonneg_left d0 (by linarith) (by linarith)
    _ = _ := by field_simp

/-- The twisted distance against the distances of the midpoints and of the velocities. -/
theorem cost_hi {ι' : Type*} [Fintype ι'] {e : OrthonormalBasis ι' ℝ E} {κ : ι' → ℝ} {κ₀ R lx : ℝ} (P : Par c (h * (1 + c) / 2) κ₀ 1 κ)
    (hR : 1 - c * κ₀ ≤ R * (1 - c)) (hl : 15 / 4 * R ≤ lx ^ 2) (l0 : 0 ≤ lx) (p : (E × E) × (E × E)) :
    10 / (3 * (1 - c)) * NZ e κ c h 1 p ≤
      (lx * ‖mid h p.1 - mid h p.2‖ + 253 / 40 * (h * (1 + c) / 2 / (1 - c)) * ‖p.1.2 - p.2.2‖) ^ 2 := by
  have g0 : 0 < 1 - c := by have := P.gap; rwa [mul_one] at this
  have b := MM_le (e := e) P (mid h p.1 - mid h p.2) (p.1.2 - p.2.2)
  rw [mul_one] at b
  change MM e κ c (h * (1 + c) / 2) 1 (mid h p.1 - mid h p.2) (p.1.2 - p.2.2) ≤ _ at b
  have θ0 := P.θ0
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = h * (1 + c) / 2 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = ‖mid h p.1 - mid h p.2‖ := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f, f = ‖p.1.2 - p.2.2‖ := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = 1 - c := ⟨_, rfl⟩
  have d0 : 0 ≤ d := by rw [hd]; positivity
  have f0 : 0 ≤ f := by rw [hf]; positivity
  unfold NZ
  rw [← hθ, ← hd, ← hf, ← hg] at b ⊢
  rw [← hθ] at θ0
  rw [← hg] at g0 hR
  have a1 : 10 / (3 * g) * (9 / 8 * (1 - c * κ₀) * d ^ 2) ≤ (lx * d) ^ 2 := by
    have : 10 / (3 * g) * (9 / 8 * (1 - c * κ₀)) ≤ lx ^ 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    calc _ = 10 / (3 * g) * (9 / 8 * (1 - c * κ₀)) * d ^ 2 := by ring
      _ ≤ lx ^ 2 * d ^ 2 := by gcongr
      _ = _ := by ring
  have a2 : 10 / (3 * g) * (12 * (θ ^ 2 / g) * f ^ 2) ≤ (253 / 40 * (θ / g) * f) ^ 2 := by
    have : (253 / 40 * (θ / g) * f) ^ 2 - 10 / (3 * g) * (12 * (θ ^ 2 / g) * f ^ 2) = (64009 / 1600 - 40) * (θ / g * f) ^ 2 := by
      field_simp; ring
    nlinarith [sq_nonneg (θ / g * f)]
  have a3 : 0 ≤ lx * d * (253 / 40 * (θ / g) * f) := by positivity
  calc _ ≤ 10 / (3 * g) * (9 / 8 * (1 - c * κ₀) * d ^ 2 + 12 * (θ ^ 2 / g) * f ^ 2) := mul_le_mul_of_nonneg_left b (by positivity)
    _ ≤ _ := by nlinarith

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The local error divided by the rate. `g = 1 - c`, `θ = h (1 + c) / 2`, and `w ≤ R g` is the denominator of the rate. -/
theorem arith {g w θ γ Q P R lx : ℝ} (g0 : 0 < g) (w0 : 0 < w) (θ0 : 0 < θ) (h0 : 0 < h) (m0 : 0 < m) (Q0 : 0 ≤ Q) (P0 : 0 ≤ P)
    (lx0 : 0 ≤ lx) (R0 : 0 ≤ R) (gw : w ≤ R * g) (gh : g * h ≤ 2 * θ) (tg : g ≤ γ * θ) :
    2 / (2 / 5 * (θ * h * m) / w) * (h ^ 3 * ((h * lx + 253 / 40 * (θ / g)) * Q + P * lx)) ≤
      h ^ 2 / m * (5 * R * (2 * lx + 253 / 40) * Q + 5 * R * lx * γ * P) := by
  have e : 2 / (2 / 5 * (θ * h * m) / w) * (h ^ 3 * ((h * lx + 253 / 40 * (θ / g)) * Q + P * lx)) =
      h ^ 2 / m * (5 * (w * h / θ * lx * Q + 253 / 40 * (w / g) * Q + w / θ * lx * P)) := by field_simp
  have a1 : w * h / θ ≤ 2 * R := by
    rw [div_le_iff₀ θ0]
    calc w * h ≤ R * g * h := by gcongr
      _ = R * (g * h) := by ring
      _ ≤ R * (2 * θ) := by gcongr
      _ = _ := by ring
  have a2 : w / g ≤ R := by rwa [div_le_iff₀ g0]
  have a3 : w / θ ≤ R * γ := by
    rw [div_le_iff₀ θ0]
    calc w ≤ R * g := gw
      _ ≤ R * (γ * θ) := by gcongr
      _ = _ := by ring
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc _ ≤ 5 * (2 * R * lx * Q + 253 / 40 * R * Q + R * γ * lx * P) := by gcongr
    _ = _ := by ring

end general

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] {w : ι → ℝ} [MeasurableSpace (J → ι)]
  [MeasurableSingletonClass ((J → ι) × (J → ι))] {ν : Measure ((J → ι) × (J → ι))} [IsProbabilityMeasure ν]
variable {U : E → ℝ} {s : E → E} {Ds : E → E →L[ℝ] E} {m M M₃ h γ η : ℝ} {x₀ : E} {ζ : ι → E}

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] [FiniteDimensional ℝ E] in
/-- The covariance of the errors is at most their mean square. -/
theorem cov_le (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) {q : ℝ} (q0 : 0 ≤ q) (h4 : ∑ i, w i * ‖ζ i‖ ^ 4 ≤ q ^ 2) (e : E) :
    ⟪Cv w ζ e, e⟫ ≤ q * ‖e‖ ^ 2 := by
  have b : ∑ i, w i * ‖ζ i‖ ^ 2 ≤ q := by
    refine (abs_le_of_sq_le_sq' ((NearOp.mean_sq w0 w1 _).trans (le_trans (le_of_eq ?_) h4)) q0).2
    exact sum_congr rfl fun i _ => by ring
  rw [Cv_form]
  calc _ ≤ ∑ i, w i * ‖ζ i‖ ^ 2 * ‖e‖ ^ 2 := by
        refine sum_le_sum fun i _ => ?_
        rw [mul_assoc, ← mul_pow, ← sq_abs]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2) (w0 i)
    _ = (∑ i, w i * ‖ζ i‖ ^ 2) * ‖e‖ ^ 2 := by rw [sum_mul]
    _ ≤ _ := by gcongr

set_option maxHeartbeats 800000 in
/-- **The bias in the setting of the twisted distance.** The number `R` bounds the loss of the rate from the noise. -/
theorem core (Q : Pot U s Ds m M M₃ x₀) (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (m0 : ∑ i, w i • ζ i = 0) (hN : 2 ≤ Fintype.card J)
    (hν : ∀ b, ν.real {b} = CutSharp.pp (BatchVar.pr w) b) (h0 : 0 < h) (γ0 : 0 < γ) (geo : 25 * (h ^ 2 * M) ≤ (1 - exp (-γ * h)) ^ 2)
    {S2 : ℝ} (hS : ∀ e, ⟪Cv w ζ e, e⟫ ≤ S2 * ‖e‖ ^ 2) (S0 : 0 ≤ S2)
    (η0 : 0 ≤ η) (hη : ∑ i, w i * ‖ζ i‖ ^ 4 ≤ (2 * (Fintype.card J - 1) * η ^ 2) ^ 2) (n2 : h * η ≤ 1) {R lx : ℝ} (R0 : 0 ≤ R) (l0 : 0 ≤ lx)
    (hl : 15 / 4 * R ≤ lx ^ 2) (hR : 19 / 32 * (ca γ h * (h ^ 2 * S2 / (2 * Fintype.card J))) ≤ (R - 1) * (1 - ca γ h)) {μs : Measure (E × E)}
    [IsProbabilityMeasure μs]
    (inv : Pa ν s (fun i _ => ζ i) h γ ∘ₘ μs = μs) {f : E → ℝ} (hf : ∀ x y, |f x - f y| ≤ ‖x - y‖) :
    |∫ q, f q.1 ∂μs - ∫ x, f x ∂volume.tilted fun x => -U x| ≤ h ^ 2 / m * (5 * R * (2 * lx + 253 / 40) *
      (M * √(M * Module.finrank ℝ E) / 3 + 2 / 5 * (M₃ * Module.finrank ℝ E) + 3 / 5 * (η ^ 2 * √(M * Module.finrank ℝ E)) + 14 * η ^ 3) +
        5 * R * lx * γ * (M * √(Module.finrank ℝ E) / 6)) := by
  obtain ⟨c0, c1⟩ := ca_lt γ0 h0
  have e1 : exp (-γ * h) = ca γ h := rfl
  have N2 : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hN
  haveI : Nonempty (Fin (Module.finrank ℝ E)) := Fin.pos_iff_nonempty.mp Module.finrank_pos
  have D1 : (1 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast Module.finrank_pos (R := ℝ) (M := E)
  have g0 : 0 < 1 - ca γ h := by linarith
  obtain ⟨z, hz⟩ : ∃ z, z = min (h ^ 2 * S2 / (2 * Fintype.card J)) (3 / 2) := ⟨_, rfl⟩
  have z0 : 0 ≤ z := by rw [hz]; exact le_min (by positivity) (by norm_num)
  have z1 : z ≤ 3 / 2 := by rw [hz]; exact min_le_right _ _
  have z2 : z ≤ h ^ 2 * S2 / (2 * Fintype.card J) := by rw [hz]; exact min_le_left _ _
  -- the stationary law
  obtain ⟨μ', p', inv', uni, mom, con⟩ := mixing_additive (ν := ν) (ζ := ζ) Q.T Q.zero w0 w1 m0 hN hν h0 γ0 geo hS hz S0 rfl
  obtain rfl := uni μs inferInstance inv
  -- the contraction
  have H := halves (ξ := fun i (_ : E) => ζ i) w0 w1 (fun _ => m0) hN
  obtain ⟨sA, A0, A1⟩ := Am_mem (ξ := fun i (_ : E) => ζ i) (h := h) w0 w1 (fun _ => m0) hN (S2 := S2) (fun _ => hS) 0
  rw [← hz] at A1
  have P : Par (ca γ h) (h * (1 + ca γ h) / 2) (1 - 19 / 32 * z) 1 (fun i => 1 - ev (Am w (fun i (_ : E) => ζ i) J h 0) i / 2) :=
    par c0.le c1 (by positivity) sA A0 (by linarith) fun e => (A1 e).trans (le_of_eq (by ring))
  have N : Dmp (fun b => ν.real {b}) (eb (Am w (fun i (_ : E) => ζ i) J h 0)) (fun i => 1 - ev (Am w (fun i (_ : E) => ζ i) J h 0) i / 2)
      (nb fun i (_ : E) => ζ i) (Kb (fun i (_ : E) => ζ i) h) 0 0 0 := by
    have : (fun b => ν.real {b}) = CutSharp.pp (BatchVar.pr w) := funext hν
    rw [this]
    have := dmp (h := h) (A₀ := Am w (fun i (_ : E) => ζ i) J h 0) (χ := 0) (Ls := 0) (ℓ := 0) H (ω := 3 / 2) (by norm_num) (by norm_num) sA
      le_rfl le_rfl (fun x e => by
        change ‖Am w (fun i (_ : E) => ζ i) J h 0 e - Am w (fun i (_ : E) => ζ i) J h 0 e‖ ≤ _
        rw [sub_self, norm_zero]; simp)
      (fun x y => by simp [hs]) (fun x y => by simp)
    rw [mul_zero] at this
    exact this
  have C : Cond (ca γ h) (h * (1 + ca γ h) / 2) h 1 m M 0 0 :=
    ⟨h0, by nlinarith, by nlinarith, by rw [mul_one, ← e1]; exact geo, by have := Q.T.m0; norm_num; positivity,
      by rw [mul_one]; have := mul_pos Q.T.m0 g0; norm_num; linarith⟩
  have B : Btc (fun b => ν.real {b}) (nb (J := J) fun i (_ : E) => ζ i) (Kb (fun i (_ : E) => ζ i) h) h η 0 0 := by
    have : (fun b => ν.real {b}) = CutSharp.pp (BatchVar.pr w) := funext hν
    rw [this]
    refine NearBatch.btc w0 w1 (fun _ => m0) (fun _ => continuous_const) hN h0.le η0 (fun _ => hη) le_rfl le_rfl (fun x y v => ?_) fun x y => ?_
    · have : ∀ b : (J → ι) × (J → ι), Kb (fun i (_ : E) => ζ i) h b x v - Kb (fun i (_ : E) => ζ i) h b y v = 0 := fun b => sub_self _
      simp [this]
    · have : ∀ b : (J → ι) × (J → ι), nb (fun i (_ : E) => ζ i) b x - nb (fun i (_ : E) => ζ i) b y = 0 := fun b => sub_self _
      simp [this]
  have eP : Pa ν s (fun i _ => ζ i) h γ = rk (ν.prod (stdGaussian E)) (Fs s (nb fun i _ => ζ i) (Kb (fun i _ => ζ i) h) h (ca γ h) (cs γ h)) := by
    rw [Pa, step_eq hN]
  obtain ⟨r0, r1⟩ := rho_le (z := z) γ0 h0 Q.T.m0 z0
  have lm := lam_mem P C Q.T.m0 Q.T.mM
  have w0' : 0 < 1 - ca γ h * (1 - 19 / 32 * z) := by nlinarith [mul_nonneg c0.le z0]
  have wR : 1 - ca γ h * (1 - 19 / 32 * z) ≤ R * (1 - ca γ h) := by nlinarith [mul_le_mul_of_nonneg_left z2 c0.le]
  have a0 : 0 < 10 / (3 * (1 - ca γ h)) := by positivity
  have mN : Measurable (NZ (eb (Am w (fun i (_ : E) => ζ i) J h 0)) (fun i => 1 - ev (Am w (fun i (_ : E) => ζ i) J h 0) i / 2) (ca γ h) h 1) :=
    NZ_cont.measurable
  have θ0 : 0 < h * (1 + ca γ h) / 2 := by positivity
  have fin := bias_sq (Lx := lx) (Lv := 253 / 40 * (h * (1 + ca γ h) / 2 / (1 - ca γ h))) (r := lam (ca γ h) (h * (1 + ca γ h) / 2) h (1 - 19 / 32 * z) m)
    (V := fun p => 10 / (3 * (1 - ca γ h)) *
      NZ (eb (Am w (fun i (_ : E) => ζ i) J h 0)) (fun i => 1 - ev (Am w (fun i (_ : E) => ζ i) J h 0) i / 2) (ca γ h) h 1 p)
    Q rfl B h0.le (by nlinarith [mul_nonneg c0.le g0.le]) n2 c0.le c1.le (cs_sq γ0 h0.le) D1 l0 (by positivity) (mN.const_mul _) lm.1 (by linarith [lm.2.2])
    (fun p => by
      simp only [ENNReal.ofReal_mul a0.le]
      rw [lintegral_const_mul _ mN.ennreal_ofReal, mul_left_comm]
      exact mul_le_mul_right (contr2 P N Q.T C B.cn B.cK p) _)
    (fun p => cost_hi P wR hl l0 p)
    (fun p => by
      have := (dist_NZ (e := eb (Am w (fun i (_ : E) => ζ i) J h 0)) P zero_le_one h0 p).1
      rwa [mul_one] at this)
    (μs := μs)
    (fun x => by
      refine ⟨1 - rho h γ m z, 20 / (3 * (1 - exp (-γ * h))) * Cs h γ m z ((∑ i, w i * ‖ζ i‖ ^ 2) / (2 * Fintype.card J))
        (Module.finrank ℝ E) x₀ x.1 x.2, by linarith [lm.2.2], by linarith, ?_, fun j => ?_⟩
      rotate_left
      · obtain ⟨T, hT, b⟩ := con x.1 x.2 j
        exact ⟨T, by rw [← eP]; exact hT, b⟩
      · have V0 : 0 ≤ (∑ i, w i * ‖ζ i‖ ^ 2) / (2 * Fintype.card J) :=
          div_nonneg (sum_nonneg fun i _ => mul_nonneg (w0 i) (sq_nonneg _)) (by positivity)
        have := Q.T.m0
        rw [e1]; unfold Cs; rw [e1]; positivity)
    mom hf
  refine fin.trans (le_trans (le_of_eq ?_) (arith (g := 1 - ca γ h) (w := 1 - ca γ h * (1 - 19 / 32 * z)) (θ := h * (1 + ca γ h) / 2) (γ := γ)
    g0 w0' θ0 h0 Q.T.m0 ?_ ?_ l0 R0 wR (by nlinarith) ?_))
  · unfold del lam; ring
  · have := Q.T.M0; have := Q.M30; positivity
  · have := Q.T.M0; positivity
  · have := RateSharp.tanh_bound (x := γ * h / 2) (by positivity)
    have e : exp (-(γ * h / 2)) ^ 2 = ca γ h := by rw [← Real.exp_nat_mul, ca]; congr 1; push_cast; ring
    rw [e] at this
    linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- The friction exceeds `5 √M`. -/
theorem fric {D : ℝ} (M0 : 0 ≤ M) (D0 : 0 ≤ D) (h0 : 0 < h) (γ0 : 0 < γ) (geo : 25 * (h ^ 2 * M) ≤ (1 - exp (-γ * h)) ^ 2) :
    M * √(M * D) ≤ 1 / 5 * (γ * M * √D) := by
  obtain ⟨c0, c1⟩ := ca_lt γ0 h0
  have a := one_sub_ca γ h
  have e1 : exp (-γ * h) = ca γ h := rfl
  rw [e1] at geo
  have b : 5 * √M ≤ γ := by
    have b1 : (5 * (h * √M)) ^ 2 ≤ (γ * h) ^ 2 := by
      have : (5 * (h * √M)) ^ 2 = 25 * (h ^ 2 * M) := by rw [mul_pow, mul_pow, Real.sq_sqrt M0]; ring
      rw [this]
      exact geo.trans (pow_le_pow_left₀ (by linarith) a 2)
    have b2 := abs_le_of_sq_le_sq' b1 (by positivity)
    have b3 : h * (5 * √M) ≤ h * γ := by linarith [b2.2]
    exact le_of_mul_le_mul_left b3 h0
  rw [Real.sqrt_mul M0]
  have : 0 ≤ M * √D := by positivity
  nlinarith

/-- **The bias for errors that do not depend on the position.** The errors of the scores have mean zero, a covariance of at most `S2`, and
`E ‖ζ‖⁴ ≤ (2 (N - 1) η²)²` for halves of `N` draws. The step satisfies the condition of the convergence theorem, and the noise satisfies
`h S2 / (2 N) ≤ γ` and `h η ≤ 1`. Then the mean of every function of the position with Lipschitz constant one differs under the stationary
law and under the target by at most `h² C / m` with `C = 10 γ M √D + 36 M₃ D + 54 η² √(M D) + 1260 η³`. -/
theorem additive (Q : Pot U s Ds m M M₃ x₀) (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (m0 : ∑ i, w i • ζ i = 0) (hN : 2 ≤ Fintype.card J)
    (hν : ∀ b, ν.real {b} = CutSharp.pp (BatchVar.pr w) b) (h0 : 0 < h) (γ0 : 0 < γ) (geo : 25 * (h ^ 2 * M) ≤ (1 - exp (-γ * h)) ^ 2)
    {S2 : ℝ} (hS : ∀ e, ⟪Cv w ζ e, e⟫ ≤ S2 * ‖e‖ ^ 2) (S0 : 0 ≤ S2) (n1 : h * S2 / (2 * Fintype.card J) ≤ γ)
    (η0 : 0 ≤ η) (hη : ∑ i, w i * ‖ζ i‖ ^ 4 ≤ (2 * (Fintype.card J - 1) * η ^ 2) ^ 2) (n2 : h * η ≤ 1)
    {μs : Measure (E × E)} [IsProbabilityMeasure μs] (inv : Pa ν s (fun i _ => ζ i) h γ ∘ₘ μs = μs) {f : E → ℝ}
    (hf : ∀ x y, |f x - f y| ≤ ‖x - y‖) :
    |∫ q, f q.1 ∂μs - ∫ x, f x ∂volume.tilted fun x => -U x| ≤ h ^ 2 / m * (10 * (γ * M * √(Module.finrank ℝ E)) +
      36 * (M₃ * Module.finrank ℝ E) + 54 * (η ^ 2 * √(M * Module.finrank ℝ E)) + 1260 * η ^ 3) := by
  obtain ⟨c0, c1⟩ := ca_lt γ0 h0
  have g0 : 0 < 1 - ca γ h := by linarith
  have hR : 19 / 32 * (ca γ h * (h ^ 2 * S2 / (2 * Fintype.card J))) ≤ (51 / 32 - 1) * (1 - ca γ h) := by
    have a : h ^ 2 * S2 / (2 * Fintype.card J) ≤ γ * h := by
      calc _ = h * (h * S2 / (2 * Fintype.card J)) := by ring
        _ ≤ h * γ := by gcongr
        _ = _ := by ring
    have b : ca γ h * (1 + γ * h) ≤ 1 := by
      have : 1 + γ * h ≤ exp (γ * h) := by linarith [add_one_le_exp (γ * h)]
      calc _ ≤ ca γ h * exp (γ * h) := by gcongr
        _ = 1 := by rw [ca, ← Real.exp_add]; simp
    have := mul_le_mul_of_nonneg_left a c0.le
    linarith
  have c := core Q w0 w1 m0 hN hν h0 γ0 geo hS S0 η0 hη n2 (R := 51 / 32) (lx := 489 / 200) (by norm_num) (by norm_num) (by norm_num) hR inv hf
  have M0 := Q.T.M0.le
  have fr := fric (D := Module.finrank ℝ E) M0 (Nat.cast_nonneg _) h0 γ0 geo
  have := Q.T.m0
  refine c.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have t1 : 0 ≤ γ * M * √(Module.finrank ℝ E) := by positivity
  have t2 : 0 ≤ M₃ * Module.finrank ℝ E := mul_nonneg Q.M30 (Nat.cast_nonneg _)
  have t3 : 0 ≤ η ^ 2 * √(M * Module.finrank ℝ E) := by positivity
  have t4 : 0 ≤ η ^ 3 := by positivity
  linarith

/-- **The bias with the exact gradient.** -/
theorem exact (Q : Pot U s Ds m M M₃ x₀) (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hN : 2 ≤ Fintype.card J)
    (hν : ∀ b, ν.real {b} = CutSharp.pp (BatchVar.pr w) b) (h0 : 0 < h) (γ0 : 0 < γ) (geo : 25 * (h ^ 2 * M) ≤ (1 - exp (-γ * h)) ^ 2)
    {μs : Measure (E × E)} [IsProbabilityMeasure μs] (inv : Pa ν s (fun (_ : ι) _ => 0) h γ ∘ₘ μs = μs) {f : E → ℝ}
    (hf : ∀ x y, |f x - f y| ≤ ‖x - y‖) :
    |∫ q, f q.1 ∂μs - ∫ x, f x ∂volume.tilted fun x => -U x| ≤
      h ^ 2 / m * (6 * (γ * M * √(Module.finrank ℝ E)) + 21 * (M₃ * Module.finrank ℝ E)) := by
  have c := core (ζ := fun _ => 0) (η := 0) (S2 := 0) Q w0 w1 (by simp) hN hν h0 γ0 geo (fun e => by simp [Cv_form]) le_rfl le_rfl (by simp) (by simp) (R := 1) (lx := 31 / 16) (by norm_num)
    (by norm_num) (by norm_num) (by simp) inv hf
  have M0 := Q.T.M0.le
  have fr := fric (D := Module.finrank ℝ E) M0 (Nat.cast_nonneg _) h0 γ0 geo
  have := Q.T.m0
  refine c.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have t1 : 0 ≤ γ * M * √(Module.finrank ℝ E) := by positivity
  have t2 : 0 ≤ M₃ * Module.finrank ℝ E := mul_nonneg Q.M30 (Nat.cast_nonneg _)
  linarith

end RTS.NearAdd
