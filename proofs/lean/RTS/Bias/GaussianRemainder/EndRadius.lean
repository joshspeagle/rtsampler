import RTS.Bias.GaussianRemainder.ReducedFlowGronwall
import RTS.Bias.GaussianRemainder.AngleSmoothing
import RTS.Dynamics.GaussianPlane.RefreshedCosineLaw
import RTS.Dynamics.Flow.FlowMap

/-!
# The end radius as a function of the signed start radius and the angle (paper: `thm:gauss-clean`)

* `EB`: functions of a radius `b` that grow at most exponentially.
* `flow_lip`: the Gaussian flow is Lipschitz with the constant `e^{(2 + 2ϱ) S}` for `|x| + S ≤ ϱ`.
* `mean_angle`: a mean over the refreshed direction is an integral over the angle with the density `sin^{D-2} θ`.
* `dat`: below the Sturm length the bounds `Dat` of `CausticIbp` hold for the end radius, with constants in `EB`.
-/

open Real Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace

namespace RTS.CausticMean
open Sampler FlowMap RadialLaw RadialChain CausticOde CausticIbp

/-! ### Exponential growth -/

/-- `|g b| ≤ C e^{B b}` for `b ≥ 0`. -/
def EB (g : ℝ → ℝ) : Prop := ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ ∀ b, 0 ≤ b → |g b| ≤ C * exp (B * b)

theorem EB.const (k : ℝ) : EB fun _ => k := ⟨|k|, 0, abs_nonneg _, le_rfl, fun b _ => by simp⟩

theorem EB.id : EB fun b => b := ⟨1, 1, zero_le_one, zero_le_one, fun b hb => by
  rw [abs_of_nonneg hb, one_mul, one_mul]; linarith [add_one_le_exp b]⟩

theorem EB.add {f g : ℝ → ℝ} (hf : EB f) (hg : EB g) : EB fun b => f b + g b := by
  obtain ⟨C, B, C0, B0, h⟩ := hf
  obtain ⟨C', B', C0', B0', h'⟩ := hg
  refine ⟨C + C', B + B', by positivity, by positivity, fun b hb => ?_⟩
  have e1 : exp (B * b) ≤ exp ((B + B') * b) := exp_le_exp.mpr (by nlinarith [mul_nonneg B0' hb])
  have e2 : exp (B' * b) ≤ exp ((B + B') * b) := exp_le_exp.mpr (by nlinarith [mul_nonneg B0 hb])
  calc _ ≤ |f b| + |g b| := abs_add_le _ _
    _ ≤ C * exp (B * b) + C' * exp (B' * b) := add_le_add (h b hb) (h' b hb)
    _ ≤ C * exp ((B + B') * b) + C' * exp ((B + B') * b) := by gcongr
    _ = _ := by ring

theorem EB.mul {f g : ℝ → ℝ} (hf : EB f) (hg : EB g) : EB fun b => f b * g b := by
  obtain ⟨C, B, C0, B0, h⟩ := hf
  obtain ⟨C', B', C0', B0', h'⟩ := hg
  refine ⟨C * C', B + B', by positivity, by positivity, fun b hb => ?_⟩
  rw [abs_mul, add_mul, exp_add]
  calc _ ≤ C * exp (B * b) * (C' * exp (B' * b)) := mul_le_mul (h b hb) (h' b hb) (abs_nonneg _) (by positivity)
    _ = _ := by ring

theorem EB.pow {f : ℝ → ℝ} (hf : EB f) (n : ℕ) : EB fun b => f b ^ n := by
  induction n with
  | zero => simpa using EB.const 1
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem EB.exp {α : ℝ} (hα : 0 ≤ α) (β : ℝ) : EB fun b => rexp (α * b + β) := ⟨rexp β, α, (exp_pos _).le, hα, fun b _ => by
  rw [abs_of_pos (exp_pos _), exp_add, mul_comm]⟩

theorem EB.shift {f : ℝ → ℝ} (hf : EB f) {s : ℝ} (hs : 0 ≤ s) : EB fun b => f (b + s) := by
  obtain ⟨C, B, C0, B0, h⟩ := hf
  refine ⟨C * rexp (B * s), B, by positivity, B0, fun b hb => (h _ (by positivity)).trans (le_of_eq ?_)⟩
  rw [mul_add, exp_add]; ring

/-! ### The flow in the phase space -/

section vec
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Differences of the Gaussian field. -/
theorem field_diff {c ϱ : ℝ} (c0 : 0 ≤ c) (c1 : c ≤ 1) {x x' u u' : E} (hu : ‖u‖ = 1) (hu' : ‖u'‖ = 1) (hx : ‖x'‖ ≤ ϱ) :
    ‖FlowMap.field (pull c) (x, u) - FlowMap.field (pull c) (x', u')‖ ≤ (2 + 2 * ϱ) * ‖((x, u) : E × E) - (x', u')‖ := by
  have n1 : ‖x - x'‖ ≤ ‖((x, u) : E × E) - (x', u')‖ := norm_fst_le ((x, u) - (x', u') : E × E)
  have n2 : ‖u - u'‖ ≤ ‖((x, u) : E × E) - (x', u')‖ := norm_snd_le ((x, u) - (x', u') : E × E)
  set N := ‖((x, u) : E × E) - (x', u')‖
  have N0 : 0 ≤ N := norm_nonneg _
  have ϱ0 : 0 ≤ ϱ := (norm_nonneg _).trans hx
  refine norm_prod_le_iff.mpr ⟨?_, ?_⟩
  · change ‖u - u'‖ ≤ _
    nlinarith
  · change ‖tang (pull c x) u - tang (pull c x') u'‖ ≤ _
    have e : tang (pull c x) u - tang (pull c x') u' =
        c • (-(x - x') + (⟪u, x - x'⟫ • u + ⟪u - u', x'⟫ • u + ⟪u', x'⟫ • (u - u'))) := by
      simp only [tang, pull, real_inner_smul_right, inner_sub_left, inner_sub_right]; module
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_nonneg c0]
    have a1 : ‖⟪u, x - x'⟫ • u‖ ≤ N := by
      rw [norm_smul, hu, mul_one, Real.norm_eq_abs]
      have := abs_real_inner_le_norm u (x - x')
      rw [hu, one_mul] at this
      exact this.trans n1
    have a2 : ‖⟪u - u', x'⟫ • u‖ ≤ N * ϱ := by
      rw [norm_smul, hu, mul_one, Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul n2 hx (norm_nonneg _) N0)
    have a3 : ‖⟪u', x'⟫ • (u - u')‖ ≤ ϱ * N := by
      rw [norm_smul, Real.norm_eq_abs]
      have := abs_real_inner_le_norm u' x'
      rw [hu', one_mul] at this
      exact mul_le_mul (this.trans hx) n2 (norm_nonneg _) ϱ0
    have a4 := norm_add_le (-(x - x')) (⟪u, x - x'⟫ • u + ⟪u - u', x'⟫ • u + ⟪u', x'⟫ • (u - u'))
    have a5 := norm_add₃_le (a := ⟪u, x - x'⟫ • u) (b := ⟪u - u', x'⟫ • u) (c := ⟪u', x'⟫ • (u - u'))
    rw [norm_neg] at a4
    calc _ ≤ 1 * ((2 + 2 * ϱ) * N) := mul_le_mul c1 (by linarith) (norm_nonneg _) zero_le_one
      _ = _ := one_mul _

variable [FiniteDimensional ℝ E]

/-- The Gaussian flow is Lipschitz in the start, with an explicit constant. -/
theorem flow_lip {c ϱ S : ℝ} (c0 : 0 ≤ c) (c1 : c ≤ 1) {z z' : Phase E} (hz : ‖z'.1‖ + S ≤ ϱ) {t : ℝ} (ht : t ∈ Icc 0 S) :
    ‖emb (flow (pull c) t z) - emb (flow (pull c) t z')‖ ≤ ‖emb z - emb z'‖ * exp ((2 + 2 * ϱ) * S) := by
  have S0 : 0 ≤ S := ht.1.trans ht.2
  have ϱ0 : 0 ≤ ϱ := (add_nonneg (norm_nonneg _) S0).trans hz
  have r := isRay_flow (pull_lip (E := E) c)
  have := gw (f := fun t => emb (flow (pull c) t z) - emb (flow (pull c) t z')) (K := 2 + 2 * ϱ) (e := 0) (a := ‖emb z - emb z'‖) (T := S)
    (by positivity) (norm_nonneg _) le_rfl (fun t => ((r z).emb t).sub ((r z').emb t)) (by simp only [flow_zero (pull_lip c)]; exact le_rfl)
    (fun t ht => by
      rw [add_zero]
      refine field_diff c0 c1 (norm_dir _) (norm_dir _) ?_
      have h1 := norm_flow_le (pull_lip c) t z'
      rw [abs_of_nonneg ht.1] at h1
      linarith [ht.2]) ht
  simpa using this

end vec

/-! ### Means over the direction -/

theorem image_cos : cos '' Ioo 0 π = Ioo (-1) 1 := by
  ext t
  constructor
  · rintro ⟨θ, h, rfl⟩
    have a := strictAntiOn_cos ⟨h.1.le, h.2.le⟩ ⟨pi_pos.le, le_rfl⟩ h.2
    have b := strictAntiOn_cos ⟨le_rfl, pi_pos.le⟩ ⟨h.1.le, h.2.le⟩ h.1
    rw [cos_pi] at a
    rw [cos_zero] at b
    exact ⟨a, b⟩
  · intro h
    exact ⟨arccos t, ⟨arccos_pos.mpr h.2, arccos_lt_pi.mpr h.1⟩, cos_arccos h.1.le h.2.le⟩

/-- The substitution `t = cos θ` in the law of the cosine. -/
theorem int_weight (n : ℕ) (G : ℝ → ℝ) : ∫ t, G t ∂weight (n + 3) = ∫ θ in (0 : ℝ)..π, G (cos θ) * sin θ ^ (n + 1) := by
  rw [weight, integral_withDensity_eq_integral_toReal_smul (measurable_density (n + 3)) (.of_forall fun _ => ENNReal.ofReal_lt_top),
    ← image_cos, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo (fun x _ => (hasDerivAt_cos x).hasDerivWithinAt)
      (injOn_cos.mono Ioo_subset_Icc_self), intervalIntegral.integral_of_le pi_pos.le, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ h => ?_
  have s0 := sin_pos_of_pos_of_lt_pi h.1 h.2
  have e1 : 1 - cos θ ^ 2 = sin θ ^ 2 := by linarith [sin_sq_add_cos_sq θ]
  have e2 : (sin θ ^ 2) ^ ((((n + 3 : ℕ) : ℝ) - 3) / 2) = sin θ ^ n := by
    rw [← Real.rpow_natCast (sin θ) 2, ← Real.rpow_mul s0.le, ← Real.rpow_natCast (sin θ) n]
    congr 1; push_cast; ring
  simp only [smul_eq_mul]
  rw [abs_neg, abs_of_pos s0, e1, e2, ENNReal.toReal_ofReal (by positivity)]
  ring

/-- The normalization. -/
noncomputable def Zn (n : ℕ) : ℝ := ∫ θ in (0 : ℝ)..π, sin θ ^ (n + 1)

theorem Zn_eq (n : ℕ) : Zn n = (weight (n + 3)).real univ := by
  have := int_weight n fun _ => 1
  simp only [one_mul, integral_const, smul_eq_mul, mul_one] at this
  exact this.symm

theorem Zn_pos (n : ℕ) : 0 < Zn n := by
  rw [Zn_eq]
  obtain ⟨h0, h1⟩ := weight_mass (D := n + 3) (by omega)
  exact ENNReal.toReal_pos h0 h1

section mean
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Means over the refreshed direction.** For `x = r e`, `|e| = 1`, `r` of any sign. -/
theorem mean_angle {n : ℕ} (hn : Module.finrank ℝ E = n + 3) {e : E} (he : ‖e‖ = 1) {G : ℝ × ℝ → ℝ} (mG : Measurable G) (r : ℝ) :
    ∫ u : Dir E, G (red (r • e, u)) ∂unif E = (Zn n)⁻¹ * ∫ θ in (0 : ℝ)..π, G (st0 r θ) * sin θ ^ (n + 1) := by
  have h := law_cosine (E := E) (by omega) he
  have mg : Measurable fun t : ℝ => G (r ^ 2, r * t) := mG.comp (by fun_prop)
  have e1 : ∀ u : Dir E, G (red (r • e, u)) = (fun t : ℝ => G (r ^ 2, r * t)) ⟪(u : E), e⟫ := fun u => by
    simp only [red]
    rw [norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs, real_inner_smul_left, real_inner_comm]
  simp only [e1]
  have mc : Measurable fun u : Dir E => ⟪(u : E), e⟫ := measurable_cosine e
  rw [← integral_map (μ := unif E) (φ := fun u : Dir E => ⟪(u : E), e⟫) (f := fun t : ℝ => G (r ^ 2, r * t)) mc.aemeasurable
    mg.aestronglyMeasurable, h, hn, cosLaw, integral_smul_measure, int_weight, Zn_eq, ENNReal.toReal_inv]
  rfl

end mean

/-! ### The bounds for the end radius -/

/-- The plane. -/
abbrev P2 := EuclideanSpace ℝ (Fin 2)

/-- The start in the plane. -/
noncomputable def pl (r θ : ℝ) : Phase P2 := (!₂[r, 0], ⟨!₂[cos θ, sin θ], by simp [EuclideanSpace.norm_eq]⟩)

theorem red_pl (r θ : ℝ) : red (pl r θ) = st0 r θ := by
  ext
  · simp [red, pl, st0, EuclideanSpace.norm_eq, Real.sq_sqrt (sq_nonneg r)]
  · simp [red, pl, st0, PiLp.inner_apply, mul_comm]

theorem pl_norm (r θ : ℝ) : ‖(pl r θ).1‖ = |r| := by simp [pl, EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

theorem pl_diff (r r' θ : ℝ) : ‖emb (pl r θ) - emb (pl r' θ)‖ ≤ |r - r'| := by
  have e : emb (pl r θ) - emb (pl r' θ) = (!₂[r - r', 0], 0) := by
    ext i
    · fin_cases i <;> simp [emb, pl]
    · simp [emb, pl]
  rw [e]
  refine norm_prod_le_iff.mpr ⟨?_, ?_⟩
  · simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
  · simp

/-- The squared end radius. -/
noncomputable def Ph (c S r θ : ℝ) : ℝ := (flowR c S (st0 r θ)).1

/-- The derivative of the end radius in the cosine, up to the factor `r`. -/
noncomputable def jj (c S r θ : ℝ) : ℝ := (vr c S (st0 r θ)).1

theorem Ph_eq (c S r θ : ℝ) : Ph c S r θ = ‖(flow (pull c) S (pl r θ)).1‖ ^ 2 := by
  rw [Ph, ← red_pl, ← red_flow]; rfl

theorem sqrt_Ph (c S r θ : ℝ) : √(Ph c S r θ) = ‖(flow (pull c) S (pl r θ)).1‖ := by rw [Ph_eq, Real.sqrt_sq (norm_nonneg _)]

/-- A trajectory from the origin is a straight line. -/
theorem sqrt_Ph_zero (c : ℝ) {S : ℝ} (S0 : 0 ≤ S) (θ : ℝ) : √(Ph c S 0 θ) = S := by
  have h : flowR c S (st0 0 θ) = (S ^ 2, S) := by
    have := flowR_unique (c := c) (z := fun t => (t ^ 2, t)) (fun t => by
      refine ((hasDerivAt_pow 2 t).prodMk (hasDerivAt_id t)).congr_deriv ?_
      ext <;> simp [SturmFlow.field]) (by simp) S
    rw [this]; congr 1; ext <;> simp [st0]
  rw [Ph, h, Real.sqrt_sq S0]

/-- The rate `M`. -/
noncomputable def Mb (S b : ℝ) : ℝ := exp ((2 + 2 * ((b + 1) * exp S)) * S)

/-- The constant in `Dat`. -/
noncomputable def Xb (c S b : ℝ) : ℝ := Mb S b + (2 / √(3 * c) * sin (√(3 * c) * S))⁻¹ * exp ((b + 1) * exp S * S) + 2 * S * Mb S b ^ 3 * b +
  2 * S * Mb S b ^ 3 * (2 * b + 1) + (2 * b + 1) * Mb S b + exp ((2 + 2 * (b + S)) * S) +
  (2 + 2 * (2 * b + 1) ^ 2 * Mb S b ^ 2 * S) * Mb S b + (4 * S * Mb S b ^ 3 + 12 * S ^ 2 * Mb S b ^ 5 * (2 * b + 1) ^ 2)

theorem EB_Mb {S : ℝ} (S0 : 0 ≤ S) : EB (Mb S) := by
  have := EB.exp (α := 2 * exp S * S) (by positivity) ((2 + 2 * exp S) * S)
  refine (congrArg EB ?_).mp this
  funext b; simp only [Mb]; congr 1; ring

theorem EB_Xb (c : ℝ) {S : ℝ} (S0 : 0 ≤ S) : EB (Xb c S) := by
  have M := EB_Mb S0
  have i2 : EB fun b => 2 * b + 1 := ((EB.const 2).mul EB.id).add (EB.const 1)
  have e1 : EB fun b => exp ((b + 1) * exp S * S) := (congrArg EB (by funext b; congr 1; ring)).mp
    (EB.exp (α := exp S * S) (by positivity) (exp S * S))
  have e2 : EB fun b => exp ((2 + 2 * (b + S)) * S) := (congrArg EB (by funext b; congr 1; ring)).mp
    (EB.exp (α := 2 * S) (by positivity) ((2 + 2 * S) * S))
  exact ((((((M.add ((EB.const _).mul e1)).add (((EB.const _).mul (M.pow 3)).mul EB.id)).add (((EB.const _).mul (M.pow 3)).mul i2)).add
    (i2.mul M)).add e2).add (((EB.const 2).add ((((EB.const 2).mul (i2.pow 2)).mul (M.pow 2)).mul (EB.const S))).mul M)).add
    (((EB.const _).mul (M.pow 3)).add (((EB.const _).mul (M.pow 5)).mul (i2.pow 2)))

/-- **Below the Sturm length the bounds hold for every start radius**, with constants that grow at most exponentially. -/
theorem dat {c S b : ℝ} (hc : 0 < c) (c1 : c ≤ 1) (hS : S ∈ Ioo 0 (π / √(3 * c))) (b0 : 0 ≤ b) :
    Dat (Ph c S) (jj c S) (Xb c S b) ((b + S) ^ 2) b := by
  have S0 := hS.1.le
  have m : S ∈ Icc 0 S := ⟨S0, le_rfl⟩
  have ϱ0 : 0 ≤ (b + 1) * exp S := by positivity
  have M1 : 1 ≤ Mb S b := one_le_exp (by positivity)
  have M0 : 0 < Mb S b := exp_pos _
  have κ0 := v_pos (k := √(3 * c)) (by positivity) hS
  set κ := 2 / √(3 * c) * sin (√(3 * c) * S)
  have t2 : 0 ≤ κ⁻¹ * exp ((b + 1) * exp S * S) := by positivity
  have t3 : 0 ≤ 2 * S * Mb S b ^ 3 * b := by positivity
  have t4 : 0 ≤ 2 * S * Mb S b ^ 3 * (2 * b + 1) := by positivity
  have t5 : 0 ≤ (2 * b + 1) * Mb S b := by positivity
  have t6 : 0 ≤ exp ((2 + 2 * (b + S)) * S) := (exp_pos _).le
  have t7 : 0 ≤ (2 + 2 * (2 * b + 1) ^ 2 * Mb S b ^ 2 * S) * Mb S b := by positivity
  have t8 : 0 ≤ 4 * S * Mb S b ^ 3 + 12 * S ^ 2 * Mb S b ^ 5 * (2 * b + 1) ^ 2 := by positivity
  have hX : Xb c S b = Mb S b + κ⁻¹ * exp ((b + 1) * exp S * S) + 2 * S * Mb S b ^ 3 * b +
    2 * S * Mb S b ^ 3 * (2 * b + 1) + (2 * b + 1) * Mb S b + exp ((2 + 2 * (b + S)) * S) +
    (2 + 2 * (2 * b + 1) ^ 2 * Mb S b ^ 2 * S) * Mb S b + (4 * S * Mb S b ^ 3 + 12 * S ^ 2 * Mb S b ^ 5 * (2 * b + 1) ^ 2) := rfl
  have B : ∀ {r}, |r| ≤ b → ∀ θ, Bd c S ((b + 1) * exp S) (st0 r θ) := fun hr θ => st0_bd c S0 hr θ
  have sq2 : ∀ {r δ θ}, |r| ≤ b → |r + δ| ≤ b → |r - δ| ≤ b →
      ‖st0 (r + δ) θ - st0 r θ‖ ^ 2 + ‖st0 (r - δ) θ - st0 r θ‖ ^ 2 ≤ 2 * (2 * b + 1) ^ 2 * δ ^ 2 := fun {r δ θ} hr h1 h2 => by
    have a1 := st0_r h1 hr θ
    have a2 := st0_r h2 hr θ
    rw [show r + δ - r = δ by ring] at a1
    rw [show r - δ - r = -δ by ring, abs_neg] at a2
    have b1 := pow_le_pow_left₀ (norm_nonneg _) a1 2
    have b2 := pow_le_pow_left₀ (norm_nonneg _) a2 2
    rw [mul_pow, sq_abs] at b1 b2
    linarith
  refine ⟨by rw [hX]; linarith, fun r θ => angle_deriv S0 r θ, fun r θ hr => ?_, fun r θ hr => ?_, fun r θ hr => ?_, fun r θ θ' hr => ?_,
    fun r r' θ hr hr' => ?_, fun r r' θ hr hr' => ?_, fun r r' θ hr hr' => ?_, fun r δ θ hr h1 h2 => ?_, fun r δ θ hr h1 h2 => ?_⟩
  · rw [Ph_eq]
    refine ⟨sq_nonneg _, ?_⟩
    have := norm_flow_le (pull_lip c) S (pl r θ)
    rw [pl_norm, abs_of_nonneg S0] at this
    exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
  · have h := sturm_low hc c1 hS hr θ
    have j0 : 0 ≤ jj c S r θ := (mul_pos κ0 (exp_pos _)).le.trans h
    have e : 1 = κ⁻¹ * exp ((b + 1) * exp S * S) * (κ * exp (-((b + 1) * exp S * S))) := by
      rw [exp_neg]; field_simp
    calc (1 : ℝ) = κ⁻¹ * exp ((b + 1) * exp S * S) * (κ * exp (-((b + 1) * exp S * S))) := e
      _ ≤ κ⁻¹ * exp ((b + 1) * exp S * S) * jj c S r θ := mul_le_mul_of_nonneg_left h t2
      _ ≤ Xb c S b * jj c S r θ := mul_le_mul_of_nonneg_right (by rw [hX]; linarith) j0
  · refine ((norm_fst_le (vr c S (st0 r θ))).trans (w0 hc.le c1 ϱ0 (B hr θ) m)).trans ?_
    change Mb S b ≤ _
    rw [hX]; linarith
  · have h := (norm_fst_le (vr c S (st0 r θ) - vr c S (st0 r θ'))).trans (w1 hc.le c1 S0 ϱ0 (B hr θ) (B hr θ') m)
    refine h.trans ?_
    calc _ ≤ 2 * S * Mb S b ^ 3 * (b * |θ - θ'|) := mul_le_mul_of_nonneg_left (st0_t hr θ θ') (by positivity)
      _ = 2 * S * Mb S b ^ 3 * b * |θ - θ'| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by rw [hX]; linarith) (abs_nonneg _)
  · have h := (norm_fst_le (vr c S (st0 r θ) - vr c S (st0 r' θ))).trans (w1 hc.le c1 S0 ϱ0 (B hr θ) (B hr' θ) m)
    refine h.trans ?_
    calc _ ≤ 2 * S * Mb S b ^ 3 * ((2 * b + 1) * |r - r'|) := mul_le_mul_of_nonneg_left (st0_r hr hr' θ) (by positivity)
      _ = 2 * S * Mb S b ^ 3 * (2 * b + 1) * |r - r'| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by rw [hX]; linarith) (abs_nonneg _)
  · have h := (norm_fst_le (flowR c S (st0 r θ) - flowR c S (st0 r' θ))).trans (z1 hc.le c1 ϱ0 (B hr θ) (B hr' θ) m)
    refine h.trans ?_
    calc _ ≤ (2 * b + 1) * |r - r'| * Mb S b := mul_le_mul_of_nonneg_right (st0_r hr hr' θ) M0.le
      _ = (2 * b + 1) * Mb S b * |r - r'| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by rw [hX]; linarith) (abs_nonneg _)
  · rw [sqrt_Ph, sqrt_Ph]
    refine (abs_norm_sub_norm_le _ _).trans ?_
    have h := flow_lip hc.le c1 (z := pl r θ) (z' := pl r' θ) (ϱ := b + S) (by rw [pl_norm]; linarith) m
    refine ((norm_fst_le (emb (flow (pull c) S (pl r θ)) - emb (flow (pull c) S (pl r' θ)))).trans h).trans ?_
    calc _ ≤ |r - r'| * exp ((2 + 2 * (b + S)) * S) := mul_le_mul_of_nonneg_right (pl_diff r r' θ) t6
      _ = exp ((2 + 2 * (b + S)) * S) * |r - r'| := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (by rw [hX]; linarith) (abs_nonneg _)
  · have h := (norm_fst_le (vr c S (st0 (r + δ) θ) + vr c S (st0 (r - δ) θ) - (2 : ℝ) • vr c S (st0 r θ))).trans
      (w2 hc.le c1 S0 ϱ0 (B hr θ) (B h1 θ) (B h2 θ) m)
    refine h.trans ?_
    calc _ ≤ 2 * S * Mb S b ^ 3 * (2 * δ ^ 2) + 6 * S ^ 2 * Mb S b ^ 5 * (2 * (2 * b + 1) ^ 2 * δ ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left (st0_2 r δ θ) (by positivity)) (mul_le_mul_of_nonneg_left (sq2 hr h1 h2) (by positivity))
      _ = (4 * S * Mb S b ^ 3 + 12 * S ^ 2 * Mb S b ^ 5 * (2 * b + 1) ^ 2) * δ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by rw [hX]; linarith) (sq_nonneg _)
  · have h := (norm_fst_le (flowR c S (st0 (r + δ) θ) + flowR c S (st0 (r - δ) θ) - (2 : ℝ) • flowR c S (st0 r θ))).trans
      (z2 hc.le c1 S0 ϱ0 (B hr θ) (B h1 θ) (B h2 θ) m)
    refine h.trans ?_
    calc _ ≤ (2 * δ ^ 2 + 2 * (2 * b + 1) ^ 2 * δ ^ 2 * Mb S b ^ 2 * S) * Mb S b := by
          refine mul_le_mul_of_nonneg_right (add_le_add (st0_2 r δ θ) ?_) M0.le
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (sq2 hr h1 h2) (by positivity)) S0
      _ = (2 + 2 * (2 * b + 1) ^ 2 * Mb S b ^ 2 * S) * Mb S b * δ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by rw [hX]; linarith) (sq_nonneg _)

end RTS.CausticMean
