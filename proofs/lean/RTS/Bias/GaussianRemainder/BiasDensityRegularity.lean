import RTS.Bias.GaussianRemainder.RadialSolutionRegularity
import RTS.Bias.RadialTargets.CleanBiasGaussian
import RTS.Bias.Shadow.GaussianEnergyVariance
import RTS.Concentration.UTurn.SquaredCoordinateFlow

/-!
# Regularity of the density of the bias on the Gaussian (paper: `thm:gauss-clean`)

`a - P a = q`, where `P` is the chain with exact trajectories of length `S` on `N(0, I_D)` and `q` is the source of the DKD word. Below
the Sturm length `a` is Lipschitz in `|x|²` and its second differences are `O(|v|²)`, with constants that grow at most exponentially
with the radius (`reg`).
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal

namespace RTS.CausticSol
open Sampler Existence FlowMap FlowSteps RadialChain GaussianStart ShadowThm ShadowMain ShadowWord ShadowGauss ShadowEnergy KdkGeneral
  BiasAbstract BiasKernel BiasMain BiasTame BiasSource BiasPot BiasLimit BiasErgodic BiasGauss CausticOde CausticIbp CausticMean CausticReg

/-! ### The source in reduced variables -/

/-- `m = R - q²`. -/
def mR (p : ℝ × ℝ) : ℝ := p.1 - p.2 ^ 2

theorem mR_1 {p p' : ℝ × ℝ} {ϱ : ℝ} (h : |p.2| ≤ ϱ) (h' : |p'.2| ≤ ϱ) : |mR p - mR p'| ≤ (1 + 2 * ϱ) * ‖p - p'‖ := by
  have e : mR p - mR p' = (p - p').1 - (p.2 + p'.2) * (p - p').2 := by simp only [mR, Prod.fst_sub, Prod.snd_sub]; ring
  have n1 : |(p - p').1| ≤ ‖p - p'‖ := norm_fst_le (p - p')
  have n2 : |(p - p').2| ≤ ‖p - p'‖ := norm_snd_le (p - p')
  have n3 : |p.2 + p'.2| ≤ 2 * ϱ := (abs_add_le _ _).trans (by linarith)
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  have := mul_le_mul n3 n2 (abs_nonneg _) ((abs_nonneg _).trans n3)
  linarith

theorem mR_2 {p p₁ p₂ : ℝ × ℝ} {ϱ : ℝ} (h : |p.2| ≤ ϱ) :
    |mR p₁ + mR p₂ - 2 * mR p| ≤ (1 + 2 * ϱ) * ‖p₁ + p₂ - (2 : ℝ) • p‖ + (‖p₁ - p‖ ^ 2 + ‖p₂ - p‖ ^ 2) := by
  have e : mR p₁ + mR p₂ - 2 * mR p = (p₁ + p₂ - (2 : ℝ) • p).1 - 2 * p.2 * (p₁ + p₂ - (2 : ℝ) • p).2 -
      ((p₁ - p).2 ^ 2 + (p₂ - p).2 ^ 2) := by
    simp only [mR, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  have n1 : |(p₁ + p₂ - (2 : ℝ) • p).1| ≤ ‖p₁ + p₂ - (2 : ℝ) • p‖ := norm_fst_le (p₁ + p₂ - (2 : ℝ) • p)
  have n2 : |(p₁ + p₂ - (2 : ℝ) • p).2| ≤ ‖p₁ + p₂ - (2 : ℝ) • p‖ := norm_snd_le (p₁ + p₂ - (2 : ℝ) • p)
  have n3 : (p₁ - p).2 ^ 2 ≤ ‖p₁ - p‖ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (norm_snd_le (p₁ - p)) 2
  have n4 : (p₂ - p).2 ^ 2 ≤ ‖p₂ - p‖ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (norm_snd_le (p₂ - p)) 2
  have ϱ0 := (abs_nonneg _).trans h
  rw [e]
  refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
  rw [abs_mul, abs_mul, abs_two, abs_of_nonneg (show 0 ≤ (p₁ - p).2 ^ 2 + (p₂ - p).2 ^ 2 by positivity)]
  have := mul_le_mul (mul_le_mul_of_nonneg_left h zero_le_two) n2 (abs_nonneg _) (by positivity)
  linarith

/-- The change of `m` along a trajectory. -/
noncomputable def dm (c S r θ : ℝ) : ℝ := mR (flowR c S (st0 r θ)) - mR (st0 r θ)

/-- The source as a function of the signed radius. -/
noncomputable def gs (c S : ℝ) (n : ℕ) (r : ℝ) : ℝ := c / 12 * ((Zn n)⁻¹ * Fm (dm c S) (fun x => x) n r)

noncomputable def W1b (S b : ℝ) : ℝ := (1 + 2 * ((b + 1) * exp S)) * ((2 * b + 1) * Mb S b) + (1 + 2 * ((b + 1) * exp S)) * (2 * b + 1)

noncomputable def W2b (S b : ℝ) : ℝ := (1 + 2 * ((b + 1) * exp S)) * ((2 + 2 * (2 * b + 1) ^ 2 * Mb S b ^ 2 * S) * Mb S b) +
  2 * ((2 * b + 1) * Mb S b) ^ 2 + ((1 + 2 * ((b + 1) * exp S)) * 2 + 2 * (2 * b + 1) ^ 2)

theorem dm_bounds {c S b : ℝ} (c0 : 0 ≤ c) (c1 : c ≤ 1) (S0 : 0 ≤ S) :
    (∀ r r' θ, |r| ≤ b → |r'| ≤ b → |dm c S r θ - dm c S r' θ| ≤ W1b S b * |r - r'|) ∧
    ∀ r δ θ, |r| ≤ b → |r + δ| ≤ b → |r - δ| ≤ b → |dm c S (r + δ) θ + dm c S (r - δ) θ - 2 * dm c S r θ| ≤ W2b S b * δ ^ 2 := by
  have m : S ∈ Icc 0 S := ⟨S0, le_rfl⟩
  have m0 : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl, S0⟩
  have B : ∀ {r}, |r| ≤ b → ∀ θ, Bd c S ((b + 1) * exp S) (st0 r θ) := fun hr θ => st0_bd c S0 hr θ
  have B0 : ∀ {r}, |r| ≤ b → ∀ θ, |(st0 r θ).2| ≤ (b + 1) * exp S := fun {r} hr θ => by
    have := (B hr θ).2 0 m0; rwa [(flowR_spec c (st0_mem r θ)).1] at this
  constructor
  · intro r r' θ hr hr'
    have b0 : 0 ≤ b := (abs_nonneg _).trans hr
    have ϱ0 : 0 ≤ (b + 1) * exp S := by positivity
    have h1 := mR_1 ((B hr θ).2 S m) ((B hr' θ).2 S m)
    have h2 := mR_1 (B0 hr θ) (B0 hr' θ)
    have h3 := z1 c0 c1 ϱ0 (B hr θ) (B hr' θ) m
    have h4 := st0_r hr hr' θ
    have M0 : 0 < Mb S b := exp_pos _
    change _ ≤ _ * Mb S b at h3
    have e : dm c S r θ - dm c S r' θ = (mR (flowR c S (st0 r θ)) - mR (flowR c S (st0 r' θ))) - (mR (st0 r θ) - mR (st0 r' θ)) := by
      simp only [dm]; ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    calc _ ≤ (1 + 2 * ((b + 1) * exp S)) * ((2 * b + 1) * |r - r'| * Mb S b) + (1 + 2 * ((b + 1) * exp S)) * ((2 * b + 1) * |r - r'|) := by
          refine add_le_add (h1.trans ?_) (h2.trans (mul_le_mul_of_nonneg_left h4 (by positivity)))
          exact mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_right h4 M0.le)) (by positivity)
      _ = _ := by rw [W1b]; ring
  · intro r δ θ hr h1 h2
    have b0 : 0 ≤ b := (abs_nonneg _).trans hr
    have ϱ0 : 0 ≤ (b + 1) * exp S := by positivity
    have M0 : 0 < Mb S b := exp_pos _
    have a1 := st0_r h1 hr θ
    have a2 := st0_r h2 hr θ
    rw [show r + δ - r = δ by ring] at a1
    rw [show r - δ - r = -δ by ring, abs_neg] at a2
    have b1 := pow_le_pow_left₀ (norm_nonneg _) a1 2
    have b2 := pow_le_pow_left₀ (norm_nonneg _) a2 2
    rw [mul_pow, sq_abs] at b1 b2
    have f1 : _ ≤ (2 * b + 1) * |δ| * Mb S b := (z1 c0 c1 ϱ0 (B h1 θ) (B hr θ) m).trans (mul_le_mul_of_nonneg_right a1 M0.le)
    have f2 : _ ≤ (2 * b + 1) * |δ| * Mb S b := (z1 c0 c1 ϱ0 (B h2 θ) (B hr θ) m).trans (mul_le_mul_of_nonneg_right a2 M0.le)
    have g1 := pow_le_pow_left₀ (norm_nonneg _) f1 2
    have g2 := pow_le_pow_left₀ (norm_nonneg _) f2 2
    have e2 : ((2 * b + 1) * |δ| * Mb S b) ^ 2 = ((2 * b + 1) * Mb S b) ^ 2 * δ ^ 2 := by
      rw [mul_right_comm, mul_pow _ (|δ|), sq_abs]
    rw [e2] at g1 g2
    have k := z2 c0 c1 S0 ϱ0 (B hr θ) (B h1 θ) (B h2 θ) m
    have k2 : ‖flowR c S (st0 (r + δ) θ) + flowR c S (st0 (r - δ) θ) - (2 : ℝ) • flowR c S (st0 r θ)‖ ≤
        (2 + 2 * (2 * b + 1) ^ 2 * Mb S b ^ 2 * S) * Mb S b * δ ^ 2 := by
      refine k.trans ?_
      change _ * Mb S b ≤ _
      calc _ ≤ (2 * δ ^ 2 + 2 * (2 * b + 1) ^ 2 * δ ^ 2 * Mb S b ^ 2 * S) * Mb S b := by
            refine mul_le_mul_of_nonneg_right (add_le_add (st0_2 r δ θ) ?_) M0.le
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) S0
        _ = _ := by ring
    have h3 := mR_2 (p₁ := flowR c S (st0 (r + δ) θ)) (p₂ := flowR c S (st0 (r - δ) θ)) ((B hr θ).2 S m)
    have h4 := mR_2 (p₁ := st0 (r + δ) θ) (p₂ := st0 (r - δ) θ) (B0 hr θ)
    have e : dm c S (r + δ) θ + dm c S (r - δ) θ - 2 * dm c S r θ =
        (mR (flowR c S (st0 (r + δ) θ)) + mR (flowR c S (st0 (r - δ) θ)) - 2 * mR (flowR c S (st0 r θ))) -
        (mR (st0 (r + δ) θ) + mR (st0 (r - δ) θ) - 2 * mR (st0 r θ)) := by simp only [dm]; ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    calc _ ≤ ((1 + 2 * ((b + 1) * exp S)) * ((2 + 2 * (2 * b + 1) ^ 2 * Mb S b ^ 2 * S) * Mb S b * δ ^ 2) +
            (((2 * b + 1) * Mb S b) ^ 2 * δ ^ 2 + ((2 * b + 1) * Mb S b) ^ 2 * δ ^ 2)) +
          ((1 + 2 * ((b + 1) * exp S)) * (2 * δ ^ 2) + ((2 * b + 1) ^ 2 * δ ^ 2 + (2 * b + 1) ^ 2 * δ ^ 2)) := by
          refine add_le_add (h3.trans (add_le_add (mul_le_mul_of_nonneg_left k2 (by positivity)) (add_le_add g1 g2)))
            (h4.trans (add_le_add (mul_le_mul_of_nonneg_left (st0_2 r δ θ) (by positivity)) (add_le_add b1 b2)))
      _ = _ := by rw [W2b]; ring

theorem dm_cont {c S : ℝ} (c0 : 0 ≤ c) (c1 : c ≤ 1) (S0 : 0 ≤ S) (r : ℝ) : Continuous (dm c S r) := by
  have cs : Continuous fun θ => st0 r θ := by unfold st0; fun_prop
  have cf : Continuous fun θ => flowR c S (st0 r θ) := by
    refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (|r| * Mb S |r|)) fun θ θ' => ?_).continuous
    have M0 : 0 < Mb S |r| := exp_pos _
    rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, Real.dist_eq]
    refine (z1 c0 c1 (by positivity) (st0_bd c S0 le_rfl θ) (st0_bd c S0 le_rfl θ') ⟨S0, le_rfl⟩).trans ?_
    calc _ ≤ |r| * |θ - θ'| * Mb S |r| := mul_le_mul_of_nonneg_right (st0_t le_rfl θ θ') M0.le
      _ = _ := by ring
  unfold dm mR
  exact ((cf.fst).sub (cf.snd.pow 2)).sub ((cs.fst).sub (cs.snd.pow 2))

/-- The bound for the source. -/
noncomputable def Vb (c S : ℝ) (n : ℕ) (b : ℝ) : ℝ := c / 12 * ((Zn n)⁻¹ * ((W1b S b + W2b S b) * π))

theorem gs_bounds {c S : ℝ} (n : ℕ) (c0 : 0 ≤ c) (c1 : c ≤ 1) (S0 : 0 ≤ S) : EB (Vb c S n) ∧ (∀ b, 0 ≤ b → 0 ≤ Vb c S n b) ∧
    (∀ b r r', |r| ≤ b → |r'| ≤ b → |gs c S n r - gs c S n r'| ≤ Vb c S n b * |r - r'|) ∧
    ∀ b r δ, |r| ≤ b → |r + δ| ≤ b → |r - δ| ≤ b → |gs c S n (r + δ) + gs c S n (r - δ) - 2 * gs c S n r| ≤ Vb c S n b * δ ^ 2 := by
  have Z0 := inv_pos.mpr (Zn_pos n)
  have p0 := pi_pos
  have w1 : ∀ b, 0 ≤ b → 0 ≤ W1b S b := fun b hb => by have : 0 < Mb S b := exp_pos _; unfold W1b; positivity
  have w2 : ∀ b, 0 ≤ b → 0 ≤ W2b S b := fun b hb => by have : 0 < Mb S b := exp_pos _; unfold W2b; positivity
  refine ⟨?_, fun b hb => ?_, fun b r r' hr hr' => ?_, fun b r δ hr h1 h2 => ?_⟩
  · have M := EB_Mb S0
    have i2 : EB fun b => 2 * b + 1 := ((EB.const 2).mul EB.id).add (EB.const 1)
    have q : EB fun b => 1 + 2 * ((b + 1) * exp S) := (EB.const 1).add ((EB.const 2).mul ((EB.id.add (EB.const 1)).mul (EB.const _)))
    have e1 : EB (W1b S) := (q.mul (i2.mul M)).add (q.mul i2)
    have e2 : EB (W2b S) := ((q.mul (((EB.const 2).add ((((EB.const 2).mul (i2.pow 2)).mul (M.pow 2)).mul (EB.const S))).mul M)).add
      ((EB.const 2).mul ((i2.mul M).pow 2))).add ((q.mul (EB.const 2)).add ((EB.const 2).mul (i2.pow 2)))
    exact (EB.const _).mul ((EB.const _).mul ((e1.add e2).mul (EB.const π)))
  · have := w1 b hb; have := w2 b hb; unfold Vb; positivity
  · have b0 : 0 ≤ b := (abs_nonneg _).trans hr
    have k := Fm_d (Φ := dm c S) (A := fun x => x) continuous_id n (dm_cont c0 c1 S0 r) (dm_cont c0 c1 S0 r')
      fun θ => (dm_bounds c0 c1 S0).1 r r' θ hr hr'
    have e : gs c S n r - gs c S n r' = c / 12 * ((Zn n)⁻¹ * (Fm (dm c S) (fun x => x) n r - Fm (dm c S) (fun x => x) n r')) := by
      simp only [gs]; ring
    rw [e, abs_mul, abs_mul, abs_of_pos Z0, abs_of_nonneg (show 0 ≤ c / 12 by positivity)]
    calc _ ≤ c / 12 * ((Zn n)⁻¹ * (W1b S b * |r - r'| * π)) := by gcongr
      _ ≤ c / 12 * ((Zn n)⁻¹ * ((W1b S b + W2b S b) * |r - r'| * π)) := by have := w2 b b0; gcongr; linarith
      _ = _ := by rw [Vb]; ring
  · have b0 : 0 ≤ b := (abs_nonneg _).trans hr
    have k := Fm_sd (Φ := dm c S) (A := fun x => x) continuous_id n (dm_cont c0 c1 S0 r) (dm_cont c0 c1 S0 (r + δ)) (dm_cont c0 c1 S0 (r - δ))
      fun θ => (dm_bounds c0 c1 S0).2 r δ θ hr h1 h2
    have e : gs c S n (r + δ) + gs c S n (r - δ) - 2 * gs c S n r = c / 12 * ((Zn n)⁻¹ *
        (Fm (dm c S) (fun x => x) n (r + δ) + Fm (dm c S) (fun x => x) n (r - δ) - 2 * Fm (dm c S) (fun x => x) n r)) := by
      simp only [gs]; ring
    rw [e, abs_mul, abs_mul, abs_of_pos Z0, abs_of_nonneg (show 0 ≤ c / 12 by positivity)]
    calc _ ≤ c / 12 * ((Zn n)⁻¹ * (W2b S b * δ ^ 2 * π)) := by gcongr
      _ ≤ c / 12 * ((Zn n)⁻¹ * ((W1b S b + W2b S b) * δ ^ 2 * π)) := by have := w1 b b0; gcongr; linarith
      _ = _ := by rw [Vb]; ring

/-! ### The equation on the state space -/

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem ph_L0 (z : Phase E) : ph (L0 : E → ℝ) (DKD 1) z = -(1 / 24) + (cod E : ℝ)⁻¹ / 12 * mR (red z) := by
  rw [ph, const_DKD.1, const_DKD.2, phiD_eq, phiD_L0]; rfl

theorem red_fl (S : ℝ) (z : Phase E) : red (fl (L0 : E → ℝ) S z) = flowR (cod E : ℝ)⁻¹ S (red z) := by
  rw [fl, fld_G, G_pull, red_flow]

variable [MeasurableSpace E] [BorelSpace E]

theorem src_red (S : ℝ) (x : E) : src (L0 : E → ℝ) (DKD 1) S x =
    ∫ u : Dir E, (cod E : ℝ)⁻¹ / 12 * (mR (flowR (cod E : ℝ)⁻¹ S (red (x, u))) - mR (red (x, u))) ∂unif E := by
  rw [src]
  refine integral_congr_ae (.of_forall fun u => ?_)
  simp only [ph_L0, red_fl]; ring

variable [Nontrivial E]

theorem int_rot (g : E ≃ₗᵢ[ℝ] E) {F : Dir E → ℝ} (mF : Measurable F) : ∫ u, F (rotD g u) ∂unif E = ∫ u, F u ∂unif E := by
  have mr : Measurable (rotD g : Dir E → Dir E) := (g.continuous.comp continuous_subtype_val).measurable.subtype_mk
  conv_rhs => rw [← LargeSquare.unif_rot g]
  rw [integral_map mr.aemeasurable mF.aestronglyMeasurable]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
theorem red_rot (g : E ≃ₗᵢ[ℝ] E) (x : E) (u : Dir E) : red (g x, rotD g u) = red (x, u) := by
  simp only [red]
  change (‖g x‖ ^ 2, ⟪g x, g (u : E)⟫) = _
  rw [g.norm_map, g.inner_map_map]

/-- **The solution is radial.** -/
theorem radial (hD : 3 ≤ Module.finrank ℝ E) {S lam : ℝ} (S0 : 0 < S) (l0 : 0 < lam) {a : E → ℝ} (ca : Continuous a) {A : ℝ}
    (ba : ∀ x, |a x| ≤ A * wt lam x) (ea : ∀ x, a x - ∫ y, a y ∂Pk L0 S x = src L0 (DKD 1) S x) (a0 : ∫ x, a x ∂stdGaussian E = 0)
    {x y : E} (h : ‖x‖ = ‖y‖) : a x = a y := by
  obtain ⟨g, rfl⟩ := LargeSquare.exists_rot h
  haveI := markov_Pk (E := E) tame_L0 S
  obtain ⟨q, K₁, C, ρ, M', D, Er⟩ := erg_flow (E := E) rot_L0 tame_L0 hD S0 l0
  have cag : Continuous fun x => a (g x) := ca.comp g.continuous
  have mfl : ∀ x : E, Measurable fun u : Dir E => (fl (L0 : E → ℝ) S (x, u)).1 := fun x => (meas_fend tame_L0 S).comp measurable_prodMk_left
  have mst : (stdGaussian E).map g = stdGaussian E := stdGaussian_map g
  refine congrFun (solve_unique Er D ca.measurable cag.measurable (A := A) (A' := A) ba (fun z => ?_) ea (fun z => ?_) (by rw [pos_L0]; exact a0) ?_) x
  · have := ba (g z); rwa [wt, g.norm_map] at this
  · have e1 : ∫ y, a (g y) ∂Pk L0 S z = ∫ y, a y ∂Pk L0 S (g z) := by
      rw [int_Pk tame_L0 S cag.measurable, int_Pk tame_L0 S ca.measurable, ← int_rot g (F := fun u => a (fl L0 S (g z, u)).1) (ca.measurable.comp (mfl (g z)))]
      refine integral_congr_ae (.of_forall fun u => ?_)
      have := LargeSquare.flow_rot g S (z, u)
      simp only [fl, fld_G]
      exact (congrArg (fun w : Phase E => a w.1) this).symm
    have e2 : src L0 (DKD 1) S (g z) = src L0 (DKD 1) S z := by
      have mm : Measurable fun u : Dir E => (cod E : ℝ)⁻¹ / 12 * (mR (flowR (cod E : ℝ)⁻¹ S (red (g z, u))) - mR (red (g z, u))) := by
        have mred : Measurable fun u : Dir E => red (g z, u) := by unfold red; fun_prop
        have mm : Measurable mR := by unfold mR; fun_prop
        exact ((mm.comp ((measurable_flowR _ _).comp mred)).sub (mm.comp mred)).const_mul _
      rw [src_red, src_red, ← int_rot g mm]
      simp only [red_rot]
    rw [e1, ea (g z), e2]
  · rw [pos_L0]
    have := integral_map (μ := stdGaussian E) (φ := g) g.continuous.measurable.aemeasurable (f := a) ca.measurable.aestronglyMeasurable
    rw [mst, a0] at this
    exact this.symm

/-- **Regularity of the solution**: Lipschitz in `|x|²`, and second differences `O(|v|²)`. -/
theorem reg (hD : 3 ≤ Module.finrank ℝ E) {S lam : ℝ} (hS : S ∈ Ioo 0 (π / √(3 * (cod E : ℝ)⁻¹))) (l0 : 0 < lam) {a : E → ℝ} (ca : Continuous a)
    {A : ℝ} (ba : ∀ x, |a x| ≤ A * wt lam x) (ea : ∀ x, a x - ∫ y, a y ∂Pk L0 S x = src L0 (DKD 1) S x) (a0 : ∫ x, a x ∂stdGaussian E = 0) :
    ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧
      (∀ b, ∀ x y : E, ‖x‖ ≤ b → ‖y‖ ≤ b → |a x - a y| ≤ C * exp (B * b) * |‖x‖ ^ 2 - ‖y‖ ^ 2|) ∧
      ∀ b, ∀ x v : E, ‖x + v‖ ≤ b → ‖x - v‖ ≤ b → |a (x + v) + a (x - v) - 2 * a x| ≤ C * exp (B * b) * ‖v‖ ^ 2 := by
  obtain ⟨n, hn⟩ : ∃ n, Module.finrank ℝ E = n + 3 := ⟨Module.finrank ℝ E - 3, by omega⟩
  have hc : (0 : ℝ) < (cod E : ℝ)⁻¹ := by
    have : (0 : ℝ) < cod E := by unfold cod; exact_mod_cast (by omega : 0 < Module.finrank ℝ E - 1)
    positivity
  have c1 := (c_bounds (E := E) (by omega)).2
  set c : ℝ := (cod E : ℝ)⁻¹ with hcE
  have S0 := hS.1
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  have rad := fun {x y : E} (h : ‖x‖ = ‖y‖) => radial hD S0 l0 ca ba ea a0 h
  have ne : ∀ r : ℝ, ‖r • e‖ = |r| := fun r => by rw [norm_smul, he, mul_one, Real.norm_eq_abs]
  have A0 : 0 ≤ A := by
    have := (abs_nonneg _).trans (ba 0); rw [wt, norm_zero, mul_zero, exp_zero, mul_one] at this; exact this
  set f : ℝ → ℝ := fun r => a (r • e)
  have cf : Continuous f := ca.comp (by fun_prop)
  have af : ∀ x, a x = f ‖x‖ := fun x => rad (by rw [ne, abs_norm])
  obtain ⟨g1, g2, g3, g4⟩ := gs_bounds n hc.le c1 S0.le
  have cA : Continuous fun ρ => f √ρ := cf.comp Real.continuous_sqrt
  have mred : ∀ x : E, Measurable fun u : Dir E => red (x, u) := fun x => by unfold red; fun_prop
  have mm : Measurable mR := by unfold mR; fun_prop
  have ev : ∀ r, f (-r) = f r := fun r => rad (by rw [ne, ne, abs_neg])
  have H : Eqn c S n f (gs c S n) (fun b => A * exp (lam * b)) (Vb c S n) := by
    refine ⟨cf, ev, (EB.const A).mul ?_, fun b hb => by positivity, fun b r hr => ?_, g1, g2, g3, g4, fun r => ?_⟩
    · simpa using EB.exp l0.le 0
    · refine (ba (r • e)).trans ?_
      rw [wt, ne]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr l0.le)) A0
    · have h1 := ea (r • e)
      rw [int_Pk tame_L0 S ca.measurable, src_red] at h1
      have e1 : ∀ u : Dir E, a (fl (L0 : E → ℝ) S (r • e, u)).1 = (fun p => f √(flowR c S p).1) (red (r • e, u)) := fun u => by
        rw [af]
        simp only
        rw [hcE, ← red_fl]
        simp only [red]
        rw [Real.sqrt_sq (norm_nonneg _)]
      simp only [e1] at h1
      rw [mean_angle hn he (G := fun p => f √(flowR c S p).1) (cA.measurable.comp (measurable_flowR c S).fst) r,
        mean_angle hn he (G := fun p => c / 12 * (mR (flowR c S p) - mR p)) (((mm.comp (measurable_flowR c S)).sub mm).const_mul _) r] at h1
      have e2 : ∫ θ in (0 : ℝ)..π, c / 12 * (mR (flowR c S (st0 r θ)) - mR (st0 r θ)) * sin θ ^ (n + 1) =
          c / 12 * Fm (dm c S) (fun x => x) n r := by
        rw [Fm, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun θ _ => ?_
        simp only [dm]; ring
      rw [e2] at h1
      have e3 : gs c S n r = (Zn n)⁻¹ * (c / 12 * Fm (dm c S) (fun x => x) n r) := by rw [gs]; ring
      rw [e3, ← h1]
      change f r = f r - _ + _
      rw [Fm]
      simp only [Ph]; ring
  obtain ⟨M, ⟨C, B, C0, B0, eM⟩, M0, hM⟩ := sd hc c1 hS H
  have M1 : ∀ b, 0 ≤ b → M b ≤ C * exp (B * b) := fun b hb => (le_abs_self _).trans (eM b hb)
  have key : ∀ b, 0 ≤ b → ∀ r r', |r| ≤ b → |r'| ≤ b → |f r - f r'| ≤ M b / 2 * |r ^ 2 - r' ^ 2| := fun b hb r r' hr hr' =>
    sq cf ev (hM b) hr hr'
  refine ⟨C, B, C0, B0, fun b x y hx hy => ?_, fun b x v h1 h2 => ?_⟩
  · have b0 : 0 ≤ b := (norm_nonneg _).trans hx
    rw [af x, af y]
    refine (key b b0 _ _ (by rwa [abs_norm]) (by rwa [abs_norm])).trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    linarith [M0 b b0, M1 b b0]
  · have b0 : 0 ≤ b := (norm_nonneg _).trans h1
    have hx : ‖x‖ ≤ b := by
      have e : x = (1 / 2 : ℝ) • ((x + v) + (x - v)) := by module
      rw [e, norm_smul]
      have := norm_add_le (x + v) (x - v)
      rw [Real.norm_of_nonneg (by norm_num)]
      linarith
    rw [af (x + v), af (x - v), af x]
    have p := parallelogram_law_with_norm ℝ x v
    have dv : |‖x + v‖ - ‖x - v‖| ≤ 2 * ‖v‖ := by
      refine (abs_norm_sub_norm_le _ _).trans ?_
      have e : x + v - (x - v) = (2 : ℝ) • v := by module
      rw [e, norm_smul, Real.norm_of_nonneg zero_le_two]
    have s0 := norm_nonneg (x + v)
    have s1 := norm_nonneg (x - v)
    have x0 := norm_nonneg x
    have v0 := norm_nonneg v
    generalize ‖x + v‖ = s at *
    generalize ‖x - v‖ = s' at *
    generalize ‖x‖ = t at *
    generalize ‖v‖ = w at *
    have k1 := hM b ((s + s') / 2) ((s - s') / 2) (by rw [show (s + s') / 2 + (s - s') / 2 = s by ring, abs_of_nonneg s0]; exact h1)
      (by rw [show (s + s') / 2 - (s - s') / 2 = s' by ring, abs_of_nonneg s1]; exact h2)
    rw [show (s + s') / 2 + (s - s') / 2 = s by ring, show (s + s') / 2 - (s - s') / 2 = s' by ring] at k1
    have k2 := key b b0 ((s + s') / 2) t (by rw [abs_of_nonneg (by linarith)]; linarith) (by rwa [abs_of_nonneg x0])
    have q1 : ((s - s') / 2) ^ 2 ≤ w ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) dv 2
      rw [sq_abs] at this; nlinarith
    have q2 : ((s + s') / 2) ^ 2 - t ^ 2 = w ^ 2 - ((s - s') / 2) ^ 2 := by nlinarith
    rw [q2, abs_of_nonneg (show 0 ≤ w ^ 2 - ((s - s') / 2) ^ 2 by linarith)] at k2
    have e : f s + f s' - 2 * f t = (f s + f s' - 2 * f ((s + s') / 2)) + 2 * (f ((s + s') / 2) - f t) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul 2, abs_two]
    have := mul_le_mul_of_nonneg_right (M1 b b0) (sq_nonneg w)
    have e2 : M b * ((s - s') / 2) ^ 2 + 2 * (M b / 2 * (w ^ 2 - ((s - s') / 2) ^ 2)) = M b * w ^ 2 := by ring
    linarith

end RTS.CausticSol
