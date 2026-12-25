import RTS.Bias.Overdamped.OverdampedDecaySum
import RTS.Directional.PoissonEquation.KineticOneStep

/-!
# One step against the generator (paper: `prop:langevin-poisson`)

`gen s ψ x = Dψ(x) s(x) + Δψ(x)`. One step of size `1/n` changes `ψ` on average by `gen ψ / n` up to an error of relative size `1/√n`. The weight of the
error has a larger exponent than the weight of the derivatives of `ψ`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace RTS.OverStep

open ShiftedNoise OverChain OverBounds OverSmooth OverDrift OverDecay DerivNorm OverDeriv OverPotential
open ChainBounds (Force)
open ChainGenerator (taylor3 quad_mean norm_fderiv1 second_le)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The sum of the second derivatives. -/
noncomputable def lap (ψ : E → ℝ) (x : E) : ℝ :=
  ∑ i, fderiv ℝ (fderiv ℝ ψ) x (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E i)

/-- The generator of the overdamped Langevin equation. -/
noncomputable def gen (s : E → E) (ψ : E → ℝ) (x : E) : ℝ := fderiv ℝ ψ x (s x) + lap ψ x

variable [MeasurableSpace E] [BorelSpace E] {s : E → E} {S : ℕ → ℝ}

theorem Ex_one (hs : Continuous s) {n : ℕ} {ψ : E → ℝ} (hψ : Measurable ψ) (z : E) :
    Ex s n ψ 1 z = ∫ ζ, ψ (stp s (1 / n) z ζ) ∂stdGaussian E := by
  have ms : Measurable fun ζ => ψ (stp s (1 / n) z ζ) :=
    hψ.comp ((continuous_stp hs).measurable.comp (measurable_const.prodMk measurable_id))
  have mp := measurePreserving_eval_infinitePi (fun _ : ℕ => stdGaussian E) 0
  have := integral_map (μ := PN E) mp.measurable.aemeasurable (f := fun ζ => ψ (stp s (1 / n) z ζ)) ms.aestronglyMeasurable
  rw [show (PN E).map (Function.eval 0) = stdGaussian E from mp.map_eq] at this
  exact this.symm

theorem exp_norm_int (r : ℝ) : Integrable (fun ζ : E => exp (r * ‖ζ‖)) (stdGaussian E) := by
  obtain ⟨B, -, hB⟩ := ChainSmooth.lintegral_exp_norm (E := E) r
  exact ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal (.of_forall fun o => (exp_pos _).le)).mpr (hB.trans_lt ENNReal.ofReal_lt_top)⟩

/-- The error of one step, for functions with three derivatives below `A exp (θ' V)`. -/
def Err (s : E → E) (θ' θ C : ℝ) : Prop := ∀ (ψ : E → ℝ) (A : ℝ), ContDiff ℝ ∞ ψ → (∀ z, dn 3 ψ z ≤ A * exp (θ' * V z)) → ∀ n : ℕ, 1 ≤ n → ∀ z,
  |n * (Ex s n ψ 1 z - ψ z) - gen s ψ z| ≤ C * A * √(1 / n) * exp (θ * V z)

theorem gen_error (hs : Force s S) {θ' : ℝ} (t0 : 0 ≤ θ') : ∃ θ C : ℝ, θ' ≤ θ ∧ 0 ≤ C ∧ Err s θ' θ C := by
  have cs := hs.smooth.continuous
  obtain ⟨c, hc⟩ : ∃ c, c = ‖s 0‖ + S 1 := ⟨_, rfl⟩
  have c0 : 0 ≤ c := by rw [hc]; exact add_nonneg (norm_nonneg _) ((norm_nonneg _).trans (hs.bound 1 le_rfl 0))
  obtain ⟨r, hr⟩ : ∃ r, r = 2 * (θ' + 1) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = ∫ ζ : E, exp (r * ‖ζ‖) ∂stdGaussian E := ⟨_, rfl⟩
  have B0 : 0 ≤ B := by rw [hB]; exact integral_nonneg fun _ => (exp_pos _).le
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = θ' + (θ' + 1) * c := ⟨_, rfl⟩
  refine ⟨θ, 6 * B + 1, by rw [hθ]; exact le_add_of_nonneg_right (by positivity), by positivity, ?_⟩
  intro ψ A hψ hA n hn z
  have A0 : 0 ≤ A := nonneg_of_mul_nonneg_left ((dn_nonneg 3 ψ 0).trans (hA 0)) (exp_pos _)
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0 : ℝ) < n := by linarith
  obtain ⟨h, hh⟩ : ∃ h, h = 1 / (n : ℝ) := ⟨_, rfl⟩
  have h0 : 0 < h := by rw [hh]; positivity
  have h1 : h ≤ 1 := by rw [hh, div_le_one n0]; exact n1
  have nh : n * h = 1 := by rw [hh]; field_simp
  have hsq := sq_sqrt h0.le
  have hs0 : 0 < √h := sqrt_pos.mpr h0
  have hs1 : √h ≤ 1 := sqrt_le_one.mpr h1
  have hsh : h ≤ √h := by nlinarith
  have Vz := V_nonneg z
  obtain ⟨g, hg⟩ : ∃ g, g = ‖s z‖ := ⟨_, rfl⟩
  have g0 : 0 ≤ g := by rw [hg]; exact norm_nonneg _
  have gV : g ≤ c * V z := by rw [hg, hc]; exact growthV hs z
  let p : E := h • s z
  let J : E →L[ℝ] E := √(2 * h) • ContinuousLinearMap.id ℝ E
  have hJ : ∀ ζ, J ζ = √(2 * h) • ζ := fun ζ => rfl
  have stpe : ∀ ζ, stp s h z ζ = z + (p + J ζ) := fun ζ => by rw [hJ, stp, add_assoc]
  have nΔ : ∀ ζ, ‖p + J ζ‖ ≤ √h * (g + 2 * ‖ζ‖) := fun ζ => by
    have a1 : ‖p‖ ≤ √h * g := by
      change ‖h • s z‖ ≤ _
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos h0, hg]; gcongr
    have a2 : ‖J ζ‖ ≤ √h * (2 * ‖ζ‖) := by
      rw [hJ, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg _), sqrt_mul (by norm_num)]
      have : √(2 : ℝ) ≤ 2 := by rw [sqrt_le_left (by norm_num)]; norm_num
      calc √2 * √h * ‖ζ‖ ≤ 2 * √h * ‖ζ‖ := by gcongr
        _ = _ := by ring
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ √h * g + √h * (2 * ‖ζ‖) := add_le_add a1 a2
      _ = _ := by ring
  obtain ⟨D, hD⟩ : ∃ D, D = fderiv ℝ ψ z := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = fderiv ℝ (fderiv ℝ ψ) z := ⟨_, rfl⟩
  obtain ⟨qi, qm⟩ := quad_mean D Q p J
  -- the remainder
  let R : E → ℝ := fun ζ => ψ (stp s h z ζ) - ψ z - (D (p + J ζ) + 1 / 2 * Q (p + J ζ) (p + J ζ))
  have ms : Measurable fun ζ => ψ (stp s h z ζ) := hψ.continuous.measurable.comp
    ((continuous_stp cs).measurable.comp (measurable_const.prodMk measurable_id))
  have Rb : ∀ ζ, ‖R ζ‖ ≤ (h * √h * (6 * A * exp (θ * V z))) * exp (r * ‖ζ‖) := by
    intro ζ
    have r0 := norm_nonneg ζ
    obtain ⟨q, hq⟩ : ∃ q, q = g + 2 * ‖ζ‖ := ⟨_, rfl⟩
    have q0 : 0 ≤ q := by rw [hq]; positivity
    have nq := nΔ ζ
    rw [← hq] at nq
    have t := taylor3 hψ z (p + J ζ) (M := A * exp (θ' * (V z + q))) (by
      intro t ht
      refine (le_dn le_rfl ψ _).trans ((hA _).trans ?_)
      refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ t0)) A0
      refine (V_add _ _).trans (add_le_add le_rfl ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      calc t * ‖p + J ζ‖ ≤ 1 * (√h * q) := mul_le_mul ht.2 nq (norm_nonneg _) zero_le_one
        _ ≤ 1 * (1 * q) := by gcongr
        _ = q := by ring)
    have e : R ζ = ψ (z + (p + J ζ)) - ψ z - fderiv ℝ ψ z (p + J ζ) - 1 / 2 * fderiv ℝ (fderiv ℝ ψ) z (p + J ζ) (p + J ζ) := by
      simp only [R, stpe, hD, hQ]; ring
    rw [e]
    refine t.trans ?_
    have cu := Real.pow_div_factorial_le_exp q q0 3
    rw [div_le_iff₀ (by positivity), show ((3 : ℕ).factorial : ℝ) = 6 by norm_num [Nat.factorial]] at cu
    calc _ ≤ A * exp (θ' * (V z + q)) * (√h * q) ^ 3 := by gcongr
      _ = A * exp (θ' * (V z + q)) * (√h ^ 2 * √h * q ^ 3) := by ring
      _ ≤ A * exp (θ' * (V z + q)) * (h * √h * (exp q * 6)) := by rw [hsq]; gcongr
      _ = h * √h * (6 * A * exp (θ' * (V z + q) + q)) := by rw [exp_add]; ring
      _ ≤ h * √h * (6 * A * exp (θ * V z + r * ‖ζ‖)) := by
          have : θ' * (V z + q) + q ≤ θ * V z + r * ‖ζ‖ := by
            have := mul_le_mul_of_nonneg_left gV (by positivity : 0 ≤ θ' + 1)
            rw [hθ, hr, hq]; linarith
          gcongr
      _ = _ := by rw [exp_add]; ring
  have mR : Measurable R := (ms.sub_const _).sub (by fun_prop)
  have iR : Integrable R (stdGaussian E) := ((exp_norm_int r).const_mul _).mono' mR.aestronglyMeasurable (.of_forall Rb)
  have IR : |∫ ζ, R ζ ∂stdGaussian E| ≤ h * √h * (6 * A * exp (θ * V z)) * B := by
    refine (norm_integral_le_of_norm_le ((exp_norm_int r).const_mul _) (.of_forall Rb)).trans (le_of_eq ?_)
    rw [integral_const_mul, hB]
  have ex : Ex s n ψ 1 z - ψ z = (∫ ζ, R ζ ∂stdGaussian E) + (D p + 1 / 2 * Q p p +
      1 / 2 * ∑ i, Q (J (stdOrthonormalBasis ℝ E i)) (J (stdOrthonormalBasis ℝ E i))) := by
    rw [Ex_one cs hψ.continuous.measurable, ← hh, ← qm, ← integral_add iR qi]
    have : (fun ζ => ψ (stp s h z ζ)) = fun ζ => (R ζ + (D (p + J ζ) + 1 / 2 * Q (p + J ζ) (p + J ζ))) + ψ z := by
      funext ζ; simp only [R]; ring
    have iS : Integrable (fun ζ => R ζ + (D (p + J ζ) + 1 / 2 * Q (p + J ζ) (p + J ζ))) (stdGaussian E) := iR.add qi
    rw [this, integral_add iS (integrable_const _)]
    simp
  -- the generator
  have Dp : D p = h * D (s z) := by change D (h • s z) = _; rw [map_smul, smul_eq_mul]
  have sm : ∀ (r : ℝ) (e : E), Q (r • e) (r • e) = r * r * Q e e := fun r e => by
    rw [Q.map_smul₂, map_smul]; simp only [smul_eq_mul]; ring
  have Qp : Q p p = h * h * Q (s z) (s z) := sm h (s z)
  have sumQ : ∑ i, Q (J (stdOrthonormalBasis ℝ E i)) (J (stdOrthonormalBasis ℝ E i)) = 2 * h * lap ψ z := by
    rw [lap, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [hJ, sm, mul_self_sqrt (by positivity), hQ]
  have fin : n * (Ex s n ψ 1 z - ψ z) - gen s ψ z = n * (∫ ζ, R ζ ∂stdGaussian E) + h * (1 / 2 * Q (s z) (s z)) := by
    rw [ex, gen, sumQ, Dp, Qp, ← hD]
    linear_combination (D (s z) + lap ψ z + h * (1 / 2 * Q (s z) (s z))) * nh
  have t1 : |n * ∫ ζ, R ζ ∂stdGaussian E| ≤ √h * (6 * A * exp (θ * V z)) * B := by
    rw [abs_mul, abs_of_pos n0]
    calc _ ≤ n * (h * √h * (6 * A * exp (θ * V z)) * B) := by gcongr
      _ = (n * h) * (√h * (6 * A * exp (θ * V z)) * B) := by ring
      _ = _ := by rw [nh, one_mul]
  have t2 : |h * (1 / 2 * Q (s z) (s z))| ≤ √h * (A * exp (θ * V z)) := by
    have a1 : |Q (s z) (s z)| ≤ A * exp (θ' * V z) * g * g := by
      rw [hQ, hg]
      refine (second_le ψ z (s z) (s z)).trans ?_
      have : ‖iteratedFDeriv ℝ 2 ψ z‖ ≤ A * exp (θ' * V z) := (le_dn (by norm_num) ψ z).trans (hA z)
      gcongr
    have a2 := Real.pow_div_factorial_le_exp g g0 2
    rw [div_le_iff₀ (by positivity), show ((2 : ℕ).factorial : ℝ) = 2 by norm_num [Nat.factorial]] at a2
    rw [abs_mul, abs_of_pos h0, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    refine mul_le_mul hsh ?_ (by positivity) hs0.le
    calc 1 / 2 * |Q (s z) (s z)| ≤ 1 / 2 * (A * exp (θ' * V z) * g * g) := by gcongr
      _ = 1 / 2 * (A * exp (θ' * V z)) * g ^ 2 := by ring
      _ ≤ 1 / 2 * (A * exp (θ' * V z)) * (exp g * 2) := by gcongr
      _ = A * exp (θ' * V z + g) := by rw [exp_add]; ring
      _ ≤ _ := by
          have : θ' * V z + g ≤ θ * V z := by
            have : 0 ≤ θ' * c * V z := by positivity
            rw [hθ]; linarith
          gcongr
  rw [fin, ← hh]
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ √h * (6 * A * exp (θ * V z)) * B + √h * (A * exp (θ * V z)) := add_le_add t1 t2
    _ = _ := by ring

end RTS.OverStep
