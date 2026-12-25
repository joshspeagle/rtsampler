import RTS.Bias.ShortTrajectories.ShortTwoTrajectories
import RTS.Bias.RadialTargets.DoeblinRadial

/-!
# A Doeblin condition for short trajectories (paper: `thm:clean-general`, regular targets)

`Short X S κ r η δ`: near the origin the trajectory of length `S` is close to a straight line, and from every point of the ball of radius `r` a cap of
directions leads inwards by at least `η`, down to the length `5S/4`.

* `doeblin`: then a fixed number of steps has a common part, uniformly over the ball and over all such `X`. The chain first moves inwards, then two
  steps bring it close to the origin, and two more steps spread its mass over a ball (`GapTwo.two`).
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal

namespace RTS.GapSteer

open Sampler BiasKernel GapTwo

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The conditions on a trajectory of length `S`. -/
structure Short (X : E → Dir E → E) (S κ r η δ : ℝ) : Prop where
  meas : Measurable fun p : E × Dir E => X p.1 p.2
  pos : ∀ (x : E) (u : Dir E), ‖x‖ ≤ 4 * S → ‖X x u - x - S • (u : E)‖ ≤ κ * S
  dif : ∀ (x x' : E) (u u' : Dir E), ‖x‖ ≤ 4 * S → ‖x'‖ ≤ 4 * S →
    ‖X x u - X x' u' - (x - x') - S • ((u : E) - u')‖ ≤ κ * (‖x - x'‖ + S * ‖(u : E) - u'‖)
  inw : ∀ x : E, ‖x‖ ≤ r → ∃ u₀ : Dir E, ∀ u : Dir E, ‖(u : E) - u₀‖ ≤ δ → ‖X x u‖ ≤ max (5 / 4 * S) (‖x‖ - η)

/-- The kernel. -/
noncomputable def kx (X : E → Dir E → E) : Kernel E E := ker (unif E) fun p : E × Dir E => X p.1 p.2

section chain

variable {T : Kernel E E}

/-- Two blocks of steps. -/
theorem step_low {A B C : Set E} {q P : ℝ≥0∞} {n k : ℕ} (mB : MeasurableSet B) (mC : MeasurableSet C) (h1 : ∀ x ∈ A, q ≤ (T ^ n) x B)
    (h2 : ∀ y ∈ B, P ≤ (T ^ k) y C) : ∀ x ∈ A, q * P ≤ (T ^ (n + k)) x C := fun x hx => by
  rw [Kernel.pow_add_apply_eq_lintegral T n k x mC]
  calc q * P ≤ (T ^ n) x B * P := mul_le_mul' (h1 x hx) le_rfl
    _ = ∫⁻ _ in B, P ∂(T ^ n) x := by rw [setLIntegral_const, mul_comm]
    _ ≤ ∫⁻ y in B, (T ^ k) y C ∂(T ^ n) x := setLIntegral_mono' mB fun y hy => h2 y hy
    _ ≤ _ := setLIntegral_le_lintegral _ _

end chain

variable [Nontrivial E] {X : E → Dir E → E}

theorem kx_apply (mX : Measurable fun p : E × Dir E => X p.1 p.2) (x : E) {A : Set E} (hA : MeasurableSet A) :
    kx X x A = unif E {u | X x u ∈ A} := by
  have m1 : Measurable fun u : Dir E => X x u := mX.comp measurable_prodMk_left
  rw [kx, ker_apply mX, Measure.map_apply m1 hA]; rfl

theorem kx_sq (mX : Measurable fun p : E × Dir E => X p.1 p.2) (x : E) {A : Set E} (hA : MeasurableSet A) :
    (kx X ^ 2) x A = ∫⁻ u, ∫⁻ u', A.indicator 1 (X (X x u) u') ∂unif E ∂unif E := by
  have mI : Measurable (A.indicator (1 : E → ℝ≥0∞)) := measurable_one.indicator hA
  have e1 : ∀ y, kx X y A = ∫⁻ u', A.indicator 1 (X y u') ∂unif E := fun y => by
    rw [← lintegral_indicator_one hA, kx, lintegral_ker mX mI]
  rw [show (2 : ℕ) = 1 + 1 from rfl, Kernel.pow_add_apply_eq_lintegral (kx X) 1 1 x hA, pow_one]
  simp only [e1]
  have m2 : Measurable fun y => ∫⁻ u', A.indicator (1 : E → ℝ≥0∞) (X y u') ∂unif E := (mI.comp mX).lintegral_prod_right'
  rw [kx, lintegral_ker mX m2]

/-- In dimension at least two a short vector is the sum of two directions. -/
theorem two_dirs (hD : 2 ≤ Module.finrank ℝ E) (v : E) (hv : ‖v‖ ≤ 2) : ∃ u u' : Dir E, (u : E) + u' = v := by
  obtain ⟨w, hw, hwv⟩ : ∃ w : E, ‖w‖ = 1 ∧ ⟪v, w⟫ = 0 := by
    have f : 0 < Module.finrank ℝ (ℝ ∙ v)ᗮ := by
      have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ v)
      have h2 : Module.finrank ℝ (ℝ ∙ v) ≤ 1 := (finrank_span_le_card ({v} : Set E)).trans (by simp)
      omega
    haveI := Module.nontrivial_of_finrank_pos f
    obtain ⟨w, hw⟩ := exists_ne (0 : (ℝ ∙ v)ᗮ)
    have wn : ‖(w : E)‖ ≠ 0 := by simpa using hw
    refine ⟨‖(w : E)‖⁻¹ • (w : E), by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ wn], ?_⟩
    rw [inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.2, mul_zero]
  obtain ⟨s, s0, hs⟩ : ∃ s : ℝ, 0 ≤ s ∧ s ^ 2 = 1 - ‖v‖ ^ 2 / 4 := ⟨√(1 - ‖v‖ ^ 2 / 4), sqrt_nonneg _, sq_sqrt (by nlinarith [norm_nonneg v])⟩
  have n : ∀ σ : ℝ, σ ^ 2 = 1 → ‖(1 / 2 : ℝ) • v + (σ * s) • w‖ = 1 := fun σ hσ => by
    have : ‖(1 / 2 : ℝ) • v + (σ * s) • w‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right, hwv, hw]
      simp only [Real.norm_eq_abs, mul_one, mul_zero, add_zero, sq_abs]
      rw [mul_pow, sq_abs, mul_pow, hs, hσ]; ring
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp this
  refine ⟨⟨(1 / 2 : ℝ) • v + (1 * s) • w, by simpa using n 1 (by norm_num)⟩, ⟨(1 / 2 : ℝ) • v + (-1 * s) • w, by simpa using n (-1) (by norm_num)⟩, ?_⟩
  change (1 / 2 : ℝ) • v + (1 * s) • w + ((1 / 2 : ℝ) • v + (-1 * s) • w) = v
  module

/-- **A Doeblin condition for short trajectories.** -/
theorem doeblin (hD : 2 ≤ Module.finrank ℝ E) : ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 / 8 ∧ ∀ r η δ : ℝ, 0 ≤ r → 0 < η → 0 < δ → ∃ (n₀ : ℕ) (ε : ℝ), 1 ≤ n₀ ∧ 0 < ε ∧
    ∀ (S : ℝ) (X : E → Dir E → E), 0 < S → 5 / 4 * S ≤ r → Short X S κ r η δ →
      ∃ ν : Measure E, ENNReal.ofReal ε ≤ ν univ ∧ ∀ x, ‖x‖ ≤ r → ν ≤ (kx X ^ n₀) x := by
  obtain ⟨κ', r₁, κ0, κ8, r0, r1, ν, ν0, νt, tw⟩ := two (E := E) hD
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = min κ' (r₁ / 8) := ⟨_, rfl⟩
  have k0 : 0 < κ := by rw [hκ]; positivity
  have k1 : κ ≤ κ' := by rw [hκ]; exact min_le_left _ _
  have k2 : κ ≤ r₁ / 8 := by rw [hκ]; exact min_le_right _ _
  refine ⟨κ, k0, k1.trans κ8, fun r η δ hr η0 δ0 => ?_⟩
  obtain ⟨p, p0, cap⟩ := BiasShoot.cap (E := E) δ0
  obtain ⟨p', p0', cap'⟩ := BiasShoot.cap (E := E) (show 0 < r₁ / 4 by positivity)
  obtain ⟨n, hn⟩ := exists_nat_ge (r / η)
  have hn' : r - n * η ≤ 0 := by rw [div_le_iff₀ η0] at hn; linarith
  refine ⟨n + 2 + 2, p ^ n * p' ^ 2 * (ν univ).toReal, by omega, by have := ENNReal.toReal_pos ν0 νt; positivity, fun S X S0 hS hX => ?_⟩
  have mX := hX.meas
  haveI : IsMarkovKernel (kx X) := markov_ker mX
  have msc : Measurable fun y : E => S • y := by fun_prop
  let c : ℝ≥0∞ := ENNReal.ofReal p ^ n * ENNReal.ofReal p' ^ 2
  refine ⟨c • ν.map fun y => S • y, ?_, fun x hx => ?_⟩
  · rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply msc MeasurableSet.univ, preimage_univ, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow p0.le, ENNReal.ofReal_pow p0'.le, ENNReal.ofReal_toReal νt]
  -- inwards
  obtain ⟨A, hA⟩ : ∃ A : ℕ → Set E, A = fun k : ℕ => {y : E | ‖y‖ ≤ max (5 / 4 * S) (r - k * η)} := ⟨_, rfl⟩
  have mA : ∀ k, MeasurableSet (A k) := fun k => by rw [hA]; exact measurableSet_le measurable_norm measurable_const
  have mb : ∀ t : ℝ, MeasurableSet {y : E | ‖y‖ ≤ t} := fun t => measurableSet_le measurable_norm measurable_const
  have st : ∀ k, ∀ y ∈ A k, ENNReal.ofReal p ≤ kx X y (A (k + 1)) := fun k y hy => by
    have hy1 : ‖y‖ ≤ max (5 / 4 * S) (r - k * η) := by rw [hA] at hy; exact hy
    have k0 : (0:ℝ) ≤ k * η := by positivity
    obtain ⟨u₀, hu⟩ := hX.inw y (hy1.trans (max_le hS (by linarith)))
    rw [kx_apply mX y (mA _)]
    refine (cap u₀).trans (measure_mono fun u hu' => ?_)
    rw [hA]
    change ‖X y u‖ ≤ max (5 / 4 * S) (r - ((k + 1 : ℕ) : ℝ) * η)
    refine (hu u hu').trans (max_le (le_max_left _ _) ?_)
    push_cast
    rcases le_max_iff.mp hy1 with h1 | h1
    · exact le_max_of_le_left (by linarith)
    · exact le_max_of_le_right (by linarith)
  have c1 := BiasDoeblin.chain mA st n
  have sA : ∀ x : E, ‖x‖ ≤ r → ENNReal.ofReal p ^ n ≤ (kx X ^ n) x {y : E | ‖y‖ ≤ 5 / 4 * S} := fun x hx => by
    refine (c1 x (by rw [hA]; exact hx.trans (le_max_of_le_right (by simp)))).trans (measure_mono fun y hy => ?_)
    rw [hA] at hy
    exact (show ‖y‖ ≤ _ from hy).trans (max_le le_rfl (by linarith))
  -- to the origin
  have s2 : ∀ y ∈ {y : E | ‖y‖ ≤ 5 / 4 * S}, ENNReal.ofReal p' ^ 2 ≤ (kx X ^ 2) y {z : E | ‖z‖ ≤ r₁ * S} := fun y hy => by
    have hy' : ‖y‖ ≤ 5 / 4 * S := hy
    obtain ⟨u₀, u₀', hu⟩ := two_dirs hD (-(S⁻¹ • y)) (by
      rw [norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ S0]; linarith)
    have go : ∀ u u' : Dir E, ‖(u : E) - u₀‖ ≤ r₁ / 4 → ‖(u' : E) - u₀'‖ ≤ r₁ / 4 → ‖X (X y u) u'‖ ≤ r₁ * S := fun u u' h1 h2 => by
      have q1 := hX.pos y u (by linarith)
      have n1 : ‖X y u‖ ≤ 4 * S := by
        have : ‖X y u‖ ≤ ‖X y u - y - S • (u : E)‖ + ‖y‖ + ‖S • (u : E)‖ := by
          calc ‖X y u‖ = ‖(X y u - y - S • (u : E)) + y + S • (u : E)‖ := by congr 1; abel
            _ ≤ _ := norm_add₃_le
        rw [norm_smul, norm_dir, Real.norm_of_nonneg S0.le, mul_one] at this
        have : κ * S ≤ 1 / 8 * S := by gcongr; exact k1.trans κ8
        linarith
      have q2 := hX.pos (X y u) u' n1
      have e : S • ((u₀ : E) + u₀') = -y := by rw [hu, smul_neg, smul_smul, mul_inv_cancel₀ S0.ne', one_smul]
      have split : X (X y u) u' = (X (X y u) u' - X y u - S • (u' : E)) + (X y u - y - S • (u : E)) + (S • ((u : E) - u₀) + S • ((u' : E) - u₀')) := by
        have : S • ((u : E) - u₀) + S • ((u' : E) - u₀') = S • (u : E) + S • (u' : E) - S • ((u₀ : E) + u₀') := by module
        rw [this, e]; abel
      rw [split]
      refine norm_add₃_le.trans ?_
      have n3 := norm_add_le (S • ((u : E) - u₀)) (S • ((u' : E) - u₀'))
      rw [norm_smul, norm_smul, Real.norm_of_nonneg S0.le] at n3
      have g1 : S * ‖(u : E) - u₀‖ ≤ S * (r₁ / 4) := by gcongr
      have g2 : S * ‖(u' : E) - u₀'‖ ≤ S * (r₁ / 4) := by gcongr
      have g3 : κ * S ≤ r₁ / 8 * S := by gcongr
      nlinarith
    rw [kx_sq mX y (mb _), sq]
    have mc : ∀ v : Dir E, MeasurableSet {u : Dir E | ‖(u : E) - v‖ ≤ r₁ / 4} := fun v => measurableSet_le (by fun_prop) measurable_const
    calc ENNReal.ofReal p' * ENNReal.ofReal p' ≤ ENNReal.ofReal p' * unif E {u : Dir E | ‖(u : E) - u₀‖ ≤ r₁ / 4} := mul_le_mul' le_rfl (cap' _)
      _ = ∫⁻ _ in {u : Dir E | ‖(u : E) - u₀‖ ≤ r₁ / 4}, ENNReal.ofReal p' ∂unif E := by rw [setLIntegral_const]
      _ ≤ ∫⁻ u in {u : Dir E | ‖(u : E) - u₀‖ ≤ r₁ / 4}, ∫⁻ u', {z : E | ‖z‖ ≤ r₁ * S}.indicator 1 (X (X y u) u') ∂unif E ∂unif E := by
          refine setLIntegral_mono' (mc _) fun u h1 => ?_
          calc ENNReal.ofReal p' ≤ unif E {u' : Dir E | ‖(u' : E) - u₀'‖ ≤ r₁ / 4} := cap' _
            _ = ∫⁻ u', {u' : Dir E | ‖(u' : E) - u₀'‖ ≤ r₁ / 4}.indicator 1 u' ∂unif E := (lintegral_indicator_one (mc _)).symm
            _ ≤ _ := lintegral_mono fun u' => by
                by_cases h2 : u' ∈ {u' : Dir E | ‖(u' : E) - u₀'‖ ≤ r₁ / 4}
                · rw [indicator_of_mem h2, indicator_of_mem (show X (X y u) u' ∈ {z : E | ‖z‖ ≤ r₁ * S} from go u u' h1 h2)]; rfl
                · rw [indicator_of_notMem h2]; exact zero_le
      _ ≤ _ := setLIntegral_le_lintegral _ _
  -- the common part
  have s3 : ∀ z : E, ‖z‖ ≤ r₁ * S → ∀ B, MeasurableSet B → (ν.map fun y => S • y) B ≤ (kx X ^ 2) z B := fun z hz B hB => by
    let Y : E → Dir E → E := fun a u => S⁻¹ • X (S • a) u
    have nS : ∀ {a : E}, ‖a‖ ≤ 4 → ‖S • a‖ ≤ 4 * S := fun {a} ha => by rw [norm_smul, Real.norm_of_nonneg S0.le]; nlinarith
    have hY : Str Y κ' := by
      refine ⟨(mX.comp ((measurable_const_smul S |>.comp measurable_fst).prodMk measurable_snd)).const_smul S⁻¹, fun a u ha => ?_, fun a a' u u' ha ha' => ?_⟩
      · have q := hX.pos (S • a) u (nS ha)
        have e : Y a u - a - u = S⁻¹ • (X (S • a) u - S • a - S • (u : E)) := by
          simp only [Y, smul_sub, smul_smul, inv_mul_cancel₀ S0.ne', one_smul]
        rw [e, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ S0]
        nlinarith
      · have q := hX.dif (S • a) (S • a') u u' (nS ha) (nS ha')
        have e : Y a u - Y a' u' - (a - a') - ((u : E) - u') = S⁻¹ • (X (S • a) u - X (S • a') u' - (S • a - S • a') - S • ((u : E) - u')) := by
          simp only [Y, smul_sub, smul_smul, inv_mul_cancel₀ S0.ne', one_smul]
        rw [e, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ S0]
        rw [← smul_sub S a a', norm_smul, Real.norm_of_nonneg S0.le] at q
        calc _ ≤ κ * (S * ‖a - a'‖ + S * ‖(u : E) - u'‖) := by rwa [smul_sub S a a'] at q
          _ ≤ κ' * (S * ‖a - a'‖ + S * ‖(u : E) - u'‖) := by gcongr
          _ = _ := by ring
    have t := tw Y hY (S⁻¹ • z) (by rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ S0]; linarith) _ (msc hB)
    rw [Measure.map_apply msc hB, kx_sq mX z hB]
    refine t.trans (le_of_eq ?_)
    refine lintegral_congr fun u => lintegral_congr fun u' => ?_
    have e1 : S • Y (Y (S⁻¹ • z) u) u' = X (X z u) u' := by
      simp only [Y, smul_smul, mul_inv_cancel₀ S0.ne', one_smul]
    by_cases hb : X (X z u) u' ∈ B
    · rw [indicator_of_mem hb, indicator_of_mem (show Y (Y (S⁻¹ • z) u) u' ∈ (fun y : E => S • y) ⁻¹' B from by rw [mem_preimage, e1]; exact hb)]; rfl
    · rw [indicator_of_notMem hb, indicator_of_notMem (show Y (Y (S⁻¹ • z) u) u' ∉ (fun y : E => S • y) ⁻¹' B from by rw [mem_preimage, e1]; exact hb)]
  refine Measure.le_iff.mpr fun B hB => ?_
  rw [Measure.smul_apply, smul_eq_mul]
  have t1 := step_low (T := kx X) (A := {x : E | ‖x‖ ≤ r}) (mb _) (mb _) sA s2
  exact step_low (T := kx X) (A := {x : E | ‖x‖ ≤ r}) (mb _) hB t1 (fun z hz => s3 z hz B hB) x hx

end RTS.GapSteer
