import RTS.Bias.ShortTrajectories.ShortDoeblin

/-!
# A Doeblin condition for short trajectories with noise (paper: `res:tempering`, `res:state-noise`, `thm:gauss`)

A step with noise is a step of a random map. If the maps have the properties `Short` with common constants on an event of probability at least `g`, then a fixed number of
steps has a common part. The chain first moves inwards, then two steps bring it close to the origin, and two more steps spread its mass over a ball
(`GapTwo.two_maps`). Each step gives one factor `g`.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal

namespace RTS.GapNoiseDoeblin

open Sampler BiasKernel GapTwo GapSteer

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

section kernel

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → E → Dir E → E} {Gd : Set Ω}

/-- The kernel of a random map. -/
noncomputable def kn (P : Measure Ω) (X : Ω → E → Dir E → E) : Kernel E E := ker ((unif E).prod P) fun p : E × (Dir E × Ω) => X p.2.2 p.1 p.2.1

theorem kn_lint (mX : Measurable fun p : E × (Dir E × Ω) => X p.2.2 p.1 p.2.1) {f : E → ℝ≥0∞} (hf : Measurable f) (x : E) :
    ∫⁻ y, f y ∂kn P X x = ∫⁻ ω, ∫⁻ u, f (X ω x u) ∂unif E ∂P := by
  have m1 : Measurable fun θ : Dir E × Ω => f (X θ.2 x θ.1) := hf.comp (mX.comp (measurable_const.prodMk measurable_id))
  rw [kn, lintegral_ker mX hf]
  exact lintegral_prod_symm _ m1.aemeasurable

/-- One step. -/
theorem one_low (mX : Measurable fun p : E × (Dir E × Ω) => X p.2.2 p.1 p.2.1) (mG : MeasurableSet Gd) {A : Set E} (hA : MeasurableSet A) {c : ℝ≥0∞} (x : E)
    (H : ∀ ω ∈ Gd, c ≤ unif E {u | X ω x u ∈ A}) : c * P Gd ≤ kn P X x A := by
  have mI : Measurable (A.indicator (1 : E → ℝ≥0∞)) := measurable_one.indicator hA
  rw [← lintegral_indicator_one hA, kn_lint mX mI, ← setLIntegral_const]
  refine (setLIntegral_mono' mG fun ω hω => ?_).trans (setLIntegral_le_lintegral _ _)
  have m1 : Measurable fun u : Dir E => X ω x u := mX.comp (f := fun u : Dir E => (x, (u, ω))) (by fun_prop)
  have : ∫⁻ u, A.indicator 1 (X ω x u) ∂unif E = unif E {u | X ω x u ∈ A} := lintegral_indicator_one (m1 hA)
  rw [this]; exact H ω hω

/-- Two steps. -/
theorem two_low (mX : Measurable fun p : E × (Dir E × Ω) => X p.2.2 p.1 p.2.1) (mG : MeasurableSet Gd) {A : Set E} (hA : MeasurableSet A) {c : ℝ≥0∞} (x : E)
    (H : ∀ ω ∈ Gd, ∀ ω' ∈ Gd, c ≤ ∫⁻ u, ∫⁻ u', A.indicator 1 (X ω' (X ω x u) u') ∂unif E ∂unif E) : c * P Gd * P Gd ≤ (kn P X ^ 2) x A := by
  haveI : IsMarkovKernel (kn P X) := markov_ker mX
  have mI : Measurable (A.indicator (1 : E → ℝ≥0∞)) := measurable_one.indicator hA
  have e1 : ∀ y, kn P X y A = ∫⁻ ω', ∫⁻ u', A.indicator 1 (X ω' y u') ∂unif E ∂P := fun y => by rw [← lintegral_indicator_one hA, kn_lint mX mI]
  rw [show (2 : ℕ) = 1 + 1 from rfl, Kernel.pow_add_apply_eq_lintegral (kn P X) 1 1 x hA, pow_one, kn_lint mX ((kn P X).measurable_coe hA), ← setLIntegral_const]
  refine (setLIntegral_mono' mG fun ω hω => ?_).trans (setLIntegral_le_lintegral _ _)
  simp only [e1]
  have m1 : Measurable fun q : (Dir E × Ω) × Dir E => A.indicator (1 : E → ℝ≥0∞) (X q.1.2 (X ω x q.1.1) q.2) := by
    have a1 : Measurable fun u : Dir E => X ω x u := mX.comp (f := fun u : Dir E => (x, (u, ω))) (by fun_prop)
    exact mI.comp (mX.comp (f := fun q : (Dir E × Ω) × Dir E => (X ω x q.1.1, (q.2, q.1.2))) ((a1.comp (measurable_fst.comp measurable_fst)).prodMk (by fun_prop)))
  have m2 : Measurable fun q : Dir E × Ω => ∫⁻ u', A.indicator (1 : E → ℝ≥0∞) (X q.2 (X ω x q.1) u') ∂unif E := m1.lintegral_prod_right'
  rw [lintegral_lintegral_swap (f := fun u ω' => ∫⁻ u', A.indicator (1 : E → ℝ≥0∞) (X ω' (X ω x u) u') ∂unif E) m2.aemeasurable, ← setLIntegral_const]
  exact (setLIntegral_mono' mG fun ω' hω' => H ω hω ω' hω').trans (setLIntegral_le_lintegral _ _)

end kernel

/-- Two short trajectories that start in directions near `u₀` and `u₀'` with `u₀ + u₀' = -y/S` end near the origin. -/
theorem to_origin (hD : 2 ≤ Module.finrank ℝ E) {κ r₁ r η δ S p' : ℝ} (r0 : 0 < r₁) (κ8 : κ ≤ 1 / 8) (k2 : κ ≤ r₁ / 8) (S0 : 0 < S)
    (cap' : ∀ u₀ : Dir E, ENNReal.ofReal p' ≤ unif E {u : Dir E | ‖(u : E) - u₀‖ ≤ r₁ / 4}) {X X' : E → Dir E → E} (hX : Short X S κ r η δ)
    (hX' : Short X' S κ r η δ) {y : E} (hy : ‖y‖ ≤ 5 / 4 * S) :
    ENNReal.ofReal p' ^ 2 ≤ ∫⁻ u, ∫⁻ u', {z : E | ‖z‖ ≤ r₁ * S}.indicator 1 (X' (X y u) u') ∂unif E ∂unif E := by
  obtain ⟨u₀, u₀', hu⟩ := two_dirs hD (-(S⁻¹ • y)) (by
    rw [norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ S0]; linarith)
  have go : ∀ u u' : Dir E, ‖(u : E) - u₀‖ ≤ r₁ / 4 → ‖(u' : E) - u₀'‖ ≤ r₁ / 4 → ‖X' (X y u) u'‖ ≤ r₁ * S := fun u u' h1 h2 => by
    have q1 := hX.pos y u (by linarith)
    have n1 : ‖X y u‖ ≤ 4 * S := by
      have : ‖X y u‖ ≤ ‖X y u - y - S • (u : E)‖ + ‖y‖ + ‖S • (u : E)‖ := by
        calc ‖X y u‖ = ‖(X y u - y - S • (u : E)) + y + S • (u : E)‖ := by congr 1; abel
          _ ≤ _ := norm_add₃_le
      rw [norm_smul, norm_dir, Real.norm_of_nonneg S0.le, mul_one] at this
      have : κ * S ≤ 1 / 8 * S := by gcongr
      linarith
    have q2 := hX'.pos (X y u) u' n1
    have e : S • ((u₀ : E) + u₀') = -y := by rw [hu, smul_neg, smul_smul, mul_inv_cancel₀ S0.ne', one_smul]
    have split : X' (X y u) u' = (X' (X y u) u' - X y u - S • (u' : E)) + (X y u - y - S • (u : E)) + (S • ((u : E) - u₀) + S • ((u' : E) - u₀')) := by
      have : S • ((u : E) - u₀) + S • ((u' : E) - u₀') = S • (u : E) + S • (u' : E) - S • ((u₀ : E) + u₀') := by module
      rw [this, e]; abel
    rw [split]
    refine norm_add₃_le.trans ?_
    have n3 := norm_add_le (S • ((u : E) - u₀)) (S • ((u' : E) - u₀'))
    rw [norm_smul, norm_smul, Real.norm_of_nonneg S0.le] at n3
    have g1 : S * ‖(u : E) - u₀‖ ≤ S * (r₁ / 4) := by gcongr
    have g2 : S * ‖(u' : E) - u₀'‖ ≤ S * (r₁ / 4) := by gcongr
    have g3 : κ * S ≤ r₁ / 8 * S := by gcongr
    have g4 : 0 < r₁ * S := mul_pos r0 S0
    linarith
  have mc : ∀ v : Dir E, MeasurableSet {u : Dir E | ‖(u : E) - v‖ ≤ r₁ / 4} := fun v => measurableSet_le (by fun_prop) measurable_const
  rw [sq]
  calc ENNReal.ofReal p' * ENNReal.ofReal p' ≤ ENNReal.ofReal p' * unif E {u : Dir E | ‖(u : E) - u₀‖ ≤ r₁ / 4} := mul_le_mul' le_rfl (cap' _)
    _ = ∫⁻ _ in {u : Dir E | ‖(u : E) - u₀‖ ≤ r₁ / 4}, ENNReal.ofReal p' ∂unif E := by rw [setLIntegral_const]
    _ ≤ ∫⁻ u in {u : Dir E | ‖(u : E) - u₀‖ ≤ r₁ / 4}, ∫⁻ u', {z : E | ‖z‖ ≤ r₁ * S}.indicator 1 (X' (X y u) u') ∂unif E ∂unif E := by
        refine setLIntegral_mono' (mc _) fun u h1 => ?_
        calc ENNReal.ofReal p' ≤ unif E {u' : Dir E | ‖(u' : E) - u₀'‖ ≤ r₁ / 4} := cap' _
          _ = ∫⁻ u', {u' : Dir E | ‖(u' : E) - u₀'‖ ≤ r₁ / 4}.indicator 1 u' ∂unif E := (lintegral_indicator_one (mc _)).symm
          _ ≤ _ := lintegral_mono fun u' => by
              by_cases h2 : u' ∈ {u' : Dir E | ‖(u' : E) - u₀'‖ ≤ r₁ / 4}
              · rw [indicator_of_mem h2, indicator_of_mem (show X' (X y u) u' ∈ {z : E | ‖z‖ ≤ r₁ * S} from go u u' h1 h2)]; rfl
              · rw [indicator_of_notMem h2]; exact zero_le
    _ ≤ _ := setLIntegral_le_lintegral _ _

/-- The rescaled map. -/
theorem rescale {κ κ' r η δ S : ℝ} (k1 : κ ≤ κ') (S0 : 0 < S) {X : E → Dir E → E} (hX : Short X S κ r η δ) : Str (fun a u => S⁻¹ • X (S • a) u) κ' := by
  have nS : ∀ {a : E}, ‖a‖ ≤ 4 → ‖S • a‖ ≤ 4 * S := fun {a} ha => by
    rw [norm_smul, Real.norm_of_nonneg S0.le, mul_comm]; exact mul_le_mul_of_nonneg_right ha S0.le
  refine ⟨(hX.meas.comp ((measurable_const_smul S |>.comp measurable_fst).prodMk measurable_snd)).const_smul S⁻¹, fun a u ha => ?_, fun a a' u u' ha ha' => ?_⟩
  · have q := hX.pos (S • a) u (nS ha)
    have e : S⁻¹ • X (S • a) u - a - u = S⁻¹ • (X (S • a) u - S • a - S • (u : E)) := by
      simp only [smul_sub, smul_smul, inv_mul_cancel₀ S0.ne', one_smul]
    rw [e, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ S0]
    nlinarith
  · have q := hX.dif (S • a) (S • a') u u' (nS ha) (nS ha')
    have e : S⁻¹ • X (S • a) u - S⁻¹ • X (S • a') u' - (a - a') - ((u : E) - u') = S⁻¹ • (X (S • a) u - X (S • a') u' - (S • a - S • a') - S • ((u : E) - u')) := by
      simp only [smul_sub, smul_smul, inv_mul_cancel₀ S0.ne', one_smul]
    rw [e, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ S0]
    rw [← smul_sub S a a', norm_smul, Real.norm_of_nonneg S0.le] at q
    calc _ ≤ κ * (S * ‖a - a'‖ + S * ‖(u : E) - u'‖) := by rwa [smul_sub S a a'] at q
      _ ≤ κ' * (S * ‖a - a'‖ + S * ‖(u : E) - u'‖) := by gcongr
      _ = _ := by ring

/-- **A Doeblin condition for short trajectories with noise.** The constants depend on the noise only through the bound `g` for the probability of the good event. -/
theorem doeblin_noise (hD : 2 ≤ Module.finrank ℝ E) : ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 / 8 ∧ ∀ r η δ g : ℝ, 0 ≤ r → 0 < η → 0 < δ → 0 < g → ∃ (n₀ : ℕ) (ε : ℝ), 1 ≤ n₀ ∧ 0 < ε ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (S : ℝ) (X : Ω → E → Dir E → E) (Gd : Set Ω), 0 < S → 5 / 4 * S ≤ r →
      (Measurable fun p : E × (Dir E × Ω) => X p.2.2 p.1 p.2.1) → MeasurableSet Gd → ENNReal.ofReal g ≤ P Gd → (∀ ω ∈ Gd, Short (X ω) S κ r η δ) →
        ∃ ν : Measure E, ENNReal.ofReal ε ≤ ν univ ∧ ∀ x, ‖x‖ ≤ r → ν ≤ (kn P X ^ n₀) x := by
  obtain ⟨κ', r₁, κ0, κ8, r0, r1, ν, ν0, νt, tw⟩ := two_maps (E := E) hD
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = min κ' (r₁ / 8) := ⟨_, rfl⟩
  have k0 : 0 < κ := by rw [hκ]; positivity
  have k1 : κ ≤ κ' := by rw [hκ]; exact min_le_left _ _
  have k2 : κ ≤ r₁ / 8 := by rw [hκ]; exact min_le_right _ _
  refine ⟨κ, k0, k1.trans κ8, fun r η δ g hr η0 δ0 g0 => ?_⟩
  obtain ⟨p, p0, cap⟩ := BiasShoot.cap (E := E) δ0
  obtain ⟨p', p0', cap'⟩ := BiasShoot.cap (E := E) (show 0 < r₁ / 4 by positivity)
  obtain ⟨n, hn⟩ := exists_nat_ge (r / η)
  have hn' : r - n * η ≤ 0 := by rw [div_le_iff₀ η0] at hn; linarith
  refine ⟨n + 2 + 2, (p * g) ^ n * (p' ^ 2 * g * g) * (g * g) * (ν univ).toReal, by omega, by have := ENNReal.toReal_pos ν0 νt; positivity,
    fun Ω _ P _ S X Gd S0 hS mX mG hP hX => ?_⟩
  haveI : IsMarkovKernel (kn P X) := markov_ker mX
  have msc : Measurable fun y : E => S • y := by fun_prop
  let c : ℝ≥0∞ := (ENNReal.ofReal p * ENNReal.ofReal g) ^ n * (ENNReal.ofReal p' ^ 2 * ENNReal.ofReal g * ENNReal.ofReal g) * (ENNReal.ofReal g * ENNReal.ofReal g)
  refine ⟨c • ν.map fun y => S • y, ?_, fun x hx => ?_⟩
  · rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply msc MeasurableSet.univ, preimage_univ, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal νt,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul p0.le, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow p0'.le, ENNReal.ofReal_mul g0.le]
  -- inwards
  obtain ⟨A, hA⟩ : ∃ A : ℕ → Set E, A = fun k : ℕ => {y : E | ‖y‖ ≤ max (5 / 4 * S) (r - k * η)} := ⟨_, rfl⟩
  have mA : ∀ k, MeasurableSet (A k) := fun k => by rw [hA]; exact measurableSet_le measurable_norm measurable_const
  have mb : ∀ t : ℝ, MeasurableSet {y : E | ‖y‖ ≤ t} := fun t => measurableSet_le measurable_norm measurable_const
  have st : ∀ k, ∀ y ∈ A k, ENNReal.ofReal p * ENNReal.ofReal g ≤ kn P X y (A (k + 1)) := fun k y hy => by
    have hy1 : ‖y‖ ≤ max (5 / 4 * S) (r - k * η) := by rw [hA] at hy; exact hy
    have k0 : (0:ℝ) ≤ k * η := by positivity
    refine (mul_le_mul' le_rfl hP).trans (one_low mX mG (mA _) y fun ω hω => ?_)
    obtain ⟨u₀, hu⟩ := (hX ω hω).inw y (hy1.trans (max_le hS (by linarith)))
    refine (cap u₀).trans (measure_mono fun u hu' => ?_)
    rw [hA]
    change ‖X ω y u‖ ≤ max (5 / 4 * S) (r - ((k + 1 : ℕ) : ℝ) * η)
    refine (hu u hu').trans (max_le (le_max_left _ _) ?_)
    push_cast
    rcases le_max_iff.mp hy1 with h1 | h1
    · exact le_max_of_le_left (by linarith)
    · exact le_max_of_le_right (by linarith)
  have c1 := BiasDoeblin.chain mA st n
  have sA : ∀ x : E, ‖x‖ ≤ r → (ENNReal.ofReal p * ENNReal.ofReal g) ^ n ≤ (kn P X ^ n) x {y : E | ‖y‖ ≤ 5 / 4 * S} := fun x hx => by
    refine (c1 x (by rw [hA]; exact hx.trans (le_max_of_le_right (by simp)))).trans (measure_mono fun y hy => ?_)
    rw [hA] at hy
    exact (show ‖y‖ ≤ _ from hy).trans (max_le le_rfl (by linarith))
  -- to the origin
  have s2 : ∀ y ∈ {y : E | ‖y‖ ≤ 5 / 4 * S}, ENNReal.ofReal p' ^ 2 * ENNReal.ofReal g * ENNReal.ofReal g ≤ (kn P X ^ 2) y {z : E | ‖z‖ ≤ r₁ * S} := fun y hy =>
    (mul_le_mul' (mul_le_mul' le_rfl hP) hP).trans (two_low mX mG (mb _) y fun ω hω ω' hω' => to_origin hD r0 (k1.trans κ8) k2 S0 cap' (hX ω hω) (hX ω' hω') hy)
  -- the common part
  have s3 : ∀ z : E, ‖z‖ ≤ r₁ * S → ∀ B, MeasurableSet B → (ν.map fun y => S • y) B * ENNReal.ofReal g * ENNReal.ofReal g ≤ (kn P X ^ 2) z B := fun z hz B hB => by
    refine (mul_le_mul' (mul_le_mul' le_rfl hP) hP).trans (two_low mX mG hB z fun ω hω ω' hω' => ?_)
    have t := tw _ _ (rescale k1 S0 (hX ω hω)) (rescale k1 S0 (hX ω' hω')) (S⁻¹ • z) (by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ S0]; linarith) _ (msc hB)
    rw [Measure.map_apply msc hB]
    refine t.trans (le_of_eq ?_)
    refine lintegral_congr fun u => lintegral_congr fun u' => ?_
    have e1 : S • (S⁻¹ • X ω' (S • (S⁻¹ • X ω (S • (S⁻¹ • z)) u)) u') = X ω' (X ω z u) u' := by
      simp only [smul_smul, mul_inv_cancel₀ S0.ne', one_smul]
    by_cases hb : X ω' (X ω z u) u' ∈ B
    · rw [indicator_of_mem hb, indicator_of_mem (show S⁻¹ • X ω' (S • (S⁻¹ • X ω (S • (S⁻¹ • z)) u)) u' ∈ (fun y : E => S • y) ⁻¹' B from by rw [mem_preimage, e1]; exact hb)]; rfl
    · rw [indicator_of_notMem hb, indicator_of_notMem (show S⁻¹ • X ω' (S • (S⁻¹ • X ω (S • (S⁻¹ • z)) u)) u' ∉ (fun y : E => S • y) ⁻¹' B from by rw [mem_preimage, e1]; exact hb)]
  refine Measure.le_iff.mpr fun B hB => ?_
  rw [Measure.smul_apply, smul_eq_mul]
  have t1 := step_low (T := kn P X) (A := {x : E | ‖x‖ ≤ r}) (mb _) (mb _) sA s2
  have t2 := step_low (T := kn P X) (A := {x : E | ‖x‖ ≤ r}) (mb _) hB t1 (fun z hz => s3 z hz B hB) x hx
  refine le_trans (le_of_eq ?_) t2
  simp only [c]; ring

end RTS.GapNoiseDoeblin
