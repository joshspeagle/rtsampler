import RTS.Bias.ShortTrajectories.ShortStationaryBias
import RTS.Bias.NoisyChain.EveryStepRecords

/-!
# The law at every record of a trajectory (paper: `res:poisson`)

The chain is stationary at the ends of its trajectories. After `k` of the `K` steps of a trajectory the law is `π (1 + h² a_k) + o(h²)` with
`a_k = P_{kh} a + E_u[φ(z_{kh}) - φ(z_0)]`, uniformly in `k ≤ K` and over the test functions that a weight bounds. This holds for both splittings.

* `crude_ex`, `dom_ex`: the bounds of the energy error with explicit constants, so that they are uniform over the records.
* `exp_rec`, `conv_rec`, `conv_adj`: the density factor of `k` steps, uniformly in `k ≤ K`.
* `record`: the law at every record.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal

namespace RTS.GapRecord

open Sampler FlowMap FlowSteps ShadowThm ShadowWord ShadowDensity BiasKernel BiasMain BiasTame BiasSource BiasPath BiasRun BiasDrift BiasErgodic BiasPot BiasClean BiasGauss

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {L : E → ℝ} {m b M Γ γ : ℝ}

/-! ### The energy error with explicit constants -/

/-- `BiasTame.Tame.dom` with the constant. -/
theorem dom_ex (h : Tame L m b M Γ γ) {l : List Sub} {A B : ℝ} (A0 : 0 ≤ A) (B0 : 0 ≤ B)
    (hb : ∀ t, 0 ≤ t → t ≤ 1 → ∀ z : Phase E, |L (st (fld (scr L)) (l.map (scale t)) z).1 - L z.1 + cod E * lt (fld (scr L)) (l.map (scale t)) z| ≤ t ^ 3 * (A * exp (B * ‖z.1‖)))
    {T : ℝ} (T0 : 0 ≤ T) {K : ℕ} (hK : 0 < K) (hS : T ≤ K) (z : Phase E) :
    |werr L l T K z| ≤ (T / K) ^ 2 * (T * (A * exp (B * (T * darc l))) * exp (B * ‖z.1‖)) := by
  have K0 : (0 : ℝ) < K := by exact_mod_cast hK
  have t0 : 0 ≤ T / K := by positivity
  have t1 : T / K ≤ 1 := by rw [div_le_one K0]; exact hS
  rw [werr, energy_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have bd : ∀ k ∈ Finset.range K, |L (st (fld (scr L)) (l.map (scale (T / K))) ((st (fld (scr L)) (l.map (scale (T / K))))^[k] z)).1 -
      L ((st (fld (scr L)) (l.map (scale (T / K))))^[k] z).1 + cod E * lt (fld (scr L)) (l.map (scale (T / K)))
        ((st (fld (scr L)) (l.map (scale (T / K))))^[k] z)| ≤ (T / K) ^ 3 * (A * exp (B * (T * darc l)) * exp (B * ‖z.1‖)) := fun k hk => by
    refine (hb _ t0 t1 _).trans ?_
    have := h.move l T0 hK z (Finset.mem_range.mp hk).le
    rw [mul_assoc A, ← exp_add]
    have e : B * ‖((st (fld (scr L)) (l.map (scale (T / K))))^[k] z).1‖ ≤ B * (T * darc l) + B * ‖z.1‖ := by
      have := mul_le_mul_of_nonneg_left this B0; linarith
    gcongr
  refine (Finset.sum_le_sum bd).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  refine le_of_eq ?_
  field_simp

/-- `BiasTame.Tame.crude` with the constant. -/
theorem crude_ex (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (l : List Sub) {T : ℝ} (T0 : 0 ≤ T) {K : ℕ} (hK : 0 < K) (z : Phase E) :
    |werr L l T K z| ≤ T * (darc l + karc l) * (‖scr L 0‖ + M * (2 * (T * darc l) + 1)) * (1 + ‖z.1‖) := by
  have M0 := h.M0
  have s0 := norm_nonneg (scr L 0)
  have d0 := darc_nonneg l
  have k0 := karc_nonneg l
  have cn := cod_ne hD
  have c0 : (0 : ℝ) < cod E := by positivity
  obtain ⟨A, hA⟩ : ∃ A, A = ‖scr L 0‖ + M * (2 * (T * darc l) + 1) := ⟨_, rfl⟩
  have A0 : 0 ≤ A := by rw [hA]; positivity
  rw [← hA]
  have K0 : (0 : ℝ) < K := by exact_mod_cast hK
  have t0 : 0 ≤ T / K := by positivity
  have z0 := norm_nonneg z.1
  have K1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have bs : ∀ y : E, ‖y‖ ≤ ‖z.1‖ + 2 * (T * darc l) → ‖scr L y‖ ≤ A * (1 + ‖z.1‖) := fun y hy => by
    refine (h.growth y).trans ?_
    have := mul_le_mul_of_nonneg_left hy M0.le
    rw [hA]
    have p1 : 0 ≤ ‖scr L 0‖ * ‖z.1‖ := by positivity
    have p2 : 0 ≤ M * (2 * (T * darc l)) * ‖z.1‖ := by positivity
    nlinarith
  obtain ⟨a1, a2⟩ := run_moves (F := fld (scr L)) (l.map (scale (T / K))) K z
  rw [werr, energy, a1, a2]
  have e1 : |L ((st (fld (scr L)) (l.map (scale (T / K))))^[K] z).1 - L z.1| ≤ A * (1 + ‖z.1‖) * (T * darc l) := by
    have disp : ‖((st (fld (scr L)) (l.map (scale (T / K))))^[K] z).1 - z.1‖ ≤ T * darc l := by
      have r := run_disp (g := fun _ : Unit => fld (scr L)) l t0 K (fun _ => ()) z
      rw [a1] at r
      refine r.trans (le_of_eq ?_)
      field_simp
    have hc := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := L) (f' := fun x => InnerProductSpace.toDual ℝ E (-(scr L x)))
      (s := Metric.closedBall z.1 (T * darc l)) (C := A * (1 + ‖z.1‖)) (fun y _ => (h.score.grad y).hasFDerivAt.hasFDerivWithinAt)
      (fun y hy => by
        rw [LinearIsometryEquiv.norm_map, norm_neg]
        refine bs y ?_
        rw [Metric.mem_closedBall, dist_eq_norm] at hy
        have := norm_le_norm_add_norm_sub' y z.1
        have := mul_nonneg T0 d0
        linarith)
      (convex_closedBall _ _) (Metric.mem_closedBall_self (by positivity)) (by rw [Metric.mem_closedBall, dist_eq_norm]; exact disp)
    exact hc.trans (mul_le_mul_of_nonneg_left disp (by positivity))
  have e2 : |∑ k ∈ Finset.range K, lt (fld (scr L)) (l.map (scale (T / K))) ((st (fld (scr L)) (l.map (scale (T / K))))^[k] z)| ≤
      T * karc l * ((cod E : ℝ)⁻¹ * (A * (1 + ‖z.1‖))) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ k ∈ Finset.range K, |lt (fld (scr L)) (l.map (scale (T / K))) ((st (fld (scr L)) (l.map (scale (T / K))))^[k] z)| ≤
        T / K * karc l * ((cod E : ℝ)⁻¹ * (A * (1 + ‖z.1‖))) := fun k hk => by
      refine lt_crude (by positivity) t0 l _ fun y hy => ?_
      rw [fld, norm_smul, norm_inv, Real.norm_of_nonneg c0.le]
      refine mul_le_mul_of_nonneg_left (bs y ?_) (by positivity)
      have m1 := h.move l T0 hK z (Finset.mem_range.mp hk).le
      have m2 := norm_le_norm_add_norm_sub' y ((st (fld (scr L)) (l.map (scale (T / K))))^[k] z).1
      have m3 : T / K * darc l ≤ T * darc l := mul_le_mul_of_nonneg_right (div_le_self T0 K1) d0
      linarith
    refine (Finset.sum_le_sum this).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    refine le_of_eq ?_
    field_simp
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos c0]
  have e3 := mul_le_mul_of_nonneg_left e2 c0.le
  have e4 : (cod E : ℝ) * (T * karc l * ((cod E : ℝ)⁻¹ * (A * (1 + ‖z.1‖)))) = T * karc l * (A * (1 + ‖z.1‖)) := by field_simp
  rw [e4] at e3
  refine (add_le_add e1 e3).trans (le_of_eq (by ring))

/-! ### The records -/

omit [MeasurableSpace E] [BorelSpace E] in
/-- The state after `k` steps of size `S/K`. -/
theorem wend_rec (l : List Sub) (S : ℝ) (K k : ℕ) (z : Phase E) : wend L l (k * (S / K)) k z = (st (fld (scr L)) (l.map (scale (S / K))))^[k] z := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [wend, Function.iterate_zero, id]
  · have : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    have e : (k:ℝ) * (S / K) / k = S / K := by field_simp
    rw [wend, e]

omit [MeasurableSpace E] [BorelSpace E] in
theorem werr_rec (l : List Sub) (S : ℝ) (K k : ℕ) (z : Phase E) :
    werr L l (k * (S / K)) k z = energy L (fun _ : Unit => fld (scr L)) (moves (l.map (scale (S / K))) fun _ : Fin k => ()) z := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [werr, moves_zero, moves_zero]
  · have : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    have e : (k:ℝ) * (S / K) / k = S / K := by field_simp
    rw [werr, e]

omit [MeasurableSpace E] [BorelSpace E] in
theorem werr_none (l : List Sub) (T : ℝ) (z : Phase E) : werr L l T 0 z = 0 := by
  rw [werr, moves_zero]; simp [energy, run, tot]

theorem rec_len {S : ℝ} (S0 : 0 < S) {K k : ℕ} (hK : 0 < K) (hk : k ≤ K) : 0 ≤ (k:ℝ) * (S / K) ∧ (k:ℝ) * (S / K) ≤ S := by
  have K0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hk' : (k:ℝ) ≤ K := by exact_mod_cast hk
  refine ⟨by positivity, ?_⟩
  calc (k:ℝ) * (S / K) ≤ K * (S / K) := by gcongr
    _ = S := by field_simp

/-- The bounds of the density factor of `k` steps, uniformly over the records. -/
theorem exp_rec (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {l : List Sub} (hb : StepBound L l) {S : ℝ} (S0 : 0 < S) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ K : ℕ, 0 < K → S ≤ K → ∀ k ≤ K, ∀ z : Phase E, |(exp (-werr L l (k * (S / K)) k z) - 1) / (S / K) ^ 2| ≤ A * exp (B * ‖z.1‖) ∧
      exp (-werr L l (k * (S / K)) k z) ≤ A * exp (B * ‖z.1‖) := by
  obtain ⟨A', B, A0', B0, hb⟩ := hb
  have M0 := h.M0
  have d0 := darc_nonneg l
  have k0 := karc_nonneg l
  obtain ⟨A, hA⟩ : ∃ A, A = S * (A' * exp (B * (S * darc l))) := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = S * (darc l + karc l) * (‖scr L 0‖ + M * (2 * (S * darc l) + 1)) := ⟨_, rfl⟩
  have A0 : 0 ≤ A := by rw [hA]; positivity
  have C0 : 0 ≤ C := by rw [hC]; positivity
  refine ⟨(A + 1) * exp C, B + C, by positivity, by positivity, fun K K1 KS k hk z => ?_⟩
  have K0 : (0 : ℝ) < K := by exact_mod_cast K1
  have t0 : 0 < (S / K) ^ 2 := by positivity
  obtain ⟨T0, TS⟩ := rec_len S0 K1 hk
  have w : |werr L l (k * (S / K)) k z| ≤ (S / K) ^ 2 * (A * exp (B * ‖z.1‖)) ∧ |werr L l (k * (S / K)) k z| ≤ C * (1 + ‖z.1‖) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [werr_none, abs_zero]; exact ⟨by positivity, by positivity⟩
    · have k1 : (0:ℝ) < k := by exact_mod_cast hk0
      have e : (k:ℝ) * (S / K) / k = S / K := by field_simp
      have Tk : (k:ℝ) * (S / K) ≤ k := mul_le_of_le_one_right k1.le (by rwa [div_le_one K0])
      have w1 := dom_ex h A0' B0 hb T0 hk0 Tk z
      have w2 := crude_ex h hD l T0 hk0 z
      rw [e] at w1
      refine ⟨w1.trans ?_, w2.trans ?_⟩
      · rw [hA]; gcongr
      · rw [hC]; gcongr
  obtain ⟨w1, w2⟩ := w
  have e2 : exp |werr L l (k * (S / K)) k z| ≤ exp C * exp (C * ‖z.1‖) := by
    rw [← exp_add]; exact exp_le_exp.mpr (by linarith)
  have eB : 1 ≤ exp (B * ‖z.1‖) := one_le_exp (by positivity)
  have ee : exp ((B + C) * ‖z.1‖) = exp (B * ‖z.1‖) * exp (C * ‖z.1‖) := by rw [← exp_add]; congr 1; ring
  rw [ee]
  constructor
  · rw [abs_div, abs_of_pos t0, div_le_iff₀ t0]
    have := exp_sub_one (-werr L l (k * (S / K)) k z)
    rw [abs_neg] at this
    refine this.trans ?_
    calc _ ≤ (S / K) ^ 2 * (A * exp (B * ‖z.1‖)) * (exp C * exp (C * ‖z.1‖)) := mul_le_mul w1 e2 (exp_pos _).le (by positivity)
      _ = A * exp C * (exp (B * ‖z.1‖) * exp (C * ‖z.1‖)) * (S / K) ^ 2 := by ring
      _ ≤ _ := by gcongr; linarith
  · have : exp (-werr L l (k * (S / K)) k z) ≤ exp |werr L l (k * (S / K)) k z| := exp_le_exp.mpr (neg_le_abs _)
    calc _ ≤ 1 * exp C * (1 * exp (C * ‖z.1‖)) := by rw [one_mul, one_mul]; exact this.trans e2
      _ ≤ _ := by gcongr; linarith

theorem ev_step {S : ℝ} : ∀ᶠ K : ℕ in atTop, 0 < K ∧ S ≤ K := by
  filter_upwards [eventually_ge_atTop (max 1 ⌈S⌉₊)] with K hK
  exact ⟨lt_of_lt_of_le one_pos ((le_max_left _ _).trans hK), (Nat.le_ceil S).trans (by exact_mod_cast (le_max_right _ _).trans hK)⟩

/-- The states at the records follow the flow, uniformly over the records and on bounded sets. -/
theorem close_rec (h : Tame L m b M Γ γ) {l : List Sub} (hd : dsum l = 1) (hk : ksum l = 1) {S : ℝ} (S0 : 0 < S) {ψ : Phase E → ℝ} (cψ : Continuous ψ)
    (R : ℝ) {δ : ℝ} (δ0 : 0 < δ) : ∀ᶠ K : ℕ in atTop, ∀ k ≤ K, ∀ z : Phase E, ‖z.1‖ ≤ R →
      |ψ (wend L l (k * (S / K)) k z) - ψ (fl L (k * (S / K)) z)| ≤ δ := by
  have d0 := darc_nonneg l
  obtain ⟨C, C0, hC⟩ := conv (fld_lip h) hd hk R S0.le
  have hU : IsCompact (Metric.closedBall (0 : E) (R + S * (darc l + 1)) ×ˢ (univ : Set (Dir E))) := (isCompact_closedBall _ _).prod isCompact_univ
  obtain ⟨η, η0, hη⟩ := Metric.uniformContinuousOn_iff_le.mp (hU.uniformContinuousOn_of_continuous cψ.continuousOn) δ δ0
  have t : ∀ᶠ K : ℕ in atTop, C * (S / K) ≤ η := by
    have := (step_tendsto (S := S)).const_mul C
    rw [mul_zero] at this
    exact this.eventually (ge_mem_nhds η0)
  filter_upwards [t, ev_step (S := S)] with K h1 h2 k hkK z hz
  obtain ⟨T0, TS⟩ := rec_len S0 h2.1 hkK
  have c := hC K h2.1 h2.2 z hz k hkK
  have m1 := h.move l S0.le h2.1 z hkK
  have m2 := norm_flow_le (fld_lip h) (k * (S / K)) z
  rw [abs_of_nonneg T0] at m2
  rw [wend_rec, ← Real.dist_eq]
  refine hη _ ⟨?_, mem_univ _⟩ _ ⟨?_, mem_univ _⟩ (c.trans h1)
  · rw [Metric.mem_closedBall, dist_zero_right]; linarith
  · rw [Metric.mem_closedBall, dist_zero_right]
    have : 0 ≤ S * darc l := by positivity
    exact m2.trans (by linarith)

/-- The energy error at the records, uniformly on bounded sets. -/
theorem err_rec (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {l : List Sub} (hl : l.reverse = l) (hd : dsum l = 1) (hk : ksum l = 1) {S : ℝ} (S0 : 0 < S)
    (R : ℝ) : ∃ C, 0 ≤ C ∧ ∀ K : ℕ, 0 < K → S ≤ K → ∀ k ≤ K, ∀ z : Phase E, ‖z.1‖ ≤ R →
      |-werr L l (k * (S / K)) k z - (S / K) ^ 2 * (ph L l (wend L l (k * (S / K)) k z) - ph L l z)| ≤ C * (S / K) ^ 4 := by
  obtain ⟨C, C0, hC⟩ := trajectory_word h.smooth hD hl hd hk ((isCompact_closedBall (0 : E) (R + S * darc l)).prod (isCompact_univ (X := Dir E)))
  refine ⟨C * S, by positivity, fun K K1 KS k hkK z hz => ?_⟩
  have K0 : (0 : ℝ) < K := by exact_mod_cast K1
  have t0 : 0 < S / K := by positivity
  have hh : |S / (K : ℝ)| ≤ 1 := by rw [abs_of_pos t0, div_le_one K0]; exact KS
  obtain ⟨T0, TS⟩ := rec_len S0 K1 hkK
  have := hC (S / K) hh k z fun j hj => ⟨by
    rw [Metric.mem_closedBall, dist_zero_right]; exact (h.move l S0.le K1 z (hj.le.trans hkK)).trans (by linarith), mem_univ _⟩
  rw [werr_rec, wend_rec, abs_sub_comm]
  rw [abs_of_pos t0] at this
  have e : ∀ W p q : ℝ, (S / K) ^ 2 * (p - q) - -W = W - -(S / K) ^ 2 * (p - q) := fun W p q => by ring
  rw [e]
  refine this.trans ?_
  gcongr

/-- The density factor of `k` steps to first order, uniformly over the records and on bounded sets. -/
theorem conv_rec (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {l : List Sub} (hl : l.reverse = l) (hd : dsum l = 1) (hk : ksum l = 1) {S : ℝ} (S0 : 0 < S)
    (R : ℝ) {δ : ℝ} (δ0 : 0 < δ) : ∀ᶠ K : ℕ in atTop, ∀ k ≤ K, ∀ z : Phase E, ‖z.1‖ ≤ R →
      |(exp (-werr L l (k * (S / K)) k z) - 1) / (S / K) ^ 2 - (ph L l (fl L (k * (S / K)) z) - ph L l z)| ≤ δ ∧ |exp (-werr L l (k * (S / K)) k z) - 1| ≤ δ := by
  obtain ⟨C, C0, hC⟩ := err_rec h hD hl hd hk S0 R
  obtain ⟨A, A0, hA⟩ := phi_growth h l
  have d0 := darc_nonneg l
  obtain ⟨D, hDD⟩ : ∃ D, D = A * exp (2 * (R + S * darc l)) := ⟨_, rfl⟩
  have D0 : 0 ≤ D := by rw [hDD]; positivity
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 2 * D + C := ⟨_, rfl⟩
  have Q0 : 0 ≤ Q := by rw [hQ]; positivity
  have t2 := (step_tendsto (S := S)).pow 2
  rw [zero_pow two_ne_zero] at t2
  have t : ∀ {c r : ℝ}, 0 < r → ∀ᶠ K : ℕ in atTop, (S / K) ^ 2 * c ≤ r := fun {c r} hr => by
    have := t2.mul_const c
    rw [zero_mul] at this
    exact this.eventually (ge_mem_nhds hr)
  filter_upwards [close_rec h hd hk S0 (phi_cont h l) R (half_pos δ0), ev_step (S := S), t (c := Q) (r := min 1 (δ / 2)) (by positivity), t (c := C + Q ^ 2) (half_pos δ0)]
    with K h1 h2 h3 h4 k hkK z hz
  obtain ⟨K1, KS⟩ := h2
  have K0 : (0 : ℝ) < K := by exact_mod_cast K1
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = (S / (K:ℝ)) ^ 2 := ⟨_, rfl⟩
  have κ0 : 0 < κ := by rw [hκ]; positivity
  have κ1 : κ ≤ 1 := by rw [hκ]; exact pow_le_one₀ (by positivity) (by rwa [div_le_one K0])
  have e4 : (S / (K:ℝ)) ^ 4 = κ ^ 2 := by rw [hκ]; ring
  have c1 := hC K K1 KS k hkK z hz
  have c2 := h1 k hkK z hz
  obtain ⟨T0, TS⟩ := rec_len S0 K1 hkK
  obtain ⟨w, hw⟩ : ∃ w, w = -werr L l (k * (S / K)) k z := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = ph L l (wend L l (k * (S / K)) k z) - ph L l z := ⟨_, rfl⟩
  have pD : |p| ≤ 2 * D := by
    have a1 : |ph L l (wend L l (k * (S / K)) k z)| ≤ D := by
      refine (hA _).trans ?_
      have m1 := h.move l S0.le K1 z hkK
      rw [hDD, wend_rec]; gcongr; linarith
    have a2 : |ph L l z| ≤ D := by
      refine (hA _).trans ?_
      have : 0 ≤ S * darc l := by positivity
      rw [hDD]; gcongr; linarith
    rw [hp]; exact (abs_sub _ _).trans (by linarith)
  rw [← hw, ← hp, ← hκ, e4] at c1
  rw [← hκ] at h3 h4 ⊢
  rw [← hw]
  have wQ : |w| ≤ κ * Q := by
    have a1 : |w| ≤ |w - κ * p| + |κ * p| := by have := abs_add_le (w - κ * p) (κ * p); rwa [sub_add_cancel] at this
    rw [abs_mul, abs_of_pos κ0] at a1
    have a2 : κ * |p| ≤ κ * (2 * D) := by gcongr
    have a3 : C * κ ^ 2 ≤ κ * C := by
      have : κ ^ 2 ≤ κ := by rw [sq]; exact mul_le_of_le_one_left κ0.le κ1
      calc C * κ ^ 2 ≤ C * κ := by gcongr
        _ = _ := by ring
    rw [hQ]; linarith
  have w1 : |w| ≤ 1 := wQ.trans (h3.trans (min_le_left _ _))
  have r := Real.abs_exp_sub_one_sub_id_le w1
  have r2 : w ^ 2 ≤ κ ^ 2 * Q ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg w) wQ 2
    rwa [sq_abs, mul_pow] at this
  constructor
  · have s1 : |(exp w - 1) / κ - p| ≤ δ / 2 := by
      have e : (exp w - 1) / κ - p = ((exp w - 1 - w) + (w - κ * p)) / κ := by field_simp; ring
      rw [e, abs_div, abs_of_pos κ0, div_le_iff₀ κ0]
      refine (abs_add_le _ _).trans ?_
      calc _ ≤ κ ^ 2 * Q ^ 2 + C * κ ^ 2 := add_le_add (r.trans r2) c1
        _ = κ * (C + Q ^ 2) * κ := by ring
        _ ≤ _ := by gcongr
    have e : (exp w - 1) / κ - (ph L l (fl L (k * (S / K)) z) - ph L l z) = ((exp w - 1) / κ - p) + (ph L l (wend L l (k * (S / K)) k z) - ph L l (fl L (k * (S / K)) z)) := by
      rw [hp]; ring
    rw [e]
    exact (abs_add_le _ _).trans (by linarith)
  · have e : exp w - 1 = (exp w - 1 - w) + w := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have : w ^ 2 ≤ |w| := by rw [← sq_abs, sq]; exact mul_le_of_le_one_left (abs_nonneg _) w1
    have := h3.trans (min_le_right _ _)
    linarith

/-- The backward step of a continuous function, uniformly over the records and on bounded sets. -/
theorem conv_adj (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {l : List Sub} (hl : l.reverse = l) (hd : dsum l = 1) (hk : ksum l = 1) {S : ℝ} (S0 : 0 < S)
    {a : E → ℝ} (ca : Continuous a) (R : ℝ) {δ : ℝ} (δ0 : 0 < δ) : ∀ᶠ K : ℕ in atTop, ∀ k ≤ K, ∀ z : Phase E, ‖z.1‖ ≤ R →
      |a (wend L l (k * (S / K)) k z).1 * exp (-werr L l (k * (S / K)) k z) - a (fl L (k * (S / K)) z).1| ≤ δ := by
  obtain ⟨A, hA⟩ := (isCompact_closedBall (0 : E) (R + S)).exists_bound_of_continuousOn ca.continuousOn
  have A0 : 0 ≤ |A| + 1 := by positivity
  filter_upwards [close_rec h hd hk S0 (ca.comp continuous_fst) R (show 0 < δ / 4 by positivity), conv_rec h hD hl hd hk S0 R (show 0 < min 1 (δ / (2 * (|A| + 1))) by positivity),
    ev_step (S := S)] with K h1 h2 h3 k hkK z hz
  have c1 := h1 k hkK z hz
  have c2 := (h2 k hkK z hz).2
  obtain ⟨T0, TS⟩ := rec_len S0 h3.1 hkK
  obtain ⟨e, he⟩ : ∃ e, e = exp (-werr L l (k * (S / K)) k z) := ⟨_, rfl⟩
  rw [← he] at c2 ⊢
  simp only [Function.comp] at c1
  have bA : |a (fl L (k * (S / K)) z).1| ≤ |A| + 1 := by
    have := norm_flow_le (fld_lip h) (k * (S / K)) z
    rw [abs_of_nonneg T0] at this
    have := hA (fl L (k * (S / K)) z).1 (by rw [Metric.mem_closedBall, dist_zero_right]; exact this.trans (by linarith))
    rw [Real.norm_eq_abs] at this
    exact this.trans ((le_abs_self _).trans (by linarith))
  have e2 : |e| ≤ 2 := by
    have := abs_add_le (e - 1) 1
    rw [sub_add_cancel, abs_one] at this
    linarith [c2.trans (min_le_left _ _)]
  have split : a (wend L l (k * (S / K)) k z).1 * e - a (fl L (k * (S / K)) z).1 =
      (a (wend L l (k * (S / K)) k z).1 - a (fl L (k * (S / K)) z).1) * e + a (fl L (k * (S / K)) z).1 * (e - 1) := by ring
  rw [split]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have s1 := mul_le_mul c1 e2 (abs_nonneg _) (by positivity)
  have s2 := mul_le_mul bA (c2.trans (min_le_right _ _)) (abs_nonneg _) A0
  have e3 : (|A| + 1) * (δ / (2 * (|A| + 1))) = δ / 2 := by field_simp
  rw [e3] at s2
  linarith

variable [Nontrivial E]

/-- The density correction of the record at the time `T`: `P_T a + E_u[φ(z_T) - φ(z_0)]`. -/
noncomputable def rl (L : E → ℝ) (l : List Sub) (a : E → ℝ) (T : ℝ) (x : E) : ℝ := ∫ y, a y ∂Pk L T x + src L l T x

/-- **The law at every record** (`res:poisson`). If the stationary laws `μ_K` have the leading bias `a`, then the law after `k` of the `K` steps of a stationary
trajectory has the leading bias `P_{kh} a + E_u[φ(z_{kh}) - φ(z_0)]`, uniformly in `k ≤ K` and over the test functions that the weight bounds. -/
theorem record (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {l : List Sub} (hl : Scheme L l) {S lam : ℝ} (S0 : 0 < S) (l0 : 0 < lam) {a : E → ℝ}
    (ca : Continuous a) {A : ℝ} (ba : ∀ x, |a x| ≤ A * wt lam x) {μ : ℕ → Measure E}
    (H : ∀ ε : ℝ, 0 < ε → ∀ᶠ K : ℕ in atTop, ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
      |∫ y, f y ∂μ K - ∫ y, f y ∂pos L - (S / K) ^ 2 * ∫ x, a x * f x ∂pos L| ≤ ε * (S / K) ^ 2) {ε : ℝ} (ε0 : 0 < ε) :
    ∀ᶠ K : ℕ in atTop, ∀ k ≤ K, ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
      |∫ x, ∫ y, f y ∂Tk L l (k * (S / K)) k x ∂μ K - ∫ y, f y ∂pos L - (S / K) ^ 2 * ∫ x, rl L l a (k * (S / K)) x * f x ∂pos L| ≤ ε * (S / K) ^ 2 := by
  haveI := h.prob
  have A0 : 0 ≤ A := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (ba 0)) (wt_pos lam _)
  have da : darc l = 1 := by rw [hl.pos.dsum, hl.ds]
  obtain ⟨A₅, B₅, A50, B50, h5⟩ := exp_rec h hD hl.bd S0
  obtain ⟨A₄, B₄, A40, B40, h4⟩ : ∃ A₄ B₄ : ℝ, 0 ≤ A₄ ∧ 0 ≤ B₄ ∧ ∀ T, 0 ≤ T → T ≤ S → ∀ (x : E) (u : Dir E), |ph L l (fl L T (x, u)) - ph L l (x, u)| ≤ A₄ * exp (B₄ * ‖x‖) := by
    obtain ⟨A', A0', hA'⟩ := phi_growth h l
    refine ⟨A' * exp (2 * S) + A', 2, by positivity, by norm_num, fun T T0 TS x u => ?_⟩
    have m := norm_flow_le (fld_lip h) T (x, u)
    rw [abs_of_nonneg T0] at m
    refine (abs_sub _ _).trans ?_
    rw [add_mul, mul_assoc, ← exp_add]
    refine add_le_add ((hA' _).trans ?_) (hA' _)
    have m' : ‖(fl L T (x, u)).1‖ ≤ ‖x‖ + S := m.trans (by simp only; linarith)
    gcongr; linarith
  have wexp : ∀ {B' : ℝ}, 0 ≤ B' → ∀ x : E, wt lam x ≤ exp ((B' + lam) * ‖x‖) := fun hB x =>
    exp_le_exp.mpr (by nlinarith [norm_nonneg x, mul_nonneg hB (norm_nonneg x)])
  obtain ⟨B, hB⟩ : ∃ B, B = B₅ + B₄ + lam := ⟨_, rfl⟩
  have bB : ∀ {B' : ℝ}, B' ≤ B → ∀ x : E, exp (B' * ‖x‖) ≤ exp (B * ‖x‖) := fun hB' x => exp_le_exp.mpr (mul_le_mul_of_nonneg_right hB' (norm_nonneg x))
  obtain ⟨R₁, δ₁, R10, δ10, t1⟩ := BiasNoise.tail h lam (A := A₅ + A₄) B (by positivity) (ε := ε / 3) (by positivity)
  obtain ⟨R₂, δ₂, R20, δ20, t2⟩ := BiasNoise.tail h lam (A := A * exp (lam * S) * A₅ + A * exp (lam * S)) B (by positivity) (ε := ε / 3) (by positivity)
  filter_upwards [H (ε / (3 * exp (lam * S))) (by positivity), conv_rec h hD hl.pal hl.ds hl.ks S0 R₁ δ10, conv_adj h hD hl.pal hl.ds hl.ks S0 ca R₂ δ20, ev_step (S := S)]
    with K c1 c2 c3 hKS k hkK f mf hf
  obtain ⟨K1, KS⟩ := hKS
  have K0 : (0 : ℝ) < K := by exact_mod_cast K1
  obtain ⟨T0, TS⟩ := rec_len S0 K1 hkK
  replace c2 := c2 k hkK
  replace c3 := c3 k hkK
  replace h5 := h5 K K1 KS k hkK
  replace h4 := h4 _ T0 TS
  have mv : ∀ z : Phase E, ‖(wend L l (k * (S / K)) k z).1‖ ≤ ‖z.1‖ + S := fun z => by
    have := h.move l S0.le K1 z hkK
    rw [da, mul_one] at this
    rwa [wend_rec]
  obtain ⟨T, hT⟩ : ∃ T, T = (k : ℝ) * (S / K) := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = (S / (K : ℝ)) ^ 2 := ⟨_, rfl⟩
  have κ0 : 0 < κ := by rw [hκ]; positivity
  simp only [← hT, ← hκ] at *
  have hf1 : ∀ x, |f x| ≤ 1 * wt lam x := fun x => by rw [one_mul]; exact hf x
  have mw : Measurable (wt lam : E → ℝ) := meas_wt lam
  -- the pairing
  have r := rev_clean h hl.pal T k
  have mF : Measurable (cF L l T k) := r.mF
  have gr : ∀ p : E × Dir E, wt lam (cF L l T k p) ≤ exp (lam * S) * wt lam p.1 := fun p => by
    unfold wt; rw [← exp_add]
    refine exp_le_exp.mpr ?_
    have := mul_le_mul_of_nonneg_left (mv p) l0.le
    calc _ ≤ lam * (‖p.1‖ + S) := this
      _ = _ := by ring
  have iVV : Integrable (fun p : E × Dir E => wt lam p.1 * wt lam (cF L l T k p)) ((pos L).prod (unif E)) := by
    have i0 := ((h.expint (lam + lam)).const_mul (exp (lam * S))).comp_fst (unif E)
    refine i0.mono' ((mw.comp measurable_fst).mul (mw.comp mF)).aestronglyMeasurable (.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (mul_pos (wt_pos _ _) (wt_pos _ _)).le]
    calc wt lam p.1 * wt lam (cF L l T k p) ≤ wt lam p.1 * (exp (lam * S) * wt lam p.1) := by gcongr; exact (wt_pos _ _).le; exact gr p
      _ = exp (lam * S) * exp ((lam + lam) * ‖p.1‖) := by unfold wt; rw [add_mul, exp_add]; ring
  obtain ⟨⟨j1, e1⟩, j2, j3, e2⟩ := r.pairing mw (one_le_wt l0.le) iVV ca.measurable ba mf hf1
  obtain ⟨G, hG⟩ : ∃ G : E → ℝ, G = fun x => ∫ y, f y ∂Tk L l T k x := ⟨_, rfl⟩
  have e1' : ∫ x, G x ∂pos L = ∫ x, dn (unif E) (werr L l T k) x * f x ∂pos L := by rw [hG]; exact e1
  have e2' : ∫ x, a x * G x ∂pos L = ∫ x, adj (unif E) (cF L l T k) (werr L l T k) a x * f x ∂pos L := by rw [hG]; exact e2
  have mG : Measurable G := by rw [hG]; exact (mf.stronglyMeasurable.integral_kernel).measurable
  have bG : ∀ x, |G x| ≤ exp (lam * S) * wt lam x := fun x => by
    rw [hG]; simp only
    rw [Tk, integral_ker mF mf]
    exact (int_dir (f := fun u => f (cF L l T k (x, u))) (mf.comp (mF.comp measurable_prodMk_left)) fun u => (hf _).trans (gr (x, u))).2
  -- the bias of the end points for `G`
  have s1 : |∫ y, G y ∂μ K - ∫ y, G y ∂pos L - κ * ∫ x, a x * G x ∂pos L| ≤ ε / 3 * κ := by
    have es := exp_pos (lam * S)
    have mG' : Measurable fun x => (exp (lam * S))⁻¹ * G x := mG.const_mul _
    have bG' : ∀ x, |(exp (lam * S))⁻¹ * G x| ≤ wt lam x := fun x => by
      rw [abs_mul, abs_of_pos (inv_pos.mpr es), inv_mul_le_iff₀ es]; exact bG x
    have q := c1 _ mG' bG'
    have e3 : (fun x => a x * ((exp (lam * S))⁻¹ * G x)) = fun x => (exp (lam * S))⁻¹ * (a x * G x) := by funext x; ring
    rw [e3, integral_const_mul, integral_const_mul, integral_const_mul] at q
    have e4 : (exp (lam * S))⁻¹ * ∫ y, G y ∂μ K - (exp (lam * S))⁻¹ * ∫ y, G y ∂pos L - κ * ((exp (lam * S))⁻¹ * ∫ x, a x * G x ∂pos L) =
      (exp (lam * S))⁻¹ * (∫ y, G y ∂μ K - ∫ y, G y ∂pos L - κ * ∫ x, a x * G x ∂pos L) := by ring
    rw [e4, abs_mul, abs_of_pos (inv_pos.mpr es), inv_mul_le_iff₀ es] at q
    refine q.trans (le_of_eq ?_)
    field_simp
  -- the means over the direction
  have mW : Measurable (werr L l T k) := r.mW
  have mφ : ∀ x : E, Measurable fun u : Dir E => ph L l (fl L T (x, u)) - ph L l (x, u) := fun x =>
    ((((phi_cont h l).comp (cont_fl h T)).sub (phi_cont h l)).comp (Continuous.prodMk_right x)).measurable
  have mE : ∀ x : E, Measurable fun u : Dir E => (exp (-werr L l T k (x, u)) - 1) / κ := fun x =>
    ((((mW.comp measurable_prodMk_left).neg).exp).sub_const 1).div_const _
  have mA : ∀ x : E, Measurable fun u : Dir E => a (cF L l T k (x, u)) * exp (-werr L l T k (x, u)) := fun x =>
    (ca.measurable.comp (mF.comp measurable_prodMk_left)).mul (((mW.comp measurable_prodMk_left).neg).exp)
  have mf' : ∀ x : E, Measurable fun u : Dir E => a (fl L T (x, u)).1 := fun x =>
    ((ca.comp (continuous_fst.comp (cont_fl h T))).comp (Continuous.prodMk_right x)).measurable
  have bE := fun x : E => int_dir (A := A₅ * exp (B₅ * ‖x‖)) (mE x) fun u => (h5 (x, u)).1
  have bφ := fun x : E => int_dir (A := A₄ * exp (B₄ * ‖x‖)) (mφ x) fun u => h4 x u
  have ba' : ∀ (x : E) (u : Dir E), |a (cF L l T k (x, u)) * exp (-werr L l T k (x, u))| ≤ A * (exp (lam * S) * wt lam x) * (A₅ * exp (B₅ * ‖x‖)) := fun x u => by
    rw [abs_mul, abs_of_pos (exp_pos _)]
    exact mul_le_mul ((ba _).trans (mul_le_mul_of_nonneg_left (gr (x, u)) A0)) (h5 (x, u)).2 (exp_pos _).le (by have := wt_pos lam x; positivity)
  have bf' : ∀ (x : E) (u : Dir E), |a (fl L T (x, u)).1| ≤ A * (exp (lam * S) * wt lam x) := fun x u => by
    refine (ba _).trans (mul_le_mul_of_nonneg_left ?_ A0)
    have m := norm_flow_le (fld_lip h) T (x, u)
    rw [abs_of_nonneg T0] at m
    unfold wt; rw [← exp_add]
    refine exp_le_exp.mpr ?_
    calc lam * ‖(fl L T (x, u)).1‖ ≤ lam * (‖x‖ + S) := by gcongr; exact m.trans (by simp only; linarith)
      _ = _ := by ring
  have bA := fun x : E => int_dir (A := A * (exp (lam * S) * wt lam x) * (A₅ * exp (B₅ * ‖x‖))) (mA x) (ba' x)
  have bP := fun x : E => int_dir (A := A * (exp (lam * S) * wt lam x)) (mf' x) (bf' x)
  have dE : ∀ x, (dn (unif E) (werr L l T k) x - 1) / κ = ∫ u, (exp (-werr L l T k (x, u)) - 1) / κ ∂unif E := fun x => by
    have i : Integrable (fun u : Dir E => exp (-werr L l T k (x, u))) (unif E) :=
      (int_dir (f := fun u => exp (-werr L l T k (x, u))) (A := A₅ * exp (B₅ * ‖x‖)) (((mW.comp measurable_prodMk_left).neg).exp) fun u => by
        rw [abs_of_pos (exp_pos _)]; exact (h5 (x, u)).2).1
    rw [integral_div, integral_sub i (integrable_const _)]; simp [dn]
  have d1 : ∀ x, (dn (unif E) (werr L l T k) x - 1) / κ - src L l T x = ∫ u, ((exp (-werr L l T k (x, u)) - 1) / κ - (ph L l (fl L T (x, u)) - ph L l (x, u))) ∂unif E :=
    fun x => by rw [dE, src]; exact (integral_sub (bE x).1 (bφ x).1).symm
  have d2 : ∀ x, adj (unif E) (cF L l T k) (werr L l T k) a x - ∫ y, a y ∂Pk L T x = ∫ u, (a (cF L l T k (x, u)) * exp (-werr L l T k (x, u)) - a (fl L T (x, u)).1) ∂unif E :=
    fun x => by rw [int_Pk h T ca.measurable, adj]; exact (integral_sub (bA x).1 (bP x).1).symm
  have s2 : |∫ x, ((dn (unif E) (werr L l T k) x - 1) / κ - src L l T x) * f x ∂pos L| ≤ ε / 3 := by
    refine t1 _ f (fun x hx => ?_) (fun x => ?_) hf
    · rw [d1]; exact (int_dir ((mE x).sub (mφ x)) fun u => (c2 (x, u) hx).1).2
    · refine (abs_sub _ _).trans ?_
      rw [add_mul, dE]
      exact add_le_add ((bE x).2.trans (mul_le_mul_of_nonneg_left (bB (by rw [hB]; linarith) x) A50)) ((bφ x).2.trans (mul_le_mul_of_nonneg_left (bB (by rw [hB]; linarith) x) A40))
  have s3 : |∫ x, (adj (unif E) (cF L l T k) (werr L l T k) a x - ∫ y, a y ∂Pk L T x) * f x ∂pos L| ≤ ε / 3 := by
    refine t2 _ f (fun x hx => ?_) (fun x => ?_) hf
    · rw [d2]; exact (int_dir ((mA x).sub (mf' x)) fun u => c3 (x, u) hx).2
    · refine (abs_sub _ _).trans ?_
      rw [add_mul, int_Pk h T ca.measurable, adj]
      refine add_le_add ((bA x).2.trans ?_) ((bP x).2.trans ?_)
      · calc A * (exp (lam * S) * wt lam x) * (A₅ * exp (B₅ * ‖x‖)) = A * exp (lam * S) * A₅ * exp ((B₅ + lam) * ‖x‖) := by unfold wt; rw [add_mul, exp_add]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (bB (by rw [hB]; linarith) x) (by positivity)
      · calc A * (exp (lam * S) * wt lam x) = A * exp (lam * S) * exp (lam * ‖x‖) := by unfold wt; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (bB (by rw [hB]; linarith) x) (by positivity)
  -- integrability
  have prod_int : ∀ {φ : E → ℝ} {A' B' : ℝ}, Continuous φ → (∀ x, |φ x| ≤ A' * exp (B' * ‖x‖)) → Integrable (fun x => φ x * f x) (pos L) := fun {φ A' B'} cφ hφ => by
    have A0' : 0 ≤ A' := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hφ 0)) (exp_pos _)
    refine ((h.expint (B' + lam)).const_mul A').mono' (cφ.measurable.mul mf).aestronglyMeasurable (.of_forall fun x => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, add_mul, exp_add]
    calc |φ x| * |f x| ≤ (A' * exp (B' * ‖x‖)) * wt lam x := mul_le_mul (hφ x) (hf x) (abs_nonneg _) (mul_nonneg A0' (exp_pos _).le)
      _ = _ := by unfold wt; ring
  have jf : Integrable f (pos L) := (h.expint lam).mono' mf.aestronglyMeasurable (.of_forall fun x => hf x)
  have j4 : Integrable (fun x => src L l T x * f x) (pos L) := prod_int (src_cont h l T) fun x => (bφ x).2
  have j5 : Integrable (fun x => (∫ y, a y ∂Pk L T x) * f x) (pos L) := prod_int (A' := A * exp (lam * S)) (B' := lam) (feller h T ca) fun x => by
    rw [int_Pk h T ca.measurable]; refine (bP x).2.trans (le_of_eq ?_); unfold wt; ring
  have j6 : Integrable (fun x => (dn (unif E) (werr L l T k) x - 1) / κ * f x) (pos L) := by
    have e : (fun x => (dn (unif E) (werr L l T k) x - 1) / κ * f x) = fun x => κ⁻¹ * (dn (unif E) (werr L l T k) x * f x - f x) := by funext x; field_simp
    rw [e]; exact (j1.sub jf).const_mul _
  have e5 : κ * ∫ x, ((dn (unif E) (werr L l T k) x - 1) / κ - src L l T x) * f x ∂pos L = ∫ x, G x ∂pos L - ∫ x, f x ∂pos L - κ * ∫ x, src L l T x * f x ∂pos L := by
    simp only [sub_mul]
    rw [integral_sub j6 j4, mul_sub]
    congr 1
    rw [← integral_const_mul, e1', ← integral_sub j1 jf]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only; field_simp
  have e6 : ∫ x, (adj (unif E) (cF L l T k) (werr L l T k) a x - ∫ y, a y ∂Pk L T x) * f x ∂pos L =
      ∫ x, a x * G x ∂pos L - ∫ x, (∫ y, a y ∂Pk L T x) * f x ∂pos L := by
    simp only [sub_mul]
    rw [integral_sub j3 j5, e2']
  have e7 : ∫ x, rl L l a T x * f x ∂pos L = ∫ x, (∫ y, a y ∂Pk L T x) * f x ∂pos L + ∫ x, src L l T x * f x ∂pos L := by
    simp only [rl, add_mul]
    exact integral_add j5 j4
  have eG : ∫ x, ∫ y, f y ∂Tk L l T k x ∂μ K = ∫ x, G x ∂μ K := by rw [hG]
  rw [eG, e7]
  rw [e6] at s3
  have s2' : |κ * ∫ x, ((dn (unif E) (werr L l T k) x - 1) / κ - src L l T x) * f x ∂pos L| ≤ κ * (ε / 3) := by
    rw [abs_mul, abs_of_pos κ0]; exact mul_le_mul_of_nonneg_left s2 κ0.le
  rw [e5] at s2'
  have s3' := mul_le_mul_of_nonneg_left s3 κ0.le
  rw [← abs_of_pos κ0, ← abs_mul, abs_of_pos κ0] at s3'
  have fin : ∀ {u x y z e : ℝ}, u = x + y + z → |x| ≤ e / 3 * κ → |y| ≤ κ * (e / 3) → |z| ≤ κ * (e / 3) → |u| ≤ e * κ := fun {u x y z e} hu hx hy hz => by
    rw [hu]
    have := abs_add_le (x + y) z
    have := abs_add_le x y
    linarith
  exact fin (by ring) s1 s2' s3'

end RTS.GapRecord
