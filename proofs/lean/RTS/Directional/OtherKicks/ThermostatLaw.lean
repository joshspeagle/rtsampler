import RTS.Directional.OtherKicks.TwoHalvesMean
import RTS.Directional.OtherKicks.StationaryLaws

/-!
# Algorithm 1 has one stationary law at small steps, with the exact mean (paper on the thermostat: `eq:kick`, online appendix: `prop:s-skewed`)

The target is `N(m, H⁻¹)` with a symmetric positive definite matrix `H`, and the errors have any law with mean zero and finite third moments that does
not depend on the position. `TwoHalvesMean.thermostat_mean` gives the mean of every stationary law with finite first moments. This file shows that
such laws exist.

* `thermostat_near`: one step moves the difference `w` of two states with the same draws along the linear dynamics with friction, up to a vector of
  length `K (h² + min (1, (|X₁| + |X₂|)/2)) |w|`.
* `thermostat_one_law`: for all small steps there is exactly one stationary law, and its second moments are finite.
* `thermostat_posterior`: the mean position of this law is `m`, and the mean velocity is zero.
-/

open MeasureTheory Measure ProbabilityTheory Finset
open scoped RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace RTS.OtherKicks

open CoordPath (Stat)
open AlgoTwo (est_apply avg eb ev ev_nonneg)
open CutSharp (cutm hest)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {J : Type*}
  [Fintype J] {H : E →L[ℝ] E} {m : E} {γ h a ω : ℝ} {ν : Measure E}

/-! ### The friction matrix is close to the identity -/

/-- The estimate from one half of the batch is one half of the single estimate that the data of this half give. -/
theorem hest_eq (h : ℝ) (ε : J → E) : hest h ε = (1 / 2 : ℝ) • Zhat h ε := by
  have c : 0 ≤ (Fintype.card J : ℝ) * (Fintype.card J - 1) := by
    rcases Nat.eq_zero_or_pos (Fintype.card J) with z | z
    · simp [z]
    · have : (1 : ℝ) ≤ Fintype.card J := by exact_mod_cast z
      exact mul_nonneg (by linarith) (by linarith)
  have q : h / √((Fintype.card J : ℝ) * (Fintype.card J - 1)) * (h / √((Fintype.card J : ℝ) * (Fintype.card J - 1))) =
      h ^ 2 / ((Fintype.card J : ℝ) * (Fintype.card J - 1)) := by rw [div_mul_div_comm, Real.mul_self_sqrt c, pow_two]
  have e : AlgoTwo.est h ε = Zhat h ε := by
    ext x
    rw [est_apply, Zhat_apply, smul_sum]
    refine sum_congr rfl fun j _ => ?_
    have a : avg ε = mean ε := rfl
    rw [AlgoTwo.qv, a, real_inner_smul_left, smul_smul, smul_smul, ← q]
    congr 1; ring
  rw [hest, e]

/-- The cut makes the matrix smaller. -/
theorem half_le (h : ℝ) (ω0 : 0 ≤ ω) (ε : J → E) : ‖half h ω ε‖ ≤ ‖hest h ε‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => le_trans ?_ ((hest h ε).le_opNorm x)
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [← AlgoTwo.spec (hest_sym h ε) x, half, cutm, CutRule.diag_norm, CutRule.diag_norm]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact pow_le_pow_left₀ (le_min (ev_nonneg (hest_sym h ε) (hest_nonneg h ε) i) ω0) (min_le_left _ _) 2

/-- The number `min (1, (|X₁| + |X₂|)/2)`, which bounds the damping of a step. -/
noncomputable def cap2 (h : ℝ) (ε : (J → E) × (J → E)) : ℝ := min 1 (1 / 2 * (‖hest h ε.1‖ + ‖hest h ε.2‖))

theorem cap2_range (h : ℝ) (ε : (J → E) × (J → E)) : 0 ≤ cap2 h ε ∧ cap2 h ε ≤ 1 := ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩

theorem friction_near (h : ℝ) (ω0 : 0 ≤ ω) (ε : (J → E) × (J → E)) (u : E) :
    ‖friction h ω ε u - u‖ ≤ (1 + ω) ^ 2 * cap2 h ε * ‖u‖ := by
  obtain ⟨A, hA⟩ : ∃ A, A = half h ω ε.1 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = half h ω ε.2 := ⟨_, rfl⟩
  have a1 : ‖A‖ ≤ ω := by rw [hA]; exact half_norm_le h ω0 ε.1
  have b1 : ‖B‖ ≤ ω := by rw [hB]; exact half_norm_le h ω0 ε.2
  have a2 : ‖A‖ ≤ ‖hest h ε.1‖ := by rw [hA]; exact half_le h ω0 ε.1
  have b2 : ‖B‖ ≤ ‖hest h ε.2‖ := by rw [hB]; exact half_le h ω0 ε.2
  obtain ⟨s, hs⟩ : ∃ s, s = ‖A‖ + ‖B‖ := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = ‖hest h ε.1‖ + ‖hest h ε.2‖ := ⟨_, rfl⟩
  have s0 : 0 ≤ s := by rw [hs]; positivity
  have s1 : s ≤ 2 * ω := by linarith
  have s2 : s ≤ t := by linarith
  have u0 := norm_nonneg u
  obtain ⟨d, hd⟩ : ∃ d, d = A u - B u := ⟨_, rfl⟩
  have e : friction h ω ε u - u = -((1 / 4 : ℝ) • (A u + B u)) - (1 / 32 : ℝ) • (A d - B d) := by
    rw [hd, hA, hB]
    change u - (1 / 4 : ℝ) • (half h ω ε.1 u + half h ω ε.2 u) - (1 / 32 : ℝ) • (half h ω ε.1 (half h ω ε.1 u - half h ω ε.2 u) -
      half h ω ε.2 (half h ω ε.1 u - half h ω ε.2 u)) - u = _
    abel
  have p1 := A.le_opNorm u
  have p2 := B.le_opNorm u
  have p3 := A.le_opNorm d
  have p4 := B.le_opNorm d
  have n1 : ‖A u + B u‖ ≤ s * ‖u‖ := (norm_add_le _ _).trans (by rw [hs]; linarith)
  have n2 : ‖d‖ ≤ s * ‖u‖ := by rw [hd]; exact (norm_sub_le _ _).trans (by rw [hs]; linarith)
  have n3 : ‖A d - B d‖ ≤ s * (s * ‖u‖) := by
    refine (norm_sub_le _ _).trans (le_trans (by rw [hs]; linarith : ‖A d‖ + ‖B d‖ ≤ s * ‖d‖) (mul_le_mul_of_nonneg_left n2 s0))
  have k : 1 / 4 * s + 1 / 32 * s ^ 2 ≤ (1 + ω) ^ 2 * cap2 h ε := by
    rw [cap2, ← ht, mul_min_of_nonneg _ _ (sq_nonneg (1 + ω)), mul_one]
    have t0 := s0.trans s2
    have r := mul_le_mul s1 s2 s0 (by linarith : 0 ≤ 2 * ω)
    exact le_min (by nlinarith) (by nlinarith [mul_nonneg ω0 t0, mul_nonneg (mul_nonneg ω0 ω0) t0])
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg, norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4), Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 32)]
  have := mul_le_mul_of_nonneg_right k u0
  linarith

/-! ### The distance from the linear dynamics -/

/-- **Algorithm 1 and the linear dynamics.** -/
theorem thermostat_near [Nonempty J] (hγ : 0 ≤ γ) (ω0 : 0 ≤ ω) (h0 : 0 < h) (h1 : h ≤ 1) (z z' : E × E) (q : ((J → E) × (J → E)) × E) :
    ‖thermostat H m h γ ω (z, q) - thermostat H m h γ ω (z', q) - ((z - z') + h • flow H γ (z - z'))‖ ≤
      (1 + γ ^ 2 + γ * ‖H‖ + ‖H‖) * (1 + ω) ^ 2 * (h ^ 2 + cap2 h q.1) * ‖z - z'‖ := by
  obtain ⟨K, hK⟩ : ∃ K, K = friction h ω q.1 := ⟨_, rfl⟩
  obtain ⟨α, hα⟩ : ∃ α, α = Real.exp (-γ * h) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = z - z' := ⟨_, rfl⟩
  have w1 : w.1 = z.1 - z'.1 := by rw [hw]; rfl
  have w2 : w.2 = z.2 - z'.2 := by rw [hw]; rfl
  obtain ⟨p, hp⟩ : ∃ p, p = w.1 + (h / 2) • w.2 := ⟨_, rfl⟩
  have e2 : (thermostat H m h γ ω (z, q) - thermostat H m h γ ω (z', q)).2 = α • (K w.2 - h • H p) := by
    change (thermostat H m h γ ω (z, q)).2 - (thermostat H m h γ ω (z', q)).2 = _
    rw [thermostat_eq, thermostat_eq]
    simp only [← hK, ← hα, hp, w1, w2, map_add, map_sub, map_smul]
    module
  have e1 : (thermostat H m h γ ω (z, q) - thermostat H m h γ ω (z', q)).1 = p + (h / 2) • (K w.2 - h • H p) := by
    change (thermostat H m h γ ω (z, q)).1 - (thermostat H m h γ ω (z', q)).1 = _
    rw [thermostat_eq, thermostat_eq]
    simp only [← hK, hp, w1, w2, map_add, map_sub, map_smul]
    module
  obtain ⟨n1, n2, n3, n4⟩ := push_le (H := H) (w := w)
  obtain ⟨k0, k1, k2, k3⟩ := exp_small hγ h0.le
  rw [← neg_mul, ← hα] at k0 k1 k2 k3
  have α0 : 0 ≤ α := by rw [hα]; exact (Real.exp_pos _).le
  obtain ⟨c0, c1⟩ := cap2_range h q.1
  obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ = (1 + ω) ^ 2 * cap2 h q.1 := ⟨_, rfl⟩
  have ψ0 : 0 ≤ ψ := by rw [hψ]; positivity
  have n0 := norm_nonneg w
  have M0 := norm_nonneg H
  have W0 : 0 ≤ ‖H‖ * ‖w‖ := by positivity
  have F1 : ‖K w.2 - w.2‖ ≤ ψ * ‖w‖ := by
    rw [hK, hψ]; exact (friction_near h ω0 q.1 w.2).trans (mul_le_mul_of_nonneg_left n2 (by positivity))
  -- both components are at most the same number
  have fin : (ψ + (γ ^ 2 + γ * ‖H‖ + ‖H‖) * h ^ 2) * ‖w‖ ≤ (1 + γ ^ 2 + γ * ‖H‖ + ‖H‖) * (1 + ω) ^ 2 * (h ^ 2 + cap2 h q.1) * ‖w‖ := by
    have L1 : 1 ≤ 1 + γ ^ 2 + γ * ‖H‖ + ‖H‖ := by nlinarith [mul_nonneg hγ M0, sq_nonneg γ]
    have O1 : 1 ≤ (1 + ω) ^ 2 := by nlinarith
    have a1 := le_mul_of_one_le_left ψ0 L1
    have a2 := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (zero_le_one.trans L1) O1) (sq_nonneg h)
    refine mul_le_mul_of_nonneg_right ?_ n0
    rw [hψ] at a1 ⊢
    nlinarith [sq_nonneg h]
  rw [← hw]
  refine le_trans (max_le ?_ ?_) fin
  · have X : (thermostat H m h γ ω (z, q) - thermostat H m h γ ω (z', q) - (w + h • flow H γ w)).1 =
        (h / 2) • (K w.2 - w.2) + (-(h ^ 2 / 2)) • H w.1 + (-(h ^ 3 / 4)) • H w.2 := by
      change (thermostat H m h γ ω (z, q) - thermostat H m h γ ω (z', q)).1 - (w.1 + h • w.2) = _
      rw [e1, hp, map_add, map_smul]; module
    rw [X]
    refine norm_add₃_le.trans ?_
    rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ h / 2), norm_neg, norm_neg,
      Real.norm_of_nonneg (by positivity : 0 ≤ h ^ 2 / 2), Real.norm_of_nonneg (by positivity : 0 ≤ h ^ 3 / 4)]
    have q1 : h / 2 * ‖K w.2 - w.2‖ ≤ 1 * (ψ * ‖w‖) := mul_le_mul (by linarith) F1 (norm_nonneg _) zero_le_one
    have q2 : h ^ 2 / 2 * ‖H w.1‖ ≤ h ^ 2 / 2 * (‖H‖ * ‖w‖) := mul_le_mul_of_nonneg_left n3 (by positivity)
    have q3 : h ^ 3 / 4 * ‖H w.2‖ ≤ h ^ 2 / 4 * (‖H‖ * ‖w‖) := by
      refine mul_le_mul ?_ n4 (norm_nonneg _) (by positivity)
      have := mul_le_mul_of_nonneg_left h1 (sq_nonneg h)
      nlinarith
    have r : 0 ≤ (γ ^ 2 + γ * ‖H‖) * h ^ 2 * ‖w‖ := by positivity
    have r' : 0 ≤ h ^ 2 * (‖H‖ * ‖w‖) := by positivity
    linarith
  · have X : (thermostat H m h γ ω (z, q) - thermostat H m h γ ω (z', q) - (w + h • flow H γ w)).2 =
        α • (K w.2 - w.2) + (α - 1 + γ * h) • w.2 + (((1 - α) * h) • H w.1 + (-(α * h ^ 2 / 2)) • H w.2) := by
      change (thermostat H m h γ ω (z, q) - thermostat H m h γ ω (z', q)).2 - (w.2 + h • (-(γ • w.2) - H w.1)) = _
      rw [e2, hp, map_add, map_smul]; module
    rw [X]
    refine norm_add₃_le.trans ?_
    have t := norm_add_le (((1 - α) * h) • H w.1) ((-(α * h ^ 2 / 2)) • H w.2)
    rw [norm_smul, norm_smul, norm_neg, Real.norm_of_nonneg (mul_nonneg k2 h0.le), Real.norm_of_nonneg (by positivity : 0 ≤ α * h ^ 2 / 2)] at t
    rw [norm_smul, norm_smul, Real.norm_of_nonneg α0, Real.norm_of_nonneg k0]
    have q1 : α * ‖K w.2 - w.2‖ ≤ 1 * (ψ * ‖w‖) := mul_le_mul (by linarith) F1 (norm_nonneg _) zero_le_one
    have q2 : (α - 1 + γ * h) * ‖w.2‖ ≤ (γ * h) ^ 2 / 2 * ‖w‖ := mul_le_mul k1 n2 (norm_nonneg _) (by positivity)
    have q3 : (1 - α) * h * ‖H w.1‖ ≤ γ * h * h * (‖H‖ * ‖w‖) := mul_le_mul (mul_le_mul_of_nonneg_right k3 h0.le) n3 (norm_nonneg _) (by positivity)
    have q4 : α * h ^ 2 / 2 * ‖H w.2‖ ≤ h ^ 2 / 2 * (‖H‖ * ‖w‖) := by
      refine mul_le_mul ?_ n4 (norm_nonneg _) (by positivity)
      have := mul_le_mul_of_nonneg_right (by linarith : α ≤ 1) (sq_nonneg h)
      linarith
    have r : 0 ≤ (γ * h) ^ 2 / 2 * ‖w‖ := by positivity
    have r' : 0 ≤ h ^ 2 * (‖H‖ * ‖w‖) := by positivity
    linarith

/-! ### The stationary law -/

theorem cap2_continuous (h : ℝ) : Continuous (cap2 (J := J) (E := E) h) := by
  have c : Continuous fun ε : J → E => ‖hest h ε‖ := by simp only [hest_eq]; exact ((Zhat_continuous h).const_smul (1 / 2 : ℝ)).norm
  exact continuous_const.min (continuous_const.mul ((c.comp continuous_fst).add (c.comp continuous_snd)))

theorem cap2_integrable [IsProbabilityMeasure ν] (h : ℝ) : Integrable (cap2 h) ((batch J ν).prod (batch J ν)) :=
  Integrable.of_bound (C := 1) (cap2_continuous h).aestronglyMeasurable (.of_forall fun ε => by
    rw [Real.norm_of_nonneg (cap2_range h ε).1]; exact (cap2_range h ε).2)

theorem cap2_mean (hν : ErrorLaw ν) (h : ℝ) :
    ∫ ε, cap2 h ε ∂(batch J ν).prod (batch J ν) ≤ (1 / 2 * ∫ ε : J → E, ‖Zhat 1 ε‖ ∂batch J ν) * h ^ 2 := by
  have := hν.prob
  have i := (Zhat_norm_integrable (J := J) hν 1).const_mul (1 / 4 * h ^ 2)
  have b : ∀ ε : (J → E) × (J → E), cap2 h ε ≤ 1 / 4 * h ^ 2 * ‖Zhat 1 ε.1‖ + 1 / 4 * h ^ 2 * ‖Zhat 1 ε.2‖ := fun ε => by
    refine (min_le_right _ _).trans_eq ?_
    rw [hest_eq, hest_eq, Zhat_scale h ε.1, Zhat_scale h ε.2, norm_smul, norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg (sq_nonneg h),
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    ring
  refine (integral_mono (cap2_integrable h) ((i.comp_fst (batch J ν)).add (i.comp_snd (batch J ν))) b).trans_eq ?_
  have s := integral_add (i.comp_fst (batch J ν)) (i.comp_snd (batch J ν))
  refine s.trans ?_
  rw [integral_fun_fst (fun ε : J → E => 1 / 4 * h ^ 2 * ‖Zhat 1 ε‖), integral_fun_snd (fun ε : J → E => 1 / 4 * h ^ 2 * ‖Zhat 1 ε‖),
    integral_const_mul]
  simp only [probReal_univ, one_smul]
  ring

theorem thermostat_noise [Nonempty J] (hν : ErrorLaw ν) : MemLp (fun q => thermostat (J := J) H m h γ ω ((m, 0), q)) 2 (thermostatDraws J ν) := by
  have := hν.prob
  obtain ⟨α, hα⟩ : ∃ α, α = Real.exp (-γ * h) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = √(1 - Real.exp (-2 * γ * h)) := ⟨_, rfl⟩
  have n1 : MemLp (fun q : ((J → E) × (J → E)) × E => mean q.1.1) 2 (thermostatDraws J ν) :=
    ((mean_memLp hν).comp_fst (batch J ν)).comp_fst (stdGaussian E)
  have n2 : MemLp (fun q : ((J → E) × (J → E)) × E => mean q.1.2) 2 (thermostatDraws J ν) :=
    ((mean_memLp hν).comp_snd (batch J ν)).comp_fst (stdGaussian E)
  have g : MemLp (fun q : ((J → E) × (J → E)) × E => q.2) 2 (thermostatDraws J ν) := normal_memLp.comp_snd ((batch J ν).prod (batch J ν))
  have u : MemLp (fun q : ((J → E) × (J → E)) × E => h • ((1 / 2 : ℝ) • (mean q.1.1 + mean q.1.2))) 2 (thermostatDraws J ν) :=
    ((n1.add n2).const_smul (1 / 2 : ℝ)).const_smul h
  have p : IsProbabilityMeasure (thermostatDraws J ν) := by unfold thermostatDraws; infer_instance
  refine (pair_memLp ((memLp_const m).add (u.const_smul (h / 2))) ((u.const_smul α).add (g.const_smul r))).ae_eq (.of_forall fun q => ?_)
  change _ = thermostat H m h γ ω ((m, 0), q)
  rw [thermostat_eq]
  simp only [← hα, ← hr, smul_zero, add_zero, sub_self, map_zero, zero_add]
  rfl

/-- **Algorithm 1 has exactly one stationary law at small steps**, and its second moments are finite. The target is `N(m, H⁻¹)`, the friction is
`γ > 0`, the eigenvalues are cut at any `ω ≥ 0`, and the errors have any law with mean zero and finite third moments. -/
theorem thermostat_one_law [Nonempty J] (sym : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (a0 : 0 < a) (coer : ∀ x, a * ‖x‖ ^ 2 ≤ ⟪H x, x⟫) (m : E) (hγ : 0 < γ)
    (ω0 : 0 ≤ ω) (hν : ErrorLaw ν) : ∃ h₁ : ℝ, 0 < h₁ ∧ ∀ h, 0 < h → h ≤ h₁ →
      ∃ μ, IsLaw (fun h => thermostat (J := J) H m h γ ω) (thermostatDraws J ν) h μ := by
  have := hν.prob
  have p : IsProbabilityMeasure (thermostatDraws J ν) := by unfold thermostatDraws; infer_instance
  have K0 : 0 ≤ (1 + γ ^ 2 + γ * ‖H‖ + ‖H‖) * (1 + ω) ^ 2 := by positivity
  have M0 : 0 ≤ 1 / 2 * ∫ ε : J → E, ‖Zhat 1 ε‖ ∂batch J ν := mul_nonneg (by norm_num) (integral_nonneg fun _ => norm_nonneg _)
  have r : ∀ (h : ℝ) (q : ((J → E) × (J → E)) × E), 0 ≤ cap2 h q.1 ∧ cap2 h q.1 ≤ 1 := fun h q => cap2_range h q.1
  have i : ∀ h, Integrable (fun q : ((J → E) × (J → E)) × E => cap2 h q.1) (thermostatDraws J ν) := fun h => (cap2_integrable h).comp_fst _
  have e : ∀ h, ∫ q : ((J → E) × (J → E)) × E, cap2 h q.1 ∂thermostatDraws J ν ≤ (1 / 2 * ∫ ε : J → E, ‖Zhat 1 ε‖ ∂batch J ν) * h ^ 2 :=
    fun h => by
      rw [thermostatDraws, integral_fun_fst (fun ε : (J → E) × (J → E) => cap2 h ε)]
      simp only [probReal_univ, one_smul]
      exact cap2_mean hν h
  have n : ∀ h, 0 < h → h ≤ 1 → ∀ (z z' : E × E) (q : ((J → E) × (J → E)) × E),
      ‖thermostat H m h γ ω (z, q) - thermostat H m h γ ω (z', q) - ((z - z') + h • flow H γ (z - z'))‖ ≤
        (1 + γ ^ 2 + γ * ‖H‖ + ‖H‖) * (1 + ω) ^ 2 * (h ^ 2 + cap2 h q.1) * ‖z - z'‖ := fun h h0 h1 z z' q => thermostat_near hγ.le ω0 h0 h1 z z' q
  exact isLaw_of_near (φ := fun h (q : ((J → E) × (J → E)) × E) => cap2 h q.1) (Φ := fun h => thermostat (J := J) H m h γ ω) sym a0 coer hγ K0 M0
    r i e (fun h _ => thermostat_measurable H m h γ ω) n (m, 0) (fun h _ => thermostat_noise hν)

/-- **The posterior mean of Algorithm 1 at small steps is exact, for skewed errors as well.** In the setting of `thermostat_one_law` the mean position of
the stationary law is `m`, and the mean velocity is zero. -/
theorem thermostat_posterior [Nonempty J] (H : E ≃L[ℝ] E) (sym : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (a0 : 0 < a) (coer : ∀ x, a * ‖x‖ ^ 2 ≤ ⟪H x, x⟫) (m : E)
    (hγ : 0 < γ) (ω0 : 0 ≤ ω) (hν : ErrorLaw ν) : ∃ h₁ : ℝ, 0 < h₁ ∧ ∀ h, 0 < h → h ≤ h₁ →
      ∃ μ, IsLaw (fun h => thermostat (J := J) (H : E →L[ℝ] E) m h γ ω) (thermostatDraws J ν) h μ ∧ ∫ z, z.1 ∂μ = m ∧ ∫ z, z.2 ∂μ = 0 := by
  have pν := hν.prob
  obtain ⟨h₁, p, law⟩ := thermostat_one_law (J := J) (H := (H : E →L[ℝ] E)) (ω := ω) sym a0 coer m hγ ω0 hν
  refine ⟨h₁, p, fun h h0 hh => ?_⟩
  obtain ⟨μ, hμ⟩ := law h h0 hh
  have pμ := hμ.1
  refine ⟨μ, hμ, thermostat_mean H m h0 ω0 ?_ hν.mean hμ.2.1 (hμ.2.2.1.integrable one_le_two)⟩
  refine ((integrable_const (1 : ℝ)).add hν.third).mono' aestronglyMeasurable_id (.of_forall fun e => ?_)
  change ‖e‖ ≤ 1 + ‖e‖ ^ 3
  have := norm_nonneg e
  nlinarith [mul_nonneg this (sq_nonneg (‖e‖ - 1)), sq_nonneg (‖e‖ - 1)]

end RTS.OtherKicks
