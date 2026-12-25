import RTS.Dynamics.GaussianEnergy.SamplerAgainstRotation

/-!
# One DKD step on a standard normal target, for the step on `(x, u)` (paper: `lem:beskos-step`)

`step` states parts (a), (b) and (c) of the lemma for the sampler step itself, with the kick point `y = x + (h/2) u`, the
rapidity `δ = h c |y|` of the kick, `c = 1/(D-1)`, and the midpoint rapidity `β`. `Gam_eq` is the integral form of `Γ`.
`trajectory`: the energy error of a trajectory is the sum of the energy errors of its steps, for the exact score of `N(0, I_D)`.
-/

open MeasureTheory Measure Real Set Metric
open scoped RealInnerProductSpace

namespace RTS.AdjStep

open Sampler GaussianStart MartsLimit EnergyIdentity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The moves of one DKD step of arc `h`. -/
noncomputable def mv (h : ℝ) : List (Sub × Unit) := (DKD h).map fun m => (m, ())

/-- The kick point `y = x + (h/2) u`. -/
noncomputable def yy (h : ℝ) (z : Phase E) : E := z.1 + (h / 2) • (z.2 : E)

/-- The rapidity of the kick, `δ = h c |y|` with `c = 1/(D-1)`. -/
noncomputable def dd (h : ℝ) (z : Phase E) : ℝ := h * (1 / (cod E : ℝ)) * ‖yy h z‖

/-- The midpoint rapidity `β`, with `tanh (β + δ/2) = y·u/|y|`. -/
noncomputable def bb (h : ℝ) (z : Phase E) : ℝ := artanh (⟪yy h z, (z.2 : E)⟫ / ‖yy h z‖) - dd h z / 2

/-- `A = cosh² (δ/2) + sinh² β`. -/
noncomputable def AA (δ β : ℝ) : ℝ := cosh (δ / 2) ^ 2 + sinh β ^ 2

theorem uu (u : Dir E) : ⟪(u : E), (u : E)⟫ = 1 := by rw [real_inner_self_eq_norm_sq]; simp

/-- `m > 0` means that `x` is not parallel to `u`. -/
theorem mm_pos_iff (z : Phase E) : 0 < mm z ↔ ¬ ∃ c : ℝ, z.1 = c • (z.2 : E) := by
  have e : mm z = ‖z.1 - qq z • (z.2 : E)‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Sampler.norm_dir, mul_one, norm_eq_abs, sq_abs, mm]
    change _ = _ - 2 * (qq z * qq z) + _
    ring
  constructor
  · rintro h ⟨c, hc⟩
    have q : qq z = c := by rw [qq, hc, real_inner_smul_left, uu, mul_one]
    rw [e, q, ← hc, sub_self, norm_zero] at h
    norm_num at h
  · intro h
    rw [e]
    have : z.1 - qq z • (z.2 : E) ≠ 0 := fun k => h ⟨qq z, sub_eq_zero.mp k⟩
    have := norm_pos_iff.mpr this
    positivity

/-- The integral form of `Γ`. -/
theorem Gam_eq (δ β : ℝ) : Gam δ β =
    δ / 2 * (tanh (β + δ / 2) + tanh (β - δ / 2)) - ∫ t in (β - δ / 2)..(β + δ / 2), tanh t := by
  have d : ∀ t : ℝ, HasDerivAt (fun t => log (cosh t)) (tanh t) t := fun t => by
    have := (hasDerivAt_cosh t).log (cosh_pos t).ne'
    rwa [← tanh_eq_sinh_div_cosh] at this
  have c : Continuous tanh := continuous_iff_continuousAt.mpr fun t => (hasDerivAt_tanh t).continuousAt
  rw [Gam, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t) (c.intervalIntegrable _ _)]

/-- `P = m + (q + h/2)²` and `y·u = q + h/2`. -/
theorem yy_mq (h : ℝ) (z : Phase E) : ‖yy h z‖ ^ 2 = mm z + (qq z + h / 2) ^ 2 ∧ ⟪yy h z, (z.2 : E)⟫ = qq z + h / 2 := by
  constructor
  · rw [yy, norm_add_sq_real, inner_smul_right, norm_smul, Sampler.norm_dir, mul_one, norm_eq_abs, sq_abs, mm]
    change _ + 2 * (h / 2 * qq z) + _ = _
    ring
  · rw [yy, inner_add_left, real_inner_smul_left, uu, mul_one]; rfl

/-- `δ` and `β` depend on `(m, q)` only. -/
theorem of_mq (h : ℝ) (z : Phase E) :
    dd h z = h * (1 / (cod E : ℝ)) * √(mm z + (qq z + h / 2) ^ 2) ∧
    bb h z = artanh ((qq z + h / 2) / √(mm z + (qq z + h / 2) ^ 2)) - dd h z / 2 := by
  obtain ⟨a, b⟩ := yy_mq h z
  have a' : √(mm z + (qq z + h / 2) ^ 2) = ‖yy h z‖ := by rw [← a, sqrt_sq (norm_nonneg _)]
  exact ⟨by rw [a', dd], by rw [a', bb, b]⟩

set_option maxHeartbeats 800000 in
/-- **`lem:beskos-step`** for the step on `(x, u)`, from `x` not parallel to `u` (`mm_pos_iff`). -/
theorem step (h0 : 0 < cod E) {h : ℝ} (h1 : 0 < h) {z : Phase E} (hz : 0 < mm z) :
    let z' := run field (mv h) z
    let y := yy h z
    let δ := dd h z
    let β := bb h z
    y ≠ 0 ∧ tanh (β + δ / 2) = ⟪y, (z.2 : E)⟫ / ‖y‖ ∧ 0 < mm z' ∧
    (⟪y, (z'.2 : E)⟫ / ‖y‖ = tanh (β - δ / 2) ∧ ZK (h • field () y) z.2 = cosh (β - δ / 2) / cosh (β + δ / 2)) ∧
    (mm z' - mm z = ‖y‖ ^ 2 * sinh δ * sinh (2 * β) / AA δ β ^ 2 ∧ qq z' - qq z = h - ‖y‖ * sinh δ / AA δ β) ∧
    (energy L0 field (mv h) z = (‖z'.1‖ ^ 2 - ‖z.1‖ ^ 2) / 2 + cod E * log (ZK (h • field () y) z.2) ∧
      energy L0 field (mv h) z =
        cod E * (δ / 2 * (tanh (β + δ / 2) + tanh (β - δ / 2)) - ∫ t in (β - δ / 2)..(β + δ / 2), tanh t)) := by
  obtain ⟨P1, P2⟩ := yy_mq h z
  intro z' y δ β
  have n0 : (0 : ℝ) < cod E := by exact_mod_cast h0
  have hy : y = yy h z := rfl
  have hδ : δ = h * (1 / (cod E : ℝ)) * ‖y‖ := rfl
  have hβ : β = artanh (⟪y, (z.2 : E)⟫ / ‖y‖) - δ / 2 := rfl
  have hz' : z' = run field (mv h) z := rfl
  rw [← hy] at P1 P2
  clear_value y δ β z'
  obtain ⟨x, u⟩ := z
  simp only at P2 hβ ⊢
  obtain ⟨q, hq⟩ : ∃ q, q = qq (x, u) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = mm (x, u) := ⟨_, rfl⟩
  rw [← hq, ← hm] at P1
  rw [← hq] at P2
  rw [← hm] at hz
  rw [← hq, ← hm]
  have y0 : y ≠ 0 := by
    intro e; rw [e, norm_zero] at P1; nlinarith [sq_nonneg (q + h / 2)]
  have ny := norm_pos_iff.mpr y0
  have rng : (q + h / 2) / ‖y‖ ∈ Ioo (-1 : ℝ) 1 := by
    have : |q + h / 2| < ‖y‖ := abs_lt_of_sq_lt_sq (by rw [P1]; linarith) ny.le
    rw [abs_lt] at this
    exact ⟨by rw [lt_div_iff₀ ny]; linarith, by rw [div_lt_one ny]; exact this.2⟩
  have eT : tanh (β + δ / 2) = (q + h / 2) / ‖y‖ := by
    rw [hβ, P2, sub_add_cancel, tanh_artanh rng]
  have ha : 0 < h * (1 / (cod E : ℝ)) := by positivity
  have ew : h • field () y = -((h * (1 / (cod E : ℝ))) • y) := by rw [field, smul_neg, smul_smul]
  obtain ⟨k1, k2⟩ := inward y0 ha u
  rw [P2, ← hδ, ← eT] at k1 k2
  rw [rapidity_kick] at k2
  rw [rapidity_Z] at k1
  obtain ⟨u', hu'⟩ : ∃ u', u' = KK (-((h * (1 / (cod E : ℝ))) • y)) u := ⟨_, rfl⟩
  rw [← hu'] at k2
  have ez : z' = (y + (h / 2) • (u' : E), u') := by
    rw [hz']
    simp only [mv, DKD, List.map, run, act]
    change _ = _
    rw [show x + (h / 2) • (u : E) = y from hy.symm, ew, ← hu']
  have eL : tot field (mv h) (x, u) = log (ZK (h • field () y) u) := by
    simp only [mv, DKD, List.map, tot, lz, act]
    rw [show x + (h / 2) • (u : E) = y from hy.symm]; ring
  obtain ⟨p', hp'⟩ : ∃ p', p' = ‖y‖ * tanh (β - δ / 2) := ⟨_, rfl⟩
  rw [← hp'] at k2
  have q' : qq z' = p' + h / 2 := by
    rw [ez]; simp only [qq]
    rw [inner_add_left, real_inner_smul_left, uu, k2, mul_one]
  have xx' : ‖z'.1‖ ^ 2 = ‖y‖ ^ 2 + h * p' + h ^ 2 / 4 := by
    rw [ez]; simp only
    rw [norm_add_sq_real, inner_smul_right, k2, norm_smul, Sampler.norm_dir, mul_one, norm_eq_abs, sq_abs]; ring
  have m' : mm z' = ‖y‖ ^ 2 - p' ^ 2 := by rw [mm, q', xx']; ring
  have xx : ‖x‖ ^ 2 = ‖y‖ ^ 2 - h * (q + h / 2) + h ^ 2 / 4 := by
    have : m = ‖x‖ ^ 2 - q ^ 2 := by rw [hm, hq, mm]
    rw [P1, this]; ring
  have eq : q + h / 2 = ‖y‖ * tanh (β + δ / 2) := by rw [eT, mul_div_cancel₀ _ ny.ne']
  have S := sqrt_sq ny.le
  have D1 := rapidity_dq (‖y‖ ^ 2) δ β
  have D2 := rapidity_dm (sq_nonneg ‖y‖) δ β
  rw [S, ← eq, ← hp'] at D1 D2
  have R := rapidity_energy (P := ‖y‖ ^ 2) (h := h) (c := 1 / (cod E : ℝ)) (by positivity) β
  simp only [S, ← hδ, one_div_one_div] at R
  rw [← eq, ← hp'] at R
  have en : energy L0 field (mv h) (x, u) = (‖z'.1‖ ^ 2 - ‖x‖ ^ 2) / 2 + cod E * log (ZK (h • field () y) u) := by
    rw [energy, eL, ← hz', L0, L0]; ring
  refine ⟨y0, by rw [eT, P2], ?_, ⟨?_, by rw [ew, k1]⟩, ⟨?_, ?_⟩, en, ?_⟩
  · rw [m', hp', mul_pow]
    have := tanh_sq_lt_one (β - δ / 2)
    nlinarith [pow_pos ny 2]
  · rw [ez]; simp only
    rw [k2, hp', mul_div_cancel_left₀ _ ny.ne']
  · rw [m', AA, ← D2]; linarith
  · rw [q', AA, ← D1]; ring
  · rw [en, xx', xx, ew, k1, ← Gam_eq, Gam, ← rapidity_Z]
    linarith

/-- One more step at the start of a trajectory. -/
theorem moves_succ (h : ℝ) (K : ℕ) : moves (DKD h) (fun _ : Fin (K + 1) => ()) = mv h ++ moves (DKD h) fun _ : Fin K => () := by
  simp [moves, mv, List.ofFn_succ]

/-- **A trajectory**: `x_k` is never parallel to `u_k`, and the energy error is the sum of the energy errors of the steps, each
`(D-1) Γ(δ, β)` at the state before the step. -/
theorem trajectory (h0 : 0 < cod E) {h : ℝ} (h1 : 0 < h) {z : Phase E} (hz : 0 < mm z) :
    (∀ k, 0 < mm ((run field (mv h))^[k] z)) ∧ ∀ K : ℕ, energy L0 field (moves (DKD h) fun _ : Fin K => ()) z =
      ∑ k ∈ Finset.range K, energy L0 field (mv h) ((run field (mv h))^[k] z) ∧
      energy L0 field (moves (DKD h) fun _ : Fin K => ()) z = ∑ k ∈ Finset.range K,
        cod E * Gam (dd h ((run field (mv h))^[k] z)) (bb h ((run field (mv h))^[k] z)) := by
  have pos : ∀ k, 0 < mm ((run field (mv h))^[k] z) := fun k => by
    induction k with
    | zero => exact hz
    | succ k ih => rw [Function.iterate_succ_apply']; exact (step h0 h1 ih).2.2.1
  have sum : ∀ (K : ℕ) (z : Phase E), energy L0 field (moves (DKD h) fun _ : Fin K => ()) z =
      ∑ k ∈ Finset.range K, energy L0 field (mv h) ((run field (mv h))^[k] z) := fun K => by
    induction K with
    | zero => intro z; simp [moves, energy, run, tot]
    | succ K ih =>
      intro z
      rw [moves_succ, Finset.sum_range_succ', energy, run_append, tot_append]
      simp only [Function.iterate_succ_apply, Function.iterate_zero, id]
      rw [← ih, energy, energy]; ring
  refine ⟨pos, fun K => ⟨sum K z, (sum K z).trans (Finset.sum_congr rfl fun k _ => ?_)⟩⟩
  rw [(step h0 h1 (pos k)).2.2.2.2.2.2, Gam_eq]

/-- The quantities of `BeskosSampler` are those of the lemma. -/
theorem beskos (ℓ : ℝ) (n : ℕ) (z : Phase (Sp n)) :
    BeskosSampler.step ℓ n z = run field (mv (ℓ * ((n : ℝ) + 1) ^ (1 / 4 : ℝ))) z ∧
    BeskosSampler.dl ℓ n z = dd (ℓ * ((n : ℝ) + 1) ^ (1 / 4 : ℝ)) z ∧
    BeskosSampler.bt ℓ n z = bb (ℓ * ((n : ℝ) + 1) ^ (1 / 4 : ℝ)) z := by
  have a : BeskosSampler.dl ℓ n z = dd (ℓ * ((n : ℝ) + 1) ^ (1 / 4 : ℝ)) z := by rw [dd, cod_Sp]; rfl
  exact ⟨rfl, a, by rw [bb, ← a]; rfl⟩

end RTS.AdjStep
