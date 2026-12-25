import RTS.Accuracy.Epochs.CostExcess
import RTS.Accuracy.Epochs.HeatOtherTargets

/-!
# The price of shuffled epochs, part 3: the steps of the sampler (paper: `eq:epoch-excess`, online appendix: `prop:f-epoch-price`)

The target is a normal posterior with the precision matrix `Λ`. The errors `ξ d` of the `N = m B` data have the sum zero and the covariance
`N Λ`. The chain takes plain steps of the size `h` with the friction `γ`, and nothing corrects for the errors of its batches.

* `variance_limits`: along an eigenvector of `Λ` with the eigenvalue `lam`, the variance of the position settles at `(1/lam) (1 - lam h²/4)`
  without errors. Independent batches add `(1/lam) m ∑ R(l)²`, and shuffled epochs add `(1/lam) stepExcess`.
* `excess_limit`: for small steps and epochs of the duration `m h → T` the number `stepExcess` converges to `excess γ T lam`, which is at most
  `T³ lam² / (24 γ)`. The number of independent batches converges to `T lam / (2 γ)` (`drawn_excess_limit`).
* `data_exist`: for every precision matrix there are data with such errors, and their number can be arbitrarily large.
-/

open MeasureTheory Measure ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace

namespace RTS.EpochCost

open EpoHeat ChainStep EpoData EpoShuffle BatchVar BatchNoReplace

/-! ### The excess for one step size -/

/-- The relative excess of the variance of independent batches in a direction with the precision one, for steps of the size `h` and `m` batches
in a pass through the data: `m ∑ R(l)²`. -/
noncomputable def drawnExcess (γ h : ℝ) (m : ℕ) : ℝ := m * ∑' l, resp γ h l ^ 2

/-- **The relative excess of the variance** of shuffled epochs in a direction with the precision one, for steps of the size `h` and epochs of `m`
batches of `B` data. -/
noncomputable def stepExcess (γ h : ℝ) (m B : ℕ) : ℝ := share γ h m B * drawnExcess γ h m

section limits

variable {γ T lam : ℝ} {h : ℕ → ℝ} {m B : ℕ → ℕ}

/-- Independent batches: `m ∑ R(l)² → T / (2 γ)`. -/
theorem drawn_unit_limit (hγ : 0 < γ) (hpos : ∀ j, 0 < h j) (h0 : Tendsto h atTop (𝓝 0)) (hm : Tendsto (fun j => (m j : ℝ) * h j) atTop (𝓝 T)) :
    Tendsto (fun j => drawnExcess γ (h j) (m j)) atTop (𝓝 (T / (2 * γ))) := by
  have c := (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp (cov2_limit hγ hpos h0)) 0)) 0
  have e : ∀ j, (h j)⁻¹ * ∑' l, resp γ (h j) l ^ 2 = ((h j)⁻¹ • cov2 γ (h j)) 0 0 := fun j => by
    rw [Matrix.smul_apply, smul_eq_mul, cov2, Matrix.of_apply]
    congr 1
    exact tsum_congr fun l => pow_two _
  have l := hm.mul c
  have v : T * (!![1 / (2 * γ), 0; 0, 1 / (2 * γ)] : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = T / (2 * γ) := by simp [div_eq_mul_inv]
  rw [v] at l
  refine l.congr fun j => ?_
  rw [← e, drawnExcess]
  have := (hpos j).ne'
  field_simp

theorem step_unit_limit (hγ : 0 < γ) (hpos : ∀ j, 0 < h j) (h0 : Tendsto h atTop (𝓝 0)) (T0 : 0 < T)
    (hm : Tendsto (fun j => (m j : ℝ) * h j) atTop (𝓝 T)) (hB : ∀ j, 1 ≤ B j) :
    Tendsto (fun j => stepExcess γ (h j) (m j) (B j)) atTop (𝓝 (unitExcess γ T)) := by
  have l := (share_limit hγ hpos h0 T0 hm hB).mul (drawn_unit_limit hγ hpos h0 hm)
  rwa [mul_comm (left γ T)] at l

/-- **Independent batches for small steps**: in a direction with the precision `lam` the relative excess converges to `T lam / (2 γ)`. -/
theorem drawn_excess_limit (hγ : 0 < γ) (l0 : 0 < lam) (hpos : ∀ j, 0 < h j) (h0 : Tendsto h atTop (𝓝 0))
    (hm : Tendsto (fun j => (m j : ℝ) * h j) atTop (𝓝 T)) :
    Tendsto (fun j => drawnExcess (γ / √lam) (h j * √lam) (m j)) atTop (𝓝 (T * lam / (2 * γ))) := by
  have s0 : 0 < √lam := Real.sqrt_pos.mpr l0
  have l := drawn_unit_limit (T := T * √lam) (div_pos hγ s0) (fun j => mul_pos (hpos j) s0) (by simpa using h0.mul_const √lam)
    ((hm.mul_const √lam).congr fun j => by ring)
  have e : T * √lam / (2 * (γ / √lam)) = T * lam / (2 * γ) := by
    calc T * √lam / (2 * (γ / √lam)) = T * (√lam * √lam) / (2 * γ) := by field_simp
      _ = _ := by rw [Real.mul_self_sqrt l0.le]
  rwa [e] at l

/-- **Shuffled epochs for small steps**: when `h → 0` and `m h → T`, the relative excess of the variance in a direction with the precision `lam`
converges to `excess γ T lam`, for batches of any sizes. The limit is at most `T³ lam² / (24 γ)`. -/
theorem excess_limit (hγ : 0 < γ) (l0 : 0 < lam) (hpos : ∀ j, 0 < h j) (h0 : Tendsto h atTop (𝓝 0)) (T0 : 0 < T)
    (hm : Tendsto (fun j => (m j : ℝ) * h j) atTop (𝓝 T)) (hB : ∀ j, 1 ≤ B j) :
    Tendsto (fun j => stepExcess (γ / √lam) (h j * √lam) (m j) (B j)) atTop (𝓝 (excess γ T lam)) ∧
      excess γ T lam ≤ T ^ 3 * lam ^ 2 / (24 * γ) := by
  have s0 : 0 < √lam := Real.sqrt_pos.mpr l0
  refine ⟨?_, excess_le hγ T0 l0⟩
  rw [excess_eq hγ l0]
  exact step_unit_limit (div_pos hγ s0) (fun j => mul_pos (hpos j) s0) (by simpa using h0.mul_const √lam) (mul_pos T0 s0)
    ((hm.mul_const √lam).congr fun j => by ring) hB

end limits

/-! ### The chain -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The errors of the data have the sum zero and the covariance `N Λ` for `N` data and the precision matrix `Λ` of the posterior. -/
structure WellSpecified {D : Type*} [Fintype D] (Λ : E →L[ℝ] E) (ξ : D → E) : Prop where
  sum_zero : ∑ d, ξ d = 0
  cov : ∀ w, (Fintype.card D : ℝ)⁻¹ * ∑ d, ⟪w, ξ d⟫ ^ 2 = Fintype.card D * ⟪Λ w, w⟫

/-- **There are such data for every precision matrix**, and their number can be arbitrarily large. -/
theorem data_exist {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) {lam : ι → ℝ} (l0 : ∀ i, 0 ≤ lam i) {Λ : E →L[ℝ] E}
    (hΛ : ∀ i, Λ (b i) = lam i • b i) (n : ℕ) : ∃ ξ : ι × Bool × Fin n → E, WellSpecified Λ ξ := by
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = Fintype.card (ι × Bool × Fin n) := ⟨_, rfl⟩
  have N0 : 0 ≤ N := by rw [hN]; positivity
  have eN : N = Fintype.card ι * (2 * n) := by rw [hN]; simp
  refine ⟨fun d => ((if d.2.1 then 1 else -1) * √(N * lam d.1 * Fintype.card ι)) • b d.1, ⟨?_, fun w => ?_⟩⟩
  · rw [Fintype.sum_prod_type]
    refine sum_eq_zero fun i _ => ?_
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp
  · have q : ⟪Λ w, w⟫ = ∑ i, lam i * ⟪w, b i⟫ ^ 2 := by
      have h1 : Λ w = ∑ i, (⟪b i, w⟫ * lam i) • b i := by
        conv_lhs => rw [← b.sum_repr w]
        rw [_root_.map_sum]
        exact sum_congr rfl fun i _ => by rw [map_smul, hΛ, smul_smul, b.repr_apply_apply]
      rw [h1, sum_inner]
      exact sum_congr rfl fun i _ => by rw [real_inner_smul_left, real_inner_comm w (b i)]; ring
    have s : ∑ d : ι × Bool × Fin n, ⟪w, ((if d.2.1 then 1 else -1) * √(N * lam d.1 * Fintype.card ι)) • b d.1⟫ ^ 2 =
        ∑ i, 2 * n * (N * lam i * Fintype.card ι) * ⟪w, b i⟫ ^ 2 := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun i _ => ?_
      have r : √(N * lam i * Fintype.card ι) ^ 2 = N * lam i * Fintype.card ι :=
        Real.sq_sqrt (mul_nonneg (mul_nonneg N0 (l0 i)) (by positivity))
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      simp only [real_inner_smul_right, mul_pow, r, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      simp; ring
    rw [s, q, ← hN]
    rcases eq_or_ne N 0 with h | h
    · rw [h]; simp
    · rw [mul_sum, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      field_simp
      rw [eN]; ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {D : Type*} [Fintype D] [DecidableEq D] {K : Type*} [Fintype K]
  [DecidableEq K] [Nonempty K] [MeasurableSpace (K → D)] [MeasurableSingletonClass (K → D)] {m : ℕ} {ξ : D → E} {u : E} {γ h lam : ℝ}

/-- **The variance of the position for every step size.** The target is a normal posterior with the precision matrix `Λ`, and `u` is a unit vector
with `Λ u = lam u`. The steps are plain steps with the step size `h < 2 / √lam` and the friction `γ`. From every start with second moments the
variance of `u · x` converges

* without errors to `(1/lam) (1 - lam h²/4)`,
* with batches of `B` independent draws to `(1/lam) (1 - lam h²/4 + drawnExcess)`,
* with a new uniformly random order of the data in every epoch, as an average over the steps, to `(1/lam) (1 - lam h²/4 + stepExcess)`. -/
theorem variance_limits {ν : Measure (K → D)} [IsProbabilityMeasure ν] (hν : ∀ b, ν.real {b} = pr (un D) b) {Λ : E →L[ℝ] E}
    (sym : ∀ x y, ⟪Λ x, y⟫ = ⟪x, Λ y⟫) (hu : ‖u‖ = 1) (l0 : 0 < lam) (eig : Λ u = lam • u) (hγ : 0 < γ) (h0 : 0 < h) (h2 : h < 2 / √lam)
    (hm : 2 ≤ m) (hD : Fintype.card D = m * Fintype.card K) (W : WellSpecified Λ ξ) (μ : Measure (E × E)) [IsProbabilityMeasure μ]
    (S : MemLp id 2 μ) :
    Tendsto (fun t => Var[fun z : E × E => ⟪u, z.1⟫; (fun μ => Pk (fun x => -Λ x) (fun _ _ => 0) ν (fun _ _ _ => 1) γ h ∘ₘ μ)^[t] μ])
      atTop (𝓝 (lam⁻¹ * (1 - lam * h ^ 2 / 4))) ∧
    Tendsto (fun t => Var[fun z : E × E => ⟪u, z.1⟫; (fun μ => Pk (fun x => -Λ x) (fun b _ => av ξ b) ν (fun _ _ _ => 1) γ h ∘ₘ μ)^[t] μ])
      atTop (𝓝 (lam⁻¹ * (1 - lam * h ^ 2 / 4 + drawnExcess (γ / √lam) (h * √lam) m))) ∧
    Tendsto (fun t : ℕ => (t : ℝ)⁻¹ * ∑ i ∈ range t, Var[fun z : E × E => ⟪u, z.1⟫; lawOn (fun x => -Λ x) (av ξ) γ (pe m K D) blk h μ i])
      atTop (𝓝 (lam⁻¹ * (1 - lam * h ^ 2 / 4 + stepExcess (γ / √lam) (h * √lam) m (Fintype.card K)))) := by
  have s0 : 0 < √lam := Real.sqrt_pos.mpr l0
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = (√lam)⁻¹ := ⟨_, rfl⟩
  have σ0 : 0 < σ := by rw [hσ]; positivity
  have σ2 : σ ^ 2 = lam⁻¹ := by rw [hσ, inv_pow, Real.sq_sqrt l0.le]
  have e1 : γ / √lam = γ * σ := by rw [hσ, div_eq_mul_inv]
  have e2 : h * √lam = h / σ := by rw [hσ, div_inv_eq_mul]
  have eig' : Λ u = (σ ^ 2)⁻¹ • u := by rw [σ2, inv_inv, eig]
  have B0 : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have hD' : (Fintype.card D : ℝ) = m * Fintype.card K := by exact_mod_cast hD
  have v : var1 ξ u = m * Fintype.card K * lam := by
    rw [var1, W.cov, eig, real_inner_smul_left, real_inner_self_eq_norm_sq, hu, hD']; ring
  have H : σ ^ 4 * heat (γ * σ) (h / σ) (Fintype.card K) ξ u = lam⁻¹ * drawnExcess (γ / √lam) (h * √lam) m := by
    rw [heat, v, drawnExcess, e1, e2, show σ ^ 4 = (σ ^ 2) ^ 2 by ring, σ2]
    have := l0.ne'
    field_simp
  obtain ⟨a1, a2, a3⟩ := epoch_heat_direction hν (s := fun x => -Λ x) (by fun_prop) (score_gauss sym eig') hu σ0 hγ h0
    (by rwa [hσ, ← div_eq_mul_inv]) hm hD W.sum_zero μ (sec_of_memLp S u)
  have b0 : σ ^ 2 - h ^ 2 / 4 = lam⁻¹ * (1 - lam * h ^ 2 / 4) := by
    rw [σ2]; have := l0.ne'; field_simp
  refine ⟨?_, ?_, ?_⟩
  · rwa [b0] at a1
  · rw [H, b0, ← mul_add] at a2
    exact a2
  · rw [H, b0, mul_left_comm, ← mul_add, ← e1, ← e2] at a3
    exact a3

/-- The hypotheses of `variance_limits` hold together for the posterior `N(0, 1)` on the line with `2 n` data for every `n ≥ 1`, batches of one
datum and `γ = h = 1`. The excess is then positive for independent batches. -/
theorem variance_limits_example (n : ℕ) (n0 : 0 < n) : ∃ ξ : Fin 1 × Bool × Fin n → ℝ, WellSpecified (1 : ℝ →L[ℝ] ℝ) ξ ∧
    Tendsto (fun t : ℕ => (t : ℝ)⁻¹ * ∑ i ∈ range t, Var[fun z : ℝ × ℝ => ⟪(1 : ℝ), z.1⟫;
        lawOn (fun x : ℝ => -(1 : ℝ →L[ℝ] ℝ) x) (av ξ) 1 (pe (2 * n) Unit (Fin 1 × Bool × Fin n)) blk 1 (dirac 0) i])
      atTop (𝓝 ((1 : ℝ)⁻¹ * (1 - 1 * 1 ^ 2 / 4 + stepExcess (1 / √1) (1 * √1) (2 * n) (Fintype.card Unit)))) ∧ 0 < drawnExcess 1 1 (2 * n) := by
  obtain ⟨ξ, W⟩ := data_exist (OrthonormalBasis.singleton (Fin 1) ℝ) (lam := fun _ => 1) (fun _ => zero_le_one) (Λ := (1 : ℝ →L[ℝ] ℝ))
    (fun i => by simp) n
  have c : Fintype.card (Fin 1 × Bool × Fin n) = 2 * n * Fintype.card Unit := by simp
  have : Nonempty (Fin 1 × Bool × Fin n) := ⟨(0, true, ⟨0, n0⟩)⟩
  obtain ⟨ν, pν, hν⟩ := CutSharp.law_batch (μ := pr (J := Unit) (un (Fin 1 × Bool × Fin n))) (fun b => pr_nonneg (fun d => un_nonneg d) b)
    (pr_sum (un_sum Fintype.card_pos))
  have sym : ∀ x y : ℝ, ⟪(1 : ℝ →L[ℝ] ℝ) x, y⟫ = ⟪x, (1 : ℝ →L[ℝ] ℝ) y⟫ := fun x y => rfl
  have two : 2 ≤ 2 * n := by omega
  have lim := variance_limits (K := Unit) (m := 2 * n) (γ := 1) (h := 1) (lam := 1) (u := (1 : ℝ)) hν sym (by simp) one_pos (by simp) one_pos
    one_pos (by rw [Real.sqrt_one]; norm_num) two c W (dirac 0) (memLp_dirac (by simp))
  refine ⟨ξ, W, lim.2.2, ?_⟩
  have p := lag_pos ((stable_iff (γ := 1) (h := 1) one_pos one_pos).mpr (by norm_num)) one_pos
  exact mul_pos (by exact_mod_cast (by omega : 0 < 2 * n)) p

end RTS.EpochCost
