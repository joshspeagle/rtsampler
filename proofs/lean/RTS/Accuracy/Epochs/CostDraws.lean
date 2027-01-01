import RTS.Accuracy.Epochs.CostPrice
import RTS.Accuracy.Epochs.HeatOtherTargets
import RTS.Dynamics.LinearLangevin.LinearChainCorrelations

/-!
# The price of shuffled epochs, part 4: the time for an effective draw (paper: `eq:epoch-cost`, online appendix: `prop:f-epoch-price`)

`drawTime γ κ` in `CostPrice.lean` is the time for an effective draw of the chain without errors. This file explains this choice.

* `average_unchanged`: run the chain with and without the errors of its batches, from the same start and with the same normal vectors. The errors
  of an epoch add up to zero, so the averages of the position over `K` steps differ by at most `C / K`. The number `C` depends on neither the
  orders of the epochs nor the normal vectors nor `K`. The same holds for the midpoints, where the gradients are computed. So long averages of
  the position have the same standard error with and without the errors, and the time for a draw of the position is the same.
* `free_correlation`: for the chain without errors the autocorrelation of the position at the lag `k` is `(M^k)₀₀`, and that of its square is
  `((M^k)₀₀)²`, where `M` is the matrix of one step.
* `draw_times`: the integrated autocorrelation times of the chain without errors, in units of the duration, converge to `2 γ / lam` for the
  position and to `γ / lam + 1 / γ` for its square. `drawTime_max`: `drawTime γ κ` is the largest of them over all
  precisions `lam ≥ 1/κ`.
-/

open MeasureTheory ProbabilityTheory Finset Filter Topology Matrix
open scoped RealInnerProductSpace

namespace RTS.EpochCost

open EpoHeat ChainStep KineticRefresh RefreshExpansion EpoShuffle BatchVar

/-! ### Sums over the steps of a linear chain -/

section sums

variable {γ h : ℝ} {n : ℕ → ℝ} {e : ℕ → (Fin 2 → ℝ) → ℝ}

/-- The chain without noise has no fixed point except zero. -/
theorem det_ne (h0 : 0 < h) : (1 - stepM γ h).det ≠ 0 := by
  have e : (1 - stepM γ h).det = h ^ 2 / 2 * (1 + ca γ h) := by
    rw [Matrix.det_fin_two]; simp [stepM]; ring
  rw [e]
  have := ca_pos γ h
  positivity

/-- The sum of a linear functional over the steps, for the chain that is driven by the numbers `n 0, n 1, …` from zero. -/
theorem sum_steps (e0 : ∀ L, e 0 L = 0) (sub : ∀ k L L', e k (L - L') = e k L - e k L')
    (step : ∀ k L, e (k + 1) L = e k (L ᵥ* stepM γ h) + respL γ h L 0 * n k) {L L' : Fin 2 → ℝ} (hL : L' - L' ᵥ* stepM γ h = L) (K : ℕ) :
    ∑ k ∈ range K, e k L = -e K L' + respL γ h L' 0 * ∑ k ∈ range K, n k := by
  induction K with
  | zero => simp [e0]
  | succ K ih => rw [sum_range_succ, ih, sum_range_succ, step, ← hL, sub]; ring

theorem steps_bound (e0 : ∀ L, e 0 L = 0) (step : ∀ k L, e (k + 1) L = e k (L ᵥ* stepM γ h) + respL γ h L 0 * n k) {A : ℝ}
    (hn : ∀ k, |n k| ≤ A) (K : ℕ) : ∀ L, |e K L| ≤ A * ∑ j ∈ range K, |respL γ h L j| := by
  induction K with
  | zero => intro L; simp [e0]
  | succ K ih =>
    intro L
    rw [step, sum_range_succ', mul_add]
    refine (abs_add_le _ _).trans (add_le_add ((ih _).trans_eq ?_) ?_)
    · simp only [respL_mul]
    · rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hn K) (abs_nonneg _)

/-- **The sums over the steps stay bounded** if the partial sums of the errors stay bounded. -/
theorem sums_bounded (hs : Stable γ h) (h0 : 0 < h) (L : Fin 2 → ℝ) (A R : ℝ) : ∃ C, ∀ (n : ℕ → ℝ) (e : ℕ → (Fin 2 → ℝ) → ℝ),
    (∀ L, e 0 L = 0) → (∀ k L L', e k (L - L') = e k L - e k L') → (∀ k L, e (k + 1) L = e k (L ᵥ* stepM γ h) + respL γ h L 0 * n k) →
      (∀ k, |n k| ≤ A) → (∀ K, |∑ k ∈ range K, n k| ≤ R) → ∀ K, |∑ k ∈ range K, e k L| ≤ C := by
  obtain ⟨L', hL⟩ : ∃ L' : Fin 2 → ℝ, L' - L' ᵥ* stepM γ h = L := by
    refine ⟨L ᵥ* (1 - stepM γ h)⁻¹, ?_⟩
    have i := Matrix.nonsing_inv_mul (1 - stepM γ h) (isUnit_iff_ne_zero.mpr (det_ne h0))
    calc L ᵥ* (1 - stepM γ h)⁻¹ - L ᵥ* (1 - stepM γ h)⁻¹ ᵥ* stepM γ h = L ᵥ* (1 - stepM γ h)⁻¹ ᵥ* (1 - stepM γ h) := by
          rw [Matrix.vecMul_sub, Matrix.vecMul_one]
      _ = L := by rw [Matrix.vecMul_vecMul, i, Matrix.vecMul_one]
  obtain ⟨r, r1, r0, C, -, hC⟩ := respL_bound hs L'
  have sm : Summable fun j => |respL γ h L' j| :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hC ((summable_geometric_of_lt_one r0.le r1).mul_left C)
  refine ⟨A * (∑' j, |respL γ h L' j|) + |respL γ h L' 0| * R, fun n e e0 sub step hn hR K => ?_⟩
  have A0 : 0 ≤ A := (abs_nonneg _).trans (hn 0)
  rw [sum_steps e0 sub step hL]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_neg]
    exact (steps_bound e0 step hn K L').trans (mul_le_mul_of_nonneg_left (sm.sum_le_tsum _ fun _ _ => abs_nonneg _) A0)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hR K) (abs_nonneg _)

/-- If the errors of every epoch of `m` steps add up to zero, then all partial sums are bounded. -/
theorem partial_sums {m : ℕ} (m0 : 0 < m) {A : ℝ} (hn : ∀ k, |n k| ≤ A) (z : ∀ k, ∑ i ∈ range m, n (m * k + i) = 0) (K : ℕ) :
    |∑ k ∈ range K, n k| ≤ m * A := by
  have A0 : 0 ≤ A := (abs_nonneg _).trans (hn 0)
  have w : ∀ q, ∑ k ∈ range (m * q), n k = 0 := fun q => by
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, sum_range_add, ih, z, add_zero]
  rw [← Nat.div_add_mod K m, sum_range_add, w, zero_add]
  calc |∑ i ∈ range (K % m), n (m * (K / m) + i)| ≤ ∑ i ∈ range (K % m), |n (m * (K / m) + i)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ range (K % m), A := sum_le_sum fun i _ => hn _
    _ = (K % m : ℕ) * A := by rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ m * A := mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.mod_lt K m0).le) A0

end sums

/-! ### The chain with and without errors -/

section chain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {β : Type*} {s : E → E} {u : E} {σ γ h : ℝ}

/-- **The chain as a function of its random numbers**: the state after `k` steps from `z`, when step `i` uses the batch `b i`, whose error is
`a (b i)`, and the normal vector `ξ i`. -/
noncomputable def run (s : E → E) (a : β → E) (γ h : ℝ) (b : ℕ → β) (ξ : ℕ → E) (z : E × E) : ℕ → E × E
  | 0 => z
  | k + 1 => mv (GG s (fun b _ => a b) (fun _ _ _ => 1) h (b k) (run s a γ h b ξ z k)) (ca γ h) (cs γ h) (ξ k)

/-- **The averages of the position do not feel the errors.** The score satisfies `u · s(x) = - (u · x) / σ²`, as for a normal posterior and a
principal direction `u` with the precision `1/σ²`. The errors `u · a (b k)` are bounded, and those of every epoch of `m` steps add up to zero. Then
the sums of `u · (x + c v)` over the first `K` steps of the chains with and without errors differ by at most a constant, which depends on neither
the batches nor the normal vectors nor the start nor `K`. The case `c = 0` is the position and `c = h/2` the midpoint. -/
theorem sums_unchanged (hs : ∀ x, ⟪u, s x⟫ = -((σ ^ 2)⁻¹ * ⟪u, x⟫)) (σ0 : 0 < σ) (hγ : 0 < γ) (h0 : 0 < h) (h2 : h < 2 * σ) {m : ℕ} (m0 : 0 < m)
    (a : β → E) {A : ℝ} (hA : ∀ b, |⟪u, a b⟫| ≤ A) (c : ℝ) : ∃ C, ∀ (b : ℕ → β), (∀ k, ∑ i ∈ range m, ⟪u, a (b (m * k + i))⟫ = 0) →
      ∀ (ξ : ℕ → E) (z : E × E) (K : ℕ), |∑ k ∈ range K, ⟪u, (run s a γ h b ξ z k).1 + c • (run s a γ h b ξ z k).2⟫ -
        ∑ k ∈ range K, ⟪u, (run s (fun _ => 0) γ h b ξ z k).1 + c • (run s (fun _ => 0) γ h b ξ z k).2⟫| ≤ C := by
  have st : Stable (γ * σ) (h / σ) := (stable_iff (mul_pos hγ σ0) (div_pos h0 σ0)).mpr ((div_lt_iff₀ σ0).mpr h2)
  obtain ⟨C, hC⟩ := sums_bounded st (div_pos h0 σ0) ![σ, c] (σ * A) (m * (σ * A))
  refine ⟨C, fun b hb ξ z K => ?_⟩
  have hn : ∀ k, |σ * ⟪u, a (b k)⟫| ≤ σ * A := fun k => by
    rw [abs_mul, abs_of_pos σ0]; exact mul_le_mul_of_nonneg_left (hA _) σ0.le
  have key := hC (fun k => σ * ⟪u, a (b k)⟫)
    (fun k L => lin (1 : ℝ) L (along u σ (run s a γ h b ξ z k)) - lin (1 : ℝ) L (along u σ (run s (fun _ => 0) γ h b ξ z k)))
    (fun L => by simp [run]) (fun k L L' => by simp only [lin, Pi.sub_apply]; ring) (fun k L => by
      simp only [run]
      rw [along_step hs σ0, along_step (a := fun _ : β => (0 : E)) hs σ0, lin_step, lin_step]
      simp; ring) hn (partial_sums m0 hn fun k => by rw [← mul_sum, hb, mul_zero]) K
  have e : ∀ y : E × E, lin (1 : ℝ) ![σ, c] (along u σ y) = ⟪u, y.1 + c • y.2⟫ := fun y => by
    simp only [lin, along, Matrix.cons_val_zero, Matrix.cons_val_one, inner_add_right, real_inner_smul_right, RCLike.inner_apply, conj_trivial,
      mul_one]
    field_simp
  simp only [e, sum_sub_distrib] at key
  exact key

variable {D K : Type*} [Fintype D] [Fintype K] {m : ℕ}

/-- The batch of step `t`, when epoch `j` passes through the data in the order `o j`. -/
def batchAt (m0 : 0 < m) (o : ℕ → (Fin m × K ≃ D)) (t : ℕ) : K → D := blk (o (t / m)) ⟨t % m, Nat.mod_lt t m0⟩

/-- **Shuffled epochs do not change the averages of the position.** The errors of the data have the sum zero, and epoch `j` uses the data in the
order `o j`. For all orders, all normal vectors and all starts, the averages of `u · (x + c v)` over the first `K` steps differ from those of the
chain without errors by at most `C / K`. -/
theorem average_unchanged (hs : ∀ x, ⟪u, s x⟫ = -((σ ^ 2)⁻¹ * ⟪u, x⟫)) (σ0 : 0 < σ) (hγ : 0 < γ) (h0 : 0 < h) (h2 : h < 2 * σ) (m0 : 0 < m)
    {ε : D → E} (z : ∑ d, ε d = 0) (c : ℝ) : ∃ C, ∀ (o : ℕ → (Fin m × K ≃ D)) (ξ : ℕ → E) (y : E × E) (T : ℕ),
      |(T : ℝ)⁻¹ * ∑ k ∈ range T, ⟪u, (run s (av ε) γ h (batchAt m0 o) ξ y k).1 + c • (run s (av ε) γ h (batchAt m0 o) ξ y k).2⟫ -
        (T : ℝ)⁻¹ * ∑ k ∈ range T, ⟪u, (run s (fun _ => 0) γ h (batchAt m0 o) ξ y k).1 + c • (run s (fun _ => 0) γ h (batchAt m0 o) ξ y k).2⟫| ≤
          C / T := by
  classical
  obtain ⟨A, hA⟩ : ∃ A, ∀ b : K → D, |⟪u, av ε b⟫| ≤ A := by
    obtain ⟨A, hA⟩ := (Set.finite_range fun b : K → D => |⟪u, av ε b⟫|).bddAbove
    exact ⟨A, fun b => hA ⟨b, rfl⟩⟩
  obtain ⟨C, hC⟩ := sums_unchanged hs σ0 hγ h0 h2 m0 (av ε) hA c
  refine ⟨C, fun o ξ y T => ?_⟩
  have key := hC (batchAt m0 o) (fun k => ?_) ξ y T
  · rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left key (by positivity)
  · have e : ∀ i : Fin m, ⟪u, av ε (batchAt m0 o (m * k + i))⟫ = ⟪u, av ε (blk (o k) i)⟫ := fun i => by
      have e1 : (m * k + i) / m = k := by rw [Nat.mul_add_div m0, Nat.div_eq_of_lt i.2, add_zero]
      have e2 : (m * k + i) % m = i := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt i.2]
      have e3 : (⟨(m * k + i) % m, Nat.mod_lt _ m0⟩ : Fin m) = i := Fin.ext e2
      rw [batchAt, e1, e3]
    rw [Finset.sum_range fun i => ⟪u, av ε (batchAt m0 o (m * k + i))⟫]
    simp only [e]
    simp only [av, real_inner_smul_right, blk]
    rw [← mul_sum, ← inner_sum, ← Fintype.sum_prod_type' fun (i : Fin m) (j : K) => ε (o k (i, j)), Equiv.sum_comp (o k) ε, z, inner_zero_right,
      mul_zero]

end chain

/-! ### The chain without errors -/

/-- **Autocorrelations of the chain without errors** in the stationary regime, along a direction with the precision one: `(M^k)₀₀` for the
position and `((M^k)₀₀)²` for its square. The pair of position and velocity moves by the matrix `M = stepM γ h` and the normal number of the
refresh, and its stationary law has the covariance matrix `diag (1 - h²/4, 1)`. -/
theorem free_correlation {γ h : ℝ} (hγ : 0 < γ) (h0 : 0 < h) (h2 : h < 2) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {w : ℕ × Fin 1 → Ω → ℝ} (hw : LinChain.Noise w P) (k : ℕ) :
    Langevin.corr ((LinearLaw.block ℝ !![√(1 - h ^ 2 / 4), 0; 0, 1]).prod P) (fun p => LinChain.run (stepM γ h) !![0; cs γ h] w p.1 p.2 0 0)
        (fun p => LinChain.run (stepM γ h) !![0; cs γ h] w p.1 p.2 k 0) = (stepM γ h ^ k) 0 0 ∧
      Langevin.corr ((LinearLaw.block ℝ !![√(1 - h ^ 2 / 4), 0; 0, 1]).prod P)
        (fun p => LinChain.run (stepM γ h) !![0; cs γ h] w p.1 p.2 0 0 ^ 2)
        (fun p => LinChain.run (stepM γ h) !![0; cs γ h] w p.1 p.2 k 0 ^ 2) = ((stepM γ h ^ k) 0 0) ^ 2 := by
  have R0 : 0 < 1 - h ^ 2 / 4 := by nlinarith
  have hc : (!![√(1 - h ^ 2 / 4), 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) * !![√(1 - h ^ 2 / 4), 0; 0, 1]ᵀ = !![1 - h ^ 2 / 4, 0; 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Real.mul_self_sqrt R0.le]
  have q := cs_sq hγ h0.le
  refine LinChainCorr.corr_chain hw R0 zero_le_one hc ?_ k
  rw [hc]
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, univ_unique, sum_singleton]
  fin_cases i <;> fin_cases j <;> simp [stepM]
  · ring
  · ring
  · ring
  · linear_combination q

/-- Integrated autocorrelation times of a chain with the matrices `A j` that is close to the Langevin equation for small steps, in a direction with
the precision `lam`. -/
theorem times_scaled {γ lam : ℝ} (hγ : 0 < γ) (l0 : 0 < lam) {h : ℕ → ℝ} (hpos : ∀ j, 0 < h j) (h0 : Tendsto h atTop (𝓝 0))
    {A : ℕ → Matrix (Fin 2) (Fin 2) ℝ} (hA : Tendsto (fun j => (h j * √lam)⁻¹ • (A j - 1)) atTop (𝓝 (Langevin.drift (γ / √lam)))) :
    Tendsto (fun j => h j * (2 * ∑' k, (A j ^ k) 0 0 - 1)) atTop (𝓝 (2 * γ / lam)) ∧
      Tendsto (fun j => h j * (2 * ∑' k, ((A j ^ k) 0 0) ^ 2 - 1)) atTop (𝓝 (γ / lam + 1 / γ)) := by
  have s0 : 0 < √lam := Real.sqrt_pos.mpr l0
  have q : √lam * √lam = lam := Real.mul_self_sqrt l0.le
  have pos' : ∀ j, 0 < h j * √lam := fun j => mul_pos (hpos j) s0
  have lim' : Tendsto (fun j => h j * √lam) atTop (𝓝 0) := by simpa using h0.mul_const √lam
  obtain ⟨a1, a2⟩ := LinChainCorr.times_limit (div_pos hγ s0) pos' lim' hA
  constructor
  · have l := a1.div_const √lam
    have e : 2 * (γ / √lam) / √lam = 2 * γ / lam := by
      calc 2 * (γ / √lam) / √lam = 2 * γ / (√lam * √lam) := by field_simp
        _ = _ := by rw [q]
    rw [e] at l
    exact l.congr fun j => by field_simp
  · have l := a2.div_const √lam
    have e : (1 + (γ / √lam) ^ 2) / (γ / √lam) / √lam = γ / lam + 1 / γ := by
      calc (1 + (γ / √lam) ^ 2) / (γ / √lam) / √lam = γ / (√lam * √lam) + 1 / γ := by field_simp; ring
        _ = _ := by rw [q]
    rw [e] at l
    exact l.congr fun j => by field_simp

/-- **The time for a draw** of the chain without errors, in a direction with the precision `lam` and for small steps: the step size times the
integrated autocorrelation time converges to `2 γ / lam` for the position and to `γ / lam + 1 / γ` for its square. -/
theorem draw_times {γ lam : ℝ} (hγ : 0 < γ) (l0 : 0 < lam) {h : ℕ → ℝ} (hpos : ∀ j, 0 < h j) (h0 : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun j => h j * (2 * ∑' k, (stepM (γ / √lam) (h j * √lam) ^ k) 0 0 - 1)) atTop (𝓝 (2 * γ / lam)) ∧
      Tendsto (fun j => h j * (2 * ∑' k, ((stepM (γ / √lam) (h j * √lam) ^ k) 0 0) ^ 2 - 1)) atTop (𝓝 (γ / lam + 1 / γ)) :=
  times_scaled hγ l0 hpos h0 (stepM_limit (fun j => mul_pos (hpos j) (Real.sqrt_pos.mpr l0)) (by simpa using h0.mul_const √lam))

/-- `drawTime γ κ` is the largest of these times over the precisions `lam ≥ 1/κ`, and it belongs to `lam = 1/κ`. -/
theorem drawTime_max {γ κ : ℝ} (hγ : 0 < γ) (hκ : 0 < κ) :
    (∀ lam, 1 / κ ≤ lam → max (2 * γ / lam) (γ / lam + 1 / γ) ≤ drawTime γ κ) ∧ max (2 * γ / (1 / κ)) (γ / (1 / κ) + 1 / γ) = drawTime γ κ := by
  constructor
  · intro lam hl
    have l0 : 0 < lam := lt_of_lt_of_le (by positivity) hl
    have h1 : 1 / lam ≤ κ := by rw [div_le_iff₀ l0]; rw [div_le_iff₀ hκ] at hl; linarith
    have h2 : γ / lam ≤ γ * κ := by rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left h1 hγ.le
    exact max_le_max (by rw [mul_div_assoc]; linarith) (by linarith)
  · rw [drawTime]; congr 1 <;> simp [div_eq_mul_inv]

end RTS.EpochCost
