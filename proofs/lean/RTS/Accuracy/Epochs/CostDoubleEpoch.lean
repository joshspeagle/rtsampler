import RTS.Accuracy.Epochs.CostShuffled

/-!
# The price of symmetric epochs, part 4: the steps of the sampler (paper: `app:epochs`, online appendix: `prop:f-symmetric`)

A symmetric epoch draws a new random order of the data, uses its `m` batches in this order and then the same batches in the reverse order. So a
double epoch has `2 m` steps with the batches `double b`, that is `b 0, …, b (m - 1), b (m - 1), …, b 0`.

* `ends_limit`: for epochs with a random word of any kind, whose responses have the mean zero, the variance of the position at the ends of the
  epochs converges, and the limit is the variance without errors plus the sum of the mean squares of the responses.
* `kick_double`: for symmetric epochs these mean squares are multiples of `pairSpread`, the variance of the responses to the pairs of equal
  batches. This uses only the variance and the covariance of the errors of an epoch.
* `symmetric_limit`: for a normal posterior the relative excess of the variance in a direction with the precision `lam` is `symStepExcess`. By
  `symmetric_stationary` this is also the excess under a stationary law of the chain of double epochs.
-/

open MeasureTheory Measure ProbabilityTheory Finset Filter Topology Matrix
open scoped RealInnerProductSpace ENNReal

namespace RTS.EpochCost

open EpoHeat ChainStep StepSplitting SplitStep KineticRefresh RefreshExpansion EpoWord EpoLaw EpoRec EpoData EpoShuffle BatchVar BatchNoReplace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {β : Type*} {a : β → E} {γ h : ℝ} {u : E} {m n : ℕ}

/-! ### The responses to the batches of a symmetric epoch -/

/-- **The batches of a symmetric epoch**: `b 0, …, b (m - 1)`, and then the same batches in the reverse order. -/
def double (b : Fin m → β) : Fin (m + m) → β := Fin.append b fun i => b i.rev

theorem hit_ofFn (b : Fin n → β) (L : Fin 2 → ℝ) :
    hit γ h a u L (List.ofFn b) = ∑ i : Fin n, respL γ h L (n - 1 - i) * ⟪u, a (b i)⟫ := by
  have h1 := hit_take (γ := γ) (h := h) (a := a) (u := u) (v := fun _ : Unit => b) () le_rfl L
  rw [List.take_of_length_le (by simp)] at h1
  rw [h1, Finset.sum_range]
  exact sum_congr rfl fun i _ => by rw [er, dite_eq_left i.2]

/-- The response of the functional `L` at the end of a double epoch to the two uses of the batch that is `i` places away from the turning
point. -/
noncomputable def pairL (γ h : ℝ) (L : Fin 2 → ℝ) (m i : ℕ) : ℝ := respL γ h L (m + i) + respL γ h L (m - 1 - i)

theorem hit_double (b : Fin m → β) (L : Fin 2 → ℝ) :
    hit γ h a u L (List.ofFn (double b)) = ∑ i : Fin m, pairL γ h L m i * ⟪u, a (b i.rev)⟫ := by
  rw [hit_ofFn, Fin.sum_univ_add, ← Equiv.sum_comp Fin.revPerm, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have hi := i.2
  have e1 : m + m - 1 - ((Fin.castAdd m (Fin.revPerm i) : Fin (m + m)) : ℕ) = m + i := by
    simp only [Fin.revPerm_apply, Fin.val_castAdd, Fin.val_rev]; omega
  have e2 : m + m - 1 - ((Fin.natAdd m i : Fin (m + m)) : ℕ) = m - 1 - i := by
    simp only [Fin.val_natAdd]; omega
  rw [e1, e2, double, Fin.append_left, Fin.append_right, pairL, Fin.revPerm_apply]; ring

/-- The response of the position to the two uses of a batch, `k` double epochs after the double epoch of the batch. -/
noncomputable def pairResp (γ h : ℝ) (m k i : ℕ) : ℝ := resp γ h ((m + m) * k + (m + i)) + resp γ h ((m + m) * k + (m - 1 - i))

/-- `m ∑ c² - (∑ c)²` for the responses `c` to the pairs of equal batches: the version of `spread` for finite steps. -/
noncomputable def pairSpread (γ h : ℝ) (m k : ℕ) : ℝ :=
  m * ∑ i ∈ range m, pairResp γ h m k i ^ 2 - (∑ i ∈ range m, pairResp γ h m k i) ^ 2

theorem pairL_row (k i : ℕ) : pairL γ h (![1, 0] ᵥ* stepM γ h ^ ((m + m) * k)) m i = pairResp γ h m k i := by
  rw [pairL, respL_pow, respL_pow, respL_pos, respL_pos, pairResp]

theorem pairSpread_nonneg (k : ℕ) : 0 ≤ pairSpread γ h m k := by
  have := sq_sum_le_card_mul_sum_sq (s := range m) (f := fun i => pairResp γ h m k i)
  rw [card_range] at this
  exact sub_nonneg.mpr this

theorem pairSpread_summable (hs : Stable γ h) (m0 : 0 < m) : Summable (pairSpread γ h m) := by
  have sr : Summable fun l => resp γ h l ^ 2 := (summable_lag hs 0).congr fun l => by rw [add_zero, sq]
  have sa : ∀ a, Summable fun k => resp γ h ((m + m) * k + a) ^ 2 := fun a =>
    sr.comp_injective (i := fun k => (m + m) * k + a) fun x y e => Nat.eq_of_mul_eq_mul_left (by omega : 0 < m + m) (Nat.add_right_cancel e)
  refine Summable.of_nonneg_of_le pairSpread_nonneg (fun k => ?_)
    ((summable_sum fun i (_ : i ∈ range m) => ((sa (m + i)).add (sa (m - 1 - i))).mul_left 2).mul_left (m : ℝ))
  rw [pairSpread]
  refine (sub_le_self _ (sq_nonneg _)).trans (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (Nat.cast_nonneg m))
  rw [pairResp]
  nlinarith [sq_nonneg (resp γ h ((m + m) * k + (m + i)) - resp γ h ((m + m) * k + (m - 1 - i)))]

/-! ### Linear combinations of the errors of an epoch -/

section errors

variable {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} {v : Ω → Fin m → β} {s q : ℝ}

theorem sum_mean (H : Errs p v a u s q) (c : Fin m → ℝ) : ∑ ω, p ω * ∑ i, c i * ⟪u, a (v ω i)⟫ = 0 := by
  simp only [mul_sum]
  rw [Finset.sum_comm]
  refine sum_eq_zero fun i _ => ?_
  have e : ∀ ω, p ω * (c i * ⟪u, a (v ω i)⟫) = c i * (p ω * ⟪u, a (v ω i)⟫) := fun ω => by ring
  simp only [e]
  rw [← mul_sum, H.mean, mul_zero]

/-- The mean square of a linear combination of the errors of an epoch. -/
theorem sum_square (H : Errs p v a u s q) (c : Fin m → ℝ) :
    ∑ ω, p ω * (∑ i, c i * ⟪u, a (v ω i)⟫) ^ 2 = (s + q) * ∑ i, c i ^ 2 - q * (∑ i, c i) ^ 2 := by
  have e : ∀ ω, p ω * (∑ i, c i * ⟪u, a (v ω i)⟫) ^ 2 = ∑ i, ∑ j, c i * c j * (p ω * (⟪u, a (v ω i)⟫ * ⟪u, a (v ω j)⟫)) := fun ω => by
    rw [sq, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  have e2 : ∀ i j, ∑ ω, c i * c j * (p ω * (⟪u, a (v ω i)⟫ * ⟪u, a (v ω j)⟫)) = c i * -q * c j + if i = j then (s + q) * c i ^ 2 else 0 :=
      fun i j => by
    rw [← mul_sum]
    rcases eq_or_ne i j with rfl | hij
    · have : ∑ ω, p ω * (⟪u, a (v ω i)⟫ * ⟪u, a (v ω i)⟫) = s := by rw [← H.var i]; exact sum_congr rfl fun ω _ => by rw [sq]
      rw [this, ite_eq_left rfl]; ring
    · rw [H.cov i j hij, ite_eq_right hij, add_zero]; ring
  simp only [e]
  rw [Finset.sum_comm]
  calc ∑ i, ∑ ω, ∑ j, c i * c j * (p ω * (⟪u, a (v ω i)⟫ * ⟪u, a (v ω j)⟫)) = ∑ i, (c i * (-q * ∑ j, c j) + (s + q) * c i ^ 2) := by
        refine sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm, sum_congr rfl fun j _ => e2 i j, sum_add_distrib, sum_ite_eq, ite_eq_left (mem_univ i), ← mul_sum]; ring
    _ = _ := by rw [sum_add_distrib, ← mul_sum, ← sum_mul]; ring

theorem errs_rev (H : Errs p v a u s q) : Errs p (fun ω i => v ω i.rev) a u s q :=
  ⟨fun _ => H.mean _, fun _ => H.var _, fun _ _ hij => H.cov _ _ fun e => hij (Fin.rev_injective e)⟩

/-- The mean square of the responses to the errors of an epoch with the random word `w`. -/
noncomputable def kick (γ h : ℝ) (p : Ω → ℝ) (w : Ω → Fin n → β) (a : β → E) (u : E) (L : Fin 2 → ℝ) : ℝ :=
  ∑ ω, p ω * hit γ h a u L (List.ofFn (w ω)) ^ 2

theorem double_mean (H : Errs p v a u s q) (L : Fin 2 → ℝ) : ∑ ω, p ω * hit γ h a u L (List.ofFn (double (v ω))) = 0 := by
  simp only [hit_double]
  exact sum_mean (errs_rev H) fun i => pairL γ h L m i

/-- **The errors of a symmetric epoch** after `k` more double epochs. For shuffled data `s = (m - 1) q`. -/
theorem kick_double (H : Errs p v a u s q) (hq : s + q = m * q) (k : ℕ) :
    kick γ h p (fun ω => double (v ω)) a u (![1, 0] ᵥ* stepM γ h ^ ((m + m) * k)) = q * pairSpread γ h m k := by
  rw [kick]
  simp only [hit_double, pairL_row]
  rw [sum_square (errs_rev H) fun i => pairResp γ h m k i, hq, pairSpread, Finset.sum_range, Finset.sum_range]; ring

end errors

/-! ### The variance at the ends of the epochs -/

section chain

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
  {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} {w : Ω → Fin n → β} {μ : Measure (E × E)} [IsProbabilityMeasure μ]

theorem epo_prob (hp : Wt p) : IsProbabilityMeasure (epo a γ p w h ∘ₘ μ) := by
  rw [← stg_full]; exact stg_prob hp n

/-- The first two moments after an epoch with a random word whose responses have the mean zero. -/
theorem epo_moments (hp : Wt p) (M0 : ∀ L, ∑ ω, p ω * hit γ h a u L (List.ofFn (w ω)) = 0) (S : Sec u μ) :
    Sec u (epo a γ p w h ∘ₘ μ) ∧ ∀ L,
      sm u (epo a γ p w h ∘ₘ μ) L = sm u μ (L ᵥ* stepM γ h ^ n) + (kick γ h p w a u L + warm γ h u L n) ∧
        mn u (epo a γ p w h ∘ₘ μ) L = mn u μ (L ᵥ* stepM γ h ^ n) := by
  have pr : IsProbabilityMeasure (epo a γ p w h ∘ₘ μ) := epo_prob hp
  refine of_lint fun L t => ?_
  have c0 : 0 ≤ kick γ h p w a u L + warm γ h u L n :=
    add_nonneg (sum_nonneg fun ω _ => mul_nonneg (hp.nn ω) (sq_nonneg _)) (warm_nonneg n)
  have q0 := form_nonneg S (L ᵥ* stepM γ h ^ n) t
  refine ⟨by linarith, ?_⟩
  rw [epo, Measure.lintegral_bind (Kernel.aemeasurable _) (sq_meas u L t).aemeasurable]
  simp only [epoch_sq hp (fun ω => List.length_ofFn) (M0 L) t]
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one, lint_sq S, ← kick, ← ENNReal.ofReal_add q0 c0]
  congr 1; ring

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem warm_add (L : Fin 2 → ℝ) (i k : ℕ) : warm γ h u L (i + k) = warm γ h u L i + warm γ h u (L ᵥ* stepM γ h ^ i) k := by
  rw [warm, sum_range_add]
  congr 1
  exact sum_congr rfl fun j _ => by rw [Matrix.vecMul_vecMul, ← pow_add]

/-- The first two moments after `k` epochs. -/
theorem ends_moments (hp : Wt p) (M0 : ∀ L, ∑ ω, p ω * hit γ h a u L (List.ofFn (w ω)) = 0) (S : Sec u μ) (k : ℕ) :
    IsProbabilityMeasure ((fun μ => epo a γ p w h ∘ₘ μ)^[k] μ) ∧ Sec u ((fun μ => epo a γ p w h ∘ₘ μ)^[k] μ) ∧ ∀ L,
      sm u ((fun μ => epo a γ p w h ∘ₘ μ)^[k] μ) L = sm u μ (L ᵥ* stepM γ h ^ (n * k)) + warm γ h u L (n * k) +
          ∑ i ∈ range k, kick γ h p w a u (L ᵥ* stepM γ h ^ (n * i)) ∧
        mn u ((fun μ => epo a γ p w h ∘ₘ μ)^[k] μ) L = mn u μ (L ᵥ* stepM γ h ^ (n * k)) := by
  induction k with
  | zero => exact ⟨‹IsProbabilityMeasure μ›, S, fun L => by simp [warm]⟩
  | succ k ih =>
    obtain ⟨pr, S', e⟩ := ih
    rw [Function.iterate_succ_apply']
    obtain ⟨X, hX⟩ : ∃ X, X = (fun μ => epo a γ p w h ∘ₘ μ)^[k] μ := ⟨_, rfl⟩
    rw [← hX] at pr S' e ⊢
    obtain ⟨S1, e1⟩ := epo_moments (γ := γ) (h := h) hp M0 S'
    refine ⟨epo_prob hp, S1, fun L => ⟨?_, ?_⟩⟩
    · have r : ∀ i, L ᵥ* stepM γ h ^ n ᵥ* stepM γ h ^ (n * i) = L ᵥ* stepM γ h ^ (n * (i + 1)) := fun i => by
        rw [Matrix.vecMul_vecMul, ← pow_add]; congr 2; ring
      have r0 : L ᵥ* stepM γ h ^ (n * 0) = L := by rw [mul_zero, pow_zero, Matrix.vecMul_one]
      rw [(e1 L).1, (e _).1, r, sum_range_succ', r0, show warm γ h u L (n * (k + 1)) = warm γ h u L (n + n * k) by congr 1; ring, warm_add]
      simp only [r]; ring
    · rw [(e1 L).2, (e _).2, Matrix.vecMul_vecMul, ← pow_add]; congr 3; ring

/-- **The variance at the ends of the epochs converges**, from every start with second moments along `u`. -/
theorem ends_limit (hγ : 0 < γ) (h0 : 0 < h) (hs : Stable γ h) (hp : Wt p) (M0 : ∀ L, ∑ ω, p ω * hit γ h a u L (List.ofFn (w ω)) = 0)
    (S : Sec u μ) (n0 : 0 < n) (sq : Summable fun k => kick γ h p w a u (![1, 0] ᵥ* stepM γ h ^ (n * k))) :
    Tendsto (fun k => Var[fun z : E × E => ⟪u, z.1⟫; (fun μ => epo a γ p w h ∘ₘ μ)^[k] μ]) atTop
      (𝓝 (‖u‖ ^ 2 * (1 - h ^ 2 / 4) + ∑' k, kick γ h p w a u (![1, 0] ᵥ* stepM γ h ^ (n * k)))) := by
  have sub : Tendsto (fun k => n * k) atTop atTop := tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_left k n0) tendsto_id
  have l1 := (sm_tendsto hs S ![1, 0]).comp sub
  have l2 := ((mn_tendsto hs S ![1, 0]).comp sub).pow 2
  have l3 : Tendsto (fun k => warm γ h u ![1, 0] (n * k)) atTop (𝓝 (‖u‖ ^ 2 * (1 - h ^ 2 / 4))) := by
    have l := ((hasSum_thermal hγ h0 hs ![1, 0]).mul_left (‖u‖ ^ 2)).tendsto_sum_nat.comp sub
    have e : ‖u‖ ^ 2 * ((1 - h ^ 2 / 4) * (![1, 0] : Fin 2 → ℝ) 0 ^ 2 + (![1, 0] : Fin 2 → ℝ) 1 ^ 2) = ‖u‖ ^ 2 * (1 - h ^ 2 / 4) := by simp
    rw [e] at l
    exact l.congr fun k => sum_congr rfl fun i _ => by ring
  have l := ((l1.add l3).add sq.hasSum.tendsto_sum_nat).sub l2
  rw [zero_add, zero_pow two_ne_zero, sub_zero] at l
  refine l.congr fun k => ?_
  obtain ⟨pr, S', e⟩ := ends_moments (γ := γ) (h := h) hp M0 S k
  rw [var_eq S', (e _).1, (e _).2]; rfl

end chain

/-! ### Shuffled data and normal posteriors -/

/-- **The relative excess of the variance** at the ends of symmetric epochs in a direction with the precision one, for steps of the size `h` and
epochs of `m` batches of `B` data. -/
noncomputable def symStepExcess (γ h : ℝ) (m B : ℕ) : ℝ := (m * B : ℝ) / (m * B - 1) * ∑' k, pairSpread γ h m k

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {D : Type*} [Fintype D] [DecidableEq D] {K : Type*} [Fintype K]
  [DecidableEq K] [Nonempty K] [MeasurableSpace (K → D)] [MeasurableSingletonClass (K → D)] {ξ : D → E} {lam : ℝ}

/-- **A symmetric epoch of the sampler** with the score `s` and the errors `ξ d` of the data: it draws a uniformly random order of the data, takes
a plain step with each of its `m` batches, and then a plain step with each of the same batches in the reverse order. -/
noncomputable def symEpoch (s : E → E) (ξ : D → E) (γ h : ℝ) (m : ℕ) (K : Type*) [Fintype K] [DecidableEq K] [MeasurableSpace (K → D)] :
    Kernel (E × E) (E × E) :=
  epoch s (fun b _ => av ξ b) (fun _ _ _ => 1) γ (pe m K D) (fun ω => List.ofFn (double (blk ω))) h

/-- **The variance of the position at the ends of symmetric epochs, for every step size.** The target is a normal posterior with the precision
matrix `Λ`, and `u` is a unit vector with `Λ u = lam u`. From every start with second moments the variance of `u · x` converges to
`(1/lam) (1 - lam h²/4 + symStepExcess)`. -/
theorem symmetric_limit {Λ : E →L[ℝ] E} (sym : ∀ x y, ⟪Λ x, y⟫ = ⟪x, Λ y⟫) (hu : ‖u‖ = 1) (l0 : 0 < lam) (eig : Λ u = lam • u) (hγ : 0 < γ)
    (h0 : 0 < h) (h2 : h < 2 / √lam) (hm : 2 ≤ m) (hD : Fintype.card D = m * Fintype.card K) (W : WellSpecified Λ ξ) (μ : Measure (E × E))
    [IsProbabilityMeasure μ] (S : MemLp id 2 μ) :
    Tendsto (fun k => Var[fun z : E × E => ⟪u, z.1⟫; (fun μ => symEpoch (fun x => -Λ x) ξ γ h m K ∘ₘ μ)^[k] μ]) atTop
      (𝓝 (lam⁻¹ * (1 - lam * h ^ 2 / 4 + symStepExcess (γ / √lam) (h * √lam) m (Fintype.card K)))) := by
  have s0 : 0 < √lam := Real.sqrt_pos.mpr l0
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = (√lam)⁻¹ := ⟨_, rfl⟩
  have σ0 : 0 < σ := by rw [hσ]; positivity
  have σ2 : σ ^ 2 = lam⁻¹ := by rw [hσ, inv_pow, Real.sq_sqrt l0.le]
  have e1 : γ / √lam = γ * σ := by rw [hσ, div_eq_mul_inv]
  have e2 : h * √lam = h / σ := by rw [hσ, div_inv_eq_mul]
  have eig' : Λ u = (σ ^ 2)⁻¹ • u := by rw [σ2, inv_inv, eig]
  have m0 : 0 < m := by omega
  have B1 : 1 ≤ Fintype.card K := Fintype.card_pos
  have hN : 2 ≤ Fintype.card D := by rw [hD]; nlinarith
  have hD' : (Fintype.card D : ℝ) = m * Fintype.card K := by exact_mod_cast hD
  have hN' : (2 : ℝ) ≤ Fintype.card D := by exact_mod_cast hN
  have B0 : (0 : ℝ) < Fintype.card K := by exact_mod_cast B1
  -- the chain on the line
  have z' : ∑ d, σ * ⟪u, ξ d⟫ = 0 := by rw [← mul_sum, ← inner_sum, W.sum_zero, inner_zero_right, mul_zero]
  have v : var1 (fun d => σ * ⟪u, ξ d⟫) (1 : ℝ) = Fintype.card D := by
    have c := W.cov u
    rw [eig, real_inner_smul_left, real_inner_self_eq_norm_sq, hu, one_pow, mul_one] at c
    have e : ∀ d, ⟪(1 : ℝ), σ * ⟪u, ξ d⟫⟫ ^ 2 = σ ^ 2 * ⟪u, ξ d⟫ ^ 2 := fun d => by simp [mul_pow]
    rw [var1]
    simp only [e]
    rw [← mul_sum, mul_left_comm, c, σ2]
    have := l0.ne'
    field_simp
  have H := shuffled_errs (m := m) (K := K) hD hN z' (1 : ℝ)
  rw [v] at H
  have hq : (Fintype.card D : ℝ) / Fintype.card K * ((Fintype.card D - Fintype.card K) / (Fintype.card D - 1)) + Fintype.card D / (Fintype.card D - 1) =
      m * (Fintype.card D / (Fintype.card D - 1)) := by
    have h1 : (Fintype.card D : ℝ) - 1 ≠ 0 := by linarith
    rw [hD'] at h1 ⊢
    field_simp
    ring
  have hσs : Stable (γ * σ) (h / σ) := by
    refine (stable_iff (mul_pos hγ σ0) (div_pos h0 σ0)).mpr ?_
    rw [← e2]; exact (lt_div_iff₀ s0).mp h2
  have hp : Wt (pe m K D) := pe_wt hD
  have Sl : Sec (1 : ℝ) (μ.map (along u σ)) := (sec_of_memLp S u).along σ
  have pr : IsProbabilityMeasure (μ.map (along u σ)) :=
    (Measure.isProbabilityMeasure_map_iff (along_meas u σ).aemeasurable).mpr inferInstance
  have k1 := kick_double (γ := γ * σ) (h := h / σ) H hq
  have l := ends_limit (mul_pos hγ σ0) (div_pos h0 σ0) hσs hp (double_mean H) Sl (by omega : 0 < m + m)
    (by simp only [k1]; exact (pairSpread_summable hσs m0).mul_left _)
  simp only [k1] at l
  rw [tsum_mul_left] at l
  -- back to the direction `u`
  have semi := epoch_semi (a := av ξ) (γ := γ) (h := h) (p := pe m K D) (s := fun x => -Λ x) (by fun_prop) (score_gauss sym eig') hu σ0
    fun ω => List.ofFn (double (blk ω))
  have ea : ∀ b : K → D, σ * ⟪u, av ξ b⟫ = av (fun d => σ * ⟪u, ξ d⟫) b := congrFun av_along
  simp only [ea] at semi
  have l' := l.const_mul (σ ^ 2)
  have e3 : σ ^ 2 * (‖(1 : ℝ)‖ ^ 2 * (1 - (h / σ) ^ 2 / 4) + (Fintype.card D : ℝ) / (Fintype.card D - 1) * ∑' k, pairSpread (γ * σ) (h / σ) m k) =
      lam⁻¹ * (1 - lam * h ^ 2 / 4 + symStepExcess (γ / √lam) (h * √lam) m (Fintype.card K)) := by
    rw [σ2, symStepExcess, e1, e2, ← hD', norm_one, div_pow, σ2, div_inv_eq_mul]; ring
  rw [e3] at l'
  refine l'.congr fun k => ?_
  rw [var_along (u := u) σ0, symEpoch, semi.iterate (along_meas u σ) μ k]; rfl

/-- **The stationary regime**: under a stationary law of the chain of symmetric epochs that has second moments, the variance of `u · x` equals the
limit. -/
theorem symmetric_stationary {Λ : E →L[ℝ] E} (sym : ∀ x y, ⟪Λ x, y⟫ = ⟪x, Λ y⟫) (hu : ‖u‖ = 1) (l0 : 0 < lam) (eig : Λ u = lam • u) (hγ : 0 < γ)
    (h0 : 0 < h) (h2 : h < 2 / √lam) (hm : 2 ≤ m) (hD : Fintype.card D = m * Fintype.card K) (W : WellSpecified Λ ξ) (μ : Measure (E × E))
    [IsProbabilityMeasure μ] (S : MemLp id 2 μ) (hμ : symEpoch (fun x => -Λ x) ξ γ h m K ∘ₘ μ = μ) :
    Var[fun z : E × E => ⟪u, z.1⟫; μ] = lam⁻¹ * (1 - lam * h ^ 2 / 4 + symStepExcess (γ / √lam) (h * √lam) m (Fintype.card K)) := by
  refine tendsto_nhds_unique (tendsto_const_nhds (x := Var[fun z : E × E => ⟪u, z.1⟫; μ]) (f := atTop (α := ℕ)) |>.congr fun k => ?_)
    (symmetric_limit sym hu l0 eig hγ h0 h2 hm hD W μ S)
  rw [Function.iterate_fixed hμ k]

end RTS.EpochCost
