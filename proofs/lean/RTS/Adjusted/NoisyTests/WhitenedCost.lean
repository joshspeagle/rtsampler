import RTS.Adjusted.NoisyTests.WhitenedNumbers
import RTS.Adjusted.NoisyTests.PenaltyAnisotropicNoise

/-!
# The cost of an effective sample on whitened targets (paper: `prop:penalty-white`)

`α` is the acceptance probability of the proposed pair `z = (x, x')` and `a` the mean acceptance probability of the pair and its
swap. On a coordinate with variance one, `ESJD_i + E [(x_i' - x_i)² α (1 - a)] ≤ 4` (`coord_le`): the rejections use up a part of
the variance. If the cost `N` of a pair satisfies `N (1 - a) ≥ (k/2) σ₁² |x' - x|² a` on average over the pair and its swap, an
effective sample costs at least `k D σ₁²`, for every mean cost `E N` (`floor`).
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset Real
open scoped RealInnerProductSpace ENNReal NNReal

namespace RTS.WhiteFloor

open TestChain AnyProposal TextCleanPenalty WhiteScalar

/-! ### Averages over pairs -/

section Average

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {F : Ω → Ω} {W α : Ω → ℝ}

/-- An acceptance probability that satisfies detailed balance. -/
structure Acc (P : Measure Ω) (F : Ω → Ω) (W α : Ω → ℝ) : Prop where
  flip : FlipSymmetric P F W
  meas : Measurable α
  nonneg : ∀ ω, 0 ≤ α ω
  le_one : ∀ ω, α ω ≤ 1
  bal : ∀ ω, α (F ω) * exp (-W ω) = α ω

/-- The mean acceptance probability of a pair and its swap, `2α/(1 + e^{-W})`. -/
noncomputable def avg (W α : Ω → ℝ) (ω : Ω) : ℝ := 2 * α ω / (1 + exp (-W ω))

theorem Acc.le_exp (h : Acc P F W α) (ω : Ω) : α ω ≤ exp (-W ω) := by
  rw [← h.bal ω]; exact mul_le_of_le_one_left (exp_pos _).le (h.le_one _)

theorem Acc.avg_flip (h : Acc P F W α) (ω : Ω) : avg W α (F ω) = avg W α ω := by
  have e : exp (W ω) * exp (-W ω) = 1 := by rw [← exp_add]; simp
  have p1 := exp_pos (W ω)
  have p2 := exp_pos (-W ω)
  rw [avg, avg, h.flip.odd, neg_neg, div_eq_div_iff (by positivity) (by positivity), ← h.bal ω]
  linear_combination (-2 * α (F ω)) * e

theorem Acc.avg_nonneg (h : Acc P F W α) (ω : Ω) : 0 ≤ avg W α ω := by
  have := h.nonneg ω; unfold avg; positivity

theorem Acc.avg_le_one (h : Acc P F W α) (ω : Ω) : avg W α ω ≤ 1 := by
  rw [avg, div_le_one (by positivity)]; linarith [h.le_one ω, h.le_exp ω]

theorem Acc.measurable_avg (h : Acc P F W α) : Measurable (avg W α) := by
  have h1 := h.meas
  have h2 := h.flip.measW
  unfold avg; fun_prop

/-- **One coordinate.** Its squared jump, and once more the part that the mean rejection probability cuts off, are at most four
times its second moment. -/
theorem upper (h : Acc P F W α) {y : Ω → ℝ} (my : Measurable y) :
    ∫⁻ ω, ENNReal.ofReal ((y (F ω) - y ω) ^ 2 * α ω * (2 - avg W α ω)) ∂P ≤ ∫⁻ ω, ENNReal.ofReal (4 * y ω ^ 2) ∂P := by
  have m1 := h.meas
  have m2 := h.measurable_avg
  have m3 := my.comp h.flip.measF
  refine Penalty.lintegral_le_of_paired h.flip (f := fun ω => ENNReal.ofReal ((y (F ω) - y ω) ^ 2 * α ω * (2 - avg W α ω)))
    (g := fun ω => ENNReal.ofReal (4 * y ω ^ 2)) (((((m3.sub my).pow_const 2).mul m1).mul (m2.const_sub 2)).ennreal_ofReal)
    (by fun_prop) fun ω => ?_
  have a0 := h.nonneg ω
  have a1 := h.nonneg (F ω)
  have u0 : 0 ≤ 2 - avg W α ω := by linarith [h.avg_le_one ω]
  have e0 := exp_pos (-W ω)
  rw [h.flip.invol, h.avg_flip, Penalty.e, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have p := pair_sq (y := y ω) (y' := y (F ω)) a0 (h.le_one ω) (h.le_exp ω)
  have b := h.bal ω
  calc _ = (y (F ω) - y ω) ^ 2 * (2 - avg W α ω) * (α ω + α (F ω) * exp (-W ω)) := by ring
    _ = 2 * α ω * (y (F ω) - y ω) ^ 2 * (2 - avg W α ω) := by rw [b]; ring
    _ ≤ _ := by rw [avg]; linarith

/-- **The cost of the rejections.** `N` is the cost of a pair and `S` the squared length of the move. -/
theorem lower (h : Acc P F W α) {S : Ω → ℝ} (mS : Measurable S) (S0 : ∀ ω, 0 ≤ S ω) (SF : ∀ ω, S (F ω) = S ω) {N : Ω → ℝ≥0∞}
    (mN : Measurable N) {κ : ℝ} (κ0 : 0 ≤ κ)
    (hN : ∀ ω, N ω ≠ ∞ → N (F ω) ≠ ∞ → κ * S ω * (2 * α ω) * (1 + exp (-W ω)) ≤
      ((N ω).toReal + (N (F ω)).toReal * exp (-W ω)) * (1 + exp (-W ω) - 2 * α ω)) {l : ℝ} (l0 : 0 ≤ l) :
    ∫⁻ ω, ENNReal.ofReal (2 * l * (κ * (S ω * α ω))) ∂P ≤
      ∫⁻ ω, (N ω + ENNReal.ofReal (l ^ 2 * (κ * (S ω * (α ω * (1 - avg W α ω)))))) ∂P := by
  have m1 := h.meas
  have m2 := h.measurable_avg
  refine Penalty.lintegral_le_of_paired h.flip (f := fun ω => ENNReal.ofReal (2 * l * (κ * (S ω * α ω))))
    (g := fun ω => N ω + ENNReal.ofReal (l ^ 2 * (κ * (S ω * (α ω * (1 - avg W α ω)))))) (by fun_prop) (by fun_prop) fun ω => ?_
  have e0 := exp_pos (-W ω)
  have e1 : Penalty.e (W ω) ≠ 0 := by rw [Penalty.e]; exact (ENNReal.ofReal_pos.mpr e0).ne'
  by_cases i1 : N ω = ∞
  · rw [i1]; simp
  by_cases i2 : N (F ω) = ∞
  · rw [i2, top_add, ENNReal.top_mul e1, add_top]; exact le_top
  have a0 := h.nonneg ω
  have a1 := h.nonneg (F ω)
  have s0 := S0 ω
  have u0 : 0 ≤ 1 - avg W α ω := by linarith [h.avg_le_one ω]
  have n0 : 0 ≤ (N ω).toReal := ENNReal.toReal_nonneg
  have n1 : 0 ≤ (N (F ω)).toReal := ENNReal.toReal_nonneg
  have r1 : N ω = ENNReal.ofReal (N ω).toReal := (ENNReal.ofReal_toReal i1).symm
  have r2 : N (F ω) = ENNReal.ofReal (N (F ω)).toReal := (ENNReal.ofReal_toReal i2).symm
  rw [h.avg_flip, SF, r1, r2, Penalty.e]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have b := h.bal ω
  have p : 0 < 1 + exp (-W ω) := by positivity
  have hq := hN ω i1 i2
  have eu : 1 + exp (-W ω) - 2 * α ω = (1 - avg W α ω) * (1 + exp (-W ω)) := by rw [avg]; field_simp
  have hq' : κ * S ω * (2 * α ω) ≤ ((N ω).toReal + (N (F ω)).toReal * exp (-W ω)) * (1 - avg W α ω) := by
    refine le_of_mul_le_mul_right ?_ p
    rw [mul_assoc _ (1 - avg W α ω), ← eu]; exact hq
  have q := quad (l := l) (by positivity) (by positivity) u0 hq'
  calc _ = 2 * l * (κ * S ω) * (α ω + α (F ω) * exp (-W ω)) := by ring
    _ = 2 * l * (κ * S ω * (2 * α ω)) := by rw [b]; ring
    _ ≤ _ := q
    _ = (N ω).toReal + (N (F ω)).toReal * exp (-W ω) +
        l ^ 2 * κ * S ω * (1 - avg W α ω) * (α ω + α (F ω) * exp (-W ω)) := by rw [b]; ring
    _ = _ := by ring

end Average

/-! ### The chain -/

section Chain

variable {D : ℕ}

local notation "Eu" => EuclideanSpace ℝ (Fin D)

variable {q : Kernel (EuclideanSpace ℝ (Fin D)) (EuclideanSpace ℝ (Fin D))} [IsMarkovKernel q]
  {A : EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D) → ℝ≥0∞} {hA : Measurable A}
  {μ : Measure (EuclideanSpace ℝ (Fin D))} [IsProbabilityMeasure μ]
  {T : Set (EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D))} {Λ : EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D) → ℝ}

theorem acc_of (hA : Measurable A) (hΛ : FlipSymmetric ((μ ⊗ₘ q).restrict T) Prod.swap Λ) (A1 : ∀ z, A z ≤ 1)
    (hdb : ∀ z, A z.swap * ENNReal.ofReal (exp (-Λ z)) = A z) :
    Acc ((μ ⊗ₘ q).restrict T) Prod.swap Λ fun z => (A z).toReal where
  flip := hΛ
  meas := hA.ennreal_toReal
  nonneg _ := ENNReal.toReal_nonneg
  le_one z := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (A1 z)
  bal z := by
    have := congrArg ENNReal.toReal (hdb z)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (exp_pos _).le] at this

/-- `E_T [(x_i' - x_i)² g]`. -/
noncomputable def part (μ : Measure Eu) (q : Kernel Eu Eu) (T : Set (Eu × Eu)) (g : Eu × Eu → ℝ) (j : Fin D) : ℝ≥0∞ :=
  ∫⁻ z in T, ENNReal.ofReal ((z.2 j - z.1 j) ^ 2 * g z) ∂(μ ⊗ₘ q)

omit [IsMarkovKernel q] [IsProbabilityMeasure μ] in
/-- The sum over the coordinates with the weights of the noise. -/
theorem sum_part {c : Fin D → ℝ} (c0 : ∀ j, 0 ≤ c j) {g : Eu × Eu → ℝ} (mg : Measurable g) (g0 : ∀ z, 0 ≤ g z) :
    ∑ j, ENNReal.ofReal (c j) * part μ q T g j = ∫⁻ z in T, ENNReal.ofReal (len c z * g z) ∂(μ ⊗ₘ q) := by
  unfold part
  have e : ∀ j, ENNReal.ofReal (c j) * ∫⁻ z in T, ENNReal.ofReal ((z.2 j - z.1 j) ^ 2 * g z) ∂(μ ⊗ₘ q) =
      ∫⁻ z in T, ENNReal.ofReal (c j * ((z.2 j - z.1 j) ^ 2 * g z)) ∂(μ ⊗ₘ q) := fun j => by
    rw [← lintegral_const_mul _ (by fun_prop)]
    exact lintegral_congr fun z => (ENNReal.ofReal_mul (c0 j)).symm
  simp only [e]
  rw [← lintegral_finsetSum _ fun j _ => by fun_prop]
  refine lintegral_congr fun z => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg (c0 j) (mul_nonneg (sq_nonneg _) (g0 z))]
  congr 1
  rw [len, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The expected squared jump of a coordinate comes from the accepted proposals. -/
theorem ejump_eq (hT : MeasurableSet T) (A1 : ∀ z, A z ≤ 1) (A0 : ∀ z, z ∉ T → A z = 0) (j : Fin D) :
    ejump (mh q A hA) μ j = part μ q T (fun z => (A z).toReal) j := by
  have fin : ∀ z, A z ≠ ∞ := fun z => ne_top_of_le_ne_top ENNReal.one_ne_top (A1 z)
  have e : ∀ z : Eu × Eu, ENNReal.ofReal ((z.2 j - z.1 j) ^ 2 * (A z).toReal) = A z * ENNReal.ofReal ((z.2 j - z.1 j) ^ 2) :=
    fun z => by rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_toReal (fin z), mul_comm]
  rw [ejump, part, lintegral_step A1 (g := fun z : Eu × Eu => ENNReal.ofReal ((z.2 j - z.1 j) ^ 2)) (by fun_prop)]
  simp only [e]
  rw [lintegral_off hT fun z hz => by rw [A0 z hz, zero_mul]]
  refine lintegral_congr fun z => ?_
  simp

/-- **One coordinate of variance one.** `ESJD_i + E [(x_i' - x_i)² α (1 - a)] ≤ 4`. -/
theorem coord_le (hT : MeasurableSet T) (hΛ : FlipSymmetric ((μ ⊗ₘ q).restrict T) Prod.swap Λ) (A1 : ∀ z, A z ≤ 1)
    (A0 : ∀ z, z ∉ T → A z = 0) (hdb : ∀ z, A z.swap * ENNReal.ofReal (exp (-Λ z)) = A z) {j : Fin D}
    (hv : Var[fun x : Eu => x j; μ] = 1) :
    ejump (mh q A hA) μ j + part μ q T (fun z => (A z).toReal * (1 - avg Λ (fun z => (A z).toReal) z)) j ≤ 4 := by
  have h := acc_of hA hΛ A1 hdb
  have m1 := h.meas
  have m2 := h.measurable_avg
  have hx : MemLp (fun x : Eu => x j) 2 μ := by
    by_contra h
    rw [variance_of_not_memLp (by fun_prop) h] at hv
    exact zero_ne_one hv
  set m := μ[fun x : Eu => x j] with hm
  have u := upper h (y := fun z : Eu × Eu => z.1 j - m) (by fun_prop)
  rw [ejump_eq hT A1 A0, part, part, ← lintegral_add_left (by fun_prop)]
  calc _ = ∫⁻ z in T, ENNReal.ofReal ((z.swap.1 j - m - (z.1 j - m)) ^ 2 * (A z).toReal *
          (2 - avg Λ (fun z => (A z).toReal) z)) ∂(μ ⊗ₘ q) := by
        refine lintegral_congr fun z => ?_
        have u0 : 0 ≤ 1 - avg Λ (fun z => (A z).toReal) z := by linarith [h.avg_le_one z]
        have a0 := h.nonneg z
        rw [← ENNReal.ofReal_add (mul_nonneg (sq_nonneg _) a0) (mul_nonneg (sq_nonneg _) (mul_nonneg a0 u0)), Prod.fst_swap]
        congr 1; ring
    _ ≤ ∫⁻ z in T, ENNReal.ofReal (4 * (z.1 j - m) ^ 2) ∂(μ ⊗ₘ q) := u
    _ ≤ ∫⁻ z, ENNReal.ofReal (4 * (z.1 j - m) ^ 2) ∂(μ ⊗ₘ q) := lintegral_mono' Measure.restrict_le_self le_rfl
    _ = ∫⁻ x, ENNReal.ofReal (4 * (x j - m) ^ 2) ∂μ := by
        rw [Measure.lintegral_compProd (f := fun z : Eu × Eu => ENNReal.ofReal (4 * (z.1 j - m) ^ 2)) (by fun_prop)]
        simp
    _ = 4 := by
        have i : Integrable (fun x : Eu => (x j - m) ^ 2) μ := (hx.sub (memLp_const m)).integrable_sq
        rw [← ofReal_integral_eq_lintegral_ofReal (i.const_mul 4) (.of_forall fun x => by positivity), integral_const_mul,
          ← variance_eq_integral (by fun_prop), hv]
        norm_num

/-- **The floor.** Every coordinate that carries noise has variance one, and the mean cost `n̄` of a pair in `T` and its swap
satisfies `(k/2) σ₁² |x' - x|² a ≤ n̄ (1 - a)`. Then the coordinate that moves least has a squared jump of at most
`4 E N / (k D σ₁² + E N)`, and an effective sample costs at least `k D σ₁²`. -/
theorem floor (hT : MeasurableSet T) (hΛ : FlipSymmetric ((μ ⊗ₘ q).restrict T) Prod.swap Λ)
    (A1 : ∀ z, A z ≤ 1) (A0 : ∀ z, z ∉ T → A z = 0) (hdb : ∀ z, A z.swap * ENNReal.ofReal (exp (-Λ z)) = A z)
    {c : Fin D → ℝ} (c0 : ∀ j, 0 ≤ c j) (cD : ∑ j, c j = D) (hv : ∀ j, c j ≠ 0 → Var[fun x : Eu => x j; μ] = 1)
    {N : Eu × Eu → ℝ≥0∞} (mN : Measurable N) {k σ2 EN : ℝ} (k0 : 0 < k) (σ0 : 0 < σ2) (E0 : 0 ≤ EN)
    (iN : ∫⁻ z in T, N z ∂(μ ⊗ₘ q) ≤ ENNReal.ofReal EN)
    (hN : ∀ z ∈ T, N z ≠ ∞ → N z.swap ≠ ∞ → k * σ2 * len c z * (A z).toReal * (1 + exp (-Λ z)) ≤
      ((N z).toReal + (N z.swap).toReal * exp (-Λ z)) * (1 + exp (-Λ z) - 2 * (A z).toReal))
    {i : Fin D} (hi : c i ≠ 0) (hmin : ∀ j, c j ≠ 0 → ejump (mh q A hA) μ i ≤ ejump (mh q A hA) μ j) :
    ejump (mh q A hA) μ i ≤ ENNReal.ofReal (4 * EN / (k * (D * σ2) + EN)) ∧
    ∀ {Ω : Type*} {m0 : MeasurableSpace Ω} {Q : Measure Ω} [IsProbabilityMeasure Q] {ℱ : Filtration ℕ m0} {x : ℕ → Ω → Eu}
      (_ : ReversibleChain.Chain Q ℱ (mh q A hA) μ x) {avar : ℝ}
      (_ : Tendsto (fun n : ℕ => Var[fun ω => ∑ k ∈ range n, x k ω i; Q] / n) atTop (𝓝 avar)), k * (D * σ2) ≤ avar * EN := by
  have h := acc_of hA hΛ A1 hdb
  have m1 := h.meas
  have m2 := h.measurable_avg
  have D0 : 0 < (D : ℝ) := by exact_mod_cast i.pos
  set α : Eu × Eu → ℝ := fun z => (A z).toReal with hα
  set r : Eu × Eu → ℝ := fun z => α z * (1 - avg Λ α z) with hr
  have r0 : ∀ z, 0 ≤ r z := fun z => mul_nonneg (h.nonneg z) (by linarith [h.avg_le_one z])
  have rα : ∀ z, r z ≤ α z := fun z => mul_le_of_le_one_right (h.nonneg z) (by linarith [h.avg_nonneg z])
  have mr : Measurable r := by fun_prop
  -- the weighted sums
  obtain ⟨X, hX⟩ : ∃ X, X = ∑ j, ENNReal.ofReal (c j) * ejump (mh q A hA) μ j := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ∑ j, ENNReal.ofReal (c j) * part μ q T r j := ⟨_, rfl⟩
  have hX' : X = ∫⁻ z in T, ENNReal.ofReal (len c z * α z) ∂(μ ⊗ₘ q) := by
    rw [hX, ← sum_part c0 m1 h.nonneg]
    exact Finset.sum_congr rfl fun j _ => by rw [ejump_eq hT A1 A0]
  have hY' : Y = ∫⁻ z in T, ENNReal.ofReal (len c z * r z) ∂(μ ⊗ₘ q) := by rw [hY, sum_part c0 mr r0]
  have XY : X + Y ≤ ENNReal.ofReal (4 * D) := by
    rw [hX, hY, ← Finset.sum_add_distrib, ← cD, Finset.mul_sum,
      ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg (by norm_num) (c0 j)]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hj : c j = 0
    · simp [hj]
    · rw [← mul_add, mul_comm (4 : ℝ), ENNReal.ofReal_mul (c0 j), ENNReal.ofReal_ofNat]
      exact mul_le_mul' le_rfl (coord_le hT hΛ A1 A0 hdb (hv j hj))
  have YX : Y ≤ X := by
    rw [hX', hY']
    exact lintegral_mono fun z => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (rα z) (len_nonneg c0 z))
  have fX : X ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_self_add.trans XY)
  have fY : Y ≠ ∞ := ne_top_of_le_ne_top fX YX
  -- the cost
  have low : ∀ l : ℝ, 0 ≤ l → 2 * l * (k * σ2 / 2 * X.toReal) ≤ EN + l ^ 2 * (k * σ2 / 2 * Y.toReal) := fun l l0 => by
    have κ0 : 0 ≤ k * σ2 / 2 := by positivity
    have p := lower h (S := len c) (by fun_prop) (len_nonneg c0) (len_swap c) mN κ0 (fun z i1 i2 => by
      by_cases hz : z ∈ T
      · have := hN z hz i1 i2
        calc _ = k * σ2 * len c z * α z * (1 + exp (-Λ z)) := by ring
          _ ≤ _ := this
      · have : α z = 0 := by rw [hα]; simp [A0 z hz]
        have n0 : 0 ≤ (N z).toReal := ENNReal.toReal_nonneg
        have n1 : 0 ≤ (N z.swap).toReal := ENNReal.toReal_nonneg
        rw [this]; simp only [mul_zero, zero_mul, sub_zero]; positivity) l0
    have e1 : ∫⁻ z in T, ENNReal.ofReal (2 * l * (k * σ2 / 2 * (len c z * α z))) ∂(μ ⊗ₘ q) =
        ENNReal.ofReal (2 * l * (k * σ2 / 2 * X.toReal)) := by
      rw [← mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal fX, hX',
          ← lintegral_const_mul _ (by fun_prop)]
      exact lintegral_congr fun z => by rw [← mul_assoc, ENNReal.ofReal_mul (by positivity)]
    have e2 : ∫⁻ z in T, ENNReal.ofReal (l ^ 2 * (k * σ2 / 2 * (len c z * (α z * (1 - avg Λ α z))))) ∂(μ ⊗ₘ q) =
        ENNReal.ofReal (l ^ 2 * (k * σ2 / 2 * Y.toReal)) := by
      rw [← mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal fY, hY',
          ← lintegral_const_mul _ (by fun_prop)]
      exact lintegral_congr fun z => by rw [← mul_assoc, ENNReal.ofReal_mul (by positivity)]
    rw [e1, lintegral_add_left mN, e2] at p
    have p' := p.trans (add_le_add_left iN _)
    rw [← ENNReal.ofReal_add E0 (by positivity)] at p'
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp p'
  have xy : X.toReal + Y.toReal ≤ 4 * D := by
    rw [← ENNReal.toReal_add fX fY]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) XY
  have s := solve (by positivity : 0 < k * σ2 / 2) ENNReal.toReal_nonneg ENNReal.toReal_nonneg E0
    (ENNReal.toReal_mono fX YX) xy low
  -- the coordinate that moves least
  have J4 : ejump (mh q A hA) μ i ≤ 4 := le_self_add.trans (coord_le hT hΛ A1 A0 hdb (hv i hi))
  have fJ : ejump (mh q A hA) μ i ≠ ∞ := ne_top_of_le_ne_top (by norm_num) J4
  have sh : D * (ejump (mh q A hA) μ i).toReal ≤ X.toReal := by
    have := ENNReal.toReal_mono fX (hX ▸ share c0 cD hmin)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at this
  obtain ⟨J, hJ⟩ : ∃ J, J = (ejump (mh q A hA) μ i).toReal := ⟨_, rfl⟩
  rw [← hJ] at sh
  have J0 : 0 ≤ J := hJ ▸ ENNReal.toReal_nonneg
  have key : k * (D * σ2) * J ≤ (4 - J) * EN := by
    have h1 : D * (k * (D * σ2) * J) ≤ D * ((4 - J) * EN) := by
      have h2 := mul_le_mul_of_nonneg_left sh (by positivity : 0 ≤ k * σ2 * D)
      have h3 := mul_le_mul_of_nonneg_right sh E0
      nlinarith
    exact le_of_mul_le_mul_left h1 D0
  have den : 0 < k * (D * σ2) + EN := by positivity
  refine ⟨?_, fun {Ω m0 Q _ ℱ x} C {avar} hl => ?_⟩
  · rw [← ENNReal.ofReal_toReal fJ, ← hJ]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [le_div_iff₀ den]; nlinarith
  · have hrev := reversible (hA := hA) hT hΛ A1 A0 hdb
    have := isMarkov_mh (q := q) (hA := hA) A1
    have hvi := hv i hi
    have hx : MemLp (fun x : Eu => x i) 2 μ := by
      by_contra h
      rw [variance_of_not_memLp (by fun_prop) h] at hvi
      exact zero_ne_one hvi
    have eJ : J = jump (mh q A hA) μ i := by
      rw [hJ, ejump, jump, integral_eq_lintegral_of_nonneg_ae (.of_forall fun z => sq_nonneg _) (by fun_prop)]
    obtain ⟨Jp, h1⟩ := ReversibleChain.ess C hrev.invariant hrev hx (by rw [hvi]; exact one_pos)
      (J := jump (mh q A hA) μ i) rfl hl
    rw [hvi, one_mul, mul_one, ← eJ] at h1
    rw [← eJ] at Jp
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h1 E0)
    rw [div_mul_eq_mul_div, le_div_iff₀ Jp]; exact key

end Chain

end RTS.WhiteFloor
