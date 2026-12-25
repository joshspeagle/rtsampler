import RTS.Directional.StepRule.StepRuleAverages

/-!
# The factors of the directional thermostat (paper: `alg:directional`, `eq:factors`, `thm:step-rule`)

`damp` is the damping that the algorithm computes from the scores `g j` of a batch: the eigenpairs of `∑ q_j q_jᵀ` with `q_j = h
(g_j - ḡ) / √(B (B - 1))`, the cut of the eigenvalues at `3/4`, and the factors of `eq:factors`. `algo` is one step of the
algorithm and `algo_eq` says that it is the step of the noise limit. `inst` checks the conditions of the cut theorem with `ω = 1`
and `ρ = 19/12`. `limit` and `cost` are the resulting bounds for the algorithm.
-/

open Real Finset MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace RTS.AlgoTwo

open DampCov NoiseLimit CutRule BatchVar StepRule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### Eigenpairs of a symmetric matrix -/

open Classical in
/-- An orthonormal basis of eigenvectors. -/
noncomputable def eb (C : E →L[ℝ] E) : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E :=
  if h : (C : E →ₗ[ℝ] E).IsSymmetric then h.eigenvectorBasis rfl else stdOrthonormalBasis ℝ E

open Classical in
/-- The eigenvalues. -/
noncomputable def ev (C : E →L[ℝ] E) : Fin (Module.finrank ℝ E) → ℝ :=
  if h : (C : E →ₗ[ℝ] E).IsSymmetric then h.eigenvalues rfl else 0

theorem eig {C : E →L[ℝ] E} (sC : ∀ x y, ⟪C x, y⟫ = ⟪x, C y⟫) (i : Fin (Module.finrank ℝ E)) : C (eb C i) = ev C i • eb C i := by
  have h : (C : E →ₗ[ℝ] E).IsSymmetric := sC
  simp only [eb, ev, dif_pos h]
  exact h.apply_eigenvectorBasis rfl i

theorem ev_form {C : E →L[ℝ] E} (sC : ∀ x y, ⟪C x, y⟫ = ⟪x, C y⟫) (i : Fin (Module.finrank ℝ E)) : ev C i =
    ⟪C (eb C i), eb C i⟫ := by
  rw [eig sC, real_inner_smul_left, real_inner_self_eq_norm_sq, (eb C).orthonormal.1 i]; ring

theorem ev_nonneg {C : E →L[ℝ] E} (sC : ∀ x y, ⟪C x, y⟫ = ⟪x, C y⟫) (C0 : ∀ x, 0 ≤ ⟪C x, x⟫) (i : Fin (Module.finrank ℝ E)) : 0 ≤
    ev C i := by
  rw [ev_form sC]; exact C0 _

/-- The matrix is the sum of its eigenpairs. -/
theorem spec {C : E →L[ℝ] E} (sC : ∀ x y, ⟪C x, y⟫ = ⟪x, C y⟫) (x : E) : diag (eb C) (ev C) x = C x := by
  rw [diag_apply]
  conv_rhs => rw [← (eb C).sum_repr x, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul, eig sC, smul_smul, (eb C).repr_apply_apply, mul_comm]

theorem diag_one {ι : Type*} [Fintype ι] (u : OrthonormalBasis ι ℝ E) (x : E) : diag u (fun _ => 1) x = x := by
  rw [diag_apply]; simp only [one_mul]
  conv_rhs => rw [← u.sum_repr x]
  exact sum_congr rfl fun i _ => by rw [u.repr_apply_apply]

theorem one_sub {ι : Type*} [Fintype ι] (u : OrthonormalBasis ι ℝ E) (f : ι → ℝ) (e : E) :
    diag u f e = e - (1 / 2 : ℝ) • diag u (fun i => 2 * (1 - f i)) e := by
  conv_rhs => enter [1]; rw [← diag_one u e]
  rw [diag_apply, diag_apply, diag_apply, smul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_smul, ← sub_smul]; congr 1; ring

/-! ### What the algorithm computes from a batch -/

variable {J : Type*} [Fintype J]

/-- The mean of the scores. -/
noncomputable def avg (g : J → E) : E := (Fintype.card J : ℝ)⁻¹ • ∑ j, g j

/-- The vectors `q_j`. -/
noncomputable def qv (h : ℝ) (g : J → E) (j : J) : E := (h / √(Fintype.card J * (Fintype.card J - 1))) • (g j - avg g)

/-- The estimate `∑ q_j q_jᵀ` of the covariance of the kick noise. -/
noncomputable def est (h : ℝ) (g : J → E) : E →L[ℝ] E := ∑ j, (innerSL ℝ (qv h g j)).smulRight (qv h g j)

/-- The factors of `eq:factors` from eigenvalues `z`, cut at `3/4`, with `M = B - 1`. -/
noncomputable def fac {ι : Type*} [Fintype ι] (M : ℝ) (z : ι → ℝ) (i : ι) : ℝ :=
  √(1 - min (z i) (3 / 4) + (min (z i) (3 / 4) ^ 2 - min (z i) (3 / 4) * ((∑ k, min (z k) (3 / 4)) / M)) /
      (4 * (1 + 1 / M - 2 / M ^ 2)))

/-- The damping: the component along the `i`-th eigenvector is multiplied by the `i`-th factor. -/
noncomputable def damp (h : ℝ) (g : J → E) : E →L[ℝ] E := diag (eb (est h g)) (fac (Fintype.card J - 1) (ev (est h g)))

/-- **One step of the algorithm** from `(x, v)`: `G y j` is the `j`-th score of the batch at `y`, and `ζ` is the refresh noise. -/
noncomputable def algo (h γ : ℝ) (G : E → J → E) (x v ζ : E) : E × E :=
  let y := x + (h / 2) • v
  let v₁ := damp h (G y) v + h • avg (G y)
  (y + (h / 2) • v₁, exp (-γ * h) • v₁ + √(1 - exp (-2 * γ * h)) • ζ)

omit [FiniteDimensional ℝ E] in
theorem est_apply (h : ℝ) (g : J → E) (e : E) : est h g e = ∑ j, ⟪qv h g j, e⟫ • qv h g j := by simp [est, sum_apply]

omit [FiniteDimensional ℝ E] in
theorem est_sym (h : ℝ) (g : J → E) (x y : E) : ⟪est h g x, y⟫ = ⟪x, est h g y⟫ := by
  rw [est_apply, est_apply, sum_inner, inner_sum]
  exact sum_congr rfl fun j _ => by rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm x]; ring

omit [FiniteDimensional ℝ E] in
theorem est_nonneg (h : ℝ) (g : J → E) (x : E) : 0 ≤ ⟪est h g x, x⟫ := by
  rw [est_apply, sum_inner]
  exact sum_nonneg fun j _ => by rw [real_inner_smul_left]; exact mul_self_nonneg _

omit [FiniteDimensional ℝ E] in
theorem qv_sum [Nonempty J] (h : ℝ) (g : J → E) : ∑ j, qv h g j = 0 := by
  have n0 : (Fintype.card J : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [qv]
  rw [← smul_sum, sum_sub_distrib, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ, avg, smul_smul, mul_inv_cancel₀ n0,
      one_smul, sub_self,
    smul_zero]

/-- **The estimate has at most `B - 1` nonzero eigenvalues.** -/
theorem rank_le [Nonempty J] [DecidableEq J] (h : ℝ) (g : J → E) :
    #{i | ev (est h g) i ≠ 0} ≤ Fintype.card J - 1 := by
  classical
  obtain ⟨j₀⟩ := ‹Nonempty J›
  let b := eb (est h g)
  have li : LinearIndependent ℝ fun i : {i // ev (est h g) i ≠ 0} => b i :=
      (b.orthonormal.comp _ Subtype.val_injective).linearIndependent
  have c1 := finrank_span_eq_card li
  have m1 : Submodule.span ℝ (Set.range fun i : {i // ev (est h g) i ≠ 0} => b i) ≤
      Submodule.span ℝ (((univ.erase j₀).image (qv h g) : Finset E) : Set E) := by
    have q0 : ∀ j, qv h g j ∈ Submodule.span ℝ (((univ.erase j₀).image (qv h g) : Finset E) : Set E) := fun j => by
      by_cases hj : j = j₀
      · have : qv h g j = -∑ i ∈ univ.erase j₀, qv h g i := by
          rw [eq_neg_iff_add_eq_zero, hj, add_sum_erase _ _ (mem_univ _)]
          have := Nonempty.intro j₀
          exact qv_sum h g
        rw [this]
        refine Submodule.neg_mem _ (Submodule.sum_mem _ fun i hi => Submodule.subset_span ?_)
        exact mem_coe.mpr (mem_image_of_mem _ hi)
      · exact Submodule.subset_span (mem_coe.mpr (mem_image_of_mem _ (mem_erase.mpr ⟨hj, mem_univ _⟩)))
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    have e1 : b i = (ev (est h g) i)⁻¹ • est h g (b i) := by
      rw [eig (est_sym h g), smul_smul, inv_mul_cancel₀ i.2, one_smul]
    change b i ∈ _
    rw [e1, est_apply]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (q0 j))
  have c2 := Submodule.finrank_mono m1
  rw [c1] at c2
  have c3 := finrank_span_finset_le_card (R := ℝ) ((univ.erase j₀).image (qv h g))
  have c4 := card_image_le (s := univ.erase j₀) (f := qv h g)
  rw [card_erase_of_mem (mem_univ _), card_univ] at c4
  have c5 : #{i | ev (est h g) i ≠ 0} = Fintype.card {i // ev (est h g) i ≠ 0} := (Fintype.card_subtype _).symm
  rw [c5]; exact c2.trans (c3.trans c4)

/-- The cut eigenvalues add up to at most `(B - 1) κ`. -/
theorem cut_sum [Nonempty J] [DecidableEq J] (h : ℝ) (g : J → E) {κ : ℝ} (κ0 : 0 ≤ κ) :
    ∑ i, min (ev (est h g) i) κ ≤ (Fintype.card J - 1) * κ := by
  classical
  have r := rank_le h g
  have c1 : 1 ≤ Fintype.card J := Fintype.card_pos
  have r' : (#{i | ev (est h g) i ≠ 0} : ℝ) ≤ Fintype.card J - 1 := by
    have : ((Fintype.card J - 1 : ℕ) : ℝ) = Fintype.card J - 1 := by push_cast [c1]; ring
    rw [← this]; exact_mod_cast r
  calc _ = ∑ i with ev (est h g) i ≠ 0, min (ev (est h g) i) κ := by
        rw [sum_filter]
        refine sum_congr rfl fun i _ => ?_
        split_ifs with k
        · rfl
        · rw [not_not.mp k, min_eq_left κ0]
    _ ≤ ∑ i with ev (est h g) i ≠ 0, κ := sum_le_sum fun i _ => min_le_right _ _
    _ = #{i | ev (est h g) i ≠ 0} * κ := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right r' κ0

/-! ### The algorithm is the step of the noise limit -/

variable {ι : Type*} [Fintype ι] [DecidableEq J] {w : ι → ℝ} {ξ : ι → E} {H : E →L[ℝ] E} {m : E} {h γ : ℝ}

omit [FiniteDimensional ℝ E] [DecidableEq J] [Fintype ι] in
theorem avg_batch [Nonempty J] (a : E) (β : J → ι) : avg (fun j => a + ξ (β j)) = a + av ξ β := by
  have n0 : (Fintype.card J : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [avg, av, sum_add_distrib, sum_const, card_univ, smul_add, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀
      n0, one_smul]

omit [FiniteDimensional ℝ E] in
/-- The estimate does not depend on the score at the current state. -/
theorem est_batch (hN : 2 ≤ Fintype.card J) (a : E) (β : J → ι) : est h (fun j => a + ξ (β j)) = Zh ξ h β := by
  have N2 : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hN
  have ne : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  have p0 : 0 < (Fintype.card J : ℝ) * (Fintype.card J - 1) := mul_pos (by linarith) (by linarith)
  ext e
  rw [est_apply, Zh_apply, smul_sum]
  refine sum_congr rfl fun j _ => ?_
  have q : qv h (fun j => a + ξ (β j)) j = (h / √(Fintype.card J * (Fintype.card J - 1))) • (ξ (β j) - av ξ β) := by
    rw [qv, avg_batch]; congr 1; abel
  rw [q, real_inner_smul_left, smul_smul, smul_smul]
  congr 1
  calc _ = (h ^ 2 / √(Fintype.card J * (Fintype.card J - 1)) ^ 2) * ⟪ξ (β j) - av ξ β, e⟫ := by ring
    _ = _ := by rw [sq_sqrt p0.le]

/-- The numbers `x_i = 2 (1 - f_i)` that the factors use in place of the eigenvalues. -/
noncomputable def xs (h : ℝ) (ξ : ι → E) (β : J → ι) (i : Fin (Module.finrank ℝ E)) : ℝ :=
    2 * (1 - fac (Fintype.card J - 1) (ev (Zh ξ h β)) i)

theorem damp_batch (hN : 2 ≤ Fintype.card J) (a : E) (β : J → ι) :
    damp h (fun j => a + ξ (β j)) = ContinuousLinearMap.id ℝ E - (1 / 2 : ℝ) • diag (eb (Zh ξ h β)) (xs h ξ β) := by
  ext e
  rw [damp, est_batch hN]
  exact one_sub _ _ e

/-- **One step of the algorithm on a Gaussian target is a step of the chain in `thm:noise-limit`**, with the damping `damp`, the
mean error of the batch as noise, and the refresh with `c = exp (-γ h)`. -/
theorem algo_eq (hN : 2 ≤ Fintype.card J) (β : J → ι) (x v ζ : E) :
    algo h γ (fun y j => -H (y - m) + ξ (β j)) x v ζ =
      stp H m h (exp (-γ * h)) √(1 - exp (-2 * γ * h)) (damp h fun j => ξ (β j)) (av ξ β) ((x, v), ζ) := by
  have ne : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  have d := damp_batch (h := h) (ξ := ξ) hN 0 β
  simp only [zero_add] at d
  simp only [algo, stp, damp_batch hN, avg_batch, d]

variable (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∑ x, w x • ξ x = 0)

include w0 w1 hξ in
/-- **The algorithm satisfies the conditions of the cut theorem**, with the cut `3/4`, `ω = 1` and `ρ = 19/12`, for every set of
scores. -/
theorem inst (hN : 3 ≤ Fintype.card J) : Cut (pr w) (av ξ) h (fun β : J → ι => eb (Zh ξ h β)) (fun β => ev (Zh ξ h β))
    (fun β => xs h ξ β)
    ((h ^ 2 / Fintype.card J : ℝ) • Cv w ξ) (3 / 4) 1 (19 / 12) := by
  have N3 : (3 : ℝ) ≤ Fintype.card J := by exact_mod_cast hN
  have ne : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = Fintype.card J - 1 := ⟨_, rfl⟩
  have M2 : 2 ≤ M := by linarith
  have Z0 : ∀ (β : J → ι) x, 0 ≤ ⟪Zh ξ h β x, x⟫ := fun β x => by
    rw [← est_batch (by omega) 0 β]; exact est_nonneg _ _ _
  have e0 : ∀ (β : J → ι) i, 0 ≤ ev (Zh ξ h β) i := fun β i => ev_nonneg (Zh_sym h β) (Z0 β) i
  have mn : ∀ (β : J → ι) i, 0 ≤ min (ev (Zh ξ h β) i) (3 / 4) := fun β i => le_min (e0 β i) (by norm_num)
  have τ0 : ∀ β : J → ι, 0 ≤ (∑ k, min (ev (Zh ξ h β) k) (3 / 4)) / M := fun β => div_nonneg (sum_nonneg fun i _ => mn β i)
      (by linarith)
  have τ1 : ∀ β : J → ι, (∑ k, min (ev (Zh ξ h β) k) (3 / 4)) / M ≤ 3 / 4 := fun β => by
    have := cut_sum h (fun j => 0 + ξ (β j)) (κ := 3 / 4) (by norm_num)
    rw [est_batch (by omega), ← hM] at this
    rw [div_le_iff₀ (by linarith)]; linarith
  have g1 : 1 ≤ 1 + 1 / M - 2 / M ^ 2 := by
    have : 1 / M - 2 / M ^ 2 = (M - 2) / M ^ 2 := by field_simp
    have k : 0 ≤ (M - 2) / M ^ 2 := div_nonneg (by linarith) (by positivity)
    linarith
  have F := fun (β : J → ι) i => factor (mn β i) (min_le_right _ _) (τ0 β) (τ1 β) g1
    ((mul_nonpos_of_nonneg_of_nonpos (mn β i) (by linarith)).trans (τ0 β))
  have xe : ∀ (β : J → ι) i, xs h ξ β i = 2 * (1 - √(1 - min (ev (Zh ξ h β) i) (3 / 4) + (min (ev (Zh ξ h β) i) (3 / 4) ^ 2 -
      min (ev (Zh ξ h β) i) (3 / 4) * ((∑ k, min (ev (Zh ξ h β) k) (3 / 4)) / M)) / (4 * (1 + 1 / M - 2 / M ^ 2)))) :=
          fun β i => by
    rw [xs, fac, hM]
  exact
    { p0 := pr_nonneg w0
      p1 := pr_sum w1
      hn := av_mean w1 hξ
      mean := fun e => by simp only [spec (Zh_sym h _)]; exact mean w1 hξ (by omega) h e
      cov := cov w1 hξ (by omega) h
      z0 := e0
      κ0 := by norm_num
      ω0 := one_pos
      ρ1 := by norm_num
      low := fun β i => by rw [xe]; exact (F β i).2.1
      up := fun β i => by rw [xe]; exact (F β i).2.2.1
      up' := fun β i => by
        rw [xe]
        exact (F β i).2.2.2.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)) }

/-! ### The bounds for the algorithm -/

theorem refresh (hγ : 0 < γ) (h0 : 0 < h) : exp (-γ * h) ^ 2 + √(1 - exp (-2 * γ * h)) ^ 2 = 1 ∧ 0 < √(1 - exp (-2 * γ * h)) := by
  have p : 0 < 1 - exp (-2 * γ * h) := by
    rw [sub_pos, exp_lt_one_iff]; nlinarith [mul_pos hγ h0]
  refine ⟨?_, sqrt_pos.mpr p⟩
  rw [sq_sqrt p.le, ← exp_nat_mul]; push_cast; rw [show 2 * (-γ * h) = -2 * γ * h by ring]; ring

variable [MeasurableSpace E] [BorelSpace E] {t g : ℝ}

/-- The law of `(x, v)` after `k` steps of the algorithm from the start `X`, with batches of independent draws. -/
noncomputable def chain (J : Type*) [Fintype J] [DecidableEq J] (w : ι → ℝ) (ξ : ι → E) (H : E →L[ℝ] E) (m : E) (h γ : ℝ)
    (X : Measure (E × E)) (k : ℕ) : Measure (E × E) :=
  law (pr w) (fun β : J → ι => damp h fun j => ξ (β j)) H (av ξ) m h (exp (-γ * h)) √(1 - exp (-2 * γ * h)) X k

/-- The mean of `2 (1 - K_b)`, the noise that the damping compensates on average. -/
noncomputable def comp (J : Type*) [Fintype J] [DecidableEq J] (w : ι → ℝ) (ξ : ι → E) (h : ℝ) : E →L[ℝ] E :=
  mX (pr w) (fun β : J → ι => eb (Zh ξ h β)) fun β => xs h ξ β

omit [MeasurableSpace E] [BorelSpace E] in
theorem damp_fun (hN : 2 ≤ Fintype.card J) : (fun β : J → ι => damp h fun j => ξ (β j)) =
    fun β => ContinuousLinearMap.id ℝ E - (1 / 2 : ℝ) • diag (eb (Zh ξ h β)) (xs h ξ β) := funext fun β => by
  have d := damp_batch (h := h) (ξ := ξ) hN 0 β
  simpa only [zero_add] using d

include w0 w1 hξ in
/-- **`thm:step-rule`(ii) for the algorithm**, for every set of scores. The second moments converge from every start, and every
stationary variance is between `(12/19) (1 - (1 + g)/4)` and `t (1 - 1/(3 - g))⁻¹` times its value under the target. -/
theorem limit (hN : 3 ≤ Fintype.card J) (t1 : 1 ≤ t)
    (lo : ∀ e, ∑ β : J → ι, pr w β * (h * ⟪e, av ξ β⟫) ^ 2 ≤ t * ⟪comp J w ξ h e, e⟫)
    (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (h0 : 0 < h) (hγ : 0 < γ) (hH : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤
        g * ‖x‖ ^ 2)
    (g0 : 0 ≤ g) (g2 : g < 2) :
    ∃ I : E →L[ℝ] E, (∀ x, H (I x) = x) ∧ ∃ Γ : E × E → ℝ,
      (∀ y, 12 / 19 * (1 - (1 + g) / 4) * ⟪y, I y⟫ ≤ Γ (y, 0) ∧ Γ (y, 0) ≤ t * (1 - 1 / (3 - g))⁻¹ * ⟪y, I y⟫) ∧
      ∀ X : Measure (E × E), Fin2 m X → ∃ C ρ, 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ k y,
        |∫ x, ⟪y, x.1 - m⟫ ^ 2 ∂chain J w ξ H m h γ X k - Γ (y, 0)| ≤ C * ρ ^ k * ⟪y, I y⟫ := by
  obtain ⟨r1, r2⟩ := refresh hγ h0
  obtain ⟨I, h1, Γ, h2, h3⟩ := StepRule.cut_limit (m := m) (inst (h := h) w0 w1 hξ hN) t1 lo sH posH h0 hH g0 r1 r2 (by linarith)
  refine ⟨I, h1, Γ, fun y => ?_, ?_⟩
  · have := h2 y
    rw [show (4 : ℝ) - (1 + g) = 3 - g by ring] at this
    rw [show 12 / 19 * (1 - (1 + g) / 4) = (1 - (1 + g) / 4) / (19 / 12) by ring]
    exact this
  · unfold chain; rw [damp_fun (by omega)]; exact h3

include w0 w1 hξ in
/-- The bounds at the curvature limit `h² λ_max ≤ 0.16` of the algorithm. -/
theorem limit_num (hN : 3 ≤ Fintype.card J) (t1 : 1 ≤ t)
    (lo : ∀ e, ∑ β : J → ι, pr w β * (h * ⟪e, av ξ β⟫) ^ 2 ≤ t * ⟪comp J w ξ h e, e⟫)
    (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (h0 : 0 < h) (hγ : 0 < γ)
    (hH : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ 0.16 * ‖x‖ ^ 2) :
    ∃ I : E →L[ℝ] E, (∀ x, H (I x) = x) ∧ ∃ Γ : E × E → ℝ, (∀ y, 0.448 * ⟪y, I y⟫ ≤ Γ (y, 0) ∧ Γ (y, 0) ≤ 1.544 * t * ⟪y, I y⟫) ∧
      ∀ X : Measure (E × E), Fin2 m X → ∃ C ρ, 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ k y,
        |∫ x, ⟪y, x.1 - m⟫ ^ 2 ∂chain J w ξ H m h γ X k - Γ (y, 0)| ≤ C * ρ ^ k * ⟪y, I y⟫ := by
  obtain ⟨I, h1, Γ, h2, h3⟩ := limit (m := m) w0 w1 hξ hN t1 lo sH posH h0 hγ hH (by norm_num) (by norm_num)
  refine ⟨I, h1, Γ, fun y => ?_, h3⟩
  have I0 : 0 ≤ ⟪y, I y⟫ := by
    by_cases k : I y = 0
    · rw [k, inner_zero_right]
    · have := posH _ k; rw [h1] at this; exact this.le
  obtain ⟨a, b⟩ := h2 y
  refine ⟨le_trans (mul_le_mul_of_nonneg_right (by norm_num) I0) a, b.trans (mul_le_mul_of_nonneg_right ?_ I0)⟩
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by linarith)

include w0 w1 hξ in
/-- **Cost of a linear average for the algorithm without refresh**, `γ = 0`: at most `(19/12) t (1 - 1/(3 - g))⁻¹` times the noise
bound. -/
theorem cost (hN : 3 ≤ Fintype.card J) (t1 : 1 ≤ t)
    (lo : ∀ e, ∑ β : J → ι, pr w β * (h * ⟪e, av ξ β⟫) ^ 2 ≤ t * ⟪comp J w ξ h e, e⟫)
    (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (h0 : 0 < h) (hH : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ g * ‖x‖ ^ 2)
    (g0 : 0 ≤ g) (g2 : g < 2) :
    ∃ I : E →L[ℝ] E, (∀ x, H (I x) = x) ∧ ∀ X : Measure (E × E), Fin2 m X → (∀ y, ∫ x, lin m y x ∂X = 0) →
      (∀ y, ∫ x, lin m y x ^ 2 ∂X ≤ ⟪y.1, I y.1⟫ + ‖y.2‖ ^ 2) → ∀ y, ∃ C, ∀ k : ℕ,
        k * ∑ β : J → ι, pr w β * ⟪I y, av ξ β⟫ ^ 2 - C * (√k + 1) ≤
          ∫ x, ⟪y, x.2⟫ ^ 2 ∂NoiseCost.law (pr w) (fun β : J → ι => damp h fun j => ξ (β j)) H (av ξ) m h
              (X.prod (Measure.dirac 0)) k ∧
        ∫ x, ⟪y, x.2⟫ ^ 2 ∂NoiseCost.law (pr w) (fun β : J → ι => damp h fun j => ξ (β j)) H (av ξ) m h
            (X.prod (Measure.dirac 0)) k ≤
          t * (1 - 1 / (3 - g))⁻¹ * (19 / 12) * (k * ∑ β : J → ι, pr w β * ⟪I y, av ξ β⟫ ^ 2) + C * (√k + 1) := by
  have := StepRule.cut_cost (m := m) (inst (h := h) w0 w1 hξ hN) t1 lo sH posH h0 hH g0 (by linarith)
  rw [show (4 : ℝ) - (1 + g) = 3 - g by ring] at this
  rw [damp_fun (by omega)]; exact this

include w0 w1 hξ in
/-- **The step rule bounds the noise that the cut removes** (`thm:step-rule`(iii) for the algorithm). If the largest eigenvalue of
the batch estimate averages at most `z` and `κ` bounds the fourth moments, `t = (1 - (z + ζ)/3)⁻¹` is allowed. -/
theorem share (hN : 3 ≤ Fintype.card J) {κ z : ℝ} (κ0 : 0 ≤ κ) (z0 : 0 < z) (l : (J → ι) → ℝ) (l0 : ∀ β, 0 ≤ l β)
    (hl : ∀ β x, ⟪Zh ξ h β x, x⟫ ≤ l β * ‖x‖ ^ 2) (hz : ∑ β : J → ι, pr w β * l β ≤ z)
    (hκ : ∀ e, ∑ x, w x * (‖ξ x‖ ^ 2 * ⟪ξ x, e⟫ ^ 2) ≤ κ * tr w ξ * ⟪Cv w ξ e, e⟫) (hs : z + zeta J κ z < 3) :
    1 ≤ (1 - (z + zeta J κ z) / 3)⁻¹ ∧
    ∀ e, ∑ β : J → ι, pr w β * (h * ⟪e, av ξ β⟫) ^ 2 ≤ (1 - (z + zeta J κ z) / 3)⁻¹ * ⟪comp J w ξ h e, e⟫ := by
  have S := inst (h := h) w0 w1 hξ hN
  obtain ⟨r1, r2⟩ := rule (J := J) w0 w1 hξ (by omega) κ0 z0 l l0 hl hz hκ
  have ζ0 := zeta_nonneg (J := J) (by omega) κ0 z0
  have sq : ∀ e, ∑ β : J → ι, pr w β * ‖Zh ξ h β e‖ ^ 2 ≤ (z + zeta J κ z) * ⟪((h ^ 2 / Fintype.card J : ℝ) • Cv w ξ) e, e⟫ :=
    mean_sq (K := fun β : J → ι => Zh ξ h β) (pr_nonneg w0) (pr_sum w1) (mean w1 hξ (by omega) h) (Zh_sym h)
      (fun e => by rw [S.cov]; exact sum_nonneg fun b _ => mul_nonneg (S.p0 b) (sq_nonneg _)) z0 r1 r2
  have sq' : ∀ e, ∑ β : J → ι, pr w β * ‖diag (eb (Zh ξ h β)) (ev (Zh ξ h β)) e‖ ^ 2 ≤
      (z + zeta J κ z) * ⟪((h ^ 2 / Fintype.card J : ℝ) • Cv w ξ) e, e⟫ := fun e => by
    simp only [spec (Zh_sym h _)]; exact sq e
  refine ⟨(one_le_inv₀ (by linarith)).mpr (by linarith), fun e => ?_⟩
  have := S.share_sq sq' (by linarith) e
  rw [show (4 : ℝ) * (3 / 4) = 3 by norm_num] at this
  exact this

end RTS.AlgoTwo
