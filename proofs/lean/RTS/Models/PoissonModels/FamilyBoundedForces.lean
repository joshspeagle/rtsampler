import RTS.Models.PoissonModels.FamilySemigroupDerivatives
import RTS.Accuracy.GrowingNoise.LinearGrowthForces

/-!
# Forces with bounded derivatives are members of a family (paper: `lem:poisson`)

The hypotheses of `MdlDrv.merge` and `MdlDrv.keep` can hold.

* `of_lyap`: one force with bounded derivatives and a function `Lyap` that controls `‖z‖²` form a member of a family.
* `member_space`: this covers the scores of `thm:minibatch` on the whole space.
* `member_gauss`: the standard normal distribution.
* `merge_gauss`, `keep_gauss`: the two theorems for this example, with the growth `exp (ε ‖z‖²)` for every `ε > 0`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal ContDiff

namespace RTS.MdlDrvMem

open KineticChain ChainBounds Schedules DerivNorm MdlDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {s : E → E} {S : ℕ → ℝ} {γ : ℝ} {V : E × E → ℝ}

/-- One force with bounded derivatives and a Lyapunov function that grows like `‖z‖²` is a member of a family. -/
theorem of_lyap (hs : Force s S) {κ K θ₀ Cv b : ℝ} {n₀ : ℕ} (L : Lyap s γ V κ K θ₀ Cv n₀) (b0 : 0 ≤ b)
    (hb : ∀ z, ‖z‖ ^ 2 ≤ b * (1 + V z)) : ∃ c : Con, c.Ok ∧ Mem c γ s V := by
  have κ0 := L.κ0
  have Cv0 := L.Cv0
  obtain ⟨X, hXd⟩ : ∃ X : ℝ → ℝ, X = fun θ => 1 + b + b / θ := ⟨_, rfl⟩
  have hX : ∀ θ : ℝ, 0 < θ → ∀ z : E × E, ‖z‖ ≤ X θ * exp (θ * V z) := by
    intro θ hθ z
    have v0 := L.nonneg z
    have e1 : 1 ≤ exp (θ * V z) := one_le_exp (by positivity)
    have e2 : V z ≤ exp (θ * V z) / θ := by
      rw [le_div_iff₀ hθ]; linarith [add_one_le_exp (θ * V z)]
    have n1 : ‖z‖ ≤ 1 + ‖z‖ ^ 2 := by nlinarith [sq_nonneg (‖z‖ - 1)]
    calc ‖z‖ ≤ 1 + b * (1 + V z) := by linarith [hb z]
      _ ≤ exp (θ * V z) + b * (exp (θ * V z) + exp (θ * V z) / θ) := by gcongr
      _ = _ := by rw [hXd]; ring
  have sl : ∀ (i : ℕ) (θ : ℝ), 0 < θ → ∀ z : E × E,
      ‖iteratedFDeriv ℝ i s z.1‖ ≤ (|S i| + ‖s 0‖ + |S 1| * X θ) * exp (θ * V z) := by
    intro i θ hθ z
    have e1 : 1 ≤ exp (θ * V z) := one_le_exp (mul_nonneg hθ.le (L.nonneg z))
    have x0 : 0 ≤ X θ := by rw [hXd]; positivity
    have hz := hX θ hθ z
    have p1 : 0 ≤ |S i| * exp (θ * V z) := by positivity
    have p2 : 0 ≤ ‖s 0‖ * exp (θ * V z) := by positivity
    have p3 : 0 ≤ |S 1| * X θ * exp (θ * V z) := by positivity
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [norm_iteratedFDeriv_zero]
      have l := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := s) (C := S 1)
        (fun y _ => hs.smooth.differentiable (by simp) y) (fun y _ => by
          rw [← norm_iteratedFDeriv_one]; exact hs.bound 1 le_rfl y) (Set.mem_univ 0) (Set.mem_univ z.1)
      rw [sub_zero] at l
      have a1 : S 1 * ‖z.1‖ ≤ |S 1| * (X θ * exp (θ * V z)) :=
        mul_le_mul (le_abs_self _) ((norm_fst_le z).trans hz) (norm_nonneg _) (abs_nonneg _)
      have a2 := norm_sub_norm_le (s z.1) (s 0)
      have a3 : ‖s 0‖ ≤ ‖s 0‖ * exp (θ * V z) := le_mul_of_one_le_right (norm_nonneg _) e1
      linarith
    · have a1 : |S i| ≤ |S i| * exp (θ * V z) := le_mul_of_one_le_right (abs_nonneg _) e1
      linarith [(hs.bound i hi z.1).trans (le_abs_self _)]
  refine ⟨⟨θ₀, fun _ => κ, fun _ => κ * exp (θ₀ * (K / κ)), fun i θ => |S i| + ‖s 0‖ + |S 1| * X θ, X,
    fun R => 2 * V 0 + Cv * (1 + R ^ 2), fun R => 1 + b * (1 + R)⟩,
    ⟨L.θ0, fun θ _ _ => ⟨κ0, L.κ1⟩, fun θ _ _ => mul_nonneg κ0.le (exp_pos _).le⟩,
    L.cont, L.nonneg, sl, hX, fun R z hz => ?_, fun R z hz => ?_, fun θ h0 h1 => ⟨max n₀ 1, fun n hn z => ?_⟩, ⟨S, hs⟩,
    ⟨Cv, L.slow⟩⟩
  · have := L.slow 0 z
    rw [zero_add] at this
    refine this.trans ?_
    have := norm_nonneg z
    show 2 * V 0 + Cv * (1 + ‖z‖ ^ 2) ≤ 2 * V 0 + Cv * (1 + R ^ 2)
    gcongr
  · have n1 : ‖z‖ ≤ 1 + ‖z‖ ^ 2 := by nlinarith [sq_nonneg (‖z‖ - 1)]
    have : b * (1 + V z) ≤ b * (1 + R) := by gcongr
    show ‖z‖ ≤ 1 + b * (1 + R)
    linarith [hb z]
  · have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
    have n0 : (0 : ℝ) < n := by linarith
    have t0 : 0 ≤ κ / n := by positivity
    have t1 : κ / n ≤ 1 := by rw [div_le_one n0]; linarith [L.κ1]
    refine (L.drift n ((le_max_left _ _).trans hn) θ h0.le h1 z).trans (ENNReal.ofReal_le_ofReal ?_)
    have cx := convexOn_exp.2 (Set.mem_univ (θ * V z)) (Set.mem_univ (θ * (K / κ))) (sub_nonneg.mpr t1) t0
      (sub_add_cancel 1 (κ / n))
    simp only [smul_eq_mul] at cx
    have e : θ * ((1 - κ / n) * V z + K / n) = (1 - κ / n) * (θ * V z) + κ / n * (θ * (K / κ)) := by
      field_simp
    have a1 : exp (θ * (K / κ)) ≤ exp (θ₀ * (K / κ)) :=
      exp_le_exp.mpr (mul_le_mul_of_nonneg_right h1 (div_nonneg L.K0 κ0.le))
    show exp (θ * ((1 - κ / n) * V z + K / n)) ≤ (1 - κ / n) * exp (θ * V z) + κ * exp (θ₀ * (K / κ)) / n
    rw [e]
    calc _ ≤ (1 - κ / n) * exp (θ * V z) + κ / n * exp (θ * (K / κ)) := cx
      _ ≤ (1 - κ / n) * exp (θ * V z) + κ / n * exp (θ₀ * (K / κ)) := by gcongr
      _ = _ := by ring

/-- **The scores of the mini-batch theorem on the whole space are members**: bounded derivatives, inward drift far out. The energy grows
at most like `‖z‖²`. -/
theorem member_space (hγ : 0 < γ) {U : E → ℝ} (hU : ContDiff ℝ ∞ U) (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫)
    (hs : Force s S) {α ζ : ℝ} (α0 : 0 < α) (inw : ∀ x, ⟪x, s x⟫ ≤ -α * ‖x‖ ^ 2 + ζ) :
    ∃ (c : Con) (V : E × E → ℝ) (b : ℝ), c.Ok ∧ Mem c γ s V ∧ 0 < b ∧ ∀ z, V z ≤ b * (1 + ‖z‖ ^ 2) := by
  obtain ⟨_, g, W, S', a, κ, K, L, C, c, T, hc, h1, h2⟩ := MinibatchInstances.good_space hγ hU gr hs α0 inw
  obtain ⟨κ', K', θ₀, Cv, n₀, Y⟩ := ChainLyap.lyap_stp T.conf
  obtain ⟨c', ok, m⟩ := of_lyap hs Y hc.le h2
  exact ⟨c', _, c, ok, m, hc, h1⟩

variable (E) in
/-- **The standard normal distribution**, with the score `-x`. -/
theorem member_gauss (hγ : 0 < γ) : ∃ (c : Con) (V : E × E → ℝ) (b : ℝ), c.Ok ∧ Mem c γ (fun x : E => -x) V ∧ 0 < b ∧
    ∀ z, V z ≤ b * (1 + ‖z‖ ^ 2) := by
  have f := GrowForce.force_affine ((-1 : ℝ) • ContinuousLinearMap.id ℝ E) 0
  have e : (fun x : E => ((-1 : ℝ) • ContinuousLinearMap.id ℝ E) x + 0) = fun x => -x := by funext x; simp
  rw [e] at f
  refine member_space hγ (U := fun x => 2⁻¹ * ‖x‖ ^ 2) (contDiff_const.mul (contDiff_norm_sq ℝ)) (fun x w => ?_) f one_pos
    (ζ := 0) (fun x => ?_)
  · have d := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (2⁻¹ : ℝ)).fderiv
    rw [d, inner_neg_left, neg_neg]
    simp
  · rw [inner_neg_right, real_inner_self_eq_norm_sq]; linarith

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- An exponent that is admissible for the family and small compared to `ε`. -/
theorem small {c : Con} (ok : c.Ok) {b ε : ℝ} (b0 : 0 < b) (hε : 0 < ε) (hb : ∀ z : E × E, V z ≤ b * (1 + ‖z‖ ^ 2)) :
    ∃ θ : ℝ, 0 < θ ∧ 4 * θ ≤ c.θ₀ ∧ ∀ z : E × E, exp (2 * θ * V z) ≤ exp ε * exp (ε * ‖z‖ ^ 2) := by
  have t0 : 0 < min (c.θ₀ / 4) (ε / (2 * b)) := lt_min (by linarith [ok.θ0]) (by positivity)
  have t1 := min_le_left (c.θ₀ / 4) (ε / (2 * b))
  have t2 := (le_div_iff₀ (by positivity)).mp (min_le_right (c.θ₀ / 4) (ε / (2 * b)))
  generalize min (c.θ₀ / 4) (ε / (2 * b)) = θ at t0 t1 t2
  refine ⟨θ, t0, by linarith, fun z => ?_⟩
  rw [← exp_add]
  refine exp_le_exp.mpr ?_
  calc 2 * θ * V z ≤ 2 * θ * (b * (1 + ‖z‖ ^ 2)) := by gcongr; exact hb z
    _ = θ * (2 * b) * (1 + ‖z‖ ^ 2) := by ring
    _ ≤ ε * (1 + ‖z‖ ^ 2) := by gcongr
    _ = _ := by ring

variable (E) in
/-- **`MdlDrv.merge` for the standard normal distribution.** For measurable functions with values in `[-1, 1]` the expectation after unit
time is smooth in the start, and its derivatives of order at most `k` are at most `C exp (ε ‖z‖²)`, for all small steps at once. -/
theorem merge_gauss (hγ : 0 < γ) (k : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ (C : ℝ) (n₁ : ℕ), ∀ n ≥ n₁, ∀ f : E × E → ℝ, Measurable f →
    (∀ z, |f z| ≤ 1) → ContDiff ℝ ∞ (Ex (fun x : E => -x) γ n f n) ∧
      ∀ z, dn k (Ex (fun x : E => -x) γ n f n) z ≤ C * exp (ε * ‖z‖ ^ 2) := by
  obtain ⟨c, V, b, ok, M, b0, hb⟩ := member_gauss E hγ
  obtain ⟨θ, t0, t1, ht⟩ := small ok b0 hε hb
  obtain ⟨C, C0, hC⟩ := MdlDrv.merge E c ok γ hγ k θ t0 t1
  obtain ⟨n₁, hn₁⟩ := hC _ V M
  refine ⟨C * exp ε, n₁, fun n hn f mf hf => ?_⟩
  obtain ⟨sm, bd⟩ := hn₁ n hn 1 f ⟨mf, fun z => (hf z).trans (by
    rw [one_mul]; exact one_le_exp (mul_nonneg t0.le (M.nonneg z)))⟩
  refine ⟨sm, fun z => (bd z).trans ?_⟩
  calc _ ≤ C * 1 * (exp ε * exp (ε * ‖z‖ ^ 2)) := mul_le_mul_of_nonneg_left (ht z) (by linarith)
    _ = _ := by ring

variable (E) in
/-- **`MdlDrv.keep` for the standard normal distribution** and smooth functions with bounded derivatives. Only the bound `A k` for the
orders at most `k` enters. -/
theorem keep_gauss (hγ : 0 < γ) (k : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ (C : ℝ) (n₁ : ℕ), ∀ n ≥ n₁, ∀ m ≤ n,
    ∀ (f : E × E → ℝ) (A : ℕ → ℝ), ContDiff ℝ ∞ f → (∀ i z, dn i f z ≤ A i) → ContDiff ℝ ∞ (Ex (fun x : E => -x) γ n f m) ∧
      ∀ z, dn k (Ex (fun x : E => -x) γ n f m) z ≤ C * A k * exp (ε * ‖z‖ ^ 2) := by
  obtain ⟨c, V, b, ok, M, b0, hb⟩ := member_gauss E hγ
  obtain ⟨θ, t0, t1, ht⟩ := small ok b0 hε hb
  obtain ⟨C, C0, hC⟩ := MdlDrv.keep E c ok γ hγ k θ t0 t1
  obtain ⟨n₁, hn₁⟩ := hC _ V M
  refine ⟨C * exp ε, n₁, fun n hn m hm f A cf hf => ?_⟩
  have A0 : ∀ i, 0 ≤ A i := fun i => (dn_nonneg i f 0).trans (hf i 0)
  have B : ∀ i z, dn i f z ≤ A i * exp (θ * V z) := fun i z => (hf i z).trans
    (le_mul_of_one_le_right (A0 i) (one_le_exp (mul_nonneg t0.le (M.nonneg z))))
  obtain ⟨sm, bd⟩ := hn₁ n hn m hm (A k) f cf (fun i => ⟨A i, B i⟩) (B k)
  refine ⟨sm, fun z => (bd z).trans ?_⟩
  calc _ ≤ C * A k * (exp ε * exp (ε * ‖z‖ ^ 2)) := mul_le_mul_of_nonneg_left (ht z) (mul_nonneg C0 (A0 k))
    _ = _ := by ring

end RTS.MdlDrvMem
