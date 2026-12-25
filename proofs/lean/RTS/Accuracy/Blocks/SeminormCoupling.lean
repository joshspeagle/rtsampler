import RTS.Directional.PoissonEquation.KineticPoisson

/-!
# Two copies of the chain in a seminorm (paper: `thm:delocal`)

The chain of `KineticChain` is `v' = (1 - γ h) v + h s(x) + √(2 γ h) ζ`, `x' = x + h v'`. Two copies use the same noise. Let `d` and `e` be
the differences of their positions and of their velocities. For a seminorm `ν` and a function `l` with
`ν (γ² / 4 d + Ds(x) d) + l d ≤ γ² / 4 ν d` for all `x` and `d` (`Dom`), the sum of `h l(d)` over all steps is at most `γ ν(d₀) + ν(e₀)`.
This holds for every step with `γ h ≤ 1` and without an error term.
* `Dom.mean`: the condition passes from the derivative to the increments of the score.
* `one_step`: with `p = √(1 - γ h)` the function `Phi = (1 - p) ν(d) + p ν((1 - p) d + h p e)` decreases by at least `h² l(d)` in one step.
* `path_sum`, `Phi_start`: the sum over the steps. `Ex_sum`: the same for the expectations of a function with `|g z' - g z| ≤ l (x' - x)`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff

namespace RTS.BlkCouple

open KineticChain Schedules ChainPoisson ShiftedNoise ChainDecay

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every seminorm on `E` is bounded by a multiple of the norm. -/
theorem semi_bound (ν : Seminorm ℝ E) : ∃ C, 0 ≤ C ∧ ∀ e, ν e ≤ C * ‖e‖ := by
  let b := stdOrthonormalBasis ℝ E
  refine ⟨∑ i, ν (b i), sum_nonneg fun i _ => apply_nonneg ν _, fun e => ?_⟩
  have r : ∑ i, ⟪b i, e⟫ • b i = e := b.sum_repr' e
  calc ν e = ν (∑ i, ⟪b i, e⟫ • b i) := by rw [r]
    _ ≤ ∑ i, ν (⟪b i, e⟫ • b i) := le_sum_of_subadditive ν (map_zero ν).le (map_add_le_add ν) _ _
    _ ≤ ∑ i, ν (b i) * ‖e‖ := sum_le_sum fun i _ => by
        rw [map_smul_eq_mul, Real.norm_eq_abs, mul_comm]
        refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans_eq ?_) (apply_nonneg ν _)
        rw [b.norm_eq_one, one_mul]
    _ = _ := (sum_mul _ _ _).symm

theorem semi_cont (ν : Seminorm ℝ E) : Continuous ν := by
  obtain ⟨C, C0, hC⟩ := semi_bound ν
  refine (LipschitzWith.of_dist_le_mul (K := ⟨C, C0⟩) fun x y => ?_).continuous
  rw [Real.dist_eq, dist_eq_norm]
  exact (abs_sub_map_le_sub ν x y).trans (hC _)

/-- **The condition on the score** for a seminorm `ν` and a function `l`. For `s = -∇L` with the Hessian `H` it says
`ν (γ² / 4 d - H(x) d) + l d ≤ γ² / 4 ν d` for all `x` and `d`. -/
structure Dom (s : E → E) (γ : ℝ) (ν : Seminorm ℝ E) (l : E → ℝ) : Prop where
  nonneg : ∀ d, 0 ≤ l d
  le : ∀ x d, ν ((γ ^ 2 / 4) • d + fderiv ℝ s x d) + l d ≤ γ ^ 2 / 4 * ν d

variable {s : E → E} {γ : ℝ} {ν : Seminorm ℝ E} {l : E → ℝ}

/-- The condition for increments: the increment of the score is a mean of its derivatives, and `ν` is convex. -/
theorem Dom.mean (D : Dom s γ ν l) (hs : ContDiff ℝ ∞ s) (x d : E) :
    ν ((γ ^ 2 / 4) • d + (s (x + d) - s x)) + l d ≤ γ ^ 2 / 4 * ν d := by
  have df : Differentiable ℝ s := hs.differentiable (by simp)
  have g : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t • ((γ ^ 2 / 4) • d) + s (x + t • d))
      ((γ ^ 2 / 4) • d + fderiv ℝ s (x + t • d) d) t := fun t => by
    have a : HasDerivAt (fun t : ℝ => x + t • d) d t := by simpa using ((hasDerivAt_id t).smul_const d).const_add x
    have c : HasDerivAt (fun t : ℝ => t • ((γ ^ 2 / 4) • d)) ((γ ^ 2 / 4) • d) t := by
      simpa using (hasDerivAt_id t).smul_const ((γ ^ 2 / 4) • d)
    exact c.add ((df (x + t • d)).hasFDerivAt.comp_hasDerivAt t a)
  have cg : Continuous fun t : ℝ => (γ ^ 2 / 4) • d + fderiv ℝ s (x + t • d) d := by
    have := (hs.fderiv_right (m := ∞) (by simp)).continuous
    fun_prop
  have I := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun t _ => g t) (cg.intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le zero_le_one] at I
  have conv : Convex ℝ {y : E | ν y ≤ γ ^ 2 / 4 * ν d - l d} := by simpa using ν.convexOn.convex_le (γ ^ 2 / 4 * ν d - l d)
  have cl : IsClosed {y : E | ν y ≤ γ ^ 2 / 4 * ν d - l d} := isClosed_le (semi_cont ν) continuous_const
  haveI : IsProbabilityMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) := ⟨by simp⟩
  have M := conv.integral_mem (μ := volume.restrict (Set.Ioc (0 : ℝ) 1)) (f := fun t => (γ ^ 2 / 4) • d + fderiv ℝ s (x + t • d) d) cl
    (.of_forall fun t => by have := D.le (x + t • d) d; simp only [Set.mem_setOf_eq]; linarith) cg.integrableOn_Ioc
  rw [I] at M
  simp only [one_smul, zero_smul, add_zero, zero_add, Set.mem_setOf_eq] at M
  rw [add_sub_assoc] at M
  linarith

/-- The function of the two copies that decreases. -/
noncomputable def Phi (ν : Seminorm ℝ E) (γ h : ℝ) (z z' : E × E) : ℝ :=
  (1 - √(1 - γ * h)) * ν (z'.1 - z.1) +
    √(1 - γ * h) * ν ((1 - √(1 - γ * h)) • (z'.1 - z.1) + (h * √(1 - γ * h)) • (z'.2 - z.2))

/-- **One step of the two copies** with the same noise `ζ`. -/
theorem one_step (D : Dom s γ ν l) (hs : ContDiff ℝ ∞ s) {h : ℝ} (γ0 : 0 < γ) (h0 : 0 < h) (h1 : γ * h ≤ 1) (z z' : E × E) (ζ : E) :
    Phi ν γ h (stp s γ h z ζ) (stp s γ h z' ζ) + h ^ 2 * l (z'.1 - z.1) ≤ Phi ν γ h z z' := by
  have gh := mul_pos γ0 h0
  obtain ⟨p, hp⟩ : ∃ p, p = √(1 - γ * h) := ⟨_, rfl⟩
  have p0 : 0 ≤ p := hp ▸ sqrt_nonneg _
  have p2 : p ^ 2 = 1 - γ * h := by rw [hp, sq_sqrt (by linarith)]
  have p1 : p ≤ 1 := by nlinarith
  have k : γ ^ 2 * h ^ 2 / 4 ≤ (1 - p) ^ 2 := by
    have a : γ * h ≤ 2 * (1 - p) := by nlinarith
    nlinarith
  obtain ⟨d, hd⟩ : ∃ d, d = z'.1 - z.1 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = z'.2 - z.2 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = s z'.1 - s z.1 := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = (1 - p) • d + (h * p) • e := ⟨_, rfl⟩
  have m := D.mean hs z.1 d
  rw [show z.1 + d = z'.1 by rw [hd]; abel, ← hq] at m
  -- the recursion of the differences
  have e1 : (stp s γ h z' ζ).2 - (stp s γ h z ζ).2 = p ^ 2 • e + h • q := by rw [p2]; simp only [stp, vel, he, hq]; module
  have d1 : (stp s γ h z' ζ).1 - (stp s γ h z ζ).1 = p • d + (p • u + ((1 - p) ^ 2 • d + h ^ 2 • q)) := by
    have : (stp s γ h z' ζ).1 - (stp s γ h z ζ).1 = d + h • (p ^ 2 • e + h • q) := by rw [p2]; simp only [stp, vel, hd, he, hq]; module
    rw [this, hu]; module
  have u1 : (1 - p) • (p • d + (p • u + ((1 - p) ^ 2 • d + h ^ 2 • q))) + (h * p) • (p ^ 2 • e + h • q) =
      p • u + ((1 - p) ^ 2 • d + h ^ 2 • q) := by rw [hu]; module
  -- the bounds
  have r1 : ν ((1 - p) ^ 2 • d + h ^ 2 • q) ≤ (1 - p) ^ 2 * ν d - h ^ 2 * l d := by
    have a : (1 - p) ^ 2 • d + h ^ 2 • q = ((1 - p) ^ 2 - γ ^ 2 * h ^ 2 / 4) • d + h ^ 2 • ((γ ^ 2 / 4) • d + q) := by module
    rw [a]
    refine (map_add_le_add ν _ _).trans ?_
    rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith), abs_of_nonneg (sq_nonneg h)]
    nlinarith [mul_le_mul_of_nonneg_left m (sq_nonneg h)]
  have r2 : ν (p • u + ((1 - p) ^ 2 • d + h ^ 2 • q)) ≤ p * ν u + ((1 - p) ^ 2 * ν d - h ^ 2 * l d) := by
    refine (map_add_le_add ν _ _).trans (add_le_add (le_of_eq ?_) r1)
    rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg p0]
  have r3 : ν (p • d + (p • u + ((1 - p) ^ 2 • d + h ^ 2 • q))) ≤ p * ν d + ν (p • u + ((1 - p) ^ 2 • d + h ^ 2 • q)) := by
    refine (map_add_le_add ν _ _).trans (add_le_add (le_of_eq ?_) le_rfl)
    rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg p0]
  rw [Phi, Phi, ← hp, e1, d1, u1, ← hd, ← he, ← hu]
  nlinarith [mul_le_mul_of_nonneg_left r3 (by linarith : 0 ≤ 1 - p)]

/-- The sum over the first `N` steps along one path of the noise. -/
theorem path_sum (D : Dom s γ ν l) (hs : ContDiff ℝ ∞ s) {h : ℝ} (γ0 : 0 < γ) (h0 : 0 < h) (h1 : γ * h ≤ 1) (z z' : E × E)
    (o : ℕ → E) (N : ℕ) :
    ∑ m ∈ range N, h ^ 2 * l ((pth s γ h z' m o).1 - (pth s γ h z m o).1) + Phi ν γ h (pth s γ h z N o) (pth s γ h z' N o) ≤
      Phi ν γ h z z' := by
  induction N with
  | zero => simp [pth]
  | succ N ih =>
    have := one_step D hs γ0 h0 h1 (pth s γ h z N o) (pth s γ h z' N o) (o N)
    rw [sum_range_succ]
    simp only [pth]
    linarith

theorem Phi_nonneg {h : ℝ} (γ0 : 0 < γ) (h0 : 0 < h) (z z' : E × E) : 0 ≤ Phi ν γ h z z' := by
  have : √(1 - γ * h) ≤ 1 := sqrt_le_one.mpr (by linarith [mul_pos γ0 h0])
  exact add_nonneg (mul_nonneg (by linarith) (apply_nonneg ν _)) (mul_nonneg (sqrt_nonneg _) (apply_nonneg ν _))

theorem Phi_start {h : ℝ} (γ0 : 0 < γ) (h0 : 0 < h) (h1 : γ * h ≤ 1) (z z' : E × E) :
    Phi ν γ h z z' ≤ h * (γ * ν (z'.1 - z.1) + ν (z'.2 - z.2)) := by
  have gh := mul_pos γ0 h0
  obtain ⟨p, hp⟩ : ∃ p, p = √(1 - γ * h) := ⟨_, rfl⟩
  have p0 : 0 ≤ p := hp ▸ sqrt_nonneg _
  have p2 : p ^ 2 = 1 - γ * h := by rw [hp, sq_sqrt (by linarith)]
  have p1 : p ≤ 1 := by nlinarith
  have a : ν ((1 - p) • (z'.1 - z.1) + (h * p) • (z'.2 - z.2)) ≤ (1 - p) * ν (z'.1 - z.1) + h * p * ν (z'.2 - z.2) := by
    refine (map_add_le_add ν _ _).trans (le_of_eq ?_)
    rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith), abs_of_nonneg (by positivity)]
  have b := apply_nonneg ν (z'.2 - z.2)
  rw [Phi, ← hp]
  have c := mul_le_mul_of_nonneg_left a p0
  have f : h * (p ^ 2 * ν (z'.2 - z.2)) ≤ h * ν (z'.2 - z.2) := by
    refine mul_le_mul_of_nonneg_left ?_ h0.le
    rw [p2]; nlinarith [mul_nonneg gh.le b]
  have g : (1 - p) * ν (z'.1 - z.1) + p * ((1 - p) * ν (z'.1 - z.1)) = γ * h * ν (z'.1 - z.1) := by
    have : γ * h = 1 - p ^ 2 := by linarith
    rw [this]; ring
  nlinarith

/-- The sum of `h l(d)` over the steps of one path. -/
theorem path_le (D : Dom s γ ν l) (hs : ContDiff ℝ ∞ s) {h : ℝ} (γ0 : 0 < γ) (h0 : 0 < h) (h1 : γ * h ≤ 1) (z z' : E × E)
    (o : ℕ → E) (N : ℕ) :
    ∑ m ∈ range N, h * l ((pth s γ h z' m o).1 - (pth s γ h z m o).1) ≤ γ * ν (z'.1 - z.1) + ν (z'.2 - z.2) := by
  have a := path_sum D hs γ0 h0 h1 z z' o N
  have b := Phi_start (ν := ν) γ0 h0 h1 z z'
  have c := Phi_nonneg (ν := ν) γ0 h0 (pth s γ h z N o) (pth s γ h z' N o)
  have e : ∑ m ∈ range N, h ^ 2 * l ((pth s γ h z' m o).1 - (pth s γ h z m o).1) =
      h * ∑ m ∈ range N, h * l ((pth s γ h z' m o).1 - (pth s γ h z m o).1) := by
    rw [mul_sum]; exact sum_congr rfl fun m _ => by ring
  rw [e] at a
  exact le_of_mul_le_mul_left (by linarith) h0

variable [MeasurableSpace E] [BorelSpace E] {S : ℕ → ℝ} {V : E × E → ℝ} {κ K θ₀ Cv : ℝ} {n₀ : ℕ} {Γ : Set E}

/-- **The sum of the differences of the expectations** of `g` from two starts. The bound does not contain the number of steps. -/
theorem Ex_sum (H : Sys s S γ V κ K θ₀ Cv n₀ Γ) (D : Dom s γ ν l) {g : E × E → ℝ} (hg : Cls V g)
    (hl : ∀ z z' : E × E, |g z' - g z| ≤ l (z'.1 - z.1)) {n : ℕ} (hn : n₀ ≤ n) (h1 : γ ≤ n) (z z' : E × E) (N : ℕ) :
    |∑ m ∈ range N, 1 / (n : ℝ) * (Ex s γ n g m z' - Ex s γ n g m z)| ≤ γ * ν (z'.1 - z.1) + ν (z'.2 - z.2) := by
  have L := H.lyap
  have hs := H.force.smooth
  have n0 : (0 : ℝ) < n := lt_of_lt_of_le H.fric h1
  obtain ⟨A, A0, G⟩ := hg.gr L.θ0
  have i : ∀ z m, Integrable (fun o => g (pth s γ (1 / n) z m o)) (PN E) := fun z m =>
    integrable_pth hs.continuous L hn L.θ0.le le_rfl G z m
  have e : ∑ m ∈ range N, 1 / (n : ℝ) * (Ex s γ n g m z' - Ex s γ n g m z) =
      ∫ o, ∑ m ∈ range N, 1 / (n : ℝ) * (g (pth s γ (1 / n) z' m o) - g (pth s γ (1 / n) z m o)) ∂PN E := by
    have j : ∀ m ∈ range N, Integrable (fun o => 1 / (n : ℝ) * (g (pth s γ (1 / n) z' m o) - g (pth s γ (1 / n) z m o))) (PN E) :=
      fun m _ => ((i z' m).sub (i z m)).const_mul _
    rw [integral_finsetSum _ j]
    exact sum_congr rfl fun m _ => by rw [integral_const_mul, integral_sub (i z' m) (i z m)]; rfl
  rw [e]
  have b : ∀ o, ‖∑ m ∈ range N, 1 / (n : ℝ) * (g (pth s γ (1 / n) z' m o) - g (pth s γ (1 / n) z m o))‖ ≤
      γ * ν (z'.1 - z.1) + ν (z'.2 - z.2) := fun o => ?_
  · have := norm_integral_le_of_norm_le_const (μ := PN E) (.of_forall b)
    rwa [probReal_univ, mul_one] at this
  rw [Real.norm_eq_abs]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum fun m _ => ?_)
    (path_le (h := 1 / (n : ℝ)) D hs H.fric (by positivity) (by rw [mul_one_div]; exact (div_le_one n0).mpr h1) z z' o N))
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / n)]
  exact mul_le_mul_of_nonneg_left (hl _ _) (by positivity)

end RTS.BlkCouple
