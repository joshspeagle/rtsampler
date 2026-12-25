import RTS.Concentration.UnequalScales.LyapunovForm

/-!
# The sampler, and the group averages after one pass

This file belongs to `prop:f-unequal-steps`, the bias of the steps for unequal curvatures, in the second online appendix of the constant-speed
paper. The first part repeats the definition of the sampler of the paper (`alg:raytracer`), word for word: `turn` is the turn `𝒦_h(v; g)`, `step` is one step,
`refresh` is the partial refresh, and `pass` is one pass through the loop. The second part shows that the group averages `mo` of the state after a pass are a
function `nextN` of the averages before the pass, of the averages `draws` of products with the normal vectors `ζ` and `ξ`, and of `D / (D - 1)` (`mo_pass`).
-/

open Filter Topology Set Real
open scoped RealInnerProductSpace
open RTS.DstarSmooth (S At Bt Zt contDiff_S S_one S_two)
open RTS.LyapunovStep (a1 a2)

namespace RTS.UnequalScales

/-! ### The sampler of the paper -/

section Sampler

/-- The dimension `D`, as a real number. -/
noncomputable abbrev dim (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : ℝ := (Module.finrank ℝ E : ℝ)

/-- A state `(x, v)` consists of a position and a velocity. -/
abbrev State (E : Type*) := E × E

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The number `δ = √D h |g| / (D - 1)` of a turn. -/
noncomputable def delta (h : ℝ) (g : E) : ℝ := √(dim E) * h * ‖g‖ / (dim E - 1)

/-- The number `u · e` with `u = v/√D` and `e = g/|g|`. -/
noncomputable def cosine (v g : E) : ℝ := ⟪(√(dim E))⁻¹ • v, ‖g‖⁻¹ • g⟫

/-- The denominator `Z = cosh δ + (u · e) sinh δ`. -/
noncomputable def Z (h : ℝ) (v g : E) : ℝ := cosh (delta h g) + cosine v g * sinh (delta h g)

/-- **The turn** `𝒦_h(v; g) = √D (u + [sinh δ + (cosh δ - 1)(u · e)] e) / Z` with `u = v/√D` and `e = g/|g|`. -/
noncomputable def turn (h : ℝ) (v g : E) : E :=
  √(dim E) • (Z h v g)⁻¹ • ((√(dim E))⁻¹ • v + (sinh (delta h g) + (cosh (delta h g) - 1) * cosine v g) • ‖g‖⁻¹ • g)

/-- The midpoint `y = x + (h/2) v`. -/
noncomputable def mid (h : ℝ) (z : State E) : E := z.1 + (h / 2) • z.2

/-- **One step** from the state `z = (x, v)` with the score or estimate `s`: the velocity becomes `v' = 𝒦_h(v; s(y))`, and the position
becomes `x' = y + (h/2) v'`. -/
noncomputable def step (h : ℝ) (s : E → E) (z : State E) : State E :=
  (mid h z + (h / 2) • turn h z.2 (s (mid h z)), turn h z.2 (s (mid h z)))

open Classical in
/-- The vector `√D w/|w|`, which has the direction of `w` and the length `√D`. For `w = 0` it is the old velocity `v`. -/
noncomputable def rescale (v w : E) : E := if w = 0 then v else (√(dim E) / ‖w‖) • w

/-- **The partial refresh** `v ← √D (v + √(2 γ_r h) ξ) / |v + √(2 γ_r h) ξ|`. -/
noncomputable def refresh (γr h : ℝ) (z : State E) (ξ : E) : State E := (z.1, rescale z.2 (z.2 + √(2 * γr * h) • ξ))

/-- **One pass through the loop** of Algorithm 1: a step and a partial refresh. The random numbers are the input `ω.1` of the estimate of
the score and the vector `ξ = ω.2` of the refresh. -/
noncomputable def pass {B : Type*} (h γr : ℝ) (s : B → E → E) (z : State E) (ω : B × E) : State E :=
  refresh γr h (step h (s ω.1) z) ω.2

/-- **The score with normal errors**, `ŝ(y) = s(y) + σ ζ`. -/
def noisy (s : E → E) (σ : ℝ) (ζ y : E) : E := s y + σ • ζ

/-- The turn is a combination of the velocity and the score, with coefficients that are smooth functions of `|g|²` and `⟨v, g⟩`. -/
theorem turn_eq (hD : 2 ≤ Module.finrank ℝ E) {h : ℝ} (h0 : 0 < h) (v g : E) : turn h v g =
    At (dim E / (dim E - 1) * h * (⟪v, g⟫ / dim E)) ((dim E / (dim E - 1) * h) ^ 2 * (‖g‖ ^ 2 / dim E)) • v +
      (dim E / (dim E - 1) * h * Bt (dim E / (dim E - 1) * h * (⟪v, g⟫ / dim E)) ((dim E / (dim E - 1) * h) ^ 2 * (‖g‖ ^ 2 / dim E))) • g := by
  have d2 : (2 : ℝ) ≤ dim E := by exact_mod_cast hD
  obtain ⟨d, hd⟩ : ∃ d, d = dim E := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = √d := ⟨_, rfl⟩
  have d0 : 0 < d := by linarith
  have d1 : 0 < d - 1 := by linarith
  have r0 : 0 < r := by rw [hr]; exact sqrt_pos.mpr d0
  have r2 : r ^ 2 = d := by rw [hr, sq_sqrt d0.le]
  rw [← hd] at d2
  rcases eq_or_ne g 0 with rfl | hg
  · have : √(dim E) * (√(dim E))⁻¹ = 1 := by rw [← hd, ← hr]; exact mul_inv_cancel₀ r0.ne'
    simp [turn, Z, delta, At, Zt, smul_smul, this]
  have n0 : 0 < ‖g‖ := norm_pos_iff.mpr hg
  obtain ⟨n, hn⟩ : ∃ n, n = ‖g‖ := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = ⟪v, g⟫ := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = r * h * n / (d - 1) := ⟨_, rfl⟩
  have δ0 : 0 < δ := by rw [hδ, hn]; positivity
  have c : cosine v g = p / (r * n) := by
    rw [cosine, real_inner_smul_left, real_inner_smul_right, ← hd, ← hr, ← hn, ← hp]; field_simp
  have dl : delta h g = δ := by rw [delta, ← hd, ← hr, ← hn, hδ]
  have x2 : (d / (d - 1) * h) ^ 2 * (n ^ 2 / d) = δ ^ 2 := by rw [hδ, div_pow, mul_pow, mul_pow, mul_pow, r2]; field_simp
  have w2 : d / (d - 1) * h * (p / d) = δ * (p / (r * n)) := by rw [hδ]; rw [← hn] at n0; field_simp
  have x0 : 0 < δ ^ 2 := by positivity
  rw [turn, Z, dl, c, ← hd, ← hr, ← hn, ← hp, x2, w2]
  have e1 : S 1 (δ ^ 2) = sinh δ / δ := by rw [S_one x0, a1, sqrt_sq δ0.le]
  have e2 : S 2 (δ ^ 2) = (cosh δ - 1) / δ ^ 2 := by rw [S_two x0, a2, sqrt_sq δ0.le]
  have z : Zt (δ * (p / (r * n))) (δ ^ 2) = cosh δ + p / (r * n) * sinh δ := by rw [Zt, e1, e2]; field_simp; ring
  have q : d / (d - 1) * h = δ * (r / n) := by rw [hδ, ← r2]; rw [← hn] at n0; field_simp
  rw [At, Bt, z, e1, e2, q]
  simp only [smul_add, smul_smul]
  rw [← hn] at n0
  congr 2
  · field_simp
  · field_simp

end Sampler

/-! ### Group averages -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}

/-- The sum of `u i * v i` over the coordinates of the group `g`, divided by the dimension. -/
noncomputable def av (grp : Fin d → ι) (u v : EuclideanSpace ℝ (Fin d)) (g : ι) : ℝ := (∑ i, if grp i = g then u i * v i else 0) / d

section av

variable (grp : Fin d → ι) (u u' v : EuclideanSpace ℝ (Fin d)) (c : ℝ) (g : ι)

omit [Fintype ι] in
theorem av_comm : av grp u v g = av grp v u g := by unfold av; simp only [mul_comm]

omit [Fintype ι] in
theorem av_add_left : av grp (u + u') v g = av grp u v g + av grp u' v g := by
  unfold av; rw [← add_div, ← Finset.sum_add_distrib]; congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp [add_mul]

omit [Fintype ι] in
theorem av_smul_left : av grp (c • u) v g = c * av grp u v g := by
  unfold av; rw [← mul_div_assoc, Finset.mul_sum]; congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp [mul_assoc]

omit [Fintype ι] in
theorem av_add_right : av grp v (u + u') g = av grp v u g + av grp v u' g := by rw [av_comm, av_add_left, av_comm, av_comm grp u']

omit [Fintype ι] in
theorem av_smul_right : av grp v (c • u) g = c * av grp v u g := by rw [av_comm, av_smul_left, av_comm]

theorem sum_av : ∑ g, av grp u v g = ⟪u, v⟫ / d := by
  unfold av
  rw [← Finset.sum_div, Finset.sum_comm, PiLp.inner_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_ite_eq]; simp [mul_comm]

theorem sum_av_self : ∑ g, av grp u u g = ‖u‖ ^ 2 / d := by rw [sum_av, real_inner_self_eq_norm_sq]

end av

/-- The score `-Λ x` of the normal target with the curvature `l (grp i)` in the direction of the coordinate `i`. -/
noncomputable def score (l : ι → ℝ) (grp : Fin d → ι) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i => -(l (grp i) * x i)

omit [Fintype ι] in
theorem av_score (l : ι → ℝ) (grp : Fin d → ι) (x v : EuclideanSpace ℝ (Fin d)) (g : ι) :
    av grp (score l grp x) v g = -(l g * av grp x v g) := by
  unfold av; rw [← mul_div_assoc, ← neg_div, Finset.mul_sum, ← Finset.sum_neg_distrib]; congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · simp [score, h, mul_assoc]
  · simp

/-- The averages `|x|² / D`, `⟨x, v⟩ / D`, `|v|² / D` over the groups. -/
noncomputable def mo (grp : Fin d → ι) (z : State (EuclideanSpace ℝ (Fin d))) : Moments ι := (av grp z.1 z.1, av grp z.1 z.2, av grp z.2 z.2)

variable (m : Groups ι)

/-- The standard deviation `σ` of the errors, with `σ² h = 2 γn`. -/
noncomputable def sig (h : ℝ) : ℝ := √(2 * m.γn / h)
/-- The factor `√(2 γr h)` of the partial refresh. -/
noncomputable def tau (h : ℝ) : ℝ := √(2 * m.γr * h)

/-! ### The averages after a pass

The argument `q = (κ, z, N)` consists of `κ = D / (D - 1)`, the averages `z` before the pass and the averages `N` of the products
`y ζ`, `v ζ`, `ζ ζ`, `x' ξ`, `v' ξ`, `ξ ξ`. -/

section averages

variable (h : ℝ) (q : ℝ × Moments ι × (Fin 6 → ι → ℝ))

/-- `⟨y, ŝ⟩ / D` for the estimate `ŝ` of the score at the midpoint `y`. -/
noncomputable def ys (g : ι) : ℝ := -(m.l g * midA (h, q.2.1) g) + sig m h * q.2.2 0 g
/-- `⟨v, ŝ⟩ / D`. -/
noncomputable def vs (g : ι) : ℝ := -(m.l g * midB (h, q.2.1) g) + sig m h * q.2.2 1 g
/-- `|ŝ|² / D`. -/
noncomputable def ss (g : ι) : ℝ := m.l g ^ 2 * midA (h, q.2.1) g - 2 * m.l g * sig m h * q.2.2 0 g + sig m h ^ 2 * q.2.2 2 g
/-- The squared size of the kick. -/
noncomputable def xN : ℝ := (q.1 * h) ^ 2 * ∑ g, ss m h q g
/-- The inner product of the velocity with the kick. -/
noncomputable def wN : ℝ := q.1 * h * ∑ g, vs m h q g
/-- `⟨y, v'⟩ / D` after the turn. -/
noncomputable def yvN (g : ι) : ℝ := At (wN m h q) (xN m h q) * midB (h, q.2.1) g + q.1 * h * Bt (wN m h q) (xN m h q) * ys m h q g
/-- `|v'|² / D` after the turn. -/
noncomputable def vvN (g : ι) : ℝ := At (wN m h q) (xN m h q) ^ 2 * q.2.1.2.2 g +
  2 * At (wN m h q) (xN m h q) * (q.1 * h * Bt (wN m h q) (xN m h q)) * vs m h q g + (q.1 * h * Bt (wN m h q) (xN m h q)) ^ 2 * ss m h q g
/-- `|v' + τ ξ|² / D`. -/
noncomputable def spN : ℝ := ∑ g, (vvN m h q g + 2 * tau m h * q.2.2 4 g + tau m h ^ 2 * q.2.2 5 g)
/-- The averages after the pass. -/
noncomputable def nextN : Moments ι :=
  (fun g => midA (h, q.2.1) g + h * yvN m h q g + h ^ 2 / 4 * vvN m h q g,
    fun g => (√(spN m h q))⁻¹ * (yvN m h q g + h / 2 * vvN m h q g + tau m h * q.2.2 3 g),
    fun g => (spN m h q)⁻¹ * (vvN m h q g + 2 * tau m h * q.2.2 4 g + tau m h ^ 2 * q.2.2 5 g))

end averages

omit [Fintype ι] in
theorem av_mid (h : ℝ) (grp : Fin d → ι) (z : State (EuclideanSpace ℝ (Fin d))) (g : ι) : av grp (mid h z) (mid h z) g = midA (h, mo grp z) g := by
  obtain ⟨x, v⟩ := z
  change av grp (x + (h / 2) • v) (x + (h / 2) • v) g = av grp x x g + h * av grp x v g + h ^ 2 / 4 * av grp v v g
  rw [av_add_left, av_add_right, av_add_right, av_smul_left, av_smul_left, av_smul_right, av_smul_right, av_comm grp v x]; ring

/-- **The group averages in one step.** The argument `q` holds the averages before the step and the averages of the products with the error `ζ`. -/
theorem av_step (hd : 2 ≤ d) {h : ℝ} (h0 : 0 < h) (grp : Fin d → ι) (z : State (EuclideanSpace ℝ (Fin d))) (ζ : EuclideanSpace ℝ (Fin d))
    (q : ℝ × Moments ι × (Fin 6 → ι → ℝ)) (q1 : q.1 = (d : ℝ) / (d - 1)) (q2 : q.2.1 = mo grp z) (n0 : q.2.2 0 = av grp (mid h z) ζ)
    (n1 : q.2.2 1 = av grp z.2 ζ) (n2 : q.2.2 2 = av grp ζ ζ) :
    (∀ g, av grp (mid h z) (step h (noisy (score m.l grp) (sig m h) ζ) z).2 g = yvN m h q g) ∧
    (∀ g, av grp (step h (noisy (score m.l grp) (sig m h) ζ) z).2 (step h (noisy (score m.l grp) (sig m h) ζ) z).2 g = vvN m h q g) ∧
    ∀ g, av grp (step h (noisy (score m.l grp) (sig m h) ζ) z).1 (step h (noisy (score m.l grp) (sig m h) ζ) z).1 g = (nextN m h q).1 g := by
  obtain ⟨x, v⟩ := z
  have fr : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by simp
  have dm : dim (EuclideanSpace ℝ (Fin d)) = d := by rw [dim, fr]
  obtain ⟨y, hy⟩ : ∃ y, y = mid h (x, v) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = noisy (score m.l grp) (sig m h) ζ y := ⟨_, rfl⟩
  obtain ⟨v', hv'⟩ : ∃ v', v' = turn h v s := ⟨_, rfl⟩
  have st : step h (noisy (score m.l grp) (sig m h) ζ) (x, v) = (y + (h / 2) • v', v') := by rw [step, ← hy, ← hs, ← hv']
  rw [st, ← hy]
  rw [← hy] at n0
  have c0 : ∀ g, q.2.1.2.2 g = av grp v v g := fun g => by rw [q2]; rfl
  have A : ∀ g, midA (h, q.2.1) g = av grp y y g := fun g => by rw [q2, hy, av_mid]
  have B : ∀ g, midB (h, q.2.1) g = av grp y v g := fun g => by
    rw [q2, hy]; change av grp x v g + h / 2 * av grp v v g = av grp (x + (h / 2) • v) v g
    rw [av_add_left, av_smul_left]
  have es : s = score m.l grp y + sig m h • ζ := by rw [hs]; rfl
  have eys : ∀ g, ys m h q g = av grp y s g := fun g => by
    rw [ys, A, n0, es, av_add_right, av_smul_right, av_comm grp y (score m.l grp y), av_score]
  have evs : ∀ g, vs m h q g = av grp v s g := fun g => by
    rw [vs, B, n1, es, av_add_right, av_smul_right, av_comm grp v (score m.l grp y), av_score]
  have ess : ∀ g, ss m h q g = av grp s s g := fun g => by
    rw [ss, A, n0, n2, es, av_add_left, av_add_right, av_add_right, av_smul_left, av_smul_left, av_smul_right, av_smul_right, av_score, av_score,
      av_comm grp y (score m.l grp y), av_score, av_comm grp ζ (score m.l grp y), av_score]; ring
  have ex : xN m h q = (dim (EuclideanSpace ℝ (Fin d)) / (dim (EuclideanSpace ℝ (Fin d)) - 1) * h) ^ 2 * (‖s‖ ^ 2 / dim (EuclideanSpace ℝ (Fin d))) := by
    rw [xN, Finset.sum_congr rfl fun g _ => ess g, sum_av_self, q1, dm]
  have ew : wN m h q = dim (EuclideanSpace ℝ (Fin d)) / (dim (EuclideanSpace ℝ (Fin d)) - 1) * h * (⟪v, s⟫ / dim (EuclideanSpace ℝ (Fin d))) := by
    rw [wN, Finset.sum_congr rfl fun g _ => evs g, sum_av, q1, dm]
  have tv : v' = At (wN m h q) (xN m h q) • v + (q.1 * h * Bt (wN m h q) (xN m h q)) • s := by
    rw [hv', turn_eq (by rw [fr]; exact hd) h0, ← ex, ← ew, dm, q1]
  have eyv : ∀ g, av grp y v' g = yvN m h q g := fun g => by rw [yvN, B, eys, tv, av_add_right, av_smul_right, av_smul_right]
  have evv : ∀ g, av grp v' v' g = vvN m h q g := fun g => by
    rw [vvN, c0, evs, ess, tv, av_add_left, av_add_right, av_add_right, av_smul_left, av_smul_left, av_smul_right, av_smul_right, av_smul_left,
      av_smul_right, av_smul_left, av_smul_right, av_comm grp s v]; ring
  refine ⟨eyv, evv, fun g => ?_⟩
  change av grp (y + (h / 2) • v') (y + (h / 2) • v') g = midA (h, q.2.1) g + h * yvN m h q g + h ^ 2 / 4 * vvN m h q g
  rw [A, ← eyv, ← evv, av_add_left, av_add_right, av_add_right, av_smul_left, av_smul_left, av_smul_right, av_smul_right, av_comm grp v' y]; ring

/-- The averages of the products with the normal vectors `ζ = ω.1` and `ξ = ω.2` in the pass that starts at `z`. -/
noncomputable def draws (grp : Fin d → ι) (h : ℝ) (z : State (EuclideanSpace ℝ (Fin d))) (ω : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    Fin 6 → ι → ℝ :=
  ![av grp (mid h z) ω.1, av grp z.2 ω.1, av grp ω.1 ω.1, av grp (step h (noisy (score m.l grp) (sig m h) ω.1) z).1 ω.2,
    av grp (step h (noisy (score m.l grp) (sig m h) ω.1) z).2 ω.2, av grp ω.2 ω.2]

/-- **The group averages after one pass**, as a function of the averages before it and of the averages of the products with the normal vectors. The
number `spN` is the squared length of the vector `v' + τ ξ`, divided by `D`. -/
theorem mo_pass (hd : 2 ≤ d) {h : ℝ} (h0 : 0 < h) (grp : Fin d → ι) (z : State (EuclideanSpace ℝ (Fin d)))
    (ω : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) (hs : spN m h ((d : ℝ) / (d - 1), mo grp z, draws m grp h z ω) ≠ 0) :
    mo grp (pass h m.γr (noisy (score m.l grp) (sig m h)) z ω) = nextN m h ((d : ℝ) / (d - 1), mo grp z, draws m grp h z ω) := by
  obtain ⟨ζ, ξ⟩ := ω
  obtain ⟨q, hq⟩ : ∃ q : ℝ × Moments ι × (Fin 6 → ι → ℝ), q = ((d : ℝ) / (d - 1), mo grp z, draws m grp h z (ζ, ξ)) := ⟨_, rfl⟩
  have dm : dim (EuclideanSpace ℝ (Fin d)) = d := by simp [dim]
  have d0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  obtain ⟨eyv, evv, exx⟩ := av_step m hd h0 grp z ζ q (by rw [hq]) (by rw [hq]) (by rw [hq]; rfl) (by rw [hq]; rfl) (by rw [hq]; rfl)
  obtain ⟨y, hy⟩ : ∃ y, y = mid h z := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = step h (noisy (score m.l grp) (sig m h) ζ) z := ⟨_, rfl⟩
  have ux : u.1 = y + (h / 2) • u.2 := by rw [hu, hy]; rfl
  have n3 : ∀ g, q.2.2 3 g = av grp u.1 ξ g := fun g => by rw [hq, hu]; rfl
  have n4 : ∀ g, q.2.2 4 g = av grp u.2 ξ g := fun g => by rw [hq, hu]; rfl
  have n5 : ∀ g, q.2.2 5 g = av grp ξ ξ g := fun g => by rw [hq]; rfl
  rw [← hy] at eyv
  rw [← hu] at eyv evv exx
  rw [← hq] at hs ⊢
  obtain ⟨w, hw'⟩ : ∃ w, w = u.2 + tau m h • ξ := ⟨_, rfl⟩
  have eww : ∀ g, vvN m h q g + 2 * tau m h * q.2.2 4 g + tau m h ^ 2 * q.2.2 5 g = av grp w w g := fun g => by
    rw [← evv, n4, n5, hw', av_add_left, av_add_right, av_add_right, av_smul_left, av_smul_left, av_smul_right, av_smul_right, av_comm grp ξ u.2]; ring
  have esp : spN m h q = ‖w‖ ^ 2 / d := by rw [spN, Finset.sum_congr rfl fun g _ => eww g, sum_av_self]
  have w0 : w ≠ 0 := fun h => hs (by rw [esp, h]; simp)
  have nw : 0 < ‖w‖ := norm_pos_iff.mpr w0
  have rt : √(d : ℝ) / ‖w‖ = (√(spN m h q))⁻¹ := by rw [esp, sqrt_div' _ d0.le, sqrt_sq nw.le, inv_div]
  have ps : pass h m.γr (noisy (score m.l grp) (sig m h)) z (ζ, ξ) = (u.1, (√(spN m h q))⁻¹ • w) := by
    change refresh m.γr h (step h (noisy (score m.l grp) (sig m h) ζ) z) ξ = _
    rw [← hu]; change (u.1, rescale u.2 (u.2 + tau m h • ξ)) = _
    rw [← hw', rescale, ite_eq_right w0, dm, rt]
  have sp0 : 0 < spN m h q := by rw [esp]; positivity
  rw [ps]
  refine Prod.ext (funext fun g => ?_) (Prod.ext (funext fun g => ?_) (funext fun g => ?_))
  · exact exx g
  · change av grp u.1 ((√(spN m h q))⁻¹ • w) g = (√(spN m h q))⁻¹ * (yvN m h q g + h / 2 * vvN m h q g + tau m h * q.2.2 3 g)
    have e : av grp u.1 u.2 g = av grp y u.2 g + h / 2 * av grp u.2 u.2 g := by nth_rewrite 1 [ux]; rw [av_add_left, av_smul_left]
    rw [av_smul_right, ← eyv, ← evv, n3, hw', av_add_right, av_smul_right, e]
  · change av grp ((√(spN m h q))⁻¹ • w) ((√(spN m h q))⁻¹ • w) g = (spN m h q)⁻¹ * (vvN m h q g + 2 * tau m h * q.2.2 4 g + tau m h ^ 2 * q.2.2 5 g)
    rw [av_smul_left, av_smul_right, eww, ← mul_assoc, ← mul_inv, mul_self_sqrt sp0.le]

end RTS.UnequalScales
