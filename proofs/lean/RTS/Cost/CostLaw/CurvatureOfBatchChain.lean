import RTS.Cost.CostLaw.BatchDampingCost
import RTS.Directional.Midpoint.NoiseAsRefresh

/-!
# The mini-batch chain with the curvature of the batch (paper: `thm:control`)

On a Gaussian target of precision `H` a batch `b` returns the score `-(H + Eb b) (y - m) + n b`, so its error grows with the
distance from the center. The damping `P = (1 + Z / 4)⁻¹` uses the covariance `Z` of the kick error, averaged over batches and
midpoints, and `C ξ` is an optional refresh. `balance`: the chain preserves the second moments `J = H⁻¹` of `x` and
`W = (1 - h² H / 4)⁻¹` of `v`. `converge`: every start with finite second moments reaches them at a geometric rate. The cost of
an average is in `CostControl`. -/

open Real Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace RTS.CostChain

open DampCov (Gs)
open DampLimit (Gs_cont Gs_smul)
open NoiseLimit (lin)
open NoiseCost (fn)
open CostDecay (Op)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {B : Type*} [Fintype B]

/-- The covariance of the midpoints. -/
noncomputable def mid (J W : E →L[ℝ] E) (h : ℝ) : E →L[ℝ] E := J + (h ^ 2 / 4) • W

theorem mid_form (J W : E →L[ℝ] E) (h : ℝ) (x : E) : ⟪mid J W h x, x⟫ = ⟪J x, x⟫ + h ^ 2 / 4 * ⟪W x, x⟫ := by
  change ⟪J x + (h ^ 2 / 4) • W x, x⟫ = _
  rw [inner_add_left, real_inner_smul_left]

/-- The variance that one step adds along `f`, apart from the part that grows with the state. -/
noncomputable def add (p : B → ℝ) (n : B → E) (C' : E →L[ℝ] E) (h : ℝ) (f : E) : ℝ := h ^ 2 * ∑ b, p b * ⟪f, n b⟫ ^ 2 +
    ‖C' f‖ ^ 2

/-- The data of a step. `J = H⁻¹`, `W = (1 - h² H / 4)⁻¹`, `P = (1 + Z / 4)⁻¹`, and `C'` is the adjoint of `C`. -/
structure Chain (p : B → ℝ) (Eb : B → E →L[ℝ] E) (n : B → E) (H J W Z P C C' : E →L[ℝ] E) (h : ℝ) : Prop where
  p0 : ∀ b, 0 ≤ p b
  p1 : ∑ b, p b = 1
  Em : ∀ e, ∑ b, p b • Eb b e = 0
  sE : ∀ b x y, ⟪Eb b x, y⟫ = ⟪x, Eb b y⟫
  nm : ∑ b, p b • n b = 0
  sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫
  HJ : ∀ x, H (J x) = x
  JH : ∀ x, J (H x) = x
  posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫
  h0 : 0 < h
  hW : ∀ x, W (x - (h ^ 2 / 4) • H x) = x
  sW : ∀ x y, ⟪W x, y⟫ = ⟪x, W y⟫
  W0 : ∀ x, ‖x‖ ^ 2 ≤ ⟪x, W x⟫
  sZ : ∀ x y, ⟪Z x, y⟫ = ⟪x, Z y⟫
  sP : ∀ x y, ⟪P x, y⟫ = ⟪x, P y⟫
  hP : ∀ x, P (x + (1 / 4 : ℝ) • Z x) = x
  hP' : ∀ x, P x + (1 / 4 : ℝ) • Z (P x) = x
  adj : ∀ x y, ⟪C x, y⟫ = ⟪x, C' y⟫
  cov : ∀ e, ⟪Z e, e⟫ = h ^ 2 * ∑ b, p b * ⟪mid J W h (Eb b e), Eb b e⟫ + add p n C' h e

/-- The direction of the kick. -/
noncomputable def dir (P : E →L[ℝ] E) (h : ℝ) : (E × E) →L[ℝ] E :=
  P ∘L ((h / 2) • ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E)

theorem dir_apply (P : E →L[ℝ] E) (h : ℝ) (z : E × E) : dir P h z = P ((h / 2) • z.1 + z.2) := rfl

/-- One step acting on linear functions of the state, for the curvature `G`. -/
noncomputable def T (G P : E →L[ℝ] E) (h : ℝ) : (E × E) →L[ℝ] (E × E) :=
  let u := ContinuousLinearMap.fst ℝ E E - h • (G ∘L dir P h)
  u.prod ((h / 2) • u + ((2 : ℝ) • dir P h - ((h / 2) • ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E)))

theorem T_apply (G P : E →L[ℝ] E) (h : ℝ) (z : E × E) : T G P h z = (z.1 - h • G (dir P h z),
    (h / 2) • (z.1 - h • G (dir P h z)) + ((2 : ℝ) • dir P h z - ((h / 2) • z.1 + z.2))) := rfl

variable {p : B → ℝ} {Eb : B → E →L[ℝ] E} {n : B → E} {H J W Z P C C' : E →L[ℝ] E} {h : ℝ} {m : E}

theorem T_add (z : E × E) (b : B) : T (H + Eb b) P h z = T H P h z - h • (Eb b (dir P h z), (h / 2) • Eb b (dir P h z)) := by
  have e : (H + Eb b) (dir P h z) = H (dir P h z) + Eb b (dir P h z) := rfl
  rw [T_apply, T_apply, e]
  refine Prod.ext ?_ ?_
  · change _ = z.1 - h • H (dir P h z) - h • Eb b (dir P h z); module
  · change _ = (h / 2) • (z.1 - h • H (dir P h z)) + ((2 : ℝ) • dir P h z - ((h / 2) • z.1 + z.2)) -
        h • (h / 2) • Eb b (dir P h z); module

namespace Chain

theorem sJ (S : Chain p Eb n H J W Z P C C' h) (x y : E) : ⟪J x, y⟫ = ⟪x, J y⟫ := by
  conv_lhs => rw [← S.HJ y]
  rw [← S.sH, S.HJ]

theorem posJ (S : Chain p Eb n H J W Z P C C' h) {x : E} (hx : x ≠ 0) : 0 < ⟪x, J x⟫ := by
  have h1 : J x ≠ 0 := fun h1 => hx (by rw [← S.HJ x, h1, map_zero])
  have := S.posH _ h1
  rwa [S.HJ] at this

theorem Gs_pos (S : Chain p Eb n H J W Z P C C' h) {z : E × E} (hz : z ≠ 0) : 0 < Gs J W z := by
  have b := S.W0 z.2
  by_cases h1 : z.1 = 0
  · have h2 : z.2 ≠ 0 := fun h2 => hz (Prod.ext h1 h2)
    have := norm_pos_iff.mpr h2
    unfold Gs; rw [h1, inner_zero_left]; nlinarith
  · have := S.posJ h1
    unfold Gs; nlinarith [sq_nonneg ‖z.2‖]

/-- The mean step loses what the damping removes. -/
theorem exact (S : Chain p Eb n H J W Z P C C' h) (z : E × E) : Gs J W (T H P h z) = Gs J W z - ⟪Z (dir P h z), dir P h z⟫ := by
  obtain ⟨a, b⟩ := z
  obtain ⟨f, hf⟩ : ∃ f, f = dir P h (a, b) := ⟨_, rfl⟩
  have e1 : (h / 2) • a + b = f + (1 / 4 : ℝ) • Z f := by rw [hf, dir_apply, S.hP']
  have hb : b = f + (1 / 4 : ℝ) • Z f - (h / 2) • a := by rw [← e1]; abel
  obtain ⟨g, hg⟩ : ∃ g, g = f - (h ^ 2 / 4) • H f := ⟨_, rfl⟩
  have Wg : W g = f := by rw [hg]; exact S.hW f
  have e2 : (h / 2) • (a - h • H f) + ((2 : ℝ) • f - ((h / 2) • a + b)) = (2 : ℝ) • g - b := by rw [hg]; module
  rw [T_apply, ← hf]
  simp only [Gs]
  rw [e2]
  have q1 : ⟪a - h • H f, J (a - h • H f)⟫ = ⟪a, J a⟫ - 2 * h * ⟪a, f⟫ + h ^ 2 * ⟪H f, f⟫ := by
    rw [map_sub, map_smul, S.JH, inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, ← S.sJ (H f) a, S.JH, real_inner_comm a f]
    ring
  have q2 : ⟪(2 : ℝ) • g - b, W ((2 : ℝ) • g - b)⟫ = 4 * ⟪g, f⟫ - 4 * ⟪b, f⟫ + ⟪b, W b⟫ := by
    rw [map_sub, map_smul, Wg, inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, ← S.sW g b, Wg, real_inner_comm b f]
    ring
  have q3 : ⟪g, f⟫ = ⟪f, f⟫ - h ^ 2 / 4 * ⟪H f, f⟫ := by rw [hg, inner_sub_left, real_inner_smul_left]
  have q4 : ⟪b, f⟫ = ⟪f, f⟫ + 1 / 4 * ⟪Z f, f⟫ - h / 2 * ⟪a, f⟫ := by
    rw [hb, inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  rw [q1, q2, q3, q4]; ring

theorem Gs_pair (S : Chain p Eb n H J W Z P C C' h) (g : E) : Gs J W (g, (h / 2) • g) = ⟪mid J W h g, g⟫ := by
  rw [mid_form]
  simp only [Gs]
  rw [map_smul, real_inner_smul_left, real_inner_smul_right, S.sJ, S.sW]; ring

/-- `thm:control`(i): the second moments `J` of `x` and `W` of `v` are preserved. -/
theorem balance (S : Chain p Eb n H J W Z P C C' h) (z : E × E) :
    Op p (fun b => T (H + Eb b) P h) (Gs J W) z = Gs J W z - add p n C' h (dir P h z) := by
  obtain ⟨f, hf⟩ : ∃ f, f = dir P h z := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = T H P h z := ⟨_, rfl⟩
  have k : ∀ b, p b * Gs J W (T (H + Eb b) P h z) = p b * Gs J W y - 2 * h *
      (⟪p b • Eb b f, J y.1⟫ + h / 2 * ⟪p b • Eb b f, W y.2⟫) +
      h ^ 2 * (p b * ⟪mid J W h (Eb b f), Eb b f⟫) := fun b => by
    obtain ⟨g, hg⟩ : ∃ g, g = Eb b f := ⟨_, rfl⟩
    rw [T_add, ← hf, ← hy, ← hg, ← S.Gs_pair]
    obtain ⟨y1, y2⟩ := y
    simp only [Gs, Prod.smul_mk, Prod.mk_sub_mk, map_sub, map_smul, inner_sub_left, inner_sub_right, real_inner_smul_left,
        real_inner_smul_right]
    rw [← S.sJ y1 g, ← S.sW y2 g, real_inner_comm g (J y1), real_inner_comm g (W y2)]
    ring
  rw [Op, sum_congr rfl fun b _ => k b, sum_add_distrib, sum_sub_distrib, ← sum_mul, S.p1, ← mul_sum, sum_add_distrib,
      ← mul_sum, ← mul_sum,
    ← sum_inner, ← sum_inner, S.Em, inner_zero_left, inner_zero_left, hy, S.exact, ← hf, S.cov]
  ring

theorem Gs_nonneg (S : Chain p Eb n H J W Z P C C' h) (z : E × E) : 0 ≤ Gs J W z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [Gs]
  · exact (S.Gs_pos hz).le

theorem add_nonneg (S : Chain p Eb n H J W Z P C C' h) (f : E) : 0 ≤ add p n C' h f :=
  _root_.add_nonneg (mul_nonneg (sq_nonneg _) (sum_nonneg fun b _ => mul_nonneg (S.p0 b) (sq_nonneg _))) (sq_nonneg _)

theorem le1 (S : Chain p Eb n H J W Z P C C' h) (z : E × E) : Op p (fun b => T (H + Eb b) P h) (Gs J W) z ≤ Gs J W z := by
  rw [S.balance]; linarith [S.add_nonneg (dir P h z)]

theorem dir_zero (S : Chain p Eb n H J W Z P C C' h) {z : E × E} (hz : dir P h z = 0) : (h / 2) • z.1 + z.2 = 0 := by
  have := S.hP' ((h / 2) • z.1 + z.2)
  rw [← dir_apply, hz, map_zero, smul_zero, add_zero] at this
  exact this.symm

/-- If every direction receives fresh noise, two steps lose some of every second moment. -/
theorem lt2 (S : Chain p Eb n H J W Z P C C' h) (pd : ∀ f, f ≠ 0 → 0 < add p n C' h f) (z : E × E) (hz : z ≠ 0) :
    Op p (fun b => T (H + Eb b) P h) (Op p (fun b => T (H + Eb b) P h) (Gs J W)) z < Gs J W z := by
  have a1 : Op p (fun b => T (H + Eb b) P h) (Op p (fun b => T (H + Eb b) P h) (Gs J W)) z =
      Gs J W z - add p n C' h (dir P h z) - ∑ b, p b * add p n C' h (dir P h (T (H + Eb b) P h z)) := by
    rw [← S.balance]
    have : Op p (fun b => T (H + Eb b) P h) (Gs J W) = fun z => Gs J W z - add p n C' h (dir P h z) := funext S.balance
    rw [this]
    have h2 := S.balance z
    simp only [Op, mul_sub, sum_sub_distrib] at h2 ⊢
    linarith
  have n1 := S.add_nonneg (dir P h z)
  have n2 : 0 ≤ ∑ b, p b * add p n C' h (dir P h (T (H + Eb b) P h z)) := sum_nonneg fun b _ => mul_nonneg (S.p0 b)
      (S.add_nonneg _)
  rw [a1]
  refine lt_of_le_of_ne (by linarith) fun eq => hz ?_
  have f0 : dir P h z = 0 := by
    by_contra hf
    linarith [pd _ hf]
  have e0 := S.dir_zero f0
  have k : ∀ b, T (H + Eb b) P h z = (z.1, (h / 2) • z.1) := fun b => by
    rw [T_apply, f0, e0]; simp
  have f1 : dir P h (z.1, (h / 2) • z.1) = 0 := by
    by_contra hf
    have := pd _ hf
    have : ∑ b, p b * add p n C' h (dir P h (T (H + Eb b) P h z)) = add p n C' h (dir P h (z.1, (h / 2) • z.1)) := by
      simp only [k]; rw [← sum_mul, S.p1, one_mul]
    linarith
  have e1 := S.dir_zero f1
  have z1 : z.1 = 0 := by
    have : h • z.1 = 0 := by rw [← e1]; module
    exact (smul_eq_zero.mp this).resolve_left S.h0.ne'
  have z2 : z.2 = 0 := by rwa [z1, smul_zero, zero_add] at e0
  exact Prod.ext z1 z2

end Chain

/-! ### The law of the chain -/

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- One step with the sum of the centered midpoints as third component. `M` is the curvature of the batch, `e` its score error
at the center, and `ξ` a standard Gaussian vector for the refresh. -/
noncomputable def stp (M P C : E →L[ℝ] E) (m : E) (h : ℝ) (e : E) (w : ((E × E) × E) × E) : (E × E) × E :=
  let y := w.1.1.1 + (h / 2) • w.1.1.2
  let v := ((2 : ℝ) • P w.1.1.2 - w.1.1.2) + P (h • (-M (y - m) + e) + C w.2)
  ((y + (h / 2) • v, v), w.1.2 + (y - m))

/-- The laws of the run. -/
noncomputable def law (p : B → ℝ) (M : B → E →L[ℝ] E) (P C : E →L[ℝ] E) (m : E) (h : ℝ) (n : B → E) (X : Measure ((E × E) × E))
    (k : ℕ) :
    Measure ((E × E) × E) := CostLinear.law p (fun b => stp (M b) P C m h (n b)) X k

theorem stp_meas (M P C : E →L[ℝ] E) (e : E) : Measurable (stp M P C m h e) := by unfold stp; fun_prop

namespace Chain

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem step_fn (S : Chain p Eb n H J W Z P C C' h) (b : B) (z : E × E) (w : E) (x : ((E × E) × E) × E) :
    fn m z w (stp (H + Eb b) P C m h (n b) x) =
      fn m (T (H + Eb b) P h z + (w, (h / 2) • w)) w x.1 + h * ⟪dir P h z, n b⟫ + ⟪C' (dir P h z), x.2⟫ := by
  obtain ⟨⟨⟨x, v⟩, t⟩, ξ⟩ := x
  obtain ⟨f, hf⟩ : ∃ f, f = dir P h z := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = H + Eb b := ⟨_, rfl⟩
  have sM : ∀ x y, ⟪M x, y⟫ = ⟪x, M y⟫ := fun x y => by
    rw [hM]; change ⟪H x + Eb b x, y⟫ = ⟪x, H y + Eb b y⟫
    rw [inner_add_left, inner_add_right, S.sH, S.sE]
  obtain ⟨u, hu⟩ : ∃ u, u = x - m := ⟨_, rfl⟩
  have e1 : x + (h / 2) • v - m = u + (h / 2) • v := by rw [hu]; abel
  obtain ⟨v1, hv⟩ : ∃ v1, v1 = ((2 : ℝ) • P v - v) + P (h • (-M (u + (h / 2) • v) + n b) + C ξ) := ⟨_, rfl⟩
  have e2 : x + (h / 2) • v + (h / 2) • v1 - m = u + (h / 2) • v + (h / 2) • v1 := by rw [hu]; abel
  have st : stp M P C m h (n b) (((x, v), t), ξ) = ((x + (h / 2) • v + (h / 2) • v1, v1), t + (u + (h / 2) • v)) := by
    simp only [stp, e1, hv]
  have k : ⟪(h / 2) • z.1 + z.2, v1⟫ = 2 * ⟪f, v⟫ - ⟪(h / 2) • z.1 + z.2, v⟫ + h * (-⟪M f, u + (h / 2) • v⟫ + ⟪f, n b⟫) + ⟪C' f,
      ξ⟫ := by
    rw [hv]
    simp only [inner_add_right (𝕜 := ℝ) ((h / 2) • z.1 + z.2), inner_sub_right, real_inner_smul_right, ← S.sP]
    rw [← dir_apply, ← hf]
    have c1 : ⟪f, C ξ⟫ = ⟪C' f, ξ⟫ := by rw [real_inner_comm, S.adj, real_inner_comm]
    have c2 : ⟪f, h • (-M (u + (h / 2) • v) + n b) + C ξ⟫ = h * (-⟪f, M (u + (h / 2) • v)⟫ + ⟪f, n b⟫) + ⟪f, C ξ⟫ := by
      rw [inner_add_right, real_inner_smul_right, inner_add_right, inner_neg_right]
    rw [c2, c1, sM]; ring
  rw [← hM, ← hf, st, T_apply, ← hf]
  simp only [fn, lin, e2, ← hu, Prod.fst_add, Prod.snd_add]
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left, inner_add_right, real_inner_smul_right] at k ⊢
  linear_combination k

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem sum_n (S : Chain p Eb n H J W Z P C C' h) (f : E) : ∑ b, p b * ⟪f, n b⟫ = 0 := by
  have : ∑ b, p b * ⟪f, n b⟫ = ⟪f, ∑ b, p b • n b⟫ := by
    rw [inner_sum]; exact sum_congr rfl fun b _ => by rw [real_inner_smul_right]
  rw [this, S.nm, inner_zero_right]

/-- The part of the noise that depends on the batch. -/
noncomputable def rr (P : E →L[ℝ] E) (n : B → E) (h : ℝ) (b : B) : (E × E) →L[ℝ] ℝ := h • (innerSL ℝ (n b) ∘L dir P h)

/-- The chain is a random linear recursion. -/
theorem recur (S : Chain p Eb n H J W Z P C C' h) : CostLinear.Rec p (fun b => stp (H + Eb b) P C m h (n b))
    (fun b => T (H + Eb b) P h) (rr P n h)
    (C' ∘L dir P h) (CostStep.psi h) m where
  p0 := S.p0
  p1 := S.p1
  meas := fun b => stp_meas _ _ _ _
  act := fun b z w x => by rw [S.step_fn, real_inner_comm]; rfl
  r0 := fun z => by
    have e : ∀ b, p b * rr P n h b z = h * (p b * ⟪dir P h z, n b⟫) := fun b => by
      change p b * (h * ⟪n b, dir P h z⟫) = _; rw [real_inner_comm]; ring
    rw [sum_congr rfl fun b _ => e b, ← mul_sum, S.sum_n, mul_zero]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem N_eq (z : E × E) : CostLinear.N p (rr P n h) (C' ∘L dir P h) z = add p n C' h (dir P h z) := by
  have e : ∀ b, p b * rr P n h b z ^ 2 = h ^ 2 * (p b * ⟪dir P h z, n b⟫ ^ 2) := fun b => by
    change p b * (h * ⟪n b, dir P h z⟫) ^ 2 = _; rw [real_inner_comm]; ring
  rw [CostLinear.N, add, sum_congr rfl fun b _ => e b, ← mul_sum]; rfl

/-- The second moments of the target solve the recursion. -/
theorem solves (S : Chain p Eb n H J W Z P C C' h) (z : E × E) :
    Gs J W z = Op p (fun b => T (H + Eb b) P h) (Gs J W) z + CostLinear.N p (rr P n h) (C' ∘L dir P h) z := by
  rw [N_eq, S.balance]; ring

/-- `thm:control`(ii): from every start with finite second moments the second moments tend to those of the target at a geometric
rate. -/
theorem converge (S : Chain p Eb n H J W Z P C C' h) (pd : ∀ f, f ≠ 0 → 0 < add p n C' h f) {X : Measure ((E × E) × E)}
    (hX : CostLinear.Fin3 m X) :
    ∃ A γ, 0 ≤ A ∧ 0 < γ ∧ γ < 1 ∧ ∀ k z, (∫ x, lin m z x.1 ∂law p (fun b => H + Eb b) P C m h n X k) ^ 2 ≤ (A * γ ^ k) ^ 2 *
        Gs J W z ∧
      |∫ x, lin m z x.1 ^ 2 ∂law p (fun b => H + Eb b) P C m h n X k - Gs J W z| ≤ A * γ ^ k * Gs J W z :=
  S.recur.converge Gs_cont Gs_smul (fun z hz => S.Gs_pos hz) S.le1 (S.lt2 pd) S.solves (D₁ := 1) S.Gs_nonneg (fun z =>
      by rw [one_mul]) zero_le_one hX

end Chain

end RTS.CostChain
