import RTS.Cost.CostLaw.RandomRecursionAverages

/-!
# The cost of an average for a damping from the batch (paper: `thm:cost-law`)

One step is a half drift to the midpoint `y`, the kick `v' = K_b v + h (-(H + E_b) (y - m) + n_b)`, a half drift and the refresh
`v ↦ c v + s ξ`. The damping `K_b`, the error `E_b` of the curvature and the error `n_b` of the score all come from the batch
`b`. `balance` compares the second moments with the covariance `J = H⁻¹` of the target. `cost` gives the exact variance of an
average of midpoints, from every start: per step it is the variance of the score error, plus the part of the refresh, plus the
part of the random damping. -/

open Real Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace RTS.CostStep

open DampCov (Gs Step ee chi)
open DampLimit (Gs_cont Gs_smul)
open NoiseLimit (lin)
open NoiseCost (fn)
open CostLinear (Rec)
open CostDecay (Op)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {B : Type*} [Fintype B]

/-- The direction in which the kick acts on a linear function. -/
noncomputable def dir (h c : ℝ) : (E × E) →L[ℝ] E := (h / 2) • ContinuousLinearMap.fst ℝ E E + c • ContinuousLinearMap.snd ℝ E E

theorem dir_apply (h c : ℝ) (z : E × E) : dir h c z = ee h c z := rfl

/-- One step acting on linear functions of the state, for the curvature `M` and the damping `K`. -/
noncomputable def TT (M K : E →L[ℝ] E) (h c : ℝ) : (E × E) →L[ℝ] (E × E) :=
  (ContinuousLinearMap.fst ℝ E E - h • (M ∘L dir h c)).prod
    ((h / 2) • ContinuousLinearMap.fst ℝ E E + K ∘L dir h c - (h ^ 2 / 2) • (M ∘L dir h c))

theorem TT_apply (M K : E →L[ℝ] E) (h c : ℝ) (z : E × E) : TT M K h c z = DampCov.T M h c K z := rfl

/-- The midpoint along `w` as a linear function of the state. -/
noncomputable def psi (h : ℝ) : E →L[ℝ] (E × E) := (ContinuousLinearMap.id ℝ E).prod ((h / 2) • ContinuousLinearMap.id ℝ E)

theorem psi_apply (h : ℝ) (w : E) : psi h w = (w, (h / 2) • w) := rfl

/-- The point `x + o (h/2) v` along `w`: the position for `o = 0` and the midpoint for `o = 1`. -/
noncomputable def obs (o h : ℝ) : E →L[ℝ] (E × E) := (ContinuousLinearMap.id ℝ E).prod ((o *
    (h / 2)) • ContinuousLinearMap.id ℝ E)

theorem obs_apply (o h : ℝ) (w : E) : obs o h w = (w, (o * (h / 2)) • w) := rfl

/-- One step of the chain with the sum of the centered points `x + o (h/2) v`. `M` is the curvature, `K` the damping, `e` the
score error at the center. -/
noncomputable def stp (o : ℝ) (M K : E →L[ℝ] E) (m : E) (h c s : ℝ) (e : E) (w : ((E × E) × E) × E) : (E × E) × E :=
  (NoiseLimit.stp M m h c s K e (w.1.1, w.2), w.1.2 + (w.1.1.1 + (o * (h / 2)) • w.1.1.2 - m))

/-- The data of a step. The mean damping is `A`, `J = H⁻¹` and `V = (1 - Q/4)⁻¹` with `Q = 2 (1 - A) + h² H`. -/
structure Data (p : B → ℝ) (K Eb : B → E →L[ℝ] E) (n : B → E) (A H J V : E →L[ℝ] E)
    (h c s q : ℝ) : Prop extends Step p K A H J V h c s q where
  Em : ∀ e, ∑ b, p b • Eb b e = 0
  sE : ∀ b x y, ⟪Eb b x, y⟫ = ⟪x, Eb b y⟫
  nm : ∑ b, p b • n b = 0

/-- What the damping removes along `e`, less what the spread of the damping and of the curvature adds. -/
noncomputable def loss (p : B → ℝ) (K Eb : B → E →L[ℝ] E) (A J V : E →L[ℝ] E) (h : ℝ) (e : E) : ℝ :=
  2 * ⟪e - A e, e⟫ - ∑ b, p b * Gs J V (h • Eb b e, K b e - A e - (h ^ 2 / 2) • Eb b e)

/-- The part of the noise that depends on the batch. -/
noncomputable def rr (n : B → E) (h c : ℝ) (b : B) : (E × E) →L[ℝ] ℝ := h • (innerSL ℝ (n b) ∘L dir h c)

theorem rr_apply (n : B → E) (h c : ℝ) (b : B) (z : E × E) : rr n h c b z = h * ⟪n b, ee h c z⟫ := rfl

/-- The coefficients of the refresh. -/
noncomputable def cc (s : ℝ) : (E × E) →L[ℝ] E := s • ContinuousLinearMap.snd ℝ E E

theorem cc_apply (s : ℝ) (z : E × E) : cc s z = s • z.2 := rfl

variable {p : B → ℝ} {K Eb : B → E →L[ℝ] E} {n : B → E} {A H J V : E →L[ℝ] E} {h c s q o : ℝ} {m : E}

namespace Data

theorem zeroCurv (S : Step p K A H J V h c s q) (nm : ∑ b, p b • n b = 0) : Data p K (fun _ => 0) n A H J V h c s q :=
  { S with Em := fun e => by simp, sE := fun b x y => by simp, nm := nm }

/-- One step acts on a linear function of the state and the running sum. -/
theorem act (S : Data p K Eb n A H J V h c s q) (b : B) (z : E × E) (w : E) (x : ((E × E) × E) × E) :
    fn m z w (stp o (H + Eb b) (K b) m h c s (n b) x) =
      fn m (TT (H + Eb b) (K b) h c z + obs o h w) w x.1 + rr n h c b z + ⟪cc s z, x.2⟫ := by
  obtain ⟨⟨⟨x, v⟩, t⟩, ξ⟩ := x
  obtain ⟨M, hM⟩ : ∃ M, M = H + Eb b := ⟨_, rfl⟩
  have sM : ∀ x y, ⟪M x, y⟫ = ⟪x, M y⟫ := fun x y => by
    rw [hM]; change ⟪H x + Eb b x, y⟫ = ⟪x, H y + Eb b y⟫
    rw [inner_add_left, inner_add_right, S.sH, S.sE]
  obtain ⟨u, hu⟩ : ∃ u, u = x - m := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = ee h c z := ⟨_, rfl⟩
  have e1 : x + (h / 2) • v - m = u + (h / 2) • v := by rw [hu]; abel
  have e3 : x + (o * (h / 2)) • v - m = u + (o * (h / 2)) • v := by rw [hu]; abel
  obtain ⟨v1, hv⟩ : ∃ v1, v1 = K b v + h • (-M (u + (h / 2) • v) + n b) := ⟨_, rfl⟩
  have e2 : x + (h / 2) • v + (h / 2) • v1 - m = u + (h / 2) • v + (h / 2) • v1 := by rw [hu]; abel
  have st : stp o M (K b) m h c s (n b) (((x, v), t), ξ) = ((x + (h / 2) • v + (h / 2) • v1, c • v1 + s • ξ), t +
      (u + (o * (h / 2)) • v)) := by
    simp only [stp, NoiseLimit.stp, e1, e3, hv]
  have k : ⟪e, v1⟫ = ⟪K b e, v⟫ + h * (-⟪M e, u + (h / 2) • v⟫ + ⟪n b, e⟫) := by
    rw [hv]
    simp only [inner_add_right, real_inner_smul_right, inner_neg_right, ← S.sK, ← sM]
    rw [real_inner_comm (n b) e]
  have k2 : h / 2 * ⟪z.1, v1⟫ + c * ⟪z.2, v1⟫ = ⟪e, v1⟫ := by
    rw [he, ee, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  rw [← hM, st, TT_apply, rr_apply, cc_apply, obs_apply]
  simp only [fn, lin, e2, ← hu, DampCov.T, ← he, Prod.fst_add, Prod.snd_add]
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left, inner_add_right, real_inner_smul_right] at k k2 ⊢
  linear_combination k2 + k

theorem sum_n (S : Data p K Eb n A H J V h c s q) (e : E) : ∑ b, p b * ⟪n b, e⟫ = 0 := by
  have : ∑ b, p b * ⟪n b, e⟫ = ⟪∑ b, p b • n b, e⟫ := by
    rw [sum_inner]; exact sum_congr rfl fun b _ => by rw [real_inner_smul_left]
  rw [this, S.nm, inner_zero_left]

/-- The chain is a random linear recursion. -/
theorem recur [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (S : Data p K Eb n A H J V h c s q) :
    Rec p (fun b => stp o (H + Eb b) (K b) m h c s (n b)) (fun b => TT (H + Eb b) (K b) h c) (rr n h c) (cc s) (obs o h) m where
  p0 := S.p0
  p1 := S.p1
  meas := fun b => by unfold stp NoiseLimit.stp; fun_prop
  act := fun b z w x => S.act b z w x
  r0 := fun z => by
    have e : ∀ b, p b * rr n h c b z = h * (p b * ⟪n b, ee h c z⟫) := fun b => by rw [rr_apply]; ring
    rw [sum_congr rfl fun b _ => e b, ← mul_sum, S.sum_n, mul_zero]

/-! ### Comparison with the covariance of the target -/

theorem dev (S : Data p K Eb n A H J V h c s q) (z : E × E) (b : B) : TT (H + Eb b) (K b) h c z =
    TT H A h c z + (-(h • Eb b (ee h c z)), K b (ee h c z) - A (ee h c z) - (h ^ 2 / 2) • Eb b (ee h c z)) := by
  obtain ⟨e, he⟩ : ∃ e, e = ee h c z := ⟨_, rfl⟩
  have e1 : (H + Eb b) e = H e + Eb b e := rfl
  rw [TT_apply, TT_apply]
  simp only [DampCov.T, ← he, e1]
  refine Prod.ext ?_ ?_
  · change _ = z.1 - h • H e + -(h • Eb b e); module
  · change _ = (h / 2) • z.1 + A e - (h ^ 2 / 2) • H e + (K b e - A e - (h ^ 2 / 2) • Eb b e); module

theorem dev_mean (S : Data p K Eb n A H J V h c s q) (e : E) :
    ∑ b, p b • ((-(h • Eb b e), K b e - A e - (h ^ 2 / 2) • Eb b e) : E × E) = 0 := by
  have a : ∑ b, p b • Eb b e = 0 := S.Em e
  have a1 : ∀ r : ℝ, ∑ b, p b • r • Eb b e = 0 := fun r => by
    rw [sum_congr rfl fun b _ => smul_comm (p b) r (Eb b e), ← smul_sum, a, smul_zero]
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_sum]
    simp only [Prod.smul_mk, smul_neg, sum_neg_distrib]
    rw [a1]; simp
  · rw [Prod.snd_sum]
    simp only [Prod.smul_mk, smul_sub, sum_sub_distrib]
    rw [a1, S.mean, ← sum_smul, S.p1, one_smul]; simp

/-- **The comparison with the target.** -/
theorem balance (S : Data p K Eb n A H J V h c s q) (z : E × E) : Op p (fun b => TT (H + Eb b) (K b) h c) (Gs J V) z =
    Gs J V z - loss p K Eb A J V h (ee h c z) - s ^ 2 * ⟪z.2, V z.2⟫ := by
  obtain ⟨e, he⟩ : ∃ e, e = ee h c z := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = TT H A h c z := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : B → E × E, d = fun b => (-(h • Eb b e), K b e - A e - (h ^ 2 / 2) • Eb b e) := ⟨_, rfl⟩
  have dm : ∑ b, p b • d b = 0 := by rw [hd]; exact S.dev_mean e
  have hT : ∀ b, TT (H + Eb b) (K b) h c z = y + d b := fun b => by rw [hy, hd, he]; exact S.dev z b
  have pol : ∀ b, p b * Gs J V (y + d b) = p b * Gs J V y + 2 * (⟪(p b • d b).1, J y.1⟫ + ⟪(p b • d b).2, V y.2⟫) + p b *
      Gs J V (d b) := fun b => by
    simp only [Gs, Prod.fst_add, Prod.snd_add, map_add, inner_add_left, inner_add_right, Prod.smul_fst, Prod.smul_snd,
        real_inner_smul_left]
    rw [← S.toStep.sJ y.1 (d b).1, ← S.toStep.sV y.2 (d b).2, real_inner_comm (d b).1 (J y.1), real_inner_comm (d b).2 (V y.2)];
        ring
  have ex := S.toStep.exact z
  rw [← TT_apply, ← hy, ← he] at ex
  have dG : ∀ b, Gs J V (d b) = Gs J V (h • Eb b e, K b e - A e - (h ^ 2 / 2) • Eb b e) := fun b => by
    rw [hd]; simp [Gs]
  simp only [Op, hT, pol]
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul, S.p1, ← mul_sum, sum_add_distrib, ← sum_inner, ← sum_inner, ← Prod.fst_sum,
      ← Prod.snd_sum,
    dm, Prod.fst_zero, Prod.snd_zero, inner_zero_left, inner_zero_left, ex, ← he, loss]
  simp only [dG]; ring

theorem V0 (S : Data p K Eb n A H J V h c s q) (x : E) : 0 ≤ ⟪x, V x⟫ := (sq_nonneg _).trans (S.toStep.V_ge x)

theorem le1 (S : Data p K Eb n A H J V h c s q) (l0 : ∀ e, 0 ≤ loss p K Eb A J V h e) (z : E × E) :
    Op p (fun b => TT (H + Eb b) (K b) h c) (Gs J V) z ≤ Gs J V z := by
  rw [S.balance]; linarith [l0 (ee h c z), mul_nonneg (sq_nonneg s) (S.V0 z.2)]

/-- Two steps in terms of the losses. -/
theorem two (S : Data p K Eb n A H J V h c s q) (z : E × E) :
    Op p (fun b => TT (H + Eb b) (K b) h c) (Op p (fun b => TT (H + Eb b) (K b) h c) (Gs J V)) z =
      Gs J V z - (loss p K Eb A J V h (ee h c z) + s ^ 2 * ⟪z.2, V z.2⟫) -
        ∑ b, p b * (loss p K Eb A J V h (ee h c (TT (H + Eb b) (K b) h c z)) +
          s ^ 2 * ⟪(TT (H + Eb b) (K b) h c z).2, V (TT (H + Eb b) (K b) h c z).2⟫) := by
  have b := S.balance z
  have : Op p (fun b => TT (H + Eb b) (K b) h c) (Gs J V) = fun z => Gs J V z -
      (loss p K Eb A J V h (ee h c z) + s ^ 2 * ⟪z.2, V z.2⟫) :=
    funext fun z => by rw [S.balance]; ring
  rw [this]
  simp only [Op, mul_sub, sum_sub_distrib] at b ⊢
  rw [b]; ring

/-- Two steps lose some of every second moment, if there is a refresh. -/
theorem lt_refresh (S : Data p K Eb n A H J V h c s q) (l0 : ∀ e, 0 ≤ loss p K Eb A J V h e) (s0 : s ≠ 0) (z : E × E)
    (hz : z ≠ 0) :
    Op p (fun b => TT (H + Eb b) (K b) h c) (Op p (fun b => TT (H + Eb b) (K b) h c) (Gs J V)) z < Gs J V z := by
  have s2 : 0 < s ^ 2 := by positivity
  rw [S.two]
  obtain ⟨y, hy⟩ : ∃ y : B → E × E, y = fun b => TT (H + Eb b) (K b) h c z := ⟨_, rfl⟩
  have y1 : ∀ b, TT (H + Eb b) (K b) h c z = y b := fun b => by rw [hy]
  simp only [y1]
  have n1 := l0 (ee h c z)
  have n2 := mul_nonneg s2.le (S.V0 z.2)
  have t0 : ∀ b, 0 ≤ p b * (loss p K Eb A J V h (ee h c (y b)) + s ^ 2 * ⟪(y b).2, V (y b).2⟫) := fun b =>
    mul_nonneg (S.p0 b) (add_nonneg (l0 _) (mul_nonneg s2.le (S.V0 _)))
  have n3 := sum_nonneg fun b (_ : b ∈ univ) => t0 b
  refine lt_of_le_of_ne (by linarith) fun eq => hz ?_
  have nz : ∀ x : E, ⟪x, V x⟫ = 0 → x = 0 := fun x hx => by
    have := S.toStep.V_ge x
    rw [hx] at this
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm this (sq_nonneg _)))
  have z2 : z.2 = 0 := nz _ ((mul_eq_zero.mp (le_antisymm (by linarith) n2)).resolve_left s2.ne')
  have all : ∀ b, p b • (y b).2 = 0 := fun b => by
    have := (sum_eq_zero_iff_of_nonneg fun b _ => t0 b).mp (le_antisymm (by linarith) n3) b (mem_univ b)
    rcases mul_eq_zero.mp this with k | k
    · rw [k, zero_smul]
    · have a1 := l0 (ee h c (y b))
      have a2 := mul_nonneg s2.le (S.V0 (y b).2)
      rw [nz _ ((mul_eq_zero.mp (le_antisymm (by linarith) a2)).resolve_left s2.ne'), smul_zero]
  have av : (TT H A h c z).2 = 0 := by
    have k : ∑ b, p b • y b = TT H A h c z := by
      have : ∀ b, p b • y b = p b • TT H A h c z +
          p b • ((-(h • Eb b (ee h c z)), K b (ee h c z) - A (ee h c z) - (h ^ 2 / 2) • Eb b (ee h c z)) : E × E) := fun b => by
        rw [← smul_add, ← S.dev z b, y1]
      rw [sum_congr rfl fun b _ => this b, sum_add_distrib, S.dev_mean, add_zero, ← sum_smul, S.p1, one_smul]
    rw [← k, Prod.snd_sum]; exact sum_eq_zero fun b _ => by rw [Prod.smul_snd]; exact all b
  have e0 : ee h c z = (h / 2) • z.1 := by rw [ee, z2, smul_zero, add_zero]
  rw [TT_apply] at av
  simp only [DampCov.T] at av
  obtain ⟨e, he⟩ : ∃ e, e = ee h c z := ⟨_, rfl⟩
  rw [← e0, ← he] at av
  have k1 := S.hV' e
  have k2 : e - (1 / 4 : ℝ) • ((2 : ℝ) • (e - A e) + h ^ 2 • H e) = 0 := by
    rw [show e - (1 / 4 : ℝ) • ((2 : ℝ) • (e - A e) + h ^ 2 • H e) = (1 / 2 : ℝ) • (e + A e -
        (h ^ 2 / 2) • H e) by module, av, smul_zero]
  rw [k2, map_zero] at k1
  have a0 : z.1 = 0 := by
    rw [he, e0] at k1
    exact (smul_eq_zero.mp k1.symm).resolve_left (half_pos S.h0).ne'
  exact Prod.ext a0 z2

/-- Two steps lose some of every second moment, if the damping loses something in every direction. -/
theorem lt_noise (S : Data p K Eb n A H J V h c s q) (c0 : 0 < c) (pd : ∀ e, e ≠ 0 → 0 < loss p K Eb A J V h e) (z : E × E)
    (hz : z ≠ 0) :
    Op p (fun b => TT (H + Eb b) (K b) h c) (Op p (fun b => TT (H + Eb b) (K b) h c) (Gs J V)) z < Gs J V z := by
  have l0 : ∀ e, 0 ≤ loss p K Eb A J V h e := fun e => by
    rcases eq_or_ne e 0 with rfl | he
    · simp [loss, Gs]
    · exact (pd e he).le
  rw [S.two]
  have n1 := l0 (ee h c z)
  have n2 := mul_nonneg (sq_nonneg s) (S.V0 z.2)
  have t0 : ∀ b, 0 ≤ p b * (loss p K Eb A J V h (ee h c (TT (H + Eb b) (K b) h c z)) +
      s ^ 2 * ⟪(TT (H + Eb b) (K b) h c z).2, V (TT (H + Eb b) (K b) h c z).2⟫) := fun b =>
    mul_nonneg (S.p0 b) (add_nonneg (l0 _) (mul_nonneg (sq_nonneg s) (S.V0 _)))
  have n3 := sum_nonneg fun b (_ : b ∈ univ) => t0 b
  refine lt_of_le_of_ne (by linarith) fun eq => hz ?_
  have e0 : ee h c z = 0 := by
    by_contra he; linarith [pd _ he]
  have k : ∀ b, TT (H + Eb b) (K b) h c z = (z.1, (h / 2) • z.1) := fun b => by
    rw [TT_apply]; simp [DampCov.T, e0]
  have f1 : ee h c (z.1, (h / 2) • z.1) = 0 := by
    by_contra he
    have p1 := pd _ he
    have : ∑ b, p b * (loss p K Eb A J V h (ee h c (TT (H + Eb b) (K b) h c z)) +
        s ^ 2 * ⟪(TT (H + Eb b) (K b) h c z).2, V (TT (H + Eb b) (K b) h c z).2⟫) =
        loss p K Eb A J V h (ee h c (z.1, (h / 2) • z.1)) + s ^ 2 * ⟪(h / 2) • z.1, V ((h / 2) • z.1)⟫ := by
      simp only [k]; rw [← sum_mul, S.p1, one_mul]
    have := mul_nonneg (sq_nonneg s) (S.V0 ((h / 2) • z.1))
    linarith
  have z1 : z.1 = 0 := by
    have : ((h / 2) * (1 + c)) • z.1 = 0 := by rw [← f1]; simp only [ee]; module
    exact (smul_eq_zero.mp this).resolve_left (mul_pos (half_pos S.h0) (by linarith)).ne'
  have z2 : z.2 = 0 := by
    rw [ee, z1, smul_zero, zero_add] at e0
    exact (smul_eq_zero.mp e0).resolve_left c0.ne'
  exact Prod.ext z1 z2

/-! ### The limit of the second moments -/

/-- The variance of the score error of one kick along `e`. -/
noncomputable def nu (p : B → ℝ) (n : B → E) (h : ℝ) (e : E) : ℝ := ∑ b, p b * (h * ⟪e, n b⟫) ^ 2

theorem N_eq (z : E × E) : CostLinear.N p (rr n h c) (cc s) z = nu p n h (ee h c z) + s ^ 2 * ‖z.2‖ ^ 2 := by
  simp only [CostLinear.N, nu, rr_apply, cc_apply, norm_smul, mul_pow, norm_eq_abs, sq_abs, real_inner_comm]

theorem norm_mean_le (p0 : ∀ b, 0 ≤ p b) (p1 : ∑ b, p b = 1) (x : B → E) : ‖∑ b, p b • x b‖ ^ 2 ≤ ∑ b, p b * ‖x b‖ ^ 2 := by
  obtain ⟨y, hy⟩ : ∃ y, y = ∑ b, p b • x b := ⟨_, rfl⟩
  have k : ∀ b, 2 * ⟪p b • x b, y⟫ - p b * ‖y‖ ^ 2 ≤ p b * ‖x b‖ ^ 2 := fun b => by
    have := mul_nonneg (p0 b) (sq_nonneg ‖x b - y‖)
    rw [norm_sub_sq_real] at this
    rw [real_inner_smul_left]; linarith
  have := sum_le_sum fun b (_ : b ∈ univ) => k b
  rw [sum_sub_distrib, ← mul_sum, ← sum_mul, p1, ← sum_inner, ← hy, real_inner_self_eq_norm_sq] at this
  rw [← hy]; linarith

/-- Two successive velocities control the direction of the kick (compare `CutSharp.kick_le`, where the curvature has no error).
-/
theorem kick (S : Data p K Eb n A H J V h c s q) (c0 : 0 ≤ c) (z : E × E) : 4 * (1 - q / 4) ^ 2 * ‖ee h c z‖ ^ 2 ≤
    (1 + c) * (Op p (fun b => TT (H + Eb b) (K b) h c) (fun z => ‖z.2‖ ^ 2) z + c * ‖z.2‖ ^ 2) := by
  obtain ⟨e, he⟩ : ∃ e, e = ee h c z := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = e - (1 / 4 : ℝ) • ((2 : ℝ) • (e - A e) + h ^ 2 • H e) := ⟨_, rfl⟩
  have r : 0 < 1 - q / 4 := by linarith [S.q4]
  have a1 : (1 - q / 4) * ‖e‖ ≤ ‖P‖ := by
    have i : ⟪P, e⟫ = ‖e‖ ^ 2 - 1 / 4 * (2 * ⟪e - A e, e⟫ + h ^ 2 * ⟪H e, e⟫) := by
      rw [hP, inner_sub_left, real_inner_smul_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq]
    have k := S.Qq e
    have u := real_inner_le_norm P e
    rcases (norm_nonneg e).eq_or_lt with z0 | z0
    · rw [← z0, mul_zero]; exact norm_nonneg _
    · refine le_of_mul_le_mul_right ?_ z0
      calc _ = (1 - q / 4) * ‖e‖ ^ 2 := by ring
        _ ≤ ⟪P, e⟫ := by rw [i]; linarith
        _ ≤ _ := u
  obtain ⟨y, hy⟩ : ∃ y : B → E × E, y = fun b => TT (H + Eb b) (K b) h c z := ⟨_, rfl⟩
  have y1 : ∀ b, TT (H + Eb b) (K b) h c z = y b := fun b => by rw [hy]
  have a2 : ∑ b, p b • ((y b).2 + c • z.2) = (2 : ℝ) • P := by
    have k : ∑ b, p b • y b = TT H A h c z := by
      have : ∀ b, p b • y b = p b • TT H A h c z +
          p b • ((-(h • Eb b (ee h c z)), K b (ee h c z) - A (ee h c z) - (h ^ 2 / 2) • Eb b (ee h c z)) : E × E) := fun b => by
        rw [← smul_add, ← S.dev z b, y1]
      rw [sum_congr rfl fun b _ => this b, sum_add_distrib, S.dev_mean, add_zero, ← sum_smul, S.p1, one_smul]
    have k2 : ∑ b, p b • (y b).2 = (TT H A h c z).2 := by
      rw [← k, Prod.snd_sum]
      exact sum_congr rfl fun b _ => by rw [Prod.smul_snd]
    simp only [smul_add, sum_add_distrib, ← sum_smul, S.p1, one_smul, k2]
    rw [TT_apply, hP]
    simp only [DampCov.T, ← he]
    have : (h / 2) • z.1 = e - c • z.2 := by rw [he, ee]; abel
    rw [this]; module
  have a3 := norm_mean_le S.p0 S.p1 fun b => (y b).2 + c • z.2
  rw [a2, norm_smul, mul_pow, norm_eq_abs, sq_abs] at a3
  have a4 : ∀ b, p b * ‖(y b).2 + c • z.2‖ ^ 2 ≤ (1 + c) * (p b * ‖(y b).2‖ ^ 2 + p b * (c * ‖z.2‖ ^ 2)) := fun b => by
    have := mul_nonneg (S.p0 b) (mul_nonneg c0 (sq_nonneg ‖(y b).2 - z.2‖))
    rw [norm_sub_sq_real] at this
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, norm_eq_abs, sq_abs]
    linarith
  have a5 := sum_le_sum fun b (_ : b ∈ univ) => a4 b
  rw [← mul_sum, sum_add_distrib, ← sum_mul, S.p1, one_mul] at a5
  simp only [Op, y1]
  rw [← he]
  calc _ = 2 ^ 2 * ((1 - q / 4) * ‖e‖) ^ 2 := by ring
    _ ≤ 2 ^ 2 * ‖P‖ ^ 2 := by gcongr
    _ ≤ _ := a3.trans a5

/-- **The limit of the second moments** exists. The damping compensates the noise of the score up to the factor `a` and the
amount `L`, and the refresh removes the amount `L` (compare `CutSharp.lost_moments`). `a'` gives a bound from below. -/
theorem limit [FiniteDimensional ℝ E] (S : Data p K Eb n A H J V h c s q) (c0 : 0 ≤ c) (l0 : ∀ e, 0 ≤ loss p K Eb A J V h e)
    (lt : ∀ z, z ≠ 0 → Op p (fun b => TT (H + Eb b) (K b) h c) (Op p (fun b => TT (H + Eb b) (K b) h c) (Gs J V)) z < Gs J V z) :
    ∃ Γ : E × E → ℝ, (∀ z, Γ z = Op p (fun b => TT (H + Eb b) (K b) h c) Γ z + CostLinear.N p (rr n h c) (cc s) z) ∧
        (∀ z, 0 ≤ Γ z) ∧
      (∃ D, 0 ≤ D ∧ ∀ z, Γ z ≤ D * Gs J V z) ∧
      (∀ a L, 1 ≤ a → 0 ≤ L → (∀ e, nu p n h e ≤ a * loss p K Eb A J V h e + L * ‖e‖ ^ 2) →
        L * (1 + c) ≤ 4 * (1 - q / 4) ^ 2 * (1 - c) * (a - 1) → ∀ z, Γ z ≤ a * Gs J V z) ∧
      ∀ a, 0 ≤ a → a ≤ 1 - q / 4 → (∀ e, a * loss p K Eb A J V h e ≤ nu p n h e) → ∀ z, a * Gs J V z ≤ Γ z := by
  have G0 := S.toStep.Gs_nonneg
  have r : 0 < 1 - q / 4 := by linarith [S.q4]
  obtain ⟨⟨D, D0, hD⟩, -⟩ := CostDecay.quad (F := CostLinear.N p (rr n h c) (cc s))
      (G := Gs J V) CostLinear.N_cont CostLinear.N_smul
    Gs_cont Gs_smul fun z hz => S.toStep.Gs_pos hz
  obtain ⟨Γ, g1, g2, g3, g4, g5⟩ := CostDecay.fixed (p := p) (T := fun b => TT (H + Eb b) (K b) h c)
      (G := Gs J V) S.p0 Gs_cont Gs_smul
    (fun z hz => S.toStep.Gs_pos hz) (S.le1 l0) lt (N := CostLinear.N p (rr n h c) (cc s)) (CostLinear.N_nonneg S.p0) D0
    fun z => (le_abs_self _).trans (hD z)
  refine ⟨Γ, g1, g2, g3, fun a L a1 L0 ha hL z => ?_, fun a a0 a1 ha => g5 _ ⟨a, a0, fun z => le_rfl⟩ fun z => ?_⟩
  · have c1 : 0 < 1 + c := by linarith
    obtain ⟨κ, hκ⟩ : ∃ κ, κ = L * (1 + c) / (4 * (1 - q / 4) ^ 2) := ⟨_, rfl⟩
    have κ0 : 0 ≤ κ := by rw [hκ]; positivity
    have κe : κ * (4 * (1 - q / 4) ^ 2) = L * (1 + c) := by rw [hκ]; exact div_mul_cancel₀ _ (by positivity)
    have κ1 : κ * (1 + c) ≤ (a - 1) * s ^ 2 := by
      have p4 : 0 < 4 * (1 - q / 4) ^ 2 := by positivity
      refine le_of_mul_le_mul_left ?_ p4
      have s2 : s ^ 2 = (1 - c) * (1 + c) := by linarith [S.cs1]
      calc _ = κ * (4 * (1 - q / 4) ^ 2) * (1 + c) := by ring
        _ = L * (1 + c) * (1 + c) := by rw [κe]
        _ ≤ 4 * (1 - q / 4) ^ 2 * (1 - c) * (a - 1) * (1 + c) := mul_le_mul_of_nonneg_right hL c1.le
        _ = _ := by rw [s2]; ring
    have κ2 : κ ≤ a := by
      have s1 : s ^ 2 ≤ 1 := by linarith [S.cs1, sq_nonneg c]
      have := mul_le_mul_of_nonneg_left s1 (by linarith : 0 ≤ a - 1)
      linarith [mul_nonneg κ0 c0]
    have ge2 : ∀ z : E × E, ‖z.2‖ ^ 2 ≤ Gs J V z := fun z => by
      have a := G0 (z.1, 0)
      have b := S.toStep.V_ge z.2
      simp only [Gs, inner_zero_left, add_zero] at a ⊢
      linarith
    have main := g4 (fun z => a * Gs J V z - κ * ‖z.2‖ ^ 2) (fun z => by
      have := mul_le_mul κ2 (ge2 z) (sq_nonneg _) (by linarith : 0 ≤ a)
      linarith) (fun z => by
      obtain ⟨T, hT⟩ : ∃ T : B → (E × E) →L[ℝ] (E × E), T = fun b => TT (H + Eb b) (K b) h c := ⟨_, rfl⟩
      have b1 := S.balance z
      have b2 := S.kick c0 z
      rw [← hT] at b1 b2 ⊢
      have e1 : Op p T (fun z => a * Gs J V z - κ * ‖z.2‖ ^ 2) z = a * Op p T (Gs J V) z - κ * Op p T (fun z => ‖z.2‖ ^ 2) z :=
          by
        simp only [Op]; rw [mul_sum, mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun b _ => by ring
      have k2 := ha (ee h c z)
      have k3 : L * ‖ee h c z‖ ^ 2 ≤ κ * (Op p T (fun z => ‖z.2‖ ^ 2) z + c * ‖z.2‖ ^ 2) := by
        have k := mul_le_mul_of_nonneg_left b2 κ0
        refine le_of_mul_le_mul_right ?_ c1
        calc _ = L * (1 + c) * ‖ee h c z‖ ^ 2 := by ring
          _ = κ * (4 * (1 - q / 4) ^ 2 * ‖ee h c z‖ ^ 2) := by rw [← κe]; ring
          _ ≤ _ := k
          _ = _ := by ring
      have k4 := mul_le_mul_of_nonneg_left (S.toStep.V_ge z.2) (mul_nonneg (by linarith : 0 ≤ a) (sq_nonneg s))
      have k5 := mul_le_mul_of_nonneg_right κ1 (sq_nonneg ‖z.2‖)
      rw [e1, b1, N_eq]
      linarith) z
    have : 0 ≤ κ * ‖z.2‖ ^ 2 := by positivity
    exact main.trans (by linarith)
  · rw [CostDecay.Op_mul, S.balance, N_eq]
    have k1 := ha (ee h c z)
    have k2 : a * (s ^ 2 * ⟪z.2, V z.2⟫) ≤ s ^ 2 * ‖z.2‖ ^ 2 := by
      have a1 := mul_le_mul_of_nonneg_right a1 (S.V0 z.2)
      have a2 := mul_le_mul_of_nonneg_left (a1.trans (S.toStep.V_le z.2)) (sq_nonneg s)
      linarith
    linarith

/-- The loss without an error of the curvature. -/
theorem loss_zero (e : E) : loss p K (fun _ => 0) A J V h e = 2 * ⟪e - A e, e⟫ - ∑ b, p b * ⟪K b e - A e, V (K b e - A e)⟫ := by
  simp [loss, Gs]

theorem loss_low (S : Data p K (fun _ => 0) n A H J V h c s q) (e : E) :
    2 * ⟪e - A e, e⟫ - chi p K A e / (1 - q / 4) ≤ loss p K (fun _ => 0) A J V h e := by
  have r : 0 < 1 - q / 4 := by linarith [S.q4]
  rw [loss_zero, chi, sum_div]
  refine sub_le_sub_left (sum_le_sum fun b _ => ?_) _
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (S.p0 b)
  rw [le_div_iff₀ r, mul_comm]; exact S.toStep.V_le _

theorem loss_up (S : Data p K (fun _ => 0) n A H J V h c s q) (e : E) :
    loss p K (fun _ => 0) A J V h e ≤ 2 * ⟪e - A e, e⟫ - chi p K A e := by
  rw [loss_zero, chi]
  exact sub_le_sub_left (sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (S.toStep.V_ge _) (S.p0 b)) _

/-- The refresh part from above. The number `r` is between `0` (midpoints) and `h² / 2` (positions). -/
theorem half_up (S : Data p K Eb n A H J V h c s q) (l0 : ∀ e, 0 ≤ 2 * ⟪e - A e, e⟫) {r : ℝ} (r0 : 0 ≤ r) (r1 : r ≤ h ^ 2 / 2)
    (x : E) :
    ‖x + A x - r • H x‖ ^ 2 ≤ 4 * ‖x‖ ^ 2 := by
  have sM : ∀ x y, ⟪(ContinuousLinearMap.id ℝ E - A + r • H) x, y⟫ = ⟪x, (ContinuousLinearMap.id ℝ E - A + r • H) y⟫ :=
      fun x y => by
    change ⟪x - A x + r • H x, y⟫ = ⟪x, y - A y + r • H y⟫
    rw [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, S.toStep.sA, real_inner_smul_left,
        real_inner_smul_right, S.sH]
  have H0 : ∀ e, 0 ≤ ⟪H e, e⟫ := fun e => by
    rcases eq_or_ne e 0 with rfl | he
    · simp
    · exact (S.posH e he).le
  have f : ∀ x, ⟪(ContinuousLinearMap.id ℝ E - A + r • H) x, x⟫ = ⟪x - A x, x⟫ + r * ⟪H x, x⟫ := fun x => by
    change ⟪x - A x + r • H x, x⟫ = _
    rw [inner_add_left, real_inner_smul_left]
  have M0 : ∀ x, 0 ≤ ⟪(ContinuousLinearMap.id ℝ E - A + r • H) x, x⟫ := fun x => by
    rw [f]; linarith [l0 x, mul_nonneg r0 (H0 x)]
  have k := DampCov.cs sM M0 (q := 2) (fun x => by
    have a := S.Qq x
    have b := mul_le_mul_of_nonneg_right r1 (H0 x)
    have c := mul_le_mul_of_nonneg_right S.q4.le (sq_nonneg ‖x‖)
    rw [f]; linarith) two_pos x
  have m0 := M0 x
  change ‖x - A x + r • H x‖ ^ 2 ≤ 2 * ⟪x - A x + r • H x, x⟫ at k
  change 0 ≤ ⟪x - A x + r • H x, x⟫ at m0
  have e : x + A x - r • H x = (2 : ℝ) • x - (x - A x + r • H x) := by module
  rw [e, norm_sub_sq_real, norm_smul, real_inner_smul_left, mul_pow, norm_eq_abs, sq_abs, real_inner_comm]
  linarith

/-- The refresh part from below. -/
theorem half_low (S : Data p K Eb n A H J V h c s q) {r : ℝ} (r1 : r ≤ h ^ 2 / 2) (x : E) :
    4 * (1 - q / 4) ^ 2 * ‖x‖ ^ 2 ≤ ‖x + A x - r • H x‖ ^ 2 := by
  have H0 : 0 ≤ ⟪H x, x⟫ := by
    rcases eq_or_ne x 0 with rfl | he
    · simp
    · exact (S.posH x he).le
  have q0 : 0 < 1 - q / 4 := by linarith [S.q4]
  have a := S.Qq x
  have b := mul_le_mul_of_nonneg_right r1 H0
  have i : ⟪x + A x - r • H x, x⟫ = 2 * ‖x‖ ^ 2 - (⟪x - A x, x⟫ + r * ⟪H x, x⟫) := by
    rw [inner_sub_left, inner_add_left, inner_sub_left, real_inner_self_eq_norm_sq, real_inner_smul_left]; ring
  have u := real_inner_le_norm (x + A x - r • H x) x
  have k : 2 * (1 - q / 4) * ‖x‖ ≤ ‖x + A x - r • H x‖ := by
    rcases (norm_nonneg x).eq_or_lt with z0 | z0
    · rw [← z0, mul_zero]; exact norm_nonneg _
    · refine le_of_mul_le_mul_right ?_ z0
      calc _ = 2 * (1 - q / 4) * ‖x‖ ^ 2 := by ring
        _ ≤ ⟪x + A x - r • H x, x⟫ := by rw [i]; linarith
        _ ≤ _ := u
  calc _ = (2 * (1 - q / 4) * ‖x‖) ^ 2 := by ring
    _ ≤ _ := by gcongr

end Data

/-! ### The cost -/

/-- The coefficient of the velocity in the function of the state that turns the running sum along `w` into a sum of uncorrelated
changes. -/
noncomputable def zv (o : ℝ) (A J : E →L[ℝ] E) (h c : ℝ) (w : E) : E :=
    (1 + c)⁻¹ • (h⁻¹ • J w + A (h⁻¹ • J w) - ((1 - o) * (h / 2)) • w)

/-- The function of the state that turns the running sum along `w` into a sum of uncorrelated changes. -/
noncomputable def z0 (o : ℝ) (A J : E →L[ℝ] E) (h c : ℝ) (w : E) : E × E :=
    ((2 / h) • (h⁻¹ • J w - c • zv o A J h c w), zv o A J h c w)

/-- The variance per step of a sum of the points `x + o (h/2) v` along `w`: score error, refresh, and spread of the damping and
the curvature. `Γ` is the limit of the second moments of the state. -/
noncomputable def rate (o : ℝ) (p : B → ℝ) (K Eb : B → E →L[ℝ] E) (n : B → E) (A J : E →L[ℝ] E) (h c s : ℝ) (Γ : E × E → ℝ)
    (w : E) : ℝ :=
  ∑ b, p b * ⟪J w, n b⟫ ^ 2 + (s / (h * (1 + c))) ^ 2 * ‖J w + A (J w) - ((1 - o) * (h ^ 2 / 2)) • w‖ ^ 2 +
    ∑ b, p b * Γ (-(Eb b (J w)), h⁻¹ • (K b (J w) - A (J w)) - (h / 2) • Eb b (J w))

namespace Data

theorem ee_z0 (S : Data p K Eb n A H J V h c s q) (w : E) : ee h c (z0 o A J h c w) = h⁻¹ • J w := by
  have h0 := S.h0.ne'
  simp only [ee, z0]
  rw [smul_smul, show h / 2 * (2 / h) = 1 by field_simp, one_smul]; abel

theorem step_z0 (S : Data p K Eb n A H J V h c s q) (c1 : 1 + c ≠ 0) (w : E) (b : B) :
    TT (H + Eb b) (K b) h c (z0 o A J h c w) + obs o h w - z0 o A J h c w =
      (-(Eb b (J w)), h⁻¹ • (K b (J w) - A (J w)) - (h / 2) • Eb b (J w)) := by
  have h0 := S.h0.ne'
  have hc : ∀ (M : E →L[ℝ] E), h • M (h⁻¹ • J w) = M (J w) := fun M => by rw [map_smul, smul_smul, mul_inv_cancel₀ h0, one_smul]
  have h2 : (h / 2) • (z0 o A J h c w).1 = h⁻¹ • J w - c • zv o A J h c w := by
    simp only [z0]; rw [smul_smul, show h / 2 * (2 / h) = 1 by field_simp, one_smul]
  have mean : TT H A h c (z0 o A J h c w) + obs o h w = z0 o A J h c w := by
    rw [TT_apply, obs_apply]
    simp only [DampCov.T, S.ee_z0]
    refine Prod.ext ?_ ?_
    · change (z0 o A J h c w).1 - h • H (h⁻¹ • J w) + w = _
      rw [hc, S.HJ]; abel
    · change (h / 2) • (z0 o A J h c w).1 + A (h⁻¹ • J w) - (h ^ 2 / 2) • H (h⁻¹ • J w) + (o * (h / 2)) • w = zv o A J h c w
      have e1 : (h ^ 2 / 2) • H (h⁻¹ • J w) = (h / 2) • w := by
        rw [show h ^ 2 / 2 = h / 2 * h by ring, mul_smul, hc, S.HJ]
      have e2 : h⁻¹ • J w + A (h⁻¹ • J w) - ((1 - o) * (h / 2)) • w = (1 + c) • zv o A J h c w :=
          by rw [zv, smul_smul, mul_inv_cancel₀ c1, one_smul]
      rw [e1, h2]
      calc _ = (h⁻¹ • J w + A (h⁻¹ • J w) - ((1 - o) * (h / 2)) • w) - c • zv o A J h c w := by module
        _ = _ := by rw [e2]; module
  rw [S.dev, S.ee_z0, add_right_comm, mean, add_sub_cancel_left]
  refine Prod.ext ?_ ?_
  · change -(h • Eb b (h⁻¹ • J w)) = _; rw [hc]
  · change K b (h⁻¹ • J w) - A (h⁻¹ • J w) - (h ^ 2 / 2) • Eb b (h⁻¹ • J w) = _
    have e1 : (h ^ 2 / 2) • Eb b (h⁻¹ • J w) = (h / 2) • Eb b (J w) := by rw [show h ^ 2 / 2 = h / 2 * h by ring, mul_smul, hc]
    rw [e1, map_smul, map_smul, smul_sub]

theorem mean_z0 (S : Data p K Eb n A H J V h c s q) (c1 : 1 + c ≠ 0) (w : E) :
    ∑ b, p b • TT (H + Eb b) (K b) h c (z0 o A J h c w) + obs o h w = z0 o A J h c w := by
  have h0 := S.h0.ne'
  have a : ∑ b, p b • (TT (H + Eb b) (K b) h c (z0 o A J h c w) + obs o h w - z0 o A J h c w) = 0 := by
    have d := S.dev_mean (h⁻¹ • J w)
    refine Eq.trans (sum_congr rfl fun b _ => ?_) d
    rw [S.step_z0 c1 w b]
    have hc : ∀ (M : E →L[ℝ] E), h • M (h⁻¹ • J w) = M (J w) := fun M =>
        by rw [map_smul, smul_smul, mul_inv_cancel₀ h0, one_smul]
    congr 1
    refine Prod.ext ?_ ?_
    · change _ = -(h • Eb b (h⁻¹ • J w)); rw [hc]
    · change _ = K b (h⁻¹ • J w) - A (h⁻¹ • J w) - (h ^ 2 / 2) • Eb b (h⁻¹ • J w)
      have e1 : (h ^ 2 / 2) • Eb b (h⁻¹ • J w) = (h / 2) • Eb b (J w) := by rw [show h ^ 2 / 2 = h / 2 * h by ring, mul_smul, hc]
      rw [e1, map_smul, map_smul, smul_sub]
  simp only [add_sub_assoc, smul_add, sum_add_distrib, ← sum_smul, S.p1, one_smul] at a
  rw [← sub_eq_zero, add_sub_assoc]; exact a

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **`thm:cost-law`(i), the exact cost.** From every start with finite second moments, the sum of the first `k` centered points
`x + o (h/2) v` along `w` has bounded mean, and its second moment is `k * rate` up to `C (√k + 1)`. This stays true if a linear
function `y` of the last state is added. -/
theorem cost (S : Data p K Eb n A H J V h c s q) (l0 : ∀ e, 0 ≤ loss p K Eb A J V h e)
    (lt : ∀ z, z ≠ 0 → Op p (fun b => TT (H + Eb b) (K b) h c) (Op p (fun b => TT (H + Eb b) (K b) h c) (Gs J V)) z < Gs J V z)
    (c1 : 1 + c ≠ 0) {Γ : E × E → ℝ}
    (hΓ : ∀ z, Γ z = Op p (fun b => TT (H + Eb b) (K b) h c) Γ z + CostLinear.N p (rr n h c) (cc s) z) (Γ0 : ∀ z, 0 ≤ Γ z)
    (Γ1 : ∃ D, 0 ≤ D ∧ ∀ z, Γ z ≤ D * Gs J V z) {X : Measure ((E × E) × E)} (hX : CostLinear.Fin3 m X) (y : E × E) (w : E) :
    ∃ C, 0 ≤ C ∧ ∀ k : ℕ, |∫ x, fn m y w x ∂CostLinear.law p (fun b => stp o (H + Eb b) (K b) m h c s (n b)) X k| ≤ C ∧
      |∫ x, fn m y w x ^ 2 ∂CostLinear.law p (fun b => stp o (H + Eb b) (K b) m h c s (n b)) X k - k *
          rate o p K Eb n A J h c s Γ w| ≤
        C * (√k + 1) := by
  have h0 := S.h0.ne'
  obtain ⟨D, D0, hD⟩ := Γ1
  obtain ⟨A', γ, A0, γ0, γ1, hc⟩ := (S.recur (m := m) (o := o)).converge Gs_cont Gs_smul (fun z hz => S.toStep.Gs_pos hz)
      (S.le1 l0) lt hΓ Γ0 hD D0 hX
  refine (S.recur (m := m) (o := o)).cost_add S.toStep.Gs_nonneg Γ0 hD hX A0 γ0 γ1 hc (S.mean_z0 c1 w) ?_ y
  simp only [S.step_z0 c1 w, N_eq, S.ee_z0, rate, nu]
  have e1 : ∀ b, p b * (h * ⟪h⁻¹ • J w, n b⟫) ^ 2 = p b * ⟪J w, n b⟫ ^ 2 := fun b => by
    rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ h0, one_mul]
  have e2 : s ^ 2 * ‖(z0 o A J h c w).2‖ ^ 2 = (s / (h * (1 + c))) ^ 2 * ‖J w + A (J w) - ((1 - o) * (h ^ 2 / 2)) • w‖ ^ 2 := by
    have k : h⁻¹ • J w + A (h⁻¹ • J w) - ((1 - o) * (h / 2)) • w = h⁻¹ • (J w + A (J w) - ((1 - o) * (h ^ 2 / 2)) • w) := by
      rw [map_smul, smul_sub, smul_add, smul_smul]; congr 2; field_simp
    change s ^ 2 * ‖zv o A J h c w‖ ^ 2 = _
    rw [zv, k, smul_smul, norm_smul, mul_pow, norm_eq_abs, sq_abs]; field_simp
  rw [e2]; simp only [e1]; ring

end Data

/-! ### The positions that a run records -/

/-- One step of the chain with a sum of centered points: the midpoints for `mid = true`, and for `mid = false` the positions
after each step, which a run records. -/
noncomputable def stpB (mid : Bool) (M K : E →L[ℝ] E) (m : E) (h c s : ℝ) (e : E) (w : ((E × E) × E) × E) : (E × E) × E :=
  (NoiseLimit.stp M m h c s K e (w.1.1, w.2),
    w.1.2 + ((if mid then w.1.1.1 + (h / 2) • w.1.1.2 else (NoiseLimit.stp M m h c s K e (w.1.1, w.2)).1) - m))

/-- `1` for the midpoints and `0` for the positions. -/
noncomputable def ob (mid : Bool) : ℝ := if mid then 1 else 0

theorem ob_nonneg (mid : Bool) : 0 ≤ ob mid := by cases mid <;> simp [ob]

theorem ob_le (mid : Bool) : ob mid ≤ 1 := by cases mid <;> simp [ob]

namespace Data

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **`thm:cost-law`(i) for both averages.** The sum of the positions after each step differs from the sum of the positions
before each step by the last and the first position. So it has the variance `k * rate` too. -/
theorem cost_both (S : Data p K Eb n A H J V h c s q) (l0 : ∀ e, 0 ≤ loss p K Eb A J V h e)
    (lt : ∀ z, z ≠ 0 → Op p (fun b => TT (H + Eb b) (K b) h c) (Op p (fun b => TT (H + Eb b) (K b) h c) (Gs J V)) z < Gs J V z)
    (c1 : 1 + c ≠ 0) {Γ : E × E → ℝ}
    (hΓ : ∀ z, Γ z = Op p (fun b => TT (H + Eb b) (K b) h c) Γ z + CostLinear.N p (rr n h c) (cc s) z) (Γ0 : ∀ z, 0 ≤ Γ z)
    (Γ1 : ∃ D, 0 ≤ D ∧ ∀ z, Γ z ≤ D * Gs J V z) (mid : Bool) {X : Measure ((E × E) × E)} (hX : CostLinear.Fin3 m X) (w : E) :
    ∃ C, 0 ≤ C ∧ ∀ k : ℕ, |∫ x, ⟪w, x.2⟫ ∂CostLinear.law p (fun b => stpB mid (H + Eb b) (K b) m h c s (n b)) X k| ≤ C ∧
      |∫ x, ⟪w, x.2⟫ ^ 2 ∂CostLinear.law p (fun b => stpB mid (H + Eb b) (K b) m h c s (n b)) X k - k *
          rate (ob mid) p K Eb n A J h c s Γ w| ≤
        C * (√k + 1) := by
  cases mid
  · obtain ⟨Φ, hΦ⟩ : ∃ Φ : (E × E) × E → (E × E) × E, Φ = fun x => (x.1, x.2 + (x.1.1 - m)) := ⟨_, rfl⟩
    obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : (E × E) × E → (E × E) × E, Ψ = fun x => (x.1, x.2 - (x.1.1 - m)) := ⟨_, rfl⟩
    have mΦ : Measurable Φ := by rw [hΦ]; fun_prop
    have mΨ : Measurable Ψ := by rw [hΨ]; fun_prop
    have pX := hX.1
    have inv : (X.map Ψ).map Φ = X := by
      rw [Measure.map_map mΦ mΨ]
      have : Φ ∘ Ψ = id := by funext x; rw [hΦ, hΨ]; exact Prod.ext rfl (sub_add_cancel _ _)
      rw [this, Measure.map_id]
    have pX' : IsProbabilityMeasure (X.map Ψ) := (Measure.isProbabilityMeasure_map_iff mΨ.aemeasurable).mpr pX
    have hX' : CostLinear.Fin3 m (X.map Ψ) := ⟨pX', fun z w => by
      rw [memLp_map_measure_iff (NoiseCost.fn_meas z w).aestronglyMeasurable mΨ.aemeasurable]
      refine (hX.2 (z - (w, 0)) w).ae_eq (.of_forall fun x => ?_)
      rw [hΨ]
      simp only [Function.comp, fn, lin, Prod.fst_sub, Prod.snd_sub, sub_zero, inner_sub_left, inner_sub_right]; ring⟩
    have m1 : ∀ b, Measurable (stp 0 (H + Eb b) (K b) m h c s (n b)) := fun b => by unfold stp NoiseLimit.stp; fun_prop
    have m2 : ∀ b, Measurable (stpB false (H + Eb b) (K b) m h c s (n b)) := fun b => by
      unfold stpB NoiseLimit.stp; simp only [Bool.false_eq_true, if_false]; fun_prop
    have lawE : ∀ k, CostLinear.law p (fun b => stpB false (H + Eb b) (K b) m h c s (n b)) X k =
        (CostLinear.law p (fun b => stp 0 (H + Eb b) (K b) m h c s (n b)) (X.map Ψ) k).map Φ := fun k => by
      conv_lhs => rw [← inv]
      refine CostLinear.law_map m1 m2 mΦ (fun b x ξ => ?_) (X.map Ψ) S.p1 S.p0 k
      rw [hΦ]
      simp only [stpB, stp, Bool.false_eq_true, if_false, zero_mul, zero_smul, add_zero]
    obtain ⟨C, C0, hC⟩ := S.cost (m := m) (o := 0) l0 lt c1 hΓ Γ0 Γ1 hX' (w, 0) w
    refine ⟨C, C0, fun k => ?_⟩
    have e : ∀ x : (E × E) × E, ⟪w, (Φ x).2⟫ = fn m (w, 0) w x := fun x => by
      rw [hΦ]; simp only [fn, lin, inner_add_right, inner_zero_left, add_zero]; ring
    have i1 : ∫ x, ⟪w, x.2⟫ ∂(CostLinear.law p (fun b => stp 0 (H + Eb b) (K b) m h c s (n b)) (X.map Ψ) k).map Φ =
        ∫ x, fn m (w, 0) w x ∂CostLinear.law p (fun b => stp 0 (H + Eb b) (K b) m h c s (n b)) (X.map Ψ) k := by
      rw [integral_map mΦ.aemeasurable (by fun_prop)]; simp only [e]
    have i2 : ∫ x, ⟪w, x.2⟫ ^ 2 ∂(CostLinear.law p (fun b => stp 0 (H + Eb b) (K b) m h c s (n b)) (X.map Ψ) k).map Φ =
        ∫ x, fn m (w, 0) w x ^ 2 ∂CostLinear.law p (fun b => stp 0 (H + Eb b) (K b) m h c s (n b)) (X.map Ψ) k := by
      rw [integral_map mΦ.aemeasurable (by fun_prop)]; simp only [e]
    rw [lawE, i1, i2]
    exact hC k
  · obtain ⟨C, C0, hC⟩ := S.cost (m := m) (o := 1) l0 lt c1 hΓ Γ0 Γ1 hX 0 w
    refine ⟨C, C0, fun k => ?_⟩
    have e : ∀ x : (E × E) × E, fn m 0 w x = ⟪w, x.2⟫ := fun x => by simp [fn, lin]
    have st : (fun b => stpB true (H + Eb b) (K b) m h c s (n b)) = fun b => stp 1 (H + Eb b) (K b) m h c s (n b) := by
      funext b x; simp only [stpB, stp, if_true, one_mul]
    have := hC k
    simp only [e] at this
    rw [st]
    exact this

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The variance of one step, when the damping compensates the noise of the score up to the factor `a`: the damping along
`H⁻¹ w` and the refresh. -/
theorem rate_le (S : Data p K Eb n A H J V h c s q) {Γ : E × E → ℝ} {a : ℝ} (hΓ : ∀ z, Γ z ≤ a * Gs J V z)
    (hn : ∀ e, nu p n h e ≤ a * loss p K Eb A J V h e) (w : E) : rate o p K Eb n A J h c s Γ w ≤
      a * (2 * ⟪J w - A (J w), J w⟫ / h ^ 2) + (s / (h * (1 + c))) ^ 2 * ‖J w + A (J w) - ((1 - o) * (h ^ 2 / 2)) • w‖ ^ 2 := by
  have h0 := S.h0.ne'
  obtain ⟨e, he⟩ : ∃ e, e = h⁻¹ • J w := ⟨_, rfl⟩
  have hJ : J w = h • e := by rw [he, smul_smul, mul_inv_cancel₀ h0, one_smul]
  have k1 : ∑ b, p b * ⟪J w, n b⟫ ^ 2 = nu p n h e := by
    rw [nu]; exact sum_congr rfl fun b _ => by rw [hJ, real_inner_smul_left]
  have k2 : ∀ b, Gs J V (-(Eb b (J w)), h⁻¹ • (K b (J w) - A (J w)) - (h / 2) • Eb b (J w)) =
      Gs J V (h • Eb b e, K b e - A e - (h ^ 2 / 2) • Eb b e) := fun b => by
    have e1 : h⁻¹ • (K b (J w) - A (J w)) - (h / 2) • Eb b (J w) = K b e - A e - (h ^ 2 / 2) • Eb b e := by
      rw [hJ, map_smul, map_smul, map_smul, ← smul_sub, smul_smul, inv_mul_cancel₀ h0, one_smul, smul_smul]; congr 2; ring
    rw [e1, hJ, map_smul]; simp [Gs]
  have k3 : ∑ b, p b * Γ (-(Eb b (J w)), h⁻¹ • (K b (J w) - A (J w)) - (h / 2) • Eb b (J w)) ≤ a *
      (2 * ⟪e - A e, e⟫ - loss p K Eb A J V h e) := by
    have : a * (2 * ⟪e - A e, e⟫ - loss p K Eb A J V h e) = ∑ b, p b * (a *
        Gs J V (-(Eb b (J w)), h⁻¹ • (K b (J w) - A (J w)) - (h / 2) • Eb b (J w))) := by
      simp only [k2]; rw [loss, sub_sub_cancel, mul_sum]; exact sum_congr rfl fun b _ => by ring
    rw [this]
    exact sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hΓ _) (S.p0 b)
  have k4 : 2 * ⟪J w - A (J w), J w⟫ / h ^ 2 = 2 * ⟪e - A e, e⟫ := by
    rw [hJ, map_smul, ← smul_sub, real_inner_smul_left, real_inner_smul_right]; field_simp
  rw [rate, k1, k4]
  linarith [hn e]

end Data

end RTS.CostStep
