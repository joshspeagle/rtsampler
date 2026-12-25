import RTS.LargeData.GaussianRates.StateBatchRefreshLaw

/-!
# The second moments of a chain that is close to the reference chain (paper: `prop:near-gauss`)

`Near` lists what is assumed: the damping of a batch changes by at most `δ` in mean square and is Lipschitz with constant `L`, the error of the batch changes
by at most `θ / h`, and the score differs from the linear score by at most `ε |H (y - m)|`. `defect` is the exact recursion of the second moments of a
stationary law. It is the recursion of the reference chain with the additional term `Rm`, which contains the forcing `fo`.
-/

open Finset Real MeasureTheory Measure ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.GsrDef

open RatePair RateEnergy RateKernel ChainStep RandomStep NoiseLimit DampCov DampLimit RateEss GsrStat

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {B : Type*} [Fintype B]

/-- **What is assumed of the chain.** The reference is the chain with the linear score `-H (y - m)`, the damping `K b m` and the errors `n b m`. -/
structure Near (p : B → ℝ) (H : E →L[ℝ] E) (s : E → E) (n : B → E → E) (K : B → E → E →L[ℝ] E) (m : E) (h δ L ε θ : ℝ) : Prop where
  cs : Continuous s
  cn : ∀ b, Continuous (n b)
  cK : ∀ b, Continuous (K b)
  δ0 : 0 ≤ δ
  L0 : 0 ≤ L
  ε0 : 0 ≤ ε
  θ0 : 0 ≤ θ
  mean : ∀ y, ∑ b, p b • n b y = 0
  lipK : ∀ x y v, ∑ b, p b * ‖K b x v - K b y v‖ ^ 2 ≤ (L * ‖v‖ * ‖x - y‖) ^ 2
  atK : ∀ y v, ∑ b, p b * ‖K b y v - K b m v‖ ^ 2 ≤ (δ * ‖v‖) ^ 2
  atn : ∀ y, ∑ b, p b * (h * ‖n b y - n b m‖) ^ 2 ≤ θ ^ 2
  score : ∀ y, ‖s y + H (y - m)‖ ≤ ε * ‖H (y - m)‖

/-- The change of the mean damping. -/
noncomputable def Rb (p : B → ℝ) (K : B → E → E →L[ℝ] E) (m y : E) : E →L[ℝ] E := ∑ b, p b • (K b y - K b m)

/-- The forcing: the difference between the kick of the chain and the kick of the reference chain. -/
noncomputable def fo (H : E →L[ℝ] E) (s : E → E) (n : B → E → E) (K : B → E → E →L[ℝ] E) (m : E) (h : ℝ) (z : E × E) (b : B) : E :=
  (K b (mid h z) z.2 - K b m z.2) + h • (s (mid h z) + H (mid h z - m)) + h • (n b (mid h z) - n b m)

section algebra

variable {p : B → ℝ} {A H J V : E →L[ℝ] E} {s : E → E} {n : B → E → E} {K : B → E → E →L[ℝ] E} {m : E} {h c σ q δ L ε θ : ℝ}

theorem Rb_apply (y v : E) : Rb p K m y v = ∑ b, p b • (K b y v - K b m v) := by
  simp only [Rb, _root_.sum_apply, smul_apply, _root_.sub_apply]

variable (N : Near p H s n K m h δ L ε θ) (p0 : ∀ b, 0 ≤ p b) (p1 : ∑ b, p b = 1)

include N p0 p1 in
theorem Rb_le (y v : E) : ‖Rb p K m y v‖ ≤ δ * ‖v‖ := by
  rw [Rb_apply]
  exact le_of_sq_le_sq ((norm_mean_le p0 p1 _).trans (N.atK y v)) (mul_nonneg N.δ0 (norm_nonneg _))

include N p0 p1 in
theorem Rb_lip (x y v : E) : ‖Rb p K m x v - Rb p K m y v‖ ≤ L * ‖v‖ * ‖x - y‖ := by
  rw [Rb_apply, Rb_apply, ← sum_sub_distrib]
  have e : ∀ b, p b • (K b x v - K b m v) - p b • (K b y v - K b m v) = p b • (K b x v - K b y v) := fun b => by module
  simp only [e]
  have := N.L0
  exact le_of_sq_le_sq ((norm_mean_le p0 p1 _).trans (N.lipK x y v)) (by positivity)

include N in
theorem Rb_cont : Continuous (Rb p K m) := by
  have cK := N.cK
  unfold Rb; fun_prop

include N p1 in
/-- The mean of the forcing. -/
theorem fo_mean (z : E × E) : ∑ b, p b • fo H s n K m h z b = Rb p K m (mid h z) z.2 + h • (s (mid h z) + H (mid h z - m)) := by
  have e : ∀ b, p b • fo H s n K m h z b = p b • (K b (mid h z) z.2 - K b m z.2) + p b • (h • (s (mid h z) + H (mid h z - m))) +
      h • (p b • n b (mid h z) - p b • n b m) := fun b => by unfold fo; module
  simp only [e]
  rw [sum_add_distrib, sum_add_distrib, ← sum_smul, p1, ← smul_sum, sum_sub_distrib, N.mean, N.mean, sub_zero, smul_zero, add_zero, one_smul, Rb_apply]

include N p0 p1 in
/-- The mean square of the forcing. -/
theorem fo_sq (z : E × E) : ∑ b, p b * ‖fo H s n K m h z b‖ ^ 2 ≤
    3 * ((δ * ‖z.2‖) ^ 2 + (h * (ε * ‖H (mid h z - m)‖)) ^ 2 + θ ^ 2) := by
  have k : ∀ a b c : E, ‖a + b + c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := fun a b c => by
    have t : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := norm_add₃_le
    have := pow_le_pow_left₀ (norm_nonneg _) t 2
    nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖a‖ - ‖c‖), sq_nonneg (‖b‖ - ‖c‖)]
  have k2 : ∀ b, p b * ‖fo H s n K m h z b‖ ^ 2 ≤ 3 * (p b * ‖K b (mid h z) z.2 - K b m z.2‖ ^ 2) +
      3 * (p b * (h * (ε * ‖H (mid h z - m)‖)) ^ 2) + 3 * (p b * (h * ‖n b (mid h z) - n b m‖) ^ 2) := fun b => by
    have a := k (K b (mid h z) z.2 - K b m z.2) (h • (s (mid h z) + H (mid h z - m))) (h • (n b (mid h z) - n b m))
    have b1 : ‖h • (s (mid h z) + H (mid h z - m))‖ ^ 2 ≤ (h * (ε * ‖H (mid h z - m)‖)) ^ 2 := by
      rw [norm_smul, mul_pow, mul_pow, norm_eq_abs, sq_abs]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (N.score _) 2) (sq_nonneg h)
    have b2 : ‖h • (n b (mid h z) - n b m)‖ ^ 2 = (h * ‖n b (mid h z) - n b m‖) ^ 2 := by
      rw [norm_smul, mul_pow, mul_pow, norm_eq_abs, sq_abs]
    rw [b2] at a
    have := mul_le_mul_of_nonneg_left (a.trans (by linarith : _ ≤ 3 * (‖K b (mid h z) z.2 - K b m z.2‖ ^ 2 + (h * (ε * ‖H (mid h z - m)‖)) ^ 2 +
      (h * ‖n b (mid h z) - n b m‖) ^ 2))) (p0 b)
    unfold fo; linarith
  refine (sum_le_sum fun b _ => k2 b).trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← sum_mul, p1]
  linarith [N.atK (mid h z) z.2, N.atn (mid h z)]

/-- The linear part of the state after the step. -/
noncomputable def Q0 (H : E →L[ℝ] E) (n : B → E → E) (K : B → E → E →L[ℝ] E) (m : E) (h c : ℝ) (z w : E × E) (b : B) : ℝ :=
  lin m (T H h c (K b m) z) w + h * ⟪ee h c z, n b m⟫

/-- The step is the step of the reference chain and the forcing. -/
theorem split (S : Step p (fun b => K b m) A H J V h c σ q) (z w : E × E) (b : B) :
    ⟪z.1, mid h w - m⟫ + ⟪ee h c z, vk s n K h b (mid h w) w.2⟫ = Q0 H n K m h c z w b + ⟪ee h c z, fo H s n K m h w b⟫ := by
  obtain ⟨x, v⟩ := w
  obtain ⟨a, d⟩ := z
  obtain ⟨e, he⟩ : ∃ e, e = ee h c (a, d) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = x - m := ⟨_, rfl⟩
  have e1 : mid h (x, v) - m = u + (h / 2) • v := by rw [hu]; simp only [mid]; abel
  have sK := S.sK b
  simp only [Q0, lin, T, vk, fo, ← he]
  rw [e1, ← hu]
  simp only [map_add, _root_.map_smul, inner_add_right, inner_add_left, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    S.sH, sK, RCLike.conj_to_real]
  ring

end algebra

section moments

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace B] [MeasurableSingletonClass B]
variable {ν : Measure B} [IsProbabilityMeasure ν] {μ : Measure (E × E)} [IsProbabilityMeasure μ]
variable {p : B → ℝ} {A H J V : E →L[ℝ] E} {s : E → E} {n : B → E → E} {K : B → E → E →L[ℝ] E} {m : E} {h c σ q δ L ε θ : ℝ}

omit [IsProbabilityMeasure μ] in
/-- A function of the state and the batch is square integrable if it is for every batch. -/
theorem l2_bat [IsProbabilityMeasure μ] {G : E × E → B → ℝ} (hG : ∀ b, MemLp (fun z => G z b) 2 μ) :
    MemLp (fun o : (E × E) × (B × E) => G o.1 o.2.1) 2 (PP μ ν) := by
  classical
  have e : (fun o : (E × E) × (B × E) => G o.1 o.2.1) = fun o => ∑ b, ({o : (E × E) × (B × E) | o.2.1 = b}).indicator (fun o => G o.1 b) o := by
    funext o
    simp only [Set.indicator_apply, Set.mem_setOf_eq]
    rw [sum_ite_eq]; simp
  rw [e]
  refine memLp_finsetSum _ fun b _ => MemLp.indicator ?_ ((hG b).comp_measurePreserving mp_fst)
  exact ((measurable_snd.fst) (measurableSet_singleton b)).nullMeasurableSet

/-- The additional term in the recursion. -/
noncomputable def Rm (μ : Measure (E × E)) (ν : Measure B) (H : E →L[ℝ] E) (s : E → E) (n : B → E → E) (K : B → E → E →L[ℝ] E) (m : E) (h c : ℝ)
    (z : E × E) : ℝ :=
  2 * ∫ o : (E × E) × (B × E), Q0 H n K m h c z o.1 o.2.1 * ⟪ee h c z, fo H s n K m h o.1 o.2.1⟫ ∂PP μ ν +
    ∫ o : (E × E) × (B × E), ⟪ee h c z, fo H s n K m h o.1 o.2.1⟫ ^ 2 ∂PP μ ν

theorem l2_Q0 (f2 : Fin2 m μ) (z : E × E) : MemLp (fun o : (E × E) × (B × E) => Q0 H n K m h c z o.1 o.2.1) 2 (PP μ ν) :=
  l2_bat (G := fun w b => Q0 H n K m h c z w b) fun b => (f2.2 _).add (memLp_const _)

variable (N : Near p H s n K m h δ L ε θ) (S : Step p (fun b => K b m) A H J V h c σ q) (f2 : Fin2 m μ)
  (inv : rk (ν.prod (stdGaussian E)) (Fs s n K h c σ) ∘ₘ μ = μ)
include N S f2 inv

theorem l2_G (z : E × E) : MemLp (fun o : (E × E) × (B × E) => ⟪z.1, mid h o.1 - m⟫ + ⟪ee h c z, wv s n K h o⟫) 2 (PP μ ν) := by
  have a := l2_0 (ν := ν) f2 (z.1, (h / 2) • z.1)
  simp only [← lin_mid] at a
  exact a.add (l2_w N.cs N.cn N.cK f2 inv S.h0.ne' _)

theorem l2_fo (z : E × E) : MemLp (fun o : (E × E) × (B × E) => ⟪ee h c z, fo H s n K m h o.1 o.2.1⟫) 2 (PP μ ν) := by
  have e : (fun o : (E × E) × (B × E) => ⟪ee h c z, fo H s n K m h o.1 o.2.1⟫) = fun o =>
      (⟪z.1, mid h o.1 - m⟫ + ⟪ee h c z, wv s n K h o⟫) - Q0 H n K m h c z o.1 o.2.1 := by
    funext o
    have := split (s := s) (n := n) S z o.1 o.2.1
    simp only [wv]; rw [this]; ring
  rw [e]; exact (l2_G N S f2 inv z).sub (l2_Q0 f2 z)

/-- The mean of a linear function of the state depends on the position alone. -/
theorem mean_lin (c0 : 0 ≤ c) (z : E × E) : ∫ w, lin m z w ∂μ = ∫ w, ⟪z.1, w.1 - m⟫ ∂μ := by
  have a := (f2.2 (z.1, 0)).integrable one_le_two
  have b := (f2.2 (0, z.2)).integrable one_le_two
  have e1 : lin m (z.1, 0) = fun w : E × E => ⟪z.1, w.1 - m⟫ := by funext w; simp [lin]
  have e2 : lin m (0, z.2) = fun w : E × E => ⟪z.2, w.2⟫ := by funext w; simp [lin]
  rw [e1] at a
  rw [e2] at b
  have : ∫ w, lin m z w ∂μ = ∫ w, (⟪z.1, w.1 - m⟫ + ⟪z.2, w.2⟫) ∂μ := rfl
  rw [this, integral_add a b, mean_v N.cs N.cn N.cK f2 inv S.h0 c0, add_zero]

/-- The second moments of the linear part. -/
theorem Q0_sq (hν : ∀ b, ν.real {b} = p b) (c0 : 0 ≤ c) (z : E × E) : ∫ o, Q0 H n K m h c z o.1 o.2.1 ^ 2 ∂PP μ ν =
    Op p (fun b => K b m) H h c (fun z => ∫ w, lin m z w ^ 2 ∂μ) z + ∑ b, p b * (h * ⟪ee h c z, n b m⟫) ^ 2 := by
  have lQ : MemLp (fun o : (E × E) × (B × E) => Q0 H n K m h c z o.1 o.2.1) 2 (PP μ ν) := l2_Q0 f2 z
  rw [bat hν (G := fun w b => Q0 H n K m h c z w b ^ 2) lQ.integrable_sq]
  have i : ∀ b, Integrable (fun w => Q0 H n K m h c z w b ^ 2) μ := fun b => ((f2.2 _).add (memLp_const _)).integrable_sq
  rw [integral_finsetSum _ fun b _ => (i b).const_mul _]
  obtain ⟨a, ha⟩ : ∃ a, a = ∫ w : E × E, ⟪z.1 - h • H (ee h c z), w.1 - m⟫ ∂μ := ⟨_, rfl⟩
  have k : ∀ b, ∫ w, p b * Q0 H n K m h c z w b ^ 2 ∂μ = p b * ∫ w, lin m (T H h c (K b m) z) w ^ 2 ∂μ + p b * (h * ⟪ee h c z, n b m⟫) ^ 2 +
      2 * h * a * (p b * ⟪ee h c z, n b m⟫) := fun b => by
    have l := f2.2 (T H h c (K b m) z)
    have e : ∀ w, Q0 H n K m h c z w b ^ 2 = lin m (T H h c (K b m) z) w ^ 2 + 2 * (h * ⟪ee h c z, n b m⟫) * lin m (T H h c (K b m) z) w +
        (h * ⟪ee h c z, n b m⟫) ^ 2 := fun w => by unfold Q0; ring
    rw [integral_const_mul]
    simp only [e]
    rw [int3 l.integrable_sq ((l.integrable one_le_two).const_mul _) (integrable_const _), integral_const_mul, mean_lin N S f2 inv c0]
    have : ∫ w : E × E, ⟪(T H h c (K b m) z).1, w.1 - m⟫ ∂μ = a := ha.symm
    rw [this]; simp; ring
  simp only [k]
  have k0 : ∑ b, p b * ⟪ee h c z, n b m⟫ = 0 := by
    have : ∑ b, p b * ⟪ee h c z, n b m⟫ = ⟪ee h c z, ∑ b, p b • n b m⟫ := by
      rw [inner_sum]; exact sum_congr rfl fun b _ => by rw [inner_smul_right]
    rw [this, N.mean, inner_zero_right]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, k0, mul_zero, add_zero]; rfl

/-- **The second moments of a stationary law** satisfy the recursion of the reference chain with the additional term `Rm`. -/
theorem defect (hν : ∀ b, ν.real {b} = p b) (c0 : 0 ≤ c) (z : E × E) : ∫ w, lin m z w ^ 2 ∂μ =
    Op p (fun b => K b m) H h c (fun z => ∫ w, lin m z w ^ 2 ∂μ) z + Nz (fun e => ∑ b, p b * (h * ⟪e, n b m⟫) ^ 2) h c σ z +
      Rm μ ν H s n K m h c z := by
  have F := mp (Fs_meas (h := h) (c := c) (σ := σ) N.cs N.cn N.cK) inv
  have lG := l2_G N S f2 inv z
  have lQ : MemLp (fun o : (E × E) × (B × E) => Q0 H n K m h c z o.1 o.2.1) 2 (PP μ ν) := l2_Q0 f2 z
  have lf := l2_fo N S f2 inv z
  -- the refresh
  have e1 : ∫ w, lin m z w ^ 2 ∂μ = ∫ o, (⟪z.1, mid h o.1 - m⟫ + ⟪ee h c z, wv s n K h o⟫) ^ 2 ∂PP μ ν + ‖σ • z.2‖ ^ 2 := by
    rw [← ch F (g := fun w => lin m z w ^ 2) ((lin_meas z).pow_const 2)]
    simp only [lin_F]
    exact sqC hν S.p1 (G := fun w b => ⟪z.1, mid h w - m⟫ + ⟪ee h c z, vk s n K h b (mid h w) w.2⟫) lG _
  -- the linear part and the forcing
  have e2 : ∀ o : (E × E) × (B × E), (⟪z.1, mid h o.1 - m⟫ + ⟪ee h c z, wv s n K h o⟫) ^ 2 = Q0 H n K m h c z o.1 o.2.1 ^ 2 +
      2 * (Q0 H n K m h c z o.1 o.2.1 * ⟪ee h c z, fo H s n K m h o.1 o.2.1⟫) + ⟪ee h c z, fo H s n K m h o.1 o.2.1⟫ ^ 2 := fun o => by
    have := split (s := s) (n := n) S z o.1 o.2.1
    simp only [wv]; rw [this]; ring
  rw [e1]
  simp only [e2]
  rw [int3 lQ.integrable_sq ((mulI lQ lf).const_mul _) lf.integrable_sq, integral_const_mul, Q0_sq N S f2 inv hν c0, Nz, Rm, norm_smul,
    mul_pow, norm_eq_abs, sq_abs]
  ring

end moments

end RTS.GsrDef
