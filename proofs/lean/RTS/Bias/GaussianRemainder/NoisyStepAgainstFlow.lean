import RTS.Bias.GaussianRemainder.KickDifferences
import RTS.Bias.NoisyChain.NoisyBiasSource

/-!
# One noisy step against the exact flow on the Gaussian (paper: `thm:gauss`)

* `Sm C B F`: a function on the phase space with first differences controlled by `(R, q)` and second differences controlled in `E × E`, with constants
  that grow like `e^{B|x|}`. The class is stable under the exact flow (`Sm.flow`).
* `noise1`, `noise2`: the noise of one step changes the mean weight and the weighted mean of such a function by `O(σ² t²)`. The first order in the noise
  vanishes because the Gaussian law is symmetric.
* `step_err`: one weighted noisy step differs from the exact flow by `O(t³ + σ² t²)`.
* `run_err`: `k` weighted noisy steps differ from the exact flow by `O(t² + σ² t)` for `k t ≤ S`.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped RealInnerProductSpace

namespace RTS.CausticStep
open Sampler FlowMap FlowSteps RadialChain GaussianStart ShadowThm ShadowGauss ShadowEnergy BiasTame BiasOne BiasRun BiasPath BiasExp BiasSource BiasGauss
  CausticOde CausticMean CausticSol CausticKick

/-! ### Differences of the end of one step -/

section det
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The state after one DKD step from `z` when the kick field at the midpoint is `b`. -/
noncomputable def dk (t : ℝ) (z : Phase E) (b : E) : Phase E :=
  (z.1 + (t / 2) • (z.2 : E) + (t / 2) • (KK (t • b) z.2 : E), KK (t • b) z.2)

theorem mid_norm {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (z : Phase E) : ‖z.1 + (t / 2) • (z.2 : E)‖ ≤ ‖z.1‖ + 1 := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_dir, mul_one, Real.norm_of_nonneg (by linarith)]; linarith

theorem dk_norm {t : ℝ} (t0 : 0 ≤ t) (z : Phase E) (b : E) : ‖(dk t z b).1‖ ≤ ‖z.1‖ + t := by
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  rw [norm_smul, norm_smul, norm_dir, norm_dir, Real.norm_of_nonneg (by linarith)]; linarith

theorem dk_red {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (z : Phase E) (b b₁ : E) :
    ‖red (dk t z b₁) - red (dk t z b)‖ ≤ (‖z.1‖ + 1) * ‖(KK (t • b₁) z.2 : E) - KK (t • b) z.2‖ := by
  have ny := mid_norm t0 t1 z
  obtain ⟨y, hy⟩ : ∃ y, y = z.1 + (t / 2) • (z.2 : E) := ⟨_, rfl⟩
  have e : ∀ b : E, red (dk t z b) = (‖y‖ ^ 2 + t * ⟪y, (KK (t • b) z.2 : E)⟫ + t ^ 2 / 4, ⟪y, (KK (t • b) z.2 : E)⟫ + t / 2) := fun b => by
    simp only [red, dk, ← hy]
    refine Prod.ext ?_ ?_
    · simp only
      rw [norm_add_sq_real, real_inner_smul_right, norm_smul, norm_dir, mul_one, Real.norm_eq_abs, sq_abs]; ring
    · simp only
      rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_dir]; ring
  rw [← hy] at ny
  rw [e, e]
  have d : |⟪y, (KK (t • b₁) z.2 : E)⟫ - ⟪y, (KK (t • b) z.2 : E)⟫| ≤ (‖z.1‖ + 1) * ‖(KK (t • b₁) z.2 : E) - KK (t • b) z.2‖ := by
    rw [← inner_sub_right]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ny (norm_nonneg _))
  refine norm_prod_le_iff.mpr ⟨?_, ?_⟩
  · simp only [Prod.fst_sub, Real.norm_eq_abs]
    rw [show ‖y‖ ^ 2 + t * ⟪y, (KK (t • b₁) z.2 : E)⟫ + t ^ 2 / 4 - (‖y‖ ^ 2 + t * ⟪y, (KK (t • b) z.2 : E)⟫ + t ^ 2 / 4) =
      t * (⟪y, (KK (t • b₁) z.2 : E)⟫ - ⟪y, (KK (t • b) z.2 : E)⟫) by ring, abs_mul, abs_of_nonneg t0]
    exact (mul_le_of_le_one_left (abs_nonneg _) t1).trans d
  · simp only [Prod.snd_sub, Real.norm_eq_abs]
    rwa [add_sub_add_right_eq_sub]

theorem half_le {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (d : E) : ‖(((t / 2) • d, d) : E × E)‖ ≤ ‖d‖ := by
  refine norm_prod_le_iff.mpr ⟨?_, le_rfl⟩
  simp only
  rw [norm_smul, Real.norm_of_nonneg (by linarith)]
  exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)

theorem dk_emb {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (z : Phase E) (b b₁ : E) :
    ‖emb (dk t z b₁) - emb (dk t z b)‖ ≤ ‖(KK (t • b₁) z.2 : E) - KK (t • b) z.2‖ := by
  have e : emb (dk t z b₁) - emb (dk t z b) = ((t / 2) • ((KK (t • b₁) z.2 : E) - KK (t • b) z.2), (KK (t • b₁) z.2 : E) - KK (t • b) z.2) := by
    simp only [emb, dk, Prod.mk_sub_mk]
    refine Prod.ext ?_ rfl
    simp only; module
  rw [e]; exact half_le t0 t1 _

theorem dk_emb2 {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (z : Phase E) (b b₁ b₂ : E) :
    ‖emb (dk t z b₁) + emb (dk t z b₂) - (2 : ℝ) • emb (dk t z b)‖ ≤ ‖(KK (t • b₁) z.2 : E) + KK (t • b₂) z.2 - (2 : ℝ) • (KK (t • b) z.2 : E)‖ := by
  have e : emb (dk t z b₁) + emb (dk t z b₂) - (2 : ℝ) • emb (dk t z b) =
      ((t / 2) • ((KK (t • b₁) z.2 : E) + KK (t • b₂) z.2 - (2 : ℝ) • (KK (t • b) z.2 : E)),
        (KK (t • b₁) z.2 : E) + KK (t • b₂) z.2 - (2 : ℝ) • (KK (t • b) z.2 : E)) := by
    simp only [emb, dk, Prod.mk_add_mk, Prod.smul_mk, Prod.mk_sub_mk]
    refine Prod.ext ?_ rfl
    simp only; module
  rw [e]; exact half_le t0 t1 _

/-! ### The class of test functions -/

/-- First differences bounded by the difference of `(R, q) = (|x|², x·u)`, second differences bounded in `E × E`, with constants `C e^{B b}` on `|x| ≤ b`. -/
structure Sm (C B : ℝ) (F : Phase E → ℝ) : Prop where
  bd : ∀ z, |F z| ≤ C * exp (B * ‖z.1‖)
  lip : ∀ b, ∀ z z' : Phase E, ‖z.1‖ ≤ b → ‖z'.1‖ ≤ b → |F z - F z'| ≤ C * exp (B * b) * ‖red z - red z'‖
  sd : ∀ b, ∀ z z₁ z₂ : Phase E, ‖z.1‖ ≤ b → ‖z₁.1‖ ≤ b → ‖z₂.1‖ ≤ b →
    |F z₁ + F z₂ - 2 * F z| ≤ C * exp (B * b) * (‖emb z₁ - emb z‖ ^ 2 + ‖emb z₂ - emb z‖ ^ 2 + ‖emb z₁ + emb z₂ - (2 : ℝ) • emb z‖)

variable {C B : ℝ} {F : Phase E → ℝ}

theorem Sm.mono (h : Sm C B F) (C0 : 0 ≤ C) {C' B' : ℝ} (hC : C ≤ C') (hB : B ≤ B') : Sm C' B' F where
  bd z := (h.bd z).trans (by have := C0.trans hC; gcongr)
  lip b z z' hz hz' := (h.lip b z z' hz hz').trans (by have := (norm_nonneg _).trans hz; have := C0.trans hC; gcongr)
  sd b z z₁ z₂ hz h1 h2 := (h.sd b z z₁ z₂ hz h1 h2).trans (by have := (norm_nonneg _).trans hz; have := C0.trans hC; gcongr)

theorem Sm.const (k : ℝ) : Sm |k| 0 (fun _ : Phase E => k) where
  bd z := by simp
  lip b z z' _ _ := by rw [sub_self, abs_zero]; positivity
  sd b z z₁ z₂ _ _ _ := by rw [show k + k - 2 * k = 0 by ring, abs_zero]; positivity

theorem Sm.add (h : Sm C B F) (C0 : 0 ≤ C) (B0 : 0 ≤ B) {C' B' : ℝ} (C0' : 0 ≤ C') (B0' : 0 ≤ B') {F' : Phase E → ℝ} (h' : Sm C' B' F') :
    Sm (C + C') (B + B') fun z => F z + F' z := by
  have h := h.mono C0 le_rfl (show B ≤ B + B' by linarith)
  have h' := h'.mono C0' le_rfl (show B' ≤ B + B' by linarith)
  refine ⟨fun z => ?_, fun b z z' hz hz' => ?_, fun b z z₁ z₂ hz h1 h2 => ?_⟩
  · rw [add_mul]; exact (abs_add_le _ _).trans (add_le_add (h.bd z) (h'.bd z))
  · rw [add_mul, add_mul, show F z + F' z - (F z' + F' z') = (F z - F z') + (F' z - F' z') by ring]
    exact (abs_add_le _ _).trans (add_le_add (h.lip b z z' hz hz') (h'.lip b z z' hz hz'))
  · rw [add_mul, add_mul, show F z₁ + F' z₁ + (F z₂ + F' z₂) - 2 * (F z + F' z) = (F z₁ + F z₂ - 2 * F z) + (F' z₁ + F' z₂ - 2 * F' z) by ring]
    exact (abs_add_le _ _).trans (add_le_add (h.sd b z z₁ z₂ hz h1 h2) (h'.sd b z z₁ z₂ hz h1 h2))

theorem Sm.smul (h : Sm C B F) (k : ℝ) : Sm (|k| * C) B fun z => k * F z := by
  refine ⟨fun z => ?_, fun b z z' hz hz' => ?_, fun b z z₁ z₂ hz h1 h2 => ?_⟩
  · rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (h.bd z) (abs_nonneg _)
  · rw [← mul_sub, abs_mul, mul_assoc |k|, mul_assoc |k|]; exact mul_le_mul_of_nonneg_left (h.lip b z z' hz hz') (abs_nonneg _)
  · rw [show k * F z₁ + k * F z₂ - 2 * (k * F z) = k * (F z₁ + F z₂ - 2 * F z) by ring, abs_mul, mul_assoc |k|, mul_assoc |k|]
    exact mul_le_mul_of_nonneg_left (h.sd b z z₁ z₂ hz h1 h2) (abs_nonneg _)

theorem Sm.cont (h : Sm C B F) : Continuous F := by
  rw [continuous_iff_continuousAt]
  intro z
  have cr : Continuous (red : Phase E → ℝ × ℝ) := by unfold red; fun_prop
  have k1 : Tendsto (fun z' : Phase E => C * exp (B * (‖z.1‖ + 1)) * ‖red z' - red z‖) (𝓝 z) (𝓝 0) := by
    have : Tendsto (fun z' : Phase E => C * exp (B * (‖z.1‖ + 1)) * ‖red z' - red z‖) (𝓝 z) (𝓝 (C * exp (B * (‖z.1‖ + 1)) * ‖red z - red z‖)) :=
      (continuous_const.mul (cr.sub continuous_const).norm).tendsto z
    rwa [sub_self, norm_zero, mul_zero] at this
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ k1
  have k2 : ∀ᶠ z' : Phase E in 𝓝 z, ‖z'.1‖ < ‖z.1‖ + 1 := (continuous_fst.norm.tendsto z).eventually (gt_mem_nhds (by linarith))
  filter_upwards [k2] with z' hz'
  exact h.lip _ z' z hz'.le (by linarith)

/-- The first difference of a test function at the ends of two steps. -/
theorem Sm.dk1 [FiniteDimensional ℝ E] (h : Sm C B F) (C0 : 0 ≤ C) (B0 : 0 ≤ B) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (z : Phase E) {b b₁ w v : E} (hw : t • b = w)
    (h₁ : t • b₁ = w + v) :
    |F (dk t z b₁) - F (dk t z b)| ≤ C * exp (B * ‖z.1‖ + B) * ((‖z.1‖ + 1) * (2 * ‖v‖ * exp (2 * ‖w‖))) := by
  have k := kick1 w v z.2 (t := 1) ⟨zero_le_one, le_rfl⟩
  rw [one_smul, one_smul] at k
  have r := dk_red t0 t1 z b b₁
  rw [hw, h₁] at r
  have l := h.lip (‖z.1‖ + 1) _ _ ((dk_norm t0 z b₁).trans (by linarith)) ((dk_norm t0 z b).trans (by linarith))
  rw [mul_add, mul_one] at l
  exact l.trans (mul_le_mul_of_nonneg_left (r.trans (mul_le_mul_of_nonneg_left k (by positivity))) (by positivity))

/-- The second difference. -/
theorem Sm.dk2 [FiniteDimensional ℝ E] (h : Sm C B F) (C0 : 0 ≤ C) (B0 : 0 ≤ B) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (z : Phase E) {b b₁ b₂ w v : E}
    (hw : t • b = w) (h₁ : t • b₁ = w + v) (h₂ : t • b₂ = w - v) :
    |F (dk t z b₁) + F (dk t z b₂) - 2 * F (dk t z b)| ≤ C * exp (B * ‖z.1‖ + B) * (16 * ‖v‖ ^ 2 * exp (7 * ‖w‖)) := by
  have k := kick1 w v z.2 (t := 1) ⟨zero_le_one, le_rfl⟩
  have k' := kick1 w (-v) z.2 (t := 1) ⟨zero_le_one, le_rfl⟩
  have k2 := kick2 w v z.2 (t := 1) ⟨zero_le_one, le_rfl⟩
  rw [← sub_eq_add_neg, norm_neg] at k'
  rw [one_smul, one_smul] at k k'
  rw [one_smul, one_smul, one_smul] at k2
  have a1 := dk_emb t0 t1 z b b₁
  have a2 := dk_emb t0 t1 z b b₂
  have a3 := dk_emb2 t0 t1 z b b₁ b₂
  rw [hw, h₁] at a1
  rw [hw, h₂] at a2
  rw [hw, h₁, h₂] at a3
  have l := h.sd (‖z.1‖ + 1) _ _ _ ((dk_norm t0 z b).trans (by linarith)) ((dk_norm t0 z b₁).trans (by linarith)) ((dk_norm t0 z b₂).trans (by linarith))
  rw [show B * (‖z.1‖ + 1) = B * ‖z.1‖ + B by ring] at l
  refine l.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have s1 := pow_le_pow_left₀ (norm_nonneg _) (a1.trans k) 2
  have s2 := pow_le_pow_left₀ (norm_nonneg _) (a2.trans k') 2
  have y1 : exp (2 * ‖w‖) ^ 2 ≤ exp (7 * ‖w‖) := by
    rw [← exp_nat_mul]; exact exp_le_exp.mpr (by push_cast; linarith [norm_nonneg w])
  calc _ ≤ (2 * ‖v‖ * exp (2 * ‖w‖)) ^ 2 + (2 * ‖v‖ * exp (2 * ‖w‖)) ^ 2 + 8 * ‖v‖ ^ 2 * exp (7 * ‖w‖) := add_le_add (add_le_add s1 s2) (a3.trans k2)
    _ = 8 * ‖v‖ ^ 2 * exp (2 * ‖w‖) ^ 2 + 8 * ‖v‖ ^ 2 * exp (7 * ‖w‖) := by ring
    _ ≤ 8 * ‖v‖ ^ 2 * exp (7 * ‖w‖) + 8 * ‖v‖ ^ 2 * exp (7 * ‖w‖) := by gcongr
    _ = _ := by ring

/-- The class is stable under the exact flow, uniformly for times in `[0, S]`. -/
theorem Sm.flow [FiniteDimensional ℝ E] {c : ℝ} (c0 : 0 ≤ c) (c1 : c ≤ 1) {S : ℝ} (S0 : 0 ≤ S) (B0 : 0 ≤ B) : ∃ C' B' : ℝ, 0 ≤ C' ∧ 0 ≤ B' ∧
    ∀ (C : ℝ) (F : Phase E → ℝ), 0 ≤ C → Sm C B F → ∀ r ∈ Icc 0 S, Sm (C * C') B' fun z => F (FlowMap.flow (pull c) r z) := by
  have e : EB fun b => exp (B * b + B * S) * ((1 + (2 + (b + S)) * S) * exp (2 * S * b + (2 + 2 * S) * S) ^ 3) :=
    (EB.exp B0 _).mul (((EB.const 1).add (((EB.const 2).add (EB.id.add (EB.const S))).mul (EB.const S))).mul ((EB.exp (by positivity) _).pow 3))
  obtain ⟨C', B', C0', B0', hE⟩ := e
  have hE' : ∀ b, 0 ≤ b → exp (B * (b + S)) * ((1 + (2 + (b + S)) * S) * exp ((2 + 2 * (b + S)) * S) ^ 3) ≤ C' * exp (B' * b) := fun b hb => by
    have := (le_abs_self _).trans (hE b hb)
    beta_reduce at this
    rwa [show B * b + B * S = B * (b + S) by ring, show 2 * S * b + (2 + 2 * S) * S = (2 + 2 * (b + S)) * S by ring] at this
  refine ⟨C', B', C0', B0', fun C F C0 h r hr => ?_⟩
  have nf : ∀ {b : ℝ} (z : Phase E), ‖z.1‖ ≤ b → ‖(FlowMap.flow (pull c) r z).1‖ ≤ b + S := fun z hz => by
    have := norm_flow_le (pull_lip c) r z
    rw [abs_of_nonneg hr.1] at this; linarith [hr.2]
  have le1 : ∀ b, 0 ≤ b → 1 ≤ exp ((2 + 2 * (b + S)) * S) ∧ 1 ≤ 1 + (2 + (b + S)) * S := fun b hb =>
    ⟨one_le_exp (by positivity), by have : 0 ≤ (2 + (b + S)) * S := by positivity
                                    linarith⟩
  refine ⟨fun z => ?_, fun b z z' hz hz' => ?_, fun b z z₁ z₂ hz h1 h2 => ?_⟩
  · have n0 := norm_nonneg z.1
    obtain ⟨l1, l2⟩ := le1 _ n0
    have p3 : 1 ≤ exp ((2 + 2 * (‖z.1‖ + S)) * S) ^ 3 := one_le_pow₀ l1
    calc _ ≤ C * exp (B * (‖z.1‖ + S)) := (h.bd _).trans (by have := nf z le_rfl; gcongr)
      _ ≤ C * (exp (B * (‖z.1‖ + S)) * ((1 + (2 + (‖z.1‖ + S)) * S) * exp ((2 + 2 * (‖z.1‖ + S)) * S) ^ 3)) := by
        refine mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (exp_pos _).le (one_le_mul_of_one_le_of_one_le l2 p3)) C0
      _ ≤ C * (C' * exp (B' * ‖z.1‖)) := mul_le_mul_of_nonneg_left (hE' _ n0) C0
      _ = _ := by ring
  · have b0 : 0 ≤ b := (norm_nonneg _).trans hz
    obtain ⟨l1, l2⟩ := le1 _ b0
    have s := ShadowRate.stable c0 c1 hr.1 (ϱ := b + S) (z := z) (z' := z') (by linarith [hr.2]) (by linarith [hr.2])
    rw [dist_eq_norm, dist_eq_norm] at s
    have s' : ‖red (FlowMap.flow (pull c) r z) - red (FlowMap.flow (pull c) r z')‖ ≤ ‖red z - red z'‖ * exp ((2 + 2 * (b + S)) * S) :=
      s.trans (by have := hr.2; gcongr)
    have p3 : exp ((2 + 2 * (b + S)) * S) ≤ exp ((2 + 2 * (b + S)) * S) ^ 3 := le_self_pow₀ l1 (by norm_num)
    calc _ ≤ C * exp (B * (b + S)) * (‖red z - red z'‖ * exp ((2 + 2 * (b + S)) * S)) :=
          (h.lip (b + S) _ _ (nf z hz) (nf z' hz')).trans (mul_le_mul_of_nonneg_left s' (by positivity))
      _ = C * (exp (B * (b + S)) * (1 * exp ((2 + 2 * (b + S)) * S))) * ‖red z - red z'‖ := by ring
      _ ≤ C * (exp (B * (b + S)) * ((1 + (2 + (b + S)) * S) * exp ((2 + 2 * (b + S)) * S) ^ 3)) * ‖red z - red z'‖ := by gcongr
      _ ≤ C * (C' * exp (B' * b)) * ‖red z - red z'‖ := by have := hE' b b0; gcongr
      _ = _ := by ring
  · have b0 : 0 ≤ b := (norm_nonneg _).trans hz
    obtain ⟨l1, l2⟩ := le1 _ b0
    have l := h.sd (b + S) _ _ _ (nf z hz) (nf z₁ h1) (nf z₂ h2)
    have d1 := flow_lip c0 c1 (z := z₁) (z' := z) (ϱ := b + S) (by linarith) hr
    have d2 := flow_lip c0 c1 (z := z₂) (z' := z) (ϱ := b + S) (by linarith) hr
    have d3 := flow_sd c0 c1 (z := z) (z₁ := z₁) (z₂ := z₂) (ϱ := b + S) (by linarith) hr
    refine l.trans ?_
    generalize ‖emb (FlowMap.flow (pull c) r z₁) + emb (FlowMap.flow (pull c) r z₂) - (2 : ℝ) • emb (FlowMap.flow (pull c) r z)‖ = s3 at d3 ⊢
    have p1 := pow_le_pow_left₀ (norm_nonneg _) d1 2
    have p2 := pow_le_pow_left₀ (norm_nonneg _) d2 2
    generalize ‖emb (FlowMap.flow (pull c) r z₁) - emb (FlowMap.flow (pull c) r z)‖ = s1 at p1 ⊢
    generalize ‖emb (FlowMap.flow (pull c) r z₂) - emb (FlowMap.flow (pull c) r z)‖ = s2 at p2 ⊢
    have q := hE' b b0
    have q0 := norm_nonneg (emb z₁ - emb z)
    have q1 := norm_nonneg (emb z₂ - emb z)
    have q2 := norm_nonneg (emb z₁ + emb z₂ - (2 : ℝ) • emb z)
    generalize ‖emb z₁ - emb z‖ = u1 at *
    generalize ‖emb z₂ - emb z‖ = u2 at *
    generalize ‖emb z₁ + emb z₂ - (2 : ℝ) • emb z‖ = u3 at *
    generalize exp ((2 + 2 * (b + S)) * S) = Λ at *
    have Λ0 : 0 ≤ Λ := by linarith
    have Λ2 : Λ ^ 2 ≤ Λ ^ 3 := pow_le_pow_right₀ l1 (by norm_num)
    have Λ1 : Λ ≤ Λ ^ 3 := le_self_pow₀ l1 (by norm_num)
    have k0 : 0 ≤ (2 + (b + S)) * S := by positivity
    have main : s1 ^ 2 + s2 ^ 2 + s3 ≤ (1 + (2 + (b + S)) * S) * Λ ^ 3 * (u1 ^ 2 + u2 ^ 2 + u3) := by
      have x1 : u1 ^ 2 * Λ ^ 2 ≤ u1 ^ 2 * Λ ^ 3 := by gcongr
      have x2 : u2 ^ 2 * Λ ^ 2 ≤ u2 ^ 2 * Λ ^ 3 := by gcongr
      have x3 : u3 * Λ ≤ u3 * Λ ^ 3 := by gcongr
      have x4 : 0 ≤ (2 + (b + S)) * S * Λ ^ 3 * u3 := by positivity
      rw [mul_pow] at p1 p2
      calc _ ≤ u1 ^ 2 * Λ ^ 2 + u2 ^ 2 * Λ ^ 2 + (u3 + (2 + (b + S)) * Λ ^ 2 * (u1 ^ 2 + u2 ^ 2) * S) * Λ := add_le_add (add_le_add p1 p2) d3
        _ ≤ u1 ^ 2 * Λ ^ 3 + u2 ^ 2 * Λ ^ 3 + u3 * Λ ^ 3 + (2 + (b + S)) * S * Λ ^ 3 * (u1 ^ 2 + u2 ^ 2) := by linarith
        _ ≤ _ := by linarith
    calc _ ≤ C * exp (B * (b + S)) * ((1 + (2 + (b + S)) * S) * Λ ^ 3 * (u1 ^ 2 + u2 ^ 2 + u3)) := mul_le_mul_of_nonneg_left main (by positivity)
      _ = C * (exp (B * (b + S)) * ((1 + (2 + (b + S)) * S) * Λ ^ 3)) * (u1 ^ 2 + u2 ^ 2 + u3) := by ring
      _ ≤ C * (C' * exp (B' * b)) * (u1 ^ 2 + u2 ^ 2 + u3) := by gcongr
      _ = _ := by ring

end det

/-! ### Symmetric means over the noise -/

theorem exp_d1 {x y Λ : ℝ} (hx : |x| ≤ Λ) (hy : |y| ≤ Λ) : |exp x - exp y| ≤ |x - y| * exp Λ := by
  have key : ∀ {x y : ℝ}, |x| ≤ Λ → y ≤ x → |exp x - exp y| ≤ |x - y| * exp Λ := fun {x y} hx h => by
    rw [abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr h)), abs_of_nonneg (sub_nonneg.mpr h)]
    have e : exp y = exp x * exp (y - x) := by rw [← exp_add]; ring_nf
    have := add_one_le_exp (y - x)
    have x1 : exp x ≤ exp Λ := exp_le_exp.mpr ((le_abs_self x).trans hx)
    calc exp x - exp y = exp x * (1 - exp (y - x)) := by rw [e]; ring
      _ ≤ exp x * (x - y) := mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
      _ ≤ exp Λ * (x - y) := mul_le_mul_of_nonneg_right x1 (by linarith)
      _ = _ := mul_comm _ _
  rcases le_total y x with h | h
  · exact key hx h
  · rw [abs_sub_comm (exp x), abs_sub_comm x]; exact key hy h

theorem exp_d2 {x o Λ : ℝ} (hx : |x| ≤ Λ) (ho : |o| ≤ Λ) : |exp x - exp o - exp o * (x - o)| ≤ (x - o) ^ 2 * exp Λ := by
  have e : ∀ x y : ℝ, exp x * (1 + (y - x)) ≤ exp y := fun x y => by
    have := mul_le_mul_of_nonneg_left (add_one_le_exp (y - x)) (exp_pos x).le
    rw [← exp_add, add_sub_cancel] at this; linarith
  have a1 := e o x
  have a2 := e x o
  have a3 := exp_d1 hx ho
  have a4 : (exp x - exp o) * (x - o) ≤ |x - o| * exp Λ * |x - o| := (le_abs_self _).trans (by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right a3 (abs_nonneg _))
  have a5 : |x - o| * exp Λ * |x - o| = (x - o) ^ 2 * exp Λ := by rw [← sq_abs (x - o)]; ring
  rw [abs_of_nonneg (by linarith)]
  linarith

theorem exp_sd {x y o Λ : ℝ} (hx : |x| ≤ Λ) (hy : |y| ≤ Λ) (ho : |o| ≤ Λ) :
    |exp x + exp y - 2 * exp o| ≤ ((x - o) ^ 2 + (y - o) ^ 2 + |x + y - 2 * o|) * exp Λ := by
  have e : exp x + exp y - 2 * exp o = (exp x - exp o - exp o * (x - o)) + (exp y - exp o - exp o * (y - o)) + exp o * (x + y - 2 * o) := by ring
  rw [e]
  have a3 : |exp o * (x + y - 2 * o)| ≤ |x + y - 2 * o| * exp Λ := by
    rw [abs_mul, abs_of_pos (exp_pos _), mul_comm]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr ((le_abs_self o).trans ho)) (abs_nonneg _)
  calc _ ≤ (x - o) ^ 2 * exp Λ + (y - o) ^ 2 * exp Λ + |x + y - 2 * o| * exp Λ :=
        (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (exp_d2 hx ho) (exp_d2 hy ho))) a3)
    _ = _ := by ring

section mean
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable (E) in
/-- A moment of the noise. -/
noncomputable def mo (m : ℝ) : ℝ := ∫ ζ : E, (1 + ‖ζ‖) ^ 2 * exp (m * ‖ζ‖) ∂stdGaussian E

theorem mo_nonneg (m : ℝ) : 0 ≤ mo E m := integral_nonneg fun _ => by positivity

theorem mean_bd {f : E → ℝ} (mf : Measurable f) {k m : ℝ} (k0 : 0 ≤ k) (h : ∀ ζ, |f ζ| ≤ k * ((1 + ‖ζ‖) ^ 2 * exp (m * ‖ζ‖))) :
    Integrable f (stdGaussian E) ∧ |∫ ζ, f ζ ∂stdGaussian E| ≤ k * mo E m := by
  have i := (AvgGauss.integrable_weight (E := E) 2 m).const_mul k
  have hf : Integrable f (stdGaussian E) := i.mono' mf.aestronglyMeasurable (.of_forall h)
  refine ⟨hf, (abs_integral_le_integral_abs).trans ((integral_mono hf.abs i h).trans (le_of_eq ?_))⟩
  rw [integral_const_mul, mo]

theorem sq_le_one_add (ζ : E) : ‖ζ‖ ^ 2 ≤ (1 + ‖ζ‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2

/-- The noise changes the mean of `e^{g}` in the second order only. -/
theorem sym1 {g : E → ℝ} (mg : Measurable g) {s l₀ l₁ l₂ m : ℝ} (m0 : 0 ≤ m) (l20 : 0 ≤ l₂) (h1 : ∀ ζ, |g ζ - g 0| ≤ l₁ * (s * ‖ζ‖))
    (h2 : ∀ ζ, |g ζ + g (-ζ) - 2 * g 0| ≤ l₂ * (s * ‖ζ‖) ^ 2) (h0 : ∀ ζ, |g ζ| ≤ l₀ + m * ‖ζ‖) :
    |∫ ζ, exp (g ζ) ∂stdGaussian E - exp (g 0)| ≤ s ^ 2 * (exp l₀ * (l₁ ^ 2 + l₂) * mo E m) := by
  have i1 : Integrable (fun ζ => exp (g ζ)) (stdGaussian E) := (mean_bd (k := exp l₀) (m := m) mg.exp (exp_pos _).le fun ζ => by
    rw [abs_of_pos (exp_pos _)]
    have a1 : exp (g ζ) ≤ exp l₀ * exp (m * ‖ζ‖) := by rw [← exp_add]; exact exp_le_exp.mpr ((le_abs_self _).trans (h0 ζ))
    have a2 : (1 : ℝ) ≤ (1 + ‖ζ‖) ^ 2 := one_le_pow₀ (by linarith [norm_nonneg ζ])
    refine a1.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (exp_pos _).le a2) (exp_pos _).le)).1
  have i2 : Integrable (fun ζ => exp (g (-ζ))) (stdGaussian E) := by
    have := (AvgGauss.map_neg (E := E)) ▸ i1
    exact (integrable_map_measure mg.exp.aestronglyMeasurable measurable_neg.aemeasurable).mp this
  have e1 : ∫ ζ, exp (g (-ζ)) ∂stdGaussian E = ∫ ζ, exp (g ζ) ∂stdGaussian E := AvgGauss.integral_neg fun ζ => exp (g ζ)
  have pw : ∀ ζ, |exp (g ζ) + exp (g (-ζ)) - 2 * exp (g 0)| ≤ s ^ 2 * (exp l₀ * (2 * l₁ ^ 2 + l₂)) * ((1 + ‖ζ‖) ^ 2 * exp (m * ‖ζ‖)) := fun ζ => by
    have a0 := h0 0
    have a1 := h0 (-ζ)
    have b1 := h1 (-ζ)
    rw [norm_neg] at a1 b1
    rw [norm_zero, mul_zero, add_zero] at a0
    have := mul_nonneg m0 (norm_nonneg ζ)
    refine (exp_sd (h0 ζ) a1 (a0.trans (by linarith))).trans ?_
    have c1 : (g ζ - g 0) ^ 2 ≤ (l₁ * (s * ‖ζ‖)) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h1 ζ) 2
    have c2 : (g (-ζ) - g 0) ^ 2 ≤ (l₁ * (s * ‖ζ‖)) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) b1 2
    rw [exp_add]
    calc _ ≤ ((l₁ * (s * ‖ζ‖)) ^ 2 + (l₁ * (s * ‖ζ‖)) ^ 2 + l₂ * (s * ‖ζ‖) ^ 2) * (exp l₀ * exp (m * ‖ζ‖)) :=
          mul_le_mul_of_nonneg_right (add_le_add (add_le_add c1 c2) (h2 ζ)) (by positivity)
      _ = s ^ 2 * (exp l₀ * (2 * l₁ ^ 2 + l₂)) * (‖ζ‖ ^ 2 * exp (m * ‖ζ‖)) := by ring
      _ ≤ _ := by have := sq_le_one_add ζ; gcongr
  have r := (mean_bd (((mg.exp).add ((mg.comp measurable_neg).exp)).sub_const _) (by positivity) pw).2
  have e2 : ∫ ζ, (exp (g ζ) + exp (g (-ζ)) - 2 * exp (g 0)) ∂stdGaussian E = 2 * (∫ ζ, exp (g ζ) ∂stdGaussian E - exp (g 0)) := by
    have i3 : Integrable (fun ζ => exp (g ζ) + exp (g (-ζ))) (stdGaussian E) := i1.add i2
    rw [integral_sub i3 (integrable_const _), integral_add i1 i2, e1, integral_const, probReal_univ, one_smul]; ring
  change |∫ ζ, (exp (g ζ) + exp (g (-ζ)) - 2 * exp (g 0)) ∂stdGaussian E| ≤ _ at r
  rw [e2, abs_mul, abs_two] at r
  have m1 := mo_nonneg (E := E) m
  have : s ^ 2 * (exp l₀ * (2 * l₁ ^ 2 + l₂)) * mo E m ≤ 2 * (s ^ 2 * (exp l₀ * (l₁ ^ 2 + l₂) * mo E m)) := by
    have : 0 ≤ s ^ 2 * (exp l₀ * l₂ * mo E m) := by positivity
    linarith
  linarith

/-- The noise changes the weighted mean of `f` in the second order only. -/
theorem sym2 {f g : E → ℝ} (mf : Measurable f) (mg : Measurable g) {s l₀ l₁ k₁ k₂ m : ℝ} (s0 : 0 ≤ s) (m0 : 0 ≤ m) (l10 : 0 ≤ l₁) (k10 : 0 ≤ k₁)
    (k20 : 0 ≤ k₂) (h1 : ∀ ζ, |g ζ - g 0| ≤ l₁ * (s * ‖ζ‖)) (h0 : ∀ ζ, |g ζ| ≤ l₀ + m * ‖ζ‖) (f1 : ∀ ζ, |f ζ - f 0| ≤ k₁ * (s * ‖ζ‖))
    (f2 : ∀ ζ, |f ζ + f (-ζ) - 2 * f 0| ≤ k₂ * (s * ‖ζ‖) ^ 2) :
    |∫ ζ, exp (g ζ) * f ζ ∂stdGaussian E - (∫ ζ, exp (g ζ) ∂stdGaussian E) * f 0| ≤ s ^ 2 * (exp l₀ * (l₁ * k₁ + k₂) * mo E m) := by
  have wt1 : ∀ ζ : E, (1 : ℝ) ≤ (1 + ‖ζ‖) ^ 2 := fun ζ => one_le_pow₀ (by linarith [norm_nonneg ζ])
  have wt2 : ∀ ζ : E, ‖ζ‖ ≤ (1 + ‖ζ‖) ^ 2 := fun ζ => by nlinarith [norm_nonneg ζ]
  have eg : ∀ ζ, exp (g ζ) ≤ exp l₀ * exp (m * ‖ζ‖) := fun ζ => by rw [← exp_add]; exact exp_le_exp.mpr ((le_abs_self _).trans (h0 ζ))
  have em1 : ∀ ζ : E, 1 ≤ exp (m * ‖ζ‖) := fun ζ => one_le_exp (by positivity)
  have i1 : Integrable (fun ζ => exp (g ζ)) (stdGaussian E) := (mean_bd (k := exp l₀) (m := m) mg.exp (exp_pos _).le fun ζ => by
    rw [abs_of_pos (exp_pos _)]
    exact (eg ζ).trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (exp_pos _).le (wt1 ζ)) (exp_pos _).le)).1
  have fd : ∀ ζ, |f ζ - f 0| ≤ k₁ * s * (1 + ‖ζ‖) ^ 2 := fun ζ => (f1 ζ).trans (by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (wt2 ζ) s0) k10)
  have i2 : Integrable (fun ζ => f ζ - f 0) (stdGaussian E) := (mean_bd (k := k₁ * s) (m := m) (mf.sub_const _) (by positivity) fun ζ => (fd ζ).trans (by
    rw [← mul_assoc]; exact le_mul_of_one_le_right (by positivity) (em1 ζ))).1
  have i2' : Integrable (fun ζ => f (-ζ) - f 0) (stdGaussian E) := (mean_bd (k := k₁ * s) (m := m) ((mf.comp measurable_neg).sub_const _) (by positivity)
    fun ζ => by
      have := fd (-ζ); rw [norm_neg] at this
      exact this.trans (by rw [← mul_assoc]; exact le_mul_of_one_le_right (by positivity) (em1 ζ))).1
  -- the part with the change of the weight
  have p1 : ∀ ζ, |(exp (g ζ) - exp (g 0)) * (f ζ - f 0)| ≤ s ^ 2 * (exp l₀ * (l₁ * k₁)) * ((1 + ‖ζ‖) ^ 2 * exp (m * ‖ζ‖)) := fun ζ => by
    have a0 := h0 0
    rw [norm_zero, mul_zero, add_zero] at a0
    have := mul_nonneg m0 (norm_nonneg ζ)
    rw [abs_mul]
    have d := (exp_d1 (h0 ζ) (a0.trans (by linarith : l₀ ≤ l₀ + m * ‖ζ‖))).trans (mul_le_mul_of_nonneg_right (h1 ζ) (exp_pos _).le)
    calc _ ≤ l₁ * (s * ‖ζ‖) * exp (l₀ + m * ‖ζ‖) * (k₁ * (s * ‖ζ‖)) := mul_le_mul d (f1 ζ) (abs_nonneg _) (by positivity)
      _ = s ^ 2 * (exp l₀ * (l₁ * k₁)) * (‖ζ‖ ^ 2 * exp (m * ‖ζ‖)) := by rw [exp_add]; ring
      _ ≤ _ := by have := sq_le_one_add ζ; gcongr
  obtain ⟨j1, r1⟩ := mean_bd ((mg.exp.sub_const _).mul (mf.sub_const _)) (by positivity) p1
  replace j1 : Integrable (fun ζ => (exp (g ζ) - exp (g 0)) * (f ζ - f 0)) (stdGaussian E) := j1
  change |∫ ζ, (exp (g ζ) - exp (g 0)) * (f ζ - f 0) ∂stdGaussian E| ≤ _ at r1
  -- the symmetric part
  have p2 : ∀ ζ, |f ζ - f 0 + (f (-ζ) - f 0)| ≤ s ^ 2 * k₂ * ((1 + ‖ζ‖) ^ 2 * exp (m * ‖ζ‖)) := fun ζ => by
    rw [show f ζ - f 0 + (f (-ζ) - f 0) = f ζ + f (-ζ) - 2 * f 0 by ring]
    calc _ ≤ s ^ 2 * k₂ * (‖ζ‖ ^ 2 * 1) := (f2 ζ).trans (le_of_eq (by ring))
      _ ≤ _ := by have := sq_le_one_add ζ; have := em1 ζ; gcongr
  have r2 := (mean_bd ((mf.sub_const (f 0)).add ((mf.comp measurable_neg).sub_const (f 0))) (by positivity) p2).2
  have e2 : ∫ ζ, (f ζ - f 0 + (f (-ζ) - f 0)) ∂stdGaussian E = 2 * ∫ ζ, (f ζ - f 0) ∂stdGaussian E := by
    rw [integral_add i2 i2', AvgGauss.integral_neg fun ζ => f ζ - f 0]; ring
  change |∫ ζ, (f ζ - f 0 + (f (-ζ) - f 0)) ∂stdGaussian E| ≤ _ at r2
  rw [e2, abs_mul, abs_two] at r2
  have e : ∫ ζ, exp (g ζ) * f ζ ∂stdGaussian E - (∫ ζ, exp (g ζ) ∂stdGaussian E) * f 0 =
      ∫ ζ, (exp (g ζ) - exp (g 0)) * (f ζ - f 0) ∂stdGaussian E + exp (g 0) * ∫ ζ, (f ζ - f 0) ∂stdGaussian E := by
    have j2 : Integrable (fun ζ => exp (g 0) * (f ζ - f 0)) (stdGaussian E) := i2.const_mul _
    have j3 : Integrable (fun ζ => exp (g ζ) * f 0) (stdGaussian E) := i1.mul_const _
    have e3 : ∀ ζ, exp (g ζ) * f ζ = (exp (g ζ) - exp (g 0)) * (f ζ - f 0) + exp (g 0) * (f ζ - f 0) + exp (g ζ) * f 0 := fun ζ => by ring
    have j4 : Integrable (fun ζ => (exp (g ζ) - exp (g 0)) * (f ζ - f 0) + exp (g 0) * (f ζ - f 0)) (stdGaussian E) := j1.add j2
    simp only [e3]
    rw [integral_add j4 j3, integral_add j1 j2, integral_const_mul, integral_mul_const]; ring
  rw [e]
  have a0 := h0 0
  rw [norm_zero, mul_zero, add_zero] at a0
  have m1 := mo_nonneg (E := E) m
  have r3 : |exp (g 0) * ∫ ζ, (f ζ - f 0) ∂stdGaussian E| ≤ exp l₀ * (s ^ 2 * k₂ * mo E m) := by
    rw [abs_mul, abs_of_pos (exp_pos _)]
    have : 0 ≤ s ^ 2 * k₂ * mo E m := by positivity
    exact mul_le_mul (exp_le_exp.mpr ((le_abs_self _).trans a0)) (by linarith) (abs_nonneg _) (exp_pos _).le
  refine (abs_add_le _ _).trans ((add_le_add r1 r3).trans (le_of_eq (by ring)))

/-! ### One noisy step -/

local notation "cc" => (cod E : ℝ)⁻¹

theorem par_const {σ a t Sg : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (hσ : |σ| ≤ Sg) (ha : |a - 1| ≤ 1) : Par (E := E) (fun _ => σ) a t Sg 0 :=
  ⟨⟨measurable_const, fun _ => hσ, fun _ _ => by simp⟩, t0, t1, ha⟩

/-- The arguments of the kick with the noises `0`, `ζ` and `-ζ`. -/
theorem args (hD : 2 ≤ Module.finrank ℝ E) {σ a t Sg : ℝ} (p : Par (E := E) (fun _ => σ) a t Sg 0) (z : Phase E) (ζ : E) : ∃ w v : E,
    t • gn (scr (L0 : E → ℝ)) (fun _ => σ) a 0 (z.1 + (t / 2) • (z.2 : E)) = w ∧
    t • gn (scr (L0 : E → ℝ)) (fun _ => σ) a ζ (z.1 + (t / 2) • (z.2 : E)) = w + v ∧
    t • gn (scr (L0 : E → ℝ)) (fun _ => σ) a (-ζ) (z.1 + (t / 2) • (z.2 : E)) = w - v ∧ ‖w‖ ≤ 2 * (‖z.1‖ + 1) ∧ ‖v‖ ≤ 2 * (t * |σ| * ‖ζ‖) := by
  have ny := mid_norm p.t0 p.t1 z
  obtain ⟨c0, c1⟩ := c_bounds hD
  have a1 := abs_le.mp p.a1
  have t0 := p.t0
  have t1 := p.t1
  generalize z.1 + (t / 2) • (z.2 : E) = y at ny ⊢
  have ac : 0 ≤ a * cc ∧ a * cc ≤ 2 := ⟨mul_nonneg (by linarith [a1.1]) c0, by nlinarith [a1.1, a1.2]⟩
  refine ⟨_, (t * (a * cc) * σ) • ζ, rfl, ?_, ?_, ?_, ?_⟩
  · simp only [gn, scr_L0]; module
  · simp only [gn, scr_L0]; module
  · simp only [gn, scr_L0]
    rw [smul_zero, add_zero, norm_smul, norm_smul, norm_neg, Real.norm_of_nonneg t0, Real.norm_of_nonneg ac.1]
    calc t * (a * cc * ‖y‖) ≤ 1 * (2 * (‖z.1‖ + 1)) := mul_le_mul t1 (mul_le_mul ac.2 ny (norm_nonneg _) zero_le_two) (by have := ac.1; positivity) zero_le_one
      _ = _ := one_mul _
  · rw [norm_smul, norm_mul, norm_mul, Real.norm_of_nonneg t0, Real.norm_of_nonneg ac.1, Real.norm_eq_abs]
    calc t * (a * cc) * |σ| * ‖ζ‖ = a * cc * (t * |σ| * ‖ζ‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ac.2 (by positivity)

/-- The bounds for the exponent, as functions of `|x|`. -/
theorem gbounds (hD : 2 ≤ Module.finrank ℝ E) {Sg : ℝ} (Sg0 : 0 ≤ Sg) : ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ σ a t, Par (E := E) (fun _ => σ) a t Sg 0 → ∀ (z : Phase E) (ζ : E),
    |-wp L0 (fun _ => σ) a t ζ z - -wp L0 (fun _ => σ) a t 0 z| ≤ (‖z.1‖ + 1 + 2 * (cod E : ℝ)) * 2 * exp (6 * ‖z.1‖ + 6) * (t * |σ| * ‖ζ‖) ∧
    |-wp L0 (fun _ => σ) a t ζ z + -wp L0 (fun _ => σ) a t (-ζ) z - 2 * -wp L0 (fun _ => σ) a t 0 z| ≤
      32 * (‖z.1‖ + 1 + (cod E : ℝ)) * exp (16 * ‖z.1‖ + 16) * (t * |σ| * ‖ζ‖) ^ 2 ∧
    |-wp L0 (fun _ => σ) a t ζ z| ≤ C₁ * ‖z.1‖ + C₁ + 2 * Sg * ‖ζ‖ := by
  obtain ⟨C₁, C0, H⟩ := wp_bd (E := E) tame_L0 hD Sg0 0
  refine ⟨C₁, C0, fun σ a t p z ζ => ?_⟩
  obtain ⟨w, v, h0, h1, h2, nw, nv⟩ := args hD p z ζ
  have x0 := norm_nonneg z.1
  have s0 : 0 ≤ t * |σ| * ‖ζ‖ := by have := p.t0; positivity
  refine ⟨?_, ?_, ?_⟩
  · have k := e1_one p.t0 p.t1 z h0 h1
    rw [neg_sub_neg, abs_sub_comm]
    refine (show |wp L0 (fun _ => σ) a t ζ z - wp L0 (fun _ => σ) a t 0 z| ≤ _ from k).trans ?_
    have e1 : exp (3 * ‖w‖) ≤ exp (6 * ‖z.1‖ + 6) := exp_le_exp.mpr (by linarith)
    calc _ ≤ (‖z.1‖ + 1 + 2 * (cod E : ℝ)) * (2 * (t * |σ| * ‖ζ‖)) * exp (6 * ‖z.1‖ + 6) := by gcongr
      _ = _ := by ring
  · have k := e1_two p.t0 p.t1 z h0 h1 h2
    rw [show -wp L0 (fun _ => σ) a t ζ z + -wp L0 (fun _ => σ) a t (-ζ) z - 2 * -wp L0 (fun _ => σ) a t 0 z =
      -(wp L0 (fun _ => σ) a t ζ z + wp L0 (fun _ => σ) a t (-ζ) z - 2 * wp L0 (fun _ => σ) a t 0 z) by ring, abs_neg]
    refine (show |wp L0 (fun _ => σ) a t ζ z + wp L0 (fun _ => σ) a t (-ζ) z - 2 * wp L0 (fun _ => σ) a t 0 z| ≤ _ from k).trans ?_
    have e1 : exp (8 * ‖w‖) ≤ exp (16 * ‖z.1‖ + 16) := exp_le_exp.mpr (by linarith)
    calc _ ≤ 8 * (‖z.1‖ + 1 + (cod E : ℝ)) * (2 * (t * |σ| * ‖ζ‖)) ^ 2 * exp (16 * ‖z.1‖ + 16) := by gcongr
      _ = _ := by ring
  · rw [abs_neg]
    refine (H _ a t p ζ z).trans ?_
    have : 0 ≤ C₁ * (1 + ‖z.1‖) + 2 * Sg * ‖ζ‖ := by positivity
    refine (mul_le_of_le_one_left this p.t1).trans (le_of_eq (by ring))

theorem meas_sw (σ a t : ℝ) (z : Phase E) : Measurable (fun ζ : E => sp L0 (fun _ => σ) a t ζ z) ∧ Measurable fun ζ : E => wp L0 (fun _ => σ) a t ζ z := by
  have h := (tame_L0 (E := E))
  obtain ⟨m1, m2⟩ := meas_step2 (sg := fun _ : E => σ) (a := a) (t := t) h.smooth.continuous.measurable h.contScr.continuous.measurable measurable_const
  have mz : Measurable fun ζ : E => ((z, ζ) : Phase E × E) := measurable_const.prodMk measurable_id
  constructor
  · have := m1.comp mz
    simpa only [Function.comp_def] using this
  · have := m2.comp mz
    simpa only [Function.comp_def] using this

/-- **The noise changes the mean weight of one step by `O(σ² t²)`** at every start. -/
theorem noise1 (hD : 2 ≤ Module.finrank ℝ E) {Sg : ℝ} (Sg0 : 0 ≤ Sg) : ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ σ a t, Par (E := E) (fun _ => σ) a t Sg 0 → ∀ z : Phase E,
    |Q L0 (fun _ => σ) a t (fun _ => 1) z - exp (-wp L0 (fun _ => σ) a t 0 z)| ≤ t ^ 2 * σ ^ 2 * (A * exp (B * ‖z.1‖)) := by
  obtain ⟨C₁, C0, H⟩ := gbounds (E := E) hD Sg0
  have e : EB fun r => exp (C₁ * r + C₁) * (((r + 1 + 2 * (cod E : ℝ)) * 2 * exp (6 * r + 6)) ^ 2 + 32 * (r + 1 + (cod E : ℝ)) * exp (16 * r + 16)) * mo E (2 * Sg) :=
    ((EB.exp C0 _).mul ((((((EB.id.add (EB.const 1)).add (EB.const _)).mul (EB.const 2)).mul (EB.exp (by norm_num) _)).pow 2).add
      (((EB.const 32).mul ((EB.id.add (EB.const 1)).add (EB.const _))).mul (EB.exp (by norm_num) _)))).mul (EB.const _)
  obtain ⟨A, B, A0, B0, hE⟩ := e
  refine ⟨A, B, A0, B0, fun σ a t p z => ?_⟩
  have k := sym1 (meas_sw σ a t z).2.neg (s := t * |σ|) (m := 2 * Sg) (by positivity) (by positivity) (fun ζ => (H σ a t p z ζ).1) (fun ζ => (H σ a t p z ζ).2.1)
    fun ζ => (H σ a t p z ζ).2.2
  have e1 : Q L0 (fun _ => σ) a t (fun _ => 1) z = ∫ ζ, exp (-wp L0 (fun _ => σ) a t ζ z) ∂stdGaussian E := by simp only [Q, mul_one]
  rw [e1]
  refine k.trans ?_
  rw [mul_pow, sq_abs]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hE _ (norm_nonneg _))) (by positivity)

/-- **The noise changes the weighted mean of a test function after one step by `O(σ² t²)`** at every start. -/
theorem noise2 (hD : 2 ≤ Module.finrank ℝ E) {Sg B : ℝ} (Sg0 : 0 ≤ Sg) (B0 : 0 ≤ B) : ∃ A' B' : ℝ, 0 ≤ A' ∧ 0 ≤ B' ∧ ∀ (C : ℝ) (F : Phase E → ℝ), 0 ≤ C → Sm C B F →
    ∀ σ a t, Par (E := E) (fun _ => σ) a t Sg 0 → ∀ z : Phase E,
      |Q L0 (fun _ => σ) a t F z - Q L0 (fun _ => σ) a t (fun _ => 1) z * F (sp L0 (fun _ => σ) a t 0 z)| ≤ t ^ 2 * σ ^ 2 * (C * (A' * exp (B' * ‖z.1‖))) := by
  obtain ⟨C₁, C0, H⟩ := gbounds (E := E) hD Sg0
  have e : EB fun r => exp (C₁ * r + C₁) * ((r + 1 + 2 * (cod E : ℝ)) * 2 * exp (6 * r + 6) * (exp (B * r + B) * ((r + 1) * (4 * exp (4 * r + 4)))) +
      exp (B * r + B) * (64 * exp (14 * r + 14))) * mo E (2 * Sg) :=
    ((EB.exp C0 _).mul (((((((EB.id.add (EB.const 1)).add (EB.const _)).mul (EB.const 2)).mul (EB.exp (by norm_num) _))).mul
      ((EB.exp B0 _).mul ((EB.id.add (EB.const 1)).mul ((EB.const 4).mul (EB.exp (by norm_num) _))))).add
        ((EB.exp B0 _).mul ((EB.const 64).mul (EB.exp (by norm_num) _))))).mul (EB.const _)
  obtain ⟨A', B', A0', B0', hE⟩ := e
  refine ⟨A', B', A0', B0', fun C F C0' hF σ a t p z => ?_⟩
  have s0 : 0 ≤ t * |σ| := mul_nonneg p.t0 (abs_nonneg _)
  have x0 := norm_nonneg z.1
  have k := sym2 (f := fun ζ : E => F (sp L0 (fun _ => σ) a t ζ z)) (hF.cont.measurable.comp (meas_sw σ a t z).1) (meas_sw σ a t z).2.neg (s := t * |σ|)
    (m := 2 * Sg) (k₁ := C * (exp (B * ‖z.1‖ + B) * ((‖z.1‖ + 1) * (4 * exp (4 * ‖z.1‖ + 4))))) (k₂ := C * (exp (B * ‖z.1‖ + B) * (64 * exp (14 * ‖z.1‖ + 14))))
    s0 (by positivity) (by positivity) (by positivity) (by positivity) (fun ζ => (H σ a t p z ζ).1) (fun ζ => (H σ a t p z ζ).2.2)
    (fun ζ => by
      obtain ⟨w, v, h0, h1, h2, nw, nv⟩ := args hD p z ζ
      refine (show |F (sp L0 (fun _ => σ) a t ζ z) - F (sp L0 (fun _ => σ) a t 0 z)| ≤ _ from hF.dk1 C0' B0 p.t0 p.t1 z h0 h1).trans ?_
      have e1 : exp (2 * ‖w‖) ≤ exp (4 * ‖z.1‖ + 4) := exp_le_exp.mpr (by linarith)
      calc _ ≤ C * exp (B * ‖z.1‖ + B) * ((‖z.1‖ + 1) * (2 * (2 * (t * |σ| * ‖ζ‖)) * exp (4 * ‖z.1‖ + 4))) := by gcongr
        _ = _ := by ring)
    (fun ζ => by
      obtain ⟨w, v, h0, h1, h2, nw, nv⟩ := args hD p z ζ
      refine (show |F (sp L0 (fun _ => σ) a t ζ z) + F (sp L0 (fun _ => σ) a t (-ζ) z) - 2 * F (sp L0 (fun _ => σ) a t 0 z)| ≤ _ from
        hF.dk2 C0' B0 p.t0 p.t1 z h0 h1 h2).trans ?_
      have e1 : exp (7 * ‖w‖) ≤ exp (14 * ‖z.1‖ + 14) := exp_le_exp.mpr (by linarith)
      calc _ ≤ C * exp (B * ‖z.1‖ + B) * (16 * (2 * (t * |σ| * ‖ζ‖)) ^ 2 * exp (14 * ‖z.1‖ + 14)) := by gcongr
        _ = _ := by ring)
  have e1 : Q L0 (fun _ => σ) a t (fun _ => 1) z = ∫ ζ, exp (-wp L0 (fun _ => σ) a t ζ z) ∂stdGaussian E := by simp only [Q, mul_one]
  rw [e1]
  refine (show |Q L0 (fun _ => σ) a t F z - (∫ ζ, exp (-wp L0 (fun _ => σ) a t ζ z) ∂stdGaussian E) * F (sp L0 (fun _ => σ) a t 0 z)| ≤ _ from k).trans ?_
  rw [mul_pow, sq_abs]
  refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hE _ x0)) C0')) (by positivity)
  ring

/-! ### One step and many steps against the exact flow -/

theorem fl_pull (t : ℝ) (z : Phase E) : fl (L0 : E → ℝ) t z = FlowMap.flow (pull cc) t z := by rw [fl, fld_G, G_pull]

/-- **One weighted noisy step against the exact flow**: the difference is `O(t³ + σ² t²)`, with a constant that grows at most exponentially in the start. -/
theorem step_err (hD : 2 ≤ Module.finrank ℝ E) {Sg X B : ℝ} (Sg0 : 0 ≤ Sg) (X0 : 0 ≤ X) (B0 : 0 ≤ B) : ∃ A' B' : ℝ, 0 ≤ A' ∧ 0 ≤ B' ∧
    ∀ (C : ℝ) (F : Phase E → ℝ), 0 ≤ C → Sm C B F → ∀ σ a t, Par (E := E) (fun _ => σ) a t Sg 0 → |a - 1| ≤ X * t ^ 2 → ∀ z : Phase E,
      |Q L0 (fun _ => σ) a t F z - F (fl L0 t z)| ≤ (t ^ 3 + t ^ 2 * σ ^ 2) * (C * (A' * exp (B' * ‖z.1‖))) := by
  obtain ⟨A₂, B₂, A20, B20, H2⟩ := noise2 (E := E) hD Sg0 B0
  obtain ⟨A₁, B₁, A10, B10, H1⟩ := mean_one (E := E) tame_L0 hD Sg0 X0
  obtain ⟨c0, c1⟩ := c_bounds hD
  have e : EB fun r => A₂ * exp (B₂ * r + 0) + A₁ * exp (B₁ * r + 0) * exp (B * r + B) + exp (B * r + B) * ((r + 1) * (2 * (X * (r + 1)) * exp (2 * r + 2))) +
      exp (B * r + B) * (15 * (r + 1) ^ 4) :=
    ((((EB.const _).mul (EB.exp B20 _)).add (((EB.const _).mul (EB.exp B10 _)).mul (EB.exp B0 _))).add ((EB.exp B0 _).mul ((EB.id.add (EB.const 1)).mul
      (((EB.const 2).mul ((EB.const X).mul (EB.id.add (EB.const 1)))).mul (EB.exp (by norm_num) _))))).add
        ((EB.exp B0 _).mul ((EB.const 15).mul ((EB.id.add (EB.const 1)).pow 4)))
  obtain ⟨A', B', A0', B0', hE⟩ := e
  refine ⟨A', B', A0', B0', fun C F C0 hF σ a t p ha z => ?_⟩
  have t0 := p.t0
  have t1 := p.t1
  have x0 := norm_nonneg z.1
  have ny := mid_norm t0 t1 z
  -- the noise
  have k1 := H2 C F C0 hF σ a t p z
  -- the mean weight
  have k2 : |(Q L0 (fun _ => σ) a t (fun _ => 1) z - 1) * F (sp L0 (fun _ => σ) a t 0 z)| ≤ t ^ 3 * (A₁ * exp (B₁ * ‖z.1‖)) * (C * exp (B * ‖z.1‖ + B)) := by
    rw [abs_mul, Q_one]
    refine mul_le_mul (H1 t t0 t1 (a - 1) p.a1 ha σ (p.lev.bd 0) z) ((hF.bd _).trans ?_) (abs_nonneg _) (by positivity)
    have : ‖(sp L0 (fun _ => σ) a t 0 z).1‖ ≤ ‖z.1‖ + t := dk_norm t0 z _
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) C0
    nlinarith
  -- the factor of the score
  have k3 : |F (sp L0 (fun _ => σ) a t 0 z) - F (st (pull cc) (DKD t) z)| ≤
      C * exp (B * ‖z.1‖ + B) * ((‖z.1‖ + 1) * (2 * (t ^ 3 * (X * (‖z.1‖ + 1))) * exp (2 * ‖z.1‖ + 2))) := by
    obtain ⟨y, hy⟩ : ∃ y, y = z.1 + (t / 2) • (z.2 : E) := ⟨_, rfl⟩
    rw [← hy] at ny
    have h1 : t • gn (scr (L0 : E → ℝ)) (fun _ => σ) a 0 y = t • pull cc y + (-(t * (a - 1) * cc)) • y := by
      simp only [gn, scr_L0, pull]; module
    have k := hF.dk1 C0 B0 t0 t1 z (b := pull cc y) rfl h1
    have nw : ‖t • pull cc y‖ ≤ ‖z.1‖ + 1 := by
      rw [pull, norm_smul, norm_smul, norm_neg, Real.norm_of_nonneg t0, Real.norm_of_nonneg c0]
      calc t * (cc * ‖y‖) ≤ 1 * (1 * (‖z.1‖ + 1)) := by gcongr
        _ = _ := by ring
    have nv : ‖(-(t * (a - 1) * cc)) • y‖ ≤ t ^ 3 * (X * (‖z.1‖ + 1)) := by
      rw [norm_smul, norm_neg, norm_mul, norm_mul, Real.norm_of_nonneg t0, Real.norm_of_nonneg c0, Real.norm_eq_abs]
      calc t * |a - 1| * cc * ‖y‖ ≤ t * (X * t ^ 2) * 1 * (‖z.1‖ + 1) := by gcongr
        _ = _ := by ring
    have ek : F (dk t z (gn (scr (L0 : E → ℝ)) (fun _ => σ) a 0 y)) = F (sp L0 (fun _ => σ) a t 0 z) := by rw [hy]; rfl
    have ek2 : F (dk t z (pull cc y)) = F (st (pull cc) (DKD t) z) := by rw [hy]; rfl
    rw [ek, ek2] at k
    refine k.trans ?_
    have e1 : exp (2 * ‖t • pull cc y‖) ≤ exp (2 * ‖z.1‖ + 2) := exp_le_exp.mpr (by linarith)
    gcongr
  -- the clean step
  have k4 : |F (st (pull cc) (DKD t) z) - F (fl L0 t z)| ≤ C * exp (B * ‖z.1‖ + B) * (15 * (‖z.1‖ + 1) ^ 4 * t ^ 3) := by
    have l := ShadowRate.local_err c0 c1 t0 t1 (ϱ := ‖z.1‖ + 1) (by linarith) (z := z) (by linarith)
    rw [dist_eq_norm] at l
    have n1 : ‖(st (pull cc) (DKD t) z).1‖ ≤ ‖z.1‖ + 1 := (dk_norm t0 z _).trans (by linarith)
    have n2 : ‖(FlowMap.flow (pull cc) t z).1‖ ≤ ‖z.1‖ + 1 := by
      have := norm_flow_le (pull_lip cc) t z; rw [abs_of_nonneg t0] at this; linarith
    have := hF.lip (‖z.1‖ + 1) _ _ n1 n2
    rw [fl_pull]
    rw [mul_add, mul_one] at this
    exact this.trans (mul_le_mul_of_nonneg_left l (by positivity))
  have d : Q L0 (fun _ => σ) a t F z - F (fl L0 t z) = (Q L0 (fun _ => σ) a t F z - Q L0 (fun _ => σ) a t (fun _ => 1) z * F (sp L0 (fun _ => σ) a t 0 z)) +
      (Q L0 (fun _ => σ) a t (fun _ => 1) z - 1) * F (sp L0 (fun _ => σ) a t 0 z) + (F (sp L0 (fun _ => σ) a t 0 z) - F (st (pull cc) (DKD t) z)) +
      (F (st (pull cc) (DKD t) z) - F (fl L0 t z)) := by ring
  rw [d]
  have t3 : 0 ≤ t ^ 3 := by positivity
  have t2 : 0 ≤ t ^ 2 * σ ^ 2 := by positivity
  have q := (le_abs_self _).trans (hE _ x0)
  beta_reduce at q
  rw [add_zero, add_zero] at q
  have g0 : 0 ≤ C * (A₁ * exp (B₁ * ‖z.1‖) * exp (B * ‖z.1‖ + B) + exp (B * ‖z.1‖ + B) * ((‖z.1‖ + 1) * (2 * (X * (‖z.1‖ + 1)) * exp (2 * ‖z.1‖ + 2))) +
    exp (B * ‖z.1‖ + B) * (15 * (‖z.1‖ + 1) ^ 4)) := by positivity
  have g1 : 0 ≤ C * (A₂ * exp (B₂ * ‖z.1‖)) := by positivity
  calc _ ≤ t ^ 2 * σ ^ 2 * (C * (A₂ * exp (B₂ * ‖z.1‖))) + t ^ 3 * (A₁ * exp (B₁ * ‖z.1‖)) * (C * exp (B * ‖z.1‖ + B)) +
        C * exp (B * ‖z.1‖ + B) * ((‖z.1‖ + 1) * (2 * (t ^ 3 * (X * (‖z.1‖ + 1))) * exp (2 * ‖z.1‖ + 2))) +
        C * exp (B * ‖z.1‖ + B) * (15 * (‖z.1‖ + 1) ^ 4 * t ^ 3) :=
        (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add k1 k2)) k3)) k4)
    _ = t ^ 2 * σ ^ 2 * (C * (A₂ * exp (B₂ * ‖z.1‖))) + t ^ 3 * (C * (A₁ * exp (B₁ * ‖z.1‖) * exp (B * ‖z.1‖ + B) +
        exp (B * ‖z.1‖ + B) * ((‖z.1‖ + 1) * (2 * (X * (‖z.1‖ + 1)) * exp (2 * ‖z.1‖ + 2))) + exp (B * ‖z.1‖ + B) * (15 * (‖z.1‖ + 1) ^ 4))) := by ring
    _ ≤ (t ^ 3 + t ^ 2 * σ ^ 2) * (C * (A₂ * exp (B₂ * ‖z.1‖) + A₁ * exp (B₁ * ‖z.1‖) * exp (B * ‖z.1‖ + B) +
        exp (B * ‖z.1‖ + B) * ((‖z.1‖ + 1) * (2 * (X * (‖z.1‖ + 1)) * exp (2 * ‖z.1‖ + 2))) + exp (B * ‖z.1‖ + B) * (15 * (‖z.1‖ + 1) ^ 4))) := by
      have := mul_nonneg t3 g1
      have := mul_nonneg t2 g0
      linarith
    _ ≤ _ := by gcongr

theorem Sm.gr {C B : ℝ} {F : Phase E → ℝ} (h : Sm C B F) (C0 : 0 ≤ C) (B0 : 0 ≤ B) : Gr F := ⟨h.cont.measurable, C, B, C0, B0, h.bd⟩

/-- **`k` weighted noisy steps against the exact flow**: the difference is `O(t² + σ² t)` for `k t ≤ S`. -/
theorem run_err (hD : 2 ≤ Module.finrank ℝ E) {Sg X B S : ℝ} (Sg0 : 0 ≤ Sg) (X0 : 0 ≤ X) (B0 : 0 ≤ B) (S0 : 0 ≤ S) : ∃ A' B' : ℝ, 0 ≤ A' ∧ 0 ≤ B' ∧
    ∀ (C : ℝ) (F : Phase E → ℝ), 0 ≤ C → Sm C B F → ∀ σ a t, Par (E := E) (fun _ => σ) a t Sg 0 → |a - 1| ≤ X * t ^ 2 → ∀ k : ℕ, k * t ≤ S → ∀ z : Phase E,
      |EW L0 (fun _ => σ) a t k F z - F (fl L0 (k * t) z)| ≤ (t ^ 2 + t * σ ^ 2) * (C * (A' * exp (B' * ‖z.1‖))) := by
  obtain ⟨c0, c1⟩ := c_bounds hD
  obtain ⟨C₁, B₁, C10, B10, H1⟩ := Sm.flow (E := E) c0 c1 S0 B0
  obtain ⟨A₂, B₂, A20, B20, H2⟩ := step_err (E := E) hD Sg0 X0 B10
  obtain ⟨A₃, B₃, A30, B30, H3⟩ := weight_bound (E := E) tame_L0 hD Sg0 0 S0 X0
  refine ⟨S * (C₁ * (A₂ * exp (B₂ * S)) * A₃), B₂ + B₃, by positivity, by positivity, fun C F C0 hF σ a t p ha k hk z => ?_⟩
  have t0 := p.t0
  have h := tame_L0 (E := E)
  have lp := pull_lip (E := E) cc
  let f : ℕ → Phase E → ℝ := fun j y => F (FlowMap.flow (pull cc) ((k - j : ℕ) * t) y)
  have hr : ∀ j : ℕ, ((k - j : ℕ) : ℝ) * t ∈ Icc 0 S := fun j => ⟨by positivity, by
    have : ((k - j : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le k j
    nlinarith⟩
  have sf : ∀ j, Sm (C * C₁) B₁ (f j) := fun j => H1 C F C0 hF _ (hr j)
  have gf : ∀ j, Gr (f j) := fun j => (sf j).gr (by positivity) B10
  have ends : EW L0 (fun _ => σ) a t k F z - F (fl L0 (k * t) z) = ∑ j ∈ Finset.range k, (EW L0 (fun _ => σ) a t (j + 1) (f (j + 1)) z - EW L0 (fun _ => σ) a t j (f j) z) := by
    rw [Finset.sum_range_sub fun j => EW L0 (fun _ => σ) a t j (f j) z, EW_zero]
    have e1 : f k = F := by funext y; simp only [f, Nat.sub_self, Nat.cast_zero, zero_mul, flow_zero lp]
    rw [e1, fl_pull]; simp only [f, Nat.sub_zero]
  have one : ∀ j ∈ Finset.range k, |EW L0 (fun _ => σ) a t (j + 1) (f (j + 1)) z - EW L0 (fun _ => σ) a t j (f j) z| ≤
      (t ^ 3 + t ^ 2 * σ ^ 2) * (C * C₁ * (A₂ * exp (B₂ * (‖z.1‖ + S)))) * (A₃ * exp (B₃ * ‖z.1‖)) := fun j hj => by
    have jk := Finset.mem_range.mp hj
    have jS : (j : ℝ) * t ≤ S := (mul_le_mul_of_nonneg_right (by exact_mod_cast jk.le) t0).trans hk
    have ef : f j = fun y => f (j + 1) (fl L0 t y) := by
      funext y
      simp only [f]
      rw [fl_pull, ← flow_add lp]
      congr 2
      have : (k - j : ℕ) = (k - (j + 1) : ℕ) + 1 := by omega
      rw [this]; push_cast; ring
    have gg : Gr fun y => f (j + 1) (fl L0 t y) := ef ▸ gf j
    rw [EW_last h hD p Sg0 (gf (j + 1)), ef, ← EW_sub h hD p Sg0 j (Q_gr h hD p Sg0 (gf (j + 1))) gg]
    have w0 : 0 ≤ (t ^ 3 + t ^ 2 * σ ^ 2) * (C * C₁ * (A₂ * exp (B₂ * (‖z.1‖ + S)))) := by positivity
    refine (EW_le h hD p Sg0 j (B := (t ^ 3 + t ^ 2 * σ ^ 2) * (C * C₁ * (A₂ * exp (B₂ * (‖z.1‖ + S))))) fun y hy => ?_).trans
      (mul_le_mul_of_nonneg_left (H3 _ a t p ha j jS z).1 w0)
    refine (H2 (C * C₁) _ (by positivity) (sf (j + 1)) σ a t p ha y).trans ?_
    have : ‖y.1‖ ≤ ‖z.1‖ + S := by linarith
    gcongr
  rw [ends]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum one).trans ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have e2 : exp (B₂ * (‖z.1‖ + S)) * exp (B₃ * ‖z.1‖) = exp (B₂ * S) * exp ((B₂ + B₃) * ‖z.1‖) := by rw [← exp_add, ← exp_add]; congr 1; ring
  calc (k : ℝ) * ((t ^ 3 + t ^ 2 * σ ^ 2) * (C * C₁ * (A₂ * exp (B₂ * (‖z.1‖ + S)))) * (A₃ * exp (B₃ * ‖z.1‖))) =
        k * t * ((t ^ 2 + t * σ ^ 2) * (C * C₁ * A₂ * A₃ * (exp (B₂ * (‖z.1‖ + S)) * exp (B₃ * ‖z.1‖)))) := by ring
    _ ≤ S * ((t ^ 2 + t * σ ^ 2) * (C * C₁ * A₂ * A₃ * (exp (B₂ * (‖z.1‖ + S)) * exp (B₃ * ‖z.1‖)))) := by gcongr
    _ = _ := by rw [e2]; ring

end mean

end RTS.CausticStep
