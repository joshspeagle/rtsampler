import RTS.Concentration.FullRefreshes.CycleFixedStepLimit
import RTS.Dynamics.LinearLangevin.LinearChainToLangevin
import RTS.Dynamics.LinearLangevin.LangevinFullRefresh

/-!
# Second moments of the limit chain with full refreshes (paper: `ass:F`)

* `Gh_sq`: the drift inequality for the squares of the endpoints.
* `exists_nu`: the limit chain has a stationary law, and every stationary law has bounded second moments.
* `contraction`: the factor of the drift inequality stays below one as `h → 0`.
-/

open MeasureTheory Measure Real ProbabilityTheory Matrix Filter Topology
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace RTS.CoordRefreshSecond

open NoisyStep CoordPath CoordExist CoordWeak LimitLinear CoordStable CoordChain CoordCycleChain CoordRefreshTraj
  CoordRefreshLimit CoordAffine

/-- `Var (u·z)` for `z ~ N(0, diag (R, 1))`. -/
def Qf (R : ℝ) (u : Fin 2 → ℝ) : ℝ := R * u 0 ^ 2 + u 1 ^ 2

section chain

variable {h σ R s : ℝ}

theorem Qf_step (h0 : 0 < h) (hR : 0 < R) (hσ : 0 < σ) (fix : Fl h σ 0 (R, 0) = (R, 0)) (u : Fin 2 → ℝ) :
    Qf R (u ᵥ* M h σ 0 R) + ((u ᵥ* N h σ 0 R 1) 0) ^ 2 = Qf R u := by
  have st := stationary h0 hR hσ le_rfl fix
  have n1 : N h σ 0 R 1 0 1 = 0 := rfl
  have n2 : N h σ 0 R 1 1 1 = 0 := by simp [N, rf_zero]
  generalize M h σ 0 R = X at *
  generalize N h σ 0 R 1 = Y at *
  have e00 := congrFun (congrFun st 0) 0
  have e01 := congrFun (congrFun st 0) 1
  have e10 := congrFun (congrFun st 1) 0
  have e11 := congrFun (congrFun st 1) 1
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, n1, n2, Matrix.of_apply,
    Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, add_zero, zero_add, mul_one] at e00 e01 e10 e11
  simp only [Qf, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  linear_combination u 0 ^ 2 * e00 + u 0 * u 1 * (e01 + e10) + u 1 ^ 2 * e11

theorem Qf_mono (h0 : 0 < h) (hR : 0 < R) (hσ : 0 < σ) (fix : Fl h σ 0 (R, 0) = (R, 0)) (u : Fin 2 → ℝ) (n : ℕ) :
    Qf R (u ᵥ* M h σ 0 R ^ n) ≤ Qf R u := by
  induction n with
  | zero => rw [pow_zero, Matrix.vecMul_one]
  | succ n ih =>
    rw [pow_succ, ← Matrix.vecMul_vecMul]
    refine le_trans ?_ ih
    have := Qf_step h0 hR hσ fix (u ᵥ* M h σ 0 R ^ n)
    linarith [sq_nonneg ((u ᵥ* M h σ 0 R ^ n ᵥ* N h σ 0 R 1) 0)]

theorem gauss_sq (α β : ℝ) : ∫⁻ w, ENNReal.ofReal ((α + β * w) ^ 2) ∂gaussianReal 0 1 = ENNReal.ofReal (α ^ 2 + β ^ 2) := by
  have i1 : Integrable (fun w : ℝ => w) (gaussianReal 0 1) := (memLp_id_gaussianReal' (μ := 0) (v := 1) 1
    (by simp)).integrable le_rfl
  have i2 : Integrable (fun w : ℝ => w ^ 2) (gaussianReal 0 1) := (memLp_id_gaussianReal' (μ := 0) (v := 1) 2
    (by simp)).integrable_sq
  have e1 : ∫ w, w ∂gaussianReal 0 1 = 0 := integral_id_gaussianReal
  have e2 : ∫ w, w ^ 2 ∂gaussianReal 0 1 = 1 := by
    have v := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_sub (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp))] at v
    simpa [e1] using v
  have ex : ∀ w : ℝ, (α + β * w) ^ 2 = α ^ 2 + (2 * α * β * w + β ^ 2 * w ^ 2) := fun w => by ring
  have i3 : Integrable (fun w : ℝ => 2 * α * β * w + β ^ 2 * w ^ 2) (gaussianReal 0 1) := (i1.const_mul _).add (i2.const_mul _)
  have i4 : Integrable (fun w : ℝ => (α + β * w) ^ 2) (gaussianReal 0 1) := by
    simp only [ex]; exact (integrable_const _).add i3
  rw [← ofReal_integral_eq_lintegral_ofReal i4 (.of_forall fun w => sq_nonneg _)]
  congr 1
  simp only [ex]
  rw [integral_add (integrable_const _) i3, integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul,
    integral_const_mul, e1, e2]
  simp

/-- The square of a linear functional of the state. -/
noncomputable def fu (u z : Fin 2 → ℝ) : ℝ≥0∞ := ENNReal.ofReal ((u ⬝ᵥ z) ^ 2)

theorem measurable_fu (u : Fin 2 → ℝ) : Measurable (fu u) := by
  unfold fu dotProduct; fun_prop

theorem Op_fu (u z : Fin 2 → ℝ) : Op (n0 h σ R s) (gaussianReal 0 1) (fu u) z =
    ENNReal.ofReal ((s * (u ᵥ* N h σ 0 R 1) 0) ^ 2) + 1 * fu (u ᵥ* M h σ 0 R) z := by
  have e : ∀ w : ℝ, u ⬝ᵥ n0 h σ R s (z, w) = (u ᵥ* M h σ 0 R) ⬝ᵥ z + s * (u ᵥ* N h σ 0 R 1) 0 * w := fun w => by
    rw [n0_eq, dotProduct_add, Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec]
    congr 1
    rw [dotProduct, Fin.sum_univ_two]
    simp; ring
  rw [Op]
  simp only [fu, e]
  rw [gauss_sq, one_mul, add_comm, ENNReal.ofReal_add (by positivity) (by positivity)]

/-- **Second moments after `n` steps.** -/
theorem iter_sq (h0 : 0 < h) (hR : 0 < R) (hσ : 0 < σ) (fix : Fl h σ 0 (R, 0) = (R, 0)) {S : ℝ} (hS : s ^ 2 ≤ S) (n : ℕ) :
    ∀ u z, (Op (n0 h σ R s) (gaussianReal 0 1))^[n] (fu u) z ≤
      ENNReal.ofReal (((u ᵥ* M h σ 0 R ^ n) ⬝ᵥ z) ^ 2 + S * (Qf R u - Qf R (u ᵥ* M h σ 0 R ^ n))) := by
  have S0 : 0 ≤ S := (sq_nonneg s).trans hS
  induction n with
  | zero => intro u z; simp [fu]
  | succ n ih =>
    intro u z
    obtain ⟨b, hb⟩ : ∃ b, b = (u ᵥ* N h σ 0 R 1) 0 := ⟨_, rfl⟩
    have st := Qf_step h0 hR hσ fix u
    rw [← hb] at st
    have e1 : Op (n0 h σ R s) (gaussianReal 0 1) (fu u) = fun z => ENNReal.ofReal ((s * b) ^ 2) + 1 * fu (u ᵥ* M h σ 0 R) z :=
      funext fun z => by rw [hb]; exact Op_fu u z
    rw [Function.iterate_succ_apply, e1, Op_iter_affine measurable_n0 ENNReal.one_ne_top]
    beta_reduce
    rw [one_mul]
    refine (add_le_add_right (ih (u ᵥ* M h σ 0 R) z) _).trans ?_
    have m1 := Qf_mono h0 hR hσ fix (u ᵥ* M h σ 0 R) n
    have m2 : 0 ≤ S * (Qf R (u ᵥ* M h σ 0 R) - Qf R (u ᵥ* M h σ 0 R ᵥ* M h σ 0 R ^ n)) := mul_nonneg S0 (by linarith)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [show u ᵥ* M h σ 0 R ^ (n + 1) = u ᵥ* M h σ 0 R ᵥ* M h σ 0 R ^ n by rw [pow_succ' (M h σ 0 R), Matrix.vecMul_vecMul]]
    have m3 : (s * b) ^ 2 ≤ S * b ^ 2 := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right hS (sq_nonneg b)
    have m4 : S * b ^ 2 = S * (Qf R u - Qf R (u ᵥ* M h σ 0 R)) := by rw [← st]; ring
    rw [m4] at m3
    linarith

/-- The square of the endpoint of a trajectory from `x` and a fresh velocity. -/
theorem fresh_end (h0 : 0 < h) (hR : 0 < R) (hσ : 0 < σ) (fix : Fl h σ 0 (R, 0) = (R, 0)) {S : ℝ} (hS : s ^ 2 ≤ S) (S1 : 1 ≤ S)
    (n : ℕ)
    (x : ℝ) : ∫⁻ v, ∫⁻ w, ENNReal.ofReal ((run (n0 h σ R s) ![x, v] w n 0) ^ 2) ∂seqL (gaussianReal 0 1) ∂gaussianReal 0 1 ≤
      ENNReal.ofReal (S * R) + ENNReal.ofReal (((M h σ 0 R ^ n) 0 0) ^ 2) * ENNReal.ofReal (x ^ 2) := by
  obtain ⟨X, hX⟩ : ∃ X, X = M h σ 0 R ^ n := ⟨_, rfl⟩
  have row : (![1, 0] : Fin 2 → ℝ) ᵥ* X = X 0 := by funext j; simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have q1 : Qf R ![1, 0] = R := by simp [Qf]
  have in1 : ∀ v, ∫⁻ w, ENNReal.ofReal ((run (n0 h σ R s) ![x, v] w n 0) ^ 2) ∂seqL (gaussianReal 0 1) ≤
      ENNReal.ofReal ((X 0 0 * x + X 0 1 * v) ^ 2) + ENNReal.ofReal (S * (R - Qf R (X 0))) := fun v => by
    have o := CoordCycle.Op_run (Φ := n0 h σ R s) (N := gaussianReal 0 1) measurable_n0 (measurable_fu ![1, 0]) ![x, v] n
    have e1 : ∀ w, fu ![1, 0] (run (n0 h σ R s) ![x, v] w n) = ENNReal.ofReal ((run (n0 h σ R s) ![x, v] w n 0) ^ 2) :=
      fun w => by
      simp [fu, dotProduct, Fin.sum_univ_two]
    simp only [e1] at o
    rw [o]
    refine (iter_sq h0 hR hσ fix hS n ![1, 0] ![x, v]).trans (le_of_eq ?_)
    have m1 := Qf_mono h0 hR hσ fix ![1, 0] n
    rw [← hX, row, q1] at *
    rw [ENNReal.ofReal_add (by positivity) (mul_nonneg (by linarith) (by linarith))]
    simp [dotProduct, Fin.sum_univ_two]
  refine (lintegral_mono in1).trans ?_
  have m1 : Measurable fun v : ℝ => ENNReal.ofReal ((X 0 0 * x + X 0 1 * v) ^ 2) := by fun_prop
  have m2 := Qf_mono h0 hR hσ fix ![1, 0] n
  rw [← hX, row, q1] at m2
  rw [lintegral_add_left m1, gauss_sq, lintegral_const, measure_univ, mul_one, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (mul_nonneg (by linarith) (by linarith)), ← ENNReal.ofReal_add (by positivity)
      (by positivity), ← hX]
  refine ENNReal.ofReal_le_ofReal ?_
  have m3 : Qf R (X 0) = R * X 0 0 ^ 2 + X 0 1 ^ 2 := rfl
  have m4 : 0 ≤ S * (R * X 0 0 ^ 2) := by positivity
  have m5 : X 0 1 ^ 2 ≤ S * X 0 1 ^ 2 := le_mul_of_one_le_left (sq_nonneg _) S1
  rw [m3]; nlinarith

end chain

section drift

variable {h σ R : ℝ} {A : Type} [MeasurableSpace A] {Λ : Measure A} [IsProbabilityMeasure Λ] {r : ℕ} {s : Fin r → ℝ} {k : A → ℕ}

/-- **The drift inequality for the squares of the endpoints.** -/
theorem Gh_sq (h0 : 0 < h) (hR : 0 < R) (hσ : 0 < σ) (fix : Fl h σ 0 (R, 0) = (R, 0)) (mk : Measurable k) {S : ℝ}
    (hS : ∀ j, s j ^ 2 ≤ S)
    (S1 : 1 ≤ S) {c : ℝ} (hc : ∀ a, ((M h σ 0 R ^ k a) 0 0) ^ 2 ≤ c) (j : Fin r) (x : Fin r → ℝ) :
    ∫⁻ t, ENNReal.ofReal ((Gh h σ R s k (x, t) j) ^ 2) ∂inL Λ r ≤ ENNReal.ofReal (S * R) + ENNReal.ofReal c * ENNReal.ofReal
      ((x j) ^ 2) := by
  have mG : Measurable fun t => ENNReal.ofReal ((Gh h σ R s k (x, t) j) ^ 2) :=
    ((((measurable_pi_apply j).comp (measurable_Gh mk)).comp measurable_prodMk_left).pow_const 2).ennreal_ofReal
  have ev : (γv r).map (fun y => y j) = gaussianReal 0 1 := by
    have := (measurePreserving_eval (fun _ : Fin r => gaussianReal 0 1) j).map_eq
    exact this
  rw [inL, lintegral_prod _ mG.aemeasurable]
  refine sup_int fun a => ?_
  have m1 : Measurable fun y : (Fin r → ℝ) × (ℕ → Fin r → ℝ) => ENNReal.ofReal ((Gh h σ R s k (x, a, y) j) ^ 2) :=
    mG.comp measurable_prodMk_left
  rw [lintegral_prod _ m1.aemeasurable]
  have m2 : Measurable fun q : ℝ × (ℕ → ℝ) => ENNReal.ofReal ((run (n0 h σ R (s j)) ![x j, q.1] q.2 (k a) 0) ^ 2) := by
    have m3 : Measurable fun q : ℝ × (ℕ → ℝ) => ((![x j, q.1] : Fin 2 → ℝ), q.2) :=
      (CoordInput.vec_meas measurable_const measurable_fst).prodMk measurable_snd
    exact (((measurable_pi_apply (0 : Fin 2)).comp ((measurable_run (Φ := n0 h σ R (s j)) measurable_n0
      (k a)).comp m3)).pow_const 2).ennreal_ofReal
  have in1 : ∀ v : Fin r → ℝ, ∫⁻ w, ENNReal.ofReal ((Gh h σ R s k (x, a, v, w) j) ^ 2) ∂seqL (γv r) =
      ∫⁻ w, ENNReal.ofReal ((run (n0 h σ R (s j)) ![x j, v j] w (k a) 0) ^ 2) ∂seqL (gaussianReal 0 1) := fun v => by
    have il := input_law (N := γv r) (θ := fun y : Fin r → ℝ => y j) (measurable_pi_apply j) ev
    have m4 : Measurable fun (ω : ℕ → Fin r → ℝ) (n : ℕ) => ω n j :=
      measurable_pi_iff.mpr fun n => (measurable_pi_apply j).comp (measurable_pi_apply n)
    rw [← il]
    exact (lintegral_map (f := fun w : ℕ → ℝ => ENNReal.ofReal ((run (n0 h σ R (s j)) ![x j, v j] w (k a) 0) ^ 2))
      (m2.comp measurable_prodMk_left) m4).symm
  simp only [in1]
  have m5 : Measurable fun v : ℝ => ∫⁻ w, ENNReal.ofReal ((run (n0 h σ R (s j)) ![x j, v] w (k a) 0) ^ 2) ∂seqL
    (gaussianReal 0 1) :=
    m2.lintegral_prod_right'
  have e2 := lintegral_map (μ := γv r) m5 (measurable_pi_apply j : Measurable fun y : Fin r → ℝ => y j)
  rw [ev] at e2
  rw [← e2]
  exact (fresh_end h0 hR hσ fix (hS j) S1 (k a) (x j)).trans
    (add_le_add_right (mul_le_mul_left (ENNReal.ofReal_le_ofReal (hc a)) _) _)

/-- **The limit chain has a stationary law** and every stationary law has bounded second moments. -/
theorem exists_nu (h0 : 0 < h) (hR : 0 < R) (hσ : 0 < σ) (fix : Fl h σ 0 (R, 0) = (R, 0)) (mk : Measurable k) {S : ℝ}
    (hS : ∀ j, s j ^ 2 ≤ S)
    (S1 : 1 ≤ S) {c : ℝ} (c0 : 0 ≤ c) (c1 : c < 1) (hc : ∀ a, ((M h σ 0 R ^ k a) 0 0) ^ 2 ≤ c) :
    (∃ ν : Measure (Fin r → ℝ), IsProbabilityMeasure ν ∧ Stat (Gh h σ R s k) (inL Λ r) ν) ∧ ∀ ν : Measure (Fin r → ℝ),
      IsProbabilityMeasure ν → Stat (Gh h σ R s k) (inL Λ r) ν → ∀ j,
        ∫⁻ x, ENNReal.ofReal ((x j) ^ 2) ∂ν ≤ 2 * ENNReal.ofReal (S * R / (1 - c)) :=
  exists_stat_sq (measurable_Gh mk) (Gh_lip (Real.sqrt_nonneg c) fun a => Real.abs_le_sqrt (hc a))
    (mul_nonneg (by linarith) hR.le) c0 c1 fun j x => Gh_sq h0 hR hσ fix mk hS S1 hc j x

end drift

/-! ### The contraction factor as `h → 0` -/

theorem norm_lt {γ t : ℝ} (hγ : 0 < γ) (ht : 0 < t) : Langevin.C γ t ^ 2 + Langevin.S γ t ^ 2 < 1 := by
  have h := Langevin.one_sub γ t
  have c : Continuous fun s => Langevin.S γ s ^ 2 := (Langevin.continuous_S γ).pow 2
  have pos : 0 < ∫ s in (0 : ℝ)..t, Langevin.S γ s ^ 2 := by
    have hd := (Langevin.hasDerivAt_S γ 0)
    rw [Langevin.C_zero, Langevin.S_zero, mul_zero, sub_zero] at hd
    have hne : ∀ᶠ s in 𝓝[>] (0 : ℝ), Langevin.S γ s ≠ 0 := by
      have := hd.eventually_ne (c := 0) one_ne_zero
      exact this.filter_mono (nhdsWithin_mono _ fun x hx => ne_of_gt hx)
    obtain ⟨s, hs, hs2⟩ := (hne.and (Ioo_mem_nhdsGT ht)).exists
    exact intervalIntegral.integral_pos ht c.continuousOn (fun r _ => sq_nonneg _) ⟨s, ⟨hs2.1.le, hs2.2.le⟩, by positivity⟩
  have : 0 < 2 * γ * ∫ s in (0 : ℝ)..t, Langevin.S γ s ^ 2 := by positivity
  linarith

/-- For all trajectories of angle at least `ϑ₀` the dependence on the start contracts by a factor that does not depend on `h`. -/
theorem contraction {γn : ℝ} (hγ : 0 < γn) {h σ R : ℕ → ℝ} (H : LimitLinear.Regime γn 0 h σ (fun _ => 0) R)
    (fix : ∀ j, Fl (h j) (σ j) 0 (R j, 0) = (R j, 0)) {ϑ₀ : ℝ} (hϑ : 0 < ϑ₀) :
    ∃ c, 0 ≤ c ∧ c < 1 ∧ ∀ᶠ j in atTop, ∀ n, ⌊ϑ₀ / h j⌋₊ ≤ n → ((M (h j) (σ j) 0 (R j) ^ n) 0 0) ^ 2 ≤ c := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = Langevin.C γn ϑ₀ ^ 2 + Langevin.S γn ϑ₀ ^ 2 := ⟨_, rfl⟩
  have ρ1 : ρ < 1 := by rw [hρ]; exact norm_lt hγ hϑ
  have ρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  have ml := matrix_limit H
  rw [add_zero] at ml
  have fl := LinChainFdd.flow_limit H.h_pos H.h_lim ml (LinChainFdd.floor_time H.h_pos H.h_lim hϑ.le)
  have e1 : ∀ a b : Fin 2, Tendsto (fun j => (M (h j) (σ j) 0 (R j) ^ ⌊ϑ₀ / h j⌋₊) a b) atTop (𝓝 (Langevin.flow γn ϑ₀ a b)) :=
    fun a b =>
    ((continuous_apply_apply a b).tendsto _).comp fl
  have l1 : Tendsto (fun j => Qf (R j) ((M (h j) (σ j) 0 (R j) ^ ⌊ϑ₀ / h j⌋₊) 0) / R j) atTop (𝓝 ρ) := by
    have := ((H.R_lim.mul ((e1 0 0).pow 2)).add ((e1 0 1).pow 2)).div H.R_lim one_ne_zero
    rw [one_mul, div_one] at this
    rw [hρ]; exact this
  refine ⟨(1 + ρ) / 2, by positivity, by linarith, ?_⟩
  filter_upwards [(tendsto_order.mp l1).2 _ (by linarith : ρ < (1 + ρ) / 2)] with j hj n hn
  have Rj := H.R_pos j
  rw [div_lt_iff₀ Rj] at hj
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have mo := Qf_mono (H.h_pos j) Rj (H.s_pos j) (fix j) ((M (h j) (σ j) 0 (R j) ^ ⌊ϑ₀ / h j⌋₊) 0) m
  have e2 : (M (h j) (σ j) 0 (R j) ^ ⌊ϑ₀ / h j⌋₊) 0 ᵥ* M (h j) (σ j) 0 (R j) ^ m = (M (h j) (σ j) 0 (R j) ^
    (⌊ϑ₀ / h j⌋₊ + m)) 0 := by
    funext b
    rw [pow_add, Matrix.mul_apply]; rfl
  rw [e2] at mo
  have q := mo.trans hj.le
  rw [Qf] at q
  have : R j * ((M (h j) (σ j) 0 (R j) ^ (⌊ϑ₀ / h j⌋₊ + m)) 0 0) ^ 2 ≤ R j * ((1 + ρ) / 2) := by
    linarith [sq_nonneg ((M (h j) (σ j) 0 (R j) ^ (⌊ϑ₀ / h j⌋₊ + m)) 0 1)]
  exact le_of_mul_le_mul_left this Rj

end RTS.CoordRefreshSecond
