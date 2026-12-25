import RTS.Dynamics.LinearLangevin.LinearChainCorrelations
import RTS.Bias.ReferenceSamplers.SghmcStationaryLaw
import RTS.Bias.ReferenceSamplers.NoisyUla

/-!
# Discrete autocorrelation times of the reference samplers (paper: `app:cost-table`)

For a stationary record with lag-`k` correlations `ρ_k` the discrete integrated autocorrelation time is `2 ∑_{k ≥ 0} ρ_k -
1`. A Gaussian AR(1) sequence has the times `(1 + r)/(1 - r)` and `(1 + r²)/(1 - r²)` (`ar_times`), SGLD has `4/h² - 1`
(`sgld_times`), and the mid-drift record of SGHMC has exactly `2 γ/h` in its whole stability region (`sghmc_time`).
-/

open MeasureTheory ProbabilityTheory Filter Topology Matrix Finset

namespace RTS.TextNoiseAR

open LinChain LinChainCorr Langevin LinearLaw

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The discrete integrated autocorrelation time of a record with correlations `ρ`. -/
noncomputable def time (ρ : ℕ → ℝ) : ℝ := 2 * ∑' k, ρ k - 1

theorem time_eq {ρ : ℕ → ℝ} (h : Summable ρ) (h0 : ρ 0 = 1) : time ρ = 1 + 2 * ∑' k, ρ (k + 1) := by
  rw [time, h.tsum_eq_zero_add, h0]; ring

theorem time_geom {r : ℝ} (hr : |r| < 1) : time (fun k => r ^ k) = (1 + r) / (1 - r) := by
  have : 1 - r ≠ 0 := by linarith [(abs_lt.mp hr).2]
  rw [time, tsum_geometric_of_abs_lt_one hr]; field_simp; ring

/-! ### AR(1) -/

/-- Transition and noise matrices of `x' = r x + √((1 - r²) R) ξ` (the second component is zero). -/
def arA (r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![r, 0; 0, 0]
noncomputable def arB (r R : ℝ) : Matrix (Fin 2) (Fin 1) ℝ := !![√((1 - r ^ 2) * R); 0]
noncomputable def arC (R : ℝ) : Matrix (Fin 2) (Fin 1) ℝ := !![√R; 0]

theorem ar_step (r R : ℝ) (w : ℕ × Fin 1 → Ω → ℝ) (z : Fin 2 → ℝ) (ω : Ω) (k : ℕ) :
    run (arA r) (arB r R) w z ω (k + 1) 0 = r * run (arA r) (arB r R) w z ω k 0 + √((1 - r ^ 2) * R) * w (k, 0) ω := by
  simp [run, arA, arB, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem arA_pow (r : ℝ) (k : ℕ) : (arA r ^ (k + 1)) = !![r ^ (k + 1), 0; 0, 0] := by
  induction k with
  | zero => simp [arA]
  | succ k ih => rw [pow_succ, ih, arA, Matrix.mul_fin_two]; simp [pow_succ]

/-- `app:cost-table`: a stationary Gaussian AR(1) sequence with lag-one correlation `r` and variance `R` has the discrete
times `(1 + r)/(1 - r)` for `x` and `(1 + r²)/(1 - r²)` for `x²`. -/
theorem ar_times {w : ℕ × Fin 1 → Ω → ℝ} (hw : Noise w P) {r R : ℝ} (hr : |r| < 1) (hR : 0 < R) :
    time (fun k => corr ((block ℝ (arC R)).prod P) (fun p => run (arA r) (arB r R) w p.1 p.2 0 0)
      (fun p => run (arA r) (arB r R) w p.1 p.2 k 0)) = (1 + r) / (1 - r) ∧
    time (fun k => corr ((block ℝ (arC R)).prod P) (fun p => run (arA r) (arB r R) w p.1 p.2 0 0 ^ 2)
      (fun p => run (arA r) (arB r R) w p.1 p.2 k 0 ^ 2)) = (1 + r ^ 2) / (1 - r ^ 2) := by
  have r2 : r ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one r).mpr hr
  have tC : ∀ a : ℝ, (!![a; 0] : Matrix (Fin 2) (Fin 1) ℝ) * (!![a; 0])ᵀ = !![a * a, 0; 0, 0] := fun a => by
    have : (!![a; 0] : Matrix (Fin 2) (Fin 1) ℝ)ᵀ = !![a, 0] := by ext i j; fin_cases i; fin_cases j <;> rfl
    rw [this]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  have hc : arC R * (arC R)ᵀ = !![R, 0; 0, 0] := by rw [arC, tC, Real.mul_self_sqrt hR.le]
  have hS : arA r * (arC R * (arC R)ᵀ) * (arA r)ᵀ + arB r R * (arB r R)ᵀ = arC R * (arC R)ᵀ := by
    have h1 : 0 ≤ (1 - r ^ 2) * R := mul_nonneg (by linarith) hR.le
    rw [hc, arB, tC, Real.mul_self_sqrt h1, arA, Sghmc.transpose_two, Matrix.mul_fin_two, Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    ring
  have h := corr_chain hw hR le_rfl hc hS
  have p0 : ∀ k, (arA r ^ k) 0 0 = r ^ k := fun k => by
    cases k with
    | zero => simp
    | succ k => rw [arA_pow]; simp
  constructor
  · rw [← time_geom hr]; congr 1; funext k; rw [(h k).1, p0]
  · rw [← time_geom (r := r ^ 2) (by rw [abs_of_nonneg (sq_nonneg r)]; exact r2)]
    congr 1; funext k; rw [(h k).2, p0, ← pow_mul, ← pow_mul, mul_comm]

/-- `app:cost-table`: SGLD on the Gaussian is an AR(1) chain with `r = 1 - h²/2` (`UlaNoise.step_gaussian`), whose discrete
time is `4/h² - 1`. For `h² ≤ 2` the linear observable is the slower one. -/
theorem sgld_times {h : ℝ} (h0 : 0 < h) (h2 : h < 2) : |1 - h ^ 2 / 2| < 1 ∧
    (1 + (1 - h ^ 2 / 2)) / (1 - (1 - h ^ 2 / 2)) = 4 / h ^ 2 - 1 ∧
    (h ^ 2 ≤ 2 → (1 + (1 - h ^ 2 / 2) ^ 2) / (1 - (1 - h ^ 2 / 2) ^ 2) ≤ 4 / h ^ 2 - 1) := by
  have a : |1 - h ^ 2 / 2| < 1 := by rw [abs_lt]; constructor <;> nlinarith
  have b : (1 + (1 - h ^ 2 / 2)) / (1 - (1 - h ^ 2 / 2)) = 4 / h ^ 2 - 1 := by field_simp; ring
  refine ⟨a, b, fun h3 => ?_⟩
  have r0 : 0 ≤ 1 - h ^ 2 / 2 := by linarith
  rw [← b]
  generalize 1 - h ^ 2 / 2 = r at a r0 ⊢
  have r1 := (abs_lt.mp a).2
  rw [div_le_div_iff₀ (by nlinarith) (by linarith)]
  nlinarith [mul_nonneg r0 (sub_pos.mpr r1).le]

/-! ### SGHMC on the mid-drift record -/

/-- The iterates of `Sghmc.update` in one coordinate. -/
noncomputable def path (h γ σ Q₀ : ℝ) (w : ℕ × Fin 2 → Ω → ℝ) (z : Fin 2 → ℝ) (ω : Ω) : ℕ → Fin 2 → ℝ
  | 0 => z
  | k + 1 => Sghmc.update h γ σ Q₀ (path h γ σ Q₀ w z ω k) fun a => w (k, a) ω

/-- The mid-drift record `x + (h/2) p`. -/
noncomputable def mid (h : ℝ) (z : Fin 2 → ℝ) : ℝ := z 0 + h / 2 * z 1

noncomputable def Am (h γ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 - h ^ 2 / 2, h / 2 * (2 - γ * h - h ^ 2 / 2); -h, 1 - γ * h - h ^ 2 / 2]
noncomputable def Bm (h σ Q₀ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![h / 2 * (h * σ), h / 2 * √Q₀; h * σ, √Q₀]

/-- The record and the momentum form a linear chain. -/
theorem path_run (h γ σ Q₀ : ℝ) (w : ℕ × Fin 2 → Ω → ℝ) (z : Fin 2 → ℝ) (ω : Ω) (k : ℕ) :
    ![mid h (path h γ σ Q₀ w z ω k), path h γ σ Q₀ w z ω k 1] = run (Am h γ) (Bm h σ Q₀) w ![mid h z, z 1] ω k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [run, ← ih]
    change ![mid h (Sghmc.update h γ σ Q₀ (path h γ σ Q₀ w z ω k) fun a => w (k, a) ω),
      Sghmc.update h γ σ Q₀ (path h γ σ Q₀ w z ω k) (fun a => w (k, a) ω) 1] = _
    generalize path h γ σ Q₀ w z ω k = y
    funext i
    fin_cases i <;> simp [mid, Sghmc.update, Am, Bm, Matrix.mulVec, dotProduct, Fin.sum_univ_two, -neg_add_rev] <;> ring

variable {h γ σ Q₀ : ℝ}

theorem stable (h0 : 0 < h) (hγ : 0 < γ) (hs : h ^ 2 + 2 * γ * h < 4) :
    ∀ z ∈ spectrum ℂ ((Am h γ).map ((↑) : ℝ → ℂ)), ‖z‖ < 1 := fun z hz => by
  rw [spectrum_two] at hz
  refine (Reference.sghmc_stable_iff h0 hγ).mpr hs z ?_
  rw [← hz, Am, Matrix.trace_fin_two_of, Matrix.det_fin_two_of]
  push_cast; ring

/-- In the coordinates `(x + (h/2) p, p)` the stationary law of `Sghmc.stationary_iff` has the covariance
`diag (V, W)` with `V = (h² σ² + Q₀)/(2 γ h)`. -/
noncomputable def Cm (h γ σ Q₀ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, h / 2; 0, 1] * Sghmc.root h γ σ Q₀

theorem Cm_cov (h0 : 0 < h) (hγ : 0 < γ) (hQ : 0 ≤ Q₀) (hs : h ^ 2 + 2 * γ * h < 4) :
    Cm h γ σ Q₀ * (Cm h γ σ Q₀)ᵀ = !![(h ^ 2 * σ ^ 2 + Q₀) / (2 * γ * h), 0; 0, Sghmc.W h γ σ Q₀] := by
  have hd : 0 < 4 - 2 * γ * h - h ^ 2 := by linarith
  have e : Cm h γ σ Q₀ * (Cm h γ σ Q₀)ᵀ =
      !![1, h / 2; 0, 1] * (Sghmc.root h γ σ Q₀ * (Sghmc.root h γ σ Q₀)ᵀ) * (!![1, h / 2; 0, 1])ᵀ := by
    rw [Cm, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  rw [e, Sghmc.root_cov h0 hγ hQ hs, Sghmc.transpose_two, Matrix.mul_fin_two, Matrix.mul_fin_two]
  have hW : Sghmc.W h γ σ Q₀ * (4 - 2 * γ * h - h ^ 2) / 4 = (h ^ 2 * σ ^ 2 + Q₀) / (2 * γ * h) := by
    rw [Sghmc.W]
    generalize 4 - 2 * γ * h - h ^ 2 = d at hd
    field_simp; ring
  rw [← hW]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

theorem mid_block (h γ σ Q₀ : ℝ) :
    (block ℝ (Sghmc.root h γ σ Q₀)).map (fun z => ![mid h z, z 1]) = block ℝ (Cm h γ σ Q₀) := by
  have e : (fun z : Fin 2 → ℝ => ![mid h z, z 1]) = act (!![1, h / 2; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) := by
    funext z i
    fin_cases i <;> simp [act_apply, mid]
  rw [e, block, block, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext z
  exact act_mul _ _ z

theorem Am_cov (h0 : 0 < h) (hγ : 0 < γ) (hQ : 0 ≤ Q₀) (hs : h ^ 2 + 2 * γ * h < 4) :
    Am h γ * (Cm h γ σ Q₀ * (Cm h γ σ Q₀)ᵀ) * (Am h γ)ᵀ + Bm h σ Q₀ * (Bm h σ Q₀)ᵀ = Cm h γ σ Q₀ * (Cm h γ σ Q₀)ᵀ := by
  have hd : 0 < 4 - 2 * γ * h - h ^ 2 := by linarith
  have hq := Real.mul_self_sqrt hQ
  have hW : Sghmc.W h γ σ Q₀ * (γ * h * (4 - 2 * γ * h - h ^ 2)) = 2 * (h ^ 2 * σ ^ 2 + Q₀) := by
    rw [Sghmc.W]; exact div_mul_cancel₀ _ (by positivity)
  have hV : (h ^ 2 * σ ^ 2 + Q₀) / (2 * γ * h) = Sghmc.W h γ σ Q₀ * (4 - 2 * γ * h - h ^ 2) / 4 := by
    rw [div_eq_iff (by positivity)]; linear_combination (-1 / 2 : ℝ) * hW
  rw [Cm_cov h0 hγ hQ hs, hV, Am, Bm]
  generalize Sghmc.W h γ σ Q₀ = v at *
  generalize √Q₀ = q at *
  rw [Sghmc.transpose_two, Sghmc.transpose_two, Matrix.mul_fin_two, Matrix.mul_fin_two, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  · linear_combination h ^ 2 / 4 * hq - h ^ 2 / 8 * hW
  · linear_combination h / 2 * hq - h / 4 * hW
  · linear_combination h / 2 * hq - h / 4 * hW
  · linear_combination hq - 1 / 2 * hW

/-- The coordinates `(x + (h/2) p, p)`. -/
noncomputable def shear (h : ℝ) (z : Fin 2 → ℝ) : Fin 2 → ℝ := ![mid h z, z 1]

theorem measurable_shear (h : ℝ) : Measurable (shear h) := by
  refine measurable_pi_iff.mpr fun i => ?_
  fin_cases i
  · exact (measurable_pi_apply 0).add ((measurable_pi_apply 1).const_mul _)
  · exact measurable_pi_apply 1

theorem prod_shear (h γ σ Q₀ : ℝ) : (block ℝ (Cm h γ σ Q₀)).prod P =
    ((block ℝ (Sghmc.root h γ σ Q₀)).prod P).map (Prod.map (shear h) id) := by
  rw [← Measure.map_prod_map _ _ (measurable_shear h) measurable_id, Measure.map_id]
  congr 1
  exact (mid_block h γ σ Q₀).symm

/-- The first component of the linear chain at the times `0` and `k`. -/
noncomputable def pair (h γ σ Q₀ : ℝ) (w : ℕ × Fin 2 → Ω → ℝ) (k : ℕ) (p : (Fin 2 → ℝ) × Ω) : ℝ × ℝ :=
  (run (Am h γ) (Bm h σ Q₀) w p.1 p.2 0 0, run (Am h γ) (Bm h σ Q₀) w p.1 p.2 k 0)

theorem measurable_pair {w : ℕ × Fin 2 → Ω → ℝ} (hw : Noise w P) (h γ σ Q₀ : ℝ) (μ : Measure (Fin 2 → ℝ))
    [IsProbabilityMeasure μ] (k : ℕ) : AEMeasurable (pair h γ σ Q₀ w k) (μ.prod P) :=
  ((measurable_pi_apply (0 : Fin 2)).comp_aemeasurable (measurable_run (Am h γ) (Bm h σ Q₀) hw μ 0)).prodMk
    ((measurable_pi_apply (0 : Fin 2)).comp_aemeasurable (measurable_run (Am h γ) (Bm h σ Q₀) hw μ k))

theorem mid_pair (h γ σ Q₀ : ℝ) (w : ℕ × Fin 2 → Ω → ℝ) (k : ℕ) (p : (Fin 2 → ℝ) × Ω) :
    (mid h (path h γ σ Q₀ w p.1 p.2 0), mid h (path h γ σ Q₀ w p.1 p.2 k)) =
      pair h γ σ Q₀ w k (Prod.map (shear h) id p) := by
  have h1 := fun k => congrFun (path_run h γ σ Q₀ w p.1 p.2 k) 0
  simp only [Matrix.cons_val_zero] at h1
  exact Prod.ext (h1 0) (h1 k)

/-- The record at the times `0` and `k` has the same law in the stationary chain of `Sghmc.update` and in the linear chain. -/
theorem law_mid {w : ℕ × Fin 2 → Ω → ℝ} (hw : Noise w P) (h γ σ Q₀ : ℝ) (k : ℕ) :
    AEMeasurable (fun p => (mid h (path h γ σ Q₀ w p.1 p.2 0), mid h (path h γ σ Q₀ w p.1 p.2 k)))
      ((block ℝ (Sghmc.root h γ σ Q₀)).prod P) ∧
    ((block ℝ (Sghmc.root h γ σ Q₀)).prod P).map
      (fun p => (mid h (path h γ σ Q₀ w p.1 p.2 0), mid h (path h γ σ Q₀ w p.1 p.2 k))) =
    ((block ℝ (Cm h γ σ Q₀)).prod P).map fun p => ((pair h γ σ Q₀ w k p).1, (pair h γ σ Q₀ w k p).2) := by
  have mr := measurable_pair hw h γ σ Q₀ (block ℝ (Cm h γ σ Q₀)) k
  have mp : Measurable (Prod.map (shear h) (id : Ω → Ω)) := (measurable_shear h).prodMap measurable_id
  rw [prod_shear] at mr ⊢
  have ex : (fun p : (Fin 2 → ℝ) × Ω => (mid h (path h γ σ Q₀ w p.1 p.2 0), mid h (path h γ σ Q₀ w p.1 p.2 k))) =
      pair h γ σ Q₀ w k ∘ Prod.map (shear h) id := funext (mid_pair h γ σ Q₀ w k)
  rw [ex]
  exact ⟨mr.comp_measurable mp, (AEMeasurable.map_map_of_aemeasurable mr mp.aemeasurable).symm⟩

/-- The two chains have the same correlations. -/
theorem corr_mid {w : ℕ × Fin 2 → Ω → ℝ} (hw : Noise w P) (h γ σ Q₀ : ℝ) {f : ℝ → ℝ} (hf : Measurable f) (k : ℕ) :
    corr ((block ℝ (Sghmc.root h γ σ Q₀)).prod P) (fun p => f (mid h (path h γ σ Q₀ w p.1 p.2 0)))
      (fun p => f (mid h (path h γ σ Q₀ w p.1 p.2 k))) =
    corr ((block ℝ (Cm h γ σ Q₀)).prod P) (fun p => f (pair h γ σ Q₀ w k p).1) (fun p => f (pair h γ σ Q₀ w k p).2) :=
  corr_map (law_mid hw h γ σ Q₀ k).1 (measurable_pair hw h γ σ Q₀ (block ℝ (Cm h γ σ Q₀)) k) (law_mid hw h γ σ Q₀ k).2 hf

theorem sum_powers (h0 : 0 < h) (hγ : 0 < γ) (hs : h ^ 2 + 2 * γ * h < 4) :
    2 * (∑' k, (Am h γ ^ k) 0 0) - 1 = 2 * γ / h := by
  have S := tsum_pow (stable h0 hγ hs)
  have s00 := congrFun (congrFun S 0) 0
  have s10 := congrFun (congrFun S 1) 0
  simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply] at s00 s10
  generalize (∑' k, (Am h γ ^ k) 0 0) = x at *
  generalize (∑' k, (Am h γ ^ k) 1 0) = y at *
  have e0 : x = 1 + ((1 - h ^ 2 / 2) * x + h / 2 * (2 - γ * h - h ^ 2 / 2) * y) := by simpa [Am] using s00
  have e1 : y = -(h * x) + (1 - γ * h - h ^ 2 / 2) * y := by simpa [Am] using s10
  have hy : h * y = -1 := by linear_combination (-1 : ℝ) * e0 + h / 2 * e1
  have hx : h ^ 2 * x = γ * h + h ^ 2 / 2 := by linear_combination h * e1 - (γ * h + h ^ 2 / 2) * hy
  rw [eq_div_iff h0.ne']
  have : h * ((2 * x - 1) * h) = h * (2 * γ) := by linear_combination 2 * hx
  exact mul_left_cancel₀ h0.ne' this

/-- `app:cost-table`, SGHMC: in the stationary chain of `eq:sghmc` the correlations of the mid-drift record at lag `k` are
the first entries of the powers of `Am`, and those of its square are their squares. -/
theorem sghmc_corr {w : ℕ × Fin 2 → Ω → ℝ} (hw : Noise w P) (h0 : 0 < h) (hγ : 0 < γ) (hQ : 0 ≤ Q₀)
    (hq : 0 < h ^ 2 * σ ^ 2 + Q₀) (hs : h ^ 2 + 2 * γ * h < 4) (k : ℕ) :
    corr ((block ℝ (Sghmc.root h γ σ Q₀)).prod P) (fun p => mid h (path h γ σ Q₀ w p.1 p.2 0))
        (fun p => mid h (path h γ σ Q₀ w p.1 p.2 k)) = (Am h γ ^ k) 0 0 ∧
      corr ((block ℝ (Sghmc.root h γ σ Q₀)).prod P) (fun p => mid h (path h γ σ Q₀ w p.1 p.2 0) ^ 2)
        (fun p => mid h (path h γ σ Q₀ w p.1 p.2 k) ^ 2) = (Am h γ ^ k) 0 0 ^ 2 := by
  have hd : 0 < 4 - 2 * γ * h - h ^ 2 := by linarith
  have hV : 0 < (h ^ 2 * σ ^ 2 + Q₀) / (2 * γ * h) := by positivity
  have hW : 0 ≤ Sghmc.W h γ σ Q₀ := by rw [Sghmc.W]; positivity
  have c := corr_chain hw hV hW (Cm_cov h0 hγ hQ hs) (Am_cov (σ := σ) h0 hγ hQ hs) k
  exact ⟨(corr_mid hw h γ σ Q₀ measurable_id k).trans c.1,
    (corr_mid hw h γ σ Q₀ (f := fun x => x ^ 2) (by fun_prop) k).trans c.2⟩

/-- **`app:cost-table`, SGHMC**: the discrete autocorrelation time of the mid-drift record is `2 γ/h` in the whole stability
region, for every added noise `Q₀`. -/
theorem sghmc_time {w : ℕ × Fin 2 → Ω → ℝ} (hw : Noise w P) (h0 : 0 < h) (hγ : 0 < γ) (hQ : 0 ≤ Q₀)
    (hq : 0 < h ^ 2 * σ ^ 2 + Q₀) (hs : h ^ 2 + 2 * γ * h < 4) :
    time (fun k => corr ((block ℝ (Sghmc.root h γ σ Q₀)).prod P) (fun p => mid h (path h γ σ Q₀ w p.1 p.2 0))
      (fun p => mid h (path h γ σ Q₀ w p.1 p.2 k))) = 2 * γ / h := by
  rw [← sum_powers h0 hγ hs, time]
  congr 2
  exact tsum_congr fun k => (sghmc_corr hw h0 hγ hQ hq hs k).1

/-- `app:cost-table`, SGHMC: at fixed friction, `h` times the discrete time of the squared record tends to `(1 + γ²)/γ`, so the
cost of `x₁²` tends to that of the Langevin limit. -/
theorem sghmc_square_limit {w : ℕ × Fin 2 → Ω → ℝ} (hw : Noise w P) (hγ : 0 < γ) {h : ℕ → ℝ} (hpos : ∀ j, 0 < h j)
    (hlim : Tendsto h atTop (𝓝 0)) (hs : ∀ j, h j ^ 2 + 2 * γ * h j < 4) {σ Q₀ : ℕ → ℝ} (hQ : ∀ j, 0 ≤ Q₀ j)
    (hq : ∀ j, 0 < h j ^ 2 * σ j ^ 2 + Q₀ j) :
    Tendsto (fun j => h j * time fun k => corr ((block ℝ (Sghmc.root (h j) γ (σ j) (Q₀ j))).prod P)
      (fun p => mid (h j) (path (h j) γ (σ j) (Q₀ j) w p.1 p.2 0) ^ 2)
      (fun p => mid (h j) (path (h j) γ (σ j) (Q₀ j) w p.1 p.2 k) ^ 2)) atTop (𝓝 ((1 + γ ^ 2) / γ)) := by
  have hA : Tendsto (fun j => (h j)⁻¹ • (Am (h j) γ - 1)) atTop (𝓝 (drift γ)) := by
    have e : ∀ j, (h j)⁻¹ • (Am (h j) γ - 1) = !![-(h j / 2), 1 - γ * h j / 2 - h j ^ 2 / 4; -1, -γ - h j / 2] := fun j => by
      have := (hpos j).ne'
      ext a b
      fin_cases a <;> fin_cases b <;> simp [Am] <;> field_simp <;> ring
    simp only [e]
    refine tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => ?_
    have c : ∀ g : ℝ → ℝ, Continuous g → Tendsto (fun j => g (h j)) atTop (𝓝 (g 0)) := fun g hg => (hg.tendsto 0).comp hlim
    fin_cases a <;> fin_cases b
    · simpa [drift] using c (fun x => -(x / 2)) (by fun_prop)
    · have := c (fun x => 1 - γ * x / 2 - x ^ 2 / 4) (by fun_prop)
      norm_num at this
      simpa [drift] using this
    · simp [drift]
    · simpa [drift] using c (fun x => -γ - x / 2) (by fun_prop)
  refine (times_limit hγ hpos hlim hA).2.congr fun j => ?_
  rw [time]
  congr 3
  exact tsum_congr fun k => (sghmc_corr hw (hpos j) hγ (hQ j) (hq j) (hs j) k).2.symm

end RTS.TextNoiseAR
