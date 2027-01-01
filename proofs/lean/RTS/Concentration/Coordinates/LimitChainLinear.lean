import RTS.Dynamics.LinearLangevin.LinearChainToLangevin
import RTS.Concentration.LimitMap.AdaptedDistance

/-!
# The limit linear chain (paper: `e:limitchain`, `thm:limit`)

The chain of one coordinate on the noisy circular orbit, with `R_∞ = R + h²/4` and `q̄_∞ = h/2`. It is linear with step matrix `M`
and noise matrix `N`. At a fixed point `(R, 0)` of the limit map its stationary covariance is `diag (R, 1)`. For small steps
`M = 1 + h Γ + o(h)` and `N Nᵀ = h diag (0, 2 (c² γₙ + γᵣ)) + o(h)`, where `c` scales the noise of the coordinate.
-/

open Filter Topology Matrix Real

set_option linter.unusedSectionVars false

namespace RTS.LimitLinear

open LyapunovStep NoisyStep

/-- `δ`. -/
noncomputable def del (h σ R : ℝ) : ℝ := h * √(R + h ^ 2 / 4 + σ ^ 2)
/-- `Z`. -/
noncomputable def Zv (h σ R : ℝ) : ℝ := cosh (del h σ R) - h * (h / 2) / del h σ R * sinh (del h σ R)
/-- `λ_v`. -/
noncomputable def lv (h σ R : ℝ) : ℝ := 1 / Zv h σ R
/-- `β_v`. -/
noncomputable def bv (h σ R : ℝ) : ℝ :=
  h / (del h σ R * Zv h σ R) * (sinh (del h σ R) - h * (h / 2) / del h σ R * (cosh (del h σ R) - 1))
/-- `ρ_r`. -/
noncomputable def rf (T : ℝ) : ℝ := 1 / √(1 + T)

/-- One step of the limit chain for a coordinate whose gradient noise is multiplied by `c`. The state is `(x, v)`. -/
noncomputable def next (h σ T R c : ℝ) (z w : Fin 2 → ℝ) : Fin 2 → ℝ :=
  let y := z 0 + h / 2 * z 1
  let v := lv h σ R * z 1 + bv h σ R * (-y + σ * (c * w 0))
  ![y + h / 2 * v, rf T * v + √(1 - rf T ^ 2) * w 1]

noncomputable def M (h σ T R : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 - h / 2 * bv h σ R, h / 2 * (1 + lv h σ R - bv h σ R * (h / 2)); -(rf T * bv h σ R), rf T * (lv h σ R - bv h σ R * (h / 2))]

noncomputable def N (h σ T R c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![h / 2 * (bv h σ R * σ * c), 0; rf T * (bv h σ R * σ * c), √(1 - rf T ^ 2)]

theorem next_eq (h σ T R c : ℝ) (z w : Fin 2 → ℝ) : next h σ T R c z w = M h σ T R *ᵥ z + N h σ T R c *ᵥ w := by
  funext i
  fin_cases i <;> simp [next, M, N, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

variable {h σ T R : ℝ}

/-- `δ²`. -/
noncomputable def xs (h σ R : ℝ) : ℝ := h ^ 2 * (R + h ^ 2 / 4 + σ ^ 2)

theorem sqrt_xs (h0 : 0 < h) : √(xs h σ R) = del h σ R := by
  rw [xs, Real.sqrt_mul (sq_nonneg h), Real.sqrt_sq h0.le, del]

theorem del_pos (h0 : 0 < h) (hR : 0 < R) : 0 < del h σ R := mul_pos h0 (Real.sqrt_pos.mpr (by positivity))

theorem xs_pos (h0 : 0 < h) (hR : 0 < R) : 0 < xs h σ R := by unfold xs; positivity

theorem del_sq (h0 : 0 < h) (hR : 0 < R) : del h σ R ^ 2 = xs h σ R := by rw [← sqrt_xs h0, Real.sq_sqrt (xs_pos h0 hR).le]

theorem Zv_eq (h0 : 0 < h) (hR : 0 < R) : Zv h σ R = 1 + xs h σ R * a2 (xs h σ R) - h * (h / 2) * a1 (xs h σ R) := by
  have d := (del_pos (σ := σ) h0 hR).ne'
  rw [a1, a2, sqrt_xs h0, ← del_sq h0 hR, Zv]
  field_simp; ring

theorem bv_eq (h0 : 0 < h) (hR : 0 < R) : bv h σ R = h * (a1 (xs h σ R) - h * (h / 2) * a2 (xs h σ R)) / Zv h σ R := by
  have d := (del_pos (σ := σ) h0 hR).ne'
  rw [a1, a2, sqrt_xs h0, ← del_sq h0 hR, bv]
  rcases eq_or_ne (Zv h σ R) 0 with hz | hz
  · simp [hz]
  · field_simp

theorem xx_eq : xx h (σ ^ 2 * h ^ 2) R 0 = xs h σ R := by simp only [xx, rr, xs]; ring

theorem ZZ_eq (h0 : 0 < h) (hR : 0 < R) : ZZ h (σ ^ 2 * h ^ 2) R 0 = Zv h σ R := by
  have d := (del_pos (σ := σ) h0 hR).ne'
  rw [ZZ, xx_eq, sqrt_xs h0, a1, sqrt_xs h0, Zv, pp]; field_simp; ring

theorem Zv_pos (h0 : 0 < h) (hR : 0 < R) (hσ : 0 < σ) : 0 < Zv h σ R := by
  rw [← ZZ_eq h0 hR]
  exact ZZ_pos h0 (by positivity) (by simpa using hR)

/-- Unit speed. -/
theorem speed (h0 : 0 < h) (hR : 0 < R) (hσ : 0 < σ) :
    lv h σ R ^ 2 - 2 * lv h σ R * bv h σ R * (h / 2) + bv h σ R ^ 2 * (R + h ^ 2 / 4 + σ ^ 2) = 1 := by
  have d := (del_pos (σ := σ) h0 hR).ne'
  have z := (Zv_pos h0 hR hσ).ne'
  have e : R + h ^ 2 / 4 + σ ^ 2 = del h σ R ^ 2 / h ^ 2 := by rw [del_sq h0 hR, xs]; field_simp
  have c := cosh_sq (del h σ R)
  have hz : Zv h σ R = cosh (del h σ R) - h * (h / 2) / del h σ R * sinh (del h σ R) := rfl
  rw [e, lv, bv]
  have key : 1 - 2 * (h * (h / 2) / del h σ R) * (sinh (del h σ R) - h * (h / 2) / del h σ R * (cosh (del h σ R) - 1)) +
      (sinh (del h σ R) - h * (h / 2) / del h σ R * (cosh (del h σ R) - 1)) ^ 2 = Zv h σ R ^ 2 := by
    rw [hz]
    linear_combination ((h * (h / 2) / del h σ R) ^ 2 - 1) * c
  generalize sinh (del h σ R) - h * (h / 2) / del h σ R * (cosh (del h σ R) - 1) = A at *
  have e2 : (1 / Zv h σ R) ^ 2 - 2 * (1 / Zv h σ R) * (h / (del h σ R * Zv h σ R) * A) * (h / 2) +
      (h / (del h σ R * Zv h σ R) * A) ^ 2 * (del h σ R ^ 2 / h ^ 2) =
      (1 - 2 * (h * (h / 2) / del h σ R) * A + A ^ 2) / Zv h σ R ^ 2 := by
    field_simp
  rw [e2, key, div_self (pow_ne_zero 2 z)]

/-- The mean of `y v'` at stationarity. -/
theorem mean_yv (h0 : 0 < h) (hR : 0 < R) (hσ : 0 < σ) :
    lv h σ R * (h / 2) - bv h σ R * (R + h ^ 2 / 4) = ee h (σ ^ 2 * h ^ 2) R 0 := by
  have z := (Zv_pos h0 hR hσ).ne'
  have d := (xs_pos (σ := σ) h0 hR).ne'
  rw [ee, ZZ_eq h0 hR, xx_eq, lv, bv_eq h0 hR, pp]
  have hz := Zv_eq (σ := σ) h0 hR
  field_simp
  rw [hz, xs]
  ring

theorem transpose_two (a b c d : ℝ) : !![a, b; c, d]ᵀ = !![a, c; b, d] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem cov_two (a b c d p r s x : ℝ) : !![a, b; c, d] * !![x, 0; 0, 1] * !![a, b; c, d]ᵀ + !![p, 0; r, s] * !![p, 0; r, s]ᵀ =
    !![a * a * x + b * b + p * p, a * c * x + b * d + p * r; a * c * x + b * d + p * r, c * c * x + d * d + r * r + s * s] := by
  rw [transpose_two, transpose_two, Matrix.mul_fin_two, Matrix.mul_fin_two, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- **Stationary covariance of the limit chain at a fixed point `(R, 0)` of the limit map.** -/
theorem stationary (h0 : 0 < h) (hR : 0 < R) (hσ : 0 < σ) (hT : 0 ≤ T) (hF : Fl h σ T (R, 0) = (R, 0)) :
    M h σ T R * !![R, 0; 0, 1] * (M h σ T R)ᵀ + N h σ T R 1 * (N h σ T R 1)ᵀ = !![R, 0; 0, 1] := by
  have e2 := speed h0 hR hσ
  have hρ : 0 < rf T := by unfold rf; positivity
  have hρ1 : rf T ^ 2 ≤ 1 := by
    rw [rf, div_pow, one_pow, Real.sq_sqrt (by linarith), div_le_one (by linarith)]; linarith
  have e1 : lv h σ R * (h / 2) - bv h σ R * (R + h ^ 2 / 4) = -(h / 2) := by
    rw [mean_yv h0 hR hσ]
    have := congrArg Prod.snd hF
    simp only [Fl, F2] at this
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hρ.ne'
    · linarith
  have e3 := Real.mul_self_sqrt (sub_nonneg.mpr hρ1)
  have mk : ∀ {a b c d a' b' c' d' : ℝ}, a = a' → b = b' → c = c' → d = d' → !![a, b; c, d] = !![a', b'; c', d'] := by
    rintro a b c d _ _ _ _ rfl rfl rfl rfl; rfl
  rw [M, N, cov_two]
  refine mk ?_ ?_ ?_ ?_
  · linear_combination h * e1 + h ^ 2 / 4 * e2
  · linear_combination rf T * e1 + rf T * (h / 2) * e2
  · linear_combination rf T * e1 + rf T * (h / 2) * e2
  · linear_combination rf T ^ 2 * e2 + e3

/-! ### Small steps -/

/-- Steps `h → 0` at fixed friction rates. The refresh multiplies the velocity by `rf T = 1 - γᵣ h + o(h)`. -/
structure Regime (γn γr : ℝ) (h σ T R : ℕ → ℝ) : Prop where
  h_pos : ∀ j, 0 < h j
  h_lim : Tendsto h atTop (𝓝 0)
  s_pos : ∀ j, 0 < σ j
  noise : ∀ j, σ j ^ 2 * h j = 2 * γn
  T_nonneg : ∀ j, 0 ≤ T j
  refresh : Tendsto (fun j => (1 - rf (T j)) / h j) atTop (𝓝 γr)
  R_pos : ∀ j, 0 < R j
  R_lim : Tendsto R atTop (𝓝 1)

variable {γn γr : ℝ} {h σ T R : ℕ → ℝ}

theorem lim_a : Tendsto a1 (𝓝[>] 0) (𝓝 1) ∧ Tendsto a2 (𝓝[>] 0) (𝓝 (1 / 2)) := by
  have l : Tendsto (fun x : ℝ => 1 * |x|) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun x : ℝ => 1 * |x|) (𝓝 0) (𝓝 (1 * |(0 : ℝ)|)) := (continuous_const.mul continuous_abs).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  have ev : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x ∧ x ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iic_mem_nhds (zero_lt_one (α := ℝ)))] with x a b using ⟨a, b⟩
  constructor
  · refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ l)
    filter_upwards [ev] with x hx using (series_bounds hx.1 hx.2).2.1
  · refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ l)
    filter_upwards [ev] with x hx using (series_bounds hx.1 hx.2).2.2

theorem limits (H : Regime γn γr h σ T R) :
    Tendsto (fun j => (lv (h j) (σ j) (R j) - 1) / h j) atTop (𝓝 (-γn)) ∧ Tendsto (fun j => bv (h j) (σ j) (R j) / h j) atTop (𝓝 1) ∧
      Tendsto (fun j => lv (h j) (σ j) (R j)) atTop (𝓝 1) ∧ Tendsto (fun j => bv (h j) (σ j) (R j)) atTop (𝓝 0) := by
  have hl := H.h_lim
  have ex : ∀ j, xs (h j) (σ j) (R j) / h j = h j * (R j + h j ^ 2 / 4) + 2 * γn := fun j => by
    have := (H.h_pos j).ne'
    rw [xs, ← H.noise j]; field_simp
  have lx : Tendsto (fun j => xs (h j) (σ j) (R j) / h j) atTop (𝓝 (2 * γn)) := by
    simp only [ex]
    have := (hl.mul (H.R_lim.add ((hl.pow 2).div_const 4))).add_const (2 * γn)
    simpa using this
  have lx0 : Tendsto (fun j => xs (h j) (σ j) (R j)) atTop (𝓝 0) := by
    have := lx.mul hl
    rw [mul_zero] at this
    exact this.congr fun j => div_mul_cancel₀ _ (H.h_pos j).ne'
  have lx1 : Tendsto (fun j => xs (h j) (σ j) (R j)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨lx0, .of_forall fun j => xs_pos (H.h_pos j) (H.R_pos j)⟩
  have l1 := lim_a.1.comp lx1
  have l2 := lim_a.2.comp lx1
  have lz : Tendsto (fun j => (Zv (h j) (σ j) (R j) - 1) / h j) atTop (𝓝 γn) := by
    have := (lx.mul l2).sub ((hl.div_const 2).mul l1)
    rw [zero_div, zero_mul, sub_zero, show 2 * γn * (1 / 2) = γn by ring] at this
    refine this.congr fun j => ?_
    have := (H.h_pos j).ne'
    simp only [Function.comp_apply]
    rw [Zv_eq (H.h_pos j) (H.R_pos j)]; field_simp; ring
  have lz1 : Tendsto (fun j => Zv (h j) (σ j) (R j)) atTop (𝓝 1) := by
    have := (lz.mul hl).add_const 1
    rw [mul_zero, zero_add] at this
    refine this.congr fun j => ?_
    have := (H.h_pos j).ne'
    field_simp; ring
  have zp : ∀ j, Zv (h j) (σ j) (R j) ≠ 0 := fun j => (Zv_pos (H.h_pos j) (H.R_pos j) (H.s_pos j)).ne'
  have ll : Tendsto (fun j => (lv (h j) (σ j) (R j) - 1) / h j) atTop (𝓝 (-γn)) := by
    have := (lz.div lz1 one_ne_zero).neg
    rw [div_one] at this
    refine this.congr fun j => ?_
    have := (H.h_pos j).ne'
    have := zp j
    rw [lv, Pi.div_apply]; field_simp; ring
  have lb : Tendsto (fun j => bv (h j) (σ j) (R j) / h j) atTop (𝓝 1) := by
    have := (l1.sub ((hl.mul (hl.div_const 2)).mul l2)).div lz1 one_ne_zero
    rw [zero_mul, zero_mul, sub_zero, div_one] at this
    refine this.congr fun j => ?_
    have := (H.h_pos j).ne'
    have := zp j
    rw [bv_eq (H.h_pos j) (H.R_pos j)]
    simp only [Pi.div_apply, Function.comp_apply]
    field_simp
  refine ⟨ll, lb, ?_, ?_⟩
  · have := (ll.mul hl).add_const 1
    rw [mul_zero, zero_add] at this
    refine this.congr fun j => ?_
    have := (H.h_pos j).ne'
    field_simp; ring
  · have := lb.mul hl
    rw [mul_zero] at this
    exact this.congr fun j => div_mul_cancel₀ _ (H.h_pos j).ne'

theorem rf_lim (H : Regime γn γr h σ T R) : Tendsto (fun j => rf (T j)) atTop (𝓝 1) := by
  have := (H.refresh.mul H.h_lim).const_sub 1
  rw [mul_zero, sub_zero] at this
  refine this.congr fun j => ?_
  rw [div_mul_cancel₀ _ (H.h_pos j).ne', sub_sub_cancel]

theorem rf_sq (T : ℝ) (hT : 0 ≤ T) : rf T ^ 2 ≤ 1 := by
  rw [rf, div_pow, one_pow, Real.sq_sqrt (by linarith), div_le_one (by linarith)]; linarith

theorem tendsto_two {f : ℕ → Matrix (Fin 2) (Fin 2) ℝ} {G : Matrix (Fin 2) (Fin 2) ℝ} (h00 : Tendsto (fun j => f j 0 0) atTop (𝓝 (G 0 0)))
    (h01 : Tendsto (fun j => f j 0 1) atTop (𝓝 (G 0 1))) (h10 : Tendsto (fun j => f j 1 0) atTop (𝓝 (G 1 0)))
    (h11 : Tendsto (fun j => f j 1 1) atTop (𝓝 (G 1 1))) : Tendsto f atTop (𝓝 G) := by
  refine tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => ?_
  fin_cases a <;> fin_cases b
  exacts [h00, h01, h10, h11]

theorem conv {f g : ℕ → ℝ} {a b : ℝ} (hf : Tendsto f atTop (𝓝 a)) (hab : b = a) (e : ∀ j, f j = g j) : Tendsto g atTop (𝓝 b) :=
  hab ▸ hf.congr e

/-- `M = 1 + h Γ_γ + o(h)` with `γ = γₙ + γᵣ`. -/
theorem matrix_limit (H : Regime γn γr h σ T R) :
    Tendsto (fun j => (h j)⁻¹ • (M (h j) (σ j) (T j) (R j) - 1)) atTop (𝓝 (Langevin.drift (γn + γr))) := by
  obtain ⟨l1, l2, l3, l4⟩ := limits H
  have hl := H.h_lim
  have lr := rf_lim H
  have hp : ∀ j, h j ≠ 0 := fun j => (H.h_pos j).ne'
  refine tendsto_two ?_ ?_ ?_ ?_
  · have := (l4.div_const 2).neg
    rw [zero_div, neg_zero] at this
    refine conv this (by simp [Langevin.drift]) fun j => ?_
    have := hp j
    simp [M]; field_simp
  · have := ((l3.const_add 1).sub (l4.mul (hl.div_const 2))).div_const 2
    rw [zero_mul, sub_zero, show ((1 : ℝ) + 1) / 2 = 1 by norm_num] at this
    refine conv this (by simp [Langevin.drift]) fun j => ?_
    have := hp j
    simp [M]; field_simp
  · have := (lr.mul l2).neg
    rw [one_mul] at this
    refine conv this (by simp [Langevin.drift]) fun j => ?_
    have := hp j
    simp [M]; field_simp
  · have := ((H.refresh.neg.mul l3).add l1).sub ((lr.mul l4).div_const 2)
    rw [mul_one, mul_zero, zero_div, sub_zero, show -γr + -γn = -(γn + γr) by ring] at this
    refine conv this (by simp [Langevin.drift]) fun j => ?_
    have := hp j
    simp only [M, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_eq, smul_eq_mul]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp
    ring

/-- `N Nᵀ = h diag (0, 2 (c² γₙ + γᵣ)) + o(h)`. -/
theorem noise_limit (H : Regime γn γr h σ T R) (c : ℝ) :
    Tendsto (fun j => (h j)⁻¹ • (N (h j) (σ j) (T j) (R j) c * (N (h j) (σ j) (T j) (R j) c)ᵀ)) atTop (𝓝 !![0, 0; 0, 2 * (c ^ 2 * γn + γr)]) := by
  obtain ⟨-, l2, -, -⟩ := limits H
  have hl := H.h_lim
  have lr := rf_lim H
  have hp : ∀ j, h j ≠ 0 := fun j => (H.h_pos j).ne'
  -- `β² σ² c² / h = (β / h)² 2 γₙ c²`
  have lq : Tendsto (fun j => (bv (h j) (σ j) (R j) / h j) ^ 2 * (2 * γn * c ^ 2)) atTop (𝓝 (2 * γn * c ^ 2)) := by
    simpa using (l2.pow 2).mul_const (2 * γn * c ^ 2)
  have eq : ∀ j, (bv (h j) (σ j) (R j) / h j) ^ 2 * (2 * γn * c ^ 2) = (h j)⁻¹ * (bv (h j) (σ j) (R j) * σ j * c) ^ 2 := fun j => by
    have := hp j
    rw [← H.noise j]; field_simp
  have en : ∀ j, N (h j) (σ j) (T j) (R j) c * (N (h j) (σ j) (T j) (R j) c)ᵀ =
      !![(h j / 2) ^ 2 * (bv (h j) (σ j) (R j) * σ j * c) ^ 2, h j / 2 * rf (T j) * (bv (h j) (σ j) (R j) * σ j * c) ^ 2;
         h j / 2 * rf (T j) * (bv (h j) (σ j) (R j) * σ j * c) ^ 2, rf (T j) ^ 2 * (bv (h j) (σ j) (R j) * σ j * c) ^ 2 + (1 - rf (T j) ^ 2)] :=
    fun j => by
      have := Real.mul_self_sqrt (sub_nonneg.mpr (rf_sq (T j) (H.T_nonneg j)))
      rw [N, transpose_two, Matrix.mul_fin_two]
      ext a b
      fin_cases a <;> fin_cases b
      · simp; ring
      · simp; ring
      · simp; ring
      · simp only [Fin.mk_one, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one]; linear_combination this
  simp only [en]
  refine tendsto_two ?_ ?_ ?_ ?_
  · have := ((hl.div_const 2).pow 2).mul lq
    rw [zero_div, zero_pow two_ne_zero, zero_mul] at this
    refine conv this (by simp [Langevin.drift]) fun j => ?_
    rw [eq]; simp; ring
  · have := ((hl.div_const 2).mul lr).mul lq
    rw [zero_div, zero_mul, zero_mul] at this
    refine conv this (by simp [Langevin.drift]) fun j => ?_
    rw [eq]; simp; ring
  · have := ((hl.div_const 2).mul lr).mul lq
    rw [zero_div, zero_mul, zero_mul] at this
    refine conv this (by simp [Langevin.drift]) fun j => ?_
    rw [eq]; simp; ring
  · have := ((lr.pow 2).mul lq).add (H.refresh.mul (lr.const_add 1))
    rw [one_pow, one_mul, show 2 * γn * c ^ 2 + γr * (1 + 1) = 2 * (c ^ 2 * γn + γr) by ring] at this
    refine conv this (by simp [Langevin.drift]) fun j => ?_
    have h1 := hp j
    rw [eq]; simp
    field_simp
    ring

end RTS.LimitLinear
