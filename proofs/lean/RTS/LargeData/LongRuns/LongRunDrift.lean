import RTS.LargeData.LongRuns.LongRunEnergyStep

/-!
# A drift inequality of every order (paper: `prop:long-runs`)

`Vq` is the power `q + 1` of the energy of the corrected position, plus a small multiple of the power `4 (q + 1)` of the velocity. If the midpoint of the state is in a
small ball around the mode, one step of the chain multiplies the mean of `Vq` by `1 - c₂ e ^ 2` and adds at most `C₂ e ^ 2`. The constants do not depend on the data set, on
the step or on the state.

* `drift`: the drift inequality, from the bound `BigLongPoint.point` for given random numbers;
* `Vq_low`, `Vq_top`: the function `Vq` and the distance of the midpoint from the mode.

The velocity needs the power `4 (q + 1)`, because the corrected position moves by a term that is quadratic in the velocity.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal

namespace RTS.BigLongDrift

open BigDefs BigCorr RateEnergy BigLongPos BigLongPoint
open ChainStep (mid)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### The function `Vq` -/

/-- **The function of the drift inequality**: the power `q + 1` of the energy of the corrected position, plus `Λ e ^ 2` times the power `4 (q + 1)` of the velocity. -/
noncomputable def Vq {B : Type*} [Fintype B] (p : B → ℝ) (H : E →L[ℝ] E) (K : B → E → E →L[ℝ] E) (m : E) (h c e : ℝ) (q : ℕ) (Λ : ℝ) (z : E × E) : ℝ :=
  En H h (P1 p K m h c e z) ^ (q + 1) + Λ * e ^ 2 * ‖z.2‖ ^ (4 * (q + 1))

variable [MeasurableSpace E] [BorelSpace E]

/-- **The drift inequality.** The radius `ρ`, the weight `Λ` and the numbers `c₂`, `C₂` depend on `q`, on the dimension and on the constants `C`, `α`, `b₀`, `l`. If the midpoint
of the state `z` is in the ball of radius `ρ` around the mode, then the mean of `Vq` after one step is at most `(1 - c₂ e ^ 2) Vq z + C₂ e ^ 2`. -/
theorem drift (q : ℕ) {C α b₀ l : ℝ} (α0 : 0 < α) (b0 : 0 < b₀) (l0 : 0 < l) : ∃ ρ Λ c₂ C₂ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ 1 ≤ Λ ∧ 0 < c₂ ∧ c₂ ≤ α / 8 ∧ 0 ≤ C₂ ∧
    ∀ {B : Type*} [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B] {p : B → ℝ} {H : E →L[ℝ] E} {s : E → E} {n : B → E → E} {K : B → E → E →L[ℝ] E}
    {m q₀ : E} {h c σ e : ℝ}, Cmp p H s n K m q₀ h c σ e C α → Low H h e b₀ l → ∀ (ν : Measure B) [IsProbabilityMeasure ν], (∀ b, ν.real {b} = p b) →
    ∀ z : E × E, ‖mid h z - m‖ ≤ ρ → ∫⁻ w, ENNReal.ofReal (Vq p H K m h c e q Λ (F1 s n K h c σ z w)) ∂ν.prod (stdGaussian E) ≤
      ENNReal.ofReal ((1 - c₂ * e ^ 2) * Vq p H K m h c e q Λ z + C₂ * e ^ 2) := by
  by_cases C1 : 1 ≤ C
  swap
  · exact ⟨1, 1, α / 8, 0, one_pos, le_rfl, le_rfl, by positivity, le_rfl, le_rfl, fun D => absurd D.C1 C1⟩
  have C0 : 0 < C := by linarith
  obtain ⟨c₃, c30, pt⟩ := point (E := E) q α0 b0 l0 C1
  obtain ⟨V₀, V00, vl⟩ := BigLongPow.vel (E := E) (4 * q + 2) (C := C) α0
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = b₀ * α * l / 8 := ⟨_, rfl⟩
  have c10 : 0 < c₁ := by rw [hc₁]; positivity
  have e4 : 4 * (q + 1) = 4 * q + 2 + 2 := by ring
  obtain ⟨G, hG⟩ : ∃ G, G = BigLongPow.gm E (4 * (q + 1)) := ⟨_, rfl⟩
  have G0 : 0 ≤ G := by rw [hG]; exact BigLongPow.gm_nonneg _
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = 8 * c₃ / α + 1 := ⟨_, rfl⟩
  have Λ1 : 1 ≤ Λ := by rw [hΛ]; have : 0 ≤ 8 * c₃ / α := by positivity
                        linarith
  have Λ0 : 0 ≤ Λ := by linarith
  have ab : c₃ ≤ Λ * (α / 8) := by
    have : 8 * c₃ / α * (α / 8) = c₃ := by field_simp
    rw [hΛ, add_mul, this]; linarith
  obtain ⟨c₂, hc₂⟩ : ∃ c₂, c₂ = min c₁ (α / 8) := ⟨_, rfl⟩
  have c20 : 0 < c₂ := by rw [hc₂]; exact lt_min c10 (by positivity)
  have c21 : c₂ ≤ c₁ := by rw [hc₂]; exact min_le_left _ _
  have c2a : c₂ ≤ α / 8 := by rw [hc₂]; exact min_le_right _ _
  refine ⟨min 1 (b₀ * α ^ 2 * l / (4 * C ^ 2)), Λ, c₂, c₃ * (1 + G) + Λ * V₀, lt_min one_pos (by positivity), min_le_left _ _, Λ1,
    c20, c2a, by positivity, ?_⟩
  intro B _ _ _ p H s n K m q₀ h c σ e D L ν _ hν z hz
  have e0 := D.e0
  have small : 4 * C ^ 2 * min 1 (b₀ * α ^ 2 * l / (4 * C ^ 2)) ≤ b₀ * α ^ 2 * l := by
    calc _ ≤ 4 * C ^ 2 * (b₀ * α ^ 2 * l / (4 * C ^ 2)) := by gcongr; exact min_le_right _ _
      _ = _ := by field_simp
  obtain ⟨u, w, mu, pz⟩ := pt D L (min_le_left _ _) small z hz
  have vz := vl D ν hν z
  rw [← e4] at vz
  obtain ⟨x, hx⟩ : ∃ x, x = En H h (P1 p K m h c e z) ^ (q + 1) := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = ‖z.2‖ ^ (4 * (q + 1)) := ⟨_, rfl⟩
  have x0 : 0 ≤ x := by rw [hx]; exact pow_nonneg (En_nonneg L _) _
  have V0 : 0 ≤ V := by rw [hV]; positivity
  rw [← hV] at vz
  rw [← hc₁, ← hx, ← hV] at pz
  have pos : ∫⁻ o, ENNReal.ofReal (En H h (P1 p K m h c e (F1 s n K h c σ z o)) ^ (q + 1)) ∂ν.prod (stdGaussian E) ≤
      ENNReal.ofReal ((1 - c₁ * e ^ 2) * x + c₃ * e ^ 2 * (1 + V + G)) := by
    refine (BigLongPow.one hν (f := fun o => En H h (P1 p K m h c e (F1 s n K h c σ z o)) ^ (q + 1)) (fun o => pow_nonneg (En_nonneg L _) _)
      (u := fun b => ((1 - c₁ * e ^ 2) * x + c₃ * e ^ 2 * (1 + V)) + u b) (w := fun _ => w) (r := c₃ * e ^ 2) (4 * (q + 1))
      (fun b ζ => (pz b ζ).trans (le_of_eq (by ring)))).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    simp only [mul_add (p _), sum_add_distrib]
    rw [mu, ← hG]
    simp only [← sum_mul, D.p1]; ring
  have mP : Measurable (P1 p K m h c e) := (P1_cont D).measurable
  have mF : Measurable (F1 s n K h c σ z) := (F1_meas D).comp measurable_prodMk_left
  have mV : Measurable fun o : B × E => ENNReal.ofReal (‖(F1 s n K h c σ z o).2‖ ^ (4 * (q + 1))) := (mF.snd.norm.pow_const _).ennreal_ofReal
  have sum : ∀ o : B × E, ENNReal.ofReal (Vq p H K m h c e q Λ (F1 s n K h c σ z o)) =
      ENNReal.ofReal (En H h (P1 p K m h c e (F1 s n K h c σ z o)) ^ (q + 1)) + ENNReal.ofReal (Λ * e ^ 2) * ENNReal.ofReal (‖(F1 s n K h c σ z o).2‖ ^ (4 * (q + 1))) :=
    fun o => by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (pow_nonneg (En_nonneg L _) _) (by positivity)]; rfl
  simp only [sum]
  rw [lintegral_add_right _ (mV.const_mul _), lintegral_const_mul _ mV]
  have a1 := D.α1
  have e2 : e ^ 2 ≤ 1 := pow_le_one₀ e0.le D.e1
  have k0 : c₂ * e ^ 2 ≤ α / 8 * 1 := by gcongr
  have k1 : 0 ≤ 1 - c₂ * e ^ 2 := by linarith
  have pos' : ∫⁻ o, ENNReal.ofReal (En H h (P1 p K m h c e (F1 s n K h c σ z o)) ^ (q + 1)) ∂ν.prod (stdGaussian E) ≤
      ENNReal.ofReal ((1 - c₂ * e ^ 2) * x + c₃ * e ^ 2 * (1 + V + G)) := pos.trans (ENNReal.ofReal_le_ofReal (by
    have : c₂ * e ^ 2 * x ≤ c₁ * e ^ 2 * x := by gcongr
    linarith))
  refine (add_le_add pos' (mul_le_mul_right vz _)).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (mul_nonneg (by positivity) (add_nonneg (mul_nonneg (by linarith) V0) V00))]
  refine ENNReal.ofReal_le_ofReal ?_
  have goal : (1 - c₂ * e ^ 2) * x + c₃ * e ^ 2 * (1 + V + G) + Λ * e ^ 2 * ((1 - α / 4) * V + V₀) ≤
      (1 - c₂ * e ^ 2) * (x + Λ * e ^ 2 * V) + (c₃ * (1 + G) + Λ * V₀) * e ^ 2 := by
    have j1 : c₂ * e ^ 2 * (Λ * e ^ 2 * V) ≤ α / 8 * 1 * (Λ * e ^ 2 * V) := by gcongr
    have j2 : c₃ * (e ^ 2 * V) ≤ Λ * (α / 8) * (e ^ 2 * V) := by gcongr
    linarith
  rw [hx, hV] at goal
  rw [hx, hV]
  exact goal

/-! ### Properties of `Vq` -/

section

variable {B : Type*} [Fintype B] {p : B → ℝ} {H : E →L[ℝ] E} {s : E → E} {n : B → E → E} {K : B → E → E →L[ℝ] E} {m q₀ : E} {h c σ e C α b₀ l Λ : ℝ}

omit [MeasurableSpace E] [BorelSpace E] in
theorem Vq_nonneg (L : Low H h e b₀ l) (Λ0 : 0 ≤ Λ) (q : ℕ) (z : E × E) : 0 ≤ Vq p H K m h c e q Λ z :=
  add_nonneg (pow_nonneg (En_nonneg L _) _) (by positivity)

theorem Vq_meas (D : Cmp p H s n K m q₀ h c σ e C α) (q : ℕ) : Measurable (Vq p H K m h c e q Λ) := by
  have k := P1_cont D
  unfold Vq BigLongPos.En
  exact (((continuous_const.mul ((H.continuous.comp k).inner k)).pow _).add (continuous_const.mul (continuous_snd.norm.pow _))).measurable

omit [MeasurableSpace E] [BorelSpace E] in
/-- A bound of `Vq` for a midpoint within `r e` of the mode and a velocity of size `r`. -/
theorem Vq_top (D : Cmp p H s n K m q₀ h c σ e C α) (L : Low H h e b₀ l) (Λ0 : 0 ≤ Λ) (q : ℕ) {r : ℝ} {z : E × E} (h1 : ‖mid h z - m‖ ≤ r * e)
    (h2 : ‖z.2‖ ≤ r) : Vq p H K m h c e q Λ z ≤ (C * (r * (1 + C / α)) ^ 2) ^ (q + 1) + Λ * r ^ (4 * (q + 1)) := by
  have e0 := D.e0
  have a0 := D.α0
  have C1 := D.C1
  have r0 : 0 ≤ r := (norm_nonneg _).trans h2
  have e2 : e ^ 2 ≤ 1 := pow_le_one₀ e0.le D.e1
  have nP : ‖P1 p K m h c e z‖ ≤ r * (1 + C / α) := by
    have k1 : ‖e⁻¹ • (mid h z - m)‖ ≤ r := by
      rw [norm_smul, norm_inv, norm_eq_abs, abs_of_pos e0, inv_mul_eq_div, div_le_iff₀ e0]; exact h1
    have k2 := corr_le D (mid h z) z.2
    have k3 : C / α * e * ‖z.2‖ ≤ C / α * 1 * r := by have := D.e1; gcongr
    rw [P1]
    exact (norm_add_le _ _).trans (by linarith)
  have k : En H h (P1 p K m h c e z) ≤ C * (r * (1 + C / α)) ^ 2 := (En_top D _).trans (by gcongr)
  have k0 := En_nonneg L (P1 p K m h c e z)
  unfold Vq
  calc _ ≤ (C * (r * (1 + C / α)) ^ 2) ^ (q + 1) + Λ * 1 * r ^ (4 * (q + 1)) := by gcongr
    _ = _ := by ring

omit [MeasurableSpace E] [BorelSpace E] in
/-- **The distance of the midpoint from the mode** is bounded by the function `Vq`. -/
theorem Vq_low (D : Cmp p H s n K m q₀ h c σ e C α) (L : Low H h e b₀ l) (Λ1 : 1 ≤ Λ) (q : ℕ) (z : E × E) :
    (‖mid h z - m‖ / e) ^ (2 * (q + 1)) ≤ 2 ^ (2 * (q + 1)) * ((1 / l) ^ (q + 1) + (C / α) ^ (2 * (q + 1))) * (Vq p H K m h c e q Λ z + 1) := by
  have e0 := D.e0
  have a0 := D.α0
  have C1 := D.C1
  have l0 := L.l0
  have e2 : e ^ 2 ≤ 1 := pow_le_one₀ e0.le D.e1
  obtain ⟨P, hP⟩ : ∃ P, P = P1 p K m h c e z := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = En H h P := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = ‖z.2‖ := ⟨_, rfl⟩
  have x0 : 0 ≤ x := by rw [hx]; exact En_nonneg L P
  have v0 : 0 ≤ v := hv ▸ norm_nonneg _
  obtain ⟨j, hj⟩ : ∃ j, j = q + 1 := ⟨_, rfl⟩
  have eV : Vq p H K m h c e q Λ z = x ^ j + Λ * e ^ 2 * v ^ (4 * j) := by rw [hx, hP, hv, hj]; rfl
  have k1 : ‖mid h z - m‖ / e ≤ ‖P‖ + C / α * e * v := by
    have a : ‖e⁻¹ • (mid h z - m)‖ = ‖mid h z - m‖ / e := by rw [norm_smul, norm_inv, norm_eq_abs, abs_of_pos e0]; ring
    have b : e⁻¹ • (mid h z - m) = P - gs h c e • Psi p K c (mid h z) z.2 := by rw [hP, P1]; abel
    rw [← a, b, hv]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl (corr_le D _ _))
  have k2 : ‖P‖ ^ (2 * j) ≤ (1 / l) ^ j * x ^ j := by
    rw [pow_mul, ← mul_pow]
    refine pow_le_pow_left₀ (sq_nonneg _) ?_ j
    have := L.low P
    rw [one_div, inv_mul_eq_div, le_div_iff₀ l0, hx, BigLongPos.En]; linarith
  have k3 : (C / α * e * v) ^ (2 * j) ≤ (C / α) ^ (2 * j) * (Λ * e ^ 2 * v ^ (4 * j) + 1) := by
    have a : e ^ (2 * j) ≤ e ^ 2 := pow_le_pow_of_le_one e0.le D.e1 (by omega)
    have b : v ^ (2 * j) ≤ v ^ (4 * j) + 1 := by
      have : v ^ (4 * j) = (v ^ (2 * j)) ^ 2 := by rw [← pow_mul]; congr 1; ring
      rw [this]; nlinarith [sq_nonneg (v ^ (2 * j) - 1)]
    have c : e ^ 2 * v ^ (4 * j) ≤ Λ * (e ^ 2 * v ^ (4 * j)) := le_mul_of_one_le_left (by positivity) Λ1
    calc _ = (C / α) ^ (2 * j) * (e ^ (2 * j) * v ^ (2 * j)) := by rw [mul_pow, mul_pow]; ring
      _ ≤ (C / α) ^ (2 * j) * (e ^ 2 * (v ^ (4 * j) + 1)) := by gcongr
      _ ≤ _ := by gcongr; linarith
  have x1 : 0 ≤ x ^ j := by positivity
  have x2 : 0 ≤ Λ * e ^ 2 * v ^ (4 * j) := by positivity
  rw [← hj, eV]
  have k4 : (‖P‖ + C / α * e * v) ^ (2 * j) ≤ 2 ^ (2 * j - 1) * (‖P‖ ^ (2 * j) + (C / α * e * v) ^ (2 * j)) := add_pow_le (norm_nonneg _) (by positivity) _
  have k5 : (2 : ℝ) ^ (2 * j - 1) ≤ 2 ^ (2 * j) := pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
  calc _ ≤ (‖P‖ + C / α * e * v) ^ (2 * j) := pow_le_pow_left₀ (by positivity) k1 _
    _ ≤ 2 ^ (2 * j) * ((1 / l) ^ j * x ^ j + (C / α) ^ (2 * j) * (Λ * e ^ 2 * v ^ (4 * j) + 1)) := k4.trans (by gcongr)
    _ ≤ 2 ^ (2 * j) * ((1 / l) ^ j * (x ^ j + Λ * e ^ 2 * v ^ (4 * j) + 1) + (C / α) ^ (2 * j) * (x ^ j + Λ * e ^ 2 * v ^ (4 * j) + 1)) := by
        gcongr <;> linarith
    _ = _ := by ring

end

end RTS.BigLongDrift
