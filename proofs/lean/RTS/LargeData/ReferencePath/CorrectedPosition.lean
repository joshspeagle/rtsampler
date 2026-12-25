import RTS.LargeData.ReferencePath.LargeDataDefs

/-!
# The corrected position (paper: `thm:large-data`)

The position moves by a multiple of the velocity in every step. These moves are of the order `e`, and their means add up. With `A(y)` the mean damping matrix at the
point `y`, `Y(y) = (1 - c A(y))⁻¹` and `Ψ(y) = Y(y) A(y)`, the corrected position `(y - m) / e + (h (1 + c) / (2 e)) Ψ(y) v` moves by a term with mean zero and by a
term of the order `e ^ 2`.

* `Am`, `Yi`, `Psi`: the matrices `A(y)`, `Y(y)` and `Ψ(y)`;
* `K_le`, `K_sq`, `Am_le`, `Yi_le`, `Psi_le`: their norms;
* `Am_lip`, `Yi_lip`, `Psi_lip`: how they change with `y`;
* `P1`, `P0`: the corrected positions of the chain and of its reference chain;
* `P1_step`, `P0_step`: one step of the corrected positions, an identity.

`BigMom*` uses this module for the moments of the reference chain, and `BigPair*` for the distance of the two chains.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal

namespace RTS.BigCorr

open BigDefs RateEnergy
open RatePair (vk)
open ChainStep (mid)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {B : Type*} [Fintype B]

/-- The mean damping matrix `A(y)`. -/
noncomputable def Am (p : B → ℝ) (K : B → E → E →L[ℝ] E) (y : E) : E →L[ℝ] E := ∑ b, p b • K b y

/-- The matrix `Y(y) = (1 - c A(y))⁻¹`. -/
noncomputable def Yi (p : B → ℝ) (K : B → E → E →L[ℝ] E) (c : ℝ) (y : E) : E →L[ℝ] E := Ring.inverse (1 - c • Am p K y)

/-- The matrix `Ψ(y) = Y(y) A(y)`. -/
noncomputable def Psi (p : B → ℝ) (K : B → E → E →L[ℝ] E) (c : ℝ) (y : E) : E →L[ℝ] E := Yi p K c y ∘L Am p K y

/-- The factor `h (1 + c) / (2 e)` between the velocity after the kick and the move of the position in units of `e`. -/
noncomputable def gs (h c e : ℝ) : ℝ := h * (1 + c) / (2 * e)

/-- **The corrected position of the chain**, in units of `e`. -/
noncomputable def P1 (p : B → ℝ) (K : B → E → E →L[ℝ] E) (m : E) (h c e : ℝ) (z : E × E) : E :=
  e⁻¹ • (mid h z - m) + gs h c e • Psi p K c (mid h z) z.2

/-- **The corrected position of the reference chain**, in units of `e`. -/
noncomputable def P0 (p : B → ℝ) (K : B → E → E →L[ℝ] E) (m q₀ : E) (h c e : ℝ) (z : E × E) : E :=
  e⁻¹ • (mid h z - m) + gs h c e • Psi p K c q₀ z.2

variable {p : B → ℝ} {H : E →L[ℝ] E} {s : E → E} {n : B → E → E} {K : B → E → E →L[ℝ] E} {m q₀ : E} {h c σ e C α : ℝ}

theorem Am_apply (y v : E) : Am p K y v = ∑ b, p b • K b y v := by
  simp only [Am, _root_.sum_apply, _root_.smul_apply]

theorem Psi_apply (y v : E) : Psi p K c y v = Yi p K c y (Am p K y v) := rfl

/-! ### The numbers -/

/-- The factor `gs` is at most `C e`, and `σ ^ 2 ≤ 2 C e ^ 2`. -/
theorem gs_le (D : Cmp p H s n K m q₀ h c σ e C α) : 0 < gs h c e ∧ gs h c e ≤ C * e := by
  have e0 := D.e0
  have h0 := D.h0
  have c0 := D.c0
  have c1 := D.c1
  have hh := D.hh
  refine ⟨by unfold gs; positivity, ?_⟩
  rw [gs, div_le_iff₀ (by positivity)]
  calc h * (1 + c) ≤ (C * e ^ 2) * 2 := mul_le_mul hh (by linarith) (by linarith) (h0.le.trans hh)
    _ = _ := by ring

theorem σ_le (D : Cmp p H s n K m q₀ h c σ e C α) : σ ≤ 1 ∧ σ ^ 2 ≤ 2 * C * e ^ 2 := by
  have c0 := D.c0
  have c1 := D.c1
  have hc := D.hc
  have hσ := D.hσ
  refine ⟨abs_le_of_sq_le_sq' (by nlinarith) zero_le_one |>.2, ?_⟩
  rw [hσ]; nlinarith

/-! ### The matrices -/

/-- A damping matrix does not increase the norm. -/
theorem K_le (D : Cmp p H s n K m q₀ h c σ e C α) (b : B) (y v : E) : ‖K b y v‖ ≤ ‖v‖ := by
  have f := (D.firm b y v).trans (real_inner_le_norm _ _)
  rcases (norm_nonneg (K b y v)).eq_or_lt with z | z
  · rw [← z]; exact norm_nonneg v
  · rw [pow_two] at f; exact le_of_mul_le_mul_left f z

/-- **The damping shrinks the mean square of a vector** by the factor `1 - α`. -/
theorem K_sq (D : Cmp p H s n K m q₀ h c σ e C α) (y v : E) : ∑ b, p b * ‖K b y v‖ ^ 2 ≤ (1 - α) * ‖v‖ ^ 2 := by
  have g := D.gap y v
  rw [inner_sub_left, real_inner_self_eq_norm_sq, sum_inner] at g
  have k : ∑ b, p b * ‖K b y v‖ ^ 2 ≤ ∑ b, ⟪p b • K b y v, v⟫ := sum_le_sum fun b _ => by
    rw [real_inner_smul_left]; exact mul_le_mul_of_nonneg_left (D.firm b y v) (D.p0 b)
  linarith

theorem Am_le (D : Cmp p H s n K m q₀ h c σ e C α) (y v : E) : ‖Am p K y v‖ ≤ ‖v‖ := by
  rw [Am_apply]
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ b, p b * ‖v‖ := sum_le_sum fun b _ => by
        rw [norm_smul, norm_eq_abs, abs_of_nonneg (D.p0 b)]; exact mul_le_mul_of_nonneg_left (K_le D b y v) (D.p0 b)
    _ = _ := by rw [← sum_mul, D.p1, one_mul]

/-- The mean of the norms is at most the root of the mean square. -/
theorem mean_norm (p0 : ∀ b, 0 ≤ p b) (p1 : ∑ b, p b = 1) {x : B → E} {r : ℝ} (r0 : 0 ≤ r) (hx : ∑ b, p b * ‖x b‖ ^ 2 ≤ r ^ 2) : ∑ b, p b * ‖x b‖ ≤ r := by
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = ∑ b, p b * ‖x b‖ := ⟨_, rfl⟩
  have k : 0 ≤ ∑ b, p b * (‖x b‖ - μ) ^ 2 := sum_nonneg fun b _ => mul_nonneg (p0 b) (sq_nonneg _)
  have e : ∑ b, p b * (‖x b‖ - μ) ^ 2 = ∑ b, p b * ‖x b‖ ^ 2 - μ ^ 2 := by
    have : ∀ b, p b * (‖x b‖ - μ) ^ 2 = p b * ‖x b‖ ^ 2 - 2 * μ * (p b * ‖x b‖) + μ ^ 2 * p b := fun b => by ring
    simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, p1, ← hμ]; ring
  rw [← hμ]
  exact (abs_le_of_sq_le_sq' (by linarith) r0).2

/-- The mean damping is Lipschitz in the point. -/
theorem Am_lip (D : Cmp p H s n K m q₀ h c σ e C α) (x y v : E) : ‖Am p K x v - Am p K y v‖ ≤ C * ‖v‖ * ‖x - y‖ := by
  have C0 : 0 ≤ C := by linarith [D.C1]
  have k : Am p K x v - Am p K y v = ∑ b, p b • (K b x v - K b y v) := by
    rw [Am_apply, Am_apply, ← sum_sub_distrib]; exact sum_congr rfl fun b _ => (smul_sub _ _ _).symm
  rw [k]
  refine (norm_sum_le _ _).trans ?_
  calc _ = ∑ b, p b * ‖K b x v - K b y v‖ := sum_congr rfl fun b _ => by rw [norm_smul, norm_eq_abs, abs_of_nonneg (D.p0 b)]
    _ ≤ _ := mean_norm D.p0 D.p1 (by positivity) (D.lipK x y v)

/-- The quadratic form of `1 - c A(y)` is at least `α`. -/
theorem low (D : Cmp p H s n K m q₀ h c σ e C α) (y v : E) : α * ‖v‖ ^ 2 ≤ ⟪v - c • Am p K y v, v⟫ := by
  have g := D.gap y v
  rw [← Am_apply] at g
  have k : ⟪v - c • Am p K y v, v⟫ = (1 - c) * ‖v‖ ^ 2 + c * ⟪v - Am p K y v, v⟫ := by
    rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]; ring
  have k2 := mul_le_mul_of_nonneg_left g (show 0 ≤ c by linarith [D.c0])
  have k3 := mul_nonneg (mul_nonneg (sub_nonneg.2 D.c1) (sub_nonneg.2 D.α1)) (sq_nonneg ‖v‖)
  rw [k]; linarith

variable [FiniteDimensional ℝ E]

theorem unit (D : Cmp p H s n K m q₀ h c σ e C α) (y : E) : IsUnit (1 - c • Am p K y) := by
  refine ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map _ (c := ⟨α, D.α0.le⟩) (by exact_mod_cast D.α0) fun x => ?_
  have l := low D y x
  have k : (1 - c • Am p K y) x = x - c • Am p K y x := rfl
  rw [k, mul_comm]
  exact l.trans (le_abs_self _)

/-- `Y(y)` is the left inverse of `1 - c A(y)`. -/
theorem Yi_left (D : Cmp p H s n K m q₀ h c σ e C α) (y v : E) : Yi p K c y (v - c • Am p K y v) = v := by
  have k := Ring.inverse_mul_cancel _ (unit D y)
  exact congrArg (fun L : E →L[ℝ] E => L v) k

/-- `Y(y)` is the right inverse of `1 - c A(y)`. -/
theorem Yi_right (D : Cmp p H s n K m q₀ h c σ e C α) (y v : E) : Yi p K c y v - c • Am p K y (Yi p K c y v) = v := by
  have k := Ring.mul_inverse_cancel _ (unit D y)
  exact congrArg (fun L : E →L[ℝ] E => L v) k

theorem Yi_le (D : Cmp p H s n K m q₀ h c σ e C α) (y v : E) : ‖Yi p K c y v‖ ≤ ‖v‖ / α := by
  obtain ⟨x, hx⟩ : ∃ x, x = Yi p K c y v := ⟨_, rfl⟩
  have l := (low D y x).trans (real_inner_le_norm _ _)
  have r := Yi_right D y v
  rw [← hx] at r ⊢
  rw [r] at l
  rw [le_div_iff₀ D.α0]
  rcases (norm_nonneg x).eq_or_lt with z | z
  · rw [← z, zero_mul]; exact norm_nonneg v
  · exact le_of_mul_le_mul_right (by linarith : ‖x‖ * α * ‖x‖ ≤ ‖v‖ * ‖x‖) z

/-- `Y(y) = 1 + c Ψ(y)`. -/
theorem Yi_eq (D : Cmp p H s n K m q₀ h c σ e C α) (y v : E) : Yi p K c y v = v + c • Psi p K c y v := by
  have k := Yi_left D y v
  rw [map_sub, map_smul] at k
  exact sub_eq_iff_eq_add.mp k

theorem Psi_le (D : Cmp p H s n K m q₀ h c σ e C α) (y v : E) : ‖Psi p K c y v‖ ≤ ‖v‖ / α :=
  (Yi_le D y _).trans (div_le_div_of_nonneg_right (Am_le D y v) D.α0.le)

/-- The change of `Y` with the point. -/
theorem Yi_sub (D : Cmp p H s n K m q₀ h c σ e C α) (x y v : E) :
    Yi p K c x v - Yi p K c y v = c • Yi p K c x (Am p K x (Yi p K c y v) - Am p K y (Yi p K c y v)) := by
  obtain ⟨u, hu⟩ : ∃ u, u = Yi p K c y v := ⟨_, rfl⟩
  have r := Yi_right D y v
  have l := Yi_left D x u
  rw [← hu] at r ⊢
  rw [map_sub, map_smul] at l
  have k : Yi p K c x v = Yi p K c x u - c • Yi p K c x (Am p K y u) := by rw [← map_smul, ← map_sub, r]
  rw [k, map_sub]
  linear_combination (norm := module) l

/-- The change of `Ψ` with the point. -/
theorem Psi_sub (D : Cmp p H s n K m q₀ h c σ e C α) (x y v : E) :
    Psi p K c x v - Psi p K c y v = Yi p K c x (Am p K x (Yi p K c y v) - Am p K y (Yi p K c y v)) := by
  have c0 : c ≠ 0 := by have := D.c0; positivity
  have k := Yi_sub D x y v
  rw [Yi_eq D x v, Yi_eq D y v, add_sub_add_left_eq_sub, ← smul_sub] at k
  rw [Yi_eq D y v]
  exact smul_right_injective E c0 k

theorem Psi_lip (D : Cmp p H s n K m q₀ h c σ e C α) (x y v : E) : ‖Psi p K c x v - Psi p K c y v‖ ≤ C / α ^ 2 * ‖v‖ * ‖x - y‖ := by
  have a0 := D.α0
  have C0 : 0 ≤ C := by linarith [D.C1]
  rw [Psi_sub D]
  refine (Yi_le D x _).trans ?_
  calc _ ≤ C * (‖v‖ / α) * ‖x - y‖ / α := by
        refine div_le_div_of_nonneg_right ((Am_lip D x y _).trans ?_) a0.le
        have := Yi_le D y v; gcongr
    _ = _ := by field_simp

theorem Yi_lip (D : Cmp p H s n K m q₀ h c σ e C α) (x y v : E) : ‖Yi p K c x v - Yi p K c y v‖ ≤ C / α ^ 2 * ‖v‖ * ‖x - y‖ := by
  rw [Yi_eq D x v, Yi_eq D y v, add_sub_add_left_eq_sub, ← smul_sub, norm_smul, norm_eq_abs, abs_of_nonneg (by linarith [D.c0])]
  exact (mul_le_of_le_one_left (norm_nonneg _) D.c1).trans (Psi_lip D x y v)

theorem Psi_cont (D : Cmp p H s n K m q₀ h c σ e C α) : Continuous (Psi p K c) := by
  have a0 := D.α0
  have C0 : 0 ≤ C := by linarith [D.C1]
  have l : LipschitzWith ⟨C / α ^ 2, div_nonneg C0 (sq_nonneg α)⟩ (Psi p K c) := LipschitzWith.of_dist_le_mul fun x y => by
    rw [dist_eq_norm, dist_eq_norm]
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (div_nonneg C0 (sq_nonneg α)) (norm_nonneg _)) fun v => ?_
    refine (Psi_lip D x y v).trans (le_of_eq ?_)
    change _ = C / α ^ 2 * ‖x - y‖ * ‖v‖
    ring
  exact l.continuous

/-! ### The corrected positions -/

omit [FiniteDimensional ℝ E] in
theorem mid_cont : Continuous (mid h : E × E → E) := by unfold mid; fun_prop

theorem P1_cont (D : Cmp p H s n K m q₀ h c σ e C α) : Continuous (P1 p K m h c e) := by
  unfold P1
  exact ((mid_cont.sub continuous_const).const_smul _).add ((((Psi_cont D).comp mid_cont).clm_apply continuous_snd).const_smul _)

omit [FiniteDimensional ℝ E] in
theorem P0_cont : Continuous (P0 p K m q₀ h c e) := by
  unfold P0
  exact ((mid_cont.sub continuous_const).const_smul _).add (((Psi p K c q₀).continuous.comp continuous_snd).const_smul _)

/-- The correction is at most `(C / α) e |v|`. -/
theorem corr_le (D : Cmp p H s n K m q₀ h c σ e C α) (y v : E) : ‖gs h c e • Psi p K c y v‖ ≤ C / α * e * ‖v‖ := by
  have a0 := D.α0
  obtain ⟨g0, g1⟩ := gs_le D
  rw [norm_smul, norm_eq_abs, abs_of_pos g0]
  calc _ ≤ (C * e) * (‖v‖ / α) := mul_le_mul g1 (Psi_le D y v) (norm_nonneg _) (g0.le.trans g1)
    _ = _ := by ring

/-- **One step of the corrected position.** The first bracket has the mean `h s(y)`. -/
theorem P1_step (D : Cmp p H s n K m q₀ h c σ e C α) (z : E × E) (b : B) (ζ : E) :
    P1 p K m h c e (F1 s n K h c σ z (b, ζ)) = P1 p K m h c e z +
      gs h c e • Yi p K c (mid h z) ((K b (mid h z) z.2 - Am p K (mid h z) z.2) + h • (s (mid h z) + n b (mid h z))) +
      gs h c e • (c • (Psi p K c (mid h (F1 s n K h c σ z (b, ζ))) (vk s n K h b (mid h z) z.2) - Psi p K c (mid h z) (vk s n K h b (mid h z) z.2)) +
        σ • Psi p K c (mid h (F1 s n K h c σ z (b, ζ))) ζ) + (h * σ / (2 * e)) • ζ := by
  have e0 := D.e0
  have m1 : mid h (F1 s n K h c σ z (b, ζ)) = mid h z + ((h * (1 + c) / 2) • vk s n K h b (mid h z) z.2 + (h / 2 * σ) • ζ) := Fs_mid s n K h c σ z b ζ
  have v1 : (F1 s n K h c σ z (b, ζ)).2 = c • vk s n K h b (mid h z) z.2 + σ • ζ := rfl
  obtain ⟨y, hy⟩ : ∃ y, y = mid h z := ⟨_, rfl⟩
  obtain ⟨y', hy'⟩ : ∃ y', y' = mid h (F1 s n K h c σ z (b, ζ)) := ⟨_, rfl⟩
  have k : (K b y z.2 - Am p K y z.2) + h • (s y + n b y) = vk s n K h b y z.2 - Am p K y z.2 := by unfold vk; abel
  rw [P1, P1, v1, ← hy', ← hy, k]
  rw [← hy', ← hy] at m1
  obtain ⟨v, hv⟩ : ∃ v, v = vk s n K h b y z.2 := ⟨_, rfl⟩
  rw [← hv] at m1 ⊢
  have i : Yi p K c y (v - Am p K y z.2) = v + c • Psi p K c y v - Psi p K c y z.2 := by rw [map_sub, Yi_eq D y v]; rfl
  have g : e⁻¹ * (h * (1 + c) / 2) = gs h c e := by unfold gs; field_simp
  have g' : e⁻¹ * (h / 2 * σ) = h * σ / (2 * e) := by field_simp
  rw [i, m1, map_add, map_smul, map_smul, ← g', ← g]
  module

/-- **One step of the corrected position of the reference chain.** -/
theorem P0_step (D : Cmp p H s n K m q₀ h c σ e C α) (z : E × E) (b : B) (ζ : E) :
    P0 p K m q₀ h c e (F0 H n K m q₀ h c σ z (b, ζ)) = P0 p K m q₀ h c e z +
      gs h c e • Yi p K c q₀ ((K b q₀ z.2 - Am p K q₀ z.2) + h • (-H (mid h z - m) + n b q₀)) +
      gs h c e • (σ • Psi p K c q₀ ζ) + (h * σ / (2 * e)) • ζ := by
  have e0 := D.e0
  obtain ⟨y, hy⟩ : ∃ y, y = mid h z := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = K b q₀ z.2 + h • (-H (y - m) + n b q₀) := ⟨_, rfl⟩
  have m1 : mid h (F0 H n K m q₀ h c σ z (b, ζ)) = y + ((h * (1 + c) / 2) • v + (h / 2 * σ) • ζ) := by
    rw [hv, hy]; exact Fs_mid (fun y => -H (y - m)) (fun b _ => n b q₀) (fun b _ => K b q₀) h c σ z b ζ
  have v1 : (F0 H n K m q₀ h c σ z (b, ζ)).2 = c • v + σ • ζ := by rw [hv, hy]; rfl
  have k : (K b q₀ z.2 - Am p K q₀ z.2) + h • (-H (y - m) + n b q₀) = v - Am p K q₀ z.2 := by rw [hv]; abel
  rw [P0, P0, m1, v1, ← hy, k]
  have i : Yi p K c q₀ (v - Am p K q₀ z.2) = v + c • Psi p K c q₀ v - Psi p K c q₀ z.2 := by rw [map_sub, Yi_eq D q₀ v]; rfl
  have g : e⁻¹ * (h * (1 + c) / 2) = gs h c e := by unfold gs; field_simp
  have g' : e⁻¹ * (h / 2 * σ) = h * σ / (2 * e) := by field_simp
  rw [i, map_add, map_smul, map_smul, ← g', ← g]
  module

/-! ### Measurability -/

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace B] [MeasurableSingletonClass B]

theorem F1_meas (D : Cmp p H s n K m q₀ h c σ e C α) : Measurable fun q : (E × E) × (B × E) => F1 s n K h c σ q.1 q.2 :=
  RateKernel.Fs_meas D.cs D.cn D.cK

theorem F0_meas : Measurable fun q : (E × E) × (B × E) => F0 H n K m q₀ h c σ q.1 q.2 :=
  RateKernel.Fs_meas (H.continuous.comp (continuous_id.sub continuous_const)).neg (fun _ => continuous_const) fun _ => continuous_const

end RTS.BigCorr
