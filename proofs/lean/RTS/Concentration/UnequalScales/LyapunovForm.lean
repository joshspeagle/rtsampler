import RTS.Concentration.UnequalScales.SmallStepFixedPoint
import RTS.Concentration.UnequalScales.SecondMoments

/-!
# The group averages settle at a fixed point

This file belongs to `prop:f-unequal-steps`, the bias of the steps for unequal curvatures, in the second online appendix of the constant-speed
paper. The quadratic form `lyap` of the group averages is positive (`lyap_pos`), and it decreases along the linearized differential equation, because both
frictions damp the velocities and the inner product of position and velocity passes the damping on to the positions (`lyap_diss`).

`orbit`: for small `h` the group averages that start in equilibrium converge to a fixed point of the map `next`, at the rate `exp (-q h n)`.
-/

open Filter Topology Set
open RTS.DstarSmooth (Zt)

namespace RTS.UnequalScales

variable {ι : Type*} [Fintype ι] (m : Groups ι)

theorem p_le_one (g : ι) : m.p g ≤ 1 := by
  rw [← m.p_sum]; exact Finset.single_le_sum (f := m.p) (fun k _ => (m.p_pos k).le) (Finset.mem_univ g)

/-- A lower bound of the curvatures that is at most one. -/
noncomputable def low : ℝ := (1 + ∑ g, (m.l g)⁻¹)⁻¹

theorem inv_sum_nonneg : 0 ≤ ∑ g, (m.l g)⁻¹ := Finset.sum_nonneg fun g _ => (inv_pos.mpr (m.l_pos g)).le

theorem low_pos : 0 < low m := by have := inv_sum_nonneg m; unfold low; positivity

theorem low_le_one : low m ≤ 1 := inv_le_one_of_one_le₀ (by linarith [inv_sum_nonneg m])

theorem low_le (g : ι) : low m ≤ m.l g := by
  have h : (m.l g)⁻¹ ≤ ∑ k, (m.l k)⁻¹ :=
    Finset.single_le_sum (f := fun k => (m.l k)⁻¹) (fun k _ => (inv_pos.mpr (m.l_pos k)).le) (Finset.mem_univ g)
  rw [low]; exact inv_le_of_inv_le₀ (m.l_pos g) (by linarith)

/-- The weight of the mixed term in the quadratic form. -/
noncomputable def small : ℝ := min ((m.γn + m.γr) / 4) (low m / (2 * (m.γn + m.γr)))

theorem small_pos : 0 < small m := by have := m.γ_pos; have := low_pos m; unfold small; positivity

theorem small_le : small m ≤ (m.γn + m.γr) / 4 := min_le_left _ _

theorem small_mul : small m * (m.γn + m.γr) ≤ low m / 2 := by
  have g0 := m.γ_pos
  have h : small m ≤ low m / (2 * (m.γn + m.γr)) := min_le_right _ _
  rw [le_div_iff₀ (by positivity)] at h; linarith

theorem small_sq : small m ^ 2 ≤ low m / 8 := by
  nlinarith [mul_le_mul_of_nonneg_left (small_le m) (small_pos m).le, small_mul m]

/-- The averages of one group as linear maps. -/
noncomputable def pa (g : ι) : Moments ι →L[ℝ] ℝ := (ContinuousLinearMap.proj g).comp (ContinuousLinearMap.fst ℝ (ι → ℝ) ((ι → ℝ) × (ι → ℝ)))
noncomputable def pb (g : ι) : Moments ι →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj g).comp ((ContinuousLinearMap.fst ℝ (ι → ℝ) (ι → ℝ)).comp (ContinuousLinearMap.snd ℝ (ι → ℝ) ((ι → ℝ) × (ι → ℝ))))
noncomputable def pc (g : ι) : Moments ι →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj g).comp ((ContinuousLinearMap.snd ℝ (ι → ℝ) (ι → ℝ)).comp (ContinuousLinearMap.snd ℝ (ι → ℝ) ((ι → ℝ) × (ι → ℝ))))

/-- The quadratic form `∑ (l² a² + 2 l b² + c² + 2 ε l a b) / (2 p)`, as a symmetric bilinear form. -/
noncomputable def lyap : Moments ι →L[ℝ] Moments ι →L[ℝ] ℝ :=
  ∑ g, (2 * m.p g)⁻¹ • ((m.l g ^ 2) • (pa g).smulRight (pa g) + (2 * m.l g) • (pb g).smulRight (pb g) + (pc g).smulRight (pc g) +
    (small m * m.l g) • ((pa g).smulRight (pb g) + (pb g).smulRight (pa g)))

theorem lyap_apply (w w' : Moments ι) : lyap m w w' = ∑ g, (2 * m.p g)⁻¹ * (m.l g ^ 2 * (w.1 g * w'.1 g) + 2 * m.l g * (w.2.1 g * w'.2.1 g) +
    w.2.2 g * w'.2.2 g + small m * m.l g * (w.1 g * w'.2.1 g + w.2.1 g * w'.1 g)) := by
  simp only [lyap, _root_.sum_apply, smul_apply, add_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  rfl

theorem lyap_symm (w w' : Moments ι) : lyap m w w' = lyap m w' w := by
  rw [lyap_apply, lyap_apply]; exact Finset.sum_congr rfl fun g _ => by ring

/-- The maximum norm is at most the Euclidean norm. -/
theorem norm_sq_le (w : Moments ι) : ‖w‖ ^ 2 ≤ ∑ g, (w.1 g ^ 2 + w.2.1 g ^ 2 + w.2.2 g ^ 2) := by
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = ∑ g, (w.1 g ^ 2 + w.2.1 g ^ 2 + w.2.2 g ^ 2) := ⟨_, rfl⟩
  have Q0 : 0 ≤ Q := by rw [hQ]; positivity
  have one : ∀ g, w.1 g ^ 2 + w.2.1 g ^ 2 + w.2.2 g ^ 2 ≤ Q := fun g => by
    rw [hQ]
    exact Finset.single_le_sum (f := fun g => w.1 g ^ 2 + w.2.1 g ^ 2 + w.2.2 g ^ 2) (fun _ _ => by positivity) (Finset.mem_univ g)
  have k : ‖w‖ ≤ √Q := by
    rw [Prod.norm_def, Prod.norm_def, max_le_iff, max_le_iff]
    refine ⟨(pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun g => ?_, (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun g => ?_,
      (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun g => ?_⟩ <;> rw [Real.norm_eq_abs] <;> refine Real.abs_le_sqrt ?_ <;>
      linarith [one g, sq_nonneg (w.1 g), sq_nonneg (w.2.1 g), sq_nonneg (w.2.2 g)]
  rw [← hQ]
  calc ‖w‖ ^ 2 ≤ √Q ^ 2 := by gcongr
    _ = Q := Real.sq_sqrt Q0

theorem pos_form {l k e a b c : ℝ} (k0 : 0 < k) (k1 : k ≤ 1) (kl : k ≤ l) (he : e ^ 2 ≤ k / 8) :
    k ^ 2 / 2 * (a ^ 2 + b ^ 2 + c ^ 2) ≤ l ^ 2 * (a * a) + 2 * l * (b * b) + c * c + e * l * (a * b + b * a) := by
  have h1 := sq_nonneg (l * a + 2 * e * b)
  have h2 := mul_le_mul_of_nonneg_right he (sq_nonneg b)
  have h3 : k ^ 2 * a ^ 2 ≤ l ^ 2 * a ^ 2 := by gcongr
  have h4 := mul_le_mul_of_nonneg_right kl (sq_nonneg b)
  have k2 : k ^ 2 ≤ k := by nlinarith
  have h5 := mul_le_mul_of_nonneg_right k2 (sq_nonneg b)
  have h6 := mul_le_mul_of_nonneg_right (k2.trans k1) (sq_nonneg c)
  have h7 := mul_nonneg k0.le (sq_nonneg b)
  nlinarith [sq_nonneg c]

/-- **The quadratic form is positive.** -/
theorem lyap_pos (w : Moments ι) : low m ^ 2 / 4 * ‖w‖ ^ 2 ≤ lyap m w w := by
  have k0 := low_pos m
  refine (mul_le_mul_of_nonneg_left (norm_sq_le w) (by positivity)).trans ?_
  rw [lyap_apply, Finset.mul_sum]
  refine Finset.sum_le_sum fun g _ => ?_
  have h := pos_form (a := w.1 g) (b := w.2.1 g) (c := w.2.2 g) k0 (low_le_one m) (low_le m g) (small_sq m)
  have p0 := m.p_pos g
  have p1 : 1 / 2 ≤ (2 * m.p g)⁻¹ := by
    rw [one_div]; exact inv_anti₀ (by positivity) (by linarith [p_le_one m g])
  have h0 : 0 ≤ low m ^ 2 / 2 * (w.1 g ^ 2 + w.2.1 g ^ 2 + w.2.2 g ^ 2) := by positivity
  calc low m ^ 2 / 4 * (w.1 g ^ 2 + w.2.1 g ^ 2 + w.2.2 g ^ 2) = 1 / 2 * (low m ^ 2 / 2 * (w.1 g ^ 2 + w.2.1 g ^ 2 + w.2.2 g ^ 2)) := by ring
    _ ≤ (2 * m.p g)⁻¹ * (low m ^ 2 / 2 * (w.1 g ^ 2 + w.2.1 g ^ 2 + w.2.2 g ^ 2)) := mul_le_mul_of_nonneg_right p1 h0
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

/-- The rate at which the quadratic form decreases. -/
noncomputable def rate : ℝ := min (small m * low m ^ 2 / 2) (min ((m.γn + m.γr) * low m) (m.γn + m.γr)) / 2

theorem rate_pos : 0 < rate m := by have := small_pos m; have := low_pos m; have := m.γ_pos; unfold rate; positivity

theorem diss_form {l k e y r a b c : ℝ} (y0 : 0 < y) (e0 : 0 < e) (k0 : 0 < k) (kl : k ≤ l) (h1 : e ≤ y / 4) (h2 : e * y ≤ k / 2)
    (r1 : r ≤ e * k ^ 2 / 2) (r2 : r ≤ y * k) (r3 : r ≤ y) :
    r * (a ^ 2 + b ^ 2 + c ^ 2) ≤
      2 * y * l * b ^ 2 + 2 * y * c ^ 2 + e * l ^ 2 * a ^ 2 - e * l * (a * c) + e * l * y * (a * b) - 2 * e * l * b ^ 2 := by
  have l0 : 0 < l := by linarith
  have s1 := mul_nonneg e0.le (sq_nonneg (l * a / 2 - c))
  have s2 := mul_nonneg e0.le (sq_nonneg (l * a / 2 + y * b))
  have s3 := mul_le_mul_of_nonneg_right h1 (sq_nonneg c)
  have s4 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ y * b ^ 2)
  have s5 := mul_le_mul_of_nonneg_right kl (by positivity : 0 ≤ y * b ^ 2)
  have s6 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ l * b ^ 2)
  have t1 := mul_le_mul_of_nonneg_right r1 (sq_nonneg a)
  have t2 := mul_le_mul_of_nonneg_right r2 (sq_nonneg b)
  have t3 := mul_le_mul_of_nonneg_right r3 (sq_nonneg c)
  have t4 : e * (k ^ 2 * a ^ 2) ≤ e * (l ^ 2 * a ^ 2) := by gcongr
  have t5 : 0 ≤ y * c ^ 2 := by positivity
  linarith

/-- **The quadratic form decreases along the linearized equation.** The mean-field term, which couples the groups, drops out because the speed is constant. -/
theorem lyap_diss (w : Moments ι) (hw : ∑ g, w.2.2 g = 0) : lyap m w (lin m w) ≤ -(rate m * ‖w‖ ^ 2) := by
  have y0 := m.γ_pos
  obtain ⟨T, hT⟩ : ∃ T, T = ∑ k, m.l k * w.2.1 k := ⟨_, rfl⟩
  have e : lyap m w (lin m w) = T * ∑ g, w.2.2 g - ∑ g, (2 * m.p g)⁻¹ * (2 * (m.γn + m.γr) * m.l g * w.2.1 g ^ 2 + 2 * (m.γn + m.γr) * w.2.2 g ^ 2 +
      small m * m.l g ^ 2 * w.1 g ^ 2 - small m * m.l g * (w.1 g * w.2.2 g) + small m * m.l g * (m.γn + m.γr) * (w.1 g * w.2.1 g) -
      2 * small m * m.l g * w.2.1 g ^ 2) := by
    rw [lyap_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    have p0 := (m.p_pos g).ne'
    simp only [lin]
    rw [← hT]; field_simp; ring
  rw [e, hw, mul_zero, zero_sub, neg_le_neg_iff]
  refine (mul_le_mul_of_nonneg_left (norm_sq_le w) (rate_pos m).le).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun g _ => ?_
  have h := diss_form (a := w.1 g) (b := w.2.1 g) (c := w.2.2 g) y0 (small_pos m) (low_pos m) (low_le m g) (small_le m) (small_mul m)
    (r := 2 * rate m) (by rw [rate, mul_div_cancel₀ _ two_ne_zero]; exact min_le_left _ _)
    (by rw [rate, mul_div_cancel₀ _ two_ne_zero]; exact (min_le_right _ _).trans (min_le_left _ _))
    (by rw [rate, mul_div_cancel₀ _ two_ne_zero]; exact (min_le_right _ _).trans (min_le_right _ _))
  have p0 := m.p_pos g
  have r0 := rate_pos m
  have p1 : 1 / 2 ≤ (2 * m.p g)⁻¹ := by
    rw [one_div]; exact inv_anti₀ (by positivity) (by linarith [p_le_one m g])
  have h0 : 0 ≤ 2 * rate m * (w.1 g ^ 2 + w.2.1 g ^ 2 + w.2.2 g ^ 2) := by positivity
  calc rate m * (w.1 g ^ 2 + w.2.1 g ^ 2 + w.2.2 g ^ 2) = 1 / 2 * (2 * rate m * (w.1 g ^ 2 + w.2.1 g ^ 2 + w.2.2 g ^ 2)) := by ring
    _ ≤ (2 * m.p g)⁻¹ * (2 * rate m * (w.1 g ^ 2 + w.2.1 g ^ 2 + w.2.2 g ^ 2)) := mul_le_mul_of_nonneg_right p1 h0
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

/-! ### Convergence of the group averages -/

/-- The points at which the map is smooth: the score and the normalizer of the turn are positive. -/
def good : Set (ℝ × Moments ι) := {q | 0 < force m q ∧ 0 < Zt (tilt m q) (kick m q)}

theorem isOpen_good : IsOpen (good m) := by
  have a : IsOpen {q : ℝ × Moments ι | 0 < force m q} := isOpen_lt continuous_const (smooth_force m).continuous
  have b : IsOpen {q : ℝ × Moments ι | 0 < Zt (tilt m q) (kick m q)} := isOpen_lt continuous_const (smooth_Zt m).continuous
  exact a.inter b

theorem group_exists (m : Groups ι) : Nonempty ι := by
  by_contra h
  rw [not_nonempty_iff] at h
  have := m.p_sum
  simp at this

theorem start_good : ((0 : ℝ), start m) ∈ good m := by
  refine ⟨?_, by rw [Zt_start]; exact one_pos⟩
  have := group_exists m
  refine Finset.sum_pos (fun g _ => ?_) Finset.univ_nonempty
  have l0 := m.l_pos g
  have p0 := m.p_pos g
  have e : midA (0, start m) g = m.p g / m.l g := by simp [midA, start]
  rw [e]; positivity

theorem kick_pos {h : ℝ} (h0 : 0 < h) {z : Moments ι} (hz : (h, z) ∈ good m) : 0 < kick m (h, z) := by
  have := hz.1; have := m.γn_nonneg
  change 0 < h * (h * force m (h, z) + 2 * m.γn); positivity

/-- **The group averages settle.** For small `h` the iterates of `next` from the equilibrium converge to a fixed point that is at a distance of the order
`h` from the equilibrium. The rate per step is proportional to `h`. -/
theorem orbit : ∃ h₀ C q : ℝ, 0 < h₀ ∧ 0 ≤ C ∧ 0 < q ∧ ∀ h, 0 < h → h ≤ h₀ →
    (∀ n : ℕ, (h, (next m h)^[n] (start m)) ∈ good m ∧ ∑ g, ((next m h)^[n] (start m)).2.2 g = 1) ∧
      ∃ zs : Moments ι, ∑ g, zs.2.2 g = 1 ∧ (h, zs) ∈ good m ∧ next m h zs = zs ∧ ‖zs - start m‖ ≤ C * h ∧
        ∀ n : ℕ, ‖(next m h)^[n] (start m) - zs‖ ≤ C * h * Real.exp (-(q * h * n)) := by
  obtain ⟨G', hG, hG'⟩ := strict_drift m
  have k0 := low_pos m
  refine small_steps (A := {z : Moments ι | ∑ g, z.2.2 g = 1}) (U := good m) (B := lyap m) (m := low m ^ 2 / 4) (c := rate m) hG (drift_start m)
    (isClosed_eq (by fun_prop) continuous_const) m.p_sum ((isOpen_good m).mem_nhds (start_good m)) (fun h z h0 hz hc => ?_) (lyap_symm m)
    (by positivity) (lyap_pos m) (rate_pos m) fun z hz z' hz' => ?_
  · exact ⟨next_eq h0.le hz.2.ne', sum_next h0.le hc (kick_pos m h0 hz) hz.2.ne'⟩
  · rw [hG']
    refine lyap_diss m _ ?_
    change ∑ g, (z.2.2 g - z'.2.2 g) = 0
    rw [Finset.sum_sub_distrib, hz, hz', sub_self]

end RTS.UnequalScales
