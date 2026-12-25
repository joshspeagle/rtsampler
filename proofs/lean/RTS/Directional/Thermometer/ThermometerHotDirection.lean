import RTS.Directional.Thermometer.ThermometerHighDim

/-!
# The thermometer with one hot direction (paper: text after `prop:thermometer`, end of `app:aniso`)

One coordinate has the noise `1 + α`, the other `D - 1` coordinates have `1 - α/(D-1)`, and the temperatures are `T i = C i i`.
`reading`: the mean reading is `1 + α (D w - 1)/(D - 1)`, where `w` is the weight of the hot coordinate.
`weight`: `D w` differs from `a/b` by at most `3 (a/b) |a - b| / (min a b (D + 2))`, with `a = 1 + α` and `b = 1 - α/(D-1)`.
`limit`: `(D - 1)(E T - 1)` tends to `α²`.
`display`: the average of the squares `C i i ²` is `1 + α²/(D - 1)` exactly.
-/

namespace RTS.TextDirSpike

open MeasureTheory ProbabilityTheory Finset Real Filter Topology
open ThermometerLimit Sampler ProductStart
open scoped RealInnerProductSpace

variable {ι : Type*} [Fintype ι]

/-- The share of coordinate `i` in the squared length of `ζ`. -/
noncomputable def share (i : ι) (ζ : ι → ℝ) : ℝ := ζ i ^ 2 / ∑ k, ζ k ^ 2

theorem share_mem (i : ι) (ζ : ι → ℝ) : 0 ≤ share i ζ ∧ share i ζ ≤ 1 :=
  ⟨div_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _),
    div_le_one_of_le₀ (single_le_sum (f := fun k => ζ k ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)) (sum_nonneg fun _ _ =>
      sq_nonneg _)⟩

theorem measurable_share (i : ι) : Measurable (share (ι := ι) i) := by unfold share; fun_prop

theorem integrable_share (i : ι) (n : ℕ) : Integrable (fun ζ => share i ζ ^ n) (G ι) :=
  (integrable_const (1 : ℝ)).mono' ((measurable_share i).pow_const n).aestronglyMeasurable (.of_forall fun ζ => by
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (share_mem i ζ).1 n)]; exact pow_le_one₀ (share_mem i ζ).1 (share_mem i ζ).2)

variable [DecidableEq ι]

/-- The share is the squared coordinate of a uniform direction. -/
theorem share_dir {i j : ι} (hij : j ≠ i) (ζ : ι → ℝ) (e : Dir (EuclideanSpace ℝ ι)) (he : (e : EuclideanSpace ℝ ι) =
    EuclideanSpace.single j 1) :
    share i ζ = ⟪(dir e (WithLp.toLp 2 ζ) : EuclideanSpace ℝ ι), EuclideanSpace.single i (1 : ℝ)⟫ ^ 2 := by
  by_cases h : (WithLp.toLp 2 ζ : EuclideanSpace ℝ ι) = 0
  · have z : ζ i = 0 := by simpa using congrArg (fun x : EuclideanSpace ℝ ι => x i) h
    have d : (dir e (WithLp.toLp 2 ζ) : EuclideanSpace ℝ ι) = EuclideanSpace.single j 1 := by simp [dir, h, he]
    rw [d, EuclideanSpace.inner_single_right, share, z]
    simp [hij.symm]
  · rw [dir_of e h, real_inner_smul_left, EuclideanSpace.inner_single_right, mul_pow, inv_pow, EuclideanSpace.real_norm_sq_eq,
      share]
    simp [div_eq_inv_mul]

/-- The first two moments of the share. -/
theorem share_moments [Nontrivial ι] (i : ι) : ∫ ζ, share i ζ ∂G ι = 1 / Fintype.card ι ∧
    ∫ ζ, share i ζ ^ 2 ∂G ι = 3 / (Fintype.card ι * (Fintype.card ι + 2)) := by
  obtain ⟨j, hij⟩ := exists_ne i
  let s : EuclideanSpace ℝ ι := EuclideanSpace.single i 1
  have hs : ‖s‖ = 1 := by simp [s]
  let e : Dir (EuclideanSpace ℝ ι) := ⟨EuclideanSpace.single j 1, by simp⟩
  have key : ∀ f : ℝ → ℝ, Measurable f → ∫ ζ, f (share i ζ) ∂G ι = ∫ u : Dir (EuclideanSpace ℝ ι), f (⟪(u : EuclideanSpace ℝ ι),
    s⟫ ^ 2) ∂unif _ :=
    fun f mf => by
      have m1 : Measurable fun u : Dir (EuclideanSpace ℝ ι) => f (⟪(u : EuclideanSpace ℝ ι), s⟫ ^ 2) := mf.comp (by fun_prop)
      have h := integral_map (μ := G ι) (φ := WithLp.toLp 2)
        (f := fun x : EuclideanSpace ℝ ι => f (⟪((dir e x : Dir (EuclideanSpace ℝ ι)) : EuclideanSpace ℝ ι), s⟫ ^ 2))
        (WithLp.measurable_toLp 2 _).aemeasurable (m1.comp (dir_meas e)).aestronglyMeasurable
      rw [← dir_law e, integral_map (dir_meas e).aemeasurable m1.aestronglyMeasurable, ← map_pi_eq_stdGaussian, h]
      exact integral_congr_ae (.of_forall fun ζ => by simp only [share_dir hij ζ e rfl, s])
  have a := key id measurable_id
  have b := key (fun x => x ^ 2) (by fun_prop)
  simp only [id_eq] at a
  refine ⟨?_, ?_⟩
  · rw [a, SphereMoments.second, hs, finrank_euclideanSpace]; simp
  · rw [b, show (fun u : Dir (EuclideanSpace ℝ ι) => (⟪(u : EuclideanSpace ℝ ι), s⟫ ^ 2) ^ 2) =
      fun u : Dir (EuclideanSpace ℝ ι) => ⟪(u : EuclideanSpace ℝ ι), s⟫ ^ 4 from funext fun u => (pow_mul _ 2 2).symm,
      SphereMoments.fourth, hs, finrank_euclideanSpace]
    simp

/-- One coordinate with noise `a`, all others with noise `b`. -/
def spike (i : ι) (a b : ℝ) (k : ι) : ℝ := if k = i then a else b

theorem spike_sum (i : ι) (a b : ℝ) (f : ι → ℝ) : ∑ k, spike i a b k * f k = b * ∑ k, f k + (a - b) * f i := by
  have : ∀ k, spike i a b k * f k = b * f k + if k = i then (a - b) * f k else 0 := fun k => by
    unfold spike; split_ifs <;> ring
  simp only [this, sum_add_distrib, ← mul_sum, sum_ite_eq', mem_univ, if_true]

/-- The squared component of the noise direction along the hot coordinate, as a function of the share. -/
theorem hot {i : ι} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (ζ : ι → ℝ) :
    dirn (spike i a b) ζ i ^ 2 = a * share i ζ / (b + (a - b) * share i ζ) := by
  have hc : ∀ k, 0 ≤ spike i a b k := fun k => by unfold spike; split_ifs <;> positivity
  rw [dirn_sq hc, spike_sum]
  have h1 : spike i a b i = a := by simp [spike]
  rw [h1, share]
  by_cases h : ∑ k, ζ k ^ 2 = 0
  · have z : ζ i ^ 2 = 0 := (sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg (ζ k)).mp h i (mem_univ i)
    rw [h, z]; simp
  · field_simp

/-- The weight of the hot coordinate is `a/(b D)` up to a relative error of order `1/D`. -/
theorem weight [Nontrivial ι] (i : ι) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |Fintype.card ι * ∫ ζ, dirn (spike i a b) ζ i ^ 2 ∂G ι - a / b| ≤ 3 * (a / b) * (|a - b| / min a b) / (Fintype.card ι + 2)
      := by
  obtain ⟨m1, m2⟩ := share_moments i
  have D0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have mn : 0 < min a b := lt_min ha hb
  simp only [hot ha hb]
  -- The remainder after the linear term.
  have low : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → min a b ≤ b + (a - b) * t := fun t t0 t1 => by
    have e : b + (a - b) * t = (1 - t) * b + t * a := by ring
    rw [e]
    nlinarith [min_le_left a b, min_le_right a b]
  have pt : ∀ ζ : ι → ℝ, |a * share i ζ / (b + (a - b) * share i ζ) - a / b * share i ζ| ≤ a / b * (|a - b| / min a b) *
    share i ζ ^ 2 :=
    fun ζ => by
      obtain ⟨t0, t1⟩ := share_mem i ζ
      have l := low _ t0 t1
      have p : 0 < b + (a - b) * share i ζ := mn.trans_le l
      have e : a * share i ζ / (b + (a - b) * share i ζ) - a / b * share i ζ =
          -(a / b * ((a - b) / (b + (a - b) * share i ζ)) * share i ζ ^ 2) := by
        obtain ⟨w, hw⟩ : ∃ w, w = b + (a - b) * share i ζ := ⟨_, rfl⟩
        rw [← hw] at p ⊢
        have hw' : (a - b) * share i ζ = w - b := by rw [hw]; ring
        field_simp
        linear_combination (share i ζ) * hw'
      rw [e, abs_neg, abs_mul, abs_mul, abs_of_pos (div_pos ha hb), abs_div, abs_of_pos p, abs_of_nonneg (sq_nonneg (share i ζ))]
      gcongr
  have i1 : Integrable (fun ζ => a / b * share i ζ) (G ι) := by simpa using (integrable_share i 1).const_mul (a / b)
  have i2 : Integrable (fun ζ => a / b * (|a - b| / min a b) * share i ζ ^ 2) (G ι) := (integrable_share i 2).const_mul _
  have ms := measurable_share (ι := ι) i
  have i3 : Integrable (fun ζ => a * share i ζ / (b + (a - b) * share i ζ) - a / b * share i ζ) (G ι) :=
    i2.mono' (by fun_prop) (.of_forall fun ζ => by rw [Real.norm_eq_abs]; exact pt ζ)
  have i4 : Integrable (fun ζ => a * share i ζ / (b + (a - b) * share i ζ)) (G ι) :=
    (i3.add i1).congr (.of_forall fun ζ => by simp)
  have e : ∫ ζ, a * share i ζ / (b + (a - b) * share i ζ) ∂G ι - a / b * (1 / Fintype.card ι) =
      ∫ ζ, (a * share i ζ / (b + (a - b) * share i ζ) - a / b * share i ζ) ∂G ι := by
    rw [integral_sub i4 i1, integral_const_mul, m1]
  have bd : |∫ ζ, a * share i ζ / (b + (a - b) * share i ζ) ∂G ι - a / b * (1 / Fintype.card ι)| ≤
      a / b * (|a - b| / min a b) * (3 / (Fintype.card ι * (Fintype.card ι + 2))) := by
    rw [e, ← m2, ← integral_const_mul]
    refine (abs_integral_le_integral_abs).trans (integral_mono i3.abs i2 fun ζ => pt ζ)
  obtain ⟨I, hI⟩ : ∃ I, I = ∫ ζ, a * share i ζ / (b + (a - b) * share i ζ) ∂G ι := ⟨_, rfl⟩
  rw [← hI] at bd ⊢
  calc |Fintype.card ι * I - a / b| = Fintype.card ι * |I - a / b * (1 / Fintype.card ι)| := by
        rw [← abs_of_pos D0, ← abs_mul, abs_of_pos D0]; congr 1; field_simp
    _ ≤ Fintype.card ι * (a / b * (|a - b| / min a b) * (3 / (Fintype.card ι * (Fintype.card ι + 2)))) := by gcongr
    _ = _ := by field_simp

/-- The squared components of the noise direction have mean sum one. -/
theorem total [Nontrivial ι] (i : ι) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : ∫ ζ, ∑ k, dirn (spike i a b) ζ k ^ 2 ∂G ι = 1 := by
  have hc : ∀ k, 0 ≤ spike i a b k := fun k => by unfold spike; split_ifs <;> positivity
  have hp : ∀ k, 0 < spike i a b k := fun k => by unfold spike; split_ifs <;> assumption
  have n0 : ∀ᵐ ζ ∂G ι, ζ i ≠ 0 := by
    have q := (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i).quasiMeasurePreserving
    have h0 : ∀ᵐ x ∂gaussianReal 0 1, x ≠ 0 := by
      have := noAtoms_gaussianReal (μ := 0) (v := 1) one_ne_zero
      exact compl_mem_ae_iff.mpr (measure_singleton 0)
    exact q.ae h0
  have : ∀ᵐ ζ ∂G ι, ∑ k, dirn (spike i a b) ζ k ^ 2 = 1 := by
    filter_upwards [n0] with ζ hζ
    simp only [dirn_sq hc]
    rw [← sum_div]
    refine div_self (ne_of_gt ?_)
    exact lt_of_lt_of_le (mul_pos (hp i) (by positivity)) (single_le_sum (f := fun k => spike i a b k * ζ k ^ 2)
      (fun k _ => mul_nonneg (hc k) (sq_nonneg _)) (mem_univ i))
  rw [integral_congr_ae this]; simp

/-- **The mean reading with one hot coordinate** and the temperatures `T k = C k k`. -/
theorem reading [Nontrivial ι] (i : ι) {α : ℝ} (h1 : -1 < α) (h2 : α < Fintype.card ι - 1) :
    ∫ ζ, tt (spike i (1 + α) (1 - α / (Fintype.card ι - 1))) ζ ∂G ι =
      1 + α * (Fintype.card ι * ∫ ζ, dirn (spike i (1 + α) (1 - α / (Fintype.card ι - 1))) ζ i ^ 2 ∂G ι - 1)
        / (Fintype.card ι - 1) := by
  have D1 : (0 : ℝ) < Fintype.card ι - 1 := by
    have : (1 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.one_lt_card
    linarith
  have ha : 0 < 1 + α := by linarith
  have hb : 0 < 1 - α / (Fintype.card ι - 1) := by rw [sub_pos, div_lt_one D1]; exact h2
  obtain ⟨b, hbd⟩ : ∃ b, b = 1 - α / ((Fintype.card ι : ℝ) - 1) := ⟨_, rfl⟩
  rw [← hbd] at hb ⊢
  have hc : ∀ k, 0 ≤ spike i (1 + α) b k := fun k => by unfold spike; split_ifs <;> positivity
  have e : ∀ ζ : ι → ℝ, tt (spike i (1 + α) b) ζ = b * ∑ k, dirn (spike i (1 + α) b) ζ k ^ 2 + (1 + α - b) *
    dirn (spike i (1 + α) b) ζ i ^ 2 :=
    fun ζ => by rw [tt, spike_sum]
  have I : ∀ k, Integrable (fun ζ => dirn (spike i (1 + α) b) ζ k ^ 2) (G ι) := fun k => by
    simpa [sq] using integrable_pair hc k k
  simp only [e]
  rw [integral_add ((integrable_finsetSum _ fun k _ => I k).const_mul _) ((I i).const_mul _), integral_const_mul,
    integral_const_mul,
    total i ha hb, hbd]
  field_simp; ring

/-- The average of the squares, as in `eq:thermo-reading`. -/
theorem display [Nontrivial ι] (i : ι) (α : ℝ) :
    (∑ k, spike i (1 + α) (1 - α / (Fintype.card ι - 1)) k ^ 2) / Fintype.card ι = 1 + α ^ 2 / (Fintype.card ι - 1) := by
  have D1 : (0 : ℝ) < Fintype.card ι - 1 := by
    have : (1 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.one_lt_card
    linarith
  have D0 : (0 : ℝ) < Fintype.card ι := by linarith
  have h := spike_sum i (1 + α) (1 - α / ((Fintype.card ι : ℝ) - 1)) (spike i (1 + α) (1 - α / (Fintype.card ι - 1)))
  have h3 := spike_sum i (1 + α) (1 - α / ((Fintype.card ι : ℝ) - 1)) fun _ => (1 : ℝ)
  simp only [mul_one, sum_const, card_univ, nsmul_eq_mul] at h3
  simp only [← sq] at h
  rw [h, h3]
  have h4 : spike i (1 + α) (1 - α / ((Fintype.card ι : ℝ) - 1)) i = 1 + α := by simp [spike]
  rw [h4]
  field_simp; ring

/-- **The shift of the mean reading by one hot coordinate** is `α²/(D - 1)` to leading order. -/
theorem limit {α : ℝ} (h1 : -1 < α) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) * (∫ ζ, tt (spike (0 : Fin (n + 2)) (1 + α) (1 - α / ((n : ℝ) + 1))) ζ ∂G (Fin (n + 2))
      - 1))
      atTop (𝓝 (α ^ 2)) := by
  have ha : 0 < 1 + α := by linarith
  have n1 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hb : Tendsto (fun n : ℕ => 1 - α / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := α)).div_atTop n1 |>.const_sub 1
  have hq : Tendsto (fun n : ℕ => (1 + α) / (1 - α / ((n : ℝ) + 1))) atTop (𝓝 (1 + α)) := by
    have := (tendsto_const_nhds (x := 1 + α)).div hb one_ne_zero
    rw [div_one] at this
    exact this
  have big : ∀ᶠ n : ℕ in atTop, α < (n : ℝ) + 1 := n1.eventually_gt_atTop α
  have card : ∀ n : ℕ, ((Fintype.card (Fin (n + 2)) : ℕ) : ℝ) - 1 = (n : ℝ) + 1 := fun n => by simp; ring
  -- The weight of the hot coordinate times the dimension tends to `1 + α`.
  have hw : Tendsto (fun n : ℕ => (Fintype.card (Fin (n + 2)) : ℝ) *
      ∫ ζ, dirn (spike (0 : Fin (n + 2)) (1 + α) (1 - α / ((n : ℝ) + 1))) ζ 0 ^ 2 ∂G (Fin (n + 2))) atTop (𝓝 (1 + α)) := by
    have hm : Tendsto (fun n : ℕ => min (1 + α) (1 - α / ((n : ℝ) + 1))) atTop (𝓝 (min (1 + α) 1)) := tendsto_const_nhds.min hb
    have hD : Tendsto (fun n : ℕ => (Fintype.card (Fin (n + 2)) : ℝ) + 2) atTop atTop := by
      refine tendsto_atTop_mono (fun n => ?_) n1
      simp; linarith
    have hr : Tendsto (fun n : ℕ => 3 * ((1 + α) / (1 - α / ((n : ℝ) + 1))) * (|1 + α - (1 - α / ((n : ℝ) + 1))| /
        min (1 + α) (1 - α / ((n : ℝ) + 1))) / ((Fintype.card (Fin (n + 2)) : ℝ) + 2)) atTop (𝓝 0) :=
      ((hq.const_mul 3).mul (((tendsto_const_nhds.sub hb).abs).div hm (lt_min ha one_pos).ne')).div_atTop hD
    have h0 : Tendsto (fun n : ℕ => (Fintype.card (Fin (n + 2)) : ℝ) *
        ∫ ζ, dirn (spike (0 : Fin (n + 2)) (1 + α) (1 - α / ((n : ℝ) + 1))) ζ 0 ^ 2 ∂G (Fin (n + 2)) - (1 + α)
          / (1 - α / ((n : ℝ) + 1)))
        atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hr
      filter_upwards [big] with n hn
      rw [Real.norm_eq_abs]
      refine weight (0 : Fin (n + 2)) ha ?_
      rw [sub_pos, div_lt_one (by positivity)]; exact hn
    simpa using h0.add hq
  have fin := (hw.sub_const 1).const_mul α
  rw [show α * (1 + α - 1) = α ^ 2 by ring] at fin
  refine fin.congr' ?_
  filter_upwards [big] with n hn
  have r := reading (0 : Fin (n + 2)) h1 (by rw [card]; exact hn)
  rw [card] at r
  have np : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [r]
  field_simp; ring

end RTS.TextDirSpike
