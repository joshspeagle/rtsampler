import RTS.Concentration.LimitMap.LimitMapFixedPoint
import RTS.Concentration.LimitMap.CircularOrbitContraction
import RTS.HighDim.ExactGradients.ReducedFlowNoReturn

/-!
# One step of the limit map for all noise levels `σ ≥ 0` (paper: `hyp:L`, `ass:C`)

`FF h v` is the limit of the DKD step without friction, for the per-coordinate step `h` and the noise variance `v = σ² ≥ 0`, on
`(R, Q) = (|x|²/D, x·u/√D)`. The coefficient functions `a₁`, `a₂` are extended by continuity (`b1`, `b2`), so that `v = 0` and
the state with the midpoint at the origin are included. On `X = {Q² ≤ R ≤ B}` the map is `z + h f(z) + O(h²)` with the field
`f` of the limit flow (`step_near`), and differences of the map have the same expansion (`step_diff`).
-/

open Real Set Filter Topology

namespace RTS.RadiusStep

open LyapunovStep LocalContraction

/-- `a₁` with its value at zero. -/
noncomputable def b1 (x : ℝ) : ℝ := if x ≤ 0 then 1 else a1 x
/-- `a₂` with its value at zero. -/
noncomputable def b2 (x : ℝ) : ℝ := if x ≤ 0 then 1 / 2 else a2 x

theorem b1_of_pos {x : ℝ} (h : 0 < x) : b1 x = a1 x := if_neg (not_le.mpr h)
theorem b2_of_pos {x : ℝ} (h : 0 < x) : b2 x = a2 x := if_neg (not_le.mpr h)
theorem b1_zero : b1 0 = 1 := if_pos le_rfl
theorem b2_zero : b2 0 = 1 / 2 := if_pos le_rfl

theorem glue_continuous {g : ℝ → ℝ} {c : ℝ} (hg : ∀ x, 0 < x → ContinuousAt g x)
    (h : ∀ x, 0 < x → x ≤ 1 → |g x - c| ≤ x) : Continuous fun x => if x ≤ 0 then c else g x := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  rcases lt_trichotomy x 0 with l | rfl | l
  · refine (continuousAt_const (y := c)).congr ?_
    filter_upwards [gt_mem_nhds l] with y hy using (if_pos (le_of_lt hy)).symm
  · refine Metric.continuousAt_iff.mpr fun ε hε => ⟨min ε 1, by positivity, fun y hy => ?_⟩
    rw [dist_eq, sub_zero] at hy
    rw [if_pos (le_refl (0 : ℝ)), dist_eq]
    split_ifs with q
    · simpa using hε
    · have y0 : 0 < y := not_le.mp q
      rw [abs_of_pos y0] at hy
      exact (h y y0 (hy.le.trans (min_le_right _ _))).trans_lt (hy.trans_le (min_le_left _ _))
  · refine (hg x l).congr ?_
    filter_upwards [lt_mem_nhds l] with y hy using (if_neg (not_le.mpr hy)).symm

theorem b1_continuous : Continuous b1 := by
  refine glue_continuous (fun x hx => ?_) fun x h0 h1 => ?_
  · have := (sqrt_pos.mpr hx).ne'
    unfold a1; fun_prop (disch := assumption)
  · have := (series_bounds h0 h1).2.1; rwa [one_mul, abs_of_pos h0] at this

theorem b2_continuous : Continuous b2 := by
  refine glue_continuous (fun x hx => ?_) fun x h0 h1 => ?_
  · have := hx.ne'
    unfold a2; fun_prop (disch := assumption)
  · have := (series_bounds h0 h1).2.2; rwa [one_mul, abs_of_pos h0] at this

theorem b1_pos {x : ℝ} : 0 < b1 x := by
  unfold b1; split_ifs with h
  · exact one_pos
  · have := sqrt_pos.mpr (not_le.mp h)
    exact div_pos (sinh_pos_iff.mpr this) this

theorem b1_sinh {x : ℝ} (h : 0 ≤ x) : √x * b1 x = sinh √x := by
  rcases h.eq_or_lt with rfl | h
  · simp
  · have := (sqrt_pos.mpr h).ne'
    rw [b1_of_pos h, a1]; field_simp

/-- Bounds near zero, for `0 ≤ x ≤ 1`. -/
theorem near {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : |b1 x - 1| ≤ x ∧ |b2 x - 1 / 2| ≤ x ∧ |cosh √x - 1| ≤ x := by
  rcases h0.eq_or_lt with rfl | h
  · simp [b1_zero, b2_zero]
  · obtain ⟨a, b, c⟩ := series_bounds h (by linarith)
    rw [one_mul, abs_of_pos (mul_pos h h), abs_le] at a
    rw [one_mul, abs_of_pos h] at b c
    refine ⟨by rwa [b1_of_pos h], by rwa [b2_of_pos h], ?_⟩
    rw [abs_le]; constructor <;> nlinarith [a.1, a.2]

/-- Lipschitz bounds on `[0, 1]`. -/
theorem lip {x y : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1 / 2) (y0 : 0 ≤ y) (y1 : y ≤ 1 / 2) :
    |b1 x - b1 y| ≤ 2 * |x - y| ∧ |b2 x - b2 y| ≤ 2 * |x - y| ∧ |cosh √x - cosh √y| ≤ 2 * |x - y| := by
  rcases x0.eq_or_lt with rfl | x0
  · obtain ⟨a, b, c⟩ := near y0 y1
    rw [abs_sub_comm] at a b c
    rw [b1_zero, b2_zero, sqrt_zero, cosh_zero, zero_sub, abs_neg, abs_of_nonneg y0]
    exact ⟨by linarith, by linarith, by linarith⟩
  rcases y0.eq_or_lt with rfl | y0
  · obtain ⟨a, b, c⟩ := near x0.le x1
    rw [b1_zero, b2_zero, sqrt_zero, cosh_zero, sub_zero, abs_of_pos x0]
    exact ⟨by linarith, by linarith, by linarith⟩
  · rw [b1_of_pos x0, b1_of_pos y0, b2_of_pos x0, b2_of_pos y0]
    exact ⟨lip_a1 x0 (by linarith) y0 (by linarith), lip_a2 x0 (by linarith) y0 (by linarith),
      lip_cosh x0 (by linarith) y0 (by linarith)⟩

noncomputable def xv (h v : ℝ) (z : ℝ × ℝ) : ℝ := h ^ 2 * (rr h z.1 z.2 + v)
noncomputable def Zv (h v : ℝ) (z : ℝ × ℝ) : ℝ := cosh √(xv h v z) - h * pp h z.2 * b1 (xv h v z)
/-- The normal force of the kick: `ee = pp - h Kv`. -/
noncomputable def Kv (h v : ℝ) (z : ℝ × ℝ) : ℝ :=
  ((z.1 - z.2 ^ 2) * b1 (xv h v z) + v * h * b2 (xv h v z) * pp h z.2) / Zv h v z
/-- The limit map of one DKD step without friction, for the noise variance `v`. -/
noncomputable def FF (h v : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 + 2 * h * z.2 + h ^ 2 * (1 - Kv h v z), z.2 + h * (1 - Kv h v z))

variable {h v : ℝ} {z : ℝ × ℝ}

theorem rr_nonneg (hz : z.2 ^ 2 ≤ z.1) : 0 ≤ rr h z.1 z.2 := by
  nlinarith [rr_sub h z.1 z.2, sq_nonneg (pp h z.2)]

theorem xv_nonneg (v0 : 0 ≤ v) (hz : z.2 ^ 2 ≤ z.1) : 0 ≤ xv h v z := by
  have := rr_nonneg (h := h) hz; unfold xv; positivity

theorem Zv_pos (v0 : 0 ≤ v) (hz : z.2 ^ 2 ≤ z.1) : 0 < Zv h v z := by
  have x0 := xv_nonneg (h := h) v0 hz
  have e := b1_sinh x0
  have hp : h * pp h z.2 ≤ √(xv h v z) := by
    refine le_sqrt_of_sq_le ?_
    rw [xv, mul_pow]
    nlinarith [rr_sub h z.1 z.2, mul_nonneg (sq_nonneg h) (sub_nonneg.mpr hz), mul_nonneg (sq_nonneg h) v0]
  have := mul_le_mul_of_nonneg_right hp (b1_pos (x := xv h v z)).le
  rw [Zv]; linarith [sinh_lt_cosh √(xv h v z)]

theorem ee_eq (h0 : 0 < h) (v0 : 0 ≤ v) (hz : z.2 ^ 2 ≤ z.1) :
    ee h (v * h ^ 2) z.1 z.2 = pp h z.2 - h * Kv h v z := by
  have ex : xx h (v * h ^ 2) z.1 z.2 = xv h v z := by unfold xx xv; ring
  rcases (xv_nonneg (h := h) v0 hz).eq_or_lt with e | x0
  · have r0 := rr_nonneg (h := h) hz
    have : rr h z.1 z.2 + v = 0 := by
      rcases mul_eq_zero.mp e.symm with q | q
      · exact absurd q (by positivity)
      · exact q
    have r1 : rr h z.1 z.2 = 0 := by linarith
    have v1 : v = 0 := by linarith
    have := rr_sub h z.1 z.2
    have p1 : pp h z.2 = 0 := by nlinarith [sq_nonneg (pp h z.2)]
    have m1 : z.1 - z.2 ^ 2 = 0 := by rw [← this, r1, p1]; ring
    simp [ee, Kv, p1, m1, v1]
  · rw [ee, Kv, ZZ, Zv, ex, b1_of_pos x0, b2_of_pos x0]
    ring

/-- `FF` is the limit map of `LyapunovStep` with `s = v h²` and without friction. -/
theorem FF_eq (h0 : 0 < h) (v0 : 0 ≤ v) (hz : z.2 ^ 2 ≤ z.1) :
    FF h v z = (F1 h (v * h ^ 2) z.1 z.2, F2 h (v * h ^ 2) 1 z.1 z.2) := by
  rw [FF, F1, F2, ee_eq h0 v0 hz, rr, pp]
  ext <;> simp only <;> ring

theorem FF_eq_Fl {σ : ℝ} (h0 : 0 < h) (hz : z.2 ^ 2 ≤ z.1) : FF h (σ ^ 2) z = NoisyStep.Fl h σ 0 z := by
  rw [FF_eq h0 (sq_nonneg σ) hz, NoisyStep.Fl]; simp

/-- Joint continuity in the noise variance and the state. -/
theorem FF_continuousAt (v0 : 0 ≤ v) (hz : z.2 ^ 2 ≤ z.1) :
    ContinuousAt (fun p : ℝ × (ℝ × ℝ) => FF h p.1 p.2) (v, z) := by
  have hZ : Zv h v z ≠ 0 := (Zv_pos v0 hz).ne'
  have cx : Continuous fun p : ℝ × (ℝ × ℝ) => xv h p.1 p.2 := by unfold xv rr; fun_prop
  have c1 : Continuous fun p : ℝ × (ℝ × ℝ) => b1 (xv h p.1 p.2) := b1_continuous.comp cx
  have c2 : Continuous fun p : ℝ × (ℝ × ℝ) => b2 (xv h p.1 p.2) := b2_continuous.comp cx
  have cZ : Continuous fun p : ℝ × (ℝ × ℝ) => Zv h p.1 p.2 := by unfold Zv pp; fun_prop
  have cK : ContinuousAt (fun p : ℝ × (ℝ × ℝ) => Kv h p.1 p.2) (v, z) := by
    have cN : Continuous fun p : ℝ × (ℝ × ℝ) =>
      (p.2.1 - p.2.2 ^ 2) * b1 (xv h p.1 p.2) + p.1 * h * b2 (xv h p.1 p.2) * pp h p.2.2 := by unfold pp; fun_prop
    exact cN.continuousAt.div cZ.continuousAt hZ
  unfold FF
  fun_prop

/-- The map keeps `Q² ≤ R`, and changes `√R` by at most `h`. -/
theorem FF_mem (h0 : 0 < h) (v0 : 0 ≤ v) (hz : z.2 ^ 2 ≤ z.1) : (FF h v z).2 ^ 2 ≤ (FF h v z).1 := by
  have pos : ∀ v, 0 < v → (FF h v z).2 ^ 2 ≤ (FF h v z).1 := fun v hv => by
    have := LimitMap.Fl_mem (T := 0) h0 (sqrt_pos.mpr hv) le_rfl hz
    rwa [← FF_eq_Fl h0 hz, sq_sqrt hv.le] at this
  rcases v0.eq_or_lt with rfl | v0
  · have c : Tendsto (fun v => FF h v z) (𝓝[>] 0) (𝓝 (FF h 0 z)) := by
      have := (FF_continuousAt (h := h) le_rfl hz).tendsto.comp
        ((continuous_id.prodMk (continuous_const (y := z))).tendsto (0 : ℝ))
      exact this.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto_of_tendsto (((continuous_snd.tendsto _).comp c).pow 2) ((continuous_fst.tendsto _).comp c) ?_
    filter_upwards [self_mem_nhdsWithin] with v hv using pos v hv
  · exact pos v v0

theorem ee_sq (h0 : 0 < h) (v0 : 0 ≤ v) (hz : z.2 ^ 2 ≤ z.1) : ee h (v * h ^ 2) z.1 z.2 ^ 2 ≤ rr h z.1 z.2 := by
  have := FF_mem h0 v0 hz
  rw [FF_eq h0 v0 hz] at this
  simp only [F1, F2] at this
  linarith

theorem FF_radius (h0 : 0 < h) (v0 : 0 ≤ v) (hz : z.2 ^ 2 ≤ z.1) :
    √(FF h v z).1 ≤ √z.1 + h ∧ √z.1 ≤ √(FF h v z).1 + h := by
  have e := ee_sq h0 v0 hz
  have z0 : 0 ≤ z.1 := (sq_nonneg _).trans hz
  have r0 := rr_nonneg (h := h) hz
  have q1 := abs_le.mp (abs_le_sqrt hz)
  have q2 := abs_le.mp (abs_le_sqrt e)
  have s1 := sq_sqrt z0
  have s2 := sq_sqrt r0
  have n1 := sqrt_nonneg z.1
  have n2 := sqrt_nonneg (rr h z.1 z.2)
  have a1 : √(rr h z.1 z.2) ≤ √z.1 + h / 2 := by
    rw [sqrt_le_left (by positivity)]; unfold rr; nlinarith
  have a2 : √z.1 ≤ √(rr h z.1 z.2) + h / 2 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rcases le_total (√z.1) (h / 2) with g | g
    · nlinarith
    · have : √z.1 - h / 2 ≤ √(rr h z.1 z.2) := by
        refine le_sqrt_of_sq_le ?_
        unfold rr; nlinarith
      nlinarith
  have F : (FF h v z).1 = rr h z.1 z.2 + h * ee h (v * h ^ 2) z.1 z.2 + h ^ 2 / 4 := by rw [FF_eq h0 v0 hz]; rfl
  constructor
  · rw [sqrt_le_left (by positivity), F]
    nlinarith [mul_le_mul_of_nonneg_left q2.2 h0.le]
  · rcases le_total (√(rr h z.1 z.2)) (h / 2) with g | g
    · linarith [sqrt_nonneg (FF h v z).1]
    · have : √(rr h z.1 z.2) - h / 2 ≤ √(FF h v z).1 := by
        refine le_sqrt_of_sq_le ?_
        rw [F]; nlinarith [mul_le_mul_of_nonneg_left q2.1 h0.le]
      linarith

theorem iter_mem (h0 : 0 < h) (v0 : 0 ≤ v) (hz : z.2 ^ 2 ≤ z.1) (k : ℕ) :
    ((FF h v)^[k] z).2 ^ 2 ≤ ((FF h v)^[k] z).1 ∧ √((FF h v)^[k] z).1 ≤ √z.1 + k * h ∧
      √z.1 ≤ √((FF h v)^[k] z).1 + k * h := by
  induction k with
  | zero => simpa using hz
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨a, b⟩ := FF_radius h0 v0 ih.1
    refine ⟨FF_mem h0 v0 ih.1, ?_, ?_⟩ <;> push_cast <;> linarith [ih.2.1, ih.2.2]

attribute [local irreducible] FF in
theorem step_limit {G : ℝ → ℝ × ℝ} {w : ℝ × ℝ} (hw : w.2 ^ 2 ≤ w.1) (hG : Tendsto G (𝓝[>] 0) (𝓝 w)) :
    Tendsto (fun v => FF h v (G v)) (𝓝[>] 0) (𝓝 (FF h 0 w)) := by
  have c := (FF_continuousAt (h := h) (v := 0) (z := w) le_rfl hw).tendsto
  have i : Tendsto (fun v : ℝ => v) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_right nhdsWithin_le_nhds
  have j : Tendsto (fun v : ℝ => (v, G v)) (𝓝[>] 0) (𝓝 (0, w)) := i.prodMk_nhds hG
  exact Tendsto.comp (g := fun p : ℝ × (ℝ × ℝ) => FF h p.1 p.2) (f := fun v : ℝ => (v, G v)) c j

/-- The iterates at `v = 0` are limits of those at `v > 0`. -/
theorem iter_limit (h0 : 0 < h) (hz : z.2 ^ 2 ≤ z.1) (k : ℕ) :
    Tendsto (fun v => (FF h v)^[k] z) (𝓝[>] 0) (𝓝 ((FF h 0)^[k] z)) := by
  induction k with
  | zero => exact tendsto_const_nhds
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    exact step_limit (iter_mem h0 le_rfl hz k).1 ih

/-! ### The expansion of one step -/

theorem am {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

/-- The algebra of one evaluation. `T = B h` is small. -/
theorem alg {B h m b c q p v : ℝ} (hB : 1 ≤ B) (h0 : 0 < h) (hh : 1000 * B ^ 2 * h ≤ 1) (hb : |b - 1| ≤ 3 * B * h ^ 2)
    (hq : |q - 1 / 2| ≤ 3 * B * h ^ 2) (hc : |c - 1| ≤ 3 * B * h ^ 2) (hp : |p| ≤ 2 * B) (hm : |m| ≤ B)
    (v0 : 0 ≤ v) (v1 : v ≤ B) :
    |(c - h * p * b) - 1| ≤ 3 * B * h ∧ |b - (c - h * p * b)| ≤ 3 * B * h ∧
      |m * (b - (c - h * p * b)) + v * h * q * p| ≤ 5 * B ^ 2 * h := by
  have B0 : 0 < B := by linarith
  have T1 : 1000 * (B * h) ≤ 1 := by nlinarith [mul_pos B0 h0]
  have T0 : 0 < B * h := by positivity
  have h1 : h ≤ B * h := by nlinarith
  have k : 3 * B * h ^ 2 ≤ 3 / 1000 * (B * h) := by nlinarith [mul_pos T0 h0]
  have b1 : |b| ≤ 11 / 10 := by rw [abs_le] at hb ⊢; constructor <;> linarith [hb.1, hb.2]
  have q1 : |q| ≤ 1 := by rw [abs_le] at hq ⊢; constructor <;> linarith [hq.1, hq.2]
  have e1 : |h * p * b| ≤ 22 / 10 * (B * h) := by
    have := am (am (le_of_eq (abs_of_pos h0)) hp) b1; linarith
  have a1 : |(c - h * p * b) - 1| ≤ 5 / 2 * (B * h) := by
    rw [abs_le] at hc e1 ⊢; constructor <;> linarith [hc.1, hc.2, e1.1, e1.2]
  have a2 : |b - (c - h * p * b)| ≤ 3 * B * h := by
    rw [abs_le] at hb a1 ⊢; constructor <;> linarith [hb.1, hb.2, a1.1, a1.2]
  refine ⟨a1.trans (by linarith), a2, ?_⟩
  have t1 := am hm a2
  have t2 := am (am (am (abs_le.mpr ⟨by linarith, v1⟩ : |v| ≤ B) (le_of_eq (abs_of_pos h0))) q1) hp
  refine (abs_add_le _ _).trans ((add_le_add t1 t2).trans (le_of_eq ?_))
  ring

set_option maxHeartbeats 2000000 in
/-- The algebra of a difference of two evaluations. -/
theorem alg_diff {B h m b c q p m' b' c' q' p' v δ : ℝ} (hB : 1 ≤ B) (h0 : 0 < h) (hh : 1000 * B ^ 2 * h ≤ 1)
    (hb : |b - 1| ≤ 3 * B * h ^ 2) (hq : |q - 1 / 2| ≤ 3 * B * h ^ 2) (hc : |c - 1| ≤ 3 * B * h ^ 2) (hp : |p| ≤ 2 * B)
    (hm : |m| ≤ B) (hb' : |b' - 1| ≤ 3 * B * h ^ 2) (hq' : |q' - 1 / 2| ≤ 3 * B * h ^ 2) (hc' : |c' - 1| ≤ 3 * B * h ^ 2)
    (hp' : |p'| ≤ 2 * B) (hm' : |m'| ≤ B) (v0 : 0 ≤ v) (v1 : v ≤ B) (δ0 : 0 ≤ δ) (db : |b - b'| ≤ 2 * h ^ 2 * δ)
    (dq : |q - q'| ≤ 2 * h ^ 2 * δ) (dc : |c - c'| ≤ 2 * h ^ 2 * δ) (dp : |p - p'| ≤ δ) (dm : |m - m'| ≤ 3 * B * δ) :
    |((m * b + v * h * q * p) / (c - h * p * b) - m) - ((m' * b' + v * h * q' * p') / (c' - h * p' * b') - m')| ≤
      20 * B ^ 2 * h * δ := by
  have B0 : 0 < B := by linarith
  have T1 : 1000 * (B * h) ≤ 1 := by nlinarith [mul_pos B0 h0]
  have T0 : 0 < B * h := by positivity
  have h1 : h ≤ B * h := by nlinarith
  have h2 : h ≤ 1 / 1000 := by linarith
  have k : 3 * B * h ^ 2 ≤ 3 / 1000 * (B * h) := by nlinarith [mul_pos T0 h0]
  obtain ⟨z1, n1, N1⟩ := alg hB h0 hh hb hq hc hp hm v0 v1
  obtain ⟨z2, n2, N2⟩ := alg hB h0 hh hb' hq' hc' hp' hm' v0 v1
  have b1 : |b| ≤ 11 / 10 := by rw [abs_le] at hb ⊢; constructor <;> linarith [hb.1, hb.2]
  have q1 : |q| ≤ 1 := by rw [abs_le] at hq ⊢; constructor <;> linarith [hq.1, hq.2]
  have hd : h ^ 2 * δ ≤ h * δ / 1000 := by nlinarith [mul_nonneg h0.le δ0]
  have hδ : 0 ≤ h * δ := by positivity
  -- the normalizer
  have dZ : |(c - h * p * b) - (c' - h * p' * b')| ≤ 2 * (h * δ) := by
    have e : (c - h * p * b) - (c' - h * p' * b') = (c - c') - (h * (p - p') * b + h * p' * (b - b')) := by ring
    have t1 := am (am (le_of_eq (abs_of_pos h0)) dp) b1
    have t2 := am (am (le_of_eq (abs_of_pos h0)) hp') db
    have t3 : h * (2 * B) * (2 * h ^ 2 * δ) ≤ 4 / 1000 * (h * δ) := by
      calc h * (2 * B) * (2 * h ^ 2 * δ) = 4 * (B * h) * (h ^ 2 * δ) := by ring
        _ ≤ 4 * (1 / 1000) * (h ^ 2 * δ) := by gcongr; linarith
        _ ≤ 4 * (1 / 1000) * (h * δ / 1000) := by gcongr
        _ ≤ _ := by linarith
    rw [e]
    refine (abs_sub _ _).trans ((add_le_add dc ((abs_add_le _ _).trans (add_le_add t1 t2))).trans ?_)
    linarith
  have dn : |(b - (c - h * p * b)) - (b' - (c' - h * p' * b'))| ≤ 3 * (h * δ) := by
    have e : (b - (c - h * p * b)) - (b' - (c' - h * p' * b')) = (b - b') - ((c - h * p * b) - (c' - h * p' * b')) := by
      ring
    rw [e]
    refine (abs_sub _ _).trans ((add_le_add db dZ).trans ?_)
    linarith
  -- the numerators
  have dN : |(m * (b - (c - h * p * b)) + v * h * q * p) - (m' * (b' - (c' - h * p' * b')) + v * h * q' * p')| ≤
      14 * B ^ 2 * (h * δ) := by
    have e : (m * (b - (c - h * p * b)) + v * h * q * p) - (m' * (b' - (c' - h * p' * b')) + v * h * q' * p') =
        (m * ((b - (c - h * p * b)) - (b' - (c' - h * p' * b'))) + (m - m') * (b' - (c' - h * p' * b'))) +
          (v * h * q * (p - p') + v * h * (q - q') * p') := by ring
    have hv : |v| ≤ B := abs_le.mpr ⟨by linarith, v1⟩
    have t1 := am hm dn
    have t2 := am dm n2
    have t3 := am (am (am hv (le_of_eq (abs_of_pos h0))) q1) dp
    have t4 := am (am (am hv (le_of_eq (abs_of_pos h0))) dq) hp'
    have t5 : B * h * (2 * h ^ 2 * δ) * (2 * B) ≤ 4 / 1000 * B ^ 2 * (h * δ) := by
      calc B * h * (2 * h ^ 2 * δ) * (2 * B) = 4 * B ^ 2 * h * (h ^ 2 * δ) := by ring
        _ ≤ 4 * B ^ 2 * 1 * (h * δ / 1000) := by gcongr; linarith
        _ = _ := by ring
    have t6 : B * (h * δ) ≤ B ^ 2 * (h * δ) := by gcongr; nlinarith
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add t1 t2))
      ((abs_add_le _ _).trans (add_le_add t3 t4))).trans ?_)
    nlinarith
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = c - h * p * b := ⟨_, rfl⟩
  obtain ⟨Z', hZ'⟩ : ∃ Z', Z' = c' - h * p' * b' := ⟨_, rfl⟩
  rw [← hZ, ← hZ'] at dN dZ
  rw [← hZ] at z1 N1 ⊢
  rw [← hZ'] at z2 N2 ⊢
  have zz1 := abs_le.mp z1
  have zz2 := abs_le.mp z2
  have Z0 : 99 / 100 ≤ Z := by linarith
  have Z0' : 99 / 100 ≤ Z' := by linarith
  obtain ⟨N, hN⟩ : ∃ N, N = m * (b - Z) + v * h * q * p := ⟨_, rfl⟩
  obtain ⟨N', hN'⟩ : ∃ N', N' = m' * (b' - Z') + v * h * q' * p' := ⟨_, rfl⟩
  rw [← hN, ← hN'] at dN
  rw [← hN'] at N2
  have p1 : 0 < Z := by linarith
  have p2 : 0 < Z' := by linarith
  have e1 : (m * b + v * h * q * p) / Z - m = N / Z := by rw [hN]; field_simp; ring
  have e2 : (m' * b' + v * h * q' * p') / Z' - m' = N' / Z' := by rw [hN']; field_simp; ring
  have e3 : N / Z - N' / Z' = (N - N') / Z + N' * (Z' - Z) / (Z * Z') := by field_simp; ring
  rw [e1, e2, e3]
  have t1 : |(N - N') / Z| ≤ 15 * B ^ 2 * (h * δ) := by
    rw [abs_div, abs_of_pos p1, div_le_iff₀ p1]
    have : 0 ≤ 15 * B ^ 2 * (h * δ) := by positivity
    nlinarith
  have t2 : |N' * (Z' - Z) / (Z * Z')| ≤ 1 * B ^ 2 * (h * δ) := by
    rw [abs_div, abs_of_pos (mul_pos p1 p2), div_le_iff₀ (mul_pos p1 p2)]
    rw [abs_sub_comm] at dZ
    have a := am N2 dZ
    have b : 9 / 10 ≤ Z * Z' := by nlinarith
    have c : 0 ≤ B ^ 2 * (h * δ) := by positivity
    calc _ ≤ 5 * B ^ 2 * h * (2 * (h * δ)) := a
      _ = 10 * h * (B ^ 2 * (h * δ)) := by ring
      _ ≤ 9 / 10 * (B ^ 2 * (h * δ)) := by gcongr; linarith
      _ ≤ _ := by nlinarith
  refine (abs_add_le _ _).trans ((add_le_add t1 t2).trans ?_)
  have : 0 ≤ B ^ 2 * (h * δ) := by positivity
  linarith

/-- The inputs of `alg` at a state with `Q² ≤ R ≤ B`. -/
theorem inputs {B : ℝ} (hB : 1 ≤ B) (h0 : 0 < h) (hh : 1000 * B ^ 2 * h ≤ 1) (v0 : 0 ≤ v) (v1 : v ≤ B)
    (hz : z.2 ^ 2 ≤ z.1) (hz1 : z.1 ≤ B) :
    0 ≤ xv h v z ∧ xv h v z ≤ 3 * B * h ^ 2 ∧ xv h v z ≤ 1 / 2 ∧ |pp h z.2| ≤ 2 * B ∧ |z.1 - z.2 ^ 2| ≤ B ∧ |z.2| ≤ B := by
  have B0 : 0 < B := by linarith
  have T1 : 1000 * (B * h) ≤ 1 := by nlinarith [mul_pos B0 h0]
  have h1 : h ≤ B * h := by nlinarith
  have q : |z.2| ≤ B := abs_le_of_sq_le_sq (by nlinarith) B0.le
  have q' := abs_le.mp q
  have x1 : xv h v z ≤ 3 * B * h ^ 2 := by
    have : rr h z.1 z.2 + v ≤ 3 * B := by unfold rr; nlinarith [mul_le_mul_of_nonneg_left q'.2 h0.le]
    unfold xv; nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg h)]
  refine ⟨xv_nonneg v0 hz, x1, x1.trans ?_, ?_, ?_, q⟩
  · nlinarith [mul_pos B0 h0]
  · unfold pp; rw [abs_le]; constructor <;> linarith [q'.1, q'.2]
  · rw [abs_le]; constructor <;> linarith [sq_nonneg z.2]

/-- **One step to second order**: `FF z = z + h f(z) + O(h²)`, with the field `f` of the limit flow. -/
theorem step_near {B : ℝ} (hB : 1 ≤ B) (h0 : 0 < h) (hh : 1000 * B ^ 2 * h ≤ 1) (v0 : 0 ≤ v) (v1 : v ≤ B)
    (hz : z.2 ^ 2 ≤ z.1) (hz1 : z.1 ≤ B) : ‖FF h v z - z - h • SturmFlow.field 1 z‖ ≤ 8 * B ^ 2 * h ^ 2 := by
  obtain ⟨x0, x1, x2, hp, hm, hq⟩ := inputs hB h0 hh v0 v1 hz hz1
  obtain ⟨c1, c2, c3⟩ := near x0 x2
  obtain ⟨z1, -, N⟩ := alg hB h0 hh (c1.trans x1) (c2.trans x1) (c3.trans x1) hp hm v0 v1
  have B0 : 0 < B := by linarith
  have T1 : 1000 * (B * h) ≤ 1 := by nlinarith [mul_pos B0 h0]
  have Z0 : 0 < Zv h v z := Zv_pos v0 hz
  have Z1 : 99 / 100 ≤ Zv h v z := by have := (abs_le.mp z1).1; unfold Zv; linarith
  have K1 : |Kv h v z - (z.1 - z.2 ^ 2)| ≤ 6 * B ^ 2 * h := by
    have e : Kv h v z - (z.1 - z.2 ^ 2) = ((z.1 - z.2 ^ 2) * (b1 (xv h v z) - Zv h v z) +
        v * h * b2 (xv h v z) * pp h z.2) / Zv h v z := by rw [Kv]; field_simp; ring
    rw [e, abs_div, abs_of_pos Z0, div_le_iff₀ Z0]
    refine N.trans ?_
    have : 0 ≤ B ^ 2 * h := by positivity
    nlinarith
  have hB2 : B ≤ B ^ 2 := by nlinarith
  have e : FF h v z - z - h • SturmFlow.field 1 z = (h ^ 2 * (1 - Kv h v z), -(h * (Kv h v z - (z.1 - z.2 ^ 2)))) := by
    ext <;> simp [FF, SturmFlow.field] <;> ring
  rw [e, Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg]
  constructor
  · rw [abs_mul, abs_of_pos (by positivity : 0 < h ^ 2)]
    have k1 := abs_le.mp K1
    have k2 := abs_le.mp hm
    have k3 : 6 * B ^ 2 * h ≤ 1 := by linarith
    have : |1 - Kv h v z| ≤ 8 * B ^ 2 := by rw [abs_le]; constructor <;> linarith
    nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg h)]
  · rw [abs_mul, abs_of_pos h0]
    have := mul_le_mul_of_nonneg_left K1 h0.le
    nlinarith [mul_pos (pow_pos B0 2) (pow_pos h0 2)]

set_option maxHeartbeats 2000000 in
/-- **Differences of one step**: `FF z - FF z' = (z - z') + h (f(z) - f(z')) + O(h² |z - z'|)`. -/
theorem step_diff {B : ℝ} (hB : 1 ≤ B) (h0 : 0 < h) (hh : 1000 * B ^ 2 * h ≤ 1) (v0 : 0 ≤ v) (v1 : v ≤ B)
    (hz : z.2 ^ 2 ≤ z.1) (hz1 : z.1 ≤ B) {z' : ℝ × ℝ} (hz' : z'.2 ^ 2 ≤ z'.1) (hz1' : z'.1 ≤ B) :
    ‖FF h v z - FF h v z' - (z - z') - h • (SturmFlow.field 1 z - SturmFlow.field 1 z')‖ ≤
      40 * B ^ 2 * h ^ 2 * ‖z - z'‖ := by
  obtain ⟨x0, x1, x2, hp, hm, hq⟩ := inputs hB h0 hh v0 v1 hz hz1
  obtain ⟨x0', x1', x2', hp', hm', hq'⟩ := inputs hB h0 hh v0 v1 hz' hz1'
  obtain ⟨c1, c2, c3⟩ := near x0 x2
  obtain ⟨c1', c2', c3'⟩ := near x0' x2'
  obtain ⟨l1, l2, l3⟩ := lip x0 x2 x0' x2'
  have B0 : 0 < B := by linarith
  have T1 : 1000 * (B * h) ≤ 1 := by nlinarith [mul_pos B0 h0]
  have h1 : h ≤ 1 := by nlinarith
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = |z.1 - z'.1| + |z.2 - z'.2| := ⟨_, rfl⟩
  have δ0 : 0 ≤ δ := by rw [hδ]; positivity
  have dR : |z.1 - z'.1| ≤ ‖z - z'‖ := by have := norm_fst_le (z - z'); simpa using this
  have dQ : |z.2 - z'.2| ≤ ‖z - z'‖ := by have := norm_snd_le (z - z'); simpa using this
  have dx : |xv h v z - xv h v z'| ≤ h ^ 2 * δ := by
    have e : xv h v z - xv h v z' = h ^ 2 * ((z.1 - z'.1) + h * (z.2 - z'.2)) := by unfold xv rr; ring
    rw [e, abs_mul, abs_of_pos (by positivity : 0 < h ^ 2)]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (sq_nonneg h)
    rw [abs_mul, abs_of_pos h0, hδ]
    nlinarith [abs_nonneg (z.2 - z'.2)]
  have dm : |(z.1 - z.2 ^ 2) - (z'.1 - z'.2 ^ 2)| ≤ 3 * B * δ := by
    have e : (z.1 - z.2 ^ 2) - (z'.1 - z'.2 ^ 2) = (z.1 - z'.1) - (z.2 + z'.2) * (z.2 - z'.2) := by ring
    have t := am ((abs_add_le z.2 z'.2).trans (add_le_add hq hq')) (le_refl |z.2 - z'.2|)
    rw [e]
    refine (abs_sub _ _).trans ((add_le_add le_rfl t).trans ?_)
    rw [hδ]; nlinarith [abs_nonneg (z.1 - z'.1), abs_nonneg (z.2 - z'.2)]
  have dp : |pp h z.2 - pp h z'.2| ≤ δ := by
    rw [show pp h z.2 - pp h z'.2 = z.2 - z'.2 by unfold pp; ring, hδ]; linarith [abs_nonneg (z.1 - z'.1)]
  have K := alg_diff hB h0 hh (c1.trans x1) (c2.trans x1) (c3.trans x1) hp hm (c1'.trans x1') (c2'.trans x1')
    (c3'.trans x1') hp' hm' v0 v1 δ0 (l1.trans (by linarith)) (l2.trans (by linarith)) (l3.trans (by linarith)) dp dm
  have K' : |(Kv h v z - (z.1 - z.2 ^ 2)) - (Kv h v z' - (z'.1 - z'.2 ^ 2))| ≤ 20 * B ^ 2 * h * δ := K
  have hB2 : B ≤ B ^ 2 := by nlinarith
  have δ1 : δ ≤ 2 * ‖z - z'‖ := by rw [hδ]; linarith
  have e : FF h v z - FF h v z' - (z - z') - h • (SturmFlow.field 1 z - SturmFlow.field 1 z') =
      (-(h ^ 2 * (Kv h v z - Kv h v z')), -(h * ((Kv h v z - (z.1 - z.2 ^ 2)) - (Kv h v z' - (z'.1 - z'.2 ^ 2))))) := by
    ext <;> simp [FF, SturmFlow.field] <;> ring
  have n0 := norm_nonneg (z - z')
  rw [e, Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_neg]
  constructor
  · rw [abs_mul, abs_of_pos (by positivity : 0 < h ^ 2)]
    have a1 := abs_le.mp K'
    have a2 := abs_le.mp dm
    have a3 : 20 * B ^ 2 * h * δ ≤ 1 / 50 * δ := by nlinarith
    have : |Kv h v z - Kv h v z'| ≤ 40 * B ^ 2 * ‖z - z'‖ := by
      have a4 : 3 * B * δ + 1 / 50 * δ ≤ 4 * B * δ := by nlinarith
      have a5 : 4 * B * δ ≤ 40 * B ^ 2 * ‖z - z'‖ := by
        calc 4 * B * δ ≤ 4 * B ^ 2 * (2 * ‖z - z'‖) := by gcongr
          _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg B) n0]
      rw [abs_le]; constructor <;> linarith
    nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg h)]
  · rw [abs_mul, abs_of_pos h0]
    calc h * _ ≤ h * (20 * B ^ 2 * h * δ) := by gcongr
      _ ≤ h * (20 * B ^ 2 * h * (2 * ‖z - z'‖)) := by gcongr
      _ = _ := by ring

end RTS.RadiusStep
