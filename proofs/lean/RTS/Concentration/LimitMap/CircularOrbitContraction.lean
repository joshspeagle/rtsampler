import RTS.Dynamics.Step.LyapunovOneStep

/-!
# Local contraction around the noisy circular orbit (paper: `lem:apx-local`)

`KK` is the scalar in `F(R, Q) = (R + 2hQ + h²(1 - K), ρ(Q + h(1 - K)))`. The proof bounds differences
of `K` directly, so it needs no smoothness at `h = 0`.
-/

open Real Filter Topology Asymptotics

namespace RTS.LocalContraction

open RTS.LyapunovStep

noncomputable def NN (γn h R Q : ℝ) : ℝ :=
  (R - Q ^ 2) * a1 (xx h (2 * γn * h) R Q) + 2 * γn * a2 (xx h (2 * γn * h) R Q) * pp h Q
noncomputable def KK (γn h R Q : ℝ) : ℝ := NN γn h R Q / ZZ h (2 * γn * h) R Q

theorem F1_eq (γn h R Q : ℝ) :
    F1 h (2 * γn * h) R Q = R + 2 * h * Q + h ^ 2 * (1 - KK γn h R Q) := by
  simp only [F1, ee, rr, pp, KK, NN]; ring

theorem F2_eq (γn h ρ R Q : ℝ) :
    F2 h (2 * γn * h) ρ R Q = ρ * (Q + h * (1 - KK γn h R Q)) := by
  simp only [F2, ee, pp, KK, NN]; ring

theorem lip_of_deriv {f f' : ℝ → ℝ} (hd : ∀ x, 0 < x → HasDerivAt f (f' x) x)
    (hb : ∀ x, 0 < x → x ≤ 1 → |f' x| ≤ 2) {x y : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (hy : 0 < y)
    (hy1 : y ≤ 1) : |f x - f y| ≤ 2 * |x - y| := by
  have := (convex_Ioc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := f')
    (s := Set.Ioc 0 1) (C := 2) (x := y) (y := x) (fun z hz => (hd z hz.1).hasDerivWithinAt)
    (fun z hz => by simpa using hb z hz.1 hz.2) ⟨hy, hy1⟩ ⟨hx, hx1⟩
  simpa using this

theorem lip_cosh {x y : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (hy : 0 < y) (hy1 : y ≤ 1) :
    |cosh √x - cosh √y| ≤ 2 * |x - y| := by
  refine lip_of_deriv (f := fun x => cosh √x) (f' := fun x => a1 x / 2) (fun z hz => ?_)
    (fun z hz hz1 => ?_) hx hx1 hy hy1
  · have := (hasDerivAt_sqrt hz.ne').cosh
    convert this using 1
    have := (sqrt_pos.mpr hz).ne'
    rw [a1]; field_simp
  · have := abs_le.mp (series_bounds hz hz1).2.1
    rw [one_mul, abs_of_pos hz] at this
    rw [abs_le]; constructor <;> linarith [this.1, this.2]

theorem lip_a1 {x y : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (hy : 0 < y) (hy1 : y ≤ 1) :
    |a1 x - a1 y| ≤ 2 * |x - y| := by
  refine lip_of_deriv (f' := fun x => (cosh √x - a1 x) / (2 * x)) (fun z hz => ?_)
    (fun z hz hz1 => ?_) hx hx1 hy hy1
  · obtain ⟨s, hs, rfl⟩ : ∃ s, 0 < s ∧ s ^ 2 = z := ⟨√z, sqrt_pos.mpr hz, sq_sqrt hz.le⟩
    have e := sqrt_sq hs.le
    have := (hasDerivAt_sqrt hz.ne').sinh.div (hasDerivAt_sqrt hz.ne') (by rw [e]; exact hs.ne')
    refine HasDerivAt.congr_deriv (f := a1) this ?_
    simp only [a1, e]; field_simp
  · obtain ⟨a, b, -⟩ := series_bounds hz hz1
    rw [one_mul, abs_of_pos (mul_pos hz hz), abs_le] at a
    rw [one_mul, abs_of_pos hz, abs_le] at b
    rw [abs_div, abs_of_pos (by linarith : 0 < 2 * z), div_le_iff₀ (by linarith), abs_le]
    constructor <;> nlinarith [a.1, a.2, b.1, b.2]

theorem lip_a2 {x y : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (hy : 0 < y) (hy1 : y ≤ 1) :
    |a2 x - a2 y| ≤ 2 * |x - y| := by
  refine lip_of_deriv (f' := fun x => (a1 x / 2 - a2 x) / x) (fun z hz => ?_)
    (fun z hz hz1 => ?_) hx hx1 hy hy1
  · obtain ⟨s, hs, rfl⟩ : ∃ s, 0 < s ∧ s ^ 2 = z := ⟨√z, sqrt_pos.mpr hz, sq_sqrt hz.le⟩
    have e := sqrt_sq hs.le
    have := ((hasDerivAt_sqrt hz.ne').cosh.sub_const 1).div (hasDerivAt_id (s ^ 2)) hz.ne'
    refine HasDerivAt.congr_deriv (f := a2) this ?_
    simp only [a1, a2, e, id]; field_simp
  · obtain ⟨-, a, b⟩ := series_bounds hz hz1
    rw [one_mul, abs_of_pos hz, abs_le] at a b
    rw [abs_div, abs_of_pos hz, div_le_iff₀ hz, abs_le]
    constructor <;> linarith [a.1, a.2, b.1, b.2]

section diff

variable {ι : Type*} {l : Filter ι} {t d : ι → ℝ}

/-- `f = O(t^b d)`, for differences. -/
def OD (l : Filter ι) (t d : ι → ℝ) (b : ℕ) (f : ι → ℝ) : Prop := f =O[l] fun i => t i ^ b * d i

variable {a b : ℕ} {f g : ι → ℝ}

theorem OD.add (hf : OD l t d b f) (hg : OD l t d b g) : OD l t d b fun i => f i + g i :=
  IsBigO.add hf hg
theorem OD.sub (hf : OD l t d b f) (hg : OD l t d b g) : OD l t d b fun i => f i - g i :=
  IsBigO.sub hf hg
theorem OD.smul (r : ℝ) (hf : OD l t d b f) : OD l t d b fun i => r * f i :=
  IsBigO.const_mul_left hf r
theorem OD.mul (hf : Om l t (fun _ => 1) 0 a f) (hg : OD l t d b g) :
    OD l t d (a + b) fun i => f i * g i :=
  (IsBigO.mul hf hg).congr_right fun i => by ring
theorem OD.congr (hf : OD l t d b f) (h : ∀ᶠ i in l, g i = f i) : OD l t d b g :=
  EventuallyEq.trans_isBigO h hf
theorem OD.of_le (hf : OD l t d b f) (r : ℝ) (h : ∀ᶠ i in l, |g i| ≤ r * |f i|) : OD l t d b g :=
  (IsBigO.of_bound r h).trans hf
theorem OD.weaken (G : Regime l t fun _ => 1) (hf : OD l t d b f) (hab : a ≤ b) :
    OD l t d a f := by
  refine IsBigO.trans hf (IsBigO.of_bound 1 ?_)
  filter_upwards [G.pos, G.mul_le] with i h0 h1
  rw [one_mul] at h1
  rw [one_mul, norm_mul, norm_mul, norm_of_nonneg (pow_nonneg h0.le b),
    norm_of_nonneg (pow_nonneg h0.le a)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one h0.le h1 hab) (norm_nonneg _)

variable {h R Q R' Q' : ι → ℝ} {γn : ℝ}

local notation "O" => Om l t (fun _ => 1) 0
local notation "D" => OD l t d

attribute [local irreducible] Om OD rr pp a1 a2 xx ZZ in
/-- Orders of the ingredients of `K` at one point. -/
theorem point (hγ : 0 < γn) (G : Regime l t fun _ => 1) (h0 : ∀ᶠ i in l, 0 < h i) (oh : O 1 h)
    (oR : O 1 fun i => R i - 1) (oQ : O 1 Q) :
    (∀ᶠ i in l, 0 < xx (h i) (2 * γn * h i) (R i) (Q i) ∧
      xx (h i) (2 * γn * h i) (R i) (Q i) ≤ 1) ∧
    (O 1 fun i => a1 (xx (h i) (2 * γn * h i) (R i) (Q i)) - 1) ∧
    (O 1 fun i => a2 (xx (h i) (2 * γn * h i) (R i) (Q i)) - 1 / 2) ∧
    (O 1 fun i => ZZ (h i) (2 * γn * h i) (R i) (Q i) - 1) ∧
    (O 0 fun i => (ZZ (h i) (2 * γn * h i) (R i) (Q i))⁻¹) ∧
    (∀ᶠ i in l, ZZ (h i) (2 * γn * h i) (R i) (Q i) ≠ 0) ∧
    (O 1 fun i => pp (h i) (Q i)) ∧ (O 1 fun i => NN γn (h i) (R i) (Q i) - 1) := by
  have w : ∀ {f : ι → ℝ} {b d : ℕ}, d ≤ b → O b f → O d f := fun hbd hf => G.weaken hf (by omega)
  have o1 : ∀ r : ℝ, O 0 fun _ => r := Om.const
  have op : O 1 fun i => pp (h i) (Q i) :=
    (oQ.add (oh.smul (1 / 2))).congr (.of_forall fun i => by rw [pp]; ring)
  have or1 : O 1 fun i => rr (h i) (R i) (Q i) - 1 :=
    ((oR.add (w (by norm_num) (oh.mul oQ))).add ((w (by norm_num) (oh.mul oh)).smul (1 / 4))).congr
      (.of_forall fun i => by rw [rr]; ring)
  have or0 : O 0 fun i => rr (h i) (R i) (Q i) :=
    ((w (by norm_num) or1).add (o1 1)).congr (.of_forall fun i => by ring)
  have ox : O 1 fun i => xx (h i) (2 * γn * h i) (R i) (Q i) :=
    ((w (by norm_num) ((oh.mul oh).mul or0)).add (oh.smul (2 * γn))).congr
      (.of_forall fun i => by rw [xx]; ring)
  have rp := G.eventually_le or1 (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2)
  have x1 := G.eventually_le ox (by norm_num) one_pos
  have xs : ∀ᶠ i in l, 0 < xx (h i) (2 * γn * h i) (R i) (Q i) ∧
      xx (h i) (2 * γn * h i) (R i) (Q i) ≤ 1 := by
    filter_upwards [h0, rp, x1] with i a b c
    refine ⟨?_, (le_abs_self _).trans c⟩
    have := (abs_le.mp b).1
    have : 0 < rr (h i) (R i) (Q i) := by linarith
    rw [xx]; positivity
  have sb : ∀ᶠ i in l, _ := xs.mono fun i hi => series_bounds hi.1 hi.2
  have oa1 := ox.of_le 1 (sb.mono fun i hi => hi.2.1)
  have oa2 := ox.of_le 1 (sb.mono fun i hi => hi.2.2)
  have oa1' := ((w (d := 0) (by norm_num) oa1).add (o1 1))
  have oa2' := ((w (d := 0) (by norm_num) oa2).add (o1 (1 / 2)))
  have oC := (ox.mul ox).of_le 1 (sb.mono fun i hi => hi.1)
  have oZ : O 1 fun i => ZZ (h i) (2 * γn * h i) (R i) (Q i) - 1 := by
    refine (((w (by norm_num) oC).add (ox.smul (1 / 2))).sub
      (w (by norm_num) ((oh.mul op).mul oa1'))).congr (.of_forall fun i => ?_)
    rw [ZZ]; ring
  have z1 := G.eventually_le oZ (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨xs, oa1, oa2, oZ, (o1 2).of_le 1 (z1.mono fun i hi => ?_), z1.mono fun i hi => ?_, op, ?_⟩
  · have := (abs_le.mp hi).1
    rw [abs_inv, abs_two, abs_of_pos (by linarith), one_mul]
    exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  · have := (abs_le.mp hi).1
    intro h; linarith
  · refine (((oR.sub (w (by norm_num) (oQ.mul oQ))).mul oa1').add
      (oa1.add ((oa2'.mul op).smul (2 * γn)))).congr (.of_forall fun i => ?_)
    rw [NN]; ring

attribute [local irreducible] Om OD rr pp a1 a2 xx ZZ in
theorem KK_one (hγ : 0 < γn) (G : Regime l t fun _ => 1) (h0 : ∀ᶠ i in l, 0 < h i) (oh : O 1 h)
    (oR : O 1 fun i => R i - 1) (oQ : O 1 Q) : O 1 fun i => KK γn (h i) (R i) (Q i) - 1 := by
  obtain ⟨-, -, -, oZ, oi, nz, -, oN⟩ := point hγ G h0 oh oR oQ
  refine ((oN.sub oZ).mul oi).congr (nz.mono fun i hi => ?_)
  rw [KK]; field_simp; ring

attribute [local irreducible] Om OD rr pp a1 a2 xx ZZ in
theorem KK_diff (hγ : 0 < γn) (G : Regime l t fun _ => 1) (h0 : ∀ᶠ i in l, 0 < h i) (oh : O 1 h)
    (oR : O 1 fun i => R i - 1) (oQ : O 1 Q) (oR' : O 1 fun i => R' i - 1) (oQ' : O 1 Q')
    (u : D 0 fun i => R i - R' i) (v : D 0 fun i => Q i - Q' i) :
    D 1 fun i => KK γn (h i) (R i) (Q i) - KK γn (h i) (R' i) (Q' i) -
      ((R i - R' i) + γn * (Q i - Q' i)) := by
  have w : ∀ {f : ι → ℝ} {b d : ℕ}, d ≤ b → O b f → O d f := fun hbd hf => G.weaken hf (by omega)
  have W : ∀ {f : ι → ℝ} {b a : ℕ}, a ≤ b → D b f → D a f := fun hab hf => hf.weaken G hab
  have o1 : ∀ r : ℝ, O 0 fun _ => r := Om.const
  obtain ⟨xs, oa1, oa2, oZ, oi, nz, op, oN⟩ := point hγ G h0 oh oR oQ
  obtain ⟨xs', oa1', oa2', oZ', oi', nz', op', oN'⟩ := point hγ G h0 oh oR' oQ'
  have dr : D 0 fun i => rr (h i) (R i) (Q i) - rr (h i) (R' i) (Q' i) :=
    (u.add (W (by norm_num) (OD.mul oh v))).congr (.of_forall fun i => by simp only [rr]; ring)
  have dx : D 2 fun i => xx (h i) (2 * γn * h i) (R i) (Q i) -
      xx (h i) (2 * γn * h i) (R' i) (Q' i) :=
    (OD.mul (oh.mul oh) dr).congr (.of_forall fun i => by simp only [xx]; ring)
  have dC := dx.of_le 2 ((xs.and xs').mono fun i hi =>
    (lip_cosh hi.1.1 hi.1.2 hi.2.1 hi.2.2).trans_eq rfl)
  have da1 := dx.of_le 2 ((xs.and xs').mono fun i hi => lip_a1 hi.1.1 hi.1.2 hi.2.1 hi.2.2)
  have da2 := dx.of_le 2 ((xs.and xs').mono fun i hi => lip_a2 hi.1.1 hi.1.2 hi.2.1 hi.2.2)
  have oa0 := (w (d := 0) (by norm_num) oa1).add (o1 1)
  have om' : O 0 fun i => R' i - Q' i ^ 2 :=
    (((w (d := 0) (by norm_num) oR').add (o1 1)).sub (w (by norm_num) (oQ'.mul oQ'))).congr
      (.of_forall fun i => by ring)
  have dN : D 1 fun i => NN γn (h i) (R i) (Q i) - NN γn (h i) (R' i) (Q' i) -
      ((R i - R' i) + γn * (Q i - Q' i)) := by
    have s1 := OD.mul ((oQ.add oQ').mul oa0) v
    have s2 := OD.mul oa1 u
    have s3 := W (a := 1) (by norm_num) (OD.mul om' da1)
    have s4 := W (a := 1) (by norm_num) (OD.mul op da2)
    have s5 := OD.mul oa2' v
    refine ((((s2.sub s1).add s3).add (s4.smul (2 * γn))).add (s5.smul (2 * γn))).congr
      (.of_forall fun i => ?_)
    simp only [NN, pp]; ring
  have dZ : D 1 fun i => ZZ (h i) (2 * γn * h i) (R i) (Q i) -
      ZZ (h i) (2 * γn * h i) (R' i) (Q' i) := by
    have s1 := OD.mul (oh.mul oa0) v
    have s2 := W (a := 1) (by norm_num) (OD.mul (oh.mul op') da1)
    refine (((W (a := 1) (by norm_num) dC).sub s1).sub s2).congr (.of_forall fun i => ?_)
    simp only [ZZ, pp]; ring
  have s1 := OD.mul oi dN
  have s2 := OD.mul (oZ.mul oi) (u.add (v.smul γn))
  have s3 := OD.mul ((((w (d := 0) (by norm_num) oN').add (o1 1)).mul oi).mul oi') dZ
  refine ((s1.sub s2).sub s3).congr ((nz.and nz').mono fun i hi => ?_)
  have a := hi.1
  have b := hi.2
  simp only [KK]; field_simp; ring

end diff

/-- The two order statements with explicit quantifiers. -/
theorem KK_bounds {γn : ℝ} (hγ : 0 < γn) : ∃ t0, 0 < t0 ∧ t0 ≤ 1 ∧ ∃ C, 0 ≤ C ∧
    ∀ t h R Q R' Q' : ℝ, 0 < t → t ≤ t0 → 0 < h → h ≤ t → |R - 1| ≤ t → |Q| ≤ t → |R' - 1| ≤ t →
      |Q'| ≤ t → |KK γn h R Q - 1| ≤ C * t ∧
      |KK γn h R Q - KK γn h R' Q' - ((R - R') + γn * (Q - Q'))| ≤
        C * t * (|R - R'| + |Q - Q'|) := by
  let S : Set (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) := {x | 0 < x.2.1 ∧ x.2.1 ≤ x.1 ∧ |x.2.2.1 - 1| ≤ x.1 ∧
    |x.2.2.2.1| ≤ x.1 ∧ |x.2.2.2.2.1 - 1| ≤ x.1 ∧ |x.2.2.2.2.2| ≤ x.1}
  obtain ⟨l, hl⟩ : ∃ l : Filter (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ), l = comap Prod.fst (𝓝[>] 0) ⊓ 𝓟 S :=
    ⟨_, rfl⟩
  have hS : ∀ᶠ x in l, x ∈ S := by rw [hl]; exact mem_inf_of_right (mem_principal_self _)
  have hT : Tendsto (Prod.fst : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) l (𝓝[>] 0) := by
    rw [hl]; exact tendsto_comap.mono_left inf_le_left
  have hT0 := hT.mono_right nhdsWithin_le_nhds
  have G : Regime l (fun x => x.1) (fun _ => 1) :=
    ⟨hT0, hT.eventually self_mem_nhdsWithin, .of_forall fun _ => le_rfl,
      (hT0.eventually (gt_mem_nhds one_pos)).mono fun x hx => by rw [one_mul]; exact hx.le⟩
  have ot : Om l (fun x => x.1) (fun _ => 1) 0 1 (fun x : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ => x.1) :=
    (Regime.pow 1).congr (.of_forall fun i => by ring)
  have mk : ∀ f : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ, (∀ᶠ x in l, |f x| ≤ x.1) →
      Om l (fun x => x.1) (fun _ => 1) 0 1 f := fun f hf =>
    ot.of_le 1 (hf.mono fun x hx => by rw [one_mul]; exact hx.trans (le_abs_self _))
  have oh := mk (fun x => x.2.1) (hS.mono fun x h => by rw [abs_of_pos h.1]; exact h.2.1)
  have oR := mk (fun x => x.2.2.1 - 1) (hS.mono fun x h => h.2.2.1)
  have oQ := mk (fun x => x.2.2.2.1) (hS.mono fun x h => h.2.2.2.1)
  have oR' := mk (fun x => x.2.2.2.2.1 - 1) (hS.mono fun x h => h.2.2.2.2.1)
  have oQ' := mk (fun x => x.2.2.2.2.2) (hS.mono fun x h => h.2.2.2.2.2)
  let d : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ := fun x => |x.2.2.1 - x.2.2.2.2.1| + |x.2.2.2.1 - x.2.2.2.2.2|
  have d0 : ∀ x, 0 ≤ d x := fun x => by positivity
  have u : OD l (fun x => x.1) d 0 fun x => x.2.2.1 - x.2.2.2.2.1 :=
    IsBigO.of_bound 1 (.of_forall fun x => by
      rw [one_mul, pow_zero, one_mul, norm_of_nonneg (d0 x), norm_eq_abs]
      exact le_add_of_nonneg_right (abs_nonneg _))
  have v : OD l (fun x => x.1) d 0 fun x => x.2.2.2.1 - x.2.2.2.2.2 :=
    IsBigO.of_bound 1 (.of_forall fun x => by
      rw [one_mul, pow_zero, one_mul, norm_of_nonneg (d0 x), norm_eq_abs]
      exact le_add_of_nonneg_left (abs_nonneg _))
  have h0 : ∀ᶠ x in l, 0 < x.2.1 := hS.mono fun x h => h.1
  obtain ⟨C1, p1, b1⟩ := (KK_one hγ G h0 oh oR oQ).bound G
  obtain ⟨C2, b2⟩ := IsBigO.bound (KK_diff hγ G h0 oh oR oQ oR' oQ' u v)
  have key := b1.and b2
  rw [hl, eventually_inf_principal, eventually_comap] at key
  obtain ⟨w, hw, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).mp key
  have hw : 0 < w := hw
  refine ⟨min (w / 2) 1, by positivity, min_le_right _ _, C1 + |C2|, by positivity,
    fun t h R Q R' Q' t0 t1 a0 a1 a2 a3 a4 a5 => ?_⟩
  obtain ⟨g1, g2⟩ := hsub ⟨t0, by linarith [min_le_left (w / 2) 1]⟩ (t, h, R, Q, R', Q') rfl
    ⟨a0, a1, a2, a3, a4, a5⟩
  simp only [one_pow, one_mul, pow_one] at g1 g2
  have e : 0 ≤ |R - R'| + |Q - Q'| := by positivity
  rw [norm_eq_abs, norm_of_nonneg (mul_nonneg t0.le e)] at g2
  refine ⟨g1.trans (by gcongr; linarith [abs_nonneg C2]), g2.trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith [le_abs_self C2]) (mul_nonneg t0.le e)

/-- `‖(a, b)‖_E²`. -/
noncomputable def qE (γ a b : ℝ) : ℝ := (γ / 4 + 3 / (4 * γ)) * a ^ 2 + a * b + 3 / (2 * γ) * b ^ 2

noncomputable def lam (γ : ℝ) : ℝ := (γ / 4 + 3 / (4 * γ)) + 3 / (2 * γ) + 1

theorem qE_le {γ : ℝ} (hγ : 0 < γ) (a b : ℝ) : qE γ a b ≤ lam γ * (a ^ 2 + b ^ 2) := by
  have h1 : 0 ≤ γ / 4 + 3 / (4 * γ) := by positivity
  have h2 : 0 ≤ 3 / (2 * γ) := by positivity
  simp only [qE, lam]
  nlinarith [sq_nonneg (a - b), mul_nonneg h1 (sq_nonneg b), mul_nonneg h2 (sq_nonneg a)]

/-- One step of size `h` along the linear field, perturbed by `η`. -/
theorem energy_step {γ h k u v η₁ η₂ : ℝ} (hγ : 0 < γ) (h0 : 0 ≤ h) (k0 : 0 ≤ k) (k1 : k ≤ 1)
    (b1 : |η₁| ≤ k * (|u| + |v|)) (b2 : |η₂| ≤ k * (|u| + |v|)) :
    qE γ (u + h * (2 * v + η₁)) (v + h * (-u - γ * v + η₂)) ≤ qE γ u v - h * (u ^ 2 + v ^ 2) +
      h * (4 * lam γ * k + 2 * lam γ * (2 * (γ + 4) ^ 2) * h) * (u ^ 2 + v ^ 2) := by
  have a1 : 0 < γ / 4 + 3 / (4 * γ) := by positivity
  have a2 : 0 < 3 / (2 * γ) := by positivity
  have e1 : 4 * (γ / 4 + 3 / (4 * γ)) = γ + 2 * (3 / (2 * γ)) := by field_simp
  have e2 : 3 / (2 * γ) * γ = 3 / 2 := by field_simp
  have L : lam γ = (γ / 4 + 3 / (4 * γ)) + 3 / (2 * γ) + 1 := rfl
  have hq := qE_le hγ (2 * v + η₁) (-u - γ * v + η₂)
  have id : qE γ (u + h * (2 * v + η₁)) (v + h * (-u - γ * v + η₂)) = qE γ u v -
      h * (u ^ 2 + v ^ 2) + h * (2 * (γ / 4 + 3 / (4 * γ)) * (u * η₁) + u * η₂ + v * η₁ +
        2 * (3 / (2 * γ)) * (v * η₂)) + h ^ 2 * qE γ (2 * v + η₁) (-u - γ * v + η₂) := by
    simp only [qE]
    linear_combination h * u * v * e1 - 2 * h * v ^ 2 * e2
  generalize γ / 4 + 3 / (4 * γ) = α at *
  generalize 3 / (2 * γ) = β at *
  rw [id]
  have u0 := abs_nonneg u
  have v0 := abs_nonneg v
  have s2 : (|u| + |v|) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := by
    rw [← sq_abs u, ← sq_abs v]; nlinarith [sq_nonneg (|u| - |v|)]
  obtain ⟨s, hs⟩ : ∃ s, s = |u| + |v| := ⟨_, rfl⟩
  rw [← hs] at b1 b2 s2
  have s0 : 0 ≤ s := by rw [hs]; positivity
  have pr : ∀ x y, |x| ≤ s → |y| ≤ k * s → x * y ≤ k * s ^ 2 := fun x y hx hy =>
    calc x * y ≤ |x| * |y| := by rw [← abs_mul]; exact le_abs_self _
      _ ≤ s * (k * s) := mul_le_mul hx hy (abs_nonneg _) s0
      _ = _ := by ring
  have us : |u| ≤ s := by linarith
  have vs : |v| ≤ s := by linarith
  have c1 := mul_le_mul_of_nonneg_left (pr u η₁ us b1) (by positivity : 0 ≤ 2 * α)
  have c2 := pr u η₂ us b2
  have c3 := pr v η₁ vs b1
  have c4 := mul_le_mul_of_nonneg_left (pr v η₂ vs b2) (by positivity : 0 ≤ 2 * β)
  have ks : k * s ≤ s := by nlinarith
  have t1 : |2 * v + η₁| ≤ (γ + 4) * s := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_two]; nlinarith [mul_nonneg hγ.le s0]
  have t2 : |-u - γ * v + η₂| ≤ (γ + 4) * s := by
    refine (abs_add_le _ _).trans (le_trans (add_le_add (abs_sub _ _) le_rfl) ?_)
    rw [abs_neg, abs_mul, abs_of_pos hγ]
    nlinarith [mul_le_mul_of_nonneg_left vs hγ.le]
  have q1 := pow_le_pow_left₀ (abs_nonneg _) t1 2
  have q2 := pow_le_pow_left₀ (abs_nonneg _) t2 2
  rw [sq_abs] at q1 q2
  have l0 : 0 < lam γ := by rw [L]; positivity
  have w1 : 2 * α * (u * η₁) + u * η₂ + v * η₁ + 2 * β * (v * η₂) ≤
      4 * lam γ * k * (u ^ 2 + v ^ 2) := by
    have := mul_le_mul_of_nonneg_left s2 (by positivity : 0 ≤ 2 * lam γ * k)
    rw [L] at this ⊢; linarith
  have w2 : qE γ (2 * v + η₁) (-u - γ * v + η₂) ≤
      2 * lam γ * (2 * (γ + 4) ^ 2) * (u ^ 2 + v ^ 2) := by
    have h1 : (2 * v + η₁) ^ 2 + (-u - γ * v + η₂) ^ 2 ≤ 2 * (γ + 4) ^ 2 * s ^ 2 := by linarith
    have h2 := mul_le_mul_of_nonneg_left s2 (by positivity : 0 ≤ 2 * (γ + 4) ^ 2)
    have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) l0.le
    linarith
  have := mul_le_mul_of_nonneg_left w1 h0
  have := mul_le_mul_of_nonneg_left w2 (sq_nonneg h)
  linarith

/-- `lem:apx-local`: a fixed point `(R_σ, 0)` with `|R_σ - 1| ≤ C h`, and contraction of `‖·‖_E²` by
`1 - c h` on a box around `(1, 0)` that does not depend on `h`. -/
theorem local_contraction {γn γr : ℝ} (hγ : 0 < γn) (hr : 0 ≤ γr) :
    ∃ r, 0 < r ∧ ∃ h6, 0 < h6 ∧ ∃ c, 0 < c ∧ ∃ C, 0 ≤ C ∧ ∀ h, 0 < h → h ≤ h6 →
      (∃ Rs, |Rs - 1| ≤ C * h ∧ F1 h (2 * γn * h) Rs 0 = Rs ∧
        F2 h (2 * γn * h) (1 - γr * h) Rs 0 = 0) ∧
      ∀ R Q R' Q' : ℝ, |R - 1| ≤ r → |Q| ≤ r → |R' - 1| ≤ r → |Q'| ≤ r →
        qE (γn + γr) (F1 h (2 * γn * h) R Q - F1 h (2 * γn * h) R' Q')
          (F2 h (2 * γn * h) (1 - γr * h) R Q - F2 h (2 * γn * h) (1 - γr * h) R' Q') ≤
          (1 - c * h) * qE (γn + γr) (R - R') (Q - Q') := by
  obtain ⟨t0, t0p, t01, C, C0, key⟩ := KK_bounds hγ
  have hg : 0 < γn + γr := by linarith
  have l0 : 0 < lam (γn + γr) := by unfold lam; positivity
  obtain ⟨B, hB⟩ : ∃ B, B = C + (1 + γr) * (1 + γn + C) := ⟨_, rfl⟩
  have B0 : 0 < B := by rw [hB]; positivity
  obtain ⟨M, hM⟩ : ∃ M, M = 4 * lam (γn + γr) * B +
      2 * lam (γn + γr) * (2 * (γn + γr + 4) ^ 2) := ⟨_, rfl⟩
  have M0 : 0 < M := by rw [hM]; positivity
  obtain ⟨r, r0, r1, r2, r3⟩ : ∃ r, 0 < r ∧ r ≤ t0 ∧ B * r ≤ 1 ∧ M * r ≤ 1 / 2 := by
    refine ⟨min t0 (min (1 / B) (1 / (2 * M))), by positivity, min_le_left _ _, ?_, ?_⟩
    · calc B * _ ≤ B * (1 / B) := by gcongr; exact (min_le_right _ _).trans (min_le_left _ _)
        _ = 1 := by field_simp
    · calc M * _ ≤ M * (1 / (2 * M)) := by
            gcongr; exact (min_le_right _ _).trans (min_le_right _ _)
        _ = 1 / 2 := by field_simp
  obtain ⟨h6, h60, h61, h62⟩ : ∃ h6, 0 < h6 ∧ (2 * C + 1) * h6 ≤ r ∧
      C * ((2 * C + 1) * h6) ≤ 1 / 2 := by
    refine ⟨min (r / (2 * C + 1)) (1 / (2 * (C + 1) * (2 * C + 1))), by positivity, ?_, ?_⟩
    · calc (2 * C + 1) * _ ≤ (2 * C + 1) * (r / (2 * C + 1)) := by gcongr; exact min_le_left _ _
        _ = r := by field_simp
    · calc C * ((2 * C + 1) * _) ≤ C * ((2 * C + 1) * (1 / (2 * (C + 1) * (2 * C + 1)))) := by
            gcongr; exact min_le_right _ _
        _ = C / (C + 1) * (1 / 2) := by field_simp
        _ ≤ 1 * (1 / 2) := by gcongr; rw [div_le_one (by positivity)]; linarith
        _ = 1 / 2 := one_mul _
  refine ⟨r, r0, h6, h60, 1 / (2 * lam (γn + γr)), by positivity, 2 * C + 1, by positivity,
    fun h h0 hh => ⟨?_, ?_⟩⟩
  · obtain ⟨s, hs⟩ : ∃ s, s = (2 * C + 1) * h := ⟨_, rfl⟩
    have hsh : h ≤ s := by rw [hs]; nlinarith [mul_nonneg C0 h0.le]
    have s0 : 0 < s := h0.trans_le hsh
    have sr : s ≤ r := by rw [hs]; exact (by gcongr : _ ≤ (2 * C + 1) * h6).trans h61
    have sC : C * s ≤ 1 / 2 := by
      rw [hs]; exact (by gcongr : _ ≤ C * ((2 * C + 1) * h6)).trans h62
    have K1 := abs_le.mp (key h h 1 0 1 0 h0 (hsh.trans (sr.trans r1)) h0 le_rfl (by simpa using h0.le)
      (by simpa using h0.le) (by simpa using h0.le) (by simpa using h0.le)).1
    have dif : ∀ R R', |R - 1| ≤ s → |R' - 1| ≤ s →
        |KK γn h R 0 - KK γn h R' 0 - (R - R')| ≤ 1 / 2 * |R - R'| := fun R R' a b => by
      have := (key s h R 0 R' 0 s0 (sr.trans r1) h0 hsh a (by simpa using s0.le) b
        (by simpa using s0.le)).2
      simp only [sub_self, mul_zero, add_zero, abs_zero] at this
      exact this.trans (by gcongr)
    have cont : ContinuousOn (fun R => KK γn h R 0) (Set.Icc (1 - s) (1 + s)) := by
      refine (LipschitzOnWith.of_dist_le_mul (K := 2) fun R a R' b => ?_).continuousOn
      have := dif R R' (abs_le.mpr ⟨by linarith [a.1], by linarith [a.2]⟩)
        (abs_le.mpr ⟨by linarith [b.1], by linarith [b.2]⟩)
      rw [dist_eq, dist_eq]
      have t := abs_add_le (KK γn h R 0 - KK γn h R' 0 - (R - R')) (R - R')
      rw [sub_add_cancel] at t
      have := abs_nonneg (R - R')
      push_cast; linarith
    have up := abs_le.mp (dif (1 + s) 1 (by simp [abs_of_pos s0]) (by simpa using s0.le))
    have dn := abs_le.mp (dif (1 - s) 1 (by simp [abs_of_pos s0]) (by simpa using s0.le))
    rw [show 1 + s - 1 = s by ring, abs_of_pos s0] at up
    rw [show 1 - s - 1 = -s by ring, abs_neg, abs_of_pos s0] at dn
    have hsC : 2 * (C * h) ≤ s := by rw [hs]; linarith
    obtain ⟨Rs, hRs, e⟩ := intermediate_value_Icc (by linarith : 1 - s ≤ 1 + s) cont
      (show (1 : ℝ) ∈ _ from ⟨by linarith [dn.2, K1.2], by linarith [up.1, K1.1]⟩)
    have e : KK γn h Rs 0 = 1 := e
    refine ⟨Rs, ?_, by rw [F1_eq, e]; ring, by rw [F2_eq, e]; ring⟩
    rw [← hs, abs_le]; constructor <;> linarith [hRs.1, hRs.2]
  · intro R Q R' Q' a b a' b'
    have hhr : h ≤ r := by nlinarith [mul_nonneg C0 h60.le]
    -- shrink the scale to `r`
    have K := (key r h R Q R' Q' r0 r1 h0 hhr a b a' b').2
    obtain ⟨u, hu⟩ : ∃ u, u = R - R' := ⟨_, rfl⟩
    obtain ⟨v, hv⟩ : ∃ v, v = Q - Q' := ⟨_, rfl⟩
    obtain ⟨η, hη⟩ : ∃ η, η = KK γn h R Q - KK γn h R' Q' - (u + γn * v) := ⟨_, rfl⟩
    rw [← hu, ← hv, ← hη] at K
    obtain ⟨s, hs⟩ : ∃ s, s = |u| + |v| := ⟨_, rfl⟩
    rw [← hs] at K
    have s0 : 0 ≤ s := by rw [hs]; positivity
    have us : |u| ≤ s := by linarith [abs_nonneg v]
    have vs : |v| ≤ s := by linarith [abs_nonneg u]
    have dK : |u + γn * v + η| ≤ (1 + γn + C) * s := by
      refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) K).trans ?_)
      rw [abs_mul, abs_of_pos hγ]
      have h1 := mul_le_mul_of_nonneg_left vs hγ.le
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (r1.trans t01) C0) s0
      linarith
    have A0 : 0 ≤ (1 + γn + C) * s := by positivity
    have b1 : |-(h * (u + γn * v + η))| ≤ B * r * (|u| + |v|) := by
      rw [abs_neg, abs_mul, abs_of_pos h0, ← hs]
      have h1 := mul_le_mul hhr dK (abs_nonneg _) r0.le
      have h2 : 0 ≤ (C + γr * (1 + γn + C)) * r * s := by positivity
      rw [hB]; linarith
    have b2 : |-η + γr * (h * (u + γn * v + η))| ≤ B * r * (|u| + |v|) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg, abs_mul, abs_mul, abs_of_pos h0, abs_of_nonneg hr, ← hs]
      have h1 := mul_le_mul_of_nonneg_left (mul_le_mul hhr dK (abs_nonneg _) r0.le) hr
      have h2 : 0 ≤ (1 + γn + C) * r * s := by positivity
      rw [hB]; linarith
    have E := energy_step hg h0.le (by positivity : 0 ≤ B * r) r2 b1 b2
    have hq := qE_le hg u v
    have e1 : F1 h (2 * γn * h) R Q - F1 h (2 * γn * h) R' Q' =
        u + h * (2 * v + -(h * (u + γn * v + η))) := by
      rw [F1_eq, F1_eq, hη, hu, hv]; ring
    have e2 : F2 h (2 * γn * h) (1 - γr * h) R Q - F2 h (2 * γn * h) (1 - γr * h) R' Q' =
        v + h * (-u - (γn + γr) * v + (-η + γr * (h * (u + γn * v + η)))) := by
      rw [F2_eq, F2_eq, hη, hu, hv]; ring
    rw [e1, e2, ← hu, ← hv]
    refine E.trans ?_
    have n0 : 0 ≤ u ^ 2 + v ^ 2 := by positivity
    have small : 4 * lam (γn + γr) * (B * r) + 2 * lam (γn + γr) * (2 * (γn + γr + 4) ^ 2) * h ≤
        1 / 2 := by
      have := mul_le_mul_of_nonneg_left hhr
        (by positivity : 0 ≤ 2 * lam (γn + γr) * (2 * (γn + γr + 4) ^ 2))
      rw [hM] at r3; linarith
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left small h0.le) n0
    have h2 : 1 / (2 * lam (γn + γr)) * h * qE (γn + γr) u v ≤ h / 2 * (u ^ 2 + v ^ 2) := by
      calc _ ≤ 1 / (2 * lam (γn + γr)) * h * (lam (γn + γr) * (u ^ 2 + v ^ 2)) := by gcongr
        _ = _ := by field_simp
    linarith

end RTS.LocalContraction
