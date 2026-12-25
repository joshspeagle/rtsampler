import RTS.Concentration.FullRefreshes.CycleLargeRadius
import RTS.Concentration.LimitMap.AdaptedDistance

/-!
# Drift of the Lyapunov function over one refreshed cycle (paper: `ass:C`(ii) with full refreshes)

On a bounded region the limit map without friction refresh moves `v = (R-1)² + Q²` by at most `C h v + C h²` and raises
`𝓗 = R - log (R - Q²)` by at most `C h²`. A full refresh sets `Q = 0`. Over a cycle with `ϑ₀ ≤ K h ≤ ϑ₁` the value of `𝓗` at the
refreshed endpoint decreases by a multiple of `min (1, (R-1)²)`, up to `C h`.
-/

open Real Filter Topology

namespace RTS.CoordCycleDrift

open LyapunovStep LocalContraction

section orders

variable {ι : Type*} {l : Filter ι} {h R Q : ι → ℝ} {γn R5 : ℝ}

local notation "O" => Om l h (fun _ => 1) 0

attribute [local irreducible] Om rr pp a1 a2 xx ZZ in
/-- `K = R - Q² + γₙ Q + O(h)` for `R ≤ R₅`. -/
theorem KK_order (hγ : 0 < γn) (G : Regime l h fun _ => 1) (hm : ∀ᶠ i in l, 0 < R i - Q i ^ 2) (hR : ∀ᶠ i in l, R i ≤ R5) :
    O 1 fun i => KK γn (h i) (R i) (Q i) - (R i - Q i ^ 2 + γn * Q i) := by
  have w : ∀ {f : ι → ℝ} {b d : ℕ}, d ≤ b → O b f → O d f := fun hbd hf => G.weaken hf (by omega)
  have oh : O 1 h := (Regime.pow 1).congr (.of_forall fun i => by ring)
  have o1 : ∀ r : ℝ, O 0 fun _ => r := Om.const
  have oR : O 0 R := (o1 R5).of_le 1 (by
    filter_upwards [hm, hR] with i a b
    have : 0 < R i := by nlinarith [sq_nonneg (Q i)]
    rw [one_mul, abs_of_pos this]; exact b.trans (le_abs_self _))
  have oQ : O 0 Q := (o1 (R5 + 1)).of_le 1 (by
    filter_upwards [hm, hR] with i a b
    rw [one_mul]
    refine le_trans ?_ (le_abs_self _)
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (Q i - 1), sq_nonneg (Q i + 1)])
  have opQ : O 1 fun i => pp (h i) (Q i) - Q i := (oh.smul (1 / 2)).congr (.of_forall fun i => by simp only [pp]; ring)
  have op : O 0 fun i => pp (h i) (Q i) := ((w (by norm_num) opQ).add oQ).congr (.of_forall fun i => by ring)
  have or' : O 0 fun i => rr (h i) (R i) (Q i) :=
    (((w (by norm_num) (oh.mul oQ)).add (w (by norm_num) ((oh.mul oh).smul (1 / 4)))).add oR).congr
      (.of_forall fun i => by simp only [rr]; ring)
  have om : O 0 fun i => R i - Q i ^ 2 := (oR.sub (oQ.mul oQ)).congr (.of_forall fun i => by ring)
  have ox : O 1 fun i => xx (h i) (2 * γn * h i) (R i) (Q i) :=
    ((w (by norm_num) ((oh.mul oh).mul or')).add (oh.smul (2 * γn))).congr (.of_forall fun i => by simp only [xx]; ring)
  have xs : ∀ᶠ i in l, 0 < xx (h i) (2 * γn * h i) (R i) (Q i) ∧ xx (h i) (2 * γn * h i) (R i) (Q i) ≤ 1 := by
    filter_upwards [G.pos, hm, G.eventually_le ox (by norm_num) one_pos] with i a b c
    exact ⟨xx_pos a (by positivity) b, (le_abs_self _).trans c⟩
  have sb : ∀ᶠ i in l, _ := xs.mono fun i hi => series_bounds hi.1 hi.2
  have oa1 := ox.of_le 1 (sb.mono fun i hi => hi.2.1)
  have oa2 := ox.of_le 1 (sb.mono fun i hi => hi.2.2)
  have oa1' := ((w (d := 0) (by norm_num) oa1).add (o1 1))
  have oC := (ox.mul ox).of_le 1 (sb.mono fun i hi => hi.1)
  have oZ : O 1 fun i => ZZ (h i) (2 * γn * h i) (R i) (Q i) - 1 := by
    refine (((w (by norm_num) oC).add (ox.smul (1 / 2))).sub ((oh.mul op).mul oa1')).congr (.of_forall fun i => ?_)
    simp only [ZZ]; ring
  have z1 := G.eventually_le oZ (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2)
  have oi : O 0 fun i => (ZZ (h i) (2 * γn * h i) (R i) (Q i))⁻¹ := (o1 2).of_le 1 (z1.mono fun i hi => by
    have := (abs_le.mp hi).1
    rw [abs_inv, abs_two, abs_of_pos (by linarith), one_mul]
    exact inv_le_of_inv_le₀ (by norm_num) (by linarith))
  have oK : O 0 fun i => R i - Q i ^ 2 + γn * Q i := om.add (oQ.smul γn)
  have oN : O 1 fun i => NN γn (h i) (R i) (Q i) - (R i - Q i ^ 2 + γn * Q i) := by
    refine (((om.mul oa1).add ((oa2.mul op).smul (2 * γn))).add (opQ.smul γn)).congr (.of_forall fun i => ?_)
    simp only [NN]; ring
  refine ((oN.mul oi).sub ((oK.mul oZ).mul oi)).congr (z1.mono fun i hi => ?_)
  have : ZZ (h i) (2 * γn * h i) (R i) (Q i) ≠ 0 := by have := (abs_le.mp hi).1; intro h; linarith
  simp only [KK]; field_simp; ring

end orders

attribute [local irreducible] Om rr pp a1 a2 xx ZZ ee F1 F2 GG bb HH Ph dPh mn VV KK in
/-- Uniform bounds for one step of the limit map with `R ≤ R₅`. -/
theorem region {γn : ℝ} (hγ : 0 < γn) (R5 : ℝ) : ∃ u, 0 < u ∧ u ≤ 1 ∧ ∃ C, 0 ≤ C ∧ ∀ h R Q : ℝ, 0 < h → h ≤ u →
    0 < R - Q ^ 2 → R ≤ R5 → |KK γn h R Q - (R - Q ^ 2 + γn * Q)| ≤ C * h ∧
      HH (F1 h (2 * γn * h) R Q) (F2 h (2 * γn * h) 1 R Q) - HH R Q ≤ C * h ^ 2 := by
  obtain ⟨l, hl⟩ : ∃ l : Filter (ℝ × ℝ × ℝ), l = comap Prod.fst (𝓝[>] 0) ⊓
    𝓟 {x | 0 < x.2.1 - x.2.2 ^ 2 ∧ x.2.1 ≤ R5} := ⟨_, rfl⟩
  have hS : ∀ᶠ x : ℝ × ℝ × ℝ in l, 0 < x.2.1 - x.2.2 ^ 2 ∧ x.2.1 ≤ R5 := by
    rw [hl]; exact mem_inf_of_right (mem_principal_self _)
  have hT : Tendsto (Prod.fst : ℝ × ℝ × ℝ → ℝ) l (𝓝[>] 0) := by
    rw [hl]; exact tendsto_comap.mono_left inf_le_left
  have hT0 := hT.mono_right nhdsWithin_le_nhds
  have G : Regime l (fun x => x.1) (fun _ => 1) :=
    ⟨hT0, hT.eventually self_mem_nhdsWithin, .of_forall fun _ => le_rfl,
      (hT0.eventually (gt_mem_nhds one_pos)).mono fun x hx => by rw [one_mul]; exact hx.le⟩
  obtain ⟨o1, -, -, -, o5⟩ := expansions (γr := 0) (R5 := R5) hγ G (hS.mono fun x h => h.1) (hS.mono fun x h => h.2)
  have oK := KK_order (R5 := R5) hγ G (hS.mono fun x h => h.1) (hS.mono fun x h => h.2)
  obtain ⟨c1, p1, b1⟩ := o1.bound G
  obtain ⟨c5, p5, b5⟩ := o5.bound G
  obtain ⟨c6, p6, b6⟩ := oK.bound G
  have key : ∀ᶠ x in l, _ := b1.and (b5.and (b6.and (G.eventually_le o5 (by norm_num) (by norm_num : (0 : ℝ) < 1 / 3))))
  rw [hl, eventually_inf_principal, eventually_comap] at key
  obtain ⟨u, hu, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).mp key
  have hu : 0 < u := hu
  refine ⟨min (u / 2) 1, by positivity, min_le_right _ _, c6 + c1 + 2 * γn * c5 + 8 * γn ^ 2, by positivity,
    fun h R Q h0 h1 hm hR => ?_⟩
  obtain ⟨g1, g5, g6, gG⟩ := hsub ⟨h0, by linarith [h1.trans (min_le_left _ _)]⟩ (h, R, Q) rfl ⟨hm, hR⟩
  simp only [one_pow, one_mul, pow_one] at g1 g5 g6 gG
  have t1 : 0 ≤ (c1 + 2 * γn * c5 + 8 * γn ^ 2) * h := by positivity
  refine ⟨g6.trans (by linarith), ?_⟩
  have s0 : 0 ≤ 2 * γn * h := by positivity
  have id := lyapunov_identity h0 s0 hm (ρ := 1) (by norm_num)
  have r0 := rr_pos (h := h) hm
  have b0 : 0 ≤ bb h (2 * γn * h) R Q := by unfold bb GG; positivity
  rw [id]
  have z : log (1 + (1 - (1 : ℝ) ^ 2) * (ee h (2 * γn * h) R Q + h / 2) ^ 2 / (rr h R Q - ee h (2 * γn * h) R Q ^ 2)) = 0 := by
    simp
  rw [z, sub_zero]
  have gl := (abs_le.mp gG).1
  have gu := (abs_le.mp gG).2
  have g5l := (abs_le.mp g5).1
  have g1u := (abs_le.mp g1).2
  obtain ⟨g, hg⟩ : ∃ g, g = GG h (2 * γn * h) R Q := ⟨_, rfl⟩
  rw [← hg] at gl gu g5l
  obtain ⟨a, ha⟩ : ∃ a, a = 2 * γn * h * g := ⟨_, rfl⟩
  have g0 : 0 ≤ g := by linarith
  have a0 : 0 ≤ a := by rw [ha]; positivity
  have le : a ≤ bb h (2 * γn * h) R Q := by
    rw [bb, ← hg, le_div_iff₀ hm, ha]
    have := rr_sub h R Q
    nlinarith [mul_nonneg (mul_nonneg s0 g0) (sq_nonneg (pp h Q))]
  have lb : a - a ^ 2 / 2 ≤ log (1 + bb h (2 * γn * h) R Q) := by
    refine le_trans ?_ ((le_log_one_add_of_nonneg a0).trans (log_le_log (by linarith) (by linarith)))
    rw [le_div_iff₀ (by linarith)]; nlinarith [mul_nonneg a0 (sq_nonneg a)]
  have q4 : 2 * γn * h - 2 * γn * c5 * h ^ 2 ≤ a := by
    rw [ha]; nlinarith [mul_le_mul_of_nonneg_left (by linarith : 1 - c5 * h ≤ g) s0]
  have q5 : a ^ 2 ≤ 16 * γn ^ 2 * h ^ 2 := by
    have : a ≤ 4 * γn * h := by rw [ha]; nlinarith [mul_pos hγ h0]
    have := pow_le_pow_left₀ a0 this 2
    nlinarith
  have t2 : 0 ≤ c6 * h ^ 2 := by positivity
  nlinarith

end RTS.CoordCycleDrift
