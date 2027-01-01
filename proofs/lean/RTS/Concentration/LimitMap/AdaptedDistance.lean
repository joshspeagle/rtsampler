import RTS.Concentration.LimitMap.LimitMapFixedPoint
import RTS.Concentration.LimitMap.RefreshFactor

/-!
# A distance to the fixed point that shrinks in one step (paper: `pf:concentration`)
-/

open Real Set Finset

namespace RTS.AdaptedDistance

open LyapunovStep NoisyStep LimitMap LocalContraction Attraction

section abstract
variable {E : Type*} [PseudoMetricSpace E]

/-- `∑_{k<n} r^k d(F^k z, c)` with `r^n = 2`. -/
noncomputable def VA (F : E → E) (c : E) (n : ℕ) (z : E) : ℝ :=
  ∑ k ∈ range n, ((2 : ℝ) ^ (1 / (n : ℝ))) ^ k * dist (F^[k] z) c

variable {F : E → E} {c : E} {n : ℕ}

theorem VA_nonneg (z : E) : 0 ≤ VA F c n z := by unfold VA; positivity

theorem dist_le_VA (hn : n ≠ 0) (z : E) : dist z c ≤ VA F c n z := by
  have := single_le_sum (f := fun k => ((2 : ℝ) ^ (1 / (n : ℝ))) ^ k * dist (F^[k] z) c)
    (fun k _ => by positivity) (mem_range.mpr (Nat.pos_of_ne_zero hn))
  simpa [VA] using this

theorem VA_step (hn : n ≠ 0) {z : E} (h : dist (F^[n] z) c ≤ 2⁻¹ * dist z c) :
    VA F c n (F z) ≤ ((2 : ℝ) ^ (1 / (n : ℝ)))⁻¹ * VA F c n z := by
  have rn : ((2 : ℝ) ^ (1 / (n : ℝ))) ^ n = 2 := by
    rw [← rpow_natCast, ← rpow_mul (by norm_num), one_div_mul_cancel (by exact_mod_cast hn),
      rpow_one]
  have r0 : 0 < (2 : ℝ) ^ (1 / (n : ℝ)) := by positivity
  unfold VA
  generalize (2 : ℝ) ^ (1 / (n : ℝ)) = r at *
  rw [inv_mul_eq_div, le_div_iff₀ r0, sum_mul]
  have e : ∀ k, r ^ k * dist (F^[k] (F z)) c * r = r ^ (k + 1) * dist (F^[k + 1] z) c := by
    intro k; rw [Function.iterate_succ_apply]; ring
  simp only [e]
  have s1 := sum_range_succ (fun k => r ^ k * dist (F^[k] z) c) n
  have s2 := sum_range_succ' (fun k => r ^ k * dist (F^[k] z) c) n
  rw [s1] at s2
  simp only [pow_zero, one_mul, Function.iterate_zero, id] at s2
  rw [rn] at s2
  linarith

theorem rate_lt (hn : n ≠ 0) : ((2 : ℝ) ^ (1 / (n : ℝ)))⁻¹ < 1 :=
  inv_lt_one_of_one_lt₀ (one_lt_rpow (by norm_num) (by positivity))

end abstract

/-- `X_M`. -/
def XM (M : ℝ) : Set (ℝ × ℝ) := {z | z.2 ^ 2 ≤ z.1 ∧ z.1 ≤ M}

theorem XM_closed (M : ℝ) : IsClosed (XM M) :=
  IsClosed.inter (isClosed_le (f := fun z : ℝ × ℝ => z.2 ^ 2) (g := fun z => z.1) (by fun_prop)
    (by fun_prop)) (isClosed_le (f := fun z : ℝ × ℝ => z.1) (g := fun _ => M) (by fun_prop)
    (by fun_prop))

theorem XM_compact (M : ℝ) : IsCompact (XM M) := by
  refine (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc 0 M ×ˢ Icc (-√M) √M)).of_isClosed_subset
    (XM_closed M) ?_
  rintro z ⟨h1, h2⟩
  exact ⟨⟨(sq_nonneg _).trans h1, h2⟩, abs_le.mp (abs_le_sqrt (h1.trans h2))⟩

theorem XM_convex (M : ℝ) : Convex ℝ (XM M) := by
  rintro x ⟨x1, x2⟩ y ⟨y1, y2⟩ a b ha hb hab
  refine ⟨?_, ?_⟩ <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  · have : (a * x.2 + b * y.2) ^ 2 = a * x.2 ^ 2 + b * y.2 ^ 2 - a * b * (x.2 - y.2) ^ 2 := by
      obtain rfl : b = 1 - a := by linarith
      ring
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x.2 - y.2)),
      mul_le_mul_of_nonneg_left x1 ha, mul_le_mul_of_nonneg_left y1 hb]
  · nlinarith [mul_le_mul_of_nonneg_left x2 ha, mul_le_mul_of_nonneg_left y2 hb]

section Fl
variable {h σ T : ℝ}

theorem iter_mem (h0 : 0 < h) (hσ : 0 < σ) (hT : 0 ≤ T) {z : ℝ × ℝ} (hz : z.2 ^ 2 ≤ z.1) (k : ℕ) :
    ((Fl h σ T)^[k] z).2 ^ 2 ≤ ((Fl h σ T)^[k] z).1 ∧ √((Fl h σ T)^[k] z).1 ≤ √z.1 + k * h := by
  induction k with
  | zero => simpa using hz
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨Fl_mem h0 hσ hT ih.1, (Fl_radius h0 hσ ih.1).trans ?_⟩
    push_cast; linarith [ih.2]

theorem Fl_XM (h0 : 0 < h) (hσ : 0 < σ) (hT : 0 ≤ T) {M : ℝ} (z : ℝ × ℝ) (hz : z ∈ XM M) :
    Fl h σ T z ∈ XM ((√M + h) ^ 2) := by
  have m := Fl_mem h0 hσ hT hz.1
  refine ⟨m, ?_⟩
  have := (Fl_radius h0 hσ (T := T) hz.1).trans (add_le_add_left (sqrt_le_sqrt hz.2) h)
  exact (sqrt_le_left (by positivity)).mp this

theorem iter_lip (h0 : 0 < h) (hσ : 0 < σ) (hT : 0 ≤ T) (k : ℕ) :
    ∀ M, ∃ L : NNReal, LipschitzOnWith L (Fl h σ T)^[k] (XM M) := by
  induction k with
  | zero => exact fun M => ⟨1, LipschitzWith.id.lipschitzOnWith⟩
  | succ k ih =>
    intro M
    obtain ⟨L1, h1⟩ := ih ((√M + h) ^ 2)
    obtain ⟨L2, h2⟩ := ContDiffOn.exists_lipschitzOnWith (n := 1) (f := Fl h σ T)
      (s := XM M) (fun z hz => (Fl_smooth (T := T) h0 hσ hz.1).contDiffWithinAt) one_ne_zero (XM_convex M)
      (XM_compact M)
    exact ⟨L1 * L2, by
      rw [Function.iterate_succ]; exact h1.comp h2 (Fl_XM h0 hσ hT)⟩

theorem VA_lip (h0 : 0 < h) (hσ : 0 < σ) (hT : 0 ≤ T) (c : ℝ × ℝ) (n : ℕ) (M : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ z ∈ XM M, ∀ w ∈ XM M,
      VA (Fl h σ T) c n z ≤ VA (Fl h σ T) c n w + L * dist z w := by
  choose L hL using fun k => iter_lip (T := T) h0 hσ hT k M
  refine ⟨∑ k ∈ range n, ((2 : ℝ) ^ (1 / (n : ℝ))) ^ k * L k, by positivity, fun z hz w hw => ?_⟩
  unfold VA
  rw [sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  have := (hL k).dist_le_mul z hz w hw
  have t := dist_triangle ((Fl h σ T)^[k] z) ((Fl h σ T)^[k] w) c
  have r0 : 0 ≤ ((2 : ℝ) ^ (1 / (n : ℝ))) ^ k := by positivity
  nlinarith [mul_le_mul_of_nonneg_left (t.trans (add_le_add_left this _)) r0]

theorem VA_growth (h0 : 0 < h) (hσ : 0 < σ) (hT : 0 ≤ T) (c : ℝ × ℝ) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℝ × ℝ, z.2 ^ 2 ≤ z.1 → VA (Fl h σ T) c n z ≤ B * (1 + z.1) := by
  refine ⟨∑ k ∈ range n, ((2 : ℝ) ^ (1 / (n : ℝ))) ^ k * (3 + 2 * (k * h) ^ 2 + ‖c‖),
    by positivity, fun z hz => ?_⟩
  unfold VA
  rw [sum_mul]
  refine sum_le_sum fun k _ => ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  obtain ⟨m, r⟩ := iter_mem (T := T) h0 hσ hT hz k
  generalize (Fl h σ T)^[k] z = w at *
  have z0 : 0 ≤ z.1 := (sq_nonneg _).trans hz
  have w0 : 0 ≤ w.1 := (sq_nonneg _).trans m
  have r2 : w.1 ≤ 2 * z.1 + 2 * (k * h) ^ 2 := by
    have := (sqrt_le_left (by positivity)).mp r
    nlinarith [sq_nonneg (√z.1 - k * h), sq_sqrt z0]
  have n1 : ‖w‖ ≤ 1 + w.1 := by
    rw [Prod.norm_def, norm_eq_abs, norm_eq_abs, abs_of_nonneg w0]
    refine max_le (by linarith) (abs_le_of_sq_le_sq (by nlinarith) (by linarith))
  have := (dist_le_norm_add_norm w c)
  nlinarith [mul_nonneg z0 (by positivity : 0 ≤ 1 + 2 * (k * h) ^ 2 + ‖c‖)]

end Fl

set_option maxHeartbeats 1000000 in
/-- `prop:apx-attract` in the form used for the chain: the limit map halves the distance to its fixed point after finitely many steps, for every refresh factor
close to `1 - γᵣ h` (`RefreshFactor.Near`). -/
theorem halving {γn γr : ℝ} (hγ : 0 < γn) (hr : 0 ≤ γr) :
    ∃ h0, 0 < h0 ∧ ∃ C, 0 ≤ C ∧ ∀ h σ T, 0 < h → h ≤ h0 → 0 < σ → σ ^ 2 * h = 2 * γn → 0 ≤ T →
      RefreshFactor.Near γr h T →
      ∃ Rs, 0 < Rs ∧ |Rs - 1| ≤ C * h ∧ Fl h σ T (Rs, 0) = (Rs, 0) ∧
        ∀ M, ∃ n, n ≠ 0 ∧ ∀ z ∈ XM M,
          dist ((Fl h σ T)^[n] z) (Rs, 0) ≤ 2⁻¹ * dist z (Rs, 0) := by
  obtain ⟨h0, h00, C, C0, q0, q00, c, c0, H⟩ := attraction (K := 3 / 2 * γr ^ 2) hγ hr (by positivity)
  refine ⟨h0, h00, C, C0, fun h σ T hh hh0 hσ hσγ hT hTr => ?_⟩
  obtain ⟨γ', hr', hrr, hd, hTγ⟩ := hTr.rate hh hT
  obtain ⟨Rs, hR, fix, ch, loc, att⟩ := H h γ' hh hh0 hr' hrr hd
  have eF : Attraction.F γn γ' h = Fl h σ T := by
    funext z
    have : σ ^ 2 * h ^ 2 = 2 * γn * h := by rw [← hσγ]; ring
    simp only [Attraction.F, Fl, this, hTγ]
  rw [eF] at fix att loc
  have hg : 0 < γn + γr := by linarith
  have l0 := lam_pos hg
  have q00' : qE (γn + γr) (Rs - Rs) 0 = 0 := by simp [qE]
  have Rp : 0 < Rs := by
    have := (loc (Rs, 0) (by show qE (γn + γr) (Rs - Rs) 0 < q0; rw [q00']; exact q00)).1
    simpa [mz] using this
  refine ⟨Rs, Rp, hR, fix, fun M => ?_⟩
  let X := {z : ℝ × ℝ // z.2 ^ 2 ≤ z.1}
  let G : X → X := fun z => ⟨Fl h σ T z, Fl_mem hh hσ hT z.2⟩
  have Gi : ∀ k (z : X), ((G^[k] z : X) : ℝ × ℝ) = (Fl h σ T)^[k] z := by
    intro k; induction k with
    | zero => intro z; rfl
    | succ k ih => intro z; rw [Function.iterate_succ_apply, ih, Function.iterate_succ_apply]
  let cX : X := ⟨(Rs, 0), by simpa using Rp.le⟩
  have Gc : Continuous G := by
    refine Continuous.subtype_mk (continuous_iff_continuousAt.mpr fun z => ?_) _
    exact (Fl_smooth (T := T) hh hσ z.2).continuousAt.comp continuousAt_subtypeVal
  let q : ℝ × ℝ → ℝ := fun z => qE (γn + γr) (z.1 - Rs) z.2
  have qc : Continuous q := by unfold q qE; fun_prop
  let U : Set X := {z | q z < q0}
  have d1 : ∀ z : ℝ × ℝ, dist z (Rs, 0) ^ 2 ≤ (z.1 - Rs) ^ 2 + z.2 ^ 2 := by
    intro z
    rw [Prod.dist_eq, dist_eq, dist_eq, sub_zero]
    rcases max_choice |z.1 - Rs| |z.2| with e | e <;> rw [e, sq_abs] <;> linarith only [sq_nonneg z.2, sq_nonneg (z.1 - Rs)]
  have d2 : ∀ z : ℝ × ℝ, (z.1 - Rs) ^ 2 + z.2 ^ 2 ≤ 2 * dist z (Rs, 0) ^ 2 := by
    intro z
    rw [Prod.dist_eq, dist_eq, dist_eq, sub_zero]
    have a := pow_le_pow_left₀ (abs_nonneg _) (le_max_left |z.1 - Rs| |z.2|) 2
    have b := pow_le_pow_left₀ (abs_nonneg _) (le_max_right |z.1 - Rs| |z.2|) 2
    rw [sq_abs] at a b; linarith
  have t0 : 0 < 1 - c * h := by linarith
  have it : ∀ z : ℝ × ℝ, q z < q0 → ∀ k, q ((Fl h σ T)^[k] z) ≤ (1 - c * h) ^ k * q z ∧
      q ((Fl h σ T)^[k] z) < q0 := by
    intro z hz k
    induction k with
    | zero => simpa using hz
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have := (loc _ ih.2).2
      have qn : 0 ≤ q ((Fl h σ T)^[k] z) := le_trans (by positivity) (qE_ge hg _ _)
      refine ⟨this.trans ?_, lt_of_le_of_lt (this.trans ?_) ih.2⟩
      · rw [pow_succ', mul_assoc]; exact mul_le_mul_of_nonneg_left ih.1 t0.le
      · linarith only [mul_nonneg (mul_pos c0 hh).le qn]
  have hK : IsCompact {z : X | (z : ℝ × ℝ) ∈ XM M} := by
    have := XM_compact M
    refine Subtype.isCompact_iff.mpr ?_
    convert this using 1
    ext z; constructor
    · rintro ⟨w, hw, rfl⟩; exact hw
    · intro hz; exact ⟨⟨z, hz.1⟩, hz, rfl⟩
  obtain ⟨n, hn⟩ := StationaryRate.uniform_halving (F := G) (c := cX) (U := U) hK Gc
    (isOpen_lt (qc.comp continuous_subtypeVal) continuous_const)
    (by show qE (γn + γr) (Rs - Rs) 0 < q0; rw [q00']; exact q00)
    (fun z hz => by have := (it z hz 1).2; exact this)
    (C := 4 * lam (γn + γr)) (ρ := √(1 - c * h)) (by positivity) (sqrt_nonneg _)
    (by rw [sqrt_lt' one_pos]; linarith only [mul_pos c0 hh])
    (by
      intro z hz k
      rw [Subtype.dist_eq, Subtype.dist_eq, Gi]
      refine le_of_sq_le_sq ?_ (by positivity)
      have e1 := (it z hz k).1
      have e2 := qE_ge hg (((Fl h σ T)^[k] z).1 - Rs) ((Fl h σ T)^[k] z).2
      have e3 := qE_le hg ((z : ℝ × ℝ).1 - Rs) (z : ℝ × ℝ).2
      have e4 := d1 ((Fl h σ T)^[k] z)
      have e5 := d2 z
      have e6 : (√(1 - c * h) ^ k) ^ 2 = (1 - c * h) ^ k := by
        rw [← pow_mul, mul_comm k 2, pow_mul, sq_sqrt t0.le]
      rw [mul_pow, mul_pow, e6]
      rw [one_div, inv_mul_le_iff₀ (by positivity)] at e2
      have p0 : 0 ≤ (1 - c * h) ^ k := by positivity
      calc _ ≤ 8 * lam (γn + γr) * q ((Fl h σ T)^[k] z) := e4.trans e2
        _ ≤ 8 * lam (γn + γr) * ((1 - c * h) ^ k * (lam (γn + γr) *
            (2 * dist (z : ℝ × ℝ) (Rs, 0) ^ 2))) := by
            gcongr
            exact e1.trans (by gcongr; exact e3.trans (by gcongr))
        _ = _ := by ring)
    (by
      intro z hz
      obtain ⟨k, hk⟩ := att _ (sub_pos.mpr (Fl_two (T := T) hh hσ hT z.2))
      refine ⟨k + 2, ?_⟩
      show q _ < q0
      rw [Gi, Function.iterate_add_apply]; exact hk)
  have key : ∀ z ∈ XM M, dist ((Fl h σ T)^[n] z) (Rs, 0) ≤ 2⁻¹ * dist z (Rs, 0) := by
    intro z hz
    have := hn ⟨z, hz.1⟩ hz
    rwa [Subtype.dist_eq, Subtype.dist_eq, Gi] at this
  rcases eq_or_ne n 0 with rfl | hn0
  · refine ⟨1, one_ne_zero, fun z hz => ?_⟩
    have := key z hz
    simp only [Function.iterate_zero, id] at this
    have : z = (Rs, 0) := dist_le_zero.mp (by linarith [dist_nonneg (x := z) (y := (Rs, (0 : ℝ)))])
    rw [this]; simp [fix]
  · exact ⟨n, hn0, key⟩

end RTS.AdaptedDistance
