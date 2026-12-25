import RTS.Concentration.LimitMap.AdaptedDistance

/-!
# The limit map attracts, for the refresh of the paper

This file contains steps of the proofs of Proposition 5(ii), Proposition 6 and Proposition 8, and a reader of the statements can skip it.

The partial refresh of the paper replaces `v` by `v + (2 γ_r h)^{1/2} ξ`, normalized to the length `√D`. For `D → ∞` it multiplies the velocity by
`ρ = (1 + 2 γ_r h)^{-1/2}`. The archive proves that the limit map attracts every orbit for the factor `1 - γ_r h`. The two factors differ by at most
`(3/2) γ_r² h²`. The proofs below follow those of the archive (`LyapunovOneStep`, `CircularOrbitContraction`, `GlobalAttraction`, `AdaptedDistance`), and they
allow a factor `1 - γ' h` with a rate `γ'` that may change with `h`, where `0 ≤ γ' ≤ γ_r` and `γ_r - γ' ≤ K h`.
-/

open Real Set Finset Filter Topology

namespace RTS.Paper.RayTracer.PaperRefresh

/-- The factor of the paper is `1 - γ' h` with a rate `γ'` close to `γ_r`. -/
theorem rate_of {γr h T : ℝ} (hr : 0 ≤ γr) (h0 : 0 < h) (hT : T = 2 * γr * h) : ∃ γ', 0 ≤ γ' ∧ γ' ≤ γr ∧ γr - γ' ≤ 3 / 2 * γr ^ 2 * h ∧
    1 / √(1 + T) = 1 - γ' * h := by
  have x0 : 0 ≤ γr * h := by positivity
  have T0 : 0 ≤ T := by rw [hT]; positivity
  obtain ⟨s, hs⟩ : ∃ s, s = 1 / √(1 + T) := ⟨_, rfl⟩
  have s0 : 0 < s := by rw [hs]; positivity
  have s2 : s ^ 2 * (1 + 2 * (γr * h)) = 1 := by
    rw [hs, div_pow, one_pow, sq_sqrt (by linarith), hT, show 2 * γr * h = 2 * (γr * h) by ring]
    field_simp
  have s1 : s ≤ 1 := by nlinarith
  have lo : 1 - γr * h ≤ s := by
    by_contra hc
    push Not at hc
    have : 0 ≤ 1 - γr * h := by linarith
    have q : s ^ 2 ≤ (1 - γr * h) ^ 2 := pow_le_pow_left₀ s0.le hc.le 2
    have q2 : s ^ 2 < (1 - γr * h) ^ 2 := pow_lt_pow_left₀ hc s0.le two_ne_zero
    nlinarith [mul_nonneg x0 (sq_nonneg (γr * h)), sq_nonneg (γr * h)]
  have up : s ≤ 1 - γr * h + 3 / 2 * (γr * h) ^ 2 := by
    have ex : γr * h * (2 * s ^ 2) = 1 - s ^ 2 := by linear_combination s2
    have key : 0 ≤ (1 - s) ^ 3 * (8 * s ^ 2 + 9 * s + 3) := by have : 0 ≤ 1 - s := by linarith
                                                               positivity
    have e : (1 - γr * h + 3 / 2 * (γr * h) ^ 2 - s) * (8 * s ^ 4) = (1 - s) ^ 3 * (8 * s ^ 2 + 9 * s + 3) := by
      linear_combination (-4 * s ^ 2 + 3 * (γr * h * (2 * s ^ 2) + (1 - s ^ 2))) * ex
    have p4 : 0 < 8 * s ^ 4 := by positivity
    have := nonneg_of_mul_nonneg_left (e ▸ key) p4
    linarith
  refine ⟨(1 - s) / h, div_nonneg (by linarith) h0.le, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ h0]; linarith
  · have : γr - (1 - s) / h = (s - (1 - γr * h)) / h := by field_simp; ring
    rw [this, div_le_iff₀ h0]
    linarith
  · rw [← hs, div_mul_cancel₀ _ h0.ne']; ring

section decrease

open LyapunovStep

attribute [local irreducible] Om rr pp a1 a2 xx ZZ ee F1 F2 GG bb HH Ph dPh mn VV in
set_option maxHeartbeats 1600000 in
/-- **The Lyapunov function decreases in one step** (`lyapunov_decrease` in the archive). -/
theorem decrease {γn γr K : ℝ} (hγ : 0 < γn) (hr : 0 ≤ γr) (hK : 0 ≤ K) {R5 : ℝ} (R50 : 0 ≤ R5) :
    let ε := min (γn / 8) (γn / (4 * (γn + γr) ^ 2))
    ∃ h5, 0 < h5 ∧ ∃ C5, 0 ≤ C5 ∧ ∀ h γ' R Q : ℝ, 0 < h → h ≤ h5 → 0 ≤ γ' → γ' ≤ γr → γr - γ' ≤ K * h → 0 < R - Q ^ 2 → R ≤ R5 →
      VV ε (F1 h (2 * γn * h) R Q) (F2 h (2 * γn * h) (1 - γ' * h) R Q) - VV ε R Q ≤ -(1 / 20) ∨
      VV ε (F1 h (2 * γn * h) R Q) (F2 h (2 * γn * h) (1 - γ' * h) R Q) - VV ε R Q ≤
        -(ε * h / 12) * min 1 ((R - 1) ^ 2 + Q ^ 2) + C5 * h ^ 2 := by
  intro ε
  have hγ' : 0 < γn + γr := by linarith
  have ε0 : 0 < ε := by positivity
  have ε1 : ε ≤ γn / 8 := min_le_left _ _
  have ε2 : ε * (4 * (γn + γr) ^ 2) ≤ γn := by
    have := mul_le_mul_of_nonneg_right (min_le_right (γn / 8) (γn / (4 * (γn + γr) ^ 2)))
      (by positivity : 0 ≤ 4 * (γn + γr) ^ 2)
    rwa [div_mul_cancel₀ _ (by positivity)] at this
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
  obtain ⟨o1, o2, o3, o4, o5⟩ := expansions (γr := γr) (R5 := R5) hγ G (hS.mono fun x h => h.1)
    (hS.mono fun x h => h.2)
  have oh : Om l (fun x => x.1) (fun _ => 1) 0 1 (fun x : ℝ × ℝ × ℝ => x.1) :=
    (Regime.pow 1).congr (.of_forall fun i => by ring)
  have oT := ((G.weaken (d := 1) o1 (by norm_num)).add (oh.smul (2 * γn))).add
    (((G.weaken (d := 1) o2 (by norm_num)).add (oh.mul o3)).smul ε)
  obtain ⟨c1, p1, b1⟩ := o1.bound G
  obtain ⟨c2, p2, b2⟩ := o2.bound G
  obtain ⟨c4, p4, b4⟩ := o4.bound G
  obtain ⟨c5, p5, b5⟩ := o5.bound G
  have key : ∀ᶠ x in l, _ := b1.and (b2.and (b4.and (b5.and
    ((G.eventually_le oT (by norm_num) (by norm_num : (0 : ℝ) < 1 / 10)).and
      ((G.eventually_le o5 (by norm_num) (by norm_num : (0 : ℝ) < 1 / 3)).and
        (G.eventually_le (oh.smul γr) (by norm_num) (by norm_num : (0 : ℝ) < 1)))))))
  rw [hl, eventually_inf_principal, eventually_comap] at key
  obtain ⟨u, hu, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).mp key
  have hu : 0 < u := hu
  obtain ⟨B, hB⟩ : ∃ B, B = R5 + 2 := ⟨_, rfl⟩
  have B0 : 0 ≤ B := by rw [hB]; linarith
  refine ⟨min (u / 2) (min 1 (1 / (20 * (ε * (K * B) + 1)))), by positivity,
    c1 + ε * c2 + ε / 12 * c4 + 2 * γn * c5 + 16 * γn ^ 2 + ε * (K * B), by positivity, fun h γ' R Q h0 hh hr' hrr hd hm hR => ?_⟩
  have h1 : h ≤ u / 2 := hh.trans (min_le_left _ _)
  have h11 : h ≤ 1 := hh.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h12 : ε * (K * B) * h ≤ 1 / 20 := by
    have a := hh.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at a
    linarith
  obtain ⟨g1, g2, g4, g5, gT, gG, gρ⟩ := hsub ⟨h0, by linarith⟩ (h, R, Q) rfl ⟨hm, hR⟩
  simp only [one_pow, one_mul, pow_one] at g1 g2 g4 g5 gT gG gρ
  have s0 : 0 ≤ 2 * γn * h := by positivity
  have r0' : 0 ≤ γ' * h := by positivity
  have hρ : (1 - γ' * h) ^ 2 ≤ 1 := by
    have a := (abs_le.mp gρ).2
    have b := mul_le_mul_of_nonneg_right hrr h0.le
    exact pow_le_one₀ (by linarith only [a, b]) (by linarith only [r0'])
  have id := lyapunov_identity h0 s0 hm hρ
  have r0 := rr_pos (h := h) hm
  have b0 : 0 ≤ bb h (2 * γn * h) R Q := by unfold bb GG; positivity
  have z0 := ZZ_pos h0 s0 hm
  have m0 : 0 < rr h R Q - ee h (2 * γn * h) R Q ^ 2 := by
    have e := m1_eq h0 s0 hm
    have : 0 < (R - Q ^ 2) * (1 + bb h (2 * γn * h) R Q) := by positivity
    rw [← e] at this
    exact pos_of_mul_pos_left this (by positivity)
  have q0 : 0 ≤ log (1 + (1 - (1 - γ' * h) ^ 2) * (ee h (2 * γn * h) R Q + h / 2) ^ 2 /
      (rr h R Q - ee h (2 * γn * h) R Q ^ 2)) := by
    refine log_nonneg (le_add_of_nonneg_right ?_)
    have := sub_nonneg.mpr hρ
    positivity
  have lb := le_log_one_add_of_nonneg b0
  -- The two factors change `Φ` by at most `K B h²`.
  have dP : ε * (Ph (F1 h (2 * γn * h) R Q) (F2 h (2 * γn * h) (1 - γ' * h) R Q) -
      Ph (F1 h (2 * γn * h) R Q) (F2 h (2 * γn * h) (1 - γr * h) R Q)) ≤ ε * (K * B) * h ^ 2 := by
    have F0 : 0 < F1 h (2 * γn * h) R Q := by
      have : F1 h (2 * γn * h) R Q = (rr h R Q - ee h (2 * γn * h) R Q ^ 2) + (ee h (2 * γn * h) R Q + h / 2) ^ 2 := by
        simp only [F1]; ring
      rw [this]; positivity
    have g0 : |(F1 h (2 * γn * h) R Q - 1) / (F1 h (2 * γn * h) R Q + 1)| ≤ 1 := by
      rw [abs_div, abs_of_pos (by linarith : 0 < F1 h (2 * γn * h) R Q + 1), div_le_one (by linarith), abs_le]
      constructor <;> linarith
    have e0 : |ee h (2 * γn * h) R Q + h / 2| ≤ B := by
      have r1 : rr h R Q ≤ (R5 + 1) ^ 2 := by
        have q1 : h * (2 * Q) ≤ h * (Q ^ 2 + 1) := mul_le_mul_of_nonneg_left (by linarith only [sq_nonneg (Q - 1)]) h0.le
        have q2 : h * (Q ^ 2 + 1) ≤ 1 * (Q ^ 2 + 1) := mul_le_mul_of_nonneg_right h11 (by positivity)
        have q3 : h ^ 2 ≤ 1 := pow_le_one₀ h0.le h11
        simp only [rr]
        linarith only [q1, q2, q3, hm, hR, R50, sq_nonneg R5]
      have e1 : |ee h (2 * γn * h) R Q| ≤ R5 + 1 := abs_le_of_sq_le_sq (by linarith) (by linarith)
      rw [abs_le] at e1 ⊢
      rw [hB]; constructor <;> linarith [e1.1, e1.2]
    have eq : Ph (F1 h (2 * γn * h) R Q) (F2 h (2 * γn * h) (1 - γ' * h) R Q) - Ph (F1 h (2 * γn * h) R Q) (F2 h (2 * γn * h) (1 - γr * h) R Q) =
        (γr - γ') * h * ((ee h (2 * γn * h) R Q + h / 2) * ((F1 h (2 * γn * h) R Q - 1) / (F1 h (2 * γn * h) R Q + 1))) := by
      simp only [Ph, F2]; ring
    have b1 : (ee h (2 * γn * h) R Q + h / 2) * ((F1 h (2 * γn * h) R Q - 1) / (F1 h (2 * γn * h) R Q + 1)) ≤ B := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      calc _ ≤ B * 1 := mul_le_mul e0 g0 (abs_nonneg _) B0
        _ = B := mul_one B
    have d0 : 0 ≤ (γr - γ') * h := mul_nonneg (by linarith) h0.le
    have b2 : (γr - γ') * h * B ≤ K * h * h * B := by gcongr
    rw [eq]
    calc _ ≤ ε * ((γr - γ') * h * B) := by gcongr
      _ ≤ ε * (K * h * h * B) := by gcongr
      _ = _ := by ring
  have h2 : ε * (K * B) * h ^ 2 ≤ 1 / 20 := by
    have : ε * (K * B) * h ^ 2 ≤ ε * (K * B) * h := by
      rw [pow_two]; exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left h0.le h11) (by positivity)
    linarith
  have eV : VV ε (F1 h (2 * γn * h) R Q) (F2 h (2 * γn * h) (1 - γ' * h) R Q) - VV ε R Q =
      (HH (F1 h (2 * γn * h) R Q) (F2 h (2 * γn * h) (1 - γ' * h) R Q) - HH R Q) +
      ε * (Ph (F1 h (2 * γn * h) R Q) (F2 h (2 * γn * h) (1 - γr * h) R Q) - Ph R Q) +
      ε * (Ph (F1 h (2 * γn * h) R Q) (F2 h (2 * γn * h) (1 - γ' * h) R Q) -
        Ph (F1 h (2 * γn * h) R Q) (F2 h (2 * γn * h) (1 - γr * h) R Q)) := by
    simp only [VV]; ring
  rw [eV, id]
  generalize ε * (Ph (F1 h (2 * γn * h) R Q) (F2 h (2 * γn * h) (1 - γ' * h) R Q) -
    Ph (F1 h (2 * γn * h) R Q) (F2 h (2 * γn * h) (1 - γr * h) R Q)) = dd at dP ⊢
  obtain ⟨β, hβ⟩ : ∃ β, β = bb h (2 * γn * h) R Q := ⟨_, rfl⟩
  rw [← hβ] at b0 lb ⊢
  rcases le_or_gt (1 / 4) β with hc | hc
  · left
    have : 2 / 9 ≤ 2 * β / (β + 2) := by rw [le_div_iff₀ (by linarith)]; linarith
    have := (abs_le.mp gT).2
    linarith
  · right
    have diss := lyapunov_dissipation (R := rr h R Q) (Q := pp h Q) (γ := γn + γr) (γd := γn)
      (by rw [rr_sub]; exact hm) ε0 ε1 ε2
    rw [rr_sub] at diss
    obtain ⟨w, hw⟩ : ∃ w, w = pp h Q ^ 2 / (R - Q ^ 2) := ⟨_, rfl⟩
    have w0 : 0 ≤ w := by rw [hw]; positivity
    obtain ⟨g, hg⟩ : ∃ g, g = GG h (2 * γn * h) R Q := ⟨_, rfl⟩
    rw [← hg] at g5 gG
    have gl := (abs_le.mp gG).1
    have gu := (abs_le.mp gG).2
    have eβ : β = 2 * γn * h * g + 2 * γn * h * g * w := by
      have : rr h R Q = (R - Q ^ 2) + pp h Q ^ 2 := by linarith [rr_sub h R Q]
      rw [hβ, bb, ← hg, hw, this]; field_simp
    have q1 : β - β ^ 2 / 2 ≤ 2 * β / (β + 2) := by
      rw [le_div_iff₀ (by linarith only [b0])]; linarith only [mul_nonneg b0 (sq_nonneg β)]
    obtain ⟨a, ha⟩ : ∃ a, a = 2 * γn * h * g := ⟨_, rfl⟩
    have a0 : 0 ≤ a := by rw [ha]; have : 0 ≤ g := by linarith
                          positivity
    have eβ' : β = a + a * w := by rw [eβ, ha]
    have aw0 : 0 ≤ a * w := by positivity
    have q2 : a + 3 / 4 * (a * w) - a ^ 2 ≤ β - β ^ 2 / 2 := by
      have : a * w ≤ 1 / 4 := by linarith
      rw [eβ']; linarith only [sq_nonneg (a - a * w), mul_le_mul_of_nonneg_left this aw0]
    have q3 : γn * h * w ≤ 3 / 4 * (a * w) := by
      rw [ha]
      have := mul_nonneg (mul_nonneg (mul_nonneg hγ.le h0.le) w0) (by linarith only [gl] : 0 ≤ g - 2 / 3)
      linarith only [this]
    have q4 : 2 * γn * h - 2 * γn * c5 * h ^ 2 ≤ a := by
      have := (abs_le.mp g5).1
      rw [ha]; linarith only [mul_le_mul_of_nonneg_left (by linarith only [this] : 1 - c5 * h ≤ g)
        (by positivity : 0 ≤ 2 * γn * h)]
    have q5 : a ^ 2 ≤ 16 * γn ^ 2 * h ^ 2 := by
      have : a ≤ 4 * γn * h := by
        rw [ha]; linarith only [mul_nonneg (mul_pos hγ h0).le (by linarith only [gu] : 0 ≤ 2 - g)]
      have := pow_le_pow_left₀ a0 this 2
      linarith only [this]
    have dm : ε / 12 * mn (rr h R Q) (pp h Q) ≤ γn * w - ε * dPh (γn + γr) (rr h R Q) (pp h Q) := by
      have hmm := rr_sub h R Q
      simp only [mn, dPh]; rw [hmm, hw]; exact diss
    have dm' := mul_le_mul_of_nonneg_left dm h0.le
    have q6 := mul_le_mul_of_nonneg_left (abs_le.mp g2).2 ε0.le
    have q7 := mul_le_mul_of_nonneg_left (abs_le.mp g4).1 (by positivity : 0 ≤ ε / 12 * h)
    have q8 := (abs_le.mp g1).2
    have em : min 1 ((R - 1) ^ 2 + Q ^ 2) = mn R Q := by rw [mn]
    rw [em]
    suffices H : h * (pp h Q + ee h (2 * γn * h) R Q) + 2 * log (ZZ h (2 * γn * h) R Q) - log (1 + β) -
        log (1 + (1 - (1 - γ' * h) ^ 2) * (ee h (2 * γn * h) R Q + h / 2) ^ 2 / (rr h R Q - ee h (2 * γn * h) R Q ^ 2)) +
        ε * (Ph (F1 h (2 * γn * h) R Q) (F2 h (2 * γn * h) (1 - γr * h) R Q) - Ph R Q) ≤
        -(ε * h / 12) * mn R Q + (c1 + ε * c2 + ε / 12 * c4 + 2 * γn * c5 + 16 * γn ^ 2) * h ^ 2 by linarith
    generalize mn R Q = X1 at *
    generalize mn (rr h R Q) (pp h Q) = X2 at *
    generalize dPh (γn + γr) (rr h R Q) (pp h Q) = X3 at *
    linarith only [q8, lb, q1, q2, q3, q4, q5, q0, q6, dm', q7]

end decrease

section attraction

open LyapunovStep LargeRadius LocalContraction Attraction

/-- **The map contracts near its fixed point** (`local_contraction` in the archive). -/
theorem contraction {γn γr K : ℝ} (hγ : 0 < γn) (hr : 0 ≤ γr) (hK : 0 ≤ K) :
    ∃ r, 0 < r ∧ ∃ h6, 0 < h6 ∧ ∃ c, 0 < c ∧ ∃ C, 0 ≤ C ∧ ∀ h γ', 0 < h → h ≤ h6 → 0 ≤ γ' → γ' ≤ γr → γr - γ' ≤ K * h →
      (∃ Rs, |Rs - 1| ≤ C * h ∧ F1 h (2 * γn * h) Rs 0 = Rs ∧ F2 h (2 * γn * h) (1 - γ' * h) Rs 0 = 0) ∧
      ∀ R Q R' Q' : ℝ, |R - 1| ≤ r → |Q| ≤ r → |R' - 1| ≤ r → |Q'| ≤ r →
        qE (γn + γr) (F1 h (2 * γn * h) R Q - F1 h (2 * γn * h) R' Q')
          (F2 h (2 * γn * h) (1 - γ' * h) R Q - F2 h (2 * γn * h) (1 - γ' * h) R' Q') ≤
          (1 - c * h) * qE (γn + γr) (R - R') (Q - Q') := by
  have hg : 0 < γn + γr := by linarith
  have l0 := lam_pos hg
  obtain ⟨r, r0, h6, h60, c, c0, C, C0, loc⟩ := local_contraction hγ hr
  obtain ⟨A, hA⟩ : ∃ A, A = 2 * K * (1 / 2 + 9 / (2 * (γn + γr))) * (8 * lam (γn + γr)) := ⟨_, rfl⟩
  have A0 : 0 ≤ A := by rw [hA]; positivity
  refine ⟨r, r0, min h6 (min (1 / (2 * (γr + K + 1))) (c / (2 * (A + 1)))), by positivity, c / 2, by positivity, C, C0, fun h γ' h0 hh hr' hrr hd => ?_⟩
  have hh6 : h ≤ h6 := hh.trans (min_le_left _ _)
  have hh1 := hh.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hh2 := hh.trans ((min_le_right _ _).trans (min_le_right _ _))
  rw [le_div_iff₀ (by positivity)] at hh1 hh2
  have k0 : 0 ≤ K * h := by positivity
  have g0 : 0 ≤ γr * h := by positivity
  have ρ0 : 1 / 2 ≤ 1 - γr * h := by linarith
  have K1 : K * h ≤ 1 / 2 := by linarith
  have h1 : h ≤ 1 / 2 := by linarith
  have Ah : A * h ≤ c / 2 := by linarith
  obtain ⟨⟨Rs, a1, a2, a3⟩, con⟩ := loc h h0 hh6
  refine ⟨⟨Rs, a1, a2, ?_⟩, fun R Q R' Q' b1 b2 b3 b4 => ?_⟩
  · have : ee h (2 * γn * h) Rs 0 + h / 2 = 0 := by
      rcases mul_eq_zero.mp (show (1 - γr * h) * (ee h (2 * γn * h) Rs 0 + h / 2) = 0 from a3) with e | e
      · linarith
      · exact e
    rw [F2, this, mul_zero]
  · have H := con R Q R' Q' b1 b2 b3 b4
    obtain ⟨a, ha⟩ : ∃ a, a = F1 h (2 * γn * h) R Q - F1 h (2 * γn * h) R' Q' := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, b = F2 h (2 * γn * h) (1 - γr * h) R Q - F2 h (2 * γn * h) (1 - γr * h) R' Q' := ⟨_, rfl⟩
    -- The ratio of the two factors is `1 + δ`.
    obtain ⟨δ, hδ⟩ : ∃ δ, δ = (γr - γ') * h / (1 - γr * h) := ⟨_, rfl⟩
    have δ0 : 0 ≤ δ := by rw [hδ]; exact div_nonneg (mul_nonneg (by linarith) h0.le) (by linarith)
    have δ1 : δ ≤ 2 * K * h * h := by
      rw [hδ, div_le_iff₀ (by linarith)]
      calc (γr - γ') * h ≤ K * h * h := by gcongr
        _ = 2 * K * h * h * (1 / 2) := by ring
        _ ≤ 2 * K * h * h * (1 - γr * h) := by gcongr
    have δ2 : δ ≤ 1 := by linarith only [δ1, mul_le_mul_of_nonneg_right K1 h0.le, h1]
    have eb : F2 h (2 * γn * h) (1 - γ' * h) R Q - F2 h (2 * γn * h) (1 - γ' * h) R' Q' = (1 + δ) * b := by
      have : (1 + δ) * (1 - γr * h) = 1 - γ' * h := by rw [hδ]; field_simp; ring
      rw [hb]; simp only [F2]; linear_combination (-(ee h (2 * γn * h) R Q - ee h (2 * γn * h) R' Q')) * this
    rw [← ha, ← hb] at H
    rw [← ha, eb]
    have lo := qE_ge hg a b
    rw [one_div, inv_mul_le_iff₀ (by positivity)] at lo
    have q0 : 0 ≤ qE (γn + γr) a b := by
      have : 0 ≤ a ^ 2 + b ^ 2 := by positivity
      exact nonneg_of_mul_nonneg_right (this.trans lo) (by positivity)
    have q1 : 0 ≤ qE (γn + γr) (R - R') (Q - Q') := by
      have := qE_ge hg (R - R') (Q - Q')
      exact le_trans (by positivity) this
    have st : qE (γn + γr) a ((1 + δ) * b) ≤ qE (γn + γr) a b + δ * ((1 / 2 + 9 / (2 * (γn + γr))) * (a ^ 2 + b ^ 2)) := by
      have e : qE (γn + γr) a ((1 + δ) * b) = qE (γn + γr) a b + δ * (a * b + 3 / (2 * (γn + γr)) * ((2 + δ) * b ^ 2)) := by
        simp only [qE]; ring
      have p : 0 < 3 / (2 * (γn + γr)) := by positivity
      have m1 : a * b ≤ 1 / 2 * (a ^ 2 + b ^ 2) := by linarith only [sq_nonneg (a - b)]
      have m2 : (2 + δ) * b ^ 2 ≤ 3 * (a ^ 2 + b ^ 2) := by linarith only [sq_nonneg a, mul_le_mul_of_nonneg_right δ2 (sq_nonneg b)]
      have m3 := mul_le_mul_of_nonneg_left m2 p.le
      rw [e]
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ δ0)
      calc _ ≤ 1 / 2 * (a ^ 2 + b ^ 2) + 3 / (2 * (γn + γr)) * (3 * (a ^ 2 + b ^ 2)) := add_le_add m1 m3
        _ = _ := by ring
    have s1 : δ * ((1 / 2 + 9 / (2 * (γn + γr))) * (a ^ 2 + b ^ 2)) ≤ A * h * h * qE (γn + γr) a b := by
      calc _ ≤ 2 * K * h * h * ((1 / 2 + 9 / (2 * (γn + γr))) * (8 * lam (γn + γr) * qE (γn + γr) a b)) := by gcongr
        _ = _ := by rw [hA]; ring
    have s2 : A * h * h * qE (γn + γr) a b ≤ c / 2 * h * qE (γn + γr) (R - R') (Q - Q') := by
      have ch : 0 ≤ c * h := by positivity
      have u1 : qE (γn + γr) a b ≤ qE (γn + γr) (R - R') (Q - Q') := H.trans (by linarith only [mul_nonneg ch q1])
      have : A * h * h ≤ c / 2 * h := by gcongr
      calc _ ≤ c / 2 * h * qE (γn + γr) a b := by gcongr
        _ ≤ _ := by gcongr
    linarith

set_option maxHeartbeats 1600000 in
/-- **Every orbit reaches an ellipse around the fixed point**, whose size does not depend on `h`, and the map contracts there (`attraction` in the archive). -/
theorem attraction {γn γr K : ℝ} (hγ : 0 < γn) (hr : 0 ≤ γr) (hK : 0 ≤ K) :
    ∃ h0, 0 < h0 ∧ ∃ C, 0 ≤ C ∧ ∃ q0, 0 < q0 ∧ ∃ c, 0 < c ∧ ∀ h γ', 0 < h → h ≤ h0 → 0 ≤ γ' → γ' ≤ γr → γr - γ' ≤ K * h →
      ∃ Rs, |Rs - 1| ≤ C * h ∧ F γn γ' h (Rs, 0) = (Rs, 0) ∧ c * h < 1 ∧
        (∀ z : ℝ × ℝ, qE (γn + γr) (z.1 - Rs) z.2 < q0 → 0 < mz z ∧
          qE (γn + γr) ((F γn γ' h z).1 - Rs) (F γn γ' h z).2 ≤
            (1 - c * h) * qE (γn + γr) (z.1 - Rs) z.2) ∧
        ∀ z : ℝ × ℝ, 0 < mz z →
          ∃ n, qE (γn + γr) (((F γn γ' h)^[n] z).1 - Rs) ((F γn γ' h)^[n] z).2 < q0 := by
  have hg : 0 < γn + γr := by linarith
  have l0 := lam_pos hg
  obtain ⟨r, r0, h6, h60, c, c0, C, C0, loc⟩ := contraction hγ hr hK
  obtain ⟨s, s0, s1, s2⟩ : ∃ s, 0 < s ∧ s ≤ r ∧ s ≤ 1 / 4 :=
    ⟨min r (1 / 4), by positivity, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨q0, hq0⟩ : ∃ q0, q0 = 1 / (8 * lam (γn + γr)) * (s / 2) ^ 2 := ⟨_, rfl⟩
  have q00 : 0 < q0 := by rw [hq0]; positivity
  obtain ⟨τ, τ0, τ1, τ2⟩ : ∃ τ, 0 < τ ∧ τ ≤ 1 ∧ 8 * lam (γn + γr) * τ ≤ q0 := by
    refine ⟨min 1 (q0 / (8 * lam (γn + γr))), by positivity, min_le_left _ _, ?_⟩
    calc _ ≤ 8 * lam (γn + γr) * (q0 / (8 * lam (γn + γr))) := by gcongr; exact min_le_right _ _
      _ = q0 := by field_simp
  obtain ⟨ρ3, hρ3⟩ : ∃ ρ3, ρ3 = 256 * (1 + γr) + 8 * γn := ⟨_, rfl⟩
  have ρ30 : 0 < ρ3 := by rw [hρ3]; positivity
  obtain ⟨ρ5, hρ5⟩ : ∃ ρ5, ρ5 = ρ3 + 1 + 2 / (γn / 20) := ⟨_, rfl⟩
  have ρ50 : 0 < ρ5 := by rw [hρ5]; positivity
  obtain ⟨h5, h50, C5, C50, ly⟩ := PaperRefresh.decrease hγ hr hK (sq_nonneg (ρ5 + 1))
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min (γn / 8) (γn / (4 * (γn + γr) ^ 2)) := ⟨_, rfl⟩
  have ε0 : 0 < ε := by rw [hε]; positivity
  rw [← hε] at ly
  have small : ∀ K a : ℝ, 0 < a → ∀ᶠ h in 𝓝[>] (0 : ℝ), K * h ≤ a := fun K a ha => by
    have : Tendsto (fun h : ℝ => K * h) (𝓝[>] 0) (𝓝 (K * 0)) :=
      ((continuous_const_mul K).tendsto 0).mono_left nhdsWithin_le_nhds
    rw [mul_zero] at this
    exact (this.eventually (gt_mem_nhds ha)).mono fun _ h => h.le
  have ev := (small 1 h6 h60).and ((small 1 h5 h50).and ((small c (1 / 2) (by norm_num)).and
    ((small C (s / 2) (by positivity)).and ((small C τ τ0).and ((small ρ5 (1 / 2) (by norm_num)).and
    ((small (2 * γn) (1 / 2) (by norm_num)).and ((small (1 + γr) (1 / 384) (by norm_num)).and
    (small C5 (ε * τ / 24) (by positivity)))))))))
  obtain ⟨u, hu, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).mp ev
  have hu : 0 < u := hu
  refine ⟨u / 2, by linarith, C, C0, q0, q00, c, c0, fun h γ' h0 hh hr' hrr hd => ?_⟩
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := hsub ⟨h0, by linarith⟩
  rw [one_mul] at e1 e2
  have r' : 0 ≤ γr * h := by positivity
  have h384 : h ≤ 1 / 384 := by linarith
  have g' : γ' * h ≤ γr * h := mul_le_mul_of_nonneg_right hrr h0.le
  have e8' : (1 + γ') * h ≤ 1 / 384 := by linarith
  obtain ⟨⟨Rs, a1, a2, a3⟩, con⟩ := loc h γ' h0 e1 hr' hrr hd
  have fix : F γn γ' h (Rs, 0) = (Rs, 0) := Prod.ext a2 a3
  refine ⟨Rs, a1, fix, by linarith, fun z hz => ?_, fun z hz => ?_⟩
  · have lo := qE_ge hg (z.1 - Rs) z.2
    have k : (z.1 - Rs) ^ 2 + z.2 ^ 2 < (s / 2) ^ 2 := by
      have := lo.trans_lt hz
      rw [hq0] at this
      exact lt_of_mul_lt_mul_left this (by positivity)
    have b1 := abs_lt.mp (abs_lt_of_sq_lt_sq (by linarith only [k, sq_nonneg z.2] :
      (z.1 - Rs) ^ 2 < (s / 2) ^ 2) (by positivity))
    have b2 := abs_lt.mp (abs_lt_of_sq_lt_sq (by linarith only [k, sq_nonneg (z.1 - Rs)] :
      z.2 ^ 2 < (s / 2) ^ 2) (by positivity))
    have b3 := abs_le.mp (a1.trans e4)
    refine ⟨?_, ?_⟩
    · simp only [mz]
      linarith only [b1.1, b3.1, k, sq_nonneg (z.1 - Rs), s2, mul_nonneg s0.le (sub_nonneg.mpr s2)]
    · have := con z.1 z.2 Rs 0 (abs_le.mpr ⟨by linarith, by linarith⟩)
        (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
        (by simpa using r0.le)
      rw [a2, a3, sub_zero, sub_zero] at this
      exact this
  · have pos := mz_iter hγ hr' h0 (by linarith) hz
    have suc : ∀ n, (F γn γ' h)^[n + 1] z = F γn γ' h ((F γn γ' h)^[n] z) := fun n =>
      Function.iterate_succ_apply' _ _ _
    have c5 : 2 * (1 / (γn / 20)) = 2 / (γn / 20) := by ring
    obtain ⟨N, hN⟩ := eventually_below (ρ := fun n => rad h ((F γn γ' h)^[n] z))
      (t := fun n => cs h ((F γn γ' h)^[n] z)) (c := γn / 20) (ρ3 := ρ3) h0 (by linarith)
      (by positivity) ρ30
      (fun n => by simp only [suc]; exact rad_le hγ hr' h0 (by linarith) (pos n))
      (fun n a b => by
        simp only [suc]
        exact (large_step hγ hr' h0 (by linarith) e8' (pos n) (by linarith) (by linarith)).1 b)
      (fun n a b => by
        simp only [suc]
        exact ((large_step hγ hr' h0 (by linarith) e8' (pos n) (by linarith) (by linarith)).2 b).1)
      (fun n a d b => by
        simp only [suc]
        have p0 := (rad_spec (h := h) (pos n)).1
        refine (((large_step hγ hr' h0 (by linarith) e8' (pos n) (by linarith)
          (by linarith)).2 b).2 ?_).trans_eq (by ring)
        rw [← hρ5] at d
        have q : h * rad h ((F γn γ' h)^[n] z) ≤ 1 / 2 := by linarith only [mul_le_mul_of_nonneg_left d h0.le, e6]
        have := pow_le_pow_left₀ (by positivity) q 2
        linarith only [this, e7])
      (fun n => ⟨(rad_spec (h := h) (pos n)).2.2.2.1, (rad_spec (h := h) (pos n)).2.2.2.2⟩)
    rw [← hρ5] at hN
    have hR : ∀ n, N ≤ n → ((F γn γ' h)^[n] z).1 ≤ (ρ5 + 1) ^ 2 := fun n hn => by
      obtain ⟨p0, p1, p2, p3, -⟩ := rad_spec (h := h) (pos n)
      have := hN n hn
      simp only [rr, pp] at p1 p2
      have p4 : ((F γn γ' h)^[n] z).1 ≤ (rad h ((F γn γ' h)^[n] z) + h) ^ 2 := by
        nlinarith only [mul_nonneg (mul_pos h0 p0).le (by linarith only [p3] : 0 ≤ cs h ((F γn γ' h)^[n] z) + 1), p1, p2, p0, h0]
      exact p4.trans (pow_le_pow_left₀ (by positivity) (by linarith) 2)
    by_contra hc
    push Not at hc
    have far : ∀ n, τ < (((F γn γ' h)^[n] z).1 - 1) ^ 2 + ((F γn γ' h)^[n] z).2 ^ 2 := fun n => by
      by_contra hf
      push Not at hf
      have k1 := (hc n).trans (qE_le hg _ _)
      have k2 : (Rs - 1) ^ 2 ≤ τ := by
        rw [← sq_abs]
        have := pow_le_pow_left₀ (abs_nonneg _) (a1.trans e5) 2
        linarith only [this, mul_nonneg τ0.le (sub_nonneg.mpr τ1)]
      have k3 : (((F γn γ' h)^[n] z).1 - Rs) ^ 2 + ((F γn γ' h)^[n] z).2 ^ 2 ≤ 4 * τ := by
        linarith only [sq_nonneg ((((F γn γ' h)^[n] z).1 - 1) + (Rs - 1)), sq_nonneg ((F γn γ' h)^[n] z).2, hf, k2]
      have := mul_le_mul_of_nonneg_left k3 l0.le
      linarith
    obtain ⟨κ, κ0, κ1, κ2⟩ : ∃ κ, 0 < κ ∧ κ ≤ 1 / 20 ∧ κ ≤ ε * τ / 24 * h :=
      ⟨min (1 / 20) (ε * τ / 24 * h), by positivity, min_le_left _ _, min_le_right _ _⟩
    have dec : ∀ k : ℕ, VV ε ((F γn γ' h)^[N + k] z).1 ((F γn γ' h)^[N + k] z).2 ≤
        VV ε ((F γn γ' h)^[N] z).1 ((F γn γ' h)^[N] z).2 - k * κ := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [← add_assoc, suc]
        have L := ly h γ' _ _ h0 e2 hr' hrr hd (pos (N + k)) (hR (N + k) (by omega))
        have m1 : τ ≤ min 1 ((((F γn γ' h)^[N + k] z).1 - 1) ^ 2 +
            ((F γn γ' h)^[N + k] z).2 ^ 2) := le_min τ1 (far _).le
        have m2 := mul_le_mul_of_nonneg_left m1 (by positivity : 0 ≤ ε * h / 12)
        have m3 := mul_le_mul_of_nonneg_right e9 h0.le
        simp only [F] at ih ⊢
        push_cast
        rcases L with L | L
        · linarith only [L, ih, κ1]
        · linarith only [L, ih, m2, m3, κ2]
    obtain ⟨k, hk⟩ := exists_nat_gt ((VV ε ((F γn γ' h)^[N] z).1 ((F γn γ' h)^[N] z).2 + ε ^ 2) / κ)
    rw [div_lt_iff₀ κ0] at hk
    linarith [dec k, VV_ge (ε := ε) ε0.le (pos (N + k))]

end attraction

section halving

open LyapunovStep NoisyStep LimitMap LocalContraction Attraction AdaptedDistance

set_option maxHeartbeats 1000000 in
/-- **The limit map halves the distance to its fixed point** after finitely many steps, for the refresh of the paper (`halving` in the archive). -/
theorem halving {γn γr : ℝ} (hγ : 0 < γn) (hr : 0 ≤ γr) :
    ∃ h0, 0 < h0 ∧ ∃ C, 0 ≤ C ∧ ∀ h σ T, 0 < h → h ≤ h0 → 0 < σ → σ ^ 2 * h = 2 * γn → 0 ≤ T →
      T = 2 * γr * h →
      ∃ Rs, 0 < Rs ∧ |Rs - 1| ≤ C * h ∧ Fl h σ T (Rs, 0) = (Rs, 0) ∧
        ∀ M, ∃ n, n ≠ 0 ∧ ∀ z ∈ XM M,
          dist ((Fl h σ T)^[n] z) (Rs, 0) ≤ 2⁻¹ * dist z (Rs, 0) := by
  obtain ⟨h0, h00, C, C0, q0, q00, c, c0, H⟩ := PaperRefresh.attraction (K := 3 / 2 * γr ^ 2) hγ hr (by positivity)
  refine ⟨h0, h00, C, C0, fun h σ T hh hh0 hσ hσγ hT hTr => ?_⟩
  obtain ⟨γ', hr', hrr, hd, hTγ⟩ := rate_of hr hh hTr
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

end halving

end RTS.Paper.RayTracer.PaperRefresh
