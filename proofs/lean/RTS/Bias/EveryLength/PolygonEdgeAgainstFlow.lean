import RTS.Dynamics.Flow.StepsToFlow
import RTS.Dynamics.Step.NoisyStep

/-!
# One edge of a polygon against the flow

* `nrm_est`: the normalized vector `u + w` to second order in `w`.
* `edge`: from `(q, u')` with `u' = (u - h F(q)) / |u - h F(q)|` the flow is after the time `h` within `C h²` of `(q + h u, u)`.
* `chain`: a polygon whose edges `d_j = p_{j+1} - p_j` satisfy `a_{j+1} d_{j+1} = a_j d_j + a_{j+1} |d_{j+1}|² F(p_{j+1})` with positive numbers `a_j` follows a ray from `p_0`:
  after the length of the polygon the ray is within `A ∑ |d_j|²` of the last vertex.
-/

open Real Set Metric Filter Topology
open scoped RealInnerProductSpace

namespace RTS.LeavStep

open Sampler FlowMap FlowSteps NoisyStep

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Normalization to second order. -/
theorem nrm_est (u : Dir E) {w : E} (hw : ‖w‖ ≤ 1 / 2) :
    ‖(nrm u (u + w) : E) - u‖ ≤ 2 * ‖w‖ ∧ ‖(nrm u (u + w) : E) - u - tang w u‖ ≤ 4 * ‖w‖ ^ 2 := by
  have hu := norm_dir u
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = ‖(u : E) + w‖ := ⟨_, rfl⟩
  have r1 : |ρ - 1| ≤ ‖w‖ := by
    have := abs_norm_sub_norm_le ((u : E) + w) u
    rwa [hu, ← hρ, add_sub_cancel_left] at this
  have r0 : 1 / 2 ≤ ρ := by linarith [(abs_le.mp r1).1]
  have ne : (u : E) + w ≠ 0 := by
    intro h
    rw [h, norm_zero] at hρ
    linarith
  have hv : ‖(nrm u (u + w) : E)‖ = 1 := norm_dir _
  have e : (u : E) + w = ρ • (nrm u (u + w) : E) := by
    rw [nrm_coe ne, ← hρ, smul_smul, mul_inv_cancel₀ (by linarith), one_smul]
  generalize (nrm u (u + w) : E) = v at hv e
  have s : ρ ^ 2 = 1 + 2 * ⟪(u : E), w⟫ + ‖w‖ ^ 2 := by rw [hρ, norm_add_sq_real, hu]; ring
  have s1 : |⟪(u : E), w⟫| ≤ ‖w‖ := by simpa [hu] using abs_real_inner_le_norm (u : E) w
  have e1 : v - u = (1 - ρ) • v + w := by rw [sub_smul, one_smul, ← e]; abel
  have n1 : ‖v - u‖ ≤ 2 * ‖w‖ := by
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, hv, mul_one, norm_eq_abs, abs_sub_comm]
    linarith
  refine ⟨n1, ?_⟩
  have s2 : |1 - ρ + ⟪(u : E), w⟫| ≤ 2 * ‖w‖ ^ 2 := by
    have h1 : (ρ + 1) * (1 - ρ + ⟪(u : E), w⟫) = -‖w‖ ^ 2 + ⟪(u : E), w⟫ * (ρ - 1) := by linear_combination (-1 : ℝ) * s
    have h2 : (ρ + 1) * |1 - ρ + ⟪(u : E), w⟫| ≤ 2 * ‖w‖ ^ 2 := by
      rw [← abs_of_pos (by linarith : 0 < ρ + 1), ← abs_mul, h1]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg, abs_of_nonneg (sq_nonneg ‖w‖), abs_mul]
      have := mul_le_mul s1 r1 (abs_nonneg _) (norm_nonneg w)
      linarith
    nlinarith [abs_nonneg (1 - ρ + ⟪(u : E), w⟫)]
  have e2 : v - u - tang w u = (1 - ρ + ⟪(u : E), w⟫) • v - ⟪(u : E), w⟫ • (v - u) := by
    rw [tang]
    linear_combination (norm := module) (-1 : ℝ) • e
  rw [e2]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, hv, mul_one, norm_eq_abs, norm_eq_abs]
  have := mul_le_mul s1 n1 (norm_nonneg _) (norm_nonneg w)
  linarith

variable [FiniteDimensional ℝ E] {F : E → E}

/-- One edge of the polygon against the flow. -/
theorem edge (hF : LocallyLipschitz F) (R : ℝ) :
    ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ δ ≤ 1 ∧ ∀ h, 0 ≤ h → h ≤ δ → ∀ q : E, ‖q‖ ≤ R → h * ‖F q‖ ≤ 1 / 2 ∧ ∀ u : Dir E,
      dist (flow F h (q, nrm u (u + -(h • F q)))) (q + h • (u : E), u) ≤ C * h ^ 2 := by
  obtain ⟨M, M0, hM, -⟩ := ball_bounds hF R
  obtain ⟨C, C0, hC⟩ := flow_local hF R
  refine ⟨C + 8 * M ^ 2 + 2 * M, 1 / (2 * (M + 1)), by positivity, by positivity, ?_, fun h h0 h1 q hq => ?_⟩
  · rw [div_le_one (by positivity)]; linarith
  have hh : h ≤ 1 := h1.trans (by rw [div_le_one (by positivity)]; linarith)
  have hw : h * ‖F q‖ ≤ 1 / 2 := by
    rw [le_div_iff₀ (by positivity)] at h1
    have := mul_le_mul_of_nonneg_left (hM q hq) h0
    nlinarith
  refine ⟨hw, fun u => ?_⟩
  have nw : ‖-(h • F q)‖ = h * ‖F q‖ := by rw [norm_neg, norm_smul, norm_of_nonneg h0]
  obtain ⟨n1, n2⟩ := nrm_est u (w := -(h • F q)) (by rw [nw]; exact hw)
  obtain ⟨c1, c2⟩ := hC h h0 hh (q, nrm u (u + -(h • F q))) hq
  rw [nw] at n1 n2
  have hu := norm_dir u
  have hv : ‖(nrm u (u + -(h • F q)) : E)‖ = 1 := norm_dir _
  have t1 := tang_sub_dir (F q) hu hv
  generalize nrm u (u + -(h • F q)) = v at *
  have m1 : h * ‖F q‖ ≤ h * M := mul_le_mul_of_nonneg_left (hM q hq) h0
  have m2 : (h * ‖F q‖) ^ 2 ≤ (h * M) ^ 2 := pow_le_pow_left₀ (by positivity) m1 2
  rw [Prod.dist_eq, max_le_iff]
  constructor
  · rw [dist_eq_norm]
    have e : (flow F h (q, v)).1 - (q + h • (u : E)) = ((flow F h (q, v)).1 - q - h • (v : E)) + h • ((v : E) - u) := by module
    show ‖(flow F h (q, v)).1 - (q + h • (u : E))‖ ≤ _
    have t2 : ‖h • ((v : E) - u)‖ ≤ 2 * M * h ^ 2 := by
      rw [norm_smul, norm_of_nonneg h0]
      calc h * ‖(v : E) - u‖ ≤ h * (2 * (h * M)) := by gcongr; exact n1.trans (by gcongr)
        _ = 2 * M * h ^ 2 := by ring
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add c1 t2).trans ?_)
    nlinarith [sq_nonneg (h * M)]
  · rw [Subtype.dist_eq, dist_eq_norm]
    have e : ((flow F h (q, v)).2 : E) - u = (((flow F h (q, v)).2 : E) - v - h • tang (F q) v) + h • (tang (F q) v - tang (F q) u) +
        ((v : E) - u - tang (-(h • F q)) u) := by
      have : tang (-(h • F q)) (u : E) = -(h • tang (F q) u) := by rw [← neg_smul, tang_smul, neg_smul]
      rw [this]; module
    show ‖((flow F h (q, v)).2 : E) - u‖ ≤ _
    rw [e]
    have t2 : ‖h • (tang (F q) (v : E) - tang (F q) u)‖ ≤ 4 * (h * ‖F q‖) ^ 2 := by
      rw [norm_smul, norm_of_nonneg h0]
      calc h * ‖tang (F q) (v : E) - tang (F q) u‖ ≤ h * (2 * ‖F q‖ * (2 * (h * ‖F q‖))) := by gcongr; exact t1.trans (by gcongr)
        _ = 4 * (h * ‖F q‖) ^ 2 := by ring
    refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add c2 t2)) n2).trans ?_)
    nlinarith [sq_nonneg h]

/-- **A polygon that satisfies the discrete ray equation follows a ray.** The numbers `a_j` are positive, all edges are short, the last edge is not zero and the length is at most `T`. -/
theorem chain (hF : LocallyLipschitz F) (R T : ℝ) :
    ∃ A δ : ℝ, 0 ≤ A ∧ 0 < δ ∧ ∀ (a : ℕ → ℝ) (p : ℕ → E) (m : ℕ), (∀ k, 0 < a k) → (∀ k, ‖p k‖ ≤ R) → p (m + 1) ≠ p m →
      (∀ k ≤ m, ‖p (k + 1) - p k‖ ≤ δ) → ∑ k ∈ Finset.range (m + 1), ‖p (k + 1) - p k‖ ≤ T →
      (∀ j < m, a (j + 1) • (p (j + 2) - p (j + 1)) = a j • (p (j + 1) - p j) + (a (j + 1) * ‖p (j + 2) - p (j + 1)‖ ^ 2) • F (p (j + 1))) →
      ∃ u : Dir E, ‖(flow F (∑ k ∈ Finset.range (m + 1), ‖p (k + 1) - p k‖) (p 0, u)).1 - p (m + 1)‖ ≤
        A * ∑ k ∈ Finset.range (m + 1), ‖p (k + 1) - p k‖ ^ 2 := by
  obtain ⟨C, δ, C0, δ0, δ1, hC⟩ := edge hF R
  obtain ⟨K, hK⟩ := lipschitz_flow hF (R + 1) T
  refine ⟨exp (K * T) * C, δ, by positivity, δ0, fun a p m a0 hp hlast hδ hT heq => ?_⟩
  obtain ⟨h, hh⟩ : ∃ h : ℕ → ℝ, ∀ k, h k = ‖p (k + 1) - p k‖ := ⟨_, fun _ => rfl⟩
  simp only [← hh] at hδ hT heq ⊢
  have h0 : ∀ k, 0 ≤ h k := fun k => by rw [hh]; exact norm_nonneg _
  -- the direction of the last edge
  have hl : p (m + 1) - p m ≠ 0 := sub_ne_zero.mpr hlast
  obtain ⟨e, he⟩ : ∃ e : Dir E, p (m + 1) - p m = h m • (e : E) :=
    ⟨⟨‖p (m + 1) - p m‖⁻¹ • (p (m + 1) - p m), by simp [norm_smul, hl]⟩, by
      rw [hh]; show _ = ‖p (m + 1) - p m‖ • (‖p (m + 1) - p m‖⁻¹ • (p (m + 1) - p m))
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hl), one_smul]⟩
  -- induction from the end of the polygon to its start
  have key : ∀ i k, k + i = m + 1 → ∃ u : Dir E, (∀ j, j + 1 = k → p (j + 1) ≠ p j ∧ p (j + 1) - p j = h j • (u : E)) ∧
      dist (flow F (∑ l ∈ Finset.Ico k (m + 1), h l) (p k, u)) (p (m + 1), e) ≤ exp (K * T) * C * ∑ l ∈ Finset.Ico k (m + 1), h l ^ 2 := by
    intro i
    induction i with
    | zero =>
      intro k hk
      obtain rfl : k = m + 1 := by omega
      refine ⟨e, fun j hj => ?_, ?_⟩
      · obtain rfl : j = m := by omega
        exact ⟨hlast, he⟩
      · simp [flow_zero hF]
    | succ i ih =>
      intro k hk
      obtain ⟨u, hu, hd⟩ := ih (k + 1) (by omega)
      obtain ⟨hne, hu⟩ := hu k rfl
      obtain ⟨hw, hC⟩ := hC (h k) (h0 k) (hδ k (by omega)) (p k) (hp k)
      have hpos : 0 < h k := by rw [hh]; exact norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      have hw0 : (u : E) + -(h k • F (p k)) ≠ 0 := by
        intro h1
        have h2 : ‖(u : E)‖ = ‖h k • F (p k)‖ := by rw [add_neg_eq_zero.mp h1]
        rw [norm_dir, norm_smul, norm_of_nonneg hpos.le] at h2
        linarith
      refine ⟨nrm u (u + -(h k • F (p k))), ?_, ?_⟩
      · rintro j rfl
        have q := heq j (by omega)
        rw [hu] at q
        have q1 : p (j + 1) - p j = ((a j)⁻¹ * a (j + 1) * h (j + 1)) • ((u : E) + -(h (j + 1) • F (p (j + 1)))) := by
          have q2 : a j • (p (j + 1) - p j) = (a (j + 1) * h (j + 1)) • ((u : E) + -(h (j + 1) • F (p (j + 1)))) := by
            linear_combination (norm := module) (-1 : ℝ) • q
          rw [mul_assoc, ← smul_smul, ← q2, smul_smul, inv_mul_cancel₀ (a0 j).ne', one_smul]
        have c0 : 0 < (a j)⁻¹ * a (j + 1) * h (j + 1) := mul_pos (mul_pos (inv_pos.mpr (a0 j)) (a0 _)) hpos
        refine ⟨fun h1 => ?_, ?_⟩
        · exact (smul_ne_zero c0.ne' hw0) (q1.symm.trans (sub_eq_zero.mpr h1))
        · rw [hh, q1, nrm_coe hw0, norm_smul, norm_of_nonneg c0.le, smul_smul, mul_assoc _ ‖(u : E) + _‖, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw0), mul_one]
      · have e1 : p (k + 1) = p k + h k • (u : E) := by rw [← hu]; abel
        have s0 : 0 ≤ ∑ l ∈ Finset.Ico (k + 1) (m + 1), h l := Finset.sum_nonneg fun _ _ => h0 _
        have s1 : ∑ l ∈ Finset.Ico (k + 1) (m + 1), h l ≤ T := by
          refine (Finset.sum_le_sum_of_subset_of_nonneg (fun l hl => ?_) fun l _ _ => h0 l).trans hT
          rw [Finset.mem_Ico] at hl; exact Finset.mem_range.mpr hl.2
        rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : k < m + 1), Finset.sum_eq_sum_Ico_succ_bot (by omega : k < m + 1), flow_add hF, mul_add]
        refine (dist_triangle _ (flow F (∑ l ∈ Finset.Ico (k + 1) (m + 1), h l) (p (k + 1), u)) _).trans (add_le_add ?_ hd)
        refine (hK _ (by rwa [abs_of_nonneg s0]) _ _ ?_ ((hp _).trans (by linarith))).trans ?_
        · refine (norm_flow_le hF _ _).trans ?_
          rw [abs_of_nonneg (h0 k)]
          exact add_le_add (hp k) ((hδ k (by omega)).trans δ1)
        · rw [mul_assoc, abs_of_nonneg s0, e1]
          exact mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonneg_left s1 K.2)) (hC u) dist_nonneg (exp_pos _).le
  obtain ⟨u, -, hu⟩ := key (m + 1) 0 (by omega)
  refine ⟨u, ?_⟩
  rw [Finset.range_eq_Ico, ← dist_eq_norm]
  exact (le_max_left _ _).trans hu

end RTS.LeavStep
