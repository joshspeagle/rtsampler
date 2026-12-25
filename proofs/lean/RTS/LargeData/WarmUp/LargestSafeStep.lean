import RTS.LargeData.WarmUp.HeatAboveCap

/-!
# The largest step at which the algorithm is still accurate

This file belongs to `thm:automatic` of the paper on mini-batches and to part (i) of `thm:s-automatic` in its first online appendix. The bounds with a share `t` of the capped noise
are those in the appendix `app:rule` of the paper.

Let `X = ∑ⱼ λⱼ uⱼ uⱼᵀ` be the estimate from one half of a batch, and let `X̂` have the same eigenvectors and the eigenvalues `min {λⱼ, 3/2}`. A batch that exceeds the cap still
supplies friction in the directions in which it heats, because `X - X̂ = ∑ⱼ max {λⱼ - 3/2, 0} uⱼ uⱼᵀ`. The condition `Safe` therefore compares the mean of this matrix with a
small share of `E X̂` and with the refresh:

`E λ̄ ≤ 4/3 · 0.4`  and  `E[X - X̂] ≼ 0.03 E X̂ + 4/3 · 0.41 tanh (γh/2) I`.

* `Safe`: the condition. `Safe.shrink`: smaller steps satisfy it. `safe_of_rule`: the last two conditions of `thm:rule` imply it.
* `exists_largest`: the steps that satisfy it form an interval `(0, h₊]`, and one of the two conditions is an equality at `h₊`, the second one in the direction of a unit vector.
* `keeps_of_loss`: the bounds of the step rule if the cap may remove a share `t - 1` of the capped noise in addition to what the refresh can remove. The step rule has `t = 1`.
* `Safe.keeps`: **every step that satisfies the condition and `h² H ≤ 1/2` keeps the variances between `0.716` and `1.267` times their values under the posterior.**

As in the archive, a half `a` of a batch has the probability `μ a`, and its estimate at the step `h` is `h² A a`.
-/

open MeasureTheory ProbabilityTheory Finset Real Filter Topology
open RTS.CutSharp RTS.AlgoTwo RTS.NoiseLimit RTS.NfxForm RTS.DampCov RTS.DampLimit RTS.WarmRule RTS.WarmBounds
open scoped RealInnerProductSpace

namespace RTS.SafeStep

/-! ### The condition on the step -/

section condition

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} {A : Ω → E →L[ℝ] E} {v : Ω → E} {γ h : ℝ}

/-- The number `e · E[X - X̂] e` for one half. -/
noncomputable def lost (μ : Ω → ℝ) (A : Ω → E →L[ℝ] E) (h : ℝ) (e : E) : ℝ := ∑ a, μ a * removed (A a) h e

/-- The number `e · E X̂ e` for one half. -/
noncomputable def kept (μ : Ω → ℝ) (A : Ω → E →L[ℝ] E) (h : ℝ) (e : E) : ℝ := ∑ a, μ a * ⟪cutm (3 / 2) (h ^ 2 • A a) e, e⟫

/-- **The condition on the step** (`eq:safe`): `E λ̄ ≤ 4/3 · 0.4` and `E[X - X̂] ≼ 0.03 E X̂ + 4/3 · 0.41 tanh (γh/2) I`. -/
structure Safe (μ : Ω → ℝ) (A : Ω → E →L[ℝ] E) (γ h : ℝ) : Prop where
  heat : h ^ 2 * ∑ c, pp μ c * lmax (pool A c) ≤ 4 / 3 * 0.4
  tail : ∀ e, lost μ A h e ≤ 0.03 * kept μ A h e + 4 / 3 * (0.41 * tanh (γ * h / 2)) * ‖e‖ ^ 2

theorem removed_smul (B : E →L[ℝ] E) (h c : ℝ) (e : E) : removed B h (c • e) = c ^ 2 * removed B h e := by
  simp only [removed, map_smul, real_inner_smul_left, real_inner_smul_right]; ring

theorem lost_smul (h c : ℝ) (e : E) : lost μ A h (c • e) = c ^ 2 * lost μ A h e := by
  simp only [lost, removed_smul, mul_sum]; exact sum_congr rfl fun a _ => by ring

theorem kept_smul (h c : ℝ) (e : E) : kept μ A h (c • e) = c ^ 2 * kept μ A h e := by
  simp only [kept, map_smul, real_inner_smul_left, real_inner_smul_right, mul_sum]; exact sum_congr rfl fun a _ => by ring

/-- The heat in the direction `e` is the sum of both parts. -/
theorem lost_add_kept (h : ℝ) (e : E) : ∑ a, μ a * ⟪(h ^ 2 • A a) e, e⟫ = lost μ A h e + kept μ A h e := by
  rw [lost, kept, ← sum_add_distrib]; exact sum_congr rfl fun a _ => by rw [removed]; ring

theorem kept_eq (h : ℝ) (e : E) : ⟪Cm μ (fun a => h ^ 2 • A a) (3 / 2) e, e⟫ = kept μ A h e := by
  rw [Cm_apply, sum_inner, kept]; exact sum_congr rfl fun a _ => by rw [real_inner_smul_left]

variable (T : Half μ A v 1)
include T

theorem pool_mean_nonneg : 0 ≤ ∑ c, pp μ c * lmax (pool A c) :=
  sum_nonneg fun c _ => mul_nonneg (mul_nonneg (T.p0 _) (T.p0 _)) (T.pool_nonneg c)

theorem kept_nonneg (h : ℝ) (e : E) : 0 ≤ kept μ A h e :=
  sum_nonneg fun a _ => mul_nonneg (T.p0 a) (cut_nonneg (T.sym a) (T.nn a) h e)

/-- **A smaller step satisfies the condition too.** -/
theorem Safe.shrink (S : Safe μ A γ h) (hγ : 0 < γ) (h0 : 0 < h) {θ : ℝ} (θ0 : 0 ≤ θ) (θ1 : θ ≤ 1) : Safe μ A γ (θ * h) where
  heat := by
    have q : θ ^ 2 ≤ 1 := pow_le_one₀ θ0 θ1
    calc (θ * h) ^ 2 * ∑ c, pp μ c * lmax (pool A c) = θ ^ 2 * (h ^ 2 * ∑ c, pp μ c * lmax (pool A c)) := by ring
      _ ≤ 1 * (h ^ 2 * ∑ c, pp μ c * lmax (pool A c)) := mul_le_mul_of_nonneg_right q (mul_nonneg (sq_nonneg h) (pool_mean_nonneg T))
      _ ≤ _ := by rw [one_mul]; exact S.heat
  tail e := by
    have a : lost μ A (θ * h) e ≤ θ ^ 2 * lost μ A h e := by
      rw [lost, lost, mul_sum]
      exact sum_le_sum fun a _ => (mul_le_mul_of_nonneg_left (removed_shrink (T.sym a) θ0 θ1 h e) (T.p0 a)).trans (le_of_eq (by ring))
    have b : θ ^ 2 * kept μ A h e ≤ kept μ A (θ * h) e := by
      rw [kept, kept, mul_sum]
      exact sum_le_sum fun a _ => (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left (cut_shrink (T.sym a) θ0 θ1 h e) (T.p0 a))
    have t0 : 0 < tanh (γ * h / 2) := tanh_pos (by positivity)
    have c : θ * tanh (γ * h / 2) ≤ tanh (γ * (θ * h) / 2) := by
      have := AlgoRuleStep.tanh_scale θ0 θ1 (by positivity : 0 ≤ γ * h / 2)
      rwa [show θ * (γ * h / 2) = γ * (θ * h) / 2 by ring] at this
    have d : θ ^ 2 * tanh (γ * h / 2) ≤ tanh (γ * (θ * h) / 2) := by
      refine le_trans ?_ c
      rw [sq, mul_assoc]
      exact mul_le_of_le_one_left (mul_nonneg θ0 t0.le) θ1
    calc lost μ A (θ * h) e ≤ θ ^ 2 * lost μ A h e := a
      _ ≤ θ ^ 2 * (0.03 * kept μ A h e + 4 / 3 * (0.41 * tanh (γ * h / 2)) * ‖e‖ ^ 2) := mul_le_mul_of_nonneg_left (S.tail e) (sq_nonneg θ)
      _ = 0.03 * (θ ^ 2 * kept μ A h e) + 4 / 3 * (0.41 * (θ ^ 2 * tanh (γ * h / 2))) * ‖e‖ ^ 2 := by ring
      _ ≤ _ := by gcongr

/-- **The last two conditions of the step rule imply the condition**, because `E[X - X̂] ≼ E max {λ₁ - 3/2, 0} I`. -/
theorem safe_of_rule (hγ : 0 < γ) (h0 : 0 < h) (rule : Relax μ (fun c => lmax (pool A c)) (fun a => lmax (A a)) 0 γ h) : Safe μ A γ h where
  heat := by have := rule.1; simp only [sub_zero, div_one] at this; linarith
  tail e := by
    have t0 : 0 < tanh (γ * h / 2) := tanh_pos (by positivity)
    have a : lost μ A h e ≤ (∑ a, μ a * ex h (lmax (A a))) * ‖e‖ ^ 2 := by
      rw [lost, sum_mul]
      exact sum_le_sum fun a _ => (mul_le_mul_of_nonneg_left (removed_le (T.sym a) h e) (T.p0 a)).trans (le_of_eq (by ring))
    have b := kept_nonneg T h e
    have c := rule.2
    simp only [sub_zero, div_one] at c
    have d := mul_le_mul_of_nonneg_right c (sq_nonneg ‖e‖)
    have f := mul_nonneg t0.le (sq_nonneg ‖e‖)
    linarith

theorem lost_cont : Continuous fun q : ℝ × E => lost μ A q.1 q.2 := by
  have e : (fun q : ℝ × E => lost μ A q.1 q.2) = fun q : ℝ × E =>
      ∑ a, μ a * ∑ i, max (q.1 ^ 2 * ev (A a) i - 3 / 2) 0 * ⟪eb (A a) i, q.2⟫ ^ 2 :=
    funext fun q => sum_congr rfl fun a _ => by rw [removed_form (T.sym a)]
  rw [e]; fun_prop

theorem kept_cont : Continuous fun q : ℝ × E => kept μ A q.1 q.2 := by
  have e : (fun q : ℝ × E => kept μ A q.1 q.2) = fun q : ℝ × E =>
      ∑ a, μ a * ∑ i, min (q.1 ^ 2 * ev (A a) i) (3 / 2) * ⟪eb (A a) i, q.2⟫ ^ 2 :=
    funext fun q => sum_congr rfl fun a _ => by rw [cut_form (T.sym a)]
  rw [e]; fun_prop

theorem lost_cont_step (e : E) : Continuous fun h : ℝ => lost μ A h e := by
  have k : (fun h : ℝ => lost μ A h e) = fun h : ℝ => ∑ a, μ a * ∑ i, max (h ^ 2 * ev (A a) i - 3 / 2) 0 * ⟪eb (A a) i, e⟫ ^ 2 :=
    funext fun h => sum_congr rfl fun a _ => by rw [removed_form (T.sym a)]
  rw [k]; fun_prop

theorem kept_cont_step (e : E) : Continuous fun h : ℝ => kept μ A h e := by
  have k : (fun h : ℝ => kept μ A h e) = fun h : ℝ => ∑ a, μ a * ∑ i, min (h ^ 2 * ev (A a) i) (3 / 2) * ⟪eb (A a) i, e⟫ ^ 2 :=
    funext fun h => sum_congr rfl fun a _ => by rw [cut_form (T.sym a)]
  rw [k]; fun_prop

/-- **The steps that satisfy the condition form an interval `(0, h₊]`**, if the noise is not zero. At `h₊` one of the two conditions is an equality, the second one in the
direction of some unit vector `w`. -/
theorem exists_largest (hγ : 0 < γ) (pos : 0 < ∑ c, pp μ c * lmax (pool A c)) :
    ∃ hp, 0 < hp ∧ (∀ h, 0 < h → (Safe μ A γ h ↔ h ≤ hp)) ∧
      (hp ^ 2 * ∑ c, pp μ c * lmax (pool A c) = 4 / 3 * 0.4 ∨
        ∃ w : E, ‖w‖ = 1 ∧ lost μ A hp w = 0.03 * kept μ A hp w + 4 / 3 * (0.41 * tanh (γ * hp / 2))) := by
  obtain ⟨hm, m0, m1, -⟩ := exists_relax (t := 0) (γ := γ) T.p0 T.pool_nonneg (fun a => lmax_nonneg (T.sym a) (T.nn a)) hγ zero_lt_one pos
  obtain ⟨M, hM⟩ : ∃ M, M = ∑ c, pp μ c * lmax (pool A c) := ⟨_, rfl⟩
  have M0 : 0 < M := by rw [hM]; exact pos
  let S : Set ℝ := {h | 0 < h ∧ Safe μ A γ h}
  have mS : hm ∈ S := ⟨m0, safe_of_rule T hγ m0 ((m1 hm m0).mpr le_rfl)⟩
  have bdd : BddAbove S := ⟨√(4 / 3 * 0.4 / M), fun h hh => by
    refine (Real.le_sqrt' hh.1).mpr ((le_div_iff₀ M0).mpr ?_)
    rw [hM]; exact hh.2.heat⟩
  obtain ⟨hp, hhp⟩ : ∃ hp, hp = sSup S := ⟨_, rfl⟩
  have p0 : 0 < hp := by rw [hhp]; exact m0.trans_le (le_csSup bdd mS)
  have th : Continuous fun h : ℝ => tanh (γ * h / 2) := continuous_tanh.comp (by fun_prop)
  have cl : IsClosed {h : ℝ | Safe μ A γ h} := by
    have e : {h : ℝ | Safe μ A γ h} = {h : ℝ | h ^ 2 * M ≤ 4 / 3 * 0.4} ∩
        ⋂ e : E, {h : ℝ | lost μ A h e ≤ 0.03 * kept μ A h e + 4 / 3 * (0.41 * tanh (γ * h / 2)) * ‖e‖ ^ 2} := by
      ext h
      rw [Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨fun k => ⟨by change h ^ 2 * M ≤ _; rw [hM]; exact k.heat, k.tail⟩, fun k => ⟨by rw [← hM]; exact k.1, k.2⟩⟩
    rw [e]
    refine IsClosed.inter (isClosed_le (by fun_prop) continuous_const) (isClosed_iInter fun e => isClosed_le ?_ ?_)
    · exact lost_cont_step T e
    · exact (continuous_const.mul (kept_cont_step T e)).add ((continuous_const.mul (continuous_const.mul th)).mul continuous_const)
  have sp : Safe μ A γ hp := by
    have sub : S ⊆ {h : ℝ | Safe μ A γ h} := fun h hh => hh.2
    rw [hhp]; exact cl.closure_subset_iff.mpr sub (csSup_mem_closure ⟨_, mS⟩ bdd)
  have iff : ∀ h, 0 < h → (Safe μ A γ h ↔ h ≤ hp) := fun h h0 => ⟨fun k => by rw [hhp]; exact le_csSup bdd ⟨h0, k⟩, fun k => by
    have := sp.shrink T hγ p0 (θ := h / hp) (by positivity) ((div_le_one p0).mpr k)
    rwa [div_mul_cancel₀ _ p0.ne'] at this⟩
  refine ⟨hp, p0, iff, ?_⟩
  -- if both conditions were strict, a larger step would satisfy them
  by_contra k
  rw [not_or] at k
  obtain ⟨k1, k2⟩ := k
  have a1 : hp ^ 2 * M < 4 / 3 * 0.4 := lt_of_le_of_ne (by rw [hM]; exact sp.heat) (by rw [hM]; exact k1)
  have a2 : ∀ w ∈ Metric.sphere (0 : E) 1, ∀ᶠ q : ℝ × E in 𝓝 (hp, w),
      lost μ A q.1 q.2 < 0.03 * kept μ A q.1 q.2 + 4 / 3 * (0.41 * tanh (γ * q.1 / 2)) := fun w hw => by
    have n1 : ‖w‖ = 1 := by simpa using hw
    have le := sp.tail w
    rw [n1, one_pow, mul_one] at le
    have lt := lt_of_le_of_ne le fun q => k2 ⟨w, n1, q⟩
    have c : Continuous fun q : ℝ × E => 0.03 * kept μ A q.1 q.2 + 4 / 3 * (0.41 * tanh (γ * q.1 / 2)) :=
      (continuous_const.mul (kept_cont T)).add (continuous_const.mul (continuous_const.mul (th.comp continuous_fst)))
    exact (lost_cont T).continuousAt.eventually_lt c.continuousAt lt
  have a3 := (isCompact_sphere (0 : E) 1).eventually_forall_of_forall_eventually (x₀ := hp)
    (P := fun h w => lost μ A h w < 0.03 * kept μ A h w + 4 / 3 * (0.41 * tanh (γ * h / 2))) a2
  have a4 : ∀ᶠ h in 𝓝 hp, h ^ 2 * M < 4 / 3 * 0.4 :=
    (by fun_prop : Continuous fun h : ℝ => h ^ 2 * M).continuousAt.eventually_lt continuousAt_const a1
  have a5 : ∀ᶠ h in 𝓝[>] hp, Safe μ A γ h := nhdsWithin_le_nhds ((a3.and a4).mono fun h hh => ⟨by rw [← hM]; exact hh.2.le, fun e => by
    rcases eq_or_ne e 0 with rfl | ne
    · have l := lost_smul (μ := μ) (A := A) h 0 (0 : E)
      have r := kept_smul (μ := μ) (A := A) h 0 (0 : E)
      rw [zero_smul] at l r
      rw [l, r, norm_zero]; norm_num
    · have n0 : ‖e‖ ≠ 0 := norm_ne_zero_iff.mpr ne
      have k := hh.1 (‖e‖⁻¹ • e) (by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n0])
      have e1 : e = ‖e‖ • (‖e‖⁻¹ • e) := by rw [smul_smul, mul_inv_cancel₀ n0, one_smul]
      have l := lost_smul (μ := μ) (A := A) h ‖e‖ (‖e‖⁻¹ • e)
      have r := kept_smul (μ := μ) (A := A) h ‖e‖ (‖e‖⁻¹ • e)
      rw [← e1] at l r
      rw [l, r]
      calc _ ≤ ‖e‖ ^ 2 * (0.03 * kept μ A h (‖e‖⁻¹ • e) + 4 / 3 * (0.41 * tanh (γ * h / 2))) := mul_le_mul_of_nonneg_left k.le (sq_nonneg _)
        _ = _ := by ring⟩)
  obtain ⟨h, h1, h2⟩ := (a5.and self_mem_nhdsWithin).exists
  have h2 : hp < h := h2
  exact absurd ((iff h (p0.trans h2)).mp h1) (not_le.mpr h2)

end condition

/-! ### The bounds -/

section bounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} {A R : Ω → E →L[ℝ] E} {v : Ω → E} {H : E →L[ℝ] E} {m : E} {h γ z g t r a : ℝ}

/-- **The bounds of the step rule with a share.** `z` bounds the mean covariance of the kick noise, and `g` bounds `h² H`. The heat `E X` may exceed `t E X̂` by
`r tanh (γh/2) I`, so the cap may remove the share `t - 1` of the capped noise in addition to what the refresh can remove. The number `a` is the factor of the upper bound. The
second moments of the positions converge from every start to one matrix between `lo z g` and `a` times `H⁻¹`, and those of `b · v` to a number between `lo z g` and `a / uu z g`
times `|b|²`, where `uu z g = 1 - q/4` with `q = 19/16 z + g`. -/
theorem keeps_of_loss (T : Half μ R v h) (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (h0 : 0 < h) (hγ : 0 < γ)
    (z0 : 0 ≤ z) (g0 : 0 < g) (q3 : 19 / 16 * z + g ≤ 3) (hH : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ g * ‖x‖ ^ 2)
    (hz : ∀ e, ∑ a, μ a * ⟪R a e, e⟫ ≤ z * ‖e‖ ^ 2) (t0 : 0 < t) (r0 : 0 ≤ r)
    (loss : ∀ e, ∑ a, μ a * ⟪R a e, e⟫ ≤ t * ⟪Cm μ R (3 / 2) e, e⟫ + r * tanh (γ * h / 2) * ‖e‖ ^ 2) (a1 : 1 ≤ a)
    (ha : t ≤ a * (1 - 3 / 16 * Gu (3 / 2) (19 / 16 * z + g))) (hr : r ≤ 4 * uu z g ^ 2 * (a - 1)) :
    Keeps m H (chain2 μ R v (3 / 2) H m h (exp (-γ * h)) √(1 - exp (-2 * γ * h))) (lo z g) a (a / uu z g) := by
  have u1 := uu_ge q3
  have u0 : 0 < uu z g := by linarith
  have qe : (1 + 3 / 2 / 8) * z + g = 19 / 16 * z + g := by ring
  have ue : 1 - (19 / 16 * z + g) / 4 = uu z g := rfl
  obtain ⟨r3, r4⟩ := refresh hγ h0
  have c1 : exp (-γ * h) < 1 := by rw [exp_lt_one_iff]; nlinarith [mul_pos hγ h0]
  have c0 := exp_pos (-γ * h)
  have th : tanh (γ * h / 2) = (1 - exp (-γ * h)) / (1 + exp (-γ * h)) := by rw [← AlgoRule.tanh_eq, neg_mul]
  have L0 : 0 ≤ r * tanh (γ * h / 2) := mul_nonneg r0 (tanh_pos (by positivity)).le
  have C1 := fun e => (T.below (ω := 3 / 2) e).trans (hz e)
  have hL : r * tanh (γ * h / 2) * (1 + exp (-γ * h)) ≤ 4 * uu z g ^ 2 * (1 - exp (-γ * h)) * (a - 1) := by
    have p1 : 0 < 1 + exp (-γ * h) := by linarith
    have e : r * tanh (γ * h / 2) * (1 + exp (-γ * h)) = r * (1 - exp (-γ * h)) := by rw [th]; field_simp
    rw [e]
    calc r * (1 - exp (-γ * h)) ≤ 4 * uu z g ^ 2 * (a - 1) * (1 - exp (-γ * h)) := mul_le_mul_of_nonneg_right hr (by linarith)
      _ = _ := by ring
  have lw : lo z g ≤ min (1 - (19 / 16 * z + g) / 4) (1 + 3 / 4 / 4 * Gl (3 / 2))⁻¹ := min_le_min le_rfl (by unfold Gl; norm_num)
  constructor
  · obtain ⟨I, h1, Γ, h2, h3⟩ := halves_limit (m := m) (ω := 3 / 2) (a := a) (t := t) (L := r * tanh (γ * h / 2)) (z := z) (g := g) T (by norm_num)
      (by norm_num) sH posH h0 r3 r4 c0.le C1 hH (by positivity) (by linarith) loss a1 t0 L0
      (by rw [qe, show (3 / 2 / 8 : ℝ) = 3 / 16 by norm_num]; exact ha) (by rw [qe, ue]; exact hL)
    refine halves_matrix (by norm_num) T ⟨I, h1, Γ, fun y => ⟨?_, (h2 y).2⟩, h3⟩
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (inv_form posH h1 y)) (h2 y).1
    rw [qe, show (3 / 2 / 8 : ℝ) = 3 / 4 / 4 by norm_num]; exact lw
  · obtain ⟨I, V, -, hV, Γ, b1, l1⟩ := RevAHeat.split_all (m := m) (n := nv v) (H := H) (ζ := 3 / 4) (q := 19 / 16 * z + g)
      (a := a) (t := t) (L := r * tanh (γ * h / 2)) (T.pair (ω := 3 / 2) (by norm_num)) (by norm_num) sH posH h0 r3 r4 c0.le
      T.noise_mean (by norm_num) (fun e => by have := (T.pair (ω := 3 / 2) (by norm_num)).U_le e; norm_num at this ⊢; exact this)
      (by positivity) (by linarith) (fun x => by linarith [C1 x, hH x]) (fun e => by rw [T.noise_cov]; exact T.below e)
      (fun e => by rw [T.noise_cov]; exact loss e) a1 t0 L0 (by rw [show (3 / 4 / 4 : ℝ) = 3 / 16 by norm_num]; exact ha) (by rw [ue]; exact hL)
    have g' : ∀ b : E, Gs I V (0, b) = ⟪b, V b⟫ := fun b => by simp [Gs]
    have l00 : 0 ≤ lo z g := le_min u0.le (by norm_num)
    refine ⟨fun b => Γ (0, b), fun b => ⟨?_, ?_⟩, fun X hX => ?_⟩
    · have k := (b1 (0, b)).1
      rw [g'] at k
      have n0 : 0 ≤ ‖b‖ ^ 2 := sq_nonneg _
      calc _ ≤ lo z g * ⟪b, V b⟫ := mul_le_mul_of_nonneg_left (hV b).1 l00
        _ ≤ _ := mul_le_mul_of_nonneg_right lw (n0.trans (hV b).1)
        _ ≤ _ := k
    · have k := (b1 (0, b)).2
      rw [g'] at k
      have q : ⟪b, V b⟫ ≤ ‖b‖ ^ 2 / uu z g := by rw [le_div_iff₀ u0, mul_comm]; exact (hV b).2
      calc _ ≤ _ := k
        _ ≤ a * (‖b‖ ^ 2 / uu z g) := mul_le_mul_of_nonneg_left q (by linarith)
        _ = _ := by ring
    · obtain ⟨K, ρ, K0, ρ0, ρ1, k⟩ := l1 X hX
      refine ⟨K * (uu z g)⁻¹, ρ, by positivity, ρ0, ρ1, fun j b => ?_⟩
      have k := k j (0, b)
      rw [g'] at k
      simp only [NoiseLimit.lin, inner_zero_left, zero_add] at k
      have q : ⟪b, V b⟫ ≤ ‖b‖ ^ 2 / uu z g := by rw [le_div_iff₀ u0, mul_comm]; exact (hV b).2
      unfold chain2
      refine k.trans ?_
      calc _ ≤ K * ρ ^ j * (‖b‖ ^ 2 / uu z g) := mul_le_mul_of_nonneg_left q (by positivity)
        _ = _ := by ring

/-- **`thm:s-automatic`(i).** Let the step `h` satisfy the condition `Safe` and `h² H ≤ 1/2`. From every start with finite second moments the second moments of the positions
converge geometrically to one matrix between `0.716` and `1.267` times `H⁻¹`, and those of `b · v` to a number between `0.716 |b|²` and `1.767 |b|²`. -/
theorem Safe.keeps (S : Safe μ A γ h) (T : ∀ h, Half μ (fun a => h ^ 2 • A a) v h) (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫)
    (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (hγ : 0 < γ) (h0 : 0 < h) (cur : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ 1 / 2 * ‖x‖ ^ 2) :
    Keeps m H (chain2 μ (fun a => h ^ 2 • A a) v (3 / 2) H m h (exp (-γ * h)) √(1 - exp (-2 * γ * h))) 0.716 1.267 1.767 := by
  have T1 := WarmUp.half_one T
  have u : uu (4 / 3 * 0.4) (1 / 2) = 43 / 60 := by unfold uu; norm_num
  have heat : ∀ e, ∑ a, μ a * ⟪(h ^ 2 • A a) e, e⟫ ≤ 4 / 3 * 0.4 * ‖e‖ ^ 2 := fun e => by
    have k := mul_le_mul_of_nonneg_left (T1.rule_mean le_rfl e) (sq_nonneg h)
    have b : ∑ a, μ a * ⟪(h ^ 2 • A a) e, e⟫ = h ^ 2 * ∑ a, μ a * ⟪A a e, e⟫ := by
      rw [mul_sum]
      refine sum_congr rfl fun a _ => ?_
      change μ a * ⟪h ^ 2 • A a e, e⟫ = _
      rw [real_inner_smul_left]; ring
    rw [b]
    refine k.trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right S.heat (sq_nonneg _)
  have loss : ∀ e, ∑ a, μ a * ⟪(h ^ 2 • A a) e, e⟫ ≤
      1.03 * ⟪Cm μ (fun a => h ^ 2 • A a) (3 / 2) e, e⟫ + 4 / 3 * 0.41 * tanh (γ * h / 2) * ‖e‖ ^ 2 := fun e => by
    rw [kept_eq, lost_add_kept]
    have := S.tail e
    linarith
  have k := keeps_of_loss (m := m) (z := 4 / 3 * 0.4) (g := 1 / 2) (t := 1.03) (r := 4 / 3 * 0.41) (a := 1.2661) (T h) sH posH h0 hγ (by norm_num)
    (by norm_num) (by norm_num) cur heat (by norm_num) (by norm_num) loss (by norm_num) (by unfold Gu; norm_num) (by rw [u]; norm_num)
  exact keeps_mono posH (by unfold lo; rw [u]; norm_num) (by norm_num) (by rw [u]; norm_num) k

end bounds

end RTS.SafeStep
