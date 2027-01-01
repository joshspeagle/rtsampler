import RTS.HighDim.ExactGradients.LimitMapFollowsFlow
import RTS.HighDim.ExactGradients.TrajectoryFromLargeRadius
import RTS.Concentration.FixedStep.NoisyOrbitRadius
import RTS.Concentration.LimitMap.AdaptedDistance

/-!
# Global attraction of the refreshed limit map (paper: `hyp:L`, `thm:limit-chain`, `ass:C`)

The refreshed limit map `G h v K` sends `R` to the first component of the `K`-th iterate of `FF h v` from `(R, 0)`. For
`0 < ϑ₀ ≤ K h ≤ ϑ₁ < π/√2` and small `h` it has the fixed point `Rs h v` near `1`, with an expansion in `h` (`radii`), and a
number of trajectories that depends only on the bounded set halves the distance to it (`attract`, `extend`).
-/

open Real Set Filter Topology

namespace RTS.RadiusAttract

open LyapunovStep RadiusStep RadiusFlow RadiusMap RadiusFar RadiusSeries AdaptedDistance

theorem W_lip {R R' : ℝ} (h : 0 ≤ R) (h' : 0 ≤ R') : |W R - W R'| ≤ |R - R'| := by
  have hd : ∀ x ∈ Ici (0 : ℝ), HasDerivWithinAt W ((1 - x) * exp (-x)) (Ici 0) x := fun x _ => by
    have := (hasDerivAt_id x).fun_mul (hasDerivAt_id x).fun_neg.exp
    refine (this.congr_deriv ?_).hasDerivWithinAt
    simp only [id]; ring
  have hb : ∀ x ∈ Ici (0 : ℝ), ‖(1 - x) * exp (-x)‖ ≤ 1 := fun x hx => by
    have x0 : 0 ≤ x := hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]
    have := add_one_le_exp x
    rw [abs_le]; constructor <;> linarith
  have := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb h' h
  simpa using this

/-- **The fixed radius** for all small steps and all noise variances up to `vb`, with its expansion and its uniqueness. -/
theorem radii {vb : ℝ} (hv : 0 ≤ vb) : ∃ h₀, 0 < h₀ ∧ h₀ ≤ 1 ∧ ∃ C, 0 ≤ C ∧ ∃ Rs : ℝ → ℝ → ℝ, ∀ h v : ℝ, 0 < h → h ≤ h₀ →
    0 ≤ v → v ≤ vb → |Rs h v - 1| ≤ 1 / 4 ∧ |Rs h v - PP3 (h ^ 2) (v * h ^ 2)| ≤ C * h ^ 8 ∧ |Rs h v - 1| ≤ C * h ^ 2 ∧
      FF h v (Rs h v, 0) = (Rs h v, 0) ∧ ∀ R', |R' - 1| ≤ 1 / 4 → FF h v (R', 0) = (R', 0) → R' = Rs h v := by
  obtain ⟨r₀, r0, r1, C, C0, H⟩ := radius
  have w : 0 < 1 + vb := by linarith
  have h₀1 : r₀ / (1 + vb) ≤ 1 := by rw [div_le_one w]; linarith
  have key : ∀ h v : ℝ, 0 < h ∧ h ≤ r₀ / (1 + vb) ∧ 0 ≤ v ∧ v ≤ vb → ∃ R : ℝ, |R - 1| ≤ 1 / 4 ∧
      |R - PP3 (h ^ 2) (v * h ^ 2)| ≤ (C + 1) * (1 + vb) ^ 4 * h ^ 8 ∧ |R - 1| ≤ (C + 1) * (1 + vb) ^ 4 * h ^ 2 ∧
      FF h v (R, 0) = (R, 0) ∧ ∀ R', |R' - 1| ≤ 1 / 4 → FF h v (R', 0) = (R', 0) → R' = R := by
    rintro h v ⟨h0, hh, v0, v1⟩
    have h1 : h ≤ 1 := hh.trans h₀1
    have t0 : 0 < h ^ 2 := by positivity
    have s0 : 0 ≤ v * h ^ 2 := by positivity
    have e : h ^ 2 + v * h ^ 2 = (1 + v) * h ^ 2 := by ring
    have a1 : (1 + v) * h ^ 2 ≤ (1 + vb) * h ^ 2 := by gcongr
    have a2 : (1 + vb) * h ^ 2 ≤ r₀ := by
      rw [le_div_iff₀ w] at hh; nlinarith [mul_nonneg w.le (mul_nonneg h0.le (by linarith : 0 ≤ 1 - h))]
    obtain ⟨R, k1, k2, k3, k4⟩ := H (h ^ 2) (v * h ^ 2) t0 s0 (by linarith)
    have hR := abs_le.mp k1
    have fx : ∀ R', |R' - 1| ≤ 1 / 4 → (FF h v (R', 0) = (R', 0) ↔ EE (h ^ 2) (v * h ^ 2) R' = 0) := fun R' hR' => by
      have b := abs_le.mp hR'
      have m : (0 : ℝ) < R' - 0 ^ 2 := by norm_num; linarith [b.1]
      rw [← fixed_iff h0 (ZZ_pos h0 s0 m).ne', FF_eq h0 v0 (by simp; linarith [b.1])]
      constructor
      · intro q; exact congrArg Prod.fst q
      · intro q
        refine Prod.ext q ?_
        simp only [F2]; rw [fixed_ee h0 q]; ring
    have b1 : |R - PP3 (h ^ 2) (v * h ^ 2)| ≤ C * (1 + vb) ^ 4 * h ^ 8 := by
      refine k3.trans ?_
      calc C * (h ^ 2 + v * h ^ 2) ^ 4 ≤ C * ((1 + vb) * h ^ 2) ^ 4 := by rw [e]; gcongr
        _ = _ := by ring
    have w4 : 1 ≤ (1 + vb) ^ 4 := one_le_pow₀ (by linarith)
    refine ⟨R, k1, b1.trans (by gcongr; linarith), ?_, (fx R k1).mpr k2, fun R' h1' h2' => k4 R' h1' ((fx R' h1').mp h2')⟩
    -- the distance to one
    have p : |PP3 (h ^ 2) (v * h ^ 2) - 1| ≤ (1 + vb) * h ^ 2 := by
      refine le_trans ?_ a1
      rw [← e]
      have t1 : h ^ 2 ≤ 1 / 4 := by nlinarith
      have s1 : v * h ^ 2 ≤ 1 / 4 := by nlinarith
      generalize h ^ 2 = t at *
      generalize v * t = s at *
      have t0 := t0.le
      have a1 : t ^ 2 ≤ t / 4 := by nlinarith
      have a2 : t * s ≤ t / 4 := by nlinarith
      have a3 : s ^ 2 ≤ s / 4 := by nlinarith
      have a4 : t ^ 3 ≤ t / 16 := by nlinarith [mul_nonneg t0 t0]
      have a5 : s * t ^ 2 ≤ t / 16 := by nlinarith [mul_nonneg t0 t0, mul_nonneg t0 s0]
      have a6 : s ^ 2 * t ≤ t / 16 := by nlinarith [mul_nonneg s0 s0, mul_nonneg t0 s0]
      have a7 : s ^ 3 ≤ s / 16 := by nlinarith [mul_nonneg s0 s0]
      have b1 : 0 ≤ t ^ 2 := by positivity
      have b2 : 0 ≤ t * s := by positivity
      have b3 : 0 ≤ s ^ 2 := by positivity
      have b4 : 0 ≤ t ^ 3 := by positivity
      have b5 : 0 ≤ s * t ^ 2 := by positivity
      have b6 : 0 ≤ s ^ 2 * t := by positivity
      have b7 : 0 ≤ s ^ 3 := by positivity
      unfold PP3
      rw [abs_le]; constructor <;> linarith
    have q1 : h ^ 8 ≤ h ^ 2 := pow_le_pow_of_le_one h0.le h1 (by norm_num)
    have q2 : 1 + vb ≤ (1 + vb) ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
    calc |R - 1| = |(R - PP3 (h ^ 2) (v * h ^ 2)) + (PP3 (h ^ 2) (v * h ^ 2) - 1)| := by congr 1; ring
      _ ≤ C * (1 + vb) ^ 4 * h ^ 8 + (1 + vb) * h ^ 2 := (abs_add_le _ _).trans (add_le_add b1 p)
      _ ≤ C * (1 + vb) ^ 4 * h ^ 2 + (1 + vb) ^ 4 * h ^ 2 := by gcongr
      _ = _ := by ring
  choose! Rs hRs using key
  exact ⟨r₀ / (1 + vb), by positivity, h₀1, (C + 1) * (1 + vb) ^ 4, by positivity, Rs,
    fun h v h0 hh v0 v1 => hRs h v ⟨h0, hh, v0, v1⟩⟩

/-- Trajectories are Lipschitz in the start, uniformly in the step and in the noise. -/
theorem traj_lip {M ϑ₁ vb : ℝ} (M0 : 0 ≤ M) (ϑ0 : 0 ≤ ϑ₁) : ∃ h₁, 0 < h₁ ∧ ∃ Λ, 0 ≤ Λ ∧ ∀ (h v : ℝ) (k : ℕ) (z z' : ℝ × ℝ),
    0 < h → h ≤ h₁ → 0 ≤ v → v ≤ vb → k * h ≤ ϑ₁ → z ∈ XM M → z' ∈ XM M →
      ‖(FF h v)^[k] z - (FF h v)^[k] z'‖ ≤ Λ * ‖z - z'‖ := by
  obtain ⟨B, hBd⟩ : ∃ B, B = 1 + |vb| + (√M + ϑ₁) ^ 2 := ⟨_, rfl⟩
  have B2 : 0 ≤ (√M + ϑ₁) ^ 2 := sq_nonneg _
  have B4 := abs_nonneg vb
  have hB : 1 ≤ B := by linarith
  have B0 : 0 < B := by linarith
  refine ⟨1 / (1000 * B ^ 2), by positivity, exp (4 * B * ϑ₁), (exp_pos _).le,
    fun h v k z z' h0 hh v0 v1 hk hz hz' => ?_⟩
  have hh' : 1000 * B ^ 2 * h ≤ 1 := by rwa [le_div_iff₀ (by positivity), mul_comm] at hh
  have v1' : v ≤ B := by linarith [le_abs_self vb]
  have T1 : 1000 * (B * h) ≤ 1 := by nlinarith [mul_pos B0 h0]
  have reg : ∀ z ∈ XM M, ∀ j ≤ k, ((FF h v)^[j] z).2 ^ 2 ≤ ((FF h v)^[j] z).1 ∧ ((FF h v)^[j] z).1 ≤ B := fun z hz j hj => by
    obtain ⟨a, b, -⟩ := RadiusStep.iter_mem h0 v0 hz.1 j
    refine ⟨a, ?_⟩
    have jk : (j : ℝ) * h ≤ k * h := by have : (j : ℝ) ≤ k := by exact_mod_cast hj
                                        gcongr
    have : √((FF h v)^[j] z).1 ≤ √M + ϑ₁ := b.trans (by linarith [sqrt_le_sqrt hz.2])
    have := (sqrt_le_left (by positivity)).mp this
    linarith
  have g := gronwall (a := fun j => ‖(FF h v)^[j] z - (FF h v)^[j] z'‖) (a0 := ‖z - z'‖) (α := 4 * B * h)
    (β := 0) (by positivity) le_rfl (norm_nonneg _) (by simp) (n := k) (fun i hi => ?_) k le_rfl
  · refine g.trans ?_
    rw [mul_zero, add_zero, mul_comm]
    have e : exp (k * (4 * B * h)) ≤ exp (4 * B * ϑ₁) := exp_le_exp.mpr (by
      calc k * (4 * B * h) = 4 * B * (k * h) := by ring
        _ ≤ 4 * B * ϑ₁ := by gcongr)
    gcongr
  · obtain ⟨a1, a2⟩ := reg z hz i hi.le
    obtain ⟨a3, a4⟩ := reg z' hz' i hi.le
    simp only [Function.iterate_succ_apply']
    have s1 := step_diff hB h0 hh' v0 v1' a1 a2 a3 a4
    have s2 := field_lip hB a1 a2 a3 a4
    generalize (FF h v)^[i] z = y at *
    generalize (FF h v)^[i] z' = y' at *
    have n0 := norm_nonneg (y - y')
    have e : FF h v y - FF h v y' = (FF h v y - FF h v y' - (y - y') - h • (SturmFlow.field 1 y - SturmFlow.field 1 y')) +
        (y - y') + h • (SturmFlow.field 1 y - SturmFlow.field 1 y') := by abel
    have s3 : ‖h • (SturmFlow.field 1 y - SturmFlow.field 1 y')‖ ≤ h * (3 * B * ‖y - y'‖) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos h0]; gcongr
    have s4 : 40 * B ^ 2 * h ^ 2 * ‖y - y'‖ ≤ B * h * ‖y - y'‖ := by
      refine mul_le_mul_of_nonneg_right ?_ n0
      calc 40 * B ^ 2 * h ^ 2 = (40 * (B * h)) * (B * h) := by ring
        _ ≤ 1 * (B * h) := by gcongr; linarith
        _ = _ := one_mul _
    rw [e]
    refine (norm_add₃_le ..).trans ((add_le_add (add_le_add (s1.trans s4) le_rfl) s3).trans (le_of_eq (by ring)))

/-- The facts about one refreshed limit map `G h v K` that the concentration proof uses. -/
structure Att (M₀ M₁ τ Λ : ℝ) (N : ℕ) (h v : ℝ) (K : ℕ) (c : ℝ) : Prop where
  near : |c - 1| ≤ 1 / 4
  fix : FF h v (c, 0) = (c, 0)
  far : ∀ z : ℝ × ℝ, z.2 ^ 2 ≤ z.1 → M₀ ≤ z.1 → z.2 ≤ √z.1 / 2 → √((FF h v)^[K] z).1 ≤ √z.1 - τ
  inv : ∀ R, 0 ≤ R → R ≤ M₁ → G h v K R ≤ M₁
  lip : ∀ z z' : ℝ × ℝ, z ∈ XM M₁ → z' ∈ XM M₁ → ‖(FF h v)^[K] z - (FF h v)^[K] z'‖ ≤ Λ * ‖z - z'‖
  halve : ∀ R, 0 ≤ R → R ≤ M₁ → |(G h v K)^[N] R - c| ≤ 2⁻¹ * |R - c|

theorem G_nonneg {h v : ℝ} (h0 : 0 < h) (v0 : 0 ≤ v) (K : ℕ) {R : ℝ} (hR : 0 ≤ R) : 0 ≤ G h v K R :=
  (sq_nonneg _).trans (RadiusStep.iter_mem h0 v0 (z := (R, 0)) (by simpa using hR) K).1

theorem G_fix {h v c : ℝ} (K : ℕ) (hc : FF h v (c, 0) = (c, 0)) : G h v K c = c := by
  rw [G, Function.iterate_fixed hc]

set_option maxHeartbeats 1000000 in
/-- **Global attraction of the refreshed limit map**, uniformly over `ϑ₀ ≤ K h ≤ ϑ₁ < π/√2`, `h ≤ h₀` and `σ² ≤ vb`. -/
theorem attract {ϑ₀ ϑ₁ vb : ℝ} (hϑ : 0 < ϑ₀) (hϑ₁ : ϑ₁ * √2 < π) (h01 : ϑ₀ ≤ ϑ₁) (hv : 0 ≤ vb) :
    ∃ M₀, 1 ≤ M₀ ∧ ∃ C, 0 ≤ C ∧ ∃ Rs : ℝ → ℝ → ℝ, ∀ M, ∃ M₁, M ≤ M₁ ∧ M₀ ≤ M₁ ∧ 5 ≤ M₁ ∧ ∃ h₀, 0 < h₀ ∧ h₀ ≤ 1 ∧ ∃ Λ, 0 ≤ Λ ∧
      ∃ N, N ≠ 0 ∧ ∀ (h v : ℝ) (K : ℕ), 0 < h → h ≤ h₀ → 0 ≤ v → v ≤ vb → ϑ₀ ≤ K * h → K * h ≤ ϑ₁ →
        Att M₀ M₁ (ϑ₀ / 8) Λ N h v K (Rs h v) ∧ |Rs h v - PP3 (h ^ 2) (v * h ^ 2)| ≤ C * h ^ 8 ∧ |Rs h v - 1| ≤ C * h ^ 2 := by
  have ϑ0 : 0 ≤ ϑ₁ := hϑ.le.trans h01
  obtain ⟨M₀, hM₀, h1, h10, h11, hfar⟩ := far (Γ := vb) hϑ ϑ0 hv
  obtain ⟨h2, h20, h21, C, C0, Rs, hRs⟩ := radii hv
  obtain ⟨r, r0, r1, q, q0, q1, h3, h30, hcon⟩ := contract (vb := vb) hϑ hϑ₁ h01
  refine ⟨M₀, hM₀, C, C0, Rs, fun M => ?_⟩
  obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = 5 + |M| + (√M₀ + ϑ₁) ^ 2 := ⟨_, rfl⟩
  have m1 := abs_nonneg M
  have m2 : 0 ≤ (√M₀ + ϑ₁) ^ 2 := sq_nonneg _
  have M0 : 0 ≤ M₁ := by linarith
  have m3 : M₀ ≤ (√M₀ + ϑ₁) ^ 2 := by nlinarith [sq_sqrt (by linarith : 0 ≤ M₀), sqrt_nonneg M₀]
  obtain ⟨h4, h40, C1, C10, hcl⟩ := close (vb := vb) M0 ϑ0
  obtain ⟨h5, h50, Λ, Λ0, hΛ⟩ := traj_lip (vb := vb) M0 ϑ0
  obtain ⟨δ, δ0, hδ⟩ := uniform_drop M₁ hϑ hϑ₁.le r0
  obtain ⟨n₁, hn₁⟩ := exists_nat_gt (2 / δ)
  obtain ⟨j₀, hj₀⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 8) q1
  obtain ⟨h₀, a0, a1, a2, a3, a4, a5, a6, a7⟩ : ∃ h₀, 0 < h₀ ∧ h₀ ≤ h1 ∧ h₀ ≤ h2 ∧ h₀ ≤ h3 ∧ h₀ ≤ h4 ∧ h₀ ≤ h5 ∧
      C1 * h₀ ≤ δ / 2 ∧ C * h₀ ≤ r / 2 := by
    refine ⟨min h1 (min h2 (min h3 (min h4 (min h5 (min (δ / 2 / (C1 + 1)) (r / 2 / (C + 1))))))), by positivity, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_⟩
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_left _ _))))
    · have : min h1 (min h2 (min h3 (min h4 (min h5 (min (δ / 2 / (C1 + 1)) (r / 2 / (C + 1))))))) ≤ δ / 2 / (C1 + 1) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_left _ _)))))
      rw [le_div_iff₀ (by positivity)] at this
      have p : 0 < min h1 (min h2 (min h3 (min h4 (min h5 (min (δ / 2 / (C1 + 1)) (r / 2 / (C + 1))))))) := by positivity
      linarith
    · have : min h1 (min h2 (min h3 (min h4 (min h5 (min (δ / 2 / (C1 + 1)) (r / 2 / (C + 1))))))) ≤ r / 2 / (C + 1) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_right _ _)))))
      rw [le_div_iff₀ (by positivity)] at this
      have p : 0 < min h1 (min h2 (min h3 (min h4 (min h5 (min (δ / 2 / (C1 + 1)) (r / 2 / (C + 1))))))) := by positivity
      linarith
  refine ⟨M₁, by linarith [le_abs_self M], by linarith, by linarith, h₀, a0, a1.trans h11, Λ, Λ0, n₁ + j₀ + 1, by omega,
    fun h v K h0 hh v0 v1 k0 k1 => ?_⟩
  have hle1 : h ≤ 1 := hh.trans (a1.trans h11)
  obtain ⟨c1, c2, c3, c4, -⟩ := hRs h v h0 (hh.trans a2) v0 v1
  obtain ⟨d1, d2⟩ := hcon h v K h0 (hh.trans a3) v0 v1 k0 k1
  have vh : v * h ≤ vb := by nlinarith
  have far' := fun z => hfar h v K z h0 (hh.trans a1) v0 vh k0 k1
  have cr : |Rs h v - 1| ≤ r / 2 := by
    refine c3.trans (le_trans ?_ a7)
    have : h ^ 2 ≤ h₀ := by nlinarith
    gcongr
  have Gc : G h v K (Rs h v) = Rs h v := G_fix K c4
  -- the bounded region is invariant
  have inv : ∀ R, 0 ≤ R → R ≤ M₁ → G h v K R ≤ M₁ := fun R R0 R1 => by
    have g0 := G_nonneg h0 v0 K R0
    rcases le_or_gt M₀ R with hR | hR
    · have := far' (R, 0) (by simpa using R0) hR (by simp; positivity)
      have : √(G h v K R) ≤ √R := this.trans (by simp; linarith)
      exact ((sqrt_le_sqrt_iff R0).mp this).trans R1
    · have := (RadiusStep.iter_mem h0 v0 (z := (R, 0)) (by simpa using R0) K).2.1
      have : √(G h v K R) ≤ √M₀ + ϑ₁ := this.trans (add_le_add (sqrt_le_sqrt hR.le) k1)
      have := (sqrt_le_left (by positivity)).mp this
      linarith
  have orb : ∀ R, 0 ≤ R → R ≤ M₁ → ∀ n, 0 ≤ (G h v K)^[n] R ∧ (G h v K)^[n] R ≤ M₁ := fun R R0 R1 n => by
    induction n with
    | zero => exact ⟨R0, R1⟩
    | succ n ih => rw [Function.iterate_succ_apply']; exact ⟨G_nonneg h0 v0 K ih.1, inv _ ih.1 ih.2⟩
  -- the local contraction
  have ball : ∀ R, |R - 1| ≤ r → |G h v K R - 1| ≤ r := fun R hR => by
    have := d1 R 1 hR (by simpa using r0.le)
    calc |G h v K R - 1| = |(G h v K R - G h v K 1) + (G h v K 1 - 1)| := by congr 1; ring
      _ ≤ q * |R - 1| + (1 - q) * r := (abs_add_le _ _).trans (add_le_add this d2)
      _ ≤ q * r + (1 - q) * r := by gcongr
      _ = r := by ring
  have loc : ∀ R, |R - 1| ≤ r → ∀ n, |(G h v K)^[n] R - 1| ≤ r ∧ |(G h v K)^[n] R - Rs h v| ≤ q ^ n * |R - Rs h v| :=
      fun R hR n => by
    induction n with
    | zero => simpa using hR
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨ball _ ih.1, ?_⟩
      have := d1 _ (Rs h v) ih.1 (by linarith)
      rw [Gc] at this
      calc _ ≤ q * |(G h v K)^[n] R - Rs h v| := this
        _ ≤ q * (q ^ n * |R - Rs h v|) := by gcongr; exact ih.2
        _ = _ := by rw [pow_succ]; ring
  -- the middle region is left after finitely many trajectories
  have gain : ∀ R, 0 ≤ R → R ≤ M₁ → r ≤ |R - 1| → W R + δ / 2 ≤ W (G h v K R) := fun R R0 R1 hR => by
    have u := hδ (K * h) R k0 k1 R0 R1 hR
    have w := (norm_fst_le _).trans (hcl h v R K h0 (hh.trans a4) v0 v1 R0 R1 k1)
    rw [Prod.fst_sub, Real.norm_eq_abs] at w
    have p0 : 0 ≤ (Phi (K * h) R).1 := (sq_nonneg _).trans (Phi_mem R0 (K * h)).1
    have := abs_le.mp ((W_lip (G_nonneg h0 v0 K R0) p0).trans w)
    have s : C1 * h ≤ δ / 2 := le_trans (by gcongr) a6
    linarith [this.1]
  have reach : ∀ R, 0 ≤ R → R ≤ M₁ → ∃ k ≤ n₁, |(G h v K)^[k] R - 1| ≤ r := fun R R0 R1 => by
    by_contra hc
    push Not at hc
    have up : ∀ k ≤ n₁, W R + k * (δ / 2) ≤ W ((G h v K)^[k] R) := fun k => by
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [Function.iterate_succ_apply']
        have o := orb R R0 R1 k
        have := gain _ o.1 o.2 (hc k (by omega)).le
        push_cast; linarith [ih (by omega)]
    have a := up n₁ le_rfl
    have b := W_le_one (orb R R0 R1 n₁).1
    have c := W_nonneg R0
    rw [div_lt_iff₀ δ0] at hn₁
    linarith
  refine ⟨⟨c1, c4, far', inv, fun z z' => hΛ h v K z z' h0 (hh.trans a5) v0 v1 k1, fun R R0 R1 => ?_⟩, c2, c3⟩
  have qp : ∀ m, j₀ ≤ m → q ^ m ≤ 1 / 8 := fun m hm => (pow_le_pow_of_le_one q0 q1.le hm).trans hj₀.le
  rcases le_or_gt |R - 1| r with hR | hR
  · refine (loc R hR _).2.trans ?_
    gcongr
    exact (qp _ (by omega)).trans (by norm_num)
  · obtain ⟨k, k2, k3⟩ := reach R R0 R1
    have e : (G h v K)^[n₁ + j₀ + 1] R = (G h v K)^[n₁ + j₀ + 1 - k] ((G h v K)^[k] R) := by
      rw [← Function.iterate_add_apply]; congr 1; omega
    rw [e]
    have b1 : |(G h v K)^[k] R - Rs h v| ≤ 3 / 2 * r := by
      rw [abs_le] at k3 cr ⊢; constructor <;> linarith [k3.1, k3.2, cr.1, cr.2]
    have b2 : r / 2 ≤ |R - Rs h v| := by
      have := abs_sub_abs_le_abs_sub (R - 1) (Rs h v - 1)
      rw [sub_sub_sub_cancel_right] at this
      linarith
    calc _ ≤ q ^ (n₁ + j₀ + 1 - k) * |(G h v K)^[k] R - Rs h v| := (loc _ k3 _).2
      _ ≤ 1 / 8 * (3 / 2 * r) := by gcongr; exact qp _ (by omega)
      _ ≤ _ := by linarith

/-- The halving property extends from `[0, M₁]` to every bounded set. -/
theorem extend {G : ℝ → ℝ} {c M₀ M₁ τ Λ : ℝ} {N : ℕ} (τ0 : 0 < τ) (Λ0 : 0 ≤ Λ) (hM : M₀ ≤ M₁) (h5 : 5 ≤ M₁)
    (hc : |c - 1| ≤ 1 / 4)
    (hpos : ∀ R, 0 ≤ R → 0 ≤ G R) (hfar : ∀ R, 0 ≤ R → M₀ ≤ R → √(G R) ≤ √R - τ) (hinv : ∀ R, 0 ≤ R → R ≤ M₁ → G R ≤ M₁)
    (hfix : G c = c) (hlip : ∀ R R', 0 ≤ R → R ≤ M₁ → 0 ≤ R' → R' ≤ M₁ → |G R - G R'| ≤ Λ * |R - R'|)
    (hN : ∀ R, 0 ≤ R → R ≤ M₁ → |G^[N] R - c| ≤ 2⁻¹ * |R - c|) (M : ℝ) :
    ∃ n, n ≠ 0 ∧ ∀ R, 0 ≤ R → R ≤ M → |G^[n] R - c| ≤ 2⁻¹ * |R - c| := by
  have hc' := abs_le.mp hc
  have c0 : 0 ≤ c := by linarith [hc'.1]
  have c1 : c ≤ M₁ := by linarith [hc'.2]
  obtain ⟨n₂, hn₂⟩ := exists_nat_gt (√M / τ)
  rw [div_lt_iff₀ τ0] at hn₂
  have orb : ∀ R, 0 ≤ R → ∀ n, 0 ≤ G^[n] R := fun R R0 n => by
    induction n with
    | zero => exact R0
    | succ n ih => rw [Function.iterate_succ_apply']; exact hpos _ ih
  have stay : ∀ R, 0 ≤ R → R ≤ M₁ → ∀ n, G^[n] R ≤ M₁ := fun R R0 R1 n => by
    induction n with
    | zero => exact R1
    | succ n ih => rw [Function.iterate_succ_apply']; exact hinv _ (orb R R0 n) ih
  -- every start in `[0, M]` is in `[0, M₁]` after `n₂` trajectories
  have enter : ∀ R, 0 ≤ R → R ≤ M → G^[n₂] R ≤ M₁ := fun R R0 R1 => by
    have key : ∀ n, G^[n] R ≤ M₁ ∨ √(G^[n] R) ≤ √R - n * τ := fun n => by
      induction n with
      | zero => right; simp
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        rcases ih with ih | ih
        · left; exact hinv _ (orb R R0 n) ih
        · rcases le_or_gt (G^[n] R) M₁ with q | q
          · left; exact hinv _ (orb R R0 n) q
          · right
            have := hfar _ (orb R R0 n) (hM.trans q.le)
            push_cast; linarith
    rcases key n₂ with q | q
    · exact q
    · have := sqrt_nonneg (G^[n₂] R)
      linarith [sqrt_le_sqrt R1]
  have grow : ∀ R, 0 ≤ R → R ≤ M₁ → ∀ n, |G^[n] R - c| ≤ Λ ^ n * |R - c| := fun R R0 R1 n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have := hlip _ c (orb R R0 n) (stay R R0 R1 n) c0 c1
      rw [hfix] at this
      calc _ ≤ Λ * (Λ ^ n * |R - c|) := this.trans (by gcongr)
        _ = _ := by rw [pow_succ]; ring
  have half : ∀ j R, 0 ≤ R → R ≤ M₁ → |G^[j * N] R - c| ≤ (1 / 2) ^ j * |R - c| := fun j R R0 R1 => by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show (j + 1) * N = N + j * N by ring, Function.iterate_add_apply]
      refine (hN _ (orb R R0 _) (stay R R0 R1 _)).trans ?_
      calc _ ≤ 2⁻¹ * ((1 / 2) ^ j * |R - c|) := by gcongr
        _ = _ := by rw [pow_succ]; ring
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (2 * (Λ ^ n₂ + M₁)) by positivity)
      (by norm_num : (1 / 2 : ℝ) < 1)
  rw [lt_div_iff₀ (by positivity)] at hj
  have p0 : 0 ≤ (1 / 2 : ℝ) ^ j := by positivity
  have p1 : 0 ≤ Λ ^ n₂ := by positivity
  refine ⟨(j + 1) * N + n₂ + (if N = 0 ∧ n₂ = 0 then 1 else 0), ?_, fun R R0 R1 => ?_⟩
  · split_ifs with q
    · omega
    · rcases Nat.eq_zero_or_pos N with a | a
      · have : n₂ ≠ 0 := fun b => q ⟨a, b⟩
        omega
      · have : 0 < (j + 1) * N := by positivity
        omega
  · have n20 : n₂ ≠ 0 := fun q => by
      rw [q] at hn₂; simp at hn₂; linarith [sqrt_nonneg M]
    rw [if_neg (by tauto), add_zero, Function.iterate_add_apply]
    have e := enter R R0 R1
    refine (half (j + 1) _ (orb R R0 n₂) e).trans ?_
    have hj2 : (1 / 2 : ℝ) ^ (j + 1) = (1 / 2) ^ j / 2 := by rw [pow_succ]; ring
    rw [hj2]
    rcases le_or_gt R M₁ with q | q
    · have := grow R R0 q n₂
      have a0 := abs_nonneg (R - c)
      calc _ ≤ (1 / 2) ^ j / 2 * (Λ ^ n₂ * |R - c|) := by gcongr
        _ = (1 / 2) ^ j * Λ ^ n₂ / 2 * |R - c| := by ring
        _ ≤ 2⁻¹ * |R - c| := by
          gcongr
          nlinarith [mul_nonneg p0 (by linarith : 0 ≤ M₁)]
    · have a1 : |G^[n₂] R - c| ≤ M₁ := by
        have := orb R R0 n₂
        rw [abs_le]; constructor <;> linarith
      have a2 : 15 / 4 ≤ |R - c| := le_trans (by linarith [hc'.2]) (le_abs_self _)
      calc _ ≤ (1 / 2) ^ j / 2 * M₁ := by gcongr
        _ ≤ 1 := by nlinarith [mul_nonneg p0 p1]
        _ ≤ _ := by linarith

end RTS.RadiusAttract
