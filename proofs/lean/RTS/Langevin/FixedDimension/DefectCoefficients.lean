import RTS.Bias.AveragedStep.NoisyKickExpansions
import RTS.Langevin.FixedDimension.EvenTaylor
/-!
# The weighted expansion of the defect integrand (tool for `res:finiteD`(i))

`Ψ θ a v u = Z(a+v, u)^{-(D-1)} exp ((D-1)/2 (1-θ) ⟪a, u + K_{a+v} u⟫)` is the exponential of minus the energy error of a kick
with field `a + v`. In the scaling `a = s² b`, noise `s v`, `θ = s² e`, the difference `Ψ θ a v u - Ψ θ 0 v u` is expanded up to
`O(s⁵)` for fixed parameters (`expand`).
-/
open Real Filter Topology Asymptotics Finset
open scoped RealInnerProductSpace ContDiff Nat

namespace RTS.FinDCoef
open Sampler AvgKick AvgExpand AvgKickMean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
local notation "nn" => (cod E : ℝ)

/-- The exponential of minus the energy error. -/
noncomputable def Psi (θ : ℝ) (a v u : E) : ℝ := Jt (a + v) u * exp (nn / 2 * (1 - θ) * ⟪a, u + Ut (a + v) u⟫)

/-- `P_u a · P_u v` -/
noncomputable def xx (a v u : E) : ℝ := ⟪a, v⟫ - ⟪u, a⟫ * ⟪u, v⟫

/-- The coefficient of order four. -/
noncomputable def c4 (θ : ℝ) (a v u : E) : ℝ :=
  nn * (-(θ * ⟪u, a⟫) + ⟪u, a⟫ * pp v u / 12 + 5 / 12 * ⟪u, v⟫ * xx a v u) + nn ^ 2 / 2 * ⟪u, v⟫ * xx a v u

theorem O_pow {i j : ℕ} (h : j ≤ i) : (fun s : ℝ => s ^ i) =O[𝓝 0] fun s => s ^ j := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with s hs
  rw [mem_closedBall_zero_iff, norm_eq_abs] at hs
  rw [norm_pow, norm_pow, one_mul, norm_eq_abs]
  exact pow_le_pow_of_le_one (abs_nonneg s) hs h

theorem O_cont {f : ℝ → ℝ} (hf : Continuous f) (i : ℕ) : (fun s : ℝ => s ^ i * f s) =O[𝓝 0] fun s => s ^ i := by
  have h2 : f =O[𝓝 0] fun _ => (1 : ℝ) := (hf.tendsto 0).isBigO_one ℝ
  simpa using (isBigO_refl (fun s : ℝ => s ^ i) (𝓝 0)).mul h2

theorem O_bound {f : ℝ → ℝ} {C : ℝ} {k : ℕ} (h : ∀ s : ℝ, |s| ≤ 1 → |f s| ≤ C * |s| ^ k) : f =O[𝓝 0] fun s => s ^ k := by
  refine IsBigO.of_bound C ?_
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with s hs
  rw [mem_closedBall_zero_iff, norm_eq_abs] at hs
  simpa [norm_pow] using h s hs

/-- Second-order expansion of the exponential of a small function. -/
theorem O_exp {f : ℝ → ℝ} {k : ℕ} (hk : 1 ≤ k) (hf : f =O[𝓝 0] fun s => s ^ k) :
    (fun s => exp (f s) - 1 - f s) =O[𝓝 0] fun s => s ^ (2 * k) := by
  have ht : Tendsto f (𝓝 0) (𝓝 0) := by
    refine hf.trans_tendsto ?_
    have := (continuous_pow k : Continuous fun s : ℝ => s ^ k).tendsto 0
    rwa [zero_pow (by omega)] at this
  have h := (Real.exp_sub_sum_range_isBigO_pow 2).comp_tendsto ht
  have h2 : (fun s => f s ^ 2) =O[𝓝 0] fun s => (s ^ k) ^ 2 := hf.pow 2
  refine (IsBigO.trans ?_ h2).trans (isBigO_of_le _ fun s => by rw [← pow_mul, mul_comm])
  refine h.congr_left fun s => ?_
  simp [sum_range_succ]; ring

/-- The normalizer up to fourth order. -/
noncomputable def PL (p q : ℝ) : ℝ := p + q / 2 - p * q / 3 + (2 * p ^ 2 * q - q ^ 2) / 12

section fixed
variable (b v : E) (u : Dir E) (e : ℝ)

theorem norm_w {s : ℝ} (hs : |s| ≤ 1) : ‖s ^ 2 • b + s • v‖ ≤ (‖b‖ + ‖v‖) * |s| := by
  have h1 : ‖s ^ 2 • b‖ ≤ |s| * ‖b‖ := by
    rw [norm_smul, norm_pow, norm_eq_abs]
    have : |s| ^ 2 ≤ |s| := by nlinarith [abs_nonneg s]
    gcongr
  have h2 : ‖s • v‖ = |s| * ‖v‖ := by rw [norm_smul, norm_eq_abs]
  calc _ ≤ ‖s ^ 2 • b‖ + ‖s • v‖ := norm_add_le _ _
    _ ≤ _ := by rw [h2]; linarith

theorem log_w : (fun s : ℝ => log (ZK (s ^ 2 • b + s • v) u) - PL ⟪(u : E), s ^ 2 • b + s • v⟫ (pp (s ^ 2 • b + s • v) u))
    =O[𝓝 0] fun s => s ^ 5 := by
  refine O_bound (C := 24 * (‖b‖ + ‖v‖) ^ 5) fun s hs => ?_
  refine (log_five (s ^ 2 • b + s • v) u).trans ?_
  have := pow_le_pow_left₀ (norm_nonneg _) (norm_w b v hs) 5
  rw [mul_pow] at this
  linarith

theorem log_v : (fun s : ℝ => log (ZK (s • v) u) - PL ⟪(u : E), s • v⟫ (pp (s • v) u)) =O[𝓝 0] fun s => s ^ 5 := by
  have := log_w (0 : E) v u
  simpa using this

theorem kick_w : (fun s : ℝ => ⟪b, (KK (s ^ 2 • b + s • v) u : E) - u - k1 (s ^ 2 • b + s • v) u - k2 (s ^ 2 • b + s • v) u⟫)
    =O[𝓝 0] fun s => s ^ 3 := by
  refine O_bound (C := ‖b‖ * (9 * (‖b‖ + ‖v‖) ^ 3)) fun s hs => ?_
  refine (abs_real_inner_le_norm _ _).trans ?_
  have h1 := kick_three (s ^ 2 • b + s • v) u
  have := pow_le_pow_left₀ (norm_nonneg _) (norm_w b v hs) 3
  rw [mul_pow] at this
  rw [mul_assoc]
  gcongr
  linarith

theorem in_u (s : ℝ) : ⟪(u : E), s ^ 2 • b + s • v⟫ = s ^ 2 * ⟪(u : E), b⟫ + s * ⟪(u : E), v⟫ := by
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]

theorem pp_w (s : ℝ) : pp (s ^ 2 • b + s • v) (u : E) =
    s ^ 2 * pp v u + 2 * s ^ 3 * xx b v u + s ^ 4 * pp b u := by
  rw [pp, in_u, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, pp, pp, xx, mul_pow, mul_pow,
    norm_eq_abs, norm_eq_abs, sq_abs, sq_abs]
  ring

theorem in_k1 (s : ℝ) : ⟪b, k1 (s ^ 2 • b + s • v) (u : E)⟫ = s ^ 2 * pp b u + s * xx b v u := by
  rw [k1, inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, in_u,
    real_inner_self_eq_norm_sq, real_inner_comm (u : E) b, pp, xx]
  ring

theorem in_k2 (s : ℝ) : ⟪b, k2 (s ^ 2 • b + s • v) (u : E)⟫ =
    1 / 2 * (-(pp (s ^ 2 • b + s • v) (u : E) * ⟪(u : E), b⟫) -
      ⟪(u : E), s ^ 2 • b + s • v⟫ * (s ^ 2 * pp b u + s * xx b v u)) := by
  rw [k2, real_inner_smul_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right, in_k1, real_inner_comm (u : E) b]
  ring

/-- The exponent of `Ψ`. -/
noncomputable def expA (s : ℝ) : ℝ := nn / 2 * (1 - s ^ 2 * e) * ⟪s ^ 2 • b, (u : E) + KK (s ^ 2 • b + s • v) u⟫ -
  nn * log (ZK (s ^ 2 • b + s • v) u)
/-- The exponent for `a = 0`. -/
noncomputable def expB (s : ℝ) : ℝ := -(nn * log (ZK (s • v) u))
/-- The leading part of the difference of the exponents. -/
noncomputable def lead (s : ℝ) : ℝ := nn * (-(1 / 2) * s ^ 3 * xx b v u +
  s ^ 4 * (-(e * ⟪(u : E), b⟫) + ⟪(u : E), b⟫ * pp v u / 12 + 5 / 12 * ⟪(u : E), v⟫ * xx b v u))

/-- The polynomial identity behind the expansion. -/
theorem algebra (n s al be x y z e L₁ L₂ K : ℝ) :
    n / 2 * (1 - s ^ 2 * e) * (s ^ 2 * (2 * al + (s ^ 2 * z + s * x) + 1 / 2 * (-((s ^ 2 * y + 2 * s ^ 3 * x + s ^ 4 * z) * al) -
      (s ^ 2 * al + s * be) * (s ^ 2 * z + s * x)) + K)) - n * L₁ + n * L₂ -
      n * (-(1 / 2) * s ^ 3 * x + s ^ 4 * (-(e * al) + al * y / 12 + 5 / 12 * be * x)) =
    s ^ 5 * (-al * be * n * y / 3 - al * n * x / 12 - be ^ 2 * n * x / 3 + be * n * z / 12 - e * n * x / 2 + n * x * y / 3 +
      s ^ 3 * (-al ^ 2 * n * z / 6 + al * e * n * z / 2 + n * z ^ 2 / 12) +
      s ^ 2 * (-al ^ 2 * n * x / 3 - al * be * n * z / 3 + 3 * al * e * n * x / 4 + be * e * n * z / 4 + n * x * z / 3) +
      s * (-al ^ 2 * n * y / 6 - 2 * al * be * n * x / 3 + al * e * n * y / 4 - al * n * z / 6 - be ^ 2 * n * z / 6 +
        be * e * n * x / 4 - e * n * z / 2 + n * x ^ 2 / 3 + n * y * z / 6)) -
    n * (L₁ - PL (s ^ 2 * al + s * be) (s ^ 2 * y + 2 * s ^ 3 * x + s ^ 4 * z)) +
    n * (L₂ - PL (s * be) (s ^ 2 * y)) + s ^ 2 * (n / 2 * (1 - s ^ 2 * e)) * K := by
  unfold PL; ring

theorem pp_v (s : ℝ) : pp (s • v) (u : E) = s ^ 2 * pp v u := by
  rw [pp, norm_smul, real_inner_smul_right, pp, mul_pow, norm_eq_abs, sq_abs]; ring

theorem diff_O : (fun s => expA b v u e s - expB v u s - lead b v u e s) =O[𝓝 0] fun s => s ^ 5 := by
  have h1 := (log_w b v u).const_mul_left nn
  have h2 := (log_v v u).const_mul_left nn
  have h3 : (fun s : ℝ => s ^ 2 * (nn / 2 * (1 - s ^ 2 * e)) *
      ⟪b, (KK (s ^ 2 • b + s • v) u : E) - u - k1 (s ^ 2 • b + s • v) u - k2 (s ^ 2 • b + s • v) u⟫) =O[𝓝 0] fun s => s ^ 5 := by
    have h := (O_cont (f := fun s : ℝ => nn / 2 * (1 - s ^ 2 * e)) (by fun_prop) 2).mul (kick_w b v u)
    exact h.congr_right fun s => by ring
  have h4 := O_cont (f := fun s : ℝ => (-⟪(u : E), b⟫ * ⟪(u : E), v⟫ * nn * pp v u / 3 - ⟪(u : E), b⟫ * nn * xx b v u / 12 -
      ⟪(u : E), v⟫ ^ 2 * nn * xx b v u / 3 + ⟪(u : E), v⟫ * nn * pp b u / 12 - e * nn * xx b v u / 2 + nn * xx b v u *
          pp v u / 3 +
      s ^ 3 * (-⟪(u : E), b⟫ ^ 2 * nn * pp b u / 6 + ⟪(u : E), b⟫ * e * nn * pp b u / 2 + nn * pp b u ^ 2 / 12) +
      s ^ 2 * (-⟪(u : E), b⟫ ^ 2 * nn * xx b v u / 3 - ⟪(u : E), b⟫ * ⟪(u : E), v⟫ * nn * pp b u / 3 +
        3 * ⟪(u : E), b⟫ * e * nn * xx b v u / 4 + ⟪(u : E), v⟫ * e * nn * pp b u / 4 + nn * xx b v u * pp b u / 3) +
      s * (-⟪(u : E), b⟫ ^ 2 * nn * pp v u / 6 - 2 * ⟪(u : E), b⟫ * ⟪(u : E), v⟫ * nn * xx b v u / 3 +
        ⟪(u : E), b⟫ * e * nn * pp v u / 4 - ⟪(u : E), b⟫ * nn * pp b u / 6 - ⟪(u : E), v⟫ ^ 2 * nn * pp b u / 6 +
        ⟪(u : E), v⟫ * e * nn * xx b v u / 4 - e * nn * pp b u / 2 + nn * xx b v u ^ 2 / 3 + nn * pp v u * pp b u / 6)))
            (by fun_prop) 5
  refine (((h4.sub h1).add h2).add h3).congr_left fun s => ?_
  have hK : ⟪s ^ 2 • b, (u : E) + KK (s ^ 2 • b + s • v) u⟫ = s ^ 2 * (2 * ⟪(u : E), b⟫ + (s ^ 2 * pp b u + s * xx b v u) +
      1 / 2 * (-((s ^ 2 * pp v u + 2 * s ^ 3 * xx b v u + s ^ 4 * pp b u) * ⟪(u : E), b⟫) -
        (s ^ 2 * ⟪(u : E), b⟫ + s * ⟪(u : E), v⟫) * (s ^ 2 * pp b u + s * xx b v u)) +
      ⟪b, (KK (s ^ 2 • b + s • v) u : E) - u - k1 (s ^ 2 • b + s • v) u - k2 (s ^ 2 • b + s • v) u⟫) := by
    have e2 := in_k2 b v u s
    rw [pp_w, in_u] at e2
    have e1 := in_k1 b v u s
    rw [real_inner_smul_left, inner_add_right, inner_sub_right, inner_sub_right, inner_sub_right, real_inner_comm (u : E) b]
    linear_combination s ^ 2 * (e1 + e2)
  have hB : ⟪(u : E), s • v⟫ = s * ⟪(u : E), v⟫ := real_inner_smul_right _ _ _
  rw [expA, expB, lead, hK, hB, pp_v, pp_w, in_u]
  linear_combination -(algebra nn s ⟪(u : E), b⟫ ⟪(u : E), v⟫ (xx b v u) (pp v u) (pp b u) e
    (log (ZK (s ^ 2 • b + s • v) u)) (log (ZK (s • v) u))
    ⟪b, (KK (s ^ 2 • b + s • v) u : E) - u - k1 (s ^ 2 • b + s • v) u - k2 (s ^ 2 • b + s • v) u⟫)

theorem lead_O : lead b v u e =O[𝓝 0] fun s => s ^ 3 := by
  refine (O_cont (f := fun s : ℝ => nn * (-(1 / 2) * xx b v u +
    s * (-(e * ⟪(u : E), b⟫) + ⟪(u : E), b⟫ * pp v u / 12 + 5 / 12 * ⟪(u : E), v⟫ * xx b v u))) (by fun_prop) 3).congr_left
      fun s => ?_
  rw [lead]; ring

theorem expB_O : (fun s => expB v u s + nn * ⟪(u : E), v⟫ * s) =O[𝓝 0] fun s => s ^ 2 := by
  have h1 := ((log_v v u).const_mul_left nn).trans (O_pow (show 2 ≤ 5 by norm_num))
  have h2 := O_cont (f := fun s : ℝ => -nn * (pp v u / 2 - s * ⟪(u : E), v⟫ * pp v u / 3 +
    (2 * s ^ 2 * ⟪(u : E), v⟫ ^ 2 * pp v u - s ^ 2 * pp v u ^ 2) / 12)) (by fun_prop) 2
  refine (h2.sub h1).congr_left fun s => ?_
  rw [expB, pp_v, real_inner_smul_right, PL]; ring

/-- **The expansion for fixed parameters.** -/
theorem expand : (fun s => exp (expA b v u e s) - exp (expB v u s) -
    (-(nn / 2) * xx b v u * s ^ 3 + c4 e b v u * s ^ 4)) =O[𝓝 0] fun s => s ^ 5 := by
  have hD := diff_O b v u e
  have hD0 := lead_O b v u e
  have hD3 : (fun s => expA b v u e s - expB v u s) =O[𝓝 0] fun s => s ^ 3 :=
    ((hD.trans (O_pow (show 3 ≤ 5 by norm_num))).add hD0).congr_left fun s => by ring
  have hx := (O_exp (by norm_num) hD3).trans (O_pow (show 5 ≤ 2 * 3 by norm_num))
  have hG : (fun s => exp (expA b v u e s - expB v u s) - 1 - lead b v u e s) =O[𝓝 0] fun s => s ^ 5 :=
    (hx.add hD).congr_left fun s => by ring
  have hB1 : expB v u =O[𝓝 0] fun s => s ^ 1 := by
    have h := O_cont (f := fun _ : ℝ => nn * ⟪(u : E), v⟫) continuous_const 1
    exact (((expB_O v u).trans (O_pow (show 1 ≤ 2 by norm_num))).sub h).congr_left fun s => by ring
  have hE : (fun s => exp (expB v u s) - (1 - nn * ⟪(u : E), v⟫ * s)) =O[𝓝 0] fun s => s ^ 2 :=
    ((O_exp le_rfl hB1).add (expB_O v u)).congr_left fun s => by ring
  have hone : (fun s => exp (expB v u s)) =O[𝓝 0] fun s : ℝ => s ^ 0 := by
    have h := O_cont (f := fun s : ℝ => 1 - nn * ⟪(u : E), v⟫ * s) (by fun_prop) 0
    exact ((hE.trans (O_pow (Nat.zero_le 2))).add h).congr_left fun s => by ring
  have t1 : (fun s => exp (expB v u s) * (exp (expA b v u e s - expB v u s) - 1 - lead b v u e s)) =O[𝓝 0] fun s => s ^ 5 :=
    (hone.mul hG).congr_right fun s => by ring
  have t2 : (fun s => (exp (expB v u s) - (1 - nn * ⟪(u : E), v⟫ * s)) * lead b v u e s) =O[𝓝 0] fun s => s ^ 5 :=
    (hE.mul hD0).congr_right fun s => by ring
  have t3 := O_cont (f := fun _ : ℝ => -(nn * ⟪(u : E), v⟫) * (nn * (-(e * ⟪(u : E), b⟫) + ⟪(u : E), b⟫ * pp v u / 12 +
    5 / 12 * ⟪(u : E), v⟫ * xx b v u))) continuous_const 5
  refine ((t1.add t2).add t3).congr_left fun s => ?_
  have : exp (expA b v u e s) = exp (expB v u s) * exp (expA b v u e s - expB v u s) := by rw [← exp_add]; ring_nf
  rw [this, lead, c4]; ring

end fixed

theorem Psi_exp (b v : E) (u : Dir E) (e s : ℝ) : Psi (s ^ 2 * e) (s ^ 2 • b) (s • v) u = exp (expA b v u e s) := by
  rw [Psi, Jt_dir, Ut_dir, jac, ← exp_add, expA]; ring_nf

theorem Psi_zero (θ : ℝ) (v u : E) : Psi θ 0 v u = Jt v u := by simp [Psi]

theorem Jt_exp (v : E) (u : Dir E) (s : ℝ) : Jt (s • v) u = exp (expB v u s) := by rw [Jt_dir, jac, expB]

end RTS.FinDCoef
