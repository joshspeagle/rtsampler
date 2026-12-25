import RTS.LargeData.ReferencePath.CorrectedPosition
import RTS.LargeData.ReferencePath.PairVelocity

/-!
# The pair of chains: the corrected position (paper: `thm:large-data`)

The difference of the corrected positions of the two chains changes in one step by `gs • nz b + gs • rs`. The first part has mean zero over the batches (`nz_mean`),
and its mean square is bounded by the difference of the velocities and by a small term (`nz_sq`). The second part is small for every batch and every refresh vector
(`rs_le`).

* `diff`: the identity;
* `drift`: the two scores, multiplied by the matrices `Y`;
* `cross`: the change of `Y` times the position, a product of two unbounded factors;
* `rs_vel`, `rs_ref`: the change of `Ψ`, applied to the velocity after the kick and to the refresh vector.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal

namespace RTS.BigPairPos

open RateEnergy GrowRuns BigDefs BigCorr BigPairVel
open RatePair (vk norm_mean_le var_id)
open ChainStep (mid)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {B : Type*} [Fintype B]
variable {p : B → ℝ} {H : E →L[ℝ] E} {s : E → E} {n : B → E → E} {K : B → E → E →L[ℝ] E} {m q₀ : E} {h c σ e C α : ℝ}

/-- The part of the difference with mean zero. -/
noncomputable def nz (p : B → ℝ) (n : B → E → E) (K : B → E → E →L[ℝ] E) (q₀ : E) (h c : ℝ) (y v v' : E) (b : B) : E :=
  Yi p K c y (K b y v - Am p K y v + h • n b y) - Yi p K c q₀ (K b q₀ v' - Am p K q₀ v' + h • n b q₀)

/-- The small part of the difference: the drift, the change of `Ψ` in the step, and the refresh. The next midpoint of the chain is `yn`. -/
noncomputable def rs (p : B → ℝ) (H : E →L[ℝ] E) (s : E → E) (K : B → E → E →L[ℝ] E) (m q₀ : E) (h c σ : ℝ) (y y' yn v₁ ζ : E) : E :=
  (Yi p K c y (h • s y) + Yi p K c q₀ (h • H (y' - m))) +
    (c • (Psi p K c yn v₁ - Psi p K c y v₁) + σ • (Psi p K c yn ζ - Psi p K c q₀ ζ))

/-- **The step of the difference of the corrected positions.** -/
theorem diff (N : Cmp p H s n K m q₀ h c σ e C α) (z z' : E × E) (b : B) (ζ : E) :
    P1 p K m h c e (F1 s n K h c σ z (b, ζ)) - P0 p K m q₀ h c e (F0 H n K m q₀ h c σ z' (b, ζ)) =
      ((P1 p K m h c e z - P0 p K m q₀ h c e z') + gs h c e • nz p n K q₀ h c (mid h z) z.2 z'.2 b) +
        gs h c e • rs p H s K m q₀ h c σ (mid h z) (mid h z') (mid h (F1 s n K h c σ z (b, ζ))) (vk s n K h b (mid h z) z.2) ζ := by
  rw [P1_step N, P0_step N]
  simp only [nz, rs, map_add, map_sub, map_neg, smul_add, smul_sub, smul_neg, map_smul]
  module

/-! ### The bounds of the matrices with one constant -/

theorem Yi_C (N : Cmp p H s n K m q₀ h c σ e C α) (hα : 1 ≤ C * α) (y v : E) : ‖Yi p K c y v‖ ≤ C * ‖v‖ := by
  refine (Yi_le N y v).trans ?_
  rw [div_le_iff₀ N.α0]; nlinarith [norm_nonneg v]

theorem cube (N : Cmp p H s n K m q₀ h c σ e C α) (hα : 1 ≤ C * α) : C / α ^ 2 ≤ C ^ 3 := by
  have C1 := N.C1
  have a0 := N.α0
  rw [div_le_iff₀ (by positivity)]
  calc C = C * (1 * 1) := by ring
    _ ≤ C * ((C * α) * (C * α)) := by gcongr
    _ = _ := by ring

theorem Yi_dist (N : Cmp p H s n K m q₀ h c σ e C α) (hα : 1 ≤ C * α) (x y v : E) :
    ‖Yi p K c x v - Yi p K c y v‖ ≤ C ^ 3 * ‖v‖ * ‖x - y‖ := (Yi_lip N x y v).trans (by have := cube N hα; gcongr)

theorem Psi_dist (N : Cmp p H s n K m q₀ h c σ e C α) (hα : 1 ≤ C * α) (x y v : E) :
    ‖Psi p K c x v - Psi p K c y v‖ ≤ C ^ 3 * ‖v‖ * ‖x - y‖ := (Psi_lip N x y v).trans (by have := cube N hα; gcongr)

variable {y y' v v' : E} {d a r : ℝ}

/-! ### The part with mean zero -/

theorem nz_mean (N : Cmp p H s n K m q₀ h c σ e C α) (y v v' : E) : ∑ b, p b • nz p n K q₀ h c y v v' b = 0 := by
  have k : ∀ x u : E, ∑ b, p b • Yi p K c x (K b x u - Am p K x u + h • n b x) = 0 := fun x u => by
    simp only [← map_smul, ← _root_.map_sum]
    have : ∑ b, p b • (K b x u - Am p K x u + h • n b x) = 0 := by
      have j : ∀ b, p b • (K b x u - Am p K x u + h • n b x) = p b • K b x u - p b • Am p K x u + h • (p b • n b x) := fun b => by module
      simp only [j, sum_add_distrib, sum_sub_distrib, ← smul_sum, ← sum_smul, N.mean, N.p1, ← Am_apply, one_smul, sub_self, smul_zero, add_zero]
    rw [this, map_zero]
  simp only [nz, smul_sub, sum_sub_distrib, k, sub_zero]

theorem nz_sq (N : Cmp p H s n K m q₀ h c σ e C α) (hα : 1 ≤ C * α) (S : Sz y y' v v' m e d a r) :
    ∑ b, p b * ‖nz p n K q₀ h c y v v' b‖ ^ 2 ≤ 6 * C ^ 2 * ‖v - v'‖ ^ 2 + 1800 * C ^ 10 * (d ^ 2 + e ^ 2 * r ^ 2) := by
  have C1 := N.C1
  have C0 : 0 ≤ C := by linarith
  have e0 := S.e0
  have r0 : 0 ≤ r := by linarith [S.r1]
  obtain ⟨X, hX⟩ : ∃ X, X = d ^ 2 + e ^ 2 * r ^ 2 := ⟨_, rfl⟩
  have X0 : 0 ≤ X := by rw [hX]; positivity
  obtain ⟨U, hU⟩ : ∃ U : B → E, U = fun b => K b y (v - v') + (K b y v' - K b q₀ v') + h • (n b y - n b q₀) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : B → E, u = fun b => K b q₀ v' - Am p K q₀ v' + h • n b q₀ := ⟨_, rfl⟩
  have mU : ∑ b, p b • U b = Am p K y v - Am p K q₀ v' := by
    have j : ∀ b, p b • U b = p b • K b y v - p b • K b q₀ v' + h • (p b • n b y) - h • (p b • n b q₀) := fun b => by
      rw [hU]; simp only [map_sub]; module
    simp only [j, sum_add_distrib, sum_sub_distrib, ← smul_sum, N.mean, ← Am_apply, smul_zero, add_zero, sub_zero]
  have ex : ∀ b, nz p n K q₀ h c y v v' b = Yi p K c y (U b - ∑ b, p b • U b) + (Yi p K c y (u b) - Yi p K c q₀ (u b)) := fun b => by
    have j : K b y v - Am p K y v + h • n b y = (U b - ∑ b, p b • U b) + u b := by
      rw [mU, hU, hu]; simp only [map_sub]; module
    rw [nz, j, map_add]
    simp only [hu]; abel
  have k1 : ∑ b, p b * ‖Yi p K c y (U b - ∑ b, p b • U b)‖ ^ 2 ≤ C ^ 2 * (3 * (‖v - v'‖ ^ 2 + 52 * C ^ 4 * X)) := by
    calc ∑ b, p b * ‖Yi p K c y (U b - ∑ b, p b • U b)‖ ^ 2 ≤ ∑ b, C ^ 2 * (p b * ‖U b - ∑ b, p b • U b‖ ^ 2) := sum_le_sum fun b _ => by
          have := Yi_C N hα y (U b - ∑ b, p b • U b)
          have := N.p0 b
          calc p b * ‖Yi p K c y (U b - ∑ b, p b • U b)‖ ^ 2 ≤ p b * (C * ‖U b - ∑ b, p b • U b‖) ^ 2 := by gcongr
            _ = _ := by ring
      _ = C ^ 2 * ∑ b, p b * ‖U b - ∑ b, p b • U b‖ ^ 2 := by rw [mul_sum]
      _ ≤ C ^ 2 * ∑ b, p b * ‖U b‖ ^ 2 := by
          rw [var_id N.p1 U _ rfl]
          have := sq_nonneg ‖∑ b, p b • U b‖
          gcongr; linarith
      _ ≤ _ := by
          have j1 : ∑ b, p b * ‖K b y (v - v')‖ ^ 2 ≤ ‖v - v'‖ ^ 2 := mean_const N.p0 N.p1 fun b => by
            have := BigCorr.K_le N b y (v - v'); gcongr
          have j2 := dK N S
          have j3 := dn N S
          have j4 := mean_add3 N.p0 (fun b => K b y (v - v')) (fun b => K b y v' - K b q₀ v') fun b => h • (n b y - n b q₀)
          rw [← hX] at j2 j3
          rw [hU]
          gcongr
          linarith
  have k2 : ∑ b, p b * ‖Yi p K c y (u b) - Yi p K c q₀ (u b)‖ ^ 2 ≤ 730 * C ^ 10 * X := by
    obtain ⟨q, hq⟩ : ∃ q, q = 2 * ‖v'‖ + C := ⟨_, rfl⟩
    have q0 : 0 ≤ q := by rw [hq]; positivity
    have uq : ∀ b, ‖u b‖ ≤ q := fun b => by
      have h1 := norm_add_le (K b q₀ v' - Am p K q₀ v') (h • n b q₀)
      have h2 := norm_sub_le (K b q₀ v') (Am p K q₀ v')
      have h3 := BigCorr.K_le N b q₀ v'
      have h4 := Am_le N q₀ v'
      have h5 := N.bdn b q₀
      rw [norm_smul, norm_eq_abs, abs_of_pos N.h0] at h1
      rw [hu, hq]; dsimp only; linarith
    have q2 : q ^ 2 ≤ 10 * C ^ 2 * r := by
      have := S.rv'
      have C2 : 1 ≤ C ^ 2 := one_le_pow₀ C1
      rw [hq]
      nlinarith [sq_nonneg (2 * ‖v'‖ - C), mul_le_mul_of_nonneg_right C2 r0, mul_le_mul_of_nonneg_left S.r1 (sq_nonneg C)]
    have dq := dist_q N S
    have s1 : ∑ b, p b * ‖Yi p K c y (u b) - Yi p K c q₀ (u b)‖ ^ 2 ≤ (2 * C ^ 3 * q * (e * (d + a + C))) ^ 2 :=
      mean_const N.p0 N.p1 fun b => by
        have := uq b
        have := S.d0
        have := S.a0
        have : ‖Yi p K c y (u b) - Yi p K c q₀ (u b)‖ ≤ 2 * C ^ 3 * q * (e * (d + a + C)) := by
          calc _ ≤ C ^ 3 * ‖u b‖ * ‖y - q₀‖ := Yi_dist N hα y q₀ (u b)
            _ ≤ C ^ 3 * q * (e * (d + a + C)) := by gcongr
            _ ≤ 2 * (C ^ 3 * q * (e * (d + a + C))) := by linarith [show 0 ≤ C ^ 3 * q * (e * (d + a + C)) by positivity]
            _ = _ := by ring
        gcongr
    have s2 : ∑ b, p b * ‖Yi p K c y (u b) - Yi p K c q₀ (u b)‖ ^ 2 ≤ (2 * C ^ 3 * q) ^ 2 :=
      mean_const N.p0 N.p1 fun b => by
        have := uq b
        have c3 : C ≤ C ^ 3 := by simpa using pow_le_pow_right₀ C1 (show 1 ≤ 3 by norm_num)
        have : ‖Yi p K c y (u b) - Yi p K c q₀ (u b)‖ ≤ 2 * C ^ 3 * q := by
          calc _ ≤ C * ‖u b‖ + C * ‖u b‖ := (norm_sub_le _ _).trans (add_le_add (Yi_C N hα y _) (Yi_C N hα q₀ _))
            _ = 2 * C * ‖u b‖ := by ring
            _ ≤ _ := by gcongr
        gcongr
    have := split S.e1 e0.le C1 S.r1 S.ra (by positivity) q2 s1 s2
    rw [← hX] at this
    refine this.trans (mul_le_mul_of_nonneg_right ?_ X0)
    have : C ^ 6 ≤ C ^ 10 := pow_le_pow_right₀ C1 (by norm_num)
    nlinarith
  simp only [ex]
  refine (mean_add N.p0 one_pos _ _).trans ?_
  have : C ^ 6 * X ≤ C ^ 10 * X := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ C1 (by norm_num)) X0
  have : 0 ≤ C ^ 10 * X := by positivity
  rw [← hX]
  linarith

/-! ### The small part -/

/-- **The product of two unbounded factors.** The distance `e d` enters only up to the size one. -/
theorem cross {k x : ℝ} (e0 : 0 < e) (C1 : 1 ≤ C) (d0 : 0 ≤ d) (a0 : 0 ≤ a) (r1 : 1 ≤ r) (ra : a ^ 2 ≤ r) (k0 : 0 ≤ k)
    (h1 : x ≤ k * (a * (e * (d + a + C)))) (h2 : x ≤ k * a) : x ≤ k * (3 * C * (d + e * r)) := by
  have ar : a ≤ r := by nlinarith [sq_nonneg (a - 1)]
  have er : 0 ≤ e * r := by positivity
  have f1 := mul_le_mul_of_nonneg_right C1 d0
  have f2 := mul_le_mul_of_nonneg_right C1 er
  rcases le_total (e * a) 1 with g | g
  · refine h1.trans (mul_le_mul_of_nonneg_left ?_ k0)
    have j1 : e * a * d ≤ d := mul_le_of_le_one_left d0 g
    have j2 : e * (a ^ 2 + a * C) ≤ e * (r + r * C) := by gcongr
    nlinarith
  · refine h2.trans (mul_le_mul_of_nonneg_left ?_ k0)
    have j : a ≤ e * r := by
      calc a ≤ (e * a) * a := le_mul_of_one_le_left a0 g
        _ = e * a ^ 2 := by ring
        _ ≤ e * r := by gcongr
    nlinarith

theorem drift (N : Cmp p H s n K m q₀ h c σ e C α) (hα : 1 ≤ C * α) (S : Sz y y' v v' m e d a r) :
    ‖Yi p K c y (h • s y) + Yi p K c q₀ (h • H (y' - m))‖ ≤ 7 * C ^ 5 * (e * (d + e * r)) := by
  have C1 := N.C1
  have C0 : 0 ≤ C := by linarith
  have e0 := S.e0
  have d0 := S.d0
  have a0 := S.a0
  have r0 : 0 ≤ r := by linarith [S.r1]
  have ex : Yi p K c y (h • s y) + Yi p K c q₀ (h • H (y' - m)) =
      Yi p K c y (h • (s y + H (y' - m))) - (Yi p K c y (h • H (y' - m)) - Yi p K c q₀ (h • H (y' - m))) := by
    simp only [map_smul, map_add]; module
  have k1 : ‖Yi p K c y (h • (s y + H (y' - m)))‖ ≤ C ^ 2 * (e * (d + e * r)) := by
    calc _ ≤ C * (C * e * (d + e * a ^ 2)) := (Yi_C N hα y _).trans (by have := ds N S; gcongr)
      _ ≤ C * (C * e * (d + e * r)) := by have := S.ra; gcongr
      _ = _ := by ring
  have hH : ‖h • H (y' - m)‖ ≤ C * (e * a) := by
    have := N.nH (y' - m)
    rwa [S.ha, ← abs_of_pos N.h0, ← norm_eq_abs, ← norm_smul] at this
  have k2 : ‖Yi p K c y (h • H (y' - m)) - Yi p K c q₀ (h • H (y' - m))‖ ≤ 2 * C ^ 4 * e * (3 * C * (d + e * r)) := by
    refine cross e0 C1 d0 a0 S.r1 S.ra (by positivity) ?_ ?_
    · calc _ ≤ C ^ 3 * ‖h • H (y' - m)‖ * ‖y - q₀‖ := Yi_dist N hα _ _ _
        _ ≤ C ^ 3 * (C * (e * a)) * (e * (d + a + C)) := by have := dist_q N S; gcongr
        _ ≤ 2 * (C ^ 3 * (C * (e * a)) * (e * (d + a + C))) := by linarith [show 0 ≤ C ^ 3 * (C * (e * a)) * (e * (d + a + C)) by positivity]
        _ = _ := by ring
    · calc _ ≤ C * ‖h • H (y' - m)‖ + C * ‖h • H (y' - m)‖ := (norm_sub_le _ _).trans (add_le_add (Yi_C N hα y _) (Yi_C N hα q₀ _))
        _ ≤ C * (C * (e * a)) + C * (C * (e * a)) := by gcongr
        _ = 2 * C ^ 2 * e * a := by ring
        _ ≤ _ := by have : C ^ 2 ≤ C ^ 4 := pow_le_pow_right₀ C1 (by norm_num); gcongr
  rw [ex]
  refine (norm_sub_le _ _).trans ?_
  have j1 : C ^ 2 * (e * (d + e * r)) ≤ C ^ 5 * (e * (d + e * r)) := by
    have : C ^ 2 ≤ C ^ 5 := pow_le_pow_right₀ C1 (by norm_num)
    gcongr
  linarith [(by ring : 2 * C ^ 4 * e * (3 * C * (d + e * r)) = 6 * (C ^ 5 * (e * (d + e * r))))]

/-- The velocity after the kick. -/
theorem vk_le (N : Cmp p H s n K m q₀ h c σ e C α) (b : B) (y v : E) : ‖vk s n K h b y v‖ ≤ ‖v‖ + 2 * C := by
  have h1 := norm_add_le (K b y v) (h • (s y + n b y))
  have h2 := mul_le_mul_of_nonneg_left (norm_add_le (s y) (n b y)) N.h0.le
  have h3 := BigCorr.K_le N b y v
  have h4 := N.bds y
  have h5 := N.bdn b y
  rw [norm_smul, norm_eq_abs, abs_of_pos N.h0] at h1
  unfold vk; linarith

/-- The real inequalities behind `rs_vel` and `rs_ref`. `V` and `Z` are the norms of the velocity after the kick and of the refresh vector. -/
theorem sizes {V Z : ℝ} (e0 : 0 < e) (e1 : e ≤ 1) (C1 : 1 ≤ C) (d0 : 0 ≤ d) (r1 : 1 ≤ r) (ra : a ^ 2 ≤ r) (Z0 : 0 ≤ Z)
    (V2 : V ^ 2 ≤ 10 * C ^ 2 * r) : (V + Z) * V ≤ 16 * C ^ 2 * r * (1 + Z ^ 2) ∧ (V + Z) * Z ≤ 16 * C ^ 2 * r * (1 + Z ^ 2) ∧
      (d + a + C) * Z ≤ (d + 2 * C * r) * (1 + Z ^ 2) ∧ e ^ 2 * (d + r) ≤ e * (d + e * r) := by
  have r0 : 0 ≤ r := by linarith
  have C0 : 0 ≤ C := by linarith
  have cr : 1 ≤ C ^ 2 * r := by nlinarith [one_le_pow₀ C1 (n := 2)]
  have q : Z ^ 2 ≤ C ^ 2 * r * Z ^ 2 := le_mul_of_one_le_left (sq_nonneg Z) cr
  have z1 : Z ≤ 1 + Z ^ 2 := by nlinarith [sq_nonneg (Z - 1)]
  refine ⟨by nlinarith [sq_nonneg (V - Z)], by nlinarith [sq_nonneg (V - Z)], ?_, ?_⟩
  · have ar : a ≤ r := by nlinarith [sq_nonneg (a - 1)]
    have : d + a + C ≤ d + 2 * C * r := by nlinarith
    calc (d + a + C) * Z ≤ (d + 2 * C * r) * Z := by gcongr
      _ ≤ _ := by gcongr
  · have := mul_le_mul_of_nonneg_right e1 (mul_nonneg e0.le d0)
    nlinarith

/-- The move of the midpoint in one step. -/
theorem move_le (N : Cmp p H s n K m q₀ h c σ e C α) {y yn v₁ ζ : E} (hy : yn = y + ((h * (1 + c) / 2) • v₁ + (h / 2 * σ) • ζ)) :
    ‖yn - y‖ ≤ C * e ^ 2 * (‖v₁‖ + ‖ζ‖) := by
  have h0 := N.h0
  have c0 := N.c0
  have σ0 := N.σ0
  have σ1 := (σ_le N).1
  have hh := N.hh
  have k : yn - y = (h * (1 + c) / 2) • v₁ + (h / 2 * σ) • ζ := by rw [hy]; abel
  rw [k]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_eq_abs, norm_eq_abs, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  have a1 : h * (1 + c) / 2 ≤ C * e ^ 2 := by nlinarith [N.c1]
  have a2 : h / 2 * σ ≤ C * e ^ 2 := by nlinarith
  calc _ ≤ C * e ^ 2 * ‖v₁‖ + C * e ^ 2 * ‖ζ‖ := by gcongr
    _ = _ := by ring

/-- The change of `Ψ` in the step, applied to the velocity after the kick. -/
theorem rs_vel (N : Cmp p H s n K m q₀ h c σ e C α) (hα : 1 ≤ C * α) (S : Sz y y' v v' m e d a r) {yn v₁ ζ : E}
    (V2 : ‖v₁‖ ^ 2 ≤ 10 * C ^ 2 * r) (hy : yn = y + ((h * (1 + c) / 2) • v₁ + (h / 2 * σ) • ζ)) :
    ‖c • (Psi p K c yn v₁ - Psi p K c y v₁)‖ ≤ 16 * C ^ 6 * (e * (d + e * r)) * (1 + ‖ζ‖ ^ 2) := by
  have C1 := N.C1
  have C0 : 0 ≤ C := by linarith
  have e0 := S.e0
  have r0 : 0 ≤ r := by linarith [S.r1]
  have d0 := S.d0
  obtain ⟨w1, -, -, base⟩ := sizes e0 S.e1 C1 d0 S.r1 S.ra (norm_nonneg ζ) V2
  have j := (Psi_dist N hα yn y v₁).trans (mul_le_mul_of_nonneg_left (move_le N hy) (by positivity))
  rw [norm_smul, norm_eq_abs, abs_of_nonneg (by linarith [N.c0])]
  obtain ⟨V, hV⟩ : ∃ V, V = ‖v₁‖ := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ‖ζ‖ := ⟨_, rfl⟩
  rw [← hV, ← hZ] at w1 j
  rw [← hZ]
  have g : e ^ 2 * r ≤ e * (d + e * r) := le_trans (by gcongr; linarith) base
  calc c * ‖Psi p K c yn v₁ - Psi p K c y v₁‖ ≤ 1 * (C ^ 3 * V * (C * e ^ 2 * (V + Z))) := mul_le_mul N.c1 j (norm_nonneg _) zero_le_one
    _ = C ^ 4 * e ^ 2 * ((V + Z) * V) := by ring
    _ ≤ C ^ 4 * e ^ 2 * (16 * C ^ 2 * r * (1 + Z ^ 2)) := by gcongr
    _ = 16 * C ^ 6 * (1 + Z ^ 2) * (e ^ 2 * r) := by ring
    _ ≤ 16 * C ^ 6 * (1 + Z ^ 2) * (e * (d + e * r)) := by gcongr
    _ = _ := by ring

/-- The difference of the refresh terms. -/
theorem rs_ref (N : Cmp p H s n K m q₀ h c σ e C α) (hα : 1 ≤ C * α) (S : Sz y y' v v' m e d a r) {yn v₁ ζ : E}
    (V2 : ‖v₁‖ ^ 2 ≤ 10 * C ^ 2 * r) (hy : yn = y + ((h * (1 + c) / 2) • v₁ + (h / 2 * σ) • ζ)) :
    ‖σ • (Psi p K c yn ζ - Psi p K c q₀ ζ)‖ ≤ 36 * C ^ 7 * (e * (d + e * r)) * (1 + ‖ζ‖ ^ 2) := by
  have C1 := N.C1
  have C0 : 0 ≤ C := by linarith
  have e0 := S.e0
  have r0 : 0 ≤ r := by linarith [S.r1]
  have d0 := S.d0
  obtain ⟨-, w2, w3, base⟩ := sizes e0 S.e1 C1 d0 S.r1 S.ra (norm_nonneg ζ) V2
  have far : ‖yn - q₀‖ ≤ C * e ^ 2 * (‖v₁‖ + ‖ζ‖) + e * (d + a + C) := by
    have := norm_add_le (yn - y) (y - q₀)
    rw [sub_add_sub_cancel] at this
    linarith [dist_q N S, move_le N hy]
  have s2 : σ ≤ 2 * C * e := by
    refine le_of_sq_le_sq ((σ_le N).2.trans ?_) (by positivity)
    have : 0 ≤ e ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right C1 (mul_nonneg C0 this)]
  have j := (Psi_dist N hα yn q₀ ζ).trans (mul_le_mul_of_nonneg_left far (by positivity))
  rw [norm_smul, norm_eq_abs, abs_of_nonneg N.σ0]
  obtain ⟨V, hV⟩ : ∃ V, V = ‖v₁‖ := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ‖ζ‖ := ⟨_, rfl⟩
  rw [← hV, ← hZ] at w2 j
  rw [← hZ] at w3 ⊢
  have big : 16 * C ^ 3 * r + 2 * C * r + d ≤ 18 * C ^ 3 * (d + r) := by
    have c3 : C ≤ C ^ 3 := by simpa using pow_le_pow_right₀ C1 (show 1 ≤ 3 by norm_num)
    have := mul_le_mul_of_nonneg_right c3 r0
    have := mul_le_mul_of_nonneg_right (C1.trans c3) d0
    nlinarith
  calc σ * ‖Psi p K c yn ζ - Psi p K c q₀ ζ‖ ≤ (2 * C * e) * (C ^ 3 * Z * (C * e ^ 2 * (V + Z) + e * (d + a + C))) :=
        mul_le_mul s2 j (norm_nonneg _) (by positivity)
    _ = 2 * C ^ 4 * (e ^ 2 * (C * e * ((V + Z) * Z) + (d + a + C) * Z)) := by ring
    _ ≤ 2 * C ^ 4 * (e ^ 2 * (C * 1 * (16 * C ^ 2 * r * (1 + Z ^ 2)) + (d + 2 * C * r) * (1 + Z ^ 2))) := by
        have := S.e1
        have : 0 ≤ 16 * C ^ 2 * r * (1 + Z ^ 2) := by positivity
        have : 0 ≤ (V + Z) * Z := by rw [hV, hZ]; positivity
        gcongr
    _ = 2 * C ^ 4 * (1 + Z ^ 2) * (e ^ 2 * (16 * C ^ 3 * r + 2 * C * r + d)) := by ring
    _ ≤ 2 * C ^ 4 * (1 + Z ^ 2) * (e ^ 2 * (18 * C ^ 3 * (d + r))) := by gcongr
    _ = 36 * C ^ 7 * (1 + Z ^ 2) * (e ^ 2 * (d + r)) := by ring
    _ ≤ 36 * C ^ 7 * (1 + Z ^ 2) * (e * (d + e * r)) := by gcongr
    _ = _ := by ring

/-- **The small part.** The next midpoint `yn` has a distance of the order `e ^ 2` from `y`. -/
theorem rs_le (N : Cmp p H s n K m q₀ h c σ e C α) (hα : 1 ≤ C * α) (S : Sz y y' v v' m e d a r) {yn v₁ ζ : E}
    (hv : ‖v₁‖ ≤ ‖v‖ + 2 * C) (hy : yn = y + ((h * (1 + c) / 2) • v₁ + (h / 2 * σ) • ζ)) :
    ‖rs p H s K m q₀ h c σ y y' yn v₁ ζ‖ ≤ 60 * C ^ 7 * (e * (d + e * r)) * (1 + ‖ζ‖ ^ 2) := by
  have C1 := N.C1
  have C0 : 0 ≤ C := by linarith
  have e0 := S.e0
  have d0 := S.d0
  have r0 : 0 ≤ r := by linarith [S.r1]
  have V2 : ‖v₁‖ ^ 2 ≤ 10 * C ^ 2 * r := by
    have : ‖v₁‖ ^ 2 ≤ (‖v‖ + 2 * C) ^ 2 := by gcongr
    nlinarith [sq_nonneg (‖v‖ - 2 * C), S.rv, mul_le_mul_of_nonneg_right (one_le_pow₀ C1 (n := 2)) r0, mul_le_mul_of_nonneg_left S.r1 (sq_nonneg C)]
  have k0 := drift N hα S
  have k1 := rs_vel N hα S V2 hy
  have k2 := rs_ref N hα S V2 hy
  obtain ⟨X, hX⟩ : ∃ X, X = e * (d + e * r) := ⟨_, rfl⟩
  have X0 : 0 ≤ X := by rw [hX]; positivity
  rw [← hX] at k0 k1 k2 ⊢
  have z1 : 7 * C ^ 5 * X ≤ 7 * C ^ 7 * X * (1 + ‖ζ‖ ^ 2) := by
    have : C ^ 5 ≤ C ^ 7 := pow_le_pow_right₀ C1 (by norm_num)
    calc _ ≤ 7 * C ^ 7 * X := by gcongr
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (by nlinarith [sq_nonneg ‖ζ‖])
  have z2 : 16 * C ^ 6 * X * (1 + ‖ζ‖ ^ 2) ≤ 16 * C ^ 7 * X * (1 + ‖ζ‖ ^ 2) := by
    have : C ^ 6 ≤ C ^ 7 := pow_le_pow_right₀ C1 (by norm_num)
    gcongr
  have pos : 0 ≤ C ^ 7 * X * (1 + ‖ζ‖ ^ 2) := by positivity
  have tri := norm_add₃_le (a := Yi p K c y (h • s y) + Yi p K c q₀ (h • H (y' - m))) (b := c • (Psi p K c yn v₁ - Psi p K c y v₁))
    (c := σ • (Psi p K c yn ζ - Psi p K c q₀ ζ))
  rw [rs, ← add_assoc]
  linarith

end RTS.BigPairPos
