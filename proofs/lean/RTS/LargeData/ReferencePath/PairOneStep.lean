import RTS.LargeData.ReferencePath.TwoRunMeans
import RTS.LargeData.ReferencePath.PairCorrectedPosition

/-!
# The pair of chains: one step (paper: `thm:large-data`)

`Ph Λ (z, z')` is the square of the difference of the corrected positions plus `Λ e ^ 2` times the square of the difference of the velocities. In one step its mean
grows by a factor `1 + O(e ^ 2)` and by a term `O(e ^ 4)` (`Ph_step`). The mean square of the difference of the velocities shrinks by a factor `1 - α / 2`, up to a multiple
of the squared distance of the midpoints and a term `O(e ^ 2)` (`vel_step`). The distance of the midpoints is bounded by `Ph` (`dist_le`). `rr` is the size of the two states, and
the bounds contain its square, that is, fourth moments.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal

namespace RTS.BigPairStep

open RateEnergy GrowRuns BigDefs BigCorr BigPairVel BigPairPos
open RatePair (vk)
open ChainStep (mid)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {B : Type*} [Fintype B]
variable {p : B → ℝ} {H : E →L[ℝ] E} {s : E → E} {n : B → E → E} {K : B → E → E →L[ℝ] E} {m q₀ : E} {h c σ e C α : ℝ}

/-- The distance of the two midpoints in units of `e`. -/
noncomputable def dd (h e : ℝ) (q : (E × E) × (E × E)) : ℝ := ‖mid h q.1 - mid h q.2‖ / e

/-- The sizes of the two states. -/
noncomputable def rr (m : E) (h e : ℝ) (q : (E × E) × (E × E)) : ℝ := 1 + (‖mid h q.2 - m‖ / e) ^ 2 + ‖q.1.2‖ ^ 2 + ‖q.2.2‖ ^ 2

/-- The square of the difference of the velocities. -/
noncomputable def ww (q : (E × E) × (E × E)) : ℝ := ‖q.1.2 - q.2.2‖ ^ 2

/-- **The distance of the two chains**: the corrected positions and, with the weight `Λ e ^ 2`, the velocities. -/
noncomputable def Ph (p : B → ℝ) (K : B → E → E →L[ℝ] E) (m q₀ : E) (h c e Λ : ℝ) (q : (E × E) × (E × E)) : ℝ :=
  ‖P1 p K m h c e q.1 - P0 p K m q₀ h c e q.2‖ ^ 2 + Λ * e ^ 2 * ww q

/-- The sizes of a pair of states. -/
theorem sz_pair (N : Cmp p H s n K m q₀ h c σ e C α) (q : (E × E) × (E × E)) :
    Sz (mid h q.1) (mid h q.2) q.1.2 q.2.2 m e (dd h e q) (‖mid h q.2 - m‖ / e) (rr m h e q) := sz N.e0 N.e1 _ _ _ _ _

/-- The velocities after a step differ by `c` times their difference after the kick. -/
theorem vel_diff (N : Cmp p H s n K m q₀ h c σ e C α) (z z' : E × E) (b : B) (ζ : E) :
    ww (F1 s n K h c σ z (b, ζ), F0 H n K m q₀ h c σ z' (b, ζ)) ≤
      ‖vk s n K h b (mid h z) z.2 - vk (fun y => -H (y - m)) (fun b _ => n b q₀) (fun b _ => K b q₀) h b (mid h z') z'.2‖ ^ 2 := by
  have k : (F1 s n K h c σ z (b, ζ)).2 - (F0 H n K m q₀ h c σ z' (b, ζ)).2 =
      c • (vk s n K h b (mid h z) z.2 - vk (fun y => -H (y - m)) (fun b _ => n b q₀) (fun b _ => K b q₀) h b (mid h z') z'.2) := by
    simp only [F1, F0, Fs_vel]; module
  have c0 : 0 ≤ c := by linarith [N.c0]
  simp only [ww, k, norm_smul, norm_eq_abs, abs_of_nonneg c0]
  have := mul_le_of_le_one_left (norm_nonneg (vk s n K h b (mid h z) z.2 -
    vk (fun y => -H (y - m)) (fun b _ => n b q₀) (fun b _ => K b q₀) h b (mid h z') z'.2)) N.c1
  gcongr

/-! ### The numbers -/

/-- The constant in the inequality for the corrected positions. `G` is one plus the fourth moment of the refresh vector. -/
noncomputable def c₃ (C G : ℝ) : ℝ := 40000 * C ^ 16 * G

/-- The weight of the velocities. -/
noncomputable def wt (C G : ℝ) : ℝ := 2 * C * c₃ C G

/-- The constant of one step. -/
noncomputable def c₅ (C G : ℝ) : ℝ := 1 + 20 * C ^ 4 * (c₃ C G + 500 * C ^ 5 * wt C G)

theorem consts {G : ℝ} (C1 : 1 ≤ C) (G1 : 1 ≤ G) : 1 ≤ c₃ C G ∧ 1 ≤ wt C G ∧ 1 ≤ c₅ C G := by
  have h1 : 1 ≤ c₃ C G := by
    unfold c₃
    have := one_le_pow₀ C1 (n := 16)
    nlinarith
  have h2 : 1 ≤ wt C G := by unfold wt; nlinarith
  refine ⟨h1, h2, ?_⟩
  unfold c₅
  have : 0 ≤ 20 * C ^ 4 * (c₃ C G + 500 * C ^ 5 * wt C G) := by positivity
  linarith

/-- **The inequalities for the positions and the velocities together.** `P`, `W`, `D` are the squares of the differences of the corrected positions, of the velocities and of
the midpoints. -/
theorem join {G P W D r u : ℝ} (C1 : 1 ≤ C) (hα : 1 ≤ C * α) (G1 : 1 ≤ G) (P0 : 0 ≤ P) (W0 : 0 ≤ W) (r1 : 1 ≤ r) (hu : u ≤ r)
    (hD : D ≤ 2 * P + 16 * C ^ 4 * e ^ 2 * (W + u)) :
    (1 + e ^ 2) * P + c₃ C G * e ^ 2 * (W + D + e ^ 2 * r ^ 2) + wt C G * e ^ 2 * ((1 - α / 2) * W + 500 * C ^ 5 * (D + e ^ 2 * r ^ 2)) ≤
      (1 + c₅ C G * e ^ 2) * (P + wt C G * e ^ 2 * W) + c₅ C G * e ^ 4 * r ^ 2 := by
  obtain ⟨a1, a2, -⟩ := consts C1 G1
  have hw : wt C G = 2 * C * c₃ C G := rfl
  have h5 : c₅ C G = 1 + 20 * C ^ 4 * (c₃ C G + 500 * C ^ 5 * wt C G) := rfl
  generalize wt C G = Λ at *
  generalize c₅ C G = c5 at *
  generalize c₃ C G = c3 at *
  obtain ⟨c', hc'⟩ : ∃ c', c' = c3 + 500 * C ^ 5 * Λ := ⟨_, rfl⟩
  rw [← hc'] at h5
  have c0 : 0 ≤ c' := by rw [hc']; positivity
  have C4 : 1 ≤ C ^ 4 := one_le_pow₀ C1
  have e0 : 0 ≤ e ^ 2 := sq_nonneg e
  have rr : r ≤ r ^ 2 := by nlinarith
  -- the velocity pays for its share
  have s1 : c3 * e ^ 2 * W + Λ * e ^ 2 * ((1 - α / 2) * W) ≤ Λ * e ^ 2 * W := by
    have : c3 ≤ Λ * (α / 2) := by rw [hw]; nlinarith
    have := mul_le_mul_of_nonneg_right this (mul_nonneg e0 W0)
    linarith
  have s3 : c' * e ^ 2 * D ≤ c' * e ^ 2 * (2 * P) + c' * (16 * C ^ 4) * e ^ 2 * (e ^ 2 * W) + c' * (16 * C ^ 4) * e ^ 4 * r ^ 2 := by
    calc c' * e ^ 2 * D ≤ c' * e ^ 2 * (2 * P + 16 * C ^ 4 * e ^ 2 * (W + r ^ 2)) := by
          refine mul_le_mul_of_nonneg_left (hD.trans ?_) (by positivity)
          have := hu.trans rr
          gcongr
      _ = _ := by ring
  have s4 : e ^ 2 * W ≤ Λ * e ^ 2 * W := by
    have := mul_le_mul_of_nonneg_right a2 (mul_nonneg e0 W0); linarith
  have c4 : c' ≤ c' * C ^ 4 := le_mul_of_one_le_right c0 C4
  have p1 : c' * e ^ 2 * (2 * P) ≤ 2 * (c' * C ^ 4) * e ^ 2 * P := by
    have := mul_le_mul_of_nonneg_right c4 (mul_nonneg e0 P0); linarith
  have p2 : c' * (16 * C ^ 4) * e ^ 2 * (e ^ 2 * W) ≤ 16 * (c' * C ^ 4) * e ^ 2 * (Λ * e ^ 2 * W) := by
    have := mul_le_mul_of_nonneg_left s4 (show 0 ≤ 16 * (c' * C ^ 4) * e ^ 2 by positivity); linarith
  have p3 : c' * e ^ 4 * r ^ 2 ≤ c' * C ^ 4 * e ^ 4 * r ^ 2 := by gcongr
  have q1 : 0 ≤ (c' * C ^ 4) * e ^ 2 * P := by positivity
  have q2 : 0 ≤ (c' * C ^ 4) * e ^ 2 * (Λ * e ^ 2 * W) := by positivity
  have q3 : 0 ≤ c' * C ^ 4 * e ^ 4 * r ^ 2 := by positivity
  have q4 : 0 ≤ e ^ 2 * (Λ * e ^ 2 * W) := by positivity
  have q5 : 0 ≤ e ^ 4 * r ^ 2 := by positivity
  have l1 : (1 + e ^ 2) * P + c3 * e ^ 2 * (W + D + e ^ 2 * r ^ 2) + Λ * e ^ 2 * ((1 - α / 2) * W + 500 * C ^ 5 * (D + e ^ 2 * r ^ 2)) ≤
      P + e ^ 2 * P + Λ * e ^ 2 * W + c' * e ^ 2 * D + c' * e ^ 4 * r ^ 2 := by
    rw [hc']; linarith
  have l2 : (1 + c5 * e ^ 2) * (P + Λ * e ^ 2 * W) + c5 * e ^ 4 * r ^ 2 = P + Λ * e ^ 2 * W + (e ^ 2 * P + e ^ 2 * (Λ * e ^ 2 * W) + e ^ 4 * r ^ 2) +
      20 * ((c' * C ^ 4) * e ^ 2 * P + (c' * C ^ 4) * e ^ 2 * (Λ * e ^ 2 * W) + c' * C ^ 4 * e ^ 4 * r ^ 2) := by rw [h5]; ring
  rw [l2]; linarith

/-! ### The steps -/

variable [FiniteDimensional ℝ E]

/-- **The distance of the midpoints** from the distance of the corrected positions. -/
theorem dist_le (N : Cmp p H s n K m q₀ h c σ e C α) (hα : 1 ≤ C * α) (z z' : E × E) :
    dd h e (z, z') ^ 2 ≤ 2 * ‖P1 p K m h c e z - P0 p K m q₀ h c e z'‖ ^ 2 + 16 * C ^ 4 * e ^ 2 * (ww (z, z') + ‖z'.2‖ ^ 2) := by
  have C1 := N.C1
  have C0 : 0 ≤ C := by linarith
  have e0 := N.e0
  obtain ⟨g0, g1⟩ := gs_le N
  have psi : ∀ x v, ‖Psi p K c x v‖ ≤ C * ‖v‖ := fun x v => (Psi_le N x v).trans (by rw [div_le_iff₀ N.α0]; nlinarith [norm_nonneg v])
  have k : e⁻¹ • (mid h z - mid h z') = (P1 p K m h c e z - P0 p K m q₀ h c e z') -
      gs h c e • (Psi p K c (mid h z) (z.2 - z'.2) + (Psi p K c (mid h z) z'.2 - Psi p K c q₀ z'.2)) := by
    simp only [P1, P0, map_sub]; module
  have j : dd h e (z, z') = ‖e⁻¹ • (mid h z - mid h z')‖ := by
    rw [norm_smul, norm_eq_abs, abs_of_pos (inv_pos.2 e0), dd, div_eq_inv_mul]
  have b1 : ‖gs h c e • (Psi p K c (mid h z) (z.2 - z'.2) + (Psi p K c (mid h z) z'.2 - Psi p K c q₀ z'.2))‖ ≤ C ^ 2 * e * (‖z.2 - z'.2‖ + 2 * ‖z'.2‖) := by
    rw [norm_smul, norm_eq_abs, abs_of_pos g0]
    have := norm_add_le (Psi p K c (mid h z) (z.2 - z'.2)) (Psi p K c (mid h z) z'.2 - Psi p K c q₀ z'.2)
    have := norm_sub_le (Psi p K c (mid h z) z'.2) (Psi p K c q₀ z'.2)
    have := psi (mid h z) (z.2 - z'.2)
    have := psi (mid h z) z'.2
    have := psi q₀ z'.2
    calc _ ≤ C * e * (C * ‖z.2 - z'.2‖ + 2 * (C * ‖z'.2‖)) := by
          refine mul_le_mul g1 (by linarith) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  rw [j, k]
  obtain ⟨X, hX⟩ : ∃ X, X = ‖P1 p K m h c e z - P0 p K m q₀ h c e z'‖ := ⟨_, rfl⟩
  have t := (norm_sub_le (P1 p K m h c e z - P0 p K m q₀ h c e z')
    (gs h c e • (Psi p K c (mid h z) (z.2 - z'.2) + (Psi p K c (mid h z) z'.2 - Psi p K c q₀ z'.2)))).trans (add_le_add_right b1 _)
  rw [← hX] at t ⊢
  have X0 : 0 ≤ X := by rw [hX]; positivity
  refine (pow_le_pow_left₀ (norm_nonneg _) t 2).trans ?_
  rw [ww]; dsimp only
  have f : 0 ≤ C ^ 4 * e ^ 2 := by positivity
  nlinarith [sq_nonneg (X - C ^ 2 * e * (‖z.2 - z'.2‖ + 2 * ‖z'.2‖)), mul_nonneg f (sq_nonneg (‖z.2 - z'.2‖ - 2 * ‖z'.2‖)),
    mul_nonneg f (sq_nonneg ‖z.2 - z'.2‖), mul_nonneg f (sq_nonneg ‖z'.2‖)]

/-- The difference of the corrected positions after a step, for one batch and one refresh vector. -/
theorem pos_le (N : Cmp p H s n K m q₀ h c σ e C α) (hα : 1 ≤ C * α) (z z' : E × E) (b : B) (ζ : E) :
    ‖P1 p K m h c e (F1 s n K h c σ z (b, ζ)) - P0 p K m q₀ h c e (F0 H n K m q₀ h c σ z' (b, ζ))‖ ^ 2 ≤
      (1 + e ^ 2) * ‖(P1 p K m h c e z - P0 p K m q₀ h c e z') + gs h c e • nz p n K q₀ h c (mid h z) z.2 z'.2 b‖ ^ 2 +
        28800 * C ^ 16 * e ^ 2 * (dd h e (z, z') ^ 2 + e ^ 2 * rr m h e (z, z') ^ 2) * (1 + ‖ζ‖ ^ 4) := by
  have S := sz_pair N (z, z')
  have C1 := N.C1
  have C0 : 0 ≤ C := by linarith
  have e0 := N.e0
  have e1 := N.e1
  have d0 := S.d0
  have r0 : 0 ≤ rr m h e (z, z') := by linarith [S.r1]
  obtain ⟨g0, g1⟩ := gs_le N
  rw [diff N]
  refine (add_sq_le (show 0 < e ^ 2 by positivity) _ _).trans (add_le_add_right ?_ _)
  have k := rs_le N hα S (ζ := ζ) (vk_le N b (mid h z) z.2) (yn := mid h (F1 s n K h c σ z (b, ζ))) (Fs_mid s n K h c σ z b ζ)
  rw [norm_smul, norm_eq_abs, abs_of_pos g0, mul_pow]
  dsimp only at k ⊢
  have Y0 := norm_nonneg (rs p H s K m q₀ h c σ (mid h z) (mid h z') (mid h (F1 s n K h c σ z (b, ζ))) (vk s n K h b (mid h z) z.2) ζ)
  generalize ‖rs p H s K m q₀ h c σ (mid h z) (mid h z') (mid h (F1 s n K h c σ z (b, ζ))) (vk s n K h b (mid h z) z.2) ζ‖ = Y at k Y0 ⊢
  generalize dd h e (z, z') = d at *
  generalize rr m h e (z, z') = r at *
  have f1 : (1 + 1 / e ^ 2) * gs h c e ^ 2 ≤ 2 * C ^ 2 := by
    calc (1 + 1 / e ^ 2) * gs h c e ^ 2 ≤ (1 + 1 / e ^ 2) * (C * e) ^ 2 := by gcongr
      _ = C ^ 2 * (e ^ 2 + 1) := by field_simp
      _ ≤ C ^ 2 * (1 + 1) := by have := pow_le_one₀ e0.le e1 (n := 2); gcongr
      _ = _ := by ring
  have f2 : Y ^ 2 ≤ 14400 * C ^ 14 * e ^ 2 * (d ^ 2 + e ^ 2 * r ^ 2) * (1 + ‖ζ‖ ^ 4) := by
    have u1 : (d + e * r) ^ 2 ≤ 2 * (d ^ 2 + e ^ 2 * r ^ 2) := by nlinarith [sq_nonneg (d - e * r)]
    have u2 : (1 + ‖ζ‖ ^ 2) ^ 2 ≤ 2 * (1 + ‖ζ‖ ^ 4) := by nlinarith [sq_nonneg (‖ζ‖ ^ 2 - 1)]
    calc Y ^ 2 ≤ (60 * C ^ 7 * (e * (d + e * r)) * (1 + ‖ζ‖ ^ 2)) ^ 2 := by gcongr
      _ = 3600 * C ^ 14 * e ^ 2 * (d + e * r) ^ 2 * (1 + ‖ζ‖ ^ 2) ^ 2 := by ring
      _ ≤ 3600 * C ^ 14 * e ^ 2 * (2 * (d ^ 2 + e ^ 2 * r ^ 2)) * (2 * (1 + ‖ζ‖ ^ 4)) := by gcongr
      _ = _ := by ring
  calc (1 + 1 / e ^ 2) * (gs h c e ^ 2 * Y ^ 2) = (1 + 1 / e ^ 2) * gs h c e ^ 2 * Y ^ 2 := by ring
    _ ≤ 2 * C ^ 2 * (14400 * C ^ 14 * e ^ 2 * (d ^ 2 + e ^ 2 * r ^ 2) * (1 + ‖ζ‖ ^ 4)) := by gcongr
    _ = _ := by ring

/-- The mean over the batches of the leading part. The part `nz` has mean zero. -/
theorem lead (N : Cmp p H s n K m q₀ h c σ e C α) (x : E) (g : ℝ) (y v v' : E) :
    ∑ b, p b * ‖x + g • nz p n K q₀ h c y v v' b‖ ^ 2 = ‖x‖ ^ 2 + g ^ 2 * ∑ b, p b * ‖nz p n K q₀ h c y v v' b‖ ^ 2 := by
  have k : ∀ b, p b * ‖x + g • nz p n K q₀ h c y v v' b‖ ^ 2 =
      p b * ‖x‖ ^ 2 + 2 * g * ⟪x, p b • nz p n K q₀ h c y v v' b⟫ + g ^ 2 * (p b * ‖nz p n K q₀ h c y v v' b‖ ^ 2) := fun b => by
    rw [norm_add_sq_real, norm_smul, mul_pow, norm_eq_abs, sq_abs, real_inner_smul_right, real_inner_smul_right]; ring
  simp only [k, sum_add_distrib, ← mul_sum, ← sum_mul, ← inner_sum, nz_mean N, inner_zero_right, N.p1]
  ring

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace B] [MeasurableSingletonClass B] {ν : Measure B} [IsProbabilityMeasure ν]

/-- **The velocities after one step.** -/
theorem vel_step (N : Cmp p H s n K m q₀ h c σ e C α) (hα : 1 ≤ C * α) (hν : ∀ b, ν.real {b} = p b) (z z' : E × E) :
    ∫⁻ w, ENNReal.ofReal (ww (F1 s n K h c σ z w, F0 H n K m q₀ h c σ z' w)) ∂(ν.prod (stdGaussian E)) ≤
      ENNReal.ofReal ((1 - α / 2) * ww (z, z') + 500 * C ^ 5 * (dd h e (z, z') ^ 2 + e ^ 2 * rr m h e (z, z') ^ 2)) := by
  have S := sz_pair N (z, z')
  have k := BigIter.one hν (f := fun w => ww (F1 s n K h c σ z w, F0 H n K m q₀ h c σ z' w)) (fun _ => sq_nonneg _)
    (u := fun b => ‖vk s n K h b (mid h z) z.2 - vk (fun y => -H (y - m)) (fun b _ => n b q₀) (fun b _ => K b q₀) h b (mid h z') z'.2‖ ^ 2) (w := fun _ => 0)
    (t := 0) (r := 0) fun b ζ => by
      rw [inner_zero_left, zero_mul, zero_mul, add_zero, add_zero, add_zero]; exact vel_diff N z z' b ζ
  refine k.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [zero_mul, zero_mul, add_zero, add_zero]
  exact kick_diff N hα S

/-- **The distance after one step.** -/
theorem Ph_step (N : Cmp p H s n K m q₀ h c σ e C α) (hα : 1 ≤ C * α) (hν : ∀ b, ν.real {b} = p b) {G : ℝ}
    (hG : G = 1 + (Module.finrank ℝ E : ℝ) * (Module.finrank ℝ E + 2)) (z z' : E × E) :
    ∫⁻ w, ENNReal.ofReal (Ph p K m q₀ h c e (wt C G) (F1 s n K h c σ z w, F0 H n K m q₀ h c σ z' w)) ∂(ν.prod (stdGaussian E)) ≤
      ENNReal.ofReal ((1 + c₅ C G * e ^ 2) * Ph p K m q₀ h c e (wt C G) (z, z') + c₅ C G * e ^ 4 * rr m h e (z, z') ^ 2) := by
  have S := sz_pair N (z, z')
  have C1 := N.C1
  have C0 : 0 ≤ C := by linarith
  have G1 : 1 ≤ G := by rw [hG]; have : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) * (Module.finrank ℝ E + 2) := by positivity
                        linarith
  obtain ⟨a1, a2, a3⟩ := consts C1 G1
  have e0 := N.e0
  have e1 := N.e1
  obtain ⟨g0, g1⟩ := gs_le N
  obtain ⟨X, hX⟩ : ∃ X, X = 28800 * C ^ 16 * e ^ 2 * (dd h e (z, z') ^ 2 + e ^ 2 * rr m h e (z, z') ^ 2) := ⟨_, rfl⟩
  have X0 : 0 ≤ X := by rw [hX]; positivity
  have w0 : ∀ q : (E × E) × (E × E), 0 ≤ ww q := fun _ => sq_nonneg _
  have k := BigIter.one hν (f := fun w => Ph p K m q₀ h c e (wt C G) (F1 s n K h c σ z w, F0 H n K m q₀ h c σ z' w))
    (fun o => add_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (w0 _)))
    (u := fun b => (1 + e ^ 2) * ‖(P1 p K m h c e z - P0 p K m q₀ h c e z') + gs h c e • nz p n K q₀ h c (mid h z) z.2 z'.2 b‖ ^ 2 +
      wt C G * e ^ 2 * ‖vk s n K h b (mid h z) z.2 - vk (fun y => -H (y - m)) (fun b _ => n b q₀) (fun b _ => K b q₀) h b (mid h z') z'.2‖ ^ 2 + X) (w := fun _ => 0)
    (t := 0) (r := X) fun b ζ => by
      rw [inner_zero_left, zero_mul, add_zero, add_zero]
      have h1 := pos_le N hα z z' b ζ
      have h2 := mul_le_mul_of_nonneg_left (vel_diff N z z' b ζ) (show 0 ≤ wt C G * e ^ 2 by positivity)
      rw [← hX] at h1
      unfold Ph; linarith
  refine k.trans (ENNReal.ofReal_le_ofReal ?_)
  have sum : ∑ b, p b * ((1 + e ^ 2) * ‖(P1 p K m h c e z - P0 p K m q₀ h c e z') + gs h c e • nz p n K q₀ h c (mid h z) z.2 z'.2 b‖ ^ 2 +
      wt C G * e ^ 2 * ‖vk s n K h b (mid h z) z.2 - vk (fun y => -H (y - m)) (fun b _ => n b q₀) (fun b _ => K b q₀) h b (mid h z') z'.2‖ ^ 2 + X) =
      (1 + e ^ 2) * (‖P1 p K m h c e z - P0 p K m q₀ h c e z'‖ ^ 2 + gs h c e ^ 2 * ∑ b, p b * ‖nz p n K q₀ h c (mid h z) z.2 z'.2 b‖ ^ 2) +
        wt C G * e ^ 2 * ∑ b, p b * ‖vk s n K h b (mid h z) z.2 - vk (fun y => -H (y - m)) (fun b _ => n b q₀) (fun b _ => K b q₀) h b (mid h z') z'.2‖ ^ 2 + X := by
    have j : ∀ x y : B → ℝ, ∑ b, p b * ((1 + e ^ 2) * x b + wt C G * e ^ 2 * y b + X) =
        (1 + e ^ 2) * ∑ b, p b * x b + wt C G * e ^ 2 * ∑ b, p b * y b + X := fun x y => by
      have i : ∀ b, p b * ((1 + e ^ 2) * x b + wt C G * e ^ 2 * y b + X) = (1 + e ^ 2) * (p b * x b) + wt C G * e ^ 2 * (p b * y b) + p b * X :=
        fun b => by ring
      simp only [i, sum_add_distrib, ← mul_sum, ← sum_mul, N.p1, one_mul]
    rw [← lead N]; exact j _ _
  rw [sum, zero_mul, add_zero]
  have q1 := nz_sq N hα S
  have q2 := kick_diff N hα S
  have q3 := join (G := G) C1 hα G1 (sq_nonneg ‖P1 p K m h c e z - P0 p K m q₀ h c e z'‖) (w0 (z, z')) S.r1 S.rv'
    (dist_le N hα z z')
  refine le_trans ?_ q3
  have q4 : (1 + e ^ 2) * gs h c e ^ 2 ≤ 2 * C ^ 2 * e ^ 2 := by
    calc (1 + e ^ 2) * gs h c e ^ 2 ≤ (1 + 1) * (C * e) ^ 2 := by have := pow_le_one₀ e0.le e1 (n := 2); gcongr
      _ = _ := by ring
  have q5 : (1 + e ^ 2) * gs h c e ^ 2 * ∑ b, p b * ‖nz p n K q₀ h c (mid h z) z.2 z'.2 b‖ ^ 2 ≤
      2 * C ^ 2 * e ^ 2 * (6 * C ^ 2 * ww (z, z') + 1800 * C ^ 10 * (dd h e (z, z') ^ 2 + e ^ 2 * rr m h e (z, z') ^ 2)) :=
    mul_le_mul q4 q1 (sum_nonneg fun b _ => mul_nonneg (N.p0 b) (sq_nonneg _)) (by positivity)
  have q6 := mul_le_mul_of_nonneg_left q2 (show 0 ≤ wt C G * e ^ 2 by positivity)
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = dd h e (z, z') ^ 2 + e ^ 2 * rr m h e (z, z') ^ 2 := ⟨_, rfl⟩
  have Q0 : 0 ≤ Q := by rw [hQ]; positivity
  have W0 := w0 (z, z')
  have q7 : 2 * C ^ 2 * e ^ 2 * (6 * C ^ 2 * ww (z, z') + 1800 * C ^ 10 * Q) + X * G ≤ c₃ C G * e ^ 2 * (ww (z, z') + Q) := by
    have h1 : C ^ 4 ≤ C ^ 16 * G := by
      calc C ^ 4 ≤ C ^ 16 := pow_le_pow_right₀ C1 (by norm_num)
        _ ≤ _ := le_mul_of_one_le_right (by positivity) G1
    have h2 : C ^ 12 ≤ C ^ 16 * G := by
      calc C ^ 12 ≤ C ^ 16 := pow_le_pow_right₀ C1 (by norm_num)
        _ ≤ _ := le_mul_of_one_le_right (by positivity) G1
    have h3 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ e ^ 2 * ww (z, z') by positivity)
    have h4 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ e ^ 2 * Q by positivity)
    have h5 : 0 ≤ C ^ 16 * G * (e ^ 2 * ww (z, z')) := by positivity
    have h6 : 0 ≤ C ^ 16 * G * (e ^ 2 * Q) := by positivity
    rw [hX, ← hQ, c₃]
    linarith
  rw [← hQ] at q5
  have q8 : X + X * ((Module.finrank ℝ E : ℝ) * (Module.finrank ℝ E + 2)) = X * G := by rw [hG]; ring
  have q9 : c₃ C G * e ^ 2 * (ww (z, z') + Q) = c₃ C G * e ^ 2 * (ww (z, z') + dd h e (z, z') ^ 2 + e ^ 2 * rr m h e (z, z') ^ 2) := by rw [hQ]; ring
  rw [q9] at q7
  have q10 : ww (z, z') = ‖z.2 - z'.2‖ ^ 2 := rfl
  dsimp only at q6
  rw [← q10] at q6
  linarith

end RTS.BigPairStep
