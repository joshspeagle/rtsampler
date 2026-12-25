import RTS.Adjusted.RadialLimit.AdjustedLimitConvergence

/-!
# A trajectory in high dimensions with any number of steps (paper on constant-speed samplers, online appendix, `thm:f-tested`)

The target is `N(0, I_D)` with `D = n + 1`, the scores are exact, and the step is `h = ℓ D^{-1/4}` in the units of the paper. With
`t = D^{-1/8}` this is `h = ℓ t²`. The archive has the limits of the energy error and of the end of a trajectory for the number of steps
`K = ⌊ϑ/h + 1/2⌋`. The paper takes any `K` with `K h → ϑ`, and this module has the limits for it.

* `energy_any`: the energy error of `K` steps, with an error bound that is uniform over the start and over `K h ≤ 2 ϑ`.
* `rotation_any`: `K` steps rotate the pair for the radius by the angle `√2 K h` and the pair of a coordinate by the angle `K h`.
* `det_any`: the limits of the energy error and of the end along convergent starts and directions.
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.AnyLength

open Sampler GaussianStart RadialStep Trajectory MartsLimit LargeTag LargeNoise LargeLimitChain LargeRadialChain

set_option maxHeartbeats 800000 in
/-- **The energy error.** Uniformly over the starts with `|V₀| ≤ D^{1/8}/2` and over the numbers of steps with `K h ≤ 2 ϑ`, the energy error of
a trajectory is within `C (1 + |V₀|) D^{-1/4}` of its limit for the duration `K h`. -/
theorem energy_any {ℓ ϑ : ℝ} (hℓ : 0 < ℓ) (hϑ : 0 < ϑ) : ∃ C, 0 < C ∧ ∃ t₀, 0 < t₀ ∧
    ∀ (t : ℝ) (K : ℕ) (V : ℕ → ℂ), 0 < t → t ≤ t₀ → ‖V 0‖ ≤ 1 / t / 2 →
      K * (ℓ * t ^ 2) ≤ 2 * ϑ → (∀ k, V (k + 1) = Phi ℓ t (V k)) →
      |∑ k ∈ Finset.range K, nn t * EnergyIdentity.Gam (del ℓ t ((V k).re - kap ℓ) (V k).im)
        (bet ℓ t ((V k).re - kap ℓ) (V k).im) - Flim ℓ (K * (ℓ * t ^ 2)) (V 0)| ≤ C * (1 + ‖V 0‖) * t ^ 2 := by
  obtain ⟨C, hC, t₀, ht₀, hloc⟩ := local_step hℓ
  have hκ : 0 < kap ℓ := by unfold kap; positivity
  refine ⟨kap ℓ * 6 + kap ℓ * (4 * C * ϑ / ℓ) + 3 * ℓ ^ 4 * ϑ * C, by positivity,
    min t₀ (min (1 / 2) (ℓ / (4 * C * ϑ))), by positivity,
    fun t K V t0 ht hV0 hK2 hV => ?_⟩
  obtain ⟨ht1, ht2, ht4⟩ : t ≤ t₀ ∧ t ≤ 1 / 2 ∧ t ≤ ℓ / (4 * C * ϑ) := by
    simpa [le_min_iff] using ht
  have tt : t ^ 2 ≤ t := by nlinarith
  have tl1 : t ≤ 1 := by linarith
  obtain ⟨M, hM⟩ : ∃ M, M = max 1 ‖V 0‖ := ⟨_, rfl⟩
  have M1 : 1 ≤ M := hM ▸ le_max_left _ _
  have MV : ‖V 0‖ ≤ M := hM ▸ le_max_right _ _
  have MU : M ≤ 1 + ‖V 0‖ := by rw [hM]; exact max_le (by linarith [norm_nonneg (V 0)]) (by linarith)
  have M2 : 2 * M * t ≤ 1 := by
    have a : ‖V 0‖ * (2 * t) ≤ 1 := by
      calc ‖V 0‖ * (2 * t) ≤ 1 / t / 2 * (2 * t) := mul_le_mul_of_nonneg_right hV0 (by positivity)
        _ = 1 := by field_simp
    rw [hM]; rcases max_choice 1 ‖V 0‖ with h | h <;> rw [h] <;> linarith
  have hs : 4 * C * ϑ / ℓ * t ^ 2 ≤ 1 := by
    have a : t ^ 2 ≤ ℓ / (4 * C * ϑ) := tt.trans ht4
    calc 4 * C * ϑ / ℓ * t ^ 2 ≤ 4 * C * ϑ / ℓ * (ℓ / (4 * C * ϑ)) :=
          mul_le_mul_of_nonneg_left a (by positivity)
      _ = 1 := by field_simp
  have p2 : 0 < ℓ * t ^ 2 := by positivity
  have orb := fun k hk => orbit hloc hℓ hC t0 ht1 M1 M2 hs hV MV k hk
  have t8 : t ^ 8 ≤ 1 / 2 := (pow_le_of_le_one t0.le tl1 (by norm_num)).trans ht2
  have each : ∀ k ∈ Finset.range K, |nn t * EnergyIdentity.Gam (del ℓ t ((V k).re - kap ℓ) (V k).im)
      (bet ℓ t ((V k).re - kap ℓ) (V k).im) - -(kap ℓ * kk t) * ((V (k + 1)).re - (V k).re)| ≤
        ℓ ^ 5 * (3 / 2 * C) * (M * t ^ 6) := fun k hk => by
    have hkK : (k : ℝ) * (ℓ * t ^ 2) ≤ 2 * ϑ :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_range.mp hk).le) p2.le).trans hK2
    rw [hV k]
    exact step_remainder hloc hℓ hC t0 ht1 M1 M2 t8 (orb k hkK).2.2
  have S := Finset.abs_sum_le_sum_abs (fun k => nn t * EnergyIdentity.Gam
    (del ℓ t ((V k).re - kap ℓ) (V k).im) (bet ℓ t ((V k).re - kap ℓ) (V k).im) -
      -(kap ℓ * kk t) * ((V (k + 1)).re - (V k).re)) (Finset.range K)
  have S2 := S.trans (Finset.sum_le_sum each)
  have tel : ∑ k ∈ Finset.range K, -(kap ℓ * kk t) * ((V (k + 1)).re - (V k).re) =
      -(kap ℓ * kk t) * ((V K).re - (V 0).re) := by
    rw [← Finset.mul_sum, Finset.sum_range_sub (fun k => (V k).re)]
  rw [Finset.sum_sub_distrib, tel,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul] at S2
  have S3 : (K : ℝ) * (ℓ ^ 5 * (3 / 2 * C) * (M * t ^ 6)) ≤ 3 * ℓ ^ 4 * ϑ * C * (M * t ^ 2) := by
    have e : (K : ℝ) * (ℓ ^ 5 * (3 / 2 * C) * (M * t ^ 6)) =
        ℓ ^ 4 * (3 / 2 * C) * (M * t ^ 2) * t ^ 2 * (K * (ℓ * t ^ 2)) := by ring
    have a : t ^ 2 * (K * (ℓ * t ^ 2)) ≤ 2 * ϑ := by
      have : 0 ≤ (K : ℝ) * (ℓ * t ^ 2) := by positivity
      nlinarith
    rw [e, mul_assoc _ (t ^ 2)]
    refine (mul_le_mul_of_nonneg_left a (by positivity)).trans_eq (by ring)
  -- the endpoint
  obtain ⟨o1, o2, o3⟩ := orb K hK2
  have eθ : (K : ℝ) * (√2 * (ℓ * t ^ 2)) = √2 * (K * (ℓ * t ^ 2)) := by ring
  rw [eθ] at o1
  have E2 : |(V K).re - (rot (√2 * (K * (ℓ * t ^ 2))) (V 0)).re| ≤ 4 * C * ϑ / ℓ * (M * t ^ 2) := by
    rw [← Complex.sub_re]; exact (Complex.abs_re_le_norm _).trans (o1.trans o2)
  have E3 : |(kk t - 1) * ((V K).re - (V 0).re)| ≤ 6 * (M * t ^ 2) := by
    have a : |(V K).re - (V 0).re| ≤ 3 * M := by
      have := abs_sub (V K).re (V 0).re
      linarith [(Complex.abs_re_le_norm (V K)), (Complex.abs_re_le_norm (V 0))]
    have b : t ^ 8 ≤ t ^ 2 := pow_le_pow_of_le_one t0.le tl1 (by norm_num)
    rw [abs_mul]
    calc _ ≤ 2 * t ^ 8 * (3 * M) := mul_le_mul (kk_sub t0 t8) a (abs_nonneg _) (by positivity)
      _ ≤ 2 * t ^ 2 * (3 * M) := by gcongr
      _ = _ := by ring
  have eF : Flim ℓ (K * (ℓ * t ^ 2)) (V 0) = -kap ℓ * ((rot (√2 * (K * (ℓ * t ^ 2))) (V 0)).re - (V 0).re) := by
    simp only [Flim, rot]; ring
  have X : 0 ≤ t ^ 2 := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left MU (by positivity)) X)
  rw [eF, mul_assoc]
  exact combine hκ (S2.trans S3) E2 E3

set_option maxHeartbeats 800000 in
/-- **The two rotations.** Uniformly over the starts with `|V₀| ≤ D^{1/8}/2`, over the vector `e` and over the numbers of steps with
`K h ≤ 2 ϑ`, a trajectory is a rotation up to an error of the order `D^{-1/4}`: by the angle `√2 K h` for the pair that belongs to the radius,
and by the angle `K h` for the pair `(e·x, √D e·u)`. -/
theorem rotation_any {ℓ ϑ : ℝ} (hℓ : 0 < ℓ) (hϑ : 0 < ϑ) : ∃ C, 0 < C ∧ ∃ t₀, 0 < t₀ ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (t : ℝ) (K : ℕ) (z : Phase E) (e : E), 0 < t → t ≤ t₀ → nn t = cod E → 0 < cod E → 0 < mm z →
      ‖VV ℓ t z‖ ≤ 1 / t / 2 → K * (ℓ * t ^ 2) ≤ 2 * ϑ →
      ‖VV ℓ t ((stp (hh ℓ t))^[K] z) - rot (√2 * (K * (ℓ * t ^ 2))) (VV ℓ t z)‖ ≤ C * (1 + ‖VV ℓ t z‖) * t ^ 2 ∧
        ‖tag t e ((stp (hh ℓ t))^[K] z) - rot (K * (ℓ * t ^ 2)) (tag t e z)‖ ≤ C * ‖tag t e z‖ * t ^ 2 := by
  obtain ⟨C, hC, t₀, ht₀, hloc⟩ := local_step hℓ
  obtain ⟨A, hA⟩ : ∃ A, A = 2 * ℓ + C + 1 := ⟨_, rfl⟩
  have A0 : 0 < A := by rw [hA]; positivity
  obtain ⟨C2, hC2⟩ : ∃ C2, C2 = 80 * A ^ 2 * ϑ / ℓ := ⟨_, rfl⟩
  have C20 : 0 < C2 := by rw [hC2]; positivity
  refine ⟨4 * C * ϑ / ℓ + 2 * C2, by positivity,
    min t₀ (min (1 / 2) (min (ℓ / (4 * C * ϑ)) (min (1 / (4 * A)) (1 / C2)))), by positivity,
    fun E _ _ _ _ _ t K z e t0 ht hn h0 hz hV0 hK2 => ?_⟩
  obtain ⟨ht1, ht2, ht4, ht5, ht6⟩ : t ≤ t₀ ∧ t ≤ 1 / 2 ∧ t ≤ ℓ / (4 * C * ϑ) ∧ t ≤ 1 / (4 * A) ∧
      t ≤ 1 / C2 := by simpa only [le_min_iff] using ht
  have tt : t ^ 2 ≤ t := by nlinarith
  have tl1 : t ≤ 1 := by linarith
  obtain ⟨M, hM⟩ : ∃ M, M = max 1 ‖VV ℓ t z‖ := ⟨_, rfl⟩
  have M1 : 1 ≤ M := hM ▸ le_max_left _ _
  have MV : ‖VV ℓ t z‖ ≤ M := hM ▸ le_max_right _ _
  have MU : M ≤ 1 + ‖VV ℓ t z‖ := by
    rw [hM]; exact max_le (by linarith [norm_nonneg (VV ℓ t z)]) (by linarith)
  have M2 : 2 * M * t ≤ 1 := by
    have a : ‖VV ℓ t z‖ * (2 * t) ≤ 1 := by
      calc ‖VV ℓ t z‖ * (2 * t) ≤ 1 / t / 2 * (2 * t) := mul_le_mul_of_nonneg_right hV0 (by positivity)
        _ = 1 := by field_simp
    rw [hM]; rcases max_choice 1 ‖VV ℓ t z‖ with h | h <;> rw [h] <;> linarith
  have hs : 4 * C * ϑ / ℓ * t ^ 2 ≤ 1 := by
    have a : t ^ 2 ≤ ℓ / (4 * C * ϑ) := tt.trans ht4
    calc 4 * C * ϑ / ℓ * t ^ 2 ≤ 4 * C * ϑ / ℓ * (ℓ / (4 * C * ϑ)) :=
          mul_le_mul_of_nonneg_left a (by positivity)
      _ = 1 := by field_simp
  have p2 : 0 < ℓ * t ^ 2 := by positivity
  have t2 : 0 < t ^ 2 := by positivity
  have it := VV_iter hℓ t0 hn h0 hz
  have orb := fun k hk => orbit hloc hℓ hC t0 ht1 M1 M2 hs (V := fun k => (Phi ℓ t)^[k] (VV ℓ t z))
    (fun k => Function.iterate_succ_apply' _ _ _) MV k hk
  have t8 : t ^ 8 ≤ 1 / 2 := (pow_le_of_le_one t0.le tl1 (by norm_num)).trans ht2
  have eθ : (K : ℝ) * (√2 * (ℓ * t ^ 2)) = √2 * (K * (ℓ * t ^ 2)) := by ring
  constructor
  · -- the radial plane
    obtain ⟨o1, o2, -⟩ := orb K hK2
    rw [eθ] at o1
    rw [(it K).1]
    calc ‖(Phi ℓ t)^[K] (VV ℓ t z) - rot (√2 * (K * (ℓ * t ^ 2))) (VV ℓ t z)‖ ≤ 4 * C * ϑ / ℓ * (M * t ^ 2) := o1.trans o2
      _ ≤ (4 * C * ϑ / ℓ + 2 * C2) * (M * t ^ 2) := by gcongr; linarith
      _ ≤ (4 * C * ϑ / ℓ + 2 * C2) * ((1 + ‖VV ℓ t z‖) * t ^ 2) := by gcongr
      _ = _ := by ring
  · -- the tagged coordinate
    obtain ⟨a, ha⟩ : ∃ a, a = A * t ^ 2 := ⟨_, rfl⟩
    have a4 : a ≤ 1 / 4 := by
      rw [ha]
      calc A * t ^ 2 ≤ A * (1 / (4 * A)) := mul_le_mul_of_nonneg_left (tt.trans ht5) A0.le
        _ = 1 / 4 := by field_simp
    have a8 : t ^ 8 ≤ a ^ 2 := by
      have A1 : 1 ≤ A := by rw [hA]; linarith
      have : t ^ 2 ≤ a := by rw [ha]; exact le_mul_of_one_le_left t2.le A1
      calc t ^ 8 ≤ t ^ 4 := pow_le_pow_of_le_one t0.le tl1 (by norm_num)
        _ = (t ^ 2) ^ 2 := by ring
        _ ≤ a ^ 2 := pow_le_pow_left₀ t2.le this 2
    have a3 : ℓ * t ^ 2 ≤ a := by rw [ha, hA]; nlinarith
    have each : ∀ k < K, ‖tag t e ((stp (hh ℓ t))^[k + 1] z) - rot (ℓ * t ^ 2) (tag t e ((stp (hh ℓ t))^[k] z))‖ ≤
        40 * a ^ 2 * ‖tag t e ((stp (hh ℓ t))^[k] z)‖ := fun k hk => by
      have hkK : (k : ℝ) * (ℓ * t ^ 2) ≤ 2 * ϑ :=
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) p2.le).trans hK2
      have o3 := (orb k hkK).2.2
      rw [← (it k).1] at o3
      obtain ⟨-, ⟨d0, d1, -, b1, -⟩, -⟩ := hloc t (2 * M) _ t0 ht1 (by linarith) M2 o3
      rw [Function.iterate_succ_apply']
      have bt : C * (2 * M * t ^ 4) ≤ C * t ^ 2 := by
        have : 2 * M * t ^ 4 ≤ t ^ 2 := by
          calc 2 * M * t ^ 4 = 2 * M * t * t ^ 3 := by ring
            _ ≤ 1 * t ^ 3 := mul_le_mul_of_nonneg_right M2 (by positivity)
            _ ≤ t ^ 2 := by rw [one_mul]; exact pow_le_pow_of_le_one t0.le tl1 (by norm_num)
        exact mul_le_mul_of_nonneg_left this hC.le
      refine tag_step hℓ t0 t8 hn h0 (it k).2 e (d1.trans ?_) ?_ a3 a8 a4
      · rw [ha, hA]; nlinarith [mul_pos hC t2]
      · rw [ha, hA]; nlinarith [mul_pos hC t2]
    have g := gron (P := fun k => tag t e ((stp (hh ℓ t))^[k] z)) (by positivity : 0 ≤ 40 * a ^ 2) each K le_rfl
    simp only [Function.iterate_zero, id] at g
    obtain ⟨N, hN⟩ : ∃ N, N = ‖tag t e z‖ := ⟨_, rfl⟩
    have N0 : 0 ≤ N := by rw [hN]; exact norm_nonneg _
    rw [← hN] at g ⊢
    have pw : (1 + 40 * a ^ 2) ^ K - 1 ≤ 2 * C2 * t ^ 2 := by
      have e1 : (1 + 40 * a ^ 2) ^ K ≤ exp (K * (40 * a ^ 2)) := by
        rw [exp_natCast_mul]
        exact pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp (40 * a ^ 2)]) K
      have e2 : (K : ℝ) * (40 * a ^ 2) ≤ C2 * t ^ 2 := by
        have : (K : ℝ) * (40 * a ^ 2) = 40 * A ^ 2 / ℓ * t ^ 2 * (K * (ℓ * t ^ 2)) := by rw [ha]; field_simp
        rw [this]
        calc 40 * A ^ 2 / ℓ * t ^ 2 * (K * (ℓ * t ^ 2)) ≤ 40 * A ^ 2 / ℓ * t ^ 2 * (2 * ϑ) :=
              mul_le_mul_of_nonneg_left hK2 (by positivity)
          _ = C2 * t ^ 2 := by rw [hC2]; ring
      have e3 : C2 * t ^ 2 ≤ 1 := by
        calc C2 * t ^ 2 ≤ C2 * (1 / C2) := mul_le_mul_of_nonneg_left (tt.trans ht6) C20.le
          _ = 1 := by field_simp
      have e4 := (abs_le.mp (abs_exp_sub_one_le (x := C2 * t ^ 2) (by rwa [abs_of_nonneg (by positivity)]))).2
      rw [abs_of_nonneg (by positivity)] at e4
      have e5 := exp_le_exp.mpr e2
      linarith
    calc _ ≤ ((1 + 40 * a ^ 2) ^ K - 1) * N := g
      _ ≤ 2 * C2 * t ^ 2 * N := mul_le_mul_of_nonneg_right pw N0
      _ ≤ (4 * C * ϑ / ℓ + 2 * C2) * t ^ 2 * N := by gcongr; linarith [show 0 ≤ 4 * C * ϑ / ℓ by positivity]
      _ = _ := by ring

/-! ### Convergent starts -/

/-- The energy error of `K` steps from `(x, u)`, with `h = ℓ D^{-1/4}` and `D = n + 1`. -/
noncomputable def err (ℓ : ℝ) (K n : ℕ) : Phase (LargeNoise.Sp n) → ℝ :=
  energy L0 field (moves (DKD (hh ℓ (EnergyLaw.tt n))) fun _ : Fin K => ())

/-- The position after these steps. -/
noncomputable def last (ℓ : ℝ) (K n : ℕ) (p : Phase (LargeNoise.Sp n)) : LargeNoise.Sp n :=
  (Sampler.run field (moves (DKD (hh ℓ (EnergyLaw.tt n))) fun _ : Fin K => ()) p).1

theorem measurable_err (ℓ : ℝ) (K n : ℕ) : Measurable (err ℓ K n) := by
  obtain ⟨a, b⟩ := measurable_run' (measurable_field (E := LargeNoise.Sp n)) (moves (DKD (hh ℓ (EnergyLaw.tt n))) fun _ : Fin K => ())
  have := measurable_L0 (E := LargeNoise.Sp n)
  unfold err energy; fun_prop

theorem measurable_last (ℓ : ℝ) (K n : ℕ) : Measurable (last ℓ K n) :=
  measurable_fst.comp (measurable_run' (measurable_field (E := LargeNoise.Sp n)) (moves (DKD (hh ℓ (EnergyLaw.tt n))) fun _ : Fin K => ())).1

variable {n : ℕ → ℕ} {x : ∀ i, LargeNoise.Sp (n i)}

set_option maxHeartbeats 1000000 in
/-- **The limit of one trajectory.** Let `K h → ϑ`. If the pair of the start converges to `s`, `x·u` to `a` and `√D u₁` to `b`, then the energy
error converges to `κ (s₀ - r')` and the pair of the end to `(r', s₁ cos ϑ + b sin ϑ)`, where `κ = √2 ℓ²/12` and
`r' = -κ + (s₀ + κ) cos √2ϑ + a sin √2ϑ`. -/
theorem det_any {ℓ ϑ : ℝ} (hℓ : 0 < ℓ) (hϑ : 0 < ϑ) (hn : Tendsto n atTop atTop) {K : ℕ → ℕ}
    (hK : Tendsto (fun i => (K i : ℝ) * (ℓ * EnergyLaw.tt (n i) ^ 2)) atTop (𝓝 ϑ)) {u : ∀ i, Dir (LargeNoise.Sp (n i))} {s : R2} {a b : ℝ} (hx : Tendsto (fun i => pr (n i) (x i)) atTop (𝓝 s))
    (ha : Tendsto (fun i => ⟪x i, (u i : LargeNoise.Sp (n i))⟫) atTop (𝓝 a))
    (hb : Tendsto (fun i => √((n i : ℝ) + 1) * (u i : LargeNoise.Sp (n i)) 0) atTop (𝓝 b)) {r' : ℝ}
    (hr' : r' = -kap ℓ + (s 0 + kap ℓ) * cos (√2 * ϑ) + a * sin (√2 * ϑ)) :
    Tendsto (fun i => err ℓ (K i) (n i) (x i, u i)) atTop (𝓝 (kap ℓ * (s 0 - r'))) ∧
      Tendsto (fun i => pr (n i) (last ℓ (K i) (n i) (x i, u i))) atTop (𝓝 !₂[r', cos ϑ * s 1 + sin ϑ * b]) := by
  have c0 : Tendsto (fun i => rad (n i) (x i)) atTop (𝓝 (s 0)) :=
    ((by fun_prop : Continuous fun v : R2 => v 0).tendsto s).comp hx
  have c1 : Tendsto (fun i => x i 0) atTop (𝓝 (s 1)) := ((by fun_prop : Continuous fun v : R2 => v 1).tendsto s).comp hx
  have D := D_tendsto hn
  have nR : Tendsto (fun i => (n i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  let t : ℕ → ℝ := fun i => EnergyLaw.tt (n i)
  have tpos : ∀ i, 0 < t i := fun i => EnergyLaw.tt_pos _
  have tlim : Tendsto t atTop (𝓝 0) := EnergyLaw.tt_tendsto.comp hn
  let z : ∀ i, Phase (LargeNoise.Sp (n i)) := fun i => (x i, u i)
  have hnn : ∀ i, nn (t i) = cod (LargeNoise.Sp (n i)) := fun i => by
    have := cod_Sp (n i)
    rw [EnergyLaw.nn_tt]; exact_mod_cast this.symm
  have ev0 : ∀ᶠ i in atTop, 0 < n i := hn.eventually_gt_atTop 0
  -- the ratio of the two normalizations
  have ρ1 : Tendsto (fun i => √(2 * ((n i : ℝ) + 1)) / √(2 * (n i : ℝ))) atTop (𝓝 1) := by
    have e : ∀ᶠ i in atTop, √(1 + ((n i : ℝ))⁻¹) = √(2 * ((n i : ℝ) + 1)) / √(2 * (n i : ℝ)) := by
      filter_upwards [ev0] with i hi
      have p : (0 : ℝ) < n i := by exact_mod_cast hi
      rw [← sqrt_div (by positivity)]
      congr 1; field_simp
    have := ((tendsto_inv_atTop_zero.comp nR).const_add 1).sqrt
    simp only [Function.comp_def, add_zero, sqrt_one] at this
    exact this.congr' e
  have s2n : Tendsto (fun i => √(2 * (n i : ℝ))) atTop atTop := tendsto_sqrt_atTop.comp (nR.const_mul_atTop two_pos)
  have s2D : Tendsto (fun i => √(2 * ((n i : ℝ) + 1))) atTop atTop := tendsto_sqrt_atTop.comp (D.const_mul_atTop two_pos)
  -- the start in the radial plane
  let mt : ℕ → ℝ := fun i => (mm (z i) - (n i : ℝ)) / √(2 * (n i : ℝ))
  have mt1 : Tendsto mt atTop (𝓝 (s 0)) := by
    have e : ∀ᶠ i in atTop, rad (n i) (x i) * (√(2 * ((n i : ℝ) + 1)) / √(2 * (n i : ℝ))) +
        (1 - ⟪x i, (u i : LargeNoise.Sp (n i))⟫ ^ 2) / √(2 * (n i : ℝ)) = mt i := by
      filter_upwards [ev0] with i hi
      have p : (0 : ℝ) < n i := by exact_mod_cast hi
      have q1 := (sqrt_pos.mpr (by positivity : 0 < 2 * ((n i : ℝ) + 1))).ne'
      have q2 := (sqrt_pos.mpr (by positivity : 0 < 2 * (n i : ℝ))).ne'
      simp only [mt, rad, mm, qq, z]
      field_simp
      ring
    have := (c0.mul ρ1).add ((((ha.pow 2).const_sub 1)).div_atTop s2n)
    rw [mul_one, add_zero] at this
    exact this.congr' e
  have mpos : ∀ᶠ i in atTop, 0 < mm (z i) := by
    have a1 : Tendsto (fun i => mt i + √(2 * (n i : ℝ)) / 2) atTop atTop := mt1.add_atTop (s2n.atTop_div_const two_pos)
    filter_upwards [a1.eventually_gt_atTop 0, ev0] with i h1 hi
    have p : (0 : ℝ) < n i := by exact_mod_cast hi
    have q2 := sqrt_pos.mpr (by positivity : 0 < 2 * (n i : ℝ))
    have q3 := sq_sqrt (by positivity : 0 ≤ 2 * (n i : ℝ))
    have h2 := mul_pos h1 q2
    simp only [mt] at h2
    rw [add_mul, div_mul_cancel₀ _ q2.ne'] at h2
    nlinarith
  let V : ℕ → ℂ := fun i => VV ℓ (t i) (z i)
  have Vre : ∀ i, (V i).re = mt i + kap ℓ := fun i => by simp only [V, VV, mt, t, EnergyLaw.nn_tt]
  have Vim : ∀ i, (V i).im = ⟪x i, (u i : LargeNoise.Sp (n i))⟫ := fun i => rfl
  have Vr : Tendsto (fun i => (V i).re) atTop (𝓝 (s 0 + kap ℓ)) := by simp only [Vre]; exact mt1.add_const _
  have Vi : Tendsto (fun i => (V i).im) atTop (𝓝 a) := by simp only [Vim]; exact ha
  have cplx : ∀ {f : ℕ → ℂ} {p q : ℝ}, Tendsto (fun i => (f i).re) atTop (𝓝 p) → Tendsto (fun i => (f i).im) atTop (𝓝 q) →
      Tendsto f atTop (𝓝 ⟨p, q⟩) := fun {f p q} hp hq => by
    have := ((Complex.continuous_ofReal.tendsto _).comp hp).add
      (((Complex.continuous_ofReal.tendsto _).comp hq).mul_const Complex.I)
    rw [← Complex.mk_eq_add_mul_I] at this
    exact this.congr fun i => (Complex.mk_eq_add_mul_I _ _).symm
  have V1 := cplx Vr Vi
  let T : ℕ → ℂ := fun i => tag (t i) (EuclideanSpace.single 0 1 : LargeNoise.Sp (n i)) (z i)
  have Tr : Tendsto (fun i => (T i).re) atTop (𝓝 (s 1)) := by
    refine c1.congr fun i => ?_
    simp only [T, tag, z]; rw [EuclideanSpace.inner_single_left]; simp
  have Ti : Tendsto (fun i => (T i).im) atTop (𝓝 b) := by
    refine hb.congr fun i => ?_
    simp only [T, tag, z]
    rw [EuclideanSpace.inner_single_left, div_eq_inv_mul, tt_four]; simp
  have T1 := cplx Tr Ti
  -- the bounds
  have bdd : ∀ᶠ i in atTop, ‖V i‖ ≤ 1 / t i / 2 := by
    have : Tendsto (fun i => ‖V i‖ * t i) atTop (𝓝 0) := by simpa using V1.norm.mul tlim
    filter_upwards [this.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with i h
    rw [div_div, le_div_iff₀ (by have := tpos i; positivity)]; linarith
  obtain ⟨C, hC, t₀, ht₀, H⟩ := rotation_any hℓ hϑ
  obtain ⟨C', hC', t₁, ht₁, H'⟩ := energy_any hℓ hϑ
  let θ : ℕ → ℝ := fun i => (K i : ℝ) * (ℓ * t i ^ 2)
  have hθ : Tendsto θ atTop (𝓝 ϑ) := hK
  have hK2 : ∀ᶠ i in atTop, (K i : ℝ) * (ℓ * t i ^ 2) ≤ 2 * ϑ := (hθ.eventually (gt_mem_nhds (by linarith : ϑ < 2 * ϑ))).mono fun _ h => h.le
  have c1θ : Tendsto (fun i => cos (θ i)) atTop (𝓝 (cos ϑ)) := (continuous_cos.tendsto _).comp hθ
  have s1θ : Tendsto (fun i => sin (θ i)) atTop (𝓝 (sin ϑ)) := (continuous_sin.tendsto _).comp hθ
  have c2θ : Tendsto (fun i => cos (√2 * θ i)) atTop (𝓝 (cos (√2 * ϑ))) := (continuous_cos.tendsto _).comp (hθ.const_mul _)
  have s2θ : Tendsto (fun i => sin (√2 * θ i)) atTop (𝓝 (sin (√2 * ϑ))) := (continuous_sin.tendsto _).comp (hθ.const_mul _)
  have et0 : ∀ᶠ i in atTop, t i ≤ t₀ := (tlim.eventually (gt_mem_nhds ht₀)).mono fun _ h => h.le
  have et1 : ∀ᶠ i in atTop, t i ≤ t₁ := (tlim.eventually (gt_mem_nhds ht₁)).mono fun _ h => h.le
  let zK : ∀ i, Phase (LargeNoise.Sp (n i)) := fun i => (stp (hh ℓ (t i)))^[K i] (z i)
  have small : ∀ {f : ℕ → ℝ} {L : ℝ}, Tendsto f atTop (𝓝 L) → Tendsto (fun i => f i * t i ^ 2) atTop (𝓝 0) := fun {f L} h => by
    have := h.mul (tlim.pow 2)
    simpa using this
  have b1 : Tendsto (fun i => VV ℓ (t i) (zK i) - rot (√2 * θ i) (V i)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (small ((V1.norm.const_add 1).const_mul C))
    filter_upwards [et0, mpos, bdd, ev0, hK2] with i h1 h2 h3 h4 h5
    exact (H _ (t i) (K i) (z i) (EuclideanSpace.single 0 1) (tpos i) h1 (hnn i) (by rw [cod_Sp]; exact h4) h2 h3 h5).1
  have b2 : Tendsto (fun i => tag (t i) (EuclideanSpace.single 0 1 : LargeNoise.Sp (n i)) (zK i) - rot (θ i) (T i)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (small (T1.norm.const_mul C))
    filter_upwards [et0, mpos, bdd, ev0, hK2] with i h1 h2 h3 h4 h5
    exact (H _ (t i) (K i) (z i) (EuclideanSpace.single 0 1) (tpos i) h1 (hnn i) (by rw [cod_Sp]; exact h4) h2 h3 h5).2
  -- the end in the radial plane
  have reT : Tendsto Complex.re (𝓝 0) (𝓝 0) := by simpa using Complex.continuous_re.tendsto 0
  have imT : Tendsto Complex.im (𝓝 0) (𝓝 0) := by simpa using Complex.continuous_im.tendsto 0
  let mK : ℕ → ℝ := fun i => (mm (zK i) - (n i : ℝ)) / √(2 * (n i : ℝ))
  have mK1 : Tendsto mK atTop (𝓝 r') := by
    have h1 := (reT.comp b1).add ((c2θ.mul Vr).add (s2θ.mul Vi))
    have h2 := h1.sub_const (kap ℓ)
    have e : 0 + (cos (√2 * ϑ) * (s 0 + kap ℓ) + sin (√2 * ϑ) * a) - kap ℓ = r' := by rw [hr']; ring
    rw [e] at h2
    refine h2.congr fun i => ?_
    simp only [Function.comp_def, Complex.sub_re, rot, VV, mK, t, EnergyLaw.nn_tt]
    ring
  have qK1 : Tendsto (fun i => qq (zK i)) atTop (𝓝 (0 + (cos (√2 * ϑ) * a - sin (√2 * ϑ) * (s 0 + kap ℓ)))) := by
    refine ((imT.comp b1).add ((c2θ.mul Vi).sub (s2θ.mul Vr))).congr fun i => ?_
    simp only [Function.comp_def, Complex.sub_im, rot, VV]
    ring
  have rK : Tendsto (fun i => rad (n i) (zK i).1) atTop (𝓝 r') := by
    have e : ∀ᶠ i in atTop, mK i / (√(2 * ((n i : ℝ) + 1)) / √(2 * (n i : ℝ))) + (qq (zK i) ^ 2 - 1) / √(2 * ((n i : ℝ) + 1)) =
        rad (n i) (zK i).1 := by
      filter_upwards [ev0] with i hi
      have p : (0 : ℝ) < n i := by exact_mod_cast hi
      have q1 := (sqrt_pos.mpr (by positivity : 0 < 2 * ((n i : ℝ) + 1))).ne'
      have q2 := (sqrt_pos.mpr (by positivity : 0 < 2 * (n i : ℝ))).ne'
      simp only [mK, rad, mm]
      field_simp
      ring
    have := (mK1.div ρ1 one_ne_zero).add (((qK1.pow 2).sub_const 1).div_atTop s2D)
    rw [div_one, add_zero] at this
    exact this.congr' e
  have tK : Tendsto (fun i => (zK i).1 0) atTop (𝓝 (cos ϑ * s 1 + sin ϑ * b)) := by
    have h1 := (reT.comp b2).add ((c1θ.mul Tr).add (s1θ.mul Ti))
    rw [zero_add] at h1
    refine h1.congr fun i => ?_
    simp only [Function.comp_def, Complex.sub_re, rot, tag]
    rw [EuclideanSpace.inner_single_left]; simp
  constructor
  · -- the energy error
    have h1 : Tendsto (fun i => err ℓ (K i) (n i) (x i, u i) - Flim ℓ (θ i) (V i)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (small ((V1.norm.const_add 1).const_mul C'))
      filter_upwards [et1, mpos, bdd, ev0, hK2] with i h1 h2 h3 h4 h5
      have e : err ℓ (K i) (n i) (x i, u i) = EnergyLaw.WW ℓ (t i) (K i) (V i) :=
        energy_eq hℓ (tpos i) (hnn i) (by rw [cod_Sp]; exact h4) (K i) h2
      rw [e]
      exact H' (t i) (K i) (fun k => (Phi ℓ (t i))^[k] (V i)) (tpos i) h1 h3 h5 fun k => Function.iterate_succ_apply' _ _ _
    have h2 : Tendsto (fun i => Flim ℓ (θ i) (V i)) atTop (𝓝 (kap ℓ * ((s 0 + kap ℓ) * (1 - cos (√2 * ϑ)) - a * sin (√2 * ϑ)))) :=
      ((Vr.mul (c2θ.const_sub 1)).sub (Vi.mul s2θ)).const_mul _
    have h3 := h1.add h2
    have e : 0 + kap ℓ * ((s 0 + kap ℓ) * (1 - cos (√2 * ϑ)) - a * sin (√2 * ϑ)) = kap ℓ * (s 0 - r') := by rw [hr']; ring
    rw [e] at h3
    exact h3.congr fun i => by ring
  · -- the end point
    have e : ∀ i, last ℓ (K i) (n i) (x i, u i) = (zK i).1 := fun i => congrArg Prod.fst (run_iter _ _ _)
    simp only [e]
    have h : Tendsto (fun i => ![rad (n i) (zK i).1, (zK i).1 0]) atTop (𝓝 ![r', cos ϑ * s 1 + sin ϑ * b]) := by
      rw [tendsto_pi_nhds]
      intro j
      fin_cases j
      · exact rK
      · exact tK
    exact ((PiLp.continuous_toLp 2 _).tendsto _).comp h

end RTS.AnyLength
