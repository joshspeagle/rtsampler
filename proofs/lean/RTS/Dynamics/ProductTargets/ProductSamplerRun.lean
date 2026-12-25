import RTS.Dynamics.GaussianEnergy.MartsEnergyError
import RTS.Dynamics.ProductTargets.ProductTrajectoryExpansion

/-!
# DKD on a product target as a trajectory of coordinates (paper: `thm:product`)

`run_of`: the sampler with the exact kick, started at `(x, u)`, is a `Run` in the variables `(x_i, √D u_i)`, and its energy
error is the sum that `TrajExpand.expansion` treats. The mean square of the score along the trajectory is bounded by its value
at the start and the length of the path.
-/

open Real Finset
open scoped RealInnerProductSpace

namespace RTS.SamplerRun

open Sampler ScoreMoments LeapMap LeapFun StepFun PairLaw Corrector KickStep Coarse Expansion MartsLimit

variable {L s s1 s2 s3 : ℝ → ℝ} {M : ℝ} {n : ℕ}

/-- The score of the product target. -/
noncomputable def sv (s : ℝ → ℝ) (x : Sp n) : Sp n := WithLp.toLp 2 fun i => s (x i)

theorem sv_apply (x : Sp n) (i : Fin (n + 1)) : sv s x i = s (x i) := rfl

/-- The kick field `s(x)/(D-1)`. -/
noncomputable def fld (s : ℝ → ℝ) : Unit → Sp n → Sp n := fun _ x => (1 / (n : ℝ)) • sv s x

/-- The potential of the product target, with a constant `b` per coordinate. -/
noncomputable def LD (L : ℝ → ℝ) (b : ℝ) (x : Sp n) : ℝ := ∑ i, (L (x i) + b)

/-- One DKD step. -/
noncomputable def st (s : ℝ → ℝ) (h : ℝ) : Phase (Sp n) → Phase (Sp n) := run (fld s) ((DKD h).map fun m => (m, ()))

theorem run_moves (h : ℝ) (K : ℕ) (z : Phase (Sp n)) :
    run (fld s) (moves (DKD h) fun _ : Fin K => ()) z = (st s h)^[K] z ∧
    tot (fld s) (moves (DKD h) fun _ : Fin K => ()) z =
      ∑ k ∈ range K, tot (fld s) ((DKD h).map fun m => (m, ())) ((st s h)^[k] z) := by
  induction K generalizing z with
  | zero => simp [moves, run, tot]
  | succ K ih =>
    have e : moves (DKD h) (fun _ : Fin (K + 1) => ()) =
        ((DKD h).map fun m => (m, ())) ++ moves (DKD h) fun _ : Fin K => () := by
      simp [moves, List.ofFn_succ]
    rw [e, run_append, tot_append, sum_range_succ']
    obtain ⟨a, b⟩ := ih (st s h z)
    refine ⟨a, ?_⟩
    change _ + tot (fld s) (moves (DKD h) fun _ : Fin K => ()) (st s h z) = _
    rw [b, add_comm]; rfl

/-- The coordinates `(x_i, √D u_i)`. -/
noncomputable def co (z : Phase (Sp n)) (i : Fin (n + 1)) : LeapMap.Z := (z.1 i, √((n : ℝ) + 1) * (z.2 : Sp n) i)

theorem avg_eq (f : Fin (n + 1) → ℝ) : avg f = (∑ i, f i) / ((n : ℝ) + 1) := by
  unfold avg; rw [Fintype.card_fin]; push_cast; rfl

theorem inner_sum (x y : Sp n) : ⟪x, y⟫ = ∑ i, x i * y i := by
  rw [PiLp.inner_apply]; exact sum_congr rfl fun i _ => by simp [mul_comm]

theorem norm_sum (x : Sp n) : ‖x‖ ^ 2 = ∑ i, x i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_sum]; exact sum_congr rfl fun i _ => by ring

theorem norm_sv (y : Sp n) : ‖sv s y‖ = √((n : ℝ) + 1) * √(avg fun i => s (y i) ^ 2) := by
  have D0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [← sqrt_mul D0.le, avg_eq, mul_div_cancel₀ _ D0.ne', ← sqrt_sq (norm_nonneg (sv s y)), norm_sum]
  rfl

set_option maxHeartbeats 1600000 in
/-- **One step.** -/
theorem step_one {B Λ : ℝ} (B1 : 1 ≤ B) (Λ0 : 0 < Λ) : ∃ c, 1 ≤ c ∧ ∀ (n : ℕ) (η : ℝ) (z : Phase (Sp n)), 1 ≤ n → 0 < η →
    c * η ≤ 1 → ((n : ℝ) + 1) * η ^ 4 = Λ → √(avg fun i => s (mid η (co z i)) ^ 2) ≤ B → ∃ q ε : ℝ,
      (∀ i, co (st s (√((n : ℝ) + 1) * η) z) i = S s η (co z i) + dv s η q ε (co z i) • (η / 2, 1)) ∧
      1 / 2 ≤ 1 + η * q / 2 ∧ |q| ≤ 2 * B ∧ |ε| ≤ c * η ^ 2 ∧
      |ε + η ^ 2 * avg (fun i => s (mid η (co z i)) ^ 2) / 12| ≤ c * η ^ 4 ∧
      |q - avg fun i => chi s η (co z i)| ≤ c * η * (|q| + η ^ 2) ∧
      |(n : ℝ) / (n + 1) * tot (fld s) ((DKD (√((n : ℝ) + 1) * η)).map fun m => (m, ())) z -
        (avg fun i => s (mid η (co z i)) * (η / 2 * ((co z i).2 + (co (st s (√((n : ℝ) + 1) * η) z) i).2))) -
        η ^ 3 * (avg fun i => s (mid η (co z i)) ^ 2) * q / 6| ≤ c * η ^ 3 * |q| * (η + |q|) := by
  obtain ⟨c, c1, hc⟩ := scalar B1 Λ0
  refine ⟨c + B ^ 2 / Λ, by have : 0 ≤ B ^ 2 / Λ := by positivity
                            linarith, fun n η z hn h0 hcη hΛ hB => ?_⟩
  have b0 : 0 ≤ B ^ 2 / Λ := by positivity
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0 : ℝ) < n := by linarith
  obtain ⟨D, hD⟩ : ∃ D, D = (n : ℝ) + 1 := ⟨_, rfl⟩
  have D0 : 0 < D := by linarith
  have eD : D - 1 = n := by linarith
  have sD : 0 < √D := sqrt_pos.mpr D0
  have sD2 : √D * √D = D := mul_self_sqrt D0.le
  rw [← hD] at hΛ ⊢
  obtain ⟨r, hr⟩ : ∃ r, r = √(avg fun i => s (mid η (co z i)) ^ 2) := ⟨_, rfl⟩
  have r0 : 0 ≤ r := by rw [hr]; positivity
  have r2 : (avg fun i => s (mid η (co z i)) ^ 2) = r ^ 2 := by
    rw [hr, sq_sqrt (avg_nonneg fun i => sq_nonneg _)]
  rw [← hr] at hB
  obtain ⟨x, u⟩ := z
  obtain ⟨y, hy⟩ : ∃ y : Sp n, y = x + (√D * η / 2) • (u : Sp n) := ⟨_, rfl⟩
  have ym : ∀ i, y i = mid η (co (x, u) i) := fun i => by
    rw [hy, co, mid, ← hD]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  obtain ⟨g, hg⟩ : ∃ g, g = sv s y := ⟨_, rfl⟩
  have gi : ∀ i, g i = s (mid η (co (x, u) i)) := fun i => by rw [hg, sv_apply, ym]
  have ng : ‖g‖ = √D * r := by rw [hg, norm_sv, ← hD, hr]; simp only [ym]
  obtain ⟨w, hw⟩ : ∃ w, w = (√D * η) • fld s () y := ⟨_, rfl⟩
  have w1 : w = (√D * η * (1 / n)) • g := by rw [hw, fld, smul_smul, hg]
  have nw : ‖w‖ = dl D η r := by
    rw [w1, norm_smul, norm_eq_abs, abs_of_pos (by positivity), ng, dl, eD]
    calc _ = (√D * √D) * η * (1 / n) * r := by ring
      _ = _ := by rw [sD2]; ring
  obtain ⟨e, he⟩ : ∃ e, e = ‖w‖⁻¹ • w := ⟨_, rfl⟩
  have zero : r = 0 → g = 0 := fun h => by rw [← norm_eq_zero, ng, h, mul_zero]
  have eg : (√D * r) • e = g := by
    rcases eq_or_ne r 0 with h | h
    · rw [h, mul_zero, zero_smul, zero h]
    · rw [he, nw, w1, smul_smul, smul_smul, dl, eD]
      have : √D * r * (η * (D / ↑n) * r)⁻¹ * (√D * η * (1 / ↑n)) = 1 := by
        field_simp; rw [pow_two, sD2]
      rw [this, one_smul]
  obtain ⟨a, ha⟩ : ∃ a, a = ⟪(u : Sp n), e⟫ := ⟨_, rfl⟩
  have ne : r ≠ 0 → ‖e‖ = 1 := fun h => by
    have := ng; rw [← eg, norm_smul, norm_eq_abs, abs_of_nonneg (by positivity)] at this
    exact mul_left_cancel₀ (by positivity : √D * r ≠ 0) (by rw [this, mul_one])
  have ze : r = 0 → e = 0 := fun h => by rw [he, w1, zero h]; simp
  have a1 : |a| ≤ 1 := by
    rcases eq_or_ne r 0 with h | h
    · rw [ha, ze h, inner_zero_right, abs_zero]; exact zero_le_one
    · have := abs_real_inner_le_norm (u : Sp n) e
      rwa [ne h, Sampler.norm_dir, mul_one, ← ha] at this
  obtain ⟨q, ε, h1⟩ := hc D η r a (by linarith) h0 (by nlinarith) hΛ r0 hB a1
  simp only at h1
  obtain ⟨Z0, -, hf, hz, hk, hq0, hq1, he1, he2, hq2, hJ⟩ := h1
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = dl D η r := ⟨_, rfl⟩
  rw [← hδ] at Z0 hz hk hJ
  obtain ⟨Zz, hZ⟩ : ∃ Zz, Zz = cosh δ + a * sinh δ := ⟨_, rfl⟩
  rw [← hZ] at Z0 hz hk hJ
  have eZ : ZK w u = Zz := by rw [ZK, Z, ← he, nw, ← ha, hZ, hδ]
  obtain ⟨u', hu'⟩ : ∃ u', u' = KK w u := ⟨_, rfl⟩
  have ku : (u' : Sp n) = Zz⁻¹ • ((u : Sp n) + (sinh δ + (cosh δ - 1) * a) • e) := by
    rw [hu', KK]
    change kick ‖w‖ (‖w‖⁻¹ • w) (u : Sp n) = _
    rw [← he, kick, Z, ← ha, nw, ← hδ, ← hZ]
  have es : st s (√D * η) (x, u) = (y + (√D * η / 2) • (u' : Sp n), u') := by
    simp only [st, DKD, List.map, run, act, ← hy, ← hw, ← hu']
  have et : tot (fld s) ((DKD (√D * η)).map fun m => (m, ())) (x, u) = log Zz := by
    simp only [DKD, List.map, tot, lz, act, ← hy, ← hw, eZ]; ring
  -- the velocity
  have vi : ∀ i, √D * (u' : Sp n) i = √D * (u : Sp n) i + η * g i +
      dv s η q ε (co (x, u) i) := fun i => by
    have : (u' : Sp n) i = Zz⁻¹ * ((u : Sp n) i + (sinh δ + (cosh δ - 1) * a) * e i) := by
      rw [ku]; simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    rw [this, dv, ← gi]
    simp only [co, ← hD]
    have H : 1 + η * q / 2 ≠ 0 := by linarith
    rcases eq_or_ne r 0 with h | h
    · have := hq0 h
      have δ0 : δ = 0 := by rw [hδ, h, dl, mul_zero]
      rw [zero h, ze h, hZ, δ0, this]; simp
    · have k := hk (lt_of_le_of_ne r0 (Ne.symm h))
      have gg : g i = √D * r * e i := by
        have := congrArg (fun v : Sp n => v i) eg
        simpa using this.symm
      have : √D * (Zz⁻¹ * ((u : Sp n) i + (sinh δ + (cosh δ - 1) * a) * e i)) =
          1 / Zz * (√D * (u : Sp n) i) + (sinh δ + a * (cosh δ - 1)) / Zz / r * (√D * r * e i) := by
        field_simp
      rw [this, hz, k, ← gg]
      have H' : 2 + η * q ≠ 0 := by intro e; apply H; linarith
      field_simp; ring
  have ip : ∀ v : Sp n, (avg fun i => g i * (√D * v i)) = r * ⟪v, e⟫ := fun v => by
    have a : ⟪v, g⟫ = √D * r * ⟪v, e⟫ := by rw [← eg, inner_smul_right]
    rw [inner_sum] at a
    have : ∑ i, g i * (√D * v i) = √D * ∑ i, v i * g i := by rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    rw [avg_eq, this, a, ← hD, div_eq_iff D0.ne']
    linear_combination r * ⟪v, e⟫ * sD2
  have ie : r * ⟪(u' : Sp n), e⟫ = r * ((a + sinh δ + a * (cosh δ - 1)) / Zz) := by
    rcases eq_or_ne r 0 with h | h
    · rw [h, zero_mul, zero_mul]
    · rw [ku, inner_smul_left, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, ne h, ← ha]
      simp only [RCLike.conj_to_real]
      field_simp; ring
  have mean : (avg fun i => s (mid η (co (x, u) i)) * (η / 2 * ((co (x, u) i).2 + (co (st s (√D * η) (x, u)) i).2))) =
      η * r * ((a + (a + sinh δ + a * (cosh δ - 1)) / Zz) / 2) := by
    have : (fun i => s (mid η (co (x, u) i)) * (η / 2 * ((co (x, u) i).2 + (co (st s (√D * η) (x, u)) i).2))) =
        fun i => η / 2 * (g i * (√D * (u : Sp n) i)) + η / 2 * (g i * (√D * (u' : Sp n) i)) := by
      funext i; rw [es, ← gi]; simp only [co, ← hD]; ring
    rw [this, avg_add, avg_mul, avg_mul, ip, ip, ie, ← ha]; ring
  refine ⟨q, ε, fun i => ?_, hf, hq1, he1.trans (by gcongr; linarith), ?_, ?_, ?_⟩
  · rw [es]
    have := vi i
    rw [gi] at this
    refine Prod.ext ?_ ?_
    · simp only [co, ← hD, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ym] at this ⊢
      simp only [S, nv, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      linear_combination η / 2 * this
    · simp only [co, ← hD] at this ⊢
      simp only [S, nv, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      linear_combination this
  · rw [r2]; exact he2.trans (by gcongr; linarith)
  · have : (avg fun i => chi s η (co (x, u) i)) = a * r + η / 2 * r ^ 2 := by
      have e2 : (fun i => chi s η (co (x, u) i)) = fun i => g i * (√D * (u : Sp n) i) + η / 2 * s (mid η (co (x, u) i)) ^ 2 := by
        funext i; rw [chi, ← gi]; simp only [co, ← hD]; ring
      rw [e2, avg_add, avg_mul, ip, r2, ← ha]; ring
    rw [this]
    exact hq2.trans (by gcongr; linarith)
  · rw [et, mean, r2]
    obtain ⟨κ, hκ⟩ : ∃ κ, κ = (a + (a + sinh δ + a * (cosh δ - 1)) / Zz) / 2 := ⟨_, rfl⟩
    rw [← hκ] at hJ ⊢
    have eδ : (n : ℝ) / D * δ = η * r := by rw [hδ, dl, eD]; field_simp
    have en : (n : ℝ) / D = 1 - 1 / D := by rw [← eD]; field_simp
    have f0 : 0 ≤ (n : ℝ) / D := by positivity
    have f1 : (n : ℝ) / D ≤ 1 := by rw [div_le_one D0]; linarith
    have dec : (n : ℝ) / D * log Zz - η * r * κ - η ^ 3 * r ^ 2 * q / 6 =
        (n : ℝ) / D * (log Zz - δ * κ - η ^ 3 * r ^ 2 * q / 6) - 1 / D * (η ^ 3 * r ^ 2 * q / 6) := by
      have : η * r * κ = (n : ℝ) / D * δ * κ := by rw [eδ]
      rw [this, en]; ring
    rw [dec]
    have q0 := abs_nonneg q
    have i1 : |(n : ℝ) / D * (log Zz - δ * κ - η ^ 3 * r ^ 2 * q / 6)| ≤ c * η ^ 3 * |q| * (η + |q|) := by
      rw [abs_mul, abs_of_nonneg f0]
      exact (mul_le_of_le_one_left (abs_nonneg _) f1).trans hJ
    have η1 : η ≤ 1 := by nlinarith
    have i2 : |1 / D * (η ^ 3 * r ^ 2 * q / 6)| ≤ B ^ 2 / Λ * η ^ 3 * |q| * (η + |q|) := by
      have : 1 / D = η ^ 4 / Λ := by rw [← hΛ]; field_simp
      have e : |η ^ 4 / Λ * (η ^ 3 * r ^ 2 * q / 6)| = η ^ 4 / Λ * (η ^ 3 * r ^ 2 * |q| / 6) := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ η ^ 4 / Λ), abs_div, abs_mul,
          abs_of_nonneg (by positivity : 0 ≤ η ^ 3 * r ^ 2), abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      rw [this, e]
      have η4 : η ^ 4 ≤ η := by
        calc _ ≤ η ^ 1 := pow_le_pow_of_le_one h0.le η1 (by norm_num)
          _ = _ := pow_one _
      calc _ ≤ η / Λ * (η ^ 3 * B ^ 2 * |q| / 1) := by gcongr; norm_num
        _ = B ^ 2 / Λ * η ^ 3 * |q| * η := by ring
        _ ≤ _ := by gcongr; linarith
    refine (abs_sub _ _).trans ((add_le_add i1 i2).trans_eq (by ring))

/-- Each step moves the position by at most `h`, and the midpoint by `h/2`. -/
theorem path_len {h : ℝ} (h0 : 0 ≤ h) (z : Phase (Sp n)) (k : ℕ) : ‖((st s h)^[k] z).1 - z.1‖ ≤ k * h := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    generalize (st s h)^[k] z = y at ih ⊢
    obtain ⟨x, u⟩ := y
    change ‖x - z.1‖ ≤ _ at ih
    have e : (st s h (x, u)).1 - z.1 = (x - z.1) + ((h / 2) • (u : Sp n) +
        (h / 2) • ((KK (h • fld s () (x + (h / 2) • (u : Sp n))) u : Dir (Sp n)) : Sp n)) := by
      simp only [st, DKD, List.map, run, act]; abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have : ‖(h / 2) • (u : Sp n) + (h / 2) • ((KK (h • fld s () (x + (h / 2) • (u : Sp n))) u : Dir (Sp n)) : Sp n)‖ ≤ h := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Sampler.norm_dir, Sampler.norm_dir, norm_eq_abs, abs_of_nonneg (by positivity)]; linarith
    push_cast; linarith

theorem sv_lip (P : Pot L s s1 s2 s3 M) (x y : Sp n) : ‖sv s x - sv s y‖ ≤ M * ‖x - y‖ := by
  have M0 := P.M0
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, norm_sum, norm_sum, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_pow, ← sq_abs, ← sq_abs (M * _), abs_mul, abs_of_pos M0]
  have := P.lip (x i) (y i)
  simp only [PiLp.sub_apply, sv_apply]
  gcongr

set_option maxHeartbeats 800000 in
/-- **The sampler is a run of the coupled coordinates.** -/
theorem run_of (P : Pot L s s1 s2 s3 M) {Λ A Θ : ℝ} (Λ0 : 0 < Λ) (A0 : 0 ≤ A) (Θ0 : 0 ≤ Θ) (b : ℝ) : ∃ c B, 1 ≤ c ∧ 1 ≤ B ∧
    ∀ (n : ℕ) (η : Eta) (K : ℕ) (z : Phase (Sp n)) (X : Fin (n + 1) → LeapMap.Z) (lam : ℝ), 1 ≤ n → 0 < η.1 → c * η.1 ≤ 1 / 2 →
      ((n : ℝ) + 1) * η.1 ^ 4 = Λ → K * η.1 ≤ Θ → (∀ i, co z i = ((X i).1, lam * (X i).2)) →
      (avg fun i => s (X i).1 ^ 2) ≤ A → lam ^ 2 * (1 + tt X) = 1 ∧ ∃ q ε J : ℕ → ℝ,
      Run s c B Λ η K X lam (fun k => co ((st s (√((n : ℝ) + 1) * η.1))^[k] z)) q ε ∧
      (∀ k < K, |J k - (avg fun i => s (mid η.1 (co ((st s (√((n : ℝ) + 1) * η.1))^[k] z) i)) *
        (η.1 / 2 * ((co ((st s (√((n : ℝ) + 1) * η.1))^[k] z) i).2 +
          (co ((st s (√((n : ℝ) + 1) * η.1))^[k + 1] z) i).2))) -
        η.1 ^ 3 * (avg fun i => s (mid η.1 (co ((st s (√((n : ℝ) + 1) * η.1))^[k] z) i)) ^ 2) * q k / 6| ≤
        c * η.1 ^ 3 * |q k| * (η.1 + |q k|)) ∧
      energy (LD L b) (fld s) (moves (DKD (√((n : ℝ) + 1) * η.1)) fun _ : Fin K => ()) z = ((n : ℝ) + 1) *
        ∑ k ∈ range K, ((avg fun i => L (co ((st s (√((n : ℝ) + 1) * η.1))^[k + 1] z) i).1 -
          L (co ((st s (√((n : ℝ) + 1) * η.1))^[k] z) i).1) + J k) := by
  have M0 := P.M0
  obtain ⟨B, hB⟩ : ∃ B, B = 1 + √A + M * (Θ + 1) := ⟨_, rfl⟩
  have B1 : 1 ≤ B := by rw [hB]; have := sqrt_nonneg A; have : 0 ≤ M * (Θ + 1) := by positivity
                        linarith
  obtain ⟨c, c1, hc⟩ := step_one (s := s) B1 Λ0
  refine ⟨c, B, c1, B1, fun n η K z X lam hn h0 hcη hΛ hK hz hA => ?_⟩
  obtain ⟨D, hD⟩ : ∃ D, D = (n : ℝ) + 1 := ⟨_, rfl⟩
  have D0 : 0 < D := by rw [hD]; positivity
  have sD : 0 < √D := sqrt_pos.mpr D0
  have e0 := h0.le
  have e1 := η.2.2
  -- the mean square of the score
  have ms : ∀ k < K, √(avg fun i => s (mid η.1 (co ((st s (√D * η.1))^[k] z) i)) ^ 2) ≤ B := fun k hk => by
    obtain ⟨y, hy⟩ : ∃ y : Sp n, y = ((st s (√D * η.1))^[k] z).1 + (√D * η.1 / 2) • (((st s (√D * η.1))^[k] z).2 : Sp n) :=
      ⟨_, rfl⟩
    have ym : ∀ i, y i = mid η.1 (co ((st s (√D * η.1))^[k] z) i) := fun i => by
      rw [hy, co, mid, ← hD]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    simp only [← ym]
    have a1 : ‖y - z.1‖ ≤ √D * (Θ + 1) := by
      have : y - z.1 = (((st s (√D * η.1))^[k] z).1 - z.1) + (√D * η.1 / 2) • (((st s (√D * η.1))^[k] z).2 : Sp n) := by
        rw [hy]; abel
      rw [this]
      refine (norm_add_le _ _).trans ((add_le_add (path_len (by positivity) z k) le_rfl).trans ?_)
      rw [norm_smul, Sampler.norm_dir, norm_eq_abs, abs_of_nonneg (by positivity)]
      have : (k : ℝ) * η.1 ≤ Θ := le_trans (by
        have : (k : ℝ) ≤ K := by exact_mod_cast hk.le
        gcongr) hK
      have : √D * (k * η.1) ≤ √D * Θ := by gcongr
      have : √D * η.1 ≤ √D * 1 := by gcongr
      nlinarith
    have a2 := sv_lip P y z.1
    have a3 : ‖sv s y‖ ≤ ‖sv s z.1‖ + ‖sv s y - sv s z.1‖ := by
      have := norm_add_le (sv s z.1) (sv s y - sv s z.1)
      rwa [add_sub_cancel] at this
    rw [norm_sv, norm_sv, ← hD] at a3
    have a4 : (avg fun i => s (z.1 i) ^ 2) ≤ A := by
      refine le_of_eq_of_le ?_ hA
      congr 1; funext i
      have := congrArg Prod.fst (hz i)
      simp only [co] at this; rw [this]
    have a5 : √D * √(avg fun i => s (z.1 i) ^ 2) ≤ √D * √A := by gcongr
    have a6 : M * ‖y - z.1‖ ≤ M * (√D * (Θ + 1)) := by gcongr
    refine le_of_mul_le_mul_left ?_ sD
    rw [hB]; nlinarith
  have hc' : c * η.1 ≤ 1 := by linarith
  constructor
  · have a : ∑ i, (√D * (z.2 : Sp n) i) ^ 2 = D := by
      have := norm_sum (z.2 : Sp n)
      rw [Sampler.norm_dir] at this
      simp only [mul_pow]
      rw [← mul_sum, ← this, sq_sqrt D0.le]; ring
    have b : ∀ i, √D * (z.2 : Sp n) i = lam * (X i).2 := fun i => by
      have := congrArg Prod.snd (hz i)
      simpa only [co, ← hD] using this
    simp only [b, mul_pow] at a
    rw [← mul_sum] at a
    rw [tt, avg_eq, ← hD, add_sub_cancel, mul_div_assoc', a, div_self D0.ne']
  rw [← hD]
  have H := fun k (hk : k < K) => hc n η.1 ((st s (√D * η.1))^[k] z) hn h0 hc' hΛ (ms k hk)
  rw [← hD] at H
  choose! q ε h1 h2 h3 h4 h5 h6 h7 using H
  refine ⟨q, ε, fun k => (n : ℝ) / D * tot (fld s) ((DKD (√D * η.1)).map fun m => (m, ())) ((st s (√D * η.1))^[k] z),
    ⟨h0, by rw [Fintype.card_fin]; push_cast; exact hΛ, hz, fun k hk i => ?_, h2, h3, h4, h5, h6, hcη⟩, fun k hk => ?_, ?_⟩
  · beta_reduce; rw [Function.iterate_succ_apply']; exact h1 k hk i
  · rw [Function.iterate_succ_apply']; exact h7 k hk
  · obtain ⟨r1, r2⟩ := run_moves (s := s) (√D * η.1) K z
    have ec : cod (Sp n) = n := cod_Sp n
    rw [energy, r1, r2, ec, sum_add_distrib, mul_add]
    congr 1
    · have : ∀ k, (avg fun i => L (co ((st s (√D * η.1))^[k + 1] z) i).1 - L (co ((st s (√D * η.1))^[k] z) i).1) =
          (avg fun i => L (co ((st s (√D * η.1))^[k + 1] z) i).1) - avg fun i => L (co ((st s (√D * η.1))^[k] z) i).1 :=
        fun k => avg_sub _ _
      simp only [this]
      rw [sum_range_sub (fun k => avg fun i => L (co ((st s (√D * η.1))^[k] z) i).1), avg_eq, avg_eq, ← hD, mul_sub,
        mul_div_cancel₀ _ D0.ne', mul_div_cancel₀ _ D0.ne', LD, LD, sum_add_distrib, sum_add_distrib, add_sub_add_right_eq_sub]
      rfl
    · rw [← mul_sum, ← mul_assoc, mul_div_cancel₀ _ D0.ne']

end RTS.SamplerRun
