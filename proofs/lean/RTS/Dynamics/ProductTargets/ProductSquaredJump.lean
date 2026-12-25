import RTS.Dynamics.ProductTargets.ProductEnergyLimit
import RTS.Dynamics.ProductTargets.ProductTrajectoryExpansion

/-!
# The squared jump on product targets (paper: `thm:product`)

`jump_measure`: the squared jump per coordinate of a trajectory converges in probability to `J(ϑ)`, the mean square of
the limit displacement of one coordinate. `prod_lim` combines it with the acceptance probability.
-/

open Real MeasureTheory Measure ProbabilityTheory Filter Topology

namespace RTS.ProductJump

open Sampler ScoreMoments LeapFun StepFun PairLaw PairMeans Corrector KickStep Coarse PairFam Expansion CoordLimit
  MartsLimit SamplerRun ProductStart Fluctuation ProductLimit

variable {L s s1 s2 s3 : ℝ → ℝ} {M : ℝ}

/-- The squared displacement of a trajectory of `K` steps, per coordinate. -/
noncomputable def jp (s : ℝ → ℝ) (h : ℝ) (K : ℕ) {n : ℕ} (z : Phase (Sp n)) : ℝ :=
  ‖(run (fld s) (moves (DKD h) fun _ : Fin K => ()) z).1 - z.1‖ ^ 2 / ((n : ℝ) + 1)

theorem jp_eq (h : ℝ) (K : ℕ) {n : ℕ} (z : Phase (Sp n)) :
    jp s h K z = avg fun i => ((co ((st s h)^[K] z) i).1 - (co z i).1) ^ 2 := by
  rw [jp, (run_moves h K z).1, norm_sum, SamplerRun.avg_eq]; rfl

set_option maxHeartbeats 1600000 in
theorem jump_point (P : Pot L s s1 s2 s3 M) {Λ ϑ : ℝ} (Λ0 : 0 < Λ) (t0 : 0 ≤ ϑ) {f : LeapMap.Z → ℝ} {Cf : ℝ} (Cf0 : 0 ≤ Cf)
    (hf : ∀ z, |f z| ≤ Cf * LeapMap.w s z)
    (hd : ∀ (η : Eta) (n : ℕ), 0 < η.1 → Ks ϑ η.1 n → ∀ z, |(((LeapMap.S s η.1)^[n] z).1 - z.1) - f z| ≤ Cf * η.1 * LeapMap.w s z) :
    ∃ p0 : ℕ, ∀ A : ℝ, ∃ C h1, 0 ≤ C ∧ 0 < h1 ∧ ∀ (n : ℕ) (η : Eta) (K : ℕ) (X : Fin (n + 1) → LeapMap.Z), 1 ≤ n → 0 < η.1 → η.1 ≤ h1 →
      ((n : ℝ) + 1) * η.1 ^ 4 = Λ → Ks ϑ η.1 K → (WithLp.toLp 2 fun i => (X i).2 : Sp n) ≠ 0 →
      (avg fun i => s (X i).1 ^ 2) ≤ kap L s + 1 → (avg fun i => LeapMap.w s (X i) ^ p0) ≤ A →
      Phi L s s1 s2 η.1 K X ≤ 1 / 4 →
      |jp s (√((n : ℝ) + 1) * η.1) K (ph X) - avg fun i => f (X i) ^ 2| ≤ C * (√(Phi L s s1 s2 η.1 K X + η.1 ^ 4) + η.1) := by
  have k0 : 0 ≤ kap L s + 1 := by
    have : 0 ≤ kap L s := integral_nonneg fun z => sq_nonneg _
    linarith
  have T0 : 0 ≤ ϑ + 1 := by linarith
  obtain ⟨c, B, c1, B1, hr⟩ := run_of P Λ0 k0 T0 0
  obtain ⟨pc, hco⟩ := coarse P (ϑ + 1) c B (by linarith) (by linarith)
  obtain ⟨CR, CR1, hR⟩ := RR_sq P (ϑ + 1)
  refine ⟨pc + 2, fun A => ?_⟩
  obtain ⟨C1, C11, hco⟩ := hco A
  have c0 : 0 < c := by linarith
  have A0 := abs_nonneg A
  refine ⟨(C1 * CR + Cf) * ((C1 * CR + Cf) * 3 + 2 * Cf) * |A|, 1 / (2 * c), by positivity, by positivity,
    fun n η K X hn h0 hη hΛ hKs hG hs hA hΦ => ?_⟩
  have hK := Ks_le t0 h0 hKs
  obtain ⟨lam, l0, hl⟩ := co_ph hG
  have hc : c * η.1 ≤ 1 / 2 := by
    calc _ ≤ c * (1 / (2 * c)) := by gcongr
      _ = _ := by field_simp
  obtain ⟨hl2, q, ε, J, R, -, -⟩ := hr n η K (ph X) X lam hn h0 hc hΛ hK hl hs
  have e1 := η.2.2
  have W1 := fun i => LeapMap.one_le_w s (X i)
  have W0 := fun i => (LeapMap.w0 s (X i)).le
  have hAp : ∀ p ≤ pc + 2, (avg fun i => LeapMap.w s (X i) ^ p) ≤ A := fun p hp =>
    (avg_mono fun i => pow_le_pow_right₀ (W1 i) hp).trans hA
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = Phi L s s1 s2 η.1 K X := ⟨_, rfl⟩
  have Fs0 : 0 ≤ ∑ k ∈ Finset.range K, η.1 * ∑ i, fl L s s1 s2 i η.1 (K - 1 - k) k X ^ 2 := by positivity
  have t2 : tt X ^ 2 ≤ φ := by rw [hφ, Phi]; linarith [sq_nonneg (fl L s s1 s2 4 η.1 K 0 X)]
  have φ0 : 0 ≤ φ := (sq_nonneg _).trans t2
  rw [← hφ] at hΦ ⊢
  have ht : |tt X| ≤ 1 / 2 := abs_le_of_sq_le_sq (by linarith) (by norm_num)
  obtain ⟨l1, l2, l3⟩ := lam_facts l0 hl2 ht
  obtain ⟨R2, -⟩ := hR (Fin (n + 1)) η K X lam h0 hK l1
  obtain ⟨hz, -⟩ := hco (Fin (n + 1)) Λ η K X lam _ q ε R hK l3 (hAp _ (by omega))
  obtain ⟨r, hrr⟩ : ∃ r, r = √(φ + η.1 ^ 4) := ⟨_, rfl⟩
  have r0 : 0 ≤ r := by rw [hrr]; positivity
  have r2 : r ^ 2 = φ + η.1 ^ 4 := by rw [hrr]; exact sq_sqrt (by positivity)
  have r1 : r ≤ 2 := by
    have : η.1 ^ 4 ≤ 1 := pow_le_one₀ h0.le e1
    nlinarith
  have hRR : RR s η K X lam ≤ CR * r := by
    rw [← hφ, ← r2] at R2
    refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (by positivity))
    rw [mul_pow]
    have : CR ≤ CR ^ 2 := by nlinarith
    exact R2.trans (by gcongr)
  rw [← hrr, jp_eq]
  obtain ⟨d, hdd⟩ : ∃ d, d = C1 * (CR * r) + Cf * η.1 := ⟨_, rfl⟩
  have d0 : 0 ≤ d := by rw [hdd]; positivity
  have d1 : d ≤ (C1 * CR + Cf) * (r + η.1) := by
    rw [hdd]
    have : 0 ≤ C1 * CR * η.1 := by positivity
    have : 0 ≤ Cf * r := by positivity
    linarith
  have d3 : d ≤ (C1 * CR + Cf) * 3 := d1.trans (by gcongr; linarith)
  have x : ∀ i, |((co ((st s (√((n : ℝ) + 1) * η.1))^[K] (ph X)) i).1 - (co (ph X) i).1) - f (X i)| ≤ d * LeapMap.w s (X i) := fun i => by
    have a := (norm_fst_le _).trans (hz K le_rfl i).1
    have b := hd η K h0 hKs (X i)
    rw [hl i]
    simp only [Prod.fst_sub, norm_eq_abs] at a
    have a' : C1 * LeapMap.w s (X i) * RR s η K X lam ≤ C1 * LeapMap.w s (X i) * (CR * r) := by
      have := W0 i; gcongr
    have t := abs_add_le ((co ((st s (√((n : ℝ) + 1) * η.1))^[K] (ph X)) i).1 - ((LeapMap.S s η.1)^[K] (X i)).1)
      ((((LeapMap.S s η.1)^[K] (X i)).1 - (X i).1) - f (X i))
    rw [show ((co ((st s (√((n : ℝ) + 1) * η.1))^[K] (ph X)) i).1 - ((LeapMap.S s η.1)^[K] (X i)).1) +
      ((((LeapMap.S s η.1)^[K] (X i)).1 - (X i).1) - f (X i)) =
      ((co ((st s (√((n : ℝ) + 1) * η.1))^[K] (ph X)) i).1 - (X i).1) - f (X i) by ring] at t
    rw [hdd, add_mul]
    linarith
  rw [← avg_sub]
  calc _ ≤ avg fun i => d * (d + 2 * Cf) * LeapMap.w s (X i) ^ 2 := (avg_abs _).trans (avg_mono fun i => by
        obtain ⟨y, hy⟩ : ∃ y, y = (co ((st s (√((n : ℝ) + 1) * η.1))^[K] (ph X)) i).1 - (co (ph X) i).1 := ⟨_, rfl⟩
        have xi := x i
        rw [← hy] at xi ⊢
        have w1 := W0 i
        have fi := hf (X i)
        have : |y + f (X i)| ≤ (d + 2 * Cf) * LeapMap.w s (X i) := by
          have t := abs_add_le (y - f (X i)) (2 * f (X i))
          rw [show y - f (X i) + 2 * f (X i) = y + f (X i) by ring, abs_mul, abs_two] at t
          linarith
        rw [show y ^ 2 - f (X i) ^ 2 = (y - f (X i)) * (y + f (X i)) by ring, abs_mul]
        calc _ ≤ (d * LeapMap.w s (X i)) * ((d + 2 * Cf) * LeapMap.w s (X i)) := by gcongr
          _ = _ := by ring)
    _ = d * (d + 2 * Cf) * avg fun i => LeapMap.w s (X i) ^ 2 := avg_mul _ _
    _ ≤ d * (d + 2 * Cf) * |A| := by gcongr; exact (hAp 2 (by omega)).trans (le_abs_self _)
    _ ≤ ((C1 * CR + Cf) * (r + η.1)) * ((C1 * CR + Cf) * 3 + 2 * Cf) * |A| := by gcongr
    _ = _ := by ring

section

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {Pr : Measure Ω} [IsProbabilityMeasure Pr]

/-- A bounded factor that converges in probability can be taken out of a mean. -/
theorem prod_lim {Y a : ℕ → Ω → ℝ} {B J α : ℝ} (mY : ∀ n, AEMeasurable (Y n) Pr) (ma : ∀ n, AEMeasurable (a n) Pr)
    (hB : ∀ᶠ n in atTop, ∀ ω, |Y n ω| ≤ B) (a1 : ∀ n ω, |a n ω| ≤ 1)
    (hY : ∀ ε, 0 < ε → Tendsto (fun n => Pr.real {ω | ε ≤ |Y n ω - J|}) atTop (𝓝 0))
    (ha : Tendsto (fun n => ∫ ω, a n ω ∂Pr) atTop (𝓝 α)) :
    Tendsto (fun n => ∫ ω, Y n ω * a n ω ∂Pr) atTop (𝓝 (J * α)) := by
  have key : Tendsto (fun n => ∫ ω, Y n ω * a n ω ∂Pr - J * ∫ ω, a n ω ∂Pr) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop']
    intro ε hε
    have B1 : 0 < |B| + |J| + 1 := by positivity
    have h2 := (hY (ε / 2) (by positivity)).eventually (gt_mem_nhds (by positivity : 0 < ε / 2 / (|B| + |J| + 1)))
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hB.and h2)
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨b, p⟩ := hN n hn.le
    have ia : Integrable (a n) Pr := .of_bound (ma n).aestronglyMeasurable 1 (.of_forall (a1 n))
    have iY : Integrable (Y n) Pr := .of_bound (mY n).aestronglyMeasurable B (.of_forall b)
    have iYa : Integrable (fun ω => Y n ω * a n ω) Pr := .of_bound ((mY n).mul (ma n)).aestronglyMeasurable B (.of_forall fun ω => by
      rw [norm_eq_abs, abs_mul]
      calc _ ≤ B * 1 := mul_le_mul (b ω) (a1 n ω) (abs_nonneg _) ((abs_nonneg _).trans (b ω))
        _ = B := mul_one _)
    have m1 : AEMeasurable (fun ω => |Y n ω - J|) Pr := by have := mY n; fun_prop
    have ms : NullMeasurableSet {ω | ε / 2 ≤ |Y n ω - J|} Pr := nullMeasurableSet_le aemeasurable_const m1
    rw [dist_zero_right, ← integral_const_mul, ← integral_sub iYa (ia.const_mul J)]
    refine (norm_integral_le_integral_norm _).trans_lt ?_
    have i1 : Integrable (fun ω => ε / 2 + ({ω | ε / 2 ≤ |Y n ω - J|}).indicator (fun _ => |B| + |J| + 1) ω) Pr :=
      (integrable_const _).add ((integrable_const _).indicator₀ ms)
    calc _ ≤ ∫ ω, ε / 2 + ({ω | ε / 2 ≤ |Y n ω - J|}).indicator (fun _ => |B| + |J| + 1) ω ∂Pr := by
          refine integral_mono (iYa.sub (ia.const_mul J)).norm i1 fun ω => ?_
          have e : ‖Y n ω * a n ω - J * a n ω‖ ≤ |Y n ω - J| := by
            rw [← sub_mul, norm_eq_abs, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (a1 n ω)
          refine e.trans ?_
          by_cases h : ω ∈ {ω | ε / 2 ≤ |Y n ω - J|}
          · simp only [Set.indicator_of_mem h]
            have := abs_sub (Y n ω) J
            linarith [b ω, le_abs_self B]
          · simp only [Set.indicator_of_notMem h]
            simp only [Set.mem_setOf_eq, not_le] at h; linarith
      _ = ε / 2 + Pr.real {ω | ε / 2 ≤ |Y n ω - J|} * (|B| + |J| + 1) := by
          rw [integral_add (integrable_const _) ((integrable_const _).indicator₀ ms), integral_indicator₀ ms]
          simp [measureReal_def]
      _ < ε / 2 + ε / 2 / (|B| + |J| + 1) * (|B| + |J| + 1) := by gcongr
      _ = ε := by field_simp; ring
  have := key.add (ha.const_mul J)
  simpa using this

end

section

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {Pr : Measure Ω} [IsProbabilityMeasure Pr] {Y : ℕ → Ω → LeapMap.Z}
variable (hY : ∀ i, HasLaw (Y i) (mu L) Pr) (hi : iIndepFun Y Pr)
include hY hi

theorem hp_step' (ℓ : ℝ) (n : ℕ) : ℓ * ((n : ℝ) + 1) ^ (1 / 4 : ℝ) = √((n : ℝ) + 1) * hp ℓ n := (hp_step ℓ n).symm

set_option maxHeartbeats 1600000 in
/-- The squared jump converges in probability. -/
theorem jump_measure (P : Pot L s s1 s2 s3 M) {ϑ : ℝ} (hϑ : 0 < ϑ) {f : LeapMap.Z → ℝ} {Cf : ℝ} (Cf0 : 0 ≤ Cf) (mf : Measurable f)
    (hf : ∀ z, |f z| ≤ Cf * LeapMap.w s z)
    (hd : ∀ (η : Eta) (n : ℕ), 0 < η.1 → Ks ϑ η.1 n → ∀ z, |(((LeapMap.S s η.1)^[n] z).1 - z.1) - f z| ≤ Cf * η.1 * LeapMap.w s z)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ => Pr.real {ω | ε ≤ |jp s (ℓ * ((n : ℝ) + 1) ^ (1 / 4 : ℝ)) (Kn ℓ ϑ n) (ph (X Y n ω)) - ∫ z, f z ^ 2 ∂mu L|})
      atTop (𝓝 0) := by
  have cs := P.cs
  have cw : Continuous (LeapMap.w s) := by unfold LeapMap.w; fun_prop
  have Λ0 : 0 < ℓ ^ 4 := by positivity
  obtain ⟨p0, H⟩ := jump_point P Λ0 hϑ.le Cf0 hf hd
  obtain ⟨C, h1, C0, h10, H⟩ := H (mom L s p0 + 1)
  obtain ⟨CΦ, CΦ0, hΦ⟩ := Phi_mean hY hi P (ϑ + 1)
  obtain ⟨a, ha⟩ : ∃ a, a = min (1 / 4) ((ε / (8 * (C + 1))) ^ 2) := ⟨_, rfl⟩
  have a0 : 0 < a := by rw [ha]; positivity
  have sa : C * √a ≤ ε / 8 := by
    have : √a ≤ ε / (8 * (C + 1)) := by
      rw [sqrt_le_left (by positivity), ha]; exact min_le_right _ _
    calc _ ≤ C * (ε / (8 * (C + 1))) := by gcongr
      _ ≤ ε / 8 := by rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  obtain ⟨I1, hI1⟩ : ∃ I, I = ∫ z, (s z.1 ^ 2) ^ 2 ∂mu L := ⟨_, rfl⟩
  obtain ⟨I2, hI2⟩ : ∃ I, I = ∫ z, (LeapMap.w s z ^ p0) ^ 2 ∂mu L := ⟨_, rfl⟩
  obtain ⟨I3, hI3⟩ : ∃ I, I = ∫ z, (f z ^ 2) ^ 2 ∂mu L := ⟨_, rfl⟩
  have hl := hp_lim ℓ
  have hb : Tendsto (fun n => I1 * (hp ℓ n ^ 4 / ℓ ^ 4) + I2 * (hp ℓ n ^ 4 / ℓ ^ 4) + CΦ * (hp ℓ n ^ 4 / ℓ ^ 4 + hp ℓ n ^ 4) / a +
      I3 * (hp ℓ n ^ 4 / ℓ ^ 4) / (ε / 4) ^ 2) atTop (𝓝 0) := by
    have x := (hl.pow 4).div_const (ℓ ^ 4)
    have := (((x.const_mul I1).add (x.const_mul I2)).add (((x.add (hl.pow 4)).const_mul CΦ).div_const a)).add
      ((x.const_mul I3).div_const ((ε / 4) ^ 2))
    simpa using this
  have ev : ∀ᶠ n in atTop, 1 ≤ n ∧ hp ℓ n ≤ 1 ∧ hp ℓ n ≤ h1 ∧ C * hp ℓ n ≤ ε / 8 ∧ C * hp ℓ n ^ 2 ≤ ε / 8 := by
    have b1 := hl.eventually (eventually_le_nhds one_pos)
    have b2 := hl.eventually (eventually_le_nhds h10)
    have l4 := hl.const_mul C
    rw [mul_zero] at l4
    have b4 := l4.eventually (eventually_le_nhds (by positivity : 0 < ε / 8))
    have l5 := (hl.pow 2).const_mul C
    rw [zero_pow two_ne_zero, mul_zero] at l5
    have b5 := l5.eventually (eventually_le_nhds (by positivity : 0 < ε / 8))
    filter_upwards [eventually_ge_atTop 1, b1, b2, b4, b5] with n x1 x2 x3 x4 x5
    exact ⟨x1, x2, x3, x4, x5⟩
  refine squeeze_zero' (.of_forall fun n => measureReal_nonneg) (ev.mono fun n hn => ?_) hb
  obtain ⟨n1, e1, e2, e4, e5⟩ := hn
  have h0 := hp_pos hℓ n
  have ee : (et ℓ hℓ n).1 = hp ℓ n := min_eq_right e1
  have hΛ := hp_four ℓ n
  have hKs : Ks ϑ (hp ℓ n) (Kn ℓ ϑ n) := Kn_Ks (by positivity)
  have hK : (Kn ℓ ϑ n : ℝ) * hp ℓ n ≤ ϑ + 1 := by
    have := Ks_le hϑ.le (η := et ℓ hℓ n) (by rw [ee]; exact h0) (n := Kn ℓ ϑ n) (by rw [ee]; exact hKs)
    rwa [ee] at this
  have D0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have eD : 1 / ((n : ℝ) + 1) = hp ℓ n ^ 4 / ℓ ^ 4 := by rw [← hΛ]; field_simp
  have H := H n (et ℓ hℓ n) (Kn ℓ ϑ n)
  have hΦ := hΦ (et ℓ hℓ n) (Kn ℓ ϑ n) n
  simp only [ee, hp_step] at H hΦ
  obtain ⟨J1, V1⟩ := var_avg hY hi P (f := fun z => s z.1 ^ 2) (by fun_prop) (kap_sq P) n
  obtain ⟨J2, V2⟩ := var_avg hY hi P (f := fun z => LeapMap.w s z ^ p0) (by fun_prop) (C := 1) (p := p0)
    (fun z => by rw [one_mul, abs_of_nonneg (pow_nonneg (LeapMap.w0 s z).le _)]) n
  obtain ⟨J3, V3⟩ := hΦ hK
  obtain ⟨J4, V4⟩ := var_avg hY hi P (f := fun z => f z ^ 2) (by fun_prop) (C := Cf ^ 2) (p := 2)
    (fun z => by rw [abs_pow, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hf z) 2) n
  have Q1 := mark hY hi one_pos (fun ω => sq_nonneg _) J1 V1
  have Q2 := mark hY hi one_pos (fun ω => sq_nonneg _) J2 V2
  have P0 : ∀ ω, 0 ≤ Phi L s s1 s2 (hp ℓ n) (Kn ℓ ϑ n) (X Y n ω) := fun ω => by unfold Phi; positivity
  have Q3 := mark hY hi a0 P0 J3 V3
  have Q4 := mark hY hi (by positivity : 0 < (ε / 4) ^ 2) (fun ω => sq_nonneg _) J4 V4
  rw [← hI1, div_one, div_eq_mul_one_div, eD] at Q1
  rw [← hI2, div_one, div_eq_mul_one_div, eD] at Q2
  rw [eD] at Q3
  rw [← hI3, div_eq_mul_one_div I3, eD] at Q4
  refine le_trans ?_ (add_le_add (add_le_add (add_le_add Q1 Q2) Q3) Q4)
  refine le_trans ?_ (add_le_add (add_le_add (measureReal_union_le _ _) le_rfl) le_rfl)
  refine le_trans ?_ (add_le_add (measureReal_union_le _ _) le_rfl)
  refine le_trans ?_ (measureReal_union_le _ _)
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [ne_zero P hY n] with ω hG hω
  by_contra hc
  have hc : ¬(((1 ≤ ((avg fun j => s (X Y n ω j).1 ^ 2) - ∫ z, s z.1 ^ 2 ∂mu L) ^ 2 ∨
      1 ≤ ((avg fun j => LeapMap.w s (X Y n ω j) ^ p0) - ∫ z, LeapMap.w s z ^ p0 ∂mu L) ^ 2) ∨
      a ≤ Phi L s s1 s2 (hp ℓ n) (Kn ℓ ϑ n) (X Y n ω)) ∨
      (ε / 4) ^ 2 ≤ ((avg fun j => f (X Y n ω j) ^ 2) - ∫ z, f z ^ 2 ∂mu L) ^ 2) := hc
  simp only [not_or, not_le] at hc
  obtain ⟨⟨⟨g1, g2⟩, g3⟩, g4⟩ := hc
  have g1 := (abs_lt.mp ((sq_lt_one_iff_abs_lt_one _).mp g1)).2
  have g2 := (abs_lt.mp ((sq_lt_one_iff_abs_lt_one _).mp g2)).2
  have g4 := abs_lt_of_sq_lt_sq g4 (by positivity)
  have g5 : Phi L s s1 s2 (hp ℓ n) (Kn ℓ ϑ n) (X Y n ω) ≤ 1 / 4 := g3.le.trans (by rw [ha]; exact min_le_left _ _)
  have F := H (X Y n ω) n1 h0 e2 hΛ hKs hG (by change _ ≤ (∫ z, s z.1 ^ 2 ∂mu L) + 1; linarith)
    (by change _ ≤ (∫ z, LeapMap.w s z ^ p0 ∂mu L) + 1; linarith) g5
  have hω : ε ≤ |jp s (ℓ * ((n : ℝ) + 1) ^ (1 / 4 : ℝ)) (Kn ℓ ϑ n) (ph (X Y n ω)) - ∫ z, f z ^ 2 ∂mu L| := hω
  have q : √(Phi L s s1 s2 (hp ℓ n) (Kn ℓ ϑ n) (X Y n ω) + hp ℓ n ^ 4) ≤ √a + hp ℓ n ^ 2 := by
    rw [sqrt_le_left (by positivity)]
    have := sq_sqrt a0.le
    have : 0 ≤ √a * hp ℓ n ^ 2 := by positivity
    nlinarith [g3]
  have F3 : C * (√(Phi L s s1 s2 (hp ℓ n) (Kn ℓ ϑ n) (X Y n ω) + hp ℓ n ^ 4) + hp ℓ n) ≤ C * ((√a + hp ℓ n ^ 2) + hp ℓ n) := by gcongr
  have t := abs_sub_le (jp s (ℓ * ((n : ℝ) + 1) ^ (1 / 4 : ℝ)) (Kn ℓ ϑ n) (ph (X Y n ω))) (avg fun j => f (X Y n ω j) ^ 2)
    (∫ z, f z ^ 2 ∂mu L)
  linarith

end

/-- The jump is bounded by the path length. -/
theorem jp_bound {ℓ ϑ : ℝ} (hℓ : 0 < ℓ) (hϑ : 0 < ϑ) : ∀ᶠ n : ℕ in atTop, ∀ z : Phase (Sp n),
    |jp s (ℓ * ((n : ℝ) + 1) ^ (1 / 4 : ℝ)) (Kn ℓ ϑ n) z| ≤ (ϑ + 1) ^ 2 := by
  filter_upwards [(hp_lim ℓ).eventually (eventually_le_nhds one_pos)] with n e1 z
  have h0 := hp_pos hℓ n
  have ee : (et ℓ hℓ n).1 = hp ℓ n := min_eq_right e1
  have hK : (Kn ℓ ϑ n : ℝ) * hp ℓ n ≤ ϑ + 1 := by
    have := Ks_le hϑ.le (η := et ℓ hℓ n) (by rw [ee]; exact h0) (n := Kn ℓ ϑ n) (by rw [ee]; exact Kn_Ks (by positivity))
    rwa [ee] at this
  have D0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [← hp_step, jp, (run_moves _ _ z).1, abs_of_nonneg (by positivity), div_le_iff₀ D0]
  have a := path_len (s := s) (by positivity : 0 ≤ √((n : ℝ) + 1) * hp ℓ n) z (Kn ℓ ϑ n)
  calc _ ≤ (Kn ℓ ϑ n * (√((n : ℝ) + 1) * hp ℓ n)) ^ 2 := by gcongr
    _ = (Kn ℓ ϑ n * hp ℓ n) ^ 2 * √((n : ℝ) + 1) ^ 2 := by ring
    _ ≤ (ϑ + 1) ^ 2 * √((n : ℝ) + 1) ^ 2 := by gcongr
    _ = _ := by rw [sq_sqrt D0.le]

theorem jp_meas (P : Pot L s s1 s2 s3 M) (h : ℝ) (K n : ℕ) : Measurable (jp s h K : Phase (Sp n) → ℝ) := by
  have := (measurable_run' (fld_meas P n) (moves (DKD h) fun _ : Fin K => ())).1
  unfold jp; fun_prop

end RTS.ProductJump
