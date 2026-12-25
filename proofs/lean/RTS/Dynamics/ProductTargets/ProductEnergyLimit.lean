import RTS.Dynamics.ProductTargets.ProductStartLaw
import RTS.Dynamics.ProductTargets.GaussianEnergyLimitMean

/-!
# The energy error on product targets (paper: `thm:product`)

`W_point`: outside events of small probability the energy error is an average over independent coordinates plus a
deterministic shift. `W_law`: it converges in law to `N(σ²/2, σ²)` with `σ² = ℓ⁴ G(ϑ)`.
-/

open Real MeasureTheory Measure ProbabilityTheory Filter Topology

namespace RTS.ProductLimit

open Sampler ScoreMoments LeapFun StepFun PairLaw PairMeans Corrector KickStep Coarse PairFam Expansion CoordLimit
  MartsLimit SamplerRun ProductStart Fluctuation

variable {L s s1 s2 s3 : ℝ → ℝ} {M : ℝ}

theorem kap_sq (P : Pot L s s1 s2 s3 M) (z : LeapMap.Z) : |s z.1 ^ 2| ≤ 1 * LeapMap.w s z ^ 2 := by
  rw [one_mul, abs_pow]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
  unfold LeapMap.w; linarith [abs_nonneg z.2]

set_option maxHeartbeats 800000 in
/-- **The energy error of the sampler, pointwise.** -/
theorem W_point (P : Pot L s s1 s2 s3 M) {Λ Θ : ℝ} (Λ0 : 0 < Λ) (Θ0 : 0 ≤ Θ) (b : ℝ) : ∃ p0 : ℕ, ∀ A : ℝ,
    ∃ C r h1, 0 ≤ C ∧ 0 < r ∧ 0 < h1 ∧ ∀ (n : ℕ) (η : Eta) (K : ℕ) (X : Fin (n + 1) → LeapMap.Z), 1 ≤ n → 0 < η.1 → η.1 ≤ h1 →
      ((n : ℝ) + 1) * η.1 ^ 4 = Λ → K * η.1 ≤ Θ → (WithLp.toLp 2 fun i => (X i).2 : Sp n) ≠ 0 →
      (avg fun i => s (X i).1 ^ 2) ≤ kap L s + 1 → (avg fun i => LeapMap.w s (X i) ^ p0) ≤ A →
      Phi L s s1 s2 η.1 K X ≤ r →
      |energy (LD L b) (fld s) (moves (DKD (√((n : ℝ) + 1) * η.1)) fun _ : Fin K => ()) (ph X) -
        (Λ / η.1 ^ 2 * (avg fun i => V L s s1 s2 η.1 K (X i)) - Λ * det L s s1 s2 η.1 K)| ≤
        C * (η.1 + Phi L s s1 s2 η.1 K X / η.1 ^ 3) := by
  have k0 : 0 ≤ kap L s + 1 := by
    have : 0 ≤ kap L s := integral_nonneg fun z => sq_nonneg _
    linarith
  obtain ⟨c, B, c1, B1, hr⟩ := run_of P Λ0 k0 Θ0 b
  obtain ⟨p0, he⟩ := TrajExpand.expansion P Θ c B Θ0 (by linarith) B1
  refine ⟨p0, fun A => ?_⟩
  obtain ⟨C, r, h1, C0, r0, hp, he⟩ := he A
  have c0 : 0 < c := by linarith
  refine ⟨C * Λ, r, min h1 (1 / (2 * c)), by positivity, r0, lt_min hp (by positivity),
    fun n η K X hn h0 hη hΛ hK hG hs hA hΦ => ?_⟩
  obtain ⟨lam, l0, hl⟩ := co_ph hG
  have hc : c * η.1 ≤ 1 / 2 := by
    have := hη.trans (min_le_right _ _)
    calc _ ≤ c * (1 / (2 * c)) := by gcongr
      _ = _ := by field_simp
  obtain ⟨hl2, q, ε, J, R, hJ, hW⟩ := hr n η K (ph X) X lam hn h0 hc hΛ hK hl hs
  have H := he (Fin (n + 1)) Λ η K X lam _ q ε J R hJ hK l0 hl2 hA hΦ (hη.trans (min_le_left _ _))
  have D0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  obtain ⟨D, hD⟩ : ∃ D, D = (n : ℝ) + 1 := ⟨_, rfl⟩
  rw [hW]
  rw [← hD] at hΛ D0 H ⊢
  obtain ⟨T, hT⟩ : ∃ T, T = ∑ k ∈ Finset.range K, ((avg fun i => L (co ((st s (√D * η.1))^[k + 1] (ph X)) i).1 -
          L (co ((st s (√D * η.1))^[k] (ph X)) i).1) + J k) := ⟨_, rfl⟩
  rw [← hT] at H ⊢
  have a : D * η.1 ^ 2 = Λ / η.1 ^ 2 := by rw [← hΛ]; field_simp
  have e : D * T - (Λ / η.1 ^ 2 * (avg fun i => V L s s1 s2 η.1 K (X i)) - Λ * det L s s1 s2 η.1 K) =
      D * (T - η.1 ^ 2 * ((avg fun i => V L s s1 s2 η.1 K (X i)) - η.1 ^ 2 * det L s s1 s2 η.1 K)) := by
    rw [← a, ← hΛ]; ring
  rw [e, abs_mul, abs_of_pos D0]
  calc _ ≤ D * (C * η.1 ^ 2 * (η.1 ^ 3 + Phi L s s1 s2 η.1 K X / η.1)) := by gcongr
    _ = _ := by rw [← hΛ]; field_simp

/-! ### The limit in law -/

section forced

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {Pr : Measure Ω} [IsProbabilityMeasure Pr]

theorem const_measure {b : ℕ → ℝ} {c : ℝ} (h : Tendsto b atTop (𝓝 c)) : TendstoInMeasure Pr (fun n (_ : Ω) => b n) atTop fun _ => c :=
  tendstoInMeasure_of_tendsto_ae (fun n => aestronglyMeasurable_const) (.of_forall fun _ => h)

theorem add_zero_meas {f g : ℕ → Ω → ℝ} (hf : TendstoInMeasure Pr f atTop 0) (hg : TendstoInMeasure Pr g atTop 0) :
    TendstoInMeasure Pr (fun n ω => f n ω + g n ω) atTop 0 := by
  rw [tendstoInMeasure_iff_measureReal_norm] at hf hg ⊢
  intro ε hε
  have := (hf (ε / 2) (by positivity)).add (hg (ε / 2) (by positivity))
  rw [add_zero] at this
  refine squeeze_zero (fun n => measureReal_nonneg) (fun n => ?_) this
  refine le_trans (measureReal_mono fun ω hω => ?_) (measureReal_union_le _ _)
  simp only [Set.mem_setOf_eq, Pi.zero_apply, sub_zero, Set.mem_union] at hω ⊢
  by_contra hc
  simp only [not_or, not_le] at hc
  have := norm_add_le (f n ω) (g n ω)
  linarith [hc.1, hc.2]

set_option maxHeartbeats 1000000 in
theorem shift {W : ℕ → Ω → ℝ} {b : ℕ → ℝ} {c : ℝ} {v : NNReal}
    (D : TendstoInDistribution (fun n ω => W n ω - b n) atTop (id : ℝ → ℝ) (fun _ => Pr) (gaussianReal 0 v))
    (h : Tendsto b atTop (𝓝 c)) : TendstoInDistribution W atTop (id : ℝ → ℝ) (fun _ => Pr) (gaussianReal c v) := by
  have A := D.add_of_tendstoInMeasure_const (const_measure (Pr := Pr) h) fun n => aemeasurable_const
  have e2 : (fun n => (fun ω => W n ω - b n) + fun _ : Ω => b n) = W := by funext n ω; simp
  rw [e2] at A
  refine ⟨A.forall_aemeasurable, aemeasurable_id, ?_⟩
  have l : (gaussianReal 0 v).map (fun ω => id ω + c) = (gaussianReal c v).map id := by
    simp only [id]
    rw [gaussianReal_map_add_const, zero_add]; exact Measure.map_id.symm
  have G := A.tendsto
  rw [show ((gaussianReal 0 v).map (fun ω => id ω + c)).toProbabilityMeasure = ((gaussianReal c v).map id).toProbabilityMeasure from
    Subtype.ext l] at G
  exact G

set_option maxHeartbeats 1000000 in
/-- **The mean is forced by the fluctuation relation.** -/
theorem forced {W : ℕ → Ω → ℝ} {b : ℕ → ℝ} {v : NNReal} {B : ℝ}
    (D : TendstoInDistribution (fun n ω => W n ω - b n) atTop (id : ℝ → ℝ) (fun _ => Pr) (gaussianReal 0 v))
    (hb : ∀ᶠ n in atTop, |b n| ≤ B) (F : ∀ n, Acceptance.Fluct (Pr.map (W n))) :
    TendstoInDistribution W atTop (id : ℝ → ℝ) (fun _ => Pr) (gaussianReal (v / 2) v) := by
  refine shift D (tendsto_of_subseq_tendsto fun ns hns => ?_)
  have f : ∃ᶠ n in atTop, b (ns n) ∈ Set.Icc (-B) B := ((hns.eventually hb).mono fun n h => abs_le.mp h).frequently
  obtain ⟨c, -, φ, hφ, hc⟩ := tendsto_subseq_of_frequently_bounded (Metric.isBounded_Icc (-B) B) f
  refine ⟨φ, ?_⟩
  have t : Tendsto (fun n => ns (φ n)) atTop atTop := hns.comp hφ.tendsto_atTop
  have D2 : TendstoInDistribution (fun n ω => W (ns (φ n)) ω - b (ns (φ n))) atTop (id : ℝ → ℝ) (fun _ => Pr) (gaussianReal 0 v) :=
    ⟨fun n => D.forall_aemeasurable _, aemeasurable_id, D.tendsto.comp t⟩
  have S := shift (W := fun n => W (ns (φ n))) (b := fun n => b (ns (φ n))) D2 hc
  have mW : ∀ n, AEMeasurable (W n) Pr := fun n => by
    simpa using (D.forall_aemeasurable n).add_const (b n)
  let μ : ℕ → ProbabilityMeasure ℝ := fun n => ⟨Pr.map (W (ns (φ n))), (Measure.isProbabilityMeasure_map_iff (mW _)).mpr inferInstance⟩
  have hμ : ∀ n, Acceptance.Fluct (μ n : Measure ℝ) := fun n => F (ns (φ n))
  have G := FluctLimit.fluct_limit hμ S.tendsto
  have G' : Acceptance.Fluct (gaussianReal c v) := by
    have : (((gaussianReal c v).map id).toProbabilityMeasure : Measure ℝ) = gaussianReal c v := Measure.map_id
    rwa [this] at G
  rw [← FluctLimit.gauss_mean G']
  exact hc

end forced

/-- `h_⊥ = ℓ D^{-1/4}`. -/
noncomputable def hp (ℓ : ℝ) (n : ℕ) : ℝ := ℓ * ((n : ℝ) + 1) ^ (-(1 / 4) : ℝ)

/-- The number of steps, `K = ⌊ϑ/h_⊥ + 1/2⌋`. -/
noncomputable def Kn (ℓ ϑ : ℝ) (n : ℕ) : ℕ := ⌊ϑ / hp ℓ n + 1 / 2⌋₊

/-- The energy error of the trajectory. The step `h = ℓ D^{1/4}` is `h_⊥ = ℓ D^{-1/4}` in the scaled variables. -/
noncomputable def W (L s : ℝ → ℝ) (ℓ ϑ : ℝ) (n : ℕ) : Phase (Sp n) → ℝ :=
  energy (LD L (lz1 L)) (fld s) (moves (DKD (ℓ * ((n : ℝ) + 1) ^ (1 / 4 : ℝ))) fun _ : Fin (Kn ℓ ϑ n) => ())

theorem hp_pos {ℓ : ℝ} (hℓ : 0 < ℓ) (n : ℕ) : 0 < hp ℓ n := by unfold hp; positivity

theorem hp_four (ℓ : ℝ) (n : ℕ) : ((n : ℝ) + 1) * hp ℓ n ^ 4 = ℓ ^ 4 := by
  have D0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [hp, mul_pow, ← rpow_natCast (((n : ℝ) + 1) ^ _), ← rpow_mul D0.le]
  norm_num
  rw [rpow_neg_one]; field_simp

theorem hp_step (ℓ : ℝ) (n : ℕ) : √((n : ℝ) + 1) * hp ℓ n = ℓ * ((n : ℝ) + 1) ^ (1 / 4 : ℝ) := by
  have D0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [hp, sqrt_eq_rpow, mul_left_comm, ← rpow_add D0]; norm_num

theorem hp_lim (ℓ : ℝ) : Tendsto (hp ℓ) atTop (𝓝 0) := by
  have a : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp a).const_mul ℓ
  rw [mul_zero] at this; exact this

theorem Kn_Ks {ϑ x : ℝ} (hx : 0 ≤ ϑ / x) : Ks ϑ x ⌊ϑ / x + 1 / 2⌋₊ := by
  have a := Nat.floor_le hx
  have b := Nat.lt_floor_add_one (ϑ / x)
  have c := Nat.floor_le (by linarith : 0 ≤ ϑ / x + 1 / 2)
  have d := Nat.lt_floor_add_one (ϑ / x + 1 / 2)
  obtain ⟨j, hj⟩ : ∃ j, j = ⌊ϑ / x⌋₊ := ⟨_, rfl⟩
  obtain ⟨i, hi⟩ : ∃ i, i = ⌊ϑ / x + 1 / 2⌋₊ := ⟨_, rfl⟩
  rw [← hj] at a b; rw [← hi] at c d
  unfold Ks
  rw [← hj, ← hi]
  have h1 : (j : ℝ) < i + 1 := by linarith
  have h2 : (i : ℝ) < j + 2 := by linarith
  have h1 : j < i + 1 := by exact_mod_cast h1
  have h2 : i < j + 2 := by exact_mod_cast h2
  omega

/-- The step size as an element of `[0, 1]`. -/
noncomputable def et (ℓ : ℝ) (hℓ : 0 < ℓ) (n : ℕ) : Eta := ⟨min 1 (hp ℓ n), le_min zero_le_one (hp_pos hℓ n).le, min_le_left _ _⟩

theorem fld_meas (P : Pot L s s1 s2 s3 M) (n : ℕ) : Measurable fun p : Sp n × Unit => fld s p.2 p.1 := by
  have := P.cs
  unfold fld sv; fun_prop

theorem LD_meas (P : Pot L s s1 s2 s3 M) (n : ℕ) (b : ℝ) : Measurable (LD L b : Sp n → ℝ) := by
  have := P.cL
  unfold LD; fun_prop

theorem W_meas (P : Pot L s s1 s2 s3 M) (ℓ ϑ : ℝ) (n : ℕ) : Measurable (W L s ℓ ϑ n) := by
  obtain ⟨a, b⟩ := measurable_run' (fld_meas P n) (moves (DKD (ℓ * ((n : ℝ) + 1) ^ (1 / 4 : ℝ))) fun _ : Fin (Kn ℓ ϑ n) => ())
  have := LD_meas P n (lz1 L)
  unfold W energy; fun_prop

theorem pal (h : ℝ) (K : ℕ) : (moves (DKD h) fun _ : Fin K => ()).reverse = moves (DKD h) fun _ : Fin K => () := by
  have := moves_rev (T := DKD h) (by simp [DKD]) (fun _ : Fin K => ())
  exact this.symm

section

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {Pr : Measure Ω} [IsProbabilityMeasure Pr] {Y : ℕ → Ω → LeapMap.Z}
variable (hY : ∀ i, HasLaw (Y i) (mu L) Pr) (hi : iIndepFun Y Pr)
include hY hi

theorem mark {f : Ω → ℝ} {a c : ℝ} (ha : 0 < a) (f0 : ∀ ω, 0 ≤ f ω) (If : Integrable f Pr) (h : ∫ ω, f ω ∂Pr ≤ c) :
    Pr.real {ω | a ≤ f ω} ≤ c / a := by
  rw [le_div_iff₀ ha, mul_comm]
  exact (mul_meas_ge_le_integral_of_nonneg (.of_forall f0) If a).trans h

set_option maxHeartbeats 1600000 in
/-- The energy error against the average over independent coordinates. -/
theorem W_approx (P : Pot L s s1 s2 s3 M) {ℓ ϑ : ℝ} (hℓ : 0 < ℓ) (hϑ : 0 < ϑ) :
    TendstoInMeasure Pr (fun n ω => W L s ℓ ϑ n (ph (X Y n ω)) -
      (ℓ ^ 4 / (et ℓ hℓ n).1 ^ 2 * (avg fun i => V L s s1 s2 (et ℓ hℓ n).1 (Kn ℓ ϑ n) (X Y n ω i)) -
        ℓ ^ 4 * det L s s1 s2 (et ℓ hℓ n).1 (Kn ℓ ϑ n))) atTop 0 := by
  have cs := P.cs
  have cw : Continuous (LeapMap.w s) := by unfold LeapMap.w; fun_prop
  have Λ0 : 0 < ℓ ^ 4 := by positivity
  obtain ⟨p0, H⟩ := W_point P Λ0 (by linarith : 0 ≤ ϑ + 1) (lz1 L)
  obtain ⟨C, r, h1, C0, r0, h10, H⟩ := H (mom L s p0 + 1)
  obtain ⟨CΦ, CΦ0, hΦ⟩ := Phi_mean hY hi P (ϑ + 1)
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  obtain ⟨a, ha⟩ : ∃ a, a = ε / (4 * (C + 1)) := ⟨_, rfl⟩
  have a0 : 0 < a := by rw [ha]; positivity
  have aC : C * a ≤ ε / 4 := by
    rw [ha, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  obtain ⟨I1, hI1⟩ : ∃ I, I = ∫ z, (s z.1 ^ 2) ^ 2 ∂mu L := ⟨_, rfl⟩
  obtain ⟨I2, hI2⟩ : ∃ I, I = ∫ z, (LeapMap.w s z ^ p0) ^ 2 ∂mu L := ⟨_, rfl⟩
  have hl := hp_lim ℓ
  have hb : Tendsto (fun n => I1 * (hp ℓ n ^ 4 / ℓ ^ 4) + I2 * (hp ℓ n ^ 4 / ℓ ^ 4) + CΦ * (1 / ℓ ^ 4 + 1) / a * hp ℓ n) atTop (𝓝 0) := by
    have x := (hl.pow 4).div_const (ℓ ^ 4)
    have := ((x.const_mul I1).add (x.const_mul I2)).add (hl.const_mul (CΦ * (1 / ℓ ^ 4 + 1) / a))
    simpa using this
  have ev : ∀ᶠ n in atTop, 1 ≤ n ∧ hp ℓ n ≤ 1 ∧ hp ℓ n ≤ h1 ∧ hp ℓ n * a ≤ r ∧ C * hp ℓ n ≤ ε / 4 := by
    have b1 := hl.eventually (eventually_le_nhds one_pos)
    have b2 := hl.eventually (eventually_le_nhds h10)
    have l3 := hl.mul_const a
    rw [zero_mul] at l3
    have b3 := l3.eventually (eventually_le_nhds r0)
    have l4 := hl.const_mul C
    rw [mul_zero] at l4
    have b4 := l4.eventually (eventually_le_nhds (by positivity : 0 < ε / 4))
    filter_upwards [eventually_ge_atTop 1, b1, b2, b3, b4] with n x1 x2 x3 x4 x5
    exact ⟨x1, x2, x3, x4, x5⟩
  refine squeeze_zero' (.of_forall fun n => measureReal_nonneg) (ev.mono fun n hn => ?_) hb
  obtain ⟨n1, e1, e2, e3, e4⟩ := hn
  have h0 := hp_pos hℓ n
  have ee : (et ℓ hℓ n).1 = hp ℓ n := min_eq_right e1
  have hΛ := hp_four ℓ n
  have hK : (Kn ℓ ϑ n : ℝ) * hp ℓ n ≤ ϑ + 1 := by
    have := Ks_le hϑ.le (η := et ℓ hℓ n) (by rw [ee]; exact h0) (n := Kn ℓ ϑ n) (by rw [ee]; exact Kn_Ks (by positivity))
    rwa [ee] at this
  have D0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have eD : 1 / ((n : ℝ) + 1) = hp ℓ n ^ 4 / ℓ ^ 4 := by rw [← hΛ]; field_simp
  have H := H n (et ℓ hℓ n) (Kn ℓ ϑ n)
  have hΦ := hΦ (et ℓ hℓ n) (Kn ℓ ϑ n) n
  simp only [ee, hp_step] at H hΦ ⊢
  -- the exceptional events
  obtain ⟨J1, V1⟩ := var_avg hY hi P (f := fun z => s z.1 ^ 2) (by fun_prop) (kap_sq P) n
  obtain ⟨J2, V2⟩ := var_avg hY hi P (f := fun z => LeapMap.w s z ^ p0) (by fun_prop) (C := 1) (p := p0)
    (fun z => by rw [one_mul, abs_of_nonneg (pow_nonneg (LeapMap.w0 s z).le _)]) n
  obtain ⟨J3, V3⟩ := hΦ hK
  have Q1 := mark hY hi one_pos (fun ω => sq_nonneg _) J1 V1
  have Q2 := mark hY hi one_pos (fun ω => sq_nonneg _) J2 V2
  have P0 : ∀ ω, 0 ≤ Phi L s s1 s2 (hp ℓ n) (Kn ℓ ϑ n) (X Y n ω) := fun ω => by unfold Phi; positivity
  have Q3 := mark hY hi (by positivity : 0 < hp ℓ n ^ 3 * a) P0 J3 V3
  rw [← hI1, div_one, div_eq_mul_one_div, eD] at Q1
  rw [← hI2, div_one, div_eq_mul_one_div, eD] at Q2
  have q3 : CΦ * (1 / ((n : ℝ) + 1) + hp ℓ n ^ 4) / (hp ℓ n ^ 3 * a) = CΦ * (1 / ℓ ^ 4 + 1) / a * hp ℓ n := by
    rw [eD]; field_simp
  rw [q3] at Q3
  refine le_trans ?_ (add_le_add (add_le_add Q1 Q2) Q3)
  refine le_trans ?_ (add_le_add (measureReal_union_le _ _) le_rfl)
  refine le_trans ?_ (measureReal_union_le _ _)
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [ne_zero P hY n] with ω hG hω
  by_contra hc
  have hc : ¬((1 ≤ ((avg fun j => s (X Y n ω j).1 ^ 2) - ∫ z, s z.1 ^ 2 ∂mu L) ^ 2 ∨
      1 ≤ ((avg fun j => LeapMap.w s (X Y n ω j) ^ p0) - ∫ z, LeapMap.w s z ^ p0 ∂mu L) ^ 2) ∨
      hp ℓ n ^ 3 * a ≤ Phi L s s1 s2 (hp ℓ n) (Kn ℓ ϑ n) (X Y n ω)) := hc
  simp only [not_or, not_le] at hc
  obtain ⟨⟨g1, g2⟩, g3⟩ := hc
  have g1 := (abs_lt.mp ((sq_lt_one_iff_abs_lt_one _).mp g1)).2
  have g2 := (abs_lt.mp ((sq_lt_one_iff_abs_lt_one _).mp g2)).2
  have h3 : hp ℓ n ^ 3 ≤ hp ℓ n := by
    calc _ ≤ hp ℓ n ^ 1 := pow_le_pow_of_le_one h0.le e1 (by norm_num)
      _ = _ := pow_one _
  have g3' : Phi L s s1 s2 (hp ℓ n) (Kn ℓ ϑ n) (X Y n ω) ≤ r := g3.le.trans ((by gcongr : hp ℓ n ^ 3 * a ≤ hp ℓ n * a).trans e3)
  have F := H (X Y n ω) n1 h0 e2 hΛ hK hG (by change _ ≤ (∫ z, s z.1 ^ 2 ∂mu L) + 1; linarith)
    (by change _ ≤ (∫ z, LeapMap.w s z ^ p0 ∂mu L) + 1; linarith) g3'
  have hω : ε ≤ ‖W L s ℓ ϑ n (ph (X Y n ω)) - (ℓ ^ 4 / hp ℓ n ^ 2 * (avg fun i => V L s s1 s2 (hp ℓ n) (Kn ℓ ϑ n) (X Y n ω i)) -
        ℓ ^ 4 * det L s s1 s2 (hp ℓ n) (Kn ℓ ϑ n)) - 0‖ := hω
  rw [sub_zero, norm_eq_abs] at hω
  have F2 : Phi L s s1 s2 (hp ℓ n) (Kn ℓ ϑ n) (X Y n ω) / hp ℓ n ^ 3 ≤ a := by
    rw [div_le_iff₀ (by positivity), mul_comm]; exact g3.le
  have F3 : C * (hp ℓ n + Phi L s s1 s2 (hp ℓ n) (Kn ℓ ϑ n) (X Y n ω) / hp ℓ n ^ 3) ≤ C * (hp ℓ n + a) := by gcongr
  have := hω.trans (F.trans F3)
  linarith

set_option maxHeartbeats 1600000 in
/-- The central limit theorem for a coordinate function, over the first `n + 1` coordinates. -/
theorem clt (P : Pot L s s1 s2 s3 M) {f : LeapMap.Z → ℝ} (mf : Measurable f) {C : ℝ} {p : ℕ}
    (h : ∀ z, |f z| ≤ C * LeapMap.w s z ^ p) {a : ℝ} {v : NNReal} (hv : (v : ℝ) = a ^ 2 * Var[f; mu L]) :
    TendstoInDistribution (fun (n : ℕ) ω => a * √((n : ℝ) + 1) * ((avg fun i => f (X Y n ω i)) - ∫ z, f z ∂mu L)) atTop
      (id : ℝ → ℝ) (fun _ => Pr) (gaussianReal 0 v) := by
  have H := l2 hY P mf h
  have V : Var[fun ω => f (Y 0 ω); Pr] = Var[f; mu L] := by
    rw [← (hY 0).map_eq, variance_map mf.aemeasurable (hY 0).aemeasurable]; rfl
  have hZ : HasLaw (id : ℝ → ℝ) (gaussianReal 0 Var[fun ω => f (Y 0 ω); Pr].toNNReal)
      (gaussianReal 0 Var[fun ω => f (Y 0 ω); Pr].toNNReal) := HasLaw.id
  have T := tendstoInDistribution_inv_sqrt_mul_sum_sub (X := fun (i : ℕ) ω => f (Y i ω)) hZ (H 0).1
    (hi.comp (fun _ => f) fun _ => mf) fun i =>
      IdentDistrib.comp (f := Y i) (g := Y 0) (u := f) ⟨(hY i).aemeasurable, (hY 0).aemeasurable,
        by rw [(hY i).map_eq, (hY 0).map_eq]⟩ mf
  rw [(H 0).2.1] at T
  have T2 : TendstoInDistribution (fun (n : ℕ) ω => (√((n + 1 : ℕ) : ℝ))⁻¹ * (∑ k ∈ Finset.range (n + 1), f (Y k ω) -
      ((n + 1 : ℕ) : ℝ) * ∫ z, f z ∂mu L)) atTop (id : ℝ → ℝ) (fun _ => Pr)
      (gaussianReal 0 Var[fun ω => f (Y 0 ω); Pr].toNNReal) :=
    ⟨fun n => T.forall_aemeasurable (n + 1), aemeasurable_id, T.tendsto.comp (tendsto_add_atTop_nat 1)⟩
  have T3 := T2.continuous_comp (g := fun x => a * x) (by fun_prop)
  have e : (fun n : ℕ => (fun x => a * x) ∘ fun ω => (√((n + 1 : ℕ) : ℝ))⁻¹ * (∑ k ∈ Finset.range (n + 1), f (Y k ω) -
      ((n + 1 : ℕ) : ℝ) * ∫ z, f z ∂mu L)) =
      fun (n : ℕ) ω => a * √((n : ℝ) + 1) * ((avg fun i => f (X Y n ω i)) - ∫ z, f z ∂mu L) := by
    funext n ω
    have D0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have q := mul_self_sqrt D0.le
    have q0 := sqrt_pos.mpr D0
    simp only [Function.comp]
    rw [SamplerRun.avg_eq, ← Fin.sum_univ_eq_sum_range (fun k => f (Y k ω)) (n + 1)]
    simp only [X]
    push_cast
    field_simp
    rw [sq_sqrt D0.le]
  rw [e] at T3
  refine ⟨T3.forall_aemeasurable, aemeasurable_id, ?_⟩
  have l : (gaussianReal 0 Var[fun ω => f (Y 0 ω); Pr].toNNReal).map ((fun x => a * x) ∘ (id : ℝ → ℝ)) =
      (gaussianReal 0 v).map id := by
    rw [Function.comp_id, gaussianReal_map_const_mul, Measure.map_id, mul_zero]
    congr 1
    refine NNReal.eq ?_
    rw [hv, V]
    push_cast
    rw [Real.coe_toNNReal _ (variance_nonneg _ _)]
  have G := T3.tendsto
  rw [show ((gaussianReal 0 Var[fun ω => f (Y 0 ω); Pr].toNNReal).map ((fun x => a * x) ∘ (id : ℝ → ℝ))).toProbabilityMeasure =
    ((gaussianReal 0 v).map id).toProbabilityMeasure from Subtype.ext l] at G
  exact G

set_option maxHeartbeats 1600000 in
/-- **The limit law, for coordinates on one probability space.** `f` is the limit function of `CoordLimit.V_lim`. -/
theorem W_law (P : Pot L s s1 s2 s3 M) {ϑ : ℝ} (hϑ : 0 < ϑ) {f : LeapMap.Z → ℝ} {p : ℕ} {C : ℝ} (C0 : 0 ≤ C) (mf : Measurable f)
    (hf : ∀ z, |f z| ≤ C * LeapMap.w s z ^ p)
    (hV : ∀ (η : Eta) (n : ℕ), 0 < η.1 → Ks ϑ η.1 n → ∀ z, |V L s s1 s2 η.1 n z - f z| ≤ C * η.1 * LeapMap.w s z ^ p)
    {ℓ : ℝ} (hℓ : 0 < ℓ) {v : NNReal} (hv : (v : ℝ) = ℓ ^ 4 * Var[f; mu L]) :
    TendstoInDistribution (fun n ω => W L s ℓ ϑ n (ph (X Y n ω))) atTop (id : ℝ → ℝ) (fun _ => Pr) (gaussianReal (v / 2) v) := by
  have T := clt hY hi P mf hf (a := ℓ ^ 2) (v := v) (by rw [hv]; ring)
  have A := W_approx hY hi P hℓ hϑ
  have hl := hp_lim ℓ
  have hp0 := hp_pos hℓ
  obtain ⟨pU, CU, CU0, hU⟩ := U_bounds P (ϑ + 1)
  obtain ⟨KU, KU0, hUm⟩ := U_mean P (ϑ + 1)
  obtain ⟨Cm, Cm0, hm⟩ := fam_means P (ϑ + 1)
  have et0 : ∀ n, 0 < (et ℓ hℓ n).1 := fun n => lt_min one_pos (hp0 n)
  have ete : ∀ᶠ n in atTop, (et ℓ hℓ n).1 = hp ℓ n := (hl.eventually (eventually_le_nhds one_pos)).mono fun n h => min_eq_right h
  have ks : ∀ᶠ n in atTop, Ks ϑ (et ℓ hℓ n).1 (Kn ℓ ϑ n) := ete.mono fun n h => by
    rw [h]; exact Kn_Ks (div_nonneg hϑ.le (hp0 n).le)
  have kl : ∀ᶠ n in atTop, (Kn ℓ ϑ n : ℝ) * (et ℓ hℓ n).1 ≤ ϑ + 1 := ks.mono fun n h => Ks_le hϑ.le (et0 n) h
  -- the shift
  let b : ℕ → ℝ := fun n => ℓ ^ 4 / (et ℓ hℓ n).1 ^ 2 * (∫ z, V L s s1 s2 (et ℓ hℓ n).1 (Kn ℓ ϑ n) z ∂mu L) -
    ℓ ^ 4 * det L s s1 s2 (et ℓ hℓ n).1 (Kn ℓ ϑ n)
  have vb : ∀ᶠ n in atTop, ∃ q K, ∀ z, |V L s s1 s2 (et ℓ hℓ n).1 (Kn ℓ ϑ n) z| ≤ K * LeapMap.w s z ^ q := ks.mono fun n h =>
    ⟨p, C * (et ℓ hℓ n).1 + C, fun z => by
      have a1 := hV _ _ (et0 n) h z
      have a2 := hf z
      have := abs_add_le (V L s s1 s2 (et ℓ hℓ n).1 (Kn ℓ ϑ n) z - f z) (f z)
      rw [sub_add_cancel] at this
      rw [add_mul]; linarith⟩
  have mV : ∀ᶠ n in atTop, Measurable (V L s s1 s2 (et ℓ hℓ n).1 (Kn ℓ ϑ n)) := kl.mono fun n h => by
    have := gb_meas (hU (et ℓ hℓ n) _ h).1
    unfold V; fun_prop
  have hb : ∀ᶠ n in atTop, |b n| ≤ ℓ ^ 4 * KU + ℓ ^ 4 * (|kap L s / 12| * ((ϑ + 1) * Cm)) := by
    filter_upwards [kl] with n h
    have η0 := et0 n
    obtain ⟨η, hη⟩ : ∃ η, η = et ℓ hℓ n := ⟨_, rfl⟩
    simp only [b]
    rw [← hη] at h η0 ⊢
    have eV : ∫ z, V L s s1 s2 η.1 (Kn ℓ ϑ n) z ∂mu L = ∫ z, U L s s1 s2 η.1 (Kn ℓ ϑ n) z ∂mu L := by
      have hp' := prob P
      have i1 : Integrable (U L s s1 s2 η.1 (Kn ℓ ϑ n)) (mu L) := int_of P (gb_meas (hU η _ h).1) (hU η _ h).1.b0
      have i2 : Integrable (fun z : LeapMap.Z => m L s s1 s2 η.1 (Kn ℓ ϑ n) / 2 * (z.2 ^ 2 - 1)) (mu L) :=
        (int_of P (by fun_prop) (C := 1) (p := 2) fun z => by rw [one_mul]; exact v_le z).const_mul _
      unfold V
      rw [integral_sub i1 i2, integral_const_mul, v_mean P, mul_zero, sub_zero]
    rw [eV]
    have u := hUm η _ h η0
    have d : |det L s s1 s2 η.1 (Kn ℓ ϑ n)| ≤ |kap L s / 12| * ((ϑ + 1) * Cm) := by
      rw [det, abs_mul]
      gcongr
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ _k ∈ Finset.range (Kn ℓ ϑ n), η.1 * Cm := by
            refine Finset.sum_le_sum fun k hk => ?_
            rw [abs_mul, abs_of_pos η0]
            gcongr
            refine (hm η _ η0 (le_trans ?_ h)).2.2.2.2.2.2
            gcongr; omega
        _ = (Kn ℓ ϑ n * η.1) * Cm := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
        _ ≤ _ := by gcongr
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos (by positivity)]
      calc _ ≤ ℓ ^ 4 / η.1 ^ 2 * (KU * η.1 ^ 2) := by gcongr
        _ = _ := by field_simp
    · rw [abs_mul, abs_of_pos (by positivity)]; gcongr
  -- the replacement of `V` by its limit
  have R : TendstoInMeasure Pr (fun (n : ℕ) ω => W L s ℓ ϑ n (ph (X Y n ω)) - b n -
      ℓ ^ 2 * √((n : ℝ) + 1) * ((avg fun i => f (X Y n ω i)) - ∫ z, f z ∂mu L)) atTop 0 := by
    have R2 : TendstoInMeasure Pr (fun (n : ℕ) ω => ℓ ^ 2 * √((n : ℝ) + 1) *
        ((avg fun i => V L s s1 s2 (et ℓ hℓ n).1 (Kn ℓ ϑ n) (X Y n ω i) - f (X Y n ω i)) -
          ∫ z, V L s s1 s2 (et ℓ hℓ n).1 (Kn ℓ ϑ n) z - f z ∂mu L)) atTop 0 := by
      rw [tendstoInMeasure_iff_measureReal_norm]
      intro ε hε
      have lim : Tendsto (fun n => ℓ ^ 4 * ((C * hp ℓ n) ^ 2 * mom L s (p * 2)) / ε ^ 2) atTop (𝓝 0) := by
        have := ((((hl.const_mul C).pow 2).mul_const (mom L s (p * 2))).const_mul (ℓ ^ 4)).div_const (ε ^ 2)
        simpa using this
      refine squeeze_zero' (.of_forall fun n => measureReal_nonneg) ?_ lim
      filter_upwards [ete, ks, mV] with n e k mv
      have bd : ∀ z, |V L s s1 s2 (et ℓ hℓ n).1 (Kn ℓ ϑ n) z - f z| ≤ C * hp ℓ n * LeapMap.w s z ^ p := fun z => by
        have := hV _ _ (et0 n) k z
        rwa [e] at this ⊢
      obtain ⟨i1, v1⟩ := var_avg hY hi P (mv.sub mf) bd n
      have D0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have v2 : ∫ z, (V L s s1 s2 (et ℓ hℓ n).1 (Kn ℓ ϑ n) z - f z) ^ 2 ∂mu L ≤ (C * hp ℓ n) ^ 2 * mom L s (p * 2) :=
        (le_abs_self _).trans (mean_le P fun z => by
          rw [abs_pow, pow_mul, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (bd z) 2)
      have := mark hY hi (by positivity : 0 < ε ^ 2) (fun ω => sq_nonneg (ℓ ^ 2 * √((n : ℝ) + 1) *
        ((avg fun i => V L s s1 s2 (et ℓ hℓ n).1 (Kn ℓ ϑ n) (X Y n ω i) - f (X Y n ω i)) -
          ∫ z, V L s s1 s2 (et ℓ hℓ n).1 (Kn ℓ ϑ n) z - f z ∂mu L)))
        (c := ℓ ^ 4 * ((C * hp ℓ n) ^ 2 * mom L s (p * 2))) (by
          simp only [mul_pow]; exact i1.const_mul _) (by
          simp only [mul_pow]
          rw [integral_const_mul, sq_sqrt D0.le]
          calc _ ≤ (ℓ ^ 2) ^ 2 * ((n : ℝ) + 1) * ((C * hp ℓ n) ^ 2 * mom L s (p * 2) / ((n : ℝ) + 1)) := by
                exact mul_le_mul_of_nonneg_left (v1.trans (div_le_div_of_nonneg_right v2 D0.le)) (by positivity)
            _ = _ := by field_simp)
      refine le_trans (measureReal_mono fun ω hω => ?_) this
      simp only [Set.mem_setOf_eq, Pi.zero_apply, sub_zero, norm_eq_abs] at hω ⊢
      rw [← sq_abs (ℓ ^ 2 * √((n : ℝ) + 1) * _)]
      gcongr
    have S := add_zero_meas A R2
    refine S.congr' ?_ (.of_forall fun _ => rfl)
    filter_upwards [ete, vb, mV] with n e ⟨q, K, hq⟩ mv
    refine .of_forall fun ω => ?_
    have iV := int_of P mv hq
    have iF := int_of P mf hf
    have D0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have c : ℓ ^ 4 / (et ℓ hℓ n).1 ^ 2 = ℓ ^ 2 * √((n : ℝ) + 1) := by
      have x : √((n : ℝ) + 1) * hp ℓ n ^ 2 = ℓ ^ 2 := by
        have y := hp_four ℓ n
        have : (√((n : ℝ) + 1) * hp ℓ n ^ 2) ^ 2 = (ℓ ^ 2) ^ 2 := by rw [mul_pow, sq_sqrt D0.le]; linarith
        have h0 := (hp0 n).le
        exact (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).mp this
      rw [e, div_eq_iff (pow_pos (hp0 n) 2).ne']
      linear_combination -ℓ ^ 2 * x
    simp only [Pi.add_apply, b]
    rw [integral_sub iV iF, avg_sub, c]
    ring
  have mW : ∀ n, AEMeasurable (fun ω => W L s ℓ ϑ n (ph (X Y n ω)) - b n) Pr := fun n =>
    ((W_meas P ℓ ϑ n).comp_aemeasurable (ph_law P hY hi n).aemeasurable).sub_const _
  refine forced (tendstoInDistribution_of_tendstoInMeasure_sub _ _ T R mW) hb fun n => ?_
  have h := ph_law P hY hi n
  have e : Pr.map (fun ω => W L s ℓ ϑ n (ph (X Y n ω))) = (rho (LD L (lz1 L) : Sp n → ℝ)).map (W L s ℓ ϑ n) := by
    rw [← h.map_eq, AEMeasurable.map_map_of_aemeasurable (W_meas P ℓ ϑ n).aemeasurable h.aemeasurable]; rfl
  rw [e]
  exact FluctLimit.fluct_energy (fld_meas P n) (LD_meas P n _) (pal _ _)

end

end RTS.ProductLimit
