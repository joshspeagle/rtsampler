import RTS.Dynamics.ProductTargets.CoordinateLimitFunction

/-!
# Averages over independent coordinates (paper: `thm:product`)

The mean of the squared fluctuations `Phi` of `Expansion` is `O(η⁴)` when `D η⁴` is fixed.
-/

open Real MeasureTheory ProbabilityTheory Finset

namespace RTS.Fluctuation

open ScoreMoments LeapMap LeapFun StepFun PairLaw PairMeans Corrector KickStep Coarse PairFam Expansion

variable {L s s1 s2 s3 : ℝ → ℝ} {M : ℝ}

theorem v_mean (P : Pot L s s1 s2 s3 M) : ∫ z : Z, (z.2 ^ 2 - 1) ∂mu L = 0 := by
  have hp := prob P
  have I : Integrable (fun z : Z => z.2 ^ 2) (mu L) := int_of P (by fun_prop) (C := 1) (p := 2) fun z => by
    rw [one_mul, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (StepLimit.v_w z) 2
  have a := mean_prod P (fun _ => 1) fun v => v ^ 2
  have := isProbabilityMeasure_tilted P.int
  rw [gauss_two.1, integral_const, probReal_univ, one_smul, mul_one] at a
  simp only [one_mul] at a
  rw [integral_sub I (integrable_const _), a, integral_const, probReal_univ, one_smul, sub_self]

section

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {Pr : Measure Ω} [IsProbabilityMeasure Pr] {Y : ℕ → Ω → Z}

/-- The first `n + 1` coordinates. -/
def X (Y : ℕ → Ω → Z) (n : ℕ) (ω : Ω) (i : Fin (n + 1)) : Z := Y i ω

theorem card_eq (n : ℕ) : (Fintype.card (Fin (n + 1)) : ℝ) = (n : ℝ) + 1 := by rw [Fintype.card_fin]; push_cast; rfl

variable (hY : ∀ i, HasLaw (Y i) (mu L) Pr) (hi : iIndepFun Y Pr)
include hY

theorem l2 (P : Pot L s s1 s2 s3 M) {f : Z → ℝ} (mf : Measurable f) {C : ℝ} {p : ℕ} (h : ∀ z, |f z| ≤ C * w s z ^ p) (i : ℕ) :
    MemLp (fun ω => f (Y i ω)) 2 Pr ∧ ∫ ω, f (Y i ω) ∂Pr = ∫ z, f z ∂mu L ∧ ∫ ω, f (Y i ω) ^ 2 ∂Pr = ∫ z, f z ^ 2 ∂mu L := by
  have a : AEMeasurable (fun ω => f (Y i ω)) Pr := mf.comp_aemeasurable (hY i).aemeasurable
  have q : Integrable (fun z => f z ^ 2) (mu L) := int_of P (by fun_prop) (C := C ^ 2) (p := p * 2) fun z => by
    rw [abs_pow, pow_mul, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (h z) 2
  refine ⟨?_, (hY i).integral_comp (f := f) mf.aestronglyMeasurable, (hY i).integral_comp (f := fun z => f z ^ 2) (by fun_prop)⟩
  rw [memLp_two_iff_integrable_sq a.aestronglyMeasurable]
  rw [← (hY i).map_eq] at q
  exact q.comp_aemeasurable (hY i).aemeasurable

theorem ae_avg {f : Z → ℝ} (mf : Measurable f) (n : ℕ) : AEMeasurable (fun ω => avg fun j => f (X Y n ω j)) Pr := by
  unfold avg X
  exact (Finset.aemeasurable_fun_sum _ fun i _ => mf.comp_aemeasurable (hY _).aemeasurable).div_const _

theorem mean_avg (P : Pot L s s1 s2 s3 M) {f : Z → ℝ} (mf : Measurable f) {C : ℝ} {p : ℕ} (h : ∀ z, |f z| ≤ C * w s z ^ p) (n : ℕ) :
    Integrable (fun ω => avg fun j => f (X Y n ω j)) Pr ∧ ∫ ω, avg (fun j => f (X Y n ω j)) ∂Pr = ∫ z, f z ∂mu L := by
  have I : ∀ i ∈ (univ : Finset (Fin (n + 1))), Integrable (fun ω => f (Y i ω)) Pr := fun i _ =>
    (l2 hY P mf h i).1.integrable (by norm_num)
  refine ⟨(integrable_finsetSum _ I).div_const _, ?_⟩
  unfold avg X
  have e : ∑ i : Fin (n + 1), ∫ ω, f (Y i ω) ∂Pr = ∑ _i : Fin (n + 1), ∫ z, f z ∂mu L :=
    sum_congr rfl fun i _ => (l2 hY P mf h i).2.1
  rw [integral_div, integral_finsetSum _ I, e, sum_const, card_univ, nsmul_eq_mul]
  have : (Fintype.card (Fin (n + 1)) : ℝ) ≠ 0 := by rw [card_eq]; positivity
  field_simp

include hi

/-- The mean square of a centred average. -/
theorem var_avg (P : Pot L s s1 s2 s3 M) {f : Z → ℝ} (mf : Measurable f) {C : ℝ} {p : ℕ} (h : ∀ z, |f z| ≤ C * w s z ^ p) (n : ℕ) :
    Integrable (fun ω => (avg (fun j => f (X Y n ω j)) - ∫ z, f z ∂mu L) ^ 2) Pr ∧
    ∫ ω, (avg (fun j => f (X Y n ω j)) - ∫ z, f z ∂mu L) ^ 2 ∂Pr ≤ (∫ z, f z ^ 2 ∂mu L) / ((n : ℝ) + 1) := by
  have H := l2 hY P mf h
  have I : ∀ i ∈ (univ : Finset (Fin (n + 1))), MemLp (fun ω => f (Y i ω)) 2 Pr := fun i _ => (H i).1
  have LS : MemLp (fun ω => avg fun j => f (X Y n ω j)) 2 Pr := by
    have := (memLp_finsetSum univ I).const_mul ((Fintype.card (Fin (n + 1)) : ℝ)⁻¹)
    have e : (fun ω => avg fun j => f (X Y n ω j)) =
        fun ω => (Fintype.card (Fin (n + 1)) : ℝ)⁻¹ * ∑ i : Fin (n + 1), f (Y i ω) := by
      funext ω; simp only [avg, X]; rw [div_eq_inv_mul]
    rw [e]; exact this
  obtain ⟨-, em⟩ := mean_avg hY P mf h n
  have D0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine ⟨(LS.sub (memLp_const _)).integrable_sq, ?_⟩
  have v1 := variance_eq_integral LS.aemeasurable
  rw [em] at v1
  rw [← v1]
  have hv := IndepFun.variance_sum (X := fun (i : Fin (n + 1)) ω => f (Y i ω)) (s := univ) I fun i _ j _ hij =>
    (hi.indepFun (fun h => hij (Fin.ext h))).comp mf mf
  have e : (∑ i : Fin (n + 1), fun ω => f (Y i ω)) = fun ω => ∑ i : Fin (n + 1), f (Y i ω) := by ext ω; simp
  rw [e] at hv
  have e2 : (fun ω => avg fun j => f (X Y n ω j)) = fun ω => ((n : ℝ) + 1)⁻¹ * ∑ i : Fin (n + 1), f (Y i ω) := by
    funext ω; simp only [avg, X]; rw [card_eq, div_eq_inv_mul]
  rw [e2, variance_const_mul, hv]
  have b : ∑ i : Fin (n + 1), Var[fun ω => f (Y i ω); Pr] ≤ ((n : ℝ) + 1) * ∫ z, f z ^ 2 ∂mu L := by
    calc _ ≤ ∑ _i : Fin (n + 1), ∫ z, f z ^ 2 ∂mu L := sum_le_sum fun i _ => by
          rw [← (H i).2.2]; exact variance_le_expectation_sq (H i).1.aestronglyMeasurable
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, card_eq]
  calc _ ≤ ((n : ℝ) + 1)⁻¹ ^ 2 * (((n : ℝ) + 1) * ∫ z, f z ^ 2 ∂mu L) := by gcongr
    _ = _ := by field_simp

/-- A fluctuation along the leapfrog paths. -/
theorem fl_sq (P : Pot L s s1 s2 s3 M) (Θ : ℝ) : ∃ C, 0 ≤ C ∧ ∀ (i : Fin 6) (η : Eta) (n k N : ℕ), n * η.1 ≤ Θ → k * η.1 ≤ Θ →
    Integrable (fun ω => fl L s s1 s2 i η.1 n k (X Y N ω) ^ 2) Pr ∧
    ∫ ω, fl L s s1 s2 i η.1 n k (X Y N ω) ^ 2 ∂Pr ≤ C * (1 / ((N : ℝ) + 1) + η.1 ^ 4) := by
  obtain ⟨p, C, C0, hf⟩ := fam_gl P Θ
  obtain ⟨K, K0, hK⟩ := drift P Θ p
  obtain ⟨E, E1, hE⟩ := iter_unif P Θ
  have m0 := mom_nonneg L s (p * 2)
  refine ⟨2 * ((C * E ^ p) ^ 2 * mom L s (p * 2)) + 2 * (K * C) ^ 2, by positivity, fun i η n k N hn hk => ?_⟩
  have F := hf i η n hn
  have mg : Measurable fun z => fam L s s1 s2 i η.1 n ((S s η.1)^[k] z) := F.m.comp ((cont_S P η.1).iterate k).measurable
  have bg : ∀ z, |fam L s s1 s2 i η.1 n ((S s η.1)^[k] z)| ≤ C * E ^ p * w s z ^ p := fun z => by
    refine (F.b _).trans ?_
    have := (w0 s ((S s η.1)^[k] z)).le
    rw [mul_assoc, ← mul_pow]; gcongr; exact (hE η.1 k η.2.1 η.2.2 hk).2 z
  obtain ⟨I, V⟩ := var_avg hY hi P mg bg N
  obtain ⟨-, dr⟩ := hK η k hk _ C F.m F.b
  obtain ⟨d, hd⟩ : ∃ d, d = ∫ z, fam L s s1 s2 i η.1 n ((S s η.1)^[k] z) ∂mu L - ∫ z, fam L s s1 s2 i η.1 n z ∂mu L := ⟨_, rfl⟩
  rw [← hd] at dr
  have D0 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have pt : ∀ ω, fl L s s1 s2 i η.1 n k (X Y N ω) ^ 2 ≤
      2 * (avg (fun j => fam L s s1 s2 i η.1 n ((S s η.1)^[k] (X Y N ω j))) -
        ∫ z, fam L s s1 s2 i η.1 n ((S s η.1)^[k] z) ∂mu L) ^ 2 + 2 * d ^ 2 := fun ω => by
    have : fl L s s1 s2 i η.1 n k (X Y N ω) = (avg (fun j => fam L s s1 s2 i η.1 n ((S s η.1)^[k] (X Y N ω j))) -
        ∫ z, fam L s s1 s2 i η.1 n ((S s η.1)^[k] z) ∂mu L) + d := by rw [hd, fl]; ring
    rw [this]
    nlinarith [sq_nonneg (avg (fun j => fam L s s1 s2 i η.1 n ((S s η.1)^[k] (X Y N ω j))) -
        ∫ z, fam L s s1 s2 i η.1 n ((S s η.1)^[k] z) ∂mu L - d)]
  have J : Integrable (fun ω => 2 * (avg (fun j => fam L s s1 s2 i η.1 n ((S s η.1)^[k] (X Y N ω j))) -
        ∫ z, fam L s s1 s2 i η.1 n ((S s η.1)^[k] z) ∂mu L) ^ 2 + 2 * d ^ 2) Pr := (I.const_mul 2).add (integrable_const _)
  have mfl : AEStronglyMeasurable (fun ω => fl L s s1 s2 i η.1 n k (X Y N ω) ^ 2) Pr := by
    have := ae_avg hY mg N
    exact ((this.sub_const _).pow_const 2).aestronglyMeasurable
  have J2 : Integrable (fun ω => fl L s s1 s2 i η.1 n k (X Y N ω) ^ 2) Pr := J.mono' mfl (.of_forall fun ω => by
    rw [norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact pt ω)
  refine ⟨J2, (integral_mono J2 J pt).trans ?_⟩
  rw [integral_add (I.const_mul 2) (integrable_const _), integral_const_mul, integral_const, probReal_univ, one_smul]
  have b2 : ∫ z, fam L s s1 s2 i η.1 n ((S s η.1)^[k] z) ^ 2 ∂mu L ≤ (C * E ^ p) ^ 2 * mom L s (p * 2) :=
    (le_abs_self _).trans (mean_le P fun z => by
      rw [abs_pow, pow_mul, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (bg z) 2)
  have b3 : d ^ 2 ≤ (K * C) ^ 2 * η.1 ^ 4 := by
    rw [← sq_abs]
    calc _ ≤ (K * C * η.1 ^ 2) ^ 2 := by gcongr
      _ = _ := by ring
  have b4 : (∫ z, fam L s s1 s2 i η.1 n ((S s η.1)^[k] z) ^ 2 ∂mu L) / ((N : ℝ) + 1) ≤
      (C * E ^ p) ^ 2 * mom L s (p * 2) * (1 / ((N : ℝ) + 1)) := by
    rw [mul_one_div]; gcongr
  have q1 : 0 ≤ (C * E ^ p) ^ 2 * mom L s (p * 2) * η.1 ^ 4 := by positivity
  have q2 : 0 ≤ (K * C) ^ 2 * (1 / ((N : ℝ) + 1)) := by positivity
  linarith

/-- **The mean of the squared fluctuations.** -/
theorem Phi_mean (P : Pot L s s1 s2 s3 M) (Θ : ℝ) : ∃ C, 0 ≤ C ∧ ∀ (η : Eta) (K N : ℕ), K * η.1 ≤ Θ →
    Integrable (fun ω => Phi L s s1 s2 η.1 K (X Y N ω)) Pr ∧
    ∫ ω, Phi L s s1 s2 η.1 K (X Y N ω) ∂Pr ≤ C * (1 / ((N : ℝ) + 1) + η.1 ^ 4) := by
  obtain ⟨C, C0, hC⟩ := fl_sq hY hi P Θ
  have cs := P.cs
  have m0 := mom_nonneg L s (2 * 2)
  refine ⟨mom L s (2 * 2) + C + |Θ| * (6 * C), by positivity, fun η K N hK => ?_⟩
  have e0 := η.2.1
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 1 / ((N : ℝ) + 1) + η.1 ^ 4 := ⟨_, rfl⟩
  have N0 : 0 ≤ 1 / ((N : ℝ) + 1) := by positivity
  have δ0 : 0 ≤ δ := by rw [hδ]; positivity
  have le1 : 1 / ((N : ℝ) + 1) ≤ δ := by rw [hδ]; linarith [pow_nonneg e0 4]
  -- the velocity
  obtain ⟨I1, V1⟩ := var_avg hY hi P (f := fun z => z.2 ^ 2 - 1) (by fun_prop) (C := 1) (p := 2)
    (fun z => by rw [one_mul]; exact v_le z) N
  have v0 := v_mean P
  have t1 : ∀ ω, tt (X Y N ω) = avg (fun j => (X Y N ω j).2 ^ 2 - 1) - ∫ z : Z, (z.2 ^ 2 - 1) ∂mu L := fun ω => by
    rw [v0, sub_zero, tt, avg_sub, avg_const]
  simp only [← t1] at I1 V1
  have V1' : ∫ ω, tt (X Y N ω) ^ 2 ∂Pr ≤ mom L s (2 * 2) * δ := by
    refine V1.trans ?_
    have : ∫ z : Z, (z.2 ^ 2 - 1) ^ 2 ∂mu L ≤ 1 * mom L s (2 * 2) := (le_abs_self _).trans (mean_le P fun z => by
      rw [abs_pow, pow_mul, one_mul]; exact pow_le_pow_left₀ (abs_nonneg _) (v_le z) 2)
    rw [one_mul] at this
    calc _ ≤ mom L s (2 * 2) / ((N : ℝ) + 1) := by gcongr
      _ = mom L s (2 * 2) * (1 / ((N : ℝ) + 1)) := by ring
      _ ≤ _ := by gcongr
  obtain ⟨I2, V2⟩ := hC 4 η K 0 N hK (by simp only [Nat.cast_zero, zero_mul]; exact le_trans (by positivity) hK)
  rw [← hδ] at V2 ⊢
  have kΘ : ∀ k ≤ K, (k : ℝ) * η.1 ≤ Θ := fun k hk => le_trans (by
    have : (k : ℝ) ≤ K := by exact_mod_cast hk
    gcongr) hK
  have H := fun k (hk : k ∈ range K) (i : Fin 6) =>
    hC i η (K - 1 - k) k N (kΘ _ (by omega)) (kΘ k (mem_range.mp hk).le)
  rw [← hδ] at H
  have I3 : ∀ k ∈ range K, Integrable (fun ω => η.1 * ∑ i, fl L s s1 s2 i η.1 (K - 1 - k) k (X Y N ω) ^ 2) Pr := fun k hk =>
    (integrable_finsetSum _ fun i _ => (H k hk i).1).const_mul _
  have V3 : ∫ ω, ∑ k ∈ range K, η.1 * ∑ i, fl L s s1 s2 i η.1 (K - 1 - k) k (X Y N ω) ^ 2 ∂Pr ≤ |Θ| * (6 * C) * δ := by
    rw [integral_finsetSum _ I3]
    calc _ ≤ ∑ _k ∈ range K, η.1 * (6 * (C * δ)) := by
          refine sum_le_sum fun k hk => ?_
          rw [integral_const_mul, integral_finsetSum _ fun i _ => (H k hk i).1]
          gcongr
          refine (sum_le_sum fun i _ => (H k hk i).2).trans_eq ?_
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; rfl
      _ = (K * η.1) * (6 * C) * δ := by rw [sum_const, card_range, nsmul_eq_mul]; ring
      _ ≤ _ := by gcongr; exact hK.trans (le_abs_self _)
  unfold Phi
  refine ⟨(I1.add I2).add (integrable_finsetSum _ I3), ?_⟩
  have e := integral_add (I1.add I2) (integrable_finsetSum _ I3)
  have e' := integral_add I1 I2
  simp only [Pi.add_apply] at e e'
  rw [e, e']
  linarith

end

end RTS.Fluctuation
