import RTS.Dynamics.ProductTargets.ProductEnergyExpansion

/-!
# The expansion of the energy error over a trajectory (paper: `thm:product`)

`expansion`: per coordinate the energy error is `η² (avg V (X) - η² det)`, where `V = U K - (m K / 2) (v² - 1)` and `det` is
deterministic, up to `η² (η³ + Φ / η)`.
-/

open Real Finset MeasureTheory

namespace RTS.TrajExpand

open ScoreMoments LeapMap LeapFun StepFun PairLaw PairMeans Corrector KickStep Coarse StepExpand PairFam StepSums Expansion

variable {L s s1 s2 s3 : ℝ → ℝ} {M : ℝ}

set_option maxHeartbeats 1600000 in
/-- **The energy error of a trajectory.** -/
theorem expansion (P : Pot L s s1 s2 s3 M) (Θ c B : ℝ) (Θ0 : 0 ≤ Θ) (c0 : 0 ≤ c) (B1 : 1 ≤ B) : ∃ p0 : ℕ, ∀ A : ℝ,
    ∃ C r h1, 0 ≤ C ∧ 0 < r ∧ 0 < h1 ∧ ∀ (ι : Type) [Fintype ι] [Nonempty ι] (Λ : ℝ) (η : Eta) (K : ℕ) (X : ι → Z) (lam : ℝ)
      (z : ℕ → ι → Z) (q ε J : ℕ → ℝ), Run s c B Λ η K X lam z q ε →
      (∀ k < K, |J k - (avg fun i => s (mid η.1 (z k i)) * (η.1 / 2 * ((z k i).2 + (z (k + 1) i).2))) -
        η.1 ^ 3 * (avg fun i => s (mid η.1 (z k i)) ^ 2) * q k / 6| ≤ c * η.1 ^ 3 * |q k| * (η.1 + |q k|)) →
      K * η.1 ≤ Θ → 0 < lam → lam ^ 2 * (1 + tt X) = 1 → (avg fun i => w s (X i) ^ p0) ≤ A →
      Phi L s s1 s2 η.1 K X ≤ r → η.1 ≤ h1 →
      |∑ k ∈ range K, ((avg fun i => L (z (k + 1) i).1 - L (z k i).1) + J k) -
        η.1 ^ 2 * ((avg fun i => V L s s1 s2 η.1 K (X i)) - η.1 ^ 2 * det L s s1 s2 η.1 K)| ≤
        C * η.1 ^ 2 * (η.1 ^ 3 + Phi L s s1 s2 η.1 K X / η.1) := by
  have B0 : 0 ≤ B := by linarith
  obtain ⟨pc, hco⟩ := coarse P Θ c B c0 B0
  obtain ⟨Bh, hBh⟩ : ∃ Bh, Bh = 2 * B + c := ⟨_, rfl⟩
  have Bh1 : 1 ≤ Bh := by rw [hBh]; linarith
  obtain ⟨pb, hcorr⟩ := corr_avg P Bh c Θ Bh1 c0
  obtain ⟨pf, Cf, Cf0, hf⟩ := fam_gl P Θ
  obtain ⟨Cm, Cm0, hm⟩ := fam_means P Θ
  obtain ⟨CR, CR1, hR⟩ := RR_sq P Θ
  obtain ⟨ps, Cs, Cs0, hs⟩ := start P Θ
  obtain ⟨E, E1, hE⟩ := iter_unif P Θ
  refine ⟨pc + pb + 3 + (pf + 1) + ps, fun A => ?_⟩
  obtain ⟨C1, C11, hco⟩ := hco |A|
  have a0 := abs_nonneg A
  obtain ⟨Ce, Ce0, hen⟩ := energy_avg P Bh c (C1 ^ 3 * |A|) Bh1 c0
  obtain ⟨Cb, hb, Cb0, hbp, hcorr⟩ := hcorr (C1 ^ pb * |A|)
  obtain ⟨Ct, hCt⟩ : ∃ Ct, Ct = Cf * E ^ pf * C1 * |A| := ⟨_, rfl⟩
  have Ct0 : 0 ≤ Ct := by rw [hCt]; positivity
  obtain ⟨Cq, hCq⟩ : ∃ Cq, Cq = C1 * (1 + CR) := ⟨_, rfl⟩
  have Cq0 : 0 ≤ Cq := by rw [hCq]; positivity
  obtain ⟨G1, hG1⟩ : ∃ G, G = Ce * (Cq + 1) * (1 + Cq + 3 * (1 + Ct) + 3 * Cm) := ⟨_, rfl⟩
  have G10 : 0 ≤ G1 := by rw [hG1]; positivity
  obtain ⟨G2, hG2⟩ : ∃ G, G = Cb * (Cq + 1) * (1 + 3 * (1 + Ct) + Cm) := ⟨_, rfl⟩
  have G20 : 0 ≤ G2 := by rw [hG2]; positivity
  obtain ⟨G3, hG3⟩ : ∃ G, G = Θ + 36 + 6 * Θ * (CR + 1) := ⟨_, rfl⟩
  have G30 : 0 ≤ G3 := by rw [hG3]; positivity
  have ρ0 : 0 < 1 / (2 * CR * (C1 * E) ^ 2) := by positivity
  refine ⟨(G1 + G2) * G3 + Cs * (1 + |A|), min (1 / (2 * CR * (C1 * E) ^ 2)) (1 / 4),
    min hb (1 / (2 * CR * (C1 * E) ^ 2)), by positivity, lt_min ρ0 (by norm_num), lt_min hbp ρ0,
    fun ι _ _ Λ η K X lam z q ε J h hJ hK l0 hl hA hΦ hη => ?_⟩
  have h0 := h.pos
  have e0 := h0.le
  have e1 := η.2.2
  have hA := hA.trans (le_abs_self A)
  have W1 := fun i => one_le_w s (X i)
  have W0 := fun i => (w0 s (X i)).le
  have hAp : ∀ p ≤ pc + pb + 3 + (pf + 1) + ps, (avg fun i => w s (X i) ^ p) ≤ |A| := fun p hp =>
    (avg_mono fun i => pow_le_pow_right₀ (W1 i) hp).trans hA
  have leΘ : ∀ k ≤ K, (k : ℝ) * η.1 ≤ Θ := fun k hk => le_trans (by
    have : (k : ℝ) ≤ K := by exact_mod_cast hk
    gcongr) hK
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = Phi L s s1 s2 η.1 K X := ⟨_, rfl⟩
  have Fs0 : 0 ≤ ∑ k ∈ range K, η.1 * ∑ i, fl L s s1 s2 i η.1 (K - 1 - k) k X ^ 2 := by positivity
  have t2 : tt X ^ 2 ≤ φ := by rw [hφ, Phi]; linarith [sq_nonneg (fl L s s1 s2 4 η.1 K 0 X)]
  have Fφ : ∑ k ∈ range K, η.1 * ∑ i, fl L s s1 s2 i η.1 (K - 1 - k) k X ^ 2 ≤ φ := by
    rw [hφ, Phi]; linarith [sq_nonneg (fl L s s1 s2 4 η.1 K 0 X), sq_nonneg (tt X)]
  have φ0 : 0 ≤ φ := (sq_nonneg _).trans t2
  rw [← hφ] at hΦ
  have ht : |tt X| ≤ 1 / 2 := by
    have : tt X ^ 2 ≤ (1 / 2) ^ 2 := by linarith [hΦ.trans (min_le_right _ _)]
    exact abs_le_of_sq_le_sq this (by norm_num)
  obtain ⟨l1, l2, l3⟩ := lam_facts l0 hl ht
  obtain ⟨R2, ha⟩ := hR ι η K X lam h0 hK l1
  obtain ⟨hz, hq⟩ := hco ι Λ η K X lam z q ε h hK l3 (hAp _ (by omega))
  obtain ⟨R, hRR⟩ : ∃ R, R = RR s η K X lam := ⟨_, rfl⟩
  have R0 : 0 ≤ R := by rw [hRR]; unfold RR; positivity
  rw [← hRR, ← hφ] at R2
  simp only [← hRR] at hz hq
  have η4 : η.1 ^ 4 ≤ η.1 := by
    calc _ ≤ η.1 ^ 1 := pow_le_pow_of_le_one e0 e1 (by norm_num)
      _ = _ := pow_one _
  -- closeness on the scale of `w`
  have near : C1 * E * R ≤ 1 := by
    have x : R ^ 2 ≤ CR * (1 / (2 * CR * (C1 * E) ^ 2) + 1 / (2 * CR * (C1 * E) ^ 2)) := R2.trans (by
      gcongr
      · exact hΦ.trans (min_le_left _ _)
      · exact η4.trans (hη.trans (min_le_right _ _)))
    have y : CR * (1 / (2 * CR * (C1 * E) ^ 2) + 1 / (2 * CR * (C1 * E) ^ 2)) = 1 / (C1 * E) ^ 2 := by
      field_simp; ring
    rw [y, le_div_iff₀ (by positivity)] at x
    have : (C1 * E * R) ^ 2 ≤ 1 ^ 2 := by linarith [mul_pow (C1 * E) R 2]
    exact (le_abs_self _).trans (abs_le_of_sq_le_sq this zero_le_one)
  have wr : ∀ k ≤ K, ∀ i, w s (X i) ≤ E * w s ((S s η.1)^[k] (X i)) := fun k hk i => by
    have := (hE η.1 k e0 e1 (leΘ k hk)).2 (Rv ((S s η.1)^[k] (X i)))
    rw [iter_Rv, w_Rv, w_Rv] at this
    exact this
  let S' : ℕ → ℝ := fun k => ∑ i, |fl L s s1 s2 i η.1 (K - 1 - k) k X| + R + η.1 ^ 2
  have fS : ∀ k i, |fl L s s1 s2 i η.1 (K - 1 - k) k X| + R + η.1 ^ 2 ≤ S' k := fun k i => by
    have := single_le_sum (f := fun i => |fl L s s1 s2 i η.1 (K - 1 - k) k X|) (fun i _ => abs_nonneg _) (mem_univ i)
    simp only [S']; linarith
  have S0 : ∀ k, 0 ≤ S' k := fun k => by simp only [S']; positivity
  have nΘ : ∀ k < K, ((K - 1 - k : ℕ) : ℝ) * η.1 ≤ Θ := fun k hk => leΘ _ (by omega)
  -- averages at the coupled points
  have tr : ∀ k < K, ∀ i, |(avg fun j => fam L s s1 s2 i η.1 (K - 1 - k) (z k j)) -
      ∫ y, fam L s s1 s2 i η.1 (K - 1 - k) y ∂mu L| ≤ (1 + Ct) * S' k := fun k hk i => by
    have a := avg_close (f := fun j => fam L s s1 s2 i η.1 (K - 1 - k) (z k j))
      (g := fun j => fam L s s1 s2 i η.1 (K - 1 - k) ((S s η.1)^[k] (X j)))
      (a := Cf * E ^ pf * C1 * R) (k := fun j => w s (X j) ^ (pf + 1)) fun j => by
        have w1 := W0 j
        have x := (hz k hk.le j).1
        have x2 : ‖z k j - (S s η.1)^[k] (X j)‖ ≤ w s ((S s η.1)^[k] (X j)) := by
          have wY := (w0 s ((S s η.1)^[k] (X j))).le
          calc _ ≤ C1 * (E * w s ((S s η.1)^[k] (X j))) * R := x.trans (by gcongr; exact wr k hk.le j)
            _ = C1 * E * R * w s ((S s η.1)^[k] (X j)) := by ring
            _ ≤ 1 * w s ((S s η.1)^[k] (X j)) := by gcongr
            _ = _ := one_mul _
        refine ((hf i η _ (nΘ k hk)).l _ _ x2).trans ?_
        have wY := (w0 s ((S s η.1)^[k] (X j))).le
        calc _ ≤ Cf * (E * w s (X j)) ^ pf * (C1 * w s (X j) * R) := by
              gcongr; exact (hE η.1 k e0 e1 (leΘ k hk.le)).2 _
          _ = _ := by rw [mul_pow]; ring
    have b : Cf * E ^ pf * C1 * R * (avg fun j => w s (X j) ^ (pf + 1)) ≤ Ct * R := by
      calc _ ≤ Cf * E ^ pf * C1 * R * |A| := by gcongr; exact hAp _ (by omega)
        _ = _ := by rw [hCt]; ring
    have e : (avg fun j => fam L s s1 s2 i η.1 (K - 1 - k) (z k j)) - ∫ y, fam L s s1 s2 i η.1 (K - 1 - k) y ∂mu L =
        ((avg fun j => fam L s s1 s2 i η.1 (K - 1 - k) (z k j)) -
          avg fun j => fam L s s1 s2 i η.1 (K - 1 - k) ((S s η.1)^[k] (X j))) + fl L s s1 s2 i η.1 (K - 1 - k) k X := by
      unfold fl; ring
    rw [e]
    have f := fS k i
    have f0 := abs_nonneg (fl L s s1 s2 i η.1 (K - 1 - k) k X)
    have RS : R ≤ S' k := by linarith [sq_nonneg η.1]
    have : Ct * R ≤ Ct * S' k := by gcongr
    have := abs_add_le ((avg fun j => fam L s s1 s2 i η.1 (K - 1 - k) (z k j)) -
          avg fun j => fam L s s1 s2 i η.1 (K - 1 - k) ((S s η.1)^[k] (X j))) (fl L s s1 s2 i η.1 (K - 1 - k) k X)
    linarith [sq_nonneg η.1]
  have qS : ∀ k < K, |q k| ≤ Cq * S' k := fun k hk => by
    have f := fS k 0
    have f0 := abs_nonneg (fl L s s1 s2 0 η.1 (K - 1 - k) k X)
    calc _ ≤ C1 * (|fl L s s1 s2 0 η.1 (K - 1 - k) k X| + CR * η.1 ^ 2 + R) := (hq k hk).trans (by gcongr; exact ha k hk)
      _ ≤ C1 * ((1 + CR) * S' k) := by
          gcongr
          have : 0 ≤ CR * (|fl L s s1 s2 0 η.1 (K - 1 - k) k X| + R) := by positivity
          have := mul_le_mul_of_nonneg_left f (by linarith : 0 ≤ CR)
          nlinarith [sq_nonneg η.1]
      _ = _ := by rw [hCq]; ring
  have QS : ∀ k < K, |q k| + η.1 ^ 2 ≤ (Cq + 1) * S' k := fun k hk => by
    have := qS k hk
    have := fS k 0
    have := abs_nonneg (fl L s s1 s2 0 η.1 (K - 1 - k) k X)
    linarith
  have hq' : ∀ k < K, |q k| ≤ Bh := fun k hk => (h.q1 k hk).trans (by rw [hBh]; linarith)
  have hε' : ∀ k < K, |ε k| ≤ Bh := fun k hk => (h.e1 k hk).trans (by
    have : η.1 ^ 2 ≤ 1 := pow_le_one₀ e0 e1
    rw [hBh]; nlinarith)
  have nxt : ∀ k < K, ∀ i, z (k + 1) i = nx s η.1 (q k) (ε k) (z k i) := fun k hk i => h.step k hk i
  have wpow : ∀ (p : ℕ), p ≤ pc + pb + 3 + (pf + 1) + ps → ∀ k ≤ K, (avg fun i => w s (z k i) ^ p) ≤ C1 ^ p * |A| :=
    fun p hp k hk => by
      calc _ ≤ avg fun i => C1 ^ p * w s (X i) ^ p := avg_mono fun i => by
            rw [← mul_pow]; have := (w0 s (z k i)).le; gcongr; exact (hz k hk i).2
        _ = C1 ^ p * avg fun i => w s (X i) ^ p := avg_mul _ _
        _ ≤ _ := by gcongr; exact hAp p hp
  -- the energy
  have en : ∀ k < K, |(avg fun i => L (z (k + 1) i).1 - L (z k i).1) + J k -
      η.1 ^ 3 * avg fun i => vt L s s1 s2 η.1 (z k i)| ≤ G1 * (η.1 ^ 3 * (S' k * (η.1 + S' k))) := fun k hk => by
    have j := hJ k hk
    simp only [nxt k hk] at j ⊢
    have x := hen ι η (q k) (ε k) (J k) (z k) (h.half k hk) (hq' k hk) (hε' k hk) (h.e1 k hk) (wpow 3 (by omega) k hk.le)
      (h.q2 k hk) (by simpa only [fam, sq] using j)
    refine x.trans ?_
    obtain ⟨-, m1, m2, m3, -, -, -⟩ := hm η (K - 1 - k) h0 (nΘ k hk)
    have t1 := tr k hk 1
    have t2 := tr k hk 2
    have t3 := tr k hk 3
    have y1 : |(avg fun i => fam L s s1 s2 1 η.1 0 (z k i)) + kap L s| ≤ (1 + Ct) * S' k + Cm * η.1 := by
      have := abs_add_le ((avg fun j => fam L s s1 s2 1 η.1 (K - 1 - k) (z k j)) - ∫ y, fam L s s1 s2 1 η.1 (K - 1 - k) y ∂mu L)
        (∫ y, fam L s s1 s2 1 η.1 (K - 1 - k) y ∂mu L + kap L s)
      rw [show ∀ a b c : ℝ, a - b + (b + c) = a + c from fun a b c => by ring] at this
      exact this.trans (add_le_add t1 m1)
    have y2 : |(avg fun i => fam L s s1 s2 2 η.1 0 (z k i)) - kap L s| ≤ (1 + Ct) * S' k + Cm * η.1 := by
      have := abs_add_le ((avg fun j => fam L s s1 s2 2 η.1 (K - 1 - k) (z k j)) - ∫ y, fam L s s1 s2 2 η.1 (K - 1 - k) y ∂mu L)
        (∫ y, fam L s s1 s2 2 η.1 (K - 1 - k) y ∂mu L - kap L s)
      rw [sub_add_sub_cancel] at this
      exact this.trans (add_le_add t2 m2)
    have y3 : |avg fun i => fam L s s1 s2 3 η.1 0 (z k i)| ≤ (1 + Ct) * S' k + Cm * η.1 := by
      have := abs_add_le ((avg fun j => fam L s s1 s2 3 η.1 (K - 1 - k) (z k j)) - ∫ y, fam L s s1 s2 3 η.1 (K - 1 - k) y ∂mu L)
        (∫ y, fam L s s1 s2 3 η.1 (K - 1 - k) y ∂mu L)
      rw [sub_add_cancel] at this
      exact this.trans (add_le_add t3 m3)
    have s0 := S0 k
    have aq := abs_nonneg (q k)
    calc _ ≤ Ce * (η.1 ^ 3 * ((Cq + 1) * S' k) * (η.1 + Cq * S' k + ((1 + Ct) * S' k + Cm * η.1) +
          ((1 + Ct) * S' k + Cm * η.1) + ((1 + Ct) * S' k + Cm * η.1))) := by
          gcongr; exacts [QS k hk, qS k hk]
      _ ≤ Ce * (η.1 ^ 3 * ((Cq + 1) * S' k) * ((1 + Cq + 3 * (1 + Ct) + 3 * Cm) * (η.1 + S' k))) := by
          gcongr
          have : 0 ≤ Cq * η.1 := by positivity
          have : 0 ≤ Ct * η.1 := by positivity
          have : 0 ≤ Cm * S' k := by positivity
          nlinarith
      _ = _ := by rw [hG1]; ring
  -- the corrector
  have co : ∀ k < K, |(η.1 * m L s s1 s2 η.1 (K - 1 - k) * (avg fun i => chi s η.1 (z k i)) +
      (avg fun i => U L s s1 s2 η.1 (K - 1 - k) (z (k + 1) i) - U L s s1 s2 η.1 (K - 1 - k) (S s η.1 (z k i)))) +
      η.1 ^ 3 * (kap L s / 12) * ∫ y, fam L s s1 s2 5 η.1 (K - 1 - k) y ∂mu L| ≤ G2 * (η.1 * (S' k * (η.1 + S' k))) :=
    fun k hk => by
      simp only [nxt k hk]
      have x := hcorr ι η (K - 1 - k) (q k) (ε k) (z k) h0 (hη.trans (min_le_left _ _)) (nΘ k hk) (h.half k hk) (hq' k hk)
        (hε' k hk) (h.e1 k hk) (by simpa only [fam, sq] using h.e2 k hk) (wpow pb (by omega) k hk.le) (h.q2 k hk)
      refine x.trans ?_
      obtain ⟨-, -, m2, -, m4, -, -⟩ := hm η (K - 1 - k) h0 (nΘ k hk)
      have t2 := tr k hk 2
      have t4 := tr k hk 4
      have t5 := tr k hk 5
      rw [m4] at t4
      have y2 : |(avg fun i => fam L s s1 s2 2 η.1 (K - 1 - k) (z k i)) - kap L s| ≤ (1 + Ct) * S' k + Cm * η.1 := by
        have := abs_add_le ((avg fun j => fam L s s1 s2 2 η.1 (K - 1 - k) (z k j)) - ∫ y, fam L s s1 s2 2 η.1 (K - 1 - k) y ∂mu L)
          (∫ y, fam L s s1 s2 2 η.1 (K - 1 - k) y ∂mu L - kap L s)
        rw [sub_add_sub_cancel] at this
        exact this.trans (add_le_add t2 m2)
      have s0 := S0 k
      have aq := abs_nonneg (q k)
      calc _ ≤ Cb * (η.1 * ((Cq + 1) * S' k) * (η.1 + (1 + Ct) * S' k + ((1 + Ct) * S' k + Cm * η.1) + (1 + Ct) * S' k)) := by
            gcongr; exact QS k hk
        _ ≤ Cb * (η.1 * ((Cq + 1) * S' k) * ((1 + 3 * (1 + Ct) + Cm) * (η.1 + S' k))) := by
            gcongr
            have : 0 ≤ Ct * η.1 := by positivity
            have : 0 ≤ Cm * S' k := by positivity
            nlinarith
        _ = _ := by rw [hG2]; ring
  -- the sum of the errors
  have sm : ∑ k ∈ range K, η.1 * (S' k * (η.1 + S' k)) ≤ G3 * (η.1 ^ 3 + φ / η.1) := by
    have x1 : ∀ k, S' k * (η.1 + S' k) ≤ η.1 ^ 3 + 2 / η.1 * S' k ^ 2 := fun k => by
      have s0 := S0 k
      have y1 : S' k * η.1 ≤ η.1 ^ 3 + S' k ^ 2 / η.1 := by
        rw [← sub_le_iff_le_add', le_div_iff₀ h0]
        nlinarith [sq_nonneg (S' k - η.1 ^ 2), mul_nonneg s0 (sq_nonneg η.1)]
      have y2 : S' k ^ 2 ≤ S' k ^ 2 / η.1 := by rw [le_div_iff₀ h0]; exact mul_le_of_le_one_right (sq_nonneg _) e1
      have y3 : 2 / η.1 * S' k ^ 2 = S' k ^ 2 / η.1 + S' k ^ 2 / η.1 := by ring
      rw [y3]; nlinarith
    have x2 : ∀ k, S' k ^ 2 ≤ 18 * ∑ i, fl L s s1 s2 i η.1 (K - 1 - k) k X ^ 2 + 3 * (R ^ 2 + η.1 ^ 4) := fun k => by
      have cs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin 6))) (f := fun i => |fl L s s1 s2 i η.1 (K - 1 - k) k X|)
      simp only [sq_abs, card_univ, Fintype.card_fin] at cs
      push_cast at cs
      obtain ⟨F, hF⟩ : ∃ F, F = ∑ i, |fl L s s1 s2 i η.1 (K - 1 - k) k X| := ⟨_, rfl⟩
      have : S' k = F + R + η.1 ^ 2 := by simp only [S', hF]
      rw [this]
      rw [← hF] at cs
      nlinarith [sq_nonneg (F - R), sq_nonneg (F - η.1 ^ 2), sq_nonneg (R - η.1 ^ 2)]
    have x3 : ∑ k ∈ range K, η.1 * (18 * ∑ i, fl L s s1 s2 i η.1 (K - 1 - k) k X ^ 2 + 3 * (R ^ 2 + η.1 ^ 4)) ≤
        18 * φ + 3 * Θ * (CR * (φ + η.1 ^ 4) + η.1 ^ 4) := by
      have : ∑ k ∈ range K, η.1 * (18 * ∑ i, fl L s s1 s2 i η.1 (K - 1 - k) k X ^ 2 + 3 * (R ^ 2 + η.1 ^ 4)) =
          18 * ∑ k ∈ range K, η.1 * ∑ i, fl L s s1 s2 i η.1 (K - 1 - k) k X ^ 2 + 3 * (K * η.1) * (R ^ 2 + η.1 ^ 4) := by
        simp only [mul_add, sum_add_distrib]
        rw [sum_const, card_range, nsmul_eq_mul, sum_const, card_range, nsmul_eq_mul]
        congr 1
        · rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
        · ring
      rw [this]
      gcongr
    calc _ ≤ ∑ k ∈ range K, (η.1 * η.1 ^ 3 +
          2 / η.1 * (η.1 * (18 * ∑ i, fl L s s1 s2 i η.1 (K - 1 - k) k X ^ 2 + 3 * (R ^ 2 + η.1 ^ 4)))) := by
          refine sum_le_sum fun k _ => ?_
          calc _ ≤ η.1 * (η.1 ^ 3 + 2 / η.1 * (18 * ∑ i, fl L s s1 s2 i η.1 (K - 1 - k) k X ^ 2 + 3 * (R ^ 2 + η.1 ^ 4))) := by
                gcongr; exact (x1 k).trans (by gcongr; exact x2 k)
            _ = _ := by ring
      _ = (K * η.1) * η.1 ^ 3 + 2 / η.1 *
          ∑ k ∈ range K, η.1 * (18 * ∑ i, fl L s s1 s2 i η.1 (K - 1 - k) k X ^ 2 + 3 * (R ^ 2 + η.1 ^ 4)) := by
          rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_sum (range K)]
          congr 1; ring
      _ ≤ Θ * η.1 ^ 3 + 2 / η.1 * (18 * φ + 3 * Θ * (CR * (φ + η.1 ^ 4) + η.1 ^ 4)) := by gcongr
      _ = Θ * η.1 ^ 3 + 36 * (φ / η.1) + 6 * Θ * CR * (φ / η.1) + 6 * Θ * (CR + 1) * η.1 ^ 3 := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          linear_combination 6 * Θ * (CR + 1) * η.1 ^ 3 * mul_inv_cancel₀ h0.ne'
      _ ≤ _ := by
          rw [hG3]
          have k1 : 0 ≤ Θ * (φ / η.1) := by positivity
          have k2 : 0 ≤ η.1 ^ 3 := by positivity
          nlinarith
  -- telescoping
  have tel : ∑ k ∈ range K, η.1 * (avg fun i => vt L s s1 s2 η.1 (z k i)) = (avg fun i => U L s s1 s2 η.1 K (z 0 i)) +
      ∑ k ∈ range K, (η.1 * m L s s1 s2 η.1 (K - 1 - k) * (avg fun i => chi s η.1 (z k i)) +
      (avg fun i => U L s s1 s2 η.1 (K - 1 - k) (z (k + 1) i) - U L s s1 s2 η.1 (K - 1 - k) (S s η.1 (z k i)))) := by
    have : (avg fun i => ∑ k ∈ range K, η.1 * vt L s s1 s2 η.1 (z k i)) = avg fun i => (U L s s1 s2 η.1 K (z 0 i) +
        ∑ k ∈ range K, (η.1 * m L s s1 s2 η.1 (K - 1 - k) * chi s η.1 (z k i) +
        (U L s s1 s2 η.1 (K - 1 - k) (z (k + 1) i) - U L s s1 s2 η.1 (K - 1 - k) (S s η.1 (z k i))))) :=
      congrArg avg (funext fun i => telescope η.1 K fun k => z k i)
    rw [avg_add, avg_sum, avg_sum] at this
    simp only [avg_mul, avg_add] at this
    exact this
  have st := hs ι η K X lam |A| h0 hK l1 l2 l3 (hAp _ (by omega))
  simp only [← h.init, ← hφ] at st
  have ede : η.1 ^ 2 * det L s s1 s2 η.1 K =
      ∑ k ∈ range K, η.1 ^ 3 * (kap L s / 12) * ∫ y, fam L s s1 s2 5 η.1 (K - 1 - k) y ∂mu L := by
    rw [det, mul_sum, mul_sum]; exact sum_congr rfl fun k _ => by ring
  have A1 : |∑ k ∈ range K, ((avg fun i => L (z (k + 1) i).1 - L (z k i).1) + J k) -
      η.1 ^ 2 * ∑ k ∈ range K, η.1 * (avg fun i => vt L s s1 s2 η.1 (z k i))| ≤ η.1 ^ 2 * (G1 * (G3 * (η.1 ^ 3 + φ / η.1))) := by
    rw [mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ k ∈ range K, η.1 ^ 2 * (G1 * (η.1 * (S' k * (η.1 + S' k)))) := by
          refine sum_le_sum fun k hk => ?_
          have := en k (mem_range.mp hk)
          rw [show η.1 ^ 3 * (avg fun i => vt L s s1 s2 η.1 (z k i)) = η.1 ^ 2 * (η.1 * avg fun i => vt L s s1 s2 η.1 (z k i)) by
            ring] at this
          exact this.trans_eq (by ring)
      _ = η.1 ^ 2 * (G1 * ∑ k ∈ range K, η.1 * (S' k * (η.1 + S' k))) := by rw [mul_sum, mul_sum]
      _ ≤ _ := by gcongr
  have A2 : |∑ k ∈ range K, (η.1 * m L s s1 s2 η.1 (K - 1 - k) * (avg fun i => chi s η.1 (z k i)) +
      (avg fun i => U L s s1 s2 η.1 (K - 1 - k) (z (k + 1) i) - U L s s1 s2 η.1 (K - 1 - k) (S s η.1 (z k i)))) +
      η.1 ^ 2 * det L s s1 s2 η.1 K| ≤ G2 * (G3 * (η.1 ^ 3 + φ / η.1)) := by
    rw [ede, ← sum_add_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k hk => co k (mem_range.mp hk)).trans ?_)
    rw [← mul_sum]; gcongr
  have A3 : Cs * (1 + |A|) * φ ≤ Cs * (1 + |A|) * (η.1 ^ 3 + φ / η.1) := by
    gcongr
    have : φ ≤ φ / η.1 := by rw [le_div_iff₀ h0]; exact mul_le_of_le_one_right φ0 e1
    have : 0 ≤ η.1 ^ 3 := by positivity
    linarith
  rw [tel] at A1
  rw [← hφ]
  obtain ⟨T1, hT1⟩ : ∃ T, T = ∑ k ∈ range K, ((avg fun i => L (z (k + 1) i).1 - L (z k i).1) + J k) := ⟨_, rfl⟩
  obtain ⟨T2, hT2⟩ : ∃ T, T = ∑ k ∈ range K, (η.1 * m L s s1 s2 η.1 (K - 1 - k) * (avg fun i => chi s η.1 (z k i)) +
      (avg fun i => U L s s1 s2 η.1 (K - 1 - k) (z (k + 1) i) - U L s s1 s2 η.1 (K - 1 - k) (S s η.1 (z k i)))) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = avg fun i => U L s s1 s2 η.1 K (z 0 i) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = avg fun i => V L s s1 s2 η.1 K (X i) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = η.1 ^ 2 * det L s s1 s2 η.1 K := ⟨_, rfl⟩
  rw [← hT1, ← hT2, ← hu] at A1
  rw [← hT2, ← hd] at A2
  rw [← hu, ← hv] at st
  rw [← hT1, ← hv, ← hd]
  have dec : T1 - η.1 ^ 2 * (v - d) = (T1 - η.1 ^ 2 * (u + T2)) + η.1 ^ 2 * ((T2 + d) + (u - v)) := by ring
  rw [dec]
  have η2 : 0 ≤ η.1 ^ 2 := by positivity
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg η2]
  calc _ ≤ η.1 ^ 2 * (G1 * (G3 * (η.1 ^ 3 + φ / η.1))) + η.1 ^ 2 * (G2 * (G3 * (η.1 ^ 3 + φ / η.1)) +
        Cs * (1 + |A|) * (η.1 ^ 3 + φ / η.1)) := by
        gcongr; exact (abs_add_le _ _).trans (add_le_add A2 (st.trans A3))
    _ = _ := by ring

end RTS.TrajExpand
