import RTS.Dynamics.ProductTargets.CoordinateFamilies

/-!
# One step summed over the coordinates (paper: `thm:product`)

`energy_avg`: the energy error of a step per coordinate is `η³` times the average of `vt`. `corr_avg`: the change of the corrector
against the leapfrog step cancels the term `m χ` of its recursion, up to a deterministic part. Both hold up to
`(|q| + η²)` times the fluctuation of the averages.
-/

open Real Finset MeasureTheory

namespace RTS.StepSums

open ScoreMoments LeapMap LeapFun StepFun PairLaw PairMeans Corrector KickStep Coarse StepExpand PairFam

variable {L s s1 s2 s3 : ℝ → ℝ} {M : ℝ} {ι : Type*} [Fintype ι]

theorem avg_close {f g : ι → ℝ} {a : ℝ} {k : ι → ℝ} (h : ∀ i, |f i - g i| ≤ a * k i) :
    |avg f - avg g| ≤ a * avg k := by
  rw [← avg_sub, ← avg_mul]
  exact (avg_abs _).trans (avg_mono h)

/-- The next state of a coordinate. -/
noncomputable def nx (s : ℝ → ℝ) (η q ε : ℝ) (z : Z) : Z := S s η z + dv s η q ε z • ((η / 2, 1) : Z)

theorem energy_avg (P : Pot L s s1 s2 s3 M) (B c A : ℝ) (B1 : 1 ≤ B) (c0 : 0 ≤ c) : ∃ C, 0 ≤ C ∧
    ∀ (ι : Type) [Fintype ι] (η : Eta) (q ε J : ℝ) (y : ι → Z), 1 / 2 ≤ 1 + η.1 * q / 2 → |q| ≤ B → |ε| ≤ B →
    |ε| ≤ c * η.1 ^ 2 → (avg fun i => w s (y i) ^ 3) ≤ A →
    |q - avg fun i => fam L s s1 s2 0 η.1 0 (y i)| ≤ c * η.1 * (|q| + η.1 ^ 2) →
    |J - (avg fun i => s (mid η.1 (y i)) * (η.1 / 2 * ((y i).2 + (nx s η.1 q ε (y i)).2))) -
      η.1 ^ 3 * (avg fun i => fam L s s1 s2 2 η.1 0 (y i)) * q / 6| ≤ c * η.1 ^ 3 * |q| * (η.1 + |q|) →
    |(avg fun i => L (nx s η.1 q ε (y i)).1 - L (y i).1) + J - η.1 ^ 3 * avg fun i => vt L s s1 s2 η.1 (y i)| ≤
      C * (η.1 ^ 3 * (|q| + η.1 ^ 2) * (η.1 + |q| + |(avg fun i => fam L s s1 s2 1 η.1 0 (y i)) + kap L s| +
        |(avg fun i => fam L s s1 s2 2 η.1 0 (y i)) - kap L s| + |avg fun i => fam L s s1 s2 3 η.1 0 (y i)|)) := by
  obtain ⟨D, D0, hD⟩ := energy_one P B B1
  refine ⟨D * (1 + c) * |A| + c + 1 + c + |kap L s| * c, by positivity, fun ι _ η q ε J y hh hq hε hc hA hχ hJ => ?_⟩
  have e0 := η.2.1
  have hA := hA.trans (le_abs_self A)
  let g : ι → ℝ := fun i => s (mid η.1 (y i)) * (η.1 / 2 * ((y i).2 + (nx s η.1 q ε (y i)).2))
  have a1 := avg_close (f := fun i => L (nx s η.1 q ε (y i)).1 - L (y i).1 + g i)
    (g := fun i => η.1 ^ 3 * ths s s1 s2 η.1 (y i) + η.1 ^ 3 / 4 * (q * F1 s s1 η.1 (y i) - ε * F2 s s1 η.1 (y i)))
    (a := D * (η.1 ^ 4 * (|q| + |ε|))) (k := fun i => w s (y i) ^ 3) fun i => by
      have := hD η q ε (y i) hh hq hε
      rw [← sub_sub]; exact this
  have sp : (avg fun i => q * F1 s s1 η.1 (y i) - ε * F2 s s1 η.1 (y i)) =
      q * (avg fun i => F1 s s1 η.1 (y i)) - ε * avg fun i => F2 s s1 η.1 (y i) := by
    rw [← avg_mul, ← avg_mul, ← avg_sub]
  rw [avg_add, avg_add, avg_mul, avg_mul, sp] at a1
  have ev : (avg fun i => vt L s s1 s2 η.1 (y i)) = (avg fun i => ths s s1 s2 η.1 (y i)) +
      -(kap L s / 12) * avg fun i => chi s η.1 (y i) := by
    rw [← avg_mul, ← avg_add]; rfl
  rw [ev]
  obtain ⟨T, hT⟩ : ∃ T, T = avg fun i => ths s s1 s2 η.1 (y i) := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = avg fun i => chi s η.1 (y i) := ⟨_, rfl⟩
  obtain ⟨b1, hb1⟩ : ∃ X, X = avg fun i => F1 s s1 η.1 (y i) := ⟨_, rfl⟩
  obtain ⟨b3, hb3⟩ : ∃ X, X = avg fun i => F2 s s1 η.1 (y i) := ⟨_, rfl⟩
  obtain ⟨Pm, hPm⟩ : ∃ X, X = avg fun i => fam L s s1 s2 2 η.1 0 (y i) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ X, X = avg g := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ X, X = avg fun i => L (nx s η.1 q ε (y i)).1 - L (y i).1 := ⟨_, rfl⟩
  have f0 : (avg fun i => fam L s s1 s2 0 η.1 0 (y i)) = X := hX.symm
  have f1 : (avg fun i => fam L s s1 s2 1 η.1 0 (y i)) = b1 := hb1.symm
  have f3 : (avg fun i => fam L s s1 s2 3 η.1 0 (y i)) = b3 := hb3.symm
  have fg : (avg fun i => s (mid η.1 (y i)) * (η.1 / 2 * ((y i).2 + (nx s η.1 q ε (y i)).2))) = G := hG.symm
  rw [f0] at hχ
  rw [fg, ← hPm] at hJ
  rw [f1, f3, ← hPm, ← hT, ← hX, ← hE]
  rw [← hT, ← hb1, ← hb3, ← hG, ← hE] at a1
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = kap L s := ⟨_, rfl⟩
  rw [← hκ]
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = |q| + η.1 ^ 2 := ⟨_, rfl⟩
  have aq := abs_nonneg q
  have Q0 : 0 ≤ Q := by rw [hQ]; positivity
  have qQ : |q| ≤ Q := by rw [hQ]; linarith [sq_nonneg η.1]
  have εQ : |ε| ≤ c * Q := hc.trans (by gcongr; rw [hQ]; linarith)
  have dec : E + J - η.1 ^ 3 * (T + -(κ / 12) * X) =
      (E + G - (η.1 ^ 3 * T + η.1 ^ 3 / 4 * (q * b1 - ε * b3))) + (J - G - η.1 ^ 3 * Pm * q / 6) +
      η.1 ^ 3 * (q / 4 * (b1 + κ) + q / 6 * (Pm - κ) - ε / 4 * b3 - κ / 12 * (q - X)) := by ring
  rw [dec]
  have η3 : 0 ≤ η.1 ^ 3 := by positivity
  have r1 : |E + G - (η.1 ^ 3 * T + η.1 ^ 3 / 4 * (q * b1 - ε * b3))| ≤ D * (1 + c) * |A| * (η.1 ^ 3 * Q * η.1) := by
    refine a1.trans ?_
    have av : 0 ≤ avg fun i => w s (y i) ^ 3 := avg_nonneg fun i => pow_nonneg (w0 s _).le _
    calc _ ≤ D * (η.1 ^ 4 * (Q + c * Q)) * |A| := by gcongr
      _ = _ := by ring
  have r2 : |J - G - η.1 ^ 3 * Pm * q / 6| ≤ c * (η.1 ^ 3 * Q * (η.1 + |q|)) := hJ.trans (by
    calc _ = c * (η.1 ^ 3 * |q| * (η.1 + |q|)) := by ring
      _ ≤ _ := by gcongr)
  have r3 : |q / 4 * (b1 + κ) + q / 6 * (Pm - κ) - ε / 4 * b3 - κ / 12 * (q - X)| ≤
      Q * |b1 + κ| + Q * |Pm - κ| + c * (Q * |b3|) + |κ| * c * (Q * η.1) := by
    refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)
    · rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; gcongr; linarith
    · rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]; gcongr; linarith
    · rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), ← mul_assoc]; gcongr
      linarith [abs_nonneg ε]
    · rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 12)]
      calc _ ≤ |κ| / 1 * (c * η.1 * (|q| + η.1 ^ 2)) := by gcongr; norm_num
        _ = _ := by rw [← hQ]; ring
  have r4 := mul_le_mul_of_nonneg_left r3 η3
  rw [← abs_of_nonneg η3, ← abs_mul, abs_of_nonneg η3] at r4
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add r1 r2)) r4).trans ?_)
  rw [← hQ]
  obtain ⟨S1, hS1⟩ : ∃ S, S = |b1 + κ| := ⟨_, rfl⟩
  obtain ⟨S2, hS2⟩ : ∃ S, S = |Pm - κ| := ⟨_, rfl⟩
  obtain ⟨S3, hS3⟩ : ∃ S, S = |b3| := ⟨_, rfl⟩
  have p1 : 0 ≤ S1 := hS1 ▸ abs_nonneg _
  have p2 : 0 ≤ S2 := hS2 ▸ abs_nonneg _
  have p3 : 0 ≤ S3 := hS3 ▸ abs_nonneg _
  rw [← hS1, ← hS2, ← hS3]
  obtain ⟨H, hH⟩ : ∃ H, H = η.1 ^ 3 * Q := ⟨_, rfl⟩
  have H0 : 0 ≤ H := by rw [hH]; positivity
  have d1 : 0 ≤ D * (1 + c) * |A| := by positivity
  have k1 : 0 ≤ |κ| * c := by positivity
  calc _ = H * ((D * (1 + c) * |A| + c + |κ| * c) * η.1 + c * |q| + 1 * S1 + 1 * S2 + c * S3) := by rw [hH]; ring
    _ ≤ H * ((D * (1 + c) * |A| + c + 1 + c + |κ| * c) * η.1 + (D * (1 + c) * |A| + c + 1 + c + |κ| * c) * |q| +
        (D * (1 + c) * |A| + c + 1 + c + |κ| * c) * S1 + (D * (1 + c) * |A| + c + 1 + c + |κ| * c) * S2 +
        (D * (1 + c) * |A| + c + 1 + c + |κ| * c) * S3) := by gcongr <;> linarith
    _ = _ := by rw [hH]; ring

theorem corr_avg (P : Pot L s s1 s2 s3 M) (B c Θ : ℝ) (B1 : 1 ≤ B) (c0 : 0 ≤ c) : ∃ p0 : ℕ, ∀ A : ℝ, ∃ C h1, 0 ≤ C ∧ 0 < h1 ∧
    ∀ (ι : Type) [Fintype ι] (η : Eta) (n : ℕ) (q ε : ℝ) (y : ι → Z), 0 < η.1 → η.1 ≤ h1 → n * η.1 ≤ Θ →
    1 / 2 ≤ 1 + η.1 * q / 2 → |q| ≤ B → |ε| ≤ B →
    |ε| ≤ c * η.1 ^ 2 → |ε + η.1 ^ 2 * (avg fun i => fam L s s1 s2 2 η.1 n (y i)) / 12| ≤ c * η.1 ^ 4 →
    (avg fun i => w s (y i) ^ p0) ≤ A →
    |q - avg fun i => fam L s s1 s2 0 η.1 n (y i)| ≤ c * η.1 * (|q| + η.1 ^ 2) →
    |η.1 * m L s s1 s2 η.1 n * (avg fun i => chi s η.1 (y i)) +
      (avg fun i => U L s s1 s2 η.1 n (nx s η.1 q ε (y i)) - U L s s1 s2 η.1 n (S s η.1 (y i))) +
      η.1 ^ 3 * (kap L s / 12) * ∫ z, fam L s s1 s2 5 η.1 n z ∂mu L| ≤
      C * (η.1 * (|q| + η.1 ^ 2) * (η.1 + |(avg fun i => fam L s s1 s2 4 η.1 n (y i)) - m L s s1 s2 η.1 n| +
        |(avg fun i => fam L s s1 s2 2 η.1 n (y i)) - kap L s| +
        |(avg fun i => fam L s s1 s2 5 η.1 n (y i)) - ∫ z, fam L s s1 s2 5 η.1 n z ∂mu L|)) := by
  obtain ⟨pU, CU, CU0, hU⟩ := U_bounds P Θ
  obtain ⟨D, h1, D0, h1p, hD⟩ := corr_one P B B1 pU CU
  obtain ⟨pf, Cf, Cf0, hf⟩ := fam_gl P Θ
  obtain ⟨Cm, Cm0, hm⟩ := fam_means P Θ
  refine ⟨pU + 2 + pf, fun A => ⟨D * (1 + c) * |A| + Cm * c + 1 + c * (Cf * |A|) + Cf * |A| + |kap L s|, h1, by positivity, h1p,
    fun ι _ η n q ε y h0 hη hn hh hq hε hc he hA hχ => ?_⟩⟩
  have e0 := h0.le
  have e1 := η.2.2
  have hA := hA.trans (le_abs_self A)
  have W1 := fun i => one_le_w s (y i)
  have hA1 : (avg fun i => w s (y i) ^ (pU + 2)) ≤ |A| :=
    (avg_mono fun i => pow_le_pow_right₀ (W1 i) (by omega)).trans hA
  have hA2 : (avg fun i => w s (y i) ^ pf) ≤ |A| :=
    (avg_mono fun i => pow_le_pow_right₀ (W1 i) (by omega)).trans hA
  have a1 := avg_close (f := fun i => U L s s1 s2 η.1 n (nx s η.1 q ε (y i)) - U L s s1 s2 η.1 n (S s η.1 (y i)))
    (g := fun i => -(η.1 * q) * fam L s s1 s2 4 η.1 n (y i) + η.1 * ε * fam L s s1 s2 5 η.1 n (y i))
    (a := D * (η.1 ^ 2 * (|q| + |ε|))) (k := fun i => w s (y i) ^ (pU + 2)) fun i =>
      hD η q ε (y i) _ (hU η n hn).1 hη hh hq hε
  rw [avg_add, avg_mul, avg_mul] at a1
  obtain ⟨-, -, -, -, -, m1, m2⟩ := hm η n h0 hn
  have hH : |avg fun i => fam L s s1 s2 5 η.1 n (y i)| ≤ Cf * |A| := by
    refine (avg_abs _).trans ((avg_mono fun i => (hf 5 η n hn).b (y i)).trans ?_)
    rw [avg_mul]; gcongr
  have f0 : (avg fun i => fam L s s1 s2 0 η.1 n (y i)) = avg fun i => chi s η.1 (y i) := rfl
  rw [f0] at hχ
  obtain ⟨X, hX⟩ : ∃ X, X = avg fun i => chi s η.1 (y i) := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ X, X = avg fun i => fam L s s1 s2 4 η.1 n (y i) := ⟨_, rfl⟩
  obtain ⟨H, hH'⟩ : ∃ X, X = avg fun i => fam L s s1 s2 5 η.1 n (y i) := ⟨_, rfl⟩
  obtain ⟨Pm, hPm⟩ : ∃ X, X = avg fun i => fam L s s1 s2 2 η.1 n (y i) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ X, X = avg fun i => U L s s1 s2 η.1 n (nx s η.1 q ε (y i)) - U L s s1 s2 η.1 n (S s η.1 (y i)) := ⟨_, rfl⟩
  obtain ⟨h, hh'⟩ : ∃ X, X = ∫ z, fam L s s1 s2 5 η.1 n z ∂mu L := ⟨_, rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ X, X = m L s s1 s2 η.1 n := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = kap L s := ⟨_, rfl⟩
  rw [← hX] at hχ
  rw [← hE, ← hF, ← hH'] at a1
  rw [← hPm] at he
  rw [← hH'] at hH
  rw [← hμ] at m1
  rw [← hX, ← hF, ← hH', ← hPm, ← hE, ← hh', ← hμ, ← hκ]
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = |q| + η.1 ^ 2 := ⟨_, rfl⟩
  have aq := abs_nonneg q
  have Q0 : 0 ≤ Q := by rw [hQ]; positivity
  have qQ : |q| ≤ Q := by rw [hQ]; linarith [sq_nonneg η.1]
  have ηQ : η.1 ^ 2 ≤ Q := by rw [hQ]; linarith
  have εQ : |ε| ≤ c * Q := hc.trans (by gcongr)
  have dec : η.1 * μ * X + E + η.1 ^ 3 * (κ / 12) * h =
      (E - (-(η.1 * q) * F + η.1 * ε * H)) + η.1 * μ * (X - q) + η.1 * q * (μ - F) +
      (η.1 * ((ε + η.1 ^ 2 * Pm / 12) * H) - η.1 * (η.1 ^ 2 / 12) * ((Pm - κ) * H) - η.1 * (η.1 ^ 2 / 12) * (κ * (H - h))) := by
    ring
  rw [dec, ← hQ]
  rw [← hQ] at hχ
  obtain ⟨S1, hS1⟩ : ∃ S, S = |F - μ| := ⟨_, rfl⟩
  obtain ⟨S2, hS2⟩ : ∃ S, S = |Pm - κ| := ⟨_, rfl⟩
  obtain ⟨S3, hS3⟩ : ∃ S, S = |H - h| := ⟨_, rfl⟩
  have p1 : 0 ≤ S1 := hS1 ▸ abs_nonneg _
  have p2 : 0 ≤ S2 := hS2 ▸ abs_nonneg _
  have p3 : 0 ≤ S3 := hS3 ▸ abs_nonneg _
  obtain ⟨a, ha⟩ : ∃ a, a = |A| := ⟨_, rfl⟩
  have a0 : 0 ≤ a := ha ▸ abs_nonneg _
  rw [← ha] at hA1 hA2 hH ⊢
  have r1 : |E - (-(η.1 * q) * F + η.1 * ε * H)| ≤ η.1 * Q * (D * (1 + c) * a * η.1) := a1.trans (by
    have av : 0 ≤ avg fun i => w s (y i) ^ (pU + 2) := avg_nonneg fun i => pow_nonneg (w0 s _).le _
    calc _ ≤ D * (η.1 ^ 2 * (Q + c * Q)) * a := by gcongr
      _ = _ := by ring)
  have r2 : |η.1 * μ * (X - q)| ≤ η.1 * Q * (Cm * c * η.1) := by
    rw [abs_mul, abs_mul, abs_of_nonneg e0, abs_sub_comm X]
    calc _ ≤ η.1 * Cm * (c * η.1 * Q) := by gcongr
      _ = _ := by ring
  have r3 : |η.1 * q * (μ - F)| ≤ η.1 * Q * (1 * S1) := by
    rw [abs_mul, abs_mul, abs_of_nonneg e0, abs_sub_comm μ, ← hS1, one_mul]
    gcongr
  have r4 : |η.1 * ((ε + η.1 ^ 2 * Pm / 12) * H)| ≤ η.1 * Q * (c * (Cf * a) * η.1) := by
    rw [abs_mul, abs_mul, abs_of_nonneg e0]
    calc _ ≤ η.1 * (c * η.1 ^ 4 * (Cf * a)) := by gcongr
      _ = η.1 * η.1 ^ 2 * (c * (Cf * a) * (η.1 * η.1)) := by ring
      _ ≤ η.1 * Q * (c * (Cf * a) * (η.1 * 1)) := by gcongr
      _ = _ := by ring
  have r5 : |η.1 * (η.1 ^ 2 / 12) * ((Pm - κ) * H)| ≤ η.1 * Q * (Cf * a * S2) := by
    rw [abs_mul, abs_mul (Pm - κ), abs_of_nonneg (by positivity : 0 ≤ η.1 * (η.1 ^ 2 / 12)), ← hS2]
    calc _ ≤ η.1 * (Q / 1) * (S2 * (Cf * a)) := by gcongr; norm_num
      _ = _ := by ring
  have r6 : |η.1 * (η.1 ^ 2 / 12) * (κ * (H - h))| ≤ η.1 * Q * (|κ| * S3) := by
    rw [abs_mul, abs_mul κ, abs_of_nonneg (by positivity : 0 ≤ η.1 * (η.1 ^ 2 / 12)), ← hS3]
    calc _ ≤ η.1 * (Q / 1) * (|κ| * S3) := by gcongr; norm_num
      _ = _ := by ring
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add r1 r2)) r3)) ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add r4 r5)) r6))).trans ?_)
  obtain ⟨T, hT⟩ : ∃ T, T = D * (1 + c) * a + Cm * c + 1 + c * (Cf * a) + Cf * a + |κ| := ⟨_, rfl⟩
  have t1 : 0 ≤ D * (1 + c) * a := by positivity
  have t2 : 0 ≤ Cm * c := by positivity
  have t3 : 0 ≤ c * (Cf * a) := by positivity
  have t4 : 0 ≤ Cf * a := by positivity
  have t5 := abs_nonneg κ
  have N : 0 ≤ η.1 * Q := by positivity
  rw [← hT, ← hS1, ← hS2, ← hS3]
  calc _ = η.1 * Q * ((D * (1 + c) * a + Cm * c + c * (Cf * a)) * η.1 + 1 * S1 + Cf * a * S2 + |κ| * S3) := by ring
    _ ≤ η.1 * Q * (T * η.1 + T * S1 + T * S2 + T * S3) := by gcongr <;> rw [hT] <;> linarith
    _ = _ := by ring

end RTS.StepSums
