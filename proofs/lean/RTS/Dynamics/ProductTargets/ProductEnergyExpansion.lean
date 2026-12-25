import RTS.Dynamics.ProductTargets.StepCoordinateSums

/-!
# The energy error of a trajectory as a function of the start (paper: `thm:product`)

`Phi` collects the squared fluctuations of averages over independent coordinates. `RR_sq` bounds the coupling by it, and
`start` replaces the normalized velocity by the Gaussian one.
-/

open Real Finset MeasureTheory

namespace RTS.Expansion

open ScoreMoments LeapMap LeapFun StepFun PairLaw PairMeans Corrector KickStep Coarse StepExpand PairFam StepSums

variable {L s s1 s2 s3 : ℝ → ℝ} {M : ℝ} {ι : Type*} [Fintype ι]

/-- The fluctuation of an average along the independent paths. -/
noncomputable def fl (L s s1 s2 : ℝ → ℝ) (i : Fin 6) (η : ℝ) (n k : ℕ) (X : ι → Z) : ℝ :=
  (avg fun j => fam L s s1 s2 i η n ((S s η)^[k] (X j))) - ∫ z, fam L s s1 s2 i η n z ∂mu L

noncomputable def tt (X : ι → Z) : ℝ := avg (fun j => (X j).2 ^ 2) - 1

/-- The sum of the squared fluctuations. -/
noncomputable def Phi (L s s1 s2 : ℝ → ℝ) (η : ℝ) (K : ℕ) (X : ι → Z) : ℝ :=
  tt X ^ 2 + fl L s s1 s2 4 η K 0 X ^ 2 + ∑ k ∈ range K, η * ∑ i, fl L s s1 s2 i η (K - 1 - k) k X ^ 2

/-- The limit function of one coordinate, before the limit. -/
noncomputable def V (L s s1 s2 : ℝ → ℝ) (η : ℝ) (K : ℕ) (z : Z) : ℝ :=
  U L s s1 s2 η K z - m L s s1 s2 η K / 2 * (z.2 ^ 2 - 1)

noncomputable def det (L s s1 s2 : ℝ → ℝ) (η : ℝ) (K : ℕ) : ℝ :=
  kap L s / 12 * ∑ k ∈ range K, η * ∫ z, fam L s s1 s2 5 η (K - 1 - k) z ∂mu L

theorem lam_facts {lam t : ℝ} (l0 : 0 < lam) (h : lam ^ 2 * (1 + t) = 1) (ht : |t| ≤ 1 / 2) :
    |lam - 1| ≤ 2 * |t| ∧ |lam - 1 + t / 2| ≤ 4 * t ^ 2 ∧ |lam - 1| ≤ 1 := by
  obtain ⟨t1, t2⟩ := abs_le.mp ht
  have l2 : lam ^ 2 ≤ 2 := by nlinarith [sq_nonneg lam]
  have l3 : lam ≤ 3 / 2 := by nlinarith
  have e : (lam - 1) * (lam + 1) = -t * lam ^ 2 := by linarith
  have a : |lam - 1| ≤ 2 * |t| := by
    have : |lam - 1| * (lam + 1) = |t| * lam ^ 2 := by
      rw [← abs_of_pos (by linarith : 0 < lam + 1), ← abs_mul, e, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg lam)]
    nlinarith [abs_nonneg t, abs_nonneg (lam - 1), mul_nonneg (abs_nonneg (lam - 1)) l0.le]
  refine ⟨a, ?_, by linarith⟩
  have e2 : (lam - 1 + t / 2) * (2 * (lam + 1)) = t * (1 - lam) * (1 + 2 * lam) := by linear_combination 2 * e
  have : |lam - 1 + t / 2| * (2 * (lam + 1)) = |t| * |lam - 1| * (1 + 2 * lam) := by
    rw [← abs_of_pos (by linarith : 0 < 2 * (lam + 1)), ← abs_mul, e2, abs_mul, abs_mul, abs_sub_comm 1 lam,
      abs_of_pos (by linarith : 0 < 1 + 2 * lam)]
  have b : |t| * |lam - 1| ≤ 2 * t ^ 2 := by
    calc _ ≤ |t| * (2 * |t|) := by gcongr
      _ = 2 * |t| ^ 2 := by ring
      _ = _ := by rw [sq_abs]
  have x := abs_nonneg (lam - 1 + t / 2)
  have y : 0 ≤ |t| * |lam - 1| := by positivity
  nlinarith

theorem avg_const [Nonempty ι] (a : ℝ) : avg (fun _ : ι => a) = a := by
  have : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold avg; rw [sum_const, card_univ, nsmul_eq_mul]; field_simp

theorem avg_sum (f : ℕ → ι → ℝ) (K : ℕ) : (avg fun i => ∑ k ∈ range K, f k i) = ∑ k ∈ range K, avg (f k) := by
  unfold avg; rw [sum_comm, sum_div]

/-- The size of the coupling is controlled by the fluctuations. -/
theorem RR_sq (P : Pot L s s1 s2 s3 M) (Θ : ℝ) : ∃ C, 1 ≤ C ∧ ∀ (ι : Type) [Fintype ι] (η : Eta) (K : ℕ) (X : ι → Z) (lam : ℝ),
    0 < η.1 → K * η.1 ≤ Θ → |lam - 1| ≤ 2 * |tt X| →
    RR s η K X lam ^ 2 ≤ C * (Phi L s s1 s2 η.1 K X + η.1 ^ 4) ∧
    ∀ k < K, |avg fun i => chi s η.1 ((S s η.1)^[k] (X i))| ≤ |fl L s s1 s2 0 η.1 (K - 1 - k) k X| + C * η.1 ^ 2 := by
  obtain ⟨Cm, Cm0, hm⟩ := fam_means P Θ
  refine ⟨12 + 6 * |Θ| + 6 * |Θ| ^ 2 * Cm ^ 2 + Cm, by have := abs_nonneg Θ; nlinarith [mul_nonneg (sq_nonneg |Θ|) (sq_nonneg Cm)],
    fun ι _ η K X lam h0 hK hl => ?_⟩
  have hK' : K * η.1 ≤ |Θ| := hK.trans (le_abs_self _)
  have a : ∀ k < K, |avg fun i => chi s η.1 ((S s η.1)^[k] (X i))| ≤ |fl L s s1 s2 0 η.1 (K - 1 - k) k X| + Cm * η.1 ^ 2 :=
    fun k hk => by
      have hn : ((K - 1 - k : ℕ) : ℝ) * η.1 ≤ Θ := le_trans (by
        have : ((K - 1 - k : ℕ) : ℝ) ≤ K := by exact_mod_cast (by omega : K - 1 - k ≤ K)
        gcongr) hK
      have m0 := (hm η (K - 1 - k) h0 hn).1
      have e : (avg fun i => chi s η.1 ((S s η.1)^[k] (X i))) =
          fl L s s1 s2 0 η.1 (K - 1 - k) k X + ∫ z, fam L s s1 s2 0 η.1 (K - 1 - k) z ∂mu L := by
        unfold fl; rw [sub_add_cancel]; rfl
      rw [e]
      exact (abs_add_le _ _).trans (by gcongr)
  constructor
  · obtain ⟨T, hT⟩ : ∃ T, T = ∑ j ∈ range K, η.1 * |avg fun i => chi s η.1 ((S s η.1)^[j] (X i))| := ⟨_, rfl⟩
    obtain ⟨F, hF⟩ : ∃ F, F = ∑ k ∈ range K, η.1 * ∑ i, fl L s s1 s2 i η.1 (K - 1 - k) k X ^ 2 := ⟨_, rfl⟩
    have F0 : 0 ≤ F := by rw [hF]; positivity
    have T2 : T ^ 2 ≤ |Θ| * (2 * F + 2 * |Θ| * Cm ^ 2 * η.1 ^ 4) := by
      have cs := sq_sum_le_card_mul_sum_sq (s := range K) (f := fun j => |avg fun i => chi s η.1 ((S s η.1)^[j] (X i))|)
      rw [card_range] at cs
      rw [hT, ← mul_sum, mul_pow]
      calc _ ≤ η.1 ^ 2 * (K * ∑ j ∈ range K, |avg fun i => chi s η.1 ((S s η.1)^[j] (X i))| ^ 2) := by gcongr
        _ = (K * η.1) * ∑ j ∈ range K, η.1 * |avg fun i => chi s η.1 ((S s η.1)^[j] (X i))| ^ 2 := by rw [← mul_sum]; ring
        _ ≤ |Θ| * ∑ j ∈ range K, η.1 * (2 * ∑ i, fl L s s1 s2 i η.1 (K - 1 - j) j X ^ 2 + 2 * Cm ^ 2 * η.1 ^ 4) := by
            gcongr with j hj
            have x := a j (mem_range.mp hj)
            have y : fl L s s1 s2 0 η.1 (K - 1 - j) j X ^ 2 ≤ ∑ i, fl L s s1 s2 i η.1 (K - 1 - j) j X ^ 2 :=
              single_le_sum (f := fun i => fl L s s1 s2 i η.1 (K - 1 - j) j X ^ 2) (fun i _ => sq_nonneg _) (mem_univ 0)
            calc _ ≤ (|fl L s s1 s2 0 η.1 (K - 1 - j) j X| + Cm * η.1 ^ 2) ^ 2 := by gcongr
              _ ≤ 2 * |fl L s s1 s2 0 η.1 (K - 1 - j) j X| ^ 2 + 2 * Cm ^ 2 * η.1 ^ 4 := by
                  nlinarith [sq_nonneg (|fl L s s1 s2 0 η.1 (K - 1 - j) j X| - Cm * η.1 ^ 2)]
              _ ≤ _ := by rw [sq_abs]; gcongr
        _ = |Θ| * (2 * F + 2 * (K * η.1) * Cm ^ 2 * η.1 ^ 4) := by
            simp only [mul_add, sum_add_distrib]
            rw [hF, sum_const, card_range, nsmul_eq_mul]
            congr 1
            · rw [mul_sum, mul_sum, mul_sum]; exact sum_congr rfl fun j _ => by ring
            · ring
        _ ≤ _ := by gcongr
    have t4 : (|lam - 1|) ^ 2 ≤ 4 * tt X ^ 2 := by
      calc _ ≤ (2 * |tt X|) ^ 2 := by gcongr
        _ = _ := by rw [mul_pow, sq_abs]; norm_num
    have ph : tt X ^ 2 + F ≤ Phi L s s1 s2 η.1 K X := by unfold Phi; rw [← hF]; linarith [sq_nonneg (fl L s s1 s2 4 η.1 K 0 X)]
    obtain ⟨l, hl'⟩ : ∃ l, l = |lam - 1| := ⟨_, rfl⟩
    rw [← hl'] at t4
    have e : RR s η K X lam = l + η.1 ^ 2 + T := by rw [RR, hl', hT]
    rw [e]
    obtain ⟨φ, hφ⟩ : ∃ φ, φ = Phi L s s1 s2 η.1 K X := ⟨_, rfl⟩
    rw [← hφ] at ph ⊢
    obtain ⟨y, hy⟩ : ∃ y, y = η.1 ^ 4 := ⟨_, rfl⟩
    have y0 : 0 ≤ y := by rw [hy]; positivity
    have φ0 : 0 ≤ φ := by linarith [sq_nonneg (tt X)]
    have y2 : (η.1 ^ 2) ^ 2 = y := by rw [hy]; ring
    rw [← hy] at T2 ⊢
    obtain ⟨θ, hθ⟩ : ∃ θ, θ = |Θ| := ⟨_, rfl⟩
    have θ0 : 0 ≤ θ := hθ ▸ abs_nonneg _
    rw [← hθ] at T2 ⊢
    calc _ ≤ 3 * (l ^ 2 + (η.1 ^ 2) ^ 2 + T ^ 2) := by
          nlinarith [sq_nonneg (l - η.1 ^ 2), sq_nonneg (l - T), sq_nonneg (η.1 ^ 2 - T)]
      _ ≤ 3 * (4 * φ + y + θ * (2 * φ + 2 * θ * Cm ^ 2 * y)) := by
          rw [y2]
          have : θ * (2 * F + 2 * θ * Cm ^ 2 * y) ≤ θ * (2 * φ + 2 * θ * Cm ^ 2 * y) := by
            gcongr; linarith [sq_nonneg (tt X)]
          linarith
      _ ≤ _ := by
          have k1 : 0 ≤ θ ^ 2 * Cm ^ 2 * φ := by positivity
          have k2 : 0 ≤ Cm * (φ + y) := by positivity
          have k3 : 0 ≤ θ * y := by positivity
          nlinarith
  · intro k hk
    refine (a k hk).trans ?_
    have := abs_nonneg Θ
    gcongr
    nlinarith [mul_nonneg (sq_nonneg |Θ|) (sq_nonneg Cm)]

/-- The averages at the start. -/
theorem start (P : Pot L s s1 s2 s3 M) (Θ : ℝ) : ∃ p0 : ℕ, ∃ C, 0 ≤ C ∧ ∀ (ι : Type) [Fintype ι] [Nonempty ι] (η : Eta) (K : ℕ)
    (X : ι → Z) (lam A : ℝ), 0 < η.1 → K * η.1 ≤ Θ → |lam - 1| ≤ 2 * |tt X| → |lam - 1 + tt X / 2| ≤ 4 * tt X ^ 2 →
    |lam - 1| ≤ 1 → (avg fun i => w s (X i) ^ p0) ≤ A →
    |(avg fun i => U L s s1 s2 η.1 K ((X i).1, lam * (X i).2)) - avg fun i => V L s s1 s2 η.1 K (X i)| ≤
      C * (1 + A) * Phi L s s1 s2 η.1 K X := by
  obtain ⟨p, C, C0, hU⟩ := U_bounds P Θ
  obtain ⟨Cm, Cm0, hm⟩ := fam_means P Θ
  refine ⟨p + 2, 4 * C + 4 * C + 2, by positivity, fun ι _ _ η K X lam A h0 hK h1 h2 h3 hA => ?_⟩
  obtain ⟨g, mb⟩ := hU η K hK
  have a1 := avg_close (f := fun i => U L s s1 s2 η.1 K ((X i).1, lam * (X i).2) - U L s s1 s2 η.1 K (X i))
    (g := fun i => (lam - 1) * fam L s s1 s2 4 η.1 K (X i)) (a := C * |lam - 1| ^ 2) (k := fun i => w s (X i) ^ (p + 2))
    fun i => by
      have v : |(X i).2| ≤ w s (X i) := by unfold w; linarith [abs_nonneg (s (X i).1)]
      have w1 := (w0 s (X i)).le
      have e : (((X i).1, lam * (X i).2) : Z) - X i = (lam - 1) • ((0, (X i).2) : Z) := by ext <;> simp; ring
      have n : ‖(((X i).1, lam * (X i).2) : Z) - X i‖ ≤ |lam - 1| * w s (X i) := by
        rw [e, norm_smul, norm_eq_abs]
        gcongr
        rw [Prod.norm_def]; exact max_le (by simpa using w1) v
      have t := g.taylor P (n.trans (mul_le_of_le_one_left w1 h3))
      rw [e, _root_.map_smul, smul_eq_mul, ← e] at t
      refine t.trans ?_
      calc _ ≤ C * w s (X i) ^ p * (|lam - 1| * w s (X i)) ^ 2 := by gcongr
        _ = _ := by ring
  rw [avg_sub, avg_mul] at a1
  have eV : (avg fun i => V L s s1 s2 η.1 K (X i)) = (avg fun i => U L s s1 s2 η.1 K (X i)) -
      m L s s1 s2 η.1 K / 2 * tt X := by
    unfold V
    rw [avg_sub, avg_mul, avg_sub, avg_const, tt]
  rw [eV]
  have fl4 : (avg fun i => fam L s s1 s2 4 η.1 K (X i)) = fl L s s1 s2 4 η.1 K 0 X + m L s s1 s2 η.1 K := by
    have := (hm η K h0 hK).2.2.2.2.1
    unfold fl; rw [this]; simp
  rw [fl4] at a1
  obtain ⟨b, hb⟩ : ∃ b, b = fl L s s1 s2 4 η.1 K 0 X := ⟨_, rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = m L s s1 s2 η.1 K := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = tt X := ⟨_, rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = Phi L s s1 s2 η.1 K X := ⟨_, rfl⟩
  have ph : t ^ 2 + b ^ 2 ≤ φ := by
    rw [hφ, Phi, ← ht, ← hb]
    have := h0.le
    have : 0 ≤ ∑ k ∈ range K, η.1 * ∑ i, fl L s s1 s2 i η.1 (K - 1 - k) k X ^ 2 := by positivity
    linarith
  rw [← hb, ← hμ] at a1
  rw [← hμ] at mb
  rw [← ht] at h1 h2
  rw [← hμ, ← ht, ← hφ]
  have A0 : 0 ≤ A := (avg_nonneg fun i => pow_nonneg (w0 s _).le _).trans hA
  obtain ⟨u, hu⟩ : ∃ u, u = avg fun i => U L s s1 s2 η.1 K (X i) := ⟨_, rfl⟩
  obtain ⟨u', hu'⟩ : ∃ u, u = avg fun i => U L s s1 s2 η.1 K ((X i).1, lam * (X i).2) := ⟨_, rfl⟩
  rw [← hu, ← hu'] at a1 ⊢
  have dec : u' - (u - μ / 2 * t) = (u' - u - (lam - 1) * (b + μ)) + (lam - 1) * b + μ * (lam - 1 + t / 2) := by ring
  rw [dec]
  have t2 : t ^ 2 ≤ φ := by linarith [sq_nonneg b]
  have φ0 : 0 ≤ φ := (sq_nonneg t).trans t2
  have r1 : |u' - u - (lam - 1) * (b + μ)| ≤ 4 * C * A * φ := a1.trans (by
    have av : 0 ≤ avg fun i => w s (X i) ^ (p + 2) := avg_nonneg fun i => pow_nonneg (w0 s _).le _
    calc _ ≤ C * (2 * |t|) ^ 2 * A := by gcongr
      _ = 4 * C * A * t ^ 2 := by rw [mul_pow, sq_abs]; ring
      _ ≤ _ := by gcongr)
  have r2 : |(lam - 1) * b| ≤ 2 * φ := by
    rw [abs_mul]
    calc _ ≤ 2 * |t| * |b| := by gcongr
      _ ≤ |t| ^ 2 + |b| ^ 2 := by nlinarith [sq_nonneg (|t| - |b|)]
      _ ≤ _ := by rw [sq_abs, sq_abs]; linarith
  have r3 : |μ * (lam - 1 + t / 2)| ≤ 4 * C * φ := by
    rw [abs_mul]
    calc _ ≤ C * (4 * t ^ 2) := by gcongr
      _ ≤ C * (4 * φ) := by gcongr
      _ = _ := by ring
  calc _ ≤ 4 * C * A * φ + 2 * φ + 4 * C * φ := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add r1 r2)) r3)
    _ ≤ _ := by
      have : 0 ≤ C * A * φ := by positivity
      have : 0 ≤ A * φ := by positivity
      have : 0 ≤ C * φ := by positivity
      nlinarith

end RTS.Expansion
