import RTS.Optimality.FrictionMatrix.BernsteinSmoothing

/-!
# Families of functions over a unit of time (paper: `lem:friction-matrix`)

* `keep_fam`: over a bounded time the size of a family grows at most by a factor that does not depend on the step.
* `bern_fam`: after `n` steps of size `1 / n` the first derivatives are bounded by the size `A₀` of the family, up to `A / √n`, where `A` is the size
  of the derivatives at the start.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.FricTime

open FricDefs FricLight FricCoef FricChain FricJet FricOne FricLam FricBern StepExpansion CurveTaylor

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  {U : E → ℝ} {s : E → E} {Q : E → F →L[ℝ] E} {R : E → E →L[ℝ] F} {S : ℕ → ℝ} {α ζ₀ : ℝ} {V : E × E → ℝ} {κ K c θ₀ h₀ : ℝ}
  {ι : Type} [Fintype ι] {N : ι → ι → ℝ → E × E → F → ℝ}

theorem iter_sc (D : Data U s Q R S α ζ₀) (H : Energy s Q V κ K c θ₀ h₀) (hN : ∀ i j, Sm (N i j)) {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1)
    {Y : ι → E × E → ℝ} (hY : ∀ i, SC V (Y i)) (m : ℕ) : ∀ i, SC V ((Tn s Q N h)^[m] Y i) := by
  induction m with
  | zero => exact hY
  | succ m ih => rw [Function.iterate_succ_apply']; exact Tn_sc D H h0 h1 hN ih

/-- **Bounded times.** -/
theorem keep_fam (D : Data U s Q R S α ζ₀) (H : Energy s Q V κ K c θ₀ h₀) (hN : ∀ i j, Sm (N i j)) {θ : ℝ} (t0 : 0 < θ) (t1 : 2 * θ ≤ θ₀) (L : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ h, 0 < h → h ≤ h₀ → ∀ m : ℕ, m * h ≤ L → ∀ Y : ι → E × E → ℝ, (∀ i, SC V (Y i)) → ∀ A, 0 ≤ A →
      (∀ i z, |Y i z| ≤ A * exp (θ * V z)) → ∀ i z, |(Tn s Q N h)^[m] Y i z| ≤ C * A * exp (θ * V z) := by
  obtain ⟨C₁, C₁0, step⟩ := keep_step D H hN
  obtain ⟨G, G0, gr⟩ := grow H C₁0 (by positivity : 0 < 2 * θ) t1
  obtain ⟨W, hW⟩ : ∃ W, W = Fintype.card ι * exp (G * L) := ⟨_, rfl⟩
  have W0 : 0 ≤ W := by rw [hW]; positivity
  refine ⟨√W, sqrt_nonneg _, fun h h0 hh m hm Y hY A A0 hA i z => ?_⟩
  have h1 := hh.trans H.h1
  have sq : ∀ z, exp (2 * θ * V z) = exp (θ * V z) ^ 2 := fun z => by rw [← exp_nat_mul]; congr 1; push_cast; ring
  have g := gr h h0 hh (fun m z => ∑ i, (Tn s Q N h)^[m] Y i z ^ 2) m (Fintype.card ι * A ^ 2) (by positivity)
    (fun m z => sum_nonneg fun _ _ => sq_nonneg _)
    (fun m _ z => by
      simp only [Function.iterate_succ_apply']
      exact step h h0.le h1 _ (iter_sc D H hN h0.le h1 hY m) z)
    (fun z => by
      have one : ∀ i, Y i z ^ 2 ≤ A ^ 2 * exp (2 * θ * V z) := fun i => by
        rw [sq, ← mul_pow, ← sq_abs]; gcongr; exact hA i z
      refine (sum_le_sum fun i _ => one i).trans (le_of_eq ?_)
      rw [sum_const, card_univ, nsmul_eq_mul]; ring) m le_rfl z
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  calc _ ≤ ∑ i, (Tn s Q N h)^[m] Y i z ^ 2 := single_le_sum (f := fun i => (Tn s Q N h)^[m] Y i z ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
    _ ≤ Fintype.card ι * A ^ 2 * exp (G * (m * h)) * exp (2 * θ * V z) := g
    _ ≤ Fintype.card ι * A ^ 2 * exp (G * L) * exp (2 * θ * V z) := by gcongr
    _ = _ := by rw [mul_pow, mul_pow, sq_sqrt W0, hW, sq]; ring

theorem Lm_up {h p q P : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (hp : |p| ≤ P) (hq : |q| ≤ P) : Lm h p q ≤ 20 * h * P ^ 2 := by
  have a1 : p ^ 2 ≤ P ^ 2 := by rw [← sq_abs]; gcongr
  have a2 : q ^ 2 ≤ P ^ 2 := by rw [← sq_abs]; gcongr
  have a3 : -(p * q) ≤ P ^ 2 := by nlinarith [sq_nonneg (p + q)]
  have b1 : h ^ 2 ≤ h := by nlinarith
  have b2 : h ^ 3 ≤ h := by nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
  have P0 : 0 ≤ P ^ 2 := sq_nonneg P
  have c1 : 17 * h * q ^ 2 ≤ 17 * h * P ^ 2 := by gcongr
  have c2 : 2 * h ^ 2 * -(p * q) ≤ 2 * h * P ^ 2 := by
    calc _ ≤ 2 * h ^ 2 * P ^ 2 := by gcongr
      _ ≤ _ := by gcongr
  have c3 : h ^ 3 * p ^ 2 ≤ h * P ^ 2 := by gcongr
  have c4 : 0 ≤ h * P ^ 2 := by positivity
  rw [Lm_eq]; linarith

/-- **Smoothing in one unit of time.** -/
theorem bern_fam (D : Data U s Q R S α ζ₀) (H : Energy s Q V κ K c θ₀ h₀) (hN : ∀ i j, Sm (N i j)) {θ : ℝ} (t0 : 0 < θ) (t1 : 2 * θ ≤ θ₀) :
    ∃ C, 0 ≤ C ∧ ∀ n : ℕ, 0 < n → 1 / (n : ℝ) ≤ h₀ → ∀ Y : ι → E × E → ℝ, (∀ i, SC V (Y i)) → ∀ A₀ A, 0 ≤ A₀ → 0 ≤ A →
      (∀ i z, |Y i z| ≤ A₀ * exp (θ * V z)) → (∀ i κ z, |dir (bs κ) (Y i) z| ≤ A * exp (θ * V z)) →
      ∀ p z, |jet bs ((Tn s Q N (1 / n))^[n] Y) p z| ≤ C * (A₀ + A / √n) * exp (θ * V z) := by
  obtain ⟨M, M1, C₁, C₁0, step⟩ := bern_step D H hN
  obtain ⟨G, G0, gr⟩ := grow H C₁0 (by positivity : 0 < 2 * θ) t1
  have M0 : 0 ≤ M := zero_le_one.trans M1
  obtain ⟨W, hW⟩ : ∃ W, W = M * Fintype.card ι + 20 * Fintype.card (ι × Fin (Module.finrank ℝ E)) := ⟨_, rfl⟩
  have W0 : 0 ≤ W := by rw [hW]; positivity
  refine ⟨√(16 * W * exp G), sqrt_nonneg _, fun n n0 hn Y hY A₀ A A₀0 A0 hA₀ hA p z => ?_⟩
  have n0' : (0 : ℝ) < n := by exact_mod_cast n0
  obtain ⟨h, hh⟩ : ∃ h, h = 1 / (n : ℝ) := ⟨_, rfl⟩
  have h0 : 0 < h := by rw [hh]; positivity
  have nh : n * h = 1 := by rw [hh]; field_simp
  rw [← hh] at hn ⊢
  have h1 := hn.trans H.h1
  have sq : ∀ z, exp (2 * θ * V z) = exp (θ * V z) ^ 2 := fun z => by rw [← exp_nat_mul]; congr 1; push_cast; ring
  have tm : ∀ m : ℕ, 0 ≤ (m + 1 : ℝ) * h := fun m => by positivity
  have Pn : ∀ (t : ℝ), 0 ≤ t → ∀ (Y : ι → E × E → ℝ) z, 0 ≤ Ps M t Y z := fun t ht Y z =>
    add_nonneg (mul_nonneg M0 (sum_nonneg fun _ _ => sq_nonneg _)) (sum_nonneg fun _ _ => le_trans (by positivity) (Lm_low ht _ _))
  have B2 : A₀ ^ 2 + h * A ^ 2 ≤ (A₀ + A / √n) ^ 2 := by
    have e : (A / √n) ^ 2 = h * A ^ 2 := by rw [div_pow, sq_sqrt n0'.le, hh]; ring
    have : 0 ≤ A₀ * (A / √n) := by positivity
    rw [← e]; linarith
  have g := gr h h0 hn (fun m z => Ps M ((m + 1) * h) ((Tn s Q N h)^[m] Y) z) n (W * (A₀ + A / √n) ^ 2) (by positivity)
    (fun m z => Pn _ (tm m) _ z)
    (fun m hm z => by
      have e : ((m + 1 : ℕ) + 1 : ℝ) * h = (m + 1) * h + h := by push_cast; ring
      have m1 : (m + 1 : ℝ) * h ≤ 1 := by
        have : (m + 1 : ℝ) ≤ n := by exact_mod_cast hm
        calc _ ≤ n * h := by gcongr
          _ = 1 := nh
      simp only [Function.iterate_succ_apply', e]
      exact step h ((m + 1) * h) h0 h1 (by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) h0.le]) (by linarith) _
        (iter_sc D H hN h0.le h1 hY m) z)
    (fun z => by
      have a1 : ∀ i, Y i z ^ 2 ≤ A₀ ^ 2 * exp (2 * θ * V z) := fun i => by
        rw [sq, ← mul_pow, ← sq_abs]; gcongr; exact hA₀ i z
      have a2 : ∀ j : ι × Fin (Module.finrank ℝ E), Lm h (dir (bs (.inl j.2)) (Y j.1) z) (dir (bs (.inr j.2)) (Y j.1) z) ≤
          20 * h * A ^ 2 * exp (2 * θ * V z) := fun j => (Lm_up h0.le h1 (hA _ _ z) (hA _ _ z)).trans (le_of_eq (by rw [sq]; ring))
      have b1 := sum_le_sum fun i (_ : i ∈ univ) => a1 i
      have b2 := sum_le_sum fun j (_ : j ∈ univ) => a2 j
      rw [sum_const, card_univ, nsmul_eq_mul] at b1 b2
      have e0 : ((0 : ℕ) + 1 : ℝ) * h = h := by simp
      simp only [e0, Function.iterate_zero, id_eq]
      have x0 := exp_pos (2 * θ * V z)
      calc Ps M h Y z ≤ M * (Fintype.card ι * (A₀ ^ 2 * exp (2 * θ * V z))) +
            Fintype.card (ι × Fin (Module.finrank ℝ E)) * (20 * h * A ^ 2 * exp (2 * θ * V z)) := by
            unfold Ps; gcongr
        _ = (M * Fintype.card ι * A₀ ^ 2 + 20 * Fintype.card (ι × Fin (Module.finrank ℝ E)) * (h * A ^ 2)) * exp (2 * θ * V z) := by ring
        _ ≤ W * (A₀ ^ 2 + h * A ^ 2) * exp (2 * θ * V z) := by
            gcongr
            rw [hW]
            have c1 : 0 ≤ M * Fintype.card ι * (h * A ^ 2) := by positivity
            have c2 : 0 ≤ 20 * (Fintype.card (ι × Fin (Module.finrank ℝ E)) : ℝ) * A₀ ^ 2 := by positivity
            linarith
        _ ≤ _ := by gcongr) n le_rfl z
  obtain ⟨u, hu⟩ : ∃ u, u = (Tn s Q N h)^[n] Y := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = (n + 1 : ℝ) * h := ⟨_, rfl⟩
  have t1 : 1 ≤ t := by rw [ht, add_mul, nh]; linarith
  have t0 : 0 ≤ t := zero_le_one.trans t1
  rw [← hu]
  simp only [← hu, ← ht] at g
  have s1 : 0 ≤ ∑ i, u i z ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have s2 : ∀ j : ι × Fin (Module.finrank ℝ E), 0 ≤ Lm t (dir (bs (.inl j.2)) (u j.1) z) (dir (bs (.inr j.2)) (u j.1) z) := fun j =>
    le_trans (by positivity) (Lm_low t0 _ _)
  have s3 := sum_nonneg fun j (_ : j ∈ univ) => s2 j
  have low : jet bs u p z ^ 2 ≤ 16 * Ps M t u z := by
    rcases p with i | ⟨i, a | a⟩
    · have a1 := single_le_sum (f := fun i => u i z ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
      have a2 := mul_le_mul_of_nonneg_right M1 s1
      change u i z ^ 2 ≤ _
      unfold Ps
      linarith
    all_goals
      have a1 := single_le_sum (f := fun j : ι × Fin (Module.finrank ℝ E) => Lm t (dir (bs (.inl j.2)) (u j.1) z) (dir (bs (.inr j.2)) (u j.1) z))
        (fun j _ => s2 j) (mem_univ (i, a))
      have a2 := mul_nonneg M0 s1
      have a3 := Lm_low t0 (dir (bs (.inl a)) (u i) z) (dir (bs (.inr a)) (u i) z)
      have a4 : 1 ≤ t ^ 3 := one_le_pow₀ t1
      have a5 := mul_le_mul_of_nonneg_right a4 (sq_nonneg (dir (bs (.inl a)) (u i) z))
      have a6 := mul_le_mul_of_nonneg_right t1 (sq_nonneg (dir (bs (.inr a)) (u i) z))
      have a7 := sq_nonneg (dir (bs (.inl a)) (u i) z)
      have a8 := sq_nonneg (dir (bs (.inr a)) (u i) z)
      simp only [jet]
      unfold Ps
      linarith
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  calc _ ≤ 16 * (W * (A₀ + A / √n) ^ 2 * exp (G * (n * h)) * exp (2 * θ * V z)) := low.trans (by gcongr)
    _ = _ := by rw [mul_pow, mul_pow, sq_sqrt (by positivity), nh, mul_one, sq]; ring

end RTS.FricTime
