import RTS.LargeData.AllTimes.DiscountedBrownianSums
import RTS.LargeData.AllTimes.ReferenceForgetsStart
/-!
# The Langevin equation and the reference chain along one path, with the contraction (paper: `thm:long-langevin`)

Let `Y` be the solution of the Langevin equation at the time `n h`, `w` the state of the reference chain and `A = An γ h w n` the discounted sum
of the leading parts of the differences in the earlier steps, a linear function of the increments of the path. The step from `n` to `n + 1`
changes `Y - w - A` in this way: two copies of the reference chain with the starts `Y - A` and `w` come closer by a factor `1 - rt h`, and the
remainder is at most `h` times the size of `A` and `h²` times the size of the state (`one_diff`, `sol_diff`). No probability is used here.
-/
open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal

namespace RTS.LngPath
open GelOde GelRef GelBm GelPath GelErr NearFlow LngTwo LngDisc
open GrowRuns (run)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {s : E → E} {m M γ β ε h : ℝ}

/-- The leading part of the difference in one step, as a linear function of the integral `S` of the increments and of the increment `Q`. -/
noncomputable def lin (γ h : ℝ) (S Q : E) : E × E :=
  (√(2 * γ) • S - (h / 2 * √(1 - exp (-(2 * γ * h))) * (√h)⁻¹) • Q,
    ((√(2 * γ) * √h - √(1 - exp (-(2 * γ * h)))) * (√h)⁻¹) • Q - (γ * √(2 * γ)) • S)

/-- **The size of the leading part.** -/
theorem lin_le (g0 : 0 ≤ γ) (h0 : 0 < h) (S Q : E) : ‖lin γ h S Q‖ ≤ (1 + γ) * √(2 * γ) * (‖S‖ + h * ‖Q‖) := by
  have q0 : 0 < √h := sqrt_pos.mpr h0
  obtain ⟨c, hc⟩ : ∃ c, c = √(2 * γ) := ⟨_, rfl⟩
  obtain ⟨al, ha⟩ : ∃ al, al = √(1 - exp (-(2 * γ * h))) := ⟨_, rfl⟩
  have c0 : 0 ≤ c := hc ▸ sqrt_nonneg _
  have al0 : 0 ≤ al := ha ▸ sqrt_nonneg _
  have t0 : 0 ≤ 2 * γ * h := by positivity
  have cq : c * √h = √(2 * γ * h) := by rw [hc, ← sqrt_mul (by positivity)]
  have al1 : al ≤ c * √h := by
    rw [ha, cq]; exact sqrt_le_sqrt (by linarith [add_one_le_exp (-(2 * γ * h))])
  have d := GelVel.root_diff t0
  rw [← cq, ← ha] at d
  have d1 : c * √h - al ≤ c * γ * h * √h := by
    refine le_of_sq_le_sq (d.trans (le_of_eq ?_)) (by positivity)
    have c2 : c ^ 2 = 2 * γ := by rw [hc, sq_sqrt (by positivity)]
    have h2 : √h ^ 2 = h := sq_sqrt h0.le
    calc (2 * γ * h) ^ 3 / 4 = (2 * γ) * γ ^ 2 * h ^ 2 * h := by ring
      _ = (c * γ * h * √h) ^ 2 := by rw [mul_pow, h2, mul_pow, mul_pow, c2]
  have S0 := norm_nonneg S
  have L0 := norm_nonneg Q
  have u1 : ‖(h / 2 * al * (√h)⁻¹) • Q‖ ≤ h / 2 * c * ‖Q‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_right ?_ L0
    rw [← div_eq_mul_inv, div_le_iff₀ q0]
    nlinarith [mul_le_mul_of_nonneg_left al1 (by positivity : 0 ≤ h / 2)]
  have u2 : ‖((c * √h - al) * (√h)⁻¹) • Q‖ ≤ c * γ * h * ‖Q‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith) (by positivity))]
    refine mul_le_mul_of_nonneg_right ?_ L0
    rw [← div_eq_mul_inv, div_le_iff₀ q0]; exact d1
  have u3 : ‖c • S‖ = c * ‖S‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg c0]
  have u4 : ‖(γ * c) • S‖ = γ * c * ‖S‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have p1 : 0 ≤ c * ‖S‖ := by positivity
  have p2 : 0 ≤ c * (h * ‖Q‖) := by positivity
  rw [lin, ← hc, ← ha]
  refine max_le ?_ ?_
  · refine (norm_sub_le _ _).trans ?_
    rw [u3]
    nlinarith [mul_nonneg g0 p1, mul_nonneg g0 p2]
  · refine (norm_sub_le _ _).trans ?_
    rw [u4]
    nlinarith

theorem lin_sq (g0 : 0 ≤ γ) (h0 : 0 < h) (S Q : E) : ‖lin γ h S Q‖ ^ 2 ≤ 4 * γ * (1 + γ) ^ 2 * (‖S‖ ^ 2 + h ^ 2 * ‖Q‖ ^ 2) := by
  have c2 : √(2 * γ) ^ 2 = 2 * γ := sq_sqrt (by positivity)
  calc _ ≤ ((1 + γ) * √(2 * γ) * (‖S‖ + h * ‖Q‖)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (lin_le g0 h0 S Q) 2
    _ = 2 * γ * (1 + γ) ^ 2 * (‖S‖ + h * ‖Q‖) ^ 2 := by rw [mul_pow, mul_pow, c2]; ring
    _ ≤ 2 * γ * (1 + γ) ^ 2 * (2 * (‖S‖ ^ 2 + h ^ 2 * ‖Q‖ ^ 2)) := by gcongr; nlinarith [sq_nonneg (‖S‖ - h * ‖Q‖)]
    _ = _ := by ring

/-- The discounted sum of the leading parts of the first `n` steps, with the factor `1 - h` for each later step. -/
noncomputable def An (γ h : ℝ) (w : ℝ → E) (n : ℕ) : E × E :=
  lin γ h (dis (1 - h) (fun j : ℕ => ic w h (j * h)) n) (dis (1 - h) (fun j : ℕ => w (j * h + h) - w (j * h)) n)

theorem An_zero (w : ℝ → E) : An γ h w 0 = 0 := by simp [An, lin, dis]

theorem An_succ (w : ℝ → E) (n : ℕ) : An γ h w (n + 1) = (1 - h) • An γ h w n + (Nn γ h w (n + 1) - Nn γ h w n) := by
  have dS : Sn w h (n + 1) = Sn w h n + ic w h (n * h) := Finset.sum_range_succ _ _
  have dL : Ln w h (n + 1) = Ln w h n + (w (n * h + h) - w (n * h)) := Finset.sum_range_succ _ _
  obtain ⟨S, hS⟩ : ∃ S, S = dis (1 - h) (fun j : ℕ => ic w h (j * h)) n := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = dis (1 - h) (fun j : ℕ => w (j * h + h) - w (j * h)) n := ⟨_, rfl⟩
  obtain ⟨I, hI⟩ : ∃ I, I = ic w h (n * h) := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = w (n * h + h) - w (n * h) := ⟨_, rfl⟩
  have e : An γ h w (n + 1) = lin γ h ((1 - h) • S + I) ((1 - h) • Q + K) := by rw [hS, hQ, hI, hK]; rfl
  have e' : An γ h w n = lin γ h S Q := by rw [hS, hQ]; rfl
  rw [e, e', Nn, Nn, dS, dL, ← hI, ← hK, lin, lin]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub]; module
  · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub]; module

/-! ### The quadratic form -/

theorem nf_ge (b0 : 0 < β) (e2 : ε ^ 2 ≤ β / 2) (X V : E) : min β 1 / 8 * (‖X‖ ^ 2 + ‖V‖ ^ 2) ≤ nf β ε X V := by
  have := LngForm.phi_ge b0 e2 le_rfl X V 0
  simp only [LngForm.phi, zero_div, zero_mul, add_zero] at this
  exact this

theorem nf_nonneg (b0 : 0 < β) (e2 : ε ^ 2 ≤ β / 2) (X V : E) : 0 ≤ nf β ε X V :=
  le_trans (by have := lt_min b0 one_pos; positivity) (nf_ge b0 e2 X V)

/-- The quadratic form of a sum. -/
theorem nf_add (b0 : 0 < β) (e2 : ε ^ 2 ≤ β / 2) {θ : ℝ} (t0 : 0 < θ) (X V X' V' : E) :
    nf β ε (X + X') (V + V') ≤ (1 + θ) * nf β ε X V + (1 + 1 / θ) * nf β ε X' V' := by
  have k := nf_nonneg b0 e2 (θ • X - X') (θ • V - V')
  obtain ⟨b, hb⟩ : ∃ b, b = β * ⟪X, X'⟫ + ⟪V, V'⟫ + ε * (⟪X, V'⟫ + ⟪X', V⟫) := ⟨_, rfl⟩
  have e1 : nf β ε (θ • X - X') (θ • V - V') = θ ^ 2 * nf β ε X V + nf β ε X' V' - θ * b := by
    rw [hb, nf, nf, nf, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    rw [real_inner_comm X X', real_inner_comm V V']; ring
  have e3 : nf β ε (X + X') (V + V') = nf β ε X V + nf β ε X' V' + b := by
    rw [hb, nf, nf, nf, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right]
    rw [real_inner_comm X X', real_inner_comm V V']; ring
  rw [e1] at k
  have k2 : b ≤ θ * nf β ε X V + 1 / θ * nf β ε X' V' := by
    have : b = θ * b / θ := by field_simp
    rw [this, div_le_iff₀ t0]
    have : (θ * nf β ε X V + 1 / θ * nf β ε X' V') * θ = θ ^ 2 * nf β ε X V + nf β ε X' V' := by field_simp
    rw [this]; linarith
  rw [e3]; linarith

variable [FiniteDimensional ℝ E]

/-- One step of the reference chain changes a difference only a little. -/
theorem near_id (H : Fld s M) (g0 : 0 ≤ γ) (h0 : 0 ≤ h) (h1 : h ≤ 1) (w w' : E × E) (ζ : E) :
    ‖ref s γ h w ζ - ref s γ h w' ζ - (w - w')‖ ≤ h * pc M γ * ‖w - w'‖ :=
  (second H g0 h0 h1 w w' ζ ⟨by linarith, le_rfl⟩).2

/-- **One step of the difference without its leading part.** -/
theorem one_diff (H : Fld s M) (conv : ∀ x y, ‖s x - s y + ((M + m) / 2) • (x - y)‖ ≤ (M - m) / 2 * ‖x - y‖) (hβ : β = (M + m) / 2 + ε * γ)
    (m0 : 0 < m) (mM : m ≤ M) (ε0 : 0 < ε) (ε1 : ε ≤ γ / 2) (hc : (M - m) ^ 2 ≤ 8 * ((γ - ε) * (ε * m))) (h0 : 0 < h) (hh : h ≤ hr m M γ ε)
    {Y Y' A w N : E × E} {ζ : E} {R : ℝ} (hR : ‖Y' - ref s γ h Y ζ - N‖ ≤ R) :
    nf β ε (Y' - ref s γ h w ζ - ((1 - h) • A + N)).1 (Y' - ref s γ h w ζ - ((1 - h) • A + N)).2 ≤
      (1 - rt m M γ ε * h / 2) * nf β ε (Y - w - A).1 (Y - w - A).2 +
        12 * (β + 1) / (rt m M γ ε * h) * ((h * (pc M γ + 1) * ‖A‖) ^ 2 + R ^ 2) := by
  obtain ⟨-, -, -, r1, rt0, rt1⟩ := consts m0 mM ε0 ε1
  have M0 : 0 < M := by linarith
  have g0 : 0 < γ := by linarith
  have h1 := hh.trans r1
  have b0 : 0 < β := by rw [hβ]; positivity
  have e2 : ε ^ 2 ≤ β / 2 := by
    rw [hβ]
    have : ε * (2 * ε) ≤ ε * γ := mul_le_mul_of_nonneg_left (by linarith) ε0.le
    nlinarith
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = rt m M γ ε * h / 2 := ⟨_, rfl⟩
  have t0 : 0 < θ := by rw [hθ]; positivity
  have t1 : 2 * θ ≤ 1 := by rw [hθ]; nlinarith
  obtain ⟨F, hF⟩ : ∃ F, F = ref s γ h (Y - A) ζ - ref s γ h w ζ := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = (Y' - ref s γ h Y ζ - N) + (ref s γ h Y ζ - ref s γ h (Y - A) ζ - A) + h • A := ⟨_, rfl⟩
  have split : Y' - ref s γ h w ζ - ((1 - h) • A + N) = F + e := by rw [hF, he]; module
  have n1 := near_id H g0.le h0.le h1 Y (Y - A) ζ
  rw [sub_sub_cancel] at n1
  have pc0 : 0 ≤ pc M γ := by unfold pc; positivity
  have ne : ‖e‖ ≤ h * (pc M γ + 1) * ‖A‖ + R := by
    rw [he]
    refine norm_add₃_le.trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos h0]
    linarith
  have ne2 : ‖e‖ ^ 2 ≤ 2 * ((h * (pc M γ + 1) * ‖A‖) ^ 2 + R ^ 2) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) ne 2).trans ?_
    nlinarith [sq_nonneg (h * (pc M γ + 1) * ‖A‖ - R)]
  have a1 := two_step H conv hβ m0 mM ε0 ε1 hc h0 hh (Y - A) w ζ
  have a2 := nf_le ε0.le e2 e.1 e.2
  have n3 : ‖e.1‖ ^ 2 ≤ ‖e‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le e) 2
  have n4 : ‖e.2‖ ^ 2 ≤ ‖e‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le e) 2
  have a3 := nf_add b0 e2 t0 F.1 F.2 e.1 e.2
  have g1 : (Y - A).1 - w.1 = (Y - w - A).1 := by simp only [Prod.fst_sub]; abel
  have g2 : (Y - A).2 - w.2 = (Y - w - A).2 := by simp only [Prod.snd_sub]; abel
  have f1 : (ref s γ h (Y - A) ζ).1 - (ref s γ h w ζ).1 = F.1 := by rw [hF]; rfl
  have f2 : (ref s γ h (Y - A) ζ).2 - (ref s γ h w ζ).2 = F.2 := by rw [hF]; rfl
  rw [g1, g2, f1, f2] at a1
  have p0 := nf_nonneg b0 e2 (Y - w - A).1 (Y - w - A).2
  obtain ⟨G, hG⟩ : ∃ G, G = nf β ε (Y - w - A).1 (Y - w - A).2 := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = (h * (pc M γ + 1) * ‖A‖) ^ 2 + R ^ 2 := ⟨_, rfl⟩
  have K0 : 0 ≤ K := by rw [hK]; positivity
  rw [← hG] at a1 p0 ⊢
  rw [← hK] at ne2 ⊢
  have rh : rt m M γ ε * h = 2 * θ := by rw [hθ]; ring
  have rh' : rt m M γ ε * h / 2 = θ := hθ.symm
  rw [rh] at a1 ⊢
  rw [split]
  change nf β ε (F.1 + e.1) (F.2 + e.2) ≤ _
  have q1 : (1 + θ) * nf β ε F.1 F.2 ≤ (1 - θ) * G := by
    calc _ ≤ (1 + θ) * ((1 - 2 * θ) * G) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg θ) p0]
  have q2 : (1 + 1 / θ) * nf β ε e.1 e.2 ≤ 12 * (β + 1) / (2 * θ) * K := by
    have b1 : nf β ε e.1 e.2 ≤ 4 * (β + 1) * K := by nlinarith
    have b2 : 1 + 1 / θ ≤ 3 / (2 * θ) := by
      rw [show 1 + 1 / θ = (2 * θ + 2) / (2 * θ) by field_simp]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    calc _ ≤ 3 / (2 * θ) * (4 * (β + 1) * K) := mul_le_mul b2 b1 (nf_nonneg b0 e2 _ _) (by positivity)
      _ = _ := by ring
  have e4 : 2 * θ / 2 = θ := by ring
  rw [e4]
  linarith

/-- **The solution of the Langevin equation and one step of the reference chain.** -/
theorem sol_diff (H : Fld s M) (conv : ∀ x y, ‖s x - s y + ((M + m) / 2) • (x - y)‖ ≤ (M - m) / 2 * ‖x - y‖) (hβ : β = (M + m) / 2 + ε * γ)
    (m0 : 0 < m) (mM : m ≤ M) (ε0 : 0 < ε) (ε1 : ε ≤ γ / 2) (hc : (M - m) ^ 2 ≤ 8 * ((γ - ε) * (ε * m))) (h0 : 0 < h) (hh : h ≤ hr m M γ ε)
    {w x v : ℝ → E} (S : Sol s γ √(2 * γ) w x v) (cw : Continuous w) (n : ℕ) (z : E × E) :
    nf β ε ((x (n * h + h), v (n * h + h)) - ref s γ h z (nz h w n) - An γ h w (n + 1)).1
        ((x (n * h + h), v (n * h + h)) - ref s γ h z (nz h w n) - An γ h w (n + 1)).2 ≤
      (1 - rt m M γ ε * h / 2) * nf β ε ((x (n * h), v (n * h)) - z - An γ h w n).1 ((x (n * h), v (n * h)) - z - An γ h w n).2 +
        12 * (β + 1) / (rt m M γ ε * h) * ((h * (pc M γ + 1) * ‖An γ h w n‖) ^ 2 +
          (dk M γ * h * (h * (‖v (n * h)‖ + ‖s (x (n * h))‖ + ‖nz h w n‖) + ib w h (n * h))) ^ 2) := by
  have h1 := hh.trans (min_le_left _ _)
  have g0 : 0 ≤ γ := by linarith
  have a := diff_step H g0 h0 h1 S cw n (x (n * h), v (n * h))
  have e : ((x (n * h + h), v (n * h + h)) - ref s γ h (x (n * h), v (n * h)) (nz h w n) - Nn γ h w (n + 1)) -
      ((x (n * h), v (n * h)) - (x (n * h), v (n * h)) - Nn γ h w n) =
        (x (n * h + h), v (n * h + h)) - ref s γ h (x (n * h), v (n * h)) (nz h w n) - (Nn γ h w (n + 1) - Nn γ h w n) := by abel
  rw [e, sub_self, norm_zero, zero_add] at a
  rw [An_succ]
  exact one_diff H conv hβ m0 mM ε0 ε1 hc h0 hh a

end RTS.LngPath
