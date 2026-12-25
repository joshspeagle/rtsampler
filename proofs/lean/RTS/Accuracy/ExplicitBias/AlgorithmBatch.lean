import RTS.Accuracy.ExplicitBias.StepAgainstTarget
import RTS.Accuracy.Contraction.PositionDependentErrors

/-!
# The batch of the algorithm (paper: `thm:explicit-bias`, `alg:directional`)

`four` bounds the fourth moment of a sum of independent errors of mean zero, and `btc` shows that the batch of the algorithm satisfies the
conditions `Btc` of the local error with `η² = n₄² / (2 (N - 1))`. Here `n₄⁴` bounds the mean fourth power of the error of a datum and the
batch has two halves of `N` draws.
-/

open Finset Real MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace RTS.NearBatch

open AlgoTwo BatchVar CutSharp RateCut RateBatch RateAlgo NearOp NearStep

section moments

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι J : Type*} [Fintype ι] [Fintype J] [DecidableEq J] {w : ι → ℝ} {ζ : ι → E}

/-- The mean of the sum of the draws in `S` against a fixed vector. -/
theorem lin0 (w1 : ∑ i, w i = 1) (hζ : ∑ i, w i • ζ i = 0) (S : Finset J) (a : E) : Ex w (fun β : J → ι => ⟪a, ∑ j ∈ S, ζ (β j)⟫) = 0 := by
  simp only [inner_sum]
  rw [Ex_sum]
  refine sum_eq_zero fun j _ => ?_
  have := iso (J := J) w1 hζ j (fun _ => a) fun _ _ => rfl
  simpa only [real_inner_comm] using this

/-- **The second and the fourth moment of a sum of independent draws.** -/
theorem four (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hζ : ∑ i, w i • ζ i = 0) (S : Finset J) :
    Ex w (fun β : J → ι => ‖∑ j ∈ S, ζ (β j)‖ ^ 2) = #S * ∑ i, w i * ‖ζ i‖ ^ 2 ∧
      Ex w (fun β : J → ι => ‖∑ j ∈ S, ζ (β j)‖ ^ 4) ≤ 3 * #S ^ 2 * ∑ i, w i * ‖ζ i‖ ^ 4 := by
  obtain ⟨q₂, h2⟩ : ∃ q, q = ∑ i, w i * ‖ζ i‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨q₄, h4⟩ : ∃ q, q = ∑ i, w i * ‖ζ i‖ ^ 4 := ⟨_, rfl⟩
  have q20 : 0 ≤ q₂ := by rw [h2]; exact sum_nonneg fun i _ => mul_nonneg (w0 i) (sq_nonneg _)
  have q24 : q₂ ^ 2 ≤ q₄ := by
    rw [h2, h4]; refine (mean_sq w0 w1 _).trans (le_of_eq (sum_congr rfl fun i _ => by ring))
  rw [← h2, ← h4]
  induction S using Finset.induction_on with
  | empty => constructor <;> simp [Ex]
  | insert k S hk ih =>
    obtain ⟨i2, i4⟩ := ih
    obtain ⟨X, hX⟩ : ∃ X : (J → ι) → E, X = fun β => ∑ j ∈ S, ζ (β j) := ⟨_, rfl⟩
    have up : ∀ β x, ∑ j ∈ insert k S, ζ (Function.update β k x j) = ζ x + X β := fun β x => by
      rw [sum_insert hk, Function.update_self, hX]
      congr 1
      exact sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hk)]
    have z1 : ∀ a : E, ∑ i, w i * ⟪ζ i, a⟫ = 0 := fun a => by
      have : ⟪∑ i, w i • ζ i, a⟫ = 0 := by rw [hζ, inner_zero_left]
      rw [sum_inner] at this
      simpa only [real_inner_smul_left] using this
    have e2 : ∀ β, ∑ x, w x * ‖ζ x + X β‖ ^ 2 = ‖X β‖ ^ 2 + q₂ := fun β => by
      have : ∀ x, w x * ‖ζ x + X β‖ ^ 2 = w x * ‖ζ x‖ ^ 2 + 2 * (w x * ⟪ζ x, X β⟫) + w x * ‖X β‖ ^ 2 := fun x => by rw [norm_add_sq_real]; ring
      simp only [this, sum_add_distrib]
      rw [← mul_sum, z1, ← sum_mul, w1, h2]; ring
    obtain ⟨a, ha⟩ : ∃ a : E, a = ∑ x, (w x * ‖ζ x‖ ^ 2) • ζ x := ⟨_, rfl⟩
    have e4 : ∀ β, ∑ x, w x * ‖ζ x + X β‖ ^ 4 ≤ ‖X β‖ ^ 4 + 6 * q₂ * ‖X β‖ ^ 2 + q₄ + 4 * ⟪a, X β⟫ := fun β => by
      have pt : ∀ x, w x * ‖ζ x + X β‖ ^ 4 ≤ w x * ‖X β‖ ^ 4 + 6 * ‖X β‖ ^ 2 * (w x * ‖ζ x‖ ^ 2) + w x * ‖ζ x‖ ^ 4 +
          4 * ‖X β‖ ^ 2 * (w x * ⟪ζ x, X β⟫) + 4 * (w x * ‖ζ x‖ ^ 2 * ⟪ζ x, X β⟫) := fun x => by
        have c : ⟪ζ x, X β⟫ ^ 2 ≤ ‖ζ x‖ ^ 2 * ‖X β‖ ^ 2 := by
          rw [← mul_pow, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
        have e : ‖ζ x + X β‖ ^ 4 = (‖ζ x‖ ^ 2 + 2 * ⟪ζ x, X β⟫ + ‖X β‖ ^ 2) ^ 2 := by rw [← norm_add_sq_real]; ring
        rw [e]
        have := mul_le_mul_of_nonneg_left c (w0 x)
        nlinarith
      refine (sum_le_sum fun x _ => pt x).trans (le_of_eq ?_)
      simp only [sum_add_distrib]
      rw [← mul_sum, ← mul_sum, ← mul_sum, z1, ← sum_mul, w1, ← h2, ← h4, ha, sum_inner]
      simp only [real_inner_smul_left]
      ring
    have c1 : ((#(insert k S) : ℕ) : ℝ) = #S + 1 := by rw [card_insert_of_notMem hk]; push_cast; ring
    have n0 : (0 : ℝ) ≤ #S := Nat.cast_nonneg _
    have hX' : ∀ β, X β = ∑ j ∈ S, ζ (β j) := fun β => by rw [hX]
    simp only [← hX'] at i2 i4
    constructor
    · rw [← Ex_one w1 k]
      simp only [up, e2]
      rw [Ex_add, i2, Ex_const w1, c1]; ring
    · rw [← Ex_one w1 k]
      simp only [up]
      refine (Ex_mono w0 e4).trans ?_
      rw [Ex_add, Ex_add, Ex_add, Ex_mul, Ex_mul, Ex_const w1, i2]
      have := lin0 (J := J) w1 hζ S a
      simp only [← hX'] at this
      rw [this, c1]
      nlinarith [mul_le_mul_of_nonneg_left q24 n0]

/-- **The fourth moment of the error of the batch** with two halves. -/
theorem nb_four (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hζ : ∑ i, w i • ζ i = 0) (hN : 1 ≤ Fintype.card J) :
    ∑ b : (J → ι) × (J → ι), pp (pr w) b * ‖nv (av ζ) b‖ ^ 4 ≤ 3 / (2 * Fintype.card J) ^ 2 * ∑ i, w i * ‖ζ i‖ ^ 4 := by
  have N0 : (0 : ℝ) < Fintype.card J := by exact_mod_cast hN
  have f := (four (J := J ⊕ J) w0 w1 hζ univ).2
  have e : Ex w (fun β : J ⊕ J → ι => ‖∑ j, ζ (β j)‖ ^ 4) =
      (2 * Fintype.card J) ^ 4 * ∑ b : (J → ι) × (J → ι), pp (pr w) b * ‖nv (av ζ) b‖ ^ 4 := by
    rw [Ex, ← (Equiv.sumArrowEquivProdArrow J J ι).symm.sum_comp, mul_sum]
    refine sum_congr rfl fun b _ => ?_
    have h1 : pr w ((Equiv.sumArrowEquivProdArrow J J ι).symm b) = pp (pr w) b := by
      simp [pr, pp, Fintype.prod_sum_type, Equiv.sumArrowEquivProdArrow]
    have h2 : ∑ j, ζ ((Equiv.sumArrowEquivProdArrow J J ι).symm b j) = (2 * Fintype.card J : ℝ) • nv (av ζ) b := by
      rw [Fintype.sum_sum_type, nv, av, av, ← smul_add, smul_smul, smul_smul]
      have : (2 * Fintype.card J : ℝ) * (1 / 2) * (Fintype.card J : ℝ)⁻¹ = 1 := by field_simp
      rw [this, one_smul]; simp [Equiv.sumArrowEquivProdArrow]
    rw [h1, h2, norm_smul, mul_pow, norm_of_nonneg (by positivity)]; ring
  rw [e, card_univ, Fintype.card_sum] at f
  push_cast at f
  have p : (0 : ℝ) < (2 * Fintype.card J) ^ 4 := by positivity
  refine le_of_mul_le_mul_left (f.trans (le_of_eq ?_)) p
  field_simp; ring

variable [FiniteDimensional ℝ E]

/-- The trace of the estimate of a half. -/
theorem trc_Rb (hN : 2 ≤ Fintype.card J) (h : ℝ) (β : J → ι) :
    trc (h ^ 2 • Rb ζ 1 β) ≤ h ^ 2 / (2 * (Fintype.card J - 1)) * ((Fintype.card J : ℝ)⁻¹ * ∑ j, ‖ζ (β j)‖ ^ 2) := by
  have N2 : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hN
  have e : trc (h ^ 2 • Rb ζ 1 β) = h ^ 2 / (2 * (Fintype.card J - 1)) * ((Fintype.card J : ℝ)⁻¹ * ∑ j, ‖ζ (β j) - av ζ β‖ ^ 2) := by
    have t : ∀ e : E, ⟪(h ^ 2 • Rb ζ 1 β) e, e⟫ = h ^ 2 / (2 * (Fintype.card J - 1)) * ((Fintype.card J : ℝ)⁻¹ * ∑ j, ⟪ζ (β j) - av ζ β, e⟫ ^ 2) := fun e => by
      rw [Rb, _root_.smul_apply, _root_.smul_apply, real_inner_smul_left, real_inner_smul_left, Zh_form]
      have : (Fintype.card J : ℝ) - 1 ≠ 0 := by linarith
      field_simp
    rw [trc]
    simp only [t]
    rw [← mul_sum, ← mul_sum, sum_comm]
    congr 2
    refine sum_congr rfl fun j _ => ?_
    rw [← (stdOrthonormalBasis ℝ E).sum_sq_norm_inner_left (ζ (β j) - av ζ β)]
    exact sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
  rw [e]
  have := dev_le (by omega) ζ β
  have : 0 ≤ h ^ 2 / (2 * ((Fintype.card J : ℝ) - 1)) := div_nonneg (sq_nonneg _) (by linarith)
  gcongr

theorem trc_sq {h : ℝ} (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hN : 2 ≤ Fintype.card J) (T0 : ∀ β : J → ι, 0 ≤ trc (h ^ 2 • Rb ζ 1 β)) :
    ∑ β : J → ι, pr w β * trc (h ^ 2 • Rb ζ 1 β) ^ 2 ≤ (h ^ 2 / (2 * (Fintype.card J - 1))) ^ 2 * ∑ i, w i * ‖ζ i‖ ^ 4 := by
  have N2 : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hN
  have pt : ∀ β : J → ι, trc (h ^ 2 • Rb ζ 1 β) ^ 2 ≤ (h ^ 2 / (2 * (Fintype.card J - 1))) ^ 2 * ((Fintype.card J : ℝ)⁻¹ * ∑ j, ‖ζ (β j)‖ ^ 4) := fun β => by
    refine (pow_le_pow_left₀ (T0 β) (trc_Rb hN h β) 2).trans ?_
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have c := sq_sum_le_card_mul_sum_sq (s := (univ : Finset J)) (f := fun j => ‖ζ (β j)‖ ^ 2)
    rw [card_univ] at c
    have e : ∀ j, (‖ζ (β j)‖ ^ 2) ^ 2 = ‖ζ (β j)‖ ^ 4 := fun j => by ring
    simp only [e] at c
    rw [mul_pow, inv_pow]
    calc _ ≤ ((Fintype.card J : ℝ) ^ 2)⁻¹ * (Fintype.card J * ∑ j, ‖ζ (β j)‖ ^ 4) := by gcongr
      _ = _ := by field_simp
  calc _ ≤ Ex w (fun β : J → ι => (h ^ 2 / (2 * (Fintype.card J - 1))) ^ 2 * ((Fintype.card J : ℝ)⁻¹ * ∑ j, ‖ζ (β j)‖ ^ 4)) := Ex_mono w0 pt
    _ = _ := by
        rw [Ex_mul, Ex_mul, Ex_sum]
        have : ∀ j : J, Ex w (fun β : J → ι => ‖ζ (β j)‖ ^ 4) = ∑ i, w i * ‖ζ i‖ ^ 4 := fun j => Ex_single w1 j fun i => ‖ζ i‖ ^ 4
        simp only [this]
        rw [sum_const, card_univ, nsmul_eq_mul]
        congr 1
        field_simp

end moments

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {ι J : Type*} [Fintype ι] [Fintype J] [DecidableEq J] {w : ι → ℝ} {ξ : ι → E → E} {h η : ℝ}

theorem nz2 (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (m0 : ∀ x, ∑ i, w i • ξ i x = 0) (hN : 2 ≤ Fintype.card J)
    (hη : ∀ x, ∑ i, w i * ‖ξ i x‖ ^ 4 ≤ (2 * (Fintype.card J - 1) * η ^ 2) ^ 2) (x : E) :
    ∑ b, pp (pr (J := J) w) b * ‖nv (av fun i => ξ i x) b‖ ^ 2 ≤ η ^ 2 := by
  have N2 : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hN
  have a := nb_sq (J := J) w0 w1 m0 hN x
  unfold nb at a
  rw [a]
  have b : ∑ i, w i * ‖ξ i x‖ ^ 2 ≤ 2 * (Fintype.card J - 1) * η ^ 2 := by
    refine (abs_le_of_sq_le_sq' ((mean_sq w0 w1 _).trans (le_trans (le_of_eq ?_) (hη x))) (mul_nonneg (by linarith) (sq_nonneg _))).2
    exact sum_congr rfl fun i _ => by ring
  rw [div_le_iff₀ (by linarith)]
  nlinarith [sq_nonneg η]

theorem nz4 (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (m0 : ∀ x, ∑ i, w i • ξ i x = 0) (hN : 2 ≤ Fintype.card J)
    (hη : ∀ x, ∑ i, w i * ‖ξ i x‖ ^ 4 ≤ (2 * (Fintype.card J - 1) * η ^ 2) ^ 2) (x : E) :
    ∑ b, pp (pr (J := J) w) b * ‖nv (av fun i => ξ i x) b‖ ^ 4 ≤ 3 * η ^ 4 := by
  have N2 : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hN
  refine (nb_four w0 w1 (m0 x) (by omega)).trans ?_
  have c0 : 0 ≤ 2 * ((Fintype.card J : ℝ) - 1) * η ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have c1 : 2 * ((Fintype.card J : ℝ) - 1) * η ^ 2 ≤ 2 * Fintype.card J * η ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left ((hη x).trans (pow_le_pow_left₀ c0 c1 2)) (by positivity)).trans (le_of_eq ?_)
  have : (Fintype.card J : ℝ) ≠ 0 := by linarith
  field_simp

theorem nzt (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (m0 : ∀ x, ∑ i, w i • ξ i x = 0) (hN : 2 ≤ Fintype.card J) (h : ℝ)
    (hη : ∀ x, ∑ i, w i * ‖ξ i x‖ ^ 4 ≤ (2 * (Fintype.card J - 1) * η ^ 2) ^ 2) (x : E) :
    ∑ β : J → ι, pr w β * trc (h ^ 2 • Rb (fun i => ξ i x) 1 β) ^ 2 ≤ (h ^ 2 * η ^ 2) ^ 2 := by
  have N2 : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hN
  refine (trc_sq w0 w1 hN fun β => trc_nonneg ((half_scale (halves (J := J) w0 w1 m0 hN x) h).nn β)).trans ?_
  refine (mul_le_mul_of_nonneg_left (hη x) (sq_nonneg _)).trans (le_of_eq ?_)
  have : (Fintype.card J : ℝ) - 1 ≠ 0 := by linarith
  field_simp

/-- **The batch at a fixed position.** -/
theorem nz (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (m0 : ∀ x, ∑ i, w i • ξ i x = 0) (hN : 2 ≤ Fintype.card J) (h0 : 0 ≤ h) (η0 : 0 ≤ η)
    (hη : ∀ x, ∑ i, w i * ‖ξ i x‖ ^ 4 ≤ (2 * (Fintype.card J - 1) * η ^ 2) ^ 2) (x : E) :
    Nz (pp (pr (J := J) w)) (fun b => nb ξ b x) (fun b => Kb ξ h b x) h η := by
  have k := nz_half (R := fun β : J → ι => h ^ 2 • Rb (fun i => ξ i x) 1 β) (v := av fun i => ξ i x)
    (half_scale (halves (J := J) w0 w1 m0 hN x) h) h0 η0 (nz2 w0 w1 m0 hN hη x) (nz4 w0 w1 m0 hN hη x) (nzt w0 w1 m0 hN h hη x)
  have e1 : (fun b => nb ξ b x) = nv (av (J := J) fun i => ξ i x) := rfl
  have e2 : (fun b => Kb (J := J) ξ h b x) = Ks (fun b => cutm (3 / 2) (h ^ 2 • Rb (fun i => ξ i x) 1 b.1))
    (fun b => cutm (3 / 2) (h ^ 2 • Rb (fun i => ξ i x) 1 b.2)) := by
    funext b
    rw [Kb, Kx]
  rw [e1, e2]
  exact k

/-- **The batch of the algorithm** satisfies the conditions of the local error. -/
theorem btc (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (m0 : ∀ x, ∑ i, w i • ξ i x = 0) (cont : ∀ i, Continuous (ξ i)) (hN : 2 ≤ Fintype.card J)
    (h0 : 0 ≤ h) (η0 : 0 ≤ η) (hη : ∀ x, ∑ i, w i * ‖ξ i x‖ ^ 4 ≤ (2 * (Fintype.card J - 1) * η ^ 2) ^ 2) {L ℓ : ℝ} (L0 : 0 ≤ L) (ℓ0 : 0 ≤ ℓ)
    (lipK : ∀ x y v, ∑ b, pp (pr (J := J) w) b * ‖Kb ξ h b x v - Kb ξ h b y v‖ ^ 2 ≤ (L * ‖v‖ * ‖x - y‖) ^ 2)
    (lipn : ∀ x y, ∑ b, pp (pr (J := J) w) b * ‖nb ξ b x - nb ξ b y‖ ^ 2 ≤ ℓ ^ 2 * ‖x - y‖ ^ 2) :
    Btc (pp (pr (J := J) w)) (nb ξ) (Kb ξ h) h η L ℓ where
  η0 := η0
  L0 := L0
  ℓ0 := ℓ0
  nz := nz w0 w1 m0 hN h0 η0 hη
  cn := fun b => ((av_cont cont b.1).add (av_cont cont b.2)).const_smul (1 / 2 : ℝ)
  cK := fun b => Kx_cont (halves (J := J) w0 w1 m0 hN) (by norm_num) (fun a => Rb_cont cont a) h b
  lipK := lipK
  lipn := lipn

end RTS.NearBatch
