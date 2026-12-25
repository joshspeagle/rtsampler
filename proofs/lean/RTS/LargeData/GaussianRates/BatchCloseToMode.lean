import RTS.LargeData.GaussianRates.CloseToReferenceChain
import RTS.LargeData.GaussianRates.GaussianRate

/-!
# The batch of the algorithm is close to the batch at the mode (paper: `prop:near-gauss`, `alg:directional`)

The errors of the scores are bounded by `n₀`, have the Lipschitz constant `ℓ` in the mean square, and differ from the errors at the mode by at most `ρ` in the
mean square. `pair_K` and `pair_n` bound the change of the damping and of the mean error of the batch between two positions, and `near_alg` is the
structure `GsrDef.Near` for the algorithm. `marg` is the margin of the damping that `GsrLoss.closed` uses.
-/

open Finset Real MeasureTheory Measure ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.GsrBatch

open AlgoTwo BatchVar CutSharp DampCov RateCut RateBatch RateAlgo GsrStep GsrDef

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] {w : ι → ℝ}

section change

variable {ξ : ι → E → E} (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (m0 : ∀ x, ∑ i, w i • ξ i x = 0) (hN : 2 ≤ Fintype.card J)
include w0 w1 m0 hN

/-- **The change of the damping of the batch** between two positions. -/
theorem pair_K {n₀ : ℝ} (n0 : 0 ≤ n₀) (hn : ∀ i x, ‖ξ i x‖ ≤ n₀) (h : ℝ) (x y v : E) :
    ∑ b : (J → ι) × (J → ι), pp (pr w) b * ‖Kb ξ h b x v - Kb ξ h b y v‖ ^ 2 ≤
      (11 / 16 * h ^ 2 * (n₀ / (Fintype.card J - 1)) * ‖v‖) ^ 2 * ∑ i, w i * ‖ξ i x - ξ i y‖ ^ 2 := by
  have T := halves (J := J) w0 w1 m0 hN
  have N2 : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hN
  have n1 : (0 : ℝ) < Fintype.card J - 1 := by linarith
  have est : ∑ β : J → ι, pr w β * hs (Rb (fun i => ξ i x) 1 β - Rb (fun i => ξ i y) 1 β) ≤
      (n₀ / (Fintype.card J - 1)) ^ 2 * ∑ i, w i * ‖ξ i x - ξ i y‖ ^ 2 := by
    refine (sum_le_sum fun β _ => mul_le_mul_of_nonneg_left (Rb_lip hN n0 hn β x y) (pr_nonneg w0 β)).trans (le_of_eq ?_)
    have k : ∀ β : J → ι, pr w β * (n₀ ^ 2 / (Fintype.card J * (Fintype.card J - 1) ^ 2) * ∑ j, ‖ξ (β j) x - ξ (β j) y‖ ^ 2) =
        n₀ ^ 2 / (Fintype.card J * (Fintype.card J - 1) ^ 2) * (pr w β * ∑ j, ‖ξ (β j) x - ξ (β j) y‖ ^ 2) := fun β => by ring
    simp only [k]
    rw [← mul_sum]
    have e : ∑ β : J → ι, pr w β * ∑ j, ‖ξ (β j) x - ξ (β j) y‖ ^ 2 = Fintype.card J * ∑ i, w i * ‖ξ i x - ξ i y‖ ^ 2 := by
      change Ex w (fun β : J → ι => ∑ j, ‖ξ (β j) x - ξ (β j) y‖ ^ 2) = _
      rw [Ex_sum, sum_congr rfl fun j _ => Ex_single w1 j fun i => ‖ξ i x - ξ i y‖ ^ 2, sum_const, card_univ, nsmul_eq_mul]
    rw [e]; field_simp
  have p0 : ∀ b : (J → ι) × (J → ι), 0 ≤ pp (pr w) b := fun b => mul_nonneg (pr_nonneg w0 _) (pr_nonneg w0 _)
  refine (sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (Kx_lip T (by norm_num : (0 : ℝ) < 3 / 2) h b x y v) (p0 b)).trans ?_
  obtain ⟨D, hD⟩ : ∃ D : (J → ι) → ℝ, D = fun β => hs (Rb (fun i => ξ i x) 1 β - Rb (fun i => ξ i y) 1 β) := ⟨_, rfl⟩
  have k : ∀ b : (J → ι) × (J → ι), pp (pr w) b * (((1 / 2 + 3 / 2 / 8) * h ^ 2) ^ 2 * (1 / 2 * (hs (Rb (fun i => ξ i x) 1 b.1 - Rb (fun i => ξ i y) 1 b.1) +
      hs (Rb (fun i => ξ i x) 1 b.2 - Rb (fun i => ξ i y) 1 b.2))) * ‖v‖ ^ 2) =
      (11 / 16 * h ^ 2) ^ 2 * ‖v‖ ^ 2 * (1 / 2) * (pp (pr w) b * D b.1) + (11 / 16 * h ^ 2) ^ 2 * ‖v‖ ^ 2 * (1 / 2) * (pp (pr w) b * D b.2) := fun b => by
    simp only [hD]; ring
  simp only [k]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_pp_fst (T 0) D, sum_pp_snd (T 0) D]
  have est' : ∑ β : J → ι, pr w β * D β ≤ (n₀ / (Fintype.card J - 1)) ^ 2 * ∑ i, w i * ‖ξ i x - ξ i y‖ ^ 2 := by rw [hD]; exact est
  calc _ = (11 / 16 * h ^ 2) ^ 2 * ‖v‖ ^ 2 * ∑ β : J → ι, pr w β * D β := by ring
    _ ≤ (11 / 16 * h ^ 2) ^ 2 * ‖v‖ ^ 2 * ((n₀ / (Fintype.card J - 1)) ^ 2 * ∑ i, w i * ‖ξ i x - ξ i y‖ ^ 2) := by gcongr
    _ = _ := by ring

/-- **The change of the mean error of the batch** between two positions. -/
theorem pair_n (x y : E) : ∑ b : (J → ι) × (J → ι), pp (pr w) b * ‖nb ξ b x - nb ξ b y‖ ^ 2 = (∑ i, w i * ‖ξ i x - ξ i y‖ ^ 2) / (2 * Fintype.card J) := by
  have k := nb_sq (J := J) (ξ := fun i (_ : E) => ξ i x - ξ i y) w0 w1 (fun _ => by simp only [smul_sub, sum_sub_distrib]; rw [m0, m0, sub_zero]) hN (0 : E)
  have e : ∀ b : (J → ι) × (J → ι), nb (fun i (_ : E) => ξ i x - ξ i y) b 0 = nb ξ b x - nb ξ b y := fun b => by
    simp only [nb, nv, av, sum_sub_distrib]; module
  simpa only [e] using k

/-- **The algorithm satisfies the conditions of the comparison** with the chain that has the errors of the mode. -/
theorem near_alg {s : E → E} {H : E →L[ℝ] E} {m : E} {h n₀ ℓ ρ ε : ℝ} (cs : Continuous s) (cξ : ∀ i, Continuous (ξ i)) (h0 : 0 ≤ h) (n0 : 0 ≤ n₀)
    (hn : ∀ i x, ‖ξ i x‖ ≤ n₀) (ℓ0 : 0 ≤ ℓ) (hξ : ∀ x y, ∑ i, w i * ‖ξ i x - ξ i y‖ ^ 2 ≤ ℓ ^ 2 * ‖x - y‖ ^ 2) (ρ0 : 0 ≤ ρ)
    (hρ : ∀ y, ∑ i, w i * ‖ξ i y - ξ i m‖ ^ 2 ≤ ρ ^ 2) (ε0 : 0 ≤ ε) (score : ∀ y, ‖s y + H (y - m)‖ ≤ ε * ‖H (y - m)‖) :
    Near (pp (pr (J := J) w)) H s (nb ξ) (Kb ξ h) m h (11 / 16 * h ^ 2 * (n₀ * ρ / (Fintype.card J - 1))) (11 / 16 * h ^ 2 * (n₀ * ℓ / (Fintype.card J - 1))) ε
      (h * ρ / √(2 * Fintype.card J)) := by
  have T := halves (J := J) w0 w1 m0 hN
  have N2 : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hN
  have n1 : (0 : ℝ) < Fintype.card J - 1 := by linarith
  exact
    { cs := cs
      cn := fun b => ((av_cont cξ b.1).add (av_cont cξ b.2)).const_smul (1 / 2 : ℝ)
      cK := fun b => Kx_cont T (by norm_num) (fun a => Rb_cont cξ a) h b
      δ0 := by positivity
      L0 := by positivity
      ε0 := ε0
      θ0 := by positivity
      mean := fun y => (T y).noise_mean
      lipK := fun x y v => by
        refine (pair_K w0 w1 m0 hN n0 hn h x y v).trans ?_
        calc _ ≤ (11 / 16 * h ^ 2 * (n₀ / (Fintype.card J - 1)) * ‖v‖) ^ 2 * (ℓ ^ 2 * ‖x - y‖ ^ 2) := by gcongr; exact hξ x y
          _ = _ := by ring
      atK := fun y v => by
        refine (pair_K w0 w1 m0 hN n0 hn h y m v).trans ?_
        calc _ ≤ (11 / 16 * h ^ 2 * (n₀ / (Fintype.card J - 1)) * ‖v‖) ^ 2 * ρ ^ 2 := by gcongr; exact hρ y
          _ = _ := by ring
      atn := fun y => by
        have k : ∀ b : (J → ι) × (J → ι), pp (pr w) b * (h * ‖nb ξ b y - nb ξ b m‖) ^ 2 = h ^ 2 * (pp (pr w) b * ‖nb ξ b y - nb ξ b m‖ ^ 2) := fun b => by ring
        simp only [k]
        rw [← mul_sum, pair_n w0 w1 m0 hN, div_pow, mul_pow, Real.sq_sqrt (by positivity), mul_div_assoc]
        gcongr; exact hρ y
      score := score }

end change

section mode

variable {ξ : ι → E}

/-- The damping of the algorithm at the mode is the damping of Part A for the errors at the mode. -/
theorem Kb_at (ξ : ι → E → E) (h : ℝ) (b : (J → ι) × (J → ι)) (m : E) : Kb ξ h b m = Kg J (fun i => ξ i m) h b := by
  have r : ∀ β : J → ι, Rb (fun i => ξ i m) h β = h ^ 2 • Rb (fun i => ξ i m) 1 β := fun β => (CutSharp.Rb_scale _ h β).symm
  simp only [Kb, Kg, Kx, Ks, r]

variable (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∑ i, w i • ξ i = 0) (hN : 2 ≤ Fintype.card J)
include w0 w1 hξ hN

/-- **The margin of the damping**: the variance of the damping is at most half of what the balance allows. -/
theorem marg {h q : ℝ} (q0 : 0 < q) (hq : q ≤ 1.94125) (e : E) :
    chi (pp (pr w)) (Kg J ξ h) (Ag J w ξ h) e / (1 - q / 4) ≤ ⟪e - Ag J w ξ h e, e⟫ := by
  letI : MeasurableSpace E := borel E
  haveI : BorelSpace E := ⟨rfl⟩
  have T := half_batch (J := J) (h := h) w0 w1 hξ hN
  have P := T.pair (ω := 3 / 2) (by norm_num)
  have var : ∀ e, U (pp (pr w)) (fun b : (J → ι) × (J → ι) => cutm (3 / 2) (Rb ξ h b.1)) (fun b => cutm (3 / 2) (Rb ξ h b.2))
      (Cm (pr w) (fun β : J → ι => Rb ξ h β) (3 / 2)) e ≤ 3 / 4 * ⟪Cm (pr w) (fun β : J → ι => Rb ξ h β) (3 / 2) e, e⟫ := fun e => by
    have := P.U_le e; norm_num at this ⊢; exact this
  have b := (balance P (ζ := 3 / 4) (by norm_num) (by linarith) q0 (by norm_num) var e).1
  have C0 := P.A_nonneg e
  have dm : 2 * ⟪e - Ag J w ξ h e, e⟫ = ⟪XM (pp (pr w)) (fun b : (J → ι) × (J → ι) => cutm (3 / 2) (Rb ξ h b.1)) (fun b => cutm (3 / 2) (Rb ξ h b.2)) e, e⟫ := NoiseLimit.dA _ e
  have f := form P e
  have v := var e
  have g : Gu (3 / 2) q ≤ 1.74 := by
    unfold Gu
    have p : (0 : ℝ) < 1 - q / 4 := by linarith
    rw [_root_.sub_le_iff_le_add, div_le_iff₀ p]; norm_num; linarith
  change _ ≤ 2 * ⟪e - Ag J w ξ h e, e⟫ - chi (pp (pr w)) (Kg J ξ h) (Ag J w ξ h) e / (1 - q / 4) at b
  have k : 0.67 * ⟪Cm (pr w) (fun β : J → ι => Rb ξ h β) (3 / 2) e, e⟫ ≤
      (1 - 3 / 4 / 4 * Gu (3 / 2) q) * ⟪Cm (pr w) (fun β : J → ι => Rb ξ h β) (3 / 2) e, e⟫ := mul_le_mul_of_nonneg_right (by linarith) C0
  linarith

/-- The covariance of the mean error of the batch at the mode. -/
theorem zb_le {h S2 : ℝ} (hS : ∀ e, ⟪Cv w ξ e, e⟫ ≤ S2 * ‖e‖ ^ 2) (e : E) :
    ∑ b : (J → ι) × (J → ι), pp (pr w) b * (h * ⟪e, nv (av ξ) b⟫) ^ 2 ≤ h ^ 2 * S2 / (2 * Fintype.card J) * ‖e‖ ^ 2 := by
  letI : MeasurableSpace E := borel E
  haveI : BorelSpace E := ⟨rfl⟩
  have T := half_batch (J := J) (h := h) w0 w1 hξ hN
  rw [T.noise_cov, half_cov w0 w1 hξ hN, real_inner_smul_left]
  calc _ ≤ h ^ 2 / (2 * Fintype.card J) * (S2 * ‖e‖ ^ 2) := by gcongr; exact hS e
    _ = _ := by ring

end mode

end RTS.GsrBatch
