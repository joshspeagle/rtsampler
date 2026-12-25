import RTS.Models.Posteriors.UnknownNoiseField
import RTS.Models.Posteriors.ActivationFunctions

/-!
# Unknown noise levels (paper: `prop:models`)

A statistical model has the parameters `x`, a prior with the potential `R`, and normal observations. The observation `y s` has the mean `η s x` and
the variance `u s + exp (2 λ (h s))`. The number `u s ≥ 0` is the known variance of the measurement error, which may be zero. The number
`exp (λ g)` is the unknown standard deviation of the noise in the group `g` of observations, with the prior `λ g ~ N(t g, w g)`.
* `Desc`: the conditions on the model without the noise levels. They say that a field `F` belongs to it along which every mean `η s` changes at a
  rate between `1` and `A` times its value, up to a constant.
* `loss_low`: the loss of one observation does not decrease along the field `nfld F` of `MdlNetSigmaField` by more than a constant.
* `lower`: the potential of the posterior of `x` and `λ` grows at least quadratically.
* `model`: this potential is a model with the field `nfld F`.
The module `MdlNetNoise` applies this to networks, and `MdlHierScatter` to hierarchical linear models.
-/

open Real Finset Filter Topology WithLp
open scoped RealInnerProductSpace ContDiff

namespace RTS.MdlNetSigma

open MdlDefs MdlNetBase MdlNetAct MdlNetPrior MdlNetSigmaField

section loss

/-- **The loss of one observation** `y` with the mean `η` and the variance `u + exp (2 τ)`, up to a constant. -/
noncomputable def loss (u y η τ : ℝ) : ℝ := (η - y) ^ 2 / (2 * (u + exp (2 * τ))) + log (u + exp (2 * τ)) / 2

theorem le_loss {u : ℝ} (u0 : 0 ≤ u) (y η τ : ℝ) : τ ≤ loss u y η τ := by
  have E0 := exp_pos (2 * τ)
  have h1 : 2 * τ ≤ log (u + exp (2 * τ)) := by
    have := log_le_log E0 (show exp (2 * τ) ≤ u + exp (2 * τ) by linarith)
    rwa [log_exp] at this
  have h2 : 0 ≤ (η - y) ^ 2 / (2 * (u + exp (2 * τ))) := by positivity
  rw [loss]; linarith

/-- The derivative of the loss along a line. -/
theorem loss_line {u y : ℝ} (u0 : 0 ≤ u) {η τ : ℝ → ℝ} {d e : ℝ} (hη : HasDerivAt η d 0) (hτ : HasDerivAt τ e 0) :
    HasDerivAt (fun t => loss u y (η t) (τ t)) ((η 0 - y) * d / (u + exp (2 * τ 0)) -
      (η 0 - y) ^ 2 * (exp (2 * τ 0) * e) / (u + exp (2 * τ 0)) ^ 2 + exp (2 * τ 0) * e / (u + exp (2 * τ 0))) 0 := by
  have p : 0 < u + exp (2 * τ 0) := by positivity
  have h1 := (hτ.const_mul 2).exp.const_add u
  have h2 := (((hη.sub_const y).pow 2).div (h1.const_mul 2) (by positivity)).add ((h1.log p.ne').div_const 2)
  refine h2.congr_deriv ?_
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  field_simp

/-- **The loss of one observation does not decrease faster than a constant**, if the mean `η` changes at the rate `α δ` with
`δ = a η + O(1)`, and the logarithm of the noise level at a rate `e` with `-1 ≤ e ≤ α / 2`. The factor `α` is at most the variance. -/
theorem loss_low {u y η τ δ e α a A D : ℝ} (u0 : 0 ≤ u) (α0 : 0 ≤ α) (α1 : α ≤ u + exp (2 * τ)) (a1 : 1 ≤ a) (aA : a ≤ A)
    (hδ : |δ - a * η| ≤ D) (e1 : -1 ≤ e) (e2 : e ≤ α / 2) :
    -((A * |y| + D) ^ 2 / 2 + 1) ≤ (η - y) * (α * δ) / (u + exp (2 * τ)) -
      (η - y) ^ 2 * (exp (2 * τ) * e) / (u + exp (2 * τ)) ^ 2 + exp (2 * τ) * e / (u + exp (2 * τ)) := by
  have E0 := exp_pos (2 * τ)
  generalize exp (2 * τ) = E at E0 α1 ⊢
  obtain ⟨V, hV⟩ : ∃ V, V = u + E := ⟨_, rfl⟩
  rw [← hV] at α1 ⊢
  have p : 0 < V := by linarith
  have EV : E ≤ V := by linarith
  obtain ⟨r, rfl⟩ : ∃ r, η = r + y := ⟨η - y, by ring⟩
  rw [add_sub_cancel_right]
  obtain ⟨β, hβ⟩ : ∃ β, β = α / V := ⟨_, rfl⟩
  have β0 : 0 ≤ β := by rw [hβ]; positivity
  have β1 : β ≤ 1 := by rw [hβ]; exact (div_le_one p).2 α1
  have D0 : 0 ≤ D := (abs_nonneg _).trans hδ
  have t3 : -1 ≤ E * e / V := by rw [le_div_iff₀ p]; nlinarith
  have t2 : E * e / V ^ 2 ≤ β / 2 := by
    have h1 : E * e ≤ V * (α / 2) := by
      rcases le_total 0 e with h | h
      · exact mul_le_mul EV e2 h p.le
      · exact (mul_nonpos_of_nonneg_of_nonpos E0.le h).trans (by positivity)
    rw [hβ, div_le_iff₀ (by positivity)]
    refine h1.trans (le_of_eq ?_)
    field_simp
  have t1 : r ^ 2 - (A * |y| + D) * |r| ≤ r * δ := by
    have b1 : -(|r| * D) ≤ r * (δ - a * (r + y)) := by
      have h1 := neg_abs_le (r * (δ - a * (r + y)))
      rw [abs_mul] at h1
      linarith [mul_le_mul_of_nonneg_left hδ (abs_nonneg r)]
    have b2 : -(A * (|r| * |y|)) ≤ a * (r * y) := by
      have h1 := neg_abs_le (a * (r * y))
      rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < a)] at h1
      linarith [mul_le_mul_of_nonneg_right aA (show 0 ≤ |r| * |y| by positivity)]
    have b3 : r ^ 2 ≤ a * r ^ 2 := le_mul_of_one_le_left (sq_nonneg r) a1
    nlinarith
  have e3 : r * (α * δ) / V - r ^ 2 * (E * e) / V ^ 2 = β * (r * δ) - r ^ 2 * (E * e / V ^ 2) := by rw [hβ]; ring
  rw [e3]
  have t4 := mul_le_mul_of_nonneg_left t1 β0
  have t5 := mul_le_mul_of_nonneg_left t2 (sq_nonneg r)
  have t6 : -((A * |y| + D) ^ 2 / 2) ≤ β * (r ^ 2 / 2 - (A * |y| + D) * |r|) := by
    have h1 : -((A * |y| + D) ^ 2 / 2) ≤ r ^ 2 / 2 - (A * |y| + D) * |r| := by
      nlinarith [sq_nonneg (|r| - (A * |y| + D)), sq_abs r]
    have h2 : 0 ≤ (A * |y| + D) ^ 2 / 2 := by positivity
    nlinarith
  nlinarith

end loss

section slow

theorem temp_inv {u : ℝ} (u0 : 0 < u) : (fun τ : ℝ => (u + exp (2 * τ))⁻¹).HasTemperateGrowth := by
  have e : (fun τ : ℝ => (u + exp (2 * τ))⁻¹) = fun τ => u⁻¹ * sigmoid (log u - 2 * τ) := funext fun τ => by
    rw [sigmoid_def, neg_sub, exp_sub, exp_log u0, ← mul_inv]
    congr 1
    field_simp
  have h := temp_sigmoid
  rw [e]
  fun_prop

theorem temp_log {u : ℝ} (u0 : 0 < u) : (fun τ : ℝ => log (u + exp (2 * τ))).HasTemperateGrowth := by
  have e : (fun τ : ℝ => log (u + exp (2 * τ))) = fun τ => log u + softplus (2 * τ - log u) := funext fun τ => by
    rw [softplus, exp_sub, exp_log u0, ← log_mul u0.ne' (by positivity)]
    congr 1
    field_simp
  have h := temp_softplus
  rw [e]
  fun_prop

/-- The functions that are slow relative to `1 + |x|²`. -/
theorem quad_lin {X G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup G] [NormedSpace ℝ G] (T : X →L[ℝ] G) :
    Sm (fun x : X => 1 + ‖x‖ ^ 2) fun x => T x :=
  Sm.lin (fun x => by positivity) (Sl.of_sq (c := 1) (C := 0) (fun x => by positivity) one_pos fun x => by linarith) T

variable {H : Type*} [Fintype H]

theorem sm_inv {u : ℝ} (u0 : 0 ≤ u) (g : H) :
    Sm (fun s : EuclideanSpace ℝ H => 1 + ‖s‖ ^ 2) fun s => (u + exp (2 * s g))⁻¹ := by
  have hV : ∀ s : EuclideanSpace ℝ H, 0 ≤ 1 + ‖s‖ ^ 2 := fun s => by positivity
  rcases u0.lt_or_eq with u1 | u1
  · exact Sm.temp hV (temp_inv u1) (quad_lin (EuclideanSpace.proj g : EuclideanSpace ℝ H →L[ℝ] ℝ))
  · refine (congrArg (Sm _) ?_).mp (exp_sm hV (ρ := 1) (C := 0) one_pos (fun s => by linarith) (-2) g)
    funext s
    rw [← u1, zero_add, ← exp_neg]
    congr 1; ring

theorem sm_log {u : ℝ} (u0 : 0 ≤ u) (g : H) :
    Sm (fun s : EuclideanSpace ℝ H => 1 + ‖s‖ ^ 2) fun s => log (u + exp (2 * s g)) := by
  have hV : ∀ s : EuclideanSpace ℝ H, 0 ≤ 1 + ‖s‖ ^ 2 := fun s => by positivity
  have hc := quad_lin (EuclideanSpace.proj g : EuclideanSpace ℝ H →L[ℝ] ℝ)
  rcases u0.lt_or_eq with u1 | u1
  · exact Sm.temp hV (temp_log u1) hc
  · refine (congrArg (Sm _) ?_).mp ((Sm.const hV 2).mul hV hc)
    funext s
    rw [← u1, zero_add, log_exp]
    rfl

/-- A slow function of a part of the parameters is slow relative to every potential that is large compared with this part. -/
theorem transfer {X Z G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {V : X → ℝ} {W : Z → ℝ} (hW : ∀ z, 0 ≤ W z) (hn : Sl W fun z => ‖z‖) (p : Z →L[ℝ] X) {B : ℝ} (B0 : 0 < B)
    (h : ∀ z, V (p z) ≤ B * W z) {f : X → G} (hf : Sm V f) : Sm W fun z => f (p z) :=
  Sm.comp hW hf.1 (Sm.lin hW hn p) fun i θ hθ => by
    obtain ⟨A, A0, hA⟩ := hf.iter i (θ / B) (by positivity)
    refine ⟨A, A0, fun z => (hA (p z)).trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) A0)⟩
    have h1 := mul_le_mul_of_nonneg_left (h z) (show 0 ≤ θ / B by positivity)
    have e : θ / B * (B * W z) = θ * W z := by field_simp
    linarith

end slow

variable {E H S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype H] [Fintype S]

/-- **The conditions on a statistical model without the noise levels.** The potential of the prior is `R`, and the observation `s` has the mean
`η s x`. The field `F` is Lipschitz with `|F x|² ≤ ⟪x, F x⟫`, and `⟪x, F x⟫` tends to infinity. The prior grows quadratically, and it increases along `F` at
least like a multiple of `⟪x, F x⟫`. Along `F` every mean changes at a rate between `1` and `A` times its value, up to a constant. The functions
`R` and `η s` and their derivatives grow more slowly than every exponential of `|x|²`. -/
structure Desc (F : E → E) (R : E → ℝ) (η : S → E → ℝ) : Prop where
  lip : ∃ ℓ : ℝ, ∀ x y, ‖F x - F y‖ ≤ ℓ * ‖x - y‖
  size : ∀ x, ‖F x‖ ^ 2 ≤ ⟪x, F x⟫
  grow : ∀ K, ∃ B, ∀ x, ⟪x, F x⟫ ≤ K → ‖x‖ ≤ B
  prior : ∃ ρ C : ℝ, 0 < ρ ∧ (∀ x, ρ * ‖x‖ ^ 2 ≤ R x + C) ∧ ∀ x, ρ * ⟪x, F x⟫ ≤ fderiv ℝ R x (F x) + C
  smR : Sm (fun x => 1 + ‖x‖ ^ 2) R
  smη : ∀ s, Sm (fun x => 1 + ‖x‖ ^ 2) (η s)
  along : ∃ A D : ℝ, ∀ s x, ∃ a, 1 ≤ a ∧ a ≤ A ∧ |fderiv ℝ (η s) x (F x) - a * η s x| ≤ D

/-- **The potential grows at least quadratically**, if the constant `c` is large enough. The terms `λ (h s)` in the losses may be negative, and
the normal prior of `λ` compensates them. -/
theorem lower {F : E → E} {R : E → ℝ} {η : S → E → ℝ} (hD : Desc F R η) (h : S → H) (y : S → ℝ) {u : S → ℝ}
    (u0 : ∀ s, 0 ≤ u s) (t : H → ℝ) {w : H → ℝ} (w0 : ∀ g, 0 < w g) : ∃ c₀ r : ℝ, 0 < r ∧ ∀ c, c₀ ≤ c →
    ∀ z : WithLp 2 (E × EuclideanSpace ℝ H), 1 + r * ‖z‖ ^ 2 ≤ c + ∑ s, loss (u s) (y s) (η s z.fst) (z.snd (h s)) +
      (R z.fst + ∑ g, (z.snd g - t g) ^ 2 / (2 * w g)) := by
  obtain ⟨ρ, C, ρ0, lowR, -⟩ := hD.prior
  obtain ⟨ρ', C', ρ0', C0', lowN, -⟩ := nprior_desc t w0
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = (Fintype.card S : ℝ) := ⟨_, rfl⟩
  refine ⟨1 + |C| + C' + n ^ 2 / (2 * ρ'), min ρ (ρ' / 2), lt_min ρ0 (by positivity), fun c hc z => ?_⟩
  have h1 : -(n * ‖z.snd‖) ≤ ∑ s, loss (u s) (y s) (η s z.fst) (z.snd (h s)) := by
    have h2 : ∀ s ∈ (univ : Finset S), -‖z.snd‖ ≤ loss (u s) (y s) (η s z.fst) (z.snd (h s)) := fun s _ =>
      (neg_le_of_abs_le (coord_le z.snd (h s))).trans (le_loss (u0 s) _ _ _)
    refine le_trans (le_of_eq ?_) (sum_le_sum h2)
    rw [sum_const, card_univ, nsmul_eq_mul, hn]; ring
  have h5 : n * ‖z.snd‖ ≤ ρ' / 2 * ‖z.snd‖ ^ 2 + n ^ 2 / (2 * ρ') := by
    have h6 : ρ' / 2 * ‖z.snd‖ ^ 2 + n ^ 2 / (2 * ρ') - n * ‖z.snd‖ = (ρ' * ‖z.snd‖ - n) ^ 2 / (2 * ρ') := by
      field_simp; ring
    have h7 : 0 ≤ (ρ' * ‖z.snd‖ - n) ^ 2 / (2 * ρ') := by positivity
    linarith
  have h8 := mul_le_mul_of_nonneg_right (min_le_left ρ (ρ' / 2)) (sq_nonneg ‖z.fst‖)
  have h9 := mul_le_mul_of_nonneg_right (min_le_right ρ (ρ' / 2)) (sq_nonneg ‖z.snd‖)
  have h10 : ∑ g, (z.snd g - t g) ^ 2 / (2 * w g) = nprior t w z.snd := rfl
  rw [prod_norm_sq_eq_of_L2 z, mul_add, h10]
  linarith [lowR z.fst, lowN z.snd, le_abs_self C]

/-- **Unknown noise levels.** Let a statistical model satisfy `Desc`. Let the observation `y s` be normal with the mean `η s x` and the variance
`u s + exp (2 λ (h s))`, where `u s ≥ 0` is known and the logarithms of the noise levels have the priors `λ g ~ N(t g, w g)`. Then the potential
of the posterior of the pair `(x, λ)` is a model with the field `nfld F`, if the constant `c` is large enough. The loss of every single
observation is slow relative to this potential. -/
theorem model [FiniteDimensional ℝ E] {F : E → E} {R : E → ℝ} {η : S → E → ℝ} (hD : Desc F R η) (h : S → H) (y : S → ℝ) {u : S → ℝ}
    (u0 : ∀ s, 0 ≤ u s) (t : H → ℝ) {w : H → ℝ} (w0 : ∀ g, 0 < w g) : ∃ c₀ : ℝ, ∀ c, c₀ ≤ c →
    Model (fun z : WithLp 2 (E × EuclideanSpace ℝ H) => c + ∑ s, loss (u s) (y s) (η s z.fst) (z.snd (h s)) +
      (R z.fst + ∑ g, (z.snd g - t g) ^ 2 / (2 * w g))) (nfld F) ∧
    ∀ s, Sm (fun z : WithLp 2 (E × EuclideanSpace ℝ H) => c + ∑ s, loss (u s) (y s) (η s z.fst) (z.snd (h s)) +
      (R z.fst + ∑ g, (z.snd g - t g) ^ 2 / (2 * w g))) fun z => loss (u s) (y s) (η s z.fst) (z.snd (h s)) := by
  have eN : ∀ s : EuclideanSpace ℝ H, ∑ g, (s g - t g) ^ 2 / (2 * w g) = nprior t w s := fun _ => rfl
  obtain ⟨c₀, r₁, r₁0, low₁⟩ := lower hD h y u0 t w0
  simp only [eN] at low₁ ⊢
  obtain ⟨ρ, C, ρ0, -, descR⟩ := hD.prior
  obtain ⟨ρ', C', ρ0', C0', -, descN⟩ := nprior_desc t w0
  obtain ⟨r, hr⟩ : ∃ r, r = min r₁ (min ρ ρ') := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr]; exact lt_min r₁0 (lt_min ρ0 ρ0')
  have r3 : r ≤ r₁ := hr.trans_le (min_le_left _ _)
  have r1 : r ≤ ρ := hr.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have r2 : r ≤ ρ' := hr.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨c₀, fun c hc => ?_⟩
  set L : WithLp 2 (E × EuclideanSpace ℝ H) → ℝ := fun z => c + ∑ s, loss (u s) (y s) (η s z.fst) (z.snd (h s)) +
    (R z.fst + nprior t w z.snd) with hL
  have low : ∀ z, 1 + r * ‖z‖ ^ 2 ≤ L z := fun z =>
    (add_le_add_right (mul_le_mul_of_nonneg_right r3 (sq_nonneg ‖z‖)) 1).trans (low₁ c hc z)
  have one : ∀ z, 1 ≤ L z := fun z => le_trans (le_add_of_nonneg_right (by positivity)) (low z)
  have hV : ∀ z, 0 ≤ L z := fun z => zero_le_one.trans (one z)
  have hs : Sl L fun z => ‖z‖ := Sl.of_sq hV (c := r) (C := 0) r0 fun z => by linarith [low z]
  have big : ∀ z, 1 + ‖z‖ ^ 2 ≤ (1 + 1 / r) * L z := fun z => by
    have h1 : ‖z‖ ^ 2 ≤ L z / r := by rw [le_div_iff₀ r0]; linarith [low z]
    have h2 : (1 + 1 / r) * L z = L z + L z / r := by ring
    linarith [one z]
  have b0 : 0 < 1 + 1 / r := by positivity
  have T1 : ∀ {f : E → ℝ}, Sm (fun x => 1 + ‖x‖ ^ 2) f → Sm L fun z => f z.fst := fun hf =>
    transfer hV hs (fstL 2 ℝ E (EuclideanSpace ℝ H)) b0
      (fun z => (add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) (fst_le z) 2) 1).trans (big z)) hf
  have T2 : ∀ {f : EuclideanSpace ℝ H → ℝ}, Sm (fun x => 1 + ‖x‖ ^ 2) f → Sm L fun z => f z.snd := fun hf =>
    transfer hV hs (sndL 2 ℝ E (EuclideanSpace ℝ H)) b0
      (fun z => (add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) (snd_le z) 2) 1).trans (big z)) hf
  have ls : ∀ s, Sm L fun z => loss (u s) (y s) (η s z.fst) (z.snd (h s)) := fun s => by
    have h1 := (T1 (hD.smη s)).add (Sm.const hV (-y s))
    have h2 := T2 (sm_inv (u0 s) (h s))
    have h3 := T2 (sm_log (u0 s) (h s))
    refine (congrArg (Sm L) ?_).mp (((h1.mul hV h1).mul hV (h2.mul hV (Sm.const hV 2⁻¹))).add (h3.mul hV (Sm.const hV 2⁻¹)))
    funext z
    rw [loss, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    ring
  have sN : Sm L fun z => nprior t w z.snd := Sm.temp hV (temp_nprior t w) (Sm.lin hV hs (sndL 2 ℝ E (EuclideanSpace ℝ H)))
  have sL : Sm L L := ((Sm.const hV c).add (Sm.sum univ hV fun s _ => ls s)).add ((T1 hD.smR).add sN)
  refine ⟨?_, ls⟩
  obtain ⟨A, D, along⟩ := hD.along
  refine model_of sL one (c := r) (C := ∑ s, ((A * |y s| + D) ^ 2 / 2 + 1) + |C| + C') r0 (fun z => ?_) (lip hD.lip) (size hD.size)
    (grow hD.size hD.grow) fun z => ?_
  · have : 0 ≤ ∑ s, ((A * |y s| + D) ^ 2 / 2 + 1) := sum_nonneg fun s _ => by positivity
    linarith [low z, abs_nonneg C]
  obtain ⟨m, hm, em⟩ := snd_mul (F := F) z
  have f0 := fac_pos (F := F) z
  have f1 := fac_le_one (F := F) z
  have dR : Differentiable ℝ R := hD.smR.1.differentiable (by simp)
  have dη : ∀ s, Differentiable ℝ (η s) := fun s => (hD.smη s).1.differentiable (by simp)
  have dN : Differentiable ℝ (nprior t w) := (temp_nprior t w).1.differentiable (by simp)
  have l1 : ∀ {f : E → ℝ}, Differentiable ℝ f →
      HasDerivAt (fun a : ℝ => f (z + a • nfld F z).fst) (fac F z * fderiv ℝ f z.fst (F z.fst)) 0 := fun {f} hf => by
    have h1 : HasDerivAt (fun a : ℝ => f (z.fst + a • (fac F z • F z.fst))) (fderiv ℝ f z.fst (fac F z • F z.fst)) 0 :=
      (hf z.fst).hasFDerivAt.hasLineDerivAt _
    rw [map_smul, smul_eq_mul] at h1
    exact h1
  have l2 : HasDerivAt (fun a : ℝ => nprior t w (z + a • nfld F z).snd) (fderiv ℝ (nprior t w) z.snd (nfld F z).snd) 0 :=
    (dN z.snd).hasFDerivAt.hasLineDerivAt _
  have l3 : HasDerivAt (fun a : ℝ => L (z + a • nfld F z)) (∑ s, ((η s z.fst - y s) * (fac F z * fderiv ℝ (η s) z.fst (F z.fst)) /
      (u s + exp (2 * z.snd (h s))) - (η s z.fst - y s) ^ 2 * (exp (2 * z.snd (h s)) * (nfld F z).snd (h s)) /
        (u s + exp (2 * z.snd (h s))) ^ 2 + exp (2 * z.snd (h s)) * (nfld F z).snd (h s) / (u s + exp (2 * z.snd (h s)))) +
      (fac F z * fderiv ℝ R z.fst (F z.fst) + fderiv ℝ (nprior t w) z.snd (nfld F z).snd)) 0 := by
    refine ((HasDerivAt.fun_sum fun s _ => ?_).const_add c).add ((l1 dR).add l2)
    have h1 := loss_line (u0 s) (y := y s) (l1 (dη s)) (coord_line z.snd (nfld F z).snd (h s))
    simp only [zero_smul, add_zero] at h1
    exact h1
  rw [fderiv_of_line (sL.1.differentiable (by simp) z) l3, inner_nfld]
  have k1 : -∑ s, ((A * |y s| + D) ^ 2 / 2 + 1) ≤ ∑ s, ((η s z.fst - y s) * (fac F z * fderiv ℝ (η s) z.fst (F z.fst)) /
      (u s + exp (2 * z.snd (h s))) - (η s z.fst - y s) ^ 2 * (exp (2 * z.snd (h s)) * (nfld F z).snd (h s)) /
        (u s + exp (2 * z.snd (h s))) ^ 2 + exp (2 * z.snd (h s)) * (nfld F z).snd (h s) / (u s + exp (2 * z.snd (h s)))) := by
    rw [← sum_neg_distrib]
    refine sum_le_sum fun s _ => ?_
    obtain ⟨a, a1, aA, ha⟩ := along s z.fst
    have q1 := (abs_le.1 (bl_lo.1 (z.snd (h s))))
    have q2 := (abs_le.1 (bl_hi.1 (z.snd (h s))))
    have q3 : 0 ≤ hi (z.snd (h s)) := le_max_left _ _
    have q4 : lo (z.snd (h s)) ≤ 0 := max_le (by norm_num) (min_le_left _ _)
    have q5 : (nfld F z).snd (h s) = lo (z.snd (h s)) + fac F z / 2 * hi (z.snd (h s)) := rfl
    refine loss_low (u0 s) f0.le (((fac_le_damp z).trans (damp_le _ _)).trans (by linarith [u0 s])) a1 aA ha ?_ ?_
    · rw [q5]; nlinarith [mul_nonneg f0.le q3]
    · rw [q5]; nlinarith [mul_le_mul_of_nonneg_left q2.2 f0.le]
  have k2 : r * (fac F z * ⟪z.fst, F z.fst⟫) ≤ fac F z * fderiv ℝ R z.fst (F z.fst) + |C| := by
    have i0 : 0 ≤ ⟪z.fst, F z.fst⟫ := (sq_nonneg _).trans (hD.size _)
    have h1 := mul_le_mul_of_nonneg_left (descR z.fst) f0.le
    have h2 := mul_le_mul_of_nonneg_right r1 (mul_nonneg f0.le i0)
    have h3 : fac F z * C ≤ |C| := (mul_le_mul_of_nonneg_left (le_abs_self C) f0.le).trans (mul_le_of_le_one_left (abs_nonneg C) f1)
    linarith
  have k3 : r * ∑ g, (nfld F z).snd g * z.snd g ≤ fderiv ℝ (nprior t w) z.snd (nfld F z).snd + C' := by
    have h1 := descN z.snd (nfld F z).snd m hm em
    have e1 : ∑ g, (nfld F z).snd g * z.snd g = ∑ g, m g * z.snd g ^ 2 := sum_congr rfl fun g _ => by rw [em]; ring
    have h2 : 0 ≤ ∑ g, m g * z.snd g ^ 2 := sum_nonneg fun g _ => mul_nonneg (hm g).1 (sq_nonneg _)
    rw [e1]
    have h3 := mul_le_mul_of_nonneg_right r2 h2
    linarith
  rw [mul_add]
  linarith

end RTS.MdlNetSigma
