import RTS.Bias.AveragedStep.NoiseSource
import RTS.Dynamics.LinearLangevin.SplittingConstants

/-!
# Noise constants of the splitting schemes (paper: `res:schemes`)

`kap 0 l` is the constant `κ` of the word `l` in `AvgSource.word_noise`.

* `kap_alt`: `κ = 12 ∑ ν² (λ/3 - Δ/2)` for a word with drifts `d` and kicks `λ` that alternate, and
  `κ = ∑ ν² λ` if the word is a palindrome with equal drift arc and kick arc.
* `kap_append`: `κ` is additive over steps with equal drift arc and kick arc.
* DKD, KDK with one evaluation per position, KDK with independent half-kicks, the fourth-order scheme of Yoshida.
* `mean_kap`, `mean_kgam`, `mean_nev`: a trajectory of `m` steps that are DKD or KDK according to fair coins.
-/

open Real MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace ENNReal Nat

namespace RTS.AvgSchemes

open Sampler AvgStep AvgSource FlowSteps Finset

/-! ### The general formula -/

/-- The word `D(d 0) K(l 0) D(d 1) ⋯ K(l (K-1)) D(d K)` with ratios `r e` of the noise arc and the kick arc. -/
def alt (d l r : ℕ → ℝ) : ℕ → List (Sub × ℝ)
  | 0 => [(.drift (d 0), 1)]
  | K + 1 => (alt d l r K) ++ [(.kick (l K), r K), (.drift (d (K + 1)), 1)]

theorem kap_append (Δ : ℝ) (l l' : List (Sub × ℝ)) :
    kap Δ (l ++ l') = kap Δ l + kap (Δ + dsum (sub l) - ksum (sub l)) l' := by
  induction l generalizing Δ with
  | nil => simp [kap, sub, dsum, ksum]
  | cons m l ih =>
    obtain ⟨⟨a⟩ | ⟨a⟩, r⟩ := m
    · simp only [List.cons_append, kap, ih]
      congr 2
      simp only [sub, List.map, dsum, ksum]; ring
    · simp only [List.cons_append, kap, ih, add_assoc]
      congr 3
      simp only [sub, List.map, dsum, ksum]; ring

theorem dsum_append (l l' : List Sub) : dsum (l ++ l') = dsum l + dsum l' := by
  induction l with
  | nil => simp [dsum]
  | cons m l ih => cases m <;> simp only [List.cons_append, dsum, ih, add_assoc]

theorem ksum_append (l l' : List Sub) : ksum (l ++ l') = ksum l + ksum l' := by
  induction l with
  | nil => simp [ksum]
  | cons m l ih => cases m <;> simp only [List.cons_append, ksum, ih, add_assoc]

theorem sub_append (l l' : List (Sub × ℝ)) : sub (l ++ l') = sub l ++ sub l' := by simp [sub]

theorem alt_sums (d l r : ℕ → ℝ) (K : ℕ) :
    dsum (sub (alt d l r K)) = ∑ j ∈ range (K + 1), d j ∧ ksum (sub (alt d l r K)) = ∑ j ∈ range K, l j := by
  induction K with
  | zero => simp [alt, sub, dsum, ksum]
  | succ K ih =>
    rw [alt, sub_append, dsum_append, ksum_append, ih.1, ih.2, sum_range_succ d (K + 1), sum_range_succ l K]
    simp [sub, dsum, ksum]

/-- **The formula for `κ`.** `Δ_e = lead d l e` is the drift arc minus the kick arc before the kick `e`. -/
theorem kap_alt (d l r : ℕ → ℝ) (K : ℕ) : kap 0 (alt d l r K) =
    12 * ∑ e ∈ range K, (l e * r e) ^ 2 * (l e / 3 - Schemes.lead d l e / 2) := by
  induction K with
  | zero => simp [alt, kap]
  | succ K ih =>
    rw [alt, kap_append, ih, (alt_sums d l r K).1, (alt_sums d l r K).2,
      sum_range_succ (fun e => (l e * r e) ^ 2 * (l e / 3 - Schemes.lead d l e / 2)), mul_add, zero_add]
    simp only [kap, Schemes.lead, add_zero]

/-- `res:schemes` for a palindromic step: `κ = ∑ ν_e² λ_e`. -/
theorem kap_palindromic {K : ℕ} {d l r : ℕ → ℝ} (hd : ∀ j ≤ K, d (K - j) = d j)
    (hl : ∀ j < K, l (K - 1 - j) = l j) (hr : ∀ j < K, r (K - 1 - j) = r j)
    (ht : ∑ j ∈ range (K + 1), d j = ∑ j ∈ range K, l j) :
    kap 0 (alt d l r K) = ∑ e ∈ range K, (l e * r e) ^ 2 * l e := by
  rw [kap_alt]
  exact Schemes.kappa_palindromic (n := fun e => l e * r e) hd hl (fun j hj => by rw [hl j hj, hr j hj]) ht

/-! ### Constants of the noise friction and the number of evaluations -/

/-- The noise friction constant `∑ ν_e²`. -/
noncomputable def kgam : List (Sub × ℝ) → ℝ
  | [] => 0
  | (.drift _, _) :: l => kgam l
  | (.kick a, r) :: l => (a * r) ^ 2 + kgam l

/-- The number of kicks, which is the number of score evaluations. -/
def nev : List (Sub × ℝ) → ℕ
  | [] => 0
  | (.drift _, _) :: l => nev l
  | (.kick _, _) :: l => 1 + nev l

theorem kgam_append (l l' : List (Sub × ℝ)) : kgam (l ++ l') = kgam l + kgam l' := by
  induction l with
  | nil => simp [kgam]
  | cons m l ih =>
    obtain ⟨⟨a⟩ | ⟨a⟩, r⟩ := m <;> simp only [List.cons_append, kgam, ih, add_assoc]

theorem nev_append (l l' : List (Sub × ℝ)) : nev (l ++ l') = nev l + nev l' := by
  induction l with
  | nil => simp [nev]
  | cons m l ih =>
    obtain ⟨⟨a⟩ | ⟨a⟩, r⟩ := m <;> simp only [List.cons_append, nev, ih, add_assoc]

/-- `m` copies of a step. -/
def reps (l : List (Sub × ℝ)) : ℕ → List (Sub × ℝ)
  | 0 => []
  | m + 1 => reps l m ++ l

/-- For a step with equal drift arc and kick arc the constants of `m` steps are `m` times those of one step. -/
theorem reps_const (l : List (Sub × ℝ)) (hl : dsum (sub l) = ksum (sub l)) (m : ℕ) :
    kap 0 (reps l m) = m * kap 0 l ∧ kgam (reps l m) = m * kgam l ∧ nev (reps l m) = m * nev l ∧
      dsum (sub (reps l m)) = ksum (sub (reps l m)) := by
  induction m with
  | zero => simp [reps, kap, kgam, nev, sub, dsum, ksum]
  | succ m ih =>
    obtain ⟨a, b, c, d⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [reps, kap_append, a, d]; push_cast; simp; ring
    · rw [reps, kgam_append, b]; push_cast; ring
    · rw [reps, nev_append, c]; ring
    · rw [reps, sub_append, dsum_append, ksum_append, d, hl]

/-! ### The listed schemes -/

/-- One KDK step with independent noise in its two half-kicks. -/
noncomputable def kdk : List (Sub × ℝ) := [(.kick (1 / 2), 1), (.drift 1, 1), (.kick (1 / 2), 1)]

/-- The regrouped step of KDK with one evaluation per position. -/
def dk : List (Sub × ℝ) := [(.drift 1, 1), (.kick 1, 1)]

/-- `m + 1` KDK steps with one evaluation per position: the interior half-kicks are merged. -/
noncomputable def cached (m : ℕ) : List (Sub × ℝ) :=
  (.kick (1 / 2), 1) :: (reps dk m ++ [(.drift 1, 1), (.kick (1 / 2), 1)])

/-- The palindromic step with drifts `θ/2, (1-θ)/2, (1-θ)/2, θ/2` and kicks `θ, 1-2θ, θ`. -/
noncomputable def yoshida (θ : ℝ) : List (Sub × ℝ) :=
  [(.drift (θ / 2), 1), (.kick θ, 1), (.drift ((1 - θ) / 2), 1), (.kick (1 - 2 * θ), 1), (.drift ((1 - θ) / 2), 1),
    (.kick θ, 1), (.drift (θ / 2), 1)]

theorem const_dkd : kap 0 (dkd 1) = 1 ∧ kgam (dkd 1) = 1 ∧ nev (dkd 1) = 1 ∧ dsum (sub (dkd 1)) = 1 ∧
    ksum (sub (dkd 1)) = 1 := by
  refine ⟨kap_dkd, ?_, ?_, ?_, ?_⟩ <;> simp [kgam, nev, sub, dkd, DKD, dsum, ksum] <;> norm_num

theorem const_kdk : kap 0 kdk = 1 / 4 ∧ kgam kdk = 1 / 2 ∧ nev kdk = 2 ∧ dsum (sub kdk) = 1 ∧ ksum (sub kdk) = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [kap, kgam, nev, sub, kdk, dsum, ksum] <;> norm_num

/-- After the opening half-kick the offset is `-1/2`, and every regrouped step `D K` has the constant `1` and the same
offset at its end. -/
theorem const_dk (m : ℕ) : kap (-(1 / 2)) (reps dk m) = m ∧ kgam (reps dk m) = m ∧ nev (reps dk m) = m ∧
    dsum (sub (reps dk m)) = m ∧ ksum (sub (reps dk m)) = m := by
  induction m with
  | zero => simp [reps, kap, kgam, nev, sub, dsum, ksum]
  | succ m ih =>
    obtain ⟨a, b, c, d, e⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [reps, kap_append, a, d, e]; simp [dk, kap]; norm_num
    · rw [reps, kgam_append, b]; simp [dk, kgam]
    · rw [reps, nev_append, c]; simp [dk, nev]
    · rw [reps, sub_append, dsum_append, d]; simp [dk, sub, dsum]
    · rw [reps, sub_append, ksum_append, e]; simp [dk, sub, ksum]

/-- A trajectory of `m + 1` KDK steps with one evaluation per position: the opening half-kick has weight `1/2`, each of
the `m` merged kicks weight `1`, and the closing half-kick weight `-1/4`. -/
theorem const_cached (m : ℕ) : kap 0 (cached m) = 1 / 2 + m - 1 / 4 ∧ kgam (cached m) = m + 1 / 2 ∧
    nev (cached m) = m + 2 ∧ dsum (sub (cached m)) = m + 1 ∧ ksum (sub (cached m)) = m + 1 := by
  obtain ⟨a, b, c, d, e⟩ := const_dk m
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [cached, kap, kap_append, zero_sub, a, d, e]; simp [kap]; norm_num; ring
  · rw [cached, kgam, kgam_append, b]; simp [kgam]; norm_num; ring
  · rw [cached, nev, nev_append, c]; simp [nev]; ring
  · have : sub (cached m) = .kick (1 / 2) :: (sub (reps dk m) ++ [.drift 1, .kick (1 / 2)]) := by simp [cached, sub]
    rw [this, dsum, dsum_append, d]; simp [dsum]
  · have : sub (cached m) = .kick (1 / 2) :: (sub (reps dk m) ++ [.drift 1, .kick (1 / 2)]) := by simp [cached, sub]
    rw [this, ksum, ksum_append, e]; simp [ksum]; ring

/-- The fourth-order composition with `θ = 1/(2 - 2^{1/3})` has `κ = 0`. -/
theorem const_yoshida {θ g : ℝ} (hg : g ^ 3 = 2) (hθ : θ * (2 - g) = 1) :
    kap 0 (yoshida θ) = 0 ∧ kgam (yoshida θ) = 2 * θ ^ 2 + (1 - 2 * θ) ^ 2 ∧ nev (yoshida θ) = 3 ∧
      dsum (sub (yoshida θ)) = 1 ∧ ksum (sub (yoshida θ)) = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h1 : 1 - 2 * θ = -(g * θ) := by linarith
    have h2 : kap 0 (yoshida θ) = 2 * θ ^ 3 + (1 - 2 * θ) ^ 3 := by simp [kap, yoshida]; ring
    rw [h2, h1]; linear_combination -θ ^ 3 * hg
  · simp [kgam, yoshida]; ring
  · simp [nev, yoshida]
  · simp [sub, yoshida, dsum]; ring
  · simp [sub, yoshida, ksum]; ring

/-! ### Random choice of the step -/

/-- The word of a trajectory whose steps are DKD (`true`) or KDK (`false`). The first argument says that the closing
half-kick of a KDK step is still to be done. Two KDK steps in a row share the evaluation at their common position. -/
noncomputable def rword : Bool → List Bool → List (Sub × ℝ)
  | false, [] => []
  | true, [] => [(.kick (1 / 2), 1)]
  | false, true :: l => dkd 1 ++ rword false l
  | false, false :: l => (.kick (1 / 2), 1) :: (.drift 1, 1) :: rword true l
  | true, true :: l => (.kick (1 / 2), 1) :: (dkd 1 ++ rword false l)
  | true, false :: l => (.kick 1, 1) :: (.drift 1, 1) :: rword true l

/-- The mean of a function of `m` independent fair coins. -/
noncomputable def coin (f : List Bool → ℝ) : ℕ → ℝ
  | 0 => f []
  | m + 1 => (coin (fun l => f (true :: l)) m + coin (fun l => f (false :: l)) m) / 2

theorem coin_affine (f : List Bool → ℝ) (a b : ℝ) (m : ℕ) : coin (fun l => a + b * f l) m = a + b * coin f m := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih => rw [coin, coin, ih, ih]; ring

theorem coin_add (f : List Bool → ℝ) (a : ℝ) (m : ℕ) : coin (fun l => a + f l) m = a + coin f m := by
  have := coin_affine f a 1 m; simpa using this

/-- `coin` is the average over all sequences of length `m`. -/
theorem coin_eq (f : List Bool → ℝ) (m : ℕ) : coin f m = (∑ c : Fin m → Bool, f (List.ofFn c)) / 2 ^ m := by
  induction m generalizing f with
  | zero => simp [coin]
  | succ m ih =>
    rw [coin, ih, ih, ← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type]
    simp [Fin.consEquiv, List.ofFn_succ, pow_succ]
    ring

theorem kap_step (l : List Bool) :
    kap 0 (rword false (true :: l)) = 1 + kap 0 (rword false l) ∧
    kap 0 (rword false (false :: l)) = 1 / 2 + kap (1 / 2) (rword true l) ∧
    kap (1 / 2) (rword true (true :: l)) = 3 / 4 + kap 0 (rword false l) ∧
    kap (1 / 2) (rword true (false :: l)) = 1 + kap (1 / 2) (rword true l) := by
  obtain ⟨a, -, -, b, c⟩ := const_dkd
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [rword, kap_append, a, b, c]; norm_num
  · rw [rword, kap, kap]; norm_num
  · rw [rword, kap, kap_append, sub_self, a, b, c]; norm_num; ring
  · rw [rword, kap, kap]; norm_num

/-- **Mean of `κ` over the coins**: `(13 m - 3)/16` for `m ≥ 1` steps, an increment of `13/16` per step. -/
theorem mean_kap (m : ℕ) : coin (fun l => kap 0 (rword false l)) (m + 1) = 13 / 16 * (m + 1) - 3 / 16 ∧
    coin (fun l => kap (1 / 2) (rword true l)) (m + 1) = 13 / 16 * (m + 1) - 1 / 16 := by
  induction m with
  | zero =>
    simp only [coin, kap_step]
    simp only [rword, kap]
    norm_num
  | succ m ih =>
    constructor
    · rw [coin]
      simp only [kap_step, coin_add]
      rw [ih.1, ih.2]; push_cast; ring
    · rw [coin]
      simp only [kap_step, coin_add]
      rw [ih.1, ih.2]; push_cast; ring

theorem kgam_step (l : List Bool) :
    kgam (rword false (true :: l)) = 1 + kgam (rword false l) ∧
    kgam (rword false (false :: l)) = 1 / 4 + kgam (rword true l) ∧
    kgam (rword true (true :: l)) = 5 / 4 + kgam (rword false l) ∧
    kgam (rword true (false :: l)) = 1 + kgam (rword true l) := by
  obtain ⟨-, a, -, -, -⟩ := const_dkd
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [rword, kgam_append, a]
  · rw [rword, kgam, kgam]; norm_num
  · rw [rword, kgam, kgam_append, a]; norm_num; ring
  · rw [rword, kgam, kgam]; norm_num

/-- Mean of the noise friction constant: `(7 m - 1)/8` for `m ≥ 1` steps, an increment of `7/8` per step. -/
theorem mean_kgam (m : ℕ) : coin (fun l => kgam (rword false l)) (m + 1) = 7 / 8 * (m + 1) - 1 / 8 ∧
    coin (fun l => kgam (rword true l)) (m + 1) = 7 / 8 * (m + 1) + 3 / 8 := by
  induction m with
  | zero =>
    simp only [coin, kgam_step]
    simp only [rword, kgam]
    norm_num
  | succ m ih =>
    constructor
    · rw [coin]
      simp only [kgam_step, coin_add]
      rw [ih.1, ih.2]; push_cast; ring
    · rw [coin]
      simp only [kgam_step, coin_add]
      rw [ih.1, ih.2]; push_cast; ring

theorem nev_step (l : List Bool) :
    (nev (rword false (true :: l)) : ℝ) = 1 + nev (rword false l) ∧
    (nev (rword false (false :: l)) : ℝ) = 1 + nev (rword true l) ∧
    (nev (rword true (true :: l)) : ℝ) = 2 + nev (rword false l) ∧
    (nev (rword true (false :: l)) : ℝ) = 1 + nev (rword true l) := by
  obtain ⟨-, -, a, -, -⟩ := const_dkd
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [rword, nev_append, a]; push_cast; ring
  · rw [rword, nev, nev]; push_cast; ring
  · rw [rword, nev, nev_append, a]; push_cast; ring
  · rw [rword, nev, nev]; push_cast; ring

/-- Mean number of evaluations: `(5 m + 1)/4` for `m ≥ 1` steps, an increment of `5/4` per step. -/
theorem mean_nev (m : ℕ) : coin (fun l => (nev (rword false l) : ℝ)) (m + 1) = 5 / 4 * (m + 1) + 1 / 4 ∧
    coin (fun l => (nev (rword true l) : ℝ)) (m + 1) = 5 / 4 * (m + 1) + 3 / 4 := by
  induction m with
  | zero =>
    simp only [coin, nev_step]
    simp only [rword, nev]
    norm_num
  | succ m ih =>
    constructor
    · rw [coin]
      simp only [nev_step, coin_add]
      rw [ih.1, ih.2]; push_cast; ring
    · rw [coin]
      simp only [nev_step, coin_add]
      rw [ih.1, ih.2]; push_cast; ring

end RTS.AvgSchemes
