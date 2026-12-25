import RTS.Accuracy.Epochs.RandomOrderBias
import RTS.Accuracy.Epochs.AlgorithmShuffledData

/-!
# Data in uniformly random order, without damping (paper: `thm:epochs`)

`shuffled_coef` gives the coefficient of `h²` in terms of the errors `ξ d` of the scores of the `N` data points. It is the one of
the full gradient plus `(m² - 1) / (6 (N - 1))` times the mean of the velocity derivative of the solution `φ` of the Poisson
equation along the mean of `(ξ_d·∇) ξ_d` over the data. An epoch has `m` batches of equal size. `forward_backward_coef` is the
same formula for epochs that pass through the `m` batches forward and then backward. Both follow from `EpoRand.random_order` and
the mean of `(σ·∇) σ` for the sum `σ` of the errors over a set of places in a uniformly random list (`part_slf`).
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal

namespace RTS.EpoShuffle

open StepExpansion ChainGenerator StepBias EpoWord EpoLaw EpoMain EpoCases EpoData EpoCoef EpoRand EpoCoeff BatchVar BatchNoReplace
open CutSharp (BD bd_av)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {D K : Type*} [Fintype D] [DecidableEq D] [Fintype K] [DecidableEq K] {m : ℕ} {ξ : D → E → E}

/-- The blocks of a list of the data. -/
def blk (σ : Fin m × K ≃ D) (i : Fin m) : K → D := fun k => σ (i, k)

/-- The error of the mean score of a batch. -/
noncomputable def bn (ξ : D → E → E) (b : K → D) (x : E) : E := av (fun d => ξ d x) b

/-- The mean of `(ξ_d·∇) ξ_d` over the data. -/
noncomputable def dslf (ξ : D → E → E) (x : E) : E := (Fintype.card D : ℝ)⁻¹ • ∑ d, fderiv ℝ (ξ d) x (ξ d x)

/-- The sum of the errors at the places `P` of the list, divided by the size of a batch. -/
noncomputable def part (ξ : D → E → E) (σ : Fin m × K ≃ D) (P : Finset (Fin m × K)) (x : E) : E :=
  (Fintype.card K : ℝ)⁻¹ • ∑ a ∈ P, ξ (σ a) x

/-- **The mean of `(σ·∇) σ`** for the errors at `card P` places of a uniformly random list of the data. The factor is the one of a
sample without replacement. -/
theorem part_slf (hξ : ∀ d, BD (ξ d)) (hN : 2 ≤ Fintype.card D) (hD : Fintype.card D = m * Fintype.card K)
    (z : ∀ x, ∑ d, ξ d x = 0) (P : Finset (Fin m × K)) (x : E) :
    ∑ σ : Fin m × K ≃ D, pe m K D σ • fderiv ℝ (part ξ σ P) x (part ξ σ P x) =
      ((#P : ℝ) * (Fintype.card D - #P) / ((Fintype.card K : ℝ) ^ 2 * (Fintype.card D - 1))) • dslf ξ x := by
  have N2 : (2 : ℝ) ≤ Fintype.card D := by exact_mod_cast hN
  have n0 : (Fintype.card D : ℝ) ≠ 0 := by linarith
  have n1 : (Fintype.card D : ℝ) - 1 ≠ 0 := by linarith
  have K0 : (Fintype.card K : ℝ) ≠ 0 := fun h => by
    have : Fintype.card K = 0 := by exact_mod_cast h
    rw [this, mul_zero] at hD; omega
  have df : ∀ d, HasFDerivAt (ξ d) (fderiv ℝ (ξ d) x) x := fun d =>
    (((hξ d).1.differentiable (by simp)).differentiableAt).hasFDerivAt
  have dz : ∑ d, fderiv ℝ (ξ d) x = 0 := by
    rw [← (HasFDerivAt.fun_sum (u := univ) fun d _ => df d).fderiv, show (fun x => ∑ d, ξ d x) = fun _ => 0 from funext z]; simp
  let G : D → D → E := fun c d => fderiv ℝ (ξ c) x (ξ d x)
  have g1 : ∀ a, ∑ σ : Fin m × K ≃ D, pe m K D σ • G (σ a) (σ a) = dslf ξ x := fun a => by
    have := (pe_sym (m := m) (K := K) (D := D)).one (fun d => G d d) a
    rw [(pe_wt hD).one, one_smul] at this
    rw [dslf, ← this, smul_smul, inv_mul_cancel₀ n0, one_smul]
  have g2 : ∀ a b, a ≠ b → ∑ σ : Fin m × K ≃ D, pe m K D σ • G (σ a) (σ b) =
      (-((Fintype.card D : ℝ) - 1)⁻¹) • dslf ξ x := fun a b hab => by
    have := (pe_sym (m := m) (K := K) (D := D)).pair (fun c d => G c d - G c c) (fun a => sub_self _) a b
    have ne : ∀ σ : Fin m × K ≃ D, σ a ≠ σ b := fun σ h => hab (σ.injective h)
    simp only [if_neg (ne _), mul_one, (pe_wt hD).one, one_smul, smul_sub, sum_sub_distrib, g1] at this
    have t : ∑ c, ∑ d, G c d = 0 := by
      rw [Finset.sum_comm]
      exact sum_eq_zero fun d _ => by
        change ∑ c, fderiv ℝ (ξ c) x (ξ d x) = 0
        rw [← _root_.sum_apply, dz]; rfl
    have t' : ∑ c, ∑ _d : D, G c c = (Fintype.card D : ℝ) • (Fintype.card D : ℝ) • dslf ξ x := by
      simp only [sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ, ← smul_sum]
      rw [dslf, smul_smul (Fintype.card D : ℝ) (Fintype.card D : ℝ)⁻¹, mul_inv_cancel₀ n0, one_smul]
    rw [t, t', zero_sub] at this
    have q := congrArg (fun y => ((Fintype.card D * (Fintype.card D - 1) : ℝ)⁻¹) • y) this
    simp only [smul_sub, smul_smul, inv_mul_cancel₀ (mul_ne_zero n0 n1), one_smul, smul_neg] at q
    rw [sub_eq_iff_eq_add.mp q]
    nth_rewrite 2 [← one_smul ℝ (dslf ξ x)]
    rw [← neg_smul, ← add_smul]
    congr 1
    field_simp; ring
  have s : ∀ a ∈ P, ∑ b ∈ P, ∑ σ : Fin m × K ≃ D, pe m K D σ • G (σ a) (σ b) =
      (1 - ((#P : ℝ) - 1) * ((Fintype.card D : ℝ) - 1)⁻¹) • dslf ξ x := fun a ha => by
    rw [← add_sum_erase _ _ ha, g1, sum_congr rfl fun b hb => g2 a b (ne_of_mem_erase hb).symm, sum_const,
      card_erase_of_mem ha, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_sub (card_pos.mpr ⟨a, ha⟩), Nat.cast_one]
    module
  have l : ∀ σ : Fin m × K ≃ D, pe m K D σ • fderiv ℝ (part ξ σ P) x (part ξ σ P x) =
      ((Fintype.card K : ℝ)⁻¹ * (Fintype.card K : ℝ)⁻¹) • ∑ a ∈ P, ∑ b ∈ P, pe m K D σ • G (σ a) (σ b) := fun σ => by
    have e : fderiv ℝ (part ξ σ P) x = (Fintype.card K : ℝ)⁻¹ • ∑ a ∈ P, fderiv ℝ (ξ (σ a)) x :=
      ((HasFDerivAt.fun_sum (u := P) fun a _ => df (σ a)).const_smul (Fintype.card K : ℝ)⁻¹).fderiv
    have q : ∑ a ∈ P, fderiv ℝ (ξ (σ a)) x (∑ b ∈ P, ξ (σ b) x) = ∑ a ∈ P, ∑ b ∈ P, G (σ a) (σ b) :=
      sum_congr rfl fun a _ => _root_.map_sum _ _ _
    rw [e, part, map_smul, smul_apply, _root_.sum_apply, q]
    simp only [← smul_sum, smul_smul]
    congr 1; ring
  simp only [l]
  rw [← smul_sum, Finset.sum_comm]
  have r : ∀ a ∈ P, ∑ σ : Fin m × K ≃ D, ∑ b ∈ P, pe m K D σ • G (σ a) (σ b) =
      (1 - ((#P : ℝ) - 1) * ((Fintype.card D : ℝ) - 1)⁻¹) • dslf ξ x := fun a ha => by rw [Finset.sum_comm, s a ha]
  rw [sum_congr rfl r, sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul]
  congr 1
  field_simp; ring

/-- The places of the first `j` blocks. -/
def fst (m : ℕ) (K : Type*) [Fintype K] (j : ℕ) : Finset (Fin m × K) := (univ.filter fun i : Fin m => i.1 < j) ×ˢ univ

omit [DecidableEq K] in
theorem card_fst {j : ℕ} (hj : j ≤ m) : #(fst m K j) = j * Fintype.card K := by
  rw [fst, card_product, card_univ, Fin.card_filter_val_lt, min_eq_right hj]

omit [Fintype D] [DecidableEq D] [DecidableEq K] in
/-- The errors of the first `j` batches. -/
theorem take_part (σ : Fin m × K ≃ D) (j : ℕ) : nS (bn ξ) ((List.ofFn (blk σ)).take j) = part ξ σ (fst m K j) := funext fun x => by
  rw [nS, List.map_take, List.map_ofFn, List.sum_take_ofFn, part, fst, sum_product, smul_sum]; rfl

/-- **The mean of `(σ_j·∇) σ_j`** for the errors of the first `j` batches of a uniformly random list. -/
theorem take_slf (hξ : ∀ d, BD (ξ d)) (hN : 2 ≤ Fintype.card D) (hD : Fintype.card D = m * Fintype.card K)
    (z : ∀ x, ∑ d, ξ d x = 0) {j : ℕ} (hj : j ≤ m) (x : E) :
    ∑ σ : Fin m × K ≃ D, pe m K D σ • slf (nS (bn ξ)) ((List.ofFn (blk σ)).take j) x =
      ((j : ℝ) * (m - j) / (Fintype.card D - 1)) • dslf ξ x := by
  have a := part_slf hξ hN hD z (fst m K j) x
  simp only [slf, take_part, a]
  congr 1
  have K0 : (Fintype.card K : ℝ) ≠ 0 := fun h => by
    have : Fintype.card K = 0 := by exact_mod_cast h
    rw [this, mul_zero] at hD; omega
  have N2 : (2 : ℝ) ≤ Fintype.card D := by exact_mod_cast hN
  have n1 : (Fintype.card D : ℝ) - 1 ≠ 0 := by linarith
  rw [card_fst hj, div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 K0) n1) n1]
  have hD' : (Fintype.card D : ℝ) = m * Fintype.card K := by exact_mod_cast hD
  rw [hD']; push_cast; ring

theorem sum_quad (c : ℝ) (k : ℕ) : ∑ j ∈ range k, (j : ℝ) * (c - j) = c * (k * (k - 1) / 2) - (k - 1) * k * (2 * k - 1) / 6 := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih]; push_cast; ring

/-- The error of a batch has mean zero. -/
theorem block_mean (z : ∀ x, ∑ d, ξ d x = 0) (i : Fin m) (x : E) : ∑ σ : Fin m × K ≃ D, pe m K D σ • bn ξ (blk σ i) x = 0 := by
  by_cases hD : Nonempty D
  · have n0 : (Fintype.card D : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have a : ∀ k : K, ∑ σ : Fin m × K ≃ D, pe m K D σ • ξ (σ (i, k)) x = 0 := fun k => by
      have := (pe_sym (m := m) (K := K) (D := D)).one (fun d => ξ d x) (i, k)
      rw [z, smul_zero] at this
      exact (smul_eq_zero.mp this).resolve_left n0
    simp only [bn, av, blk, smul_comm (pe m K D _), ← smul_sum]
    simp only [smul_sum]
    rw [Finset.sum_comm]
    exact sum_eq_zero fun k _ => by simp only [smul_comm (pe m K D _), ← smul_sum, a, smul_zero]
  · have : IsEmpty D := not_nonempty_iff.mp hD
    exact sum_eq_zero fun σ _ => by
      have : bn ξ (blk σ i) x = 0 := by
        have : ∑ k, ξ (blk σ i k) x = 0 := sum_eq_zero fun k _ => (IsEmpty.false (blk σ i k)).elim
        rw [bn, av, this, smul_zero]
      rw [this, smul_zero]

/-- The mean over the steps from the means at the single steps. -/
theorem macc_eq {β Ω : Type*} [Fintype Ω] {p : Ω → ℝ} {k : ℕ} {v : Ω → Fin k → β} {n : β → E → E} {x d : E} {c : ℕ → ℝ}
    (h : ∀ j < k, ∑ ω, p ω • slf (nS n) ((List.ofFn (v ω)).take j) x = c j • d) :
    macc p v n x = ((k : ℝ)⁻¹ * ∑ j ∈ range k, c j) • d := by
  simp only [macc, smul_comm (p _), ← smul_sum]
  simp only [smul_sum]
  rw [Finset.sum_comm, mul_sum, sum_smul]
  refine sum_congr rfl fun j hj => ?_
  simp only [smul_comm (p _) ((k : ℝ)⁻¹), ← smul_sum]
  rw [h j (mem_range.mp hj), smul_smul]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {Γ : Set E} {N : E × E → ℝ} {pr : Measure E} {s : E → E}
  {γ : ℝ} [MeasurableSpace (K → D)] [MeasurableSingletonClass (K → D)]

/-- **Shuffled data without damping: the coefficient of `h²`.** Every epoch passes through the `N = card D` data points in a new
uniformly random order, in `m` batches of the size `card K`. The bias is `h² b + O(h³)`, and `b` is the coefficient of the full
gradient plus the mean of the velocity derivative of `φ` along `(m² - 1) / (6 (N - 1))` times the mean of `(ξ_d·∇) ξ_d` over the
data. -/
theorem shuffled_coef (G : Target N Γ pr s γ) (hξ : ∀ d, BD (ξ d)) (pξ : ∀ d, ∀ g ∈ Γ, ∀ x, ξ d (x + g) = ξ d x)
    (z : ∀ x, ∑ d, ξ d x = 0) (m0 : 0 < m) (hN : 2 ≤ Fintype.card D) (hD : Fintype.card D = m * Fintype.card K) :
    SecondWith N Γ pr s γ (fun x => (((m : ℝ) ^ 2 - 1) / (6 * (Fintype.card D - 1))) • dslf ξ x)
      (epoch s (fun (b : K → D) x => av (fun d => ξ d x) b) (fun _ _ _ => 1) γ (pe m K D) pass) := by
  have m1 : (m : ℝ) ≠ 0 := by exact_mod_cast m0.ne'
  have n1 : (Fintype.card D : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ Fintype.card D := by exact_mod_cast hN
    linarith
  have ze : ∀ (σ : Fin m × K ≃ D) x, ∑ i, bn ξ (blk σ i) x = 0 := fun σ x => by
    have := pass_sum z σ x
    change ((List.ofFn (blk σ)).map fun b => bn ξ b x).sum = 0 at this
    rwa [List.map_ofFn, List.sum_ofFn] at this
  have A := random_order G (n := bn ξ) (v := blk (m := m) (K := K) (D := D)) (fun b => bd_av hξ b)
    (fun b g hg x => by simp only [bn, pξ _ g hg]) (pe_wt hD) m0 ze (fun i x => block_mean z i x)
  have e : macc (pe m K D) (blk (m := m) (K := K) (D := D)) (bn ξ) =
      fun x => (((m : ℝ) ^ 2 - 1) / (6 * (Fintype.card D - 1))) • dslf ξ x := funext fun x => by
    rw [macc_eq fun j hj => take_slf hξ hN hD z (mem_range.mp (mem_range.mpr hj)).le x, ← sum_div, sum_quad]
    congr 1
    field_simp; ring
  rw [e] at A
  exact A

/-- **Forward and backward: the coefficient of `h²`.** Every epoch passes through the batches of a new uniformly random order and
then through the same batches in the opposite order. The coefficient is the one of `shuffled_coef`. -/
theorem forward_backward_coef (G : Target N Γ pr s γ) (hξ : ∀ d, BD (ξ d)) (pξ : ∀ d, ∀ g ∈ Γ, ∀ x, ξ d (x + g) = ξ d x)
    (z : ∀ x, ∑ d, ξ d x = 0) (m0 : 0 < m) (hN : 2 ≤ Fintype.card D) (hD : Fintype.card D = m * Fintype.card K) :
    SecondWith N Γ pr s γ (fun x => (((m : ℝ) ^ 2 - 1) / (6 * (Fintype.card D - 1))) • dslf ξ x)
      (epoch s (fun (b : K → D) x => av (fun d => ξ d x) b) (fun _ _ _ => 1) γ (pe m K D)
        fun σ => pass σ ++ (pass σ).reverse) := by
  have m1 : (m : ℝ) ≠ 0 := by exact_mod_cast m0.ne'
  have n1 : (Fintype.card D : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ Fintype.card D := by exact_mod_cast hN
    linarith
  let v : (Fin m × K ≃ D) → Fin (m + m) → K → D := fun σ => Fin.append (blk σ) (blk σ ∘ Fin.rev)
  have wv : ∀ σ, List.ofFn (v σ) = pass σ ++ (pass σ).reverse := fun σ => by
    rw [List.ofFn_fin_append]
    refine congrArg (EpoCases.pass σ ++ ·) (List.ext_getElem (by simp [pass_len]) fun i h1 h2 => ?_)
    rw [List.getElem_reverse, List.getElem_ofFn]
    simp only [EpoCases.pass, List.getElem_ofFn, List.length_ofFn, Function.comp_apply]
    refine congrArg (blk σ) (Fin.ext ?_)
    simp only [Fin.val_rev]; omega
  have ps : ∀ (σ : Fin m × K ≃ D) x, nS (bn ξ) (pass σ) x = 0 := fun σ x => pass_sum z σ x
  have ze : ∀ (σ : Fin m × K ≃ D) x, ∑ i, bn ξ (v σ i) x = 0 := fun σ x => by
    have := back_sum (n := bn ξ) (ps σ x)
    rwa [← wv, nS, List.map_ofFn, List.sum_ofFn] at this
  have on : ∀ i x, ∑ σ, pe m K D σ • bn ξ (v σ i) x = 0 := fun i x => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [v, Fin.append_left]; exact block_mean z i x
    · simp only [v, Fin.append_right, Function.comp_apply]; exact block_mean z i.rev x
  have A := random_order G (n := bn ξ) (v := v) (fun b => bd_av hξ b) (fun b g hg x => by simp only [bn, pξ _ g hg]) (pe_wt hD)
    (by omega) ze on
  -- the errors after `m + i` steps are minus those after `m - i` steps
  have bk : ∀ (σ : Fin m × K ≃ D) i x, i ≤ m → slf (nS (bn ξ)) ((List.ofFn (v σ)).take (m + i)) x =
      slf (nS (bn ξ)) ((List.ofFn (blk σ)).take (m - i)) x := fun σ i x hi => by
    have f : nS (bn ξ) ((List.ofFn (v σ)).take (m + i)) = fun x => -nS (bn ξ) ((List.ofFn (blk σ)).take (m - i)) x := funext fun x => by
      have l : (pass σ).length = m := pass_len σ
      have a : nS (bn ξ) ((pass σ).take (m - i)) x + nS (bn ξ) ((pass σ).drop (m - i)) x = 0 := by
        rw [← ps σ x, nS, nS, nS, ← List.sum_append, ← List.map_append, List.take_append_drop]
      rw [wv]
      have t : (pass σ ++ (pass σ).reverse).take (m + i) = pass σ ++ ((pass σ).drop (m - i)).reverse := by
        rw [List.take_append, l, List.take_of_length_le (by omega), Nat.add_sub_cancel_left, List.take_reverse, l]
      rw [t, nS, List.map_append, List.sum_append, List.map_reverse, List.sum_reverse]
      change nS (bn ξ) (pass σ) x + nS (bn ξ) ((pass σ).drop (m - i)) x = -nS (bn ξ) ((pass σ).take (m - i)) x
      rw [ps, zero_add]; exact eq_neg_of_add_eq_zero_right a
    rw [slf, f, slf, fderiv_fun_neg]; simp
  have fw : ∀ (σ : Fin m × K ≃ D) j, j ≤ m → (List.ofFn (v σ)).take j = (List.ofFn (blk σ)).take j := fun σ j hj => by
    rw [wv, List.take_append_of_le_length (by rw [pass_len]; exact hj)]; rfl
  have e : macc (pe m K D) v (bn ξ) =
      fun x => (((m : ℝ) ^ 2 - 1) / (6 * (Fintype.card D - 1))) • dslf ξ x := funext fun x => by
    have h : ∀ j < m + m, ∑ σ, pe m K D σ • slf (nS (bn ξ)) ((List.ofFn (v σ)).take j) x =
        ((if j < m then (j : ℝ) * (m - j) else ((j : ℝ) - m) * (m - (j - m))) / (Fintype.card D - 1)) • dslf ξ x := fun j hj => by
      split_ifs with k
      · simp only [fw _ j k.le]; exact take_slf hξ hN hD z k.le x
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp k)
        simp only [bk _ i x (by omega)]
        rw [take_slf hξ hN hD z (Nat.sub_le m i) x, Nat.cast_sub (by omega)]
        congr 2; push_cast; ring
    rw [macc_eq h, ← sum_div, sum_range_add]
    have s1 : ∑ j ∈ range m, (if j < m then (j : ℝ) * (m - j) else ((j : ℝ) - m) * (m - (j - m))) = ∑ j ∈ range m, (j : ℝ) * (m - j) :=
      sum_congr rfl fun j hj => if_pos (mem_range.mp hj)
    have s2 : ∑ j ∈ range m, (if m + j < m then ((m + j : ℕ) : ℝ) * (m - (m + j : ℕ)) else (((m + j : ℕ) : ℝ) - m) *
        (m - ((m + j : ℕ) - m))) = ∑ j ∈ range m, (j : ℝ) * (m - j) :=
      sum_congr rfl fun j _ => by rw [if_neg (by omega)]; push_cast; ring
    rw [s1, s2, sum_quad]
    congr 1
    push_cast
    field_simp; ring
  rw [e] at A
  have k : (fun σ => List.ofFn (v σ)) = fun σ => EpoCases.pass σ ++ (EpoCases.pass σ).reverse := funext wv
  rw [k] at A
  exact A

end RTS.EpoShuffle
