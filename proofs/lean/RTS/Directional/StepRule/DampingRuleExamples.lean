import RTS.Directional.StepRule.BatchesWithoutReplacement
import RTS.Directional.StepRule.HeavyTailedScores
import RTS.Directional.MiniBatchBias.LogisticRegressionBias

/-!
# Examples for `prop:finite-population`, `prop:heavy-tails` and `prop:no-rule`

`algo_loss` and `algo_rate` apply `HeavyTail.no_rule` and `HeavyTail.rate` to the algorithm itself. In one dimension its
damping is a function of the errors in the batch with values in `[0, 1]` (`law_fac`), and without errors its variance is
`1 - h²/4` (`quiet_var`). `quiet` bounds the chance that `K` batches show no error. `population` applies
`BatchNoReplace.step_rule` to four data points and halves of two different points, `population_rule` applies
`BatchNoReplace.rule` to them, and `logistic` applies `BatchNoReplace.bias` to logistic regression. `tails` applies
`HeavyTail.heavy_sharp`, and `relative` applies `HeavyTail.heavy_rel`.
-/

open Real Finset Filter Topology MeasureTheory
open scoped RealInnerProductSpace

namespace RTS.ExFactors

open BatchVar CutRule NoiseLimit AlgoTwo CutSharp HeavyTail MinibatchInstances

section index

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The law of the chain does not depend on the names of the batches. -/
theorem law_equiv {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B) (p : B → ℝ) (K : B → E →L[ℝ] E) (H : E →L[ℝ] E) (n : B → E)
    (m : E) (h c s : ℝ) (X : Measure (E × E)) (k : ℕ) :
    NoiseLimit.law (fun a => p (e a)) (fun a => K (e a)) H (fun a => n (e a)) m h c s X k =
      NoiseLimit.law p K H n m h c s X k := by
  have : nxt (fun a => p (e a)) (fun a => K (e a)) H (fun a => n (e a)) m h c s = nxt p K H n m h c s := by
    funext Y
    exact Fintype.sum_equiv e _ _ fun a => rfl
  unfold NoiseLimit.law
  rw [this]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The cut of a multiple of the identity. -/
theorem cutm_smul (r ω : ℝ) : cutm ω (r • ContinuousLinearMap.id ℝ E) = min r ω • ContinuousLinearMap.id ℝ E := by
  have sR : ∀ x y : E, ⟪(r • ContinuousLinearMap.id ℝ E) x, y⟫ = ⟪x, (r • ContinuousLinearMap.id ℝ E) y⟫ := fun x y => by
    change ⟪r • x, y⟫ = ⟪x, r • y⟫
    rw [real_inner_smul_left, real_inner_smul_right]
  have e : ∀ i, ev (r • ContinuousLinearMap.id ℝ E) i = r := fun i => by
    rw [ev_form sR]
    change ⟪r • eb (r • ContinuousLinearMap.id ℝ E) i, eb (r • ContinuousLinearMap.id ℝ E) i⟫ = r
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, (eb _).orthonormal.1 i]; ring
  ext x
  have o := diag_one (eb (r • ContinuousLinearMap.id ℝ E)) x
  unfold cutm
  simp only [e]
  rw [diag_apply] at o ⊢
  change _ = min r ω • x
  conv_rhs => rw [← o]
  rw [smul_sum]
  exact sum_congr rfl fun i _ => by rw [one_mul, smul_smul]

end index

/-- Geometric convergence of the second moments on the line. -/
theorem lim_line {L : ℕ → Measure (ℝ × ℝ)} {m V a : ℝ} (h : ∃ C ρ, 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧
    ∀ k : ℕ, |∫ x, ⟪(1 : ℝ), x.1 - m⟫ ^ 2 ∂L k - V| ≤ C * ρ ^ k * a) :
    Tendsto (fun k => ∫ x, (x.1 - m) ^ 2 ∂L k) atTop (𝓝 V) := by
  obtain ⟨C, ρ, -, ρ0, ρ1, k⟩ := h
  simp only [ip, one_mul] at k
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) k ?_
  have := ((tendsto_pow_atTop_nhds_zero_of_lt_one ρ0.le ρ1).const_mul C).mul_const a
  simpa using this

/-! ### The algorithm in one dimension -/

section line

variable {J : Type*} [Fintype J] [DecidableEq J] {h : ℝ}

/-- The noise estimate of one half in one dimension. -/
noncomputable def est (h : ℝ) (g : J → ℝ) : ℝ :=
  h ^ 2 / (2 * (Fintype.card J * (Fintype.card J - 1))) * ∑ j, (g j - (Fintype.card J : ℝ)⁻¹ * ∑ i, g i) ^ 2

omit [DecidableEq J] in
theorem est_nonneg (hN : 2 ≤ Fintype.card J) (g : J → ℝ) : 0 ≤ est h g := by
  have N2 : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hN
  have n1 : 0 < (Fintype.card J : ℝ) - 1 := by linarith
  unfold est; positivity

/-- The damping of the algorithm in one dimension, as a function of the errors in the two halves of the batch. -/
noncomputable def fac (h : ℝ) (g : J ⊕ J → ℝ) : ℝ :=
  1 - (min (est h fun j => g (.inl j)) (3 / 2) + min (est h fun j => g (.inr j)) (3 / 2)) / 4 -
    (min (est h fun j => g (.inl j)) (3 / 2) - min (est h fun j => g (.inr j)) (3 / 2)) ^ 2 / 32

omit [DecidableEq J] in
theorem fac_mem (hN : 2 ≤ Fintype.card J) (g : J ⊕ J → ℝ) : 0 ≤ fac h g ∧ fac h g ≤ 1 :=
  algo_factor (le_min (est_nonneg hN _) (by norm_num)) (min_le_right _ _) (le_min (est_nonneg hN _) (by norm_num))
    (min_le_right _ _)

omit [DecidableEq J] in
theorem fac_zero : fac h (0 : J ⊕ J → ℝ) = 1 := by
  have e : est h (fun _ : J => (0 : ℝ)) = 0 := by simp [est]
  change 1 - (min (est h fun _ : J => (0 : ℝ)) (3 / 2) + min (est h fun _ : J => (0 : ℝ)) (3 / 2)) / 4 -
    (min (est h fun _ : J => (0 : ℝ)) (3 / 2) - min (est h fun _ : J => (0 : ℝ)) (3 / 2)) ^ 2 / 32 = 1
  rw [e, min_eq_left (by norm_num : (0 : ℝ) ≤ 3 / 2)]; norm_num

/-- On the line the estimate from a half is a number. -/
theorem Rb_line {ι : Type*} [Fintype ι] (ξ : ι → ℝ) (β : J → ι) :
    Rb ξ h β = est h (fun j => ξ (β j)) • ContinuousLinearMap.id ℝ ℝ := by
  refine ContinuousLinearMap.ext_ring ?_
  change (1 / 2 : ℝ) • Zh ξ h β 1 = est h (fun j => ξ (β j)) • (1 : ℝ)
  rw [Zh_apply]
  simp only [ip, mul_one, smul_eq_mul, av, est, ← pow_two]
  rw [← mul_assoc, show h ^ 2 / (2 * ((Fintype.card J : ℝ) * (Fintype.card J - 1))) =
    1 / 2 * (h ^ 2 / (Fintype.card J * (Fintype.card J - 1))) by rw [div_mul_div_comm, one_mul]]

/-- **In one dimension the algorithm is a chain of `HeavyTail.no_rule`** with the damping `fac`. The batch consists of two halves
`J`. -/
theorem law_fac (w ξ : Fin 3 → ℝ) (m γ : ℝ) (X : Measure (ℝ × ℝ)) (k : ℕ) :
    ch (fac (J := J) h) w ξ m h (exp (-γ * h)) √(1 - exp (-2 * γ * h)) X k =
      law2 J w ξ (3 / 2) (ContinuousLinearMap.id ℝ ℝ) m h γ X k := by
  unfold ch law2 chain2
  rw [← law_equiv (Equiv.sumArrowEquivProdArrow J J (Fin 3))]
  congr 1
  · funext β
    change ∏ j, w (β j) = (∏ j, w (β (.inl j))) * ∏ j, w (β (.inr j))
    exact Fintype.prod_sum_type _
  · funext β
    change _ = ContinuousLinearMap.id ℝ ℝ - (1 / 2 : ℝ) • Xm (cutm (3 / 2) (Rb ξ h fun j => β (.inl j)))
      (cutm (3 / 2) (Rb ξ h fun j => β (.inr j)))
    rw [Rb_line, Rb_line, cutm_smul, cutm_smul]
    refine ContinuousLinearMap.ext_ring ?_
    simp only [sub_apply, smul_apply, Xm_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one, fac]
    ring
  · funext β
    change av ξ β = (1 / 2 : ℝ) • (av ξ (fun j => β (.inl j)) + av ξ fun j => β (.inr j))
    simp only [av, Fintype.sum_sum_type, Fintype.card_sum, Nat.cast_add, smul_eq_mul]
    rw [← two_mul, mul_inv]; ring

/-- The parameters of the refresh. -/
theorem refresh {γ : ℝ} (hγ : 0 < γ) (h0 : 0 < h) : 0 ≤ exp (-γ * h) ∧ exp (-γ * h) < 1 ∧
    exp (-γ * h) ^ 2 + √(1 - exp (-2 * γ * h)) ^ 2 = 1 ∧ 0 < √(1 - exp (-2 * γ * h)) := by
  have gh : 0 < γ * h := mul_pos hγ h0
  have c1 : exp (-γ * h) < 1 := exp_lt_one_iff.mpr (by linarith)
  have c2 : exp (-2 * γ * h) = exp (-γ * h) ^ 2 := by rw [← exp_nat_mul]; congr 1; push_cast; ring
  have c0 := exp_pos (-γ * h)
  have c3 : 0 < 1 - exp (-γ * h) ^ 2 := by nlinarith
  rw [c2]
  exact ⟨c0.le, c1, by rw [sq_sqrt c3.le]; ring, sqrt_pos.mpr c3⟩

/-- Without errors the variance of the algorithm is `1 - h²/4`. -/
theorem quiet_var (hN : 2 ≤ Fintype.card J) {γ m V₀ : ℝ} (h0 : 0 < h) (h2 : h ^ 2 < 2) (hγ : 0 < γ) {w : Fin 3 → ℝ}
    (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1)
    (t : ∀ X, Fin2 m X → Tendsto (fun k => ∫ x, (x.1 - m) ^ 2 ∂ch (fac (J := J) h) w 0 m h (exp (-γ * h))
      √(1 - exp (-2 * γ * h)) X k) atTop (𝓝 V₀)) : V₀ = 1 - h ^ 2 / 4 := by
  obtain ⟨c0, c1, cs, s0⟩ := refresh hγ h0
  have a := silent (fac (J := J) h) (fun g => (fac_mem hN g).1) (fun g => (fac_mem hN g).2) w0 w1 h0 h2 c0 cs s0
    (BatchNoReplace.fin2_dirac m)
  rw [fac_zero, exact_gradient h2 c0 c1] at a
  exact tendsto_nhds_unique (t _ (BatchNoReplace.fin2_dirac m)) a

/-- **The algorithm cannot be accurate for all scores.** For every step, every friction, every batch size and every value `Z`
of the kick noise there are scores on three points for which the variance of the algorithm is at least
`(1 + (Z / 4) coth (γ h / 2) - ε) (1 - h² / 4)`, and the chance that one of `K₀` batches shows an error is at most `ε`. -/
theorem algo_loss (hN : 2 ≤ Fintype.card J) {γ m Z ε : ℝ} (h0 : 0 < h) (h2 : h ^ 2 < 2) (hγ : 0 < γ) (Z0 : 0 < Z) (ε0 : 0 < ε)
    (K₀ : ℕ) :
    ∃ w ξ : Fin 3 → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i * ξ i = 0 ∧
      h ^ 2 / Fintype.card (J ⊕ J) * ∑ i, w i * ξ i ^ 2 = Z ∧ K₀ * loud (J ⊕ J) w ξ ≤ ε ∧
      ∃ V : ℝ, (1 + Z / 4 * ((1 + exp (-γ * h)) / (1 - exp (-γ * h))) - ε) * (1 - h ^ 2 / 4) ≤ V ∧
        ∀ X, Fin2 m X → Tendsto (fun k => ∫ x, (x.1 - m) ^ 2 ∂law2 J w ξ (3 / 2) (ContinuousLinearMap.id ℝ ℝ) m h γ X k)
          atTop (𝓝 V) := by
  have ne : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨c0, c1, cs, s0⟩ := refresh hγ h0
  obtain ⟨w, ξ, w0, w1, a, b, l, V₀, V, V0, low, t1, t2⟩ := no_rule (J := J ⊕ J) (fac h) (fun g => (fac_mem hN g).1)
    (fun g => (fac_mem hN g).2) (m := m) h0 h2 c0 cs s0 Z0 ε0 K₀
  rw [quiet_var hN h0 h2 hγ w0 w1 t1] at low
  refine ⟨w, ξ, w0, w1, a, b, l, V, low, fun X hX => ?_⟩
  simp only [← law_fac]
  exact t2 X hX

/-- **The order of the loss, for the algorithm itself.** -/
theorem algo_rate (hN : 2 ≤ Fintype.card J) {δ Mδ γ m : ℝ} (δ0 : 0 ≤ δ) (hM : 0 < Mδ) (hγ : 0 < γ) (h0 : 0 < h) (h1 : h ≤ 1)
    (g1 : γ * h ≤ 1) (small : Mδ * h ≤ 4 * γ * Fintype.card (J ⊕ J)) :
    ∃ w ξ : Fin 3 → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i * ξ i = 0 ∧ ∑ i, w i * (ξ i ^ 2) ^ (1 + δ) = Mδ ∧
      ∃ V : ℝ, (1 + 8 / 128 ^ (1 + δ) * (Mδ * h ^ (1 + 2 * δ) / (γ * (Fintype.card (J ⊕ J) : ℝ) ^ (1 + 2 * δ)))) *
          (1 - h ^ 2 / 4) ≤ V ∧
        ∀ X, Fin2 m X → Tendsto (fun k => ∫ x, (x.1 - m) ^ 2 ∂law2 J w ξ (3 / 2) (ContinuousLinearMap.id ℝ ℝ) m h γ X k)
          atTop (𝓝 V) := by
  have ne : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨w, ξ, w0, w1, a, b, V₀, V, V0, low, t1, t2⟩ := rate (J := J ⊕ J) (fac h) (fun g => (fac_mem hN g).1)
    (fun g => (fac_mem hN g).2) (m := m) δ0 hM hγ h0 h1 g1 small
  rw [quiet_var hN h0 (by nlinarith) hγ w0 w1 t1] at low
  refine ⟨w, ξ, w0, w1, a, b, V, low, fun X hX => ?_⟩
  simp only [← law_fac]
  exact t2 X hX

/-- **The chance that `K` batches show no error** is at least `1 - K p`, where `p` is the chance that one batch shows an error. -/
theorem quiet {w : Fin 3 → ℝ} (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (ξ : Fin 3 → ℝ) (K : ℕ) :
    1 - K * loud J w ξ ≤ ∑ b : Fin K → J → Fin 3, pr (pr w) b * if ∀ k j, ξ (b k j) = 0 then (1 : ℝ) else 0 := by
  obtain ⟨q, hq⟩ : ∃ q : (J → Fin 3) → ℝ, q = fun β => if ∀ j, ξ (β j) = 0 then (1 : ℝ) else 0 := ⟨_, rfl⟩
  have e1 : ∑ β : J → Fin 3, pr w β * q β = 1 - loud J w ξ := by
    rw [← pr_sum (J := J) w1, loud, ← sum_sub_distrib]
    refine sum_congr rfl fun β _ => ?_
    rw [hq]; dsimp only; split_ifs <;> ring
  have e2 : ∀ b : Fin K → J → Fin 3, pr (pr w) b * (if ∀ k j, ξ (b k j) = 0 then (1 : ℝ) else 0) =
      ∏ k, pr w (b k) * q (b k) := fun b => by
    rw [prod_mul_distrib, hq]
    congr 1
    by_cases hb : ∀ k j, ξ (b k j) = 0
    · rw [if_pos hb]; exact (prod_eq_one fun k _ => if_pos (hb k)).symm
    · rw [if_neg hb]
      push_neg at hb
      obtain ⟨k, j, kj⟩ := hb
      exact (prod_eq_zero (mem_univ k) (if_neg fun a => kj (a j))).symm
  have e3 : ∑ b : Fin K → J → Fin 3, ∏ k, pr w (b k) * q (b k) = (1 - loud J w ξ) ^ K := by
    have := (Finset.prod_univ_sum (fun _ : Fin K => (univ : Finset (J → Fin 3))) (fun _ β => pr w β * q β)).symm
    simp only [Fintype.piFinset_univ, e1, prod_const, card_univ, Fintype.card_fin] at this
    exact this
  simp only [e2]
  rw [e3]
  have l1 : loud J w ξ ≤ 1 := by
    have : 0 ≤ ∑ β : J → Fin 3, pr w β * q β := sum_nonneg fun β _ => mul_nonneg (pr_nonneg w0 β) (by
      rw [hq]; dsimp only; split_ifs <;> norm_num)
    linarith
  have := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -loud J w ξ) K
  rw [← sub_eq_add_neg] at this
  linarith

end line

/-! ### Batches without replacement -/

section population

/-- The errors of four data points. -/
def pts : Fin 4 → ℝ := ![1, -1, 1, -1]

theorem pts_sum : ∑ i, pts i = 0 := by simp [pts, Fin.sum_univ_four]

theorem pts_norm (i : Fin 4) : ‖pts i‖ ^ 2 = 1 := by fin_cases i <;> simp [pts]

theorem pts_tr : tr (BatchNoReplace.un (Fin 4)) pts = 1 := by
  simp only [tr, pts_norm, mul_one]
  exact BatchNoReplace.un_sum (by simp)

/-- **`prop:finite-population`(iv) applies** to four data points and halves of two different points. There is a largest admissible
step, and for every admissible step up to `2/5` the variance converges to a number between `0.841` and `1.146`. -/
theorem population {m γ : ℝ} (hγ : 0 < γ) : ∃ hmax, 0 < hmax ∧
    (∀ h, 0 < h → (BatchNoReplace.Rule BatchNoReplace.pu (fun β : Fin 2 ↪ Fin 4 => BatchNoReplace.Rw pts 1 β) γ h ↔ h ≤ hmax)) ∧
    ∀ h, 0 < h → h ≤ hmax → h ≤ 2 / 5 → ∃ V, 0.841 ≤ V ∧ V ≤ 1.146 ∧ ∀ X, Fin2 m X →
      Tendsto (fun k => ∫ x, (x.1 - m) ^ 2 ∂BatchNoReplace.law (Fin 2) pts (3 / 2) (ContinuousLinearMap.id ℝ ℝ) m h γ X k)
        atTop (𝓝 V) := by
  obtain ⟨I, hI, a, b⟩ := BatchNoReplace.step_rule (J := Fin 2) (m := m) (H := ContinuousLinearMap.id ℝ ℝ) (by simp) (by simp)
    pts_sum (fun x y => rfl) (fun x hx => by
      change 0 < ⟪x, x⟫
      rw [real_inner_self_eq_norm_sq]; positivity) hγ
  obtain ⟨hmax, p, r⟩ := b (by rw [pts_tr]; exact one_pos) (by simp)
  have I1 : ⟪(1 : ℝ), I 1⟫ = 1 := by
    have : I 1 = 1 := hI 1
    rw [this, ip, one_mul]
  refine ⟨hmax, p, r, fun h h0 l1 l2 => ?_⟩
  obtain ⟨T, t1, -, t2⟩ := a h h0 (fun x => by
    change h ^ 2 * ⟪x, x⟫ ≤ _
    rw [real_inner_self_eq_norm_sq]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _))
  have := t2 ((r h h0).mpr l1) 1
  rw [I1, mul_one, mul_one] at this
  exact ⟨T 1, this.1, this.2, fun X hX => by
    obtain ⟨C, ρ, C0, ρ0, ρ1, k⟩ := t1 X hX
    exact lim_line ⟨C, ρ, C0, ρ0, ρ1, fun n => k n 1⟩⟩

/-- **`prop:finite-population`(iii) applies** to the same points with `κ = 1` and `z = h²`. -/
theorem population_rule {h : ℝ} (h0 : 0 < h) :
    (∀ e, ⟪BatchNoReplace.Zc (Fin 2) pts h e, e⟫ ≤ h ^ 2 * ‖e‖ ^ 2) ∧
    ∀ e, ∑ β : Fin 2 ↪ Fin 4, BatchNoReplace.pu β * ‖BatchNoReplace.Zw pts h β e - BatchNoReplace.Zc (Fin 2) pts h e‖ ^ 2 ≤
      (1 * (1 - 1 / Fintype.card (Fin 2)) + 1 / (Fintype.card (Fin 2) - 1)) * h ^ 2 * ⟪BatchNoReplace.Zc (Fin 2) pts h e, e⟫ := by
  refine BatchNoReplace.rule (J := Fin 2) (κ := 1) (z := h ^ 2) (by simp) (by simp) pts_sum zero_le_one (by positivity)
    (fun _ => h ^ 2) (fun _ => sq_nonneg h) (fun β x => ?_) ?_ ?_
  · have q : ∀ i, |pts i| ≤ 1 := fun i => by
      have := pts_norm i
      rw [norm_eq_abs, sq_abs] at this
      exact abs_le_one_iff_mul_self_le_one.mpr (by nlinarith)
    change ⟪(1 - (Fintype.card (Fin 2) : ℝ) / Fintype.card (Fin 4)) • Zh pts h β x, x⟫ ≤ _
    rw [real_inner_smul_left, Zh_form]
    simp only [av, Fin.sum_univ_two, Fintype.card_fin, ip, smul_eq_mul, norm_eq_abs, sq_abs]
    have a := abs_le.mp (q (β 0))
    have b := abs_le.mp (q (β 1))
    have d : (pts (β 0) - pts (β 1)) ^ 2 ≤ 4 := by nlinarith
    have hx : 0 ≤ h ^ 2 * x ^ 2 := by positivity
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left d hx]
  · rw [← sum_mul, BatchNoReplace.pu_sum (by simp), one_mul]
  · exact KappaGauss.bounded BatchNoReplace.un_nonneg (fun i _ => by rw [pts_norm, pts_tr, one_mul])

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Logistic regression with halves without replacement.** For every data set, every prior precision `lam > 0`, every friction
and every half size up to the number of data, the algorithm has one stationary law for every small step and bias
`h² b_f + O(h³)`. -/
theorem logistic [Nonempty ι] (a : ι → E) (y : ι → ℝ) {lam γ κ : ℝ} (l0 : 0 < lam) (hγ : 0 < γ) (κ0 : 0 < κ)
    (hN : 2 ≤ Fintype.card J) (hB : Fintype.card J ≤ Fintype.card ι) [MeasurableSpace (J ↪ ι)]
    [MeasurableSingletonClass ((J ↪ ι) × (J ↪ ι))] :
    ∃ ν : Measure ((J ↪ ι) × (J ↪ ι)), IsProbabilityMeasure ν ∧ (∀ b, ν.real {b} = pp BatchNoReplace.pu b) ∧
      Bias (fun z : E × E => ‖z‖ ^ 2) {0}
        (volume.tilted fun x => -(∑ i, log (1 + exp (-(y i * ⟪a i, x⟫))) + lam / 2 * ‖x‖ ^ 2))
        (LogisticBias.full (fun i => LogisticBias.score (a i) (y i)) lam)
        (fun b x => nv (fun β : J ↪ ι => av (fun i => LogisticBias.err (fun i => LogisticBias.score (a i) (y i)) i x) β) b)
        (fun (b : (J ↪ ι) × (J ↪ ι)) x => (1 / 2 : ℝ) •
          (BatchNoReplace.Rw (fun i => LogisticBias.err (fun i => LogisticBias.score (a i) (y i)) i x) 1 b.1 +
            BatchNoReplace.Rw (fun i => LogisticBias.err (fun i => LogisticBias.score (a i) (y i)) i x) 1 b.2)) ν
        (Kx κ fun (β : J ↪ ι) x =>
          BatchNoReplace.Rw (fun i => LogisticBias.err (fun i => LogisticBias.score (a i) (y i)) i x) 1 β) γ := by
  obtain ⟨r, hr⟩ : ∃ r : ι → E → E, r = fun i => LogisticBias.score (a i) (y i) := ⟨_, rfl⟩
  have bd : ∀ i, BD (r i) := fun i => by rw [hr]; exact LogisticBias.score_bd _ _
  have bP : BD fun x => ∑ i, r i x := BD.sum fun i _ => bd i
  obtain ⟨S, hS⟩ := LogisticBias.force bP lam
  obtain ⟨ζ, hζ⟩ := LogisticBias.inward bP l0
  have pp1 : ∑ b : (J ↪ ι) × (J ↪ ι), pp BatchNoReplace.pu b = 1 := by
    simp only [pp, Fintype.sum_prod_type, ← mul_sum, BatchNoReplace.pu_sum hB, mul_one]
  obtain ⟨ν, hν, h⟩ := law_batch (μ := pp (BatchNoReplace.pu (J := J) (D := ι)))
    (fun b => mul_nonneg (BatchNoReplace.pu_nonneg _) (BatchNoReplace.pu_nonneg _)) pp1
  refine ⟨ν, hν, h, ?_⟩
  rw [← hr]
  refine BatchNoReplace.bias (U := fun x => ∑ i, LogisticBias.loss (a i) (y i) x + lam / 2 * ‖x‖ ^ 2)
    (s := LogisticBias.full r lam) (ξ := LogisticBias.err r) hγ ?_ ?_ hS (half_pos l0) hζ κ0 hN hB
    (fun i => ((bd i).smul _).sub bP) (fun x => ?_) h
  · exact (ContDiff.sum fun i _ => LogisticBias.loss_smooth _ _).add (contDiff_const.mul (contDiff_norm_sq ℝ))
  · intro x w
    have g : ∀ i, HasFDerivAt (LogisticBias.loss (a i) (y i)) (fderiv ℝ (LogisticBias.loss (a i) (y i)) x) x := fun i =>
      ((LogisticBias.loss_smooth (a i) (y i)).differentiable (by simp) x).hasFDerivAt
    have d : HasFDerivAt (fun x => ∑ i, LogisticBias.loss (a i) (y i) x + lam / 2 * ‖x‖ ^ 2)
        (∑ i, fderiv ℝ (LogisticBias.loss (a i) (y i)) x + (lam / 2) • (2 • innerSL ℝ x)) x :=
      (HasFDerivAt.fun_sum fun i _ => g i).add ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (lam / 2))
    rw [d.fderiv]
    simp only [add_apply, _root_.sum_apply, Finset.sum_apply, LogisticBias.loss_grad, smul_apply, innerSL_apply_apply,
      LogisticBias.full, inner_sub_left, sum_inner, inner_smul_left, hr]
    simp only [sum_neg_distrib, smul_eq_mul, nsmul_eq_mul, conj_trivial]
    push_cast; ring
  · simp only [LogisticBias.err, sum_sub_distrib, sum_const, card_univ, ← smul_sum]
    rw [← Nat.cast_smul_eq_nsmul ℝ, sub_self]

end population

/-! ### The relative form for heavy tails -/

section relative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] {w : ι → ℝ} {ξ : ι → E} {h δ : ℝ}

/-- Estimates with eigenvalues at most one satisfy the moment condition of `heavy_rel` with `σ = 1`. -/
theorem mom_one (w0 : ∀ i, 0 ≤ w i) (hN : 2 ≤ Fintype.card J) (sR : ∀ (β : J → ι) x y, ⟪Rb ξ h β x, y⟫ = ⟪x, Rb ξ h β y⟫)
    (nR : ∀ (β : J → ι) x, 0 ≤ ⟪Rb ξ h β x, x⟫) (δ0 : 0 ≤ δ) (hL : ∀ β : J → ι, La ξ h β ≤ 1) (e : E) :
    ∑ β : J → ι, pr w β * ⟪diag (eb (Rb ξ h β)) (fun i => ev (Rb ξ h β) i ^ (1 + δ)) e, e⟫ ≤
      1 * ∑ β : J → ι, pr w β * ⟪Rb ξ h β e, e⟫ := by
  rw [one_mul]
  refine sum_le_sum fun β _ => mul_le_mul_of_nonneg_left ?_ (pr_nonneg w0 β)
  conv_rhs => rw [← spec (sR β) e]
  refine diag_mono _ (fun i => ?_) e
  have a0 := ev_nonneg (sR β) (nR β) i
  have a1 : ev (Rb ξ h β) i ≤ 1 := by
    rw [ev_form (sR β)]
    refine (top_le hN β _).trans ?_
    rw [(eb (Rb ξ h β)).orthonormal.1 i]
    have := hL β
    linarith
  calc ev (Rb ξ h β) i ^ (1 + δ) ≤ ev (Rb ξ h β) i ^ (1 : ℝ) := rpow_le_rpow_of_exponent_ge' a0 a1 zero_le_one (by linarith)
    _ = ev (Rb ξ h β) i := rpow_one _

/-- **`prop:heavy-tails`(iii) applies** to the errors `± 1` with halves of two draws, the step `2/5`, `δ = 1` and `σ = 1`. -/
theorem relative {m γ : ℝ} (hγ : 0 < γ) : ∃ V, 0.841 ≤ V ∧ V ≤ 1.146 * (1 - cd 1 * 1 / (3 / 2) ^ (1 : ℝ))⁻¹ ∧ ∀ X, Fin2 m X →
    Tendsto (fun k => ∫ x, (x.1 - m) ^ 2 ∂law2 (Fin 2) (fun _ : Fin 2 => (1 / 2 : ℝ)) (![1, -1] : Fin 2 → ℝ) (3 / 2)
      (ContinuousLinearMap.id ℝ ℝ) m (2 / 5) γ X k) atTop (𝓝 V) := by
  have w0 : ∀ _ : Fin 2, (0 : ℝ) ≤ 1 / 2 := fun _ => by norm_num
  have w1 : ∑ _ : Fin 2, (1 / 2 : ℝ) = 1 := by simp
  have hξ : ∑ i, (1 / 2 : ℝ) • (![1, -1] : Fin 2 → ℝ) i = 0 := by simp [Fin.sum_univ_two]
  have nx : ∀ i, ‖(![1, -1] : Fin 2 → ℝ) i‖ ^ 2 = 1 := fun i => by fin_cases i <;> simp
  have T := half_batch (J := Fin 2) (h := 2 / 5) w0 w1 hξ (by simp)
  obtain ⟨I, hI, Γ, b, l⟩ := heavy_rel (J := Fin 2) (m := m) (δ := 1) (σ := 1) (H := ContinuousLinearMap.id ℝ ℝ)
    (h := 2 / 5) w0 w1 hξ (by simp) zero_le_one (fun x y => rfl) (fun x hx => by
      change 0 < ⟪x, x⟫
      rw [real_inner_self_eq_norm_sq]; positivity) (by norm_num) hγ (fun x => by
      change (2 / 5) ^ 2 * ⟪x, x⟫ ≤ _
      rw [real_inner_self_eq_norm_sq]; norm_num) (fun e => by
      rw [real_inner_smul_left, Cv_form]
      simp only [ip, norm_eq_abs, sq_abs, Fin.sum_univ_two, Fintype.card_fin]
      norm_num
      nlinarith [sq_nonneg e]) zero_le_one
    (mom_one w0 (by simp) T.sym T.nn zero_le_one fun β => by
      simp only [La, nx, Fin.sum_univ_two, Fintype.card_fin]; norm_num)
    (by rw [cd_one, rpow_one]; norm_num)
  have I1 : ⟪(1 : ℝ), I 1⟫ = 1 := by
    have : I 1 = 1 := hI 1
    rw [this, ip, one_mul]
  have := b 1
  rw [I1, mul_one, mul_one] at this
  exact ⟨Γ (1, 0), this.1, this.2, fun X hX => by
    obtain ⟨C, ρ, C0, ρ0, ρ1, k⟩ := l X hX
    exact lim_line ⟨C, ρ, C0, ρ0, ρ1, fun n => k n 1⟩⟩

/-- **`prop:heavy-tails`(ii) applies** to errors with the values `0` and `± A` and variance one, for every `A ≥ 1`, with halves of
two draws and the step `2/5`. -/
theorem tails {A m γ : ℝ} (hA : 1 ≤ A) (hγ : 0 < γ) (δ0 : 0 ≤ δ) (δ1 : δ ≤ 1) : ∃ V, 0.841 ≤ V ∧
    V ≤ max 1.146 (1 + 0.354 * (2 / (3 / 2) ^ δ * (1 / 25) ^ (1 + δ) * (A ^ 2) ^ δ) * (1 + 5 / γ)) ∧ ∀ X, Fin2 m X →
      Tendsto (fun k => ∫ x, (x.1 - m) ^ 2 ∂law2 (Fin 2) (wt (1 / A ^ 2)) (sc A) (3 / 2) (ContinuousLinearMap.id ℝ ℝ) m (2 / 5) γ
        X k) atTop (𝓝 V) := by
  have A0 : 0 < A ^ 2 := by positivity
  have A1 : 1 / A ^ 2 ≤ 1 := by rw [div_le_one A0]; nlinarith
  have w0 := wt_nonneg (p := 1 / A ^ 2) (by positivity) A1
  have w1 := wt_sum (1 / A ^ 2)
  have hξ : ∑ i, wt (1 / A ^ 2) i • sc A i = 0 := by simp [wt, sc, Fin.sum_univ_three]
  have sq : ∑ i, wt (1 / A ^ 2) i * sc A i ^ 2 = 1 := by
    have : ∑ i, wt (1 / A ^ 2) i * sc A i ^ 2 = 1 / A ^ 2 * A ^ 2 := by simp [wt, sc, Fin.sum_univ_three]; ring
    rw [this, one_div_mul_cancel A0.ne']
  have t : tr (wt (1 / A ^ 2)) (sc A) = 1 := by simpa only [tr, norm_eq_abs, sq_abs] using sq
  have mo : ∑ i, wt (1 / A ^ 2) i * (‖sc A i‖ ^ 2) ^ (1 + δ) = (A ^ 2) ^ δ := by
    have : ∑ i, wt (1 / A ^ 2) i * (‖sc A i‖ ^ 2) ^ (1 + δ) = 1 / A ^ 2 * (A ^ 2) ^ (1 + δ) := by
      simp only [norm_eq_abs, sq_abs]
      simp [wt, sc, Fin.sum_univ_three, zero_rpow (by linarith : 1 + δ ≠ 0)]; ring
    rw [this, rpow_add A0, rpow_one, ← mul_assoc, one_div_mul_cancel A0.ne', one_mul]
  obtain ⟨I, hI, Γ, b, l⟩ := heavy_sharp (J := Fin 2) (m := m) (H := ContinuousLinearMap.id ℝ ℝ) (h := 2 / 5) w0 w1 hξ
    (by simp) δ0 δ1 (fun x y => rfl) (fun x hx => by
      change 0 < ⟪x, x⟫
      rw [real_inner_self_eq_norm_sq]; positivity) (by norm_num) hγ (fun x => by
      change (2 / 5) ^ 2 * ⟪x, x⟫ ≤ _
      rw [real_inner_self_eq_norm_sq]; norm_num) (fun e => by
      have c : ∑ i, wt (1 / A ^ 2) i * ⟪sc A i, e⟫ ^ 2 = e ^ 2 := by
        simp only [ip, mul_pow, ← mul_assoc]
        rw [← sum_mul, sq, one_mul]
      rw [real_inner_smul_left, Cv_form, c]
      simp only [norm_eq_abs, sq_abs, Fintype.card_fin]
      norm_num
      nlinarith [sq_nonneg e]) (by rw [t]; simp only [Fintype.card_fin]; norm_num)
  have I1 : ⟪(1 : ℝ), I 1⟫ = 1 := by
    have : I 1 = 1 := hI 1
    rw [this, ip, one_mul]
  have := b 1
  rw [I1, mul_one, mul_one, mo] at this
  refine ⟨Γ (1, 0), this.1, this.2.trans (le_of_eq ?_), fun X hX => ?_⟩
  · have e1 : (2 / 5 : ℝ) ^ 2 / (2 * (Fintype.card (Fin 2) : ℝ) * ((Fintype.card (Fin 2) : ℝ) - 1)) = 1 / 25 := by
      simp only [Fintype.card_fin]; norm_num
    have e2 : 2 / (γ * (2 / 5)) = 5 / γ := by field_simp
    rw [e1, e2]
    simp only [Fintype.card_fin, Nat.cast_ofNat]
  · obtain ⟨C, ρ, C0, ρ0, ρ1, k⟩ := l X hX
    exact lim_line ⟨C, ρ, C0, ρ0, ρ1, fun n => k n 1⟩

end relative

end RTS.ExFactors
