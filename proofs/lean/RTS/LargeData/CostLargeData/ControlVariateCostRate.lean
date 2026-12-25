import RTS.LargeData.CostLargeData.AverageCostRate

/-!
# The rate `C / k` of the cost with control variates (paper: `thm:control`(ii) and `prop:reference-points`)

`control` is `CostControl.cost_both` with a bounded error, for the recorded positions and for the midpoints. `rate` turns
`CostReference.Reaches` into `Rate`, which has the error `C₀ / k` for the bias and for the cost. `reference` and `leverage` are the
theorems of `CostReference` with this error.
-/

open Real Finset MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace RTS.BigCostAnyRef

open DampLimit (Gs_cont Gs_smul)
open NoiseLimit (lin)
open CostControl (z0 stpP lawP lawB)
open CostReference (Eb nb Reaches)
open BatchVar CostRegression
open CostChain (Chain mid add)
open CostLinear (Fin3)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

section control

variable {B : Type*} [Fintype B] {p : B → ℝ} {Eb : B → E →L[ℝ] E} {n : B → E} {H J W Z P C C' : E →L[ℝ] E} {h : ℝ} {m : E}

/-- **`thm:control`(ii).** From every start with finite second moments the sum of the first `k` centered points along `w` has a
bounded mean, and its second moment is `k ⟪Z J w, J w⟫ / h²` up to a constant, if every direction receives fresh noise. The points
are the recorded positions for `pos = true` and the midpoints for `pos = false`. -/
theorem control (S : Chain p Eb n H J W Z P C C' h) (pd : ∀ f, f ≠ 0 → 0 < add p n C' h f) (pos : Bool)
    {X : Measure ((E × E) × E)} (hX : Fin3 m X) (w : E) :
    ∃ c, 0 ≤ c ∧ ∀ k : ℕ, |∫ x, ⟪w, x.2⟫ ∂lawB pos p (fun b => H + Eb b) P C m h n X k| ≤ c ∧
      |∫ x, ⟪w, x.2⟫ ^ 2 ∂lawB pos p (fun b => H + Eb b) P C m h n X k - k * (⟪Z (J w), J w⟫ / h ^ 2)| ≤ c := by
  obtain ⟨c, c0, hc⟩ := CostControl.cost_both S pd pos hX w
  have old := fun (k : ℕ) (hk : 0 < k) => BigCostAny.of_sum hk (hc k).2
  have hz : ∑ b, p b • CostChain.T (H + Eb b) P h (z0 J Z h w) + CostStep.psi h w = z0 J Z h w := by
    have e : ∑ b, p b • (CostChain.T (H + Eb b) P h (z0 J Z h w) + CostStep.psi h w) = z0 J Z h w := by
      have e1 : ∑ b, p b • ((Eb b (J w), (h / 2) • Eb b (J w)) : E × E) = 0 := by
        refine Prod.ext ?_ ?_
        · rw [Prod.fst_sum]; exact S.Em (J w)
        · rw [Prod.snd_sum]
          change ∑ b, p b • (h / 2) • Eb b (J w) = 0
          rw [sum_congr rfl fun b _ => smul_comm (p b) (h / 2) (Eb b (J w)), ← smul_sum, S.Em, smul_zero]
      have mt : ∀ b, CostChain.T (H + Eb b) P h (z0 J Z h w) + CostStep.psi h w =
          z0 J Z h w - (Eb b (J w), (h / 2) • Eb b (J w)) := fun b => CostControl.mart S w b
      simp only [mt, smul_sub, sum_sub_distrib]
      rw [e1, sub_zero, ← sum_smul, S.p1, one_smul]
    simp only [smul_add, sum_add_distrib] at e
    rwa [← sum_smul, S.p1, one_smul] at e
  have ms : ∀ b, Measurable (CostChain.stp (H + Eb b) P C m h (n b)) := fun b => CostChain.stp_meas _ _ _ _
  obtain ⟨C₁, C1, hC⟩ : ∃ C₁, 0 ≤ C₁ ∧ ∀ k : ℕ, |∫ x, ⟪w, x.2⟫ ^ 2 ∂lawB pos p (fun b => H + Eb b) P C m h n X k -
      k * (⟪Z (J w), J w⟫ / h ^ 2)| ≤ C₁ := by
    cases pos
    · exact BigCostAny.sharpen S.recur Gs_cont Gs_smul (fun z hz => S.Gs_pos hz) S.le1 (S.lt2 pd) S.solves (D₁ := 1)
        S.Gs_nonneg (fun z => by rw [one_mul]) zero_le_one ms (ℓ := fun _ => 0) (by fun_prop) hz (y := 0)
        (fun x => by simp [lin]) (fun z w' => ⟨z, fun x => by simp⟩) (fun b x ξ => by simp only [add_zero]) hX old
    · exact BigCostAny.sharpen S.recur Gs_cont Gs_smul (fun z hz => S.Gs_pos hz) S.le1 (S.lt2 pd) S.solves (D₁ := 1)
        S.Gs_nonneg (fun z => by rw [one_mul]) zero_le_one (st' := fun b => stpP (H + Eb b) P C m h (n b))
        (fun b => by have := ms b; unfold stpP; fun_prop) (ℓ := fun x => (1 / 2 : ℝ) • (x.1 - m) + (h / 4) • x.2) (by fun_prop) hz
        (y := ((1 / 2 : ℝ) • w, (h / 4) • w))
        (fun x => by simp only [lin, inner_add_right, real_inner_smul_left, real_inner_smul_right])
        (fun z w' => ⟨z - ((1 / 2 : ℝ) • w', (h / 4) • w'), fun x => by
          simp only [lin, Prod.fst_sub, Prod.snd_sub, inner_sub_left, inner_add_right, real_inner_smul_left,
            real_inner_smul_right]; ring⟩)
        (fun b x ξ => by
          simp only [stpP, CostChain.stp]
          refine Prod.ext rfl ?_
          dsimp only
          module) hX old
  exact ⟨c + C₁, by positivity, fun k => ⟨(hc k).1.trans (by linarith), (hC k).trans (by linarith)⟩⟩

end control

variable {J₀ : Type*} [Fintype J₀] [DecidableEq J₀] {ι : Type*} [Fintype ι] {a : ι → E} {p t : ι → ℝ}
  {Λ H J W Z P C C' : E →L[ℝ] E} {h g ε : ℝ}

/-- `CostReference.Reaches` with the error `C₀ / k` also for the cost: from every start with finite second moments the bias of the
average of `k` points along `w` is at most `C₀ / k`, and the number `k B` of datum-gradients times the mean square error, in units
of the variance `⟪w, J w⟫` of the target, differs from `κ w` by at most `C₀ / k`. The points are the recorded positions for
`pos = true` and the midpoints for `pos = false`. -/
def Rate (J₀ : Type*) [Fintype J₀] [DecidableEq J₀] (a : ι → E) (p t : ι → ℝ) (H J P C : E →L[ℝ] E) (h : ℝ)
    (κ : E → ℝ) : Prop :=
  ∀ pos m X, Fin3 m X → ∀ w, w ≠ 0 → ∃ C₀, 0 ≤ C₀ ∧ ∀ k : ℕ, 0 < k →
    |∫ x, ⟪w, (k : ℝ)⁻¹ • x.2⟫ ∂lawB pos (pr p) (fun b => H + Eb (J₀ := J₀) a p b) P C m h (nb a p t) X k| ≤ C₀ / k ∧
    |(k * Fintype.card J₀) * (∫ x, ⟪w, (k : ℝ)⁻¹ • x.2⟫ ^ 2 ∂lawB pos (pr p) (fun b => H + Eb (J₀ := J₀) a p b) P C m h
      (nb a p t) X k) / ⟪w, J w⟫ - κ w| ≤ C₀ / k

theorem rate (S : Chain (pr p) (Eb (J₀ := J₀) a p) (nb a p t) H J W Z P C C' h)
    (pd : ∀ f, f ≠ 0 → 0 < add (pr p) (nb (J₀ := J₀) a p t) C' h f) (hB : 0 < Fintype.card J₀) {κ : E → ℝ}
    (old : Reaches J₀ a p t H J P C h κ) : Rate J₀ a p t H J P C h κ := fun pos m X hX w hw => by
  obtain ⟨C₀, -, hC⟩ := old pos m X hX w hw
  obtain ⟨c, c0, hc⟩ := control S pd pos hX w
  refine BigCostAny.average (S.posJ hw) (by exact_mod_cast hB) (fun o => ⟨c, c0, fun k => ?_⟩) hC
  rw [← BigCostSum.rate_unique (fun k => (hc k).2) o]
  exact (hc k).2

/-- **`prop:reference-points`(i).** `CostReference.reference` with the error `C₀ / k` for the cost. -/
theorem reference (hH : ∀ x, H x = Λ x + Hd a x) (sΛ : ∀ x y, ⟪Λ x, y⟫ = ⟪x, Λ y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫)
    (h0 : 0 < h) (g0 : 0 < g) (g4 : g < 4) (hg : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ g * ‖x‖ ^ 2) (p0 : ∀ j, 0 < p j) (p1 : ∑ j, p j = 1)
    (hB : 0 < Fintype.card J₀) (ε0 : 0 < ε) (t : ι → ℝ) :
    ∃ J W Z P C C', Chain (pr p) (Eb (J₀ := J₀) a p) (nb a p t) H J W Z P C C' h ∧
        (∀ x, ‖C' x‖ ^ 2 = ε * h ^ 2 / Fintype.card J₀ * ⟪H x, x⟫) ∧
      ∀ c, (∀ j, (1 - g / 4)⁻¹ * lev J a j + t j ^ 2 ≤ c * p j) → ∃ κ : E → ℝ,
        (∀ w, w ≠ 0 → κ w ≤ c * (⟪Hd a (J w), J w⟫ / ⟪w, J w⟫) + ε) ∧ Rate J₀ a p t H J P C h κ := by
  obtain ⟨J, W, Z, P, C, C', S, cs, main⟩ := CostReference.reference (J₀ := J₀) hH sΛ posH h0 g0 g4 hg p0 p1 hB ε0 t
  refine ⟨J, W, Z, P, C, C', S, cs, fun c hc => ?_⟩
  obtain ⟨κ, k1, k2⟩ := main c hc
  have B0 : (0:ℝ) < Fintype.card J₀ := by exact_mod_cast hB
  refine ⟨κ, k1, rate S (fun f hf => ?_) hB k2⟩
  have a0 : 0 ≤ h ^ 2 * ∑ b : J₀ → ι, pr p b * ⟪f, nb a p t b⟫ ^ 2 :=
    mul_nonneg (sq_nonneg _) (sum_nonneg fun b _ => mul_nonneg (pr_nonneg (fun j => (p0 j).le) b) (sq_nonneg _))
  have k := posH f hf
  have a1 : 0 < ‖C' f‖ ^ 2 := by rw [cs]; positivity
  unfold add; linarith

/-- **`prop:reference-points`(ii).** `CostReference.leverage` with the error `C₀ / k` for the cost. -/
theorem leverage [Nonempty ι] (hH : ∀ x, H x = Λ x + Hd a x) (sΛ : ∀ x y, ⟪Λ x, y⟫ = ⟪x, Λ y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫)
    (h0 : 0 < h) (g0 : 0 < g) (g4 : g < 4) (hg : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ g * ‖x‖ ^ 2) (HJ : ∀ x, H (J x) = x)
        (l0 : ∀ j, 0 < lev J a j)
    (hB : 0 < Fintype.card J₀) (ε0 : 0 < ε) {τ : ℝ} (ht : ∀ j, t j ^ 2 ≤ τ * lev J a j) :
    ∃ W Z P C C', Chain (pr fun j => lev J a j / deff J a) (Eb (J₀ := J₀) a fun j => lev J a j / deff J a)
        (nb a (fun j => lev J a j / deff J a) t)
        H J W Z P C C' h ∧ ∃ κ : E → ℝ,
      (∀ w, w ≠ 0 → κ w ≤ ((1 - g / 4)⁻¹ + τ) * deff J a * (⟪Hd a (J w), J w⟫ / ⟪w, J w⟫) + ε) ∧
        Rate J₀ a (fun j => lev J a j / deff J a) t H J P C h κ := by
  obtain ⟨p0, p1, p2⟩ := choose_sum l0
  obtain ⟨J', W, Z, P, C, C', S, -, main⟩ := reference (J₀ := J₀) hH sΛ posH h0 g0 g4 hg p0 p1 hB ε0 t
  have e : J' = J := by
    ext x
    by_contra k
    have := posH _ (sub_ne_zero.mpr k)
    rw [map_sub, S.HJ, HJ, sub_self, inner_zero_left] at this
    exact lt_irrefl _ this
  rw [e] at S main
  refine ⟨W, Z, P, C, C', S, main _ fun j => ?_⟩
  have q0 : 0 < 1 - g / 4 := by linarith
  have d0 : 0 < deff J a := sum_pos (fun j _ => l0 j) univ_nonempty
  have : ((1 - g / 4)⁻¹ + τ) * deff J a * (lev J a j / deff J a) = (1 - g / 4)⁻¹ * lev J a j + τ * lev J a j := by field_simp
  change _ ≤ ((1 - g / 4)⁻¹ + τ) * deff J a * (lev J a j / deff J a)
  rw [this]; linarith [ht j]

end RTS.BigCostAnyRef
