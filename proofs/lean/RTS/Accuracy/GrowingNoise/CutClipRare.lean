import RTS.Accuracy.GrowingNoise.BayesianRegression

/-!
# The cut and the clip act rarely (paper: `thm:minibatch`)

Under the stationary law of the chain with step size `h`, the probability that the cut at `κ` changes the covariance estimate
of a half batch in the next step is exponentially small in `1 / h`. With `GrowGlmBias.clip_rare` this shows that both devices
contribute less than any power of `h`.

* `smooth_rare`: the cut, for scores without a clip;
* `glm_rare`: the cut and the clip, for every generalized linear model;
* `regression_rare`: the cut and the clip, for the linear regression;
* `regression_large_rare`: the cut, for the linear regression with large batches and no clip.

`convex_inw` and `norm_sum` connect the conditions with those of the paper.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace Topology

namespace RTS.GrowRare

open Filter CutSharp GrowCut GrowBatch GrowData GrowMain GrowGlmBias GrowRegression BatchVar ChainBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι]

theorem mid_two {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1) (z : E × E) : ‖ChainStep.mid h z‖ ≤ 2 * ‖z‖ := by
  unfold ChainStep.mid
  have e1 := norm_fst_le z
  have e2 := norm_snd_le z
  have e3 : ‖(h / 2) • z.2‖ ≤ 1 * ‖z.2‖ := by
    rw [norm_smul, norm_of_nonneg (by positivity)]; gcongr; linarith
  exact (norm_add_le _ _).trans (by linarith)

/-- The algorithm's estimate from the half `β` depends on the errors of the scores only. -/
theorem hest_eq (hN : 2 ≤ Fintype.card J) (h : ℝ) (g : ι → E) (c : E) (β : J → ι) :
    hest h (fun j => g (β j)) = Rb (fun i => g i - c) h β := by
  have := AlgoTwo.est_batch (ξ := fun i => g i - c) (h := h) hN c β
  simp only [add_sub_cancel] at this
  rw [hest, this, Rb]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **The cut acts rarely**, for scores whose errors grow at most linearly. -/
theorem cut_rare {β : Type*} [Fintype β] [MeasurableSpace β] {T : ℝ → E × E → Measure (E × E)} {pr₀ : Measure E} {s₀ : E → E}
    {n₀ : β → E → E}
    {S : β → E → E →L[ℝ] E} {ν : Measure β} {γ κ Cn : ℝ} (H : GrowTheorem.Bias T pr₀ s₀ n₀ S ν γ) (κ0 : 0 < κ)
        (hN : 2 ≤ Fintype.card J)
    {g : ℝ → ι → E → E} {s : ℝ → E → E} (hg : ∀ h, 0 < h → ∀ i y, ‖g h i y - s h y‖ ≤ Cn * (1 + ‖y‖)) :
    ∃ q h₁ B : ℝ, 0 < q ∧ 0 < h₁ ∧ ∀ h, 0 < h → h ≤ h₁ → ∀ μ : Measure (E × E), IsProbabilityMeasure μ → μ.bind (T h) = μ →
      μ.real {z | ∃ b : J → ι, cutm κ (hest h fun j => g h (b j) (ChainStep.mid h z)) ≠ hest h fun j =>
          g h (b j) (ChainStep.mid h z)} ≤
        B * exp (-(q / h)) := by
  obtain ⟨θ, h₁, B, θ0, h10, B0, μ, P, -, far, -⟩ := H
  refine ⟨θ / 2, min (min h₁ 1) (κ / (5 * (Cn ^ 2 + 1))), B, by positivity, by positivity, fun h h0 hh μ' p st => ?_⟩
  have a1 : h ≤ h₁ := hh.trans ((min_le_left _ _).trans (min_le_left _ _))
  have a2 : h ≤ 1 := hh.trans ((min_le_left _ _).trans (min_le_right _ _))
  have a3 : 5 * (Cn ^ 2 + 1) * h ≤ κ := by rw [mul_comm, ← le_div_iff₀ (by positivity)]; exact hh.trans (min_le_right _ _)
  obtain ⟨q1, q2, q3, -⟩ := P h h0 a1
  rw [q3 μ' p st]
  refine le_trans (measureReal_mono fun z hz => ?_) ((far 1 le_rfl h h0 a1).trans_eq (by rw [mul_one]))
  obtain ⟨b, hb⟩ := hz
  by_contra k
  rw [Set.mem_compl_iff, not_not, Set.mem_ofPred_eq, le_div_iff₀ h0] at k
  refine hb ?_
  obtain ⟨y, hy⟩ : ∃ y, y = ChainStep.mid h z := ⟨_, rfl⟩
  have m := mid_two h0 a2 z
  rw [← hy] at m ⊢
  rw [hest_eq hN h (fun i => g h i y) (s h y) b, ← CutSharp.Rb_scale]
  refine cutm_eq (GrowScores.smul_sy Rb_sy _) fun x => ?_
  rw [GrowScores.smul_form]
  have m2 : ‖y‖ ^ 2 ≤ 4 * ‖z‖ ^ 2 := by nlinarith [norm_nonneg y]
  have c : h ^ 2 * (Cn ^ 2 * (1 + ‖y‖ ^ 2)) ≤ κ := by
    calc _ ≤ h ^ 2 * (Cn ^ 2 * (1 + 4 * ‖z‖ ^ 2)) := by gcongr
      _ = Cn ^ 2 * h * (h + 4 * (‖z‖ ^ 2 * h)) := by ring
      _ ≤ Cn ^ 2 * h * (1 + 4 * 1) := by gcongr
      _ ≤ _ := by linarith
  have r : ⟪Rb (fun i => g h i y - s h y) 1 b x, x⟫ ≤ Cn ^ 2 * (1 + ‖y‖ ^ 2) * ‖x‖ ^ 2 := by
    refine (Rb_top hN (fun i => hg h h0 i y) x).trans ?_
    gcongr
    nlinarith [mul_nonneg (sq_nonneg Cn) (sq_nonneg (‖y‖ - 1))]
  calc _ ≤ h ^ 2 * (Cn ^ 2 * (1 + ‖y‖ ^ 2) * ‖x‖ ^ 2) := mul_le_mul_of_nonneg_left r (sq_nonneg h)
    _ = h ^ 2 * (Cn ^ 2 * (1 + ‖y‖ ^ 2)) * ‖x‖ ^ 2 := by ring
    _ ≤ _ := by gcongr

/-- An event `A h` of the state is rare if its probability under every stationary law of the chain is exponentially small in
`1 / h`. -/
def Rare (T : ℝ → E × E → Measure (E × E)) (A : ℝ → E × E → Prop) : Prop :=
  ∃ q h₁ B : ℝ, 0 < q ∧ 0 < h₁ ∧ ∀ h, 0 < h → h ≤ h₁ → ∀ μ : Measure (E × E), IsProbabilityMeasure μ → μ.bind (T h) = μ →
    μ.real {z | A h z} ≤ B * exp (-(q / h))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem Rare.or {T : ℝ → E × E → Measure (E × E)} {A D : ℝ → E × E → Prop} (r1 : Rare T A) (r2 : Rare T D) :
    Rare T fun h z => A h z ∨ D h z := by
  obtain ⟨q₁, h₁, C₁, q10, h10, r1⟩ := r1
  obtain ⟨q₂, h₂, C₂, q20, h20, r2⟩ := r2
  refine ⟨min q₁ q₂, min h₁ h₂, |C₁| + |C₂|, by positivity, by positivity, fun h h0 hh μ p st => ?_⟩
  have k1 := r1 h h0 (hh.trans (min_le_left _ _)) μ p st
  have k2 := r2 h h0 (hh.trans (min_le_right _ _)) μ p st
  rw [Set.setOf_or]
  have e1 : exp (-(q₁ / h)) ≤ exp (-(min q₁ q₂ / h)) := by gcongr; exact min_le_left _ _
  have e2 : exp (-(q₂ / h)) ≤ exp (-(min q₁ q₂ / h)) := by gcongr; exact min_le_right _ _
  calc _ ≤ C₁ * exp (-(q₁ / h)) + C₂ * exp (-(q₂ / h)) := (measureReal_union_le _ _).trans (add_le_add k1 k2)
    _ ≤ |C₁| * exp (-(q₁ / h)) + |C₂| * exp (-(q₂ / h)) := by gcongr <;> exact le_abs_self _
    _ ≤ |C₁| * exp (-(min q₁ q₂ / h)) + |C₂| * exp (-(min q₁ q₂ / h)) := by gcongr
    _ = _ := by ring

/-- **Without a clip the cut acts rarely**, for smooth scores with bounded derivatives. -/
theorem smooth_rare {β : Type*} [Fintype β] [MeasurableSpace β] {T : ℝ → E × E → Measure (E × E)} {pr₀ : Measure E}
    {s₀ : E → E} {n₀ : β → E → E} {S : β → E → E →L[ℝ] E} {ν : Measure β} {γ κ : ℝ}
    (H : GrowTheorem.Bias T pr₀ s₀ n₀ S ν γ) (κ0 : 0 < κ) (hN : 2 ≤ Fintype.card J) {g : ι → E → E} {S₀ : ℕ → ℝ}
    {Sg : ι → ℕ → ℝ} (hs : Force s₀ S₀) (hg : ∀ i, Force (g i) (Sg i)) :
    Rare T fun h z => ∃ b : J → ι, cutm κ (hest h fun j => g (b j) (ChainStep.mid h z)) ≠
      hest h fun j => g (b j) (ChainStep.mid h z) := by
  have F := fun i => force_sub (hg i) hs
  obtain ⟨Cn, -, hCn⟩ : ∃ C, 0 ≤ C ∧ ∀ i y, ‖g i y - s₀ y‖ ≤ C * (1 + ‖y‖) :=
    unif (P := fun i C => ∀ y, ‖g i y - s₀ y‖ ≤ C * (1 + ‖y‖))
      (fun _ c c' hc h y => (h y).trans (by gcongr))
      fun i => ⟨‖g i 0 - s₀ 0‖ + (Sg i 1 + S₀ 1), by
        have := (norm_nonneg _).trans ((hg i).bound 1 le_rfl 0)
        have := (norm_nonneg _).trans (hs.bound 1 le_rfl 0)
        positivity, fun y => force_grow (F i) y⟩
  exact cut_rare (J := J) H κ0 hN (g := fun _ => g) (s := fun _ => s₀) fun _ _ => hCn

section glm

variable {a : ι → E} {ψ : ι → ℝ → ℝ} {w c : ι → ℝ} {M : ι → ℕ → ℝ} {Up : E → ℝ} {sp : E → E} {Sp : ℕ → ℝ} {α ζ : ℝ}
variable [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))]
  {ν : Measure ((J → ι) × (J → ι))} [IsProbabilityMeasure ν] {κ γ : ℝ}

/-- **In a generalized linear model neither the cut nor the clip matters at any order.** Under the stationary law of the
algorithm with clipped scores the probability that the next step can use a clipped score, or an estimate that the cut changes,
is exponentially small in `1 / h`. -/
theorem glm_rare (G : GrowGlm.Glm a ψ w c M Up sp Sp α ζ) (κ0 : 0 < κ) (κ1 : κ + κ ^ 2 / 16 < 2) (hγ : 0 < γ) {l : ℝ → ℝ}
    (l0 : ∀ h, 0 < h → 0 ≤ l h) (up : Tendsto (fun h => h * l h) (𝓝[>] 0) (𝓝 0)) {c₀ h₀ : ℝ} (c00 : 0 < c₀) (h00 : 0 < h₀)
    (lo : ∀ h, 0 < h → h ≤ h₀ → c₀ ≤ h * l h ^ 2) (hN : 2 ≤ Fintype.card J) (hν : ∀ b, ν.real {b} = pp (pr w) b) :
    Rare (fun h => trans h γ κ (cls a ψ w sp (l h)) ν) fun h z =>
      (∃ i, cls a ψ w sp (l h) i (ChainStep.mid h z) ≠ sco a ψ w sp i (ChainStep.mid h z)) ∨
      ∃ b : J → ι, cutm κ (hest h fun j => cls a ψ w sp (l h) (b j) (ChainStep.mid h z)) ≠
        hest h fun j => cls a ψ w sp (l h) (b j) (ChainStep.mid h z) := by
  have H := glm_clip G κ0 κ1 hγ l0 up c00 h00 lo hN hν
  have gd := dat_grow G
  obtain ⟨C, hC⟩ : ∃ C, C = ∑ i, 1 / w i * (|deriv (ψ i) 0| + M i 1 * ‖a i‖) * ‖a i‖ := ⟨_, rfl⟩
  rw [← hC] at gd
  refine Rare.or (clip_rare G H l0 c00 h00 lo) (cut_rare (J := J) H κ0 hN (Cn := 2 * C)
    (s := fun h => GrowGlm.sl a ψ w sp (l h)) fun h h0 i y => ?_)
  rw [mul_assoc]
  exact err_le G (l0 h h0) (fun i => (clv_norm (l0 h h0) _).trans (gd i y)) i

end glm

/-- **In the regression neither the cut nor the clip matters at any order.** Under the stationary law of the algorithm with
clipped scores the probability that the next step can use a clipped score, or an estimate that the cut changes, is
exponentially small in `1 / h`. -/
theorem regression_rare {N B : ℕ} [NeZero N] {P : E →L[ℝ] E} {m₀ : E} {a : Fin N → E} {t : Fin N → ℝ} {σ : ℝ} (hB : 2 ≤ B)
    (sP : ∀ x y, ⟪P x, y⟫ = ⟪x, P y⟫) (pP : ∀ x, x ≠ 0 → 0 < ⟪P x, x⟫) (σ0 : 0 < σ) {γ R : ℝ} (hγ : 0 < γ) (R0 : 0 < R) :
    Rare (fun h => trans h γ (3 / 2) (clp P m₀ a t σ (R * h ^ (-(3 / 4) : ℝ))) (draws B N)) fun h z =>
      (∃ i, clp P m₀ a t σ (R * h ^ (-(3 / 4) : ℝ)) i (ChainStep.mid h z) ≠ one P m₀ a t σ i (ChainStep.mid h z)) ∨
      ∃ b : Fin B → Fin N, cutm (3 / 2) (hest h fun j => clp P m₀ a t σ (R * h ^ (-(3 / 4) : ℝ)) (b j) (ChainStep.mid h z)) ≠
        hest h fun j => clp P m₀ a t σ (R * h ^ (-(3 / 4) : ℝ)) (b j) (ChainStep.mid h z) := by
  obtain ⟨α, ζ, G⟩ := glm (a := a) (t := t) (m₀ := m₀) sP pP σ0
  obtain ⟨l0, up, lo⟩ := clip_length R0
  have h := glm_rare (J := Fin B) (ν := draws B N) (κ := 3 / 2) G (by norm_num) (by norm_num) hγ l0 up (sq_pos_of_pos R0)
    one_pos lo (by rwa [Fintype.card_fin]) (draws_eq B)
  simp only [cls_eq, sco_eq] at h
  exact h

/-- **In the regression without a clip the cut does not matter at any order**, for batches above a threshold. -/
theorem regression_large_rare {N : ℕ} [NeZero N] {P : E →L[ℝ] E} {m₀ : E} {a : Fin N → E} {t : Fin N → ℝ} {σ : ℝ}
    (sP : ∀ x y, ⟪P x, y⟫ = ⟪x, P y⟫) (pP : ∀ x, x ≠ 0 → 0 < ⟪P x, x⟫) (σ0 : 0 < σ) {γ : ℝ} (hγ : 0 < γ) :
    ∃ B₀ : ℕ, ∀ B : ℕ, B₀ ≤ B → Rare (fun h => trans h γ (3 / 2) (one P m₀ a t σ) (draws B N)) fun h z =>
      ∃ b : Fin B → Fin N, cutm (3 / 2) (hest h fun j => one P m₀ a t σ (b j) (ChainStep.mid h z)) ≠
        hest h fun j => one P m₀ a t σ (b j) (ChainStep.mid h z) := by
  obtain ⟨α, ζ, G⟩ := glm (a := a) (t := t) (m₀ := m₀) sP pP σ0
  obtain ⟨B₀, H⟩ := regression_large (m₀ := m₀) (a := a) (t := t) sP pP σ0 hγ
  obtain ⟨S, hS⟩ := tar_force G
  choose Sg hg using fun i => sco_force G i
  simp only [tar_eq, sco_eq] at hS hg
  refine ⟨max B₀ 2, fun B hB => smooth_rare (J := Fin B) (H B ((le_max_left _ _).trans hB)) (by norm_num) ?_ hS hg⟩
  rw [Fintype.card_fin]; exact (le_max_right _ _).trans hB

/-! ### The conditions of the paper -/

/-- A convex function points inward up to a linear term. -/
theorem convex_inw {f : ℝ → ℝ} (cv : ConvexOn ℝ Set.univ f) (d : Differentiable ℝ f) (t : ℝ) :
    -|deriv f 0| * |t| ≤ t * deriv f t := by
  have m := cv.monotoneOn_deriv fun x _ => d x
  have a : 0 ≤ t * (deriv f t - deriv f 0) := by
    rcases le_total 0 t with h | h
    · exact mul_nonneg h (sub_nonneg.mpr (m (Set.mem_univ _) (Set.mem_univ _) h))
    · exact mul_nonneg_of_nonpos_of_nonpos h (sub_nonpos.mpr (m (Set.mem_univ _) (Set.mem_univ _) h))
  have b : -(|t| * |deriv f 0|) ≤ t * deriv f 0 := by rw [← abs_mul]; exact neg_abs_le _
  linarith

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The weight with `|x|² + |v|²` is at most the weight of the theorems with half of the exponent. -/
theorem norm_sum {θ h : ℝ} (h0 : 0 < h) (θ0 : 0 ≤ θ) (z : E × E) :
    (1 + h * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) ^ (θ / 2 / h) ≤ (1 + h * ‖z‖ ^ 2) ^ (θ / h) := by
  have a := pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le z) 2
  have b := pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le z) 2
  exact GrowLaw.wt_scale h0 θ0 one_le_two (by positivity) (by linarith)

end RTS.GrowRare
