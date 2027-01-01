import RTS.Accuracy.GrowingNoise.BayesianRegression

/-!
# The cut acts rarely (paper: `thm:minibatch`)

Under the stationary law of the chain with step size `h`, the probability that the cut at `κ` changes the covariance estimate
of a half batch in the next step is exponentially small in `1 / h` (`cut_rare`).
`smooth_rare` is the case of scores without a clip.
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

end RTS.GrowRare
