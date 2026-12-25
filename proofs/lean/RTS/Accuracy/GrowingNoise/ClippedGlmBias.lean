import RTS.Accuracy.GrowingNoise.LinearGrowthForces

/-!
# The bias of the algorithm for generalized linear models (paper: `thm:minibatch`)

`glm_clip`: every batch size, the data part of every score clipped at the length `ℓ h`, where `h ℓ h → 0` and `h (ℓ h)²` is
bounded below. `glm_large`: no clip, for large batches.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace RTS.GrowGlmBias

open CutSharp GrowClip GrowData GrowMain GrowGlm GrowForce StepExpansion ChainBounds MinibatchTheorem MinibatchInstances
    GrowExpand
open BatchVar (pr)

universe u v

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type v} [Fintype ι]
variable {a : ι → E} {ψ : ι → ℝ → ℝ} {w c : ι → ℝ} {M : ι → ℕ → ℝ} {Up : E → ℝ} {sp : E → E} {Sp : ℕ → ℝ} {α ζ ℓ : ℝ}

theorem clv_norm (l0 : 0 ≤ ℓ) (u : E) : ‖clv ℓ u‖ ≤ ‖u‖ := by
  rw [clv, norm_smul, norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left (norm_nonneg _) (min_le_left _ _)

/-- The potential of the target. -/
noncomputable def pot (a : ι → E) (ψ : ι → ℝ → ℝ) (Up : E → ℝ) (y : E) : ℝ := Up y + ∑ i, ψ i ⟪a i, y⟫

/-- The score computed from the data point `i`. -/
noncomputable def sco (a : ι → E) (ψ : ι → ℝ → ℝ) (w : ι → ℝ) (sp : E → E) (i : ι) (y : E) : E := sp y - dat a ψ w i y

/-- The score computed from the data point `i`, with the data part clipped at the length `ℓ`. -/
noncomputable def cls (a : ι → E) (ψ : ι → ℝ → ℝ) (w : ι → ℝ) (sp : E → E) (ℓ : ℝ) (i : ι) (y : E) : E := sp y -
    clv ℓ (dat a ψ w i y)

section glm

variable (G : Glm a ψ w c M Up sp Sp α ζ)
include G

/-! ### The smooth problem -/

theorem pot_smooth : ContDiff ℝ ∞ (pot a ψ Up) :=
  G.sU.add (ContDiff.sum fun i _ => (G.sψ i).comp (innerSL ℝ (a i)).contDiff)

theorem pot_grad (x v : E) : fderiv ℝ (pot a ψ Up) x v = -⟪tar a ψ sp x, v⟫ := by
  have d : ∀ i, HasFDerivAt (fun y => ψ i ⟪a i, y⟫) (deriv (ψ i) ⟪a i, x⟫ • innerSL ℝ (a i)) x := fun i => by
    have h1 : HasDerivAt (ψ i) (deriv (ψ i) ⟪a i, x⟫) ⟪a i, x⟫ :=
        ((G.sψ i).differentiable (by simp)).differentiableAt.hasDerivAt
    exact h1.comp_hasFDerivAt x (innerSL ℝ (a i)).hasFDerivAt
  have h : HasFDerivAt (pot a ψ Up) (fderiv ℝ Up x + ∑ i, deriv (ψ i) ⟪a i, x⟫ • innerSL ℝ (a i)) x :=
    ((G.sU.differentiable (by simp)).differentiableAt.hasFDerivAt).add (HasFDerivAt.fun_sum fun i _ => d i)
  rw [h.fderiv, tar, inner_sub_left, sum_inner, _root_.add_apply, G.gU, sum_apply]
  simp only [real_inner_smul_left, _root_.smul_apply, innerSL_apply_apply, smul_eq_mul]
  ring

theorem tar_force [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : ∃ S, Force (tar a ψ sp) S :=
    ⟨_, GrowMain.force_sub G.fp (force_sum fun i => force_ridge (G.dψ i) (a i))⟩

theorem sco_force [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (i : ι) : ∃ S, Force (sco a ψ w sp i) S := by
  have h := force_smul (force_ridge (G.dψ i) (a i)) (1 / w i)
  have e : (fun x => (1 / w i) • deriv (ψ i) ⟪a i, x⟫ • a i) = dat a ψ w i := by funext x; rw [smul_smul]; rfl
  rw [e] at h
  exact ⟨_, GrowMain.force_sub G.fp h⟩

theorem sco_mean (y : E) : ∑ i, w i • sco a ψ w sp i y = tar a ψ sp y := by
  simp only [sco, smul_sub, sum_sub_distrib]
  rw [← sum_smul, G.w1, one_smul, tar]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  have := (G.w0 i).ne'
  rw [dat, smul_smul]; congr 1; field_simp

theorem tar_inw (y : E) : ⟪y, tar a ψ sp y⟫ ≤ -(α / 2) * ‖y‖ ^ 2 + (ζ + (∑ i, c i * ‖a i‖) ^ 2 / (2 * α)) := by
  -- a clip that does not act at `y`
  obtain ⟨L, hL⟩ : ∃ L, L = ∑ i, 1 / w i * |deriv (ψ i) ⟪a i, y⟫| * ‖a i‖ := ⟨_, rfl⟩
  have p : ∀ i, 0 ≤ 1 / w i * |deriv (ψ i) ⟪a i, y⟫| * ‖a i‖ := fun i => by have := G.w0 i; positivity
  have L0 : 0 ≤ L := by rw [hL]; exact sum_nonneg fun i _ => p i
  have e : tar a ψ sp y = sl a ψ w sp L y := by
    rw [tar, sl, ← G.mean_clv L0]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    have w0 := G.w0 i
    rw [clv_eq, dat, smul_smul]
    · congr 1; field_simp
    · rw [dat, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity), hL]
      exact single_le_sum (f := fun i => 1 / w i * |deriv (ψ i) ⟪a i, y⟫| * ‖a i‖) (fun i _ => p i) (mem_univ i)
  rw [e]; exact G.sl_inw L0 y

/-! ### The clipped problem -/

theorem dat_grow (i : ι) (y : E) : ‖dat a ψ w i y‖ ≤ (∑ i, 1 / w i * (|deriv (ψ i) 0| + M i 1 * ‖a i‖) * ‖a i‖) * (1 + ‖y‖) :=
    by
  have m := G.M0
  have w0 := G.w0
  have h : |deriv (ψ i) ⟪a i, y⟫| ≤ |deriv (ψ i) 0| + M i 1 * (‖a i‖ * ‖y‖) := by
    have h1 := G.p_lip i ⟪a i, y⟫ 0
    rw [sub_zero] at h1
    have h2 := abs_sub_abs_le_abs_sub (deriv (ψ i) ⟪a i, y⟫) (deriv (ψ i) 0)
    have h3 := mul_le_mul_of_nonneg_left (G.ip_abs i y) (m i)
    linarith
  have t : 1 / w i * (|deriv (ψ i) 0| + M i 1 * ‖a i‖) * ‖a i‖ ≤ ∑ i, 1 / w i * (|deriv (ψ i) 0| + M i 1 * ‖a i‖) * ‖a i‖ :=
    single_le_sum (f := fun i => 1 / w i * (|deriv (ψ i) 0| + M i 1 * ‖a i‖) * ‖a i‖)
      (fun i _ => by have := m i; have := w0 i; positivity) (mem_univ i)
  have wi := w0 i
  have mi := m i
  have y0 := norm_nonneg y
  rw [dat, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
  calc _ ≤ 1 / w i * (|deriv (ψ i) 0| + M i 1 * (‖a i‖ * ‖y‖)) * ‖a i‖ := by gcongr
    _ ≤ 1 / w i * ((|deriv (ψ i) 0| + M i 1 * ‖a i‖) * (1 + ‖y‖)) * ‖a i‖ := by
        gcongr
        nlinarith [mul_nonneg (abs_nonneg (deriv (ψ i) 0)) y0, mul_nonneg mi (norm_nonneg (a i))]
    _ = 1 / w i * (|deriv (ψ i) 0| + M i 1 * ‖a i‖) * ‖a i‖ * (1 + ‖y‖) := by ring
    _ ≤ _ := by gcongr

theorem clv_lip (l0 : 0 ≤ ℓ) (i : ι) (y y' : E) :
    ‖clv ℓ (dat a ψ w i y) - clv ℓ (dat a ψ w i y')‖ ≤ (∑ i, 1 / w i * M i 1 * ‖a i‖ ^ 2) * ‖y - y'‖ := by
  have m := G.M0
  have w0 := G.w0
  have t : 1 / w i * M i 1 * ‖a i‖ ^ 2 ≤ ∑ i, 1 / w i * M i 1 * ‖a i‖ ^ 2 :=
    single_le_sum (f := fun i => 1 / w i * M i 1 * ‖a i‖ ^ 2) (fun i _ => by have := m i; have := w0 i; positivity) (mem_univ i)
  have h := G.q_lip (ℓ := ℓ) i ⟪a i, y⟫ ⟪a i, y'⟫
  rw [← inner_sub_right] at h
  have h' := h.trans (mul_le_mul_of_nonneg_left (G.ip_abs i (y - y')) (m i))
  have wi := w0 i
  rw [G.clv_dat l0, G.clv_dat l0, ← sub_smul, ← mul_sub, norm_smul, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by positivity : 0 < 1 / w i)]
  calc _ ≤ 1 / w i * (M i 1 * (‖a i‖ * ‖y - y'‖)) * ‖a i‖ := by gcongr
    _ = 1 / w i * M i 1 * ‖a i‖ ^ 2 * ‖y - y'‖ := by ring
    _ ≤ _ := by gcongr

theorem cls_mean (l0 : 0 ≤ ℓ) (y : E) : ∑ i, w i • cls a ψ w sp ℓ i y = sl a ψ w sp ℓ y := by
  simp only [cls, smul_sub, sum_sub_distrib]
  rw [← sum_smul, G.w1, one_smul, G.mean_clv l0, sl]

/-- The error of a clipped score is at most twice the largest data part. -/
theorem err_le (l0 : 0 ≤ ℓ) {y : E} {B : ℝ} (hB : ∀ i, ‖clv ℓ (dat a ψ w i y)‖ ≤ B) (i : ι) :
    ‖cls a ψ w sp ℓ i y - sl a ψ w sp ℓ y‖ ≤ 2 * B := by
  have e : cls a ψ w sp ℓ i y - sl a ψ w sp ℓ y = ∑ i, w i • clv ℓ (dat a ψ w i y) - clv ℓ (dat a ψ w i y) := by
    rw [cls, sl, G.mean_clv l0]; abel
  have s : ‖∑ i, w i • clv ℓ (dat a ψ w i y)‖ ≤ ∑ i, w i * B := norm_sum_le_of_le _ fun i _ => by
    rw [norm_smul, norm_of_nonneg (G.w0 i).le]
    exact mul_le_mul_of_nonneg_left (hB i) (G.w0 i).le
  rw [← sum_mul, G.w1, one_mul] at s
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  linarith [hB i]

theorem err_lip (l0 : 0 ≤ ℓ) (i : ι) (y y' : E) :
    ‖(cls a ψ w sp ℓ i y - sl a ψ w sp ℓ y) - (cls a ψ w sp ℓ i y' - sl a ψ w sp ℓ y')‖ ≤
      2 * (∑ i, 1 / w i * M i 1 * ‖a i‖ ^ 2) * ‖y - y'‖ := by
  have e : (cls a ψ w sp ℓ i y - sl a ψ w sp ℓ y) - (cls a ψ w sp ℓ i y' - sl a ψ w sp ℓ y') =
      ∑ i, w i • (clv ℓ (dat a ψ w i y) - clv ℓ (dat a ψ w i y')) - (clv ℓ (dat a ψ w i y) - clv ℓ (dat a ψ w i y')) := by
    simp only [cls, sl, ← G.mean_clv l0, smul_sub, sum_sub_distrib]; abel
  obtain ⟨L, hL⟩ : ∃ L, L = ∑ i, 1 / w i * M i 1 * ‖a i‖ ^ 2 := ⟨_, rfl⟩
  have k := fun i => clv_lip G l0 i y y'
  rw [← hL] at k ⊢
  have s : ‖∑ i, w i • (clv ℓ (dat a ψ w i y) - clv ℓ (dat a ψ w i y'))‖ ≤ ∑ i, w i * (L * ‖y - y'‖) :=
      norm_sum_le_of_le _ fun i _ => by
    rw [norm_smul, norm_of_nonneg (G.w0 i).le]
    exact mul_le_mul_of_nonneg_left (k i) (G.w0 i).le
  rw [← sum_mul, G.w1, one_mul] at s
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  linarith [k i]

/-- Where no clip acts the scores are the smooth ones. -/
theorem off (l0 : 0 ≤ ℓ) {y : E} (h : ∀ i, ‖dat a ψ w i y‖ ≤ ℓ) :
    sl a ψ w sp ℓ y = tar a ψ sp y ∧ ∀ i, cls a ψ w sp ℓ i y = sco a ψ w sp i y := by
  have k : ∀ i, cls a ψ w sp ℓ i y = sco a ψ w sp i y := fun i => by rw [cls, clv_eq (h i), sco]
  refine ⟨?_, k⟩
  rw [← cls_mean G l0, ← sco_mean G]
  exact sum_congr rfl fun i _ => by rw [k]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **The clipped scores satisfy all conditions of the bias theorem**, with constants that depend neither on the step nor on
the clip. -/
theorem scores {l : ℝ → ℝ} (l0 : ∀ h, 0 ≤ l h) {h₀ c₀ : ℝ} (c00 : 0 < c₀) (lo : ∀ h, 0 < h → h ≤ h₀ → c₀ ≤ h * l h ^ 2) :
    ∃ (k CU Cs r : ℝ), 0 ≤ CU ∧ 0 ≤ Cs ∧ 0 < r ∧
      Scores w (fun h => ul a ψ w Up k (l h)) (fun h => sl a ψ w sp (l h))
          (fun h i y => cls a ψ w sp (l h) i y - sl a ψ w sp (l h) y)
        (tar a ψ sp) (fun i y => sco a ψ w sp i y - tar a ψ sp y) h₀ r (α / 2) (ζ + (∑ i, c i * ‖a i‖) ^ 2 / (2 * α))
        (Sp 1 + ∑ i, M i 1 * ‖a i‖ ^ 2) (α / 4) CU Cs (2 * ∑ i, 1 / w i * (|deriv (ψ i) 0| + M i 1 * ‖a i‖) * ‖a i‖) := by
  have m := G.M0
  have w0 := G.w0
  have S0 := G.S0
  obtain ⟨k₀, _, -, hk⟩ := GrowMain.pot G.sU G.gU G.fp G.α0 G.inw
  obtain ⟨Cd, hCd⟩ : ∃ C, C = ∑ i, 1 / w i * (|deriv (ψ i) 0| + M i 1 * ‖a i‖) * ‖a i‖ := ⟨_, rfl⟩
  have Cd0 : 0 ≤ Cd := by rw [hCd]; exact sum_nonneg fun i _ => by have := m i; have := w0 i; positivity
  obtain ⟨L, hL⟩ : ∃ L, L = Sp 1 + ∑ i, M i 1 * ‖a i‖ ^ 2 := ⟨_, rfl⟩
  have L0 : 0 ≤ L := by rw [hL]; exact add_nonneg S0 (sum_nonneg fun i _ => mul_nonneg (m i) (sq_nonneg _))
  obtain ⟨L', hL'⟩ : ∃ L, L = 2 * ∑ i, 1 / w i * M i 1 * ‖a i‖ ^ 2 := ⟨_, rfl⟩
  have L'0 : 0 ≤ L' := by rw [hL']; exact mul_nonneg two_pos.le (sum_nonneg fun i _ => by have := m i; have := w0 i; positivity)
  obtain ⟨K, hK⟩ : ∃ K, K = ‖sp 0‖ + ∑ i, |deriv (ψ i) 0| * ‖a i‖ := ⟨_, rfl⟩
  have K0 : 0 ≤ K := by rw [hK]; positivity
  have lipS := fun h y y' => G.sl_lip (ℓ := l h) y y'
  have lipE := fun h i y y' => err_lip G (sp := sp) (l0 h) i y y'
  have gd := dat_grow G
  rw [← hL] at lipS
  rw [← hL'] at lipE
  rw [← hCd] at gd
  refine ⟨k₀ + 2 * (∑ i, c i * ‖a i‖) ^ 2 / α, _, K + L, c₀ / (2 * Cd ^ 2 + 1), ?_, by positivity, by positivity,
    { cont := fun h _ _ => ?_
      cs := fun h => ?_
      cx := fun h i => ?_
      lo := fun h _ _ y => G.ul_lo (l0 h) (fun y => (hk y).1) y
      up := fun h _ _ y => G.ul_up (l0 h) y
      desc := fun h _ _ y d => G.ul_step y d
      inw := fun h _ _ y => G.sl_inw (l0 h) y
      mean := fun h _ _ y => ?_
      gs := fun h _ _ y => ?_
      gx := fun h _ _ i y => ?_
      lip := fun ρ => ⟨L + L', by positivity, fun h _ _ y y' _ _ => ⟨?_, fun i => ?_⟩⟩
      eqs := fun h h0 hh y hy => ?_ }⟩
  · exact add_nonneg (add_nonneg (abs_nonneg _) (hK ▸ K0)) (hL ▸ L0)
  · exact (G.sU.continuous.add continuous_const).add (continuous_finsetSum _ fun i _ =>
      (prim_cont (G.q_cont i) (G.q_lip i)).comp (innerSL ℝ (a i)).continuous)
  · have : LipschitzWith (Real.toNNReal L) (sl a ψ w sp (l h)) := LipschitzWith.of_dist_le_mul fun x y => by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ L0]; exact lipS h x y
    exact this.continuous
  · have : LipschitzWith (Real.toNNReal L') fun y => cls a ψ w sp (l h) i y - sl a ψ w sp (l h) y :=
      LipschitzWith.of_dist_le_mul fun x y => by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ L'0]; exact lipE h i x y
    exact this.continuous
  · simp only [smul_sub, sum_sub_distrib]
    rw [cls_mean G (l0 h), ← sum_smul, G.w1, one_smul, sub_self]
  · have z := G.sl_zero (l0 h)
    rw [← hK] at z
    have b := lipS h y 0
    rw [sub_zero] at b
    have d := norm_sub_norm_le (sl a ψ w sp (l h) y) (sl a ψ w sp (l h) 0)
    have := norm_nonneg y
    nlinarith [mul_nonneg K0 this]
  · rw [← hCd, mul_assoc]
    exact err_le G (l0 h) (fun i => (clv_norm (l0 h) _).trans (gd i y)) i
  · exact (lipS h y y').trans (by gcongr; linarith)
  · exact (lipE h i y y').trans (by gcongr; linarith)
  · have o := off G (sp := sp) (l0 h) (y := y) fun i => by
      refine (gd i y).trans ((sq_le_sq₀ (by positivity) (l0 h)).mp ?_)
      have q : (Cd * (1 + ‖y‖)) ^ 2 ≤ 2 * Cd ^ 2 * (1 + ‖y‖ ^ 2) := by
        nlinarith [mul_nonneg (sq_nonneg Cd) (sq_nonneg (‖y‖ - 1))]
      have q2 : (2 * Cd ^ 2 + 1) * (h * (1 + ‖y‖ ^ 2)) ≤ c₀ := by
        have := (le_div_iff₀ (by positivity)).mp hy; linarith
      have q3 : h * (Cd * (1 + ‖y‖)) ^ 2 ≤ h * l h ^ 2 := by
        refine le_trans ?_ (q2.trans (lo h h0 hh))
        have : 0 ≤ h * (1 + ‖y‖ ^ 2) := by positivity
        calc _ ≤ h * (2 * Cd ^ 2 * (1 + ‖y‖ ^ 2)) := by gcongr
          _ ≤ _ := by linarith
      exact le_of_mul_le_mul_left q3 h0
    exact ⟨o.1, fun i => by rw [o.1, o.2 i]⟩

end glm

section final

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {J : Type u} [Fintype J] [DecidableEq J] [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))]
  {ν : Measure ((J → ι) × (J → ι))} [IsProbabilityMeasure ν] {κ γ : ℝ}

/-- **The bias of the algorithm for a generalized linear model with clipped scores.** The batch has any size, and the data
part of every score is clipped at the length `l h`, where `h l(h) → 0` and `h l(h)²` stays away from zero. The target and the
coefficient of `h²` are those of the scores without the clip. -/
theorem glm_clip (G : Glm a ψ w c M Up sp Sp α ζ) (κ0 : 0 < κ) (κ1 : κ + κ ^ 2 / 16 < 2) (hγ : 0 < γ) {l : ℝ → ℝ}
    (l0 : ∀ h, 0 < h → 0 ≤ l h) (up : Tendsto (fun h => h * l h) (𝓝[>] 0) (𝓝 0)) {c₀ h₀ : ℝ} (c00 : 0 < c₀) (h00 : 0 < h₀)
    (lo : ∀ h, 0 < h → h ≤ h₀ → c₀ ≤ h * l h ^ 2) (hN : 2 ≤ Fintype.card J) (hν : ∀ b, ν.real {b} = pp (pr w) b) :
    GrowTheorem.Bias (fun h => trans h γ κ (cls a ψ w sp (l h)) ν) (volume.tilted fun x => -pot a ψ Up x) (tar a ψ sp)
      (nB fun i y => sco a ψ w sp i y - tar a ψ sp y) (SB fun i y => sco a ψ w sp i y - tar a ψ sp y) ν γ := by
  have m := G.M0
  have w0 := G.w0
  have α0 := G.α0
  have z0 : 0 ≤ ζ := by simpa using G.inw 0
  obtain ⟨k, CU, Cs, r, CU0, Cs0, r0, H⟩ := scores G (l := fun h => |l h|) (fun h => abs_nonneg _) c00 (h₀ := h₀)
    fun h h0 hh => by rw [sq_abs]; exact lo h h0 hh
  obtain ⟨ρ₀, ρ0, B⟩ := batch.{u, v} (E := E) (α := α / 2) (Λ := Sp 1 + ∑ i, M i 1 * ‖a i‖ ^ 2) (cU := α / 4)
    (Cn := 2 * ∑ i, 1 / w i * (|deriv (ψ i) 0| + M i 1 * ‖a i‖) * ‖a i‖) κ0 κ1 (by positivity)
    (add_nonneg G.S0 (sum_nonneg fun i _ => mul_nonneg (m i) (sq_nonneg _))) (by positivity)
    (mul_nonneg two_pos.le (sum_nonneg fun i _ => by have := m i; have := w0 i; positivity)) hγ
  -- the clipped noise far out
  obtain ⟨h₁, h10, hs⟩ : ∃ h₁, 0 < h₁ ∧ ∀ h, 0 < h → h ≤ h₁ → h ^ 2 * |l h| ^ 2 ≤ ρ₀ := by
    have := up.eventually (Metric.ball_mem_nhds (0 : ℝ) (sqrt_pos.mpr ρ0))
    obtain ⟨e, e0, he⟩ := (mem_nhdsGT_iff_exists_Ioc_subset).mp this
    refine ⟨e, e0, fun h h0 hh => ?_⟩
    have this : dist (h * l h) 0 < √ρ₀ := he ⟨h0, hh⟩
    rw [dist_zero_right, Real.norm_eq_abs] at this
    rw [← sq_abs h, ← mul_pow, ← abs_mul, ← Real.sq_sqrt ρ0.le]
    exact pow_le_pow_left₀ (abs_nonneg _) this.le 2
  have H' := H.mono (min_le_left h₀ h₁) le_rfl
  obtain ⟨S₀, F₀⟩ := tar_force G
  choose S₁ F₁ using sco_force G
  have N2 : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hN
  have R := B w ν hN (fun i => (w0 i).le) G.w1 hν _ _ _ _ _ _ r _ CU Cs (lt_min h00 h10) r0
    (add_nonneg z0 (by positivity)) CU0 Cs0 H' (fun h h0 hh y => ?_) (pot a ψ Up) S₀ _ (pot_smooth G) (pot_grad G) F₀
    fun i => force_sub (F₁ i) F₀
  · refine R.congr h00 fun h h0 _ => ?_
    simp only [add_sub_cancel, abs_of_nonneg (l0 h h0)]
  · have e := err_le (sp := sp) G (abs_nonneg (l h)) (y := y) (fun i => clv_le (abs_nonneg (l h)) _)
    have s : ∑ i, w i * ‖cls a ψ w sp |l h| i y - sl a ψ w sp |l h| y‖ ^ 2 ≤ 4 * |l h| ^ 2 := by
      calc _ ≤ ∑ i, w i * (2 * |l h|) ^ 2 := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (by gcongr; exact e i) (w0 i).le
        _ = _ := by rw [← sum_mul, G.w1]; ring
    have h2 := hs h h0 (hh.trans (min_le_right _ _))
    have j : 1 / (2 * (Fintype.card J : ℝ)) ≤ 1 / 4 := by gcongr; linarith
    calc _ ≤ h ^ 2 * (1 / 4 * (4 * |l h| ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul j s (sum_nonneg fun i _ => mul_nonneg (w0 i).le (sq_nonneg _)) (by norm_num))
              (sq_nonneg h)
      _ = h ^ 2 * |l h| ^ 2 := by ring
      _ ≤ ρ₀ * 1 := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (by have : 0 ≤ h ^ 2 * ‖y‖ ^ 2 := by positivity
                                             linarith) ρ0.le

omit [DecidableEq J] [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))] [Fintype J] [MeasurableSpace E]
    [BorelSpace E]
  [FiniteDimensional ℝ E] [IsProbabilityMeasure ν] in
/-- **The bias of the algorithm for a generalized linear model without a clip**, for large batches. -/
theorem glm_large [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (G : Glm a ψ w c M Up sp Sp α ζ) (κ0 : 0 < κ)
    (κ1 : κ + κ ^ 2 / 16 < 2) (hγ : 0 < γ) :
    ∃ J₀ : ℕ, ∀ {J : Type u} [Fintype J] [DecidableEq J] [MeasurableSpace (J → ι)]
        [MeasurableSingletonClass ((J → ι) × (J → ι))]
      (ν : Measure ((J → ι) × (J → ι))) [IsProbabilityMeasure ν], J₀ ≤ Fintype.card J → 2 ≤ Fintype.card J →
          (∀ b, ν.real {b} = pp (pr w) b) →
      GrowTheorem.Bias (fun h => trans h γ κ (sco a ψ w sp) ν) (volume.tilted fun x => -pot a ψ Up x) (tar a ψ sp)
        (nB fun i y => sco a ψ w sp i y - tar a ψ sp y) (SB fun i y => sco a ψ w sp i y - tar a ψ sp y) ν γ := by
  obtain ⟨S₀, F₀⟩ := tar_force G
  choose S₁ F₁ using sco_force G
  exact large κ0 κ1 hγ (fun i => (G.w0 i).le) G.w1 (pot_smooth G) (pot_grad G) F₀ (half_pos G.α0) (tar_inw G) F₁ (sco_mean G)

/-- **The clip acts rarely.** Under the stationary law the probability that the clip changes a score in the next step is
exponentially small in `1 / h`, so it is smaller than any power of `h`. -/
theorem clip_rare (G : Glm a ψ w c M Up sp Sp α ζ) {T : ℝ → E × E → Measure (E × E)} {pr₀ : Measure E} {s₀ : E → E}
    {n₀ : (J → ι) × (J → ι) → E → E} {S : (J → ι) × (J → ι) → E → E →L[ℝ] E} (H : GrowTheorem.Bias T pr₀ s₀ n₀ S ν γ)
        {l : ℝ → ℝ}
    (l0 : ∀ h, 0 < h → 0 ≤ l h) {c₀ h₀ : ℝ} (c00 : 0 < c₀) (h00 : 0 < h₀) (lo : ∀ h, 0 < h → h ≤ h₀ → c₀ ≤ h * l h ^ 2) :
    ∃ q h₁ B : ℝ, 0 < q ∧ 0 < h₁ ∧ ∀ h, 0 < h → h ≤ h₁ → ∀ μ : Measure (E × E), IsProbabilityMeasure μ → μ.bind (T h) = μ →
      μ.real {z | ∃ i, cls a ψ w sp (l h) i (ChainStep.mid h z) ≠ sco a ψ w sp i (ChainStep.mid h z)} ≤ B * exp (-(q / h)) := by
  obtain ⟨θ, h₁, B, θ0, h10, B0, μ, P, -, far, -⟩ := H
  have gd := dat_grow G
  have m := G.M0
  have w0 := G.w0
  obtain ⟨C, hC⟩ : ∃ C, C = ∑ i, 1 / w i * (|deriv (ψ i) 0| + M i 1 * ‖a i‖) * ‖a i‖ := ⟨_, rfl⟩
  have C0 : 0 ≤ C := by rw [hC]; exact sum_nonneg fun i _ => by have := m i; have := w0 i; positivity
  rw [← hC] at gd
  obtain ⟨d, hd⟩ : ∃ d, d = min 1 (c₀ / (12 * (C ^ 2 + 1))) := ⟨_, rfl⟩
  have d0 : 0 < d := by rw [hd]; positivity
  have d1 : d ≤ 1 := by rw [hd]; exact min_le_left _ _
  have d2 : 12 * (C ^ 2 + 1) * d ≤ c₀ := by
    rw [mul_comm, ← le_div_iff₀ (by positivity), hd]; exact min_le_right _ _
  refine ⟨θ / 2 * d, min (min h₀ h₁) d, B, by positivity, by positivity, fun h h0 hh μ' p st => ?_⟩
  have a1 : h ≤ h₀ := hh.trans ((min_le_left _ _).trans (min_le_left _ _))
  have a2 : h ≤ h₁ := hh.trans ((min_le_left _ _).trans (min_le_right _ _))
  have a3 : h ≤ d := hh.trans (min_le_right _ _)
  obtain ⟨q1, q2, q3, -⟩ := P h h0 a2
  rw [q3 μ' p st]
  refine le_trans (measureReal_mono fun z hz => ?_) (far d d1 h h0 a2)
  obtain ⟨i, hi⟩ := hz
  by_contra k
  rw [Set.mem_compl_iff, not_not, Set.mem_ofPred_eq, le_div_iff₀ h0] at k
  refine hi ?_
  rw [cls, sco, clv_eq]
  refine (gd i _).trans ((sq_le_sq₀ (by positivity) (l0 h h0)).mp ?_)
  have mi : ‖ChainStep.mid h z‖ ≤ 2 * ‖z‖ := by
    unfold ChainStep.mid
    have e1 := norm_fst_le z
    have e2 := norm_snd_le z
    have e3 : ‖(h / 2) • z.2‖ ≤ 1 * ‖z.2‖ := by
      rw [norm_smul, norm_of_nonneg (by positivity)]; gcongr; linarith
    exact (norm_add_le _ _).trans (by linarith)
  have q4 : h * (C * (1 + ‖ChainStep.mid h z‖)) ^ 2 ≤ h * l h ^ 2 := by
    refine le_trans ?_ (lo h h0 a1)
    calc _ ≤ h * (C * (1 + 2 * ‖z‖)) ^ 2 := by gcongr
      _ ≤ h * (C ^ 2 * (2 + 8 * ‖z‖ ^ 2)) := by
          gcongr
          nlinarith [mul_nonneg (sq_nonneg C) (sq_nonneg (2 * ‖z‖ - 1))]
      _ = C ^ 2 * (2 * h + 8 * (‖z‖ ^ 2 * h)) := by ring
      _ ≤ C ^ 2 * (2 * d + 8 * d) := by gcongr
      _ ≤ _ := by nlinarith [sq_nonneg C]
  exact le_of_mul_le_mul_left q4 h0

end final


end RTS.GrowGlmBias
