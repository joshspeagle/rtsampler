import RTS.Bias.RadialTargets.CleanBiasGaussian
import RTS.Bias.Shadow.ModifiedDensity
import RTS.Bias.AveragedStep.SchemeNoiseConstants

/-!
# The one-step bound for every palindromic splitting (paper: last sentence of `thm:clean-general`)

`F = O(h^k)` (`O k F`) means `‖F h z‖ ≤ h^k A e^{B|x|}` for `0 ≤ h ≤ 1` and every start `z = (x, u)`. Along a word with nonnegative arcs the position, the direction and
the energy error have expansions to second order in `h` with remainders of this kind (`inv_word`). The coefficients are the path functionals of `ShadowWord.path`.
They vanish in the energy error of a palindromic word whose drift arcs and kick arcs sum to one, so its one-step energy error is `O(h³)` (`step_word`), and such a
word is a `Scheme` (`scheme`). `scheme_five` is the family of five-stage splittings `D(λ) K(1/2) D(1-2λ) K(1/2) D(λ)`.
-/

open MeasureTheory Measure Real Set Filter Topology
open scoped ENNReal RealInnerProductSpace ContDiff

namespace RTS.GapWord

open Sampler FlowMap FlowSteps ShadowThm ShadowWord ShadowDensity ShadowMain AvgKick BiasKernel BiasTame BiasDrift BiasGauss

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {U V W : Type*} [NormedAddCommGroup U] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]

/-- `F = O(h^k)` with at most exponential growth in the start. -/
def O (k : ℕ) (F : ℝ → Phase E → V) : Prop :=
  ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ h : ℝ, 0 ≤ h → h ≤ 1 → ∀ z : Phase E, ‖F h z‖ ≤ h ^ k * (A * exp (B * ‖z.1‖))

omit [NormedSpace ℝ V] in
theorem O.le {k : ℕ} {F : ℝ → Phase E → V} {G : ℝ → Phase E → W} (hG : O k G) (C : ℝ) (C0 : 0 ≤ C)
    (H : ∀ h, 0 ≤ h → h ≤ 1 → ∀ z, ‖F h z‖ ≤ C * ‖G h z‖) : O k F := by
  obtain ⟨A, B, A0, B0, b⟩ := hG
  refine ⟨C * A, B, by positivity, B0, fun h h0 h1 z => (H h h0 h1 z).trans ?_⟩
  calc _ ≤ C * (h ^ k * (A * exp (B * ‖z.1‖))) := mul_le_mul_of_nonneg_left (b h h0 h1 z) C0
    _ = _ := by ring

omit [NormedSpace ℝ V] in
theorem O.add {k : ℕ} {F G : ℝ → Phase E → V} (hF : O k F) (hG : O k G) : O k fun h z => F h z + G h z := by
  obtain ⟨A, B, A0, B0, b⟩ := hF
  obtain ⟨A', B', A0', B0', b'⟩ := hG
  refine ⟨A + A', max B B', by positivity, le_max_of_le_left B0, fun h h0 h1 z =>
    (norm_add_le _ _).trans ((add_le_add (b h h0 h1 z) (b' h h0 h1 z)).trans ?_)⟩
  have e1 : exp (B * ‖z.1‖) ≤ exp (max B B' * ‖z.1‖) := exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have e2 : exp (B' * ‖z.1‖) ≤ exp (max B B' * ‖z.1‖) := exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  calc _ ≤ h ^ k * (A * exp (max B B' * ‖z.1‖)) + h ^ k * (A' * exp (max B B' * ‖z.1‖)) := by gcongr
    _ = _ := by ring

omit [NormedSpace ℝ V] in
theorem O.neg {k : ℕ} {F : ℝ → Phase E → V} (hF : O k F) : O k fun h z => -F h z := hF.le 1 zero_le_one fun h _ _ z => by rw [norm_neg, one_mul]

omit [NormedSpace ℝ V] in
theorem O.sub {k : ℕ} {F G : ℝ → Phase E → V} (hF : O k F) (hG : O k G) : O k fun h z => F h z - G h z := by
  simpa only [sub_eq_add_neg] using hF.add hG.neg

omit [NormedSpace ℝ V] in
/-- A product estimate. -/
theorem O.two {j k : ℕ} {F : ℝ → Phase E → V} {G : ℝ → Phase E → W} {Q : ℝ → Phase E → U} (hF : O j F) (hG : O k G) (C : ℝ) (C0 : 0 ≤ C)
    (H : ∀ h, 0 ≤ h → h ≤ 1 → ∀ z, ‖Q h z‖ ≤ C * (‖F h z‖ * ‖G h z‖)) : O (j + k) Q := by
  obtain ⟨A, B, A0, B0, b⟩ := hF
  obtain ⟨A', B', A0', B0', b'⟩ := hG
  refine ⟨C * (A * A'), B + B', by positivity, by positivity, fun h h0 h1 z => (H h h0 h1 z).trans ?_⟩
  have e : exp ((B + B') * ‖z.1‖) = exp (B * ‖z.1‖) * exp (B' * ‖z.1‖) := by rw [← exp_add]; ring_nf
  have m := mul_le_mul (b h h0 h1 z) (b' h h0 h1 z) (norm_nonneg _) (by positivity)
  calc _ ≤ C * ((h ^ j * (A * exp (B * ‖z.1‖))) * (h ^ k * (A' * exp (B' * ‖z.1‖)))) := mul_le_mul_of_nonneg_left m C0
    _ = _ := by rw [e, pow_add]; ring

theorem O.inner {j k : ℕ} {F G : ℝ → Phase E → E} (hF : O j F) (hG : O k G) : O (j + k) fun h z => ⟪F h z, G h z⟫ :=
  hF.two hG 1 zero_le_one fun h _ _ z => by rw [one_mul]; exact norm_inner_le_norm _ _

/-- Multiplication by `a h^n`. -/
theorem O.hs {k : ℕ} (n : ℕ) (a : ℝ) {F : ℝ → Phase E → V} (hF : O k F) : O (n + k) fun h z => (h ^ n * a) • F h z := by
  obtain ⟨A, B, A0, B0, b⟩ := hF
  refine ⟨|a| * A, B, by positivity, B0, fun h h0 h1 z => ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg h0 n)]
  calc _ ≤ h ^ n * |a| * (h ^ k * (A * exp (B * ‖z.1‖))) := mul_le_mul_of_nonneg_left (b h h0 h1 z) (by positivity)
    _ = _ := by rw [pow_add]; ring

omit [NormedSpace ℝ V] in
theorem O.unit {F : ℝ → Phase E → V} (C : ℝ) (C0 : 0 ≤ C) (H : ∀ h, 0 ≤ h → h ≤ 1 → ∀ z, ‖F h z‖ ≤ C) : O 0 F :=
  ⟨C, 0, C0, le_rfl, fun h h0 h1 z => by simpa using H h h0 h1 z⟩

theorem norm_tang (w : E) (u : Dir E) : ‖tang w u‖ ≤ ‖w‖ := norm_tang_le w (norm_dir u)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {L : E → ℝ} {m b M Γ γ : ℝ}

/-- The Taylor expansion of the score at a point. -/
theorem score_taylor (h : Tame L m b M Γ γ) (x y : E) (hy : ‖y - x‖ ≤ 1) :
    ‖scr L y - scr L x + Hess L x (y - x)‖ ≤ Γ * exp (γ * ‖x‖) * ‖y - x‖ ^ 2 := by
  have G' : 0 ≤ Γ * exp (γ * ‖x‖) := mul_nonneg h.G0 (exp_pos _).le
  have H := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := fun y => gradient L y - Hess L x y) (f' := fun y => Hess L y - Hess L x)
    (s := Metric.closedBall x ‖y - x‖) (C := Γ * exp (γ * ‖x‖) * ‖y - x‖)
    (fun v _ => ((h.hasD v).sub (Hess L x).hasFDerivAt).hasFDerivWithinAt) (fun v hv => by
      rw [Metric.mem_closedBall, dist_eq_norm] at hv
      exact (h.third x v (hv.trans hy)).trans (mul_le_mul_of_nonneg_left hv G')) (convex_closedBall _ _)
    (Metric.mem_closedBall_self (norm_nonneg _)) (show y ∈ _ by rw [Metric.mem_closedBall, dist_eq_norm])
  have e : scr L y - scr L x + Hess L x (y - x) = -((gradient L y - Hess L x y) - (gradient L x - Hess L x x)) := by
    simp only [scr, map_sub]; abel
  rw [e, norm_neg]
  refine H.trans (le_of_eq (by ring))

/-- The value of `s · u`. -/
noncomputable def sg (L : E → ℝ) (z : Phase E) : ℝ := ⟪scr L z.1, (z.2 : E)⟫

/-- The value of `uᵀ H u`. -/
noncomputable def ka (L : E → ℝ) (z : Phase E) : ℝ := ⟪Hess L z.1 z.2, (z.2 : E)⟫

/-- The turning `c P_u s`. -/
noncomputable def tu (L : E → ℝ) (z : Phase E) : E := tang (fld (scr L) z.1) z.2

/-- The value of `c |P_u s|²`. -/
noncomputable def et (L : E → ℝ) (z : Phase E) : ℝ := ⟪scr L z.1, tu L z⟫

/-- The expansions of the position, the direction and the energy error after a partial word with the path functionals `s`. -/
structure Inv (L : E → ℝ) (s : ShadowWord.Path) (Z : ℝ → Phase E → Phase E) (Q : ℝ → Phase E → ℝ) : Prop where
  p0 : 0 ≤ s.p
  p1 : s.p ≤ 1
  mv : ∀ h, 0 ≤ h → h ≤ 1 → ∀ z, ‖(Z h z).1 - z.1‖ ≤ h * s.p
  x2 : O 2 fun h (z : Phase E) => (Z h z).1 - z.1 - (h ^ 1 * s.p) • (z.2 : E)
  v2 : O 2 fun h (z : Phase E) => ((Z h z).2 : E) - z.2 - (h ^ 1 * s.r) • tu L z
  w3 : O 3 fun h (z : Phase E) => L (Z h z).1 - L z.1 + Q h z - h * (s.r - s.p) * sg L z - h ^ 2 * (s.p ^ 2 / 2 - s.M) * ka L z -
    h ^ 2 * (s.r ^ 2 / 2 - s.p * s.r + s.M) * et L z

section step

variable {s : ShadowWord.Path} {Z : ℝ → Phase E → Phase E} {Q : ℝ → Phase E → ℝ}

theorem score_O (h : Tame L m b M Γ γ) (H : Inv L s Z Q) : O 0 fun h (z : Phase E) => scr L (Z h z).1 := by
  have M0 := h.M0
  refine ⟨‖scr L 0‖ + 2 * M, 1, by positivity, zero_le_one, fun t t0 t1 z => ?_⟩
  have := (h.size z.1 (Z t z).1 ((H.mv t t0 t1 z).trans (mul_le_one₀ t1 H.p0 H.p1))).1
  simpa using this

theorem start_O (h : Tame L m b M Γ γ) : O 0 fun (_ : ℝ) (z : Phase E) => scr L z.1 := by
  have M0 := h.M0
  refine ⟨‖scr L 0‖ + 2 * M, 1, by positivity, zero_le_one, fun t t0 t1 z => ?_⟩
  simpa using (h.size z.1 z.1 (by simp)).1

omit [MeasurableSpace E] [BorelSpace E] in
theorem fld_O {Y : ℝ → Phase E → E} {k : ℕ} (hY : O k Y) : O k fun h z => (cod E : ℝ)⁻¹ • Y h z :=
  hY.le (cod E : ℝ)⁻¹ (by positivity) fun h _ _ z => by rw [norm_smul, Real.norm_of_nonneg (by positivity)]

theorem tu_O (h : Tame L m b M Γ γ) : O 0 fun (_ : ℝ) (z : Phase E) => tu L z :=
  (fld_O (start_O h)).le 1 zero_le_one fun _ _ _ z => by rw [one_mul]; exact norm_tang _ _

theorem x1 (H : Inv L s Z Q) : O 1 fun h (z : Phase E) => (Z h z).1 - z.1 :=
  ⟨s.p, 0, H.p0, le_rfl, fun h h0 h1 z => by simpa using H.mv h h0 h1 z⟩

theorem O.mono {j k : ℕ} {F : ℝ → Phase E → W} (hF : O k F) (hjk : j ≤ k) : O j F := by
  obtain ⟨A, B, A0, B0, b⟩ := hF
  exact ⟨A, B, A0, B0, fun h h0 h1 z => (b h h0 h1 z).trans (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one h0 h1 hjk) (by positivity))⟩

theorem v1 (h : Tame L m b M Γ γ) (H : Inv L s Z Q) : O 1 fun h (z : Phase E) => ((Z h z).2 : E) - z.2 := by
  have := (H.v2.mono (show 1 ≤ 2 by norm_num)).add ((tu_O h).hs 1 s.r)
  refine this.le 1 zero_le_one fun t _ _ z => ?_
  rw [one_mul, sub_add_cancel]

theorem dir_O (V : ℝ → Phase E → Dir E) : O 0 fun h z => (V h z : E) := O.unit 1 zero_le_one fun h _ _ z => by rw [norm_dir]

/-- The score at the current point. -/
theorem s2 (h : Tame L m b M Γ γ) (H : Inv L s Z Q) : O 2 fun h (z : Phase E) => scr L (Z h z).1 - scr L z.1 + (h ^ 1 * s.p) • Hess L z.1 z.2 := by
  have g0 := h.g0
  have G0 := h.G0
  have a1 : O 2 fun h (z : Phase E) => scr L (Z h z).1 - scr L z.1 + Hess L z.1 ((Z h z).1 - z.1) := by
    refine ⟨Γ, γ, G0, g0, fun t t0 t1 z => ?_⟩
    have q := H.mv t t0 t1 z
    refine (score_taylor h _ _ (q.trans (mul_le_one₀ t1 H.p0 H.p1))).trans ?_
    have q' : ‖(Z t z).1 - z.1‖ ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (q.trans (mul_le_of_le_one_right t0 H.p1)) 2
    calc _ ≤ Γ * exp (γ * ‖z.1‖) * t ^ 2 := by gcongr
      _ = _ := by ring
  have a2 : O 2 fun h (z : Phase E) => Hess L z.1 ((Z h z).1 - z.1 - (h ^ 1 * s.p) • (z.2 : E)) :=
    H.x2.le M h.M0.le fun t _ _ z => (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (h.hess _) (norm_nonneg _))
  refine (a1.sub a2).le 1 zero_le_one fun t _ _ z => ?_
  rw [one_mul]; refine le_of_eq (congrArg _ ?_)
  simp only [map_sub, map_smul]; abel

/-- `s · u` at the current point. -/
theorem sg2 (h : Tame L m b M Γ γ) (H : Inv L s Z Q) :
    O 2 fun h (z : Phase E) => ⟪scr L (Z h z).1, ((Z h z).2 : E)⟫ - sg L z - h * s.r * et L z + h * s.p * ka L z := by
  have a1 := (s2 h H).inner (dir_O fun h z => (Z h z).2)
  have a2 := (start_O h).inner H.v2
  have hu : O 0 fun (_ : ℝ) (z : Phase E) => Hess L z.1 (z.2 : E) := O.unit M h.M0.le fun _ _ _ z => by
    have := (Hess L z.1).le_opNorm z.2
    rw [norm_dir, mul_one] at this
    exact this.trans (h.hess _)
  have a3 := (hu.inner (v1 h H)).hs 1 s.p
  refine ((a1.add a2).sub a3).le 1 zero_le_one fun t _ _ z => ?_
  rw [one_mul]; refine le_of_eq (congrArg _ ?_)
  simp only [sg, ka, et, inner_add_left, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, smul_eq_mul, pow_one]; ring

/-- `uᵀ H u` at the current point. -/
theorem ka1 (h : Tame L m b M Γ γ) (H : Inv L s Z Q) : O 1 fun h (z : Phase E) => ⟪Hess L (Z h z).1 (Z h z).2, ((Z h z).2 : E)⟫ - ka L z := by
  have a1 : O 1 fun h (z : Phase E) => ⟪(Hess L (Z h z).1 - Hess L z.1) (Z h z).2, ((Z h z).2 : E)⟫ := by
    refine ⟨Γ, γ, h.G0, h.g0, fun t t0 t1 z => ?_⟩
    have G0 := h.G0
    have q := H.mv t t0 t1 z
    refine (norm_inner_le_norm _ _).trans ?_
    rw [norm_dir, mul_one]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [norm_dir, mul_one]
    refine (h.third _ _ (q.trans (mul_le_one₀ t1 H.p0 H.p1))).trans ?_
    have q' := q.trans (mul_le_of_le_one_right t0 H.p1)
    calc _ ≤ Γ * exp (γ * ‖z.1‖) * t := by gcongr
      _ = _ := by ring
  have a2 : O 1 fun h (z : Phase E) => ⟪Hess L z.1 (Z h z).2, ((Z h z).2 : E)⟫ - ⟪Hess L z.1 z.2, (z.2 : E)⟫ :=
    (v1 h H).le (2 * M) (by have := h.M0; positivity) fun t _ _ z => sym_quad _ (h.hess _) (norm_dir _) (norm_dir _)
  refine (a1.add a2).le 1 zero_le_one fun t _ _ z => ?_
  rw [one_mul]; refine le_of_eq (congrArg _ ?_)
  have e : ∀ v : E, (Hess L (Z t z).1 - Hess L z.1) v = Hess L (Z t z).1 v - Hess L z.1 v := fun _ => rfl
  simp only [ka, e, inner_sub_left]; ring

/-- The turning at the current point. -/
theorem tu1 (h : Tame L m b M Γ γ) (H : Inv L s Z Q) : O 1 fun h (z : Phase E) => tu L (Z h z) - tu L z := by
  have a1 : O 1 fun h (z : Phase E) => tang (fld (scr L) (Z h z).1 - fld (scr L) z.1) ((Z h z).2 : E) := by
    refine (x1 H).le ((cod E : ℝ)⁻¹ * M) (by have := h.M0; positivity) fun t _ _ z => (norm_tang _ _).trans ?_
    rw [fld, fld, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.lip _ _) (by positivity)
  have a2 : O 1 fun h (z : Phase E) => tang (fld (scr L) z.1) ((Z h z).2 : E) - tang (fld (scr L) z.1) (z.2 : E) := by
    have := (fld_O (start_O h)).two (v1 h H) (Q := fun h (z : Phase E) => tang (fld (scr L) z.1) ((Z h z).2 : E) - tang (fld (scr L) z.1) (z.2 : E)) 2
      (by norm_num) fun t _ _ z => (tang_sub_dir _ (norm_dir _) (norm_dir _)).trans (le_of_eq (by rw [mul_assoc]; rfl))
    simpa using this
  refine (a1.add a2).le 1 zero_le_one fun t _ _ z => ?_
  rw [one_mul]; refine le_of_eq (congrArg _ ?_)
  rw [← tang_sub_field]; simp only [tu]; abel

theorem et1 (h : Tame L m b M Γ γ) (H : Inv L s Z Q) : O 1 fun h (z : Phase E) => et L (Z h z) - et L z := by
  have a1 : O 1 fun h (z : Phase E) => scr L (Z h z).1 - scr L z.1 := (x1 H).le M h.M0.le fun t _ _ z => h.lip _ _
  have t0 : O 0 fun h (z : Phase E) => tu L (Z h z) := (fld_O (score_O h H)).le 1 zero_le_one fun _ _ _ z => by rw [one_mul]; exact norm_tang _ _
  have b1 := a1.inner t0
  have b2 := (start_O h).inner (tu1 h H)
  refine (b1.add (by simpa using b2)).le 1 zero_le_one fun t _ _ z => ?_
  rw [one_mul]; refine le_of_eq (congrArg _ ?_)
  simp only [et, inner_sub_left, inner_sub_right]; ring

/-- One more drift. -/
theorem inv_drift (h : Tame L m b M Γ γ) (H : Inv L s Z Q) {a : ℝ} (a0 : 0 ≤ a) (a1 : s.p + a ≤ 1) :
    Inv L (s.add (.drift a)) (fun h z => ((Z h z).1 + (h * a) • ((Z h z).2 : E), (Z h z).2)) Q := by
  have p0 := H.p0
  have a1' : a ≤ 1 := by linarith
  refine ⟨add_nonneg H.p0 a0, a1, fun t t0 t1 z => ?_, ?_, H.v2, ?_⟩
  · have e : (Z t z).1 + (t * a) • ((Z t z).2 : E) - z.1 = ((Z t z).1 - z.1) + (t * a) • ((Z t z).2 : E) := by abel
    simp only [ShadowWord.Path.add]
    rw [e]; refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_dir, mul_one, Real.norm_of_nonneg (by positivity)]
    have := H.mv t t0 t1 z
    linarith
  · refine (H.x2.add ((v1 h H).hs 1 a)).le 1 zero_le_one fun t _ _ z => ?_
    rw [one_mul]; refine le_of_eq (congrArg _ ?_)
    simp only [ShadowWord.Path.add, pow_one]; module
  · have r : O 3 fun h (z : Phase E) => L ((Z h z).1 + (h * a) • ((Z h z).2 : E)) -
        (L (Z h z).1 - h * a * ⟪scr L (Z h z).1, ((Z h z).2 : E)⟫ + (h * a) ^ 2 / 2 * ⟪Hess L (Z h z).1 (Z h z).2, ((Z h z).2 : E)⟫) := by
      refine ⟨Γ * exp γ, γ, by have := h.G0; positivity, h.g0, fun t t0 t1 z => ?_⟩
      have G0 := h.G0
      have ta : 0 ≤ t * a := by positivity
      have ta' : t * a ≤ t := mul_le_of_le_one_right t0 a1'
      refine (h.taylor (Z t z).1 (norm_dir (Z t z).2) (by rw [abs_of_nonneg ta]; exact ta'.trans t1)).trans ?_
      have q := (h.size z.1 (Z t z).1 ((H.mv t t0 t1 z).trans (mul_le_one₀ t1 H.p0 H.p1))).2
      rw [abs_of_nonneg ta]
      calc _ ≤ Γ * (exp γ * exp (γ * ‖z.1‖)) * t ^ 3 := by gcongr
        _ = _ := by ring
    have b1 := (sg2 h H).hs 1 a
    have b2 := (ka1 h H).hs 2 (a ^ 2 / 2)
    refine (((H.w3.add r).sub b1).add b2).le 1 zero_le_one fun t _ _ z => ?_
    rw [one_mul]; refine le_of_eq (congrArg _ ?_)
    simp only [ShadowWord.Path.add, smul_eq_mul, pow_one]; ring

/-- One more kick. -/
theorem inv_kick (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (H : Inv L s Z Q) (a : ℝ) :
    Inv L (s.add (.kick a)) (fun h z => ((Z h z).1, KK ((h * a) • fld (scr L) (Z h z).1) (Z h z).2))
      fun h z => Q h z + cod E * log (ZK ((h * a) • fld (scr L) (Z h z).1) (Z h z).2) := by
  have cn := cod_ne hD
  have wO : O 1 fun h (z : Phase E) => (h * a) • fld (scr L) (Z h z).1 := by
    have := (fld_O (score_O h H)).hs 1 a
    simpa only [fld, pow_one, add_zero] using this
  have k2 : O 2 fun h (z : Phase E) => (KK ((h * a) • fld (scr L) (Z h z).1) (Z h z).2 : E) - (Z h z).2 - tang ((h * a) • fld (scr L) (Z h z).1) (Z h z).2 :=
    wO.two wO 2 (by norm_num) fun t _ _ z => (kick_est _ _).2.1.trans (le_of_eq (by ring))
  refine ⟨H.p0, H.p1, H.mv, H.x2, ?_, ?_⟩
  · refine ((H.v2.add k2).add ((tu1 h H).hs 1 a)).le 1 zero_le_one fun t _ _ z => ?_
    rw [one_mul]; refine le_of_eq (congrArg _ ?_)
    simp only [ShadowWord.Path.add, pow_one, tang_smul, tu]; module
  · have r1 : O 3 fun h (z : Phase E) => (cod E : ℝ) * (log (ZK ((h * a) • fld (scr L) (Z h z).1) (Z h z).2) -
        1 / 2 * (⟪((Z h z).2 : E), (h * a) • fld (scr L) (Z h z).1⟫ + ⟪(KK ((h * a) • fld (scr L) (Z h z).1) (Z h z).2 : E), (h * a) • fld (scr L) (Z h z).1⟫)) := by
      have w2 : O 2 fun h (z : Phase E) => ‖(h * a) • fld (scr L) (Z h z).1‖ ^ 2 := wO.two wO 1 zero_le_one fun t _ _ z => by
        rw [one_mul, norm_pow, norm_norm, sq]
      refine wO.two w2 (cod E) (by positivity) fun t _ _ z => ?_
      rw [norm_mul, Real.norm_of_nonneg (by positivity), norm_pow, norm_norm]
      refine mul_le_mul_of_nonneg_left ((kick_trap _ _).trans (le_of_eq (by ring))) (by positivity)
    have r2 : O 3 fun h (z : Phase E) => ((cod E : ℝ) / 2) • ⟪(KK ((h * a) • fld (scr L) (Z h z).1) (Z h z).2 : E) - (Z h z).2 -
        tang ((h * a) • fld (scr L) (Z h z).1) (Z h z).2, (h * a) • fld (scr L) (Z h z).1⟫ := by
      simpa using (k2.inner wO).hs 0 ((cod E : ℝ) / 2)
    have b1 := (sg2 h H).hs 1 a
    have b2 := (et1 h H).hs 2 (a ^ 2 / 2)
    refine ((((H.w3.add r1).add r2).add b1).add b2).le 1 zero_le_one fun t _ _ z => ?_
    rw [one_mul]; refine le_of_eq (congrArg _ ?_)
    obtain ⟨X, hX⟩ : ∃ X, X = (Z t z).1 := ⟨_, rfl⟩
    obtain ⟨v, hv⟩ : ∃ v, v = (Z t z).2 := ⟨_, rfl⟩
    have e1 : ∀ y : E, ⟪y, (t * a) • fld (scr L) X⟫ = t * a * (cod E : ℝ)⁻¹ * ⟪scr L X, y⟫ := fun y => by
      rw [fld, real_inner_smul_right, real_inner_smul_right, real_inner_comm]; ring
    have cc : (cod E : ℝ) * (cod E : ℝ)⁻¹ = 1 := mul_inv_cancel₀ cn
    simp only [ShadowWord.Path.add, smul_eq_mul, pow_one, et, tu, ← hX, ← hv, e1, inner_sub_right, tang_smul, real_inner_smul_right]
    linear_combination (t * a * ⟪scr L X, (v : E)⟫ + (t * a) ^ 2 / 2 * ⟪scr L X, tang (fld (scr L) X) (v : E)⟫) * cc

end step

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem pos_snoc {l : List Sub} {m : Sub} (h : Pos (l ++ [m])) : Pos l ∧ Pos [m] := by
  induction l with
  | nil => exact ⟨trivial, h⟩
  | cons m' l ih => cases m' with
    | drift a => exact ⟨⟨h.1, (ih h.2).1⟩, (ih h.2).2⟩
    | kick a => exact ⟨⟨h.1, (ih h.2).1⟩, (ih h.2).2⟩

/-- **The expansions along a word with nonnegative arcs.** -/
theorem inv_word (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (l : List Sub) : Pos l → dsum l ≤ 1 →
    Inv L (path l) (fun h z => st (fld (scr L)) (l.map (scale h)) z) fun h z => cod E * lt (fld (scr L)) (l.map (scale h)) z := by
  induction l using List.reverseRecOn with
  | nil =>
    intro _ _
    have z0 : ∀ k, O k fun (_ : ℝ) (_ : Phase E) => (0 : E) := fun k => ⟨0, 0, le_rfl, le_rfl, fun h _ _ z => by simp⟩
    have z1 : O 3 fun (_ : ℝ) (_ : Phase E) => (0 : ℝ) := ⟨0, 0, le_rfl, le_rfl, fun h _ _ z => by simp⟩
    refine ⟨le_rfl, zero_le_one, fun t _ _ z => ?_, ?_, ?_, ?_⟩
    · simp [st, run, path]
    · simpa [st, run, path] using z0 2
    · simpa [st, run, path] using z0 2
    · simpa [st, lt, run, tot, path] using z1
  | append_singleton l m ih =>
    intro hp hd
    obtain ⟨q1, q2⟩ := pos_snoc hp
    have d : dsum (l ++ [m]) = dsum l + dsum [m] := RTS.AvgSchemes.dsum_append _ _
    have d' : 0 ≤ dsum [m] := by cases m with
      | drift a => simpa [dsum] using q2.1
      | kick a => simp [dsum]
    have I := ih q1 (by linarith)
    have ep : path (l ++ [m]) = (path l).add m := by simp [path, List.foldl_append]
    have es : ∀ (h : ℝ) (z : Phase E), st (fld (scr L)) ((l ++ [m]).map (scale h)) z = st (fld (scr L)) [scale h m] (st (fld (scr L)) (l.map (scale h)) z) := fun h z => by
      simp only [st, List.map_append, run_append]; rfl
    have el : ∀ (h : ℝ) (z : Phase E), lt (fld (scr L)) ((l ++ [m]).map (scale h)) z =
        lt (fld (scr L)) (l.map (scale h)) z + lt (fld (scr L)) [scale h m] (st (fld (scr L)) (l.map (scale h)) z) := fun h z => by
      simp only [lt, st, List.map_append, tot_append]; rfl
    rw [ep]
    simp only [es, el]
    cases m with
    | drift a =>
      have := inv_drift h I (a := a) q2.1 (by rw [(path_sums l).1]; simpa [d, dsum] using hd)
      have eQ : (fun (h : ℝ) (z : Phase E) => (cod E : ℝ) * (lt (fld (scr L)) (l.map (scale h)) z +
          lt (fld (scr L)) [scale h (.drift a)] (st (fld (scr L)) (l.map (scale h)) z))) = fun h z => cod E * lt (fld (scr L)) (l.map (scale h)) z := by
        funext h z; simp [lt, scale, tot, lz]
      rw [eQ]; exact this
    | kick a =>
      have := inv_kick h hD I a
      have eQ : (fun (h : ℝ) (z : Phase E) => (cod E : ℝ) * (lt (fld (scr L)) (l.map (scale h)) z +
          lt (fld (scr L)) [scale h (.kick a)] (st (fld (scr L)) (l.map (scale h)) z))) = fun h z => cod E * lt (fld (scr L)) (l.map (scale h)) z +
            cod E * log (ZK ((h * a) • fld (scr L) (st (fld (scr L)) (l.map (scale h)) z).1) (st (fld (scr L)) (l.map (scale h)) z).2) := by
        funext h z; rw [mul_add]; simp [lt, scale, tot, lz]
      rw [eQ]; exact this

/-- **The one-step bound for every palindromic word** with nonnegative arcs, drift arcs of sum one and kick arcs of sum one. -/
theorem step_word (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {l : List Sub} (hp : Pos l) (hl : l.reverse = l) (hd : dsum l = 1) (hk : ksum l = 1) :
    StepBound L l := by
  have I := inv_word h hD l hp hd.le
  have e1 : (path l).p = 1 := (path_sums l).1.trans hd
  have e2 : (path l).r = 1 := (path_sums l).2.trans hk
  have e3 := half_of_palindrome hl e1 e2
  obtain ⟨A, B, A0, B0, H⟩ := I.w3
  refine ⟨A, B, A0, B0, fun t t0 t1 z => ?_⟩
  have := H t t0 t1 z
  rw [e1, e2, e3, Real.norm_eq_abs] at this
  norm_num at this
  exact this

/-- **Every palindromic splitting with nonnegative arcs is a scheme** of the clean theorems. -/
theorem scheme (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {l : List Sub} (hp : Pos l) (hl : l.reverse = l) (hd : dsum l = 1) (hk : ksum l = 1) :
    Scheme L l := ⟨hp, hl, hd, hk, step_word h hD hp hl hd hk⟩

/-- The five-stage family `D(r) K(1/2) D(1 - 2r) K(1/2) D(r)`. -/
theorem scheme_five (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {r : ℝ} (r0 : 0 ≤ r) (r1 : r ≤ 1 / 2) :
    Scheme L [.drift r, .kick (1 / 2), .drift (1 - 2 * r), .kick (1 / 2), .drift r] := by
  refine scheme h hD ⟨r0, by norm_num, by linarith, by norm_num, r0, trivial⟩ rfl ?_ ?_ <;> simp only [dsum, ksum] <;> ring

end RTS.GapWord
