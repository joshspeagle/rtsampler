import RTS.Bias.AveragedStep.NoisyKickOnDensities
import RTS.Bias.Shadow.RayTracerFlows

/-!
# The law of a step with averaged gradient noise (paper: `eq:onestep-G`, `thm:averaged`, `res:schemes`)

A word is a list of sub-moves `(m, r)`. A kick with entry `(kick a, r)` uses the field
`c (s(x) + σ r ζ)` with its own `ζ ~ N(0, I)`, so `r` is the ratio of the noise arc and the kick arc.

* `trf m ρ`: the density after one sub-move that starts with density `ρ` relative to `dx ⊗ Unif`.
* `dens l ρ`: the density after a word.
* `word_law`: the law of the end point of the word, with the sampler's own `run`, has density `dens l ρ`.
* `dkd_law`: the same for one DKD step with one noise vector.
-/

open Real MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace ENNReal Nat ContDiff

namespace RTS.AvgStep

open Sampler AvgKick AvgTaylor AvgGauss AvgExpand AvgRay AvgMean AvgKickMean AvgNoise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The stochastic field of a kick, `b.1` scales the noise vector `b.2`. -/
noncomputable def nf (c σ : ℝ) (s : E → E) (b : ℝ × E) (x : E) : E := c • (s x + (σ * b.1) • b.2)

/-- The opposite sub-move. -/
def neg : Sub → Sub
  | .drift a => .drift (-a)
  | .kick a => .kick (-a)

variable [FiniteDimensional ℝ E]

local notation "nn" => (cod E : ℝ)

theorem act_neg {B : Type*} (g : B → E → E) (m : Sub) (b : B) (z : Phase E) :
    act g (m, b) (act g (neg m, b) z) = z := by
  cases m with
  | drift a => simp [act, neg]
  | kick a =>
    have := ShadowDensity.KK_neg_cancel (-(a • g b z.1)) z.2
    rw [neg_neg] at this
    simp only [act, neg, neg_smul, this]

variable [MeasurableSpace E] [BorelSpace E]

theorem measurable_nf (c σ : ℝ) {s : E → E} (hs : Measurable s) :
    Measurable fun p : E × (ℝ × E) => nf c σ s p.2 p.1 := by
  unfold nf; fun_prop

/-- Change of variables for one sub-move with a density. -/
theorem lintegral_back {B : Type*} [MeasurableSpace B] {g : B → E → E}
    (hg : Measurable fun p : E × B => g p.2 p.1) (m : Sub) (b : B) {f ρ : Phase E → ℝ≥0∞}
    (hf : Measurable f) (hρ : Measurable ρ) :
    ∫⁻ z, f (act g (m, b) z) * ρ z ∂(volume.prod (unif E)) =
      ∫⁻ z, f z * (ρ (act g (neg m, b) z) * ENNReal.ofReal (exp (-(nn * lz g (neg m, b) z))))
        ∂(volume.prod (unif E)) := by
  have h := lintegral_act hg (neg m, b) (f := fun z => f (act g (m, b) z) * ρ z)
    ((hf.comp (measurable_act' hg (m, b))).mul hρ)
  rw [← h]
  refine lintegral_congr fun z => ?_
  simp only [act_neg, mul_assoc]

/-! ### Densities -/

/-- Densities that are measurable, nonnegative and bounded over bounded sets of positions. -/
structure Good (ρ : Phase E → ℝ) : Prop where
  meas : Measurable ρ
  nonneg : ∀ z, 0 ≤ ρ z
  bdd : ∀ R : ℝ, ∃ B : ℝ, ∀ z : Phase E, ‖z.1‖ ≤ R → ρ z ≤ B

/-- The mean of `f (K^w u) Z_w(u)^{-(D-1)}` over `w = W + t ζ` for a function on the sphere. -/
noncomputable def mkD (t : ℝ) (W : E) (u : Dir E) (f : Dir E → ℝ) : ℝ :=
  ∫ ζ, f (KK (W + t • ζ) u) * jac (W + t • ζ) u ∂stdGaussian E

theorem mk_eq (t : ℝ) (W : E) (u : Dir E) (f : E → ℝ) : mk t W u f = mkD t W u fun U => f U := rfl

/-- The density after one sub-move with averaged noise. -/
noncomputable def trf (c σ : ℝ) (s : E → E) : Sub × ℝ → (Phase E → ℝ) → Phase E → ℝ
  | (.drift a, _), ρ, z => ρ (z.1 - a • (z.2 : E), z.2)
  | (.kick a, r), ρ, z => mkD (a * c * (σ * r)) (-(a * c) • s z.1) z.2 fun U => ρ (z.1, U)

/-- The density after a word. -/
noncomputable def dens (c σ : ℝ) (s : E → E) (l : List (Sub × ℝ)) (ρ : Phase E → ℝ) : Phase E → ℝ :=
  l.foldl (fun ρ m => trf c σ s m ρ) ρ

/-- Measurability of a function of two arguments along measurable maps. -/
theorem meas2 {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    {F : B → C → D} {f : A → B} {g : A → C} (hF : Measurable fun p : B × C => F p.1 p.2) (hf : Measurable f)
    (hg : Measurable g) : Measurable fun a => F (f a) (g a) := hF.comp (hf.prodMk hg)

theorem measurable_jac2 : Measurable fun p : E × Dir E => jac p.1 p.2 :=
  (((measurable_ZK (E := E)).log.const_mul nn).neg).exp

theorem measurable_integrand {A : Type*} [MeasurableSpace A] {F : A → Dir E → ℝ}
    (hF : Measurable fun p : A × Dir E => F p.1 p.2) {w : A → E} (hw : Measurable w) {u : A → Dir E}
    (hu : Measurable u) : Measurable fun a => F a (KK (w a) (u a)) * jac (w a) (u a) :=
  (meas2 hF measurable_id (meas2 (F := KK) measurable_KK hw hu)).mul (meas2 (F := jac) measurable_jac2 hw hu)

theorem measurable_section (t : ℝ) (W : E) (u : Dir E) {f : Dir E → ℝ} (hf : Measurable f) :
    Measurable fun ζ : E => f (KK (W + t • ζ) u) * jac (W + t • ζ) u :=
  measurable_integrand (F := fun _ : E => f) (hf.comp measurable_snd) (by fun_prop) measurable_const

theorem measurable_mkD {A : Type*} [MeasurableSpace A] {F : A → Dir E → ℝ}
    (hF : Measurable fun p : A × Dir E => F p.1 p.2) (t : ℝ) {W : A → E} (hW : Measurable W) {u : A → Dir E}
    (hu : Measurable u) : Measurable fun a => mkD t (W a) (u a) (F a) := by
  have h1 : Measurable fun p : (A × E) × Dir E => F p.1.1 p.2 :=
    meas2 (F := F) hF (measurable_fst.comp measurable_fst) measurable_snd
  have h2 : Measurable fun p : A × E => W p.1 + t • p.2 := by fun_prop
  have h3 := measurable_integrand (F := fun p : A × E => F p.1) h1 h2 (hu.comp measurable_fst)
  exact h3.stronglyMeasurable.integral_prod_right'.measurable

theorem bound_mkD (t : ℝ) (W : E) (u : Dir E) {f : Dir E → ℝ} {B : ℝ} (hB : ∀ v, |f v| ≤ B) (ζ : E) :
    ‖f (KK (W + t • ζ) u) * jac (W + t • ζ) u‖ ≤ B * exp (nn * ‖W‖) * exp (nn * |t| * ‖ζ‖) := by
  have B0 : 0 ≤ B := (abs_nonneg _).trans (hB u)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (jac_pos _ _), mul_assoc]
  exact mul_le_mul (hB _) (jac_noise_le t W u ζ) (jac_pos _ _).le B0

theorem integrable_mkD (t : ℝ) (W : E) (u : Dir E) {f : Dir E → ℝ} (hf : Measurable f) {B : ℝ}
    (hB : ∀ v, |f v| ≤ B) :
    Integrable (fun ζ : E => f (KK (W + t • ζ) u) * jac (W + t • ζ) u) (stdGaussian E) :=
  ((integrable_exp_norm (E := E) (nn * |t|)).const_mul (B * exp (nn * ‖W‖))).mono'
    (measurable_section t W u hf).aestronglyMeasurable (.of_forall (bound_mkD t W u hB))

variable (E) in
/-- The exponential moment that bounds the mean. -/
noncomputable def em (T : ℝ) : ℝ := ∫ ζ : E, exp (nn * T * ‖ζ‖) ∂stdGaussian E

theorem em_nonneg (T : ℝ) : 0 ≤ em E T := integral_nonneg fun ζ => (exp_pos _).le

theorem mkD_le {t T : ℝ} (ht : |t| ≤ T) {W : E} {R : ℝ} (hW : ‖W‖ ≤ R) (u : Dir E) {f : Dir E → ℝ} {B : ℝ}
    (hB : ∀ v, |f v| ≤ B) : |mkD t W u f| ≤ B * exp (nn * R) * em E T := by
  have B0 : 0 ≤ B := (abs_nonneg _).trans (hB u)
  have h := norm_integral_le_of_norm_le (f := fun ζ : E => f (KK (W + t • ζ) u) * jac (W + t • ζ) u)
    ((integrable_exp_norm (E := E) (nn * T)).const_mul (B * exp (nn * R))) (.of_forall fun ζ => by
      refine (bound_mkD t W u hB ζ).trans ?_
      gcongr)
  rwa [integral_const_mul] at h

theorem mkD_neg (t : ℝ) (W : E) (u : Dir E) (f : Dir E → ℝ) : mkD (-t) W u f = mkD t W u f := by
  rw [mkD, mkD, ← AvgGauss.integral_neg fun ζ : E => f (KK (W + t • ζ) u) * jac (W + t • ζ) u]
  simp only [smul_neg, neg_smul]

theorem bdd_field {s : E → E} (hs : Continuous s) (R : ℝ) : ∃ B, 0 ≤ B ∧ ∀ x, ‖x‖ ≤ R → ‖s x‖ ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn hs.continuousOn
  exact ⟨|B|, abs_nonneg _, fun x hx => (hB x (by simpa using hx)).trans (le_abs_self B)⟩

theorem trf_drift (c σ : ℝ) (s : E → E) (a r : ℝ) (ρ : Phase E → ℝ) (z : Phase E) :
    trf c σ s (.drift a, r) ρ z = ρ (z.1 - a • (z.2 : E), z.2) := rfl

theorem trf_kick (c σ : ℝ) (s : E → E) (a r : ℝ) (ρ : Phase E → ℝ) (z : Phase E) :
    trf c σ s (.kick a, r) ρ z = mkD (a * c * (σ * r)) (-(a * c) • s z.1) z.2 fun U => ρ (z.1, U) := rfl

theorem mkD_nonneg (t : ℝ) (W : E) (u : Dir E) {f : Dir E → ℝ} (hf : ∀ v, 0 ≤ f v) : 0 ≤ mkD t W u f :=
  integral_nonneg fun ζ => mul_nonneg (hf _) (jac_pos _ _).le

theorem measurable_trf (c σ : ℝ) {s : E → E} (hs : Measurable s) (m : Sub × ℝ) {ρ : Phase E → ℝ}
    (h : Measurable ρ) : Measurable (trf c σ s m ρ) := by
  have h0 : Measurable fun p : E × Dir E => ρ (p.1, p.2) := h
  obtain ⟨⟨a⟩ | ⟨a⟩, r⟩ := m
  · have h1 : Measurable fun z : Phase E => z.1 - a • (z.2 : E) :=
      measurable_fst.sub ((measurable_subtype_coe.comp measurable_snd).const_smul a)
    have h2 := meas2 (F := fun (x : E) (u : Dir E) => ρ (x, u)) h0 h1 measurable_snd
    exact h2
  · have h1 : Measurable fun p : Phase E × Dir E => ρ (p.1.1, p.2) :=
      meas2 (F := fun (x : E) (u : Dir E) => ρ (x, u)) h0 (measurable_fst.comp measurable_fst) measurable_snd
    have h2 : Measurable fun z : Phase E => -(a * c) • s z.1 := (hs.comp measurable_fst).const_smul _
    have h3 := measurable_mkD (F := fun (z : Phase E) U => ρ (z.1, U)) h1 (a * c * (σ * r)) h2 measurable_snd
    exact h3

theorem good_trf (c σ : ℝ) {s : E → E} (hs : Continuous s) (m : Sub × ℝ) {ρ : Phase E → ℝ} (h : Good ρ) :
    Good (trf c σ s m ρ) := by
  refine ⟨measurable_trf c σ hs.measurable m h.meas, ?_, ?_⟩
  · obtain ⟨⟨a⟩ | ⟨a⟩, r⟩ := m
    · intro z; rw [trf_drift]; exact h.nonneg _
    · intro z; rw [trf_kick]; exact mkD_nonneg _ _ _ fun v => h.nonneg _
  · obtain ⟨⟨a⟩ | ⟨a⟩, r⟩ := m
    · intro R
      obtain ⟨B, hB⟩ := h.bdd (R + |a|)
      refine ⟨B, fun z hz => ?_⟩
      rw [trf_drift]
      refine hB _ ((norm_sub_le _ _).trans ?_)
      rw [norm_smul, norm_dir, mul_one, Real.norm_eq_abs]
      linarith
    · intro R
      obtain ⟨B, hB⟩ := h.bdd R
      obtain ⟨S, S0, hS⟩ := bdd_field hs R
      refine ⟨B * exp (nn * (|a * c| * S)) * em E |a * c * (σ * r)|, fun z hz => ?_⟩
      rw [trf_kick]
      refine (le_abs_self _).trans (mkD_le le_rfl ?_ z.2 fun v => ?_)
      · rw [norm_smul, norm_neg, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hS _ hz) (abs_nonneg _)
      · rw [abs_of_nonneg (h.nonneg _)]
        exact hB _ hz

theorem good_dens (c σ : ℝ) {s : E → E} (hs : Continuous s) : ∀ (l : List (Sub × ℝ)) {ρ : Phase E → ℝ},
    Good ρ → Good (dens c σ s l ρ)
  | [], _, h => h
  | m :: l, _, h => good_dens c σ hs l (good_trf c σ hs m h)

/-! ### The law after one sub-move -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem field_eq (a c σ r : ℝ) (s : E → E) (ζ x : E) :
    -a • nf c σ s (r, ζ) x = -(a * c) • s x + (-(a * c * (σ * r))) • ζ := by
  simp only [nf]; module

theorem mean_back (c σ : ℝ) (s : E → E) (m : Sub × ℝ) {ρ : Phase E → ℝ} (h : Good ρ) (z : Phase E) :
    ∫⁻ ζ, ENNReal.ofReal (ρ (act (nf c σ s) (neg m.1, (m.2, ζ)) z)) *
      ENNReal.ofReal (exp (-(nn * lz (nf c σ s) (neg m.1, (m.2, ζ)) z))) ∂stdGaussian E =
      ENNReal.ofReal (trf c σ s m ρ z) := by
  obtain ⟨⟨a⟩ | ⟨a⟩, r⟩ := m
  · simp [neg, act, lz, trf, sub_eq_add_neg]
  · have h0 : Measurable fun U : Dir E => ρ (z.1, U) := h.meas.comp measurable_prodMk_left
    obtain ⟨B, hB⟩ := h.bdd ‖z.1‖
    have hi := integrable_mkD (-(a * c * (σ * r))) (-(a * c) • s z.1) z.2 h0 (B := B) fun v => by
      rw [abs_of_nonneg (h.nonneg _)]; exact hB (z.1, v) le_rfl
    have e : trf c σ s (.kick a, r) ρ z = mkD (-(a * c * (σ * r))) (-(a * c) • s z.1) z.2 fun U => ρ (z.1, U) := by
      rw [mkD_neg]; rfl
    rw [e, mkD, ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun ζ =>
      mul_nonneg (h.nonneg _) (jac_pos _ _).le)]
    refine lintegral_congr fun ζ => ?_
    simp only [neg, act, lz, field_eq]
    rw [ENNReal.ofReal_mul (h.nonneg _)]
    rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- Exchange of the order of integration on both sides of an identity. -/
theorem swap2 {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] {μ : Measure A} {ν : Measure B} [SFinite μ]
    [SFinite ν] {F G : A → B → ℝ≥0∞} (hF : Measurable fun p : A × B => F p.1 p.2)
    (hG : Measurable fun p : A × B => G p.1 p.2) (h : ∀ b, ∫⁻ a, F a b ∂μ = ∫⁻ a, G a b ∂μ) :
    ∫⁻ a, ∫⁻ b, F a b ∂ν ∂μ = ∫⁻ a, ∫⁻ b, G a b ∂ν ∂μ := by
  rw [lintegral_lintegral_swap hF.aemeasurable, lintegral_lintegral_swap hG.aemeasurable]
  exact lintegral_congr h

theorem measurable_actz {g : ℝ × E → E → E} (hg : Measurable fun p : E × (ℝ × E) => g p.2 p.1) (m : Sub) (r : ℝ) :
    Measurable fun p : Phase E × E => act g (m, (r, p.2)) p.1 :=
  (measurable_act hg m).comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))

theorem measurable_lzz {g : ℝ × E → E → E} (hg : Measurable fun p : E × (ℝ × E) => g p.2 p.1) (m : Sub) (r : ℝ) :
    Measurable fun p : Phase E × E => lz g (m, (r, p.2)) p.1 :=
  (measurable_lz hg m).comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))

theorem measurable_wz {g : ℝ × E → E → E} (hg : Measurable fun p : E × (ℝ × E) => g p.2 p.1) (m : Sub) (r : ℝ)
    {ρ : Phase E → ℝ≥0∞} (hρ : Measurable ρ) : Measurable fun p : Phase E × E =>
      ρ (act g (m, (r, p.2)) p.1) * ENNReal.ofReal (exp (-(nn * lz g (m, (r, p.2)) p.1))) :=
  (hρ.comp (measurable_actz hg m r)).mul ((measurable_lzz hg m r).const_mul nn).neg.exp.ennreal_ofReal

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem meas_sec {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] {F : A → B → C}
    (hF : Measurable fun p : A × B => F p.1 p.2) (a : A) : Measurable (F a) := hF.comp measurable_prodMk_left

theorem lintegral_trf (c σ : ℝ) {s : E → E} (hs : Continuous s) (m : Sub × ℝ) {ρ : Phase E → ℝ} (h : Good ρ)
    {f : Phase E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, (∫⁻ ζ, f (act (nf c σ s) (m.1, (m.2, ζ)) z) ∂stdGaussian E) * ENNReal.ofReal (ρ z)
        ∂(volume.prod (unif E)) =
      ∫⁻ z, f z * ENNReal.ofReal (trf c σ s m ρ z) ∂(volume.prod (unif E)) := by
  have hg := measurable_nf c σ hs.measurable
  have mρ : Measurable fun z => ENNReal.ofReal (ρ z) := h.meas.ennreal_ofReal
  have F1 : Measurable fun p : Phase E × E => f (act (nf c σ s) (m.1, (m.2, p.2)) p.1) :=
    hf.comp (measurable_actz hg m.1 m.2)
  have G1 := measurable_wz hg (neg m.1) m.2 mρ
  have key := swap2 (μ := volume.prod (unif E)) (ν := stdGaussian E)
    (F := fun z ζ => f (act (nf c σ s) (m.1, (m.2, ζ)) z) * ENNReal.ofReal (ρ z))
    (G := fun z ζ => f z * (ENNReal.ofReal (ρ (act (nf c σ s) (neg m.1, (m.2, ζ)) z)) *
          ENNReal.ofReal (exp (-(nn * lz (nf c σ s) (neg m.1, (m.2, ζ)) z)))))
    (F1.mul (mρ.comp measurable_fst)) ((hf.comp measurable_fst).mul G1)
    fun ζ => lintegral_back hg m.1 (m.2, ζ) hf mρ
  refine Eq.trans ?_ (key.trans ?_)
  · refine lintegral_congr fun z => (lintegral_mul_const _ ?_).symm
    exact meas_sec (F := fun z ζ => f (act (nf c σ s) (m.1, (m.2, ζ)) z)) F1 z
  · refine lintegral_congr fun z => ?_
    have m1 := meas_sec (F := fun z ζ => ENNReal.ofReal (ρ (act (nf c σ s) (neg m.1, (m.2, ζ)) z)) *
      ENNReal.ofReal (exp (-(nn * lz (nf c σ s) (neg m.1, (m.2, ζ)) z)))) G1 z
    refine (lintegral_const_mul _ m1).trans ?_
    rw [mean_back c σ s m h z]

/-! ### Words -/

/-- The mean of `f` at the end of a word, with a new noise vector in every sub-move. -/
noncomputable def avg (g : ℝ × E → E → E) : List (Sub × ℝ) → (Phase E → ℝ≥0∞) → Phase E → ℝ≥0∞
  | [], f, z => f z
  | m :: l, f, z => ∫⁻ ζ, avg g l f (act g (m.1, (m.2, ζ)) z) ∂stdGaussian E

theorem measurable_avg {g : ℝ × E → E → E} (hg : Measurable fun p : E × (ℝ × E) => g p.2 p.1) :
    ∀ (l : List (Sub × ℝ)) {f : Phase E → ℝ≥0∞}, Measurable f → Measurable (avg g l f)
  | [], _, h => h
  | m :: l, _, h => by
    have h1 : Measurable fun p : Phase E × E => act g (m.1, (m.2, p.2)) p.1 :=
      (measurable_act hg m.1).comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
    exact ((measurable_avg hg l h).comp h1).lintegral_prod_right'

/-- The density of the word is `dens l ρ`. -/
theorem lintegral_dens (c σ : ℝ) {s : E → E} (hs : Continuous s) : ∀ (l : List (Sub × ℝ)) {ρ : Phase E → ℝ},
    Good ρ → ∀ {f : Phase E → ℝ≥0∞}, Measurable f →
    ∫⁻ z, avg (nf c σ s) l f z * ENNReal.ofReal (ρ z) ∂(volume.prod (unif E)) =
      ∫⁻ z, f z * ENNReal.ofReal (dens c σ s l ρ z) ∂(volume.prod (unif E))
  | [], _, _, _, _ => rfl
  | m :: l, ρ, h, f, hf => by
    have h1 := lintegral_trf c σ hs m h (measurable_avg (measurable_nf c σ hs.measurable) l hf)
    have h2 := lintegral_dens c σ hs l (good_trf c σ hs m h) hf
    exact h1.trans h2

/-- The sub-moves of the word with noise vectors `o`. -/
def wrd (l : List (Sub × ℝ)) (o : Fin l.length → E) : List (Sub × (ℝ × E)) :=
  List.ofFn fun i => ((l.get i).1, ((l.get i).2, o i))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem wrd_cons (m : Sub × ℝ) (l : List (Sub × ℝ)) (o : Fin (m :: l).length → E) :
    wrd (m :: l) o = (m.1, (m.2, o 0)) :: wrd l fun i => o i.succ := by
  simp [wrd, List.ofFn_succ]

theorem measurable_wrd {g : ℝ × E → E → E} (hg : Measurable fun p : E × (ℝ × E) => g p.2 p.1) :
    ∀ l : List (Sub × ℝ), Measurable fun p : Phase E × (Fin l.length → E) => run g (wrd l p.2) p.1
  | [] => by simpa [wrd, run] using measurable_fst
  | m :: l => by
    have h1 : Measurable fun p : Phase E × (Fin (m :: l).length → E) => act g (m.1, (m.2, p.2 0)) p.1 :=
      (measurable_act hg m.1).comp (measurable_fst.prodMk (measurable_const.prodMk
        ((measurable_pi_apply 0).comp measurable_snd)))
    have h2 : Measurable fun p : Phase E × (Fin (m :: l).length → E) => fun i : Fin l.length => p.2 i.succ := by
      refine measurable_pi_iff.mpr fun i => ?_
      exact (measurable_pi_apply (Fin.succ i)).comp measurable_snd
    have h3 := (measurable_wrd hg l).comp (h1.prodMk h2)
    simpa only [wrd_cons, run, Function.comp_def] using h3

/-- `avg` is the mean over independent standard Gaussian noise vectors. -/
theorem avg_eq {g : ℝ × E → E → E} (hg : Measurable fun p : E × (ℝ × E) => g p.2 p.1) :
    ∀ (l : List (Sub × ℝ)) {f : Phase E → ℝ≥0∞}, Measurable f → ∀ z,
    avg g l f z = ∫⁻ o, f (run g (wrd l o) z) ∂(Measure.pi fun _ : Fin l.length => stdGaussian E)
  | [], f, _, z => by simp [avg, wrd, run]
  | m :: l, f, hf, z => by
    have mp := measurePreserving_piFinSuccAbove (fun _ : Fin (l.length + 1) => stdGaussian E) 0
    have h1 : Measurable fun q : E × (Fin l.length → E) =>
        f (run g (wrd l q.2) (act g (m.1, (m.2, q.1)) z)) := by
      have a : Measurable fun q : E × (Fin l.length → E) => act g (m.1, (m.2, q.1)) z :=
        (measurable_act hg m.1).comp (measurable_const.prodMk (measurable_const.prodMk measurable_fst))
      exact hf.comp ((measurable_wrd hg l).comp (a.prodMk measurable_snd))
    have h2 := mp.lintegral_comp h1
    rw [lintegral_prod _ h1.aemeasurable] at h2
    rw [avg]
    refine (lintegral_congr fun ζ => avg_eq hg l hf _).trans (h2.symm.trans (lintegral_congr fun o => ?_))
    rw [wrd_cons, run]
    rfl

/-- **The law of a word with independent noise vectors.** If the start has density `ρ` with respect to
`dx ⊗ Unif(S)`, the end point of the sampler's own moves has density `dens l ρ`. -/
theorem word_law (c σ : ℝ) {s : E → E} (hs : Continuous s) (l : List (Sub × ℝ)) {ρ : Phase E → ℝ} (h : Good ρ) :
    ((((volume : Measure E).prod (unif E)).withDensity fun z => ENNReal.ofReal (ρ z)).prod
      (Measure.pi fun _ : Fin l.length => stdGaussian E)).map
        (fun p => run (nf c σ s) (wrd l p.2) p.1) =
      ((volume : Measure E).prod (unif E)).withDensity fun z => ENNReal.ofReal (dens c σ s l ρ z) := by
  have hg := measurable_nf c σ hs.measurable
  have mr := measurable_wrd hg l
  have hh := hs.measurable
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have mF : Measurable fun p : Phase E × (Fin l.length → E) => f (run (nf c σ s) (wrd l p.2) p.1) := hf.comp mr
  rw [lintegral_map hf mr, lintegral_prod _ mF.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ (good_dens c σ hs l h).meas.ennreal_ofReal hf,
    lintegral_withDensity_eq_lintegral_mul _ h.meas.ennreal_ofReal mF.lintegral_prod_right']
  refine Eq.trans ?_ ((lintegral_dens c σ hs l h hf).trans ?_)
  · refine lintegral_congr fun z => ?_
    rw [avg_eq hg l hf z, mul_comm]
    rfl
  · exact lintegral_congr fun z => mul_comm _ _

/-! ### One DKD step with one noise vector -/

/-- The word of one DKD step. -/
noncomputable def dkd (h : ℝ) : List (Sub × ℝ) := (DKD h).map fun m => (m, 1)

omit [MeasurableSpace E] [BorelSpace E] in
theorem run_dkd (c σ h : ℝ) (s : E → E) (ζ : E) (z : Phase E) :
    run (nf c σ s) ((DKD h).map fun m => (m, ((1 : ℝ), ζ))) z =
      run (fun (ζ : E) x => c • (s x + σ • ζ)) ((DKD h).map fun m => (m, ζ)) z := by
  simp [DKD, run, act, nf]

theorem avg_dkd (g : ℝ × E → E → E) (h : ℝ) (f : Phase E → ℝ≥0∞) (z : Phase E) :
    avg g (dkd h) f z = ∫⁻ ζ, f (run g ((DKD h).map fun m => (m, ((1 : ℝ), ζ))) z) ∂stdGaussian E := by
  simp [DKD, dkd, avg, run, act]

/-- **The law of one averaged DKD step.** The sampler's own step with the field `c (s + σ ζ)` at the midpoint,
started from the density `ρ`, has the density `dens (dkd h) ρ`. -/
theorem dkd_law (c σ h : ℝ) {s : E → E} (hs : Continuous s) {ρ : Phase E → ℝ} (hr : Good ρ) :
    ((((volume : Measure E).prod (unif E)).withDensity fun z => ENNReal.ofReal (ρ z)).prod (stdGaussian E)).map
        (fun p => run (fun (ζ : E) x => c • (s x + σ • ζ)) ((DKD h).map fun m => (m, p.2)) p.1) =
      ((volume : Measure E).prod (unif E)).withDensity fun z => ENNReal.ofReal (dens c σ s (dkd h) ρ z) := by
  have hg := measurable_nf c σ hs.measurable
  have a1 : Measurable fun p : Phase E × E => (p.1.1 + (h / 2) • (p.1.2 : E), p.1.2) := by
    have h1 : Measurable fun p : Phase E × E => p.1.1 + (h / 2) • (p.1.2 : E) :=
      (measurable_fst.comp measurable_fst).add
        ((measurable_subtype_coe.comp (measurable_snd.comp measurable_fst)).const_smul _)
    exact h1.prodMk (measurable_snd.comp measurable_fst)
  have mr : Measurable fun p : Phase E × E =>
      run (fun (ζ : E) x => c • (s x + σ • ζ)) ((DKD h).map fun m => (m, p.2)) p.1 := by
    have b1 := (measurable_actz hg (.kick h) 1).comp (a1.prodMk measurable_snd)
    have b2 := (measurable_actz hg (.drift (h / 2)) 1).comp (b1.prodMk measurable_snd)
    convert b2 using 1
    funext p
    simp [DKD, run, act, nf]
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have mF : Measurable fun p : Phase E × E =>
      f (run (fun (ζ : E) x => c • (s x + σ • ζ)) ((DKD h).map fun m => (m, p.2)) p.1) := hf.comp mr
  rw [lintegral_map hf mr, lintegral_prod _ mF.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ (good_dens c σ hs (dkd h) hr).meas.ennreal_ofReal hf,
    lintegral_withDensity_eq_lintegral_mul _ hr.meas.ennreal_ofReal mF.lintegral_prod_right']
  refine Eq.trans ?_ ((lintegral_dens c σ hs (dkd h) hr hf).trans ?_)
  · refine lintegral_congr fun z => ?_
    rw [avg_dkd, mul_comm]
    simp only [run_dkd]
    rfl
  · exact lintegral_congr fun z => mul_comm _ _

end RTS.AvgStep
