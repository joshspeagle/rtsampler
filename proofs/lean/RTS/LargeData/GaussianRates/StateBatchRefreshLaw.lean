import RTS.LargeData.GaussianRates.EnergyLikeForm
import RTS.LargeData.GaussianRates.GaussianCoupling
import RTS.Accuracy.Contraction.ChainAsRandomMap

/-!
# The law of a state, a batch and a refresh vector (paper: `prop:near-gauss`)

`PP μ ν` is the joint law of the state (with a stationary law `μ`), the batch and the refresh vector. The state before the step and the state after the step
have the same law (`mp_fst`, `mp`). Integrals over the refresh vector are taken first (`linA`, `sqB`). The second part collects what follows for the
stationary law of the algorithm: the mean velocity is zero (`mean_v`) and the second moments of the velocity before the refresh are bounded by those after it.
-/

open Finset Real MeasureTheory Measure ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.GsrStat

open RatePair RateEnergy RateKernel ChainStep RandomStep NoiseLimit DampCov DampLimit RateEss

section general

variable {Z : Type*} [MeasurableSpace Z] {a : Measure Z} [IsProbabilityMeasure a]

omit [IsProbabilityMeasure a] in
theorem mulI {X Y : Z → ℝ} (hX : MemLp X 2 a) (hY : MemLp Y 2 a) : Integrable (fun z => X z * Y z) a := hX.integrable_mul hY

/-- The Cauchy-Schwarz inequality with bounds of the two factors. -/
theorem csb {X Y : Z → ℝ} (hX : MemLp X 2 a) (hY : MemLp Y 2 a) {x y : ℝ} (x0 : 0 ≤ x) (y0 : 0 ≤ y) (h1 : ∫ z, X z ^ 2 ∂a ≤ x ^ 2)
    (h2 : ∫ z, Y z ^ 2 ∂a ≤ y ^ 2) : |∫ z, X z * Y z ∂a| ≤ x * y := by
  refine abs_le_of_sq_le_sq ((cs2 hX hY).trans ?_) (by positivity)
  rw [mul_pow]
  exact mul_le_mul h1 h2 (integral_nonneg fun z => sq_nonneg _) (sq_nonneg _)

omit [IsProbabilityMeasure a] in
/-- A function that is dominated by a square integrable one. -/
theorem dom {X Y : Z → ℝ} (mX : Measurable X) (hY : MemLp Y 2 a) {C : ℝ} (hd : ∀ z, |X z| ≤ C * Y z) :
    MemLp X 2 a ∧ ∀ y, ∫ z, Y z ^ 2 ∂a ≤ y ^ 2 → ∫ z, X z ^ 2 ∂a ≤ (C * y) ^ 2 := by
  have hX : MemLp X 2 a := (hY.const_mul C).mono' mX.aestronglyMeasurable (.of_forall fun z => by rw [norm_eq_abs]; exact hd z)
  refine ⟨hX, fun y hy => ?_⟩
  calc ∫ z, X z ^ 2 ∂a ≤ ∫ z, C ^ 2 * Y z ^ 2 ∂a := integral_mono hX.integrable_sq (hY.integrable_sq.const_mul _) fun z => by
        have := pow_le_pow_left₀ (abs_nonneg _) (hd z) 2
        rw [sq_abs, mul_pow] at this; exact this
    _ = C ^ 2 * ∫ z, Y z ^ 2 ∂a := integral_const_mul _ _
    _ ≤ C ^ 2 * y ^ 2 := by gcongr
    _ = _ := by ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The norm of a random vector is square integrable if its coordinates are. -/
theorem nrm {X : Z → E} (mX : Measurable X) (h : ∀ u : E, MemLp (fun z => ⟪u, X z⟫) 2 a) :
    MemLp (fun z => ‖X z‖) 2 a ∧ ∫ z, ‖X z‖ ^ 2 ∂a = ∑ i, ∫ z, ⟪stdOrthonormalBasis ℝ E i, X z⟫ ^ 2 ∂a := by
  have e : ∀ z, ‖X z‖ ^ 2 = ∑ i, ⟪stdOrthonormalBasis ℝ E i, X z⟫ ^ 2 := fun z => ((stdOrthonormalBasis ℝ E).sum_sq_inner_right (X z)).symm
  have i1 : ∀ i, Integrable (fun z => ⟪stdOrthonormalBasis ℝ E i, X z⟫ ^ 2) a := fun i => (h _).integrable_sq
  constructor
  · rw [memLp_two_iff_integrable_sq mX.norm.aestronglyMeasurable]
    simp only [e]; exact integrable_finsetSum _ fun i _ => i1 i
  · simp only [e]; exact integral_finsetSum _ fun i _ => i1 i

end general

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {B : Type*} [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
variable {ν : Measure B} [IsProbabilityMeasure ν] {μ : Measure (E × E)} [IsProbabilityMeasure μ] {p : B → ℝ}

/-- The joint law of the state, the batch and the refresh vector. -/
noncomputable abbrev PP (μ : Measure (E × E)) (ν : Measure B) : Measure ((E × E) × (B × E)) := μ.prod (ν.prod (stdGaussian E))

theorem fub (hν : ∀ b, ν.real {b} = p b) {f : (E × E) × (B × E) → ℝ} (hf : Integrable f (PP μ ν)) :
    ∫ o, f o ∂PP μ ν = ∫ z, ∑ b, p b * ∫ ζ, f (z, (b, ζ)) ∂stdGaussian E ∂μ := by
  rw [integral_prod f hf]
  refine integral_congr_ae ?_
  filter_upwards [hf.prod_right_ae] with z hz
  rw [integral_prod _ hz, integral_fintype Integrable.of_finite]
  exact sum_congr rfl fun b _ => by rw [hν, smul_eq_mul]

/-- The refresh vector has mean zero. -/
theorem linA (hν : ∀ b, ν.real {b} = p b) {G : E × E → B → ℝ} {a : E × E → B → E}
    (hf : Integrable (fun o : (E × E) × (B × E) => G o.1 o.2.1 + ⟪a o.1 o.2.1, o.2.2⟫) (PP μ ν)) :
    ∫ o, (G o.1 o.2.1 + ⟪a o.1 o.2.1, o.2.2⟫) ∂PP μ ν = ∫ z, ∑ b, p b * G z b ∂μ := by
  rw [fub hν hf]
  refine integral_congr_ae (.of_forall fun z => sum_congr rfl fun b _ => ?_)
  obtain ⟨g1, g2, -⟩ := gm (a z b)
  have : ∫ ζ, (G z b + ⟪a z b, ζ⟫) ∂stdGaussian E = G z b := by
    rw [integral_add (integrable_const _) (g1.integrable one_le_two), g2]; simp
  exact congrArg (p b * ·) this

/-- The second moments after the refresh. -/
theorem sqB (hν : ∀ b, ν.real {b} = p b) {G : E × E → B → ℝ} {a : E × E → B → E}
    (hf : MemLp (fun o : (E × E) × (B × E) => G o.1 o.2.1 + ⟪a o.1 o.2.1, o.2.2⟫) 2 (PP μ ν)) :
    ∫ o, (G o.1 o.2.1 + ⟪a o.1 o.2.1, o.2.2⟫) ^ 2 ∂PP μ ν = ∫ z, ∑ b, p b * (G z b ^ 2 + ‖a z b‖ ^ 2) ∂μ := by
  rw [fub hν hf.integrable_sq]
  refine integral_congr_ae (.of_forall fun z => sum_congr rfl fun b _ => ?_)
  obtain ⟨g1, g2, g3⟩ := gm (a z b)
  have : ∫ ζ, (G z b + ⟪a z b, ζ⟫) ^ 2 ∂stdGaussian E = G z b ^ 2 + ‖a z b‖ ^ 2 := by
    have e : ∀ ζ, (G z b + ⟪a z b, ζ⟫) ^ 2 = G z b ^ 2 + 2 * G z b * ⟪a z b, ζ⟫ + ⟪a z b, ζ⟫ ^ 2 := fun ζ => by ring
    simp only [e]
    rw [int3 (integrable_const _) ((g1.integrable one_le_two).const_mul _) g1.integrable_sq, integral_const_mul, g2, g3]; simp
  exact congrArg (p b * ·) this

/-- Functions of the state and the batch. -/
theorem bat (hν : ∀ b, ν.real {b} = p b) {G : E × E → B → ℝ} (hf : Integrable (fun o : (E × E) × (B × E) => G o.1 o.2.1) (PP μ ν)) :
    ∫ o, G o.1 o.2.1 ∂PP μ ν = ∫ z, ∑ b, p b * G z b ∂μ := by
  have := linA hν (G := G) (a := fun _ _ => 0) (by simpa using hf)
  simpa using this

/-- The refresh with a fixed coefficient adds to the second moment. -/
theorem sqC (hν : ∀ b, ν.real {b} = p b) (p1 : ∑ b, p b = 1) {G : E × E → B → ℝ}
    (hG : MemLp (fun o : (E × E) × (B × E) => G o.1 o.2.1) 2 (PP μ ν)) (a : E) :
    ∫ o, (G o.1 o.2.1 + ⟪a, o.2.2⟫) ^ 2 ∂PP μ ν = ∫ o, G o.1 o.2.1 ^ 2 ∂PP μ ν + ‖a‖ ^ 2 := by
  have la : MemLp (fun o : (E × E) × (B × E) => ⟪a, o.2.2⟫) 2 (PP μ ν) :=
    (gm a).1.comp_measurePreserving ((measurePreserving_snd (μ := ν) (ν := stdGaussian E)).comp (measurePreserving_snd (μ := μ) (ν := ν.prod (stdGaussian E))))
  have e : ∀ o : (E × E) × (B × E), (G o.1 o.2.1 + ⟪a, o.2.2⟫) ^ 2 = G o.1 o.2.1 ^ 2 + 2 * (G o.1 o.2.1 * ⟪a, o.2.2⟫) + ⟪a, o.2.2⟫ ^ 2 := fun o => by ring
  have c0 : ∫ o : (E × E) × (B × E), G o.1 o.2.1 * ⟪a, o.2.2⟫ ∂PP μ ν = 0 := by
    have i : Integrable (fun o : (E × E) × (B × E) => (0 : ℝ) + ⟪G o.1 o.2.1 • a, o.2.2⟫) (PP μ ν) := by
      simp only [zero_add, real_inner_smul_left]; exact mulI hG la
    have := linA hν (G := fun _ _ => 0) (a := fun z b => G z b • a) i
    simpa only [zero_add, real_inner_smul_left, mul_zero, sum_const_zero, integral_zero] using this
  have c1 : ∫ o : (E × E) × (B × E), ⟪a, o.2.2⟫ ^ 2 ∂PP μ ν = ‖a‖ ^ 2 := by
    have := sqB (μ := μ) hν (G := fun _ _ => 0) (a := fun _ _ => a) (by simpa only [zero_add] using la)
    simp only [zero_add] at this
    rw [this]
    simp [← sum_mul, p1]
  simp only [e]
  rw [int3 hG.integrable_sq ((mulI hG la).const_mul _) la.integrable_sq, integral_const_mul, c0, c1]; ring

theorem mp_fst : MeasurePreserving (Prod.fst : (E × E) × (B × E) → E × E) (PP μ ν) μ := measurePreserving_fst

/-- A step preserves a stationary law. -/
theorem mp {F : (E × E) × (B × E) → E × E} (mF : Measurable F) (inv : rk (ν.prod (stdGaussian E)) F ∘ₘ μ = μ) :
    MeasurePreserving F (PP μ ν) μ := by
  refine ⟨mF, Measure.ext_of_lintegral _ fun f mf => ?_⟩
  have := rk_markov (ν := ν.prod (stdGaussian E)) mF
  have e : ∫⁻ z, f z ∂μ = ∫⁻ z, ∫⁻ y, f y ∂rk (ν.prod (stdGaussian E)) F z ∂μ := by
    conv_lhs => rw [← inv]
    exact Measure.lintegral_bind (Kernel.aemeasurable _) mf.aemeasurable
  rw [lintegral_map mf mF, PP, lintegral_prod (fun o => f (F o)) (mf.comp mF).aemeasurable, e]
  exact lintegral_congr fun z => (lint_rk mF mf z).symm

theorem ch {F : (E × E) × (B × E) → E × E} (hF : MeasurePreserving F (PP μ ν) μ) {g : E × E → ℝ} (mg : Measurable g) :
    ∫ o, g (F o) ∂PP μ ν = ∫ z, g z ∂μ := by
  have := integral_map (μ := PP μ ν) hF.measurable.aemeasurable (mg.aestronglyMeasurable (μ := (PP μ ν).map F))
  rw [hF.map_eq] at this
  exact this.symm

section chain

variable {s : E → E} {n : B → E → E} {K : B → E → E →L[ℝ] E} {m : E} {h c σ : ℝ}

/-- The velocity before the refresh. -/
noncomputable def wv (s : E → E) (n : B → E → E) (K : B → E → E →L[ℝ] E) (h : ℝ) (o : (E × E) × (B × E)) : E :=
  vk s n K h o.2.1 (mid h o.1) o.1.2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B] in
theorem Fs_eq (o : (E × E) × (B × E)) : Fs s n K h c σ o = (mid h o.1 + (h / 2) • wv s n K h o, c • wv s n K h o + σ • o.2.2) := rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B] in
/-- A linear function of the state after the step. -/
theorem lin_F (z : E × E) (o : (E × E) × (B × E)) : lin m z (Fs s n K h c σ o) =
    (⟪z.1, mid h o.1 - m⟫ + ⟪ee h c z, wv s n K h o⟫) + ⟪σ • z.2, o.2.2⟫ := by
  rw [Fs_eq]
  simp only [lin, ee]
  have : mid h o.1 + (h / 2) • wv s n K h o - m = (mid h o.1 - m) + (h / 2) • wv s n K h o := by abel
  rw [this]
  simp only [inner_add_right, inner_add_left, inner_smul_left, inner_smul_right, RCLike.conj_to_real]; ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem lin_mid (u : E) (z : E × E) : ⟪u, mid h z - m⟫ = lin m (u, (h / 2) • u) z := by
  simp only [lin, mid]
  have : z.1 + (h / 2) • z.2 - m = (z.1 - m) + (h / 2) • z.2 := by abel
  rw [this, inner_add_right, inner_smul_left, inner_smul_right]; rfl

variable (hc : Continuous s) (hn : ∀ b, Continuous (n b)) (hK : ∀ b, Continuous (K b))
variable (f2 : Fin2 m μ) (inv : rk (ν.prod (stdGaussian E)) (Fs s n K h c σ) ∘ₘ μ = μ)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
include hc hn hK in
theorem wv_meas : Measurable (wv s n K h) := by
  have : wv s n K h = fun o => (Fs s n K h 1 0 o).2 := by funext o; simp [Fs_eq]
  rw [this]; exact (Fs_meas hc hn hK).snd

include f2 in
/-- Linear functions of the state before the step. -/
theorem l2_0 (z : E × E) : MemLp (fun o : (E × E) × (B × E) => lin m z o.1) 2 (PP μ ν) := (f2.2 z).comp_measurePreserving mp_fst

include hc hn hK f2 inv in
/-- Linear functions of the state after the step. -/
theorem l2_1 (z : E × E) : MemLp (fun o : (E × E) × (B × E) => lin m z (Fs s n K h c σ o)) 2 (PP μ ν) :=
  (f2.2 z).comp_measurePreserving (mp (Fs_meas hc hn hK) inv)

omit [IsProbabilityMeasure μ] in
theorem l2_z (u : E) [IsProbabilityMeasure μ] : MemLp (fun o : (E × E) × (B × E) => ⟪u, o.2.2⟫) 2 (PP μ ν) :=
  (gm u).1.comp_measurePreserving ((measurePreserving_snd (μ := ν) (ν := stdGaussian E)).comp (measurePreserving_snd (μ := μ) (ν := ν.prod (stdGaussian E))))

include hc hn hK f2 inv in
/-- The velocity before the refresh is square integrable. -/
theorem l2_w (h0 : h ≠ 0) (u : E) : MemLp (fun o => ⟪u, wv s n K h o⟫) 2 (PP μ ν) := by
  have a := l2_1 hc hn hK f2 inv (((2 / h) • u, 0) : E × E)
  have b := l2_0 (ν := ν) f2 (((2 / h) • u, (h / 2) • ((2 / h) • u)) : E × E)
  have e : (fun o => ⟪u, wv s n K h o⟫) = fun o : (E × E) × (B × E) => lin m (((2 / h) • u, 0) : E × E) (Fs s n K h c σ o) -
      lin m (((2 / h) • u, (h / 2) • ((2 / h) • u)) : E × E) o.1 := by
    funext o
    rw [lin_F, ← lin_mid]
    have : ee h c (((2 / h) • u, 0) : E × E) = u := by simp only [ee, smul_zero, add_zero, smul_smul]; field_simp; simp
    rw [this]; simp
  rw [e]; exact a.sub b

include hc hn hK f2 inv in
/-- **The mean velocity of a stationary law is zero.** -/
theorem mean_v (h0 : 0 < h) (c0 : 0 ≤ c) (u : E) : ∫ z, ⟪u, z.2⟫ ∂μ = 0 := by
  have F := mp (Fs_meas hc hn hK) inv
  have iw := (l2_w hc hn hK f2 inv h0.ne' u).integrable one_le_two
  have iz : ∀ u, Integrable (fun o : (E × E) × (B × E) => ⟪u, o.2.2⟫) (PP μ ν) := fun u => (l2_z u).integrable one_le_two
  have z0 : ∀ u : E, ∫ o : (E × E) × (B × E), ⟪u, o.2.2⟫ ∂PP μ ν = 0 := fun u => by
    have := linA (μ := μ) (p := fun b => ν.real {b}) (fun b => rfl) (G := fun _ _ => 0) (a := fun _ _ => u) (by simpa using iz u)
    simpa using this
  -- the velocity after the step
  have e1 : ∫ z, ⟪u, z.2⟫ ∂μ = c * ∫ o, ⟪u, wv s n K h o⟫ ∂PP μ ν := by
    rw [← ch F (g := fun z => ⟪u, z.2⟫) (by fun_prop)]
    have : ∀ o, ⟪u, (Fs s n K h c σ o).2⟫ = c * ⟪u, wv s n K h o⟫ + ⟪σ • u, o.2.2⟫ := fun o => by
      rw [Fs_eq]; simp only [inner_add_right, inner_smul_right, inner_smul_left, RCLike.conj_to_real]
    simp only [this]
    rw [integral_add (iw.const_mul _) (iz _), z0, integral_const_mul, add_zero]
  -- the position after the step
  have ix : Integrable (fun z : E × E => ⟪u, z.1 - m⟫) μ := by
    have := (f2.2 (u, 0)).integrable one_le_two
    have e : (fun z : E × E => ⟪u, z.1 - m⟫) = lin m (u, 0) := by funext z; simp [lin]
    rw [e]; exact this
  have iv : Integrable (fun z : E × E => ⟪u, z.2⟫) μ := by
    have := (f2.2 (0, u)).integrable one_le_two
    have e : (fun z : E × E => ⟪u, z.2⟫) = lin m (0, u) := by funext z; simp [lin]
    rw [e]; exact this
  have e2 : ∫ z, ⟪u, z.1 - m⟫ ∂μ = ∫ z, ⟪u, z.1 - m⟫ ∂μ + h / 2 * ∫ z, ⟪u, z.2⟫ ∂μ + h / 2 * ∫ o, ⟪u, wv s n K h o⟫ ∂PP μ ν := by
    conv_lhs => rw [← ch F (g := fun z => ⟪u, z.1 - m⟫) (by fun_prop)]
    have k : ∀ o, ⟪u, (Fs s n K h c σ o).1 - m⟫ = ⟪u, o.1.1 - m⟫ + h / 2 * ⟪u, o.1.2⟫ + h / 2 * ⟪u, wv s n K h o⟫ := fun o => by
      rw [Fs_eq]
      have : mid h o.1 + (h / 2) • wv s n K h o - m = (o.1.1 - m) + (h / 2) • o.1.2 + (h / 2) • wv s n K h o := by unfold mid; abel
      rw [this, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right]
    simp only [k]
    have j1 : Integrable (fun o : (E × E) × (B × E) => ⟪u, o.1.1 - m⟫) (PP μ ν) := mp_fst.integrable_comp_of_integrable ix
    have j2 : Integrable (fun o : (E × E) × (B × E) => ⟪u, o.1.2⟫) (PP μ ν) := mp_fst.integrable_comp_of_integrable iv
    rw [int3 j1 (j2.const_mul _) (iw.const_mul _), integral_const_mul, integral_const_mul,
      ch mp_fst (g := fun z : E × E => ⟪u, z.1 - m⟫) (by fun_prop), ch mp_fst (g := fun z : E × E => ⟪u, z.2⟫) (by fun_prop)]
  obtain ⟨a, ha⟩ : ∃ a, a = ∫ z, ⟪u, z.2⟫ ∂μ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = ∫ o, ⟪u, wv s n K h o⟫ ∂PP μ ν := ⟨_, rfl⟩
  rw [← ha, ← hb] at e1 e2
  rw [← ha]
  have e3 : h / 2 * (a + b) = 0 := by linarith
  have e4 : a + b = 0 := by rcases mul_eq_zero.mp e3 with k | k
                            · linarith
                            · exact k
  have e5 : (1 + c) * a = 0 := by
    have : b = -a := by linarith
    rw [this] at e1; linarith
  rcases mul_eq_zero.mp e5 with k | k
  · linarith
  · exact k

end chain

end RTS.GsrStat
