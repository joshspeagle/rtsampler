import RTS.Dynamics.PolarGaussian.GaussianPolarStart
import RTS.Dynamics.GaussianEnergy.EnergyErrorLaw

/-!
# The noise of one step in high dimension (paper: `res:radial-chain`)

For `g ~ N(0, I_D)` and vectors `y` with `|y|²/D → 1` and `y_0/√D → 0`, the triple `(y·g/√D, g_0, (|g|² - D)/√(2D))`
converges in law to `N(0, I_3)` (`noise`). The dimension runs along any sequence `D_j = n_j + 1 → ∞`.
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.LargeNoise

open Sampler GaussianStart

/-- `ℝ^D` with `D = n + 1`. -/
abbrev Sp (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))
abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- Convergence in law along a subsequence. -/
theorem tid_comp {Ω : ℕ → Type*} [∀ i, MeasurableSpace (Ω i)] {F : Type*} [TopologicalSpace F] [MeasurableSpace F]
    [OpensMeasurableSpace F] {X : ∀ i, Ω i → F} {Ω' : Type*} [MeasurableSpace Ω'] {Z : Ω' → F} {μ : ∀ i, Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (μ i)] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    (h : TendstoInDistribution X atTop Z μ μ') {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) :
    TendstoInDistribution (fun j => X (n j)) atTop Z (fun j => μ (n j)) μ' :=
  ⟨fun j => h.forall_aemeasurable (n j), h.aemeasurable_limit, h.tendsto.comp hn⟩

section shift

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem gauss_int (w : E) (c : ℝ) : ∫ g, Complex.exp (((⟪w, g⟫ + c * ‖g‖ ^ 2 : ℝ) : ℂ) * Complex.I) ∂stdGaussian E =
    (((2 * π) ^ (-(Module.finrank ℝ E / 2 : ℝ)) : ℝ) : ℂ) *
      ((π / (1 / 2 - c * Complex.I)) ^ (Module.finrank ℝ E / 2 : ℂ) *
        Complex.exp (Complex.I ^ 2 * ‖w‖ ^ 2 / (4 * (1 / 2 - c * Complex.I)))) := by
  have hb : 0 < ((1 / 2 : ℂ) - c * Complex.I).re := by simp
  rw [← GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := E) hb Complex.I w, ← withDensity_L0,
    integral_withDensity_eq_integral_toReal_smul (by have := measurable_L0 (E := E); fun_prop)
      (.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only
  rw [ENNReal.toReal_ofReal (exp_pos _).le, exp_L0, Complex.real_smul, Complex.ofReal_mul,
      Complex.ofReal_exp, mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- `E e^{i⟨w, g⟩ + ic|g|²} = E e^{ic|g|²} · exp(-|w|²/(2(1 - 2ic)))`. -/
theorem shift (w : E) (c : ℝ) : ∫ g, Complex.exp (((⟪w, g⟫ + c * ‖g‖ ^ 2 : ℝ) : ℂ) * Complex.I) ∂stdGaussian E =
    (∫ g, Complex.exp (((c * ‖g‖ ^ 2 : ℝ) : ℂ) * Complex.I) ∂stdGaussian E) *
      Complex.exp (-(‖w‖ ^ 2 : ℂ) / (2 * (1 - 2 * c * Complex.I))) := by
  have h0 := gauss_int (0 : E) c
  simp only [inner_zero_left, zero_add, norm_zero] at h0
  have h1 : (1 : ℂ) - 2 * c * Complex.I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  rw [gauss_int w c, h0]
  have e : Complex.exp (Complex.I ^ 2 * ‖w‖ ^ 2 / (4 * (1 / 2 - c * Complex.I))) =
      Complex.exp (-(‖w‖ ^ 2 : ℂ) / (2 * (1 - 2 * c * Complex.I))) := by
    congr 1
    rw [Complex.I_sq, show (4 : ℂ) * (1 / 2 - c * Complex.I) = 2 * (1 - 2 * c * Complex.I) by ring]; ring
  rw [e]; simp; ring

end shift

/-! ### The central limit theorem for `|g|²` -/

/-- `(|g|² - D)/√(2D)` with `D = n + 1`. -/
noncomputable def rad (n : ℕ) (g : Sp n) : ℝ := (‖g‖ ^ 2 - ((n : ℝ) + 1)) / √(2 * ((n : ℝ) + 1))

theorem measurable_rad (n : ℕ) : Measurable (rad n) := by unfold rad; fun_prop

theorem rad_tendsto : TendstoInDistribution rad atTop (id : ℝ → ℝ) (fun n => stdGaussian (Sp n)) (gaussianReal 0 1) := by
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ => gaussianReal 0 1
  let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω => ω i
  have hX : ∀ i, HasLaw (X i) (gaussianReal 0 1) P := fun i =>
    ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval_infinitePi _ i).map_eq⟩
  have hi : iIndepFun X P := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun i => measurable_pi_apply i)]
    change P.map id = _
    rw [Measure.map_id]
    change Measure.infinitePi (fun _ => gaussianReal 0 1) = _
    congr 1; funext i; exact (hX i).map_eq.symm
  have hid : ∀ k, IdentDistrib (fun ω => X k ω ^ 2) (fun ω => X 0 ω ^ 2) P P := fun k =>
    IdentDistrib.comp (f := X k) (g := X 0) (u := fun x => x ^ 2) ⟨(hX k).aemeasurable, (hX 0).aemeasurable,
      by rw [(hX k).map_eq, (hX 0).map_eq]⟩ (by fun_prop)
  have T := EnergyLaw.clt_two (Y := fun (k : ℕ) ω => X k ω ^ 2) (EnergyLaw.memLp_sq (hX _)) (EnergyLaw.mean_sq (hX _))
    (EnergyLaw.var_sq (hX _)) (hi.comp (fun _ x => x ^ 2) fun _ => by fun_prop) hid
  have T' := tid_comp T (tendsto_add_atTop_nat 1)
  have law : ∀ n : ℕ, P.map (fun ω (i : Fin (n + 1)) => ω i) = Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 1 := fun n => by
    have h := (iIndepFun_iff_map_fun_eq_pi_map (fun i : Fin (n + 1) => (hX i).aemeasurable)).mp
      (hi.precomp (g := fun i : Fin (n + 1) => (i : ℕ)) Fin.val_injective)
    rw [show (fun ω (i : Fin (n + 1)) => ω (i : ℕ)) = fun ω (i : Fin (n + 1)) => X i ω from rfl, h]
    congr 1; funext i; exact (hX i).map_eq
  refine ⟨fun n => (measurable_rad n).aemeasurable, aemeasurable_id, ?_⟩
  refine T'.tendsto.congr fun n => Subtype.ext ?_
  change P.map _ = (stdGaussian (Sp n)).map (rad n)
  have m : Measurable (rad n ∘ (WithLp.toLp 2 : (Fin (n + 1) → ℝ) → Sp n)) :=
    (measurable_rad n).comp (WithLp.measurable_toLp 2 _)
  rw [← map_pi_eq_stdGaussian, Measure.map_map (measurable_rad n) (WithLp.measurable_toLp 2 _), ← law n,
    Measure.map_map m (measurable_pi_iff.mpr fun i => measurable_pi_apply _)]
  congr 1
  funext ω
  simp only [Function.comp_def, rad, X]
  rw [EuclideanSpace.real_norm_sq_eq, ← Fin.sum_univ_eq_sum_range (fun k => ω k ^ 2)]
  push_cast; rfl

/-! ### The triple -/

/-- `(y·g/√D, g_0, (|g|² - D)/√(2D))` with `D = n + 1`. -/
noncomputable def tri (n : ℕ) (y g : Sp n) : R3 := !₂[⟪y, g⟫ / √((n : ℝ) + 1), g 0, rad n g]

theorem measurable_tri (n : ℕ) (y : Sp n) : Measurable (tri n y) := by
  have := measurable_rad n
  unfold tri; fun_prop

theorem noise {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) {y : ∀ j, Sp (n j)}
    (h1 : Tendsto (fun j => ‖y j‖ ^ 2 / ((n j : ℝ) + 1)) atTop (𝓝 1))
    (h2 : Tendsto (fun j => y j 0 / √((n j : ℝ) + 1)) atTop (𝓝 0)) :
    TendstoInDistribution (fun j => tri (n j) (y j)) atTop (id : R3 → R3) (fun j => stdGaussian (Sp (n j)))
      (stdGaussian R3) := by
  refine TendstoInDistribution.of_tendsto_charFun (fun j => (measurable_tri _ _).aemeasurable) aemeasurable_id fun t => ?_
  rw [Measure.map_id, charFun_stdGaussian]
  have D0 : ∀ j, 0 < ((n j : ℝ) + 1) := fun j => by positivity
  have Dt : Tendsto (fun j => (n j : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.comp hn)
  -- the coefficients
  let c : ℕ → ℝ := fun j => t 2 / √(2 * ((n j : ℝ) + 1))
  let w : ∀ j, Sp (n j) := fun j => (t 0 / √((n j : ℝ) + 1)) • y j + t 1 • EuclideanSpace.single 0 1
  have c0 : Tendsto c atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp (Dt.const_mul_atTop two_pos))
  have wn : Tendsto (fun j => ‖w j‖ ^ 2) atTop (𝓝 (t 0 ^ 2 + t 1 ^ 2)) := by
    have e : ∀ j, ‖w j‖ ^ 2 = t 0 ^ 2 * (‖y j‖ ^ 2 / ((n j : ℝ) + 1)) + 2 * t 0 * t 1 * (y j 0 / √((n j : ℝ) + 1)) +
        t 1 ^ 2 := fun j => by
      have s := sq_sqrt (D0 j).le
      have s0 := (sqrt_pos.mpr (D0 j)).ne'
      simp only [w]
      have n1 : ‖(EuclideanSpace.single 0 (1 : ℝ) : Sp (n j))‖ = 1 := by simp
      rw [norm_add_sq_real, norm_smul, norm_smul, n1, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
        div_pow, s, inner_smul_left, inner_smul_right, EuclideanSpace.inner_single_right]
      simp only [conj_trivial, one_pow, mul_one, one_mul]
      ring
    simp only [e]
    have := ((h1.const_mul (t 0 ^ 2)).add (h2.const_mul (2 * t 0 * t 1))).add_const (t 1 ^ 2)
    simpa using this
  -- the characteristic function factorizes
  have key : ∀ j, charFun ((stdGaussian (Sp (n j))).map (tri (n j) (y j))) t =
      charFun ((stdGaussian (Sp (n j))).map (rad (n j))) (t 2) *
        Complex.exp (-(‖w j‖ ^ 2 : ℂ) / (2 * (1 - 2 * c j * Complex.I))) := fun j => by
    have s0 := (sqrt_pos.mpr (by have := D0 j; positivity : 0 < 2 * ((n j : ℝ) + 1))).ne'
    rw [charFun_apply, integral_map (measurable_tri _ _).aemeasurable (by fun_prop), charFun_apply_real,
      integral_map (measurable_rad _).aemeasurable (by fun_prop)]
    have a : ∀ g : Sp (n j), Complex.exp (⟪tri (n j) (y j) g, t⟫ * Complex.I) =
        Complex.exp (((-(c j * ((n j : ℝ) + 1)) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((⟪w j, g⟫ + c j * ‖g‖ ^ 2 : ℝ) : ℂ) * Complex.I) := fun g => by
      rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
      congr 3
      simp only [w, c, tri, rad, PiLp.inner_apply, Fin.sum_univ_three, inner_add_left, inner_smul_left,
        EuclideanSpace.inner_single_left]
      simp
      field_simp
      ring
    have b : ∀ g : Sp (n j), Complex.exp ((t 2 : ℂ) * (rad (n j) g : ℂ) * Complex.I) =
        Complex.exp (((-(c j * ((n j : ℝ) + 1)) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((c j * ‖g‖ ^ 2 : ℝ) : ℂ) * Complex.I) := fun g => by
      rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, ← Complex.ofReal_mul]
      congr 3
      simp only [c, rad]
      field_simp
      ring
    simp only [a, b, integral_const_mul]
    rw [shift]; ring
  have r1 := (tid_comp rad_tendsto hn).tendsto_charFun (t 2)
  rw [Measure.map_id, charFun_gaussianReal] at r1
  have r2 : Tendsto (fun j => Complex.exp (-(‖w j‖ ^ 2 : ℂ) / (2 * (1 - 2 * c j * Complex.I)))) atTop
      (𝓝 (Complex.exp (-((t 0 ^ 2 + t 1 ^ 2 : ℝ) : ℂ) / (2 * (1 - 2 * (0 : ℝ) * Complex.I))))) := by
    refine (Complex.continuous_exp.tendsto _).comp ?_
    have a := ((Complex.continuous_ofReal.tendsto _).comp wn).neg
    have b := (((Complex.continuous_ofReal.tendsto _).comp c0).const_mul 2).mul_const Complex.I
    have := a.div ((b.const_sub 1).const_mul 2) (by simp)
    refine this.congr fun j => ?_
    simp [Function.comp_def]
  have := r1.mul r2
  simp only [key]
  convert this using 2
  rw [← Complex.exp_add]
  congr 1
  have e3 : (‖t‖ : ℂ) ^ 2 = ((t 0 ^ 2 + t 1 ^ 2 + t 2 ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  rw [e3]
  push_cast
  simp
  ring

end RTS.LargeNoise
