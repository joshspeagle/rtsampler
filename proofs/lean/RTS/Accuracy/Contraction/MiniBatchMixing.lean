import RTS.Accuracy.Contraction.DriftTowardsMode

/-!
# Mixing of the mini-batch chain on strongly log-concave targets (paper: `thm:contraction`)

`contr2` is the contraction in mean square when the damping does not depend on the position. When it does, `contr1` uses the weight
`exp (ϑ E / 2)` with the energy `E` of the second copy and holds under `small`, which compares the Lipschitz constant `L` of the damping
with the step size, the curvature and the dimension. `mixing2` and `mixing1` give the stationary law and the convergence to it.
-/

open Finset Real MeasureTheory Measure ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.RateMixing

open RateForm RateTarget RatePair RateEnergy RateKernel RateDrift RateTransport RateStationary ChainStep RandomStep

section general

variable {Z Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Z × Ω → Z}

/-- Convergence to a stationary law from the state `z`. -/
theorem conv_from (hF : Measurable F) {G : Z × Z → ℝ≥0∞} (mG : Measurable G) {ρ : ℝ≥0∞}
    (hG : ∀ p, ∫⁻ q, G q ∂rk μ (twin F) p ≤ ρ * G p) {μs : Measure Z} [IsProbabilityMeasure μs] (inv : rk μ F ∘ₘ μs = μs) (z : Z) (n : ℕ) :
    ∃ Q ∈ Cpl μs ((rk μ F ^ n) z), ∫⁻ p, G p ∂Q ≤ ρ ^ n * ∫⁻ w, G (w, z) ∂μs := by
  have m : Measurable fun w : Z => (w, z) := measurable_prodMk_right
  have hQ : μs.map (fun w => (w, z)) ∈ Cpl μs (dirac z) := by
    constructor
    · rw [Measure.map_map measurable_fst m]; exact Measure.map_id
    · rw [Measure.map_map measurable_snd m]
      have : (Prod.snd ∘ fun w : Z => (w, z)) = fun _ => z := rfl
      rw [this, Measure.map_const, measure_univ, one_smul]
  refine ⟨(rk μ (twin F) ^ n : Kernel (Z × Z) (Z × Z)) ∘ₘ μs.map (fun w => (w, z)), ?_, (cost_cpl_pow mG hG n _).trans ?_⟩
  · have := cpl_pow (μ := μ) hF hQ n
    rwa [Measure.dirac_bind (Kernel.measurable _), inv_pow inv] at this
  · rw [lintegral_map mG m]

end general

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι] {e : OrthonormalBasis ι ℝ E} {κ : ι → ℝ}
  {c σ h κ₀ κ₁ m M χ L ℓ : ℝ}

/-- The squared twisted distance of two states. -/
noncomputable def NZ (e : OrthonormalBasis ι ℝ E) (κ : ι → ℝ) (c h κ₁ : ℝ) (p : (E × E) × (E × E)) : ℝ :=
  MM e κ c (h * (1 + c) / 2) κ₁ (mid h p.1 - mid h p.2) (p.1.2 - p.2.2)

theorem NZ_cont : Continuous (NZ e κ c h κ₁) := by unfold NZ MM mu mid; fun_prop

theorem NZ_nonneg (P : Par c (h * (1 + c) / 2) κ₀ κ₁ κ) (p : (E × E) × (E × E)) : 0 ≤ NZ e κ c h κ₁ p := MM_nonneg P _ _

/-- The twisted distance controls the distance of the positions and that of the velocities. -/
theorem dist_NZ (P : Par c (h * (1 + c) / 2) κ₀ κ₁ κ) (k1 : 0 ≤ κ₁) (h0 : 0 < h) (p : (E × E) × (E × E)) :
    ‖p.1.1 - p.2.1‖ ^ 2 ≤ 10 / (3 * (1 - c * κ₁)) * NZ e κ c h κ₁ p ∧
      ‖p.1.2 - p.2.2‖ ^ 2 ≤ 4 * (1 - c * κ₁) / (3 * h ^ 2) * NZ e κ c h κ₁ p := by
  obtain ⟨g, hg⟩ : ∃ g, g = 1 - c * κ₁ := ⟨_, rfl⟩
  have g0 : 0 < g := by rw [hg]; exact P.gap
  have g1 : g ≤ 1 := by have := mul_nonneg P.c0 k1; linarith
  obtain ⟨d, hd⟩ : ∃ d, d = mid h p.1 - mid h p.2 := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f, f = p.1.2 - p.2.2 := ⟨_, rfl⟩
  have N0 := NZ_nonneg (e := e) P p
  have a1 := pos_le (e := e) P d f
  have a2 := vel_le (e := e) P d f
  have eN : NZ e κ c h κ₁ p = MM e κ c (h * (1 + c) / 2) κ₁ d f := by rw [NZ, hd, hf]
  rw [← eN, ← hg] at a1 a2
  rw [← hg]
  have hh : h ^ 2 / 4 ≤ (h * (1 + c) / 2) ^ 2 := by
    have := P.c0
    calc h ^ 2 / 4 = (h * 1 / 2) ^ 2 := by ring
      _ ≤ _ := by gcongr; linarith
  have v : ‖f‖ ^ 2 ≤ 4 * g / (3 * h ^ 2) * NZ e κ c h κ₁ p := by
    have : 3 * (h ^ 2 / 4 / g) * ‖f‖ ^ 2 ≤ NZ e κ c h κ₁ p := le_trans (by gcongr) a2
    calc ‖f‖ ^ 2 = 4 * g / (3 * h ^ 2) * (3 * (h ^ 2 / 4 / g) * ‖f‖ ^ 2) := by field_simp
      _ ≤ _ := by gcongr
  refine ⟨?_, by rw [← hf]; exact v⟩
  have ex : p.1.1 - p.2.1 = d - (h / 2) • f := by rw [hd, hf, mid, mid]; module
  have b : ‖d - (h / 2) • f‖ ^ 2 ≤ 2 * ‖d‖ ^ 2 + h ^ 2 / 2 * ‖f‖ ^ 2 := by
    have := parallelogram_law_with_norm ℝ d ((h / 2) • f)
    have e2 : ‖(h / 2) • f‖ * ‖(h / 2) • f‖ = h ^ 2 / 4 * ‖f‖ ^ 2 := by rw [norm_smul, norm_eq_abs]; nlinarith [sq_abs (h / 2)]
    nlinarith [norm_nonneg (d + (h / 2) • f)]
  have d1 : ‖d‖ ^ 2 ≤ 4 / (3 * g) * NZ e κ c h κ₁ p := by
    calc ‖d‖ ^ 2 = 4 / (3 * g) * (3 / 4 * g * ‖d‖ ^ 2) := by field_simp
      _ ≤ _ := by gcongr
  have d2 : 2 * g / 3 ≤ 2 / (3 * g) := by rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
  rw [ex]
  calc _ ≤ 2 * ‖d‖ ^ 2 + h ^ 2 / 2 * ‖f‖ ^ 2 := b
    _ ≤ 2 * (4 / (3 * g) * NZ e κ c h κ₁ p) + h ^ 2 / 2 * (4 * g / (3 * h ^ 2) * NZ e κ c h κ₁ p) := by gcongr
    _ = 8 / (3 * g) * NZ e κ c h κ₁ p + 2 * g / 3 * NZ e κ c h κ₁ p := by field_simp; ring
    _ ≤ 8 / (3 * g) * NZ e κ c h κ₁ p + 2 / (3 * g) * NZ e κ c h κ₁ p := by gcongr
    _ = _ := by field_simp; ring

/-- One constant for the distance of the states. -/
theorem dist_all (P : Par c (h * (1 + c) / 2) κ₀ κ₁ κ) (k1 : 0 ≤ κ₁) (h0 : 0 < h) :
    ∃ A : ℝ, 0 < A ∧ ∀ p : (E × E) × (E × E), ‖p.1 - p.2‖ ^ 2 ≤ A * NZ e κ c h κ₁ p := by
  refine ⟨max 1 (max (10 / (3 * (1 - c * κ₁))) (4 * (1 - c * κ₁) / (3 * h ^ 2))), lt_max_of_lt_left one_pos, fun p => ?_⟩
  have N0 := NZ_nonneg (e := e) P p
  obtain ⟨a1, a2⟩ := dist_NZ (e := e) P k1 h0 p
  have b1 := a1.trans (mul_le_mul_of_nonneg_right ((le_max_left _ (4 * (1 - c * κ₁) / (3 * h ^ 2))).trans (le_max_right 1 _)) N0)
  have b2 := a2.trans (mul_le_mul_of_nonneg_right ((le_max_right (10 / (3 * (1 - c * κ₁))) _).trans (le_max_right 1 _)) N0)
  rw [Prod.norm_def]
  rcases max_choice ‖(p.1 - p.2).1‖ ‖(p.1 - p.2).2‖ with g | g
  · rw [g]; exact b1
  · rw [g]; exact b2

theorem Vr_two (P : Par c (h * (1 + c) / 2) κ₀ κ₁ κ) (x₀ : E) (p : (E × E) × (E × E)) :
    NZ e κ c h κ₁ p ≤ 2 * Vr e κ c h κ₁ x₀ p.1 + 2 * Vr e κ c h κ₁ x₀ p.2 := by
  have := MM_two (e := e) P (mid h p.1 - x₀) p.1.2 (mid h p.2 - x₀) p.2.2
  rwa [sub_sub_sub_cancel_right] at this

theorem Vr_bdd (P : Par c (h * (1 + c) / 2) κ₀ κ₁ κ) (k1 : 0 ≤ κ₁) (h0 : 0 < h) (x₀ : E) (R : ℝ) :
    ∃ r, ∀ z : E × E, Vr e κ c h κ₁ x₀ z ≤ R → ‖z‖ ≤ r := by
  obtain ⟨A, A0, hA⟩ := dist_all (e := e) P k1 h0
  refine ⟨‖((x₀, 0) : E × E)‖ + (1 + A * R), fun z hz => ?_⟩
  have eq : NZ e κ c h κ₁ (z, (x₀, 0)) = Vr e κ c h κ₁ x₀ z := by simp [NZ, Vr, mid]
  have a := hA (z, (x₀, 0))
  rw [eq] at a
  have b : ‖z - (x₀, 0)‖ ≤ 1 + A * R := by nlinarith [mul_le_mul_of_nonneg_left hz A0.le, sq_nonneg (‖z - (x₀, 0)‖ - 1), norm_nonneg (z - (x₀, 0))]
  calc ‖z‖ = ‖(x₀, 0) + (z - (x₀, 0))‖ := by congr 1; abel
    _ ≤ _ := (norm_add_le _ _).trans (by linarith)

variable {β : Type*} [Fintype β] {n : β → E → E} {K : β → E → E →L[ℝ] E} {s : E → E}

/-- The refresh noise cancels in the distance of two coupled copies. -/
theorem NZ_twin (p : (E × E) × (E × E)) (b : β) (ζ : E) : NZ e κ c h κ₁ (twin (Fs s n K h c σ) (p, (b, ζ))) =
    MM e κ c (h * (1 + c) / 2) κ₁ (mid h p.1 - mid h p.2 + (h * (1 + c) / 2) • (vk s n K h b (mid h p.1) p.1.2 - vk s n K h b (mid h p.2) p.2.2))
      (c • (vk s n K h b (mid h p.1) p.1.2 - vk s n K h b (mid h p.2) p.2.2)) := by
  unfold NZ twin
  rw [Fs_mid, Fs_mid, Fs_vel, Fs_vel]
  congr 1 <;> module

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace β] [MeasurableSingletonClass β] {ν : Measure β}
  [IsProbabilityMeasure ν] [Nonempty ι]

/-- A mean over the batch and the refresh noise for two coupled copies. -/
theorem lint_twin (cs : Continuous s) (cn : ∀ b, Continuous (n b)) (cK : ∀ b, Continuous (K b)) {f : (E × E) × (E × E) → ℝ≥0∞}
    (mf : Measurable f) (p : (E × E) × (E × E)) :
    ∫⁻ q, f q ∂rk (ν.prod (stdGaussian E)) (twin (Fs s n K h c σ)) p =
      ∑ b, ν {b} * ∫⁻ ζ, f (twin (Fs s n K h c σ) (p, (b, ζ))) ∂stdGaussian E := by
  have mF := twin_meas (Fs_meas (h := h) (c := c) (σ := σ) cs cn cK)
  have m : Measurable fun o : β × E => f (twin (Fs s n K h c σ) (p, o)) := mf.comp (mF.comp measurable_prodMk_left)
  rw [lint_rk mF mf, lintegral_prod _ m.aemeasurable, lintegral_fintype]
  exact sum_congr rfl fun b _ => mul_comm _ _

/-- The mean square of the twisted distance after a step. -/
theorem mean_NZ (P : Par c (h * (1 + c) / 2) κ₀ κ₁ κ) (N : Dmp (fun b => ν.real {b}) e κ n K χ L ℓ) (T : Tgt s m M)
    (H : Cond c (h * (1 + c) / 2) h κ₁ m M χ ℓ) (cn : ∀ b, Continuous (n b)) (cK : ∀ b, Continuous (K b)) (p : (E × E) × (E × E)) :
    ∫⁻ q, ENNReal.ofReal (NZ e κ c h κ₁ q) ∂rk (ν.prod (stdGaussian E)) (twin (Fs s n K h c σ)) p ≤
      ENNReal.ofReal ((1 - lam c (h * (1 + c) / 2) h κ₀ m +
        24 / (m * (1 - c * κ₁)) * L ^ 2 * ‖p.2.2‖ ^ 2) * NZ e κ c h κ₁ p) := by
  rw [lint_twin T.cont cn cK NZ_cont.measurable.ennreal_ofReal]
  simp only [NZ_twin, lintegral_const, measure_univ, mul_one]
  have k : ∀ (b : β) (x : ℝ), ν {b} * ENNReal.ofReal x = ENNReal.ofReal (ν.real {b} * x) := fun b x => by
    rw [ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal]
  simp only [k]
  rw [← ENNReal.ofReal_sum_of_nonneg fun b _ => mul_nonneg measureReal_nonneg (MM_nonneg P _ _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have a := pair_ms P N T H (mid h p.1) (mid h p.2) p.1.2 p.2.2
  have d := pos_le (e := e) P (mid h p.1 - mid h p.2) (p.1.2 - p.2.2)
  have m0 := T.m0
  have h0 := H.h0
  have g := P.gap
  have θ0 := P.θ0
  have b : 18 * (h * (1 + c) / 2 / (h * m)) * (L * ‖p.2.2‖ * ‖mid h p.1 - mid h p.2‖) ^ 2 ≤
      24 / (m * (1 - c * κ₁)) * L ^ 2 * ‖p.2.2‖ ^ 2 * MM e κ c (h * (1 + c) / 2) κ₁ (mid h p.1 - mid h p.2) (p.1.2 - p.2.2) := by
    have th : h * (1 + c) / 2 / (h * m) ≤ 1 / m := by rw [div_le_div_iff₀ (by positivity) m0]; nlinarith [H.θh]
    calc _ ≤ 18 * (1 / m) * (L * ‖p.2.2‖ * ‖mid h p.1 - mid h p.2‖) ^ 2 := by gcongr
      _ = 24 / (m * (1 - c * κ₁)) * L ^ 2 * ‖p.2.2‖ ^ 2 * (3 / 4 * (1 - c * κ₁) * ‖mid h p.1 - mid h p.2‖ ^ 2) := by field_simp; ring
      _ ≤ _ := by gcongr
  rw [NZ]
  linarith

/-- **Contraction in mean square** when the damping does not depend on the position. -/
theorem contr2 (P : Par c (h * (1 + c) / 2) κ₀ κ₁ κ) (N : Dmp (fun b => ν.real {b}) e κ n K χ 0 ℓ) (T : Tgt s m M)
    (H : Cond c (h * (1 + c) / 2) h κ₁ m M χ ℓ) (cn : ∀ b, Continuous (n b)) (cK : ∀ b, Continuous (K b)) (p : (E × E) × (E × E)) :
    ∫⁻ q, ENNReal.ofReal (NZ e κ c h κ₁ q) ∂rk (ν.prod (stdGaussian E)) (twin (Fs s n K h c σ)) p ≤
      ENNReal.ofReal (1 - lam c (h * (1 + c) / 2) h κ₀ m) * ENNReal.ofReal (NZ e κ c h κ₁ p) := by
  have l := lam_mem P H T.m0 T.mM
  refine (mean_NZ (σ := σ) P N T H cn cK p).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (by linarith [l.2.2])]
  congr 1; ring

/-- What the weight can gain in a step: `nb` bounds the noise, `D` is the dimension and `r` weighs the fluctuation of the damping. -/
noncomputable def Cin (c h nb D r : ℝ) : ℝ := (1 + r) * (h ^ 2 * nb ^ 2) + 3 / 2 * (1 - c ^ 2) * D

/-- **The weight.** `η` bounds the variance of the damping over the batches, for which `1 / 4` is always enough. The condition `small` limits
the Lipschitz constant `L` of the damping. For `κ₁ = 1` the conditions `Mh` and `slow` follow from `Cond`. -/
structure Wgt (c h κ₀ κ₁ m M η L nb D r : ℝ) : Prop where
  Mh : M * h ^ 2 ≤ 1 - c
  nb0 : 0 ≤ nb
  D1 : 1 ≤ D
  r0 : 0 ≤ r
  rη : 16 * η ≤ r * (1 - c ^ 2)
  slow : 16 * lam c (h * (1 + c) / 2) h κ₀ m ≤ 1 - c ^ 2
  small : 3072 * L ^ 2 * Cin c h nb D r ≤ m * (1 - c * κ₁) * lam c (h * (1 + c) / 2) h κ₀ m * (1 - c ^ 2)

/-- The exponent of the weight. -/
noncomputable def tw (c h κ₀ m nb D r : ℝ) : ℝ := lam c (h * (1 + c) / 2) h κ₀ m / (4 * Cin c h nb D r)

/-- The weighted distance. -/
noncomputable def GW (e : OrthonormalBasis ι ℝ E) (κ : ι → ℝ) (c h κ₁ : ℝ) (U : E → ℝ) (ϑ : ℝ) (p : (E × E) × (E × E)) : ℝ :=
  √(NZ e κ c h κ₁ p * exp (ϑ * En U (kc c) h p.2))

omit [Nonempty ι] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem GW_cont {U : E → ℝ} (cU : Continuous U) (ϑ : ℝ) : Continuous (GW e κ c h κ₁ U ϑ) := by
  have : Continuous fun p : (E × E) × (E × E) => En U (kc c) h p.2 := by unfold En mid; fun_prop
  unfold GW
  exact (NZ_cont.mul (Real.continuous_exp.comp (this.const_mul ϑ))).sqrt

/-- Cauchy–Schwarz for square roots. -/
theorem lint_sqrt {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {f g : Ω → ℝ} (mf : Measurable f) (mg : Measurable g) (f0 : ∀ x, 0 ≤ f x) {A B : ℝ}
    (A0 : 0 ≤ A) (hA : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ ENNReal.ofReal A) (hB : ∫⁻ x, ENNReal.ofReal (g x) ∂μ ≤ ENNReal.ofReal B) :
    ∫⁻ x, ENNReal.ofReal √(f x * g x) ∂μ ≤ ENNReal.ofReal √(A * B) := by
  have r : ∀ x : ℝ, ENNReal.ofReal √x = ENNReal.ofReal x ^ (1 / 2 : ℝ) := fun x => by
    rcases le_total 0 x with a | a
    · rw [Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg a (by norm_num)]
    · rw [Real.sqrt_eq_zero_of_nonpos a, ENNReal.ofReal_of_nonpos a, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos (by norm_num)]
  have q : ∀ x, ENNReal.ofReal √(f x * g x) = ENNReal.ofReal √(f x) * ENNReal.ofReal √(g x) := fun x => by
    rw [Real.sqrt_mul (f0 x), ENNReal.ofReal_mul (sqrt_nonneg _)]
  have two : ∀ x : ℝ, ENNReal.ofReal √x ^ (2 : ℝ) = ENNReal.ofReal x := fun x => by
    rw [r, ← ENNReal.rpow_mul]; norm_num
  simp only [q]
  have := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two (f := fun x => ENNReal.ofReal √(f x))
    (g := fun x => ENNReal.ofReal √(g x)) mf.sqrt.ennreal_ofReal.aemeasurable mg.sqrt.ennreal_ofReal.aemeasurable
  simp only [Pi.mul_apply, two] at this
  refine this.trans ?_
  rw [Real.sqrt_mul A0, ENNReal.ofReal_mul (sqrt_nonneg _), r A, r B]
  gcongr

/-- **Contraction of the weighted distance** when the damping depends on the position. -/
theorem contr1 {U : E → ℝ} {nb η r : ℝ} (P : Par c (h * (1 + c) / 2) κ₀ κ₁ κ) (N : Dmp (fun b => ν.real {b}) e κ n K χ L ℓ) (T : Tgt s m M)
    (H : Cond c (h * (1 + c) / 2) h κ₁ m M χ ℓ) (cn : ∀ b, Continuous (n b)) (cK : ∀ b, Continuous (K b)) (cU : Continuous U)
    (hU : Smooth U s M) (hσ : σ ^ 2 = 1 - c ^ 2) (hn : ∀ b x, ‖n b x‖ ≤ nb) (hK : ∀ b x v, ‖K b x v‖ ≤ ‖v‖)
    (hη : ∀ x v, ∑ b, ν.real {b} * ‖K b x v - ∑ a, ν.real {a} • K a x v‖ ^ 2 ≤ η * ‖v‖ ^ 2)
    (W : Wgt c h κ₀ κ₁ m M η L nb (Module.finrank ℝ E) r) (p : (E × E) × (E × E)) :
    ∫⁻ q, ENNReal.ofReal (GW e κ c h κ₁ U (tw c h κ₀ m nb (Module.finrank ℝ E) r) q) ∂rk (ν.prod (stdGaussian E)) (twin (Fs s n K h c σ)) p ≤
      ENNReal.ofReal (exp (-(3 / 8 * lam c (h * (1 + c) / 2) h κ₀ m))) *
        ENNReal.ofReal (GW e κ c h κ₁ U (tw c h κ₀ m nb (Module.finrank ℝ E) r) p) := by
  obtain ⟨l0, -, l1⟩ := lam_mem P H T.m0 T.mM
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = Module.finrank ℝ E := ⟨_, rfl⟩
  have D1 := W.D1
  have small := W.small
  have slow := W.slow
  have r0 := W.r0
  have m0 := T.m0
  have g := P.gap
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = lam c (h * (1 + c) / 2) h κ₀ m := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = Cin c h nb D r := ⟨_, rfl⟩
  obtain ⟨ϑ, hϑ⟩ : ∃ ϑ, ϑ = tw c h κ₀ m nb D r := ⟨_, rfl⟩
  rw [← hD, ← hϑ]
  rw [← hD] at D1 small
  rw [← hC, ← hΛ] at small
  rw [← hΛ] at slow l0 l1 ⊢
  have q0 : 0 < 1 - c ^ 2 := by linarith
  have nn : 0 ≤ h ^ 2 * nb ^ 2 := by positivity
  have n1 : h ^ 2 * nb ^ 2 ≤ (1 + r) * (h ^ 2 * nb ^ 2) := le_mul_of_one_le_left nn (by linarith)
  have C1 : 3 / 2 * (1 - c ^ 2) ≤ C := by rw [hC, Cin]; nlinarith
  have C0 : 0 < C := by linarith
  have tC : ϑ * C = Λ / 4 := by rw [hϑ, tw, ← hC, ← hΛ]; field_simp
  have t0 : 0 ≤ ϑ := by rw [hϑ, tw, ← hC, ← hΛ]; positivity
  have t1 : ϑ ≤ 1 / 32 := by
    refine le_of_mul_le_mul_right ?_ C0
    rw [tC]; linarith
  have t2 : 64 * ϑ * (h ^ 2 * nb ^ 2) ≤ 1 - c ^ 2 := by
    have : ϑ * (h ^ 2 * nb ^ 2) ≤ ϑ * C := by gcongr; rw [hC, Cin]; nlinarith
    linarith
  have a := mean_NZ (σ := σ) P N T H cn cK p
  rw [← hΛ] at a
  have b : ∫⁻ q, ENNReal.ofReal (exp (ϑ * En U (kc c) h q.2)) ∂rk (ν.prod (stdGaussian E)) (twin (Fs s n K h c σ)) p ≤
      ENNReal.ofReal (exp (ϑ * (En U (kc c) h p.2 - (1 - c ^ 2) / 32 * ‖p.2.2‖ ^ 2 + C))) := by
    have mE : Measurable fun q : (E × E) × (E × E) => ENNReal.ofReal (exp (ϑ * En U (kc c) h q.2)) := by
      have : Continuous fun q : (E × E) × (E × E) => En U (kc c) h q.2 := by unfold En mid; fun_prop
      exact (Real.continuous_exp.comp (this.const_mul ϑ)).measurable.ennreal_ofReal
    rw [lint_twin T.cont cn cK mE]
    have := energy_drift (z := p.2) hU T.M0.le H.h0 W.Mh P.c0 P.c1 hσ t0 t1 W.nb0 t2 r0 W.rη N.p0 N.p1 N.mean hn hK
      (R := fun x v => ∑ a, ν.real {a} • K a x v) hη
    rw [← hD, ← Cin, ← hC] at this
    refine le_trans (le_of_eq (sum_congr rfl fun b _ => ?_)) this
    rw [ofReal_measureReal]; rfl
  have N0 := NZ_nonneg (e := e) P p
  have x0 : 0 ≤ 1 - Λ + 24 / (m * (1 - c * κ₁)) * L ^ 2 * ‖p.2.2‖ ^ 2 := by
    have : 0 ≤ 24 / (m * (1 - c * κ₁)) * L ^ 2 * ‖p.2.2‖ ^ 2 := by positivity
    linarith
  have mE : Continuous fun q : (E × E) × (E × E) => exp (ϑ * En U (kc c) h q.2) := by
    have : Continuous fun q : (E × E) × (E × E) => En U (kc c) h q.2 := by unfold En mid; fun_prop
    exact Real.continuous_exp.comp (this.const_mul ϑ)
  refine (lint_sqrt _ NZ_cont.measurable mE.measurable (NZ_nonneg P) (mul_nonneg x0 N0) a b).trans ?_
  rw [← ENNReal.ofReal_mul (exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have fin : (1 - Λ + 24 / (m * (1 - c * κ₁)) * L ^ 2 * ‖p.2.2‖ ^ 2) * NZ e κ c h κ₁ p *
      exp (ϑ * (En U (kc c) h p.2 - (1 - c ^ 2) / 32 * ‖p.2.2‖ ^ 2 + C)) ≤
      exp (-(3 / 8 * Λ)) ^ 2 * (NZ e κ c h κ₁ p * exp (ϑ * En U (kc c) h p.2)) := by
    have v0 := sq_nonneg ‖p.2.2‖
    -- the growth of the distance is paid for by the friction in the weight
    have pay : 24 / (m * (1 - c * κ₁)) * L ^ 2 ≤ ϑ * ((1 - c ^ 2) / 32) := by
      refine le_of_mul_le_mul_right ?_ C0
      rw [show ϑ * ((1 - c ^ 2) / 32) * C = ϑ * C * ((1 - c ^ 2) / 32) by ring, tC]
      have : 24 / (m * (1 - c * κ₁)) * L ^ 2 * C = 3072 * L ^ 2 * C / (128 * (m * (1 - c * κ₁))) := by field_simp; ring
      rw [this, div_le_iff₀ (by positivity)]
      linarith
    have e1 : 1 - Λ + 24 / (m * (1 - c * κ₁)) * L ^ 2 * ‖p.2.2‖ ^ 2 ≤ exp (-Λ + ϑ * ((1 - c ^ 2) / 32) * ‖p.2.2‖ ^ 2) := by
      refine le_trans ?_ (add_one_le_exp _)
      have := mul_le_mul_of_nonneg_right pay v0
      linarith
    calc _ ≤ exp (-Λ + ϑ * ((1 - c ^ 2) / 32) * ‖p.2.2‖ ^ 2) * NZ e κ c h κ₁ p *
          exp (ϑ * (En U (kc c) h p.2 - (1 - c ^ 2) / 32 * ‖p.2.2‖ ^ 2 + C)) := by gcongr
      _ = NZ e κ c h κ₁ p * exp (-Λ + ϑ * C + ϑ * En U (kc c) h p.2) := by
          rw [mul_right_comm, ← exp_add, mul_comm]; congr 2; ring
      _ = _ := by rw [tC, ← exp_nat_mul, mul_left_comm, ← exp_add]; congr 2; push_cast; ring
  calc _ ≤ √(exp (-(3 / 8 * Λ)) ^ 2 * (NZ e κ c h κ₁ p * exp (ϑ * En U (kc c) h p.2))) := Real.sqrt_le_sqrt fin
    _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (exp_pos _).le]; rfl

end RTS.RateMixing
