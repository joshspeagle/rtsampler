import RTS.Langevin.FixedDimension.StrongFieldKick
import RTS.Langevin.FixedDimension.TemperedDefect
/-!
# Mean effect of a kick with a strong field (tool for `res:finiteD`(i))

`far`: for `L ≥ L₁` and noise of variance `g h`, `h E dn' + C E dn'² ≤ C dn² + h / 2` for `h ≤ h₀(C)`.
-/
open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.FinDFar
open Sampler AvgKick AvgMean AvgGauss FinDKick FinDBase

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The field `-L e` with noise `τ ζ`. -/
noncomputable def fd (L τ : ℝ) (e : Dir E) (ζ : E) : E := -(L • (e : E)) + τ • ζ

theorem continuous_fd (L τ : ℝ) (e : Dir E) : Continuous fun ζ : E => fd L τ e ζ := by unfold fd; fun_prop

theorem continuous_kd (L τ : ℝ) (e u : Dir E) : Continuous fun ζ : E => (KK (fd L τ e ζ) u : E) := by
  have h0 : Continuous fun ζ : E => (fd L τ e ζ, u) := (continuous_fd L τ e).prodMk continuous_const
  have h1 := (continuous_KK (E := E)).comp h0
  exact continuous_subtype_val.comp h1

theorem continuous_dn (L τ : ℝ) (e u : Dir E) : Continuous fun ζ : E => dn (e : E) (KK (fd L τ e ζ) u : E) := by
  have h2 := continuous_kd L τ e u
  unfold dn
  exact continuous_const.add (continuous_const.inner h2)

variable [MeasurableSpace E] [BorelSpace E]

theorem int_bdd {f : E → ℝ} (cf : Continuous f) {B : ℝ} (hB : ∀ ζ, |f ζ| ≤ B) : Integrable f (stdGaussian E) :=
  (integrable_const B).mono' cf.aestronglyMeasurable (.of_forall hB)

theorem abs_dn (e u : Dir E) : |dn (e : E) u| ≤ 2 := by
  rw [abs_of_nonneg (dn_nonneg (norm_dir e) (norm_dir u))]; exact dn_le (norm_dir e) (norm_dir u)

theorem int_dn (L τ : ℝ) (e u : Dir E) : Integrable (fun ζ => dn (e : E) (KK (fd L τ e ζ) u : E)) (stdGaussian E) :=
  int_bdd (continuous_dn L τ e u) fun ζ => abs_dn e _

theorem int_dn2 (L τ : ℝ) (e u : Dir E) : Integrable (fun ζ => dn (e : E) (KK (fd L τ e ζ) u : E) ^ 2) (stdGaussian E) :=
  int_bdd ((continuous_dn L τ e u).pow 2) (B := 4) fun ζ => by
    have := abs_dn e (KK (fd L τ e ζ) u)
    rw [abs_pow]; have := pow_le_pow_left₀ (abs_nonneg _) this 2; linarith

/-- Away from the unstable point. -/
theorem far_a {g : ℝ} (g0 : 0 < g) {C : ℝ} (C1 : 1 ≤ C) : ∃ h₀, 0 < h₀ ∧ ∀ h, 0 < h → h ≤ h₀ → ∀ L, 4 ≤ L →
    1024 * exp (-(L / 2)) ≤ 1 / 8 → ∀ e u : Dir E, 1 / 32 ≤ up (e : E) u →
    h * ∫ ζ, dn (e : E) (KK (fd L √(g * h) e ζ) u : E) ∂stdGaussian E +
      C * ∫ ζ, dn (e : E) (KK (fd L √(g * h) e ζ) u : E) ^ 2 ∂stdGaussian E ≤ C * dn (e : E) u ^ 2 + h / 2 := by
  set D := (Module.finrank ℝ E : ℝ) with hD
  have D0 : 0 ≤ D := Nat.cast_nonneg _
  set B := 512 * g * D + 1 with hB
  set B' := C * (2 * (512 * g) ^ 2 * (D * (D + 2))) + 1 with hB'
  have B0 : 0 < B := by positivity
  have B0' : 0 < B' := by positivity
  refine ⟨min (1 / (8 * B)) (1 / (8 * B')), by positivity, fun h h0 hh L L4 hL e u hv => ?_⟩
  have k1 : B * h ≤ 1 / 8 := by
    have := hh.trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have k2 : B' * h ≤ 1 / 8 := by
    have := hh.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have t2 : √(g * h) ^ 2 = g * h := sq_sqrt (by positivity)
  set p := dn (e : E) (u : E) with hp
  have p0 : 0 ≤ p := dn_nonneg (norm_dir e) (norm_dir u)
  have p2 : p ≤ 2 := dn_le (norm_dir e) (norm_dir u)
  have pt : ∀ ζ : E, dn (e : E) (KK (fd L √(g * h) e ζ) u : E) ≤ p / 8 + 512 * g * h * ‖ζ‖ ^ 2 := fun ζ => by
    refine (far_mid e u (√(g * h) • ζ) (by linarith) hv).trans ?_
    have h1 : (‖√(g * h) • ζ‖ / L) ^ 2 ≤ g * h * ‖ζ‖ ^ 2 / 16 := by
      rw [div_pow, norm_smul, mul_pow, norm_eq_abs, sq_abs, t2]
      refine div_le_div_of_nonneg_left (by positivity) (by norm_num) (by nlinarith)
    have h2 := mul_le_mul_of_nonneg_right hL p0
    linarith
  have m1 : ∫ ζ, dn (e : E) (KK (fd L √(g * h) e ζ) u : E) ∂stdGaussian E ≤ p / 8 + 512 * g * h * D := by
    have i := (m_norm (E := E)).int.const_mul (512 * g * h)
    refine (integral_mono (int_dn L _ e u) ((integrable_const (p / 8)).add i) pt).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add (integrable_const _) i, integral_const_mul, m_norm.eq]
    simp [hD]
  have m2 : ∫ ζ, dn (e : E) (KK (fd L √(g * h) e ζ) u : E) ^ 2 ∂stdGaussian E ≤
      p ^ 2 / 32 + 2 * (512 * g * h) ^ 2 * (D * (D + 2)) := by
    have i := (m_norm4 (E := E)).int.const_mul (2 * (512 * g * h) ^ 2)
    have pt2 : ∀ ζ : E, dn (e : E) (KK (fd L √(g * h) e ζ) u : E) ^ 2 ≤ p ^ 2 / 32 + 2 * (512 * g * h) ^ 2 * ‖ζ‖ ^ 4 :=
        fun ζ => by
      have := pow_le_pow_left₀ (dn_nonneg (norm_dir e) (norm_dir _)) (pt ζ) 2
      nlinarith [sq_nonneg (p / 8 - 512 * g * h * ‖ζ‖ ^ 2)]
    refine (integral_mono (int_dn2 L _ e u) ((integrable_const (p ^ 2 / 32)).add i) pt2).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add (integrable_const _) i, integral_const_mul, m_norm4.eq]
    simp [hD]
  have m1' := mul_le_mul_of_nonneg_left m1 h0.le
  have m2' := mul_le_mul_of_nonneg_left m2 (by linarith : 0 ≤ C)
  have q1 : h * (512 * g * h * D) ≤ h / 8 := by
    have : 512 * g * D * h ≤ 1 / 8 := by nlinarith
    nlinarith
  have q2 : C * (2 * (512 * g * h) ^ 2 * (D * (D + 2))) ≤ h / 8 := by
    have : C * (2 * (512 * g) ^ 2 * (D * (D + 2))) * h ≤ 1 / 8 := by nlinarith
    calc _ = C * (2 * (512 * g) ^ 2 * (D * (D + 2))) * h * h := by ring
      _ ≤ 1 / 8 * h := by gcongr
      _ = _ := by ring
  have q3 : h * (p / 8) ≤ h / 4 := by nlinarith
  have q4 : 0 ≤ C * p ^ 2 := by positivity
  linarith

/-- Near the unstable point. -/
theorem far_b (hE : 2 ≤ Module.finrank ℝ E) {g : ℝ} (g0 : 0 < g) {C : ℝ} (C1 : 1 ≤ C) : ∃ h₀, 0 < h₀ ∧ ∀ h, 0 < h → h ≤ h₀ →
    ∀ L, 4 ≤ L →
    400 / g * L ^ 2 ≤ exp L → ∀ e u : Dir E, up (e : E) u ≤ 1 / 32 →
    h * ∫ ζ, dn (e : E) (KK (fd L √(g * h) e ζ) u : E) ∂stdGaussian E +
      C * ∫ ζ, dn (e : E) (KK (fd L √(g * h) e ζ) u : E) ^ 2 ∂stdGaussian E ≤ C * dn (e : E) u ^ 2 + h / 2 := by
  set D := (Module.finrank ℝ E : ℝ) with hD
  have D2 : (2 : ℝ) ≤ D := by rw [hD]; exact_mod_cast hE
  set R := 2 * (D * (D + 2)) with hR
  have R0 : 0 < R := by positivity
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ℝ, a₀ = 400 / 128 := ⟨_, rfl⟩
  have a0 : 0 < a₀ := by rw [ha₀]; norm_num
  refine ⟨min (1 / (4 * g * R)) (1 / (8 * a₀ * R)), by positivity, fun h h0 hh L L4 hL e u hv => ?_⟩
  have k1 : g * h * R ≤ 1 / 4 := by
    have := hh.trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have k2 : a₀ * h * R ≤ 1 / 8 := by
    have := hh.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have t2 : √(g * h) ^ 2 = g * h := sq_sqrt (by positivity)
  have L0 : 0 < L := by linarith
  set v := up (e : E) (u : E) with hv'
  have v0 : 0 ≤ v := up_nonneg (norm_dir e) (norm_dir u)
  set V : E → ℝ := fun ζ => up (e : E) (KK (fd L √(g * h) e ζ) u : E) with hV
  have V0 : ∀ ζ, 0 ≤ V ζ := fun ζ => up_nonneg (norm_dir e) (norm_dir _)
  have Vd : ∀ ζ, dn (e : E) (KK (fd L √(g * h) e ζ) u : E) = 2 - V ζ := fun ζ => by
    have := up_add_dn (e : E) (KK (fd L √(g * h) e ζ) u : E); simp only [hV]; linarith
  have iV : Integrable V (stdGaussian E) := by
    have := (integrable_const (2 : ℝ)).sub (int_dn L √(g * h) e u)
    refine this.congr (.of_forall fun ζ => ?_)
    simp only [Pi.sub_apply]; rw [Vd]; ring
  -- one of the two signs
  have one : ∀ ζ : E, ‖ζ‖ ^ 2 ≤ R → 0 ≤ ⟪ζ - ⟪ζ, (e : E)⟫ • (e : E), (u : E)⟫ →
      8 * v + a₀ * h * (‖ζ‖ ^ 2 - ⟪ζ, (e : E)⟫ ^ 2) ≤ V ζ := fun ζ hζ hs => by
    have hn : ‖√(g * h) • ζ‖ ≤ L / 8 := by
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      rw [norm_smul, mul_pow, norm_eq_abs, sq_abs, t2]
      have : g * h * ‖ζ‖ ^ 2 ≤ g * h * R := by gcongr
      nlinarith
    have hs' : 0 ≤ ⟪√(g * h) • ζ - ⟪√(g * h) • ζ, (e : E)⟫ • (e : E), (u : E)⟫ := by
      have : √(g * h) • ζ - ⟪√(g * h) • ζ, (e : E)⟫ • (e : E) = √(g * h) • (ζ - ⟪ζ, (e : E)⟫ • (e : E)) := by
        rw [inner_smul_left, smul_sub, smul_smul]; simp
      rw [this, inner_smul_left]
      exact mul_nonneg (sqrt_nonneg _) hs
    refine le_trans ?_ (far_pole e u (√(g * h) • ζ) L4 hv hn hs')
    have q0 : 0 ≤ ‖ζ‖ ^ 2 - ⟪ζ, (e : E)⟫ ^ 2 := by
      have := abs_real_inner_le_norm ζ (e : E)
      rw [norm_dir, mul_one] at this
      have := pow_le_pow_left₀ (abs_nonneg _) this 2
      rw [sq_abs] at this; linarith
    have q1 : ‖ζ‖ ^ 2 - ⟪ζ, (e : E)⟫ ^ 2 ≤ R := by nlinarith [sq_nonneg ⟪ζ, (e : E)⟫]
    refine le_min ?_ (add_le_add le_rfl ?_)
    · have : a₀ * h * (‖ζ‖ ^ 2 - ⟪ζ, (e : E)⟫ ^ 2) ≤ a₀ * h * R := by gcongr
      linarith
    · have e1 : ‖√(g * h) • ζ‖ ^ 2 - ⟪√(g * h) • ζ, (e : E)⟫ ^ 2 = g * h * (‖ζ‖ ^ 2 - ⟪ζ, (e : E)⟫ ^ 2) := by
        rw [norm_smul, mul_pow, norm_eq_abs, sq_abs, t2, inner_smul_left]
        simp only [conj_trivial]; rw [mul_pow, t2]; ring
      rw [e1, le_div_iff₀ (by positivity)]
      have : 400 * L ^ 2 ≤ g * exp L := by
        have := mul_le_mul_of_nonneg_left hL g0.le
        calc _ = g * (400 / g * L ^ 2) := by field_simp
          _ ≤ _ := this
      calc a₀ * h * (‖ζ‖ ^ 2 - ⟪ζ, (e : E)⟫ ^ 2) * (128 * L ^ 2) = 400 * L ^ 2 * (h * (‖ζ‖ ^ 2 - ⟪ζ, (e : E)⟫ ^ 2)) :=
          by rw [ha₀]; ring
        _ ≤ g * exp L * (h * (‖ζ‖ ^ 2 - ⟪ζ, (e : E)⟫ ^ 2)) := by gcongr
        _ = _ := by ring
  have pt : ∀ ζ : E, (8 * v + a₀ * h * (‖ζ‖ ^ 2 - ⟪ζ, (e : E)⟫ ^ 2)) * (1 - ‖ζ‖ ^ 2 / R) ≤ V ζ + V (-ζ) := fun ζ => by
    have q0 : 0 ≤ ‖ζ‖ ^ 2 - ⟪ζ, (e : E)⟫ ^ 2 := by
      have := abs_real_inner_le_norm ζ (e : E)
      rw [norm_dir, mul_one] at this
      have := pow_le_pow_left₀ (abs_nonneg _) this 2
      rw [sq_abs] at this; linarith
    have q2 : 0 ≤ 8 * v + a₀ * h * (‖ζ‖ ^ 2 - ⟪ζ, (e : E)⟫ ^ 2) := by positivity
    rcases le_total (‖ζ‖ ^ 2) R with hζ | hζ
    · have h1 : (8 * v + a₀ * h * (‖ζ‖ ^ 2 - ⟪ζ, (e : E)⟫ ^ 2)) * (1 - ‖ζ‖ ^ 2 / R) ≤
          8 * v + a₀ * h * (‖ζ‖ ^ 2 - ⟪ζ, (e : E)⟫ ^ 2) := by
        refine mul_le_of_le_one_right q2 ?_
        have : 0 ≤ ‖ζ‖ ^ 2 / R := by positivity
        linarith
      refine h1.trans ?_
      rcases le_total 0 ⟪ζ - ⟪ζ, (e : E)⟫ • (e : E), (u : E)⟫ with hs | hs
      · linarith [one ζ hζ hs, V0 (-ζ)]
      · have := one (-ζ) (by rw [norm_neg]; exact hζ) (by
          have : -ζ - ⟪-ζ, (e : E)⟫ • (e : E) = -(ζ - ⟪ζ, (e : E)⟫ • (e : E)) := by rw [inner_neg_left, neg_smul]; abel
          rw [this, inner_neg_left]; linarith)
        rw [norm_neg, inner_neg_left, neg_sq] at this
        linarith [V0 ζ]
    · have : (8 * v + a₀ * h * (‖ζ‖ ^ 2 - ⟪ζ, (e : E)⟫ ^ 2)) * (1 - ‖ζ‖ ^ 2 / R) ≤ 0 := by
        refine mul_nonpos_of_nonneg_of_nonpos q2 ?_
        rw [sub_nonpos, le_div_iff₀ R0]; linarith
      linarith [V0 ζ, V0 (-ζ)]
  have hs : HasMean (fun ζ : E => (‖ζ‖ ^ 2 - ⟪ζ, (e : E)⟫ ^ 2) * ‖ζ‖ ^ 2) (D * (D + 2) - (D + 2)) := by
    have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
    refine ((m_norm4 (E := E)).sub (m_sqn e)).congr (fun ζ => ?_) rfl
    rw [real_inner_comm]; ring
  have hp : HasMean (fun ζ : E => ‖ζ‖ ^ 2 - ⟪ζ, (e : E)⟫ ^ 2) (D - 1) := by
    refine ((m_norm (E := E)).sub (m_pair (e : E) (e : E))).congr (fun ζ => ?_) ?_
    · rw [real_inner_comm]; ring
    · rw [real_inner_self_eq_norm_sq, norm_dir]; norm_num [hD]
  have hq := (((m_norm (E := E)).mul (-(8 * v / R))).add (hp.mul (a₀ * h))).sub (hs.mul (a₀ * h / R))
  have iVn : Integrable (fun ζ => V (-ζ)) (stdGaussian E) := by
    have : Integrable V ((stdGaussian E).map fun ζ : E => -ζ) := by rw [AvgGauss.map_neg]; exact iV
    exact this.comp_measurable measurable_neg
  have e1 := integral_mono ((integrable_const (8 * v)).add hq.int) (iV.add iVn) (fun ζ => by
    refine le_trans (le_of_eq ?_) (pt ζ)
    simp only [Pi.add_apply]; field_simp; ring)
  simp only [Pi.add_apply] at e1
  rw [integral_add (integrable_const _) hq.int, hq.eq, integral_add iV iVn, AvgGauss.integral_neg] at e1
  simp only [integral_const, probReal_univ, one_smul] at e1
  set m := ∫ ζ, V ζ ∂stdGaussian E with hm
  have e2 : 2 * v + a₀ * h / 4 ≤ m := by
    have r1 : D / R ≤ 1 / 2 := by
      rw [div_le_iff₀ R0, hR]; nlinarith
    have r2 : (D * (D + 2) - (D + 2)) / R ≤ 1 / 2 := by
      rw [div_le_iff₀ R0, hR]; nlinarith
    have r3 : 8 * v * (D / R) ≤ 8 * v * (1 / 2) := by gcongr
    have r4 : a₀ * h * ((D * (D + 2) - (D + 2)) / R) ≤ a₀ * h * (1 / 2) := by gcongr
    have r5 : a₀ * h * 1 ≤ a₀ * h * (D - 1) := by gcongr; linarith
    have r6 : -(8 * v / R) * D = -(8 * v * (D / R)) := by ring
    have r7 : a₀ * h / R * (D * (D + 2) - (D + 2)) = a₀ * h * ((D * (D + 2) - (D + 2)) / R) := by ring
    rw [← hD, r6, r7] at e1
    linarith
  -- the two integrals in terms of `V`
  have f1 : ∫ ζ, dn (e : E) (KK (fd L √(g * h) e ζ) u : E) ∂stdGaussian E = 2 - m := by
    simp only [Vd]; rw [integral_sub (integrable_const _) iV]; simp [hm]
  have f2 : ∫ ζ, dn (e : E) (KK (fd L √(g * h) e ζ) u : E) ^ 2 ∂stdGaussian E ≤ 4 - 2 * m := by
    have : ∀ ζ, dn (e : E) (KK (fd L √(g * h) e ζ) u : E) ^ 2 ≤ 4 - 2 * V ζ := fun ζ => by
      have := up_le (norm_dir e) (norm_dir (KK (fd L √(g * h) e ζ) u))
      rw [Vd]; nlinarith [V0 ζ]
    refine (integral_mono (int_dn2 L _ e u) ((integrable_const (4 : ℝ)).sub (iV.const_mul 2)) this).trans ?_
    simp only [Pi.sub_apply]
    rw [integral_sub (integrable_const _) (iV.const_mul 2), integral_const_mul]; simp [hm]
  have hd : dn (e : E) (u : E) = 2 - v := by have := up_add_dn (e : E) (u : E); linarith
  have m0 : 0 ≤ m := integral_nonneg V0
  rw [f1, hd]
  have := mul_le_mul_of_nonneg_left f2 (by linarith : 0 ≤ C)
  have f3 : C * (4 * v + a₀ * h / 2) ≤ C * (2 * m) := by gcongr; linarith
  have f4 : 1 * (a₀ * h / 2) ≤ C * (a₀ * h / 2) := by gcongr
  have f5 : h * (2 - m) ≤ 2 * h := by nlinarith
  have f6 : 0 ≤ C * v ^ 2 := by positivity
  have f7 : 3 / 2 * h ≤ a₀ * h / 2 := by rw [ha₀]; linarith
  nlinarith

/-- **A strong field.** -/
theorem far (hE : 2 ≤ Module.finrank ℝ E) {g : ℝ} (g0 : 0 < g) : ∃ L₁, 4 ≤ L₁ ∧ ∀ C : ℝ, 1 ≤ C → ∃ h₀, 0 < h₀ ∧
    ∀ h, 0 < h → h ≤ h₀ → ∀ L, L₁ ≤ L → ∀ e u : Dir E,
    h * ∫ ζ, dn (e : E) (KK (fd L √(g * h) e ζ) u : E) ∂stdGaussian E +
      C * ∫ ζ, dn (e : E) (KK (fd L √(g * h) e ζ) u : E) ^ 2 ∂stdGaussian E ≤ C * dn (e : E) u ^ 2 + h / 2 := by
  have t1 : Filter.Tendsto (fun L : ℝ => 1024 * exp (-(L / 2))) Filter.atTop (nhds (1024 * 0)) := by
    refine (tendsto_exp_atBot.comp ?_).const_mul _
    exact Filter.tendsto_neg_atTop_atBot.comp (Filter.tendsto_id.atTop_div_const (by norm_num))
  have t2 := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).const_mul (400 / g)
  rw [mul_zero] at t1 t2
  obtain ⟨L₁, h1⟩ := Filter.eventually_atTop.mp ((t1.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))).and
    ((t2.eventually (ge_mem_nhds one_pos)).and (Filter.eventually_ge_atTop 4)))
  refine ⟨max L₁ 4, le_max_right _ _, fun C C1 => ?_⟩
  obtain ⟨ha, ha0, Ha⟩ := far_a (E := E) g0 C1
  obtain ⟨hb, hb0, Hb⟩ := far_b hE g0 C1
  refine ⟨min ha hb, lt_min ha0 hb0, fun h h0 hh L hL e u => ?_⟩
  obtain ⟨l1, l2, l3⟩ := h1 L ((le_max_left _ _).trans hL)
  rcases le_total (1 / 32) (up (e : E) (u : E)) with hv | hv
  · exact Ha h h0 (hh.trans (min_le_left _ _)) L l3 l1 e u hv
  · refine Hb h h0 (hh.trans (min_le_right _ _)) L l3 ?_ e u hv
    have := mul_le_mul_of_nonneg_right l2 (exp_pos L).le
    rwa [one_mul, mul_assoc, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one] at this

end RTS.FinDFar
