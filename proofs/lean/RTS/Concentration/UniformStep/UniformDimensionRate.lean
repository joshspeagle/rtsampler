import RTS.Concentration.UniformStep.UniformLyapunovGlue

/-!
# Concentration at rate `1/D`, uniformly in the step (`thm:uniform`(ii))

`dimension_rate`: at fixed frictions there are `h₀` and `D₀` such that every stationary law of the noisy ray tracer with
`h ≤ h₀` and `D ≥ D₀` satisfies `E |(R, Q) - z*|^{2k} ≤ C_k / D^k`, where `z*` is the fixed point of the limit map and
`C_k` depends only on `k` and the frictions. -/

open MeasureTheory Measure Real ProbabilityTheory Set
open scoped RealInnerProductSpace

namespace RTS.DstarTheorem

open Sampler NoisyStep DstarNear StepMoments DstarState DstarFlow DstarQuad DstarFarDrift DstarGlue

/-- Powers of the quadratic form are controlled by the exponential function `f`. -/
theorem qf_growth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {θ C₂ l₀ h R₀ : ℝ} (θ0 : 0 ≤ θ) (θ1 : θ ≤ 1 / 2)
    (hC : 0 ≤ C₂) (hl : 0 ≤ l₀) (h0 : 0 ≤ h) (h1 : h ≤ 1) (hR : |R₀| ≤ 2) (k : ℕ) (s : E × Dir E) :
    qf θ ((obs s).1 - R₀) (obs s).2 ^ (k + 1) ≤
      2 ^ (k + 1) * (((4 * (k + 1)).factorial : ℝ) * exp (l₀ + 3) * 2) * ff C₂ l₀ h s := by
  have q0 := qf_nonneg θ0 θ1 ((obs s).1 - R₀) (obs s).2
  have y0 := yp_nonneg C₂ l₀ h s
  obtain ⟨y, hy⟩ : ∃ y, y = yp C₂ l₀ h s := ⟨_, rfl⟩
  have x0 := norm_nonneg s.1
  have hx : ‖s.1‖ ≤ y + l₀ + 1 := by
    have a1 := (mid_norm h0 s.1 s.2).1
    have a2 := LL_ge hC (mid h s.1 s.2) s.2
    have a4 : DstarRadial.LL C₂ (mid h s.1 s.2) s.2 - l₀ ≤ yp C₂ l₀ h s := le_max_left _ _
    rw [hy]; linarith
  rw [← hy] at y0
  have hq : qf θ ((obs s).1 - R₀) (obs s).2 ≤ 2 * (y + (l₀ + 3)) ^ 4 := by
    refine (qf_le θ0 θ1 _ _).trans ?_
    have e1 : (obs s).1 = ‖s.1‖ ^ 2 := rfl
    have hQ := obs_le s
    rw [e1] at hQ ⊢
    generalize (obs s).2 = Q at *
    generalize ‖s.1‖ = x at *
    obtain ⟨r1, r2⟩ := abs_le.mp hR
    have b1 : (x ^ 2 - R₀) ^ 2 ≤ (x ^ 2 + 2) ^ 2 := by
      rw [← sq_abs]; refine pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨?_, ?_⟩) 2 <;> nlinarith
    have b2 : (x ^ 2 + 3) ^ 2 ≤ ((y + (l₀ + 3)) ^ 2) ^ 2 := by
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      have : (x + 2) ^ 2 ≤ (y + (l₀ + 3)) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      nlinarith
    have e2 : (y + (l₀ + 3)) ^ 4 = ((y + (l₀ + 3)) ^ 2) ^ 2 := by ring
    rw [e2]; nlinarith
  have z0 : 0 ≤ y + (l₀ + 3) := by linarith
  have fac := pow_div_factorial_le_exp (y + (l₀ + 3)) z0 (4 * (k + 1))
  rw [div_le_iff₀ (by positivity)] at fac
  have ey : exp y ≤ 2 * ff C₂ l₀ h s := by
    rw [ff, ← hy, cosh_eq]; linarith [exp_pos (-y)]
  calc qf θ ((obs s).1 - R₀) (obs s).2 ^ (k + 1) ≤ (2 * (y + (l₀ + 3)) ^ 4) ^ (k + 1) := pow_le_pow_left₀ q0 hq _
    _ = 2 ^ (k + 1) * (y + (l₀ + 3)) ^ (4 * (k + 1)) := by rw [mul_pow, ← pow_mul]
    _ ≤ 2 ^ (k + 1) * (exp (y + (l₀ + 3)) * ((4 * (k + 1)).factorial : ℝ)) := by gcongr
    _ = 2 ^ (k + 1) * (((4 * (k + 1)).factorial : ℝ) * exp (l₀ + 3)) * exp y := by rw [exp_add]; ring
    _ ≤ 2 ^ (k + 1) * (((4 * (k + 1)).factorial : ℝ) * exp (l₀ + 3)) * (2 * ff C₂ l₀ h s) := by gcongr
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
/-- `thm:uniform`(ii) for even integer powers. -/
theorem dimension_rate {γn Γ : ℝ} (hγ : 0 < γn) (hΓ : 0 ≤ Γ) : ∃ (h₀ D₀ C₀ : ℝ) (Rs : ℝ → ℝ), 0 < h₀ ∧ h₀ ≤ 1 ∧ 0 ≤ C₀ ∧
    (∀ h, 0 < h → h ≤ h₀ → |Rs h - 1| ≤ C₀ * h ∧ ∀ σ T, σ ^ 2 * h = 2 * γn → Fl h σ T (Rs h, 0) = (Rs h, 0)) ∧
    ∀ k : ℕ, ∃ Ck, 0 ≤ Ck ∧ ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E] (h σ d κ ν : ℝ), Reg E γn Γ h σ d κ ν → h ≤ h₀ → D₀ ≤ d ^ 2 →
      ∀ μ : Measure (E × Dir E), IsProbabilityMeasure μ → Stationary h σ d κ ν μ →
        ∫⁻ s, ENNReal.ofReal ((((obs s).1 - Rs h) ^ 2 + (obs s).2 ^ 2) ^ (k + 1)) ∂μ ≤
          ENNReal.ofReal (Ck / (d ^ 2) ^ (k + 1)) := by
  obtain ⟨r, c, h₁, C, Rs, r0, r1, c0, h10, h11, ch, C0, Cr, HR, HL⟩ := DstarLocal.local_pow hγ hΓ
  obtain ⟨C₂, l₀, M₂, α, K, C20, hl, α0, K0, α4, HO⟩ := outer_drift hγ hΓ
  have e0 : 0 < ep γn Γ := ep_pos hγ
  obtain ⟨θ0, θ1, -⟩ := th_spec (Γ := Γ) hγ
  generalize th γn Γ = θ at *
  generalize ep γn Γ = e at *
  obtain ⟨q₃, hq3⟩ : ∃ q₃, q₃ = r ^ 2 / 16 := ⟨_, rfl⟩
  have q30 : 0 < q₃ := by rw [hq3]; positivity
  obtain ⟨c₈, h₂, D₀, c80, h20, h21, HO⟩ := HO C (3 / 5 * q₃) C0 (by positivity)
  obtain ⟨h₀, hh0⟩ : ∃ h₀, h₀ = min h₁ (min h₂ (r / (2 * (C + 1)))) := ⟨_, rfl⟩
  have b1 : h₀ ≤ h₁ := by rw [hh0]; exact min_le_left _ _
  have b2 : h₀ ≤ h₂ := by rw [hh0]; exact (min_le_right _ _).trans (min_le_left _ _)
  have b3 : C * h₀ ≤ r / 2 := by
    have : h₀ ≤ r / (2 * (C + 1)) := by rw [hh0]; exact (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    have h00 : 0 ≤ h₀ := by rw [hh0]; positivity
    nlinarith
  refine ⟨h₀, D₀, C, Rs, by rw [hh0]; positivity, b1.trans h11, C0, fun h h0 hh => HR h h0 (hh.trans b1), fun k => ?_⟩
  obtain ⟨Cl, Cl0, HL⟩ := HL k
  obtain ⟨K₁, hK1⟩ : ∃ K₁, K₁ = 5 / 4 / q₃ ^ (k + 1) := ⟨_, rfl⟩
  have K10 : 0 < K₁ := by rw [hK1]; positivity
  have K1q : K₁ * q₃ ^ (k + 1) = 5 / 4 := by rw [hK1]; field_simp
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = 2 ^ (k + 1) * (((4 * (k + 1)).factorial : ℝ) * exp (l₀ + 3) * 2) := ⟨_, rfl⟩
  have G0 : 0 < G := by rw [hG]; positivity
  obtain ⟨A, hA⟩ : ∃ A, A = 1 / (c * K₁) + G / c₈ := ⟨_, rfl⟩
  have A1 : 1 ≤ A * (c * K₁) := by
    rw [hA, add_mul, one_div_mul_cancel (by positivity)]; linarith [(by positivity : 0 ≤ G / c₈ * (c * K₁))]
  have A2 : G ≤ A * c₈ := by
    rw [hA, add_mul, div_mul_cancel₀ _ c80.ne']; linarith [(by positivity : 0 ≤ 1 / (c * K₁) * c₈)]
  have A0 : 0 < A := by rw [hA]; positivity
  refine ⟨4 ^ (k + 1) * (A * (K₁ * Cl)), by positivity, ?_⟩
  intro E _ _ _ _ _ h σ d κ ν P hh hD μ hμ St
  have h0 := P.par.h0
  have h1 : h ≤ 1 := (hh.trans b1).trans h11
  have hR0 := (HR h h0 (hh.trans b1)).1
  have hRr : |Rs h - 1| ≤ r / 2 := hR0.trans ((mul_le_mul_of_nonneg_left hh C0).trans b3)
  have hR2 : |Rs h| ≤ 2 := by obtain ⟨x, y⟩ := abs_le.mp hRr; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have D0 : 0 < d ^ 2 := by linarith [P.d16]
  obtain ⟨q, hq⟩ : ∃ q : E × Dir E → ℝ, q = fun s => qf θ ((obs s).1 - Rs h) (obs s).2 := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : E × Dir E → ℝ, U = UU e M₂ C₂ l₀ α K h := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : E × Dir E → ℝ, f = ff C₂ l₀ h := ⟨_, rfl⟩
  have mq : Measurable q := by
    have := measurable_obs (E := E); rw [hq]; unfold qf; fun_prop
  have mU : Measurable U := by rw [hU]; exact measurable_UU _ _ _ _ _ _ _
  have mf : Measurable f := by rw [hf]; exact measurable_ff _ _ _
  have q0 : ∀ s, 0 ≤ q s := fun s => by rw [hq]; exact qf_nonneg θ0.le θ1 _ _
  have qg : ∀ s, q s ^ (k + 1) ≤ G * f s := fun s => by
    rw [hq, hf, hG]; exact qf_growth θ0.le θ1 C20 (by linarith) h0.le h1 hR2 k s
  have U3 : ∀ s, 3 / 4 ≤ U s := fun s => by rw [hU]; exact UU_ge e0.le α0.le K0.le α4 s
  have U5 : ∀ s, f s = 1 → U s ≤ 5 / 4 := fun s hs => by rw [hU]; rw [hf] at hs; exact UU_le e0.le α0.le α4 hs
  have f1 : ∀ s, 1 ≤ f s := fun s => by rw [hf]; exact ff_ge _ _ _ s
  -- the glued function and its dissipation
  classical
  obtain ⟨W, hW⟩ : ∃ W : E × Dir E → ℝ, W = fun s => if q s ≤ q₃ then min (K₁ * q s ^ (k + 1)) (U s) else U s := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : E × Dir E → ℝ, a = fun s => if q s ≤ q₃ ∧ K₁ * q s ^ (k + 1) ≤ U s then c * (K₁ * q s ^ (k + 1))
    else c₈ * f s := ⟨_, rfl⟩
  have mp : Measurable fun s => K₁ * q s ^ (k + 1) := (mq.pow_const _).const_mul _
  have mW : Measurable W := by
    rw [hW]; exact Measurable.ite (measurableSet_le mq measurable_const) (mp.min mU) mU
  have ma : Measurable a := by
    rw [ha]
    exact Measurable.ite ((measurableSet_le mq measurable_const).inter (measurableSet_le mp mU))
        (mp.const_mul c) (mf.const_mul c₈)
  have p0 : ∀ s, 0 ≤ K₁ * q s ^ (k + 1) := fun s => mul_nonneg K10.le (pow_nonneg (q0 s) _)
  have W0 : ∀ s, 0 ≤ W s := fun s => by
    have := U3 s
    rw [hW]; simp only; split_ifs
    · exact le_min (p0 s) (by linarith)
    · linarith
  have WU : ∀ s, W s ≤ U s := fun s => by
    rw [hW]; simp only; split_ifs
    · exact min_le_right _ _
    · exact le_rfl
  have WK : ∀ s, f s = 1 → W s ≤ K₁ * q s ^ (k + 1) := fun s hs => by
    rw [hW]; simp only; split_ifs with H
    · exact min_le_left _ _
    · refine (U5 s hs).trans ?_
      rw [← K1q]; gcongr; exact (not_le.mp H).le
  have a0 : ∀ s, 0 ≤ a s := fun s => by
    rw [ha]; simp only; split_ifs
    · exact mul_nonneg c0.le (p0 s)
    · have := f1 s; positivity
  have qa : ∀ s, q s ^ (k + 1) ≤ A * a s := fun s => by
    rw [ha]; simp only; split_ifs
    · have := mul_le_mul_of_nonneg_right A1 (pow_nonneg (q0 s) (k + 1)); linarith
    · have := mul_le_mul_of_nonneg_right A2 (by linarith [f1 s] : 0 ≤ f s); linarith [qg s]
  have mstep : ∀ s : E × Dir E, Measurable fun ω : E × E => step h σ d κ ν s ω :=
    fun s => measurable_step.comp measurable_prodMk_left
  have OD : ∀ s : E × Dir E, Integrable (fun ω => U (step h σ d κ ν s ω)) (NL E) ∧ (3 / 5 * q₃ ≤ q s →
      ∫ ω, U (step h σ d κ ν s ω) ∂NL E + h * (c₈ * f s) ≤ U s) := fun s => by
    rw [hU, hq, hf]; exact HO E h σ d κ ν P (hh.trans b2) hD (Rs h) hR0 s
  have iW : ∀ s : E × Dir E, Integrable (fun ω => W (step h σ d κ ν s ω)) (NL E) := fun s => by
    refine (OD s).1.mono' (mW.comp (mstep s)).aestronglyMeasurable (.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (W0 _)]; exact WU _
  have H : ∀ s : E × Dir E, ∫ ω, W (step h σ d κ ν s ω) ∂NL E + h * a s ≤ W s + K₁ * Cl * (h / (d ^ 2) ^ (k + 1)) := fun s => by
    have hc : 0 ≤ K₁ * Cl * (h / (d ^ 2) ^ (k + 1)) := by positivity
    by_cases hs : q s ≤ q₃ ∧ K₁ * q s ^ (k + 1) ≤ U s
    · -- near the fixed point
      have eW : W s = K₁ * q s ^ (k + 1) := by rw [hW]; simp only; rw [if_pos hs.1, min_eq_left hs.2]
      have ea : a s = c * (K₁ * q s ^ (k + 1)) := by rw [ha]; simp only; rw [if_pos hs]
      have hs1 := hs.1
      have qe : q s = qf θ ((obs s).1 - Rs h) (obs s).2 := by rw [hq]
      have x1 := qf_ge θ0.le θ1 ((obs s).1 - Rs h) (obs s).2
      rw [← qe] at x1
      have x2 : ((obs s).1 - Rs h) ^ 2 + (obs s).2 ^ 2 ≤ (r / 2) ^ 2 := by rw [hq3] at hs1; linarith
      have x3 : |(obs s).1 - Rs h| ≤ r / 2 := abs_le_of_sq_le_sq (by linarith [sq_nonneg (obs s).2]) (by positivity)
      have x4 : |(obs s).2| ≤ r / 2 := abs_le_of_sq_le_sq (by linarith [sq_nonneg ((obs s).1 - Rs h)]) (by positivity)
      have x5 : |(obs s).1 - 1| ≤ r := by
        have := abs_sub_le (obs s).1 (Rs h) 1; linarith
      have L := HL E h σ d κ ν P (hh.trans b1) s x5 (x4.trans (by linarith))
      have nX : ‖s.1‖ ≤ 3 / 2 := by
        refine abs_le_of_sq_le_sq' ?_ (by norm_num) |>.2
        have : (obs s).1 = ‖s.1‖ ^ 2 := rfl
        rw [← this]; have := (abs_le.mp x5).2; norm_num; linarith
      have fs : ∀ ω, f (step h σ d κ ν s ω) = 1 := fun ω => by
        have y1 := DstarCore.step_norm (σ := σ) (d := d) (κ := κ) (ν := ν) h0.le s ω
        have y2 := norm_sub_norm_le (step h σ d κ ν s ω).1 s.1
        have y3 := (mid_norm h0.le (step h σ d κ ν s ω).1 (step h σ d κ ν s ω).2).2
        have y4 := LL_le C20 (mid h (step h σ d κ ν s ω).1 (step h σ d κ ν s ω).2) (step h σ d κ ν s ω).2
        have : yp C₂ l₀ h (step h σ d κ ν s ω) = 0 := max_eq_right (by linarith)
        rw [hf, ff, this, cosh_zero]
      have iq : Integrable (fun ω => q (step h σ d κ ν s ω) ^ (k + 1)) (NL E) := by
        refine integrable_bdd ((mq.pow_const _).comp (mstep s)) ⟨G, fun ω => ?_⟩
        rw [abs_of_nonneg (pow_nonneg (q0 _) _)]
        have := qg (step h σ d κ ν s ω); rwa [fs, mul_one] at this
      have L' : ∫ ω, q (step h σ d κ ν s ω) ^ (k + 1) ∂NL E ≤ (1 - c * h) * q s ^ (k + 1) + Cl * (h / (d ^ 2) ^ (k + 1)) := by
        rw [hq]; exact L
      have M : ∫ ω, W (step h σ d κ ν s ω) ∂NL E ≤ K₁ * ∫ ω, q (step h σ d κ ν s ω) ^ (k + 1) ∂NL E := by
        rw [← integral_const_mul]
        exact integral_mono (iW s) (iq.const_mul _) fun ω => WK _ (fs ω)
      have := mul_le_mul_of_nonneg_left L' K10.le
      rw [eW, ea]; linarith
    · -- away from the fixed point
      have ea : a s = c₈ * f s := by rw [ha]; simp only; rw [if_neg hs]
      have big : 3 / 5 * q₃ ≤ q s ∧ W s = U s := by
        by_cases H : q s ≤ q₃
        · have H2 : U s < K₁ * q s ^ (k + 1) := by by_contra H3; exact hs ⟨H, not_lt.mp H3⟩
          refine ⟨?_, by rw [hW]; simp only; rw [if_pos H, min_eq_right H2.le]⟩
          by_contra H4
          have z1 : q s ^ (k + 1) ≤ (3 / 5 * q₃) ^ (k + 1) := pow_le_pow_left₀ (q0 s) (not_le.mp H4).le _
          have z2 : (3 / 5 : ℝ) ^ (k + 1) ≤ 3 / 5 := pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
          have z3 : K₁ * q s ^ (k + 1) ≤ 3 / 4 := by
            calc K₁ * q s ^ (k + 1) ≤ K₁ * (3 / 5 * q₃) ^ (k + 1) := by gcongr
              _ = (3 / 5) ^ (k + 1) * (K₁ * q₃ ^ (k + 1)) := by rw [mul_pow]; ring
              _ ≤ 3 / 5 * (K₁ * q₃ ^ (k + 1)) := by gcongr
              _ = 3 / 4 := by rw [K1q]; norm_num
          linarith [U3 s]
        · exact ⟨by linarith [not_le.mp H], by rw [hW]; simp only; rw [if_neg H]⟩
      have M : ∫ ω, W (step h σ d κ ν s ω) ∂NL E ≤ ∫ ω, U (step h σ d κ ν s ω) ∂NL E :=
        integral_mono (iW s) (OD s).1 fun ω => WU _
      have := (OD s).2 big.1
      rw [ea, big.2]; linarith
  have fin := stat_le (μ := μ) (P := NL E) (st := fun s ω => step h σ d κ ν s ω) measurable_step St mW W0 (ma.const_mul h)
    (fun s => mul_nonneg h0.le (a0 s)) (by positivity) iW H
  have pt : ∀ s : E × Dir E, (((obs s).1 - Rs h) ^ 2 + (obs s).2 ^ 2) ^ (k + 1) ≤ 4 ^ (k + 1) * (A / h) * (h * a s) := fun s => by
    have x1 := qf_ge θ0.le θ1 ((obs s).1 - Rs h) (obs s).2
    have x2 : ((obs s).1 - Rs h) ^ 2 + (obs s).2 ^ 2 ≤ 4 * q s := by rw [hq]; linarith
    calc (((obs s).1 - Rs h) ^ 2 + (obs s).2 ^ 2) ^ (k + 1) ≤ (4 * q s) ^ (k + 1) := pow_le_pow_left₀ (by positivity) x2 _
      _ = 4 ^ (k + 1) * q s ^ (k + 1) := mul_pow _ _ _
      _ ≤ 4 ^ (k + 1) * (A * a s) := by gcongr; exact qa s
      _ = _ := by field_simp
  calc ∫⁻ s, ENNReal.ofReal ((((obs s).1 - Rs h) ^ 2 + (obs s).2 ^ 2) ^ (k + 1)) ∂μ ≤
        ∫⁻ s, ENNReal.ofReal (4 ^ (k + 1) * (A / h)) * ENNReal.ofReal (h * a s) ∂μ := by
        refine lintegral_mono fun s => ?_
        rw [← ENNReal.ofReal_mul (by positivity)]; exact ENNReal.ofReal_le_ofReal (pt s)
    _ = ENNReal.ofReal (4 ^ (k + 1) * (A / h)) * ∫⁻ s, ENNReal.ofReal (h * a s) ∂μ :=
        lintegral_const_mul _ (ma.const_mul h).ennreal_ofReal
    _ ≤ ENNReal.ofReal (4 ^ (k + 1) * (A / h)) * ENNReal.ofReal (K₁ * Cl * (h / (d ^ 2) ^ (k + 1))) := by gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp

end RTS.DstarTheorem
