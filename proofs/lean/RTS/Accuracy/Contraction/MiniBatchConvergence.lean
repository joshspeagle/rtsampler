import RTS.Accuracy.Contraction.MiniBatchMixing

/-!
# The stationary law of the mini-batch chain and the convergence to it (paper: `thm:contraction`)

`mixing2`: the damping does not depend on the position, and the mean square of the twisted distance contracts. `mixing1`: the damping
depends on the position, and the weighted distance contracts. Both give a unique stationary law, a bound of its second moment, and a
coupling of the law after `n` steps with the stationary law whose cost decreases geometrically.
-/

open Finset Real MeasureTheory Measure ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.RateLaw

open RateForm RateTarget RatePair RateEnergy RateKernel RateDrift RateTransport RateStationary RateMixing ChainStep RandomStep

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {ι : Type*} [Fintype ι] [Nonempty ι] {β : Type*} [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
  {e : OrthonormalBasis ι ℝ E} {κ : ι → ℝ} {c σ h κ₀ κ₁ m M χ L ℓ : ℝ} {n : β → E → E} {K : β → E → E →L[ℝ] E} {s : E → E}
  {ν : Measure β} [IsProbabilityMeasure ν] {x₀ : E} {V₀ : ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nonempty ι] in
theorem Vr_nonneg (P : Par c (h * (1 + c) / 2) κ₀ κ₁ κ) (z : E × E) : 0 ≤ Vr e κ c h κ₁ x₀ z := MM_nonneg P _ _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nonempty ι] in
theorem Vr_cont : Continuous (Vr e κ c h κ₁ x₀) := by unfold Vr MM mu mid; fun_prop

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup E] in
theorem CV_nonneg (P : Par c (h * (1 + c) / 2) κ₀ κ₁ κ) (hV : 0 ≤ V₀) {D : ℝ} (hD : 0 ≤ D) : 0 ≤ CV c σ h κ₁ V₀ D := by
  have g := P.gap
  unfold CV; positivity

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem κ1_nonneg {θ : ℝ} (P : Par c θ κ₀ κ₁ κ) : 0 ≤ κ₁ := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact P.κ0.trans ((P.lo i).trans (P.hi i))

/-- The mean cost of the coupling with a fixed state. -/
theorem cost_at (P : Par c (h * (1 + c) / 2) κ₀ κ₁ κ) {μs : Measure (E × E)} [IsProbabilityMeasure μs] {B : ℝ} (B0 : 0 ≤ B)
    (mom : ∫⁻ w, ENNReal.ofReal (Vr e κ c h κ₁ x₀ w) ∂μs ≤ ENNReal.ofReal B) (z : E × E) :
    ∫⁻ w, ENNReal.ofReal (NZ e κ c h κ₁ (w, z)) ∂μs ≤ ENNReal.ofReal (2 * B + 2 * Vr e κ c h κ₁ x₀ z) := by
  have vz := Vr_nonneg (e := e) (x₀ := x₀) P z
  have k1 : ∀ w, ENNReal.ofReal (NZ e κ c h κ₁ (w, z)) ≤ 2 * ENNReal.ofReal (Vr e κ c h κ₁ x₀ w) + ENNReal.ofReal (2 * Vr e κ c h κ₁ x₀ z) := fun w => by
    have a := Vr_nonneg (e := e) (x₀ := x₀) P w
    have : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
    rw [this, ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (Vr_two P x₀ (w, z))
  have e2 : ENNReal.ofReal (2 * B) = 2 * ENNReal.ofReal B := by rw [ENNReal.ofReal_mul zero_le_two]; simp
  refine (lintegral_mono k1).trans ?_
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one, lintegral_const_mul _ Vr_cont.measurable.ennreal_ofReal,
    ENNReal.ofReal_add (by positivity) (by positivity), e2]
  gcongr

/-- The weighted distance controls the distance of the states. -/
theorem GW_dist {A : ℝ} (A0 : 0 < A) (hA : ∀ p : (E × E) × (E × E), ‖p.1 - p.2‖ ^ 2 ≤ A * NZ e κ c h κ₁ p) {G : (E × E) × (E × E) → ℝ}
    (ge : ∀ p, √(NZ e κ c h κ₁ p) ≤ G p) {ε : ℝ} (ε0 : 0 < ε) (p : (E × E) × (E × E)) :
    ‖p.1 - p.2‖ₑ ≤ ENNReal.ofReal ε + ENNReal.ofReal √A * ENNReal.ofReal (G p) := by
  have g0 : 0 ≤ G p := (sqrt_nonneg _).trans (ge p)
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (sqrt_nonneg _), ← ENNReal.ofReal_add ε0.le (mul_nonneg (sqrt_nonneg _) g0)]
  refine ENNReal.ofReal_le_ofReal ?_
  have a : ‖p.1 - p.2‖ ≤ √A * √(NZ e κ c h κ₁ p) := by
    rw [← Real.sqrt_mul A0.le]; exact Real.le_sqrt_of_sq_le (hA p)
  have b := mul_le_mul_of_nonneg_left (ge p) (sqrt_nonneg A)
  linarith

/-- The weighted distance grows at most like the square of the distances to the mode. -/
theorem GW_le (P : Par c (h * (1 + c) / 2) κ₀ κ₁ κ) (U : E → ℝ) (ϑ : ℝ) (w z : E × E) : ENNReal.ofReal (GW e κ c h κ₁ U ϑ (w, z)) ≤
    ENNReal.ofReal (Vr e κ c h κ₁ x₀ w + 1) * ENNReal.ofReal √((2 + 2 * Vr e κ c h κ₁ x₀ z) * exp (ϑ * En U (kc c) h z)) := by
  have a := Vr_nonneg (e := e) (x₀ := x₀) P w
  have b := Vr_nonneg (e := e) (x₀ := x₀) P z
  rw [← ENNReal.ofReal_mul (by linarith)]
  refine ENNReal.ofReal_le_ofReal ?_
  have k1 : NZ e κ c h κ₁ (w, z) ≤ (Vr e κ c h κ₁ x₀ w + 1) ^ 2 * (2 + 2 * Vr e κ c h κ₁ x₀ z) := by
    have := Vr_two (e := e) P x₀ (w, z)
    nlinarith [mul_nonneg a b, mul_nonneg a a, mul_nonneg (mul_nonneg a a) b]
  calc GW e κ c h κ₁ U ϑ (w, z) ≤ √((Vr e κ c h κ₁ x₀ w + 1) ^ 2 * ((2 + 2 * Vr e κ c h κ₁ x₀ z) * exp (ϑ * En U (kc c) h z))) := by
        refine Real.sqrt_le_sqrt ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right k1 (exp_pos _).le
    _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]

/-- **Mixing when the damping does not depend on the position.** -/
theorem mixing2 (P : Par c (h * (1 + c) / 2) κ₀ κ₁ κ) (N : Dmp (fun b => ν.real {b}) e κ n K χ 0 ℓ) (T : Tgt s m M)
    (H : Cond c (h * (1 + c) / 2) h κ₁ m M χ ℓ) (cn : ∀ b, Continuous (n b)) (cK : ∀ b, Continuous (K b)) (h0 : s x₀ = 0)
    (hV : ∑ b, ν.real {b} * ‖n b x₀‖ ^ 2 ≤ V₀) :
    ∃ μs : Measure (E × E), IsProbabilityMeasure μs ∧ rk (ν.prod (stdGaussian E)) (Fs s n K h c σ) ∘ₘ μs = μs ∧
      ∫⁻ w, ENNReal.ofReal (Vr e κ c h κ₁ x₀ w) ∂μs ≤
        ENNReal.ofReal (CV c σ h κ₁ V₀ (Module.finrank ℝ E) / lam c (h * (1 + c) / 2) h κ₀ m) ∧
      (∀ μ' : Measure (E × E), IsProbabilityMeasure μ' → rk (ν.prod (stdGaussian E)) (Fs s n K h c σ) ∘ₘ μ' = μ' → μ' = μs) ∧
      ∀ z k, ∃ Q ∈ Cpl μs ((rk (ν.prod (stdGaussian E)) (Fs s n K h c σ) ^ k) z), ∫⁻ p, ENNReal.ofReal (NZ e κ c h κ₁ p) ∂Q ≤
        ENNReal.ofReal ((1 - lam c (h * (1 + c) / 2) h κ₀ m) ^ k *
          (2 * (CV c σ h κ₁ V₀ (Module.finrank ℝ E) / lam c (h * (1 + c) / 2) h κ₀ m) + 2 * Vr e κ c h κ₁ x₀ z)) := by
  obtain ⟨l0, -, l1⟩ := lam_mem P H T.m0 T.mM
  have V00 : 0 ≤ V₀ := le_trans (sum_nonneg fun b _ => by positivity) hV
  have C0 := CV_nonneg (σ := σ) P V00 (Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E))
  have mF : Measurable (Fs s n K h c σ) := Fs_meas T.cont cn cK
  have cF : ∀ ω, Continuous fun z => Fs s n K h c σ (z, ω) := fun ω =>
    (Fs_cont T.cont cn cK ω.1).comp (continuous_id.prodMk continuous_const)
  have mG : Measurable fun p : (E × E) × (E × E) => ENNReal.ofReal (NZ e κ c h κ₁ p) := NZ_cont.measurable.ennreal_ofReal
  obtain ⟨A, A0, hA⟩ := dist_all (e := e) P (κ1_nonneg P) H.h0
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = lam c (h * (1 + c) / 2) h κ₀ m := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = CV c σ h κ₁ V₀ (Module.finrank ℝ E) := ⟨_, rfl⟩
  have G2 := contr2 (σ := σ) P N T H cn cK
  have dr := drift (σ := σ) P N T H cn cK h0 hV
  rw [← hC] at C0 dr ⊢
  rw [← hΛ] at l0 l1 G2 dr ⊢
  obtain ⟨μs, pμ, inv, mom, uni, -⟩ := stationary mF cF (V := Vr e κ c h κ₁ x₀) Vr_cont (Vr_nonneg P) (Vr_bdd P (κ1_nonneg P) H.h0 x₀) (r := 1 - Λ) (C := C)
    (by linarith) (by linarith) C0 dr mG (fun ε ε0 => ⟨ENNReal.ofReal (A / (4 * ε)), ENNReal.ofReal_ne_top, fun p => by
      rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add ε0.le (mul_nonneg (by positivity) (NZ_nonneg P _))]
      refine ENNReal.ofReal_le_ofReal ?_
      have a := hA p
      have : ‖p.1 - p.2‖ ≤ ε + ‖p.1 - p.2‖ ^ 2 / (4 * ε) := by
        have : ε + ‖p.1 - p.2‖ ^ 2 / (4 * ε) - ‖p.1 - p.2‖ = (2 * ε - ‖p.1 - p.2‖) ^ 2 / (4 * ε) := by field_simp; ring
        have : 0 ≤ (2 * ε - ‖p.1 - p.2‖) ^ 2 / (4 * ε) := by positivity
        linarith
      refine this.trans (add_le_add le_rfl ?_)
      rw [div_mul_eq_mul_div]
      gcongr⟩)
    (ρ := ENNReal.ofReal (1 - Λ)) (by rw [ENNReal.ofReal_lt_one]; linarith) G2 (A := fun z => ENNReal.ofReal (2 + 2 * Vr e κ c h κ₁ x₀ z))
    (fun z => ENNReal.ofReal_ne_top) (fun w z => by
      have a := Vr_nonneg (e := e) (x₀ := x₀) P w
      have b := Vr_nonneg (e := e) (x₀ := x₀) P z
      rw [← ENNReal.ofReal_mul (by linarith)]
      refine ENNReal.ofReal_le_ofReal ((Vr_two P x₀ (w, z)).trans ?_)
      nlinarith [mul_nonneg a b])
  rw [show 1 - (1 - Λ) = Λ by ring] at mom
  refine ⟨μs, pμ, inv, mom, uni, fun z k => ?_⟩
  obtain ⟨Q, hQ, b⟩ := conv_from mF mG G2 inv z k
  refine ⟨Q, hQ, b.trans ?_⟩
  have vz := Vr_nonneg (e := e) (x₀ := x₀) P z
  have q0 : 0 ≤ 1 - Λ := by linarith
  have b1 := cost_at P (div_nonneg C0 l0.le) mom z
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow q0]
  gcongr

/-- **Mixing when the damping depends on the position.** -/
theorem mixing1 {U : E → ℝ} {nb η r : ℝ} (P : Par c (h * (1 + c) / 2) κ₀ κ₁ κ) (N : Dmp (fun b => ν.real {b}) e κ n K χ L ℓ) (T : Tgt s m M)
    (H : Cond c (h * (1 + c) / 2) h κ₁ m M χ ℓ) (cn : ∀ b, Continuous (n b)) (cK : ∀ b, Continuous (K b)) (h0 : s x₀ = 0)
    (hV : ∑ b, ν.real {b} * ‖n b x₀‖ ^ 2 ≤ V₀) (cU : Continuous U) (U0 : ∀ y, 0 ≤ U y)
    (hU : Smooth U s M) (hσ : σ ^ 2 = 1 - c ^ 2) (hn : ∀ b x, ‖n b x‖ ≤ nb) (hK : ∀ b x v, ‖K b x v‖ ≤ ‖v‖)
    (hη : ∀ x v, ∑ b, ν.real {b} * ‖K b x v - ∑ a, ν.real {a} • K a x v‖ ^ 2 ≤ η * ‖v‖ ^ 2)
    (W : Wgt c h κ₀ κ₁ m M η L nb (Module.finrank ℝ E) r) :
    ∃ μs : Measure (E × E), IsProbabilityMeasure μs ∧ rk (ν.prod (stdGaussian E)) (Fs s n K h c σ) ∘ₘ μs = μs ∧
      ∫⁻ w, ENNReal.ofReal (Vr e κ c h κ₁ x₀ w) ∂μs ≤
        ENNReal.ofReal (CV c σ h κ₁ V₀ (Module.finrank ℝ E) / lam c (h * (1 + c) / 2) h κ₀ m) ∧
      (∀ μ' : Measure (E × E), IsProbabilityMeasure μ' → rk (ν.prod (stdGaussian E)) (Fs s n K h c σ) ∘ₘ μ' = μ' → μ' = μs) ∧
      ∀ z k, ∃ Q ∈ Cpl μs ((rk (ν.prod (stdGaussian E)) (Fs s n K h c σ) ^ k) z), ∫⁻ p, ENNReal.ofReal √(NZ e κ c h κ₁ p) ∂Q ≤
        ENNReal.ofReal (exp (-(3 / 8 * lam c (h * (1 + c) / 2) h κ₀ m)) ^ k *
          √((2 * (CV c σ h κ₁ V₀ (Module.finrank ℝ E) / lam c (h * (1 + c) / 2) h κ₀ m) + 2 * Vr e κ c h κ₁ x₀ z) *
            exp (tw c h κ₀ m nb (Module.finrank ℝ E) r * En U (kc c) h z))) := by
  obtain ⟨l0, -, l1⟩ := lam_mem P H T.m0 T.mM
  have V00 : 0 ≤ V₀ := le_trans (sum_nonneg fun b _ => by positivity) hV
  have C0 := CV_nonneg (σ := σ) P V00 (Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E))
  have mF : Measurable (Fs s n K h c σ) := Fs_meas T.cont cn cK
  have cF : ∀ ω, Continuous fun z => Fs s n K h c σ (z, ω) := fun ω =>
    (Fs_cont T.cont cn cK ω.1).comp (continuous_id.prodMk continuous_const)
  obtain ⟨A, A0, hA⟩ := dist_all (e := e) P (κ1_nonneg P) H.h0
  have G1 := contr1 (σ := σ) P N T H cn cK cU hU hσ hn hK hη W
  have dr := drift (σ := σ) P N T H cn cK h0 hV
  have kc0 := (kc_bd P.c0 P.c1).1
  have t0 : 0 ≤ tw c h κ₀ m nb (Module.finrank ℝ E) r := by
    have := W.D1
    have := W.slow
    have : 0 ≤ 1 - c ^ 2 := by linarith
    have := W.r0
    unfold tw Cin; positivity
  have E0 : ∀ z, 0 ≤ En U (kc c) h z := fun z => by unfold En; have := U0 (mid h z); positivity
  obtain ⟨ϑ, hϑ⟩ : ∃ ϑ, ϑ = tw c h κ₀ m nb (Module.finrank ℝ E) r := ⟨_, rfl⟩
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = lam c (h * (1 + c) / 2) h κ₀ m := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = CV c σ h κ₁ V₀ (Module.finrank ℝ E) := ⟨_, rfl⟩
  rw [← hC] at C0 dr ⊢
  rw [← hϑ] at t0 G1 ⊢
  rw [← hΛ] at l0 l1 G1 dr ⊢
  have mG : Measurable fun p : (E × E) × (E × E) => ENNReal.ofReal (GW e κ c h κ₁ U ϑ p) := (GW_cont cU ϑ).measurable.ennreal_ofReal
  have ge : ∀ p : (E × E) × (E × E), √(NZ e κ c h κ₁ p) ≤ GW e κ c h κ₁ U ϑ p := fun p => Real.sqrt_le_sqrt
    (le_mul_of_one_le_right (NZ_nonneg P p) (one_le_exp (mul_nonneg t0 (E0 _))))
  have ρ1 : ENNReal.ofReal (exp (-(3 / 8 * Λ))) < 1 := by rw [ENNReal.ofReal_lt_one, exp_lt_one_iff]; linarith
  obtain ⟨μs, pμ, inv, mom, uni, -⟩ := stationary mF cF (V := Vr e κ c h κ₁ x₀) Vr_cont (Vr_nonneg P) (Vr_bdd P (κ1_nonneg P) H.h0 x₀) (r := 1 - Λ) (C := C)
    (by linarith) (by linarith) C0 dr mG (fun ε ε0 => ⟨ENNReal.ofReal √A, ENNReal.ofReal_ne_top, GW_dist A0 hA ge ε0⟩)
    (ρ := ENNReal.ofReal (exp (-(3 / 8 * Λ)))) ρ1 G1 (A := fun z => ENNReal.ofReal √((2 + 2 * Vr e κ c h κ₁ x₀ z) * exp (ϑ * En U (kc c) h z)))
    (fun z => ENNReal.ofReal_ne_top) (GW_le P U ϑ)
  rw [show 1 - (1 - Λ) = Λ by ring] at mom
  refine ⟨μs, pμ, inv, mom, uni, fun z k => ?_⟩
  obtain ⟨Q, hQ, b⟩ := conv_from mF mG G1 inv z k
  refine ⟨Q, hQ, (lintegral_mono fun p => ENNReal.ofReal_le_ofReal (ge p)).trans (b.trans ?_)⟩
  have vz := Vr_nonneg (e := e) (x₀ := x₀) P z
  have b1 := cost_at P (div_nonneg C0 l0.le) mom z
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (exp_pos _).le]
  gcongr
  have mw : Measurable fun w : E × E => NZ e κ c h κ₁ (w, z) := (NZ_cont.comp (continuous_id.prodMk continuous_const)).measurable
  have r := lint_sqrt μs (f := fun w => NZ e κ c h κ₁ (w, z)) (g := fun _ => exp (ϑ * En U (kc c) h z)) mw measurable_const (fun w => NZ_nonneg P _)
    (A := 2 * (C / Λ) + 2 * Vr e κ c h κ₁ x₀ z) (B := exp (ϑ * En U (kc c) h z)) (by positivity) b1 (by rw [lintegral_const, measure_univ, mul_one])
  exact r

end RTS.RateLaw
