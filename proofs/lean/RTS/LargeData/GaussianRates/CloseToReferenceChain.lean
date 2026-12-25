import RTS.LargeData.GaussianRates.SecondMomentsClose

/-!
# Every stationary law is close to the one of the reference chain (paper: `prop:near-gauss`)

`near` is the abstract theorem: the second moments of every stationary law of a chain that satisfies `Near` differ from those of the reference chain by at most
`2.3 A₀ η` times the comparison form. `GsrAlg` applies it to the algorithm.
-/

open Finset Real MeasureTheory Measure ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.GsrThm

open RateEnergy RateKernel ChainStep RandomStep NoiseLimit DampCov DampLimit GsrForm GsrPair GsrCore GsrLoss GsrStat GsrDef GsrCorr GsrSize GsrNear GsrClose

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {B : Type*} [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
variable {ν : Measure B} [IsProbabilityMeasure ν] {μ : Measure (E × E)} [IsProbabilityMeasure μ]

section reference

variable {p : B → ℝ} {K : B → E →L[ℝ] E} {A H J V : E →L[ℝ] E} {n : B → E} {m : E} {h c σ q α l : ℝ}

omit [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] in
/-- The second moments of a law with finite second moments are at most a multiple of the comparison form. -/
theorem crude [IsProbabilityMeasure μ] (D : Dat p K A H J V h c σ q α l) (f2 : Fin2 m μ) : ∃ C, ∀ z, ∫ w, lin m z w ^ 2 ∂μ ≤ C * Gs J V z := by
  have lx : ∀ u : E, MemLp (fun w : E × E => ⟪u, w.1 - m⟫) 2 μ := fun u => by
    have := f2.2 (u, 0)
    have e : (fun w : E × E => ⟪u, w.1 - m⟫) = lin m (u, 0) := by funext w; simp [lin]
    rw [e]; exact this
  have lv : ∀ u : E, MemLp (fun w : E × E => ⟪u, w.2⟫) 2 μ := fun u => by
    have := f2.2 (0, u)
    have e : (fun w : E × E => ⟪u, w.2⟫) = lin m (0, u) := by funext w; simp [lin]
    rw [e]; exact this
  have i1 := (nrm (by fun_prop) lx).1.integrable_sq
  have i2 := (nrm (by fun_prop) lv).1.integrable_sq
  have pos : ∀ w : E × E, 0 ≤ ⟪H (w.1 - m), w.1 - m⟫ + 5 / 3 * ‖w.2‖ ^ 2 := fun w => by
    have := (mul_nonneg D.m0.le (sq_nonneg _)).trans (D.hm (w.1 - m)); positivity
  have i : Integrable (fun w : E × E => ⟪H (w.1 - m), w.1 - m⟫ + 5 / 3 * ‖w.2‖ ^ 2) μ := by
    refine ((i1.const_mul ‖H‖).add (i2.const_mul (5 / 3))).mono' (by fun_prop) (.of_forall fun w => ?_)
    rw [norm_eq_abs, abs_of_nonneg (pos w)]
    have a := (real_inner_le_norm (H (w.1 - m)) (w.1 - m)).trans (mul_le_mul_of_nonneg_right (H.le_opNorm _) (norm_nonneg _))
    simp only [Pi.add_apply]; nlinarith
  obtain ⟨N, hN⟩ : ∃ N, N = ∫ w : E × E, (⟪H (w.1 - m), w.1 - m⟫ + 5 / 3 * ‖w.2‖ ^ 2) ∂μ := ⟨_, rfl⟩
  have N0 : 0 ≤ N := by rw [hN]; exact integral_nonneg pos
  have k := start_le D f2 N0 (by rw [hN, ofReal_integral_eq_lintegral_ofReal i (.of_forall pos)])
  refine ⟨N * (1.4 + 0.8 * Qh h c α l), fun z => (k z).trans ?_⟩
  have a := D.upper z
  have b := D.U0 z.1
  have d := (sq_nonneg _).trans (D.st.V_ge z.2)
  have Q := D.Qh0
  have : Gt A J V h c z ≤ (1.4 + 0.8 * Qh h c α l) * Gs J V z := by
    simp only [Gs]; nlinarith [mul_nonneg Q d]
  calc _ ≤ N * ((1.4 + 0.8 * Qh h c α l) * Gs J V z) := mul_le_mul_of_nonneg_left this N0
    _ = _ := by ring

omit [IsProbabilityMeasure μ] in
/-- The second moments of the stationary law of the reference chain solve the recursion. -/
theorem ref_eq (D : Dat p K A H J V h c σ q α l) (hν : ∀ b, ν.real {b} = p b) (hn : ∑ b, p b • n b = 0) {A₀ : ℝ} (A0 : 0 ≤ A₀) (f2 : Fin2 m μ)
    (inv : rk (ν.prod (stdGaussian E)) (Gm K H n m h c σ) ∘ₘ μ = μ) (top : ∀ z, ∫ w, lin m z w ^ 2 ∂μ ≤ A₀ * Gs J V z) (z : E × E) :
    ∫ w, lin m z w ^ 2 ∂μ = Op p K H h c (fun z => ∫ w, lin m z w ^ 2 ∂μ) z + Nz (fun e => ∑ b, p b * (h * ⟪e, n b⟫) ^ 2) h c σ z := by
  have := f2.1
  have k := (moments D.st hn f2).2.2 z
  rw [nxt_eq hν, inv] at k
  have m0 := fun z => stat_mean D hν hn A0 f2 inv top z
  simp only [m0, zero_mul, mul_zero, sum_const_zero, add_zero] at k
  exact k

end reference

variable {p : B → ℝ} {A H J V : E →L[ℝ] E} {s : E → E} {n : B → E → E} {K : B → E → E →L[ℝ] E} {m : E} {h c σ q α l δ L ε θ Λ a zb S4 : ℝ}

/-- **The second moments of the chain and of the reference chain.** `μ` is a stationary law of the chain with finite second moments and `μ₀` the one of the
reference chain, whose second moments are at most `A₀ Gs`. If `η` is at most `5 / 34`, the difference of the second moments is at most `2.3 A₀ η Gs`. The
fourth moment of the velocity is assumed to be at most `(t S₄)²` whenever the second moments are at most `t² Gs`. `GsrFour` shows this. -/
theorem near (D : Dat p (fun b => K b m) A H J V h c σ q α l) (N : Near p H s n K m h δ L ε θ) (hν : ∀ b, ν.real {b} = p b)
    (f2 : Fin2 m μ) (inv : rk (ν.prod (stdGaussian E)) (Fs s n K h c σ) ∘ₘ μ = μ)
    (q2 : q ≤ 2) (hΛ : ∀ x, ⟪H x, x⟫ ≤ Λ * ‖x‖ ^ 2) (Λ0 : 0 ≤ Λ) (α1 : α ≤ 1) (hc : 1 / 2 ≤ c) (ε1 : ε ≤ 1)
    (a0 : 0 < a) (a1 : a ≤ 1) (hA : ∀ e, a * ‖e‖ ^ 2 ≤ ⟪e - A e, e⟫)
    (mar : ∀ e, chi p (fun b => K b m) A e / (1 - q / 4) ≤ ⟪e - A e, e⟫)
    (hz : ∀ e, ∑ b, p b * (h * ⟪e, n b m⟫) ^ 2 ≤ zb * ‖e‖ ^ 2) (az : a ≤ zb)
    (S0 : 0 ≤ S4) (h4 : ∀ t : ℝ, 1 ≤ t → (∀ z, ∫ w, lin m z w ^ 2 ∂μ ≤ t ^ 2 * Gs J V z) →
      ∫⁻ w, ENNReal.ofReal (‖w.2‖ ^ 4) ∂μ ≤ ENNReal.ofReal ((t * S4) ^ 2))
    {μ₀ : Measure (E × E)} (f0 : Fin2 m μ₀) (inv0 : rk (ν.prod (stdGaussian E)) (Gm (fun b => K b m) H (fun b => n b m) m h c σ) ∘ₘ μ₀ = μ₀)
    {A₀ : ℝ} (A1 : 1 ≤ A₀) (top : ∀ z, ∫ w, lin m z w ^ 2 ∂μ₀ ≤ A₀ * Gs J V z)
    (small : 1.7 * et δ L ε θ h Λ (Module.finrank ℝ E) a zb S4 (rl h c α l) ≤ 1 / 4) (z : E × E) :
    |∫ w, lin m z w ^ 2 ∂μ - ∫ w, lin m z w ^ 2 ∂μ₀| ≤ 2.3 * A₀ * et δ L ε θ h Λ (Module.finrank ℝ E) a zb S4 (rl h c α l) * Gs J V z := by
  have S := D.st
  have h0 := S.h0
  have δ0 := N.δ0
  have L0 := N.L0
  have ε0 := N.ε0
  have θ0 := N.θ0
  obtain ⟨r0, -⟩ := rl_mem D
  obtain ⟨C, hC⟩ := crude D f2
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = Module.finrank ℝ E := ⟨_, rfl⟩
  have F0 : 0 ≤ Fc δ ε θ h Λ d := by unfold Fc; positivity
  have c10 : 0 ≤ C1 δ L ε h Λ d a S4 := by unfold C1; positivity
  have c20 : 0 ≤ C2 δ ε θ h Λ d a zb := by unfold C2; positivity
  have ra : 0 < √(rl h c α l * a) := Real.sqrt_pos.mpr (mul_pos r0 a0)
  have η0 : 0 ≤ et δ L ε θ h Λ d a zb S4 (rl h c α l) := by unfold et; positivity
  rw [← hd] at small ⊢
  refine closed D mar (M := fun z => ∫ w, lin m z w ^ 2 ∂μ) (Γ := fun z => ∫ w, lin m z w ^ 2 ∂μ₀)
    (N₀ := Nz (fun e => ∑ b, p b * (h * ⟪e, n b m⟫) ^ 2) h c σ) (R := Rm μ ν H s n K m h c) (C := C) (fun z => defect N S f2 inv hν D.c0 z)
    (fun z => ref_eq D hν (N.mean m) (by linarith) f0 inv0 top z) (fun z => integral_nonneg fun _ => sq_nonneg _)
    (fun z => integral_nonneg fun _ => sq_nonneg _) A1 top hC η0 small (fun k k1 hk z => ?_) z
  have t1 : 1 ≤ √k := Real.one_le_sqrt.mpr k1
  have k2 : √k ^ 2 = k := Real.sq_sqrt (by linarith)
  have b := Rm_le D N hν f2 inv q2 hΛ Λ0 α1 hc ε1 a0 a1 hA mar hz az S0 (h4 _ t1 (by rw [k2]; exact hk)) t1 (by rw [k2]; exact hk) z
  rw [k2, ← hd] at b
  refine b.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  have G0 := S.Gs_nonneg z
  have ℓ0 := D.A1 (ee h c z)
  have eA := hA (ee h c z)
  obtain ⟨X, hX⟩ : ∃ X, X = rl h c α l * Gs J V z + ⟪ee h c z - A (ee h c z), ee h c z⟫ := ⟨_, rfl⟩
  have rG : 0 ≤ rl h c α l * Gs J V z := mul_nonneg r0.le G0
  have X0 : 0 ≤ X := by rw [hX]; linarith
  -- the coupling of the position and the kick, by the inequality between the two means
  have y1 : 2 * √(rl h c α l * a) * (√(Gs J V z) * ‖ee h c z‖) ≤ X := by
    have e1 : √(rl h c α l * a) = √(rl h c α l) * √a := Real.sqrt_mul r0.le _
    have s1 := Real.sq_sqrt r0.le
    have s2 := Real.sq_sqrt a0.le
    have s3 := Real.sq_sqrt G0
    have y := sq_nonneg (√(rl h c α l) * √(Gs J V z) - √a * ‖ee h c z‖)
    rw [sub_sq, mul_pow, mul_pow, s1, s2, s3] at y
    rw [e1, hX]; nlinarith
  rw [← hX, et, add_mul]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (by rw [hX]; linarith) c20)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  calc _ = C1 δ L ε h Λ d a S4 * (2 * √(rl h c α l * a) * (√(Gs J V z) * ‖ee h c z‖)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left y1 c10

end RTS.GsrThm
