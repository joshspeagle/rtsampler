import RTS.Langevin.RadialOscillator.RadialFluctuationStep
import RTS.HighDim.ExactGradients.LinearProcesses
import RTS.Dynamics.LinearLangevin.LinearChainSmallSteps

/-!
# The limit chain of the radial fluctuations at fixed step (paper: `res:radial`)

`zz d m (X, u) = (d (|X|² - m), d X·u)`, that is `((|x|² - m D)/√D, x·u)`, is followed along the chain with noisy gradients and
partial refreshes. For `D → ∞` one step is `z' = J z + w` with the matrix `JJ` and Gaussian noise `w = NN g`, `g ~ N(0, I₂)`,
that does not depend on the state (`one`).
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology Matrix
open scoped RealInnerProductSpace ENNReal

namespace RTS.RadiusOscLaw

open Sampler NoisyStep StepMoments StepDrift LimitLinear RadiusKick RadiusNormal CoordProb RadiusOsc RadiusProcess

/-- The plane of the two fluctuations. -/
abbrev F2 := EuclideanSpace ℝ (Fin 2)

/-- The pair of fluctuations `(d (|X|² - m), d X·u)`. -/
noncomputable def zz (d m : ℝ) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (s : E × Dir E) : F2 :=
    !₂[zR d m s, zQ d s]

/-- The matrix of the limit chain. -/
noncomputable def JJ (h σ T R : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 + h * cR h σ R, h + h * cQ h σ R; rf T * cR h σ R, rf T * cQ h σ R]

/-- The size of the noise of the kick. -/
noncomputable def sn (h σ R : ℝ) : ℝ := √(ca h σ R ^ 2 + cb h σ R ^ 2 + 2 * ct h σ R ^ 2)

/-- The noise matrix of the limit chain. -/
noncomputable def NN (h σ T R : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![h * sn h σ R, 0; rf T * sn h σ R, rf T * (√T * √R)]

/-- A matrix as an operator on the plane. -/
noncomputable def opL (A : Matrix (Fin 2) (Fin 2) ℝ) : F2 →L[ℝ] F2 := toEuclideanCLM (𝕜 := ℝ) (n := Fin 2) A

theorem opL_toLp (A : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ) : opL A (WithLp.toLp 2 x) = WithLp.toLp 2 (A *ᵥ x) := rfl

theorem opL_apply (A : Matrix (Fin 2) (Fin 2) ℝ) (x : F2) (i : Fin 2) : opL A x i = A i 0 * x 0 + A i 1 * x 1 := by
  have : opL A x i = (A *ᵥ x.ofLp) i := rfl
  rw [this, mulVec, dotProduct, Fin.sum_univ_two]

theorem opL_adj (A : Matrix (Fin 2) (Fin 2) ℝ) : (opL A).adjoint = opL Aᵀ := by
  have h := map_star (toEuclideanCLM (𝕜 := ℝ) (n := Fin 2)) A
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h
  exact h.symm

theorem opL_iter (A : Matrix (Fin 2) (Fin 2) ℝ) (m : ℕ) (x : F2) : (opL A)^[m] x = opL (A ^ m) x := by
  induction m with
  | zero => ext i; rw [opL_apply]; fin_cases i <;> simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ']
    change opL A (opL (A ^ m) x) = toEuclideanCLM (𝕜 := ℝ) (n := Fin 2) (A * A ^ m) x
    rw [map_mul]; rfl

/-- The normal law on the plane with covariance `c cᵀ`. -/
noncomputable def gk {r : ℕ} (c : Matrix (Fin 2) (Fin r) ℝ) : Measure F2 := (LinearLaw.block ℝ c).map (WithLp.toLp 2)

theorem toLp_meas : Measurable (WithLp.toLp 2 : (Fin 2 → ℝ) → F2) := (PiLp.continuous_toLp 2 _).measurable

instance {r : ℕ} (c : Matrix (Fin 2) (Fin r) ℝ) : IsProbabilityMeasure (gk c) :=
  (Measure.isProbabilityMeasure_map_iff toLp_meas.aemeasurable).mpr inferInstance

/-- The quadratic form of a covariance matrix. -/
noncomputable def qd (S : Matrix (Fin 2) (Fin 2) ℝ) (u : F2) : ℝ :=
  u 0 * u 0 * S 0 0 + u 0 * u 1 * S 0 1 + (u 1 * u 0 * S 1 0 + u 1 * u 1 * S 1 1)

theorem gk_cf {r : ℕ} (c : Matrix (Fin 2) (Fin r) ℝ) (u : F2) : charFun (gk c) u = Complex.exp ((-qd (c * cᵀ) u / 2 : ℝ)) := by
  have h := LinChain.gauss_cf c u.ofLp
  rw [charFun_apply, gk, integral_map toLp_meas.aemeasurable (by fun_prop)]
  have e : ∀ z : Fin 2 → ℝ, (⟪(WithLp.toLp 2 z : F2), u⟫ : ℝ) = ∑ i, u i * z i := fun z => by
    rw [PiLp.inner_apply]; rfl
  simp only [e]
  rw [h]
  simp only [Fin.sum_univ_two, qd]

theorem qd_adj (A S : Matrix (Fin 2) (Fin 2) ℝ) (u : F2) : qd S (opL Aᵀ u) = qd (A * S * Aᵀ) u := by
  simp only [qd, opL_apply, Matrix.mul_apply, Fin.sum_univ_two, transpose_apply]; ring

theorem qd_add (S S' : Matrix (Fin 2) (Fin 2) ℝ) (u : F2) : qd (S + S') u = qd S u + qd S' u := by
  simp only [qd, Matrix.add_apply]; ring

/-- **The stationary law** of the chain `z' = A z + b g` with covariance `c cᵀ`. -/
theorem gk_stat {r m : ℕ} {A : Matrix (Fin 2) (Fin 2) ℝ} {b : Matrix (Fin 2) (Fin m) ℝ} {c : Matrix (Fin 2) (Fin r) ℝ}
    (st : A * (c * cᵀ) * Aᵀ + b * bᵀ = c * cᵀ) : CoordPath.Stat (G (opL A)) (gk b) (gk c) := by
  refine stat_of_cf _ fun u => ?_
  rw [opL_adj, gk_cf, gk_cf, gk_cf, ← Complex.exp_add, qd_adj]
  congr 1
  rw [← Complex.ofReal_add]
  congr 1
  have k := qd_add (A * (c * cᵀ) * Aᵀ) (b * bᵀ) u
  rw [st] at k
  rw [k]; ring

/-- Stability in terms of the powers of the matrix. -/
theorem opL_stable {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : ∀ i j, Tendsto (fun k => (A ^ k) i j) atTop (𝓝 0)) (u : F2) :
    Tendsto (fun m => ((opL A).adjoint)^[m] u) atTop (𝓝 0) := by
  have e : ∀ m, ((opL A).adjoint)^[m] u = WithLp.toLp 2 fun i => (A ^ m) 0 i * u 0 + (A ^ m) 1 i * u 1 := fun m => by
    rw [opL_adj, opL_iter, ← transpose_pow]
    ext i; rw [opL_apply]; rfl
  simp only [e]
  have h : Tendsto (fun m => fun i : Fin 2 => (A ^ m) 0 i * u 0 + (A ^ m) 1 i * u 1) atTop (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    simpa using ((hA 0 i).mul_const (u 0)).add ((hA 1 i).mul_const (u 1))
  exact ((PiLp.continuous_toLp 2 _).tendsto (0 : Fin 2 → ℝ)).comp h

section two

variable {Ω : ℕ → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}

theorem two_norm (x y : ℝ) : ‖(!₂[x, y] : F2)‖ ≤ |x| + |y| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  refine sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  simp only [norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith [abs_nonneg x, abs_nonneg y, sq_abs x, sq_abs y, mul_nonneg (abs_nonneg x) (abs_nonneg y)]

theorem small_two {X Y : ∀ i, Ω i → ℝ} (h : Small atTop P X) (k : Small atTop P Y) :
    Small atTop P fun i ω => (!₂[X i ω, Y i ω] : F2) := by
  refine ((small_norm.mpr h).add (small_norm.mpr k)).of_le (.of_forall fun i ω => ?_)
  rw [norm_eq_abs (‖X i ω‖ + ‖Y i ω‖), abs_of_nonneg (by positivity)]
  exact two_norm _ _

theorem tight_two {X Y : ∀ i, Ω i → ℝ} (h : Tight atTop P X) (k : Tight atTop P Y) :
    Tight atTop P fun i ω => (!₂[X i ω, Y i ω] : F2) := by
  refine ((tight_norm.mpr h).add (tight_norm.mpr k)).of_le (.of_forall fun i ω => ?_)
  rw [norm_eq_abs (‖X i ω‖ + ‖Y i ω‖), abs_of_nonneg (by positivity)]
  exact two_norm _ _

end two

section single

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem zz_meas (d m : ℝ) : Measurable (zz (E := E) d m) := by
  have h1 := zR_meas (E := E) d m
  have h2 := zQ_meas (E := E) d
  unfold zz
  exact (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun i => by fin_cases i <;> simpa)

/-- The noise of one step. -/
noncomputable def th (h σ T R d κ : ℝ) (n : E × Dir E → E) (p : (E × Dir E) × (E × E)) : F2 :=
  !₂[h * om h σ R d (p.1.2 : E) (n p.1) p.2.1,
    rf T * om h σ R d (p.1.2 : E) (n p.1) p.2.1 + rf T * (√T * √R) * ⟪p.2.2, n (ks h σ d κ p.1 p.2.1)⟫]

theorem th_meas (h σ T R d κ : ℝ) {n : E × Dir E → E} (mn : Measurable n) : Measurable (th h σ T R d κ n) := by
  have mu : Measurable fun p : (E × Dir E) × (E × E) => (p.1.2 : E) :=
    measurable_subtype_coe.comp (measurable_snd.comp measurable_fst)
  have m1 : Measurable fun p : (E × Dir E) × (E × E) => n p.1 := mn.comp measurable_fst
  have m2 : Measurable fun p : (E × Dir E) × (E × E) => n (ks h σ d κ p.1 p.2.1) :=
    mn.comp ((ks_meas h σ d κ).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
  have m3 : Measurable fun p : (E × Dir E) × (E × E) => om h σ R d (p.1.2 : E) (n p.1) p.2.1 := by unfold om; fun_prop
  unfold th
  refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun i => ?_)
  fin_cases i
  · simpa using m3.const_mul h
  · have m4 : Measurable fun p : (E × Dir E) × (E × E) => ⟪p.2.2, n (ks h σ d κ p.1 p.2.1)⟫ :=
      (measurable_snd.comp measurable_snd).inner m2
    have m5 : Measurable fun p : (E × Dir E) × (E × E) => rf T * om h σ R d (p.1.2 : E) (n p.1) p.2.1 +
        rf T * (√T * √R) * ⟪p.2.2, n (ks h σ d κ p.1 p.2.1)⟫ := by fun_prop
    simpa using m5

/-- The characteristic function of the noise, which does not depend on the state. -/
noncomputable def chi (h σ T R d : ℝ) (D : ℕ) (u : F2) : ℂ :=
  phi ((u 0 * h + u 1 * rf T) * ca h σ R) ((u 0 * h + u 1 * rf T) * ct h σ R / d) *
    phi ((u 0 * h + u 1 * rf T) * cb h σ R) ((u 0 * h + u 1 * rf T) * ct h σ R / d) *
    phi 0 ((u 0 * h + u 1 * rf T) * ct h σ R / d) ^ (D - 2) * Complex.exp ((-(u 1 * (rf T * (√T * √R))) ^ 2 / 2 : ℝ))

theorem th_law {h σ T R d κ : ℝ} (hd : 0 < d) (hD : d ^ 2 = Module.finrank ℝ E) {n : E × Dir E → E} (mn : Measurable n)
    (h1 : ∀ s, ‖n s‖ = 1) (h2 : ∀ s, ⟪(s.2 : E), n s⟫ = 0) (s : E × Dir E) (u : F2) :
    ∫ w, ch u (th h σ T R d κ n (s, w)) ∂NL E = chi h σ T R d (Module.finrank ℝ E) u := by
  obtain ⟨A, hA⟩ : ∃ A, A = u 0 * h + u 1 * rf T := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = u 1 * (rf T * (√T * √R)) := ⟨_, rfl⟩
  have e : ∀ w : E × E, ch u (th h σ T R d κ n (s, w)) =
      Complex.exp (((A * ca h σ R * ⟪w.1, (s.2 : E)⟫ + A * cb h σ R * ⟪w.1, n s⟫ + A * ct h σ R * (‖w.1‖ ^ 2 / d - d) : ℝ) : ℂ) *
        Complex.I) * Complex.exp (((B * ⟪n (ks h σ d κ s w.1), w.2⟫ : ℝ) : ℂ) * Complex.I) := fun w => by
    rw [ch, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
    congr 3
    rw [PiLp.inner_apply, Fin.sum_univ_two, th, hA, hB, real_inner_comm w.2]
    simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one, om]
    ring
  have m : Measurable fun w : E × E => ch u (th h σ T R d κ n (s, w)) :=
    (ch_cont u).measurable.comp ((th_meas h σ T R d κ mn).comp measurable_prodMk_left)
  have I : Integrable (fun w : E × E => ch u (th h σ T R d κ n (s, w))) ((stdGaussian E).prod (stdGaussian E)) :=
    bdd_int m fun w => (ch_norm _ _).le
  rw [NL, integral_prod _ I]
  have inner : ∀ v : E, ‖v‖ = 1 → ∫ ξ, Complex.exp (((B * ⟪v, ξ⟫ : ℝ) : ℂ) * Complex.I) ∂stdGaussian E =
      Complex.exp ((-B ^ 2 / 2 : ℝ)) := fun v hv => by
    have k := integral_map (μ := stdGaussian E) (φ := fun x => ⟪v, x⟫)
        (f := fun y : ℝ => Complex.exp (((B * y : ℝ) : ℂ) * Complex.I))
      (by fun_prop) (by fun_prop)
    rw [NoiseMoments.law_inner hv] at k
    rw [← k]
    have g := charFun_gaussianReal (μ := 0) (v := 1) B
    rw [charFun_apply] at g
    have e' : ∀ y : ℝ, Complex.exp (((B * y : ℝ) : ℂ) * Complex.I) = Complex.exp ((⟪y, B⟫ : ℝ) * Complex.I) := fun y => by
      congr 3
    simp only [e', g]
    congr 1; push_cast; simp; ring
  simp only [e, integral_const_mul, inner _ (h1 _)]
  rw [integral_mul_const, noise_cf (unit_dir s.2) (h1 s) (h2 s) hd hD, chi, hA, hB]

end single

section seq

variable {E : ℕ → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
  [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] {d κ ν m : ℕ → ℝ} {μ : ∀ i, Measure (E i × Dir (E i))}
  [∀ i, IsProbabilityMeasure (μ i)] {h σ T R : ℝ}

theorem chi_lim (c : Reg h σ T R E d κ ν μ) (u : F2) :
    Tendsto (fun i => chi h σ T R (d i) (Module.finrank ℝ (E i)) u) atTop (𝓝 (charFun (gk (NN h σ T R)) u)) := by
  have hd : ∀ i, d i = √(Module.finrank ℝ (E i) : ℝ) := fun i => by rw [← (c.par i).hD, sqrt_sq (c.par i).hd]
  have hD : Tendsto (fun i => Module.finrank ℝ (E i)) atTop atTop := by
    have : Tendsto (fun i => (Module.finrank ℝ (E i) : ℝ)) atTop atTop := by
      simp only [← fun i => (c.par i).hD]
      exact (tendsto_pow_atTop two_ne_zero).comp c.dim
    exact tendsto_natCast_atTop_iff.mp this
  have k := (noise_lim hD ((u 0 * h + u 1 * rf T) * ca h σ R) ((u 0 * h + u 1 * rf T) * cb h σ R)
    ((u 0 * h + u 1 * rf T) * ct h σ R)).mul_const (Complex.exp ((-(u 1 * (rf T * (√T * √R))) ^ 2 / 2 : ℝ)))
  simp only [← hd] at k
  refine k.trans (le_of_eq ?_)
  congr 1
  rw [gk_cf, ← Complex.exp_add, ← Complex.ofReal_add]
  congr 2
  have s2 : sn h σ R * sn h σ R = ca h σ R ^ 2 + cb h σ R ^ 2 + 2 * ct h σ R ^ 2 := mul_self_sqrt (by positivity)
  simp only [qd, NN, Matrix.mul_apply, Fin.sum_univ_two, transpose_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one,
    Matrix.cons_val', Matrix.cons_val_fin_one]
  linear_combination (1 / 2 : ℝ) * (u 0 * h + u 1 * rf T) ^ 2 * s2

/-- **One step of the radial fluctuations is a step of the limit chain.** -/
theorem one (c : Reg h σ T R E d κ ν μ) (hm : Tendsto (fun i => d i * (R - m i)) atTop (𝓝 0)) :
    One (fun i (p : (E i × Dir (E i)) × (E i × E i)) => step h σ (d i) (κ i) (ν i) p.1 p.2) (fun i => NL (E i)) μ
      (fun i => zz (d i) (m i)) (opL (JJ h σ T R)) (gk (NN h σ T R)) := by
  obtain ⟨n, hn⟩ := exists_nor fun i => (c.par i).h16
  refine one_of_small (fun i => measurable_step) (fun i => zz_meas _ _) (θ := fun i => th h σ T R (d i) (κ i) (n i))
    (fun i => th_meas _ _ _ _ _ _ (hn.meas i)) ?_ (χ := fun i => chi h σ T R (d i) (Module.finrank ℝ (E i)))
    (fun i s u => th_law (c.d0 i) (c.par i).hD (hn.meas i) (hn.one i) (hn.perp i) s u) (chi_lim c)
  have r1 := kick_small c hn
  have r2 := refresh_small c hn
  have sm : Small atTop (fun i => (μ i).prod (NL (E i))) fun i _ => d i * (R - m i) := small_det hm
  have k := small_two ((r1.const_mul h).sub (sm.const_mul (h * cR h σ R)))
      ((r2.add (r1.const_mul (rf T))).sub (sm.const_mul (rf T * cR h σ R)))
  refine k.of_le (.of_forall fun i p => le_of_eq ?_)
  congr 1
  have e0 : zR (d i) R (step h σ (d i) (κ i) (ν i) p.1 p.2) =
      zR (d i) R p.1 + h * zQ (d i) p.1 + h * zQ (d i) (ks h σ (d i) (κ i) p.1 p.2.1) :=
    kick_rad h σ (d i) (κ i) R p.1 p.2.1
  have e1 : ∀ s : E i × Dir (E i), zR (d i) (m i) s = zR (d i) R s + d i * (R - m i) := fun s => by simp only [zR]; ring
  ext j
  fin_cases j
  · simp only [Fin.zero_eta, PiLp.sub_apply, PiLp.add_apply, opL_apply, zz, th, JJ, e1, e0, Matrix.cons_val_zero,
        Matrix.cons_val_one,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one]
    ring
  · simp only [Fin.mk_one, PiLp.sub_apply, PiLp.add_apply, opL_apply, zz, th, JJ, e1, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one]
    ring

end seq

end RTS.RadiusOscLaw
