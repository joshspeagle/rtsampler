import RTS.Bias.AveragedStep.NoisyKickExpansions

/-!
# The noise part of a kick acting on densities (paper: `thm:averaged`, `lem:onestep-noise`)

A kick with rapidity vector `-w` maps a density `f` on the sphere to `u ↦ f (K^w u) Z_w(u)^{-(D-1)}`.
`mk t W u f` is the mean of this expression over `w = W + t ζ` with `ζ ~ N(0, I)`, and `nz t W u f` is
the mean minus the value at `w = W`.

* `nz_small`: `nz = O(t²)` for a `C²` family of functions, uniformly on compact sets.
* `nz_taylor`: Taylor expansion of `nz` in a parameter `h` of the density, with remainder `O(t² |h|^j)`.
* `mk_le`: a bound for the mean itself.
-/

open Real MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace ENNReal Nat ContDiff

namespace RTS.AvgNoise

open Sampler AvgKick AvgTaylor AvgGauss AvgExpand AvgRay AvgMean AvgKickMean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "nn" => (cod E : ℝ)

theorem continuous_KK_left (u : Dir E) : Continuous fun w : E => (KK w u : E) := by
  have h : Continuous fun w : E => Ut w (u : E) :=
    (cd_Ut (k := 0) contDiff_id (contDiff_const (c := (u : E)))).continuous
  simpa only [Ut_dir] using h

theorem continuous_jac_left (u : Dir E) : Continuous fun w : E => jac w u := by
  have h : Continuous fun w : E => Jt w (u : E) :=
    (cd_Jt (k := 0) contDiff_id (contDiff_const (c := (u : E)))).continuous
  simpa only [Jt_dir] using h

/-- A continuous function is bounded on the unit sphere. -/
theorem sphere_bound {f : E → ℝ} (hf : Continuous f) : ∃ B, 0 ≤ B ∧ ∀ v : Dir E, |f v| ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn hf.continuousOn
  exact ⟨|B|, abs_nonneg _, fun v => (hB v (by simp [norm_dir])).trans (le_abs_self B)⟩

variable [MeasurableSpace E] [BorelSpace E]

/-- The mean of `f (K^w u) Z_w(u)^{-(D-1)}` over `w = W + t ζ`. -/
noncomputable def mk (t : ℝ) (W : E) (u : Dir E) (f : E → ℝ) : ℝ :=
  ∫ ζ, f (KK (W + t • ζ) u) * jac (W + t • ζ) u ∂stdGaussian E

/-- The change of the mean that is due to the noise. -/
noncomputable def nz (t : ℝ) (W : E) (u : Dir E) (f : E → ℝ) : ℝ := mk t W u f - f (KK W u) * jac W u

theorem jac_noise_le (t : ℝ) (W : E) (u : Dir E) (ζ : E) :
    jac (W + t • ζ) u ≤ exp (nn * ‖W‖) * exp (nn * |t| * ‖ζ‖) := by
  refine (jac_le _ _).trans ?_
  rw [← exp_add]
  gcongr
  have c0 : (0 : ℝ) ≤ cod E := Nat.cast_nonneg _
  have : ‖W + t • ζ‖ ≤ ‖W‖ + |t| * ‖ζ‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
  nlinarith

theorem integrable_exp_norm (C : ℝ) : Integrable (fun ζ : E => exp (C * ‖ζ‖)) (stdGaussian E) := by
  simpa using integrable_weight (E := E) 0 C

theorem measurable_mk (t : ℝ) (W : E) (u : Dir E) {f : E → ℝ} (hf : Continuous f) :
    Continuous fun ζ : E => f (KK (W + t • ζ) u) * jac (W + t • ζ) u := by
  have a : Continuous fun ζ : E => W + t • ζ := by fun_prop
  exact (hf.comp ((continuous_KK_left u).comp a)).mul ((continuous_jac_left u).comp a)

theorem bound_mk (t : ℝ) (W : E) (u : Dir E) {f : E → ℝ} {B : ℝ} (hB : ∀ v : Dir E, |f v| ≤ B) (ζ : E) :
    ‖f (KK (W + t • ζ) u) * jac (W + t • ζ) u‖ ≤ B * exp (nn * ‖W‖) * exp (nn * |t| * ‖ζ‖) := by
  have B0 : 0 ≤ B := (abs_nonneg _).trans (hB u)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (jac_pos _ _), mul_assoc]
  exact mul_le_mul (hB _) (jac_noise_le t W u ζ) (jac_pos _ _).le B0

theorem integrable_mk (t : ℝ) (W : E) (u : Dir E) {f : E → ℝ} (hf : Continuous f) :
    Integrable (fun ζ : E => f (KK (W + t • ζ) u) * jac (W + t • ζ) u) (stdGaussian E) := by
  obtain ⟨B, B0, hB⟩ := sphere_bound hf
  exact ((integrable_exp_norm (E := E) (nn * |t|)).const_mul (B * exp (nn * ‖W‖))).mono'
    (measurable_mk t W u hf).aestronglyMeasurable (.of_forall (bound_mk t W u hB))

/-- The mean is bounded by the bound of the function, uniformly on compact sets. -/
theorem mk_le (R T : ℝ) : ∃ C, 0 ≤ C ∧ ∀ (f : E → ℝ) (B : ℝ), (∀ v : Dir E, |f v| ≤ B) →
    ∀ (u : Dir E) (W : E) (t : ℝ), ‖W‖ ≤ R → |t| ≤ T → |mk t W u f| ≤ C * B := by
  set I := ∫ ζ : E, exp (nn * T * ‖ζ‖) ∂stdGaussian E with hI
  have I0 : 0 ≤ I := integral_nonneg fun ζ => (exp_pos _).le
  refine ⟨exp (nn * R) * I, by positivity, fun f B hB u W t hW ht => ?_⟩
  have B0 : 0 ≤ B := (abs_nonneg _).trans (hB u)
  have h := norm_integral_le_of_norm_le (f := fun ζ : E => f (KK (W + t • ζ) u) * jac (W + t • ζ) u)
    ((integrable_exp_norm (E := E) (nn * T)).const_mul (B * exp (nn * R))) (.of_forall fun ζ => by
      refine (bound_mk t W u hB ζ).trans ?_
      gcongr)
  rw [integral_const_mul, ← hI] at h
  refine h.trans (le_of_eq (by ring))

theorem mk_add (t : ℝ) (W : E) (u : Dir E) {f g : E → ℝ} (hf : Continuous f) (hg : Continuous g) :
    mk t W u (fun U => f U + g U) = mk t W u f + mk t W u g := by
  rw [mk, mk, mk, ← integral_add (integrable_mk t W u hf) (integrable_mk t W u hg)]
  exact integral_congr_ae (.of_forall fun ζ => by simp only []; ring)

theorem mk_smul (t : ℝ) (W : E) (u : Dir E) (c : ℝ) (f : E → ℝ) :
    mk t W u (fun U => c * f U) = c * mk t W u f := by
  rw [mk, mk, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun ζ => by simp only []; ring)

theorem mk_congr (t : ℝ) (W : E) (u : Dir E) {f g : E → ℝ} (h : ∀ v : Dir E, f v = g v) :
    mk t W u f = mk t W u g := by
  rw [mk, mk]
  exact integral_congr_ae (.of_forall fun ζ => by simp only [h])

theorem nz_add (t : ℝ) (W : E) (u : Dir E) {f g : E → ℝ} (hf : Continuous f) (hg : Continuous g) :
    nz t W u (fun U => f U + g U) = nz t W u f + nz t W u g := by
  rw [nz, nz, nz, mk_add t W u hf hg]; ring

theorem nz_smul (t : ℝ) (W : E) (u : Dir E) (c : ℝ) (f : E → ℝ) :
    nz t W u (fun U => c * f U) = c * nz t W u f := by
  rw [nz, nz, mk_smul]; ring

theorem nz_congr (t : ℝ) (W : E) (u : Dir E) {f g : E → ℝ} (h : ∀ v : Dir E, f v = g v) :
    nz t W u f = nz t W u g := by
  rw [nz, nz, mk_congr t W u h, h]

/-- The mean does not change when `t` is replaced by `-t`. -/
theorem mk_neg (t : ℝ) (W : E) (u : Dir E) (f : E → ℝ) : mk (-t) W u f = mk t W u f := by
  rw [mk, mk, ← AvgGauss.integral_neg fun ζ : E => f (KK (W + t • ζ) u) * jac (W + t • ζ) u]
  simp only [smul_neg, neg_smul]

theorem nz_neg (t : ℝ) (W : E) (u : Dir E) (f : E → ℝ) : nz (-t) W u f = nz t W u f := by
  rw [nz, nz, mk_neg]

/-! ### The noise part is quadratic in `t` -/

section family
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- The noise part of a `C²` family of functions is `O(t²)`. -/
theorem nz_small {F : P × E → ℝ} (hF : ContDiff ℝ 2 F) (RS R T : ℝ) : ∃ C, 0 ≤ C ∧ ∀ p, ‖p‖ ≤ RS →
    ∀ (u : Dir E) (W : E) (t : ℝ), ‖W‖ ≤ R → 0 ≤ t → t ≤ T → |nz t W u fun U => F (p, U)| ≤ C * t ^ 2 := by
  let G : E × (P × E) → ℝ := fun z => F (z.2.1, Ut z.1 z.2.2) * Jt z.1 z.2.2
  have hG : ContDiff ℝ 2 G := by
    have a : ContDiff ℝ 2 fun z : E × (P × E) => Ut z.1 z.2.2 := cd_Ut contDiff_fst contDiff_snd.snd
    have b : ContDiff ℝ 2 fun z : E × (P × E) => Jt z.1 z.2.2 := cd_Jt contDiff_fst contDiff_snd.snd
    have c : ContDiff ℝ 2 fun z : E × (P × E) => (z.2.1, Ut z.1 z.2.2) := contDiff_snd.fst.prodMk a
    exact (hF.comp c).mul b
  obtain ⟨C, C0, hC⟩ := sd2 hG (|R| + |RS| + 1) 1
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : P × E) (|RS| + 1)).exists_bound_of_continuousOn
    hF.continuous.continuousOn
  obtain ⟨M, M0, hM⟩ := mean_expand (E := E) |R| T nn (Nat.cast_nonneg _) 0
  refine ⟨M * (C + |B|), by positivity, fun p hp u W t hW t0 tT => ?_⟩
  have e : ∀ w, G (w, (p, (u : E))) = F (p, KK w u) * jac w u := fun w => by
    simp only [G, Ut_dir, Jt_dir]
  have bd : ∀ v : Dir E, |F (p, v)| ≤ |B| := fun v => by
    refine (hB (p, (v : E)) ?_).trans (le_abs_self B)
    rw [mem_closedBall_zero_iff, Prod.norm_def, norm_dir]
    exact max_le (by linarith [le_abs_self RS]) (by linarith [abs_nonneg RS])
  have h := hM (fun w => F (p, KK w u) * jac w u) (fun _ => 0) (by
      have c : Continuous fun w : E => F (p, (KK w u : E)) :=
        hF.continuous.comp (Continuous.prodMk continuous_const (continuous_KK_left u))
      exact (c.mul (continuous_jac_left u)).measurable)
    measurable_const W t 0 C |B| (hW.trans (le_abs_self R)) t0 tT le_rfl C0 (abs_nonneg B) (fun w => by
      rw [abs_mul, abs_of_pos (jac_pos _ _)]
      exact mul_le_mul (bd _) (jac_le w u) (jac_pos _ _).le (abs_nonneg B)) (fun v => by
      rw [abs_zero]; positivity) (fun v hv => by
      have z1 : ‖((W, (p, (u : E))) : E × (P × E))‖ ≤ |R| + |RS| + 1 := by
        rw [Prod.norm_def, Prod.norm_def, norm_dir]
        have := le_abs_self R; have := le_abs_self RS; have := abs_nonneg R; have := abs_nonneg RS
        exact max_le (by linarith) (max_le (by linarith) (by linarith))
      have d1 : ‖((v, 0) : E × (P × E))‖ = ‖v‖ := by rw [Prod.norm_def, norm_zero]; simp
      have k := hC (W, (p, (u : E))) (v, 0) z1 (by rw [d1]; exact hv)
      rw [d1] at k
      have s : SD G (W, (p, (u : E))) (v, 0) = SD (fun w => F (p, KK w u) * jac w u) W v := by
        simp only [SD, Prod.mk_add_mk, Prod.mk_sub_mk, add_zero, sub_zero, e]
      rw [s] at k
      simpa using k)
  simpa [nz, mk] using h

/-! ### Taylor expansion in a parameter -/

section param
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The derivative in the last variable. -/
noncomputable def dh (ρ : X × ℝ → ℝ) (z : X × ℝ) : ℝ := fderiv ℝ ρ z (0, 1)

theorem hasDerivAt_dh {ρ : X × ℝ → ℝ} (hρ : Differentiable ℝ ρ) (x : X) (h : ℝ) :
    HasDerivAt (fun h => ρ (x, h)) (dh ρ (x, h)) h := by
  have a : HasDerivAt (fun h : ℝ => (x, h)) ((0 : X), (1 : ℝ)) h :=
    (hasDerivAt_const h x).prodMk (hasDerivAt_id h)
  exact (hρ (x, h)).hasFDerivAt.comp_hasDerivAt h a

theorem contDiff_dh {ρ : X × ℝ → ℝ} {k : ℕ} (hρ : ContDiff ℝ (k + 1 : ℕ) ρ) : ContDiff ℝ k (dh ρ) :=
  (hρ.fderiv_right (m := k) (by exact_mod_cast le_rfl)).clm_apply contDiff_const

theorem contDiff_iter {ρ : X × ℝ → ℝ} {k : ℕ} : ∀ i, ContDiff ℝ (k + i : ℕ) ρ → ContDiff ℝ k (dh^[i] ρ)
  | 0, h => by simpa using h
  | i + 1, h => by
    rw [Function.iterate_succ_apply']
    exact contDiff_dh (contDiff_iter (k := k + 1) i (by convert h using 2; push_cast; ring))

end param

/-- Differentiation of the mean in a parameter of the density. -/
theorem hasDerivAt_mk {ρ : (P × E) × ℝ → ℝ} (hρ : ContDiff ℝ 1 ρ) (t : ℝ) (W : E) (u : Dir E) (p : P) (h : ℝ) :
    HasDerivAt (fun h => mk t W u fun U => ρ ((p, U), h)) (mk t W u fun U => dh ρ ((p, U), h)) h := by
  have cd : Continuous (dh ρ) := (contDiff_dh (k := 0) (by simpa using hρ)).continuous
  have ci : ∀ h : ℝ, Continuous fun U : E => ((p, U), h) := fun h => by fun_prop
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : (P × E) × ℝ) (‖p‖ + |h| + 2)).exists_bound_of_continuousOn
    cd.continuousOn
  have bd : ∀ h' ∈ Metric.ball h 1, ∀ v : Dir E, |dh ρ ((p, (v : E)), h')| ≤ B := fun h' hh v => by
    refine hB _ ?_
    rw [mem_closedBall_zero_iff, Prod.norm_def, Prod.norm_def, norm_dir]
    have h2 : |h'| ≤ |h| + 1 := by
      have := abs_sub_abs_le_abs_sub h' h
      have h3 : |h' - h| < 1 := by simpa [Real.dist_eq] using hh
      linarith
    have := norm_nonneg p; have := abs_nonneg h
    exact max_le (max_le (by linarith) (by linarith)) (by rw [Real.norm_eq_abs]; linarith)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := stdGaussian E) (x₀ := h)
    (F := fun h (ζ : E) => ρ ((p, (KK (W + t • ζ) u : E)), h) * jac (W + t • ζ) u)
    (F' := fun h (ζ : E) => dh ρ ((p, (KK (W + t • ζ) u : E)), h) * jac (W + t • ζ) u)
    (bound := fun ζ => B * exp (nn * ‖W‖) * exp (nn * |t| * ‖ζ‖)) (Metric.ball_mem_nhds h one_pos)
    (.of_forall fun h => (measurable_mk t W u (hρ.continuous.comp (ci h))).aestronglyMeasurable)
    (integrable_mk t W u (hρ.continuous.comp (ci h)))
    (measurable_mk t W u (cd.comp (ci h))).aestronglyMeasurable
    (.of_forall fun ζ h' hh => bound_mk t W u (f := fun U => dh ρ ((p, U), h')) (bd h' hh) ζ)
    ((integrable_exp_norm _).const_mul _)
    (.of_forall fun ζ h' _ => (hasDerivAt_dh (hρ.differentiable one_ne_zero) _ h').mul_const _)
  exact key.2

theorem hasDerivAt_nz {ρ : (P × E) × ℝ → ℝ} (hρ : ContDiff ℝ 1 ρ) (t : ℝ) (W : E) (u : Dir E) (p : P) (h : ℝ) :
    HasDerivAt (fun h => nz t W u fun U => ρ ((p, U), h)) (nz t W u fun U => dh ρ ((p, U), h)) h :=
  (hasDerivAt_mk hρ t W u p h).sub
    ((hasDerivAt_dh (hρ.differentiable one_ne_zero) (p, (KK W u : E)) h).mul_const _)

/-- **Expansion of the noise part in the step size.** For a density `ρ ((p, U), h)` of class `C^{j+2}`
the noise part is the Taylor polynomial in `h` of degree `j - 1` plus `O(t² |h|^j)`. -/
theorem nz_taylor {ρ : (P × E) × ℝ → ℝ} (j : ℕ) (hρ : ContDiff ℝ (2 + j : ℕ) ρ) (RS R T H : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ p, ‖p‖ ≤ RS → ∀ (u : Dir E) (W : E) (t h : ℝ), ‖W‖ ≤ R → 0 ≤ t → t ≤ T → |h| ≤ H →
      |(nz t W u fun U => ρ ((p, U), h)) -
        ∑ i ∈ Finset.range j, h ^ i / i ! * nz t W u fun U => (dh^[i] ρ) ((p, U), 0)| ≤ C * t ^ 2 * |h| ^ j := by
  have c : ∀ i ≤ j, ContDiff ℝ (2 + (j - i) : ℕ) (dh^[i] ρ) := fun i hi =>
    contDiff_iter i (by convert hρ using 2; push_cast [Nat.cast_sub hi]; norm_cast; omega)
  have cj : ContDiff ℝ 2 (dh^[j] ρ) := by simpa using c j le_rfl
  let F : (P × ℝ) × E → ℝ := fun z => (dh^[j] ρ) ((z.1.1, z.2), z.1.2)
  have hF : ContDiff ℝ 2 F := by
    have a : ContDiff ℝ 2 fun z : (P × ℝ) × E => ((z.1.1, z.2), z.1.2) :=
      (contDiff_fst.fst.prodMk contDiff_snd).prodMk contDiff_fst.snd
    exact cj.comp a
  obtain ⟨C, C0, hC⟩ := nz_small (P := P × ℝ) hF (max RS H) R T
  refine ⟨C, C0, fun p hp u W t h hW t0 tT hh => ?_⟩
  have k := chain (V := ℝ) (T := H) (M := C * t ^ 2) j (f := fun i h => nz t W u fun U => (dh^[i] ρ) ((p, U), h))
    (fun i hi h _ => by
      have := hasDerivAt_nz (ρ := dh^[i] ρ) ((c i hi.le).of_le (by
        have : 1 ≤ 2 + (j - i) := by omega
        exact_mod_cast this)) t W u p h
      rwa [← Function.iterate_succ_apply' dh i ρ] at this) (fun h' hh' => by
      rw [Real.norm_eq_abs]
      exact hC (p, h') (by rw [Prod.norm_def, Real.norm_eq_abs]; exact max_le_max hp hh') u W t hW t0 tT) hh
  simpa [smul_eq_mul] using k

end family

end RTS.AvgNoise
