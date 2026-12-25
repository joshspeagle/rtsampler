import RTS.Accuracy.Epochs.HeatLeft
import RTS.Accuracy.Epochs.HeatShortLong

/-!
# Heat of shuffled epochs, part 12: other targets, one direction at a time (paper: `prop:epoch-heat`)

Let `u` be a unit vector and let the score of the target satisfy `u.(s x) = - u.x / σ²`. This holds for a Gaussian target if `u` is an eigenvector
of the covariance with the eigenvalue `σ²` (`score_gauss`), and for every target under which `u.x` has the law `N(0, σ²)` and is independent of
the part of `x` that is orthogonal to `u`.

The map `along u σ (x, v) = (u.x / σ, u.v)` takes the chain with the step `h`, the friction `γ` and the errors `a b` to the chain on the line for
the target `N(0, 1)` with the step `h / σ`, the friction `γ σ` and the errors `σ u.(a b)` (`step_semi`). The same is true for epochs
(`epoch_semi`) and for the laws after any number of steps (`lawOn_map`). So `epoch_heat_direction` follows from the results for `N(0, 1)`.

In particular the fraction of the heat that is left in the direction `u` depends on the time `τ` of an epoch only through `τ / σ` and `γ σ`, and for
small steps it is at most `τ² / (12 σ²)` at every friction (`share_direction`).
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.EpoHeat

open ChainStep StepSplitting SplitStep KineticRefresh RefreshExpansion EpoWord EpoLaw EpoRec EpoData EpoShuffle BatchVar BatchNoReplace

/-! ### Maps between chains -/

section semi

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {T : X → Y} {K : Kernel X X} {K' : Kernel Y Y}

/-- The map `T` takes the chain with the kernel `K` to the chain with the kernel `K'`. -/
def Semi (T : X → Y) (K : Kernel X X) (K' : Kernel Y Y) : Prop :=
  ∀ f : Y → ℝ≥0∞, Measurable f → ∀ x, ∫⁻ y, f (T y) ∂K x = ∫⁻ y, f y ∂K' (T x)

theorem Semi.word {β : Type*} {P : β → Kernel X X} {P' : β → Kernel Y Y} (mT : Measurable T) (h : ∀ b, Semi T (P b) (P' b)) (w : List β) :
    Semi T (wk P w) (wk P' w) := by
  induction w with
  | nil =>
    intro f mf x
    rw [wk, wk, Kernel.id_apply, Kernel.id_apply, lintegral_dirac' (f := fun y => f (T y)) _ (mf.comp mT), lintegral_dirac' _ mf]
  | cons b w ih =>
    intro f mf x
    rw [lint_cons b w (f := fun y => f (T y)) (mf.comp mT), lint_cons b w mf]
    simp only [ih f mf]
    exact h b _ mf.lintegral_kernel x

theorem Semi.mix {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} {k : Ω → Kernel X X} {k' : Ω → Kernel Y Y} (h : ∀ ω, Semi T (k ω) (k' ω)) :
    Semi T (mx p k) (mx p k') := fun f mf x => by
  rw [lint_mx, lint_mx]; exact sum_congr rfl fun ω _ => by rw [h ω f mf x]

theorem Semi.law (h : Semi T K K') (mT : Measurable T) (μ : Measure X) : (K ∘ₘ μ).map T = K' ∘ₘ μ.map T := by
  refine Measure.ext_of_lintegral _ fun f mf => ?_
  rw [lintegral_map mf mT, Measure.lintegral_bind (f := fun y => f (T y)) (Kernel.aemeasurable _) (mf.comp mT).aemeasurable,
    Measure.lintegral_bind (Kernel.aemeasurable _) mf.aemeasurable, lintegral_map mf.lintegral_kernel mT]
  exact lintegral_congr fun x => h f mf x

theorem Semi.iterate (h : Semi T K K') (mT : Measurable T) (μ : Measure X) (t : ℕ) :
    ((fun μ => K ∘ₘ μ)^[t] μ).map T = (fun μ => K' ∘ₘ μ)^[t] (μ.map T) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h.law mT, ih]

end semi

/-! ### The chain along `u` -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {u : E} {σ γ h : ℝ} {s : E → E}

/-- The position along `u` in units of `σ`, and the velocity along `u`. -/
noncomputable def along (u : E) (σ : ℝ) (z : E × E) : ℝ × ℝ := (σ⁻¹ * ⟪u, z.1⟫, ⟪u, z.2⟫)

/-- A Gaussian target with the precision matrix `Λ`, along an eigenvector. -/
theorem score_gauss {Λ : E →L[ℝ] E} (sym : ∀ x y, ⟪Λ x, y⟫ = ⟪x, Λ y⟫) (eig : Λ u = (σ ^ 2)⁻¹ • u) (x : E) :
    ⟪u, -Λ x⟫ = -((σ ^ 2)⁻¹ * ⟪u, x⟫) := by
  rw [inner_neg_right, ← sym, eig, real_inner_smul_left]

/-- One step, as a map of the state and the normal vector of the refresh. -/
theorem along_step {β : Type*} {a : β → E} (hs : ∀ x, ⟪u, s x⟫ = -((σ ^ 2)⁻¹ * ⟪u, x⟫)) (σ0 : 0 < σ) (b : β) (z : E × E) (ξ : E) :
    along u σ (mv (GG s (fun b _ => a b) (fun _ _ _ => 1) h b z) (ca γ h) (cs γ h) ξ) =
      mv (GG (fun x : ℝ => -x) (fun b _ => σ * ⟪u, a b⟫) (fun _ _ _ => 1) (h / σ) b (along u σ z)) (ca (γ * σ) (h / σ)) (cs (γ * σ) (h / σ))
        ⟪u, ξ⟫ := by
  have c1 : ca (γ * σ) (h / σ) = ca γ h := by rw [ca, ca]; congr 1; field_simp
  have c2 : cs (γ * σ) (h / σ) = cs γ h := by rw [cs, cs]; congr 3; field_simp
  have e1 : (mv (GG s (fun b _ => a b) (fun _ _ _ => 1) h b z) (ca γ h) (cs γ h) ξ).1 =
      z.1 + (h / 2) • z.2 + (h / 2) • (z.2 + h • (s (z.1 + (h / 2) • z.2) + a b)) := rfl
  have e2 : (mv (GG s (fun b _ => a b) (fun _ _ _ => 1) h b z) (ca γ h) (cs γ h) ξ).2 =
      ca γ h • (z.2 + h • (s (z.1 + (h / 2) • z.2) + a b)) + cs γ h • ξ := rfl
  rw [c1, c2]
  refine Prod.ext ?_ ?_
  · change σ⁻¹ * ⟪u, (mv (GG s (fun b _ => a b) (fun _ _ _ => 1) h b z) (ca γ h) (cs γ h) ξ).1⟫ = σ⁻¹ * ⟪u, z.1⟫ + (h / σ / 2) * ⟪u, z.2⟫ +
      (h / σ / 2) * (⟪u, z.2⟫ + (h / σ) * (-(σ⁻¹ * ⟪u, z.1⟫ + (h / σ / 2) * ⟪u, z.2⟫) + σ * ⟪u, a b⟫))
    rw [e1]
    simp only [inner_add_right, inner_smul_right, hs]
    field_simp
  · change ⟪u, (mv (GG s (fun b _ => a b) (fun _ _ _ => 1) h b z) (ca γ h) (cs γ h) ξ).2⟫ =
      ca γ h * (⟪u, z.2⟫ + (h / σ) * (-(σ⁻¹ * ⟪u, z.1⟫ + (h / σ / 2) * ⟪u, z.2⟫) + σ * ⟪u, a b⟫)) + cs γ h * ⟪u, ξ⟫
    rw [e2]
    simp only [inner_add_right, inner_smul_right, hs]
    field_simp

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
theorem along_meas (u : E) (σ : ℝ) : Measurable (along u σ) := by unfold along; fun_prop

/-- A coordinate of a standard normal vector. -/
theorem coord_law (hu : ‖u‖ = 1) : (stdGaussian E).map (fun ξ : E => ⟪u, ξ⟫) = gaussianReal 0 1 := by
  have L := IsGaussian.map_eq_gaussianReal (μ := stdGaussian E) (innerSL ℝ u)
  rw [integral_strongDual_stdGaussian, variance_dual_stdGaussian, innerSL_apply_norm, hu] at L
  simpa using L

theorem coord_line (hu : ‖u‖ = 1) : (stdGaussian E).map (fun ξ : E => ⟪u, ξ⟫) = stdGaussian ℝ := by
  have h := coord_law (E := ℝ) (u := 1) (by simp)
  have e : (fun ξ : ℝ => ⟪(1 : ℝ), ξ⟫) = id := funext fun ξ => by simp
  rw [e, Measure.map_id] at h
  rw [h, coord_law hu]

section chain

variable {β : Type*} [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] {a : β → E} {ν : Measure β}

/-- **One step.** `along u σ` takes the chain to the chain on the line for `N(0, 1)`, with the step `h / σ`, the friction `γ σ` and the errors
`σ u.(a b)`. -/
theorem step_semi [IsProbabilityMeasure ν] (ms : Measurable s) (hs : ∀ x, ⟪u, s x⟫ = -((σ ^ 2)⁻¹ * ⟪u, x⟫)) (hu : ‖u‖ = 1) (σ0 : 0 < σ) :
    Semi (along u σ) (Pk s (fun b _ => a b) ν (fun _ _ _ => 1) γ h)
      (Pk (fun x : ℝ => -x) (fun b _ => σ * ⟪u, a b⟫) ν (fun _ _ _ => 1) (γ * σ) (h / σ)) := fun f mf z => by
  have M : GrowKernel.Msr s (fun b _ => a b) (fun _ _ => (1 : E →L[ℝ] E)) := ⟨ms, fun _ => measurable_const, fun _ => measurable_snd⟩
  rw [GrowKernel.lint_Pk M γ (f := fun y => f (along u σ y)) (mf.comp (along_meas u σ)), GrowKernel.lint_Pk (msr _) (γ * σ) mf]
  refine sum_congr rfl fun b _ => ?_
  congr 1
  simp only [along_step hs σ0]
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ≥0∞, F = fun t => f (mv (GG (fun x : ℝ => -x) (fun b _ => σ * ⟪u, a b⟫) (fun _ _ _ => 1) (h / σ) b (along u σ z))
    (ca (γ * σ) (h / σ)) (cs (γ * σ) (h / σ)) t) := ⟨_, rfl⟩
  have mF : Measurable F := by
    rw [hF]; refine mf.comp ?_
    unfold mv; fun_prop
  have k : ∫⁻ ξ, F ⟪u, ξ⟫ ∂stdGaussian E = ∫⁻ t, F t ∂stdGaussian ℝ := by
    rw [← coord_line hu, lintegral_map mF (by fun_prop)]
  rw [hF] at k
  exact k

variable {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} {m : ℕ} {v : Ω → Fin m → β}

/-- **An epoch**, or any other random word of batches. -/
theorem epoch_semi (ms : Measurable s) (hs : ∀ x, ⟪u, s x⟫ = -((σ ^ 2)⁻¹ * ⟪u, x⟫)) (hu : ‖u‖ = 1) (σ0 : 0 < σ) (w : Ω → List β) :
    Semi (along u σ) (epoch s (fun b _ => a b) (fun _ _ _ => 1) γ p w h)
      (epoch (fun x : ℝ => -x) (fun b _ => σ * ⟪u, a b⟫) (fun _ _ _ => 1) (γ * σ) p w (h / σ)) :=
  Semi.mix fun ω => Semi.word (along_meas u σ) (fun _ => step_semi ms hs hu σ0) (w ω)

/-- The law after `t` steps for the target with the score `s`, as `lawAt` for `N(0, I)`: `t / m` whole epochs and `t % m` steps of the next. -/
noncomputable def lawOn (s : E → E) (a : β → E) (γ : ℝ) (p : Ω → ℝ) (v : Ω → Fin m → β) (h : ℝ) (μ : Measure (E × E)) (t : ℕ) :
    Measure (E × E) :=
  stage s (fun b _ => a b) (fun _ _ _ => 1) γ p (fun ω => List.ofFn (v ω)) h (t % m)
    ((fun μ => epoch s (fun b _ => a b) (fun _ _ _ => 1) γ p (fun ω => List.ofFn (v ω)) h ∘ₘ μ)^[t / m] μ)

theorem lawOn_map (ms : Measurable s) (hs : ∀ x, ⟪u, s x⟫ = -((σ ^ 2)⁻¹ * ⟪u, x⟫)) (hu : ‖u‖ = 1) (σ0 : 0 < σ) (μ : Measure (E × E)) (t : ℕ) :
    (lawOn s a γ p v h μ t).map (along u σ) = lawAt (fun b => σ * ⟪u, a b⟫) (γ * σ) p v (h / σ) (μ.map (along u σ)) t := by
  rw [lawOn, stage, (epoch_semi ms hs hu σ0 _).law (along_meas u σ), (epoch_semi ms hs hu σ0 _).iterate (along_meas u σ)]
  rfl

end chain

omit [FiniteDimensional ℝ E] in
/-- The variance along `u` in units of `σ²`. -/
theorem var_along (σ0 : 0 < σ) (ρ : Measure (E × E)) :
    Var[fun z : E × E => ⟪u, z.1⟫; ρ] = σ ^ 2 * Var[fun z : ℝ × ℝ => ⟪(1 : ℝ), z.1⟫; ρ.map (along u σ)] := by
  rw [variance_map (by fun_prop) (along_meas u σ).aemeasurable, ← variance_const_mul]
  congr 1
  funext z
  simp only [Function.comp, along, RCLike.inner_apply, conj_trivial, mul_one]
  field_simp

omit [FiniteDimensional ℝ E] in
theorem Sec.along {μ : Measure (E × E)} (S : Sec u μ) (σ : ℝ) : Sec (1 : ℝ) (μ.map (along u σ)) := fun L => by
  rw [memLp_map_measure_iff (lin_meas _ _).aestronglyMeasurable (along_meas u σ).aemeasurable]
  convert S ![L 0 * σ⁻¹, L 1] using 1
  funext z
  simp [lin, EpoHeat.along, Function.comp]; ring

/-! ### The heat along `u` -/

variable {D : Type*} [Fintype D] [DecidableEq D] {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K] [MeasurableSpace (K → D)]
  [MeasurableSingletonClass (K → D)] {m : ℕ} {ξ : D → E}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [DecidableEq D] [DecidableEq K] [Nonempty K] [MeasurableSpace (K → D)]
  [MeasurableSingletonClass (K → D)] in
theorem heat_along (B : ℕ) : heat (γ * σ) (h / σ) B (fun d => σ * ⟪u, ξ d⟫) (1 : ℝ) = σ ^ 2 * heat (γ * σ) (h / σ) B ξ u := by
  have e : var1 (fun d => σ * ⟪u, ξ d⟫) (1 : ℝ) = σ ^ 2 * var1 ξ u := by
    rw [var1, var1, mul_left_comm, mul_sum _ _ (σ ^ 2)]
    refine congrArg _ (sum_congr rfl fun d _ => ?_)
    have e1 : ⟪(1 : ℝ), σ * ⟪u, ξ d⟫⟫ = σ * ⟪u, ξ d⟫ := by simp
    rw [e1, mul_pow]
  rw [heat, heat, e]; ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype D] [DecidableEq D] [DecidableEq K] [Nonempty K] [MeasurableSpace (K → D)]
  [MeasurableSingletonClass (K → D)] in
theorem av_along : (fun b : K → D => σ * ⟪u, av ξ b⟫) = av fun d => σ * ⟪u, ξ d⟫ := funext fun b => by
  rw [av, av, real_inner_smul_right, inner_sum, smul_eq_mul, mul_left_comm, mul_sum]

/-- **The heat in one direction, on other targets.** Let the score satisfy `u.(s x) = - u.x / σ²` for a unit vector `u`, for example on a Gaussian
target with the eigenvector `u` of the covariance and the eigenvalue `σ²`. Let `h < 2 σ`. From every start with second moments along `u` the
variance along `u` converges to `σ² - h²/4` with the exact gradient and to this value plus `H` with batches of `B` independent draws. With a new
uniformly random order of the data in every epoch its time average converges to the first value plus `share (γ σ) (h / σ) m B · H`. -/
theorem epoch_heat_direction {ν : Measure (K → D)} [IsProbabilityMeasure ν] (hν : ∀ b, ν.real {b} = pr (un D) b) (ms : Measurable s)
    (hs : ∀ x, ⟪u, s x⟫ = -((σ ^ 2)⁻¹ * ⟪u, x⟫)) (hu : ‖u‖ = 1) (σ0 : 0 < σ) (hγ : 0 < γ) (h0 : 0 < h) (h2 : h < 2 * σ) (hm : 2 ≤ m)
    (hD : Fintype.card D = m * Fintype.card K) (z : ∑ d, ξ d = 0) (μ : Measure (E × E)) [IsProbabilityMeasure μ] (S : Sec u μ) :
    Tendsto (fun t => Var[fun z : E × E => ⟪u, z.1⟫; (fun μ => Pk s (fun _ _ => 0) ν (fun _ _ _ => 1) γ h ∘ₘ μ)^[t] μ])
      atTop (𝓝 (σ ^ 2 - h ^ 2 / 4)) ∧
    Tendsto (fun t => Var[fun z : E × E => ⟪u, z.1⟫; (fun μ => Pk s (fun b _ => av ξ b) ν (fun _ _ _ => 1) γ h ∘ₘ μ)^[t] μ])
      atTop (𝓝 (σ ^ 2 - h ^ 2 / 4 + σ ^ 4 * heat (γ * σ) (h / σ) (Fintype.card K) ξ u)) ∧
    Tendsto (fun T : ℕ => (T : ℝ)⁻¹ * ∑ t ∈ range T, Var[fun z : E × E => ⟪u, z.1⟫; lawOn s (av ξ) γ (pe m K D) blk h μ t])
      atTop (𝓝 (σ ^ 2 - h ^ 2 / 4 + share (γ * σ) (h / σ) m (Fintype.card K) * (σ ^ 4 * heat (γ * σ) (h / σ) (Fintype.card K) ξ u))) := by
  have : Nonempty D := Fintype.card_pos_iff.mp (by rw [hD]; have : 0 < Fintype.card K := Fintype.card_pos; positivity)
  have pr' : IsProbabilityMeasure (μ.map (along u σ)) :=
    (Measure.isProbabilityMeasure_map_iff (along_meas u σ).aemeasurable).mpr inferInstance
  have g1 : 0 < γ * σ := mul_pos hγ σ0
  have g2 : 0 < h / σ := div_pos h0 σ0
  have g3 : h / σ < 2 := (div_lt_iff₀ σ0).mpr h2
  have z' : ∑ d, σ * ⟪u, ξ d⟫ = 0 := by rw [← mul_sum, ← inner_sum, z, inner_zero_right, mul_zero]
  have S' := S.along σ
  have base : σ ^ 2 * (‖(1 : ℝ)‖ ^ 2 * (1 - (h / σ) ^ 2 / 4)) = σ ^ 2 - h ^ 2 / 4 := by simp; field_simp
  refine ⟨?_, ?_, ?_⟩
  · have l := (free_limit (ν := ν) g1 g2 g3 S').const_mul (σ ^ 2)
    rw [base] at l
    refine l.congr fun t => ?_
    have := (step_semi (a := fun _ => (0 : E)) (ν := ν) (γ := γ) (h := h) ms hs hu σ0).iterate (along_meas u σ) μ t
    simp only [inner_zero_right, mul_zero] at this
    rw [var_along (u := u) σ0, this]
  · have l := (drawn_limit hν g1 g2 g3 z' S').const_mul (σ ^ 2)
    rw [mul_add, base, heat_along, ← mul_assoc, ← pow_add] at l
    refine l.congr fun t => ?_
    rw [var_along (u := u) σ0, (step_semi (a := av ξ) (ν := ν) (γ := γ) (h := h) ms hs hu σ0).iterate (along_meas u σ) μ t, ← av_along]
  · have l := (shuffled_average g1 g2 g3 hm hD z' S').const_mul (σ ^ 2)
    rw [mul_add, base, heat_along, show ∀ q H : ℝ, σ ^ 2 * (q * (σ ^ 2 * H)) = q * (σ ^ 4 * H) from fun q H => by ring] at l
    refine l.congr fun T => ?_
    rw [mul_left_comm, mul_sum]
    refine congrArg _ (sum_congr rfl fun t _ => ?_)
    rw [var_along (u := u) σ0, lawOn_map ms hs hu σ0, av_along]

/-- `epoch_heat_direction` for the target `N(0, 4)` on the line, two data points with the errors `1` and `-1`, batches of one point, two steps in
an epoch and `γ = h = 1`, from the origin. -/
example : Tendsto (fun T : ℕ => (T : ℝ)⁻¹ * ∑ t ∈ range T, Var[fun z : ℝ × ℝ => ⟪(1 : ℝ), z.1⟫;
      lawOn (fun x : ℝ => -((2 ^ 2)⁻¹ * x)) (av ![1, -1]) 1 (pe 2 Unit (Fin 2)) blk 1 (dirac 0) t])
    atTop (𝓝 (2 ^ 2 - 1 ^ 2 / 4 + share (1 * 2) (1 / 2) 2 (Fintype.card Unit) *
      (2 ^ 4 * heat (1 * 2) (1 / 2) (Fintype.card Unit) (![1, -1] : Fin 2 → ℝ) (1 : ℝ)))) := by
  obtain ⟨ν, pν, hν⟩ := CutSharp.law_batch (μ := pr (J := Unit) (un (Fin 2))) (fun b => pr_nonneg (fun d => un_nonneg d) b)
    (pr_sum (un_sum (by simp)))
  exact (epoch_heat_direction hν (by fun_prop) (fun x => by simp) (by simp) two_pos one_pos one_pos (by norm_num) le_rfl (by simp) (by simp)
    (dirac 0) (sec_of_memLp (memLp_dirac (by simp)) 1)).2.2

/-- **Small steps.** The fraction of the heat that is left in the direction `u` converges to `left (γ σ) (τ / σ)` when the time `m h` of an epoch
converges to `τ > 0`, and this limit is at most `τ² / (12 σ²)` at every friction. -/
theorem share_direction {h : ℕ → ℝ} {m B : ℕ → ℕ} {τ : ℝ} (hγ : 0 < γ) (σ0 : 0 < σ) (hpos : ∀ j, 0 < h j) (h0 : Tendsto h atTop (𝓝 0))
    (τ0 : 0 < τ) (hm : Tendsto (fun j => (m j : ℝ) * h j) atTop (𝓝 τ)) (hB : ∀ j, 1 ≤ B j) :
    Tendsto (fun j => share (γ * σ) (h j / σ) (m j) (B j)) atTop (𝓝 (left (γ * σ) (τ / σ))) ∧ left (γ * σ) (τ / σ) ≤ τ ^ 2 / (12 * σ ^ 2) := by
  refine ⟨share_limit (mul_pos hγ σ0) (fun j => div_pos (hpos j) σ0) (by simpa using h0.div_const σ) (div_pos τ0 σ0)
    ((hm.div_const σ).congr fun j => by ring) hB, ?_⟩
  refine ((left_short (mul_pos hγ σ0).le (div_pos τ0 σ0)).2).trans (le_of_eq ?_)
  field_simp

end RTS.EpoHeat
