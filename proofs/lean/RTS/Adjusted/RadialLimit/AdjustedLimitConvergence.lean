import RTS.Adjusted.RadialLimit.AdjustedLimitChain

/-!
# Convergence of the adjusted ray tracer to the limit chain (paper: `res:radial-chain`)

`step_limit_of` reduces the convergence of one step to a deterministic limit along converging sequences of starts and noises.
`radial_chain` is the convergence of the finite-dimensional distributions of `((|x_k|² - D)/√(2D), (x_k)_0)` along the
adjusted ray tracer with full refreshes to those of the limit chain with `κ = √2 ℓ²/12` and `r = cos √2ϑ`.
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.LargeRadialLimit

open Sampler GaussianStart RadialStep Trajectory MartsLimit LargeTag LargeNoise LargeLimitChain LargeFeller ReversibleChain
open LargeRadialChain
open ProductStart (dir dir_of dir_meas dir_law)

local notation "N" => gaussianReal 0 1

set_option maxHeartbeats 1000000 in
/-- One step in high dimension from a deterministic limit. The noise is the image of a standard Gaussian vector `g`, the
acceptance probability is `min {1, e^{-w}}`, and along starts with `pr x_i → s` and noises with
`(x_i·g_i/√D, (g_i)_0, (|g_i|² - D)/√(2D)) → v` the energy error and the end converge to those of the limit proposal with
`ξ = α v_0 + β v_2` and `η = v_1`. -/
theorem step_limit_of {U : ℕ → Type*} [∀ n, MeasurableSpace (U n)] {Ξ : ∀ n, Measure (U n)} [∀ n, IsProbabilityMeasure (Ξ n)]
    {τ : ∀ n, LargeNoise.Sp n → U n} (mτ : ∀ n, Measurable (τ n)) (hτ : ∀ n, (stdGaussian (LargeNoise.Sp n)).map (τ n) = Ξ n)
    {w : ∀ n, LargeNoise.Sp n × U n → ℝ} {e : ∀ n, LargeNoise.Sp n × U n → LargeNoise.Sp n} (me : ∀ n, Measurable (e n))
    {a : ∀ n, LargeNoise.Sp n × U n → ℝ≥0∞} (ha : ∀ n p, a n p = ENNReal.ofReal (min 1 (exp (-w n p))))
    (ma : ∀ n, Measurable (a n)) {κ r c s' α β : ℝ} (hαβ : α ^ 2 + β ^ 2 = 1)
    (D : ∀ (n : ℕ → ℕ) (x g : ∀ i, LargeNoise.Sp (n i)) (s : R2) (v : R3), Tendsto n atTop atTop →
      Tendsto (fun i => pr (n i) (x i)) atTop (𝓝 s) → Tendsto (fun i => tri (n i) (x i) (g i)) atTop (𝓝 v) →
        Tendsto (fun i => w (n i) (x i, τ (n i) (g i))) atTop
          (𝓝 (κ * (s 0 - prop κ r c s' (s, (α * v 0 + β * v 2, v 1)) 0))) ∧
        Tendsto (fun i => pr (n i) (e (n i) (x i, τ (n i) (g i)))) atTop (𝓝 (prop κ r c s' (s, (α * v 0 + β * v 2, v 1))))) :
    StepLimit (fun n => pr n) (fun n => ExactChain.draw (Ξ n) (a n) (e n) Prod.fst (ma n) (me n) measurable_fst)
      (limK κ r c s') := by
  intro f cf ⟨C, hC⟩ n x s hn hx
  have aR : ∀ n p, (a n p).toReal = min 1 (exp (-w n p)) := fun n p => by
    rw [ha, ENNReal.toReal_ofReal (le_min zero_le_one (exp_pos _).le)]
  have a1 : ∀ n p, a n p ≤ 1 := fun n p => by
    rw [ha, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
  have a01 : ∀ n p, 0 ≤ (a n p).toReal ∧ (a n p).toReal ≤ 1 := fun n p => by
    rw [aR]; exact ⟨le_min zero_le_one (exp_pos _).le, min_le_left _ _⟩
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hC s)
  have mix : ∀ (q : ℝ) (A B : ℂ), 0 ≤ q → q ≤ 1 → ‖A‖ ≤ C → ‖B‖ ≤ C → ‖q • A + (1 - q) • B‖ ≤ C := fun q A B q0 q1 hA hB => by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg q0, Real.norm_of_nonneg (by linarith)]
    nlinarith
  let φ : R3 → ℝ × ℝ := fun v => (α * v 0 + β * v 2, v 1)
  have cφ : Continuous φ := by unfold φ; fun_prop
  let J : ∀ j, LargeNoise.Sp (n j) → ℂ := fun j g => (a (n j) (x j, τ (n j) g)).toReal •
      f (pr (n j) (e (n j) (x j, τ (n j) g))) +
    (1 - (a (n j) (x j, τ (n j) g)).toReal) • f (pr (n j) (x j))
  let L0 : ℝ × ℝ → ℂ := fun ω => al κ (s 0) (prop κ r c s' (s, ω) 0) • f (prop κ r c s' (s, ω)) +
    (1 - al κ (s 0) (prop κ r c s' (s, ω) 0)) • f s
  have cp : Continuous (prop κ r c s') := by unfold prop p0; fun_prop
  have cL0 : Continuous L0 := by unfold L0 al; fun_prop
  have mpr : ∀ j, Measurable (pr j) := measurable_pr
  have mJ : ∀ j, Measurable (J j) := fun j => by
    have m1 : Measurable fun g => (x j, τ (n j) g) := measurable_const.prodMk (mτ (n j))
    have m2 : Measurable fun g => (a (n j) (x j, τ (n j) g)).toReal := ((ma (n j)).comp m1).ennreal_toReal
    have m3 : Measurable fun g => f (pr (n j) (e (n j) (x j, τ (n j) g))) :=
        cf.measurable.comp ((mpr _).comp ((me (n j)).comp m1))
    exact (m2.smul m3).add ((measurable_const.sub m2).smul measurable_const)
  -- the integrals as integrals over the Gaussian vector
  have e1 : ∀ j, ∫ y, f (pr (n j) y) ∂ExactChain.draw (Ξ (n j)) (a (n j)) (e (n j)) Prod.fst (ma _) (me _) measurable_fst (x j) =
      ∫ g, J j g ∂stdGaussian (LargeNoise.Sp (n j)) := fun j => by
    have h := integral_draw (Ξ := Ξ (n j)) (ma (n j)) (me (n j)) measurable_fst (a1 (n j)) (G := fun y => f (pr (n j) y))
      (cf.measurable.comp (mpr _)) (fun z => hC _) (x j)
    rw [h, ← hτ, integral_map (mτ _).aemeasurable]
    have m1 : Measurable fun ω => (x j, ω) := measurable_prodMk_left (α := LargeNoise.Sp (n j)) (β := U (n j))
    have m2 : Measurable fun ω => (a (n j) (x j, ω)).toReal := ((ma (n j)).comp m1).ennreal_toReal
    have m3 : Measurable fun ω => f (pr (n j) (e (n j) (x j, ω))) := cf.measurable.comp ((mpr _).comp ((me (n j)).comp m1))
    have m4 : Measurable fun ω => (a (n j) (x j, ω)).toReal • f (pr (n j) (e (n j) (x j, ω))) +
        (1 - (a (n j) (x j, ω)).toReal) • f (pr (n j) (x j)) :=
      (m2.smul m3).add ((measurable_const.sub m2).smul measurable_const)
    exact m4.aestronglyMeasurable
  have e2 : ∫ y, f y ∂limK κ r c s' s = ∫ v, L0 (φ v) ∂stdGaussian R3 := by
    rw [integral_limK κ r c s' cf.measurable hC s, ← pair3 hαβ, integral_map (by fun_prop) cL0.aestronglyMeasurable]
  simp only [e1, e2]
  -- the noise
  have c0 : Tendsto (fun i => rad (n i) (x i)) atTop (𝓝 (s 0)) :=
    ((by fun_prop : Continuous fun v : R2 => v 0).tendsto s).comp hx
  have c1 : Tendsto (fun i => x i 0) atTop (𝓝 (s 1)) := ((by fun_prop : Continuous fun v : R2 => v 1).tendsto s).comp hx
  have T := noise hn (norm_lim hn c0) (c1.div_atTop (tendsto_sqrt_atTop.comp (D_tendsto hn)))
  have hν := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℂ (fun j => (measurable_tri _ _).aemeasurable)
    aemeasurable_id).mp T
  have conv : Conv (X := fun j => LargeNoise.Sp (n j)) (fun j => tri (n j) (x j)) J fun v => L0 (φ v) := fun m g v hm hg => by
    obtain ⟨d1, d2⟩ := D (fun i => n (m i)) (fun i => x (m i)) g s v (hn.comp hm) (hx.comp hm) hg
    have t1 : Tendsto (fun i => (a (n (m i)) (x (m i), τ (n (m i)) (g i))).toReal) atTop
        (𝓝 (al κ (s 0) (prop κ r c s' (s, φ v) 0))) := by
      simp only [aR]
      have cm : Continuous fun y : ℝ => min 1 (exp (-y)) := by fun_prop
      have := (cm.tendsto _).comp d1
      have h : min 1 (exp (-(κ * (s 0 - prop κ r c s' (s, (α * v 0 + β * v 2, v 1)) 0)))) =
          al κ (s 0) (prop κ r c s' (s, φ v) 0) := by
        rw [al]; congr 2; ring
      rw [h] at this
      exact this
    have t2 := (cf.tendsto _).comp d2
    have t3 := (cf.tendsto _).comp (hx.comp hm)
    exact (t1.smul t2).add ((t1.const_sub 1).smul t3)
  exact conv.integral (fun j => measurable_tri _ _) mJ (cL0.comp cφ) (B := C)
    (fun j g => mix _ _ _ (a01 _ _).1 (a01 _ _).2 (hC _) (hC _))
    (fun v => mix _ _ _ (al_mem _ _ _).1 (al_mem _ _ _).2 (hC _) (hC _)) (n := id) tendsto_id
    (ν := fun j => stdGaussian (LargeNoise.Sp (n j))) (μ := stdGaussian R3) fun h ch bh => by
      obtain ⟨B, hB⟩ := bh
      exact hν (BoundedContinuousFunction.ofNormedAddCommGroup h ch B hB)

/-! ### The ray tracer -/

/-- A fixed direction. -/
noncomputable def dir0 (n : ℕ) : Dir (LargeNoise.Sp n) := ⟨EuclideanSpace.single 0 1, by simp⟩

/-- One step of the adjusted ray tracer converges to one step of the limit chain, with `κ = √2 ℓ²/12` and `r = cos √2ϑ`. -/
theorem ray_step {ℓ ϑ : ℝ} (hℓ : 0 < ℓ) (hϑ : 0 < ϑ) :
    StepLimit (fun n => pr n) (trajK ℓ ϑ) (limK (kap ℓ) (cos (√2 * ϑ)) (cos ϑ) (sin ϑ)) := by
  obtain ⟨σ, hσ, hσ2⟩ : ∃ σ : ℝ, |sin (√2 * ϑ)| * σ = sin (√2 * ϑ) ∧ σ ^ 2 = 1 := by
    rcases le_total 0 (sin (√2 * ϑ)) with h | h
    · exact ⟨1, by rw [abs_of_nonneg h, mul_one], one_pow 2⟩
    · exact ⟨-1, by rw [abs_of_nonpos h]; ring, by norm_num⟩
  have sq : √(1 - cos (√2 * ϑ) ^ 2) = |sin (√2 * ϑ)| := by
    rw [← sqrt_sq_eq_abs]; congr 1; linarith [sin_sq_add_cos_sq (√2 * ϑ)]
  refine step_limit_of (τ := fun n => dir (dir0 n)) (fun n => dir_meas _) (fun n => dir_law _) (w := fun n => W ℓ ϑ n)
    (measurable_en ℓ ϑ) (fun n p => rfl) (measurable_acW ℓ ϑ) (α := σ) (β := 0) (by rw [hσ2]; norm_num)
    fun n x g s v hn hx hg => ?_
  have g0 : Tendsto (fun i => ⟪x i, g i⟫ / √((n i : ℝ) + 1)) atTop (𝓝 (v 0)) :=
    ((by fun_prop : Continuous fun v : R3 => v 0).tendsto v).comp hg
  have g1 : Tendsto (fun i => g i 0) atTop (𝓝 (v 1)) := ((by fun_prop : Continuous fun v : R3 => v 1).tendsto v).comp hg
  have g2 : Tendsto (fun i => rad (n i) (g i)) atTop (𝓝 (v 2)) :=
    ((by fun_prop : Continuous fun v : R3 => v 2).tendsto v).comp hg
  have nl := norm_lim hn g2
  -- the length of the Gaussian vector
  have len : Tendsto (fun i => √((n i : ℝ) + 1) / ‖g i‖) atTop (𝓝 1) := by
    have := (nl.sqrt).inv₀ (by simp)
    rw [sqrt_one, inv_one] at this
    refine this.congr fun i => ?_
    rw [sqrt_div (sq_nonneg _), sqrt_sq (norm_nonneg _), inv_div]
  have g00 : ∀ᶠ i in atTop, g i ≠ 0 := by
    filter_upwards [nl.eventually (lt_mem_nhds one_pos)] with i hi h
    rw [h] at hi; simp at hi
  have ha : Tendsto (fun i => ⟪x i, (dir (dir0 (n i)) (g i) : LargeNoise.Sp (n i))⟫) atTop (𝓝 (v 0)) := by
    have := g0.mul len
    rw [mul_one] at this
    refine this.congr' ?_
    filter_upwards [g00] with i hi
    have p : 0 < ‖g i‖ := norm_pos_iff.mpr hi
    have s0 : 0 < √((n i : ℝ) + 1) := sqrt_pos.mpr (by positivity)
    rw [dir_of _ hi, inner_smul_right]; field_simp
  have hb : Tendsto (fun i => √((n i : ℝ) + 1) * (dir (dir0 (n i)) (g i) : LargeNoise.Sp (n i)) 0) atTop (𝓝 (v 1)) := by
    have := g1.mul len
    rw [mul_one] at this
    refine this.congr' ?_
    filter_upwards [g00] with i hi
    rw [dir_of _ hi, PiLp.smul_apply, smul_eq_mul]; ring
  have hr : prop (kap ℓ) (cos (√2 * ϑ)) (cos ϑ) (sin ϑ) (s, (σ * v 0 + 0 * v 2, v 1)) 0 =
      -kap ℓ + (s 0 + kap ℓ) * cos (√2 * ϑ) + v 0 * sin (√2 * ϑ) := by
    change p0 _ _ _ = _
    rw [p0, sq]
    simp only
    linear_combination (v 0) * hσ
  have := det hℓ hϑ hn hx ha hb hr
  exact ⟨this.1, this.2⟩

variable {Ω : ℕ → Type*} {m0 : ∀ n, MeasurableSpace (Ω n)} {Q : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (Q n)]
  {ℱ : ∀ n, Filtration ℕ (m0 n)} {ν : ∀ n, Measure (LargeNoise.Sp n)} [∀ n, IsProbabilityMeasure (ν n)]
  {x : ∀ n, ℕ → Ω n → LargeNoise.Sp n} {Ω' : Type*} {m' : MeasurableSpace Ω'} {Q' : Measure Ω'} [IsProbabilityMeasure Q']
  {ℱ' : Filtration ℕ m'} {μ : Measure R2} [IsProbabilityMeasure μ] {ζ : ℕ → Ω' → R2}

/-- **`res:radial-chain` for the adjusted ray tracer.** Let `x⁽ᴰ⁾` be the positions of the adjusted ray tracer on `N(0, I_D)`
with a full refresh in every iteration, `h_⊥ = ℓ D^{-1/4}` and `K = ⌊ϑ/h_⊥ + 1/2⌋`, from starts for which
`((|x_0|² - D)/√(2D), (x_0)_0)` converges in law to `μ`. Then for every `m` the vectors of the pairs
`((|x_k|² - D)/√(2D), (x_k)_0)`, `k ≤ m`, converge in law to `(ζ_0, …, ζ_m)`, where `ζ` is the chain from `μ` with the proposal
`m' = -κ + (m + κ) cos √2ϑ + |sin √2ϑ| ξ`, `y' = y cos ϑ + η sin ϑ`, `κ = √2 ℓ²/12`, and the acceptance probability
`min {1, e^{κ(m' - m)}}`. -/
theorem radial_chain {ℓ ϑ : ℝ} (hℓ : 0 < ℓ) (hϑ : 0 < ϑ) (C : ∀ n, Chain (Q n) (ℱ n) (trajK ℓ ϑ n) (ν n) (x n))
    (C' : Chain Q' ℱ' (limK (kap ℓ) (cos (√2 * ϑ)) (cos ϑ) (sin ϑ)) μ ζ)
    (h0 : TendstoInDistribution (fun n => pr n) atTop (id : R2 → R2) ν μ) (m : ℕ) :
    TendstoInDistribution (fun n ω => WithLp.toLp 2 fun k : Fin (m + 1) => pr n (x n k ω)) atTop
      (fun ω => WithLp.toLp 2 fun k : Fin (m + 1) => ζ k ω) Q Q' :=
  fdd C C' measurable_pr (ray_step hℓ hϑ) (limK_feller _ _ _ _) h0 m

/-- The stationary start: for `x ~ N(0, I_D)` the pair `((|x|² - D)/√(2D), x_0)` converges in law to `N(0, I_2)`. -/
theorem stationary_start : TendstoInDistribution (fun n => pr n) atTop (id : R2 → R2) (fun n => stdGaussian (LargeNoise.Sp n))
    (stdGaussian R2) := by
  let y : ∀ n, LargeNoise.Sp n := fun n => √((n : ℝ) + 1) • EuclideanSpace.single (Fin.last n) (1 : ℝ)
  have h1 : Tendsto (fun j => ‖y j‖ ^ 2 / (((id j : ℕ) : ℝ) + 1)) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr fun n => ?_
    have p : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have n1 : ‖(EuclideanSpace.single (Fin.last n) (1 : ℝ) : LargeNoise.Sp n)‖ = 1 := by simp
    simp only [y, id]
    rw [norm_smul, n1, mul_one, Real.norm_of_nonneg (sqrt_nonneg _), sq_sqrt p.le, div_self p.ne']
  have h2 : Tendsto (fun j => y j 0 / √(((id j : ℕ) : ℝ) + 1)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (0 : Fin (n + 1)) ≠ Fin.last n := fun h => by have := congrArg Fin.val h; simp at this; omega
    simp [y, this]
  have T := noise (n := id) tendsto_id h1 h2
  have T2 := T.continuous_comp (g := fun v : R3 => (!₂[v 2, v 1] : R2)) (by fun_prop)
  refine ⟨fun n => (measurable_pr n).aemeasurable, aemeasurable_id, ?_⟩
  have e : (stdGaussian R3).map ((fun v : R3 => (!₂[v 2, v 1] : R2)) ∘ id) = (stdGaussian R2).map id := by
    have a := pair3 (a := 0) (b := 1) (by norm_num)
    rw [Measure.map_id, std2, ← a, Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1; funext v; simp
  have G := T2.tendsto
  rw [show ((stdGaussian R3).map ((fun v : R3 => (!₂[v 2, v 1] : R2)) ∘ id)).toProbabilityMeasure =
    ((stdGaussian R2).map id).toProbabilityMeasure from Subtype.ext e] at G
  exact G

end RTS.LargeRadialLimit
