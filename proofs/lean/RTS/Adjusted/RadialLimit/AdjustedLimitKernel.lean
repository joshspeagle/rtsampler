import RTS.Basics.MarkovChains.SquaredJumpSharp
import RTS.Adjusted.Exactness.AdjustedKernel
import RTS.Adjusted.NoisyTests.NoisyTestChain
import RTS.Basics.MarkovChains.ChainsFiniteDimensional
import RTS.Adjusted.RadialLimit.RadialStepNoise

/-!
# The limit chain (paper: `res:radial-chain`)

`limK κ r c s` is the Metropolis kernel on pairs `(m, y)` with the proposal
`m' = -κ + (m + κ) r + √(1 - r²) ξ`, `y' = c y + s η`, `(ξ, η) ~ N(0, I_2)`, and the acceptance probability
`min {1, e^{κ (m' - m)}}`. For `r² ≤ 1` and `c² + s² = 1` it is reversible for `N(0, I_2)` (`limK_reversible`) and has the
Feller property (`limK_feller`). Its first component is the Metropolis chain `radK κ r` for `N(0, 1)` (`first_chain`).
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.LargeLimitChain

open LargeNoise LargeFeller ReversibleChain

local notation "N" => gaussianReal 0 1
abbrev R2 := EuclideanSpace ℝ (Fin 2)

/-! ### Rotations of a standard normal pair -/

theorem hasLaws : HasLaw (Prod.fst : ℝ × ℝ → ℝ) N (Measure.prod N N) ∧ HasLaw (Prod.snd : ℝ × ℝ → ℝ) N (Measure.prod N N) ∧
    IndepFun (Prod.fst : ℝ × ℝ → ℝ) Prod.snd (Measure.prod N N) :=
  ⟨⟨measurable_fst.aemeasurable, Measure.fst_prod⟩, ⟨measurable_snd.aemeasurable, Measure.snd_prod⟩,
    indepFun_prod (X := id) (Y := id) measurable_id measurable_id⟩

theorem comb_law {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) : (Measure.prod N N).map (fun p : ℝ × ℝ => a * p.1 + b * p.2) = N := by
  obtain ⟨h1, h2, ind⟩ := hasLaws
  have g1 := gaussianReal_const_mul h1 a
  have g2 := gaussianReal_const_mul h2 b
  have i := ind.comp (φ := fun y => a * y) (ψ := fun y => b * y) (by fun_prop) (by fun_prop)
  have := gaussianReal_add_gaussianReal_of_indepFun (X := fun p : ℝ × ℝ => a * p.1) (Y := fun p : ℝ × ℝ => b * p.2) i g1 g2
  have e : ((fun p : ℝ × ℝ => a * p.1) + fun p : ℝ × ℝ => b * p.2) = fun p => a * p.1 + b * p.2 := rfl
  rw [e] at this
  rw [this]; congr 1
  · simp
  · ext; simpa using hab

/-- The reflection `(x, ξ) ↦ (a x + b ξ, b x - a ξ)`, `a² + b² = 1`, preserves the standard normal law of the plane. -/
theorem reflect {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    (Measure.prod N N).map (fun p : ℝ × ℝ => (a * p.1 + b * p.2, b * p.1 - a * p.2)) = Measure.prod N N := by
  obtain ⟨h1, h2, ind⟩ := hasLaws
  have a1 := comb_law hab
  have a2 : (Measure.prod N N).map (fun p : ℝ × ℝ => b * p.1 - a * p.2) = N := by
    have := comb_law (a := b) (b := -a) (by rw [neg_sq]; linarith)
    simpa only [neg_mul, ← sub_eq_add_neg] using this
  have G : HasGaussianLaw (fun p : ℝ × ℝ => (p.1, p.2)) (Measure.prod N N) :=
    ind.hasGaussianLaw (h1.hasGaussianLaw) (h2.hasGaussianLaw)
  let T : ℝ × ℝ →L[ℝ] ℝ × ℝ := (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (b • ContinuousLinearMap.fst ℝ ℝ ℝ - a • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have G2 : HasGaussianLaw (fun p : ℝ × ℝ => (a * p.1 + b * p.2, b * p.1 - a * p.2)) (Measure.prod N N) := G.map T
  have L1 : MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 (Measure.prod N N) := h1.hasGaussianLaw.memLp_two
  have L2 : MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 (Measure.prod N N) := h2.hasGaussianLaw.memLp_two
  have v1 : Var[(Prod.fst : ℝ × ℝ → ℝ); Measure.prod N N] = 1 := by rw [h1.variance_eq]; simp
  have v2 : Var[(Prod.snd : ℝ × ℝ → ℝ); Measure.prod N N] = 1 := by rw [h2.variance_eq]; simp
  have c0 : cov[(Prod.fst : ℝ × ℝ → ℝ), Prod.snd; Measure.prod N N] = 0 := ind.covariance_eq_zero L1 L2
  have cv : cov[fun p : ℝ × ℝ => a * p.1 + b * p.2, fun p => b * p.1 - a * p.2; Measure.prod N N] = 0 := by
    have m1 := L1.const_mul a
    have m2 := L2.const_mul b
    have m3 := L1.const_mul b
    have m4 := L2.const_mul a
    have e1 : (fun p : ℝ × ℝ => a * p.1 + b * p.2) = (fun p => a * p.1) + fun p => b * p.2 := rfl
    have e2 : (fun p : ℝ × ℝ => b * p.1 - a * p.2) = (fun p => b * p.1) - fun p => a * p.2 := rfl
    rw [e1, e2, covariance_add_left m1 m2 (m3.sub m4), covariance_sub_right m1 m3 m4, covariance_sub_right m2 m3 m4]
    simp only [covariance_const_mul_left, covariance_const_mul_right, c0, covariance_comm Prod.snd Prod.fst,
      covariance_self measurable_fst.aemeasurable, covariance_self measurable_snd.aemeasurable, v1, v2]
    ring
  have I := G2.indepFun_of_covariance_eq_zero cv
  have := (indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)).mp I
  rw [this, a1, a2]

theorem coords {ι : Type*} [Fintype ι] {i j : ι} (hij : i ≠ j) :
    (Measure.pi fun _ : ι => N).map (fun y => (y i, y j)) = Measure.prod N N := by
  have I : iIndepFun (fun (i : ι) (y : ι → ℝ) => y i) (Measure.pi fun _ : ι => N) :=
    iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  have l : ∀ i : ι, (Measure.pi fun _ : ι => N).map (fun y => y i) = N := fun i => (measurePreserving_eval _ i).map_eq
  have := (indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable).mp
    (I.indepFun hij)
  rw [this, l, l]

/-- For a unit vector `(a, b)` and `v ~ N(0, I_3)` the pair `(a v_0 + b v_2, v_1)` is standard normal. -/
theorem pair3 {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    (stdGaussian R3).map (fun v => (a * v 0 + b * v 2, v 1)) = Measure.prod N N := by
  have I : iIndepFun (fun (i : Fin 3) (y : Fin 3 → ℝ) => y i) (Measure.pi fun _ : Fin 3 => N) :=
    iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  have J := (I.indepFun_prodMk (fun i => measurable_pi_apply i) 0 2 1 (by decide) (by decide)).comp
    (φ := fun p : ℝ × ℝ => a * p.1 + b * p.2) (ψ := id) (by fun_prop) measurable_id
  have e := (indepFun_iff_map_prod_eq_prod_map_map (by fun_prop)
    (measurable_id.comp (measurable_pi_apply (1 : Fin 3))).aemeasurable).mp J
  have l1 : (Measure.pi fun _ : Fin 3 => N).map ((fun p : ℝ × ℝ => a * p.1 + b * p.2) ∘ fun y => (y 0, y 2)) = N := by
    rw [← Measure.map_map (by fun_prop) (by fun_prop), coords (by decide), comb_law hab]
  have l2 : (Measure.pi fun _ : Fin 3 => N).map (id ∘ fun y : Fin 3 → ℝ => y 1) = N := (measurePreserving_eval _ 1).map_eq
  rw [l1, l2] at e
  rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (WithLp.measurable_toLp 2 _), ← e]
  rfl

theorem std2 : stdGaussian R2 = (Measure.prod N N).map fun p => !₂[p.1, p.2] := by
  rw [← map_pi_eq_stdGaussian, ← coords (ι := Fin 2) (i := 0) (j := 1) (by decide),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext y
  refine PiLp.ext fun i => ?_
  fin_cases i <;> rfl

/-- Two pairs of independent standard normal variables, regrouped. -/
theorem regroup {F : ℝ → ℝ → ℝ → ℝ → ℝ≥0∞} (hF : Measurable fun q : (ℝ × ℝ) × (ℝ × ℝ) => F q.1.1 q.1.2 q.2.1 q.2.2) :
    ∫⁻ x : ℝ × ℝ, ∫⁻ w : ℝ × ℝ, F x.1 x.2 w.1 w.2 ∂(Measure.prod N N) ∂(Measure.prod N N) =
      ∫⁻ v : ℝ × ℝ, ∫⁻ p : ℝ × ℝ, F p.1 v.1 p.2 v.2 ∂(Measure.prod N N) ∂(Measure.prod N N) := by
  have h1 : ∀ x : ℝ × ℝ, ∫⁻ w : ℝ × ℝ, F x.1 x.2 w.1 w.2 ∂(Measure.prod N N) = ∫⁻ ξ, ∫⁻ η, F x.1 x.2 ξ η ∂N ∂N := fun x =>
    lintegral_prod (fun w : ℝ × ℝ => F x.1 x.2 w.1 w.2) (hF.comp measurable_prodMk_left).aemeasurable
  have m1 : Measurable fun q : (ℝ × ℝ) × ℝ => ∫⁻ η, F q.1.1 q.1.2 q.2 η ∂N := by
    have : Measurable fun q : ((ℝ × ℝ) × ℝ) × ℝ => F q.1.1.1 q.1.1.2 q.1.2 q.2 :=
      hF.comp (f := fun q : ((ℝ × ℝ) × ℝ) × ℝ => (q.1.1, (q.1.2, q.2))) (by fun_prop)
    exact this.lintegral_prod_right'
  have m2 : Measurable fun x : ℝ × ℝ => ∫⁻ ξ, ∫⁻ η, F x.1 x.2 ξ η ∂N ∂N := m1.lintegral_prod_right'
  simp only [h1]
  rw [lintegral_prod _ m2.aemeasurable]
  have sw : ∀ a : ℝ, ∫⁻ b, ∫⁻ ξ, ∫⁻ η, F a b ξ η ∂N ∂N ∂N = ∫⁻ ξ, ∫⁻ b, ∫⁻ η, F a b ξ η ∂N ∂N ∂N := fun a =>
    lintegral_lintegral_swap (f := fun b ξ => ∫⁻ η, F a b ξ η ∂N)
      (m1.comp (f := fun q : ℝ × ℝ => ((a, q.1), q.2)) (by fun_prop)).aemeasurable
  simp only [sw]
  have m3 : Measurable fun q : (ℝ × ℝ) × (ℝ × ℝ) => F q.1.1 q.2.1 q.1.2 q.2.2 :=
    hF.comp (f := fun q : (ℝ × ℝ) × (ℝ × ℝ) => ((q.1.1, q.2.1), (q.1.2, q.2.2))) (by fun_prop)
  have m4 : Measurable fun q : ℝ × ℝ => ∫⁻ v : ℝ × ℝ, F q.1 v.1 q.2 v.2 ∂(Measure.prod N N) := m3.lintegral_prod_right'
  have h2 : ∀ a ξ : ℝ, ∫⁻ b, ∫⁻ η, F a b ξ η ∂N ∂N = ∫⁻ v : ℝ × ℝ, F a v.1 ξ v.2 ∂(Measure.prod N N) := fun a ξ =>
    (lintegral_prod (fun v : ℝ × ℝ => F a v.1 ξ v.2) (m3.comp (measurable_prodMk_left (x := (a, ξ)))).aemeasurable).symm
  simp only [h2]
  rw [← lintegral_prod (fun q : ℝ × ℝ => ∫⁻ v : ℝ × ℝ, F q.1 v.1 q.2 v.2 ∂(Measure.prod N N)) m4.aemeasurable]
  exact lintegral_lintegral_swap (f := fun (q : ℝ × ℝ) (v : ℝ × ℝ) => F q.1 v.1 q.2 v.2) m3.aemeasurable

/-! ### Detailed balance -/

/-- The shift of a standard normal law. -/
theorem shiftN (κ : ℝ) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F x ∂N = ∫⁻ m, F (m - κ) * ENNReal.ofReal (exp (κ * m - κ ^ 2 / 2)) ∂N := by
  have m2 : Measurable fun m => F (m - κ) * ENNReal.ofReal (exp (κ * m - κ ^ 2 / 2)) := by fun_prop
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hF,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) m2,
    ← lintegral_sub_right_eq_self (fun x => (gaussianPDF 0 1 * F) x) κ]
  refine lintegral_congr fun m => ?_
  simp only [Pi.mul_apply, gaussianPDF]
  have e : gaussianPDFReal 0 1 (m - κ) = gaussianPDFReal 0 1 m * exp (κ * m - κ ^ 2 / 2) := by
    simp only [gaussianPDFReal, NNReal.coe_one]
    have : exp (-(m - κ - 0) ^ 2 / (2 * 1)) = exp (-(m - 0) ^ 2 / (2 * 1)) * exp (κ * m - κ ^ 2 / 2) := by
      rw [← exp_add]; congr 1; ring
    rw [this]; ring
  rw [e, ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]; ring

/-- `m' = -κ + (m + κ) r + √(1 - r²) ξ`. -/
noncomputable def p0 (κ r : ℝ) (p : ℝ × ℝ) : ℝ := -κ + (p.1 + κ) * r + √(1 - r ^ 2) * p.2

theorem measurable_p0 (κ r : ℝ) : Measurable (p0 κ r) := by unfold p0; fun_prop

/-- The proposal of the radial mode is in detailed balance with `N(-κ, 1)`. -/
theorem balance {κ r : ℝ} (hr : r ^ 2 ≤ 1) {H : ℝ × ℝ → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ p, H (p0 κ r p, p.1) * ENNReal.ofReal (exp (κ * (p0 κ r p - p.1))) ∂(Measure.prod N N) =
      ∫⁻ p, H (p.1, p0 κ r p) ∂(Measure.prod N N) := by
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = √(1 - r ^ 2) := ⟨_, rfl⟩
  have hs : r ^ 2 + σ ^ 2 = 1 := by rw [hσ, sq_sqrt (by linarith)]; ring
  have mp := measurable_p0 κ r
  -- both sides in the variable `m = a + κ`
  have key : ∀ F : ℝ × ℝ → ℝ≥0∞, Measurable F → ∫⁻ p, F p ∂(Measure.prod N N) =
      ∫⁻ p : ℝ × ℝ, F (p.1 - κ, p.2) * ENNReal.ofReal (exp (κ * p.1 - κ ^ 2 / 2)) ∂(Measure.prod N N) := fun F hF => by
    have m2 : Measurable fun p : ℝ × ℝ => F (p.1 - κ, p.2) * ENNReal.ofReal (exp (κ * p.1 - κ ^ 2 / 2)) := by fun_prop
    rw [lintegral_prod_symm _ hF.aemeasurable, lintegral_prod_symm _ m2.aemeasurable]
    exact lintegral_congr fun y => shiftN κ (hF.comp measurable_prodMk_right)
  have mL : Measurable fun p : ℝ × ℝ => H (p0 κ r p, p.1) * ENNReal.ofReal (exp (κ * (p0 κ r p - p.1))) := by fun_prop
  have mR : Measurable fun p : ℝ × ℝ => H (p.1, p0 κ r p) := by fun_prop
  let Φ : ℝ × ℝ → ℝ≥0∞ := fun p => H (p.1 - κ, r * p.1 + σ * p.2 - κ) * ENNReal.ofReal (exp (κ * p.1 - κ ^ 2 / 2))
  have mΦ : Measurable Φ := by unfold Φ; fun_prop
  rw [key _ mL, key _ mR]
  have eR : ∀ p : ℝ × ℝ, H (p.1 - κ, p0 κ r (p.1 - κ, p.2)) * ENNReal.ofReal (exp (κ * p.1 - κ ^ 2 / 2)) = Φ p := fun p => by
    simp only [Φ, p0, ← hσ]
    congr 3; ring
  have eL : ∀ p : ℝ × ℝ, H (p0 κ r (p.1 - κ, p.2), p.1 - κ) * ENNReal.ofReal (exp (κ * (p0 κ r (p.1 - κ, p.2) - (p.1 - κ)))) *
      ENNReal.ofReal (exp (κ * p.1 - κ ^ 2 / 2)) = Φ (r * p.1 + σ * p.2, σ * p.1 - r * p.2) := fun p => by
    have a1 : (p0 κ r (p.1 - κ, p.2), p.1 - κ) =
        (r * p.1 + σ * p.2 - κ, r * (r * p.1 + σ * p.2) + σ * (σ * p.1 - r * p.2) - κ) := by
      refine Prod.ext ?_ ?_
      · simp only [p0, ← hσ]; ring
      · simp only; linear_combination (-p.1) * hs
    have a2 : κ * (p0 κ r (p.1 - κ, p.2) - (p.1 - κ)) + (κ * p.1 - κ ^ 2 / 2) = κ * (r * p.1 + σ * p.2) - κ ^ 2 / 2 := by
      simp only [p0, ← hσ]; ring
    rw [mul_assoc, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, a1, a2]
  simp only [eR]
  refine (lintegral_congr eL).trans ?_
  conv_rhs => rw [← reflect hs]
  exact (lintegral_map mΦ (by fun_prop)).symm

/-! ### The kernels -/

/-- The proposal of the pair. -/
noncomputable def prop (κ r c s : ℝ) (p : R2 × (ℝ × ℝ)) : R2 := !₂[p0 κ r (p.1 0, p.2.1), c * p.1 1 + s * p.2.2]

theorem measurable_prop (κ r c s : ℝ) : Measurable (prop κ r c s) := by
  have := measurable_p0 κ r
  unfold prop; fun_prop

noncomputable def propK (κ r c s : ℝ) : Kernel R2 R2 := (Kernel.id ×ₖ Kernel.const R2 (Measure.prod N N)).map (prop κ r c s)

instance (κ r c s : ℝ) : IsMarkovKernel (propK κ r c s) := by
  unfold propK; exact Kernel.IsMarkovKernel.map _ (measurable_prop κ r c s)

theorem lintegral_propK (κ r c s : ℝ) {g : R2 → ℝ≥0∞} (hg : Measurable g) (x : R2) :
    ∫⁻ y, g y ∂propK κ r c s x = ∫⁻ ω, g (prop κ r c s (x, ω)) ∂(Measure.prod N N) := by
  have m := measurable_prop κ r c s
  have m' : Measurable fun p => g (prop κ r c s p) := hg.comp m
  rw [propK, Kernel.map_apply _ m, lintegral_map hg m, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
    lintegral_prod _ m'.aemeasurable]
  exact lintegral_dirac' _ m'.lintegral_prod_right'

/-- The acceptance probability `min {1, e^{κ (m' - m)}}`. -/
noncomputable def accR (κ : ℝ) (z : R2 × R2) : ℝ≥0∞ := ENNReal.ofReal (min 1 (exp (κ * (z.2 0 - z.1 0))))

theorem measurable_accR (κ : ℝ) : Measurable (accR κ) := by unfold accR; fun_prop
theorem accR_le (κ : ℝ) (z : R2 × R2) : accR κ z ≤ 1 := by
  rw [accR, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (min_le_left _ _)

/-- The limit kernel. -/
noncomputable def limK (κ r c s : ℝ) : Kernel R2 R2 := TestChain.mh (propK κ r c s) (accR κ) (measurable_accR κ)

instance (κ r c s : ℝ) : IsMarkovKernel (limK κ r c s) := TestChain.isMarkov_mh (accR_le κ)

theorem lintegral_std2 {g : R2 → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ∂stdGaussian R2 = ∫⁻ p : ℝ × ℝ, g !₂[p.1, p.2] ∂(Measure.prod N N) := by
  rw [std2, lintegral_map hg (by fun_prop)]

theorem flip_limit {κ r c s : ℝ} (hr : r ^ 2 ≤ 1) (hc : c ^ 2 + s ^ 2 = 1) :
    FlipSymmetric (stdGaussian R2 ⊗ₘ propK κ r c s) Prod.swap fun z => κ * (z.1 0 - z.2 0) where
  measF := measurable_swap
  measW := by fun_prop
  invol := Prod.swap_swap
  odd z := by simp only [Prod.fst_swap, Prod.snd_swap]; ring
  cov f hf := by
    have mp := measurable_p0 κ r
    -- a double integral in the four coordinates
    have red : ∀ g : R2 × R2 → ℝ≥0∞, Measurable g → ∫⁻ z, g z ∂(stdGaussian R2 ⊗ₘ propK κ r c s) =
        ∫⁻ v : ℝ × ℝ, ∫⁻ p : ℝ × ℝ, g (!₂[p.1, v.1], !₂[p0 κ r p, c * v.1 + s * v.2]) ∂(Measure.prod N N)
          ∂(Measure.prod N N) := fun g hg => by
      have e1 : ∀ x : R2, ∫⁻ y, g (x, y) ∂propK κ r c s x =
          ∫⁻ ω : ℝ × ℝ, g (x, !₂[p0 κ r (x 0, ω.1), c * x 1 + s * ω.2]) ∂(Measure.prod N N) := fun x =>
        lintegral_propK κ r c s (hg.comp measurable_prodMk_left) x
      have m1 : Measurable fun q : R2 × (ℝ × ℝ) => g (q.1, !₂[p0 κ r (q.1 0, q.2.1), c * q.1 1 + s * q.2.2]) := by fun_prop
      have m2 : Measurable fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
          g (!₂[q.1.1, q.1.2], !₂[p0 κ r (q.1.1, q.2.1), c * q.1.2 + s * q.2.2]) := by fun_prop
      rw [Measure.lintegral_compProd hg]
      simp only [e1]
      rw [lintegral_std2 m1.lintegral_prod_right']
      exact regroup (F := fun a b ξ η => g (!₂[a, b], !₂[p0 κ r (a, ξ), c * b + s * η])) m2
    have mf : Measurable fun z : R2 × R2 => f (Prod.swap z) * ENNReal.ofReal (exp (-(κ * (z.1 0 - z.2 0)))) :=
      (hf.comp measurable_swap).mul (by fun_prop)
    rw [red _ mf, red _ hf]
    -- the radial coordinate for fixed `v`
    have st1 : ∀ v : ℝ × ℝ, ∫⁻ p : ℝ × ℝ, f (Prod.swap (!₂[p.1, v.1], !₂[p0 κ r p, c * v.1 + s * v.2])) *
        ENNReal.ofReal (exp (-(κ * ((!₂[p.1, v.1] : R2) 0 - (!₂[p0 κ r p, c * v.1 + s * v.2] : R2) 0)))) ∂(Measure.prod N N) =
        ∫⁻ p : ℝ × ℝ, f (!₂[p.1, c * v.1 + s * v.2], !₂[p0 κ r p, v.1]) ∂(Measure.prod N N) := fun v => by
      have mH : Measurable fun q : ℝ × ℝ => f (!₂[q.1, c * v.1 + s * v.2], !₂[q.2, v.1]) := by fun_prop
      refine Eq.trans (lintegral_congr fun p => ?_) (balance hr mH)
      simp only [Prod.swap_prod_mk]
      congr 3
      simp; ring
    simp only [st1]
    -- the tagged coordinate
    have mG : Measurable fun v : ℝ × ℝ => ∫⁻ p : ℝ × ℝ,
        f (!₂[p.1, v.1], !₂[p0 κ r p, c * v.1 + s * v.2]) ∂(Measure.prod N N) := by
      have : Measurable fun q : (ℝ × ℝ) × (ℝ × ℝ) => f (!₂[q.2.1, q.1.1], !₂[p0 κ r q.2, c * q.1.1 + s * q.1.2]) := by fun_prop
      exact this.lintegral_prod_right'
    refine Eq.trans (lintegral_congr fun v => lintegral_congr fun p => ?_) ((lintegral_map (μ := Measure.prod N N) mG
      (by fun_prop : Measurable fun p : ℝ × ℝ => (c * p.1 + s * p.2, s * p.1 - c * p.2))).symm.trans (by rw [reflect hc]))
    have : c * (c * v.1 + s * v.2) + s * (s * v.1 - c * v.2) = v.1 := by linear_combination v.1 * hc
    simp only [this]

/-- The limit chain is reversible for `N(0, I_2)`. -/
theorem limK_reversible {κ r c s : ℝ} (hr : r ^ 2 ≤ 1) (hc : c ^ 2 + s ^ 2 = 1) :
    (limK κ r c s).IsReversible (stdGaussian R2) := by
  refine TestChain.reversible (flip_limit hr hc) (accR_le κ) fun z => ?_
  simp only [accR, Prod.fst_swap, Prod.snd_swap]
  rw [← ENNReal.ofReal_mul (le_min zero_le_one (exp_pos _).le)]
  congr 1
  rw [min_mul_of_nonneg _ _ (exp_pos _).le, one_mul, ← exp_add, min_comm]
  congr 1
  · rw [show κ * (z.1 0 - z.2 0) + -(κ * (z.1 0 - z.2 0)) = 0 by ring, exp_zero]
  · congr 1; ring

/-! ### The radial mode alone -/

noncomputable def arP (κ r : ℝ) : Kernel ℝ ℝ := (Kernel.id ×ₖ Kernel.const ℝ N).map (p0 κ r)

instance (κ r : ℝ) : IsMarkovKernel (arP κ r) := by unfold arP; exact Kernel.IsMarkovKernel.map _ (measurable_p0 κ r)

theorem lintegral_arP (κ r : ℝ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) (x : ℝ) :
    ∫⁻ y, g y ∂arP κ r x = ∫⁻ ξ, g (p0 κ r (x, ξ)) ∂N := by
  have m := measurable_p0 κ r
  have m' : Measurable fun p => g (p0 κ r p) := hg.comp m
  rw [arP, Kernel.map_apply _ m, lintegral_map hg m, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
    lintegral_prod _ m'.aemeasurable]
  exact lintegral_dirac' _ m'.lintegral_prod_right'

noncomputable def acc1 (κ : ℝ) (z : ℝ × ℝ) : ℝ≥0∞ := ENNReal.ofReal (min 1 (exp (κ * (z.2 - z.1))))

theorem measurable_acc1 (κ : ℝ) : Measurable (acc1 κ) := by unfold acc1; fun_prop
theorem acc1_le (κ : ℝ) (z : ℝ × ℝ) : acc1 κ z ≤ 1 := by
  rw [acc1, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (min_le_left _ _)

/-- The Metropolis kernel of the radial mode: proposal `m' = -κ + (m + κ) r + √(1 - r²) ξ`, acceptance probability
`min {1, e^{κ (m' - m)}}`. -/
noncomputable def radK (κ r : ℝ) : Kernel ℝ ℝ := TestChain.mh (arP κ r) (acc1 κ) (measurable_acc1 κ)

instance (κ r : ℝ) : IsMarkovKernel (radK κ r) := TestChain.isMarkov_mh (acc1_le κ)

/-- It is a Metropolis kernel for `N(0, 1)`. -/
theorem radK_reversible {κ r : ℝ} (hr : r ^ 2 ≤ 1) : (radK κ r).IsReversible N := by
  have mp := measurable_p0 κ r
  have red : ∀ g : ℝ × ℝ → ℝ≥0∞, Measurable g → ∫⁻ z, g z ∂(N ⊗ₘ arP κ r) =
      ∫⁻ p : ℝ × ℝ, g (p.1, p0 κ r p) ∂(Measure.prod N N) := fun g hg => by
    have m1 : Measurable fun p : ℝ × ℝ => g (p.1, p0 κ r p) := by fun_prop
    rw [Measure.lintegral_compProd hg, lintegral_prod _ m1.aemeasurable]
    exact lintegral_congr fun x => lintegral_arP κ r (hg.comp measurable_prodMk_left) x
  have hΛ : FlipSymmetric (N ⊗ₘ arP κ r) Prod.swap fun z => κ * (z.1 - z.2) := by
    refine ⟨measurable_swap, by fun_prop, Prod.swap_swap, fun z => by simp only [Prod.fst_swap, Prod.snd_swap]; ring,
      fun f hf => ?_⟩
    have mf : Measurable fun z : ℝ × ℝ => f (Prod.swap z) * ENNReal.ofReal (exp (-(κ * (z.1 - z.2)))) :=
      (hf.comp measurable_swap).mul (by fun_prop)
    rw [red _ mf, red _ hf, ← balance hr hf]
    refine lintegral_congr fun p => ?_
    simp only [Prod.swap_prod_mk]
    congr 3; ring
  refine TestChain.reversible hΛ (acc1_le κ) fun z => ?_
  simp only [acc1, Prod.fst_swap, Prod.snd_swap]
  rw [← ENNReal.ofReal_mul (le_min zero_le_one (exp_pos _).le)]
  congr 1
  rw [min_mul_of_nonneg _ _ (exp_pos _).le, one_mul, ← exp_add, min_comm]
  congr 1
  · rw [show κ * (z.1 - z.2) + -(κ * (z.1 - z.2)) = 0 by ring, exp_zero]
  · congr 1; ring

/-- The first component of the limit kernel does not depend on the second one. -/
theorem first_marginal (κ r c s : ℝ) (x : R2) : (limK κ r c s x).map (fun y => y 0) = radK κ r (x 0) := by
  have m0 : Measurable fun y : R2 => y 0 := by fun_prop
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  have hg0 : Measurable fun y : R2 => g (y 0) := hg.comp m0
  have mp := measurable_p0 κ r
  have mA := measurable_acc1 κ
  have m1 : Measurable fun y : R2 => accR κ (x, y) * g (y 0) + (1 - accR κ (x, y)) * g (x 0) := by
    have := measurable_accR κ; fun_prop
  have m2 : Measurable fun y : ℝ => acc1 κ (x 0, y) * g y + (1 - acc1 κ (x 0, y)) * g (x 0) := by fun_prop
  rw [lintegral_map hg m0, limK, radK, TestChain.lintegral_mh (accR_le κ) x hg0, TestChain.lintegral_mh (acc1_le κ) (x 0) hg,
    lintegral_propK κ r c s m1, lintegral_arP κ r m2]
  have m3 : Measurable fun ξ : ℝ => acc1 κ (x 0, p0 κ r (x 0, ξ)) * g (p0 κ r (x 0, ξ)) +
      (1 - acc1 κ (x 0, p0 κ r (x 0, ξ))) * g (x 0) := m2.comp (mp.comp measurable_prodMk_left)
  have h := hasLaws.1
  conv_rhs => rw [← h.map_eq]
  rw [lintegral_map m3 measurable_fst]
  rfl

/-- If `ζ` is a chain with the limit kernel, then its first component is a chain with the kernel `radK`. -/
theorem first_chain {Ω : Type*} {m0 : MeasurableSpace Ω} {Q : Measure Ω} {ℱ : Filtration ℕ m0} {κ r c s : ℝ} {μ : Measure R2}
    {ζ : ℕ → Ω → R2} (C : Chain Q ℱ (limK κ r c s) μ ζ) :
    Chain Q ℱ (radK κ r) (μ.map fun y => y 0) fun k ω => ζ k ω 0 where
  adapted k := (by fun_prop : Measurable fun y : R2 => y 0).comp (C.adapted k)
  start := by
    rw [← C.start, Measure.map_map (by fun_prop) ((C.adapted 0).mono (ℱ.le 0) le_rfl)]; rfl
  next k A hA F hF := by
    have m0 : Measurable fun y : R2 => y 0 := by fun_prop
    have := C.next k _ (m0 hA) F hF
    refine this.trans (lintegral_congr fun ω => ?_)
    rw [← first_marginal κ r c s, Measure.map_apply m0 hA]

/-! ### Bounded functions under a kernel that chooses -/

theorem integral_draw {Z B : Type*} [MeasurableSpace Z] [MeasurableSpace B] {Ξ : Measure B} [IsProbabilityMeasure Ξ]
    {a : Z × B → ℝ≥0∞} {f g : Z × B → Z} (ha : Measurable a) (hf : Measurable f) (hg : Measurable g) (a1 : ∀ y, a y ≤ 1)
    {G : Z → ℂ} (hG : Measurable G) {C : ℝ} (bG : ∀ z, ‖G z‖ ≤ C) (z : Z) :
    ∫ z', G z' ∂ExactChain.draw Ξ a f g ha hf hg z =
      ∫ ω, ((a (z, ω)).toReal • G (f (z, ω)) + (1 - (a (z, ω)).toReal) • G (g (z, ω))) ∂Ξ := by
  have ma : Measurable fun ω => a (z, ω) := ha.comp measurable_prodMk_left
  have mf : Measurable fun ω => f (z, ω) := hf.comp measurable_prodMk_left
  have mg : Measurable fun ω => g (z, ω) := hg.comp measurable_prodMk_left
  have mb : Measurable fun ω => 1 - a (z, ω) := measurable_const.sub ma
  have e : ExactChain.draw Ξ a f g ha hf hg z = (Ξ.withDensity fun ω => a (z, ω)).map (fun ω => f (z, ω)) +
      (Ξ.withDensity fun ω => 1 - a (z, ω)).map fun ω => g (z, ω) := by
    refine Measure.ext_of_lintegral _ fun φ hφ => ?_
    have w1 : ∫⁻ ω, φ (f (z, ω)) ∂Ξ.withDensity (fun ω => a (z, ω)) = ∫⁻ ω, a (z, ω) * φ (f (z, ω)) ∂Ξ :=
      lintegral_withDensity_eq_lintegral_mul _ ma (hφ.comp mf)
    have w2 : ∫⁻ ω, φ (g (z, ω)) ∂Ξ.withDensity (fun ω => 1 - a (z, ω)) = ∫⁻ ω, (1 - a (z, ω)) * φ (g (z, ω)) ∂Ξ :=
      lintegral_withDensity_eq_lintegral_mul _ mb (hφ.comp mg)
    rw [ExactChain.lintegral_draw ha hf hg hφ, lintegral_add_measure, lintegral_map hφ mf, lintegral_map hφ mg, w1, w2]
    exact lintegral_add_left (ma.mul (hφ.comp mf)) _
  have fin : ∀ h : B → ℝ≥0∞, (∀ ω, h ω ≤ 1) → IsFiniteMeasure (Ξ.withDensity h) := fun h h1 =>
    isFiniteMeasure_withDensity ((lintegral_mono h1).trans_lt (by simp)).ne
  have f1 := fin _ fun ω => a1 (z, ω)
  have f2 := fin (fun ω => 1 - a (z, ω)) fun ω => tsub_le_self
  have i1 : Integrable (fun ω => (a (z, ω)).toReal • G (f (z, ω))) Ξ :=
    .of_bound (ma.ennreal_toReal.smul (hG.comp mf)).aestronglyMeasurable C (.of_forall fun ω => by
      rw [norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
      have := ENNReal.toReal_mono ENNReal.one_ne_top (a1 (z, ω))
      rw [ENNReal.toReal_one] at this
      exact (mul_le_of_le_one_left (norm_nonneg _) this).trans (bG _))
  have i2 : Integrable (fun ω => (1 - (a (z, ω)).toReal) • G (g (z, ω))) Ξ :=
    .of_bound ((measurable_const.sub ma.ennreal_toReal).smul (hG.comp mg)).aestronglyMeasurable C (.of_forall fun ω => by
      have := ENNReal.toReal_mono ENNReal.one_ne_top (a1 (z, ω))
      rw [ENNReal.toReal_one] at this
      rw [norm_smul, Real.norm_of_nonneg (by linarith)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [@ENNReal.toReal_nonneg (a (z, ω))])).trans (bG _))
  have ib : ∀ (μ : Measure Z) [IsFiniteMeasure μ], Integrable G μ := fun μ _ =>
    .of_bound hG.aestronglyMeasurable C (.of_forall bG)
  rw [e, integral_add_measure (ib _) (ib _), integral_map mf.aemeasurable hG.aestronglyMeasurable,
    integral_map mg.aemeasurable hG.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul ma (.of_forall fun ω => (a1 _).trans_lt ENNReal.one_lt_top),
    integral_withDensity_eq_integral_toReal_smul mb (.of_forall fun ω => tsub_le_self.trans_lt ENNReal.one_lt_top),
    integral_add i1 i2]
  congr 1
  refine integral_congr_ae (.of_forall fun ω => ?_)
  simp only
  rw [ENNReal.toReal_sub_of_le (a1 _) ENNReal.one_ne_top, ENNReal.toReal_one]

/-- The real acceptance probability. -/
noncomputable def al (κ : ℝ) (m m' : ℝ) : ℝ := min 1 (exp (κ * (m' - m)))

theorem al_mem (κ m m' : ℝ) : 0 ≤ al κ m m' ∧ al κ m m' ≤ 1 := ⟨le_min zero_le_one (exp_pos _).le, min_le_left _ _⟩

/-- Bounded functions under the limit kernel. -/
theorem integral_limK (κ r c s : ℝ) {G : R2 → ℂ} (hG : Measurable G) {C : ℝ} (bG : ∀ z, ‖G z‖ ≤ C) (x : R2) :
    ∫ y, G y ∂limK κ r c s x = ∫ ω, (al κ (x 0) (prop κ r c s (x, ω) 0) • G (prop κ r c s (x, ω)) +
      (1 - al κ (x 0) (prop κ r c s (x, ω) 0)) • G x) ∂(Measure.prod N N) := by
  have mp := measurable_prop κ r c s
  have mA := measurable_accR κ
  have ha : Measurable fun p : R2 × (ℝ × ℝ) => accR κ (p.1, prop κ r c s p) := by fun_prop
  have e : limK κ r c s x = ExactChain.draw (Measure.prod N N) (fun p => accR κ (p.1, prop κ r c s p)) (prop κ r c s) Prod.fst
      ha mp measurable_fst x := by
    refine Measure.ext_of_lintegral _ fun φ hφ => ?_
    have m1 : Measurable fun y : R2 => accR κ (x, y) * φ y + (1 - accR κ (x, y)) * φ x := by fun_prop
    rw [limK, TestChain.lintegral_mh (accR_le κ) x hφ, lintegral_propK κ r c s m1,
        ExactChain.lintegral_draw ha mp measurable_fst hφ]
  rw [e, integral_draw ha mp measurable_fst (fun p => accR_le κ _) hG bG]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  simp only [accR, al]
  rw [ENNReal.toReal_ofReal (le_min zero_le_one (exp_pos _).le)]

/-- The limit kernel has the Feller property. -/
theorem limK_feller (κ r c s : ℝ) : Feller (limK κ r c s) := fun f cf ⟨C, hC⟩ => by
  simp only [integral_limK κ r c s cf.measurable hC]
  have cp : Continuous (prop κ r c s) := by unfold prop p0; fun_prop
  have ca : Continuous fun q : R2 × (ℝ × ℝ) => al κ (q.1 0) (prop κ r c s q 0) := by unfold al; fun_prop
  have cF : Continuous fun q : R2 × (ℝ × ℝ) => al κ (q.1 0) (prop κ r c s q 0) • f (prop κ r c s q) +
      (1 - al κ (q.1 0) (prop κ r c s q 0)) • f q.1 := by fun_prop
  refine continuous_of_dominated (bound := fun _ => 2 * C) (fun x => ?_) (fun x => .of_forall fun ω => ?_) (integrable_const _)
    (.of_forall fun ω => ?_)
  · exact (cF.comp (by fun_prop : Continuous fun ω : ℝ × ℝ => (x, ω))).aestronglyMeasurable
  · obtain ⟨a0, a1⟩ := al_mem κ (x 0) (prop κ r c s (x, ω) 0)
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg a0, Real.norm_of_nonneg (by linarith)]
    have b1 := mul_le_of_le_one_left (norm_nonneg (f (prop κ r c s (x, ω)))) a1
    have b2 := mul_le_of_le_one_left (norm_nonneg (f x)) (by linarith : 1 - al κ (x 0) (prop κ r c s (x, ω) 0) ≤ 1)
    linarith [hC (prop κ r c s (x, ω)), hC x]
  · exact cF.comp (by fun_prop : Continuous fun x : R2 => (x, ω))

end RTS.LargeLimitChain
