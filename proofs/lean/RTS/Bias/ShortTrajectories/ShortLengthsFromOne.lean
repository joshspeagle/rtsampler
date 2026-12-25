import RTS.Bias.ShortTrajectories.FlowContractsL2

/-!
# From one trajectory length to all short lengths (paper: `thm:clean-general`)

`osc L S g` is the norm of `g(x_S) - g(x_0)` in `L²(ρ₀)`. The flow preserves `ρ₀`, so `osc` is subadditive in the length
(`osc_add`, `osc_nat`), and its square is `2 ⟨(I - P_S) g, g⟩` (`osc_sq`).

* `gap_of_contract`: a contraction of `L²(π)` on the mean-zero functions gives `osc L S g ≥ κ ‖g‖`.
* `gap_small`: such a bound for all lengths in one interval `(S₁, S₁ + δ]` gives `osc L S g ≥ c S ‖g‖` for every `S ≤ δ`.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal

namespace RTS.GapSmall

open Sampler FlowMap FlowSteps ShadowThm ShadowDensity BiasHarris BiasAbstract BiasKernel BiasMain BiasTame BiasSource BiasErgodic BiasPot ReversibleChain
  GapL2

section l2

variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} {F G : Z → ℝ}

theorem nrm (hF : MemLp F 2 μ) : ‖hF.toLp F‖ = √(∫ z, F z ^ 2 ∂μ) := by
  have : ‖hF.toLp F‖ ^ 2 = ∫ z, F z ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hF.coeFn_toLp] with z hz
    rw [hz]; simp [sq]
  rw [← this, sqrt_sq (norm_nonneg _)]

/-- The triangle inequality in `L²`. -/
theorem tri (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) : √(∫ z, (F z + G z) ^ 2 ∂μ) ≤ √(∫ z, F z ^ 2 ∂μ) + √(∫ z, G z ^ 2 ∂μ) := by
  rw [← nrm hF, ← nrm hG]
  have := nrm (hF.add hG)
  simp only [Pi.add_apply] at this
  rw [← this, MemLp.toLp_add]
  exact norm_add_le _ _

/-- The Cauchy-Schwarz inequality in `L²`. -/
theorem cs (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) : Integrable (fun z => F z * G z) μ ∧ |∫ z, F z * G z ∂μ| ≤ √(∫ z, F z ^ 2 ∂μ) * √(∫ z, G z ^ 2 ∂μ) := by
  refine ⟨hF.integrable_mul hG, ?_⟩
  have e : ⟪hF.toLp F, hG.toLp G⟫ = ∫ z, F z * G z ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hF.coeFn_toLp, hG.coeFn_toLp] with z h1 h2
    rw [h1, h2]; simp [mul_comm]
  rw [← e, ← nrm hF, ← nrm hG]
  exact abs_real_inner_le_norm _ _

end l2

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {L : E → ℝ} {m b M Γ γ : ℝ}

/-- The norm of `g(x_S) - g(x_0)` in `L²(ρ₀)`. -/
noncomputable def osc (L : E → ℝ) (S : ℝ) (g : E → ℝ) : ℝ := √(∫ z, (g (fl L S z).1 - g z.1) ^ 2 ∂rho L)

/-- The bound `κ ‖g‖ ≤ osc L S g` for the functions of mean zero. -/
def Gp (L : E → ℝ) (S κ : ℝ) : Prop := ∀ g : E → ℝ, MemLp g 2 (pos L) → ∫ x, g x ∂pos L = 0 → κ * √(∫ x, g x ^ 2 ∂pos L) ≤ osc L S g

variable [Nontrivial E]

theorem mp_pos : MeasurePreserving (Prod.fst : Phase E → E) (rho L) (pos L) := measurePreserving_fst

theorem mp_fl (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S : ℝ) : MeasurePreserving (fl L S) (rho L) (rho L) :=
  FlowInvariance.flow_target h.score hD S

theorem mem_fst {g : E → ℝ} (hg : MemLp g 2 (pos L)) : MemLp (fun z : Phase E => g z.1) 2 (rho L) := hg.comp_measurePreserving mp_pos

theorem mem_fl (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S : ℝ) {F : Phase E → ℝ} (hF : MemLp F 2 (rho L)) :
    MemLp (fun z => F (fl L S z)) 2 (rho L) := hF.comp_measurePreserving (mp_fl h hD S)

theorem int_fst {g : E → ℝ} (mg : AEStronglyMeasurable g (pos L)) : ∫ z : Phase E, g z.1 ∂rho L = ∫ x, g x ∂pos L := integral_mp mp_pos mg

theorem int_fl (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S : ℝ) {F : Phase E → ℝ} (mF : AEStronglyMeasurable F (rho L)) :
    ∫ z, F (fl L S z) ∂rho L = ∫ z, F z ∂rho L := integral_mp (mp_fl h hD S) mF

theorem osc_nonneg (S : ℝ) (g : E → ℝ) : 0 ≤ osc L S g := sqrt_nonneg _

theorem osc_sq' (S : ℝ) (g : E → ℝ) : osc L S g ^ 2 = ∫ z, (g (fl L S z).1 - g z.1) ^ 2 ∂rho L :=
  sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

omit [Nontrivial E] in
theorem fl_add (h : Tame L m b M Γ γ) (S T : ℝ) (z : Phase E) : fl L (S + T) z = fl L T (fl L S z) := flow_add (fld_lip h) S T z

omit [Nontrivial E] in
theorem fl_zero (h : Tame L m b M Γ γ) (z : Phase E) : fl L 0 z = z := flow_zero (fld_lip h) z

/-- **Subadditivity in the length.** The flow preserves `ρ₀`. -/
theorem osc_add (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S T : ℝ) {g : E → ℝ} (hg : MemLp g 2 (pos L)) :
    osc L (S + T) g ≤ osc L S g + osc L T g := by
  have m0 := mem_fst hg
  have m1 := mem_fl h hD S m0
  have m2 := mem_fl h hD T m0
  have m3 : MemLp (fun z => g (fl L T z).1 - g z.1) 2 (rho L) := m2.sub m0
  have m4 := mem_fl h hD S m3
  have t := tri (m1.sub m0) m4
  have e : ∫ z, (g (fl L T (fl L S z)).1 - g (fl L S z).1) ^ 2 ∂rho L = ∫ z, (g (fl L T z).1 - g z.1) ^ 2 ∂rho L :=
    int_fl h hD S (F := fun z => (g (fl L T z).1 - g z.1) ^ 2) (m3.aestronglyMeasurable.pow 2)
  simp only [Pi.sub_apply] at t
  unfold osc
  rw [← e]
  refine le_of_eq_of_le ?_ t
  congr 1
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [fl_add h]
  ring

theorem osc_nat (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S : ℝ) {g : E → ℝ} (hg : MemLp g 2 (pos L)) (n : ℕ) :
    osc L (n * S) g ≤ n * osc L S g := by
  induction n with
  | zero => simp [osc, fl_zero h]
  | succ n ih =>
    have e : ((n + 1 : ℕ) : ℝ) * S = n * S + S := by push_cast; ring
    rw [e]
    refine (osc_add h hD _ _ hg).trans ?_
    push_cast
    linarith

/-- The means over the direction are the integrals over the phase space. -/
theorem int_split (h : Tame L m b M Γ γ) {F : Phase E → ℝ} (hF : Integrable F (rho L)) :
    ∫ z, F z ∂rho L = ∫ x, ∫ u, F (x, u) ∂unif E ∂pos L := by
  haveI := h.prob
  exact integral_prod _ hF

/-- `osc² = 2 (‖g‖² - ⟨g, P_S g⟩)`. -/
theorem osc_sq (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S : ℝ) {g : E → ℝ} (hg : MemLp g 2 (pos L)) :
    osc L S g ^ 2 = 2 * (∫ x, g x ^ 2 ∂pos L - ∫ z, g z.1 * g (fl L S z).1 ∂rho L) := by
  have m0 := mem_fst hg
  have m1 := mem_fl h hD S m0
  have i0 := m0.integrable_sq
  have i1 := m1.integrable_sq
  have i2 := (cs m0 m1).1
  have e0 : ∫ z : Phase E, g z.1 ^ 2 ∂rho L = ∫ x, g x ^ 2 ∂pos L := int_fst (g := fun x => g x ^ 2) (hg.aestronglyMeasurable.pow 2)
  have e1 : ∫ z, g (fl L S z).1 ^ 2 ∂rho L = ∫ x, g x ^ 2 ∂pos L :=
    (int_fl h hD S (F := fun z => g z.1 ^ 2) (m0.aestronglyMeasurable.pow 2)).trans e0
  rw [osc_sq']
  have e : ∀ z, (g (fl L S z).1 - g z.1) ^ 2 = g (fl L S z).1 ^ 2 + g z.1 ^ 2 - 2 * (g z.1 * g (fl L S z).1) := fun z => by ring
  simp only [e]
  have s1 : ∫ z, (g (fl L S z).1 ^ 2 + g z.1 ^ 2 - 2 * (g z.1 * g (fl L S z).1)) ∂rho L =
      ∫ z, (g (fl L S z).1 ^ 2 + g z.1 ^ 2) ∂rho L - ∫ z, 2 * (g z.1 * g (fl L S z).1) ∂rho L := integral_sub (i1.add i0) (i2.const_mul 2)
  have s2 : ∫ z, (g (fl L S z).1 ^ 2 + g z.1 ^ 2) ∂rho L = ∫ z, g (fl L S z).1 ^ 2 ∂rho L + ∫ z : Phase E, g z.1 ^ 2 ∂rho L := integral_add i1 i0
  rw [s1, s2, integral_const_mul, e0, e1]; ring

/-- **A contraction gives a gap.** -/
theorem gap_of_contract (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {S ρ : ℝ} (r0 : 0 ≤ ρ) (r1 : ρ < 1)
    (H : ∀ f : E → ℝ, MemLp f 2 (pos L) → ∫ x, f x ∂pos L = 0 →
      ∫ x, (∫ u, f (fl L S (x, u)).1 ∂unif E) ^ 2 ∂pos L ≤ ρ ^ 2 * ∫ x, f x ^ 2 ∂pos L) : Gp L S √(1 - ρ) := by
  haveI := h.prob
  intro g hg g0
  have m0 := mem_fst hg
  have m1 := mem_fl h hD S m0
  have n0 : 0 ≤ ∫ x, g x ^ 2 ∂pos L := integral_nonneg fun _ => sq_nonneg _
  have i2 := (cs m0 m1).1
  have mP : MemLp (fun x => ∫ u, g (fl L S (x, u)).1 ∂unif E) 2 (pos L) := by
    have a : AEStronglyMeasurable (fun x => ∫ u, g (fl L S (x, u)).1 ∂unif E) (pos L) := m1.aestronglyMeasurable.integral_prod_right'
    rw [memLp_two_iff_integrable_sq a]
    refine (m1.integrable_sq.integral_prod_left).mono' (a.pow 2) ?_
    filter_upwards [m1.integrable_sq.prod_right_ae, m1.aestronglyMeasurable.prodMk_left] with x hx mx
    have v := variance_nonneg (fun u => g (fl L S (x, u)).1) (unif E)
    have mm : MemLp (fun u => g (fl L S (x, u)).1) 2 (unif E) := (memLp_two_iff_integrable_sq mx).mpr hx
    rw [variance_eq_sub mm] at v
    simp only [Pi.pow_apply] at v
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    linarith
  have e : ∫ z, g z.1 * g (fl L S z).1 ∂rho L = ∫ x, g x * ∫ u, g (fl L S (x, u)).1 ∂unif E ∂pos L := by
    rw [int_split h i2]
    exact integral_congr_ae (.of_forall fun x => integral_const_mul (g x) fun u => g (fl L S (x, u)).1)
  have b1 := (cs hg mP).2
  have b2 : √(∫ x, (∫ u, g (fl L S (x, u)).1 ∂unif E) ^ 2 ∂pos L) ≤ ρ * √(∫ x, g x ^ 2 ∂pos L) := by
    refine (sqrt_le_sqrt (H g hg g0)).trans (le_of_eq ?_)
    rw [sqrt_mul (sq_nonneg _), sqrt_sq r0]
  have b3 : ∫ z, g z.1 * g (fl L S z).1 ∂rho L ≤ ρ * ∫ x, g x ^ 2 ∂pos L := by
    rw [e]
    refine (le_abs_self _).trans (b1.trans ((mul_le_mul_of_nonneg_left b2 (sqrt_nonneg _)).trans (le_of_eq ?_)))
    rw [mul_left_comm, mul_self_sqrt n0]
  have b4 := osc_sq h hD S hg
  refine abs_le_of_sq_le_sq' ?_ (osc_nonneg S g) |>.2
  rw [mul_pow, sq_sqrt (by linarith), sq_sqrt n0, b4]
  nlinarith

/-- **All short lengths.** A bound for the lengths in `(S₁, S₁ + δ]` gives a bound of the order `S` for the lengths `S ≤ δ`. -/
theorem gap_small (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {S₁ δ κ : ℝ} (S1 : 0 ≤ S₁) (δ0 : 0 < δ) (κ0 : 0 < κ)
    (H : ∀ S, S₁ < S → S ≤ S₁ + δ → Gp L S κ) : ∃ c : ℝ, 0 < c ∧ ∀ S, 0 < S → S ≤ δ → Gp L S (c * S) := by
  refine ⟨κ / (S₁ + δ), by positivity, fun S S0 hS g hg g0 => ?_⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌊(S₁ + δ) / S⌋₊ := ⟨_, rfl⟩
  have p : 0 ≤ (S₁ + δ) / S := by positivity
  have n1 : (n : ℝ) ≤ (S₁ + δ) / S := by rw [hn]; exact Nat.floor_le p
  have n2 : (S₁ + δ) / S < n + 1 := by rw [hn]; exact Nat.lt_floor_add_one _
  rw [le_div_iff₀ S0] at n1
  rw [div_lt_iff₀ S0] at n2
  have k := H (n * S) (by nlinarith) n1 g hg g0
  have k2 := k.trans (osc_nat h hD S hg n)
  have o := osc_nonneg (L := L) S g
  have q := sqrt_nonneg (∫ x, g x ^ 2 ∂pos L)
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  calc κ * S * √(∫ x, g x ^ 2 ∂pos L) = S * (κ * √(∫ x, g x ^ 2 ∂pos L)) := by ring
    _ ≤ S * (n * osc L S g) := mul_le_mul_of_nonneg_left k2 S0.le
    _ = n * S * osc L S g := by ring
    _ ≤ (S₁ + δ) * osc L S g := mul_le_mul_of_nonneg_right n1 o
    _ = _ := by ring

end RTS.GapSmall
