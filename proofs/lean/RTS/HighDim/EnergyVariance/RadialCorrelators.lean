import RTS.Concentration.UTurn.SquaredCoordinateFlow
import RTS.Dynamics.GaussianEnergy.EnergyErrorLaw

/-!
# Correlators of the radial motion on the Gaussian (paper: `res:VarW-limit`)

`μ = (m - n)/√(2n)` with `n = D - 1` and `q = x·u` satisfy `μ' = q (1 + ε μ)`, `q' = -μ` in the time
`τ = ε t`, `ε = √(2/n)`. The correlators `E[μ₀^a μ_τ^i q_τ^j]` under `ρ₀` therefore satisfy a linear
hierarchy, and the invariance of `ρ₀` gives the moments of `μ` and `q` by recursion.
-/

open MeasureTheory Measure Real Set Metric ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.LargeCorr

open Sampler FlowMap FlowVarW GaussianStart LargeFlow LargeSquare

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

variable (E) in
/-- `n = D - 1` -/
noncomputable def nu : ℝ := (cod E : ℝ)

variable (E) in
/-- `ε = √(2/n)` -/
noncomputable def eps : ℝ := √(2 / nu E)

/-- The standardized squared angular momentum. -/
noncomputable def mu (z : Phase E) : ℝ := (mm z - nu E) / √(2 * nu E)

/-- `μ` and `q` at the time `τ = ε t` of the flow. -/
noncomputable def mf (τ : ℝ) (z : Phase E) : ℝ := mu (flow (G E) (τ / eps E) z)
noncomputable def qf (τ : ℝ) (z : Phase E) : ℝ := qq (flow (G E) (τ / eps E) z)

section param

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem one_le_nu (hD : 2 ≤ Module.finrank ℝ E) : 1 ≤ nu E := by
  rw [nu, cod]; exact_mod_cast (by omega : 1 ≤ Module.finrank ℝ E - 1)

theorem eps_pos (hD : 2 ≤ Module.finrank ℝ E) : 0 < eps E := by
  have := one_le_nu hD
  exact sqrt_pos.mpr (by positivity)

theorem eps_sq (hD : 2 ≤ Module.finrank ℝ E) : eps E ^ 2 = 2 / nu E := by
  have := one_le_nu hD
  exact sq_sqrt (by positivity)

theorem eps_le (hD : 2 ≤ Module.finrank ℝ E) : eps E ≤ 2 := by
  have h := one_le_nu hD
  have : 2 / nu E ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  rw [eps, sqrt_le_left (by norm_num)]; linarith

/-- `√(2n) = ε n`. -/
theorem sqrt_nu (hD : 2 ≤ Module.finrank ℝ E) : √(2 * nu E) = eps E * nu E := by
  have h := one_le_nu hD
  have e0 := eps_pos hD
  rw [sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  have := eps_sq hD
  field_simp at this
  linear_combination (-nu E) * this

theorem mm_eq (hD : 2 ≤ Module.finrank ℝ E) (z : Phase E) : mm z = nu E * (1 + eps E * mu z) := by
  have h := one_le_nu hD
  have e0 := eps_pos hD
  rw [mu, sqrt_nu hD]; field_simp; ring

end param

/-! ### The motion of `μ` and `q` -/

omit [MeasurableSpace E] [BorelSpace E] in
theorem qq_deriv (z : Phase E) (t : ℝ) : HasDerivAt (fun t => qq (flow (G E) t z))
    (1 - (cod E : ℝ)⁻¹ * mm (flow (G E) t z)) t := by
  obtain ⟨h1, h2⟩ := isRay_flow (F := G E) lip_G z t
  refine (h1.inner ℝ h2).congr_deriv ?_
  have n1 : ‖((flow (G E) t z).2 : E)‖ = 1 := norm_dir _
  simp only [tang, G, mm, qq, inner_sub_right, inner_smul_right, inner_neg_right,
    real_inner_self_eq_norm_sq, n1, real_inner_comm (flow (G E) t z).1]
  ring

omit [MeasurableSpace E] [BorelSpace E] in
theorem mm_deriv (z : Phase E) (t : ℝ) : HasDerivAt (fun t => mm (flow (G E) t z))
    (2 * (cod E : ℝ)⁻¹ * qq (flow (G E) t z) * mm (flow (G E) t z)) t := by
  obtain ⟨h1, -⟩ := isRay_flow (F := G E) lip_G z t
  refine ((h1.norm_sq).fun_sub ((qq_deriv z t).fun_pow 2)).congr_deriv ?_
  simp only [qq]; push_cast; ring

omit [MeasurableSpace E] [BorelSpace E] in
theorem mf_deriv (hD : 2 ≤ Module.finrank ℝ E) (z : Phase E) (τ : ℝ) :
    HasDerivAt (fun τ => mf τ z) (qf τ z * (1 + eps E * mf τ z)) τ := by
  have h := one_le_nu hD
  have e0 := eps_pos hD
  have es := eps_sq hD
  have hl : HasDerivAt (fun τ => τ / eps E) (1 / eps E) τ := (hasDerivAt_id' τ).div_const _
  have a := (((mm_deriv z (τ / eps E)).comp τ hl).sub_const (nu E)).div_const (√(2 * nu E))
  refine a.congr_deriv ?_
  rw [mm_eq hD, sqrt_nu hD]
  change 2 * (nu E)⁻¹ * qf τ z * (nu E * (1 + eps E * mf τ z)) * (1 / eps E) / (eps E * nu E) = _
  field_simp at es ⊢
  linear_combination (-(qf τ z * (1 + eps E * mf τ z))) * es

omit [MeasurableSpace E] [BorelSpace E] in
theorem qf_deriv (hD : 2 ≤ Module.finrank ℝ E) (z : Phase E) (τ : ℝ) :
    HasDerivAt (fun τ => qf τ z) (-mf τ z) τ := by
  have h := one_le_nu hD
  have e0 := eps_pos hD
  have hl : HasDerivAt (fun τ => τ / eps E) (1 / eps E) τ := (hasDerivAt_id' τ).div_const _
  refine ((qq_deriv z (τ / eps E)).comp τ hl).congr_deriv ?_
  rw [mm_eq hD]
  change (1 - (nu E)⁻¹ * (nu E * (1 + eps E * mf τ z))) * (1 / eps E) = _
  field_simp; ring

omit [MeasurableSpace E] [BorelSpace E] in
theorem mono_deriv (hD : 2 ≤ Module.finrank ℝ E) (z : Phase E) (i j : ℕ) (τ : ℝ) :
    HasDerivAt (fun τ => mf τ z ^ i * qf τ z ^ j) (i * (mf τ z ^ (i - 1) * qf τ z ^ (j + 1)) +
      i * eps E * (mf τ z ^ i * qf τ z ^ (j + 1)) - j * (mf τ z ^ (i + 1) * qf τ z ^ (j - 1))) τ := by
  refine (((mf_deriv hD z τ).fun_pow i).fun_mul ((qf_deriv hD z τ).fun_pow j)).congr_deriv ?_
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp; ring
  · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring

omit [MeasurableSpace E] [BorelSpace E] in
theorem zero_eq (z : Phase E) : mf 0 z = mu z ∧ qf 0 z = qq z := by
  simp [mf, qf, flow_zero lip_G]

/-! ### Domination -/

theorem bound (hD : 2 ≤ Module.finrank ℝ E) {T τ : ℝ} (hτ : |τ| ≤ T) (z : Phase E) :
    |mf τ z| ≤ (T / eps E + nu E + 1 + ‖z.1‖) ^ 2 ∧ |qf τ z| ≤ (T / eps E + nu E + 1 + ‖z.1‖) ^ 2 := by
  have h := one_le_nu hD
  have e0 := eps_pos hD
  have T0 : 0 ≤ T := (abs_nonneg _).trans hτ
  have x0 := norm_nonneg z.1
  have a : ‖(flow (G E) (τ / eps E) z).1‖ ≤ T / eps E + ‖z.1‖ := by
    have b := disp_flow lip_G (τ / eps E) z
    have c := norm_add_le ((flow (G E) (τ / eps E) z).1 - z.1) z.1
    rw [sub_add_cancel] at c
    have d : |τ / eps E| ≤ T / eps E := by rw [abs_div, abs_of_pos e0]; gcongr
    linarith
  obtain ⟨y, hy⟩ : ∃ y, y = flow (G E) (τ / eps E) z := ⟨_, rfl⟩
  rw [← hy] at a
  have y0 := norm_nonneg y.1
  have t0 : 0 ≤ T / eps E := by positivity
  have q1 : |qq y| ≤ ‖y.1‖ := by
    have := abs_real_inner_le_norm y.1 (y.2 : E)
    rwa [norm_dir, mul_one] at this
  obtain ⟨m1, m2⟩ := mm_bounds y
  have s1 : 1 ≤ √(2 * nu E) := by rw [one_le_sqrt]; linarith
  constructor
  · rw [mf, mu, ← hy, abs_div, abs_of_pos (by linarith : 0 < √(2 * nu E))]
    refine (div_le_self (abs_nonneg _) s1).trans ?_
    rw [abs_le]; constructor <;> nlinarith
  · rw [qf, ← hy]
    refine q1.trans ?_; nlinarith

theorem int_poly [Nontrivial E] {A : ℝ} (p : ℕ) :
    Integrable (fun z : Phase E => (A + ‖z.1‖) ^ p) (rho L0) := by
  rw [rho_L0]
  have h : Integrable (fun x : E => (A + ‖x‖) ^ p) (stdGaussian E) := by
    simp only [add_pow]
    exact integrable_finsetSum _ fun k _ => (((ChiMoments.integrable_norm (p - k)).const_mul (A ^ k)).mul_const _)
  exact h.comp_fst _

theorem measurable_mu : Measurable (mu : Phase E → ℝ) := (measurable_mm.sub_const _).div_const _

theorem measurable_qq : Measurable (qq : Phase E → ℝ) :=
  measurable_fst.inner measurable_snd.subtype_val

theorem measurable_mf (τ : ℝ) : Measurable (mf τ : Phase E → ℝ) :=
  measurable_mu.comp (measurable_flow_right lip_G _)

theorem measurable_qf (τ : ℝ) : Measurable (qf τ : Phase E → ℝ) :=
  measurable_qq.comp (measurable_flow_right lip_G _)

/-- The correlator `E[μ₀^a μ_τ^i q_τ^j]`. -/
noncomputable def co (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (a i j : ℕ) (τ : ℝ) : ℝ :=
  ∫ z, mu z ^ a * (mf τ z ^ i * qf τ z ^ j) ∂rho (L0 : E → ℝ)

theorem mono_bound (hD : 2 ≤ Module.finrank ℝ E) {T τ : ℝ} (hτ : |τ| ≤ T) (a i j : ℕ) (z : Phase E) :
    |mu z ^ a * (mf τ z ^ i * qf τ z ^ j)| ≤ (T / eps E + nu E + 1 + ‖z.1‖) ^ (2 * (a + i + j)) := by
  obtain ⟨b1, b2⟩ := bound hD hτ z
  have b0 := (bound hD (τ := 0) (T := T) (by simpa using (abs_nonneg _).trans hτ) z).1
  rw [(zero_eq z).1] at b0
  have p : 0 ≤ (T / eps E + nu E + 1 + ‖z.1‖) ^ 2 := sq_nonneg _
  rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_pow, pow_mul, pow_add, pow_add, mul_assoc]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) b0 a) (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) b1 i)
    (pow_le_pow_left₀ (abs_nonneg _) b2 j) (by positivity) (by positivity)) (by positivity) (by positivity)

theorem mono_meas (a i j : ℕ) (τ : ℝ) :
    Measurable fun z : Phase E => mu z ^ a * (mf τ z ^ i * qf τ z ^ j) :=
  (measurable_mu.pow_const a).mul (((measurable_mf τ).pow_const i).mul ((measurable_qf τ).pow_const j))

theorem mono_int (hD : 2 ≤ Module.finrank ℝ E) (a i j : ℕ) (τ : ℝ) :
    Integrable (fun z : Phase E => mu z ^ a * (mf τ z ^ i * qf τ z ^ j)) (rho L0) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  exact (int_poly _).mono' (mono_meas a i j τ).aestronglyMeasurable
    (.of_forall fun z => mono_bound hD le_rfl a i j z)

/-- The hierarchy of the correlators. -/
theorem co_deriv (hD : 2 ≤ Module.finrank ℝ E) (a i j : ℕ) (τ : ℝ) :
    HasDerivAt (co E a i j) (i * co E a (i - 1) (j + 1) τ + i * eps E * co E a i (j + 1) τ -
      j * co E a (i + 1) (j - 1) τ) τ := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have e0 := eps_pos hD
  obtain ⟨T, hT⟩ : ∃ T, T = |τ| + 1 := ⟨_, rfl⟩
  have hs : ∀ s ∈ ball τ 1, |s| ≤ T := fun s hs => by
    rw [mem_ball, dist_eq] at hs
    have := abs_sub_abs_le_abs_sub s τ
    rw [hT]; linarith
  have i1 := (mono_int hD a (i - 1) (j + 1) τ).const_mul (i : ℝ)
  have i2 := (mono_int hD a i (j + 1) τ).const_mul (i * eps E)
  have i3 := (mono_int hD a (i + 1) (j - 1) τ).const_mul (j : ℝ)
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := rho (L0 : E → ℝ))
    (F := fun τ z => mu z ^ a * (mf τ z ^ i * qf τ z ^ j))
    (F' := fun τ z => i * (mu z ^ a * (mf τ z ^ (i - 1) * qf τ z ^ (j + 1))) +
      i * eps E * (mu z ^ a * (mf τ z ^ i * qf τ z ^ (j + 1))) -
      j * (mu z ^ a * (mf τ z ^ (i + 1) * qf τ z ^ (j - 1)))) (x₀ := τ)
    (bound := fun z => i * (T / eps E + nu E + 1 + ‖z.1‖) ^ (2 * (a + (i - 1) + (j + 1))) +
      i * eps E * (T / eps E + nu E + 1 + ‖z.1‖) ^ (2 * (a + i + (j + 1))) +
      j * (T / eps E + nu E + 1 + ‖z.1‖) ^ (2 * (a + (i + 1) + (j - 1)))) (s := ball τ 1)
    (ball_mem_nhds τ one_pos) (.of_forall fun s => (mono_meas a i j s).aestronglyMeasurable)
    (mono_int hD a i j τ) ((i1.add i2).sub i3).aestronglyMeasurable
    (.of_forall fun z s h => by
      have b1 := mono_bound hD (hs s h) a (i - 1) (j + 1) z
      have b2 := mono_bound hD (hs s h) a i (j + 1) z
      have b3 := mono_bound hD (hs s h) a (i + 1) (j - 1) z
      rw [norm_eq_abs]
      refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
      · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg i)]; gcongr
      · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (i : ℝ) * eps E)]; gcongr
      · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg j)]; gcongr)
    (((int_poly _).const_mul _).add ((int_poly _).const_mul _) |>.add ((int_poly _).const_mul _))
    (.of_forall fun z s _ => ((mono_deriv hD z i j s).const_mul (mu z ^ a)).congr_deriv (by ring))).2
  refine key.congr_deriv ?_
  have s1 := integral_sub (i1.add i2) i3
  have s2 := integral_add i1 i2
  simp only [Pi.add_apply] at s1 s2
  rw [s1, s2, integral_const_mul, integral_const_mul, integral_const_mul]
  rfl

/-! ### Moments -/

/-- Under `ρ₀` the variables `m` and `q` are independent. -/
theorem indep_qm [Nontrivial E] : IndepFun (qq : Phase E → ℝ) mm (rho L0) := by
  obtain ⟨n, hn⟩ : ∃ n, Module.finrank ℝ E = n + 1 :=
    ⟨Module.finrank ℝ E - 1, by have := Module.finrank_pos (R := ℝ) (M := E); omega⟩
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ => gaussianReal 0 1
  let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω => ω i
  have hX : ∀ i, HasLaw (X i) (gaussianReal 0 1) P := fun i =>
    ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval_infinitePi _ i).map_eq⟩
  have hi : iIndepFun X P := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun i => measurable_pi_apply i)]
    have : (fun ω i => X i ω) = id := rfl
    rw [this, Measure.map_id]
    change Measure.infinitePi (fun _ => gaussianReal 0 1) = _
    congr 1
    funext i
    exact (hX i).map_eq.symm
  have law := law_qm (E := E) hn hX hi
  have mX : ∀ i, Measurable (X i) := fun i => measurable_pi_apply i
  obtain ⟨S, hS⟩ : ∃ S : (ℕ → ℝ) → ℝ, S = fun ω => ∑ k ∈ Finset.range n, X (k + 1) ω ^ 2 := ⟨_, rfl⟩
  have mS : Measurable S := by rw [hS]; exact Finset.measurable_fun_sum _ fun k _ => (mX _).pow_const 2
  have ind : IndepFun (X 0) S P := by
    have m0 : Measurable fun v : ({0} : Finset ℕ) → ℝ => v ⟨0, Finset.mem_singleton_self 0⟩ :=
      measurable_pi_apply (X := fun _ : ({0} : Finset ℕ) => ℝ) _
    have a := hi.indepFun_finset₀ {0} (Finset.image (· + 1) (Finset.range n))
      (by simp [Finset.disjoint_left]) fun i => (mX i).aemeasurable
    have b := a.comp (φ := fun v : ({0} : Finset ℕ) → ℝ => v ⟨0, Finset.mem_singleton_self 0⟩)
      (ψ := fun v => ∑ k : Finset.range n, v ⟨k.1 + 1, Finset.mem_image_of_mem _ k.2⟩ ^ 2) m0 (by fun_prop)
    have e : S = (fun v : (Finset.image (· + 1) (Finset.range n)) → ℝ => ∑ k : Finset.range n,
        v ⟨k.1 + 1, Finset.mem_image_of_mem _ k.2⟩ ^ 2) ∘ fun ω i => X i ω := by
      funext ω
      rw [hS]
      simp only [Function.comp]
      rw [← Finset.sum_coe_sort]
    rw [e]
    exact b
  have law' : (rho (L0 : E → ℝ)).map (fun z => (qq z, mm z)) = P.map fun ω => (X 0 ω, S ω) := by rw [law, hS]
  have mj : Measurable fun ω => (X 0 ω, S ω) := (mX 0).prodMk mS
  have f1 : (rho (L0 : E → ℝ)).map qq = P.map (X 0) := by
    have := congrArg (Measure.map Prod.fst) law'
    rwa [Measure.map_map measurable_fst measurable_qm, Measure.map_map measurable_fst mj] at this
  have f2 : (rho (L0 : E → ℝ)).map mm = P.map S := by
    have := congrArg (Measure.map Prod.snd) law'
    rwa [Measure.map_map measurable_snd measurable_qm, Measure.map_map measurable_snd mj] at this
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_qq.aemeasurable measurable_mm.aemeasurable, law', f1, f2]
  exact (indepFun_iff_map_prod_eq_prod_map_map (mX 0).aemeasurable mS.aemeasurable).mp ind

/-- The moments of `μ₀` and `q₀`. -/
noncomputable def mA (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (i : ℕ) : ℝ := ∫ z, mu z ^ i ∂rho (L0 : E → ℝ)
noncomputable def mB (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (j : ℕ) : ℝ := ∫ z, qq z ^ j ∂rho (L0 : E → ℝ)

theorem co_zero (hD : 2 ≤ Module.finrank ℝ E) (a i j : ℕ) : co E a i j 0 = mA E (a + i) * mB E j := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have h := (indep_qm (E := E)).symm.integral_fun_comp_mul_comp (f := fun m => ((m - nu E) / √(2 * nu E)) ^ (a + i))
    (g := fun q => q ^ j) measurable_mm.aemeasurable measurable_qq.aemeasurable
    (by fun_prop : Measurable _).aestronglyMeasurable (by fun_prop : Measurable _).aestronglyMeasurable
  rw [co, mA, mB]
  refine Eq.trans ?_ h
  refine integral_congr_ae (.of_forall fun z => ?_)
  beta_reduce
  rw [(zero_eq z).1, (zero_eq z).2, mu]; ring

/-- By the invariance of `ρ₀` the averages without the factor `μ₀` do not depend on the time. -/
theorem co_const (hD : 2 ≤ Module.finrank ℝ E) (i j : ℕ) (τ : ℝ) : co E 0 i j τ = mA E i * mB E j := by
  have h : co E 0 i j τ = co E 0 i j 0 := by
    have := int_pres (flow_G hD (τ / eps E)) (f := fun z : Phase E => mu z ^ i * qq z ^ j)
      ((measurable_mu.pow_const i).mul (measurable_qq.pow_const j))
    simp only [co, pow_zero, one_mul]
    simp only [(zero_eq _).1, (zero_eq _).2]
    exact this
  rw [h, co_zero hD, zero_add]

theorem rec_pair (hD : 2 ≤ Module.finrank ℝ E) (i j : ℕ) :
    i * (mA E (i - 1) + eps E * mA E i) * mB E (j + 1) = j * (mA E (i + 1) * mB E (j - 1)) := by
  have h := co_deriv hD 0 i j 0
  have c : co E 0 i j = fun _ => mA E i * mB E j := funext fun τ => co_const hD i j τ
  rw [c] at h
  have := h.unique (hasDerivAt_const 0 _)
  simp only [co_const hD] at this
  linear_combination this

theorem moments_zero (hD : 2 ≤ Module.finrank ℝ E) : mA E 0 = 1 ∧ mB E 0 = 1 ∧ mB E 2 = 1 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  refine ⟨by simp [mA], by simp [mB], ?_⟩
  have i : Integrable (fun z : Phase E => qq z ^ 2) (rho L0) := by
    have := mono_int hD 0 0 2 0
    simpa [zero_eq] using this
  rw [mB]
  rw [rho_L0] at i ⊢
  rw [integral_prod_symm _ i]
  have : ∀ u : Dir E, ∫ x : E, qq (x, u) ^ 2 ∂stdGaussian E = 1 := fun u => by
    have := SphereMoments.gauss_sq (u : E)
    rw [norm_dir, one_pow] at this; exact this
  simp [this]

/-- `E μ₀^{i+1} = i (E μ₀^{i-1} + ε E μ₀^i)`. -/
theorem mA_succ (hD : 2 ≤ Module.finrank ℝ E) (i : ℕ) : mA E (i + 1) = i * (mA E (i - 1) + eps E * mA E i) := by
  obtain ⟨-, b0, b2⟩ := moments_zero hD
  have := rec_pair hD i 1
  simp only [b2, b0, Nat.sub_self, Nat.cast_one, mul_one, one_mul] at this
  exact this.symm

/-- `E q₀^{j+1} = j E q₀^{j-1}`. -/
theorem mB_succ (hD : 2 ≤ Module.finrank ℝ E) (j : ℕ) : mB E (j + 1) = j * mB E (j - 1) := by
  obtain ⟨a0, -, -⟩ := moments_zero hD
  have a1 : mA E 1 = 0 := by simpa using mA_succ hD 0
  have a2 : mA E 2 = 1 := by simpa [a0, a1] using mA_succ hD 1
  have := rec_pair hD 1 j
  simp only [a0, a1, a2, Nat.sub_self, Nat.cast_one, mul_zero, add_zero, one_mul] at this
  exact this

/-! ### Bounds that hold at all times -/

theorem max_pow {x y w : ℝ} {i j p : ℕ} (h : 1 + i + j = 2 * p) :
    |x * (y ^ i * w ^ j)| ≤ x ^ (2 * p) + (y ^ (2 * p) + w ^ (2 * p)) := by
  obtain ⟨M, hM⟩ : ∃ M, M = max |x| (max |y| |w|) := ⟨_, rfl⟩
  have x1 : |x| ≤ M := hM ▸ le_max_left _ _
  have y1 : |y| ≤ M := hM ▸ (le_max_left _ _).trans (le_max_right _ _)
  have w1 : |w| ≤ M := hM ▸ (le_max_right _ _).trans (le_max_right _ _)
  have M0 : 0 ≤ M := (abs_nonneg _).trans x1
  have e : ∀ a : ℝ, a ^ (2 * p) = |a| ^ (2 * p) := fun a => by rw [pow_mul, pow_mul, sq_abs]
  have b : |x * (y ^ i * w ^ j)| ≤ M ^ (2 * p) := by
    rw [abs_mul, abs_mul, abs_pow, abs_pow, ← h, pow_add, pow_add, pow_one, mul_assoc]
    exact mul_le_mul x1 (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) y1 i) (pow_le_pow_left₀ (abs_nonneg _) w1 j)
      (by positivity) (by positivity)) (by positivity) M0
  refine b.trans ?_
  have p1 : 0 ≤ x ^ (2 * p) := by rw [e]; positivity
  have p2 : 0 ≤ y ^ (2 * p) := by rw [e]; positivity
  have p3 : 0 ≤ w ^ (2 * p) := by rw [e]; positivity
  rcases max_choice |x| (max |y| |w|) with h1 | h1
  · rw [hM, h1, ← e]; linarith
  · rcases max_choice |y| |w| with h2 | h2
    · rw [hM, h1, h2, ← e]; linarith
    · rw [hM, h1, h2, ← e]; linarith

/-- The correlators of even total degree are bounded by moments at all times. -/
theorem co_bound (hD : 2 ≤ Module.finrank ℝ E) {i j p : ℕ} (h : 1 + i + j = 2 * p) (τ : ℝ) :
    |co E 1 i j τ| ≤ 2 * mA E (2 * p) + mB E (2 * p) := by
  have i1 : Integrable (fun z : Phase E => mu z ^ (2 * p)) (rho L0) := by
    simpa using mono_int hD (2 * p) 0 0 0
  have i2 : Integrable (fun z : Phase E => mf τ z ^ (2 * p)) (rho L0) := by
    simpa using mono_int hD 0 (2 * p) 0 τ
  have i3 : Integrable (fun z : Phase E => qf τ z ^ (2 * p)) (rho L0) := by
    simpa using mono_int hD 0 0 (2 * p) τ
  have e2 : ∫ z, mf τ z ^ (2 * p) ∂rho (L0 : E → ℝ) = mA E (2 * p) := by
    have := co_const hD (2 * p) 0 τ
    simpa [co, (moments_zero hD).2.1] using this
  have e3 : ∫ z, qf τ z ^ (2 * p) ∂rho (L0 : E → ℝ) = mB E (2 * p) := by
    have := co_const hD 0 (2 * p) τ
    simpa [co, (moments_zero hD).1] using this
  have b := norm_integral_le_of_norm_le (i1.add (i2.add i3)) (f := fun z : Phase E => mu z ^ 1 *
    (mf τ z ^ i * qf τ z ^ j)) (.of_forall fun z => by
      rw [norm_eq_abs, pow_one]; exact max_pow h)
  have s1 := integral_add i1 (i2.add i3)
  have s2 := integral_add i2 i3
  simp only [Pi.add_apply] at s1 s2 b
  rw [s1, s2, e2, e3] at b
  rw [co, ← norm_eq_abs]
  refine b.trans_eq ?_
  rw [← mA]; ring

/-! ### The autocorrelation of `m` -/

/-- `r_m(S) = E[μ₀ μ_τ]` at `τ = ε S`. -/
theorem rm_eq (hD : 2 ≤ Module.finrank ℝ E) (S : ℝ) : rm E S = co E 1 1 0 (eps E * S) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have h := one_le_nu hD
  have e0 := eps_pos hD
  obtain ⟨n, hn⟩ : ∃ n, Module.finrank ℝ E = n + 1 := ⟨Module.finrank ℝ E - 1, by omega⟩
  have hnu : nu E = n := by rw [nu, cod, hn]; simp
  obtain ⟨m1, v⟩ := moments_mm hn
  have m2 : ∫ z, mm (flow (G E) S z) ∂rho (L0 : E → ℝ) = n := by
    rw [← m1]; exact int_pres (flow_G hD S) measurable_mm
  rw [rm, v, covariance, m1, m2, ← hnu, co]
  have es : eps E * S / eps E = S := by field_simp
  have : ∀ z : Phase E, (mm (flow (G E) S z) - nu E) * (mm z - nu E) =
      2 * nu E * (mu z ^ 1 * (mf (eps E * S) z ^ 1 * qf (eps E * S) z ^ 0)) := fun z => by
    have s0 : 0 < √(2 * nu E) := sqrt_pos.mpr (by linarith)
    have ss : √(2 * nu E) ^ 2 = 2 * nu E := sq_sqrt (by linarith)
    rw [mf, es, mu, mu]
    obtain ⟨s, hs⟩ : ∃ s, s = √(2 * nu E) := ⟨_, rfl⟩
    rw [← hs] at s0 ss ⊢
    rw [pow_zero, pow_one, pow_one, mul_one]
    field_simp
    linear_combination ((mm (flow (G E) S z) - nu E) * (mm z - nu E)) * ss
  simp only [this]
  rw [integral_const_mul]
  field_simp

end RTS.LargeCorr
