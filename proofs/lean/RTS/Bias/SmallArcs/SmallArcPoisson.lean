import RTS.Bias.SmallArcs.SmallArcPolynomials

/-!
# The Poisson equation of the refreshed Gaussian flow has a solution at small arcs (paper: `res:clean-series`)

`φ^DKD = 1/24 - 𝒜²R/24` on the Gaussian. The averages of `𝒜²R ∘ φ_S` are limits of second differences of the map
`S ↦ P_S (R - D)`, so the source `P_S φ - φ̄` lies in the closed subspace `Hz` on which `P_S` contracts
(`second_mem`), and the Neumann series gives the solution (`exists_sol`).
-/

open Real Set MeasureTheory Measure Filter Topology ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.CleanSeriesSource

open Sampler FlowMap RadialChain CleanSeriesPath CleanSeriesLip CleanSeriesGap CleanSeriesTaylor CleanSeriesMoments
    CleanSeriesPoly

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {c : ℝ}

/-- The polynomial `R - d`. -/
def LR (d : ℝ) : List (ℝ × ℕ × ℕ) := [(1, 1, 0), (-d, 0, 0)]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem ev_LR (d : ℝ) (z : Phase E) : ev (LR d) z = ‖z.1‖ ^ 2 - d := by simp [ev, evL, LR]; ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `𝒜²R = 2 - 2c (R - q²)`. -/
theorem ev_LR2 (c d : ℝ) (z : Phase E) : ev ((lieL c)^[2] (LR d)) z = 2 - 2 * c * (‖z.1‖ ^ 2 - ⟪z.1, (z.2 : E)⟫ ^ 2) := by
  change ev (lieL c (lieL c (LR d))) z = _
  simp [ev, evL, LR, lieL]; ring

variable [Nontrivial E] (hc : c * ((Module.finrank ℝ E : ℝ) - 1) = 1) (hD : 2 ≤ Module.finrank ℝ E)

include hc hD

/-- `R - D` as an element of `L²(π)`. -/
theorem gR_memLp : MemLp (fun x : E => ‖x‖ ^ 2 - Module.finrank ℝ E) 2 (stdGaussian E) := by
  obtain ⟨L, h⟩ := pow_cls (E := E) (lam := 1) one_pos 1
  have h1 := (Cls.memLp zero_le_one h).sub (memLp_const (Module.finrank ℝ E : ℝ))
  simp only [pow_one] at h1
  exact h1

theorem mean_R : ∫ x : E, (‖x‖ ^ 2 - Module.finrank ℝ E) ∂stdGaussian E = 0 := by
  have h := mom_succ hc hD 0
  have i : Integrable (fun x : E => ‖x‖ ^ 2) (stdGaussian E) := by
    have := (gR_memLp hc hD (E := E)).add (memLp_const (Module.finrank ℝ E : ℝ))
    refine (this.integrable (by norm_num)).congr (.of_forall fun x => ?_)
    simp
  rw [integral_sub i (integrable_const _)]
  rw [mom_zero, mom] at h
  simp only [zero_add, pow_one] at h
  rw [h]; simp

variable (E) in
/-- `R - D` in `L²(π)`. -/
noncomputable def gR : Lp ℝ 2 (stdGaussian E) := (gR_memLp hc hD (E := E)).toLp _

theorem gR_mem : gR E hc hD ∈ Hz E := by
  have D0 : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast (by omega : 0 < Module.finrank ℝ E)
  have l0 : 0 < lm E := by unfold lm; positivity
  obtain ⟨L, h⟩ := pow_cls (E := E) l0 1
  refine mem_Hz (L := L) (f := fun x => ‖x‖ ^ 2 - Module.finrank ℝ E) ⟨h.1, fun x y => ?_⟩ (mean_R hc hD) (MemLp.coeFn_toLp _)
  have := h.2 x y
  simpa using this

/-- The second difference of the flow. -/
theorem diff_id (d : ℝ) {S ε : ℝ} (e0 : ε ≠ 0) (z : Phase E) :
    (ε ^ 2)⁻¹ * ((‖(flow (pull c) (S + 2 * ε) z).1‖ ^ 2 - d) - 2 * (‖(flow (pull c) (S + ε) z).1‖ ^ 2 - d) +
      (‖(flow (pull c) S z).1‖ ^ 2 - d)) - ev ((lieL c)^[2] (LR d)) (flow (pull c) S z) =
    (ε ^ 2)⁻¹ * (rem c 3 (LR d) (2 * ε) (flow (pull c) S z) - 2 * rem c 3 (LR d) ε (flow (pull c) S z)) := by
  rw [flow_add (pull_lip c), flow_add (pull_lip c)]
  simp only [← ev_LR d, rem, Finset.sum_range_succ, Finset.sum_range_zero, Function.iterate_zero, id_eq, Function.iterate_one]
  norm_num [Nat.factorial]
  field_simp
  ring

/-- The average of `𝒜²R ∘ φ_S` lies in `Hz`. -/
theorem second_mem {S₀ : ℝ} (hg : ∀ S ∈ Icc 0 S₀, ∀ h ∈ Hz E, PP (flow_pres hc hD S) h ∈ Hz E)
    {S : ℝ} (hS : S ∈ Ico 0 S₀) (d : ℝ)
    (hd : d = Module.finrank ℝ E) :
    Av (Ko (flow_pres hc hD S) ((ev_memLp (E := E) ((lieL c)^[2] (LR d))).toLp _)) ∈ Hz E := by
  subst hd
  obtain ⟨g, hgd⟩ : ∃ g, g = gR E hc hD := ⟨_, rfl⟩
  have gm : g ∈ Hz E := by rw [hgd]; exact gR_mem hc hD
  obtain ⟨N, hN⟩ : ∃ N, N = nm E ((lieL c)^[3] (LR (Module.finrank ℝ E))) := ⟨_, rfl⟩
  have N0 : 0 ≤ N := by rw [hN]; exact nm_nonneg _
  let v := Av (Ko (flow_pres hc hD S) ((ev_memLp (E := E) ((lieL c)^[2] (LR (Module.finrank ℝ E)))).toLp _))
  let h : ℝ → Lp ℝ 2 (stdGaussian E) := fun ε =>
    (ε ^ 2)⁻¹ • (PP (flow_pres hc hD (S + 2 * ε)) g - (2 : ℝ) • PP (flow_pres hc hD (S + ε)) g + PP (flow_pres hc hD S) g)
  have ev1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), h ε ∈ Hz E := by
    have : Ioo (0 : ℝ) ((S₀ - S) / 2) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by linarith [hS.2])
    filter_upwards [this] with ε hε
    have m : ∀ S', S ≤ S' → S' ≤ S + 2 * ε → PP (flow_pres hc hD S') g ∈ Hz E := fun S' h1 h2 =>
      hg S' ⟨hS.1.trans h1, by linarith [hε.2]⟩ g gm
    exact (Hz E).smul_mem _ ((Hz E).add_mem ((Hz E).sub_mem (m _ (by linarith [hε.1]) le_rfl)
      ((Hz E).smul_mem _ (m _ (by linarith [hε.1]) (by linarith [hε.1])))) (m _ le_rfl (by linarith [hε.1])))
  have bd : ∀ ε : ℝ, 0 < ε → ‖h ε - v‖ ≤ 10 * N * ε := fun ε e0 => by
    have m2 := rem_memLp hc hD (E := E) 3 (LR (Module.finrank ℝ E)) (2 * ε)
    have m1 := rem_memLp hc hD (E := E) 3 (LR (Module.finrank ℝ E)) ε
    let X : Lp ℝ 2 (gp E) := (ε ^ 2)⁻¹ • (m2.toLp _ - (2 : ℝ) • m1.toLp _)
    have e1 : h ε - v = Av (Ko (flow_pres hc hD S) X) := by
      have lin : h ε = Av ((ε ^ 2)⁻¹ • (Ko (flow_pres hc hD (S + 2 * ε)) (JJ g) - (2 : ℝ) • Ko (flow_pres hc hD (S + ε)) (JJ g) +
          Ko (flow_pres hc hD S) (JJ g))) := by simp only [h, PP_apply, map_smul, map_sub, map_add]
      rw [lin, ← map_sub]
      congr 1
      have fJ : ∀ S', (Ko (flow_pres hc hD S') (JJ g) : Phase E → ℝ) =ᵐ[gp E]
          fun z => ‖(flow (pull c) S' z).1‖ ^ 2 - Module.finrank ℝ E := fun S' => by
        rw [hgd, gR, show JJ ((gR_memLp hc hD (E := E)).toLp _) = _ from Lp.toLp_compMeasurePreserving
            (gR_memLp hc hD) mp_pos, Ko_toLp]
        exact MemLp.coeFn_toLp _
      have fX : (Ko (flow_pres hc hD S) X : Phase E → ℝ) =ᵐ[gp E] fun z => (ε ^ 2)⁻¹ *
          (rem c 3 (LR (Module.finrank ℝ E)) (2 * ε) (flow (pull c) S z) -
              2 * rem c 3 (LR (Module.finrank ℝ E)) ε (flow (pull c) S z)) := by
        have : X = ((m2.sub (m1.const_mul 2)).const_mul (ε ^ 2)⁻¹).toLp _ := by
          simp only [X]
          rw [← MemLp.toLp_const_smul, ← MemLp.toLp_sub, ← MemLp.toLp_const_smul]
          rfl
        rw [this, Ko_toLp]
        exact MemLp.coeFn_toLp _
      have fv : (Ko (flow_pres hc hD S) ((ev_memLp (E := E) ((lieL c)^[2] (LR (Module.finrank ℝ E)))).toLp _) :
          Phase E → ℝ) =ᵐ[gp E]
          fun z => ev ((lieL c)^[2] (LR (Module.finrank ℝ E))) (flow (pull c) S z) := by
        rw [Ko_toLp]; exact MemLp.coeFn_toLp _
      refine Lp.ext ?_
      refine (Lp.coeFn_sub _ _).trans (EventuallyEq.trans ?_ fX.symm)
      filter_upwards [fv, Lp.coeFn_smul (ε ^ 2)⁻¹ (Ko (flow_pres hc hD (S + 2 * ε)) (JJ g) -
          (2 : ℝ) • Ko (flow_pres hc hD (S + ε)) (JJ g) +
          Ko (flow_pres hc hD S) (JJ g)), Lp.coeFn_add (Ko (flow_pres hc hD (S + 2 * ε)) (JJ g) -
              (2 : ℝ) • Ko (flow_pres hc hD (S + ε)) (JJ g))
          (Ko (flow_pres hc hD S) (JJ g)), Lp.coeFn_sub (Ko (flow_pres hc hD (S + 2 * ε)) (JJ g))
              ((2 : ℝ) • Ko (flow_pres hc hD (S + ε)) (JJ g)),
          Lp.coeFn_smul (2 : ℝ) (Ko (flow_pres hc hD (S + ε)) (JJ g)), fJ (S + 2 * ε), fJ (S + ε), fJ S]
              with z f1 f2 f3 f4 f5 f6 f7 f8
      rw [Pi.sub_apply, f1, f2, Pi.smul_apply, f3, Pi.add_apply, f4, Pi.sub_apply, f5, Pi.smul_apply,
          f6, f7, f8, smul_eq_mul, smul_eq_mul]
      exact diff_id hc hD _ e0.ne' z
    rw [e1]
    refine (norm_Av _).trans ?_
    rw [LinearIsometry.norm_map]
    have t2 := taylor hc hD (E := E) 3 (LR (Module.finrank ℝ E)) (S := 2 * ε) (by linarith)
    have t1 := taylor hc hD (E := E) 3 (LR (Module.finrank ℝ E)) (S := ε) e0.le
    rw [← hN] at t1 t2
    have e2 : ‖X‖ ≤ (ε ^ 2)⁻¹ * ((2 * ε) ^ 3 * N + 2 * (ε ^ 3 * N)) := by
      simp only [X]
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add t2 ?_)) (by positivity)
      rw [norm_smul, Real.norm_of_nonneg zero_le_two]
      exact mul_le_mul_of_nonneg_left t1 zero_le_two
    refine e2.trans (le_of_eq ?_)
    field_simp; ring
  have lim : Tendsto h (𝓝[>] (0 : ℝ)) (𝓝 v) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have l1 : Tendsto (fun ε : ℝ => 10 * N * ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have : Tendsto (fun ε : ℝ => 10 * N * ε) (𝓝 0) (𝓝 (10 * N * 0)) := (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ l1
    filter_upwards [self_mem_nhdsWithin] with ε e0
    exact bd ε e0
  exact Hz_closed.mem_of_tendsto lim ev1

omit [Nontrivial E] hc hD in
/-- Elements of `Hz` have mean zero. -/
theorem Hz_mean {h : Lp ℝ 2 (stdGaussian E)} (hh : h ∈ Hz E) : ∫ x, h x ∂stdGaussian E = 0 := by
  have m1 : MemLp (fun _ : E => (1 : ℝ)) 2 (stdGaussian E) := memLp_const 1
  have e : ∀ h : Lp ℝ 2 (stdGaussian E), ⟪m1.toLp _, h⟫ = ∫ x, h x ∂stdGaussian E := fun h => by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [m1.coeFn_toLp] with x hx
    rw [hx]; simp
  have cl : IsClosed {h : Lp ℝ 2 (stdGaussian E) | ⟪m1.toLp _, h⟫ = 0} := isClosed_eq (by fun_prop) continuous_const
  have : h ∈ {h : Lp ℝ 2 (stdGaussian E) | ⟪m1.toLp _, h⟫ = 0} := by
    have hh' : h ∈ closure (Dz E (lm_nonneg (E := E)) : Set (Lp ℝ 2 (stdGaussian E))) := hh
    refine closure_minimal ?_ cl hh'
    rintro g ⟨L, f, -, h0, hg⟩
    rw [mem_setOf_eq, e, integral_congr_ae hg, h0]
  rw [← e]; exact this

/-- `φ^DKD` on the Gaussian: `-1/24 + c m/12` with `m = R - q²`. -/
noncomputable def phG (c : ℝ) (z : Phase E) : ℝ := -(1 / 24) + c / 12 * (‖z.1‖ ^ 2 - ⟪z.1, (z.2 : E)⟫ ^ 2)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] hc hD in
theorem phG_cont : Continuous (phG c : Phase E → ℝ) := by unfold phG; fun_prop

theorem slice_cont {f : Phase E → ℝ} (hf : Continuous f) (S : ℝ) (x : E) :
    Continuous fun u : Dir E => f (flow (pull c) S (x, u)) :=
  hf.comp ((continuous_flow_right (pull_lip c) S).comp (continuous_const.prodMk continuous_id))

/-- **Existence.** For small arcs the Poisson equation with the source of `φ^DKD` has a solution in `Hz`. -/
theorem exists_sol {S₀ : ℝ} (S1 : S₀ ≤ 1)
    (hg : ∀ S ∈ Icc 0 S₀, ∀ h ∈ Hz E, ‖PP (flow_pres hc hD S) h‖ ≤ (1 - lm E * S ^ 2) * ‖h‖ ∧ PP (flow_pres hc hD S) h ∈ Hz E)
    {S : ℝ} (hS : S ∈ Ioo 0 S₀) : ∃ a : Lp ℝ 2 (stdGaussian E), a ∈ Hz E ∧ ∀ᵐ x ∂stdGaussian E,
      a x - ∫ u : Dir E, a (flow (pull c) S (x, u)).1 ∂unif E =
        ∫ u : Dir E, phG c (flow (pull c) S (x, u)) ∂unif E - ∫ u : Dir E, phG c (x, u) ∂unif E := by
  have D2 : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hD
  have l0 : 0 < lm E := by unfold lm; positivity
  have l1 : lm E ≤ 1 := by unfold lm; rw [div_le_one (by positivity)]; linarith
  have k0 : 0 < lm E * S ^ 2 := mul_pos l0 (pow_pos hS.1 2)
  have k1 : lm E * S ^ 2 ≤ 1 := by
    have := mul_le_mul l1 (pow_le_one₀ hS.1.le (hS.2.le.trans S1) (n := 2)) (sq_nonneg S) zero_le_one
    linarith
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = Module.finrank ℝ E := ⟨_, rfl⟩
  have hg' : ∀ S ∈ Icc 0 S₀, ∀ h ∈ Hz E, PP (flow_pres hc hD S) h ∈ Hz E := fun S hS h hh => (hg S hS h hh).2
  have mS := second_mem hc hD hg' ⟨hS.1.le, hS.2⟩ d hd
  have m0 := second_mem hc hD hg' ⟨le_rfl, hS.1.trans hS.2⟩ d hd
  obtain ⟨a, ha, h1⟩ := (solve k0 k1 (hg S ⟨hS.1.le, hS.2.le⟩)).1 _ ((Hz E).smul_mem (-(1 / 24) : ℝ) ((Hz E).sub_mem mS m0))
  refine ⟨a, ha, ?_⟩
  have fv : ∀ S, Av (Ko (flow_pres hc hD S) ((ev_memLp (E := E) ((lieL c)^[2] (LR d))).toLp _)) =ᵐ[stdGaussian E]
      fun x => ∫ u : Dir E, ev ((lieL c)^[2] (LR d)) (flow (pull c) S (x, u)) ∂unif E := fun S => by
    rw [Ko_toLp]; exact Av_ae _
  have h2 := congrArg (fun f : Lp ℝ 2 (stdGaussian E) => (f : E → ℝ)) h1
  filter_upwards [Lp.coeFn_sub a (PP (flow_pres hc hD S) a), PP_ae' (flow_pres hc hD S) a, fv S, fv 0,
    Lp.coeFn_smul (-(1 / 24) : ℝ) (Av (Ko (flow_pres hc hD S) ((ev_memLp (E := E) ((lieL c)^[2] (LR d))).toLp _)) -
      Av (Ko (flow_pres hc hD 0) ((ev_memLp (E := E) ((lieL c)^[2] (LR d))).toLp _))),
    Lp.coeFn_sub (Av (Ko (flow_pres hc hD S) ((ev_memLp (E := E) ((lieL c)^[2] (LR d))).toLp _)))
      (Av (Ko (flow_pres hc hD 0) ((ev_memLp (E := E) ((lieL c)^[2] (LR d))).toLp _)))] with x f1 f2 f3 f4 f5 f6
  rw [Pi.sub_apply, f2] at f1
  rw [← f1, h2, f5, Pi.smul_apply, f6, Pi.sub_apply, f3, f4, smul_eq_mul]
  have e : ∀ z : Phase E, phG c z = 1 / 24 + -(1 / 24) * ev ((lieL c)^[2] (LR d)) z := fun z => by
    rw [ev_LR2, phG]; ring
  have i1 : ∀ S, Integrable (fun u : Dir E => ev ((lieL c)^[2] (LR d)) (flow (pull c) S (x, u))) (unif E) := fun S =>
    SphereMoments.integrable_dir (slice_cont hc hD (ev_cont _) S x)
  have e2 : ∀ S, ∫ u : Dir E, phG c (flow (pull c) S (x, u)) ∂unif E =
      1 / 24 + -(1 / 24) * ∫ u : Dir E, ev ((lieL c)^[2] (LR d)) (flow (pull c) S (x, u)) ∂unif E := fun S => by
    simp only [e]
    rw [integral_add (integrable_const _) ((i1 S).const_mul _), integral_const_mul]; simp
  have e3 := e2 0
  simp only [flow_zero (pull_lip c)] at e3 ⊢
  rw [e2, e3]; ring

end RTS.CleanSeriesSource
