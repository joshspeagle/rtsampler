import RTS.Models.PoissonModels.PotentialFamilies
import RTS.Models.PoissonModels.ModelTargetIntegrals

/-!
# The Poisson equation for models (paper: `thm:minibatch`, potentials whose derivatives need not be bounded)

`poisson`: let `L` be the potential of a `MdlDefs.Model`, `s = -∇L`, and let `g` be smooth with derivatives that grow more slowly than
`e^{θ (L(x) + ‖v‖²)}` for every `θ > 0`. Then for every friction `γ > 0` there is `φ` of the same kind with
`gen s γ φ = g - ∫ g d(π ⊗ N(0, I))`, where `π` has the density `e^{-L}`.

Proof. `levels` chooses truncated potentials `U j` (`MdlCutPot.tru`) that agree with `L` on balls of growing radius and are a constant plus
`‖x‖²` far out. They have common growth (`family`), so their kinetic chains are members of one family (`MdlCutMem.member`). The hypothesis
`MdlDefs.Limit E` gives a solution for the limit up to a constant, and the constant is the mean, because the generator has mean
zero (`MdlCutLaw.mean_zero`).
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace RTS.MdlCut

open DerivNorm ChainGenerator StepExpansion MinibatchInstances MdlDefs MdlCutTrunc MdlCutPot MdlCutDrift MdlCutMem MdlCutLaw

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {L : E → ℝ} {F : E → E}

/-- Admissible levels exist with `r j` above any given bound and tending to infinity. -/
theorem levels (hL : Continuous L) {r₀ : ℝ} (h0 : 1 ≤ r₀) :
    ∃ M r : ℕ → ℝ, (∀ j, r₀ ≤ r j ∧ j ≤ r j) ∧ ∀ j, Adm L (M j) (r j) := by
  have : ∀ j : ℕ, ∃ M, Adm L M (j + r₀) := fun j => by
    have j0 : (0 : ℝ) ≤ j := j.cast_nonneg
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) (1 + 2 * (j + r₀))).exists_bound_of_continuousOn hL.continuousOn
    refine ⟨max C (j + r₀), by linarith, le_max_right _ _, fun x hx => ?_⟩
    refine ((le_abs_self _).trans (hC x ?_)).trans (le_max_left _ _)
    rw [mem_closedBall_zero_iff]
    nlinarith [sq_nonneg (‖x‖ - 1)]
  choose M hM using this
  exact ⟨M, fun j => j + r₀, fun j => ⟨by simp, by linarith⟩, hM⟩

/-- The increase of `L` and of `‖x‖² / 2` along `F`, with one lower bound that tends to infinity. -/
theorem rate (h : Model L F) : ∃ (P : E → ℝ) (α : ℝ), 0 < α ∧ Continuous P ∧ Tendsto P (cocompact E) atTop ∧
    ∀ x, α * ‖F x‖ ^ 2 + P x ≤ fderiv ℝ L x (F x) ∧ α * ‖F x‖ ^ 2 + P x ≤ ⟪x, F x⟫ := by
  obtain ⟨α₁, h1, t1⟩ := h.inw
  obtain ⟨α₂, h2, t2⟩ := h.out
  obtain ⟨ℓ, hℓ⟩ := h.lip
  have cF : Continuous F := by
    refine (LipschitzWith.of_dist_le_mul (K := ⟨|ℓ|, abs_nonneg _⟩) fun x y => ?_).continuous
    rw [dist_eq_norm, dist_eq_norm]
    exact (hℓ x y).trans (mul_le_mul_of_nonneg_right (le_abs_self ℓ) (norm_nonneg _))
  have c1 : Continuous fun x => fderiv ℝ L x (F x) := (h.smooth.continuous_fderiv (by simp)).clm_apply cF
  refine ⟨fun x => min (fderiv ℝ L x (F x)) ⟪x, F x⟫ - min α₁ α₂ * ‖F x‖ ^ 2, min α₁ α₂, lt_min h1 h2,
    (c1.min (by fun_prop)).sub (by fun_prop), tendsto_atTop.mpr fun b => ?_, fun x => ?_⟩
  · filter_upwards [tendsto_atTop.mp t1 b, tendsto_atTop.mp t2 b] with x b1 b2
    have q := sq_nonneg ‖F x‖
    have a1 := mul_le_mul_of_nonneg_right (min_le_left α₁ α₂) q
    have a2 := mul_le_mul_of_nonneg_right (min_le_right α₁ α₂) q
    exact le_sub_iff_add_le.mpr (le_min (by linarith) (by linarith))
  · constructor
    · linarith [min_le_left (fderiv ℝ L x (F x)) ⟪x, F x⟫]
    · linarith [min_le_right (fderiv ℝ L x (F x)) ⟪x, F x⟫]

/-- The bound `‖F‖² ≤ C L` of a model also holds for the truncated potentials, with one constant. -/
theorem size {J : Type*} {M r : J → ℝ} (h : Model L F) (A : ∀ j, Adm L (M j) (r j)) :
    ∃ C : ℝ, ∀ j x, ‖F x‖ ^ 2 ≤ C * tru L (M j) (r j) x := by
  obtain ⟨ℓ, hℓ⟩ := h.lip
  obtain ⟨C, hC⟩ := h.size
  refine ⟨2 * |C| + 2 * ‖F 0‖ ^ 2 + 2 * ℓ ^ 2, fun j x => ?_⟩
  have T1 := one_le_tru (A j) h.one x
  have big : L x ≤ 2 * tru L (M j) (r j) x ∨ ‖x‖ ^ 2 ≤ tru L (M j) (r j) x := by
    rcases le_or_gt (L x) (2 * M j) with a | a
    · exact .inl (tru_near (A j) h.one a)
    · exact .inr (tru_far (A j) a)
  obtain ⟨T, hT⟩ : ∃ T, T = tru L (M j) (r j) x := ⟨_, rfl⟩
  rw [← hT] at T1 big ⊢
  have k1 : 0 ≤ 2 * |C| * T := by positivity
  have k2 : 0 ≤ (2 * ‖F 0‖ ^ 2 + 2 * ℓ ^ 2) * T := by positivity
  rcases big with a | a
  · have a1 : ‖F x‖ ^ 2 ≤ |C| * L x := (hC x).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith [h.one x]))
    have a2 := mul_le_mul_of_nonneg_left a (abs_nonneg C)
    linarith
  · have a1 : ‖F x‖ ≤ ‖F 0‖ + |ℓ| * ‖x‖ := by
      have b1 := (hℓ x 0).trans (mul_le_mul_of_nonneg_right (le_abs_self ℓ) (norm_nonneg _))
      rw [sub_zero] at b1
      linarith [norm_sub_norm_le (F x) (F 0)]
    have a2 : ‖F x‖ ^ 2 ≤ (‖F 0‖ + |ℓ| * ‖x‖) ^ 2 := by gcongr
    have a3 : (‖F 0‖ + |ℓ| * ‖x‖) ^ 2 ≤ 2 * ‖F 0‖ ^ 2 + 2 * ℓ ^ 2 * ‖x‖ ^ 2 := by
      have : (|ℓ| * ‖x‖) ^ 2 = ℓ ^ 2 * ‖x‖ ^ 2 := by rw [mul_pow, sq_abs]
      nlinarith [sq_nonneg (‖F 0‖ - |ℓ| * ‖x‖)]
    have a4 := mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ 2 * ℓ ^ 2)
    have a5 := mul_le_mul_of_nonneg_left T1 (by positivity : 0 ≤ 2 * ‖F 0‖ ^ 2)
    linarith

/-- **The truncated potentials have common growth**, and `F` is a common field. -/
theorem family (h : Model L F) : ∃ (P : E → ℝ) (α r₀ : ℝ), 1 ≤ r₀ ∧ ∀ M r : ℕ → ℝ, (∀ j, r₀ ≤ r j) →
    (∀ j, Adm L (M j) (r j)) → Fam (fun j => tru L (M j) (r j)) F P α := by
  obtain ⟨P, α, α0, cP, tP, hP⟩ := rate h
  obtain ⟨ρ, p, p0, hp, hρ⟩ := coercive cP tP 0
  refine ⟨P, α, 1 + ρ ^ 2, by linarith [sq_nonneg ρ], fun M r hr A => ?_⟩
  have low : ∀ B : ℝ, ∃ b, ∀ (j : ℕ) x, ‖x‖ ≤ B → tru L (M j) (r j) x ≤ b := fun B => by
    obtain ⟨b, hb⟩ := (isCompact_closedBall (0 : E) B).exists_bound_of_continuousOn h.smooth.continuous.continuousOn
    refine ⟨b + B ^ 2, fun j x hx => (tru_le (A j) h.one x).trans (add_le_add ?_ (by gcongr))⟩
    exact (le_abs_self _).trans (hb x (by simpa using hx))
  have inw : ∀ (j : ℕ) x, α * ‖F x‖ ^ 2 + P x ≤ fderiv ℝ (tru L (M j) (r j)) x (F x) := fun j x => by
    refine tru_inward h.smooth (A j) (hP x).1 (hP x).2 fun hx => ?_
    have : ρ < ‖x‖ := by
      by_contra c
      nlinarith [norm_nonneg x, not_lt.mp c, hr j]
    have := hρ x this
    positivity
  exact {
    smooth := fun j => tru_smooth h.smooth _ _
    one := fun j => one_le_tru (A j) h.one
    slow := sub_tru h A
    pos := sub_norm_tru h A
    low := low
    force := fun j => tru_force h (A j)
    lip := h.lip
    size := size h A
    α0 := α0
    inw := inw
    cont := cP
    top := tP }

/-- A test function cut off where `L > 2 M`. -/
noncomputable def cutg (L : E → ℝ) (M : ℝ) (g : E × E → ℝ) (z : E × E) : ℝ := chi (L z.1 / M) * g z

/-- **The truncated test functions** have derivatives that grow slowly relative to `V j` with common constants, if `L + ‖v‖² ≤ C V j`
where `L ≤ 2 M j`. -/
theorem sub_cutg (h : Model L F) {g : E × E → ℝ} (hg : SC (Nm L) g) {M : ℕ → ℝ} (M1 : ∀ j, 1 ≤ M j) {V : ℕ → E × E → ℝ}
    (V0 : ∀ j z, 0 ≤ V j z) {C : ℝ} (hC : 0 < C) (hV : ∀ j z, L z.1 ≤ 2 * M j → Nm L z ≤ C * V j z) (k : ℕ) :
    Sub (fun q : ℕ × (E × E) => V q.1 q.2) fun q => dn k (cutg L (M q.1) g) q.2 := by
  have cL : ContDiff ℝ ∞ fun z : E × E => L z.1 := h.smooth.comp contDiff_fst
  have N0 := Nm_nonneg h.one
  obtain ⟨c, c0, hc⟩ := dn_comp (Z := E × E) chi_smooth k
  have fst : ∀ z : E × E, dn k (fun z : E × E => L z.1) z ≤ dn k L z.1 := fun z => sum_le_sum fun i _ => by
    have e := (ContinuousLinearMap.fst ℝ E E).iteratedFDeriv_comp_right h.smooth z (i := i) (by exact_mod_cast le_top)
    change ‖iteratedFDeriv ℝ i (L ∘ ContinuousLinearMap.fst ℝ E E) z‖ ≤ _
    rw [e]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [prod_const, card_univ, Fintype.card_fin]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ℝ E E))
  have s1 : Sub (Nm L) fun z : E × E => dn k L z.1 := (sub_dn h k).swap (fun z : E × E => z.1) one_pos N0 fun z => by
    unfold Nm; linarith [sq_nonneg ‖z.2‖]
  have s2 : Sub (Nm L) (dn k g) := hg.2 k
  have s3 : Sub (Nm L) fun z : E × E => (k + 1) * 2 ^ k * (c * (1 + dn k L z.1) ^ k * dn k g z) :=
    (Sub.const N0 _).mul (((Sub.const N0 c).mul (((Sub.const N0 1).add s1).pow N0 k)).mul s2)
  refine s3.regions (fun q => q.2) hC (fun q => V0 q.1 q.2) fun q => ?_
  have M0 : 0 < M q.1 := by linarith [M1 q.1]
  rw [abs_of_nonneg (dn_nonneg _ _ _)]
  rcases le_or_gt (L q.2.1) (2 * M q.1) with a | a
  · refine .inl ⟨hV _ _ a, le_trans ?_ (le_abs_self _)⟩
    refine (dn_mul (chi_smooth.comp (cL.div_const _)) hg.1 k q.2).trans ?_
    have b := hc (fun z : E × E => L z.1) cL _ (M1 q.1) q.2 (by linarith [h.one q.2.1]) a
    have d := dn_nonneg k (fun z : E × E => L z.1) q.2
    have b' : dn k (fun z : E × E => chi (L z.1 / M q.1)) q.2 ≤ c * (1 + dn k L q.2.1) ^ k := b.trans (by gcongr; exact fst _)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right b' (dn_nonneg _ _ _)) (by positivity)
  · refine .inr ?_
    have e : cutg L (M q.1) g =ᶠ[𝓝 q.2] fun _ => 0 := by
      filter_upwards [continuousAt_const.eventually_lt cL.continuous.continuousAt a] with y hy
      rw [cutg, chi_zero ((le_div_iff₀ M0).mpr hy.le), zero_mul]
    rw [dn_congr e, dn_cst, norm_zero]
    have := V0 q.1 q.2
    positivity

variable [MeasurableSpace E] [BorelSpace E] {s : E → E} {γ : ℝ}

/-- **The Poisson equation for models.** For every `g` in the class of slow smooth functions there is a solution `φ` in the same class of
`gen s γ φ = g - ∫ g d(π ⊗ N(0, I))`. -/
theorem poisson (hL : Limit E) (h : Model L F) (hs : ∀ x w, fderiv ℝ L x w = -⟪s x, w⟫) (hγ : 0 < γ) :
    Solvable (Nm L) {0} (volume.tilted fun x => -L x) s γ := fun g hg => by
  have es : s = grd L := eq_grd hs
  have ss : ContDiff ℝ ∞ s := es ▸ grd_smooth h.smooth
  obtain ⟨P, α, r₀, r1, fam⟩ := family h
  obtain ⟨M, r, hr, A⟩ := levels h.smooth.continuous r1
  have H := fam M r (fun j => (hr j).1) A
  obtain ⟨c, a, ok, mem, bd⟩ := member H hγ
  let U : ℕ → E → ℝ := fun j => tru L (M j) (r j)
  -- the energies and the test functions agree with their limits on balls
  have inside : ∀ R : ℝ, ∃ J : ℕ, ∀ j ≥ J, ∀ x : E, ‖x‖ ≤ R → ‖x‖ ^ 2 < r j := fun R => by
    obtain ⟨J, hJ⟩ := exists_nat_gt (R ^ 2)
    refine ⟨J, fun j hj x hx => ?_⟩
    have a1 : ‖x‖ ^ 2 ≤ R ^ 2 := by gcongr
    have a2 : (J : ℝ) ≤ j := by exact_mod_cast hj
    linarith [(hr j).2]
  have lU : ∀ (j : ℕ) (x : E), ‖x‖ ^ 2 < r j → U j =ᶠ[𝓝 x] L := fun j x hx => by
    filter_upwards [(continuous_norm.pow 2).continuousAt.eventually_lt continuousAt_const hx] with y hy
    exact tru_eq (A j) hy.le
  have V0 : ∀ j z, 0 ≤ En a (U j) F z := fun j z => by
    linarith [(bd j z).1, H.one j z.1, sq_nonneg ‖z.2‖]
  have hV : ∀ (j : ℕ) (z : E × E), L z.1 ≤ 2 * M j → Nm L z ≤ 8 * En a (U j) F z := fun j z hz => by
    have a1 := tru_near (A j) h.one hz
    have a2 := (bd j z).1
    unfold Nm; linarith [sq_nonneg ‖z.2‖]
  choose G hG using fun k θ (hθ : 0 < θ) => sub_cutg h hg.1 (fun j => (A j).M1) V0 (by norm_num : (0 : ℝ) < 8) hV k θ hθ
  obtain ⟨Φ, hΦ⟩ := hL c ok γ hγ fun k θ => if hθ : 0 < θ then G k θ hθ else 0
  obtain ⟨φ, m, hφ, eq⟩ := hΦ (fun j => grd (U j)) (fun j => En a (U j) F) (fun j => cutg L (M j) g) s (En a L F) g mem
    (fun j => ⟨(chi_smooth.comp ((h.smooth.comp contDiff_fst).div_const _)).mul hg.1.1, fun k θ hθ z => by
      simp only [hθ, dif_pos]
      exact (le_abs_self _).trans ((hG k θ hθ).2 (j, z))⟩)
    (fun R => by
      obtain ⟨J, hJ⟩ := inside R
      exact ⟨J, fun j hj x hx => by rw [es]; exact (grd_congr (lU j x (hJ j hj x hx))).eq_of_nhds⟩)
    (fun R => by
      obtain ⟨J, hJ⟩ := inside R
      exact ⟨J, fun j hj z hz => by
        have := (lU j z.1 (hJ j hj z.1 ((norm_fst_le z).trans hz))).eq_of_nhds
        simp only [En, this]⟩)
    (fun R => by
      obtain ⟨J, hJ⟩ := inside R
      exact ⟨J, fun j hj z hz => by
        have b := hJ j hj z.1 ((norm_fst_le z).trans hz)
        have := (A j).ball z.1 (by linarith [(A j).r0])
        change chi (L z.1 / M j) * g z = g z
        rw [chi_one ((div_le_one (A j).M0).mpr this), one_mul]⟩)
    ss hg.1.1
  -- the solution grows slowly relative to `L + ‖v‖²`
  have up : ∀ z, En a L F z ≤ 2 * (1 + Nm L z) := fun z => by
    obtain ⟨J, hJ⟩ := inside ‖z.1‖
    have a1 := (lU J z.1 (hJ J le_rfl z.1 le_rfl)).eq_of_nhds
    have a2 := (bd J z).2
    have a3 : En a (U J) F z = En a L F z := by simp only [En, a1]
    change En a (U J) F z ≤ 2 * (U J z.1 + ‖z.2‖ ^ 2) at a2
    rw [a3, a1] at a2
    unfold Nm; linarith
  have tφ : Test (Nm L) {0} φ := by
    refine test_swap two_pos up ⟨⟨hφ.1, fun k θ hθ => ?_⟩, fun w hw z => ?_⟩
    · refine ⟨|Φ k θ|, abs_nonneg _, fun z => ?_⟩
      rw [abs_of_nonneg (dn_nonneg _ _ _)]
      exact (hφ.2 k θ hθ z).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (exp_pos _).le)
    · rw [Set.mem_singleton_iff.mp hw]
      exact congrArg φ (add_zero z)
  refine ⟨φ, tφ, fun z => ?_⟩
  -- the constant is the mean
  have pr := prob h
  have ig := sc_int h hg.1
  have mz := mean_zero h hs ss.continuous γ tφ.1
  simp only [eq] at mz
  rw [integral_sub ig (integrable_const m), integral_const, probReal_univ, one_smul] at mz
  have : m = ∫ y, g y ∂(volume.tilted fun x => -L x).prod (stdGaussian E) := by
    have : ∫ y, g y ∂law L = m := by linarith
    exact this.symm
  rw [eq z, ← this]

end RTS.MdlCut
