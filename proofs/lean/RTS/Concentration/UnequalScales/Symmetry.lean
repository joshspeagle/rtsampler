import RTS.Dynamics.PolarGaussian.SphereMoments
import RTS.Concentration.UnequalScales.LawOfTheState

/-!
# Symmetries of the sampler, and the size of the state

This file belongs to `prop:f-unequal-steps`, the bias of the steps for unequal curvatures, in the second online appendix of the constant-speed
paper.

* `stateLaw_map`: the law of the state after `n` passes does not change under the isometries that commute with the curvatures. These are for example the
  reflection `x ↦ -x` and the exchange of two coordinates of the same group.
* `state_size`: the second moment of `|x_n|² / D` has a bound that does not depend on the dimension.
* `variance_eq`: the variance of a coordinate, times the fraction of its group, is the mean of the group average of the squares.
-/

open Filter Topology Set Real MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
open RTS.CoordProb RTS.CoordPath

namespace RTS.UnequalScales

/-! ### One pass: isometries and speed -/

section pass

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem turn_map (T : E ≃ₗᵢ[ℝ] E) (h : ℝ) (v g : E) : turn h (T v) (T g) = T (turn h v g) := by
  have d : delta h (T g) = delta h g := by rw [delta, delta, T.norm_map]
  have c : cosine (T v) (T g) = cosine v g := by rw [cosine, cosine, T.norm_map, ← map_smul, ← map_smul, T.inner_map_map]
  rw [turn, turn, Z, Z, d, c, T.norm_map]
  simp only [map_smul, map_add]

theorem rescale_map (T : E ≃ₗᵢ[ℝ] E) (v w : E) : rescale (T v) (T w) = T (rescale v w) := by
  unfold rescale
  by_cases h : w = 0
  · rw [ite_eq_left h, ite_eq_left (by rw [h, map_zero])]
  · have h' : T w ≠ 0 := by simpa using h
    rw [ite_eq_right h, ite_eq_right h', T.norm_map, map_smul]

/-- A pass commutes with every isometry `T` that commutes with the score. -/
theorem pass_map (T : E ≃ₗᵢ[ℝ] E) {s : E → E} (hs : ∀ x, s (T x) = T (s x)) (h γr σ : ℝ) (z : State E) (ω : E × E) :
    pass h γr (noisy s σ) (T z.1, T z.2) (T ω.1, T ω.2) = (T (pass h γr (noisy s σ) z ω).1, T (pass h γr (noisy s σ) z ω).2) := by
  obtain ⟨x, v⟩ := z; obtain ⟨ζ, ξ⟩ := ω
  have a : mid h (T x, T v) = T (mid h (x, v)) := by change T x + (h / 2) • T v = T (x + (h / 2) • v); rw [map_add, map_smul]
  obtain ⟨y, hy⟩ : ∃ y, y = mid h (x, v) := ⟨_, rfl⟩
  have b : noisy s σ (T ζ) (T y) = T (noisy s σ ζ y) := by rw [noisy, noisy, hs, map_add, map_smul]
  obtain ⟨v', hv'⟩ : ∃ v', v' = turn h v (noisy s σ ζ y) := ⟨_, rfl⟩
  have c : step h (noisy s σ ζ) (x, v) = (y + (h / 2) • v', v') := by rw [step, ← hy, ← hv']
  have c' : step h (noisy s σ (T ζ)) (T x, T v) = (T (y + (h / 2) • v'), T v') := by
    change (mid h (T x, T v) + (h / 2) • turn h (T v) (noisy s σ (T ζ) (mid h (T x, T v))), turn h (T v) (noisy s σ (T ζ) (mid h (T x, T v)))) = _
    rw [a, ← hy, b, turn_map, ← hv', map_add, map_smul]
  change refresh γr h (step h (noisy s σ (T ζ)) (T x, T v)) (T ξ) =
    (T (refresh γr h (step h (noisy s σ ζ) (x, v)) ξ).1, T (refresh γr h (step h (noisy s σ ζ) (x, v)) ξ).2)
  rw [c, c']
  refine Prod.ext rfl ?_
  change rescale (T v') (T v' + √(2 * γr * h) • T ξ) = T (rescale v' (v' + √(2 * γr * h) • ξ))
  rw [← rescale_map, map_add, map_smul]

/-- The turn keeps the speed `√D`. -/
theorem norm_turn (h : ℝ) {v : E} (g : E) (dE : 0 < dim E) (hv : ‖v‖ = √(dim E)) : ‖turn h v g‖ = √(dim E) := by
  obtain ⟨r, hr⟩ : ∃ r, r = √(dim E) := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr]; exact sqrt_pos.mpr dE
  obtain ⟨u, hu⟩ : ∃ u, u = r⁻¹ • v := ⟨_, rfl⟩
  have u1 : ‖u‖ = 1 := by rw [hu, norm_smul, hv, ← hr, norm_inv, norm_of_nonneg r0.le, inv_mul_cancel₀ r0.ne']
  obtain ⟨e, he⟩ : ∃ e, e = ‖g‖⁻¹ • g := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = delta h g := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = ⟪u, e⟫ := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = u + (sinh δ + (cosh δ - 1) * c) • e := ⟨_, rfl⟩
  have t : turn h v g = r • (cosh δ + c * sinh δ)⁻¹ • w := by rw [turn, Z, cosine, ← hr, ← hu, ← he, ← hδ, ← hc, hw]
  have n : c ^ 2 ≤ 1 ∧ ‖w‖ ^ 2 = (cosh δ + c * sinh δ) ^ 2 := by
    rcases eq_or_ne g 0 with hg | hg
    · have e0 : e = 0 := by rw [he, hg, smul_zero]
      have c0 : c = 0 := by rw [hc, e0, inner_zero_right]
      have δ0 : δ = 0 := by rw [hδ, hg, delta, norm_zero, mul_zero, zero_div]
      rw [hw, e0, c0, δ0, smul_zero, add_zero, u1, cosh_zero]; norm_num
    · have e1 : ‖e‖ = 1 := by rw [he, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg)]
      have c1 : |c| ≤ 1 := by have := abs_real_inner_le_norm u e; rwa [u1, e1, mul_one, ← hc] at this
      refine ⟨by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg c) c1, ?_⟩
      rw [hw, norm_add_sq_real, u1, real_inner_smul_right, ← hc, norm_smul, e1, mul_one, norm_eq_abs, sq_abs]
      linear_combination (c ^ 2 - 1) * cosh_sq δ
  have z0 : cosh δ + c * sinh δ ≠ 0 := fun h0 => by
    have a : cosh δ ^ 2 = c ^ 2 * sinh δ ^ 2 := by rw [show cosh δ = -(c * sinh δ) by linarith]; ring
    nlinarith [cosh_sq δ, mul_nonneg (sub_nonneg.mpr n.1) (sq_nonneg (sinh δ))]
  have nw : ‖w‖ = |cosh δ + c * sinh δ| := by rw [← sqrt_sq (norm_nonneg w), n.2, sqrt_sq_eq_abs]
  rw [t, norm_smul, norm_smul, norm_inv, norm_of_nonneg r0.le, norm_eq_abs, nw, inv_mul_cancel₀ (abs_ne_zero.mpr z0), mul_one, hr]

theorem norm_rescale {v : E} (w : E) (hv : ‖v‖ = √(dim E)) : ‖rescale v w‖ = √(dim E) := by
  unfold rescale
  by_cases h : w = 0
  · rw [ite_eq_left h, hv]
  · rw [ite_eq_right h, norm_smul, norm_div, norm_norm, norm_of_nonneg (sqrt_nonneg _), div_mul_cancel₀ _ (norm_ne_zero_iff.mpr h)]

/-- A pass keeps the speed `√D`, and it moves the position by at most `h √D`. -/
theorem pass_size {B : Type*} (dE : 0 < dim E) {h : ℝ} (h0 : 0 ≤ h) (γr : ℝ) (s : B → E → E) (z : State E) (ω : B × E) (hz : ‖z.2‖ = √(dim E)) :
    ‖(pass h γr s z ω).2‖ = √(dim E) ∧ ‖(pass h γr s z ω).1‖ ≤ ‖z.1‖ + h * √(dim E) := by
  have t := norm_turn h (s ω.1 (mid h z)) dE hz
  have h2 : 0 ≤ h / 2 := by linarith
  refine ⟨norm_rescale _ t, ?_⟩
  change ‖z.1 + (h / 2) • z.2 + (h / 2) • turn h z.2 (s ω.1 (mid h z))‖ ≤ _
  calc _ ≤ ‖z.1‖ + ‖(h / 2) • z.2‖ + ‖(h / 2) • turn h z.2 (s ω.1 (mid h z))‖ := norm_add₃_le
    _ = _ := by rw [norm_smul, norm_smul, hz, t, norm_of_nonneg h2]; ring

theorem draws_map [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (T : E ≃ₗᵢ[ℝ] E) :
    (normalDraws E).map (Prod.map T T) = normalDraws E := by
  have mT : Measurable T := T.continuous.measurable
  rw [normalDraws, ← Measure.map_prod_map _ _ mT mT, stdGaussian_map]

end pass

/-! ### The symmetries of the law of the state -/

variable {ι : Type*} {d : ℕ} {grp : Fin d → ι}

/-- The isometry `T` commutes with all diagonal matrices whose entries are constant on the groups. -/
def Sym (grp : Fin d → ι) (T : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ (c : ι → ℝ) (x : EuclideanSpace ℝ (Fin d)), T (WithLp.toLp 2 fun i => c (grp i) * x i) = WithLp.toLp 2 fun i => c (grp i) * T x i

theorem sym_neg (grp : Fin d → ι) : Sym grp (LinearIsometryEquiv.neg ℝ) := fun c x => by ext i; simp

theorem sym_swap {i k : Fin d} (h : grp i = grp k) : Sym grp (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i k)) := fun c x => by
  have e : ∀ j, grp (Equiv.swap i k j) = grp j := fun j => by
    rw [Equiv.swap_apply_def]; split_ifs with a b
    · rw [a, h]
    · rw [b, h]
    · rfl
  ext j
  change c (grp ((Equiv.swap i k).symm j)) * x ((Equiv.swap i k).symm j) = c (grp j) * x ((Equiv.swap i k).symm j)
  rw [Equiv.symm_swap, e]

section law

variable {T : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)} (hT : Sym grp T)
include hT

theorem score_map (l : ι → ℝ) (x : EuclideanSpace ℝ (Fin d)) : score l grp (T x) = T (score l grp x) := by
  have a : ∀ y : EuclideanSpace ℝ (Fin d), score l grp y = WithLp.toLp 2 fun i => (fun g => -l g) (grp i) * y i := fun y => by
    unfold score; simp only [neg_mul]
  rw [a, a]; exact (hT (fun g => -l g) x).symm

theorem start_map (l : ι → ℝ) (q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    startMap l grp (T q.1, T q.2) = (T (startMap l grp q).1, T (startMap l grp q).2) := by
  have a : ∀ y : EuclideanSpace ℝ (Fin d), scale l grp y = WithLp.toLp 2 fun i => (fun g => (√(l g))⁻¹) (grp i) * y i := fun y => by
    unfold scale; simp only [div_eq_inv_mul]
  refine Prod.ext ?_ ?_
  · change scale l grp (T q.1) = T (scale l grp q.1); rw [a, a]; exact (hT (fun g => (√(l g))⁻¹) q.1).symm
  · change √(dim (EuclideanSpace ℝ (Fin d))) • ‖T q.2‖⁻¹ • T q.2 = T (√(dim (EuclideanSpace ℝ (Fin d))) • ‖q.2‖⁻¹ • q.2)
    rw [T.norm_map, map_smul, map_smul]

variable [Fintype ι] (m : Groups ι) (h : ℝ)

/-- **The law of the state is invariant** under all isometries that commute with the curvatures. -/
theorem stateLaw_map (n : ℕ) : (stateLaw m h grp n).map (Prod.map T T) = stateLaw m h grp n := by
  have mTT : Measurable (Prod.map T T) := T.continuous.measurable.prodMap T.continuous.measurable
  induction n with
  | zero =>
    change (startLaw m.l grp).map _ = startLaw m.l grp
    have e : Prod.map T T ∘ startMap m.l grp = startMap m.l grp ∘ Prod.map T T := funext fun q => (start_map hT m.l q).symm
    rw [startLaw, Measure.map_map mTT (startMap_meas _ _), e, ← Measure.map_map (startMap_meas _ _) mTT, draws_map]
  | succ n ih =>
    have p := stateLaw_prob m h grp n
    have e : Prod.map T T ∘ passMap m h grp = passMap m h grp ∘ Prod.map (Prod.map T T) (Prod.map T T) :=
      funext fun q => (pass_map T (score_map hT m.l) h m.γr (sig m h) q.1 q.2).symm
    rw [stateLaw_succ, Measure.map_map mTT (passMap_meas m h grp), e, ← Measure.map_map (passMap_meas m h grp) (mTT.prodMap mTT),
      ← Measure.map_prod_map _ _ mTT mTT, ih, draws_map]

/-- Means under the law of the state do not change under these isometries. -/
theorem integral_map_state (n : ℕ) {f : State (EuclideanSpace ℝ (Fin d)) → ℝ} (hf : Measurable f) :
    ∫ z, f z ∂stateLaw m h grp n = ∫ z, f (T z.1, T z.2) ∂stateLaw m h grp n := by
  have mT : Measurable T := T.continuous.measurable
  conv_lhs => rw [← stateLaw_map hT m h n, integral_map (mT.prodMap mT).aemeasurable hf.aestronglyMeasurable]
  rfl

end law

/-! ### The size of the state -/

section size

variable [Fintype ι] (m : Groups ι) (h : ℝ)

/-- A bound for the second moment of `|x_n|² / D`. It does not depend on the dimension. -/
noncomputable def sizeBound : ℕ → ℝ
  | 0 => 3 * (∑ g, 1 / m.l g) ^ 2
  | n + 1 => 8 * sizeBound n + 8 * h ^ 4

theorem sizeBound_nonneg (n : ℕ) : 0 ≤ sizeBound m h n := by
  induction n with
  | zero => unfold sizeBound; positivity
  | succ n ih => unfold sizeBound; positivity

theorem norm_scale_le (grp : Fin d → ι) (x : EuclideanSpace ℝ (Fin d)) : ‖scale m.l grp x‖ ^ 2 ≤ (∑ g, 1 / m.l g) * ‖x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have a : 1 / m.l (grp i) ≤ ∑ g, 1 / m.l g :=
    Finset.single_le_sum (f := fun g => 1 / m.l g) (fun g _ => (one_div_pos.mpr (m.l_pos g)).le) (Finset.mem_univ (grp i))
  change (x i / √(m.l (grp i))) ^ 2 ≤ _
  rw [div_pow, sq_sqrt (m.l_pos _).le, div_eq_mul_one_div, mul_comm]
  exact mul_le_mul_of_nonneg_right a (sq_nonneg _)

theorem start_size (hd : 0 < d) (grp : Fin d → ι) :
    ∫⁻ z, ENNReal.ofReal ((‖z.1‖ ^ 2 / d) ^ 2) ∂startLaw m.l grp ≤ ENNReal.ofReal (3 * (∑ g, 1 / m.l g) ^ 2) := by
  have d1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨L, hL⟩ : ∃ L, L = ∑ g, 1 / m.l g := ⟨_, rfl⟩
  have i4 : Integrable (fun x : EuclideanSpace ℝ (Fin d) => ‖x‖ ^ 4) (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    (IsGaussian.memLp_id (stdGaussian (EuclideanSpace ℝ (Fin d))) ((4 : ℕ) : ℝ≥0∞) (by simp)).integrable_norm_pow (by norm_num)
  have m4 : ∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ 4 ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = d * (d + 2) := by
    rw [SphereMoments.norm_moments.2]; simp
  rw [startLaw, lintegral_map (by fun_prop) (startMap_meas _ _), ← hL]
  calc ∫⁻ q, ENNReal.ofReal ((‖(startMap m.l grp q).1‖ ^ 2 / d) ^ 2) ∂normalDraws (EuclideanSpace ℝ (Fin d))
      ≤ ∫⁻ q, ENNReal.ofReal (L ^ 2 / d ^ 2 * ‖q.1‖ ^ 4) ∂normalDraws (EuclideanSpace ℝ (Fin d)) := by
        refine lintegral_mono fun q => ENNReal.ofReal_le_ofReal ?_
        have a : ‖scale m.l grp q.1‖ ^ 2 ≤ L * ‖q.1‖ ^ 2 := by rw [hL]; exact norm_scale_le m grp q.1
        change (‖scale m.l grp q.1‖ ^ 2 / d) ^ 2 ≤ _
        calc (‖scale m.l grp q.1‖ ^ 2 / d) ^ 2 ≤ (L * ‖q.1‖ ^ 2 / d) ^ 2 := by gcongr
          _ = _ := by ring
    _ = ∫⁻ x, ENNReal.ofReal (L ^ 2 / d ^ 2 * ‖x‖ ^ 4) ∂stdGaussian (EuclideanSpace ℝ (Fin d)) :=
        measurePreserving_fst.lintegral_comp (f := fun x : EuclideanSpace ℝ (Fin d) => ENNReal.ofReal (L ^ 2 / d ^ 2 * ‖x‖ ^ 4)) (by fun_prop)
    _ = ENNReal.ofReal (L ^ 2 / d ^ 2 * (d * (d + 2))) := by
        rw [← ofReal_integral_eq_lintegral_ofReal (i4.const_mul _) (.of_forall fun x => by positivity), integral_const_mul, m4]
    _ ≤ ENNReal.ofReal (3 * L ^ 2) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [mul_nonneg (sq_nonneg L) (mul_nonneg (by linarith : (0 : ℝ) ≤ d) (sub_nonneg.mpr d1))]

/-- **The size of the state.** After every number of passes the speed is `√D`, and the second moment of `|x_n|² / D` is at most `sizeBound`. -/
theorem state_size (hd : 0 < d) (h0 : 0 ≤ h) (grp : Fin d → ι) (n : ℕ) :
    (∀ᵐ z ∂stateLaw m h grp n, ‖z.2‖ = √(dim (EuclideanSpace ℝ (Fin d)))) ∧
      ∫⁻ z, ENNReal.ofReal ((‖z.1‖ ^ 2 / d) ^ 2) ∂stateLaw m h grp n ≤ ENNReal.ofReal (sizeBound m h n) := by
  have dm : dim (EuclideanSpace ℝ (Fin d)) = d := by simp [dim]
  have d0 : (0 : ℝ) < d := by exact_mod_cast hd
  have dE : 0 < dim (EuclideanSpace ℝ (Fin d)) := by rw [dm]; exact d0
  have ms : MeasurableSet {z : State (EuclideanSpace ℝ (Fin d)) | ‖z.2‖ = √(dim (EuclideanSpace ℝ (Fin d)))} :=
    measurableSet_eq_fun (by fun_prop) measurable_const
  induction n with
  | zero =>
    refine ⟨?_, start_size m hd grp⟩
    have nt : Nontrivial (EuclideanSpace ℝ (Fin d)) := Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hd)
    have ne : ∀ᵐ ξ ∂stdGaussian (EuclideanSpace ℝ (Fin d)), ξ ≠ 0 := by
      rw [← GaussianStart.withDensity_L0]
      exact (withDensity_absolutelyContinuous _ _).ae_le (Measure.ae_ne (volume : Measure (EuclideanSpace ℝ (Fin d))) 0)
    refine (ae_map_iff (startMap_meas _ _).aemeasurable ms).mpr ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae ne] with q hq
    change ‖√(dim (EuclideanSpace ℝ (Fin d))) • ‖q.2‖⁻¹ • q.2‖ = _
    rw [norm_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hq), mul_one, norm_of_nonneg (sqrt_nonneg _)]
  | succ n ih =>
    have p := stateLaw_prob m h grp n
    have sp : ∀ᵐ q ∂(stateLaw m h grp n).prod (normalDraws (EuclideanSpace ℝ (Fin d))), ‖q.1.2‖ = √(dim (EuclideanSpace ℝ (Fin d))) :=
      Measure.quasiMeasurePreserving_fst.ae ih.1
    have ps := fun (q : State (EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) hq => pass_size (E := EuclideanSpace ℝ (Fin d)) dE h0 m.γr (noisy (score m.l grp) (sig m h)) q.1 q.2 hq
    rw [stateLaw_succ]
    refine ⟨(ae_map_iff (passMap_meas m h grp).aemeasurable ms).mpr (sp.mono fun q hq => (ps q hq).1), ?_⟩
    rw [lintegral_map (by fun_prop) (passMap_meas m h grp)]
    have K0 := sizeBound_nonneg m h n
    calc ∫⁻ q, ENNReal.ofReal ((‖(passMap m h grp q).1‖ ^ 2 / d) ^ 2) ∂(stateLaw m h grp n).prod (normalDraws (EuclideanSpace ℝ (Fin d)))
        ≤ ∫⁻ q, (ENNReal.ofReal 8 * ENNReal.ofReal ((‖q.1.1‖ ^ 2 / d) ^ 2) + ENNReal.ofReal (8 * h ^ 4))
            ∂(stateLaw m h grp n).prod (normalDraws (EuclideanSpace ℝ (Fin d))) := by
          refine lintegral_mono_ae (sp.mono fun q hq => ?_)
          rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have a : ‖(passMap m h grp q).1‖ ≤ ‖q.1.1‖ + h * √d := by have := (ps q hq).2; rwa [dm] at this
          have b : ‖(passMap m h grp q).1‖ ^ 2 ≤ 2 * ‖q.1.1‖ ^ 2 + 2 * h ^ 2 * d := by
            have s := sq_sqrt d0.le
            calc _ ≤ (‖q.1.1‖ + h * √d) ^ 2 := by gcongr
              _ ≤ 2 * ‖q.1.1‖ ^ 2 + 2 * (h * √d) ^ 2 := by nlinarith [sq_nonneg (‖q.1.1‖ - h * √d)]
              _ = _ := by rw [mul_pow, s]; ring
          have c : ‖(passMap m h grp q).1‖ ^ 2 / d ≤ 2 * (‖q.1.1‖ ^ 2 / d) + 2 * h ^ 2 := by
            calc _ ≤ (2 * ‖q.1.1‖ ^ 2 + 2 * h ^ 2 * d) / d := by gcongr
              _ = _ := by field_simp
          calc _ ≤ (2 * (‖q.1.1‖ ^ 2 / d) + 2 * h ^ 2) ^ 2 := by gcongr
            _ ≤ _ := by nlinarith [sq_nonneg (‖q.1.1‖ ^ 2 / d - h ^ 2)]
      _ = ENNReal.ofReal 8 * ∫⁻ z, ENNReal.ofReal ((‖z.1‖ ^ 2 / d) ^ 2) ∂stateLaw m h grp n + ENNReal.ofReal (8 * h ^ 4) := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one, lintegral_const_mul _ (by fun_prop),
            measurePreserving_fst.lintegral_comp (f := fun z : State (EuclideanSpace ℝ (Fin d)) => ENNReal.ofReal ((‖z.1‖ ^ 2 / d) ^ 2)) (by fun_prop)]
      _ ≤ ENNReal.ofReal 8 * ENNReal.ofReal (sizeBound m h n) + ENNReal.ofReal (8 * h ^ 4) := by gcongr; exact ih.2
      _ = _ := by rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity), sizeBound]

end size

/-! ### The variance of a coordinate -/

section variance

variable [Fintype ι] [DecidableEq ι] (m : Groups ι) {h : ℝ}

omit [Fintype ι] in
theorem av_self_nonneg (grp : Fin d → ι) (x : EuclideanSpace ℝ (Fin d)) (g : ι) : 0 ≤ av grp x x g := by
  unfold av
  refine div_nonneg (Finset.sum_nonneg fun i _ => ?_) (Nat.cast_nonneg d)
  split_ifs
  · exact mul_self_nonneg _
  · exact le_rfl

theorem av_self_le (grp : Fin d → ι) (x : EuclideanSpace ℝ (Fin d)) (g : ι) : av grp x x g ≤ ‖x‖ ^ 2 / d := by
  rw [← sum_av_self grp x]
  exact Finset.single_le_sum (f := fun g => av grp x x g) (fun g _ => av_self_nonneg grp x g) (Finset.mem_univ g)

/-- The average of the squares over a group is square integrable, with a bound that does not depend on the dimension. -/
theorem av_sq_size (hd : 0 < d) (h0 : 0 ≤ h) (grp : Fin d → ι) (n : ℕ) (g : ι) :
    ∫⁻ z, ENNReal.ofReal (av grp z.1 z.1 g ^ 2) ∂stateLaw m h grp n ≤ ENNReal.ofReal (sizeBound m h n) := by
  refine le_trans ?_ (state_size m h hd h0 grp n).2
  refine lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_
  exact pow_le_pow_left₀ (av_self_nonneg grp z.1 g) (av_self_le grp z.1 g) 2

omit [DecidableEq ι] in
theorem coord_sq_integrable (hd : 0 < d) (h0 : 0 ≤ h) (grp : Fin d → ι) (n : ℕ) (i : Fin d) :
    Integrable (fun z : State (EuclideanSpace ℝ (Fin d)) => z.1 i * z.1 i) (stateLaw m h grp n) := by
  have p := stateLaw_prob m h grp n
  have d0 : (0 : ℝ) < d := by exact_mod_cast hd
  have a : Integrable (fun z : State (EuclideanSpace ℝ (Fin d)) => (‖z.1‖ ^ 2 / d) ^ 2) (stateLaw m h grp n) := by
    refine (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) (.of_forall fun z => by positivity)).mp ?_
    exact ((state_size m h hd h0 grp n).2.trans_lt ENNReal.ofReal_lt_top).ne
  have b : Integrable (fun z : State (EuclideanSpace ℝ (Fin d)) => ‖z.1‖ ^ 2 / d) (stateLaw m h grp n) :=
    ((memLp_two_iff_integrable_sq (by fun_prop)).mpr a).integrable one_le_two
  refine (b.const_mul d).mono' (by fun_prop) (.of_forall fun z => ?_)
  rw [norm_of_nonneg (mul_self_nonneg _), mul_div_cancel₀ _ d0.ne', EuclideanSpace.real_norm_sq_eq, ← sq]
  exact Finset.single_le_sum (f := fun k => z.1 k ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ i)

/-- **The variance of a coordinate** `i` of the group `g`, times the fraction of the group, is the mean of the group average. -/
theorem variance_eq (hd : 0 < d) (h0 : 0 ≤ h) (grp : Fin d → ι) (n : ℕ) {i : Fin d} {g : ι} (hg : grp i = g) :
    Var[fun z : State (EuclideanSpace ℝ (Fin d)) => z.1 i; stateLaw m h grp n] * (((Finset.univ.filter fun k => grp k = g).card : ℝ) / d) =
      ∫ z, av grp z.1 z.1 g ∂stateLaw m h grp n := by
  have mi : ∀ k : Fin d, Measurable fun z : State (EuclideanSpace ℝ (Fin d)) => z.1 k := fun k => by fun_prop
  have mean : ∫ z, z.1 i ∂stateLaw m h grp n = 0 := by
    have := integral_map_state (sym_neg grp) m h n (mi i)
    simp only [LinearIsometryEquiv.coe_neg, PiLp.neg_apply, integral_neg] at this
    linarith
  have sw : ∀ k, grp k = g → ∫ z, z.1 k * z.1 k ∂stateLaw m h grp n = ∫ z, z.1 i * z.1 i ∂stateLaw m h grp n := fun k hk => by
    have e : ∀ x : EuclideanSpace ℝ (Fin d), LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i k) x k = x i := fun x => by
      change x ((Equiv.swap i k).symm k) = x i; rw [Equiv.symm_swap, Equiv.swap_apply_right]
    have := integral_map_state (sym_swap (hg.trans hk.symm)) m h n ((mi k).mul (mi k))
    simp only [Pi.mul_apply, e] at this
    exact this
  rw [variance_of_integral_eq_zero (mi i).aemeasurable mean]
  unfold av
  rw [integral_div, integral_finsetSum _ fun k _ => ?_]
  · have : ∀ k, ∫ z : State (EuclideanSpace ℝ (Fin d)), (if grp k = g then z.1 k * z.1 k else 0) ∂stateLaw m h grp n =
        if grp k = g then ∫ z, z.1 i * z.1 i ∂stateLaw m h grp n else 0 := fun k => by
      split_ifs with hk
      · exact sw k hk
      · simp
    rw [Finset.sum_congr rfl fun k _ => this k, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
    simp only [sq]; ring
  · split_ifs
    · exact coord_sq_integrable m hd h0 grp n k
    · exact integrable_zero _ _ _

end variance

end RTS.UnequalScales
