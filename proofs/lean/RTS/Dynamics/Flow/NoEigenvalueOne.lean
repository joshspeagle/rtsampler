import RTS.Dynamics.Flow.RadialTargetFlow
import RTS.Dynamics.Flow.FrequencyLaplacian
import RTS.Dynamics.ProductTargets.ProductStartLaw
import RTS.Dynamics.PolarGaussian.GaussianPolarStart

/-!
# No eigenvalue one on the radial sector (paper: `thm:no-eig-one`)

`P f(x) = E_u f(x_S(x, u))` for the flow of a radial target. If `P f = f` in `L²(π)` then
`f(x_S) = f(x₀)` almost surely. From a fixed `x` the endpoint radius is a locally Lipschitz function of
the direction, and it moves between `||x| - S|` and `|x| + S` along the lines `ξ + s x/|x|`. Null sets
are mapped to null sets, so a radial `f` is almost everywhere constant on that interval of radii. The
intervals overlap, hence `f` is constant.
-/

open MeasureTheory Measure ProbabilityTheory Real Set Filter Topology Metric
open scoped RealInnerProductSpace ENNReal NNReal

namespace RTS.FlowNoEig

open RTS.Sampler RTS.FlowMap RTS.FlowInvariance RTS.FlowRadial RTS.FlowLaplace RTS.ProductStart

/-- A locally Lipschitz function on the line maps null sets to null sets. -/
theorem null_image {h : ℝ → ℝ} (hh : LocallyLipschitz h) {A : Set ℝ} (hA : volume A = 0) :
    volume (h '' A) = 0 := by
  have sub : h '' A ⊆ ⋃ n : ℕ, h '' (A ∩ Icc (-(n : ℝ)) n) := by
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨n, hn⟩ := exists_nat_ge |a|
    exact mem_iUnion.mpr ⟨n, a, ⟨ha, abs_le.mp hn⟩, rfl⟩
  refine measure_mono_null sub (measure_iUnion_null fun n => ?_)
  obtain ⟨K, hK⟩ := (hh.locallyLipschitzOn (s := Icc (-(n : ℝ)) n)).exists_lipschitzOnWith_of_compact
    isCompact_Icc
  have := (hK.mono (inter_subset_right (s := A))).hausdorffMeasure_image_le zero_le_one
  rw [hausdorffMeasure_real, measure_mono_null inter_subset_left hA, mul_zero] at this
  exact le_antisymm this zero_le

/-- The chaining argument on radii. -/
theorem chain {S : ℝ} (hS : 0 < S) {φ : ℝ → ℝ} {G : Set ℝ}
    (hG : ∀ r ∈ G, 0 < r ∧ ∀ᵐ y ∂(volume : Measure ℝ), y ∈ Ioo |r - S| (r + S) → φ y = φ r)
    (dense : ∀ a b, 0 ≤ a → a < b → ∃ r ∈ G, a < r ∧ r < b) :
    ∀ r ∈ G, ∀ r' ∈ G, φ r = φ r' := by
  have near : ∀ r ∈ G, ∀ r' ∈ G, |r - r'| < 2 * S → φ r = φ r' := fun r hr r' hr' h => by
    obtain ⟨p, a⟩ := hG r hr
    obtain ⟨p', a'⟩ := hG r' hr'
    have lt : max |r - S| |r' - S| < min (r + S) (r' + S) := by
      obtain ⟨h1, h2⟩ := abs_lt.mp h
      refine max_lt (lt_min ?_ ?_) (lt_min ?_ ?_) <;> rw [abs_lt] <;> constructor <;> linarith
    have pos : volume (Ioo (max |r - S| |r' - S|) (min (r + S) (r' + S))) ≠ 0 := by
      rw [Real.volume_Ioo]
      exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr lt)).ne'
    obtain ⟨y, ⟨y1, y2⟩, b, b'⟩ :=
      ((frequently_ae_mem_iff.mpr pos).and_eventually (a.and a')).exists
    rw [← b ⟨(le_max_left _ _).trans_lt y1, y2.trans_le (min_le_left _ _)⟩,
      b' ⟨(le_max_right _ _).trans_lt y1, y2.trans_le (min_le_right _ _)⟩]
  have step : ∀ n : ℕ, ∀ r ∈ G, ∀ r' ∈ G, |r - r'| < (n + 1) * S → φ r = φ r' := by
    intro n
    induction n with
    | zero => intro r hr r' hr' h; exact near r hr r' hr' (by push_cast at h; linarith)
    | succ n ih =>
      intro r hr r' hr' h
      by_cases h2 : |r - r'| < 2 * S
      · exact near r hr r' hr' h2
      · push_cast at h
        rcases le_total r' r with hle | hle
        · rw [abs_of_nonneg (by linarith)] at h h2
          have p := (hG r' hr').1
          obtain ⟨t, ht, t1, t2⟩ := dense (r - 3 / 2 * S) (r - S) (by linarith) (by linarith)
          rw [near r hr t ht (by rw [abs_lt]; constructor <;> linarith)]
          exact ih t ht r' hr' (by rw [abs_lt]; constructor <;> nlinarith)
        · rw [abs_of_nonpos (by linarith)] at h h2
          have p := (hG r hr).1
          obtain ⟨t, ht, t1, t2⟩ := dense (r + S) (r + 3 / 2 * S) (by linarith) (by linarith)
          rw [near r hr t ht (by rw [abs_lt]; constructor <;> linarith)]
          exact ih t ht r' hr' (by rw [abs_lt]; constructor <;> nlinarith)
  intro r hr r' hr'
  obtain ⟨n, hn⟩ := exists_nat_gt (|r - r'| / S)
  refine step n r hr r' hr' ?_
  rw [div_lt_iff₀ hS] at hn
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Almost every direction is the direction of almost every vector. -/
theorem ae_dir [Nontrivial E] (e : Dir E) {p : Dir E → Prop} (h : ∀ᵐ u ∂unif E, p u) :
    ∀ᵐ ξ ∂(volume : Measure E), p (dir e ξ) := by
  rw [← dir_law e] at h
  have h1 : ∀ᵐ ξ ∂stdGaussian E, p (dir e ξ) := ae_of_ae_map (dir_meas e).aemeasurable h
  have ac : (volume : Measure E) ≪ stdGaussian E := by
    rw [← GaussianStart.withDensity_L0]
    exact withDensity_absolutelyContinuous'
      (GaussianStart.measurable_L0.neg.exp.ennreal_ofReal.aemeasurable)
      (.of_forall fun x => by simpa using exp_pos _)
  exact ac.ae_le h1

/-- A property of almost every vector holds almost everywhere on almost every line of direction `v`. -/
theorem ae_lines {p : E → Prop} (mp : MeasurableSet {ξ | p ξ}) (h : ∀ᵐ ξ ∂(volume : Measure E), p ξ)
    (v : E) : ∀ᵐ ξ ∂(volume : Measure E), ∀ᵐ s ∂(volume : Measure ℝ), p (ξ + s • v) := by
  have m : MeasurableSet {q : ℝ × E | p (q.2 + q.1 • v)} :=
    mp.preimage (f := fun q : ℝ × E => q.2 + q.1 • v) (by fun_prop)
  rw [← Measure.ae_ae_comm (p := fun (s : ℝ) (ξ : E) => p (ξ + s • v)) m]
  exact .of_forall fun s =>
    (measurePreserving_add_right volume (s • v)).quasiMeasurePreserving.ae h

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The direction along a line that misses the origin is locally Lipschitz and tends to the direction
of the line at `+∞` and to its opposite at `-∞`. -/
theorem dir_line (e : Dir E) {ξ : E} (h0 : ∀ s : ℝ, ξ + s • (e : E) ≠ 0) :
    LocallyLipschitz (fun s : ℝ => dir e (ξ + s • (e : E))) ∧
      Tendsto (fun s : ℝ => dir e (ξ + s • (e : E))) atTop (𝓝 e) ∧
      Tendsto (fun s : ℝ => dir e (ξ + s • (e : E))) atBot (𝓝 (-e)) := by
  have c0 : ContDiff ℝ 1 fun s : ℝ => ξ + s • (e : E) := by fun_prop
  have c1 : ContDiff ℝ 1 fun s : ℝ => ‖ξ + s • (e : E)‖⁻¹ • (ξ + s • (e : E)) :=
    ((c0.norm ℝ h0).inv fun s => norm_ne_zero_iff.mpr (h0 s)).smul c0
  have e1 : ∀ s : ℝ, (dir e (ξ + s • (e : E)) : E) = ‖ξ + s • (e : E)‖⁻¹ • (ξ + s • (e : E)) :=
    fun s => dir_of e (h0 s)
  have cb : Tendsto (fun τ : ℝ => ‖τ • ξ + (e : E)‖⁻¹ • (τ • ξ + (e : E))) (𝓝 0) (𝓝 (e : E)) := by
    have c : ContinuousAt (fun τ : ℝ => ‖τ • ξ + (e : E)‖⁻¹ • (τ • ξ + (e : E))) 0 := by
      have c2 : ContinuousAt (fun τ : ℝ => ‖τ • ξ + (e : E)‖) 0 := by fun_prop
      have c3 : ContinuousAt (fun τ : ℝ => τ • ξ + (e : E)) 0 := by fun_prop
      have n0 : ‖(0 : ℝ) • ξ + (e : E)‖ ≠ 0 := by
        rw [zero_smul, zero_add, norm_dir]; exact one_ne_zero
      exact (c2.inv₀ n0).smul c3
    have := c.tendsto
    simpa [norm_dir] using this
  refine ⟨fun s => ?_, ?_, ?_⟩
  · obtain ⟨K, t, ht, hK⟩ := c1.locallyLipschitz s
    refine ⟨K, t, ht, fun a ha b hb => ?_⟩
    have := hK ha hb
    simp only [← e1] at this
    exact this
  · rw [tendsto_subtype_rng]
    refine (cb.comp tendsto_inv_atTop_zero).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with s hs
    have : s⁻¹ • ξ + (e : E) = s⁻¹ • (ξ + s • (e : E)) := by
      rw [smul_add, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
    simp only [Function.comp_apply]
    rw [e1, this, norm_smul, norm_inv, norm_eq_abs, abs_of_pos hs, smul_smul]
    congr 1; field_simp
  · rw [tendsto_subtype_rng]
    refine (cb.comp tendsto_inv_atBot_zero).neg.congr' ?_
    filter_upwards [eventually_lt_atBot 0] with s hs
    have : s⁻¹ • ξ + (e : E) = s⁻¹ • (ξ + s • (e : E)) := by
      rw [smul_add, smul_smul, inv_mul_cancel₀ hs.ne, one_smul]
    simp only [Function.comp_apply]
    rw [e1, this, norm_smul, norm_inv, norm_eq_abs, abs_of_neg hs, smul_smul, ← neg_smul]
    congr 1
    have := hs.ne
    field_simp

variable {g g' : ℝ → ℝ} {c : ℝ}

omit [MeasurableSpace E] [BorelSpace E] in
/-- Radial rays are straight. -/
theorem straight (hg' : LocallyLipschitz g') {e : Dir E} (r t : ℝ) :
    flow (fun x : E => c • rs g' x) t (r • (e : E), e) = ((r + t) • (e : E), e) := by
  have h : IsRay (fun x : E => c • rs g' x) fun t => ((r + t) • (e : E), e) := fun t => by
    constructor
    · simpa using ((hasDerivAt_id t).const_add r).smul_const (e : E)
    · refine (hasDerivAt_const t (e : E)).congr_deriv ?_
      have ee : ⟪(e : E), (e : E)⟫ = 1 := by rw [real_inner_self_eq_norm_sq, norm_dir]; norm_num
      simp only [tang, rs, inner_smul_right, inner_neg_right, ee, mul_one]
      module
  have := h.eq_flow (lip_smul c (lip_rs hg')) t
  simpa using this.symm

/-- From a point `x` whose endpoint radii give one value of `φ` for almost every direction, `φ` takes
that value at almost every radius in `(||x| - S|, |x| + S)`. -/
theorem interval (hD : 2 ≤ Module.finrank ℝ E) (hg' : LocallyLipschitz g') {x : E} (hx : x ≠ 0)
    (S : ℝ) {φ : ℝ → ℝ} (mφ : Measurable φ) {a : ℝ}
    (h : ∀ᵐ u ∂unif E, φ ‖(flow (fun x => c • rs g' x) S (x, u)).1‖ = a) :
    ∀ᵐ y ∂(volume : Measure ℝ), y ∈ Ioo |‖x‖ - S| (‖x‖ + S) → φ y = a := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hF : LocallyLipschitz fun x : E => c • rs g' x := lip_smul c (lip_rs hg')
  have nx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  let e : Dir E := ⟨‖x‖⁻¹ • x, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ nx]⟩
  have ex : x = ‖x‖ • (e : E) := by
    change x = ‖x‖ • (‖x‖⁻¹ • x)
    rw [smul_smul, mul_inv_cancel₀ nx, one_smul]
  -- the endpoint radius as a function of the direction
  set ψ : Dir E → ℝ := fun u => ‖(flow (fun x => c • rs g' x) S (x, u)).1‖ with hψ
  have lψ : ∃ K : ℝ≥0, LipschitzWith K ψ := by
    obtain ⟨K, hK⟩ := lipschitz_flow hF ‖x‖ |S|
    refine ⟨(exp (K * |S|)).toNNReal, LipschitzWith.of_dist_le_mul fun u v => ?_⟩
    rw [Real.coe_toNNReal _ (exp_pos _).le]
    have := hK S le_rfl (x, u) (x, v) le_rfl le_rfl
    refine (le_trans ?_ this).trans_eq ?_
    · rw [Real.dist_eq]
      refine (abs_norm_sub_norm_le _ _).trans ?_
      rw [← dist_eq_norm, Prod.dist_eq]; exact le_max_left _ _
    · rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
  obtain ⟨K, lψ⟩ := lψ
  have v1 : ψ e = |‖x‖ + S| := by
    have := straight (E := E) (c := c) hg' (e := e) ‖x‖ S
    rw [← ex] at this
    simp only [hψ, this, norm_smul, norm_dir, mul_one, norm_eq_abs]
  have v2 : ψ (-e) = |‖x‖ - S| := by
    have := straight (E := E) (c := c) hg' (e := -e) (-‖x‖) S
    have ex' : (-‖x‖) • ((-e : Dir E) : E) = x := by
      rw [ex]; simp [norm_smul]
    rw [ex'] at this
    simp only [hψ, this, norm_smul, norm_dir, mul_one, norm_eq_abs]
    rw [← abs_neg]; congr 1; ring
  -- a line that misses the origin, with the property at almost every point
  have m : MeasurableSet {ξ : E | φ (ψ (dir e ξ)) = a} :=
    (mφ.comp (lψ.continuous.measurable.comp (dir_meas e))) (measurableSet_singleton a)
  have h2 := ae_lines m (ae_dir e h) (e : E)
  have h3 : ∀ᵐ ξ ∂(volume : Measure E), ξ ∉ Submodule.span ℝ {(e : E)} := by
    refine measure_eq_zero_iff_ae_notMem.mp (Measure.addHaar_submodule volume _ fun ht => ?_)
    have ne : (e : E) ≠ 0 := by rw [← norm_ne_zero_iff, norm_dir]; exact one_ne_zero
    have a1 := finrank_span_singleton (K := ℝ) ne
    rw [ht, finrank_top] at a1
    omega
  obtain ⟨ξ, hs, hξ⟩ := (h2.and h3).exists
  have h0 : ∀ s : ℝ, ξ + s • (e : E) ≠ 0 := fun s h => hξ (Submodule.mem_span_singleton.mpr
    ⟨-s, by rw [neg_smul]; exact (eq_neg_of_add_eq_zero_left h).symm⟩)
  obtain ⟨l1, tT, tB⟩ := dir_line e h0
  have lΘ : LocallyLipschitz fun s : ℝ => ψ (dir e (ξ + s • (e : E))) := lψ.locallyLipschitz.comp l1
  have tT' := (lψ.continuous.tendsto e).comp tT
  have tB' := (lψ.continuous.tendsto (-e)).comp tB
  rw [v1] at tT'
  rw [v2] at tB'
  -- the exceptional radii are images of a null set
  have bad : volume ((fun s : ℝ => ψ (dir e (ξ + s • (e : E)))) ''
      {s | ¬ φ (ψ (dir e (ξ + s • (e : E)))) = a}) = 0 := null_image lΘ hs
  refine measure_mono_null (fun y hy => ?_) bad
  simp only [mem_compl_iff, mem_setOf_eq, Classical.not_imp] at hy
  obtain ⟨⟨y1, y2⟩, y3⟩ := hy
  obtain ⟨s, hs'⟩ := mem_range_of_exists_le_of_exists_ge (c := y) lΘ.continuous
    ((tB'.eventually_lt_const y1).exists.imp fun _ h => le_of_lt h)
    ((tT'.eventually_const_lt (y2.trans_le (le_abs_self _))).exists.imp fun _ h => le_of_lt h)
  refine ⟨s, ?_, hs'⟩
  simp only at hs'
  simp only [mem_setOf_eq, hs']; exact y3

/-- Equality in the projection: if `P f = f` in `L²(π)`, then `f(x_S) = f(x₀)` almost surely. -/
theorem along [Nontrivial E] {L : E → ℝ} {F : E → E} {S : ℝ} [IsFiniteMeasure (piL L)]
    (mp : MeasurePreserving (flow F S) (rho L) (rho L)) {f : E → ℝ} (hf : MemLp f 2 (piL L))
    (hP : ∀ᵐ x ∂piL L, ∫ u, f (flow F S (x, u)).1 ∂unif E = f x) :
    ∀ᵐ z ∂rho L, f (flow F S z).1 = f z.1 := by
  have m0 : MemLp (fun z : Phase E => f z.1) 2 (rho L) := by rw [rho_eq]; exact hf.comp_fst _
  have m1 : MemLp (fun z : Phase E => f (flow F S z).1) 2 (rho L) := m0.comp_measurePreserving mp
  have i01 : Integrable (fun z : Phase E => f z.1 * f (flow F S z).1) (rho L) :=
    MemLp.integrable_mul (p := 2) (q := 2) m0 m1
  have e1 : ∫ z, f (flow F S z).1 ^ 2 ∂rho L = ∫ z : Phase E, f z.1 ^ 2 ∂rho L := by
    conv_rhs => rw [← mp.map_eq]
    rw [integral_map mp.aemeasurable (by rw [mp.map_eq]; exact m0.integrable_sq.1)]
  have e0 : ∫ z : Phase E, f z.1 ^ 2 ∂rho L = ∫ x, f x ^ 2 ∂piL L := by
    have i := m0.integrable_sq
    rw [rho_eq] at i ⊢
    rw [integral_prod _ i]; simp
  have e01 : ∫ z : Phase E, f z.1 * f (flow F S z).1 ∂rho L = ∫ x, f x ^ 2 ∂piL L := by
    rw [rho_eq] at i01 ⊢
    rw [integral_prod _ i01]
    refine integral_congr_ae ?_
    filter_upwards [hP] with x hx
    rw [integral_const_mul, hx, sq]
  have i2 : Integrable (fun z : Phase E => (f (flow F S z).1 - f z.1) ^ 2) (rho L) :=
    (m1.sub m0).integrable_sq
  have z0 : ∫ z : Phase E, (f (flow F S z).1 - f z.1) ^ 2 ∂rho L = 0 := by
    have : ∀ z : Phase E, (f (flow F S z).1 - f z.1) ^ 2 =
        f (flow F S z).1 ^ 2 - 2 * (f z.1 * f (flow F S z).1) + f z.1 ^ 2 := fun z => by ring
    simp_rw [this]
    have i3 : Integrable (fun z : Phase E => f (flow F S z).1 ^ 2 - 2 * (f z.1 * f (flow F S z).1))
        (rho L) := m1.integrable_sq.sub (i01.const_mul 2)
    rw [integral_add i3 m0.integrable_sq, integral_sub m1.integrable_sq (i01.const_mul 2), integral_const_mul, e1, e0, e01]
    ring
  have := (integral_eq_zero_iff_of_nonneg (fun z => sq_nonneg _) i2).mp z0
  filter_upwards [this] with z hz
  exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hz)

/-- **`thm:no-eig-one`.** `L(x) = g(|x|²)` with `g'` locally Lipschitz and `e^{-L}` integrable,
`S > 0`, `D ≥ 2`. A radial `f ∈ L²(π)` with `P f = f` is constant almost everywhere. If its mean is
zero, then `f = 0` almost everywhere. -/
theorem no_eig_one (hD : 2 ≤ Module.finrank ℝ E) (dg : ∀ r, HasDerivAt g (g' r) r)
    (hg' : LocallyLipschitz g') (hi : Integrable fun x : E => exp (-(g (‖x‖ ^ 2)))) {S : ℝ}
    (hS : 0 < S) {L : E → ℝ} (hL : L = fun x => g (‖x‖ ^ 2)) {F : E → E}
    (hF : F = fun x => (cod E : ℝ)⁻¹ • rs g' x) {f : E → ℝ} (hf : MemLp f 2 (piL L)) {φ : ℝ → ℝ}
    (mφ : Measurable φ) (hr : ∀ᵐ x ∂piL L, f x = φ ‖x‖)
    (hP : ∀ᵐ x ∂piL L, ∫ u, f (flow F S (x, u)).1 ∂unif E = f x) :
    (∃ a, ∀ᵐ x ∂piL L, f x = a) ∧ (∫ x, f x ∂piL L = 0 → ∀ᵐ x ∂piL L, f x = 0) := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  haveI fin : IsFiniteMeasure (piL L) := by
    rw [hL]; exact isFiniteMeasure_withDensity_ofReal hi.2
  obtain ⟨lF, gF⟩ := score_rs (E := E) dg hg'
  have sc : Score L (rs g') := by rw [hL]; exact ⟨lF, gF⟩
  have mp : MeasurePreserving (flow F S) (rho L) (rho L) := by rw [hF]; exact flow_target sc hD S
  have cL : Continuous L := continuous_iff_continuousAt.mpr fun x =>
    (hasGradientAt_iff_hasFDerivAt.mp (sc.grad x)).continuousAt
  have ac : (volume : Measure E) ≪ piL L := withDensity_absolutelyContinuous'
    (cL.neg.rexp.measurable.ennreal_ofReal.aemeasurable) (.of_forall fun x => by simpa using exp_pos _)
  -- the identity along the flow in terms of `φ`
  have r0 : ∀ᵐ z ∂rho L, f z.1 = φ ‖z.1‖ := by
    rw [rho_eq]; exact measurePreserving_fst.quasiMeasurePreserving.ae hr
  have r1 : ∀ᵐ z ∂rho L, f (flow F S z).1 = φ ‖(flow F S z).1‖ := mp.quasiMeasurePreserving.ae r0
  have key : ∀ᵐ x ∂(volume : Measure E), ∀ᵐ u ∂unif E, φ ‖(flow F S (x, u)).1‖ = φ ‖x‖ := by
    refine ac.ae_le ?_
    have : ∀ᵐ z ∂rho L, φ ‖(flow F S z).1‖ = φ ‖z.1‖ := by
      filter_upwards [r0, r1, along mp hf hP] with z a b h
      rw [← a, ← b, h]
    rw [rho_eq] at this
    exact Measure.ae_ae_of_ae_prod this
  -- radii of good points
  have good : ∀ᵐ x ∂(volume : Measure E), x ≠ 0 ∧
      ∀ᵐ u ∂unif E, φ ‖(flow F S (x, u)).1‖ = φ ‖x‖ := by
    filter_upwards [key, compl_mem_ae_iff.mpr (measure_singleton (0 : E))] with x h h0
    exact ⟨h0, h⟩
  set G : Set ℝ := {r | ∃ x : E, r = ‖x‖ ∧ x ≠ 0 ∧
    ∀ᵐ u ∂unif E, φ ‖(flow F S (x, u)).1‖ = φ ‖x‖} with hG
  have cst := chain (φ := φ) (G := G) hS (by
    rintro _ ⟨x, rfl, h0, h⟩
    refine ⟨norm_pos_iff.mpr h0, ?_⟩
    rw [hF] at h
    exact interval hD hg' h0 S mφ h) (by
    intro a b ha hab
    have op : IsOpen {x : E | a < ‖x‖ ∧ ‖x‖ < b} :=
      (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    obtain ⟨e⟩ := SphereMoments.dir_nonempty (E := E)
    have ne : {x : E | a < ‖x‖ ∧ ‖x‖ < b}.Nonempty := by
      refine ⟨((a + b) / 2) • (e : E), ?_⟩
      have : ‖((a + b) / 2) • (e : E)‖ = (a + b) / 2 := by
        rw [norm_smul, norm_dir, mul_one, norm_eq_abs, abs_of_nonneg (by linarith)]
      rw [mem_setOf_eq, this]; constructor <;> linarith
    obtain ⟨x, hx, h⟩ :=
      ((frequently_ae_mem_iff.mpr (op.measure_pos volume ne).ne').and_eventually good).exists
    exact ⟨‖x‖, ⟨x, rfl, h⟩, hx.1, hx.2⟩)
  obtain ⟨x₀, h₀⟩ := good.exists
  have all : ∀ᵐ x ∂piL L, f x = φ ‖x₀‖ := by
    have ac' : piL L ≪ (volume : Measure E) := withDensity_absolutelyContinuous _ _
    filter_upwards [hr, ac'.ae_le good] with x a h
    rw [a]
    exact cst _ ⟨x, rfl, h⟩ _ ⟨x₀, rfl, h₀⟩
  refine ⟨⟨_, all⟩, fun h0 => ?_⟩
  rw [integral_congr_ae all, integral_const, smul_eq_mul, mul_eq_zero] at h0
  have np : (piL L).real univ ≠ 0 := by
    rw [measureReal_def, ENNReal.toReal_ne_zero]
    refine ⟨fun h => ?_, measure_ne_top _ _⟩
    exact (NeZero.ne (volume : Measure E)) (measure_univ_eq_zero.mp (ac h))
  have a0 := h0.resolve_left np
  filter_upwards [all] with x hx
  rw [hx, a0]

end RTS.FlowNoEig
