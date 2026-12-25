import RTS.Dynamics.PolarGaussian.GaussianPolarStart
import RTS.Dynamics.GaussianEnergy.EnergyErrorLaw
import RTS.Dynamics.LinearLangevin.PartialRefreshCorrelation
import RTS.Basics.Gaussian.ChiSquareAdaptiveRun

/-!
# Moments of a Gaussian vector along and across a direction (paper: `prop:anu`)
-/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped RealInnerProductSpace

namespace RTS.ChiMoments

open Sampler GaussianStart

theorem sum_sq {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι]
    {X : ι → Ω → ℝ} (hX : ∀ i, HasLaw (X i) (gaussianReal 0 1) P) (hi : iIndepFun X P) :
    MemLp (fun ω => ∑ i, X i ω ^ 2) 2 P ∧ ∫ ω, ∑ i, X i ω ^ 2 ∂P = Fintype.card ι ∧
      ∫ ω, (∑ i, X i ω ^ 2 - Fintype.card ι) ^ 2 ∂P = 2 * Fintype.card ι := by
  have L : ∀ i ∈ Finset.univ, MemLp (fun ω => X i ω ^ 2) 2 P := fun i _ => EnergyLaw.memLp_sq (hX _)
  have LS : MemLp (fun ω => ∑ i, X i ω ^ 2) 2 P := memLp_finsetSum _ L
  have hm : ∫ ω, ∑ i, X i ω ^ 2 ∂P = Fintype.card ι := by
    rw [integral_finsetSum _ fun k hk => (L k hk).integrable (by norm_num),
      Finset.sum_congr rfl fun k _ => EnergyLaw.mean_sq (hX k)]
    simp
  have hv : Var[fun ω => ∑ i, X i ω ^ 2; P] = 2 * Fintype.card ι := by
    have := IndepFun.variance_sum (X := fun i ω => X i ω ^ 2) L fun i _ j _ hij =>
      (hi.indepFun hij).comp (φ := fun x => x ^ 2) (ψ := fun x => x ^ 2) (by fun_prop) (by fun_prop)
    have e : (∑ i, fun ω => X i ω ^ 2) = fun ω => ∑ i, X i ω ^ 2 := by ext ω; simp
    rw [e] at this
    rw [this, Finset.sum_congr rfl fun k _ => EnergyLaw.var_sq (hX k)]
    simp [mul_comm]
  refine ⟨LS, hm, ?_⟩
  rw [variance_eq_integral LS.aemeasurable, hm] at hv
  exact hv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The joint law of the component along a unit vector and of the squared length across it. -/
theorem law_pair {n : ℕ} (hn : Module.finrank ℝ E = n + 1) {u : E} (hu : ‖u‖ = 1) :
    (stdGaussian E).map (fun x => (⟪x, u⟫, ‖x‖ ^ 2 - ⟪x, u⟫ ^ 2)) =
      (Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 1).map fun y => (y 0, ∑ k : Fin n, y k.succ ^ 2) :=
  law_fixed hn (⟨u, by simpa using hu⟩ : Dir E)

/-- For a unit vector `u` in dimension `n + 1`, averages of functions of `(x·u, |x|² - (x·u)²)` are
averages over a standard normal `y₀` and an independent sum of `n` squares. -/
theorem transfer {n : ℕ} (hn : Module.finrank ℝ E = n + 1) {u : E} (hu : ‖u‖ = 1) {f : ℝ × ℝ → ℝ}
    (hf : Measurable f) : ∫ x, f (⟪x, u⟫, ‖x‖ ^ 2 - ⟪x, u⟫ ^ 2) ∂stdGaussian E =
      ∫ y : Fin (n + 1) → ℝ, f (y 0, ∑ k : Fin n, y k.succ ^ 2) ∂(Measure.pi fun _ => gaussianReal 0 1) := by
  have h := law_fixed hn (⟨u, by simpa using hu⟩ : Dir E)
  have h1 := integral_map (μ := stdGaussian E) (φ := fun x => (qq (x, (⟨u, by simpa using hu⟩ : Dir E)),
    mm (x, (⟨u, by simpa using hu⟩ : Dir E)))) (f := f)
    (by unfold mm qq; fun_prop) hf.aestronglyMeasurable
  rw [h, integral_map (by fun_prop) hf.aestronglyMeasurable] at h1
  exact h1.symm

theorem integrable_norm (k : ℕ) : Integrable (fun x : E => ‖x‖ ^ k) (stdGaussian E) := by
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h; simpa using integrable_const (1:ℝ)
  · exact (IsGaussian.memLp_id (stdGaussian E) k (by simp)).integrable_norm_pow h.ne'

/-- `prop:anu`: the first two moments of the squared length across `u`. -/
theorem across {n : ℕ} (hn : Module.finrank ℝ E = n + 1) {u : E} (hu : ‖u‖ = 1) :
    ∫ x, (‖x‖ ^ 2 - ⟪x, u⟫ ^ 2) ∂stdGaussian E = n ∧
      ∫ x, (‖x‖ ^ 2 - ⟪x, u⟫ ^ 2 - n) ^ 2 ∂stdGaussian E = 2 * n := by
  have hi : iIndepFun (fun (k : Fin n) (y : Fin (n + 1) → ℝ) => y k.succ)
      (Measure.pi fun _ => gaussianReal 0 1) := by
    have := iIndepFun_pi (μ := fun _ : Fin (n + 1) => gaussianReal 0 1) (X := fun _ x => x)
      (fun _ => aemeasurable_id)
    exact this.precomp (Fin.succ_injective n)
  have hX : ∀ k : Fin n, HasLaw (fun y : Fin (n + 1) → ℝ => y k.succ) (gaussianReal 0 1)
      (Measure.pi fun _ => gaussianReal 0 1) := fun k =>
    ⟨(measurable_pi_apply _).aemeasurable, (measurePreserving_eval (fun _ : Fin (n + 1) => gaussianReal 0 1) k.succ).map_eq⟩
  obtain ⟨-, h1, h2⟩ := sum_sq hX hi
  rw [Fintype.card_fin] at h1 h2
  constructor
  · rw [← h1]; exact transfer hn hu (f := fun p => p.2) measurable_snd
  · rw [← h2]; exact transfer hn hu (f := fun p => (p.2 - n) ^ 2) (by fun_prop)

theorem along {n : ℕ} (hn : Module.finrank ℝ E = n + 1) {u : E} (hu : ‖u‖ = 1) :
    ∫ x, ⟪x, u⟫ ^ 2 ∂stdGaussian E = 1 := by
  have h := transfer hn hu (f := fun p => p.1 ^ 2) (by fun_prop)
  rw [h]
  have hX : HasLaw (fun y : Fin (n + 1) → ℝ => y 0) (gaussianReal 0 1)
      (Measure.pi fun _ => gaussianReal 0 1) :=
    ⟨(measurable_pi_apply _).aemeasurable, (measurePreserving_eval (fun _ : Fin (n + 1) => gaussianReal 0 1) 0).map_eq⟩
  exact EnergyLaw.mean_sq hX

theorem integrable_inner_sq (u : E) : Integrable (fun x : E => ⟪x, u⟫ ^ 2) (stdGaussian E) := by
  refine ((integrable_norm 2).mul_const (‖u‖ ^ 2)).mono' (by fun_prop) (.of_forall fun x => ?_)
  rw [norm_of_nonneg (sq_nonneg _), ← mul_pow]
  exact sq_le_sq' (by have := neg_le_of_abs_le (abs_real_inner_le_norm x u); linarith)
    (le_of_abs_le (abs_real_inner_le_norm x u))

theorem neg_law : (stdGaussian E).map (fun x => -x) = stdGaussian E := by
  have := stdGaussian_map (E := E) (LinearIsometryEquiv.neg ℝ)
  simpa using this

/-! ### The refreshed direction -/

/-- The partially refreshed direction. -/
noncomputable def fresh (ν : ℝ) (u ξ : E) : E := ‖u + ν • ξ‖⁻¹ • (u + ν • ξ)

/-- `r_ν = E[u · u']`. -/
noncomputable def rate (ν : ℝ) (u : E) : ℝ := ∫ ξ, ⟪u, fresh ν u ξ⟫ ∂stdGaussian E

theorem fresh_corr (ν : ℝ) {u : E} (hu : ‖u‖ = 1) (ξ : E) : ⟪u, fresh ν u ξ⟫ =
    PartialRefresh.corr (1 + ν * ⟪ξ, u⟫) (ν ^ 2 * (‖ξ‖ ^ 2 - ⟪ξ, u⟫ ^ 2)) := by
  have uu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have e1 : ⟪u, u + ν • ξ⟫ = 1 + ν * ⟪ξ, u⟫ := by
    rw [inner_add_right, inner_smul_right, uu, real_inner_comm]
  have e2 : ‖u + ν • ξ‖ = √((1 + ν * ⟪ξ, u⟫) ^ 2 + ν ^ 2 * (‖ξ‖ ^ 2 - ⟪ξ, u⟫ ^ 2)) := by
    rw [← sqrt_sq (norm_nonneg (u + ν • ξ)), norm_add_sq_real, inner_smul_right, norm_smul, hu,
      mul_pow, norm_eq_abs, sq_abs, real_inner_comm]
    congr 1; ring
  rw [fresh, inner_smul_right, e1, e2, PartialRefresh.corr, inv_mul_eq_div]

theorem across_nonneg {u : E} (hu : ‖u‖ = 1) (ξ : E) : 0 ≤ ‖ξ‖ ^ 2 - ⟪ξ, u⟫ ^ 2 := by
  have h := abs_real_inner_le_norm ξ u
  rw [hu, mul_one] at h
  have := sq_le_sq' (by linarith [neg_abs_le ⟪ξ, u⟫]) ((le_abs_self _).trans h)
  linarith

/-- `prop:anu`: the expansion of `r_ν` in dimension `D = n + 1`, with an explicit remainder. -/
theorem rate_expansion {n : ℕ} (hn : Module.finrank ℝ E = n + 1) {u : E} (hu : ‖u‖ = 1) (ν : ℝ) :
    |1 - rate ν u - n / 2 * ν ^ 2| ≤
      32 * (∫ ξ, (1 + ⟪ξ, u⟫ ^ 2 + (‖ξ‖ ^ 2 - ⟪ξ, u⟫ ^ 2)) ^ 2 ∂stdGaussian E) * ν ^ 4 := by
  have hi : Integrable (fun ξ : E => (1 + ⟪ξ, u⟫ ^ 2 + (‖ξ‖ ^ 2 - ⟪ξ, u⟫ ^ 2)) ^ 2) (stdGaussian E) := by
    refine (((integrable_const (1:ℝ)).add ((integrable_norm 2).const_mul 2)).add (integrable_norm 4)).congr
      (.of_forall fun ξ => ?_)
    simp only [Pi.add_apply]; ring
  have odd : ∫ ξ, ⟪ξ, u⟫ * (‖ξ‖ ^ 2 - ⟪ξ, u⟫ ^ 2) ∂stdGaussian E = 0 := by
    have h := integral_map (μ := stdGaussian E) (φ := fun x => -x)
      (f := fun ξ => ⟪ξ, u⟫ * (‖ξ‖ ^ 2 - ⟪ξ, u⟫ ^ 2)) (by fun_prop)
      (by fun_prop)
    rw [neg_law] at h
    simp only [inner_neg_left, norm_neg, neg_sq, neg_mul, integral_neg] at h
    linarith
  have h := PartialRefresh.refresh_expansion (P := stdGaussian E) (a := fun ξ => ⟪ξ, u⟫)
    (T := fun ξ => ‖ξ‖ ^ 2 - ⟪ξ, u⟫ ^ 2) (by fun_prop) (by fun_prop) (across_nonneg hu) hi
    (across hn hu).1 odd ν
  simp only [rate, fresh_corr ν hu]
  exact h

/-- `prop:anu`: with `ν² = 2 γ h / D` the refresh lowers the mean of `u` at the rate
`γ (D-1)/D` per unit of `h`. -/
theorem rate_friction {n : ℕ} (hn : Module.finrank ℝ E = n + 1) {u : E} (hu : ‖u‖ = 1) (γ : ℝ)
    (hγ : 0 ≤ γ) : Tendsto (fun h => (1 - rate √(2 * γ * h / (n + 1)) u) / h) (𝓝[>] 0)
      (𝓝 (γ * (n / (n + 1)))) := by
  set K := 32 * (∫ ξ, (1 + ⟪ξ, u⟫ ^ 2 + (‖ξ‖ ^ 2 - ⟪ξ, u⟫ ^ 2)) ^ 2 ∂stdGaussian E)
  have hn1 : (0:ℝ) < n + 1 := by positivity
  have hb : Tendsto (fun h : ℝ => K * (2 * γ / (n + 1)) ^ 2 * h) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun h : ℝ => K * (2 * γ / (n + 1)) ^ 2 * h := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hb)
  filter_upwards [self_mem_nhdsWithin] with h h0
  have h0 : 0 < h := h0
  have hs : √(2 * γ * h / (n + 1)) ^ 2 = 2 * γ * h / (n + 1) := sq_sqrt (by positivity)
  have key := rate_expansion hn hu √(2 * γ * h / (n + 1))
  have e4 : √(2 * γ * h / (n + 1)) ^ 4 = (2 * γ * h / (n + 1)) ^ 2 := by
    rw [show ∀ x : ℝ, x ^ 4 = (x ^ 2) ^ 2 from fun x => by ring, hs]
  rw [hs, e4] at key
  have e : (1 - rate √(2 * γ * h / (n + 1)) u) / h - γ * (n / (n + 1)) =
      (1 - rate √(2 * γ * h / (n + 1)) u - n / 2 * (2 * γ * h / (n + 1))) / h := by
    field_simp
  rw [e, norm_eq_abs, abs_div, abs_of_pos h0, div_le_iff₀ h0]
  refine key.trans (le_of_eq ?_)
  ring

/-- `prop:anu`: the mean of the refreshed direction is `r_ν u`. -/
theorem mean_fresh (ν : ℝ) {u : E} (hu : ‖u‖ = 1) : ∫ ξ, fresh ν u ξ ∂stdGaussian E = rate ν u • u := by
  have mf : Measurable (fresh ν u) := by unfold fresh; fun_prop
  have nf : ∀ ξ, ‖fresh ν u ξ‖ ≤ 1 := fun ξ => by
    rw [fresh, norm_smul, norm_inv, norm_norm]; exact inv_mul_le_one
  have hi : Integrable (fresh ν u) (stdGaussian E) :=
    (integrable_const (1:ℝ)).mono' mf.aestronglyMeasurable (.of_forall nf)
  have uu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  -- components across `u` vanish by reflection
  have key : ∀ w : E, ⟪u, w⟫ = 0 → ∫ ξ, ⟪w, fresh ν u ξ⟫ ∂stdGaussian E = 0 := fun w hw => by
    let R : E ≃ₗᵢ[ℝ] E := (Submodule.span ℝ {w})ᗮ.reflection
    have Rw : R w = -w := Submodule.reflection_orthogonalComplement_singleton_eq_neg w
    have Ru : R u = u := Submodule.reflection_mem_subspace_eq_self
      (Submodule.mem_orthogonal_singleton_iff_inner_left.mpr hw)
    have hR : ∀ ξ, fresh ν u (R ξ) = R (fresh ν u ξ) := fun ξ => by
      have e : u + ν • R ξ = R (u + ν • ξ) := by rw [map_add, map_smul, Ru]
      rw [fresh, fresh, e, R.norm_map, map_smul]
    have h := integral_map (μ := stdGaussian E) (φ := R) (f := fun ξ => ⟪w, fresh ν u ξ⟫)
      R.continuous.measurable.aemeasurable (by fun_prop)
    rw [stdGaussian_map R] at h
    have e : ∀ ξ, ⟪w, fresh ν u (R ξ)⟫ = -⟪w, fresh ν u ξ⟫ := fun ξ => by
      have : ⟪w, R (fresh ν u ξ)⟫ = ⟪R w, R (R (fresh ν u ξ))⟫ := (R.inner_map_map _ _).symm
      rw [hR, this, Rw, inner_neg_left]
      congr 2
      exact Submodule.reflection_reflection _ _
    simp only [e, integral_neg] at h
    linarith
  refine ext_inner_left ℝ fun y => ?_
  rw [← integral_inner hi, inner_smul_right]
  have hy : y = ⟪u, y⟫ • u + (y - ⟪u, y⟫ • u) := by abel
  have hw : ⟪u, y - ⟪u, y⟫ • u⟫ = 0 := by rw [inner_sub_right, inner_smul_right, uu]; ring
  have i1 : Integrable (fun ξ => ⟪u, fresh ν u ξ⟫) (stdGaussian E) := hi.const_inner u
  have i2 : Integrable (fun ξ => ⟪y - ⟪u, y⟫ • u, fresh ν u ξ⟫) (stdGaussian E) := hi.const_inner _
  have e : ∀ ξ, ⟪y, fresh ν u ξ⟫ = ⟪u, y⟫ * ⟪u, fresh ν u ξ⟫ + ⟪y - ⟪u, y⟫ • u, fresh ν u ξ⟫ := fun ξ => by
    conv_lhs => rw [hy, inner_add_left, inner_smul_left, RCLike.conj_to_real]
  simp only [e]
  rw [integral_add (i1.const_mul _) i2, key _ hw, integral_const_mul, add_zero, rate, mul_comm,
    real_inner_comm]

/-- `prop:anu`: if `ν² D → v` as the dimension `D = n + 1` grows, then `r_ν → (1 + v)^{-1/2}`. -/
theorem rate_limit {ν : ℕ → ℝ} {v : ℝ} (hv : 0 ≤ v) (u : ∀ n : ℕ, EuclideanSpace ℝ (Fin (n + 1)))
    (hu : ∀ n, ‖u n‖ = 1) (hν : Tendsto (fun n : ℕ => ν n ^ 2 * (n + 1)) atTop (𝓝 v)) :
    Tendsto (fun n => rate (ν n) (u n)) atTop (𝓝 (1 / √(1 + v))) := by
  have hn : ∀ n, Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1 := fun n => by simp
  have n2 : Tendsto (fun n => ν n ^ 2) atTop (𝓝 0) := by
    have hD : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    refine (hν.div_atTop hD).congr fun n => ?_
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  have hν' : Tendsto (fun n : ℕ => ν n ^ 2 * n) atTop (𝓝 v) := by
    have := hν.sub n2
    rw [sub_zero] at this
    exact this.congr fun n => by ring
  have jen : ∀ {n : ℕ} {X : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}, Measurable X →
      Integrable (fun x => X x ^ 2) (stdGaussian _) →
      ∫ x, |X x| ∂stdGaussian _ ≤ √(∫ x, X x ^ 2 ∂stdGaussian _) := fun {n X} hm hi =>
    integral_abs_le_sqrt ((memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hi)
  have iT : ∀ n, Integrable (fun ξ : EuclideanSpace ℝ (Fin (n + 1)) => ‖ξ‖ ^ 2 - ⟪ξ, u n⟫ ^ 2)
      (stdGaussian _) := fun n => (integrable_norm 2).sub (integrable_inner_sq _)
  have iT2 : ∀ n : ℕ, Integrable (fun ξ : EuclideanSpace ℝ (Fin (n + 1)) =>
      (‖ξ‖ ^ 2 - ⟪ξ, u n⟫ ^ 2 - n) ^ 2) (stdGaussian _) := fun n => by
    refine ((integrable_norm 4).add (integrable_const ((n:ℝ) ^ 2))).mono' (by fun_prop)
      (.of_forall fun ξ => ?_)
    have h0 := across_nonneg (hu n) ξ
    have h1 : ‖ξ‖ ^ 2 - ⟪ξ, u n⟫ ^ 2 ≤ ‖ξ‖ ^ 2 := by linarith [sq_nonneg ⟪ξ, u n⟫]
    rw [norm_of_nonneg (sq_nonneg _)]
    simp only [Pi.add_apply]
    nlinarith [mul_nonneg h0 (Nat.cast_nonneg n : (0:ℝ) ≤ n), mul_le_mul h1 h1 h0 (sq_nonneg ‖ξ‖)]
  have h := PartialRefresh.refresh_limit (P := fun n => stdGaussian (EuclideanSpace ℝ (Fin (n + 1))))
    (a := fun n ξ => ⟪ξ, u n⟫) (T := fun n ξ => ‖ξ‖ ^ 2 - ⟪ξ, u n⟫ ^ 2) (fun n => by fun_prop)
    (fun n => by fun_prop) (fun n => across_nonneg (hu n))
    (fun n => ((memLp_two_iff_integrable_sq (by fun_prop)).mpr (integrable_inner_sq (u n))).integrable (by norm_num))
    iT (fun n => ?_) (fun n => ?_) hv hν'
  · exact h.congr fun n => by simp only [rate, fresh_corr _ (hu n)]
  · refine (jen (by fun_prop) (integrable_inner_sq (u n))).trans ?_
    rw [along (hn n) (hu n), sqrt_one]
  · refine (jen (by fun_prop) (iT2 n)).trans ?_
    rw [(across (hn n) (hu n)).2]

end RTS.ChiMoments
