import RTS.Bias.RadialTargets.DoeblinEquivariant
import RTS.Bias.RadialTargets.RefreshedChainKernel
import RTS.Dynamics.ProductTargets.ProductStartLaw

/-!
# A Doeblin condition from the shape of the trajectories (paper: `lem:gc-tv`, `prop:gc-ergodic`)

`Y x u` is the end of a trajectory of length `S` from `x` with the direction `u`, and `X x (u, ω)` is a random perturbation of it.

* `Shoot`: `Y` is Lipschitz on a ball, trajectories through the origin are straight, no trajectory is longer than `S`, and every trajectory can be
  run backwards.
* `Near`: `X` is close to `Y` with a high probability, and it is Lipschitz in the direction on an event of high probability.

By the intermediate value theorem on the sphere, the trajectories from `x` reach every length between `| |x| - S |` and `|x| + S` (`reach`), and for
`|x| < S` they reach a point orthogonal to `x` (`ortho`). The Lipschitz bound turns these points into events of positive probability, uniformly over
all pairs `X`, `Y` with the same constants.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal

namespace RTS.BiasShoot

open Sampler Existence LargeSquare RadialLaw ProductStart BiasIso BiasEqui BiasMinor BiasKernel

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The properties of a trajectory without noise. -/
structure Shoot (Y : E → Dir E → E) (S Λ B : ℝ) : Prop where
  lip : ∀ (x x' : E) (u u' : Dir E), ‖x‖ ≤ B → ‖x'‖ ≤ B → ‖Y x u - Y x' u'‖ ≤ Λ * (‖x - x'‖ + ‖(u : E) - u'‖)
  ray : ∀ (c : ℝ) (u : Dir E), Y (c • (u : E)) u = (c + S) • (u : E)
  path : ∀ x u, ‖Y x u - x‖ ≤ S
  rev : ∀ x u, ∃ v, Y (Y x u) v = x

/-- A random perturbation of the trajectories. -/
structure Near {Ω : Type u} [MeasurableSpace Ω] (X : E → Dir E × Ω → E) (Y : E → Dir E → E) (Q : Measure Ω) (ϵ Λ B : ℝ) : Prop where
  meas : Measurable fun p : E × (Dir E × Ω) => X p.1 p.2
  close : ∀ (x : E) (u : Dir E), ‖x‖ ≤ B → Q {ω | ϵ < ‖X x (u, ω) - Y x u‖} ≤ ENNReal.ofReal (1 / 8)
  good : ∃ G : Set Ω, Q Gᶜ ≤ ENNReal.ofReal (1 / 4) ∧ ∀ ω ∈ G, ∀ (x : E) (u u' : Dir E), ‖x‖ ≤ B → ‖X x (u, ω) - X x (u', ω)‖ ≤ Λ * ‖(u : E) - u'‖

section sphere

/-- The probability of a cap of the sphere has a positive lower bound that does not depend on the centre. -/
theorem cap [Nontrivial E] {δ : ℝ} (δ0 : 0 < δ) : ∃ p : ℝ, 0 < p ∧ ∀ u₀ : Dir E, ENNReal.ofReal p ≤ unif E {u : Dir E | ‖(u : E) - u₀‖ ≤ δ} := by
  obtain ⟨u₁⟩ := SphereMoments.dir_nonempty (E := E)
  obtain ⟨t, -, ft, ht⟩ := finite_cover_balls_of_compact (isCompact_univ (X := Dir E)) δ0
  have mc : ∀ u₀ : Dir E, MeasurableSet {u : Dir E | ‖(u : E) - u₀‖ ≤ δ} := fun u₀ => measurableSet_le (by fun_prop) measurable_const
  have inv : ∀ u₀ : Dir E, unif E {u : Dir E | ‖(u : E) - u₀‖ ≤ δ} = unif E {u : Dir E | ‖(u : E) - u₁‖ ≤ δ} := fun u₀ => by
    obtain ⟨g, hg⟩ := exists_rot (show ‖(u₁ : E)‖ = ‖(u₀ : E)‖ by rw [norm_dir, norm_dir])
    have mr : Measurable (rotD g : Dir E → Dir E) := (g.continuous.comp continuous_subtype_val).measurable.subtype_mk
    conv_lhs => rw [← unif_rot g, Measure.map_apply mr (mc u₀)]
    congr 1
    ext u
    have : ‖((rotD g u : Dir E) : E) - u₀‖ = ‖(u : E) - u₁‖ := by
      rw [← hg]; change ‖g (u : E) - g (u₁ : E)‖ = _; rw [← map_sub, LinearIsometryEquiv.norm_map]
    simp only [mem_preimage, mem_setOf_eq, this]
  obtain ⟨m, hm⟩ : ∃ m, m = (unif E).real {u : Dir E | ‖(u : E) - u₁‖ ≤ δ} := ⟨_, rfl⟩
  have mpos : 0 < m := by
    by_contra hneg
    have m0 : m = 0 := le_antisymm (not_lt.mp hneg) (by rw [hm]; exact measureReal_nonneg)
    have z : unif E {u : Dir E | ‖(u : E) - u₁‖ ≤ δ} = 0 := by
      rw [hm, measureReal_eq_zero_iff] at m0; exact m0
    have : unif E univ = 0 := by
      refine measure_mono_null ht ((measure_biUnion_null_iff ft.countable).mpr fun u₀ _ => ?_)
      refine measure_mono_null (fun u hu => ?_) ((inv u₀).trans z)
      rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] at hu
      exact hu.le
    rw [measure_univ] at this
    exact one_ne_zero this
  exact ⟨m, mpos, fun u₀ => by rw [inv, hm, ofReal_measureReal]⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem sphere_conn (hD : 2 ≤ Module.finrank ℝ E) : PreconnectedSpace (Dir E) := by
  haveI : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  refine Subtype.preconnectedSpace (isPreconnected_sphere ?_ _ _)
  rw [← Module.finrank_eq_rank]
  exact_mod_cast (show 1 < Module.finrank ℝ E by omega)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The direction of a point. -/
theorem direction [Nontrivial E] (x : E) : ∃ e : Dir E, x = ‖x‖ • (e : E) := by
  obtain ⟨u₁⟩ : Nonempty (Dir E) := by
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    exact ⟨⟨‖v‖⁻¹ • v, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩⟩
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨u₁, by simp⟩
  · have := norm_ne_zero_iff.mpr hx
    exact ⟨⟨‖x‖⁻¹ • x, by simp [norm_smul, inv_mul_cancel₀ this]⟩, by simp [smul_smul, mul_inv_cancel₀ this]⟩

end sphere

section shoot

variable {Y : E → Dir E → E} {S Λ B : ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Shoot.cont (h : Shoot Y S Λ B) {x : E} (hx : ‖x‖ ≤ B) : Continuous (Y x) := by
  have : LipschitzWith (Real.toNNReal Λ) (Y x) := LipschitzWith.of_dist_le_mul fun u u' => by
    have := h.lip x x u u' hx hx
    rw [sub_self, norm_zero, zero_add] at this
    rw [dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
    exact this.trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal Λ) (norm_nonneg _))
  exact this.continuous

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The ends in the direction of the start and in the opposite direction. -/
theorem Shoot.ends (h : Shoot Y S Λ B) {x : E} {e : Dir E} (hx : x = ‖x‖ • (e : E)) :
    Y x e = (‖x‖ + S) • (e : E) ∧ Y x (-e) = (‖x‖ - S) • (e : E) := by
  constructor
  · conv_lhs => rw [hx]
    exact h.ray _ _
  · have : x = (-‖x‖) • ((-e : Dir E) : E) := by
      conv_lhs => rw [hx]
      change ‖x‖ • (e : E) = (-‖x‖) • (-(e : E)); module
    conv_lhs => rw [this]
    rw [h.ray]
    change (-‖x‖ + S) • (-(e : E)) = _; module

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The trajectories from `x` reach every length between `| |x| - S |` and `|x| + S`. -/
theorem Shoot.reach [Nontrivial E] (hD : 2 ≤ Module.finrank ℝ E) (h : Shoot Y S Λ B) (S0 : 0 < S) {x : E} (hx : ‖x‖ ≤ B) {τ : ℝ} (h1 : |‖x‖ - S| ≤ τ)
    (h2 : τ ≤ ‖x‖ + S) : ∃ u₀, ‖Y x u₀‖ = τ := by
  haveI := sphere_conn hD
  obtain ⟨e, he⟩ := direction x
  obtain ⟨e1, e2⟩ := h.ends he
  have c := (h.cont hx).norm
  refine mem_range_of_exists_le_of_exists_ge c ⟨-e, ?_⟩ ⟨e, ?_⟩
  · rw [e2, norm_smul, norm_dir, mul_one]; exact h1
  · rw [e1, norm_smul, norm_dir, mul_one, Real.norm_of_nonneg (by positivity)]; exact h2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- For `|x| < S` a trajectory from `x` reaches a point orthogonal to `x`. -/
theorem Shoot.ortho [Nontrivial E] (hD : 2 ≤ Module.finrank ℝ E) (h : Shoot Y S Λ B) (S0 : 0 < S) (L1 : 1 ≤ Λ) (hB : 2 * S ≤ B) {x : E} (hx : ‖x‖ < S) :
    ∃ u₀, ⟪Y x u₀, x⟫ = 0 ∧ (S - ‖x‖) / Λ ≤ ‖Y x u₀‖ ∧ ‖Y x u₀‖ ^ 2 ≤ S ^ 2 - ‖x‖ ^ 2 := by
  haveI := sphere_conn hD
  obtain ⟨e, he⟩ := direction x
  obtain ⟨e1, e2⟩ := h.ends he
  have xB : ‖x‖ ≤ B := by linarith
  have c : Continuous fun u => ⟪Y x u, (e : E)⟫ := (h.cont xB).inner continuous_const
  have ee : ⟪(e : E), (e : E)⟫ = 1 := by rw [real_inner_self_eq_norm_sq, norm_dir, one_pow]
  obtain ⟨u₀, hu⟩ : (0 : ℝ) ∈ range fun u => ⟪Y x u, (e : E)⟫ := by
    refine mem_range_of_exists_le_of_exists_ge c ⟨-e, ?_⟩ ⟨e, ?_⟩
    · rw [e2, real_inner_smul_left, ee]; linarith
    · rw [e1, real_inner_smul_left, ee]; have := norm_nonneg x; linarith
  have hu' : ⟪Y x u₀, (e : E)⟫ = 0 := hu
  have o : ⟪Y x u₀, x⟫ = 0 := by
    have h0 : ⟪Y x u₀, x⟫ = ⟪Y x u₀, ‖x‖ • (e : E)⟫ := by rw [← he]
    rw [h0, inner_smul_right, hu', mul_zero]
  refine ⟨u₀, o, ?_, ?_⟩
  · obtain ⟨v, hv⟩ := h.rev x u₀
    have p := h.path x u₀
    have yB : ‖Y x u₀‖ ≤ B := by
      have := norm_sub_norm_le (Y x u₀) x
      linarith
    have l := h.lip (Y x u₀) 0 v v yB (by rw [norm_zero]; linarith)
    have z : Y 0 v = S • (v : E) := by have := h.ray 0 v; rwa [zero_smul, zero_add] at this
    rw [hv, z, sub_zero, sub_self, norm_zero, add_zero] at l
    have n := norm_sub_norm_le (S • (v : E)) x
    rw [norm_smul, norm_dir, mul_one, Real.norm_of_nonneg S0.le, norm_sub_rev] at n
    rw [div_le_iff₀ (by linarith)]; linarith
  · have p := h.path x u₀
    have : ‖Y x u₀ - x‖ ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ (norm_nonneg _) p 2
    rw [norm_sub_sq_real, o] at this; linarith

end shoot

section noisy

variable {Ω : Type u} [MeasurableSpace Ω] {X : E → Dir E × Ω → E} {Y : E → Dir E → E} {Q : Measure Ω} [IsProbabilityMeasure Q] {S Λ B ϵ : ℝ}

/-- The kernel of the perturbed trajectories. -/
noncomputable def kr (X : E → Dir E × Ω → E) (Q : Measure Ω) : Kernel E E := ker ((unif E).prod Q) fun p : E × (Dir E × Ω) => X p.1 p.2

theorem markov_kr [Nontrivial E] (h : Near X Y Q ϵ Λ B) : IsMarkovKernel (kr X Q) := markov_ker h.meas

/-- The perturbed trajectory hits a neighbourhood of every end `Y x u₀`. -/
theorem hit [Nontrivial E] (hY : Shoot Y S Λ B) (h : Near X Y Q ϵ Λ B) (L0 : 0 ≤ Λ) {δ p : ℝ} (p0 : 0 ≤ p)
    (hp : ∀ u₀ : Dir E, ENNReal.ofReal p ≤ unif E {u : Dir E | ‖(u : E) - u₀‖ ≤ δ}) {x : E} (hx : ‖x‖ ≤ B) (u₀ : Dir E) :
    ENNReal.ofReal (p * (7 / 8)) ≤ kr X Q x {y | ‖y - Y x u₀‖ ≤ Λ * δ + ϵ} := by
  have mX : Measurable fun q : Dir E × Ω => X x q := h.meas.comp measurable_prodMk_left
  have mY : Measurable fun q : Dir E × Ω => Y x q.1 := (hY.cont hx).measurable.comp measurable_fst
  have mA : MeasurableSet {y : E | ‖y - Y x u₀‖ ≤ Λ * δ + ϵ} := measurableSet_le (by fun_prop) measurable_const
  have m1 : MeasurableSet {q : Dir E × Ω | ‖(q.1 : E) - u₀‖ ≤ δ ∧ ‖X x q - Y x q.1‖ ≤ ϵ} :=
    (measurableSet_le (f := fun q : Dir E × Ω => ‖(q.1 : E) - u₀‖) (by fun_prop) measurable_const).inter
      (measurableSet_le (f := fun q : Dir E × Ω => ‖X x q - Y x q.1‖) (mX.sub mY).norm measurable_const)
  have mc : MeasurableSet {u : Dir E | ‖(u : E) - u₀‖ ≤ δ} := measurableSet_le (by fun_prop) measurable_const
  rw [kr, ker_apply h.meas, Measure.map_apply mX mA]
  calc ENNReal.ofReal (p * (7 / 8)) = ENNReal.ofReal (7 / 8) * ENNReal.ofReal p := by rw [← ENNReal.ofReal_mul (by norm_num), mul_comm]
    _ ≤ ENNReal.ofReal (7 / 8) * unif E {u : Dir E | ‖(u : E) - u₀‖ ≤ δ} := mul_le_mul' le_rfl (hp u₀)
    _ = ∫⁻ _ in {u : Dir E | ‖(u : E) - u₀‖ ≤ δ}, ENNReal.ofReal (7 / 8) ∂unif E := by rw [setLIntegral_const]
    _ ≤ ∫⁻ u in {u : Dir E | ‖(u : E) - u₀‖ ≤ δ}, Q (Prod.mk u ⁻¹' {q : Dir E × Ω | ‖(q.1 : E) - u₀‖ ≤ δ ∧ ‖X x q - Y x q.1‖ ≤ ϵ}) ∂unif E := by
        refine setLIntegral_mono' mc fun u hu => ?_
        have e1 : Prod.mk u ⁻¹' {q : Dir E × Ω | ‖(q.1 : E) - u₀‖ ≤ δ ∧ ‖X x q - Y x q.1‖ ≤ ϵ} = {ω | ϵ < ‖X x (u, ω) - Y x u‖}ᶜ := by
          ext ω; simp only [mem_preimage, mem_setOf_eq, mem_compl_iff, not_lt]
          exact ⟨fun h => h.2, fun h => ⟨hu, h⟩⟩
        have mB : MeasurableSet {ω | ϵ < ‖X x (u, ω) - Y x u‖} :=
          measurableSet_lt measurable_const ((mX.comp measurable_prodMk_left).sub measurable_const).norm
        rw [e1, prob_compl_eq_one_sub mB]
        calc ENNReal.ofReal (7 / 8) = 1 - ENNReal.ofReal (1 / 8) := by
              rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]; norm_num
          _ ≤ _ := tsub_le_tsub_left (h.close x u hx) _
    _ ≤ ∫⁻ u, Q (Prod.mk u ⁻¹' {q : Dir E × Ω | ‖(q.1 : E) - u₀‖ ≤ δ ∧ ‖X x q - Y x q.1‖ ≤ ϵ}) ∂unif E := setLIntegral_le_lintegral _ _
    _ = ((unif E).prod Q) {q : Dir E × Ω | ‖(q.1 : E) - u₀‖ ≤ δ ∧ ‖X x q - Y x q.1‖ ≤ ϵ} := (Measure.prod_apply m1).symm
    _ ≤ _ := measure_mono fun q hq => by
        have l := hY.lip x x q.1 u₀ hx hx
        rw [sub_self, norm_zero, zero_add] at l
        have := norm_sub_le_norm_sub_add_norm_sub (X x q) (Y x q.1) (Y x u₀)
        have l2 : Λ * ‖(q.1 : E) - u₀‖ ≤ Λ * δ := mul_le_mul_of_nonneg_left hq.1 L0
        change ‖X x q - Y x u₀‖ ≤ Λ * δ + ϵ
        linarith [hq.2]

/-- The perturbed trajectory reaches a neighbourhood of every length between `| |x| - S |` and `|x| + S`. -/
theorem reach [Nontrivial E] (hD : 2 ≤ Module.finrank ℝ E) (hY : Shoot Y S Λ B) (h : Near X Y Q ϵ Λ B) (S0 : 0 < S) (L0 : 0 ≤ Λ) {δ p κ : ℝ} (p0 : 0 ≤ p)
    (hp : ∀ u₀ : Dir E, ENNReal.ofReal p ≤ unif E {u : Dir E | ‖(u : E) - u₀‖ ≤ δ}) (hκ : Λ * δ + ϵ ≤ κ) {x : E} (hx : ‖x‖ ≤ B) {τ : ℝ}
    (h1 : |‖x‖ - S| ≤ τ) (h2 : τ ≤ ‖x‖ + S) : ENNReal.ofReal (p * (7 / 8)) ≤ kr X Q x {y | τ - κ ≤ ‖y‖ ∧ ‖y‖ ≤ τ + κ} := by
  obtain ⟨u₀, hu⟩ := hY.reach hD S0 hx h1 h2
  refine (hit hY h L0 p0 hp hx u₀).trans (measure_mono fun y hy => ?_)
  have h3 := abs_norm_sub_norm_le y (Y x u₀)
  rw [hu] at h3
  have h4 := abs_le.mp (h3.trans ((show ‖y - Y x u₀‖ ≤ _ from hy).trans hκ))
  exact ⟨by linarith [h4.1], by linarith [h4.2]⟩

/-- The perturbed trajectory reaches points that are almost orthogonal to the start. -/
theorem ang [Nontrivial E] (hD : 2 ≤ Module.finrank ℝ E) {S Λ B : ℝ} (S0 : 0 < S) (L1 : 1 ≤ Λ) (hB : 2 * S ≤ B) {a b : ℝ} (a0 : 0 < a) (bS : b < S) :
    ∃ a' b' κ : ℝ, 0 < a' ∧ b' < S ∧ 0 < κ ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q] {X : E → Dir E × Ω → E}
      {Y : E → Dir E → E} {ϵ δ p : ℝ}, Shoot Y S Λ B → Near X Y Q ϵ Λ B → 0 ≤ p →
      (∀ u₀ : Dir E, ENNReal.ofReal p ≤ unif E {u : Dir E | ‖(u : E) - u₀‖ ≤ δ}) → Λ * δ + ϵ ≤ κ → Ang (kr X Q) a b a' b' (ENNReal.ofReal (p * (7 / 8))) := by
  have L0 : 0 < Λ := by linarith
  obtain ⟨m, hm⟩ : ∃ m, m = (S - b) / Λ := ⟨_, rfl⟩
  have m0 : 0 < m := by rw [hm]; exact div_pos (by linarith) L0
  have q0 : 0 < a ^ 2 / (4 * S) := by positivity
  refine ⟨m / 2, S - a ^ 2 / (4 * S), min (m / 20) (a ^ 2 / (4 * S)), by positivity, by linarith, lt_min (by positivity) (by positivity), ?_⟩
  intro Ω _ Q _ X Y ϵ δ p hY h p0 hp hκ x x1 x2
  obtain ⟨u₀, o, l, up⟩ := hY.ortho hD S0 L1 hB (show ‖x‖ < S by linarith)
  have k1 := hκ.trans (min_le_left _ _)
  have k2 := hκ.trans (min_le_right _ _)
  refine (hit hY h L0.le p0 hp (show ‖x‖ ≤ B by linarith) u₀).trans (measure_mono fun y hy => ?_)
  have hy' : ‖y - Y x u₀‖ ≤ Λ * δ + ϵ := hy
  have l' : m ≤ ‖Y x u₀‖ := by
    refine le_trans ?_ l
    rw [hm]; gcongr
  have up' : ‖Y x u₀‖ ≤ S - a ^ 2 / (2 * S) := by
    have a2 : a ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ a0.le x1 2
    have aS : a ^ 2 / (2 * S) ≤ S := by rw [div_le_iff₀ (by positivity)]; nlinarith
    refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2
    have e1 : (S - a ^ 2 / (2 * S)) ^ 2 = S ^ 2 - a ^ 2 + (a ^ 2 / (2 * S)) ^ 2 := by field_simp; ring
    rw [e1]; nlinarith [sq_nonneg (a ^ 2 / (2 * S))]
  have n1 := norm_sub_norm_le y (Y x u₀)
  have n2 := norm_sub_norm_le (Y x u₀) y
  rw [norm_sub_rev] at n2
  have hs : a ^ 2 / (2 * S) = 2 * (a ^ 2 / (4 * S)) := by field_simp; ring
  refine ⟨by linarith, by linarith, ?_⟩
  have e2 : ⟪y, x⟫ = ⟪y - Y x u₀, x⟫ := by rw [inner_sub_left, o, sub_zero]
  rw [e2]
  refine (abs_real_inner_le_norm _ _).trans ?_
  have : ‖y - Y x u₀‖ ≤ ‖y‖ / 10 := by linarith
  calc ‖y - Y x u₀‖ * ‖x‖ ≤ ‖y‖ / 10 * ‖x‖ := by gcongr
    _ = _ := by ring

end noisy

end RTS.BiasShoot
