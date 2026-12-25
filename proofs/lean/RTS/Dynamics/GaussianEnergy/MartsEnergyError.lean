import RTS.Dynamics.PolarGaussian.GaussianPolarStart
import RTS.Dynamics.GaussianEnergy.EnergyErrorLaw

/-!
# The energy error of MARTS from the definition of the sampler
(paper: `lem:beskos-step`, `thm:energy`(iii) for MARTS)

`dkd_step` shows that a DKD step on `(x, u)` acts on `(q, m)` by the scalar formulas behind
`Trajectory` and `EnergyLaw`. With the law of the start this gives the limit for the sampler itself.
-/

open MeasureTheory Measure Real Set Metric ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.MartsLimit

open Sampler GaussianStart RadialStep Trajectory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The kick field `c s(x) = -x/(D-1)` of the exact score of `N(0, I_D)`. -/
noncomputable def field : Unit → E → E := fun _ x => -((1 / (cod E : ℝ)) • x)

/-- The coordinates `V = (m̃ + κ) + i q`. -/
noncomputable def VV (ℓ t : ℝ) (z : Phase E) : ℂ :=
  ⟨(mm z - nn t) / √(2 * nn t) + kap ℓ, qq z⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A kick towards the origin at `y`, with rapidity `δ = a|y|`. -/
theorem inward {y : E} (hy : y ≠ 0) {a : ℝ} (ha : 0 < a) (u : Dir E) :
    ZK (-(a • y)) u = cosh (a * ‖y‖) - ⟪y, (u : E)⟫ / ‖y‖ * sinh (a * ‖y‖) ∧
    ⟪y, (KK (-(a • y)) u : E)⟫ = ‖y‖ * ((⟪y, (u : E)⟫ / ‖y‖ * cosh (a * ‖y‖) - sinh (a * ‖y‖)) /
      (cosh (a * ‖y‖) - ⟪y, (u : E)⟫ / ‖y‖ * sinh (a * ‖y‖))) := by
  have y0 := norm_pos_iff.mpr hy
  have hw : -(a • y) ≠ 0 := neg_ne_zero.mpr (smul_ne_zero ha.ne' hy)
  have nw : ‖-(a • y)‖ = a * ‖y‖ := by rw [norm_neg, norm_smul, Real.norm_of_nonneg ha.le]
  have ax : ‖-(a • y)‖⁻¹ • -(a • y) = -(‖y‖⁻¹ • y) := by
    rw [nw, smul_neg, smul_smul]; congr 2; field_simp
  have e1 : ⟪(u : E), -(‖y‖⁻¹ • y)⟫ = -(⟪y, (u : E)⟫ / ‖y‖) := by
    rw [inner_neg_right, inner_smul_right, real_inner_comm]; ring
  have hZ : ZK (-(a • y)) u = cosh (a * ‖y‖) - ⟪y, (u : E)⟫ / ‖y‖ * sinh (a * ‖y‖) := by
    rw [ZK, ax, nw, Z, e1]; ring
  refine ⟨hZ, ?_⟩
  have h := inner_kick ‖-(a • y)‖ (u := (u : E)) (polar hw).1
  change ⟪(KK (-(a • y)) u : E), _⟫ = _ / ZK (-(a • y)) u at h
  rw [hZ, ax, nw, e1, inner_neg_right, inner_smul_right] at h
  have h2 : ⟪(KK (-(a • y)) u : E), y⟫ = -(‖y‖ * -(‖y‖⁻¹ * ⟪(KK (-(a • y)) u : E), y⟫)) := by
    field_simp
  rw [real_inner_comm, h2, h, ← mul_neg, ← neg_div]
  congr 2; ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `lem:beskos-step` for the step on `(x, u)`: from `x` not parallel to `u`, one DKD step acts on
`(m, q)` by `Phi`, its energy error is `(D-1) Γ(δ, β)`, and `x'` is not parallel to `u'`. -/
theorem dkd_step {ℓ t : ℝ} (hℓ : 0 < ℓ) (t0 : 0 < t) (hn : nn t = cod E) (h0 : 0 < cod E)
    {z : Phase E} (hz : 0 < mm z) :
    let z' := run field ((DKD (hh ℓ t)).map fun m => (m, ())) z
    VV ℓ t z' = Phi ℓ t (VV ℓ t z) ∧ 0 < mm z' ∧
      energy L0 field ((DKD (hh ℓ t)).map fun m => (m, ())) z = nn t *
        EnergyIdentity.Gam (del ℓ t ((VV ℓ t z).re - kap ℓ) (VV ℓ t z).im)
          (bet ℓ t ((VV ℓ t z).re - kap ℓ) (VV ℓ t z).im) := by
  obtain ⟨x, u⟩ := z
  have n0 : (0 : ℝ) < nn t := by rw [hn]; exact_mod_cast h0
  have h1 : 0 < hh ℓ t := by unfold hh; positivity
  set h := hh ℓ t with hh_def
  set y := x + (h / 2) • (u : E) with hy
  set q := ⟪x, (u : E)⟫ with hq
  set m := ‖x‖ ^ 2 - q ^ 2 with hm
  have hz : 0 < m := hz
  have uu : ⟪(u : E), (u : E)⟫ = 1 := by rw [real_inner_self_eq_norm_sq]; simp
  have yu : ⟪y, (u : E)⟫ = q + h / 2 := by
    rw [hy, inner_add_left, inner_smul_left, uu]; simp [hq]
  have yy : ‖y‖ ^ 2 = m + (q + h / 2) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    nth_rw 2 [hy]
    rw [inner_add_right, inner_smul_right, yu, hy, inner_add_left, inner_smul_left,
      real_inner_self_eq_norm_sq, real_inner_comm x (u : E)]
    simp only [RCLike.conj_to_real, ← hq, hm]; ring
  have y0 : y ≠ 0 := by
    intro e; rw [e] at yy; simp at yy; nlinarith [sq_nonneg (q + h / 2)]
  have ny := norm_pos_iff.mpr y0
  -- the scalar variables
  set μ := (m - nn t) / √(2 * nn t) with hμ
  have s0 : √(2 * nn t) ≠ 0 := (sqrt_pos.mpr (by positivity)).ne'
  have eP : PP ℓ t μ q = ‖y‖ ^ 2 := by
    rw [PP, hμ, mul_div_cancel₀ _ s0, yy, ← hh_def]; ring
  have sP : √(PP ℓ t μ q) = ‖y‖ := by rw [eP, sqrt_sq ny.le]
  have eδ : del ℓ t μ q = h * (1 / nn t) * ‖y‖ := by rw [del, sP]
  set δ := del ℓ t μ q with hδ
  set β := bet ℓ t μ q with hβ
  have eβ : β + δ / 2 = artanh ((q + h / 2) / ‖y‖) := by
    rw [hβ, bet, sP, ← hδ, ← hh_def]; ring
  have rng : (q + h / 2) / ‖y‖ ∈ Ioo (-1 : ℝ) 1 := by
    have : |q + h / 2| < ‖y‖ := abs_lt_of_sq_lt_sq (by rw [yy]; linarith) ny.le
    rw [abs_lt] at this
    exact ⟨by rw [lt_div_iff₀ ny]; linarith, by rw [div_lt_one ny]; exact this.2⟩
  have eT : tanh (β + δ / 2) = (q + h / 2) / ‖y‖ := by rw [eβ, tanh_artanh rng]
  -- the kick
  have ha : 0 < h * (1 / nn t) := by positivity
  have ew : h • field () y = -((h * (1 / nn t)) • y) := by
    rw [field, smul_neg, smul_smul, hn]
  obtain ⟨k1, k2⟩ := inward y0 ha u
  rw [yu, ← eδ, ← eT] at k1 k2
  rw [rapidity_kick] at k2
  set u' := KK (-((h * (1 / nn t)) • y)) u with hu'
  have uu' : ⟪(u' : E), (u' : E)⟫ = 1 := by rw [real_inner_self_eq_norm_sq]; simp
  have ez : run field ((DKD h).map fun m => (m, ())) (x, u) = (y + (h / 2) • (u' : E), u') := by
    simp only [DKD, List.map, run, act, ← hy, ew, ← hu']
  have eL : tot field ((DKD h).map fun m => (m, ())) (x, u) =
      log (ZK (-((h * (1 / nn t)) • y)) u) := by
    simp only [DKD, List.map, tot, lz, act, ← hy, ew]; ring
  set p' := ‖y‖ * tanh (β - δ / 2) with hp'
  have ep : pout ℓ t μ q = p' := by rw [pout, sP]
  have q' : qq (y + (h / 2) • (u' : E), u') = p' + h / 2 := by
    simp only [qq]
    rw [inner_add_left, inner_smul_left, uu', k2]; simp
  have xx' : ‖y + (h / 2) • (u' : E)‖ ^ 2 = ‖y‖ ^ 2 + h * p' + h ^ 2 / 4 := by
    rw [norm_add_sq_real, inner_smul_right, k2, norm_smul, Sampler.norm_dir, mul_one, norm_eq_abs,
      sq_abs]
    ring
  have m' : mm (y + (h / 2) • (u' : E), u') = ‖y‖ ^ 2 - p' ^ 2 := by
    rw [mm, q', xx']; ring
  have xx : ‖x‖ ^ 2 = ‖y‖ ^ 2 - h * (q + h / 2) + h ^ 2 / 4 := by rw [yy, hm]; ring
  have eV : (VV ℓ t (x, u)).re - kap ℓ = μ := by simp only [VV]; rw [add_sub_cancel_right]; rfl
  have eI : (VV ℓ t (x, u)).im = q := rfl
  intro z'
  have hz' : z' = (y + (h / 2) • (u' : E), u') := ez
  refine ⟨?_, ?_, ?_⟩
  · rw [hz', Phi, eV, eI, VV, q', m', muout, qout, ep, eP]
  · rw [hz', m', hp', mul_pow]
    have := tanh_sq_lt_one (β - δ / 2)
    nlinarith [pow_pos ny 2]
  · rw [eV, eI, energy, eL, ez, L0, L0, xx', xx, k1, ← hn]
    have R := rapidity_energy (P := ‖y‖ ^ 2) (h := h) (c := 1 / nn t) (by positivity) β
    simp only [sqrt_sq ny.le, ← eδ, one_div_one_div] at R
    rw [EnergyIdentity.Gam, ← R, ← hp', eT, mul_div_cancel₀ _ ny.ne']
    ring

/-- The energy error of `K` steps in the scalar variables. -/
theorem energy_eq {ℓ t : ℝ} (hℓ : 0 < ℓ) (t0 : 0 < t) (hn : nn t = cod E) (h0 : 0 < cod E)
    (K : ℕ) {z : Phase E} (hz : 0 < mm z) :
    energy L0 field (moves (DKD (hh ℓ t)) fun _ : Fin K => ()) z = EnergyLaw.WW ℓ t K (VV ℓ t z) := by
  induction K generalizing z with
  | zero => simp [moves, energy, run, tot, EnergyLaw.WW]
  | succ K ih =>
    obtain ⟨a, b, c⟩ := dkd_step hℓ t0 hn h0 hz
    have e : moves (DKD (hh ℓ t)) (fun _ : Fin (K + 1) => ()) =
        ((DKD (hh ℓ t)).map fun m => (m, ())) ++ moves (DKD (hh ℓ t)) fun _ : Fin K => () := by
      simp [moves, List.ofFn_succ]
    have h2 : EnergyLaw.WW ℓ t (K + 1) (VV ℓ t z) = EnergyLaw.WW ℓ t K (Phi ℓ t (VV ℓ t z)) +
        nn t * EnergyIdentity.Gam (del ℓ t ((VV ℓ t z).re - kap ℓ) (VV ℓ t z).im)
          (bet ℓ t ((VV ℓ t z).re - kap ℓ) (VV ℓ t z).im) := by
      simp only [EnergyLaw.WW]
      rw [Finset.sum_range_succ']
      simp only [Function.iterate_succ_apply, Function.iterate_zero, id]
    rw [h2, ← a, ← ih b, ← c, e, energy, energy, energy, run_append, tot_append]
    ring

/-! ### The limit -/

/-- `ℝ^D` with `D = n + 1`. -/
abbrev Sp (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

/-- The energy error of a MARTS trajectory on `N(0, I_D)`, `D = n + 1`, with the exact score, the step
`h = ℓ D^{1/4}`, that is `h_⊥ = ℓ D^{-1/4}`, and `K = ⌊ϑ/h_⊥ + 1/2⌋` DKD steps. -/
noncomputable def W (ℓ ϑ : ℝ) (n : ℕ) : Phase (Sp n) → ℝ :=
  energy L0 field (moves (DKD (ℓ * ((n : ℝ) + 1) ^ (1 / 4 : ℝ)))
    fun _ : Fin ⌊ϑ / (ℓ * ((n : ℝ) + 1) ^ (-(1 / 4) : ℝ)) + 1 / 2⌋₊ => ())

instance (n : ℕ) : IsProbabilityMeasure (rho (L0 : Sp n → ℝ)) := by unfold rho; infer_instance

omit [FiniteDimensional ℝ E] in
theorem measurable_field : Measurable fun p : E × Unit => field p.2 p.1 := by
  unfold field; fun_prop

theorem measurable_W (ℓ ϑ : ℝ) (n : ℕ) : Measurable (W ℓ ϑ n) := by
  obtain ⟨a, b⟩ := measurable_run' (measurable_field (E := Sp n))
    (moves (DKD (ℓ * ((n : ℝ) + 1) ^ (1 / 4 : ℝ)))
      fun _ : Fin ⌊ϑ / (ℓ * ((n : ℝ) + 1) ^ (-(1 / 4) : ℝ)) + 1 / 2⌋₊ => ())
  have := measurable_L0 (E := Sp n)
  unfold W energy; fun_prop

theorem cod_Sp (n : ℕ) : cod (Sp n) = n := by simp [cod]

/-- In every dimension `D ≥ 2` the energy error has the law analysed in `EnergyLaw`. -/
theorem law_W {ℓ ϑ : ℝ} (hℓ : 0 < ℓ) {n : ℕ} (h0 : 0 < n) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, HasLaw (X i) (gaussianReal 0 1) P) (hi : iIndepFun X P) :
    (rho (L0 : Sp n → ℝ)).map (W ℓ ϑ n) = P.map (EnergyLaw.W ℓ ϑ X n) := by
  have t0 := EnergyLaw.tt_pos n
  have e2 : EnergyLaw.tt n ^ 2 = ((n : ℝ) + 1) ^ (-(1 / 4) : ℝ) := by
    rw [EnergyLaw.tt, ← rpow_natCast, ← rpow_mul (by positivity)]; norm_num
  have eh : ℓ * ((n : ℝ) + 1) ^ (1 / 4 : ℝ) = hh ℓ (EnergyLaw.tt n) := by
    rw [hh, e2, rpow_neg (by positivity), div_inv_eq_mul]
  have hn : nn (EnergyLaw.tt n) = cod (Sp n) := by rw [EnergyLaw.nn_tt, cod_Sp]
  -- both are the same function of `(q, m)`
  let φ : ℝ × ℝ → ℝ := fun p => EnergyLaw.WW ℓ (EnergyLaw.tt n) (EnergyLaw.steps ℓ ϑ (EnergyLaw.tt n))
    ⟨(p.2 - n) / √(2 * n) + kap ℓ, p.1⟩
  have mφ : Measurable φ := by
    refine (EnergyLaw.measurable_WW _ _ _).comp ?_
    have : (fun p : ℝ × ℝ => (⟨(p.2 - n) / √(2 * n) + kap ℓ, p.1⟩ : ℂ)) =
        fun p => (((p.2 - n) / √(2 * n) + kap ℓ : ℝ) : ℂ) + ((p.1 : ℝ) : ℂ) * Complex.I := by
      funext p; exact Complex.mk_eq_add_mul_I _ _
    rw [this]; fun_prop
  have e1 : W ℓ ϑ n =ᵐ[rho L0] φ ∘ fun z => (qq z, mm z) := by
    filter_upwards [mm_pos (E := Sp n) (n := n) (by simp) h0] with z hz
    rw [W, eh, ← e2]
    have := energy_eq hℓ t0 hn (by rw [cod_Sp]; exact h0)
      (EnergyLaw.steps ℓ ϑ (EnergyLaw.tt n)) hz
    refine this.trans ?_
    simp only [φ, Function.comp_apply, VV, EnergyLaw.nn_tt]
  have e3 : EnergyLaw.W ℓ ϑ X n =
      φ ∘ fun ω => (X 0 ω, ∑ k ∈ Finset.range n, X (k + 1) ω ^ 2) := rfl
  have aX : AEMeasurable (fun ω => (X 0 ω, ∑ k ∈ Finset.range n, X (k + 1) ω ^ 2)) P := by
    have := fun i => (hX i).aemeasurable
    fun_prop
  rw [Measure.map_congr e1, ← Measure.map_map mφ measurable_qm,
    law_qm (E := Sp n) (n := n) (by simp) hX hi, e3,
    AEMeasurable.map_map_of_aemeasurable mφ.aemeasurable aX]

/-- `thm:energy`(iii) for MARTS, for the sampler itself: with `z₀ ~ ρ₀ = N(0, I_D) ⊗ Unif(S)`,
`h_⊥ = ℓ D^{-1/4}`, `K = ⌊ϑ/h_⊥ + 1/2⌋` and `σ_W² = ℓ⁴ sin²(ϑ/√2)/18`, the energy error converges in law
to `N(σ_W²/2, σ_W²)` and the acceptance rate converges to `2 Φ(-σ_W/2)`. -/
theorem marts_limit {ℓ ϑ : ℝ} (hℓ : 0 < ℓ) (hϑ : 0 < ϑ) {σ : NNReal}
    (hσ : (σ : ℝ) ^ 2 = ℓ ^ 4 * (1 / 18 * sin (ϑ / √2) ^ 2)) :
    TendstoInDistribution (W ℓ ϑ) atTop (id : ℝ → ℝ) (fun n => rho (L0 : Sp n → ℝ))
        (gaussianReal ((σ : ℝ) ^ 2 / 2) (σ ^ 2)) ∧
      Tendsto (fun n => ∫⁻ z, ENNReal.ofReal (min 1 (exp (-W ℓ ϑ n z))) ∂rho (L0 : Sp n → ℝ)) atTop
        (𝓝 (2 * gaussianReal 0 1 (Set.Iic (-(σ : ℝ) / 2)))) := by
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ => gaussianReal 0 1
  let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω => ω i
  have hX : ∀ i, HasLaw (X i) (gaussianReal 0 1) P := fun i =>
    ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval_infinitePi _ i).map_eq⟩
  have hi : iIndepFun X P := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun i => measurable_pi_apply i)]
    change P.map id = _
    rw [Measure.map_id]
    change Measure.infinitePi (fun _ => gaussianReal 0 1) = _
    congr 1; funext i; exact (hX i).map_eq.symm
  obtain ⟨A, B⟩ := EnergyLaw.energy_limit hX hi hℓ hϑ hσ
  have ev : ∀ᶠ n : ℕ in atTop, 0 < n := eventually_gt_atTop 0
  constructor
  · refine ⟨fun n => (measurable_W ℓ ϑ n).aemeasurable, aemeasurable_id, ?_⟩
    refine A.tendsto.congr' ?_
    filter_upwards [ev] with n hn
    exact Subtype.ext (law_W hℓ hn hX hi).symm
  · refine B.congr' ?_
    filter_upwards [ev] with n hn
    have mf : Measurable fun w : ℝ => ENNReal.ofReal (min 1 (exp (-w))) := by fun_prop
    rw [← lintegral_map' (f := fun w : ℝ => ENNReal.ofReal (min 1 (exp (-w)))) mf.aemeasurable
      (EnergyLaw.aemeasurable_W hX ℓ ϑ n), ← law_W hℓ hn hX hi,
      lintegral_map mf (measurable_W ℓ ϑ n)]

end RTS.MartsLimit
