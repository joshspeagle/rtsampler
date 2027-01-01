import RTS.Dynamics.PolarGaussian.GaussianPolarStart
import RTS.Dynamics.GaussianEnergy.EnergyErrorLaw

/-!
# The energy error of MARTS from the definition of the sampler
(paper: `lem:beskos-step`, `thm:energy`(iii) for MARTS)

`dkd_step` shows that a DKD step on `(x, u)` acts on `(q, m)` by the scalar formulas behind
`Trajectory` and `EnergyLaw`.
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

/-! ### The space in dimension `n + 1` -/

/-- `ℝ^D` with `D = n + 1`. -/
abbrev Sp (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

omit [FiniteDimensional ℝ E] in
theorem measurable_field : Measurable fun p : E × Unit => field p.2 p.1 := by
  unfold field; fun_prop

theorem cod_Sp (n : ℕ) : cod (Sp n) = n := by simp [cod]

end RTS.MartsLimit
