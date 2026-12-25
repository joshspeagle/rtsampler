import RTS.HighDim.ExactGradients.TrajectoryCoordinates
import RTS.HighDim.ExactGradients.CleanStationaryLaws
import RTS.Concentration.Coordinates.IndependentCopies
import RTS.Dynamics.ProductTargets.ProductStartLaw

/-!
# Scalars of the refreshed chain in high dimension (paper: `ass:C`(i), `thm:limit-chain`)

`μ i` are laws in dimension `D_i → ∞` with `|x|²/D_i → R` in probability (`Conc`). For stationary laws of the refreshed chain
this is `hyp:L` (`Conc.of_hypL`), and `R = R_c = δ/sinh δ` is a fixed point of the limit map at every step (`fix_Rc`).

* `orbit_small`: at every step of a trajectory `(|x|²/s, x·u/√s)` with `s = D - 1` converges to `(R, 0)` in probability.
* `midpoint` is `ass:C`(i): the midpoint scalars `(|y|²/D, y·u/√D)` converge to `(R + h²/4, h/2)` in probability.
* `limit_start` gives the limit of a process from an agreement of one step and the limit of its start.
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.RadiusLimit

open Sampler RadialChain RadiusStep RadiusCos RadiusChain RadiusExact RadiusPolar RadiusMean RadiusTraj CoordProb CoordPath
  CoordWeak ProductStart

/-! ### Rules for convergence in probability -/

section general

variable {ι : Type*} {l : Filter ι} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
  {F G : Type*} [SeminormedAddCommGroup F] [SeminormedAddCommGroup G]

theorem small_prod {X : ∀ i, Ω i → F} {Y : ∀ i, Ω i → G} (h : Small l P X) (k : Small l P Y) :
    Small l P fun i ω => (X i ω, Y i ω) := by
  intro ε hε
  have := (h ε hε).add (k ε hε)
  rw [add_zero] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds this (fun _ => bot_le) fun i => ?_
  refine cover (P i) fun ω hω hn => ?_
  rw [Prod.norm_mk, le_max_iff] at hω
  exact hω.resolve_left hn

theorem small_congr {X Y : ∀ i, Ω i → F} (h : Small l P X) (e : ∀ᶠ i in l, ∀ᵐ ω ∂P i, X i ω = Y i ω) : Small l P Y := by
  intro ε hε
  refine (h ε hε).congr' (e.mono fun i hi => measure_congr ?_)
  filter_upwards [hi] with ω hω
  change ε ≤ ‖X i ω‖ ↔ ε ≤ ‖Y i ω‖
  rw [hω]

theorem tight_map {Ω' : ι → Type*} [∀ i, MeasurableSpace (Ω' i)] {P' : ∀ i, Measure (Ω' i)} {T : ∀ i, Ω i → Ω' i}
    (mT : ∀ i, Measurable (T i)) (hT : ∀ i, (P i).map (T i) = P' i) {X : ∀ i, Ω' i → F}
    (mX : ∀ i, Measurable fun ω => ‖X i ω‖) (h : Tight l P fun i ω => X i (T i ω)) : Tight l P' X := by
  intro ε hε
  obtain ⟨M, M0, hM⟩ := h ε hε
  refine ⟨M, M0, hM.mono fun i hi => ?_⟩
  rw [← hT i, Measure.map_apply (mT i) (measurableSet_le measurable_const (mX i))]
  exact hi

theorem small_tight {X : ∀ i, Ω i → F} {x : F} (h : Small l P fun i ω => X i ω - x) [∀ i, IsProbabilityMeasure (P i)] :
    Tight l P X := by
  have := h.tight.add (tight_const x)
  simpa using this

/-- Factors that converge. -/
theorem small_mul_limits {X Y : ∀ i, Ω i → ℝ} {x y : ℝ} [∀ i, IsProbabilityMeasure (P i)] (h : Small l P fun i ω => X i ω - x)
    (k : Small l P fun i ω => Y i ω - y) : Small l P fun i ω => X i ω * Y i ω - x * y := by
  have := (h.mul_tight (small_tight k)).add (k.const_mul x)
  refine this.of_le (.of_forall fun i ω => le_of_eq ?_)
  congr 1; ring

end general

section fdd

variable {ι : Type*} {l : Filter ι} {S Ω : ι → Type*} [∀ i, MeasurableSpace (S i)] [∀ i, MeasurableSpace (Ω i)]
  {Φ : ∀ i, S i × Ω i → S i} {N : ∀ i, Measure (Ω i)} {μ : ∀ i, Measure (S i)} [∀ i, IsProbabilityMeasure (N i)]
  [∀ i, IsProbabilityMeasure (μ i)] {F Θ : Type*} [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F]
  [SecondCountableTopology F] [MeasurableSpace Θ] {a : ∀ i, S i → F} {θ : ∀ i, Ω i → Θ} {G : F × Θ → F} {Λ : ℝ}
  {κ : Measure Θ} [IsProbabilityMeasure κ] {ν : Measure F} [IsProbabilityMeasure ν]

/-- Convergence of the observable at a fixed time, tested on bounded Lipschitz functions. -/
def Weak (l : Filter ι) (μ : ∀ i, Measure (S i)) (a : ∀ i, S i → F) (ν : Measure F) : Prop :=
  ∀ (f : F → ℝ) (B L : ℝ), (∀ x, |f x| ≤ B) → 0 ≤ L → (∀ x y, |f x - f y| ≤ L * ‖x - y‖) →
    Tendsto (fun i => ∫ x, f (a i x) ∂μ i) l (𝓝 (∫ z, f z ∂ν))

/-- **The limit of a process from the limit of its start.** -/
theorem limit_start [l.IsCountablyGenerated] (hΦ : ∀ i, Measurable (Φ i)) (hμ : ∀ i, Stat (Φ i) (N i) (μ i)) (mG : Measurable G)
    (Λ0 : 0 ≤ Λ) (hG : ∀ z z' t, ‖G (z, t) - G (z', t)‖ ≤ Λ * ‖z - z'‖) (ma : ∀ i, Measurable (a i)) (mθ : ∀ i, Measurable (θ i))
    (hθ : ∀ i, (N i).map (θ i) = κ)
    (one : Small l (fun i => (μ i).prod (N i)) fun i p => a i (Φ i p) - G (a i p.1, θ i p.2)) (start : Weak l μ a ν) (n : ℕ) :
    Tendsto (fun i => fdd (hΦ i) (ma i) (N i) (μ i) n) l (𝓝 (fdd mG measurable_id κ ν n)) := by
  rw [tendsto_iff_forall_lipschitz_integral_tendsto]
  rintro f ⟨C, hC⟩ ⟨L, hL⟩
  have mf : Measurable f := hL.continuous.measurable
  have hB : ∀ x, |f x| ≤ |f 0| + C := fun x => by
    have := hC x 0; rw [Real.dist_eq] at this
    linarith [abs_sub_abs_le_abs_sub (f x) (f 0)]
  have hL' : ∀ x y, |f x - f y| ≤ (L : ℝ) * ‖x - y‖ := fun x y => by
    have := hL.dist_le_mul x y; rwa [Real.dist_eq, dist_eq_norm] at this
  obtain ⟨B, eB⟩ : ∃ B, B = |f 0| + C := ⟨_, rfl⟩
  rw [← eB] at hB
  have e1 : ∀ i, ∫ ω, f ω ∂(fdd (hΦ i) (ma i) (N i) (μ i) n : Measure (Fin (n + 1) → F)) =
      ∫ p, f (path (Φ i) (a i) n p) ∂(μ i).prod (seqL (N i)) := fun i =>
    integral_map (measurable_path (hΦ i) (ma i) n).aemeasurable mf.aestronglyMeasurable
  have e2 : ∫ ω, f ω ∂(fdd mG measurable_id κ ν n : Measure (Fin (n + 1) → F)) =
      ∫ p, f (path G id n p) ∂ν.prod (seqL κ) :=
    integral_map (measurable_path mG measurable_id n).aemeasurable mf.aestronglyMeasurable
  simp only [e1, e2]
  let W : F → (ℕ → Θ) → Fin (n + 1) → F := fun z t j => CoordPath.run G z t j
  have mW : Measurable fun q : F × (ℕ → Θ) => W q.1 q.2 := measurable_pi_iff.mpr fun j => measurable_run mG j
  have lipr : ∀ z z' t (j : ℕ), ‖CoordPath.run G z t j - CoordPath.run G z' t j‖ ≤ Λ ^ j * ‖z - z'‖ := fun z z' t j => by
    induction j with
    | zero => simp [CoordPath.run]
    | succ j ih =>
      refine (hG _ _ _).trans ((mul_le_mul_of_nonneg_left ih Λ0).trans (le_of_eq ?_))
      ring
  have lipW : ∀ z z' t, ‖W z t - W z' t‖ ≤ (1 + Λ) ^ n * ‖z - z'‖ := fun z z' t => by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
    refine (lipr z z' t j).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact (pow_le_pow_left₀ Λ0 (by linarith) _).trans (pow_le_pow_right₀ (by linarith) (Nat.lt_succ_iff.mp j.2))
  have IW : ∀ z, Integrable (fun t => f (W z t)) (seqL κ) := fun z =>
    Integrable.of_bound (mf.comp (mW.comp measurable_prodMk_left)).aestronglyMeasurable B (.of_forall fun t => hB _)
  obtain ⟨H, hH⟩ : ∃ H : F → ℝ, H = fun z => ∫ t, f (W z t) ∂seqL κ := ⟨_, rfl⟩
  have HB : ∀ z, |H z| ≤ B := fun z => by
    rw [hH]
    have := norm_integral_le_of_norm_le_const (μ := seqL κ) (f := fun t => f (W z t)) (C := B)
      (.of_forall fun t => by rw [Real.norm_eq_abs]; exact hB _)
    simpa using this
  have HL : ∀ z z', |H z - H z'| ≤ L * (1 + Λ) ^ n * ‖z - z'‖ := fun z z' => by
    rw [hH]; simp only
    rw [← integral_sub (IW z) (IW z')]
    have := norm_integral_le_of_norm_le_const (μ := seqL κ) (f := fun t => f (W z t) - f (W z' t))
      (C := L * (1 + Λ) ^ n * ‖z - z'‖) (.of_forall fun t => by
        rw [Real.norm_eq_abs]
        refine (hL' _ _).trans ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (lipW z z' t) L.coe_nonneg)
    simpa using this
  have m2 : ∀ i, Measurable fun (ω : ℕ → Ω i) n => θ i (ω n) := fun i =>
    measurable_pi_iff.mpr fun n => (mθ i).comp (measurable_pi_apply n)
  have mY : ∀ i, Measurable fun p : S i × (ℕ → Ω i) => W (a i p.1) (fun n => θ i (p.2 n)) := fun i =>
    mW.comp (((ma i).comp measurable_fst).prodMk ((m2 i).comp measurable_snd))
  have A : Tendsto (fun i => ∫ p, f (path (Φ i) (a i) n p) ∂(μ i).prod (seqL (N i)) -
      ∫ p, f (W (a i p.1) (fun n => θ i (p.2 n))) ∂(μ i).prod (seqL (N i))) l (𝓝 0) := by
    refine int_diff (P := fun i => (μ i).prod (seqL (N i))) (X := fun i p => path (Φ i) (a i) n p)
      (Y := fun i p => W (a i p.1) (fun n => θ i (p.2 n))) (small_pi fun j => ?_) (fun i => measurable_path (hΦ i) (ma i) n) mY
      hB L.coe_nonneg hL' mf
    refine couple hΦ hG (b := fun i p => a i p.1) (by simpa using CoordProb.small_zero) j fun k _ => ?_
    have e : (fun i => ((law (Φ i) (N i))^[k] (μ i)).prod (N i)) = fun i => (μ i).prod (N i) := by
      funext i; rw [(hμ i).iter]
    rw [e]; exact one
  have Bs : ∀ i, ∫ p, f (W (a i p.1) (fun n => θ i (p.2 n))) ∂(μ i).prod (seqL (N i)) = ∫ x, H (a i x) ∂μ i := fun i => by
    rw [integral_prod (fun p : S i × (ℕ → Ω i) => f (W (a i p.1) fun n => θ i (p.2 n)))
      (Integrable.of_bound (mf.comp (mY i)).aestronglyMeasurable B (.of_forall fun p => hB _))]
    refine integral_congr_ae (.of_forall fun x => ?_)
    rw [hH]; simp only
    rw [← input_law (mθ i) (hθ i)]
    exact (integral_map (f := fun t => f (W (a i x) t)) (m2 i).aemeasurable
      (mf.comp (mW.comp measurable_prodMk_left)).aestronglyMeasurable).symm
  have Cs : ∫ p, f (path G id n p) ∂ν.prod (seqL κ) = ∫ z, H z ∂ν := by
    rw [integral_prod (fun p : F × (ℕ → Θ) => f (path G id n p)) (Integrable.of_bound
      (mf.comp (measurable_path mG measurable_id n)).aestronglyMeasurable B (.of_forall fun p => hB _)), hH]
    rfl
  have D := start H B (L * (1 + Λ) ^ n) HB (by positivity) HL
  rw [Cs]
  have := A.add D
  rw [zero_add] at this
  refine this.congr fun i => ?_
  rw [← Bs i]; ring

end fdd

/-! ### The scalars of the refreshed chain -/

variable {E : ℕ → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
  [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] [∀ i, Nontrivial (E i)] {μ : ∀ i, Measure (E i)}
  [∀ i, IsProbabilityMeasure (μ i)] {h R : ℝ}

/-- The dimensions tend to infinity and the scaled squared radii converge to `R` in probability. -/
structure Conc (μ : ∀ i, Measure (E i)) (R : ℝ) : Prop where
  dim : Tendsto (fun i => (Module.finrank ℝ (E i) : ℝ)) atTop atTop
  rad : Small atTop μ fun i x => ‖x‖ ^ 2 / Module.finrank ℝ (E i) - R

theorem dim_pos (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] :
    (1 : ℝ) ≤ Module.finrank ℝ E := by
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Module.finrank_pos (R := ℝ) (M := E)).ne'

omit [∀ i, FiniteDimensional ℝ (E i)] [∀ i, BorelSpace (E i)] [∀ i, Nontrivial (E i)] [∀ i, IsProbabilityMeasure (μ i)] in
/-- `hyp:L` gives the hypothesis for every sequence of stationary laws. -/
theorem Conc.of_hypL [∀ i, FiniteDimensional ℝ (E i)] [∀ i, BorelSpace (E i)] [∀ i, IsProbabilityMeasure (μ i)] {K : ℕ}
    (H : HypL h K R) (dim : Tendsto (fun i => Module.finrank ℝ (E i)) atTop atTop)
    (inv : ∀ i, (ends (ray (E i) (√(Module.finrank ℝ (E i)) * h) K)).Invariant (μ i)) : Conc μ R := by
  refine ⟨tendsto_natCast_atTop_atTop.comp dim, fun ε hε => ?_⟩
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  obtain ⟨r, r0, hr⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r ≤ η := by
    rcases eq_or_ne η ∞ with rfl | h
    · exact ⟨1, one_pos, le_top⟩
    · exact ⟨η.toReal, ENNReal.toReal_pos hη.ne' h, by rw [ENNReal.ofReal_toReal h]⟩
  obtain ⟨D₀, hD⟩ := H (min ε r) (lt_min hε r0)
  filter_upwards [dim.eventually_ge_atTop D₀] with i hi
  refine le_trans (measure_mono fun x hx => ?_) ((hD (E i) hi (μ i) (inv i)).2.1.trans
    ((ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans hr))
  have hx' : ε ≤ ‖‖x‖ ^ 2 / (Module.finrank ℝ (E i) : ℝ) - R‖ := hx
  exact (min_le_left ε r).trans hx'

/-- The scaled step of the exact reduction. -/
noncomputable def hs (D h : ℝ) : ℝ := √D * h / √(D - 1)

theorem ratio_lim {d : ℕ → ℝ} (hd : Tendsto d atTop atTop) : Tendsto (fun i => d i / (d i - 1)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun i => (1 - (d i)⁻¹)⁻¹) atTop (𝓝 (1 - 0)⁻¹) :=
      (tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hd)).inv₀ (by norm_num)
  rw [sub_zero, inv_one] at h1
  refine h1.congr' ((hd.eventually_ge_atTop 2).mono fun i hi => ?_)
  have : d i ≠ 0 := by linarith
  have : d i - 1 ≠ 0 := by linarith
  field_simp

theorem hs_lim {d : ℕ → ℝ} (hd : Tendsto d atTop atTop) (h : ℝ) : Tendsto (fun i => hs (d i) h) atTop (𝓝 h) := by
  have h1 := ((continuous_sqrt.tendsto 1).comp (ratio_lim hd)).mul_const h
  rw [sqrt_one, one_mul] at h1
  refine h1.congr' ((hd.eventually_ge_atTop 2).mono fun i hi => ?_)
  simp only [Function.comp_apply, hs]
  rw [sqrt_div (by linarith)]; ring

theorem hs_pos {D : ℝ} (hD : 2 ≤ D) (h0 : 0 < h) : 0 < hs D h := by
  unfold hs
  have : 0 < √D := sqrt_pos.mpr (by linarith)
  have : 0 < √(D - 1) := sqrt_pos.mpr (by linarith)
  positivity

theorem hs_mul {D : ℝ} (hD : 2 ≤ D) (h : ℝ) : √(D - 1) * hs D h = √D * h := by
  unfold hs
  have : 0 < √(D - 1) := sqrt_pos.mpr (by linarith)
  field_simp

theorem fst_rad (c : Conc μ R) :
    Small atTop (fun i => (μ i).prod (unif (E i))) fun i z => ‖z.1‖ ^ 2 / Module.finrank ℝ (E i) - R := by
  have m : ∀ i, ((μ i).prod (unif (E i))).map Prod.fst = μ i := fun i => by
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  exact Small.comp (P := fun i => (μ i).prod (unif (E i))) (T := fun i => (Prod.fst : E i × Dir (E i) → E i)) c.rad
    (fun i => measurable_fst) (.of_forall m)

theorem rad_small (c : Conc μ R) :
    Small atTop (fun i => (μ i).prod (unif (E i))) fun i z => rad (Module.finrank ℝ (E i) - 1) z.1 - R := by
  have k : Small atTop (fun i => (μ i).prod (unif (E i)))
      fun i _ => (Module.finrank ℝ (E i) : ℝ) / (Module.finrank ℝ (E i) - 1) - 1 :=
    small_det (by simpa using (ratio_lim c.dim).sub_const 1)
  refine (small_mul_limits (fst_rad c) k).of_le ((c.dim.eventually_ge_atTop 2).mono fun i hi z => le_of_eq ?_)
  have : (Module.finrank ℝ (E i) : ℝ) ≠ 0 := by linarith
  have : (Module.finrank ℝ (E i) : ℝ) - 1 ≠ 0 := by linarith
  congr 1; rw [rad]; field_simp

theorem cos_meas (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
    [BorelSpace V] : Measurable fun z : V × Dir V => ⟪(z.2 : V), ax z.1⟫ := by
  have mx : Measurable (ax : V → V) := by unfold ax; fun_prop
  have := mx.comp (measurable_fst : Measurable (Prod.fst : V × Dir V → V))
  simp only [Function.comp_def] at this
  fun_prop

theorem cos_le_one (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
    [BorelSpace V] [Nontrivial V] (x : V) : ∫⁻ u : Dir V, ENNReal.ofReal (‖⟪(u : V), ax x⟫‖ ^ 2) ∂unif V ≤
      ENNReal.ofReal (√(mN 2) * (1 * (1 / √(Module.finrank ℝ V))) ^ 2) := by
  have d0 : 0 < √(Module.finrank ℝ V : ℝ) := sqrt_pos.mpr (by linarith [dim_pos V])
  refine (cos_abs (ax x) 2 d0 (sq_sqrt (by positivity))).trans (ENNReal.ofReal_le_ofReal ?_)
  have := ax_norm_le x
  gcongr

/-- The refreshed cosine tends to zero in probability. -/
theorem cos_small (dim : Tendsto (fun i => (Module.finrank ℝ (E i) : ℝ)) atTop atTop) :
    Small atTop (fun i => (μ i).prod (unif (E i))) fun i z => ⟪(z.2 : E i), ax z.1⟫ := by
  refine small_of_lintegral (p := 2) two_ne_zero (fun i => (cos_meas (E i)).norm.aemeasurable) ?_
  have lim : Tendsto (fun i => ENNReal.ofReal (√(mN 2) * (1 * (1 / √(Module.finrank ℝ (E i)))) ^ 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun i => √(mN 2) * (1 * (1 / √(Module.finrank ℝ (E i) : ℝ))) ^ 2) atTop (𝓝 (√(mN 2) * (1 * 0) ^ 2)) := by
      refine (((tendsto_const_nhds (x := (1 : ℝ))).mul ?_).pow 2).const_mul _
      simp only [one_div]
      exact tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp dim)
    have := ENNReal.tendsto_ofReal h1
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim (fun _ => bot_le) fun i => ?_
  have e : ∫⁻ z, ENNReal.ofReal (‖⟪(z.2 : E i), ax z.1⟫‖ ^ 2) ∂(μ i).prod (unif (E i)) =
      ∫⁻ x, ∫⁻ u : Dir (E i), ENNReal.ofReal (‖⟪(u : E i), ax x⟫‖ ^ 2) ∂unif (E i) ∂μ i :=
    lintegral_prod _ ((cos_meas (E i)).norm.pow_const 2).ennreal_ofReal.aemeasurable
  refine (le_of_eq e).trans ((lintegral_mono fun x => cos_le_one (E i) x).trans ?_)
  rw [lintegral_const, measure_univ, mul_one]

/-- At the start of a trajectory the scaled scalars are close to `(R, 0)`. -/
theorem start_small (c : Conc μ R) :
    Small atTop (fun i => (μ i).prod (unif (E i))) fun i z => sc (Module.finrank ℝ (E i) - 1) z - (R, 0) := by
  have r2 := rad_small c
  have r3 : Tight atTop (fun i => (μ i).prod (unif (E i))) fun i z => √(rad (Module.finrank ℝ (E i) - 1) z.1) :=
    small_tight (r2.cont (g := fun x => √x) continuous_sqrt.continuousAt)
  have r5 : Small atTop (fun i => (μ i).prod (unif (E i))) fun i z =>
      √(rad (Module.finrank ℝ (E i) - 1) z.1) * ⟪(z.2 : E i), ax z.1⟫ := r3.mul_small (cos_small c.dim)
  refine (small_prod r2 r5).of_le ((c.dim.eventually_ge_atTop 2).mono fun i hi z => le_of_eq ?_)
  have s0 : (0 : ℝ) < Module.finrank ℝ (E i) - 1 := by linarith
  have e : sc (Module.finrank ℝ (E i) - 1) z - (R, 0) =
      (rad (Module.finrank ℝ (E i) - 1) z.1 - R, √(rad (Module.finrank ℝ (E i) - 1) z.1) * ⟪(z.2 : E i), ax z.1⟫) := by
    rw [sc, inner_scaled s0, rad]
    exact Prod.ext rfl (sub_zero _)
  rw [e]

/-- `R_c` is a fixed point of the limit map for every step. -/
theorem fix_Rc {δ : ℝ} (h0 : 0 < h) (d0 : 0 < δ) (hd : 2 * δ * tanh (δ / 2) = h ^ 2) :
    FF h 0 (δ / sinh δ, 0) = (δ / sinh δ, 0) := by
  have : 0 < δ / sinh δ := div_pos d0 (sinh_pos_iff.mpr d0)
  rw [FF_orbit h0 (by simpa using this.le)]
  exact LimitOrbit.fixed h0 d0 hd

/-- The scaled step and the scaled start, jointly. -/
theorem pair_small (c : Conc μ R) (h : ℝ) :
    Small atTop (fun i => (μ i).prod (unif (E i)))
      fun i z => (hs (Module.finrank ℝ (E i)) h, sc (Module.finrank ℝ (E i) - 1) z) - (h, (R, 0)) := by
  refine (small_prod (small_det (P := fun i => (μ i).prod (unif (E i)))
    (x := fun i => hs (Module.finrank ℝ (E i)) h - h) (by simpa using (hs_lim c.dim h).sub_const h)) (start_small c)).of_le
    (.of_forall fun i z => le_of_eq rfl)

/-- After `j` steps the scaled scalars are still close to `(R, 0)`. -/
theorem orbit_small (c : Conc μ R) (h0 : 0 < h) (R0 : 0 ≤ R) (fix : FF h 0 (R, 0) = (R, 0)) (j : ℕ) :
    Small atTop (fun i => (μ i).prod (unif (E i)))
      fun i z => sc (Module.finrank ℝ (E i) - 1) (ray (E i) (√(Module.finrank ℝ (E i)) * h) j z) - (R, 0) := by
  have := (pair_small c h).cont (iter_cont R0 fix j)
  simp only [Function.iterate_fixed fix] at this
  refine this.of_le ((c.dim.eventually_ge_atTop 2).mono fun i hi z => le_of_eq ?_)
  rw [← hs_mul hi h, sc_ray rfl (by linarith) (hs_pos hi h0)]

/-- The midpoint of the next step. -/
noncomputable def mid {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (ε : ℝ) (z : Phase V) : V :=
    z.1 + (ε / 2) • (z.2 : V)

/-- **`ass:C`(i)**: along the trajectories the midpoint scalars `(|y|²/D, y·u/√D)` converge in probability to
`(R + h²/4, h/2)`. -/
theorem midpoint (c : Conc μ R) (h0 : 0 < h) (R0 : 0 ≤ R) (fix : FF h 0 (R, 0) = (R, 0)) (j : ℕ) :
    Small atTop (fun i => (μ i).prod (unif (E i))) fun i z =>
      (‖mid (√(Module.finrank ℝ (E i)) * h) (ray (E i) (√(Module.finrank ℝ (E i)) * h) j z)‖ ^ 2 / Module.finrank ℝ (E i),
        ⟪mid (√(Module.finrank ℝ (E i)) * h) (ray (E i) (√(Module.finrank ℝ (E i)) * h) j z),
          ((ray (E i) (√(Module.finrank ℝ (E i)) * h) j z).2 : E i)⟫ / √(Module.finrank ℝ (E i))) - (R + h ^ 2 / 4, h / 2) := by
  have a := orbit_small c h0 R0 fix j
  have a1 : Small atTop (fun i => (μ i).prod (unif (E i))) fun i z =>
      (sc (Module.finrank ℝ (E i) - 1) (ray (E i) (√(Module.finrank ℝ (E i)) * h) j z)).1 - R :=
    a.of_le (.of_forall fun i z =>
      norm_fst_le (sc (Module.finrank ℝ (E i) - 1) (ray (E i) (√(Module.finrank ℝ (E i)) * h) j z) - (R, (0 : ℝ))))
  have a2 : Small atTop (fun i => (μ i).prod (unif (E i))) fun i z =>
      (sc (Module.finrank ℝ (E i) - 1) (ray (E i) (√(Module.finrank ℝ (E i)) * h) j z)).2 - 0 :=
    a.of_le (.of_forall fun i z =>
      norm_snd_le (sc (Module.finrank ℝ (E i) - 1) (ray (E i) (√(Module.finrank ℝ (E i)) * h) j z) - (R, (0 : ℝ))))
  have q : Tendsto (fun i => ((Module.finrank ℝ (E i) : ℝ) - 1) / Module.finrank ℝ (E i)) atTop (𝓝 1) := by
    have := (ratio_lim c.dim).inv₀ one_ne_zero
    simpa using this
  have b1 := small_mul_limits a1 (small_det (P := fun i => (μ i).prod (unif (E i)))
    (x := fun i => ((Module.finrank ℝ (E i) : ℝ) - 1) / Module.finrank ℝ (E i) - 1) (by simpa using q.sub_const 1))
  have b2 := small_mul_limits a2 (small_det (P := fun i => (μ i).prod (unif (E i)))
    (x := fun i => √(((Module.finrank ℝ (E i) : ℝ) - 1) / Module.finrank ℝ (E i)) - 1)
    (by simpa using ((continuous_sqrt.tendsto 1).comp q).sub_const 1))
  refine (small_prod (b1.add (b2.const_mul h)) b2).of_le ((c.dim.eventually_ge_atTop 2).mono fun i hi z => le_of_eq ?_)
  obtain ⟨w, hw⟩ : ∃ w, w = ray (E i) (√(Module.finrank ℝ (E i)) * h) j z := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = Module.finrank ℝ (E i) := ⟨_, rfl⟩
  rw [← hD] at hi hw ⊢
  rw [← hw]
  have D0 : 0 < D := by linarith
  have s0 : 0 < D - 1 := by linarith
  have w0 : 0 < √D := sqrt_pos.mpr D0
  have v0 : 0 < √(D - 1) := sqrt_pos.mpr s0
  have ws : √D ^ 2 = D := sq_sqrt D0.le
  have uu : ⟪(w.2 : E i), w.2⟫ = 1 := by rw [real_inner_self_eq_norm_sq, norm_dir]; norm_num
  have n1 : ‖mid (√D * h) w‖ ^ 2 = ‖w.1‖ ^ 2 + √D * h * ⟪w.1, (w.2 : E i)⟫ + D * h ^ 2 / 4 := by
    rw [mid, norm_add_sq_real, norm_smul, norm_dir, mul_one, real_inner_smul_right, Real.norm_eq_abs, sq_abs]
    linear_combination h ^ 2 / 4 * ws
  have n2 : ⟪mid (√D * h) w, (w.2 : E i)⟫ = ⟪w.1, (w.2 : E i)⟫ + √D * h / 2 := by
    rw [mid, inner_add_left, real_inner_smul_left, uu, mul_one]
  rw [n1, n2, sc, sqrt_div s0.le]
  congr 1
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_sub]
    have e1 : √D * h * ⟪w.1, (w.2 : E i)⟫ / D = h * (⟪w.1, (w.2 : E i)⟫ / √D) := by
      rw [← mul_div_assoc, div_eq_div_iff D0.ne' w0.ne']
      linear_combination h * ⟪w.1, (w.2 : E i)⟫ * ws
    have e2 : ⟪w.1, (w.2 : E i)⟫ / √(D - 1) * (√(D - 1) / √D) = ⟪w.1, (w.2 : E i)⟫ / √D := by field_simp
    have e3 : ‖w.1‖ ^ 2 / (D - 1) * ((D - 1) / D) = ‖w.1‖ ^ 2 / D := by field_simp
    have e4 : D * h ^ 2 / 4 / D = h ^ 2 / 4 := by field_simp
    rw [e2, e3, add_div, add_div, e1, e4]; ring
  · simp only [Prod.snd_sub]
    have e2 : ⟪w.1, (w.2 : E i)⟫ / √(D - 1) * (√(D - 1) / √D) = ⟪w.1, (w.2 : E i)⟫ / √D := by field_simp
    have e5 : √D * h / 2 / √D = h / 2 := by field_simp
    rw [e2, add_div, e5]; ring

end RTS.RadiusLimit
