import RTS.Langevin.SquareTimes.ObservableMarkov
import RTS.Concentration.FixedStep.RotationalSymmetry
import RTS.Langevin.CoordinateTimes.MeanPositionFromState

/-!
# The four observables of a state (paper: `thm:observable-times`(i))

For a unit vector `e` the observable of the state `(X, u)` is `((d X·u, d e·u), (d (|X|² - R)/2, d e·X))` with `d = √D` (`yy`). States with
the same observable are rotations of each other by an isometry that fixes `e` (`exists_rot`), there is a measurable choice of a state for
every value (`exists_sec`), and the observable of the chain is a Markov chain (`lump`).
-/

open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.ObsState

open Sampler NoisyStep StepMoments Existence TextNoiseSym CoordPath IatNear ObsLump

/-- The space of the observable. -/
abbrev Y4 := (ℝ × ℝ) × (ℝ × ℝ)

section one

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The fluctuations of `x·u`, `√D u·e`, `|x|²/2` and `x·e`: `((d X·u, d e·u), (d (|X|² - R)/2, d e·X))`. -/
noncomputable def yy (d R : ℝ) (e : E) (s : E × Dir E) : Y4 :=
  ((d * ⟪s.1, (s.2 : E)⟫, d * ⟪e, (s.2 : E)⟫), (d * (‖s.1‖ ^ 2 - R) / 2, d * ⟪e, s.1⟫))

theorem yy_rot (d R : ℝ) {e : E} {g : E ≃ₗᵢ[ℝ] E} (hg : g e = e) (s : E × Dir E) : yy d R e (rotS g s) = yy d R e s := by
  have a : ∀ v : E, ⟪e, g v⟫ = ⟪e, v⟫ := fun v => by conv_lhs => rw [← hg, g.inner_map_map]
  change ((d * ⟪g s.1, g (s.2 : E)⟫, d * ⟪e, g (s.2 : E)⟫), (d * (‖g s.1‖ ^ 2 - R) / 2, d * ⟪e, g s.1⟫)) = _
  rw [g.inner_map_map, a, a, g.norm_map]; rfl

/-- States with the same observable are rotations of each other. -/
theorem exists_rot {d R : ℝ} (hd : d ≠ 0) {e : E} {s s' : E × Dir E} (h : yy d R e s = yy d R e s') :
    ∃ g : E ≃ₗᵢ[ℝ] E, g e = e ∧ rotS g s = s' := by
  have h1 : ⟪s.1, (s.2 : E)⟫ = ⟪s'.1, (s'.2 : E)⟫ := mul_left_cancel₀ hd (congrArg (fun y : Y4 => y.1.1) h)
  have h2 : ⟪e, (s.2 : E)⟫ = ⟪e, (s'.2 : E)⟫ := mul_left_cancel₀ hd (congrArg (fun y : Y4 => y.1.2) h)
  have h3 : ‖s.1‖ = ‖s'.1‖ := by
    have : d * (‖s.1‖ ^ 2 - R) / 2 = d * (‖s'.1‖ ^ 2 - R) / 2 := congrArg (fun y : Y4 => y.2.1) h
    have : d * (‖s.1‖ ^ 2 - R) = d * (‖s'.1‖ ^ 2 - R) := by linarith
    have := mul_left_cancel₀ hd this
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
  have h4 : ⟪e, s.1⟫ = ⟪e, s'.1⟫ := mul_left_cancel₀ hd (congrArg (fun y : Y4 => y.2.2) h)
  obtain ⟨g1, a1, b1⟩ := exists_refl (a := (s.2 : E)) (b := (s'.2 : E)) (by rw [norm_dir, norm_dir])
  have e1 : g1 e = e := b1 _ (by rw [inner_sub_right, h2, sub_self])
  obtain ⟨g2, a2, b2⟩ := exists_refl (a := g1 s.1) (b := s'.1) (by rw [g1.norm_map, h3])
  have e2 : g2 e = e := b2 _ (by
    rw [inner_sub_right]; conv_lhs => rw [← e1, g1.inner_map_map]
    rw [e1, h4, sub_self])
  have e3 : g2 (s'.2 : E) = s'.2 := b2 _ (by
    rw [inner_sub_right, ← a1, g1.inner_map_map, real_inner_comm, h1, a1, real_inner_comm, sub_self])
  refine ⟨g1.trans g2, ?_, Prod.ext a2 (Subtype.ext ?_)⟩
  · change g2 (g1 e) = e
    rw [e1, e2]
  · change g2 (g1 (s.2 : E)) = s'.2
    rw [a1, e3]

/-- A unit vector that is orthogonal to two given vectors. -/
theorem exists_perp [FiniteDimensional ℝ E] (hE : 3 ≤ Module.finrank ℝ E) (a b : E) : ∃ n : E, ‖n‖ = 1 ∧ ⟪a, n⟫ = 0 ∧ ⟪b, n⟫ = 0 := by
  classical
  obtain ⟨V, hV⟩ : ∃ V, V = Submodule.span ℝ (({a, b} : Finset E) : Set E) := ⟨_, rfl⟩
  have c : Module.finrank ℝ V ≤ 2 := by rw [hV]; exact (finrank_span_finset_le_card _).trans Finset.card_le_two
  have o := V.finrank_add_finrank_orthogonal
  have nb : Vᗮ ≠ ⊥ := fun hb => by rw [hb, finrank_bot] at o; omega
  obtain ⟨v, hv, v0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nb
  have m : ∀ x ∈ ({a, b} : Finset E), ⟪x, v⟫ = 0 := fun x hx =>
    (Submodule.mem_orthogonal _ _).mp hv x (by rw [hV]; exact Submodule.subset_span hx)
  refine ⟨‖v‖⁻¹ • v, by simp [norm_smul, v0], ?_, ?_⟩
  · rw [real_inner_smul_right, m a (by simp), mul_zero]
  · rw [real_inner_smul_right, m b (by simp), mul_zero]

/-- The squared length outside of the span of `e` and `u`. -/
theorem bessel {e u X : E} (he : ‖e‖ = 1) (hu : ‖u‖ = 1) (hc : 0 < 1 - ⟪e, u⟫ ^ 2) :
    ⟪e, X⟫ ^ 2 + (⟪X, u⟫ - ⟪e, X⟫ * ⟪e, u⟫) ^ 2 / (1 - ⟪e, u⟫ ^ 2) ≤ ‖X‖ ^ 2 := by
  obtain ⟨t, ht⟩ : ∃ t, t = (⟪X, u⟫ - ⟪e, X⟫ * ⟪e, u⟫) / (1 - ⟪e, u⟫ ^ 2) := ⟨_, rfl⟩
  have k : ‖X - ⟪e, X⟫ • e - t • (u - ⟪e, u⟫ • e)‖ ^ 2 =
      ‖X‖ ^ 2 - ⟪e, X⟫ ^ 2 + t ^ 2 * (1 - ⟪e, u⟫ ^ 2) - 2 * t * (⟪X, u⟫ - ⟪e, X⟫ * ⟪e, u⟫) := by
    have ee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
    have uu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, ee, uu,
      real_inner_comm e X, real_inner_comm u X, real_inner_comm e u]
    ring
  have n := sq_nonneg ‖X - ⟪e, X⟫ • e - t • (u - ⟪e, u⟫ • e)‖
  rw [k, ht] at n
  have e1 : ((⟪X, u⟫ - ⟪e, X⟫ * ⟪e, u⟫) / (1 - ⟪e, u⟫ ^ 2)) ^ 2 * (1 - ⟪e, u⟫ ^ 2) -
      2 * ((⟪X, u⟫ - ⟪e, X⟫ * ⟪e, u⟫) / (1 - ⟪e, u⟫ ^ 2)) * (⟪X, u⟫ - ⟪e, X⟫ * ⟪e, u⟫) =
      -((⟪X, u⟫ - ⟪e, X⟫ * ⟪e, u⟫) ^ 2 / (1 - ⟪e, u⟫ ^ 2)) := by field_simp; ring
  linarith

end one

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem yy_meas (d R : ℝ) (e : E) : Measurable (yy d R e) := by
  have m2 : Measurable fun s : E × Dir E => (s.2 : E) := measurable_subtype_coe.comp measurable_snd
  exact (((measurable_fst.inner m2).const_mul d).prodMk ((measurable_const.inner m2).const_mul d)).prodMk
    ((((measurable_fst.norm.pow_const 2).sub_const R).const_mul d |>.div_const 2).prodMk
      ((measurable_const.inner measurable_fst).const_mul d))

/-- **A measurable choice of a state for every value of the observable.** -/
theorem exists_sec {d : ℝ} (hd : 0 < d) (R : ℝ) (hE : 3 ≤ Module.finrank ℝ E) {e : E} (he : ‖e‖ = 1) :
    ∃ sec : Y4 → E × Dir E, Measurable sec ∧ ∀ s, yy d R e (sec (yy d R e s)) = yy d R e s := by
  obtain ⟨n, hn, en, -⟩ := exists_perp hE e e
  obtain ⟨m, hm, em, nm⟩ := exists_perp hE e n
  let sw : Y4 → ℝ := fun y => √(1 - (y.1.2 / d) ^ 2)
  let b : Y4 → ℝ := fun y => (y.1.1 / d - y.2.2 / d * (y.1.2 / d)) / sw y
  let c : Y4 → ℝ := fun y => √(R + 2 * y.2.1 / d - (y.2.2 / d) ^ 2 - b y ^ 2)
  let v : Y4 → E := fun y => (y.1.2 / d) • e + sw y • n
  let n' : Dir E := ⟨n, by simpa using hn⟩
  have msw : Measurable sw := by simp only [sw]; fun_prop
  have m1 : Measurable fun y : Y4 => y.1.1 / d - y.2.2 / d * (y.1.2 / d) := by fun_prop
  have m2 : Measurable fun y : Y4 => R + 2 * y.2.1 / d - (y.2.2 / d) ^ 2 := by fun_prop
  have mb : Measurable b := m1.div msw
  have mc : Measurable c := (m2.sub (mb.pow_const 2)).sqrt
  have mv : Measurable v := by simp only [v]; exact Measurable.add (by fun_prop) (msw.smul_const n)
  refine ⟨fun y => ((y.2.2 / d) • e + b y • n + c y • m, nrm n' (v y)),
    (Measurable.add (Measurable.add (by fun_prop) (mb.smul_const n)) (mc.smul_const m)).prodMk
      (measurable_nrm.comp (measurable_const.prodMk mv)), fun s => ?_⟩
  obtain ⟨X, u⟩ := s
  have hu : ‖(u : E)‖ = 1 := norm_dir u
  obtain ⟨y, hy⟩ : ∃ y, y = yy d R e (X, u) := ⟨_, rfl⟩
  have y1 : y.1.1 / d = ⟪X, (u : E)⟫ := by rw [hy]; change d * ⟪X, (u : E)⟫ / d = _; field_simp
  have y2 : y.1.2 / d = ⟪e, (u : E)⟫ := by rw [hy]; change d * ⟪e, (u : E)⟫ / d = _; field_simp
  have y3 : R + 2 * y.2.1 / d = ‖X‖ ^ 2 := by rw [hy]; change R + 2 * (d * (‖X‖ ^ 2 - R) / 2) / d = _; field_simp; ring
  have y4 : y.2.2 / d = ⟪e, X⟫ := by rw [hy]; change d * ⟪e, X⟫ / d = _; field_simp
  have c1 : ⟪e, (u : E)⟫ ^ 2 ≤ 1 := by
    have := abs_real_inner_le_norm e (u : E)
    rw [he, hu, one_mul] at this
    rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) this
  have s2 : sw y ^ 2 = 1 - ⟪e, (u : E)⟫ ^ 2 := by simp only [sw]; rw [y2, sq_sqrt (by linarith)]
  have ne : ⟪n, e⟫ = 0 := by rw [real_inner_comm]; exact en
  have me : ⟪m, e⟫ = 0 := by rw [real_inner_comm]; exact em
  have mn : ⟪m, n⟫ = 0 := by rw [real_inner_comm]; exact nm
  have ee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have nn : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  have mm : ⟪m, m⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hm, one_pow]
  have nv : ‖v y‖ = 1 := by
    have : ‖v y‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [v, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, en, ne, ee, nn]
      rw [y2]; linarith [s2]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp this
  have v0 : v y ≠ 0 := fun h => by rw [h, norm_zero] at nv; exact zero_ne_one nv
  have un : (nrm n' (v y) : E) = v y := by rw [nrm_coe v0, nv, inv_one, one_smul]
  -- the product of the position and the direction
  have bs : b y * sw y = ⟪X, (u : E)⟫ - ⟪e, X⟫ * ⟪e, (u : E)⟫ := by
    by_cases h0 : sw y = 0
    · have h1 : ⟪e, (u : E)⟫ ^ 2 = 1 := by rw [h0] at s2; linarith
      have h2 : (u : E) = ⟪e, (u : E)⟫ • e := by
        have : ‖(u : E) - ⟪e, (u : E)⟫ • e‖ ^ 2 = 0 := by
          rw [norm_sub_sq_real, hu, norm_smul, he, real_inner_smul_right, real_inner_comm e, Real.norm_eq_abs, mul_one, sq_abs]
          linarith
        exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this))
      rw [h0, mul_zero, h2, real_inner_smul_right, real_inner_smul_right, ee, real_inner_comm e X]; ring
    · simp only [b]; rw [div_mul_cancel₀ _ h0, y1, y2, y4]
  have c2 : c y ^ 2 = ‖X‖ ^ 2 - ⟪e, X⟫ ^ 2 - b y ^ 2 := by
    simp only [c]
    rw [y3, y4, sq_sqrt]
    by_cases h0 : sw y = 0
    · have : b y = 0 := by simp only [b]; rw [h0, div_zero]
      rw [this]
      have := abs_real_inner_le_norm e X
      rw [he, one_mul] at this
      have := pow_le_pow_left₀ (abs_nonneg _) this 2
      rw [sq_abs] at this; linarith
    · have p : 0 < 1 - ⟪e, (u : E)⟫ ^ 2 := by rw [← s2]; positivity
      have := bessel (X := X) he hu p
      have q : b y ^ 2 = (⟪X, (u : E)⟫ - ⟪e, X⟫ * ⟪e, (u : E)⟫) ^ 2 / (1 - ⟪e, (u : E)⟫ ^ 2) := by
        rw [eq_div_iff p.ne', ← s2, ← mul_pow, bs]
      rw [q]; linarith
  have I1 : ⟪(y.2.2 / d) • e + b y • n + c y • m, v y⟫ = ⟪X, (u : E)⟫ := by
    simp only [v, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, en, ne, ee, nn, me, mn]
    rw [y2, y4]; linarith [bs]
  have I2 : ⟪e, v y⟫ = ⟪e, (u : E)⟫ := by
    simp only [v, inner_add_right, real_inner_smul_right, en, ee]
    rw [y2]; ring
  have I3 : ‖(y.2.2 / d) • e + b y • n + c y • m‖ ^ 2 = ‖X‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, en, ne, ee, nn, me, mn, em, nm, mm]
    rw [y4]; linarith [c2]
  have I4 : ⟪e, (y.2.2 / d) • e + b y • n + c y • m⟫ = ⟪e, X⟫ := by
    simp only [inner_add_right, real_inner_smul_right, en, ee, em]
    rw [y4]; ring
  rw [← hy]
  change ((d * ⟪(y.2.2 / d) • e + b y • n + c y • m, (nrm n' (v y) : E)⟫, d * ⟪e, (nrm n' (v y) : E)⟫),
    (d * (‖(y.2.2 / d) • e + b y • n + c y • m‖ ^ 2 - R) / 2, d * ⟪e, (y.2.2 / d) • e + b y • n + c y • m⟫)) = y
  rw [un, I1, I2, I3, I4, hy]
  rfl

variable {h σ d κ ν R : ℝ}

/-- **The observable of the chain is a Markov chain.** -/
theorem lump (hd : 0 < d) {e : E} {sec : Y4 → E × Dir E} (ms : Measurable sec) (hs : ∀ s, yy d R e (sec (yy d R e s)) = yy d R e s) :
    Lump (Φ h σ d κ ν) (NL E) (yy d R e) sec := by
  refine ⟨measurable_Φ, yy_meas d R e, ms, hs, fun s s' hss f hf => ?_⟩
  obtain ⟨g, hg, rfl⟩ := exists_rot hd.ne' hss
  have m : Measurable fun ω : E × E => f (yy d R e (Φ h σ d κ ν (rotS g s, ω))) :=
    hf.comp ((yy_meas d R e).comp (measurable_Φ.comp measurable_prodMk_left))
  rw [← (noise_inv g).lintegral_comp m]
  refine lintegral_congr fun ω => ?_
  change f (yy d R e (step h σ d κ ν s ω)) = f (yy d R e (step h σ d κ ν (rotS g s) (g ω.1, g ω.2)))
  rw [step_rot, yy_rot d R hg]

/-- A function of the state that is invariant under the isometries that fix `e` depends on the observable only. -/
theorem inv_sec (hd : 0 < d) {e : E} {sec : Y4 → E × Dir E} (hs : ∀ s, yy d R e (sec (yy d R e s)) = yy d R e s) {W : E × Dir E → ℝ}
    (hW : ∀ g : E ≃ₗᵢ[ℝ] E, g e = e → ∀ s, W (rotS g s) = W s) (s : E × Dir E) : W (sec (yy d R e s)) = W s := by
  obtain ⟨g, hg, h⟩ := exists_rot hd.ne' (hs s)
  calc W (sec (yy d R e s)) = W (rotS g (sec (yy d R e s))) := (hW g hg _).symm
    _ = W s := by rw [h]

end RTS.ObsState
