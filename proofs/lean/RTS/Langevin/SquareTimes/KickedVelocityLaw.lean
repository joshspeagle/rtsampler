import RTS.Langevin.SquareTimes.KickTwoCoordinates

/-!
# The law of the velocity after one kick (paper: `thm:observable-times`(i), minorization)

`vv` is the velocity pair `(x·u, √D u·e)` after the kick and the second drift. Its law has a density that is bounded below on every ball,
uniformly over the states with bounded observables and over large dimensions (`kick_low`).
-/

open MeasureTheory Measure Real ProbabilityTheory Metric
open scoped RealInnerProductSpace ENNReal

namespace RTS.ObsKick

open Sampler LyapunovStep NoisyStep StepNoise StepMoments StepDrift LimitLinear RadiusKick RadiusOsc CoordStep CoordStable ObsState ObsNoise
  ObsFrame ObsStrict ObsClose

section one

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {h σ R d κ K c₁ c₂ : ℝ} {e : E} {s : E × Dir E} {n f : E} {w r : ℝ}

/-- The velocity pair after the kick and the second drift. -/
noncomputable def vv (h σ R d κ : ℝ) (e : E) (s : E × Dir E) (ζ : E) : ℝ × ℝ := (yy d R e (ks h σ d κ s ζ)).1

theorem vv_radial (h0 : 0 < h) (hσ : 0 < σ) (hd : 0 < d) (hκ : 0 < κ) (F : Fr d K e s n f w r) (ζ : E) (z : ℝ × ℝ)
    (pos : 0 < (pR R c₁ c₂ d (d * (‖s.1‖ ^ 2 - R)) (d * ⟪s.1, (s.2 : E)⟫) ⟪(s.2 : E), ζ⟫ ⟪n, ζ⟫ ⟪f, ζ⟫ (Yn d ζ) (d * (κ - 1)) z).2.2.2.2.1) :
    (vv h σ R d κ e s (comb n f c₁ c₂ ζ z)).1 = d * (eS h σ (pR R c₁ c₂ d (d * (‖s.1‖ ^ 2 - R)) (d * ⟪s.1, (s.2 : E)⟫) ⟪(s.2 : E), ζ⟫
      ⟪n, ζ⟫ ⟪f, ζ⟫ (Yn d ζ) (d * (κ - 1)) z) + h / 2) := by
  have t : pR R c₁ c₂ d (d * (‖s.1‖ ^ 2 - R)) (d * ⟪s.1, (s.2 : E)⟫) ⟪(s.2 : E), ζ⟫ ⟪n, ζ⟫ ⟪f, ζ⟫ (Yn d ζ) (d * (κ - 1)) z =
      (‖s.1‖ ^ 2, ⟪s.1, (s.2 : E)⟫, ⟪comb n f c₁ c₂ ζ z, (s.2 : E)⟫ / d, ⟪comb n f c₁ c₂ ζ z, n⟫ / d,
        out (s.2 : E) n (comb n f c₁ c₂ ζ z) / d ^ 2, κ) := by
    simp only [pR, out, Yn, real_inner_comm (s.2 : E) (comb n f c₁ c₂ ζ z), real_inner_comm n (comb n f c₁ c₂ ζ z), comb_u F, comb_n F,
      comb_sq F, Prod.mk.injEq]
    refine ⟨?_, ?_, trivial, trivial, ?_, ?_⟩ <;> field_simp <;> ring
  rw [t] at pos ⊢
  rw [← kick_eS h0 hσ hd hκ s _ F.hn F.un (by rw [← F.hw]; exact F.hX) pos]
  rfl

theorem vv_coord (hd : 0 < d) (hk : 0 < κ * h) (F : Fr d K e s n f w r) (ζ : E) (z : ℝ × ℝ) :
    (vv h σ R d κ e s (comb n f c₁ c₂ ζ z)).2 = d * SS (pE h σ R c₁ c₂ d (d * (‖s.1‖ ^ 2 - R)) (d * ⟪s.1, (s.2 : E)⟫) (d * ⟪e, s.1⟫)
      (d * ⟪e, (s.2 : E)⟫) ⟪(s.2 : E), ζ⟫ ⟪n, ζ⟫ ⟪f, ζ⟫ (Yn d ζ) (d * (κ - 1)) w (d * ⟪e, n⟫) (d * (r - 1)) z) := by
  have hu := unit_dir s.2
  have m2 : ‖mid h s.1 s.2‖ ^ 2 = ‖s.1‖ ^ 2 + h * ⟪s.1, (s.2 : E)⟫ + h ^ 2 / 4 := by
    rw [mid, norm_add_sq_real, inner_smul_right, norm_smul, hu]
    simp only [norm_eq_abs, mul_one, sq_abs]; ring
  have mz : ⟪mid h s.1 s.2, comb n f c₁ c₂ ζ z⟫ = (⟪s.1, (s.2 : E)⟫ + h / 2) * ⟪(s.2 : E), ζ⟫ + w * (z.1 / c₁) := by
    rw [mid, inner_add_left, real_inner_smul_left, comb_X F, comb_u F]; ring
  have t : pE h σ R c₁ c₂ d (d * (‖s.1‖ ^ 2 - R)) (d * ⟪s.1, (s.2 : E)⟫) (d * ⟪e, s.1⟫) (d * ⟪e, (s.2 : E)⟫) ⟪(s.2 : E), ζ⟫ ⟪n, ζ⟫ ⟪f, ζ⟫
      (Yn d ζ) (d * (κ - 1)) w (d * ⟪e, n⟫) (d * (r - 1)) z =
      (qs h σ d κ s (comb n f c₁ c₂ ζ z), ⟪e, (s.2 : E)⟫, ⟪e, fld h σ d s (comb n f c₁ c₂ ζ z)⟫) := by
    simp only [pE, qs, fld, Prod.mk.injEq]
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · field_simp; ring
    · rw [norm_add_sq_real, norm_neg, m2, inner_smul_right, inner_neg_left, mz, norm_smul, mul_pow, comb_sq F, Real.norm_eq_abs, sq_abs, Yn]
      field_simp; ring
    · rw [inner_add_right, inner_neg_right, inner_smul_right, comb_u F, mid, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
        hu, real_inner_comm s.1]
      field_simp
    · field_simp
    · rw [inner_add_right, inner_neg_right, inner_smul_right, comb_e F, mid, inner_add_right, inner_smul_right]
      field_simp; ring
  rw [t]
  change d * ⟪e, (dirK h σ d κ s.1 s.2 (comb n f c₁ c₂ ζ z) : E)⟫ = _
  rw [dirK_lin hk, inner_add_right, inner_smul_right, inner_smul_right]
  rfl

end one

/-- **The kick as a function of two coordinates of the noise.** -/
theorem kick_close {h σ R : ℝ} (h0 : 0 < h) (hσ : 0 < σ) (hR : 0 < R) (he : ee h (σ ^ 2 * h ^ 2) R 0 = -(h / 2)) (c₁ c₂ M : ℝ) :
    ∃ K : ℝ, ∀ ρ ε : ℝ, 0 < ε → ∃ D₀ : ℝ, 1 ≤ D₀ ∧ ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d κ : ℝ), D₀ ≤ d →
      0 < κ → |d * (κ - 1)| ≤ M → ∀ (e : E) (s : E × Dir E) (n f : E) (w r : ℝ), Fr d M e s n f w r → ‖yy d R e s‖ ≤ M / 2 → ∀ ζ : E,
        |⟪(s.2 : E), ζ⟫| ≤ M → |⟪n, ζ⟫| ≤ M → |⟪f, ζ⟫| ≤ M → |Yn d ζ| ≤ M →
        ‖vv h σ R d κ e s (comb n f c₁ c₂ ζ 0)‖ ≤ K ∧ ∀ z z' : ℝ × ℝ, ‖z‖ ≤ ρ → ‖z'‖ ≤ ρ →
          ‖vv h σ R d κ e s (comb n f c₁ c₂ ζ z) - vv h σ R d κ e s (comb n f c₁ c₂ ζ z') -
            (cb h σ R / c₁ * (z.1 - z'.1), bv h σ R * σ / c₂ * (z.2 - z'.2))‖ ≤ ε * ‖z - z'‖ := by
  obtain ⟨K₁, H₁⟩ := radial_close h0 hσ hR he c₁ c₂ M
  obtain ⟨K₂, H₂⟩ := coord_close h0 hσ hR c₁ c₂ M
  refine ⟨max K₁ K₂, fun ρ ε hε => ?_⟩
  obtain ⟨D₁, D11, h1⟩ := H₁ (max ρ 0) ε hε
  obtain ⟨D₂, D21, h2⟩ := H₂ ρ ε hε
  refine ⟨max D₁ D₂, D11.trans (le_max_left _ _), ?_⟩
  intro E _ _ d κ hd hκ hk e s n f w r F hy ζ b1 b2 b3 b4
  have d1 : D₁ ≤ d := (le_max_left _ _).trans hd
  have d0 : 0 < d := lt_of_lt_of_le one_pos (D11.trans d1)
  obtain ⟨y1, y2, y3, y4⟩ := yy_bound d0 hy
  have M0 : 0 ≤ M := (abs_nonneg _).trans b1
  have half : M / 2 ≤ M := by linarith
  obtain ⟨p1, p2, p3⟩ := h1 d d1 _ _ _ _ _ _ _ (by linarith : |d * (‖s.1‖ ^ 2 - R)| ≤ M) (y1.trans half) b1 b2 b3 b4 hk
  obtain ⟨q2, q3⟩ := h2 d ((le_max_right _ _).trans hd) _ _ _ _ _ _ _ _ _ _ _ _ (by linarith : |d * (‖s.1‖ ^ 2 - R)| ≤ M) (y1.trans half)
    (y4.trans half) (y2.trans half) b1 b2 b3 b4 hk F.wK F.eK F.rK
  have v1 : ∀ z : ℝ × ℝ, ‖z‖ ≤ max ρ 0 → _ := fun z hz => vv_radial (e := e) h0 hσ d0 hκ F ζ z (p1 z hz)
  have v2 : ∀ z : ℝ × ℝ, _ := fun z => vv_coord (σ := σ) (R := R) (c₁ := c₁) (c₂ := c₂) d0 (mul_pos hκ h0) F ζ z
  refine ⟨?_, fun z z' hz hz' => ?_⟩
  · rw [Prod.norm_def, v1 0 (by simp), v2 0]
    exact max_le_max p2 q2
  · have m := le_max_left ρ 0
    rw [Prod.norm_def, max_le_iff]
    constructor
    · change ‖(vv h σ R d κ e s (comb n f c₁ c₂ ζ z)).1 - (vv h σ R d κ e s (comb n f c₁ c₂ ζ z')).1 - _‖ ≤ _
      rw [v1 z (hz.trans m), v1 z' (hz'.trans m)]
      exact p3 z z' (hz.trans m) (hz'.trans m)
    · change ‖(vv h σ R d κ e s (comb n f c₁ c₂ ζ z)).2 - (vv h σ R d κ e s (comb n f c₁ c₂ ζ z')).2 - _‖ ≤ _
      rw [v2 z, v2 z']
      exact q3 z z' hz hz'

section meas

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem vv_meas (h σ R d κ : ℝ) (e : E) : Measurable fun p : (E × Dir E) × E => vv h σ R d κ e p.1 p.2 :=
  measurable_fst.comp ((yy_meas d R e).comp (ks_meas h σ d κ))

/-- The scalars of the noise that have to be bounded. -/
noncomputable def sc (d : ℝ) (u n f : E) (i : Fin 4) (ω : E × E) : ℝ := (![⟪u, ω.1⟫, ⟪n, ω.1⟫, ⟪f, ω.1⟫, Yn d ω.1] : Fin 4 → ℝ) i

theorem sc_meas (d : ℝ) (u n f : E) (i : Fin 4) : Measurable (sc d u n f i) := by
  have m : ∀ v : E, Measurable fun ω : E × E => ⟪v, ω.1⟫ := fun v => measurable_const.inner measurable_fst
  have m' : Measurable fun ω : E × E => Yn d ω.1 := (measurable_Yn d).comp measurable_fst
  fin_cases i
  · exact m u
  · exact m n
  · exact m f
  · exact m'

theorem sc_exp {h σ T d κ ν : ℝ} (P : Par E h σ T d κ ν) {u n f : E} (hu : ‖u‖ = 1) (hn : ‖n‖ = 1) (hf : ‖f‖ = 1) (i : Fin 4) :
    ∫⁻ ω, ENNReal.ofReal (rexp |sc d u n f i ω|) ∂NL E ≤ ENNReal.ofReal Ae := by
  have m : ∀ v : E, ‖v‖ = 1 → ∫⁻ ω : E × E, ENNReal.ofReal (rexp |⟪v, ω.1⟫|) ∂NL E ≤ ENNReal.ofReal Ae := fun v hv => by
    rw [int_fst (f := fun ζ => ENNReal.ofReal (rexp |⟪v, ζ⟫|)) (by fun_prop)]; exact exp_one_inner hv
  have m' : ∫⁻ ω : E × E, ENNReal.ofReal (rexp |Yn d ω.1|) ∂NL E ≤ ENNReal.ofReal Ae := by
    have mY := measurable_Yn (E := E) d
    rw [int_fst (f := fun ζ => ENNReal.ofReal (rexp |Yn d ζ|)) (by fun_prop)]; exact exp_one_sq P
  fin_cases i
  · exact m u hu
  · exact m n hn
  · exact m f hf
  · exact m'

end meas

/-- **The law of the velocity after one kick** has a density that is bounded below on every ball. -/
theorem kick_low {h σ T R : ℝ} (h0 : 0 < h) (hσ : 0 < σ) (hR : 0 < R) (he : ee h (σ ^ 2 * h ^ 2) R 0 = -(h / 2)) (hc : cb h σ R ≠ 0)
    (C Λ : ℝ) : ∃ m D₀ : ℝ, 0 < m ∧ ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E] (d κ ν : ℝ), Par E h σ T d κ ν → D₀ ≤ d → ∀ e : E, ‖e‖ = 1 → ∀ s : E × Dir E, ‖yy d R e s‖ ≤ C →
        ENNReal.ofReal m • (volume : Measure (ℝ × ℝ)).restrict (closedBall 0 Λ) ≤ (NL E).map fun ω => vv h σ R d κ e s ω.1 := by
  obtain ⟨K, D₁, K0, D11, h1⟩ := frame hR C
  have b0 : bv h σ R * σ ≠ 0 := (mul_pos (bv_pos h0 hR hσ) hσ).ne'
  obtain ⟨M, hM⟩ : ∃ M, M = max (max (2 * |C|) K) 36 := ⟨_, rfl⟩
  have M1 : 2 * |C| ≤ M := by rw [hM]; exact (le_max_left _ _).trans (le_max_left _ _)
  have M2 : K ≤ M := by rw [hM]; exact (le_max_right _ _).trans (le_max_left _ _)
  have M3 : 36 ≤ M := by rw [hM]; exact le_max_right _ _
  obtain ⟨K₁, H⟩ := kick_close h0 hσ hR he (cb h σ R) (bv h σ R * σ) M
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = 2 * (|K₁| + |Λ|) := ⟨_, rfl⟩
  obtain ⟨D₂, D21, h2⟩ := H ρ (1 / 2) (by norm_num)
  obtain ⟨m, m0, hm⟩ := gg_low hc b0 ρ
  refine ⟨m / 8, max D₁ D₂, by positivity, ?_⟩
  intro E _ _ _ _ _ d κ ν P hd e he1 s hs
  have hE : 2 ≤ Module.finrank ℝ E := by have := P.h16; omega
  obtain ⟨n, f, w, r, F⟩ := h1 hE d ((le_max_left _ _).trans hd) e he1 s hs
  have F' : Fr d M e s n f w r := { F with wK := F.wK.trans M2, eK := F.eK.trans M2, rK := F.rK.trans M2 }
  have d0 : 0 < d := by linarith [P.d4]
  obtain ⟨k1, k2⟩ := P.k1
  have kM : |d * (κ - 1)| ≤ M := by
    rw [abs_mul, abs_of_pos d0]
    have : d * |κ - 1| ≤ d * (2 / d) := mul_le_mul_of_nonneg_left k2 d0.le
    rw [mul_div_cancel₀ _ d0.ne'] at this
    linarith
  have G := good (P := NL E) Finset.univ (sc_meas d (s.2 : E) n f) (fun i _ => sc_exp P (unit_dir s.2) F.hn F.hf i)
    (t := 36) (t_ok (by simp))
  have mF : Measurable fun ω : E × E => vv h σ R d κ e s ω.1 := (vv_meas h σ R d κ e).comp (measurable_const.prodMk measurable_fst)
  have mG : MeasurableSet {ω : E × E | ∀ i ∈ Finset.univ, |sc d (s.2 : E) n f i ω| ≤ 36} := by
    have : {ω : E × E | ∀ i ∈ Finset.univ, |sc d (s.2 : E) n f i ω| ≤ 36} = ⋂ i, {ω | |sc d (s.2 : E) n f i ω| ≤ 36} := by ext ω; simp
    rw [this]
    exact MeasurableSet.iInter fun i => measurableSet_le (sc_meas d (s.2 : E) n f i).abs measurable_const
  refine Measure.le_iff.mpr fun A mA => ?_
  rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply mA, Measure.map_apply mF mA]
  have key := spread (N₂ := stdGaussian E) F.hn F.hf F.nf hc b0 (ρ := ρ) (Λ := Λ) m0 hm mF MeasurableSet.univ mG G
    (fun p hp => by
      have hp' : ∀ i, |sc d (s.2 : E) n f i p| ≤ M := fun i => (hp i (Finset.mem_univ i)).trans M3
      obtain ⟨a1, a2⟩ := h2 d κ ((le_max_right _ _).trans hd) (by linarith) kM e s n f w r F'
        (by linarith [le_abs_self C]) p.1 (hp' 0) (hp' 1) (hp' 2) (hp' 3)
      refine ⟨fun z _ => Set.mem_univ _, fun z hz z' hz' => ?_, ?_⟩
      · have := a2 z z' hz hz'
        rw [div_self hc, div_self b0, one_mul, one_mul] at this
        exact this
      · rw [hρ]
        linarith [le_abs_self K₁, le_abs_self Λ]) mA
  refine key.trans (measure_mono fun ω hω => hω.1)

end RTS.ObsKick
