import RTS.Collapse.RankTwoThree.StrongScoreBoundedTest
import RTS.Collapse.RankTwoThree.StrongScoreFactors

/-!
# The functions `U` and `Ψ` for a product target (paper: `res:collapse-three`, unbounded data scores)

`K_U`, `K_Ψ`: the generator and the noise on `U = k P_n - q_n + b (1 - κ q_d ν)` and `Ψ = P - (q - μ q²) / (k - 1) + b / (2 (k - 1))`, from
the values on the building blocks. `Model`: the assumptions on the two factors. `Model.pt`: the relations of `RankStrongReal.Pt` hold at
every point. `RankStrongModel` applies these results to the two functions for the product target.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace RTS.RankStrongGen

open Sampler AnisoKick AnisoGenerator AnisoStationary AnisoInvariance AnisoForm AnisoCollapse AnisoIso AnisoModes
  AnisoTransverse AnisoCarried RankJet RankFrame RankThree RankStrongReal RankStrongWeight RankStrongStar RankStrongFrame RankStrongFactor

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {V : Submodule ℝ E}

section algebra
variable {c τ r : ℝ} {s : E → E} {z : Phase E} {fP fD fn fq fb fν fμ : E × E → ℝ}
  {k κ b qd qn hd hn Sd Sn S Pd Pn ν l N l' : ℝ}

theorem K_U (F : Fr V c τ r s z (Sd ^ 2) qd (1 - b)) (hP : K V c τ r s z fP Pn (-qn) 0 0)
    (kn : K V c τ r s z fn qn (hn + Sn ^ 2 - (qd + qn + (k - 2 * (1 - b))) * qn) 0 (-qn))
    (kq : K V c τ r s z fq (qd + qn) (hd + hn + (Sd ^ 2 + Sn ^ 2) - (qd + qn + (k - 2 * (1 - b))) * (qd + qn) - qd) 1 (-(qd + qn)))
    (kb : K V c τ r s z fb b (2 * qn - 2 * (qd + qn + (k - 3 * (1 - b))) * b) 0 (-(2 * b))) (kν : K V c τ r s z fν ν l 0 0)
    (hκ : κ * (3 * k - 7) = 2) :
    K V c τ r s z (fun w => k * fP w + -1 * fn w + fb w * (1 + -κ * ((fq w + -1 * fn w) * fν w))) (uu k κ b qd qn Pn ν)
      (ll k κ b qd qn hd hn Sd Sn ν l) (-(κ * b * ν)) (qn - 2 * b + 3 * κ * b * (qd * ν)) := by
  have h := ((K.smul k hP).add (K.smul (-1) kn)).add
    (kb.mul F ((K.const 1).add (K.smul (-κ) ((kq.add (K.smul (-1) kn)).mul F kν))))
  refine h.of_eq (by rw [uu]; ring) ?_ (by ring) (by ring)
  rw [ll, gq, gq]
  linear_combination ν * b * qd * hκ

theorem K_Ψ (F : Fr V c τ r s z (Sd ^ 2) qd (1 - b)) (hD : K V c τ r s z fD Pd (-qd) 0 0) (hP : K V c τ r s z fP Pn (-qn) 0 0)
    (kq : K V c τ r s z fq (qd + qn) (hd + hn + (Sd ^ 2 + Sn ^ 2) - (qd + qn + (k - 2 * (1 - b))) * (qd + qn) - qd) 1 (-(qd + qn)))
    (kb : K V c τ r s z fb b (2 * qn - 2 * (qd + qn + (k - 3 * (1 - b))) * b) 0 (-(2 * b))) (kμ : K V c τ r s z fμ (N / 2) l' 0 0)
    (hk : k - 1 ≠ 0) (hS : S ^ 2 = Sd ^ 2 + Sn ^ 2) :
    K V c τ r s z (fun w => fD w + fP w + 1 / (k - 1) * (-1 * fq w + fμ w * (fq w * fq w) + 1 / 2 * fb w))
      (psi k b (qd + qn) N (Pd + Pn)) (lw k b qd qn hd hn Sd S N l' / (k - 1)) (-(1 - N * (qd + qn)) / (k - 1))
      (((1 - N * (qd + qn)) * (qd + qn) - b) / (k - 1)) := by
  have h := (hD.add hP).add (K.smul (1 / (k - 1)) (((K.smul (-1) kq).add (kμ.mul F (kq.mul F kq))).add (K.smul (1 / 2) kb)))
  refine h.of_eq ?_ ?_ ?_ ?_
  · rw [psi]; field_simp; ring
  · rw [lw, gq, gq, hS]; field_simp; ring
  · field_simp; ring
  · field_simp; ring

end algebra

/-! ### The target -/

/-- Two potentials with minima at `xd` and `x₀`, `m |y|² ≤ -y·s(x₀ + y)` and `|Ds| ≤ M`, and strong noise. -/
structure Model (V : Submodule ℝ E) (Ld : V → ℝ) (sd : V → V) (xd : V) (Ln : Vᗮ → ℝ) (sn : Vᗮ → Vᗮ) (x₀ : Vᗮ) (c τ r m M : ℝ) :
    Prop where
  c0 : 0 < c
  γ0 : 0 < rate c τ r
  hk : 3 ≤ Module.finrank ℝ V
  Ld3 : ContDiff ℝ 3 Ld
  sd3 : ContDiff ℝ 3 sd
  gd : ∀ x w, fderiv ℝ Ld x w = -⟪sd x, w⟫
  Ln3 : ContDiff ℝ 3 Ln
  sn3 : ContDiff ℝ 3 sn
  gn : ∀ x w, fderiv ℝ Ln x w = -⟪sn x, w⟫
  m0 : 0 < m
  mM : m ≤ M
  md : ∀ x, m * ‖x - xd‖ ^ 2 ≤ -⟪x - xd, sd x⟫
  mn : ∀ x, m * ‖x - x₀‖ ^ 2 ≤ -⟪x - x₀, sn x⟫
  Md : ∀ x, ‖fderiv ℝ sd x‖ ≤ M
  Mn : ∀ x, ‖fderiv ℝ sn x‖ ≤ M
  strong : 10 ^ 5 * (Module.finrank ℝ V * (M / m) ^ 2) ^ 2 * √(c * M) ≤ rate c τ r

variable {Ld : V → ℝ} {sd : V → V} {xd : V} {Ln : Vᗮ → ℝ} {sn : Vᗮ → Vᗮ} {x₀ : Vᗮ} {c τ r m M : ℝ}

/-- The score vanishes at the minimum. -/
theorem zero_at {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {s : H → H} (cs : Continuous s) {x₀ : H}
    (hm0 : 0 < m) (hm : ∀ x, m * ‖x - x₀‖ ^ 2 ≤ -⟪x - x₀, s x⟫) : s x₀ = 0 := by
  have h1 : ∀ t : ℝ, 0 < t → 0 ≤ -⟪s x₀, s (x₀ + t • s x₀)⟫ := fun t ht => by
    have h := hm (x₀ + t • s x₀)
    rw [add_sub_cancel_left, real_inner_smul_left] at h
    have h2 : 0 ≤ m * ‖t • s x₀‖ ^ 2 := by positivity
    by_contra h3
    rw [not_le] at h3
    nlinarith
  have h2 : Tendsto (fun t : ℝ => -⟪s x₀, s (x₀ + t • s x₀)⟫) (𝓝[>] 0) (𝓝 (-⟪s x₀, s (x₀ + (0 : ℝ) • s x₀)⟫)) := by
    have : Continuous fun t : ℝ => -⟪s x₀, s (x₀ + t • s x₀)⟫ := by fun_prop
    exact (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have h3 : 0 ≤ -⟪s x₀, s (x₀ + (0 : ℝ) • s x₀)⟫ := ge_of_tendsto h2 (by filter_upwards [self_mem_nhdsWithin] with t ht using h1 t ht)
  rw [zero_smul, add_zero, real_inner_self_eq_norm_sq] at h3
  exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm (by linarith) (sq_nonneg _)))

section quantities
variable (V c τ r)

/-- `(c / γ) |s_data|`. -/
noncomputable def qSd (sd : V → V) (x : E) : ℝ := c / rate c τ r * ‖em sd x‖
noncomputable def qSn (sn : Vᗮ → Vᗮ) (x : E) : ℝ := c / rate c τ r * ‖em sn x‖
noncomputable def qqd (sd : V → V) (w : E × E) : ℝ := c / rate c τ r * ⟪w.2, em sd w.1⟫
noncomputable def qqn (sn : Vᗮ → Vᗮ) (w : E × E) : ℝ := c / rate c τ r * ⟪w.2, em sn w.1⟫
noncomputable def qhd (sd : V → V) (w : E × E) : ℝ := c / rate c τ r ^ 2 * ⟪w.2, fderiv ℝ (em sd) w.1 w.2⟫
noncomputable def qhn (sn : Vᗮ → Vᗮ) (w : E × E) : ℝ := c / rate c τ r ^ 2 * ⟪w.2, fderiv ℝ (em sn) w.1 w.2⟫
noncomputable def qPd (Ld : V → ℝ) (xd : V) (x : E) : ℝ := c * (Ld (V.orthogonalProjectionOnto x) - Ld xd)
noncomputable def qPn (Ln : Vᗮ → ℝ) (x₀ : Vᗮ) (x : E) : ℝ := c * (Ln (Vᗮ.orthogonalProjectionOnto x) - Ln x₀)
/-- `ε = √(c M) / γ`. -/
noncomputable def qe (M : ℝ) : ℝ := √(c * M) / rate c τ r

end quantities

/-- The noise frame and the values on the building blocks. -/
theorem qd_add {u : E} (hu : ‖u‖ = 1) : qd V u = 1 - qd Vᗮ u := by
  have h := one_sub_qd (V := V) hu
  rw [qd_eq (V := Vᗮ), ← h]; ring

theorem Model.qe_sq (H : Model V Ld sd xd Ln sn x₀ c τ r m M) : qe c τ r M ^ 2 = c / rate c τ r ^ 2 * M := by
  have := H.c0; have := H.m0.trans_le H.mM
  rw [qe, div_pow, Real.sq_sqrt (by positivity)]; ring

/-- The relations between the quantities hold at every point. -/
theorem Model.pt (H : Model V Ld sd xd Ln sn x₀ c τ r m M) (z : Phase E) :
    Pt (Module.finrank ℝ V) (M / m) (qe c τ r M) (qd Vᗮ (z.2 : E)) (qqd V c τ r sd (z.1, z.2)) (qqn V c τ r sn (z.1, z.2))
      (qhd V c τ r sd (z.1, z.2)) (qhn V c τ r sn (z.1, z.2)) (qSd V c τ r sd z.1) (qSn V c τ r sn z.1) (qPd V c Ld xd z.1)
      (qPn V c Ln x₀ z.1) := by
  have c0 := H.c0; have m0 := H.m0; have M0 : 0 < M := H.m0.trans_le H.mM; have γ0 := H.γ0
  have hu : ‖(z.2 : E)‖ = 1 := norm_dir z.2
  have a1 := qd_add (V := V) hu
  have a0 := qd_nonneg (V := V) (z.2 : E)
  have e2 := H.qe_sq
  have hM : 0 < c / rate c τ r ^ 2 := by positivity
  obtain ⟨d0, d1, d2⟩ := factor (H.Ld3.of_le (by norm_num)) (H.sd3.of_le (by norm_num)) H.gd m0 H.md H.Md
    (zero_at H.sd3.continuous m0 H.md) (V.orthogonalProjectionOnto z.1)
  obtain ⟨n0, n1, n2⟩ := factor (H.Ln3.of_le (by norm_num)) (H.sn3.of_le (by norm_num)) H.gn m0 H.mn H.Mn
    (zero_at H.sn3.continuous m0 H.mn) (Vᗮ.orthogonalProjectionOnto z.1)
  have low : ∀ {P N : ℝ}, m * N ^ 2 ≤ 2 * M ^ 2 * P → (c / rate c τ r * N) ^ 2 ≤ 2 * (M / m) * qe c τ r M ^ 2 * (c * P) := by
    intro P N h
    have h1 := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (c / rate c τ r) ^ 2 / m)
    refine le_trans (le_of_eq ?_) (h1.trans (le_of_eq ?_))
    · field_simp
    · rw [e2]; field_simp
  have upp : ∀ {P N : ℝ}, 2 * m ^ 2 * P ≤ M * N ^ 2 → 2 * qe c τ r M ^ 2 * (c * P) ≤ (M / m) ^ 2 * (c / rate c τ r * N) ^ 2 := by
    intro P N h
    have h1 := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ c ^ 2 / rate c τ r ^ 2 * M / m ^ 2)
    refine le_trans (le_of_eq ?_) (h1.trans (le_of_eq ?_))
    · rw [e2]; field_simp
    · field_simp
  have quad : ∀ {h q : ℝ}, |h| ≤ M * q → |c / rate c τ r ^ 2 * h| ≤ qe c τ r M ^ 2 * q := by
    intro h q h1
    rw [abs_mul, abs_of_pos hM, e2]
    have := mul_le_mul_of_nonneg_left h1 hM.le
    linarith
  refine ⟨by exact_mod_cast H.hk, by rw [le_div_iff₀ m0, one_mul]; exact H.mM, by rw [qe]; positivity, ?_, qd_nonneg _, by linarith,
    by rw [qSd]; positivity, by rw [qSn]; positivity, ?_, ?_, ?_, ?_, low d1, upp d2, low n1, upp n2⟩
  · rw [qe, ← mul_div_assoc, div_le_one γ0]; exact H.strong
  · rw [qqd, qSd, mul_pow, mul_pow, mul_assoc, ← a1]
    exact mul_le_mul_of_nonneg_left (inner_em_sq sd z.1 _) (sq_nonneg _)
  · rw [qqn, qSn, mul_pow, mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (inner_em_sq sn z.1 _) (sq_nonneg _)
  · rw [← a1]; exact quad (dem_quad (H.sd3.of_le (by norm_num)) H.Md _ _)
  · exact quad (dem_quad (H.sn3.of_le (by norm_num)) H.Mn _ _)

end RTS.RankStrongGen
