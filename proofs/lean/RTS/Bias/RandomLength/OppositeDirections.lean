import RTS.Bias.RandomLength.TrajectorySecondDifferences
import RTS.Bias.RandomLength.NearShortLength

/-!
# Two trajectories in almost opposite directions act like one short trajectory (paper: `prop:random-length`)

* `landau`: a map of phase space that is at most `ε²` in size and has bounded second differences has a Lipschitz constant of order `ε`.
* `near_short`: the properties `Short` survive a perturbation that is small in size and in its Lipschitz constant.
* `Pair`: the hypotheses for two trajectories `F₁, F₂` that are close to trajectories `G₁, G₂` with `G₂ ∘ flip ∘ G₁ = flip ∘ G`. `pair_short`: if `G` has the properties `Short` and the
  perturbations are small, then the pair with the perturbed reversal in between has them too.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace RTS.ZigLan

open Sampler FlowMap FlowSteps BiasPath NoisyStep GapSteer VaryShort ZigRev ZigSec

section landau

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The third point on the line through two directions, normalized. -/
theorem third {u₀ u₁ : Dir E} {lm ε : ℝ} (l1 : 1 ≤ lm) (h : lm * ‖(u₁ : E) - u₀‖ ≤ ε) :
    ∃ u₂ : Dir E, ‖(u₂ : E) - (u₀ + lm • ((u₁ : E) - u₀))‖ ≤ ε ^ 2 / 2 := by
  obtain ⟨p, hp⟩ : ∃ p, p = (u₀ : E) + lm • ((u₁ : E) - u₀) := ⟨_, rfl⟩
  have i : 2 * ⟪(u₀ : E), (u₁ : E) - u₀⟫ = -‖(u₁ : E) - u₀‖ ^ 2 := by
    have h1 := norm_sub_sq_real (u₁ : E) u₀
    rw [norm_dir, norm_dir] at h1
    rw [inner_sub_right, real_inner_self_eq_norm_sq, norm_dir, real_inner_comm]; linarith
  have n2 : ‖p‖ ^ 2 = 1 + lm * (lm - 1) * ‖(u₁ : E) - u₀‖ ^ 2 := by
    rw [hp, norm_add_sq_real, norm_dir, inner_smul_right, norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ lm)]
    have : 2 * (lm * ⟪(u₀ : E), (u₁ : E) - u₀⟫) = lm * (2 * ⟪(u₀ : E), (u₁ : E) - u₀⟫) := by ring
    rw [this, i]; ring
  have p1 : 1 ≤ ‖p‖ ^ 2 := by rw [n2]; have : 0 ≤ lm * (lm - 1) * ‖(u₁ : E) - u₀‖ ^ 2 := mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity); linarith
  have p1' : 1 ≤ ‖p‖ := by
    by_contra hc
    push Not at hc
    have := mul_lt_mul'' hc hc (norm_nonneg _) (norm_nonneg _)
    rw [← sq] at this; linarith
  have p2 : ‖p‖ ^ 2 ≤ 1 + ε ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) h 2
    have h2 : lm * (lm - 1) * ‖(u₁ : E) - u₀‖ ^ 2 ≤ (lm * ‖(u₁ : E) - u₀‖) ^ 2 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    rw [n2]; linarith
  have p0 : p ≠ 0 := norm_pos_iff.mp (by linarith)
  refine ⟨nrm u₀ p, ?_⟩
  rw [← hp, nrm_coe p0]
  have e : ‖p‖⁻¹ • p - p = (‖p‖⁻¹ * (1 - ‖p‖)) • p := by
    have : ‖p‖⁻¹ * (1 - ‖p‖) = ‖p‖⁻¹ - 1 := by field_simp
    rw [this, sub_smul, one_smul]
  have q0 : 0 < ‖p‖ := by linarith
  rw [e, norm_smul, norm_mul, norm_inv, norm_norm, Real.norm_eq_abs, abs_of_nonpos (by linarith), mul_comm, ← mul_assoc, mul_inv_cancel₀ q0.ne', one_mul]
  nlinarith

/-- **Landau's inequality on phase space.** -/
theorem landau {A : Phase E → E} {C ε R : ℝ} (C0 : 0 ≤ C) (ε0 : 0 < ε) (ε1 : ε ≤ 1) (h0 : ∀ z : Phase E, ‖z.1‖ ≤ R + 1 → ‖A z‖ ≤ ε ^ 2)
    (h2 : ∀ lm : ℝ, 0 ≤ lm → ∀ z₀ z₁ z₂ : Phase E, ‖z₀.1‖ ≤ R + 1 → ‖z₁.1‖ ≤ R + 1 → ‖z₂.1‖ ≤ R + 1 → ‖dd lm (A z₀) (A z₁) (A z₂)‖ ≤ C * Ph lm z₀ z₁ z₂)
    (z₀ z₁ : Phase E) (r0 : ‖z₀.1‖ ≤ R) (r1 : ‖z₁.1‖ ≤ R) : ‖A z₁ - A z₀‖ ≤ (2 + 4 * C) * ε * (‖z₁.1 - z₀.1‖ + ‖(z₁.2 : E) - z₀.2‖) := by
  obtain ⟨d, hd⟩ : ∃ d, d = ‖z₁.1 - z₀.1‖ + ‖(z₁.2 : E) - z₀.2‖ := ⟨_, rfl⟩
  have x0 := norm_nonneg (z₁.1 - z₀.1)
  have v0 := norm_nonneg ((z₁.2 : E) - z₀.2)
  have d0 : 0 ≤ d := by rw [hd]; positivity
  have tr : ‖A z₁ - A z₀‖ ≤ 2 * ε ^ 2 := (norm_sub_le _ _).trans (by linarith [h0 z₁ (by linarith), h0 z₀ (by linarith)])
  rw [← hd]
  rcases le_or_gt ε d with hdε | hdε
  · refine tr.trans ?_
    have h1 : ε * ε ≤ ε * d := mul_le_mul_of_nonneg_left hdε ε0.le
    have h2 : 0 ≤ C * (ε * d) := by positivity
    calc 2 * ε ^ 2 = 2 * (ε * ε) := by ring
      _ ≤ 2 * (ε * d) + 4 * (C * (ε * d)) := by linarith
      _ = _ := by ring
  rcases d0.eq_or_lt with hd0 | hd0
  · have e1 : z₁.1 - z₀.1 = 0 := norm_eq_zero.mp (by linarith)
    have e2 : (z₁.2 : E) - z₀.2 = 0 := norm_eq_zero.mp (by linarith)
    have : z₁ = z₀ := Prod.ext (sub_eq_zero.mp e1) (Subtype.ext (sub_eq_zero.mp e2))
    rw [this, sub_self, norm_zero, ← hd0, mul_zero]
  obtain ⟨lm, hlm⟩ : ∃ lm, lm = ε / d := ⟨_, rfl⟩
  have l1 : 1 ≤ lm := by rw [hlm, le_div_iff₀ hd0]; linarith
  have ld : lm * d = ε := by rw [hlm]; field_simp
  have l0 : 0 ≤ lm := by linarith
  have xb : lm * ‖z₁.1 - z₀.1‖ ≤ ε := by rw [← ld]; exact mul_le_mul_of_nonneg_left (by linarith) l0
  have vb : lm * ‖(z₁.2 : E) - z₀.2‖ ≤ ε := by rw [← ld]; exact mul_le_mul_of_nonneg_left (by linarith) l0
  obtain ⟨u₂, hu⟩ := third l1 vb
  let z₂ : Phase E := (z₀.1 + lm • (z₁.1 - z₀.1), u₂)
  have r2 : ‖z₂.1‖ ≤ R + 1 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg l0]; linarith
  have P : Ph lm z₀ z₁ z₂ ≤ 4 * ε ^ 2 := by
    have e1 : dd lm z₀.1 z₁.1 z₂.1 = 0 := by simp only [dd, z₂]; abel
    have e2 : dd lm (z₀.2 : E) z₁.2 z₂.2 = (u₂ : E) - (z₀.2 + lm • ((z₁.2 : E) - z₀.2)) := by simp only [dd, z₂]; abel
    have n1 : ‖z₂.1 - z₀.1‖ = lm * ‖z₁.1 - z₀.1‖ := by
      have : z₂.1 - z₀.1 = lm • (z₁.1 - z₀.1) := by simp only [z₂]; abel
      rw [this, norm_smul, Real.norm_of_nonneg l0]
    have n2 : ‖(z₂.2 : E) - z₀.2‖ ≤ ε ^ 2 / 2 + lm * ‖(z₁.2 : E) - z₀.2‖ := by
      have : (z₂.2 : E) - z₀.2 = ((u₂ : E) - (z₀.2 + lm • ((z₁.2 : E) - z₀.2))) + lm • ((z₁.2 : E) - z₀.2) := by simp only [z₂]; abel
      rw [this]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg l0]; linarith
    have s : ‖z₂.1 - z₀.1‖ + ‖(z₂.2 : E) - z₀.2‖ ≤ 3 / 2 * ε := by
      have h1 : lm * ‖z₁.1 - z₀.1‖ + lm * ‖(z₁.2 : E) - z₀.2‖ = ε := by rw [← mul_add, ← hd, ld]
      have h2 : ε ^ 2 ≤ ε := by nlinarith
      rw [n1]; linarith
    have s2 := pow_le_pow_left₀ (by positivity) s 2
    have q1 : lm * d ^ 2 ≤ ε ^ 2 := by
      have : lm * d ^ 2 = ε * d := by rw [← ld]; ring
      rw [this, sq]; exact mul_le_mul_of_nonneg_left hdε.le ε0.le
    rw [Ph, e1, e2, norm_zero, ← hd]
    nlinarith
  have key := h2 lm l0 z₀ z₁ z₂ (by linarith) (by linarith) r2
  have e : lm • (A z₁ - A z₀) = (A z₂ - A z₀) - dd lm (A z₀) (A z₁) (A z₂) := by simp only [dd]; abel
  have n := norm_sub_le (A z₂ - A z₀) (dd lm (A z₀) (A z₁) (A z₂))
  rw [← e, norm_smul, Real.norm_of_nonneg l0] at n
  have t2 : ‖A z₂ - A z₀‖ ≤ 2 * ε ^ 2 := (norm_sub_le _ _).trans (by linarith [h0 z₂ r2, h0 z₀ (by linarith)])
  have t3 := mul_le_mul_of_nonneg_left P C0
  have b : lm * ‖A z₁ - A z₀‖ ≤ (2 + 4 * C) * ε ^ 2 := by linarith
  have b' := mul_le_mul_of_nonneg_right b d0
  have e3 : lm * ‖A z₁ - A z₀‖ * d = ε * ‖A z₁ - A z₀‖ := by rw [← ld]; ring
  rw [e3] at b'
  refine le_of_mul_le_mul_left ?_ ε0
  linarith

end landau

section short

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- **The properties `Short` survive a small perturbation.** -/
theorem near_short {X Z : E → Dir E → E} {T κ r η δ e₀ e₁ : ℝ} (κ0 : 0 < κ) (κ8 : κ ≤ 1 / 8) (T0 : 0 < T) (hX : Short X T (κ / 2) r η δ)
    (mZ : Measurable fun p : E × Dir E => Z p.1 p.2) (h0 : ∀ x u, ‖x‖ ≤ max (4 * T) r → ‖Z x u - X x u‖ ≤ e₀)
    (h1 : ∀ x x' u u', ‖x‖ ≤ 4 * T → ‖x'‖ ≤ 4 * T → ‖(Z x u - X x u) - (Z x' u' - X x' u')‖ ≤ e₁ * (‖x - x'‖ + ‖(u : E) - u'‖)) (a1 : e₀ ≤ κ / 2 * T)
    (a2 : e₀ ≤ η / 2) (b1 : e₁ ≤ κ / 2) (b2 : e₁ ≤ κ / 2 * T) : Short Z T κ r (min (η / 2) (T / 2)) (min δ (1 / 16)) := by
  have kT : κ * T ≤ 1 / 8 * T := by gcongr
  have pos : ∀ x u, ‖x‖ ≤ 4 * T → ‖Z x u - x - T • (u : E)‖ ≤ κ * T := fun x u hx => by
    have e : Z x u - x - T • (u : E) = (Z x u - X x u) + (X x u - x - T • (u : E)) := by abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    linarith [h0 x u (hx.trans (le_max_left _ _)), hX.pos x u hx]
  refine ⟨mZ, pos, fun x x' u u' hx hx' => ?_, fun x hx => ?_⟩
  · have e : Z x u - Z x' u' - (x - x') - T • ((u : E) - u') = ((Z x u - X x u) - (Z x' u' - X x' u')) + (X x u - X x' u' - (x - x') - T • ((u : E) - u')) := by abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have n1 := norm_nonneg (x - x')
    have n2 := norm_nonneg ((u : E) - u')
    have := mul_le_mul_of_nonneg_right b1 n1
    have := mul_le_mul_of_nonneg_right b2 n2
    linarith [h1 x x' u u' hx hx', hX.dif x x' u u' hx hx']
  · rcases le_or_gt ‖x‖ (4 * T) with hx4 | hx4
    · obtain ⟨u₀, hu₀⟩ := dir_in x
      refine ⟨u₀, fun u hu => ?_⟩
      have hu' : ‖(u : E) - u₀‖ ≤ 1 / 16 := hu.trans (min_le_right _ _)
      have e : Z x u = (Z x u - x - T • (u : E)) + (T - ‖x‖) • (u₀ : E) + T • ((u : E) - u₀) := by
        have e' : (T - ‖x‖) • (u₀ : E) + T • ((u : E) - u₀) = T • (u : E) + -(‖x‖ • (u₀ : E)) := by module
        rw [add_assoc, e', ← hu₀]; abel
      have n : ‖Z x u‖ ≤ κ * T + |T - ‖x‖| + T * (1 / 16) := by
        rw [e]
        refine norm_add₃_le.trans ?_
        rw [norm_smul, norm_smul, norm_dir, mul_one, Real.norm_eq_abs, Real.norm_of_nonneg T0.le]
        have := mul_le_mul_of_nonneg_left hu' T0.le
        linarith [pos x u hx4]
      rcases le_or_gt ‖x‖ T with hx1 | hx1
      · refine le_max_of_le_left (n.trans ?_)
        rw [abs_of_nonneg (by linarith)]
        linarith [norm_nonneg x]
      · refine le_max_of_le_right (n.trans ?_)
        rw [abs_of_neg (by linarith)]
        linarith [min_le_right (η / 2) (T / 2)]
    · obtain ⟨u₀, hu⟩ := hX.inw x hx
      refine ⟨u₀, fun u hu' => ?_⟩
      have h2 := hu u (hu'.trans (min_le_left _ _))
      have h3 := h0 x u (hx.trans (le_max_right _ _))
      have h4 : ‖Z x u‖ ≤ ‖Z x u - X x u‖ + ‖X x u‖ := by
        have := norm_add_le (Z x u - X x u) (X x u); rwa [sub_add_cancel] at this
      refine le_max_of_le_right ?_
      rcases le_max_iff.mp h2 with h5 | h5
      · linarith [min_le_right (η / 2) (T / 2)]
      · linarith [min_le_left (η / 2) (T / 2)]

/-- Two trajectories `F₁`, `F₂` near `G₁`, `G₂`, where `G₂` retraces a part of `G₁` and leaves the trajectory `G`. The bounds hold on the ball of radius `R`, and `l` is a bound of the path length. -/
structure Pair (F₁ F₂ G₁ G₂ G : Phase E → Phase E) (R l C e : ℝ) : Prop where
  m1 : Measurable F₁
  m2 : Measurable F₂
  path1 : ∀ z, ‖(F₁ z).1 - z.1‖ ≤ l
  path2 : ∀ z, ‖(G₁ z).1 - z.1‖ ≤ l
  sd1 : ∀ lm : ℝ, 0 ≤ lm → ∀ z₀ z₁ z₂ : Phase E, ‖z₀.1‖ ≤ R → ‖z₁.1‖ ≤ R → ‖z₂.1‖ ≤ R → Ph lm (F₁ z₀) (F₁ z₁) (F₁ z₂) ≤ C * Ph lm z₀ z₁ z₂
  sd2 : ∀ lm : ℝ, 0 ≤ lm → ∀ z₀ z₁ z₂ : Phase E, ‖z₀.1‖ ≤ R + l → ‖z₁.1‖ ≤ R + l → ‖z₂.1‖ ≤ R + l → Ph lm (F₂ z₀) (F₂ z₁) (F₂ z₂) ≤ C * Ph lm z₀ z₁ z₂
  sd3 : ∀ lm : ℝ, 0 ≤ lm → ∀ z₀ z₁ z₂ : Phase E, ‖z₀.1‖ ≤ R → ‖z₁.1‖ ≤ R → ‖z₂.1‖ ≤ R → Ph lm (G z₀) (G z₁) (G z₂) ≤ C * Ph lm z₀ z₁ z₂
  lip : ∀ z z' : Phase E, ‖z.1‖ ≤ R + l → ‖z'.1‖ ≤ R + l → ‖(G₂ z).1 - (G₂ z').1‖ ≤ C * (‖z.1 - z'.1‖ + ‖(z.2 : E) - z'.2‖)
  near1 : ∀ z : Phase E, ‖z.1‖ ≤ R → ‖(F₁ z).1 - (G₁ z).1‖ + ‖((F₁ z).2 : E) - (G₁ z).2‖ ≤ e
  near2 : ∀ z : Phase E, ‖z.1‖ ≤ R + l → ‖(F₂ z).1 - (G₂ z).1‖ ≤ e
  back : ∀ z, (G₂ (Sampler.flip (G₁ z))).1 = (G z).1

/-- **Two trajectories in almost opposite directions act like one short trajectory.** -/
theorem pair_short {T κ r η C l : ℝ} (κ0 : 0 < κ) (κ8 : κ ≤ 1 / 8) (T0 : 0 < T) (η0 : 0 < η) (C1 : 1 ≤ C) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 4 ∧ ∀ (F₁ F₂ G₁ G₂ G : Phase E → Phase E) (δc : ℝ), Pair F₁ F₂ G₁ G₂ G (max (4 * T) r + 1) l C δ →
      Short (fun x u => (G (x, u)).1) T (κ / 2) r η δc → ∀ v : E, ‖v‖ ≤ 1 →
        Short (fun x u => (F₂ ((F₁ (x, u)).1, tw δ v (F₁ (x, u)).2)).1) T κ r (min (η / 2) (T / 2)) (min δc (1 / 16)) := by
  obtain ⟨C', hC'⟩ : ∃ C', C' = 86 * C ^ 2 + C := ⟨_, rfl⟩
  have C'0 : 0 < C' := by rw [hC']; positivity
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min 1 (min (κ / 2 * T) (min (η / 2) (min (κ / 2) (κ / 2 * T) / (2 + 4 * C')))) := ⟨_, rfl⟩
  have ε0 : 0 < ε := by rw [hε]; positivity
  have ε1 : ε ≤ 1 := by rw [hε]; exact min_le_left _ _
  have ε2 : ε ≤ κ / 2 * T := by rw [hε]; exact (min_le_right _ _).trans (min_le_left _ _)
  have ε3 : ε ≤ η / 2 := by rw [hε]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have ε4 : (2 + 4 * C') * ε ≤ min (κ / 2) (κ / 2 * T) := by
    have : ε ≤ min (κ / 2) (κ / 2 * T) / (2 + 4 * C') := by rw [hε]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  have εs : ε ^ 2 ≤ ε := by nlinarith
  have ε20 : 0 < ε ^ 2 := by positivity
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = ε ^ 2 / (1 + 3 * C) := ⟨_, rfl⟩
  have δ0 : 0 < δ := by rw [hδ]; positivity
  have δ1 : δ ≤ 1 / 4 := by rw [hδ, div_le_iff₀ (by positivity)]; nlinarith
  have δ2 : δ + C * (δ + 2 * δ) = ε ^ 2 := by rw [hδ]; field_simp; ring
  refine ⟨δ, δ0, δ1, fun F₁ F₂ G₁ G₂ G δc hP hG v hv => ?_⟩
  obtain ⟨R, hR⟩ : ∃ R, R = max (4 * T) r := ⟨_, rfl⟩
  rw [← hR] at hP
  let N : Phase E → Phase E := fun z => ((F₁ z).1, tw δ v (F₁ z).2)
  let A : Phase E → E := fun z => (F₂ (N z)).1 - (G z).1
  have in1 : ∀ z : Phase E, ‖z.1‖ ≤ R + 1 → ‖(F₁ z).1‖ ≤ R + 1 + l := fun z hz => by
    have := norm_add_le ((F₁ z).1 - z.1) z.1
    rw [sub_add_cancel] at this; linarith [hP.path1 z]
  have in2 : ∀ z : Phase E, ‖z.1‖ ≤ R + 1 → ‖(G₁ z).1‖ ≤ R + 1 + l := fun z hz => by
    have := norm_add_le ((G₁ z).1 - z.1) z.1
    rw [sub_add_cancel] at this; linarith [hP.path2 z]
  have A0 : ∀ z : Phase E, ‖z.1‖ ≤ R + 1 → ‖A z‖ ≤ ε ^ 2 := fun z hz => by
    have e : A z = ((F₂ (N z)).1 - (G₂ (N z)).1) + ((G₂ (N z)).1 - (G₂ (Sampler.flip (G₁ z))).1) := by simp only [A]; rw [hP.back z]; abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have h1 := hP.near2 (N z) (in1 z hz)
    have h2 := hP.lip (N z) (Sampler.flip (G₁ z)) (in1 z hz) (in2 z hz)
    have h3 := hP.near1 z hz
    have h4 := tw_near δ0.le (by linarith) hv (F₁ z).2
    have h5 : ‖((N z).2 : E) - (Sampler.flip (G₁ z)).2‖ ≤ 2 * δ + ‖((F₁ z).2 : E) - (G₁ z).2‖ := by
      have e2 : ((N z).2 : E) - (Sampler.flip (G₁ z)).2 = ((tw δ v (F₁ z).2 : E) - ((-(F₁ z).2 : Dir E) : E)) - (((F₁ z).2 : E) - (G₁ z).2) := by
        change (tw δ v (F₁ z).2 : E) - (-((G₁ z).2 : E)) = ((tw δ v (F₁ z).2 : E) - (-((F₁ z).2 : E))) - (((F₁ z).2 : E) - (G₁ z).2); abel
      rw [e2]; exact (norm_sub_le _ _).trans (add_le_add h4 le_rfl)
    have h6 : C * (‖(N z).1 - (Sampler.flip (G₁ z)).1‖ + ‖((N z).2 : E) - (Sampler.flip (G₁ z)).2‖) ≤ C * (δ + 2 * δ) := by
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      change ‖(F₁ z).1 - (G₁ z).1‖ + _ ≤ _
      linarith
    rw [← δ2]; linarith
  have A2 : ∀ lm : ℝ, 0 ≤ lm → ∀ z₀ z₁ z₂ : Phase E, ‖z₀.1‖ ≤ R + 1 → ‖z₁.1‖ ≤ R + 1 → ‖z₂.1‖ ≤ R + 1 → ‖dd lm (A z₀) (A z₁) (A z₂)‖ ≤ C' * Ph lm z₀ z₁ z₂ :=
    fun lm l0 z₀ z₁ z₂ r0 r1 r2 => by
    have fst : ∀ y₀ y₁ y₂ : Phase E, ‖dd lm y₀.1 y₁.1 y₂.1‖ ≤ Ph lm y₀ y₁ y₂ := fun y₀ y₁ y₂ => by
      have : 0 ≤ ‖dd lm (y₀.2 : E) y₁.2 y₂.2‖ + ((‖y₂.1 - y₀.1‖ + ‖(y₂.2 : E) - y₀.2‖) ^ 2 + lm * (‖y₁.1 - y₀.1‖ + ‖(y₁.2 : E) - y₀.2‖) ^ 2) := by positivity
      simp only [Ph]; linarith
    have h1 := hP.sd1 lm l0 z₀ z₁ z₂ r0 r1 r2
    have h2 := tw_Ph δ0.le (by linarith) hv l0 (F₁ z₀) (F₁ z₁) (F₁ z₂)
    have h3 := hP.sd2 lm l0 (N z₀) (N z₁) (N z₂) (in1 z₀ r0) (in1 z₁ r1) (in1 z₂ r2)
    have h4 := hP.sd3 lm l0 z₀ z₁ z₂ r0 r1 r2
    have h5 : Ph lm (F₂ (N z₀)) (F₂ (N z₁)) (F₂ (N z₂)) ≤ 86 * C ^ 2 * Ph lm z₀ z₁ z₂ := by
      refine h3.trans ?_
      have h6 := mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h1 (by norm_num))) (by linarith : 0 ≤ C)
      calc _ ≤ C * (86 * (C * Ph lm z₀ z₁ z₂)) := h6
        _ = _ := by ring
    have e : dd lm (A z₀) (A z₁) (A z₂) = dd lm (F₂ (N z₀)).1 (F₂ (N z₁)).1 (F₂ (N z₂)).1 - dd lm (G z₀).1 (G z₁).1 (G z₂).1 := by simp only [dd, A]; module
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    have h7 := (fst _ _ _).trans h5
    have h8 := (fst _ _ _).trans h4
    rw [hC', add_mul]; linarith
  have key := landau C'0.le ε0 ε1 A0 A2
  have mN : Measurable N := (measurable_fst.comp hP.m1).prodMk (((meas_tw δ).comp (f := fun u : Dir E => (v, u)) (by fun_prop)).comp (measurable_snd.comp hP.m1))
  refine near_short (e₀ := ε ^ 2) (e₁ := (2 + 4 * C') * ε) κ0 κ8 T0 hG (measurable_fst.comp (hP.m2.comp mN)) (fun x u hx => ?_) (fun x x' u u' hx hx' => ?_)
    (εs.trans ε2) (εs.trans ε3) (ε4.trans (min_le_left _ _)) (ε4.trans (min_le_right _ _))
  · rw [← hR] at hx
    exact A0 (x, u) (by simp only; linarith)
  · have m4 : 4 * T ≤ R := by rw [hR]; exact le_max_left _ _
    exact key (x', u') (x, u) (hx'.trans m4) (hx.trans m4)

end short

end RTS.ZigLan
