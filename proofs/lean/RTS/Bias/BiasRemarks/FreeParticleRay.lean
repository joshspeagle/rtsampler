import RTS.Bias.BiasRemarks.FreeParticle
import RTS.Bias.AveragedStep.NoisyTurnMeans
import RTS.Concentration.FixedStep.RotationalSymmetry

/-!
# The free particle under noisy kicks: constant speed (paper: Section 2.2 and the caption of `fig:mechanism`)

Without a score, `n` steps of the size `h` turn the direction `u₀` of the velocity by the kicks with the score errors `σ ζ`. The speed never changes.
Let `γ = σ² h/2` and `t = n h`, and let the errors be standard normal.

* `geometric`: the mean of the component of the direction along any vector `a` decays exactly geometrically. For given `h` and `σ` there is a factor
  `0 ≤ ρ ≤ 1` with `E a·u_n = ρ^n a·u₀` for all `n`, `a` and `u₀`, and `ρ` is `1 - (D/(D-1)) γ h` up to `32 (h σ)⁴`.
* `cosine_rate`: the mean cosine of the angle between `v₀` and `v_t` is `exp(-(D/(D-1)) γ t)` up to `66 γ t (h σ)²`, for every `D ≥ 2`.
* `cosine_limit`: it is the printed `exp(-γ t)` up to `γ t (1/(D-1) + 66 (h σ)²)`. The printed law is therefore the limit of small kicks `h σ` in high
  dimension.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace

namespace RTS.FreeParticleRay

open AvgMean Sampler FreeParticle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "dd" => (Module.finrank ℝ E : ℝ)

/-- The direction after `n` turns by the vectors `c ζ_0, …, c ζ_{n-1}`. -/
noncomputable def ray (c : ℝ) : (n : ℕ) → Dir E → (Fin n → E) → Dir E
  | 0, u, _ => u
  | n + 1, u, ζ => ray c n (KK (c • ζ 0) u) (Fin.tail ζ)

variable (E) in
/-- The factor `c = (D/(D-1)) h σ/√D` of a turn without a score. -/
noncomputable def arc (h σ : ℝ) : ℝ := dd / (dd - 1) * h / √dd * σ

/-- A turn with this factor is the velocity turn of the ray tracer with the score zero, at every position. -/
theorem vel_free (h σ : ℝ) (x : E) (u : Dir E) (ζ : E) :
    NoisyTurnMeans.vel (fun _ => 0) h σ x u ζ = √dd • (KK (arc E h σ • ζ) u : E) := by
  rw [NoisyTurnMeans.vel, zero_add, smul_smul, arc]

/-! ### One turn and its opposite -/

theorem scalar {δ p : ℝ} (δ0 : 0 ≤ δ) (p0 : 0 ≤ p) (p1 : p ≤ 1) :
    |p * (cosh δ - 1) * cosh δ / (1 + p * sinh δ ^ 2) - p * δ ^ 2 / 2| ≤ δ ^ 4 := by
  have c1 := one_le_cosh δ
  have s2 := cosh_sq δ
  have den : 0 < 1 + p * sinh δ ^ 2 := by positivity
  obtain ⟨y, hy⟩ : ∃ y, y = δ ^ 2 / 2 := ⟨_, rfl⟩
  have y0 : 0 ≤ y := by rw [hy]; positivity
  have lo : 1 + y ≤ cosh δ := by
    have h1 := cosh_two_mul (δ / 2)
    have h2 := cosh_sq (δ / 2)
    have h3 := pow_le_pow_left₀ (by positivity) (self_le_sinh_iff.mpr (show 0 ≤ δ / 2 by positivity)) 2
    rw [show 2 * (δ / 2) = δ by ring] at h1
    rw [hy]; nlinarith
  have e4 : δ ^ 4 = 4 * y ^ 2 := by rw [hy]; ring
  have e2 : p * δ ^ 2 / 2 = p * y := by rw [hy]; ring
  rw [e4, e2, abs_le]
  constructor
  · -- the denominator is at most `cosh² δ`
    have a : p * (cosh δ - 1) / cosh δ ≤ p * (cosh δ - 1) * cosh δ / (1 + p * sinh δ ^ 2) := by
      rw [div_le_div_iff₀ (by linarith) den]
      have : 1 + p * sinh δ ^ 2 ≤ cosh δ * cosh δ := by nlinarith [sq_nonneg (sinh δ)]
      calc _ ≤ p * (cosh δ - 1) * (cosh δ * cosh δ) := mul_le_mul_of_nonneg_left this (mul_nonneg p0 (by linarith))
        _ = _ := by ring
    have b : p * y - y ^ 2 ≤ p * (cosh δ - 1) / cosh δ := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith [mul_nonneg p0 y0, mul_nonneg (mul_nonneg p0 y0) y0, sq_nonneg y, mul_nonneg (sq_nonneg y) y0,
        mul_nonneg (sub_nonneg.2 p1) (sq_nonneg y)]
    nlinarith [sq_nonneg y]
  · rcases le_total y (1 / 2) with h | h
    · have up : cosh δ ≤ 1 + y + y ^ 2 := by
        have a := cosh_le_exp_half_sq δ
        have b := (abs_le.1 (abs_exp_sub_one_sub_id_le (x := y) (by rw [abs_of_nonneg y0]; linarith))).2
        rw [← hy] at a; linarith
      have a : p * (cosh δ - 1) * cosh δ / (1 + p * sinh δ ^ 2) ≤ p * (cosh δ - 1) * cosh δ :=
        div_le_self (mul_nonneg (mul_nonneg p0 (by linarith)) (by linarith)) (by nlinarith [mul_nonneg p0 (sq_nonneg (sinh δ))])
      have b : (cosh δ - 1) * cosh δ ≤ (y + y ^ 2) * (1 + y + y ^ 2) :=
        mul_le_mul (by linarith) up (by linarith) (by positivity)
      have d : (y + y ^ 2) * (1 + y + y ^ 2) ≤ y + 4 * y ^ 2 := by
        have : 0 ≤ y ^ 2 * (2 - 2 * y - y ^ 2) := mul_nonneg (sq_nonneg y) (by nlinarith)
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_left (b.trans d) p0, mul_nonneg (sub_nonneg.2 p1) (sq_nonneg y)]
    · have a : p * (cosh δ - 1) * cosh δ / (1 + p * sinh δ ^ 2) ≤ 1 := by
        rw [div_le_one den]; nlinarith
      nlinarith [mul_nonneg p0 y0]

/-- The mean of the component along the old direction over a turn and its opposite. Here `p |w|²` is the squared length of the part of `w` that is
orthogonal to `u`. -/
theorem turn_pair (w : E) (u : Dir E) : ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ p * ‖w‖ ^ 2 = ‖w‖ ^ 2 - ⟪(u : E), w⟫ ^ 2 ∧
    1 - (⟪(u : E), (KK w u : E)⟫ + ⟪(u : E), (KK (-w) u : E)⟫) / 2 =
      p * (cosh ‖w‖ - 1) * cosh ‖w‖ / (1 + p * sinh ‖w‖ ^ 2) := by
  rcases eq_or_ne w 0 with rfl | hw
  · exact ⟨0, le_rfl, zero_le_one, by simp, by simp [KK_zero]⟩
  obtain ⟨e1, e2⟩ := polar hw
  obtain ⟨e, he⟩ : ∃ e, e = ‖w‖⁻¹ • w := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = ‖w‖ := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = ⟪(u : E), e⟫ := ⟨_, rfl⟩
  have uw : ⟪(u : E), w⟫ = δ * q := by rw [hq, hδ, he, real_inner_smul_right, mul_inv_cancel_left₀ (norm_ne_zero_iff.2 hw)]
  have q1 : q ^ 2 ≤ 1 := by
    have := abs_real_inner_le_norm (u : E) e
    rw [Sampler.norm_dir, he, e1, ← he, ← hq] at this
    rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (by linarith)
  have val : ∀ (w' : E) (q' : ℝ), ‖w'‖ = δ → ⟪(u : E), ‖w'‖⁻¹ • w'⟫ = q' →
      ⟪(u : E), (KK w' u : E)⟫ = (cosh δ + q' * sinh δ)⁻¹ * (1 + (sinh δ + (cosh δ - 1) * q') * q') := fun w' q' h1 h2 => by
    change ⟪(u : E), kick ‖w'‖ (‖w'‖⁻¹ • w') (u : E)⟫ = _
    rw [kick, Z, h2, real_inner_smul_right, inner_add_right, real_inner_smul_right, h2, h1, real_inner_self_eq_norm_sq, Sampler.norm_dir,
      one_pow]
  have n1 := (ZK_pos w u).ne'
  have n2 := (ZK_pos (-w) u).ne'
  rw [ZK, Z, ← he, ← hq, ← hδ] at n1
  rw [ZK, Z, norm_neg, smul_neg, inner_neg_right, ← he, ← hq, ← hδ, neg_mul, ← sub_eq_add_neg] at n2
  refine ⟨1 - q ^ 2, by linarith, by nlinarith [sq_nonneg q], by rw [uw, ← hδ]; ring, ?_⟩
  have den : 1 + (1 - q ^ 2) * sinh δ ^ 2 = (cosh δ + q * sinh δ) * (cosh δ - q * sinh δ) := by
    linear_combination -cosh_sq δ
  rw [val w q hδ.symm (by rw [hq, he]), val (-w) (-q) (by rw [norm_neg, hδ]) (by rw [norm_neg, smul_neg, inner_neg_right, hq, he]), ← hδ, den]
  simp only [neg_mul, ← sub_eq_add_neg]
  field_simp
  ring

/-! ### The mean of one turn -/

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem integrable_turn {c : ℝ} (a : E) (u : Dir E) : Integrable (fun ζ : E => ⟪a, (KK (c • ζ) u : E)⟫) (stdGaussian E) := by
  have m1 : Measurable fun ζ : E => ((c • ζ, u) : E × Dir E) := by fun_prop
  have m2 : Measurable fun ζ : E => KK (c • ζ) u := by
    have h := (measurable_KK (E := E)).comp m1
    simpa only [Function.comp_def] using h
  have m : Measurable fun ζ : E => (KK (c • ζ) u : E) := m2.subtypeVal
  refine (integrable_const ‖a‖).mono' (m.const_inner (c := a)).aestronglyMeasurable (.of_forall fun ζ => ?_)
  simpa [Sampler.norm_dir] using abs_real_inner_le_norm a (KK (c • ζ) u : E)

/-- An isometry moves the mean of a turn. -/
theorem mean_rot (g : E ≃ₗᵢ[ℝ] E) (c : ℝ) (a : E) (u : Dir E) :
    ∫ ζ, ⟪g a, (KK (c • ζ) (Existence.rotD g u) : E)⟫ ∂stdGaussian E = ∫ ζ, ⟪a, (KK (c • ζ) u : E)⟫ ∂stdGaussian E := by
  have mp : MeasurePreserving g (stdGaussian E) (stdGaussian E) := ⟨g.continuous.measurable, stdGaussian_map g⟩
  rw [← mp.integral_comp g.toHomeomorph.measurableEmbedding]
  refine integral_congr_ae (.of_forall fun ζ => ?_)
  simp only [← map_smul, Existence.KK_rot]
  exact g.inner_map_map _ _

/-- The mean of a noisy turn is a multiple of the old direction, and the factor is the same for every direction. -/
theorem mean_turn (c : ℝ) : ∃ ρ : ℝ, ∀ (u : Dir E) (a : E), ∫ ζ, ⟪a, (KK (c • ζ) u : E)⟫ ∂stdGaussian E = ρ * ⟪a, (u : E)⟫ := by
  rcases isEmpty_or_nonempty (Dir E) with h | ⟨⟨u₀⟩⟩
  · exact ⟨0, fun u => h.elim u⟩
  refine ⟨∫ ζ, ⟪(u₀ : E), (KK (c • ζ) u₀ : E)⟫ ∂stdGaussian E, fun u a => ?_⟩
  obtain ⟨g, hg, -⟩ := TextNoiseSym.exists_refl (a := (u₀ : E)) (b := (u : E)) (by rw [Sampler.norm_dir, Sampler.norm_dir])
  have e1 : ∫ ζ, ⟪(u : E), (KK (c • ζ) u : E)⟫ ∂stdGaussian E = ∫ ζ, ⟪(u₀ : E), (KK (c • ζ) u₀ : E)⟫ ∂stdGaussian E := by
    have := mean_rot g c (u₀ : E) u₀
    rwa [hg, show Existence.rotD g u₀ = u from Subtype.ext hg] at this
  -- the part of `a` orthogonal to `u`
  obtain ⟨b, hb⟩ : ∃ b : E, b = a - ⟪a, (u : E)⟫ • (u : E) := ⟨_, rfl⟩
  have bu : ⟪b, (u : E)⟫ = 0 := by
    rw [hb, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, Sampler.norm_dir]; ring
  have e2 : ∫ ζ, ⟪b, (KK (c • ζ) u : E)⟫ ∂stdGaussian E = 0 := by
    obtain ⟨g, g1, g2⟩ := TextNoiseSym.exists_refl (a := b) (b := -b) (norm_neg b).symm
    have gu : g (u : E) = u := g2 _ (by rw [sub_neg_eq_add, inner_add_right, real_inner_comm, bu, add_zero])
    have := mean_rot g c b u
    rw [g1, show Existence.rotD g u = u from Subtype.ext gu] at this
    simp only [inner_neg_left, MeasureTheory.integral_neg] at this
    linarith
  have e3 : ∀ ζ : E, ⟪a, (KK (c • ζ) u : E)⟫ = ⟪b, (KK (c • ζ) u : E)⟫ + ⟪a, (u : E)⟫ * ⟪(u : E), (KK (c • ζ) u : E)⟫ := fun ζ => by
    rw [hb, inner_sub_left, real_inner_smul_left]; ring
  simp only [e3]
  rw [integral_add (integrable_turn b u) ((integrable_turn _ u).const_mul _), e2, integral_const_mul, e1]; ring

/-- The factor of one turn lies between zero and one, and it is `1 - c² (D-1)/2` up to `c⁴ D (D+2)`. -/
theorem factor {c ρ : ℝ} (u : Dir E) (hρ : ∫ ζ, ⟪(u : E), (KK (c • ζ) u : E)⟫ ∂stdGaussian E = ρ) :
    0 ≤ ρ ∧ ρ ≤ 1 ∧ |1 - ρ - c ^ 2 * (dd - 1) / 2| ≤ c ^ 4 * (dd * (dd + 2)) := by
  have i1 := integrable_turn (c := c) (u : E) u
  have e2 : ∫ ζ, ⟪(u : E), (KK (-(c • ζ)) u : E)⟫ ∂stdGaussian E = ρ := by
    rw [← hρ, ← AvgGauss.integral_neg fun ζ => ⟪(u : E), (KK (c • ζ) u : E)⟫]; simp only [smul_neg]
  have i2 : Integrable (fun ζ : E => ⟪(u : E), (KK (-(c • ζ)) u : E)⟫) (stdGaussian E) := by
    simpa only [neg_smul] using integrable_turn (c := -c) (u : E) u
  have one : HasMean (fun _ : E => (1 : ℝ)) 1 := ⟨integrable_const _, by simp⟩
  have m1 : HasMean (fun ζ : E => 1 - (⟪(u : E), (KK (c • ζ) u : E)⟫ + ⟪(u : E), (KK (-(c • ζ)) u : E)⟫) / 2) (1 - ρ) :=
    (one.sub (((⟨i1, hρ⟩ : HasMean _ ρ).add ⟨i2, e2⟩).mul (1 / 2))).congr (fun ζ => by ring) (by ring)
  have m2 : HasMean (fun ζ : E => (‖c • ζ‖ ^ 2 - ⟪(u : E), c • ζ⟫ ^ 2) / 2) (c ^ 2 * (dd - 1) / 2) := by
    refine (((m_norm (E := E)).sub (m_pair (u : E) (u : E))).mul (c ^ 2 / 2)).congr (fun ζ => ?_) ?_
    · rw [norm_smul, mul_pow, norm_eq_abs, sq_abs, real_inner_smul_right]; ring
    · rw [real_inner_self_eq_norm_sq, Sampler.norm_dir]; ring
  have m4 := (m_norm4 (E := E)).mul (c ^ 4)
  have b1 := integral_mono (integrable_const (0 : ℝ)) m1.int fun ζ => by
    obtain ⟨p, p0, p1, -, e⟩ := turn_pair (c • ζ) u
    have := one_le_cosh ‖c • ζ‖
    simp only [e]
    exact div_nonneg (mul_nonneg (mul_nonneg p0 (by linarith)) (by linarith)) (by positivity)
  have b2 := integral_mono m1.int (integrable_const (1 : ℝ)) fun ζ => by
    obtain ⟨p, p0, p1, -, e⟩ := turn_pair (c • ζ) u
    have := one_le_cosh ‖c • ζ‖
    simp only [e]
    rw [div_le_one (by positivity)]; nlinarith [cosh_sq ‖c • ζ‖]
  rw [m1.eq] at b1 b2
  simp only [integral_const, probReal_univ, one_smul] at b1 b2
  refine ⟨by linarith, by linarith, ?_⟩
  rw [← m4.eq, ← (m1.sub m2).eq]
  refine (abs_integral_le_integral_abs).trans (integral_mono (m1.sub m2).int.abs m4.int fun ζ => ?_)
  obtain ⟨p, p0, p1, e1, e⟩ := turn_pair (c • ζ) u
  have S := scalar (norm_nonneg (c • ζ)) p0 p1
  rw [← e, e1] at S
  refine S.trans (le_of_eq ?_)
  rw [norm_smul, mul_pow, norm_eq_abs, show |c| ^ 4 = c ^ 4 from Even.pow_abs (by decide) c]

/-! ### Many turns -/

theorem measurable_ray (c : ℝ) : ∀ n : ℕ, Measurable fun q : Dir E × (Fin n → E) => ray c n q.1 q.2
  | 0 => measurable_fst
  | n + 1 => by
    have m1 : Measurable fun q : Dir E × (Fin (n + 1) → E) => ((c • q.2 0, q.1) : E × Dir E) := by fun_prop
    have m2 : Measurable fun q : Dir E × (Fin (n + 1) → E) => KK (c • q.2 0) q.1 := by
      have h := (measurable_KK (E := E)).comp m1
      simpa only [Function.comp_def] using h
    have m3 : Measurable fun q : Dir E × (Fin (n + 1) → E) => Fin.tail q.2 := by unfold Fin.tail; fun_prop
    have h := (measurable_ray c n).comp (m2.prodMk m3)
    simpa only [Function.comp_def, ray] using h

/-- After `n` turns the mean component along `a` has been multiplied by `ρ^n`. -/
theorem mean_ray {c ρ : ℝ} (hρ : ∀ (u : Dir E) (a : E), ∫ ζ, ⟪a, (KK (c • ζ) u : E)⟫ ∂stdGaussian E = ρ * ⟪a, (u : E)⟫) (a : E) :
    ∀ (n : ℕ) (u : Dir E), ∫ ζ, ⟪a, (ray c n u ζ : E)⟫ ∂(Measure.pi fun _ : Fin n => stdGaussian E) = ρ ^ n * ⟪a, (u : E)⟫
  | 0, u => by simp [ray]
  | n + 1, u => by
    have m0 : Measurable fun ζ : Fin (n + 1) → E => ray c (n + 1) u ζ := by
      have h := (measurable_ray (E := E) c (n + 1)).comp (measurable_prodMk_left (x := u))
      simpa only [Function.comp_def] using h
    have m : Measurable fun ζ : Fin (n + 1) → E => (ray c (n + 1) u ζ : E) := m0.subtypeVal
    have i : Integrable (fun ζ : Fin (n + 1) → E => ⟪a, (ray c (n + 1) u ζ : E)⟫) (Measure.pi fun _ => stdGaussian E) := by
      refine (integrable_const ‖a‖).mono' (by fun_prop) (.of_forall fun ζ => ?_)
      simpa [Sampler.norm_dir] using abs_real_inner_le_norm a (ray c (n + 1) u ζ : E)
    rw [peel i]
    simp only [ray, Fin.cons_zero, Fin.tail_cons, mean_ray hρ a n]
    rw [integral_const_mul, hρ, pow_succ]; ring

/-- **The mean direction decays exactly geometrically.** For all `D ≥ 2`, `h` and `σ` there is a factor `ρ` between zero and one such that, for every
first direction `u` and every vector `a`, the mean of `a · u_n` after `n` noisy turns without a score is `ρ^n a · u`. With `γ = σ² h/2` the factor is
`1 - (D/(D-1)) γ h` up to `32 (h σ)⁴`. -/
theorem geometric (hD : 2 ≤ Module.finrank ℝ E) (h σ : ℝ) : ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ ≤ 1 ∧
    |1 - ρ - dd / (dd - 1) * (σ ^ 2 * h / 2) * h| ≤ 32 * (h * σ) ^ 4 ∧
    ∀ (n : ℕ) (u : Dir E) (a : E),
      ∫ ζ, ⟪a, (ray (arc E h σ) n u ζ : E)⟫ ∂(Measure.pi fun _ : Fin n => stdGaussian E) = ρ ^ n * ⟪a, (u : E)⟫ := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨u⟩ := SphereMoments.dir_nonempty (E := E)
  obtain ⟨ρ, hρ⟩ := mean_turn (E := E) (arc E h σ)
  have h1 : ∫ ζ, ⟪(u : E), (KK (arc E h σ • ζ) u : E)⟫ ∂stdGaussian E = ρ := by
    rw [hρ, real_inner_self_eq_norm_sq, Sampler.norm_dir]; ring
  have F := factor u h1
  have D2 : (2 : ℝ) ≤ dd := by exact_mod_cast hD
  have n0 : dd - 1 ≠ 0 := by linarith
  have c2 : arc E h σ ^ 2 = (dd / (dd - 1)) ^ 2 * (h * σ) ^ 2 / dd := by
    rw [arc, mul_pow, div_pow, mul_pow, sq_sqrt (by linarith)]; ring
  obtain ⟨r0, r1, F⟩ := factor u h1
  refine ⟨ρ, r0, r1, ?_, fun n u a => mean_ray hρ a n u⟩
  have q0 : 0 ≤ dd / (dd - 1) := div_nonneg (by linarith) (by linarith)
  have q2 : dd / (dd - 1) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have e1 : arc E h σ ^ 2 * (dd - 1) / 2 = dd / (dd - 1) * (σ ^ 2 * h / 2) * h := by rw [c2]; field_simp
  have e2 : arc E h σ ^ 4 * (dd * (dd + 2)) = (dd / (dd - 1)) ^ 4 * ((dd + 2) / dd) * (h * σ) ^ 4 := by
    rw [show arc E h σ ^ 4 = (arc E h σ ^ 2) ^ 2 by ring, c2]; field_simp
  rw [e1, e2] at F
  refine F.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have q3 : (dd + 2) / dd ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  calc (dd / (dd - 1)) ^ 4 * ((dd + 2) / dd) ≤ 2 ^ 4 * 2 := by gcongr
    _ = 32 := by norm_num

/-- **The mean cosine decays like `exp(-(D/(D-1)) γ t)` for small kicks.** For `D ≥ 2`, `γ = σ² h/2` and `t = n h`, the mean cosine of the angle between
the first velocity and the velocity after `n` noisy turns without a score is `exp(-(D/(D-1)) γ t)` up to `66 γ t (h σ)²`. -/
theorem cosine_rate (hD : 2 ≤ Module.finrank ℝ E) (h σ : ℝ) (n : ℕ) (u : Dir E) :
    |∫ ζ, cos (InnerProductGeometry.angle (u : E) (ray (arc E h σ) n u ζ : E)) ∂(Measure.pi fun _ : Fin n => stdGaussian E) -
      exp (-(dd / (dd - 1) * (σ ^ 2 * h / 2) * (n * h)))| ≤ 66 * ((σ ^ 2 * h / 2) * (n * h)) * (h * σ) ^ 2 := by
  obtain ⟨ρ, r0, r1, F, G⟩ := geometric hD h σ
  have D2 : (2 : ℝ) ≤ dd := by exact_mod_cast hD
  have ca : ∀ ζ : Fin n → E, cos (InnerProductGeometry.angle (u : E) (ray (arc E h σ) n u ζ : E)) = ⟪(u : E), (ray (arc E h σ) n u ζ : E)⟫ :=
    fun ζ => by rw [InnerProductGeometry.cos_angle, Sampler.norm_dir, Sampler.norm_dir, mul_one, div_one]
  simp only [ca]
  rw [G, real_inner_self_eq_norm_sq, Sampler.norm_dir, one_pow, mul_one]
  obtain ⟨y, hy⟩ : ∃ y, y = dd / (dd - 1) * (σ ^ 2 * h / 2) * h := ⟨_, rfl⟩
  have q0 : 0 ≤ dd / (dd - 1) := div_nonneg (by linarith) (by linarith)
  have q2 : dd / (dd - 1) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have y0 : 0 ≤ y := by rw [hy, show dd / (dd - 1) * (σ ^ 2 * h / 2) * h = dd / (dd - 1) * ((h * σ) ^ 2 / 2) by ring]; positivity
  have y1 : y ≤ (h * σ) ^ 2 := by
    rw [hy, show dd / (dd - 1) * (σ ^ 2 * h / 2) * h = dd / (dd - 1) * ((h * σ) ^ 2 / 2) by ring]
    nlinarith [sq_nonneg (h * σ)]
  have ey : exp (-(dd / (dd - 1) * (σ ^ 2 * h / 2) * (n * h))) = exp (-y) ^ n := by rw [← exp_natCast_mul, hy]; ring_nf
  have t1 : |exp (-y) - (1 - y)| ≤ (h * σ) ^ 4 := by
    have a : exp (-y) - (1 - y) ≤ y ^ 2 := by
      rcases le_total y 1 with k | k
      · have := (abs_le.1 (abs_exp_sub_one_sub_id_le (x := -y) (by rw [abs_neg, abs_of_nonneg y0]; exact k))).2
        nlinarith
      · nlinarith [exp_le_one_iff.2 (neg_nonpos.2 y0)]
    rw [abs_of_nonneg (by linarith [add_one_le_exp (-y)])]
    calc _ ≤ y ^ 2 := a
      _ ≤ ((h * σ) ^ 2) ^ 2 := by gcongr
      _ = _ := by ring
  have t2 : |ρ - exp (-y)| ≤ 33 * (h * σ) ^ 4 := by
    rw [← hy] at F
    have := abs_sub_le ρ (1 - y) (exp (-y))
    rw [abs_sub_comm (1 - y)] at this
    have F' : |ρ - (1 - y)| ≤ 32 * (h * σ) ^ 4 := by rw [abs_sub_comm]; convert F using 2; ring
    linarith
  rw [ey]
  have mx : max |ρ| |exp (-y)| ^ (n - 1) ≤ 1 := by
    refine pow_le_one₀ (by positivity) (max_le ?_ ?_)
    · rwa [abs_of_nonneg r0]
    · rw [abs_of_pos (exp_pos _)]; exact exp_le_one_iff.2 (neg_nonpos.2 y0)
  calc |ρ ^ n - exp (-y) ^ n| ≤ |ρ - exp (-y)| * n * max |ρ| |exp (-y)| ^ (n - 1) := abs_pow_sub_pow_le _ _ _
    _ ≤ 33 * (h * σ) ^ 4 * n * 1 := by gcongr
    _ = _ := by ring

/-- **The printed law of the constant-speed cosine.** The mean cosine is `exp(-γ t)` up to `γ t (1/(D-1) + 66 (h σ)²)`. So at a fixed noise time `γ t` the
printed law is the limit of small kicks in high dimension. -/
theorem cosine_limit (hD : 2 ≤ Module.finrank ℝ E) (h σ : ℝ) (n : ℕ) (u : Dir E) :
    |∫ ζ, cos (InnerProductGeometry.angle (u : E) (ray (arc E h σ) n u ζ : E)) ∂(Measure.pi fun _ : Fin n => stdGaussian E) -
      exp (-((σ ^ 2 * h / 2) * (n * h)))| ≤ (σ ^ 2 * h / 2) * (n * h) * (1 / (dd - 1) + 66 * (h * σ) ^ 2) := by
  have D2 : (2 : ℝ) ≤ dd := by exact_mod_cast hD
  obtain ⟨s, hs⟩ : ∃ s, s = (σ ^ 2 * h / 2) * (n * h) := ⟨_, rfl⟩
  have s0 : 0 ≤ s := by rw [hs, show (σ ^ 2 * h / 2) * (n * h) = n * (h * σ) ^ 2 / 2 by ring]; positivity
  have H := cosine_rate hD h σ n u
  rw [show dd / (dd - 1) * (σ ^ 2 * h / 2) * (n * h) = s + s * (1 / (dd - 1)) by
    rw [hs]; field_simp [show dd - 1 ≠ 0 by linarith]; ring] at H
  rw [← hs] at H ⊢
  have z0 : 0 ≤ s * (1 / (dd - 1)) := mul_nonneg s0 (one_div_nonneg.2 (by linarith))
  have k : |exp (-(s + s * (1 / (dd - 1)))) - exp (-s)| ≤ s * (1 / (dd - 1)) := by
    rw [neg_add, exp_add, abs_sub_comm, ← mul_one_sub, abs_of_nonneg (mul_nonneg (exp_pos _).le (sub_nonneg.2 (exp_le_one_iff.2 (by linarith))))]
    have a := exp_le_one_iff.2 (neg_nonpos.2 s0)
    have b := add_one_le_exp (-(s * (1 / (dd - 1))))
    have c := exp_le_one_iff.2 (neg_nonpos.2 z0)
    nlinarith [exp_pos (-s)]
  refine (abs_sub_le _ _ _).trans ((add_le_add H k).trans (le_of_eq ?_))
  ring

/-- The conditions hold in the plane. -/
example (h σ : ℝ) (n : ℕ) (u : Dir (EuclideanSpace ℝ (Fin 2))) := cosine_limit (by simp) h σ n u

end RTS.FreeParticleRay
