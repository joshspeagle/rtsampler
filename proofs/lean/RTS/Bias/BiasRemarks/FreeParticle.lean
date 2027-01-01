import RTS.Bias.BiasRemarks.NoisyHmcEnergy

/-!
# The free particle under noisy kicks: unconstrained momentum (paper: Section 2.2 and the caption of `fig:mechanism`)

Without a score, `n` steps of the size `h` add the kicks `h σ ζ` to the momentum `v₀` with `|v₀|² = D`. Let `γ = σ² h/2` and `t = n h`.

* `energy`: the mean of `|v_t|²/D` is `1 + 2 γ t`. This is exact for independent errors with one common law that has
  the mean zero and the covariance `I`.
* `projection`: the mean of `v₀ · v_t` stays `|v₀|²`, for the same errors.
* `cosine`: for normal errors the cosine of the angle between `v₀` and `v_t` differs from `(1 + 2 γ t)^{-1/2}` by at most `3/√D` in root
  mean square, for every number of kicks. The printed law of the cosine is therefore the limit `D → ∞`.

The ray tracer is in `FreeParticleRay`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace

namespace RTS.FreeParticle

open AvgMean Reference

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "dd" => (Module.finrank ℝ E : ℝ)

/-- The momentum `v + ∑ c ζ_i` after `n` kicks of a free particle. In HMC `c = h σ`. -/
noncomputable def hmc {n : ℕ} (c : ℝ) (v : E) (ζ : Fin n → E) : E := v + ∑ i, c • ζ i

theorem hmc_cons {n : ℕ} (c : ℝ) (v z : E) (ζ : Fin n → E) :
    hmc c v (Fin.cons z ζ : Fin (n + 1) → E) = hmc c (v + c • z) ζ := by
  simp [hmc, Fin.sum_univ_succ, add_assoc]

/-- The first of `n + 1` independent draws can be averaged last. -/
theorem peel {F : Type*} [MeasurableSpace F] {n : ℕ} {ν : Measure F} [IsProbabilityMeasure ν] {f : (Fin (n + 1) → F) → ℝ}
    (hf : Integrable f (Measure.pi fun _ => ν)) :
    ∫ ζ, f ζ ∂(Measure.pi fun _ => ν) = ∫ z, ∫ ζ, f (Fin.cons z ζ) ∂(Measure.pi fun _ : Fin n => ν) ∂ν := by
  have mp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) 0).symm
  refine (mp.integral_comp' f).symm.trans ((integral_prod _ ((mp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hf)).trans ?_)
  simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

section general

variable {ν : Measure E} [IsProbabilityMeasure ν]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem memLp_hmc {n : ℕ} (m2 : MemLp id 2 ν) (c : ℝ) (v : E) :
    MemLp (fun ζ : Fin n → E => hmc c v ζ) 2 (Measure.pi fun _ => ν) := by
  refine (memLp_const v).add (memLp_finsetSum _ fun i _ => MemLp.const_smul ?_ c)
  exact m2.comp_measurePreserving (measurePreserving_eval (fun _ => ν) i)

omit [BorelSpace E] in
/-- **The energy grows linearly.** Let the errors be independent with mean zero and `E |ζ|² = D`, which holds for the covariance `I`. After
`n` kicks `h σ ζ` the mean of `|v_t|²/D` is exactly `1 + 2 γ t` with `γ = σ² h/2` and `t = n h`, if `|v₀|² = D`. -/
theorem energy (m2 : MemLp id 2 ν) (m0 : ∫ z, z ∂ν = 0) (mD : ∫ z, ‖z‖ ^ 2 ∂ν = dd) (hD : 0 < Module.finrank ℝ E)
    (h σ : ℝ) {v : E} (hv : ‖v‖ ^ 2 = dd) (n : ℕ) :
    (∫ ζ, ‖hmc (h * σ) v ζ‖ ^ 2 ∂(Measure.pi fun _ : Fin n => ν)) / dd = 1 + 2 * (σ ^ 2 * h / 2) * (n * h) := by
  have i1 : Integrable (fun z : E => z) ν := m2.integrable (by norm_num)
  have i2 : Integrable (fun z : E => ‖z‖ ^ 2) ν := by simpa using! m2.integrable_norm_pow (by norm_num)
  have key : ∀ (n : ℕ) (c : ℝ) (v : E), ∫ ζ, ‖hmc c v ζ‖ ^ 2 ∂(Measure.pi fun _ : Fin n => ν) =
      ‖v‖ ^ 2 + n * (c ^ 2 * dd) := fun n c => by
    induction n with
    | zero => intro v; simp [hmc]
    | succ n ih =>
      intro v
      have e : ∀ z, ‖v + c • z‖ ^ 2 + n * (c ^ 2 * dd) =
          (‖v‖ ^ 2 + n * (c ^ 2 * dd)) + (2 * c * ⟪v, z⟫ + c ^ 2 * ‖z‖ ^ 2) := fun z => by
        rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, norm_eq_abs, sq_abs]; ring
      have j1 : Integrable (fun z => 2 * c * ⟪v, z⟫) ν := (i1.const_inner v).const_mul _
      have j2 : Integrable (fun z : E => c ^ 2 * ‖z‖ ^ 2) ν := i2.const_mul _
      rw [peel (by simpa using (memLp_hmc m2 c v).integrable_norm_pow (by norm_num))]
      simp only [hmc_cons, ih, e]
      refine (integral_add (integrable_const _) (j1.add j2)).trans ?_
      rw [show ∫ z, ((fun z => 2 * c * ⟪v, z⟫) + fun z : E => c ^ 2 * ‖z‖ ^ 2) z ∂ν = _ from integral_add j1 j2, integral_const_mul,
        integral_const_mul, integral_inner i1, m0, mD]
      simp only [integral_const, probReal_univ, one_smul, inner_zero_right, Nat.cast_add, Nat.cast_one]
      ring
  have hD' : dd ≠ 0 := by exact_mod_cast hD.ne'
  rw [key, hv]
  field_simp

/-- **The projection on the first momentum stays fixed in the mean**, for independent errors with mean zero. -/
theorem projection (m2 : MemLp id 2 ν) (m0 : ∫ z, z ∂ν = 0) (c : ℝ) (v : E) (n : ℕ) :
    ∫ ζ, ⟪v, hmc c v ζ⟫ ∂(Measure.pi fun _ : Fin n => ν) = ‖v‖ ^ 2 := by
  have i1 : Integrable (fun z : E => z) ν := m2.integrable (by norm_num)
  have ev : ∀ i : Fin n, ∫ ζ, ζ i ∂(Measure.pi fun _ : Fin n => ν) = 0 := fun i => by
    rw [← m0]; exact integral_comp_eval (μ := fun _ : Fin n => ν) (f := fun z : E => z) aestronglyMeasurable_id
  have ie : ∀ i : Fin n, Integrable (fun ζ : Fin n → E => c • ζ i) (Measure.pi fun _ => ν) := fun i =>
    ((measurePreserving_eval (fun _ => ν) i).integrable_comp_of_integrable i1).smul c
  rw [integral_inner ((memLp_hmc m2 c v).integrable (by norm_num))]
  simp only [hmc]
  rw [integral_add (integrable_const v) (integrable_finsetSum _ fun i _ => ie i), integral_finsetSum _ fun i _ => ie i]
  simp [integral_smul, ev]

end general

/-! ### The cosine -/

/-- The cosine for one normal kick `s ζ`. -/
theorem cosine_one (hD : 0 < Module.finrank ℝ E) {v : E} (hv : ‖v‖ ^ 2 = dd) (s : ℝ) :
    ∫ ζ, (cos (InnerProductGeometry.angle v (v + s • ζ)) - 1 / √(1 + s ^ 2)) ^ 2 ∂stdGaussian E ≤ 9 / dd := by
  obtain ⟨D, hDd⟩ : ∃ D : ℝ, D = dd := ⟨_, rfl⟩
  have D0 : 0 < D := by rw [hDd]; exact_mod_cast hD
  rw [← hDd] at hv ⊢
  obtain ⟨R, hR⟩ : ∃ R, R = √(1 + s ^ 2) := ⟨_, rfl⟩
  have R0 : 0 < R := by rw [hR]; positivity
  have R2 : R ^ 2 = 1 + s ^ 2 := by rw [hR, sq_sqrt (by positivity)]
  have N0 : 0 < ‖v‖ := by
    rcases (norm_nonneg v).eq_or_lt with e | e
    · rw [← e] at hv; norm_num at hv; linarith
    · exact e
  -- the squared length of the momentum, divided by `D`, minus its limit
  let Y : E → ℝ := fun ζ => 2 * s * (⟪v, ζ⟫ / D) + s ^ 2 * (‖ζ‖ ^ 2 / D - 1)
  have odd : HasMean (fun ζ : E => ⟪v, ζ⟫ * ‖ζ‖ ^ 2) 0 := by
    refine ⟨AvgGauss.integrable_poly (by fun_prop) (B := ‖v‖) (k := 3) fun ζ => ?_, ?_⟩
    · rw [abs_mul, abs_of_nonneg (sq_nonneg ‖ζ‖)]
      calc _ ≤ ‖v‖ * ‖ζ‖ * ‖ζ‖ ^ 2 := by gcongr; exact abs_real_inner_le_norm v ζ
        _ = ‖v‖ * ‖ζ‖ ^ 3 := by ring
        _ ≤ _ := by gcongr; linarith
    · have a := AvgGauss.integral_neg fun ζ : E => ⟪v, ζ⟫ * ‖ζ‖ ^ 2
      simp only [inner_neg_right, norm_neg, neg_mul, MeasureTheory.integral_neg] at a
      linarith
  have one : HasMean (fun _ : E => (1 : ℝ)) 1 := ⟨integrable_const _, by simp⟩
  have mY : HasMean (fun ζ => Y ζ ^ 2) ((4 * s ^ 2 + 2 * s ^ 4) / D) := by
    refine ((((m_pair v v).mul (4 * s ^ 2 / D ^ 2)).add ((odd.mul (1 / D)).sub (TextNoiseHmc.m_lin v) |>.mul (4 * s ^ 3 / D))).add
      ((((m_norm4 (E := E)).mul (1 / D ^ 2)).sub ((m_norm (E := E)).mul (2 / D))).add one |>.mul (s ^ 4))).congr (fun ζ => ?_) ?_
    · simp only [Y]; field_simp; ring
    · rw [real_inner_self_eq_norm_sq, hv, ← hDd]; field_simp; ring
  have mX : HasMean (fun ζ : E => (s * (⟪v, ζ⟫ / D)) ^ 2) (s ^ 2 / D) := by
    refine ((m_pair v v).mul (s ^ 2 / D ^ 2)).congr (fun ζ => by ring) ?_
    rw [real_inner_self_eq_norm_sq, hv]; field_simp
  have mB := ((mY.mul (3 / 2 / R ^ 2)).add (mX.mul 3)).mul (1 / R ^ 2)
  refine (integral_mono_of_nonneg (.of_forall fun ζ => sq_nonneg _) mB.int (.of_forall fun ζ => ?_)).trans (mB.eq.le.trans ?_)
  · simp only [← hR]
    obtain ⟨C, hC⟩ : ∃ C, C = cos (InnerProductGeometry.angle v (v + s • ζ)) := ⟨_, rfl⟩
    obtain ⟨r, hr⟩ : ∃ r, r = ‖v + s • ζ‖ / ‖v‖ := ⟨_, rfl⟩
    have r0 : 0 ≤ r := by rw [hr]; positivity
    have C1 : C ^ 2 ≤ 1 := by rw [hC]; exact cos_sq_le_one _
    -- the projection and the squared length
    have e1 : C * r = 1 + s * (⟪v, ζ⟫ / D) := by
      have a := InnerProductGeometry.cos_angle_mul_norm_mul_norm v (v + s • ζ)
      rw [← hC, inner_add_right, real_inner_self_eq_norm_sq, real_inner_smul_right] at a
      have : C * r = C * (‖v‖ * ‖v + s • ζ‖) / ‖v‖ ^ 2 := by rw [hr]; field_simp
      rw [this, a, hv]; field_simp
    have e2 : r ^ 2 = R ^ 2 + Y ζ := by
      rw [hr, div_pow, hv, norm_add_sq_real, hv, real_inner_smul_right, norm_smul, mul_pow, norm_eq_abs, sq_abs, R2]
      simp only [Y]; field_simp; ring
    rw [← hC]
    generalize s * (⟪v, ζ⟫ / D) = X at e1 ⊢
    generalize Y ζ = y at e2 ⊢
    have b : (C * (R - r)) ^ 2 * R ^ 2 ≤ y ^ 2 := by
      have e3 : y = (r - R) * (r + R) := by linear_combination -e2
      rw [e3, mul_pow, mul_pow]
      have : R ^ 2 ≤ (r + R) ^ 2 := by gcongr; linarith
      have : C ^ 2 * (R - r) ^ 2 ≤ (r - R) ^ 2 := by
        rw [show (r - R) ^ 2 = (R - r) ^ 2 by ring]; exact mul_le_of_le_one_left (sq_nonneg _) C1
      gcongr
    have e4 : (C - 1 / R) ^ 2 = 1 / R ^ 2 * (C * (R - r) + X) ^ 2 := by
      have : C - 1 / R = 1 / R * (C * (R - r) + X) := by field_simp; linear_combination e1
      rw [this, mul_pow, div_pow, one_pow]
    rw [e4]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have b' : (C * (R - r)) ^ 2 ≤ y ^ 2 / R ^ 2 := by rwa [le_div_iff₀ (by positivity)]
    rw [show 3 / 2 / R ^ 2 * y ^ 2 = 3 / 2 * (y ^ 2 / R ^ 2) by ring]
    nlinarith [sq_nonneg (C * (R - r) - 2 * X)]
  · rw [R2, show 1 / (1 + s ^ 2) * (3 / 2 / (1 + s ^ 2) * ((4 * s ^ 2 + 2 * s ^ 4) / D) + 3 * (s ^ 2 / D)) =
      (3 / 2 * (4 * s ^ 2 + 2 * s ^ 4) + 3 * s ^ 2 * (1 + s ^ 2)) / (1 + s ^ 2) ^ 2 / D by field_simp]
    refine div_le_div_of_nonneg_right ?_ D0.le
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg s, sq_nonneg (s ^ 2)]

/-- **The cosine decays like `(1 + 2 γ t)^{-1/2}` in high dimension.** For normal errors, `|v₀|² = D` and every number `n` of kicks `h σ ζ` the
mean square of the difference between the cosine of the angle from `v₀` to `v_t` and `(1 + 2 γ t)^{-1/2}` is at most `9/D`, where `γ = σ² h/2` and
`t = n h`. In particular the cosine converges in probability as `D → ∞`, uniformly in the kicks. -/
theorem cosine (hD : 0 < Module.finrank ℝ E) (h σ : ℝ) {v : E} (hv : ‖v‖ ^ 2 = dd) (n : ℕ) :
    ∫ ζ, (cos (InnerProductGeometry.angle v (hmc (h * σ) v ζ)) - 1 / √(1 + 2 * (σ ^ 2 * h / 2) * (n * h))) ^ 2
      ∂(Measure.pi fun _ : Fin n => stdGaussian E) ≤ 9 / dd := by
  have hs : √(n * (h * σ) ^ 2) ^ 2 = n * (h * σ) ^ 2 := sq_sqrt (by positivity)
  have g := gauss_sum (E := E) (fun _ : Fin n => h * σ) (c := √(n * (h * σ) ^ 2)) (by rw [hs]; simp)
  have mc : Measurable fun x : E => (cos (InnerProductGeometry.angle v (v + x)) - 1 / √(1 + 2 * (σ ^ 2 * h / 2) * (n * h))) ^ 2 := by
    unfold InnerProductGeometry.angle; fun_prop
  have key := cosine_one hD hv √(n * (h * σ) ^ 2)
  rw [hs, show n * (h * σ) ^ 2 = 2 * (σ ^ 2 * h / 2) * (n * h) by ring] at key
  have e := integral_map (μ := Measure.pi fun _ : Fin n => stdGaussian E) (φ := fun ζ => ∑ i, (h * σ) • ζ i)
    (Measurable.aemeasurable (by fun_prop))
    mc.aestronglyMeasurable
  rw [g, gauss, integral_map (by fun_prop) mc.aestronglyMeasurable] at e
  rw [show n * (h * σ) ^ 2 = 2 * (σ ^ 2 * h / 2) * (n * h) by ring] at e
  simp only [hmc]
  exact e.symm.le.trans key

/-- The conditions hold for standard normal errors in the plane and the first momentum `(√2, 0)`. -/
example (h σ : ℝ) (n : ℕ) := cosine (E := EuclideanSpace ℝ (Fin 2)) (by simp) h σ (v := EuclideanSpace.single 0 √2) (by simp) n

end RTS.FreeParticle
