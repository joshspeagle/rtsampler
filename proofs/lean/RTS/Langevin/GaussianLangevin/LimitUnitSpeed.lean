import RTS.Concentration.Coordinates.LimitChainLinear

/-!
# Unit speed in the limit chain (paper: the text after `e:limitchain`)

The coefficients `λ` and `β` of the limit chain satisfy `λ² - 2 λ β q + β² (R + σ²) = 1` for all values of the midpoint scalars
`(R, q)`. So the kick keeps `E v² = 1` when `E y² = R` and `E y v = q`.
-/

open Real MeasureTheory ProbabilityTheory

namespace RTS.LimitSpeed

theorem unit_speed {h δ q V : ℝ} (hh : h ≠ 0) (hδ : δ ≠ 0) (hV : δ ^ 2 = h ^ 2 * V) {Z : ℝ}
    (eZ : Z = cosh δ - h * q / δ * sinh δ) (hZ : Z ≠ 0) :
    (1 / Z) ^ 2 - 2 * (1 / Z) * (h / (δ * Z) * (sinh δ - h * q / δ * (cosh δ - 1))) * q +
      (h / (δ * Z) * (sinh δ - h * q / δ * (cosh δ - 1))) ^ 2 * V = 1 := by
  obtain ⟨a, ha⟩ : ∃ a, a = h * q / δ := ⟨_, rfl⟩
  have eq : q = a * δ / h := by rw [ha]; field_simp
  have eV : V = δ ^ 2 / h ^ 2 := by rw [hV]; field_simp
  rw [← ha] at eZ ⊢
  have cs := cosh_sq δ
  have e : (1 / Z) ^ 2 - 2 * (1 / Z) * (h / (δ * Z) * (sinh δ - a * (cosh δ - 1))) * q +
      (h / (δ * Z) * (sinh δ - a * (cosh δ - 1))) ^ 2 * V =
        (1 - 2 * a * (sinh δ - a * (cosh δ - 1)) + (sinh δ - a * (cosh δ - 1)) ^ 2) / Z ^ 2 := by
    rw [eq, eV]; field_simp
  rw [e, div_eq_one_iff_eq (pow_ne_zero 2 hZ), eZ]
  linear_combination -(1 - a ^ 2) * cs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Second moment of the velocity after the kick `v' = λ v + β (-y + σ ζ)`. -/
theorem second_moment {v y ζ : Ω → ℝ} (hv : MemLp v 2 P) (hy : MemLp y 2 P) (hz : MemLp ζ 2 P) {R q : ℝ}
    (vv : ∫ w, v w ^ 2 ∂P = 1) (yy : ∫ w, y w ^ 2 ∂P = R) (yv : ∫ w, y w * v w ∂P = q) (zz : ∫ w, ζ w ^ 2 ∂P = 1)
    (vz : ∫ w, v w * ζ w ∂P = 0) (yz : ∫ w, y w * ζ w ∂P = 0) (l b σ : ℝ) :
    ∫ w, (l * v w + b * (-y w + σ * ζ w)) ^ 2 ∂P = l ^ 2 - 2 * l * b * q + b ^ 2 * (R + σ ^ 2) := by
  have i1 := (hv.integrable_sq).const_mul (l ^ 2)
  have i2 := (hy.integrable_sq).const_mul (b ^ 2)
  have i3 := (hz.integrable_sq).const_mul (b ^ 2 * σ ^ 2)
  have i4 := (hy.integrable_mul hv).const_mul (-(2 * l * b))
  have i5 := (hv.integrable_mul hz).const_mul (2 * l * b * σ)
  have i6 := (hy.integrable_mul hz).const_mul (-(2 * b ^ 2 * σ))
  have e : ∀ w, (l * v w + b * (-y w + σ * ζ w)) ^ 2 = l ^ 2 * v w ^ 2 + (b ^ 2 * y w ^ 2 + (b ^ 2 * σ ^ 2 * ζ w ^ 2 +
      (-(2 * l * b) * (y w * v w) + (2 * l * b * σ * (v w * ζ w) + -(2 * b ^ 2 * σ) * (y w * ζ w))))) := fun w => by ring
  simp only [e]
  have s5 := integral_add i5 i6
  have s4 := integral_add i4 (i5.add i6)
  have s3 := integral_add i3 (i4.add (i5.add i6))
  have s2 := integral_add i2 (i3.add (i4.add (i5.add i6)))
  have s1 := integral_add i1 (i2.add (i3.add (i4.add (i5.add i6))))
  simp only [Pi.add_apply, Pi.mul_apply] at s1 s2 s3 s4 s5
  rw [s1, s2, s3, s4, s5]
  simp only [integral_const_mul, vv, yy, yv, zz, vz, yz]
  ring

/-- The kick of the limit chain keeps `E v² = 1` when the second moments of the midpoint are the scalars `(R, q)`. -/
theorem kick_keeps_speed {v y ζ : Ω → ℝ} (hv : MemLp v 2 P) (hy : MemLp y 2 P) (hz : MemLp ζ 2 P) {h δ σ R q : ℝ}
    (vv : ∫ w, v w ^ 2 ∂P = 1) (yy : ∫ w, y w ^ 2 ∂P = R) (yv : ∫ w, y w * v w ∂P = q) (zz : ∫ w, ζ w ^ 2 ∂P = 1)
    (vz : ∫ w, v w * ζ w ∂P = 0) (yz : ∫ w, y w * ζ w ∂P = 0) (hh : h ≠ 0) (hδ : δ ≠ 0) (hV : δ ^ 2 = h ^ 2 * (R + σ ^ 2)) {Z : ℝ}
    (eZ : Z = cosh δ - h * q / δ * sinh δ) (hZ : Z ≠ 0) :
    ∫ w, (1 / Z * v w + h / (δ * Z) * (sinh δ - h * q / δ * (cosh δ - 1)) * (-y w + σ * ζ w)) ^ 2 ∂P = 1 := by
  rw [second_moment hv hy hz vv yy yv zz vz yz, unit_speed hh hδ hV eZ hZ]

end RTS.LimitSpeed
