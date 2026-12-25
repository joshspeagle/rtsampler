import RTS.Collapse.LimitProcess.PhaseSpaceSchemes

/-!
# Two schemes with the same coefficients (tool for `thm:aniso`)

`cauchy2`: the averages after `n` steps of size `h` of one scheme and after `n'` steps of size `h'` of another scheme with the
same coefficients differ by at most `c L (√η(h) + √h + √η'(h') + √h' + √|n h - n' h'|)` for functions with Lipschitz constant `L`.
`Scheme.lip`: the averages are Lipschitz in the starting point up to `√η(h)`.
-/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped RealInnerProductSpace NNReal

set_option linter.unusedSectionVars false

namespace RTS.AnisoChains

open Sampler AnisoGenerator AnisoCompare AnisoEuler AnisoCauchy AnisoScheme

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {G : E × E → E →L[ℝ] E × E} {B : E × E → E × E} {Ω : Type*} [MeasurableSpace Ω]
  {ν : Measure Ω} [IsProbabilityMeasure ν] {ζ : Ω → E} {Φ : ℝ → Phase E → Ω → Phase E} {η : ℝ → ℝ}
  {g : HH E → E →L[ℝ] HH E} {b : HH E → HH E} {Λ : ℝ}

theorem Eu_op (mz : Measurable ζ) (law : ν.map ζ = stdGaussian E) (C : Coef g b Λ) (h : ℝ) {F : HH E → ℝ} {B₀ : ℝ}
    (hF : Bd F B₀) : Eu g b h F = Op ν (fun y ω => eul g b h y (ζ ω)) F := by
  funext y
  have hm : Measurable fun ω : E => F (eul g b h y ω) := hF.meas.comp ((C.meas_eul h).comp measurable_prodMk_left)
  unfold Eu Op
  rw [← law, integral_map mz.aemeasurable hm.aestronglyMeasurable]

theorem Eu_iter (mz : Measurable ζ) (law : ν.map ζ = stdGaussian E) (C : Coef g b Λ) (h : ℝ) {F : HH E → ℝ} {B₀ : ℝ}
    (hF : Bd F B₀) (n : ℕ) : (Eu g b h)^[n] F = (Op ν (fun y ω => eul g b h y (ζ ω)))^[n] F := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Eu_op mz law C h (Eu_bd C h hF n), ih]

/-- `n` steps of the scheme against `n` Euler steps. -/
theorem euler (S : Scheme ν ζ Φ G B η) (C : Coef g b Λ) {R : ℝ} (hgb : Agree G B R g b) :
    ∃ κ, 0 ≤ κ ∧ ∀ (h : ℝ), 0 < h → h ≤ 1 → ∀ (φ : Phase E → ℝ) (ψ : HH E → ℝ) (B₁ B₂ α β : ℝ), Bd φ B₁ → Bd ψ B₂ → 0 ≤ α →
      (∀ z : Phase E, ‖z.1‖ ≤ R → ∀ y, |φ z - ψ y| ≤ α * ‖em z - y‖ ^ 2 + β) → ∀ (n : ℕ) (z : Phase E), ‖z.1‖ + n * h ≤ R →
      ∀ y, |(Op ν (Φ h))^[n] φ z - (Eu g b h)^[n] ψ y| ≤
        α * (1 + κ * h) ^ n * (‖em z - y‖ ^ 2 + n * (κ * (h * η h))) + β := by
  obtain ⟨κ, κ0, hκ⟩ := S.one C hgb
  refine ⟨κ, κ0, fun h h0 h1 φ ψ B₁ B₂ α β hφ hψ α0 hd n z hz y => ?_⟩
  have η0 := S.eta h
  rw [Eu_iter S.mz S.law C h hψ]
  exact compare (S.meas h h0 h1) ((C.meas_eul h).comp (measurable_fst.prodMk (S.mz.comp measurable_snd))) hφ hψ
    (S := fun n => {z : Phase E | ‖z.1‖ + n * h ≤ R})
    (fun n z ω hz => by
      have h2 := S.move h z ω h0 h1
      simp only [Set.mem_setOf_eq] at hz ⊢
      push_cast at hz
      linarith)
    (V := fun z y => ‖em z - y‖ ^ 2) (fun _ _ => by positivity) (by positivity) (by positivity) α0
    (fun n z y hz => hκ h z y h0 h1 (by
      simp only [Set.mem_setOf_eq] at hz
      have : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * h := by positivity
      linarith))
    (fun z hz y => hd z (by simpa using hz) y) n z hz y

/-- Lipschitz functions of phase points with bounded position. -/
def LipOn (φ : Phase E → ℝ) (R L : ℝ) : Prop :=
  ∀ z z' : Phase E, ‖z.1‖ ≤ R → ‖z'.1‖ ≤ R → |φ z - φ z'| ≤ L * ‖em z - em z'‖

theorem em_inj : Function.Injective (em : Phase E → HH E) := fun z z' h => by
  have h1 : up z = up z' := J.injective h
  exact Prod.ext (congrArg (fun p : E × E => p.1) h1) (Subtype.ext (congrArg (fun p : E × E => p.2) h1))

/-- Extension of a Lipschitz function to the Euclidean product. -/
theorem exists_ext {φ : Phase E → ℝ} {B₀ R L : ℝ} (hφ : Bd φ B₀) (L0 : 0 ≤ L) (hL : LipOn φ R L) :
    ∃ ψ : HH E → ℝ, Bd ψ |B₀| ∧ (∀ x y, |ψ x - ψ y| ≤ L * ‖x - y‖) ∧ ∀ z : Phase E, ‖z.1‖ ≤ R → ψ (em z) = φ z := by
  have h1 : LipschitzOnWith (Real.toNNReal L) (Function.extend em φ 0) (em '' {z : Phase E | ‖z.1‖ ≤ R}) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩
    rw [em_inj.extend_apply, em_inj.extend_apply, Real.dist_eq, dist_eq_norm, Real.coe_toNNReal L L0]
    exact hL z z' hz hz'
  obtain ⟨f, hf, ef⟩ := h1.extend_real
  have h2 : LipschitzWith (Real.toNNReal L) fun y => max (min (f y) |B₀|) (-|B₀|) := (hf.min_const _).max_const _
  have b0 := abs_nonneg B₀
  refine ⟨_, ⟨h2.continuous.measurable, fun y => abs_le.mpr ⟨le_max_right _ _, max_le (min_le_right _ _) (by linarith)⟩⟩,
    fun x y => ?_, fun z hz => ?_⟩
  · have := h2.dist_le_mul x y
    rwa [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal L L0] at this
  · have e : f (em z) = φ z := by rw [← ef ⟨z, hz, rfl⟩, em_inj.extend_apply]
    have h3 := abs_le.mp ((hφ.bd z).trans (le_abs_self B₀))
    change max (min (f (em z)) |B₀|) (-|B₀|) = φ z
    rw [e, min_eq_left h3.2, max_eq_left h3.1]

/-- The scheme stays close to the Euler scheme for Lipschitz functions. -/
theorem near (S : Scheme ν ζ Φ G B η) (C : Coef g b Λ) {R T : ℝ} (T0 : 0 ≤ T) (hgb : Agree G B R g b) :
    ∃ c, 0 ≤ c ∧ ∀ (φ : Phase E → ℝ) (ψ : HH E → ℝ) (B₁ B₂ L : ℝ), Bd φ B₁ → Bd ψ B₂ → 0 ≤ L →
      (∀ x y, |ψ x - ψ y| ≤ L * ‖x - y‖) → (∀ z : Phase E, ‖z.1‖ ≤ R → ψ (em z) = φ z) →
      ∀ (h : ℝ) (n : ℕ), 0 < h → h ≤ 1 → n * h ≤ T → ∀ z : Phase E, ‖z.1‖ + T ≤ R →
        |(Op ν (Φ h))^[n] φ z - (Eu g b h)^[n] ψ (em z)| ≤ c * L * √(η h) := by
  obtain ⟨κ, κ0, hκ⟩ := euler S C hgb
  refine ⟨(1 + κ) * (1 + T) * exp (κ * T), by positivity, fun φ ψ B₁ B₂ L hφ hψ L0 hL he h n h0 h1 hn z hz => ?_⟩
  have η0 := S.eta h
  have key := lip_of_sq (L := L) (W := (1 + κ * h) ^ n * (n * (κ * (h * η h))))
    (Z := |(Op ν (Φ h))^[n] φ z - (Eu g b h)^[n] ψ (em z)|) L0 (by positivity) fun α β α0 hd => by
      have := hκ h h0 h1 φ ψ B₁ B₂ α β hφ hψ α0 (fun z hz y => by rw [← he z hz]; exact lip_ab hL hd _ _) n z (by linarith)
        (em z)
      rw [sub_self, norm_zero] at this
      linarith
  refine key.trans ?_
  have q1 : (1 + κ * h) ^ n ≤ exp (κ * T) := pow_le_exp (by positivity) (by gcongr)
  have q2 : 1 ≤ exp (κ * T) := one_le_exp (by positivity)
  have q3 : √((1 + κ * h) ^ n * (n * (κ * (h * η h)))) ≤ (1 + κ) * (1 + T) * exp (κ * T) * √(η h) := by
    refine sqrt_le_mul (by positivity) ?_
    calc _ ≤ exp (κ * T) * (n * (κ * (h * η h))) := by gcongr
      _ = exp (κ * T) * (κ * (n * h) * η h) := by ring
      _ ≤ exp (κ * T) * (κ * T * η h) := by gcongr
      _ ≤ exp (κ * T) * ((1 + κ) ^ 2 * (1 + T) ^ 2 * η h) := by
          gcongr
          · nlinarith
          · nlinarith
      _ ≤ exp (κ * T) * ((1 + κ) ^ 2 * (1 + T) ^ 2 * η h) * exp (κ * T) := le_mul_of_one_le_right (by positivity) q2
      _ = _ := by ring
  calc _ ≤ L * ((1 + κ) * (1 + T) * exp (κ * T) * √(η h)) := by gcongr
    _ = _ := by ring

variable {Ω' : Type*} [MeasurableSpace Ω'] {ν' : Measure Ω'} [IsProbabilityMeasure ν'] {ζ' : Ω' → E}
  {Φ' : ℝ → Phase E → Ω' → Phase E} {η' : ℝ → ℝ}

/-- **Two schemes with the same coefficients are close.** -/
theorem cauchy2 (S : Scheme ν ζ Φ G B η) (S' : Scheme ν' ζ' Φ' G B η') (hG : LocallyLipschitz G) (hB : LocallyLipschitz B)
    (R : ℝ) {T : ℝ} (T0 : 0 ≤ T) :
    ∃ c, 0 ≤ c ∧ ∀ (φ : Phase E → ℝ) (B₀ L : ℝ), Bd φ B₀ → 0 ≤ L → LipOn φ R L →
      ∀ (h h' : ℝ) (n n' : ℕ), 0 < h → h ≤ 1 → 0 < h' → h' ≤ 1 → n * h ≤ T → n' * h' ≤ T → ∀ z : Phase E, ‖z.1‖ + T ≤ R →
        |(Op ν (Φ h))^[n] φ z - (Op ν' (Φ' h'))^[n'] φ z| ≤
          c * L * (√(η h) + √h + (√(η' h') + √h') + √|n * h - n' * h'|) := by
  obtain ⟨g, b, Λ, C, hgb⟩ := exists_coef hG hB R
  obtain ⟨c₁, c10, h₁⟩ := near S C T0 hgb
  obtain ⟨c₂, c20, h₂⟩ := near S' C T0 hgb
  obtain ⟨c₃, c30, h₃⟩ := cauchy C T0
  refine ⟨c₁ + c₂ + c₃, by positivity, fun φ B₀ L hφ L0 hL h h' n n' h0 h1 h0' h1' hn hn' z hz => ?_⟩
  obtain ⟨ψ, hψ, Lψ, eψ⟩ := exists_ext hφ L0 hL
  have a1 := h₁ φ ψ _ _ L hφ hψ L0 Lψ eψ h n h0 h1 hn z hz
  have a2 := h₂ φ ψ _ _ L hφ hψ L0 Lψ eψ h' n' h0' h1' hn' z hz
  have a3 := h₃ ψ _ L hψ L0 Lψ h h' n n' h0 h1 h0' h1' hn hn' (em z)
  have tri : ∀ a b c d : ℝ, |a - d| ≤ |a - b| + |b - c| + |d - c| := fun a b c d => by
    have := abs_sub_le a b d
    have := abs_sub_le b c d
    rw [abs_sub_comm c d] at this
    linarith
  refine (tri _ _ _ _).trans ((add_le_add (add_le_add a1 a3) a2).trans ?_)
  have s1 := Real.sqrt_nonneg (η h)
  have s2 := Real.sqrt_nonneg h
  have s3 := Real.sqrt_nonneg (η' h')
  have s4 := Real.sqrt_nonneg h'
  have s5 := Real.sqrt_nonneg |(n : ℝ) * h - n' * h'|
  have t1 : 0 ≤ c₁ * L * (√h + (√(η' h') + √h') + √|(n : ℝ) * h - n' * h'|) := by positivity
  have t2 : 0 ≤ c₂ * L * (√(η h) + √h + √h' + √|(n : ℝ) * h - n' * h'|) := by positivity
  have t3 : 0 ≤ c₃ * L * (√(η h) + √(η' h')) := by positivity
  linarith

/-- The averages are Lipschitz in the starting point up to `√η(h)`. -/
theorem lip (S : Scheme ν ζ Φ G B η) (hG : LocallyLipschitz G) (hB : LocallyLipschitz B) (R : ℝ) {T : ℝ} (T0 : 0 ≤ T) :
    ∃ c, 0 ≤ c ∧ ∀ (φ : Phase E → ℝ) (B₀ L : ℝ), Bd φ B₀ → 0 ≤ L → LipOn φ R L → ∀ (h : ℝ) (n : ℕ), 0 < h → h ≤ 1 → n * h ≤ T →
      ∀ z z' : Phase E, ‖z.1‖ + T ≤ R → ‖z'.1‖ + T ≤ R →
        |(Op ν (Φ h))^[n] φ z - (Op ν (Φ h))^[n] φ z'| ≤ c * L * (‖em z - em z'‖ + √(η h)) := by
  obtain ⟨g, b, Λ, C, hgb⟩ := exists_coef hG hB R
  obtain ⟨c₁, c10, h₁⟩ := near S C T0 hgb
  refine ⟨2 * c₁ + exp (cst (Module.finrank ℝ E) Λ * T), by positivity, fun φ B₀ L hφ L0 hL h n h0 h1 hn z z' hz hz' => ?_⟩
  obtain ⟨ψ, hψ, Lψ, eψ⟩ := exists_ext hφ L0 hL
  have a1 := h₁ φ ψ _ _ L hφ hψ L0 Lψ eψ h n h0 h1 hn z hz
  have a2 := h₁ φ ψ _ _ L hφ hψ L0 Lψ eψ h n h0 h1 hn z' hz'
  have a3 := lip_start C h0 h1 hψ L0 Lψ hn (em z) (em z')
  have tri : ∀ a b c d : ℝ, |a - d| ≤ |a - b| + |b - c| + |d - c| := fun a b c d => by
    have := abs_sub_le a b d
    have := abs_sub_le b c d
    rw [abs_sub_comm c d] at this
    linarith
  refine (tri _ _ _ _).trans ((add_le_add (add_le_add a1 a3) a2).trans ?_)
  have s1 := Real.sqrt_nonneg (η h)
  have t1 : 0 ≤ c₁ * L * ‖em z - em z'‖ := by positivity
  have t2 : 0 ≤ exp (cst (Module.finrank ℝ E) Λ * T) * L * √(η h) := by positivity
  linarith

end RTS.AnisoChains
