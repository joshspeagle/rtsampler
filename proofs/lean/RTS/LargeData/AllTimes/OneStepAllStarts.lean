import RTS.LargeData.AllTimes.OneStepUnits
/-!
# One step of the ray tracer and of the comparison chain, for every start

Paper on constant speed, Online Appendix 1, `lem:s-both`. Both chains make a step with the same normal vectors `ζ` and `ξ`. In units of `√D` let `X` be the
difference of the positions, `p` the velocity of the comparison chain, `Z = u - p`, and let `S`, `S̃` be the scores. With the mean velocities
`W = LngDrift.dirV` and `V = LngDrift.difV` the changes in one step are

  `u' - u = h W + μ_u + r_u`, `Z' - Z = h V + μ_Z + r_Z`, `X' - X = (h/2)(Z + Z') + μ_X + r_X`.

The parts `μ` have mean zero, and one random number `G ≥ 1` bounds all parts (`Both`, `both_chains`). Its moments are at most `C_q 𝒜^{5 q}` with
`𝒜 = 1 + |S|² + |S̃|² + |p|²` (`sA`) and numbers `C_q` (`cG`) that contain only `M`, `γ` and `q`.

`LngUnit.stp_of` has the same expansion for `|X| ≤ 1`, where `|S|` is bounded by `|S̃|`. Here `|S|²` is a part of `𝒜`, and the start is arbitrary.
-/
open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.OneStepAllStarts
open Sampler NearFlow GelScore GelNoise GelVel GelOne GelRef GelRay GelPrStep GelPrRay LngDefs LngDrift LngFluc LngKick LngStp LngNoise LngUnit
open ConstFrictionMoments (HI)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {s : E → E} {M γ h c₁ c₂ : ℝ}
local notation "dd" => (Module.finrank ℝ E : ℝ)

/-! ### The size of the state -/

/-- The size `𝒜 = 1 + |S̃|² + |p|² + |S|²` of the state before the step. -/
noncomputable def sA (s : E → E) (h : ℝ) (z : Phase E) (w : E × E) : ℝ := siz s w + ‖un (s (mid h z))‖ ^ 2

theorem sA_eq (D0 : 0 < dd) (z : Phase E) (w : E × E) :
    sA s h z w = 1 + ‖un (s (mid h z))‖ ^ 2 + ‖un (s w.1)‖ ^ 2 + ‖un w.2‖ ^ 2 := by
  rw [sA, siz, ← un_sq D0 w.2, ← un_sq D0 (s w.1)]; ring

theorem siz_le (z : Phase E) (w : E × E) : siz s w ≤ sA s h z w := by unfold sA; linarith [sq_nonneg ‖un (s (mid h z))‖]

theorem sA_one (z : Phase E) (w : E × E) : 1 ≤ sA s h z w := (siz_one s w).trans (siz_le z w)

/-- The bound for all sizes in one step. -/
noncomputable def bA (s : E → E) (M γ h : ℝ) (z : Phase E) (x : E) (u₁ : E → Dir E) (w ω : E × E) : ℝ :=
  lam M γ ^ 2 * sA s h z w * nN (z.2 : E) x u₁ ω

theorem bB_le (M0 : 0 ≤ M) (g0 : 0 ≤ γ) (z : Phase E) (x : E) (u₁ : E → Dir E) (w ω : E × E) :
    bB s M γ (z.2 : E) x u₁ w ω ≤ bA s M γ h z x u₁ w ω := by
  have n0 : 0 ≤ nN (z.2 : E) x u₁ ω := zero_le_one.trans (nN_ge (z.2 : E) x u₁ ω).1
  have l0 : 0 ≤ lam M γ := zero_le_one.trans (lam_facts M0 g0).1
  unfold bB bA
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (siz_le z w) (by positivity)) n0

/-- **One step in units of `√D`, for every start.** -/
theorem stp_all [FiniteDimensional ℝ E] (H : Fld s M) (hD : 2 ≤ Module.finrank ℝ E) (g0 : 0 ≤ γ) (h0 : 0 < h) (h1 : h ≤ 1) (hc : 0 ≤ c₁)
    (hs : c₁ ^ 2 + c₂ ^ 2 = 1) (z : Phase E) (w ω : E × E) (x : E) :
    Stp γ h (lam M γ) c₁ c₂ (bA s M γ h z x (fun ζ => (ray s h √(2 * (c₁ ^ 2 * γ) / h) z ζ).2) w ω) (un w.2) (un (s (mid h z))) (un (s w.1)) x ω.1 ω.2
      z.2 (ray s h √(2 * (c₁ ^ 2 * γ) / h) z ω.1).2 (rayP s h √(2 * (c₁ ^ 2 * γ) / h) (c₂ * (√(2 * γ * h) / √dd)) z ω).2 (un (refP s γ h c₁ c₂ w ω).2)
      ((un (rayP s h √(2 * (c₁ ^ 2 * γ) / h) (c₂ * (√(2 * γ * h) / √dd)) z ω).1 - un (refP s γ h c₁ c₂ w ω).1) - (un z.1 - un w.1)) := by
  have d2 : (2 : ℝ) ≤ dd := by exact_mod_cast hD
  have D0 : (0 : ℝ) < dd := by linarith
  have q0 : 0 < √dd := sqrt_pos.mpr D0
  have M0 := H.M0
  have n0 : 0 ≤ c₁ ^ 2 * γ := by positivity
  obtain ⟨l1, l2, l3, l4⟩ := lam_facts M0 g0
  obtain ⟨u₁, hu₁⟩ : ∃ u₁ : E → Dir E, u₁ = fun ζ => (ray s h √(2 * (c₁ ^ 2 * γ) / h) z ζ).2 := ⟨_, rfl⟩
  obtain ⟨b1, b2, b3, b4⟩ := bB_ge (s := s) (γ := γ) M0 g0 (z.2 : E) x u₁ w ω
  have bb := bB_le (s := s) (h := h) M0 g0 z x u₁ w ω
  obtain ⟨n1', n2, n3⟩ := nN_ge (z.2 : E) x u₁ ω
  have p2 := un_sq D0 w.2
  have t2 := un_sq D0 (s w.1)
  have A : siz s w = 1 + ‖un (s w.1)‖ ^ 2 + ‖un w.2‖ ^ 2 := by rw [siz, p2, t2]
  have B1 : 1 ≤ bA s M γ h z x u₁ w ω := l1.trans (b1.trans bb)
  -- the comparison chain
  have small : ∀ a : E, ‖a‖ ≤ rc M γ * h ^ 2 * (‖w.2‖ + ‖s w.1‖ + ‖c₁ • ω.1 + c₂ • ω.2‖) →
      ‖un a‖ ≤ 2 * bA s M γ h z x u₁ w ω ^ 2 * h ^ 2 := fun a ha => by
    have v1 : ‖un (c₁ • ω.1 + c₂ • ω.2)‖ ≤ nN (z.2 : E) x u₁ ω := by
      have a1 : ‖un (c₁ • ω.1 + c₂ • ω.2)‖ ^ 2 ≤ ‖ω.1‖ ^ 2 / dd + ‖ω.2‖ ^ 2 / dd := by
        rw [un_sq D0, ← add_div]; exact div_le_div_of_nonneg_right (comb_le hs ω.1 ω.2) D0.le
      have a2 : ‖ω.1‖ ^ 2 / dd ≤ nse (z.2 : E) x ω.1 := (bd_of le_rfl).z
      have a3 : ‖ω.2‖ ^ 2 / dd ≤ nse (u₁ ω.1 : E) x ω.2 := (bd_of le_rfl).z
      have a4 : nN (z.2 : E) x u₁ ω = 1 + (nse (z.2 : E) x ω.1 + nse (u₁ ω.1 : E) x ω.2) := rfl
      nlinarith [sq_nonneg (‖un (c₁ • ω.1 + c₂ • ω.2)‖ - 1)]
    have v2 : ‖un w.2‖ + ‖un (s w.1)‖ ≤ siz s w := by
      rw [A]; nlinarith [sq_nonneg (‖un w.2‖ - 1), sq_nonneg (‖un (s w.1)‖ - 1)]
    calc ‖un a‖ = (√dd)⁻¹ * ‖a‖ := un_norm a
      _ ≤ (√dd)⁻¹ * (rc M γ * h ^ 2 * (‖w.2‖ + ‖s w.1‖ + ‖c₁ • ω.1 + c₂ • ω.2‖)) := by gcongr
      _ = rc M γ * h ^ 2 * (‖un w.2‖ + ‖un (s w.1)‖ + ‖un (c₁ • ω.1 + c₂ • ω.2)‖) := by rw [un_norm, un_norm, un_norm]; ring
      _ ≤ lam M γ * h ^ 2 * (siz s w + nN (z.2 : E) x u₁ ω) := by gcongr
      _ = lam M γ * (siz s w + nN (z.2 : E) x u₁ ω) * h ^ 2 := by ring
      _ ≤ 2 * bA s M γ h z x u₁ w ω * h ^ 2 := mul_le_mul_of_nonneg_right (b4.trans (mul_le_mul_of_nonneg_left bb zero_le_two)) (sq_nonneg h)
      _ ≤ _ := by gcongr; exact le_self_pow₀ B1 (by norm_num)
  have r := ref_step H g0 h0.le h1 w (c₁ • ω.1 + c₂ • ω.2)
  rw [← hu₁]
  refine ⟨d2, g0, l3, l1, b1.trans bb, h0.le, h1, hc, hs, ?_, rfl, ?_, bd_of (n2.trans (b3.trans bb)), ?_, ?_, ?_⟩
  · rw [ray_eq, rapid hD h0 n0]; rfl
  · -- the score at the midpoint is a part of the size
    have a1 : ‖un (s (mid h z))‖ ^ 2 ≤ sA s h z w := by unfold sA; linarith [siz_one s w]
    have a2 : 0 ≤ sA s h z w := zero_le_one.trans (sA_one z w)
    have a3 : sA s h z w ≤ bA s M γ h z x u₁ w ω := by
      unfold bA
      calc sA s h z w = 1 * sA s h z w * 1 := by ring
        _ ≤ lam M γ ^ 2 * sA s h z w * nN (z.2 : E) x u₁ ω := by gcongr; exact one_le_pow₀ l1
    linarith
  · have := bd_of (n3.trans (b3.trans bb))
    have e : (u₁ ω.1 : E) = (ray s h √(2 * (c₁ ^ 2 * γ) / h) z ω.1).2 := by rw [hu₁]
    rwa [e] at this
  · have e : un (refP s γ h c₁ c₂ w ω).2 - (un w.2 + h • un (s w.1) - (γ * h) • un w.2 + alp dd γ h • (c₁ • ω.1 + c₂ • ω.2)) =
        un ((ref s γ h w (c₁ • ω.1 + c₂ • ω.2)).2 - (w.2 + h • s w.1 - (γ * h) • w.2 + √(1 - exp (-(2 * γ * h))) • (c₁ • ω.1 + c₂ • ω.2))) := by
      simp only [un, refP]; rw [alp, div_eq_mul_inv]; module
    rw [e]; exact small _ r.1
  · have e1 : (rayP s h √(2 * (c₁ ^ 2 * γ) / h) (c₂ * (√(2 * γ * h) / √dd)) z ω).1 = mid h z + (h * √dd / 2) • (u₁ ω.1 : E) := by
      rw [hu₁]; simp only [rayP]; rw [ray_eq]
    have k : (√dd)⁻¹ * (h * √dd / 2) = h / 2 := by field_simp
    have e2 : un (mid h z + (h * √dd / 2) • (u₁ ω.1 : E)) = un z.1 + (h / 2) • ((z.2 : E) + u₁ ω.1) := by
      rw [mid]; simp only [un, smul_add, smul_smul, k]; abel
    have e : (un (rayP s h √(2 * (c₁ ^ 2 * γ) / h) (c₂ * (√(2 * γ * h) / √dd)) z ω).1 - un (refP s γ h c₁ c₂ w ω).1) - (un z.1 - un w.1) -
        (h / 2) • (((z.2 : E) + (ray s h √(2 * (c₁ ^ 2 * γ) / h) z ω.1).2) - (un w.2 + un (refP s γ h c₁ c₂ w ω).2)) =
        -un ((ref s γ h w (c₁ • ω.1 + c₂ • ω.2)).1 - (w.1 + (h / 2) • (w.2 + (ref s γ h w (c₁ • ω.1 + c₂ • ω.2)).2))) := by
      rw [e1, e2, hu₁]; simp only [un, refP]; module
    rw [e, norm_neg]; exact small _ r.2

/-! ### The statement -/

/-- The bound `C_q` for the moments of `G`. It contains only `M`, `γ` and `q`. -/
noncomputable def cG (M γ : ℝ) (q : ℕ) : ℝ := (10 ^ 8 * lam M γ ^ 10) ^ q * cN (5 * q)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **The statement of the lemma** for the states `z = (x, u)` of the ray tracer and `w` of the comparison chain before the step. The vectors `ω = (ζ, ξ)` are
independent and standard normal, the noise friction is `c₁² γ`, and the friction of the refresh is `c₂² γ`. With `ε = h² + 1/D`:
* `du`, `dZ`, `dX`: the changes of `u`, `Z` and `X`,
* `mu0`, `mZ0`, `mX0`: the parts `μ` have mean zero,
* `G1`, `mom`: `G ≥ 1` and `E G^q ≤ C_q 𝒜^{5 q}`,
* the other fields: the sizes of the parts. -/
structure Both (M γ h c₁ c₂ : ℝ) (s : E → E) (z : Phase E) (w : E × E) (mu mz mx ru rz rx : E × E → E) (G : E × E → ℝ) : Prop where
  du : ∀ ω, ((rayP s h √(2 * (c₁ ^ 2 * γ) / h) (c₂ * (√(2 * γ * h) / √dd)) z ω).2 : E) - z.2 = h • dirV γ (z.2 : E) (un (s (mid h z))) + mu ω + ru ω
  dZ : ∀ ω, (((rayP s h √(2 * (c₁ ^ 2 * γ) / h) (c₂ * (√(2 * γ * h) / √dd)) z ω).2 : E) - un (refP s γ h c₁ c₂ w ω).2) - ((z.2 : E) - un w.2) =
    h • difV γ ((z.2 : E) - un w.2) (z.2 : E) (un (s (mid h z))) (un (s w.1)) + mz ω + rz ω
  dX : ∀ ω, (un (rayP s h √(2 * (c₁ ^ 2 * γ) / h) (c₂ * (√(2 * γ * h) / √dd)) z ω).1 - un (refP s γ h c₁ c₂ w ω).1) - (un z.1 - un w.1) =
    (h / 2) • (((z.2 : E) - un w.2) + (((rayP s h √(2 * (c₁ ^ 2 * γ) / h) (c₂ * (√(2 * γ * h) / √dd)) z ω).2 : E) - un (refP s γ h c₁ c₂ w ω).2)) +
      mx ω + rx ω
  mu0 : Integrable mu ((stdGaussian E).prod (stdGaussian E)) ∧ ∫ ω, mu ω ∂(stdGaussian E).prod (stdGaussian E) = 0
  mZ0 : Integrable mz ((stdGaussian E).prod (stdGaussian E)) ∧ ∫ ω, mz ω ∂(stdGaussian E).prod (stdGaussian E) = 0
  mX0 : Integrable mx ((stdGaussian E).prod (stdGaussian E)) ∧ ∫ ω, mx ω ∂(stdGaussian E).prod (stdGaussian E) = 0
  G1 : ∀ ω, 1 ≤ G ω
  mom : ∀ q : ℕ, Integrable (fun ω => G ω ^ q) ((stdGaussian E).prod (stdGaussian E)) ∧
    ∫ ω, G ω ^ q ∂(stdGaussian E).prod (stdGaussian E) ≤ cG M γ q * sA s h z w ^ (5 * q)
  mu2 : ∀ ω, ‖mu ω‖ ^ 2 ≤ h * G ω ^ 2
  muX : ∀ ω, ⟪mu ω, un z.1 - un w.1⟫ ^ 2 ≤ h * (h ^ 2 + 1 / dd) * ‖un z.1 - un w.1‖ ^ 2 * G ω ^ 2
  mZ2 : ∀ ω, ‖mz ω‖ ^ 2 ≤ h * (h ^ 2 + 1 / dd) * G ω ^ 2
  mX2 : ∀ ω, ‖mx ω‖ ^ 2 ≤ h ^ 3 * G ω ^ 2
  r1 : ∀ ω, ‖ru ω‖ + ‖rz ω‖ ≤ h * √(h ^ 2 + 1 / dd) * G ω
  r2 : ∀ ω, ‖rx ω‖ ≤ h ^ 2 * G ω

omit [MeasurableSpace E] [BorelSpace E] in
/-- A vector whose inner products all have mean zero has mean zero. -/
theorem vec_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → E} (H : ∀ a : E, HI μ (fun ω => ⟪a, f ω⟫) 0) : Integrable f μ ∧ ∫ ω, f ω ∂μ = 0 := by
  have b := stdOrthonormalBasis ℝ E
  have I : Integrable f μ := by
    have e : f = fun ω => ∑ i, ⟪b i, f ω⟫ • b i := funext fun ω => (b.sum_repr' (f ω)).symm
    rw [e]; exact integrable_finsetSum _ fun i _ => (H (b i)).1.smul_const (b i)
  exact ⟨I, ext_inner_left ℝ fun a => by rw [← integral_inner I a, (H a).2, inner_zero_right]⟩

/-- The three parts with mean zero. -/
theorem means (hD : 2 ≤ Module.finrank ℝ E) (g0 : 0 ≤ γ) (h0 : 0 ≤ h) (h1 : h ≤ 1) (hs : c₁ ^ 2 + c₂ ^ 2 = 1) {u₁ : E → Dir E} (hu₁ : Measurable u₁) (S : E)
    (u : Dir E) (a : E) :
    HI ((stdGaussian E).prod (stdGaussian E)) (fun ω => ⟪a, mU γ h c₁ c₂ S (u : E) (u₁ ω.1 : E) ω.1 ω.2⟫) 0 ∧
    HI ((stdGaussian E).prod (stdGaussian E)) (fun ω => ⟪a, mZ γ h c₁ c₂ S (u : E) (u₁ ω.1 : E) ω.1 ω.2⟫) 0 ∧
    HI ((stdGaussian E).prod (stdGaussian E)) (fun ω => ⟪a, mX γ h c₂ (u₁ ω.1 : E) ω.2⟫) 0 := by
  have a1 : HI ((stdGaussian E).prod (stdGaussian E)) (fun ω => ⟪a, fl γ h c₁ S (u : E) ω.1⟫) 0 := hi_fst (fluc_mean hD u a _ _ _)
  have a2 : HI ((stdGaussian E).prod (stdGaussian E)) (fun ω => ⟪a, ω.1⟫) 0 := hi_fst (hi_lin a)
  have a3 := fr_hi (γ := γ) (h := h) hD g0 h0 h1 hs hu₁ a
  have a4 : HI ((stdGaussian E).prod (stdGaussian E)) (fun ω => ⟪a, ω.2⟫) 0 := hi_snd (hi_lin a)
  refine ⟨?_, ?_, ?_⟩
  · have := ((a1.add (a2.mul (c₁ * alp dd γ h))).mul (1 - gg dd γ h c₂)).add (a3.add (a4.mul (c₂ * alp dd γ h)))
    simp only [mul_zero, add_zero] at this
    exact this.congr (fun ω => by rw [mU]; simp only [inner_add_right, real_inner_smul_right]) rfl
  · have := ((a1.mul (1 - gg dd γ h c₂)).add (a2.mul (-(gg dd γ h c₂ * (c₁ * alp dd γ h))))).add a3
    simp only [mul_zero, add_zero] at this
    exact this.congr (fun ω => by rw [mZ]; simp only [inner_add_right, inner_sub_right, real_inner_smul_right]; ring) rfl
  · have := (a3.add (a4.mul (c₂ * alp dd γ h))).mul (-(h / 2))
    simp only [mul_zero, add_zero] at this
    exact this.congr (fun ω => by rw [mX]; simp only [inner_neg_right, inner_add_right, real_inner_smul_right]; ring) rfl

/-- **One step of both chains.** For every field `s` with the Lipschitz constant `M`, every dimension `D ≥ 2`, every step `0 < h ≤ 1`, every splitting
`c₁² + c₂² = 1` of the friction and all states `z` and `w` there are parts `μ`, `r` and a random number `G` with the properties in `Both`. -/
theorem both_chains (H : Fld s M) (hD : 2 ≤ Module.finrank ℝ E) (g0 : 0 ≤ γ) (h0 : 0 < h) (h1 : h ≤ 1) (hc : 0 ≤ c₁) (hs : c₁ ^ 2 + c₂ ^ 2 = 1)
    (z : Phase E) (w : E × E) : ∃ (mu mz mx ru rz rx : E × E → E) (G : E × E → ℝ), Both M γ h c₁ c₂ s z w mu mz mx ru rz rx G := by
  have d2 : (2 : ℝ) ≤ dd := by exact_mod_cast hD
  have D0 : (0 : ℝ) < dd := by linarith
  have L1 := (lam_facts H.M0 g0).1
  have A1 := sA_one (s := s) (h := h) z w
  obtain ⟨u₁, hu₁⟩ : ∃ u₁ : E → Dir E, u₁ = fun ζ => (ray s h √(2 * (c₁ ^ 2 * γ) / h) z ζ).2 := ⟨_, rfl⟩
  have mu₁ : Measurable u₁ := by
    rw [hu₁]; exact ((GelRun.ray_meas H.C1.continuous h _).comp (measurable_const.prodMk measurable_id)).snd
  obtain ⟨X, hX⟩ : ∃ X, X = un z.1 - un w.1 := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = un (s (mid h z)) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : E × E → ℝ, B = fun ω => bA s M γ h z (dr X) u₁ w ω := ⟨_, rfl⟩
  have hB' : ∀ ω, B ω = lam M γ ^ 2 * sA s h z w * nN (z.2 : E) (dr X) u₁ ω := fun ω => by rw [hB]; rfl
  have st : ∀ ω : E × E, Stp γ h (lam M γ) c₁ c₂ (B ω) (un w.2) S (un (s w.1)) (dr X) ω.1 ω.2 z.2 (u₁ ω.1)
      (rayP s h √(2 * (c₁ ^ 2 * γ) / h) (c₂ * (√(2 * γ * h) / √dd)) z ω).2 (un (refP s γ h c₁ c₂ w ω).2)
      ((un (rayP s h √(2 * (c₁ ^ 2 * γ) / h) (c₂ * (√(2 * γ * h) / √dd)) z ω).1 - un (refP s γ h c₁ c₂ w ω).1) - (un z.1 - un w.1)) := fun ω => by
    rw [hB, hS, hu₁]; exact stp_all (c₂ := c₂) H hD g0 h0 h1 hc hs z w ω (dr X)
  have me := fun ω => m_le (st ω) (dr_eq X)
  have re := fun ω => rem_ex (st ω)
  choose ru rz rx eu eZ eX bu bZ bX using re
  have B1 : ∀ ω, 1 ≤ B ω := fun ω => (st ω).B1
  have M3 := means (c₁ := c₁) hD g0 h0.le h1 hs mu₁ S z.2
  obtain ⟨i, hi⟩ : ∃ i, i = 1 / dd := ⟨_, rfl⟩
  have i0 : 0 ≤ i := by rw [hi]; positivity
  have i1 : i ≤ 1 := by rw [hi, div_le_one D0]; linarith
  have hr : h + i ≤ 2 * √(h ^ 2 + i) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, sq_sqrt (by positivity)]
    nlinarith [sq_nonneg (h - i), mul_nonneg i0 (sub_nonneg.mpr i1)]
  rw [← hi] at me bu bZ
  have B8 : ∀ ω, B ω ^ 8 ≤ (B ω ^ 5) ^ 2 := fun ω => by rw [← pow_mul]; exact pow_le_pow_right₀ (B1 ω) (by norm_num)
  have B0 : ∀ ω, 0 ≤ B ω := fun ω => zero_le_one.trans (B1 ω)
  have H0 := h0.le
  refine ⟨fun ω => mU γ h c₁ c₂ S (z.2 : E) (u₁ ω.1 : E) ω.1 ω.2, fun ω => mZ γ h c₁ c₂ S (z.2 : E) (u₁ ω.1 : E) ω.1 ω.2, fun ω => mX γ h c₂ (u₁ ω.1 : E) ω.2,
    ru, rz, rx, fun ω => 10 ^ 8 * B ω ^ 5, ?_⟩
  refine ⟨fun ω => ?_, fun ω => ?_, fun ω => ?_, vec_zero fun a => (M3 a).1, vec_zero fun a => (M3 a).2.1, vec_zero fun a => (M3 a).2.2, fun ω => ?_, fun q => ?_,
    fun ω => ?_, fun ω => ?_, fun ω => ?_, fun ω => ?_, fun ω => ?_, fun ω => ?_⟩
  · rw [← hS]; exact eu ω
  · rw [← hS]; exact eZ ω
  · have := eX ω
    linear_combination (norm := module) this
  · have := one_le_pow₀ (B1 ω) (n := 5)
    linarith
  · have e : (fun ω => (10 ^ 8 * B ω ^ 5) ^ q) =
        fun ω => (10 ^ 8 * lam M γ ^ 10) ^ q * sA s h z w ^ (5 * q) * nN (z.2 : E) (dr X) u₁ ω ^ (5 * q) := by
      funext ω
      rw [hB', pow_mul (sA s h z w), pow_mul (nN (z.2 : E) (dr X) u₁ ω), ← mul_pow, ← mul_pow]
      congr 1; ring
    obtain ⟨n1, n2⟩ := nN_mom hD (norm_dir z.2).le (dr_le X) mu₁ (5 * q)
    have c0 : 0 ≤ (10 ^ 8 * lam M γ ^ 10) ^ q * sA s h z w ^ (5 * q) := by
      have : 0 ≤ lam M γ := by linarith
      have : 0 ≤ sA s h z w := by linarith
      positivity
    rw [e]
    refine ⟨n1.const_mul _, ?_⟩
    rw [integral_const_mul, cG]
    exact (mul_le_mul_of_nonneg_left n2 c0).trans (le_of_eq (by ring))
  · have b := B8 ω
    have k := mul_le_mul_of_nonneg_left b H0
    have : 0 ≤ h * (B ω ^ 5) ^ 2 := by positivity
    refine (me ω).1.trans ?_
    rw [mul_pow]; linarith
  · have k := mul_le_mul_of_nonneg_left (B8 ω) (by positivity : 0 ≤ ‖X‖ ^ 2 * (h * (h ^ 2 + i)))
    have : 0 ≤ ‖X‖ ^ 2 * (h * (h ^ 2 + i)) * (B ω ^ 5) ^ 2 := by positivity
    rw [← hX, ← hi]
    refine (me ω).2.2.2.trans ?_
    rw [mul_pow]; linarith
  · have k := mul_le_mul_of_nonneg_left (B8 ω) (by positivity : 0 ≤ h * (h ^ 2 + i))
    have : 0 ≤ h * (h ^ 2 + i) * (B ω ^ 5) ^ 2 := by positivity
    rw [← hi]
    refine (me ω).2.1.trans ?_
    rw [mul_pow]; linarith
  · have k := mul_le_mul_of_nonneg_left (B8 ω) (by positivity : 0 ≤ h ^ 3)
    have : 0 ≤ h ^ 3 * (B ω ^ 5) ^ 2 := by positivity
    refine (me ω).2.2.1.trans ?_
    rw [mul_pow]; linarith
  · have b5 : 0 ≤ B ω ^ 5 := pow_nonneg (B0 ω) 5
    have k := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr H0) b5
    have : 0 ≤ h * √(h ^ 2 + i) * B ω ^ 5 := by positivity
    rw [← hi]
    refine (add_le_add (bu ω) (bZ ω)).trans ?_
    linarith
  · have b5 : 0 ≤ B ω ^ 5 := pow_nonneg (B0 ω) 5
    have : 0 ≤ h ^ 2 * B ω ^ 5 := by positivity
    refine (bX ω).trans ?_
    linarith

/-- The hypotheses hold for example for the score `s(x) = -x` of the standard normal distribution, with `M = 1`, and for every start. -/
example (z : Phase (EuclideanSpace ℝ (Fin 2))) (w : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    ∃ mu mz mx ru rz rx G, Both 1 1 (1 / 2) 1 0 (fun x : EuclideanSpace ℝ (Fin 2) => -x) z w mu mz mx ru rz rx G :=
  both_chains ⟨contDiff_neg, zero_le_one, fun x y => by rw [neg_sub_neg, norm_sub_rev, one_mul]⟩ (by simp) (by norm_num) (by norm_num) (by norm_num)
    zero_le_one (by norm_num) z w

end RTS.OneStepAllStarts
