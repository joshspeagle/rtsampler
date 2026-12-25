import RTS.LargeData.AllTimes.LongLangevinDrift
import RTS.LargeData.AllTimes.LyapunovPowersOneStep
/-!
# The Lyapunov function after one step (paper: `thm:long-langevin`)

`Inc` lists what is needed of the changes `du`, `dZ`, `dX` of the direction and of the two differences in one step: each is `h` times the mean
velocity of `LngDrift`, plus a part `m` that will have mean zero, plus a remainder `r`. `G` is a common bound for the size and for the noise.
`inc_pow`: then every power of the Lyapunov function decreases, up to a multiple of `lin`, which is linear in the parts `m`, and up to the error.
-/
open Real
open scoped RealInnerProductSpace

namespace RTS.LngInc
open LngForm LngDrift

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {β ε η γ h e G φ P : ℝ}

/-! ### The quadratic form -/

/-- The part of the Lyapunov function that is linear in the change. -/
noncomputable def pol (β ε η : ℝ) (X Z : E) (P : ℝ) (dX dZ : E) (dP : ℝ) : ℝ :=
  β * ⟪X, dX⟫ + ⟪Z, dZ⟫ + ε * (⟪X, dZ⟫ + ⟪Z, dX⟫) + η * P * dP

theorem phi_add (X Z dX dZ : E) (P dP : ℝ) :
    phi β ε η (X + dX) (Z + dZ) (P + dP) = phi β ε η X Z P + pol β ε η X Z P dX dZ dP + phi β ε η dX dZ dP := by
  rw [phi, phi, phi, pol, norm_add_sq_real, norm_add_sq_real, inner_add_left, inner_add_right, inner_add_right, real_inner_comm Z dX]; ring

/-- The Cauchy–Schwarz inequality for the Lyapunov function. -/
theorem pol_sq (β0 : 0 < β) (h2 : ε ^ 2 ≤ β / 2) (η0 : 0 ≤ η) (X Z dX dZ : E) (P dP : ℝ) :
    pol β ε η X Z P dX dZ dP ^ 2 ≤ 4 * (phi β ε η X Z P * phi β ε η dX dZ dP) := by
  have pos : ∀ (A B : E) (q : ℝ), 0 ≤ phi β ε η A B q := fun A B q => by
    refine le_trans ?_ (phi_ge β0 h2 η0 A B q)
    have := lt_min β0 one_pos
    positivity
  have := discrim_le_zero (a := phi β ε η X Z P) (b := pol β ε η X Z P dX dZ dP) (c := phi β ε η dX dZ dP) fun t => by
    have k := pos (t • X + dX) (t • Z + dZ) (t * P + dP)
    rw [phi_add] at k
    refine k.trans (le_of_eq ?_)
    simp only [phi, pol, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]; ring
  rw [discrim] at this; linarith

theorem phi_nonneg (β0 : 0 < β) (h2 : ε ^ 2 ≤ β / 2) (η0 : 0 ≤ η) (X Z : E) (P : ℝ) : 0 ≤ phi β ε η X Z P := by
  refine le_trans ?_ (phi_ge β0 h2 η0 X Z P)
  have := lt_min β0 one_pos
  positivity

theorem phi_le' (β0 : 0 < β) (h2 : ε ^ 2 ≤ β / 2) (X Z : E) (P : ℝ) : phi β ε η X Z P ≤ (β + 1) * (‖X‖ ^ 2 + ‖Z‖ ^ 2) + η / 2 * P ^ 2 := by
  have := phi_le (η := 0) β0 h2 le_rfl X Z (P := 0) (by rw [zero_pow two_ne_zero]; positivity)
  rw [phi] at this ⊢; linarith

theorem nsq3 (a b c : E) : ‖a + b + c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
  have : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
  calc _ ≤ (‖a‖ + ‖b‖ + ‖c‖) ^ 2 := by gcongr
    _ ≤ _ := by nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖a‖ - ‖c‖), sq_nonneg (‖b‖ - ‖c‖)]

theorem sq3 (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]

/-! ### The increments -/

/-- **The changes in one step.** `φ` is the value of the Lyapunov function before the step, `W` and `V` are the mean velocities of `u` and `Z`. -/
structure Inc (φ h e G : ℝ) (X Z W V du dZ dX mu mZ mX ru rZ rX : E) : Prop where
  eu : du = h • W + mu + ru
  eZ : dZ = h • V + mZ + rZ
  eX : dX = h • Z + (h / 2) • dZ + mX + rX
  size : ‖X‖ ^ 2 + ‖Z‖ ^ 2 ≤ φ * G ^ 2
  W1 : ‖W‖ ≤ G
  V1 : ‖V‖ ≤ (√φ + e) * G
  u2 : ‖du‖ ^ 2 ≤ h * G ^ 2
  Z2 : ‖dZ‖ ^ 2 ≤ h * G ^ 2
  mZ2 : ‖mZ‖ ^ 2 ≤ h * e ^ 2 * G ^ 2
  mX2 : ‖mX‖ ^ 2 ≤ h ^ 3 * G ^ 2
  muX : ⟪mu, X⟫ ^ 2 ≤ h * (h * φ + e ^ 2) * G ^ 2
  ru1 : ‖ru‖ ≤ h * e * G
  rZ1 : ‖rZ‖ ≤ h * e * G
  rX1 : ‖rX‖ ≤ h ^ 2 * G

/-- The part of the change of the Lyapunov function that is linear in the parts with mean zero. -/
noncomputable def lin (β ε η h : ℝ) (X Z u mu mZ mX : E) : ℝ :=
  ⟪(h / 2) • (β • X + ε • Z + (η * ⟪u, X⟫) • u) + Z + ε • X, mZ⟫ + ⟪β • X + ε • Z + (η * ⟪u, X⟫) • u, mX⟫ + η * ⟪u, X⟫ * ⟪X + h • Z, mu⟫

/-- The remainder of the linear part. -/
noncomputable def rem (β ε η h : ℝ) (X Z u W V du dX ru rZ rX : E) : ℝ :=
  ⟪β • X + ε • Z + (η * ⟪u, X⟫) • u, (h / 2) • (h • V + rZ) + rX⟫ + ⟪Z + ε • X, rZ⟫ + η * ⟪u, X⟫ * ⟪X, ru⟫ +
    η * ⟪u, X⟫ * ⟪du, dX - h • Z⟫ + η * ⟪u, X⟫ * (h * ⟪h • W + ru, Z⟫)

variable {X Z u S T du dZ dX mu mZ mX ru rZ rX : E}

theorem pol_eq (I : Inc φ h e G X Z (dirV γ u S) (difV γ Z u S T) du dZ dX mu mZ mX ru rZ rX) :
    pol β ε η X Z ⟪u, X⟫ dX dZ (⟪u + du, X + dX⟫ - ⟪u, X⟫) =
      h * drift β ε η γ X Z u S T + lin β ε η h X Z u mu mZ mX + rem β ε η h X Z u (dirV γ u S) (difV γ Z u S T) du dX ru rZ rX := by
  generalize hW : dirV γ u S = W at *
  generalize hV : difV γ Z u S T = V at *
  have a1 : ∀ a : E, ⟪a, dZ⟫ = h * ⟪a, V⟫ + ⟪a, mZ⟫ + ⟪a, rZ⟫ := fun a => by
    rw [I.eZ, inner_add_right, inner_add_right, real_inner_smul_right]
  have a2 : ∀ a : E, ⟪a, dX⟫ = h * ⟪a, Z⟫ + h / 2 * (h * ⟪a, V⟫ + ⟪a, mZ⟫ + ⟪a, rZ⟫) + ⟪a, mX⟫ + ⟪a, rX⟫ := fun a => by
    rw [← a1 a]; nth_rw 1 [I.eX]
    rw [inner_add_right, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have a3 : ∀ a : E, ⟪du, a⟫ = h * ⟪W, a⟫ + ⟪mu, a⟫ + ⟪ru, a⟫ := fun a => by
    rw [I.eu, inner_add_left, inner_add_left, real_inner_smul_left]
  have a4 : ⟪du, dX⟫ = ⟪du, dX - h • Z⟫ + h * ⟪du, Z⟫ := by rw [inner_sub_right, real_inner_smul_right]; ring
  have a5 : ⟪u + du, X + dX⟫ - ⟪u, X⟫ = ⟪du, X⟫ + ⟪u, dX⟫ + ⟪du, dX⟫ := by
    rw [inner_add_left, inner_add_right, inner_add_right]; ring
  rw [a5, a4, pol, a1 X, a1 Z, a2 X, a2 Z, a2 u, a3 X, a3 Z, drift, hW, hV, lin, rem]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm X W, real_inner_comm X mu, real_inner_comm X ru, real_inner_comm Z mu, real_inner_self_eq_norm_sq Z]
  ring

/-! ### Bounds -/

section bounds
variable {W V : E}

theorem dZ_le (I : Inc φ h e G X Z W V du dZ dX mu mZ mX ru rZ rX) (φ0 : 0 ≤ φ) (h0 : 0 ≤ h) (h1 : h ≤ 1) (e0 : 0 ≤ e) (G1 : 1 ≤ G) :
    ‖dZ‖ ^ 2 ≤ 12 * (h * (h * φ + e ^ 2) * G ^ 2) := by
  have r2 : √φ ^ 2 = φ := sq_sqrt φ0
  have a1 : ‖h • V‖ ^ 2 ≤ h * (h * (2 * (φ + e ^ 2))) * G ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    calc h ^ 2 * ‖V‖ ^ 2 ≤ h ^ 2 * ((√φ + e) * G) ^ 2 := by gcongr; exact I.V1
      _ = h * (h * (√φ + e) ^ 2) * G ^ 2 := by ring
      _ ≤ h * (h * (2 * (φ + e ^ 2))) * G ^ 2 := by gcongr; nlinarith [sq_nonneg (√φ - e)]
  have a2 : ‖rZ‖ ^ 2 ≤ h * (h * e ^ 2) * G ^ 2 := (pow_le_pow_left₀ (norm_nonneg _) I.rZ1 2).trans (le_of_eq (by ring))
  have a3 : h * (h * (2 * (φ + e ^ 2))) * G ^ 2 + h * e ^ 2 * G ^ 2 + h * (h * e ^ 2) * G ^ 2 ≤ 4 * (h * (h * φ + e ^ 2) * G ^ 2) := by
    have k1 : h * e ^ 2 ≤ e ^ 2 := mul_le_of_le_one_left (sq_nonneg e) h1
    have k2 : 0 ≤ h * φ := by positivity
    have : h * (2 * (φ + e ^ 2)) + e ^ 2 + h * e ^ 2 ≤ 4 * (h * φ + e ^ 2) := by linarith
    calc _ = h * (h * (2 * (φ + e ^ 2)) + e ^ 2 + h * e ^ 2) * G ^ 2 := by ring
      _ ≤ h * (4 * (h * φ + e ^ 2)) * G ^ 2 := by gcongr
      _ = _ := by ring
  rw [I.eZ]
  refine (nsq3 _ _ _).trans ?_
  linarith [I.mZ2]

theorem dX_le (I : Inc φ h e G X Z W V du dZ dX mu mZ mX ru rZ rX) (φ0 : 0 ≤ φ) (h0 : 0 ≤ h) (h1 : h ≤ 1) (he : h ≤ e) (G1 : 1 ≤ G) :
    ‖dX‖ ^ 2 ≤ 24 * (h * (h * φ + e ^ 2) * G ^ 2) := by
  have e0 : 0 ≤ e := h0.trans he
  have a0 := dZ_le I φ0 h0 h1 e0 G1
  have h2 : h ^ 2 ≤ 1 := pow_le_one₀ h0 h1
  have he2 : h ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ h0 he 2
  have Y0 : 0 ≤ h * (h * φ + e ^ 2) * G ^ 2 := by positivity
  have a1 : ‖h • Z‖ ^ 2 ≤ h * (h * φ) * G ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    calc h ^ 2 * ‖Z‖ ^ 2 ≤ h ^ 2 * (φ * G ^ 2) := by gcongr; linarith [I.size, sq_nonneg ‖X‖]
      _ = _ := by ring
  have a2 : ‖(h / 2) • dZ‖ ^ 2 ≤ 3 * (h * (h * φ + e ^ 2) * G ^ 2) := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    calc (h / 2) ^ 2 * ‖dZ‖ ^ 2 = h ^ 2 * (‖dZ‖ ^ 2 / 4) := by ring
      _ ≤ 1 * (‖dZ‖ ^ 2 / 4) := by gcongr
      _ ≤ _ := by linarith
  have a3 : ‖mX‖ ^ 2 ≤ h * e ^ 2 * G ^ 2 := I.mX2.trans (by
    calc h ^ 3 * G ^ 2 = h * h ^ 2 * G ^ 2 := by ring
      _ ≤ _ := by gcongr)
  have a4 : ‖rX‖ ^ 2 ≤ h * e ^ 2 * G ^ 2 := (pow_le_pow_left₀ (norm_nonneg _) I.rX1 2).trans (by
    calc (h ^ 2 * G) ^ 2 = h * h * h ^ 2 * G ^ 2 := by ring
      _ ≤ h * 1 * e ^ 2 * G ^ 2 := by gcongr
      _ = _ := by ring)
  have a5 : h * (h * φ) * G ^ 2 + 2 * (h * e ^ 2 * G ^ 2) ≤ 2 * (h * (h * φ + e ^ 2) * G ^ 2) := by
    have : 0 ≤ h * (h * φ) * G ^ 2 := by positivity
    linarith
  rw [I.eX]
  refine (GelVel.norm_four _ _ _ _).trans ?_
  linarith

/-- The change of `u·X`. -/
theorem dP_le (I : Inc φ h e G X Z W V du dZ dX mu mZ mX ru rZ rX) (hu : ‖u + du‖ = 1) (φ0 : 0 ≤ φ) (φ1 : φ ≤ 1) (h0 : 0 ≤ h) (h1 : h ≤ 1)
    (he : h ≤ e) (G1 : 1 ≤ G) : (⟪u + du, X + dX⟫ - ⟪u, X⟫) ^ 2 ≤ 60 * (h * (h * φ + e ^ 2) * G ^ 4) := by
  have e0 : 0 ≤ e := h0.trans he
  have G0 : 0 ≤ G := by linarith
  have G2 : 1 ≤ G ^ 2 := one_le_pow₀ G1
  have a0 := dX_le I φ0 h0 h1 he G1
  have x2 : ‖X‖ ^ 2 ≤ φ * G ^ 2 := by linarith [I.size, sq_nonneg ‖Z‖]
  have eq : ⟪u + du, X + dX⟫ - ⟪u, X⟫ = (h * ⟪W, X⟫ + ⟪mu, X⟫ + ⟪ru, X⟫) + ⟪u + du, dX⟫ := by
    have : ⟪du, X⟫ = h * ⟪W, X⟫ + ⟪mu, X⟫ + ⟪ru, X⟫ := by rw [I.eu, inner_add_left, inner_add_left, real_inner_smul_left]
    rw [inner_add_right, ← this, inner_add_left u du X]; ring
  have b1 : ⟪u + du, dX⟫ ^ 2 ≤ ‖dX‖ ^ 2 := by
    have := abs_real_inner_le_norm (u + du) dX
    rw [hu, one_mul] at this
    exact sq_le_sq' (by linarith [(abs_le.mp this).1]) (abs_le.mp this).2
  have cs : ∀ a : E, ⟪a, X⟫ ^ 2 ≤ ‖a‖ ^ 2 * ‖X‖ ^ 2 := fun a => by
    have := abs_real_inner_le_norm a X
    rw [← sq_abs, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
  have b2 : (h * ⟪W, X⟫) ^ 2 ≤ h * (h * φ) * G ^ 4 := by
    calc (h * ⟪W, X⟫) ^ 2 = h ^ 2 * ⟪W, X⟫ ^ 2 := by ring
      _ ≤ h ^ 2 * (G ^ 2 * (φ * G ^ 2)) := by gcongr; exact (cs W).trans (by gcongr; exact I.W1)
      _ = _ := by ring
  have b3 : ⟪ru, X⟫ ^ 2 ≤ h * e ^ 2 * G ^ 4 := by
    calc ⟪ru, X⟫ ^ 2 ≤ (h * e * G) ^ 2 * (φ * G ^ 2) := (cs ru).trans (by gcongr; exact I.ru1)
      _ = h * h * φ * e ^ 2 * G ^ 4 := by ring
      _ ≤ h * 1 * 1 * e ^ 2 * G ^ 4 := by gcongr
      _ = _ := by ring
  have b4 : h * (h * φ + e ^ 2) * G ^ 2 ≤ h * (h * φ + e ^ 2) * G ^ 4 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ G1 (by norm_num)) (by positivity)
  have b5 := sq3 (h * ⟪W, X⟫) ⟪mu, X⟫ ⟪ru, X⟫
  have b6 : (h * ⟪W, X⟫) ^ 2 + ⟪mu, X⟫ ^ 2 + ⟪ru, X⟫ ^ 2 ≤ 2 * (h * (h * φ + e ^ 2) * G ^ 4) := by linarith [I.muX]
  rw [eq]
  nlinarith [sq_nonneg ((h * ⟪W, X⟫ + ⟪mu, X⟫ + ⟪ru, X⟫) - ⟪u + du, dX⟫)]

/-- **The quadratic part is small.** -/
theorem quad_le (I : Inc φ h e G X Z W V du dZ dX mu mZ mX ru rZ rX) (β0 : 0 < β) (h2 : ε ^ 2 ≤ β / 2) (η0 : 0 ≤ η) (hu : ‖u + du‖ = 1) (φ0 : 0 ≤ φ)
    (φ1 : φ ≤ 1) (h0 : 0 ≤ h) (h1 : h ≤ 1) (he : h ≤ e) (G1 : 1 ≤ G) :
    phi β ε η dX dZ (⟪u + du, X + dX⟫ - ⟪u, X⟫) ≤ h * ((h * φ + e ^ 2) * ((36 * (β + 1) + 30 * η) * G ^ 4)) := by
  have e0 : 0 ≤ e := h0.trans he
  have a1 := dZ_le I φ0 h0 h1 e0 G1
  have a2 := dX_le I φ0 h0 h1 he G1
  have a3 := dP_le I hu φ0 φ1 h0 h1 he G1
  have b4 : h * (h * φ + e ^ 2) * G ^ 2 ≤ h * (h * φ + e ^ 2) * G ^ 4 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ G1 (by norm_num)) (by positivity)
  have c1 := mul_le_mul_of_nonneg_left (add_le_add (a2.trans (mul_le_mul_of_nonneg_left b4 (by norm_num))) (a1.trans (mul_le_mul_of_nonneg_left b4 (by norm_num))))
    (by linarith : 0 ≤ β + 1)
  have c2 := mul_le_mul_of_nonneg_left a3 (by linarith : 0 ≤ η / 2)
  refine (phi_le' β0 h2 _ _ _).trans ((add_le_add c1 c2).trans (le_of_eq (by ring)))

/-- The step of the position beyond `h Z`. -/
theorem dXZ_le (I : Inc φ h e G X Z W V du dZ dX mu mZ mX ru rZ rX) (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    ‖dX - h • Z‖ ^ 2 ≤ 9 * (h ^ 3 * G ^ 2) := by
  have eq : dX - h • Z = (h / 2) • dZ + mX + rX := by nth_rw 1 [I.eX]; abel
  have a1 : ‖(h / 2) • dZ‖ ^ 2 ≤ h ^ 3 * G ^ 2 / 4 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    calc (h / 2) ^ 2 * ‖dZ‖ ^ 2 ≤ (h / 2) ^ 2 * (h * G ^ 2) := by gcongr; exact I.Z2
      _ = _ := by ring
  have a2 : ‖rX‖ ^ 2 ≤ h ^ 3 * G ^ 2 := (pow_le_pow_left₀ (norm_nonneg _) I.rX1 2).trans (by
    calc (h ^ 2 * G) ^ 2 = h * (h ^ 3 * G ^ 2) := by ring
      _ ≤ 1 * (h ^ 3 * G ^ 2) := by gcongr
      _ = _ := one_mul _)
  rw [eq]
  refine (nsq3 _ _ _).trans ?_
  have : 0 ≤ h ^ 3 * G ^ 2 := by positivity
  linarith [I.mX2]

/-- **The remainder of the linear part is small.** -/
theorem rem_le (I : Inc φ h e G X Z W V du dZ dX mu mZ mX ru rZ rX) (β0 : 0 ≤ β) (ε0 : 0 ≤ ε) (η0 : 0 ≤ η) (hu : ‖u‖ = 1) (φ0 : 0 ≤ φ)
    (φ1 : φ ≤ 1) (h0 : 0 ≤ h) (h1 : h ≤ 1) (he : h ≤ e) (G1 : 1 ≤ G) :
    |rem β ε η h X Z u W V du dX ru rZ rX| ≤ √φ * (h * e * ((1 + 3 * β + 4 * ε + 9 * η) * G ^ 3)) := by
  have e0 : 0 ≤ e := h0.trans he
  have G0 : 0 ≤ G := by linarith
  obtain ⟨r, hr⟩ : ∃ r, r = √φ := ⟨_, rfl⟩
  have r0 : 0 ≤ r := by rw [hr]; positivity
  have r2 : r ^ 2 = φ := by rw [hr]; exact sq_sqrt φ0
  have r1 : r ≤ 1 := by rw [hr]; exact sqrt_le_one.mpr φ1
  have V1 := I.V1
  rw [← hr] at V1 ⊢
  have x1 : ‖X‖ ≤ r * G := le_of_sq_le_sq (by rw [mul_pow, r2]; linarith [I.size, sq_nonneg ‖Z‖]) (by positivity)
  have z1 : ‖Z‖ ≤ r * G := le_of_sq_le_sq (by rw [mul_pow, r2]; linarith [I.size, sq_nonneg ‖X‖]) (by positivity)
  have p1 : |⟪u, X⟫| ≤ r * G := ((abs_real_inner_le_norm u X).trans (by rw [hu, one_mul])).trans x1
  obtain ⟨K, hK⟩ : ∃ K, K = r * G * (h * e * G ^ 2) := ⟨_, rfl⟩
  have K0 : 0 ≤ K := by rw [hK]; positivity
  have GG : h * e * G ≤ h * e * G ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  have hh : h * h ≤ h * e := mul_le_mul_of_nonneg_left he h0
  have hhe : h * (h * e) ≤ h * e := mul_le_of_le_one_left (by positivity) h1
  have a1 : ‖β • X + ε • Z + (η * ⟪u, X⟫) • u‖ ≤ (β + ε + η) * (r * G) := by
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
    rw [norm_smul, norm_smul, norm_smul, hu, mul_one, norm_mul, Real.norm_of_nonneg β0, Real.norm_of_nonneg ε0, Real.norm_of_nonneg η0, Real.norm_eq_abs]
    have := mul_le_mul_of_nonneg_left x1 β0
    have := mul_le_mul_of_nonneg_left z1 ε0
    have := mul_le_mul_of_nonneg_left p1 η0
    linarith
  have a2 : ‖(h / 2) • (h • V + rZ) + rX‖ ≤ 3 * (h * e * G) := by
    have b1 : ‖h • V + rZ‖ ≤ h * ((r + e) * G) + h * e * G := by
      refine (norm_add_le _ _).trans (add_le_add ?_ I.rZ1)
      rw [norm_smul, Real.norm_of_nonneg h0]; exact mul_le_mul_of_nonneg_left V1 h0
    refine (norm_add_le _ _).trans ((add_le_add (b := h / 2 * (h * ((r + e) * G) + h * e * G)) ?_ I.rX1).trans ?_)
    · rw [norm_smul, Real.norm_of_nonneg (by positivity)]; gcongr
    · have c1 : h * h * r ≤ h * e := (mul_le_of_le_one_right (by positivity) r1).trans hh
      have c2 : h / 2 * (h * ((r + e) * G) + h * e * G) + h ^ 2 * G = (h * h * r / 2 + h * (h * e) + h * h) * G := by ring
      rw [c2]
      calc _ ≤ (3 * (h * e)) * G := by gcongr; nlinarith [mul_nonneg h0 e0]
        _ = _ := by ring
  have a3 : ‖Z + ε • X‖ ≤ (1 + ε) * (r * G) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg ε0]
    have := mul_le_mul_of_nonneg_left x1 ε0
    linarith
  have t1 : |⟪β • X + ε • Z + (η * ⟪u, X⟫) • u, (h / 2) • (h • V + rZ) + rX⟫| ≤ 3 * (β + ε + η) * K := by
    refine (abs_real_inner_le_norm _ _).trans ((mul_le_mul a1 a2 (norm_nonneg _) (by positivity)).trans ?_)
    calc _ = 3 * (β + ε + η) * (r * G * (h * e * G)) := by ring
      _ ≤ _ := by rw [hK]; gcongr
  have t2 : |⟪Z + ε • X, rZ⟫| ≤ (1 + ε) * K := by
    refine (abs_real_inner_le_norm _ _).trans ((mul_le_mul a3 I.rZ1 (norm_nonneg _) (by positivity)).trans ?_)
    calc _ = (1 + ε) * (r * G * (h * e * G)) := by ring
      _ ≤ _ := by rw [hK]; gcongr
  have t3 : ∀ {y : ℝ} {k : ℝ}, |y| ≤ k * (h * e * G ^ 2) → |η * ⟪u, X⟫ * y| ≤ k * η * K := fun {y k} hy => by
    rw [abs_mul, abs_mul, abs_of_nonneg η0]
    calc _ ≤ η * (r * G) * (k * (h * e * G ^ 2)) := by gcongr
      _ = _ := by rw [hK]; ring
  have t4 : |⟪X, ru⟫| ≤ 1 * (h * e * G ^ 2) := by
    refine (abs_real_inner_le_norm _ _).trans ((mul_le_mul x1 I.ru1 (norm_nonneg _) (by positivity)).trans ?_)
    calc _ = r * (h * e * G ^ 2) := by ring
      _ ≤ _ := by gcongr
  have t5 : |⟪du, dX - h • Z⟫| ≤ 3 * (h * e * G ^ 2) := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    refine le_of_sq_le_sq ?_ (by positivity)
    calc (‖du‖ * ‖dX - h • Z‖) ^ 2 = ‖du‖ ^ 2 * ‖dX - h • Z‖ ^ 2 := by ring
      _ ≤ (h * G ^ 2) * (9 * (h ^ 3 * G ^ 2)) := by gcongr; exacts [I.u2, dXZ_le I h0 h1]
      _ = (3 * (h * h * G ^ 2)) ^ 2 := by ring
      _ ≤ _ := by gcongr
  have t6 : |h * ⟪h • W + ru, Z⟫| ≤ 2 * (h * e * G ^ 2) := by
    rw [abs_mul, abs_of_nonneg h0]
    have b1 : ‖h • W + ru‖ ≤ h * G + h * e * G := by
      refine (norm_add_le _ _).trans (add_le_add ?_ I.ru1)
      rw [norm_smul, Real.norm_of_nonneg h0]; exact mul_le_mul_of_nonneg_left I.W1 h0
    have b2 : ‖Z‖ ≤ G := z1.trans (mul_le_of_le_one_left G0 r1)
    calc h * |⟪h • W + ru, Z⟫| ≤ h * ((h * G + h * e * G) * G) := by
          gcongr; exact (abs_real_inner_le_norm _ _).trans (mul_le_mul b1 b2 (norm_nonneg _) (by positivity))
      _ = (h * h + h * (h * e)) * G ^ 2 := by ring
      _ ≤ (h * e + h * e) * G ^ 2 := by gcongr
      _ = _ := by ring
  have s1 := t3 t4
  have s2 := t3 t5
  have s3 := t3 t6
  have tot : |rem β ε η h X Z u W V du dX ru rZ rX| ≤ 3 * (β + ε + η) * K + (1 + ε) * K + 1 * η * K + 3 * η * K + 2 * η * K := by
    rw [rem]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add t1 t2)) s1)) s2)) s3)
  refine tot.trans (le_of_eq ?_)
  rw [hK]; ring

end bounds

/-- **Powers of the Lyapunov function after one step.** The drift is assumed to be at most `-c₀ φ + C₀ e²` (`LngDrift.drift_le`). -/
theorem inc_pow (q : ℕ) (β0 : 0 < β) (h2 : ε ^ 2 ≤ β / 2) (ε0 : 0 ≤ ε) (η0 : 0 ≤ η) {c₀ C₀ : ℝ} (hc : 0 < c₀) (C0 : 0 ≤ C₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (h e G : ℝ) (X Z u S T du dZ dX mu mZ mX ru rZ rX : E),
      Inc (phi β ε η X Z ⟪u, X⟫) h e G X Z (dirV γ u S) (difV γ Z u S T) du dZ dX mu mZ mX ru rZ rX → ‖u‖ = 1 → ‖u + du‖ = 1 →
      phi β ε η X Z ⟪u, X⟫ ≤ 1 → 0 ≤ h → h ≤ 1 → h ≤ e → 1 ≤ G →
      drift β ε η γ X Z u S T ≤ -(c₀ * phi β ε η X Z ⟪u, X⟫) + C₀ * e ^ 2 →
      phi β ε η (X + dX) (Z + dZ) ⟪u + du, X + dX⟫ ^ (q + 1) ≤ (1 - c₀ / 2 * h) * phi β ε η X Z ⟪u, X⟫ ^ (q + 1) +
        (q + 1) * phi β ε η X Z ⟪u, X⟫ ^ q * lin β ε η h X Z u mu mZ mX + C * h * ((e ^ 2) ^ (q + 1) * G ^ (8 * (q + 1))) := by
  obtain ⟨C, hC0, hC⟩ := LngPow.pow_step q hc C0
  obtain ⟨B, hB⟩ : ∃ B, B = 1 + 36 * (β + 1) + 4 * ε + 30 * η := ⟨_, rfl⟩
  have B1 : 1 ≤ B := by rw [hB]; linarith
  refine ⟨C * B ^ (2 * (q + 1)), by positivity, ?_⟩
  intro E _ _ h e G X Z u S T du dZ dX mu mZ mX ru rZ rX I hu hu' φ1 h0 h1 he G1 hD
  have φ0 := phi_nonneg β0 h2 η0 X Z ⟪u, X⟫
  have G4 : 1 ≤ G ^ 4 := one_le_pow₀ G1
  have G0 : 0 ≤ G := by linarith
  have e0 : 0 ≤ e := h0.trans he
  have Q := quad_le I β0 h2 η0 hu' φ0 φ1 h0 h1 he G1
  have R := rem_le I β0.le ε0 η0 hu φ0 φ1 h0 h1 he G1
  have key := hC (phi β ε η X Z ⟪u, X⟫) (phi β ε η (X + dX) (Z + dZ) ⟪u + du, X + dX⟫) (pol β ε η X Z ⟪u, X⟫ dX dZ (⟪u + du, X + dX⟫ - ⟪u, X⟫))
    (phi β ε η dX dZ (⟪u + du, X + dX⟫ - ⟪u, X⟫)) (lin β ε η h X Z u mu mZ mX)
    (rem β ε η h X Z u (dirV γ u S) (difV γ Z u S T) du dX ru rZ rX) (drift β ε η γ X Z u S T) h e (B * G ^ 4) φ0 φ1 h0 h1 he
    (one_le_mul_of_one_le_of_one_le B1 G4) (by rw [← phi_add]; congr 1; ring) (phi_nonneg β0 h2 η0 _ _ _) (pol_sq β0 h2 η0 _ _ _ _ _ _)
    (Q.trans (by
      have : 0 ≤ h * phi β ε η X Z ⟪u, X⟫ + e ^ 2 := by positivity
      have k : 36 * (β + 1) + 30 * η ≤ B := by rw [hB]; linarith
      gcongr)) (pol_eq I) hD (by
      have k : 1 + 3 * β + 4 * ε + 9 * η ≤ B := by rw [hB]; linarith
      have g : G ^ 3 ≤ G ^ 4 := pow_le_pow_right₀ G1 (by norm_num)
      rw [← sq_abs]
      calc _ ≤ (√(phi β ε η X Z ⟪u, X⟫) * (h * e * ((1 + 3 * β + 4 * ε + 9 * η) * G ^ 3))) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) R 2
        _ ≤ (√(phi β ε η X Z ⟪u, X⟫) * (h * e * (B * G ^ 4))) ^ 2 := by gcongr
        _ = _ := by rw [mul_pow, sq_sqrt φ0])
  refine key.trans (le_of_eq ?_)
  rw [mul_pow B, ← pow_mul G, show 4 * (2 * (q + 1)) = 8 * (q + 1) by ring]; ring

end RTS.LngInc
