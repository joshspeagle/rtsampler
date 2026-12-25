import RTS.LargeData.GaussianRates.EveryFrictionForm

/-!
# A form that is comparable with the energy, and small changes of the recursion (paper: `prop:near-gauss`)

`Gb = Gs + τ (cross form)` with `τ = 1 / (1 + Qh)` lies between `0.8 Gs` and `1.7 Gs` for every step size and friction, and one step of the reference chain
lowers it by at least `ρ Gs + e·(1 - A) e` with `ρ = 0.35 (1 - c²) τ` (`loss`). If the second moments `M` of another chain satisfy the same recursion up to
an error `R`, and `R` is a small multiple of this loss, then `M` is close to the second moments `Γ` of the reference chain (`perturb`). In the application the
bound of `R` contains the size of `M` itself. `closed` removes this dependence.
-/

open Real Finset
open scoped RealInnerProductSpace

namespace RTS.GsrLoss

open DampCov DampLimit GsrForm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {B : Type*} [Fintype B]
variable {p : B → ℝ} {K : B → E →L[ℝ] E} {A H J V : E →L[ℝ] E} {h c s q α m : ℝ}

/-- The weight of the cross form. -/
noncomputable def tw (h c α m : ℝ) : ℝ := 1 / (1 + Qh h c α m)

/-- The form. -/
noncomputable def Gb (A J V : E →L[ℝ] E) (h c α m : ℝ) (z : E × E) : ℝ := Gs J V z + tw h c α m * (0.8 * ((1 - c) / h) * Cr A J h c z)

/-- The rate at which the form is lost. -/
noncomputable def rl (h c α m : ℝ) : ℝ := 0.35 * (1 - c ^ 2) * tw h c α m

section form

variable (D : Dat p K A H J V h c s q α m)
include D

theorem tw_mem : 0 < tw h c α m ∧ tw h c α m ≤ 1 ∧ tw h c α m * Qh h c α m ≤ 1 ∧ 4 * (tw h c α m ^ 2 * Qh h c α m) ≤ 1 := by
  have Q := D.Qh0
  have d : 0 < 1 + Qh h c α m := by linarith
  refine ⟨by unfold tw; positivity, ?_, ?_, ?_⟩
  · rw [tw, div_le_one d]; linarith
  · rw [tw, div_mul_eq_mul_div, div_le_one d]; linarith
  · have : 4 * (tw h c α m ^ 2 * Qh h c α m) = 4 * Qh h c α m / (1 + Qh h c α m) ^ 2 := by unfold tw; field_simp
    rw [this, div_le_one (by positivity)]; nlinarith [sq_nonneg (1 - Qh h c α m)]

theorem rl_mem : 0 < rl h c α m ∧ rl h c α m ≤ 0.35 := by
  obtain ⟨t0, t1, -, -⟩ := tw_mem D
  have c0 := D.c0
  have c1 := D.c1
  have sp : 0 < 1 - c ^ 2 := by nlinarith
  constructor
  · unfold rl; positivity
  · unfold rl; nlinarith [sq_nonneg c, mul_nonneg sp.le (sub_nonneg.2 t1)]

/-- **The form is comparable with the energy**, with constants that do not depend on the step or the friction. -/
theorem ratio (z : E × E) : 0.8 * Gs J V z ≤ Gb A J V h c α m z ∧ Gb A J V h c α m z ≤ 1.7 * Gs J V z := by
  obtain ⟨u, b⟩ := z
  obtain ⟨t0, t1, tQ, tq⟩ := tw_mem D
  have Q0 := D.Qh0
  have U0 := D.U0 u
  have c1 : 0 < 1 - c := by linarith [D.c1]
  have h0 := D.st.h0
  obtain ⟨a1, a2⟩ := D.upper_aux u b
  have V1 := D.st.V_ge b
  have b0 := sq_nonneg ‖b‖
  obtain ⟨t, ht⟩ : ∃ t, t = tw h c α m := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = Qh h c α m := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = ⟪u, J u⟫ := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = ((1 - c) / h) * ⟪J u, c • b⟫ := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = 0.4 * ((1 - c) / h ^ 2) * ⟪J u, J u - c • A (J u)⟫ := ⟨_, rfl⟩
  have P0 : 0 ≤ P := by
    rw [hP, D.mean_form]
    have := D.A1 (J u)
    have := D.c0
    positivity
  have sX : X ^ 2 ≤ Q * U * ‖b‖ ^ 2 := by
    have k : ⟪J u, c • b⟫ ^ 2 ≤ ‖J u‖ ^ 2 * ‖b‖ ^ 2 := by
      have k1 := abs_real_inner_le_norm (J u) (c • b)
      rw [norm_smul, norm_eq_abs, abs_of_nonneg D.c0] at k1
      have k2 : |⟪J u, c • b⟫| ≤ ‖J u‖ * ‖b‖ := k1.trans (mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg b, D.c1]) (norm_nonneg _))
      rw [← sq_abs, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) k2 2
    calc X ^ 2 = ((1 - c) / h) ^ 2 * ⟪J u, c • b⟫ ^ 2 := by rw [hX, mul_pow]
      _ ≤ ((1 - c) / h) ^ 2 * (‖J u‖ ^ 2 * ‖b‖ ^ 2) := by gcongr
      _ = ((1 - c) / h) ^ 2 * ‖J u‖ ^ 2 * ‖b‖ ^ 2 := by ring
      _ ≤ _ := by rw [hQ, hU]; exact mul_le_mul_of_nonneg_right a2 b0
  have kX : (4 * (t * X)) ^ 2 ≤ (U + ‖b‖ ^ 2) ^ 2 := by
    have U1 : 0 ≤ U := by rw [hU]; exact U0
    have tq' : 4 * (t ^ 2 * Q) ≤ 1 := by rw [ht, hQ]; exact tq
    calc (4 * (t * X)) ^ 2 = 16 * t ^ 2 * X ^ 2 := by ring
      _ ≤ 16 * t ^ 2 * (Q * U * ‖b‖ ^ 2) := by gcongr
      _ = 4 * (4 * (t ^ 2 * Q)) * (U * ‖b‖ ^ 2) := by ring
      _ ≤ 4 * 1 * (U * ‖b‖ ^ 2) := by gcongr
      _ ≤ _ := by nlinarith [sq_nonneg (U - ‖b‖ ^ 2)]
  have kk := abs_le_of_sq_le_sq' kX (by rw [hU]; positivity)
  have e : Gb A J V h c α m (u, b) = U + ⟪b, V b⟫ + (t * P - 0.8 * (t * X) + t * (0.4 * (c * (1 - c)) * U)) := by
    rw [Gb, D.cr_eq, ← hP, ← hX, ← ht, ← hU, Gs, ← hU]; ring
  have g1 : 0 ≤ t * P := mul_nonneg (by rw [ht]; exact t0.le) P0
  have g2 : t * P ≤ 0.4 * U := by
    calc t * P ≤ t * (0.4 * Q * U) := mul_le_mul_of_nonneg_left (by rw [hP, hQ, hU]; exact a1) (by rw [ht]; exact t0.le)
      _ = 0.4 * (t * Q) * U := by ring
      _ ≤ 0.4 * 1 * U := by rw [hU, ht, hQ]; gcongr
      _ = _ := by ring
  have cU : 0 ≤ 0.4 * (c * (1 - c)) * U := by rw [hU]; have := D.c0; positivity
  have g3 : 0 ≤ t * (0.4 * (c * (1 - c)) * U) := mul_nonneg (by rw [ht]; exact t0.le) cU
  have g4 : t * (0.4 * (c * (1 - c)) * U) ≤ 0.1 * U := by
    calc _ ≤ 1 * (0.4 * (c * (1 - c)) * U) := mul_le_mul_of_nonneg_right (by rw [ht]; exact t1) cU
      _ ≤ _ := by rw [one_mul, hU]; exact mul_le_mul_of_nonneg_right D.cc U0
  rw [e]
  simp only [Gs, ← hU]
  constructor <;> linarith [kk.1, kk.2]

/-- **The loss in one step.** -/
theorem loss (z : E × E) : rl h c α m * Gs J V z + (2 * ⟪ee h c z - A (ee h c z), ee h c z⟫ - chi p K A (ee h c z) / (1 - q / 4)) ≤
    Gb A J V h c α m z - Op p K H h c (Gb A J V h c α m) z := by
  have S := D.st
  obtain ⟨t0, t1, -, -⟩ := tw_mem D
  have c0 := D.c0
  have c1 := D.c1
  have s2 : s ^ 2 = 1 - c ^ 2 := by linarith [S.cs1]
  have sp : 0 < 1 - c ^ 2 := by nlinarith
  obtain ⟨u, b⟩ := z
  obtain ⟨e, he⟩ : ∃ e, e = ee h c (u, b) := ⟨_, rfl⟩
  have e1 : Op p K H h c (Gb A J V h c α m) (u, b) = Op p K H h c (Gs J V) (u, b) +
      tw h c α m * (0.8 * ((1 - c) / h) * Op p K H h c (Cr A J h c) (u, b)) := by
    unfold Gb; rw [Op_add, Op_mul, Op_mul]
  have a1 := S.above (u, b)
  have a3 := cross S (u, b)
  rw [← he] at a1 a3 ⊢
  simp only at a1 a3
  have n1 : ⟪e, e + c • A e⟫ ≤ (1 + c) * ‖e‖ ^ 2 := by
    have k := D.A1 e
    rw [inner_sub_left, real_inner_self_eq_norm_sq, S.sA] at k
    rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]; nlinarith
  have n2 : ‖e‖ ^ 2 ≤ 0.12 * ⟪u, J u⟫ + 1.5 * ‖b‖ ^ 2 := by
    have k : ‖e‖ ≤ h / 2 * ‖u‖ + ‖b‖ := by
      rw [he, ee]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, norm_eq_abs, norm_eq_abs, abs_of_pos (half_pos S.h0), abs_of_nonneg c0]
      nlinarith [norm_nonneg b]
    have k2 := D.u_le u
    have k3 : ‖e‖ ^ 2 ≤ (h / 2 * ‖u‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) k 2
    nlinarith [sq_nonneg (h * ‖u‖ - ‖b‖)]
  have hh := S.h0
  have w : 0.8 * ((1 - c) / h) * (h * (1 + c) / 2) = 0.4 * (1 - c ^ 2) := by field_simp; ring
  have w2 : 0.8 * ((1 - c) / h) * (h / 2) = 0.4 * (1 - c) := by field_simp; ring
  have P := S.V_ge b
  have U := D.U0 u
  have k1 : 0.8 * ((1 - c) / h) * Op p K H h c (Cr A J h c) (u, b) = 0.8 * ((1 - c) / h) * Cr A J h c (u, b) -
      0.4 * (1 - c ^ 2) * ⟪u, J u⟫ + 0.4 * (1 - c) * ⟪e, e + c • A e⟫ := by rw [a3, ← w, ← w2]; ring
  have k2 : 0.4 * (1 - c) * ⟪e, e + c • A e⟫ ≤ 0.4 * (1 - c ^ 2) * (0.12 * ⟪u, J u⟫ + 1.5 * ‖b‖ ^ 2) := by
    calc _ ≤ 0.4 * (1 - c) * ((1 + c) * ‖e‖ ^ 2) := mul_le_mul_of_nonneg_left n1 (by linarith)
      _ = 0.4 * (1 - c ^ 2) * ‖e‖ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left n2 (by linarith)
  -- the cross form gains the position and loses a part of the velocity
  have k3 : tw h c α m * (0.4 * (1 - c ^ 2) * ⟪u, J u⟫ - 0.4 * (1 - c) * ⟪e, e + c • A e⟫) ≥
      tw h c α m * ((1 - c ^ 2) * (0.352 * ⟪u, J u⟫ - 0.6 * ‖b‖ ^ 2)) := mul_le_mul_of_nonneg_left (by linarith) t0.le
  have b0 : 0 ≤ ⟪b, V b⟫ := (sq_nonneg _).trans P
  have k4 : tw h c α m * ((1 - c ^ 2) * (0.6 * ‖b‖ ^ 2)) + tw h c α m * ((1 - c ^ 2) * (0.35 * ⟪b, V b⟫)) ≤ (1 - c ^ 2) * ⟪b, V b⟫ := by
    have j : 0 ≤ (1 - c ^ 2) * (0.6 * ‖b‖ ^ 2 + 0.35 * ⟪b, V b⟫) := mul_nonneg sp.le (by positivity)
    calc _ = tw h c α m * ((1 - c ^ 2) * (0.6 * ‖b‖ ^ 2 + 0.35 * ⟪b, V b⟫)) := by ring
      _ ≤ 1 * ((1 - c ^ 2) * (0.6 * ‖b‖ ^ 2 + 0.35 * ⟪b, V b⟫)) := mul_le_mul_of_nonneg_right t1 j
      _ ≤ _ := by rw [one_mul]; exact mul_le_mul_of_nonneg_left (by linarith) sp.le
  have k5 : 0 ≤ tw h c α m * ((1 - c ^ 2) * (0.002 * ⟪u, J u⟫)) := mul_nonneg t0.le (mul_nonneg sp.le (by linarith))
  rw [e1, k1, Gb, rl]
  rw [s2] at a1
  simp only [Gs] at a1 ⊢
  linarith

theorem loss_nonneg (z : E × E) : 0 ≤ Gs J V z := D.st.Gs_nonneg z

/-- One step makes the form smaller by a fixed factor. -/
theorem shrink (z : E × E) : Op p K H h c (Gb A J V h c α m) z ≤ (1 - rl h c α m / 1.7) * Gb A J V h c α m z := by
  have a := loss D z
  have b := D.chi (ee h c z)
  have r := (rl_mem D).1
  have k := mul_le_mul_of_nonneg_left (ratio D z).2 (div_pos r (by norm_num : (0 : ℝ) < 1.7)).le
  have e : rl h c α m / 1.7 * (1.7 * Gs J V z) = rl h c α m * Gs J V z := by field_simp
  rw [e] at k
  linarith

/-- **A small change of the recursion** changes the second moments by a small multiple of the form. -/
theorem perturb {F R : E × E → ℝ} {η C : ℝ} (eF : ∀ z, F z = Op p K H h c F z + R z) (η0 : 0 ≤ η) (C0 : 0 ≤ C)
    (hR : ∀ z, |R z| ≤ η * (Gb A J V h c α m z - Op p K H h c (Gb A J V h c α m) z)) (hF : ∀ z, |F z| ≤ C * Gs J V z) (z : E × E) :
    |F z| ≤ 1.7 * η * Gs J V z := by
  obtain ⟨r0, r1⟩ := rl_mem D
  obtain ⟨r, hr⟩ : ∃ r, r = 1 - rl h c α m / 1.7 := ⟨_, rfl⟩
  have r2 : 0 ≤ r := by rw [hr]; have : rl h c α m / 1.7 ≤ 1 := by rw [div_le_one (by norm_num)]; linarith
                        linarith
  have r3 : r < 1 := by rw [hr]; linarith [div_pos r0 (by norm_num : (0 : ℝ) < 1.7)]
  have ind : ∀ k : ℕ, ∀ z, |F z| ≤ (η + C / 0.8 * r ^ k) * Gb A J V h c α m z := by
    intro k
    induction k with
    | zero =>
      intro z
      have g := (ratio D z).1
      have g0 := D.st.Gs_nonneg z
      have : C * Gs J V z ≤ C / 0.8 * Gb A J V h c α m z := by
        calc C * Gs J V z = C / 0.8 * (0.8 * Gs J V z) := by field_simp
          _ ≤ _ := by gcongr
      have g1 : 0 ≤ η * Gb A J V h c α m z := mul_nonneg η0 (by linarith)
      rw [pow_zero, mul_one, add_mul]
      linarith [hF z]
    | succ k ih =>
      intro z
      have a : |Op p K H h c F z| ≤ (η + C / 0.8 * r ^ k) * Op p K H h c (Gb A J V h c α m) z := by
        rw [← Op_mul]
        refine abs_le.mpr ⟨?_, D.st.Op_mono (fun z => (abs_le.mp (ih z)).2) z⟩
        have := D.st.Op_mono (fun z => (abs_le.mp (ih z)).1) z
        have e : Op p K H h c (fun z => -((η + C / 0.8 * r ^ k) * Gb A J V h c α m z)) z =
            -Op p K H h c (fun z => (η + C / 0.8 * r ^ k) * Gb A J V h c α m z) z := by
          simp only [Op, mul_neg, sum_neg_distrib]
        rwa [e] at this
      have b : C / 0.8 * r ^ k * Op p K H h c (Gb A J V h c α m) z ≤ C / 0.8 * r ^ k * (r * Gb A J V h c α m z) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [hr]; exact shrink D z
      have d := hR z
      rw [eF z]
      refine (abs_add_le _ _).trans ?_
      rw [pow_succ]
      linarith
  have lim : Filter.Tendsto (fun k : ℕ => (η + C / 0.8 * r ^ k) * Gb A J V h c α m z) Filter.atTop (nhds ((η + C / 0.8 * 0) * Gb A J V h c α m z)) :=
    ((((tendsto_pow_atTop_nhds_zero_of_lt_one r2 r3).const_mul _).const_add _).mul_const _)
  have := ge_of_tendsto' lim fun k => ind k z
  rw [mul_zero, add_zero] at this
  refine this.trans ?_
  calc η * Gb A J V h c α m z ≤ η * (1.7 * Gs J V z) := mul_le_mul_of_nonneg_left (ratio D z).2 η0
    _ = _ := by ring

/-- **The second moments of the two chains are close.** The error `R` is bounded by `k η` times the loss for every `k ≥ 1` with `M ≤ k Gs`. -/
theorem closed (mar : ∀ e, chi p K A e / (1 - q / 4) ≤ ⟪e - A e, e⟫) {M Γ N₀ R : E × E → ℝ} (eM : ∀ z, M z = Op p K H h c M z + N₀ z + R z)
    (eΓ : ∀ z, Γ z = Op p K H h c Γ z + N₀ z) (M0 : ∀ z, 0 ≤ M z) (Γ0 : ∀ z, 0 ≤ Γ z) {a C η : ℝ} (a1 : 1 ≤ a) (hΓ : ∀ z, Γ z ≤ a * Gs J V z)
    (hC : ∀ z, M z ≤ C * Gs J V z) (η0 : 0 ≤ η) (η1 : 1.7 * η ≤ 1 / 4)
    (hR : ∀ k, 1 ≤ k → (∀ z, M z ≤ k * Gs J V z) → ∀ z, |R z| ≤ k * η * (rl h c α m * Gs J V z + ⟪ee h c z - A (ee h c z), ee h c z⟫)) (z : E × E) :
    |M z - Γ z| ≤ 2.3 * a * η * Gs J V z := by
  have g0 := fun z => D.st.Gs_nonneg z
  have one : ∀ k, 1 ≤ k → (∀ z, M z ≤ k * Gs J V z) → ∀ z, |M z - Γ z| ≤ 1.7 * (k * η) * Gs J V z := fun k k1 hk => by
    refine perturb D (F := fun z => M z - Γ z) (R := R) (C := k + a) (fun z => ?_) (by positivity) (by linarith) (fun z => ?_) fun z => ?_
    · rw [Op_sub, eM z, eΓ z]; ring
    · refine (hR k k1 hk z).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have := loss D z
      have := mar (ee h c z)
      linarith
    · rw [abs_le]
      have := hk z
      have := hΓ z
      constructor <;> nlinarith [M0 z, Γ0 z, g0 z, mul_nonneg (by linarith : 0 ≤ k) (g0 z), mul_nonneg (by linarith : 0 ≤ a) (g0 z)]
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = 1.7 * η := ⟨_, rfl⟩
  have θ0 : 0 ≤ θ := by rw [hθ]; positivity
  have θ1 : θ ≤ 1 / 4 := by rw [hθ]; exact η1
  obtain ⟨k₀, hk⟩ : ∃ k₀, k₀ = a / (1 - θ) := ⟨_, rfl⟩
  have n0 : (1 - θ) ≠ 0 := by linarith
  have fix : a + θ * k₀ = k₀ := by rw [hk]; field_simp; ring
  have k1 : 1 ≤ k₀ := by rw [← fix]; nlinarith [mul_nonneg θ0 (div_nonneg (by linarith : 0 ≤ a) (by linarith : 0 ≤ 1 - θ))]
  have ind : ∀ j : ℕ, ∀ z, M z ≤ (k₀ + |C| * θ ^ j) * Gs J V z := by
    intro j
    induction j with
    | zero =>
      intro z
      refine (hC z).trans (mul_le_mul_of_nonneg_right ?_ (g0 z))
      rw [pow_zero, mul_one]; linarith [le_abs_self C]
    | succ j ih =>
      intro z
      have w : 0 ≤ |C| * θ ^ j := by positivity
      have := (abs_le.mp (one (k₀ + |C| * θ ^ j) (by linarith) ih z)).2
      have b := hΓ z
      have e : (k₀ + |C| * θ ^ (j + 1)) * Gs J V z = a * Gs J V z + 1.7 * ((k₀ + |C| * θ ^ j) * η) * Gs J V z := by
        have : k₀ + |C| * θ ^ (j + 1) = a + θ * (k₀ + |C| * θ ^ j) := by rw [pow_succ]; linarith
        rw [this, hθ]; ring
      rw [e]; linarith
  have top : ∀ z, M z ≤ k₀ * Gs J V z := fun z => by
    have lim : Filter.Tendsto (fun j : ℕ => (k₀ + |C| * θ ^ j) * Gs J V z) Filter.atTop (nhds ((k₀ + |C| * 0) * Gs J V z)) :=
      ((((tendsto_pow_atTop_nhds_zero_of_lt_one θ0 (by linarith)).const_mul _).const_add _).mul_const _)
    have := ge_of_tendsto' lim fun j => ind j z
    rwa [mul_zero, add_zero] at this
  refine (one k₀ k1 top z).trans (mul_le_mul_of_nonneg_right ?_ (g0 z))
  have : k₀ ≤ 4 / 3 * a := by rw [hk, div_le_iff₀ (by linarith)]; nlinarith
  nlinarith [mul_nonneg η0 (by linarith : 0 ≤ a), mul_le_mul_of_nonneg_right this η0]

end form

end RTS.GsrLoss
