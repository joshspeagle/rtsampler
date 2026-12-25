import RTS.Basics.Analysis.OdeInitialValue
import RTS.Dynamics.ProductTargets.CoordinateLeapfrogLaw

/-!
# The free motion of one coordinate (paper: `res:mean-field`)

`Po L l l1`: a potential `L` with the derivatives `l`, `l1`, where `|l| + |l1| ≤ C + ε L` for every `ε > 0` with a
constant `C` that depends on `ε`, and `exp (-θ L)` is integrable for some `θ < 1`. Even polynomials with a positive
leading coefficient satisfy this. `phi t z` is the flow of `x' = v`, `v' = -l x`, and `J t z y` its derivative in the
start `z` in the direction `y`. Both are jointly continuous, and `J` grows more slowly than `exp (ε E)` for every `ε`,
where `E` is the energy.
-/

open Real Set Filter Topology Metric MeasureTheory
open scoped NNReal

namespace RTS.MeanFree

open FlowDiff PairLaw

abbrev Z := ℝ × ℝ

section general

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Gronwall's inequality in both directions of time. -/
theorem gron {f f' : ℝ → V} {K T : ℝ} (hf : ∀ s, |s| ≤ T → HasDerivAt f (f' s) s)
    (hb : ∀ s, |s| ≤ T → ‖f' s‖ ≤ K * ‖f s‖) {t : ℝ} (ht : |t| ≤ T) : ‖f t‖ ≤ ‖f 0‖ * exp (K * |t|) := by
  have main : ∀ (g g' : ℝ → V) (r : ℝ), 0 ≤ r → (∀ s ∈ Icc 0 r, HasDerivAt g (g' s) s) →
      (∀ s ∈ Icc 0 r, ‖g' s‖ ≤ K * ‖g s‖) → ‖g r‖ ≤ ‖g 0‖ * exp (K * r) := by
    intro g g' r hr hg hb
    have := norm_le_gronwallBound_of_norm_deriv_right_le (f := g) (f' := g') (δ := ‖g 0‖) (K := K) (ε := 0) (a := 0) (b := r)
      (fun s hs => (hg s hs).continuousAt.continuousWithinAt) (fun s hs => (hg s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt) le_rfl
      (fun s hs => by rw [add_zero]; exact hb s ⟨hs.1, hs.2.le⟩) r ⟨hr, le_rfl⟩
    rwa [gronwallBound_ε0, sub_zero] at this
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h] at ht ⊢
    exact main f f' t h (fun s hs => hf s (by rw [abs_of_nonneg hs.1]; linarith [hs.2]))
      fun s hs => hb s (by rw [abs_of_nonneg hs.1]; linarith [hs.2])
  · rw [abs_of_nonpos h] at ht ⊢
    have := main (fun s => f (-s)) (fun s => -f' (-s)) (-t) (by linarith) (fun s hs => by
      simpa [Function.comp_def] using (hf (-s) (by rw [abs_neg, abs_of_nonneg hs.1]; linarith [hs.2])).scomp s
        (hasDerivAt_neg s))
      fun s hs => by rw [norm_neg]; exact hb _ (by rw [abs_neg, abs_of_nonneg hs.1]; linarith [hs.2])
    simpa using this

/-- Two global solutions with the same start agree. -/
theorem unique_sol {F : V → V} (hF : ∀ ρ, ∃ K, LipschitzOnWith K F (closedBall 0 ρ)) {y₁ y₂ : ℝ → V}
    (h1 : ∀ t, HasDerivAt y₁ (F (y₁ t)) t) (h2 : ∀ t, HasDerivAt y₂ (F (y₂ t)) t) (h0 : y₁ 0 = y₂ 0) (t : ℝ) : y₁ t = y₂ t := by
  have c1 : Continuous y₁ := continuous_iff_continuousAt.mpr fun t => (h1 t).continuousAt
  have c2 : Continuous y₂ := continuous_iff_continuousAt.mpr fun t => (h2 t).continuousAt
  obtain ⟨r1, b1⟩ := (isCompact_Icc (a := -|t|) (b := |t|)).exists_bound_of_continuousOn c1.continuousOn
  obtain ⟨r2, b2⟩ := (isCompact_Icc (a := -|t|) (b := |t|)).exists_bound_of_continuousOn c2.continuousOn
  obtain ⟨K, hK⟩ := hF (max r1 r2)
  have := gron (f := fun t => y₁ t - y₂ t) (f' := fun t => F (y₁ t) - F (y₂ t)) (K := K) (T := |t|)
    (fun s _ => (h1 s).fun_sub (h2 s)) (fun s hs => by
      rw [← dist_eq_norm, ← dist_eq_norm]
      exact hK.dist_le_mul _ (by simpa using (b1 s (abs_le.mp hs)).trans (le_max_left _ _)) _
        (by simpa using (b2 s (abs_le.mp hs)).trans (le_max_right _ _))) le_rfl
  rw [h0, sub_self, norm_zero, zero_mul] at this
  exact sub_eq_zero.mp (norm_le_zero_iff.mp this)

/-- Global solutions depend continuously on time and start. -/
theorem cont_sol {F : V → V} (hF : ∀ ρ, ∃ K, LipschitzOnWith K F (closedBall 0 ρ)) {S : V → ℝ → V} (h0 : ∀ a, S a 0 = a)
    (hS : ∀ a t, HasDerivAt (S a) (F (S a t)) t) (hb : ∀ ρ T, ∃ M, ∀ a, ‖a‖ ≤ ρ → ∀ t, |t| ≤ T → ‖S a t‖ ≤ M) :
    Continuous fun p : ℝ × V => S p.2 p.1 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, a₀⟩
  obtain ⟨M, hM⟩ := hb (‖a₀‖ + 1) (|t₀| + 1)
  obtain ⟨K, hK⟩ := hF M
  have ct : Continuous (S a₀) := continuous_iff_continuousAt.mpr fun t => (hS a₀ t).continuousAt
  have key : ∀ a, ‖a‖ ≤ ‖a₀‖ + 1 → ∀ t, |t| ≤ |t₀| + 1 → ‖S a t - S a₀ t‖ ≤ ‖a - a₀‖ * exp (K * (|t₀| + 1)) :=
    fun a ha t ht => by
    have := gron (f := fun t => S a t - S a₀ t) (f' := fun t => F (S a t) - F (S a₀ t)) (K := K) (T := |t₀| + 1)
      (fun s _ => (hS a s).fun_sub (hS a₀ s)) (fun s hs => by
        rw [← dist_eq_norm, ← dist_eq_norm]
        exact hK.dist_le_mul _ (by simpa using hM a ha s hs) _ (by simpa using hM a₀ (by linarith) s hs)) ht
    simp only [h0] at this
    exact this.trans (by gcongr)
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have lim : Tendsto (fun p : ℝ × V => ‖p.2 - a₀‖ * exp (K * (|t₀| + 1)) + ‖S a₀ p.1 - S a₀ t₀‖) (𝓝 (t₀, a₀)) (𝓝 0) := by
    have c : Continuous fun p : ℝ × V => ‖p.2 - a₀‖ * exp (K * (|t₀| + 1)) + ‖S a₀ p.1 - S a₀ t₀‖ := by fun_prop
    simpa using c.tendsto (t₀, a₀)
  have e1 : ∀ᶠ p : ℝ × V in 𝓝 (t₀, a₀), |p.1| < |t₀| + 1 :=
    (continuous_abs.comp continuous_fst).continuousAt.eventually_lt continuousAt_const (by simp)
  have e2 : ∀ᶠ p : ℝ × V in 𝓝 (t₀, a₀), ‖p.2‖ < ‖a₀‖ + 1 :=
    (continuous_norm.comp continuous_snd).continuousAt.eventually_lt continuousAt_const (by simp)
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ lim
  filter_upwards [e1, e2] with p h1 h2
  have := norm_sub_le_norm_sub_add_norm_sub (S p.2 p.1) (S a₀ p.1) (S a₀ t₀)
  linarith [key p.2 h2.le p.1 h1.le]

theorem lip_ball [ProperSpace V] {F : V → V} (hF : ContDiff ℝ 1 F) (ρ : ℝ) : ∃ K, LipschitzOnWith K F (closedBall 0 ρ) :=
  (hF.locallyLipschitz.locallyLipschitzOn).exists_lipschitzOnWith_of_compact (isCompact_closedBall _ _)

end general

/-- The assumptions on the potential of one coordinate. -/
structure Po (L l l1 : ℝ → ℝ) : Prop where
  d0 : ∀ x, HasDerivAt L (l x) x
  d1 : ∀ x, HasDerivAt l (l1 x) x
  c1 : ContDiff ℝ 1 l1
  gr : ∀ ε > 0, ∃ C, ∀ x, |l x| + |l1 x| ≤ C + ε * L x
  int : ∃ θ ∈ Ioo (0 : ℝ) 1, Integrable fun x => exp (-(θ * L x))

variable {L l l1 : ℝ → ℝ}

/-- The field of the free motion. -/
def X (l : ℝ → ℝ) (z : Z) : Z := (z.2, -l z.1)

/-- Its derivative. -/
noncomputable def DX (l1 : ℝ → ℝ) (z : Z) : Z →L[ℝ] Z :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (-(l1 z.1 • ContinuousLinearMap.fst ℝ ℝ ℝ))

theorem DX_apply (z y : Z) : DX l1 z y = (y.2, -l1 z.1 * y.1) := by
  change (y.2, -(l1 z.1 * y.1)) = _
  rw [neg_mul]

theorem fst_deriv {γ : ℝ → Z} {v : Z} {s : Set ℝ} {t : ℝ} (h : HasDerivWithinAt γ v s t) :
    HasDerivWithinAt (fun t => (γ t).1) v.1 s t := by
  simpa [Function.comp_def] using (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t h

theorem snd_deriv {γ : ℝ → Z} {v : Z} {s : Set ℝ} {t : ℝ} (h : HasDerivWithinAt γ v s t) :
    HasDerivWithinAt (fun t => (γ t).2) v.2 s t := by
  simpa [Function.comp_def] using (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t h

namespace Po

variable (P : Po L l l1)
include P

theorem low : ∃ b, ∀ x, b ≤ L x := by
  obtain ⟨C, hC⟩ := P.gr 1 one_pos
  exact ⟨-C, fun x => by linarith [hC x, abs_nonneg (l x), abs_nonneg (l1 x)]⟩

theorem cl1 : Continuous l1 := P.c1.continuous

theorem Cl : ContDiff ℝ 2 l := by
  have e : deriv l = l1 := funext fun x => (P.d1 x).deriv
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
  exact ⟨fun x => (P.d1 x).differentiableAt, by simp, by rw [e]; exact P.c1⟩

theorem cl : Continuous l := P.Cl.continuous

theorem cL : Continuous L := continuous_iff_continuousAt.mpr fun x => (P.d0 x).continuousAt

theorem cX : ContDiff ℝ 1 (X l) := by
  have := P.Cl.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  exact contDiff_snd.prodMk (this.comp contDiff_fst).neg

theorem dX (z : Z) : HasFDerivAt (X l) (DX l1 z) z := by
  have h1 : HasFDerivAt (fun z : Z => z.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) z := hasFDerivAt_snd
  have h2 : HasFDerivAt (fun z : Z => -l z.1) (-(l1 z.1 • ContinuousLinearMap.fst ℝ ℝ ℝ)) z :=
    ((P.d1 z.1).comp_hasFDerivAt z (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := z))).neg
  exact h1.prodMk h2

theorem cDX : Continuous (DX l1) := by
  have c := P.cl1
  have : Continuous fun z : Z => (ContinuousLinearMap.prodₗᵢ ℝ (𝕜 := ℝ) (E := Z) (F := ℝ) (G := ℝ))
      ((ContinuousLinearMap.snd ℝ ℝ ℝ), -(l1 z.1 • ContinuousLinearMap.fst ℝ ℝ ℝ)) := by fun_prop
  exact this

theorem cEn : Continuous (En L) := by have := P.cL; unfold En; fun_prop

/-- The free motion exists for all times. -/
theorem exists_sol (z : Z) : ∃ y : ℝ → Z, y 0 = z ∧ ∀ t, HasDerivAt y (X l (y t)) t := by
  obtain ⟨b, hb⟩ := P.low
  refine glue (lip_ball P.cX) fun T hT => ?_
  obtain ⟨w, hw⟩ : ∃ w, w = √(2 * (En L z - b)) := ⟨_, rfl⟩
  have w0 : 0 ≤ w := by rw [hw]; positivity
  obtain ⟨χ, h1, h01, -, K, M, hK, hM⟩ := cutoff P.cX (r := |z.1| + T * w + w + 1) (by positivity)
  obtain ⟨y, y0, hy⟩ := exists_bounded hK hM z (t₀ := -T) (t₁ := T) (by linarith) hT.le
  have m0 : (0 : ℝ) ∈ Icc (-T) T := ⟨by linarith, hT.le⟩
  have hE : ∀ t ∈ Icc (-T) T, En L (y t) = En L z := fun t ht => by
    have d : ∀ t ∈ Icc (-T) T, HasDerivWithinAt (fun t => En L (y t)) 0 (Icc (-T) T) t := fun t ht => by
      have a := fst_deriv (hy t ht)
      have c := snd_deriv (hy t ht)
      have := ((P.d0 (y t).1).comp_hasDerivWithinAt t a).fun_add ((c.fun_pow 2).div_const 2)
      refine this.congr_deriv ?_
      simp only [X, Prod.smul_mk, smul_eq_mul]; ring
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) d (fun t _ => by simp) (convex_Icc _ _) m0 ht
    rw [zero_mul, y0] at this
    exact sub_eq_zero.mp (norm_le_zero_iff.mp this)
  have hv : ∀ t ∈ Icc (-T) T, |(y t).2| ≤ w := fun t ht => by
    rw [hw]; refine abs_le_sqrt ?_
    have := hE t ht
    have h2 := hb (y t).1
    simp only [En] at this ⊢
    linarith
  have hx : ∀ t ∈ Icc (-T) T, |(y t).1 - z.1| ≤ T * w := fun t ht => by
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := w) (fun t ht => fst_deriv (hy t ht)) (fun t ht => by
      simp only [X, Prod.smul_mk, smul_eq_mul, norm_mul, norm_eq_abs]
      have a := h01 (y t)
      rw [abs_of_nonneg a.1]
      nlinarith [hv t ht, abs_nonneg (y t).2]) (convex_Icc _ _) m0 ht
    rw [y0, norm_eq_abs, sub_zero, norm_eq_abs] at this
    refine this.trans ?_
    rw [mul_comm]; gcongr
    exact abs_le.mpr ht
  refine ⟨y, y0, fun t ht => ?_⟩
  have ht' := Ioo_subset_Icc_self ht
  have := (hy t ht').hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  rwa [h1 (y t), one_smul] at this
  rw [Prod.norm_def, norm_eq_abs, norm_eq_abs]
  have a1 := hx t ht'
  have a2 := hv t ht'
  have a3 := abs_sub_abs_le_abs_sub (y t).1 z.1
  have a4 : 0 ≤ T * w := by positivity
  exact max_le (by linarith) (by linarith [abs_nonneg z.1])

end Po

open Classical in
/-- The flow of the free motion. -/
noncomputable def phi (l : ℝ → ℝ) (t : ℝ) (z : Z) : Z :=
  if h : ∃ y : ℝ → Z, y 0 = z ∧ ∀ t, HasDerivAt y (X l (y t)) t then h.choose t else z

open Classical in
/-- The derivative of the flow in the start, in the direction `y`. -/
noncomputable def J (l l1 : ℝ → ℝ) (t : ℝ) (z y : Z) : Z :=
  if h : ∃ w : ℝ → Z, w 0 = y ∧ ∀ t, HasDerivAt w (DX l1 (phi l t z) (w t)) t then h.choose t else y

section

variable (P : Po L l l1)
include P

theorem phi_spec (z : Z) : phi l 0 z = z ∧ ∀ t, HasDerivAt (fun t => phi l t z) (X l (phi l t z)) t := by
  have h := P.exists_sol z
  have e : (fun t => phi l t z) = h.choose := by funext t; simp only [phi, dif_pos h]
  have e0 : phi l 0 z = h.choose 0 := congrFun e 0
  refine ⟨e0.trans h.choose_spec.1, fun t => ?_⟩
  have := h.choose_spec.2 t
  rwa [← e] at this

theorem phi_zero (z : Z) : phi l 0 z = z := (phi_spec P z).1

theorem phi_deriv (z : Z) (t : ℝ) : HasDerivAt (fun t => phi l t z) (X l (phi l t z)) t := (phi_spec P z).2 t

theorem phi_add (s t : ℝ) (z : Z) : phi l (s + t) z = phi l t (phi l s z) :=
  unique_sol (lip_ball P.cX) (y₁ := fun t => phi l (s + t) z) (y₂ := fun t => phi l t (phi l s z))
    (fun t => (phi_deriv P z (s + t)).comp_const_add s t) (fun t => phi_deriv P _ t) (by
      beta_reduce; rw [add_zero, phi_zero P]) t

/-- The energy is conserved. -/
theorem phi_en (t : ℝ) (z : Z) : En L (phi l t z) = En L z := by
  have d : ∀ t, HasDerivAt (fun t => En L (phi l t z)) 0 t := fun t => by
    have a := fst_deriv (phi_deriv P z t).hasDerivWithinAt (s := univ)
    have c := snd_deriv (phi_deriv P z t).hasDerivWithinAt (s := univ)
    rw [hasDerivWithinAt_univ] at a c
    have := ((P.d0 (phi l t z).1).comp t a).fun_add ((c.fun_pow 2).div_const 2)
    refine this.congr_deriv ?_
    simp only [X]; ring
  have := is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) t 0
  beta_reduce at this
  rwa [phi_zero P] at this

theorem phi_cont_time (z : Z) : Continuous fun t => phi l t z :=
  continuous_iff_continuousAt.mpr fun t => (phi_deriv P z t).continuousAt

theorem J_spec (z y : Z) : J l l1 0 z y = y ∧ ∀ t, HasDerivAt (fun t => J l l1 t z y) (DX l1 (phi l t z) (J l l1 t z y)) t := by
  have h : ∃ w : ℝ → Z, w 0 = y ∧ ∀ t, HasDerivAt w (DX l1 (phi l t z) (w t)) t :=
    linear_exists (P.cDX.comp (phi_cont_time P z)) y
  have e : (fun t => J l l1 t z y) = h.choose := by funext t; simp only [J, dif_pos h]
  have e0 : J l l1 0 z y = h.choose 0 := congrFun e 0
  refine ⟨e0.trans h.choose_spec.1, fun t => ?_⟩
  have := h.choose_spec.2 t
  rwa [← e] at this

/-- The derivative of the flow grows more slowly than `exp (ε E)`. -/
theorem J_bound {ε C : ℝ} (e0 : 0 ≤ ε) (hC : ∀ x, |l x| + |l1 x| ≤ C + ε * L x) (t : ℝ) (z y : Z) :
    ‖J l l1 t z y‖ ≤ ‖y‖ * exp ((1 + C + ε * En L z) * |t|) := by
  have := gron (f := fun t => J l l1 t z y) (K := 1 + C + ε * En L z) (T := |t|) (fun s _ => (J_spec P z y).2 s)
    (fun s _ => by
      have a := hC (phi l s z).1
      have b : L (phi l s z).1 ≤ En L z := by
        rw [← phi_en P s z, En]; nlinarith [sq_nonneg (phi l s z).2]
      have c : |l1 (phi l s z).1| ≤ C + ε * En L z := by nlinarith [abs_nonneg (l (phi l s z).1), mul_le_mul_of_nonneg_left b e0]
      rw [DX_apply, Prod.norm_def, norm_eq_abs, norm_eq_abs, abs_mul, abs_neg]
      have n1 := norm_fst_le (J l l1 s z y)
      have n2 := norm_snd_le (J l l1 s z y)
      rw [norm_eq_abs] at n1 n2
      have d := abs_nonneg (l1 (phi l s z).1)
      refine max_le ?_ ?_
      · nlinarith [norm_nonneg (J l l1 s z y)]
      · have g := d.trans c
        calc _ ≤ (C + ε * En L z) * ‖J l l1 s z y‖ := by gcongr
          _ ≤ _ := by nlinarith [norm_nonneg (J l l1 s z y)]) le_rfl
  rwa [(J_spec P z y).1] at this

theorem phi_bdd (ρ T : ℝ) : ∃ M, ∀ z : Z, ‖z‖ ≤ ρ → ∀ t, |t| ≤ T → ‖phi l t z‖ ≤ M := by
  obtain ⟨b, hb⟩ := P.low
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Z) ρ).exists_bound_of_continuousOn P.cEn.continuousOn
  obtain ⟨w, hw⟩ : ∃ w, w = √(2 * (C - b)) := ⟨_, rfl⟩
  have w0 : 0 ≤ w := by rw [hw]; positivity
  refine ⟨ρ + T * w + w, fun z hz t ht => ?_⟩
  have T0 : 0 ≤ T := (abs_nonneg _).trans ht
  have ρ0 : 0 ≤ ρ := (norm_nonneg _).trans hz
  have hv : ∀ s, |(phi l s z).2| ≤ w := fun s => by
    rw [hw]; refine abs_le_sqrt ?_
    have h1 := (le_abs_self _).trans (hC z (by simpa using hz))
    have h2 := phi_en P s z
    have h3 := hb (phi l s z).1
    simp only [En] at h1 h2
    linarith
  have hx := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun t => (phi l t z).1) (C := w) (s := univ)
    (fun t _ => fst_deriv (phi_deriv P z t).hasDerivWithinAt) (fun t _ => hv t) convex_univ (mem_univ 0) (mem_univ t)
  rw [phi_zero P, norm_eq_abs, sub_zero, norm_eq_abs] at hx
  have a3 := abs_sub_abs_le_abs_sub (phi l t z).1 z.1
  have a4 := norm_fst_le z
  rw [norm_eq_abs] at a4
  have a5 : w * |t| ≤ T * w := by rw [mul_comm]; gcongr
  rw [Prod.norm_def, norm_eq_abs, norm_eq_abs]
  have a6 : 0 ≤ T * w := by positivity
  exact max_le (by linarith) (by linarith [hv t])

/-- The flow and its derivative are jointly continuous. -/
theorem J_cont : Continuous fun p : ℝ × Z × Z => ((phi l p.1 p.2.1, J l l1 p.1 p.2.1 p.2.2) : Z × Z) := by
  let F : Z × Z → Z × Z := fun a => (X l a.1, (a.2.2, -l1 a.1.1 * a.2.1))
  have cF : ContDiff ℝ 1 F := by
    have c := P.c1
    have a : ContDiff ℝ 1 fun a : Z × Z => X l a.1 := P.cX.comp contDiff_fst
    have b : ContDiff ℝ 1 fun a : Z × Z => ((a.2.2, -l1 a.1.1 * a.2.1) : Z) := by fun_prop
    exact a.prodMk b
  refine cont_sol (lip_ball cF) (S := fun a t => (phi l t a.1, J l l1 t a.1 a.2)) (fun a => ?_) (fun a t => ?_) fun ρ T => ?_
  · simp only [phi_zero P, (J_spec P a.1 a.2).1]
  · have := (J_spec P a.1 a.2).2 t
    rw [DX_apply] at this
    exact (phi_deriv P a.1 t).prodMk this
  · obtain ⟨M, hM⟩ := phi_bdd P ρ T
    obtain ⟨C, hC⟩ := P.gr 1 one_pos
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Z) ρ).exists_bound_of_continuousOn P.cEn.continuousOn
    refine ⟨max M (ρ * exp ((1 + |C| + |B|) * T)), fun a ha t ht => ?_⟩
    have a1 : ‖a.1‖ ≤ ρ := (norm_fst_le a).trans ha
    have a2 : ‖a.2‖ ≤ ρ := (norm_snd_le a).trans ha
    have T0 : 0 ≤ T := (abs_nonneg _).trans ht
    rw [Prod.norm_def]
    refine max_le_max (hM a.1 a1 t ht) ((J_bound P zero_le_one hC t a.1 a.2).trans ?_)
    have a3 := (le_abs_self _).trans (hB a.1 (by simpa using a1))
    have a4 : (1 + C + 1 * En L a.1) * |t| ≤ (1 + |C| + |B|) * T := by
      have : 1 + C + 1 * En L a.1 ≤ 1 + |C| + |B| := by linarith [le_abs_self C, le_abs_self B]
      calc _ ≤ (1 + |C| + |B|) * |t| := by gcongr
        _ ≤ _ := by gcongr
    have : 0 ≤ ρ := (norm_nonneg _).trans a2
    gcongr

theorem phi_cont : Continuous fun p : ℝ × Z => phi l p.1 p.2 := by
  have a : Continuous fun p : ℝ × Z => ((p.1, p.2, 0) : ℝ × Z × Z) := by fun_prop
  exact (continuous_fst.comp (J_cont P)).comp a

/-- **Derivative in the start.** -/
theorem phi_curve {c : ℝ → Z} {s₀ q : ℝ} (hc : HasDerivAt c (0, q) s₀) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s => phi l t (c s)) (q • J l l1 t (c s₀) (0, 1)) s₀ := by
  obtain ⟨M, hM⟩ := phi_bdd P (‖c s₀‖ + 1) t
  have N : {s | ‖c s‖ < ‖c s₀‖ + 1} ∈ 𝓝 s₀ :=
    (continuous_norm.continuousAt.comp hc.continuousAt).eventually_lt continuousAt_const (by simp)
  have h := hasDerivWithinAt_initial (F := X l) (F' := DX l1) P.dX P.cDX (N := {s | ‖c s‖ < ‖c s₀‖ + 1}) (s₀ := s₀)
    (by simp) (T := t) (ρ := M) (Z := fun s t' => phi l t' (c s))
    (fun s hs t' ht' => hM _ (le_of_lt hs) t' (by rw [abs_of_nonneg ht'.1]; exact ht'.2))
    (fun s _ t' _ => (phi_deriv P (c s) t').hasDerivWithinAt) (v := (0, q))
    (by simp only [phi_zero P]; exact hc.hasDerivWithinAt) (w := fun t' => q • J l l1 t' (c s₀) (0, 1))
    (by simp [(J_spec P (c s₀) (0, 1)).1]) (fun t' _ => by
      have := ((J_spec P (c s₀) (0, 1)).2 t').const_smul q
      rw [← map_smul] at this
      exact this.hasDerivWithinAt) (t := t) ⟨ht, le_rfl⟩
  exact h.hasDerivAt N

/-- The free motion subtracts its field. -/
theorem phi_back {ζ : ℝ → Z} {ζ' : Z} {τ : ℝ} (h : HasDerivAt ζ ζ' τ) :
    HasDerivAt (fun s => phi l (τ - s) (ζ s)) (ζ' - X l (ζ τ)) τ := by
  have key : HasDerivAt (fun s => phi l (τ - s) (ζ s) - ζ s) (-X l (ζ τ)) τ := by
    rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    have cj : ContinuousAt (fun p : ℝ × Z => X l (phi l p.1 p.2)) (0, ζ τ) := (P.cX.continuous.comp (phi_cont P)).continuousAt
    rw [Metric.continuousAt_iff] at cj
    obtain ⟨δ, δ0, hδ⟩ := cj ε hε
    have e1 : ∀ᶠ s in 𝓝 τ, dist (ζ s) (ζ τ) < δ := h.continuousAt.eventually (Metric.ball_mem_nhds _ δ0)
    filter_upwards [e1, Metric.ball_mem_nhds τ δ0] with s h1 h2
    rw [mem_ball, dist_eq_norm, norm_eq_abs] at h2
    have m := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun u => phi l u (ζ s) - u • X l (ζ τ))
      (f' := fun u => X l (phi l u (ζ s)) - (1 : ℝ) • X l (ζ τ)) (C := ε) (s := uIcc 0 (τ - s))
      (fun u _ => ((phi_deriv P (ζ s) u).fun_sub ((hasDerivAt_id' u).smul_const _)).hasDerivWithinAt) (fun u hu => by
        rw [one_smul]
        have := hδ (x := (u, ζ s)) (by
          rw [Prod.dist_eq]
          refine max_lt ?_ h1
          have := abs_sub_left_of_mem_uIcc hu
          rw [dist_zero_right, norm_eq_abs]
          rw [sub_zero, sub_zero, abs_sub_comm τ s] at this
          exact this.trans_lt h2)
        rw [phi_zero P, dist_eq_norm] at this
        exact this.le) (convex_uIcc _ _) left_mem_uIcc right_mem_uIcc
    simp only [phi_zero P, zero_smul, sub_zero, sub_self] at m ⊢
    rw [norm_eq_abs, abs_sub_comm] at m
    convert m using 2
    rw [smul_neg, ← neg_smul, neg_sub]; abel
  have := key.fun_add h
  simp only [sub_add_cancel] at this
  rwa [neg_add_eq_sub] at this

/-- **Variation of constants**: along a curve with `ζ' = X ζ + (0, q)`. -/
theorem duhamel {ζ : ℝ → Z} {τ r q : ℝ} (hr : τ ≤ r) (h : HasDerivAt ζ (X l (ζ τ) + (0, q)) τ) :
    HasDerivAt (fun s => phi l (r - s) (ζ s)) (q • J l l1 (r - τ) (ζ τ) (0, 1)) τ := by
  have a := phi_back P h
  rw [add_sub_cancel_left] at a
  have b := phi_curve P a (t := r - τ) (by linarith)
  simp only [sub_self, phi_zero P] at b
  have e : (fun s => phi l (r - τ) (phi l (τ - s) (ζ s))) = fun s => phi l (r - s) (ζ s) := by
    funext s; rw [← phi_add P]; congr 1; ring
  rwa [e] at b

end

end RTS.MeanFree
