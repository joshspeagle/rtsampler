import RTS.Directional.PoissonEquation.KineticOneStep

/-!
# Taylor expansion along a quadratic curve (paper: `thm:minibatch`)

`curve4` expands `φ (z + t a + t² b)` to third order in `t`, with an explicit remainder of order `t⁴`.
Drifts and kicks are both of this form.
-/

open Real Finset
open scoped ContDiff

namespace RTS.CurveTaylor

open DerivNorm

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The derivative in a fixed direction. -/
noncomputable def dir (c : F) (ψ : F → ℝ) (y : F) : ℝ := fderiv ℝ ψ y c

theorem contDiff_dir (c : F) {ψ : F → ℝ} (h : ContDiff ℝ ∞ ψ) : ContDiff ℝ ∞ (dir c ψ) :=
  (h.fderiv_right (by simp)).clm_apply contDiff_const

theorem dn_dir (c : F) {ψ : F → ℝ} (h : ContDiff ℝ ∞ ψ) (j : ℕ) (y : F) :
    dn j (dir c ψ) y ≤ ‖c‖ * dn (j + 1) ψ y := by
  have hf : ContDiff ℝ ∞ (fderiv ℝ ψ) := h.fderiv_right (by simp)
  rw [dn, dn, sum_range_succ' _ (j + 1), mul_add, mul_sum]
  refine (sum_le_sum fun i _ => ?_).trans (le_add_of_nonneg_right (by positivity))
  have := (ContinuousLinearMap.apply ℝ ℝ c).norm_iteratedFDeriv_comp_left (f := fderiv ℝ ψ) (x := y)
    (N := ∞) (n := i) hf.contDiffAt (by exact_mod_cast le_top)
  rw [norm_iteratedFDeriv_fderiv] at this
  refine this.trans ?_
  gcongr
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg c) fun L => ?_
  rw [mul_comm]; exact L.le_opNorm c

theorem dir_symm {ψ : F → ℝ} (h : ContDiff ℝ ∞ ψ) (a b y : F) : dir a (dir b ψ) y = dir b (dir a ψ) y := by
  have hf : Differentiable ℝ (fderiv ℝ ψ) :=
    (h.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have e : ∀ c d, dir c (dir d ψ) y = fderiv ℝ (fderiv ℝ ψ) y c d := fun c d => by
    have := ((ContinuousLinearMap.apply ℝ ℝ d).hasFDerivAt.comp y (hf y).hasFDerivAt).fderiv
    exact congrArg (fun L : F →L[ℝ] ℝ => L c) this
  rw [e, e]
  exact (h.contDiffAt.isSymmSndFDerivAt (by simp)).eq a b

/-- A mean value estimate with a power gained. -/
theorem gain {f p f' p' : ℝ → ℝ} {t C : ℝ} (k : ℕ) (ht : 0 ≤ t) (hC : 0 ≤ C)
    (hf : ∀ u, HasDerivAt f (f' u) u) (hp : ∀ u, HasDerivAt p (p' u) u) (h0 : f 0 = p 0)
    (hd : ∀ u ∈ Set.Icc 0 t, |f' u - p' u| ≤ C * u ^ k) : |f t - p t| ≤ C * t ^ (k + 1) := by
  have := (convex_Icc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun u => f u - p u)
    (fun u _ => ((hf u).sub (hp u)).hasDerivWithinAt) (C := C * t ^ k) (fun u hu =>
      (hd u hu).trans (by have := hu.1; have := hu.2; gcongr))
    (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht)
  simp only [h0, sub_self, sub_zero, Real.norm_eq_abs, abs_of_nonneg ht] at this
  exact this.trans (le_of_eq (by ring))

section curve
variable (z a b : F)

/-- The curve. -/
def crv (t : ℝ) : F := z + (t • a + t ^ 2 • b)

theorem deriv_crv {ψ : F → ℝ} (h : ContDiff ℝ ∞ ψ) (t : ℝ) : HasDerivAt (fun t => ψ (crv z a b t))
    (dir a ψ (crv z a b t) + 2 * t * dir b ψ (crv z a b t)) t := by
  have h1 : HasDerivAt (crv z a b) (a + (2 * t) • b) t := by
    have q : HasDerivAt (fun t : ℝ => t ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    have := (((hasDerivAt_id t).smul_const a).add (q.smul_const b)).const_add z
    rw [one_smul] at this
    exact this
  have := ((h.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt t h1
  rw [map_add, map_smul, smul_eq_mul] at this
  exact this

variable {z a b} {T : ℝ}

theorem c0 {ψ : F → ℝ} (h : ContDiff ℝ ∞ ψ) {N : ℝ} (hT : T ≤ 1)
    (ha : ∀ u ∈ Set.Icc 0 T, |dir a ψ (crv z a b u)| ≤ N)
    (hb : ∀ u ∈ Set.Icc 0 T, |dir b ψ (crv z a b u)| ≤ N) :
    ∀ t ∈ Set.Icc 0 T, |ψ (crv z a b t) - ψ z| ≤ 3 * N * t := fun t ht => by
  have N0 : 0 ≤ N := (abs_nonneg _).trans (ha t ht)
  have := gain (p := fun _ => ψ z) (p' := fun _ => 0) (C := 3 * N) 0 ht.1 (by positivity)
    (deriv_crv z a b h) (fun u => hasDerivAt_const u _) (by simp [crv]) fun u hu => by
      have hu' : u ∈ Set.Icc 0 T := ⟨hu.1, hu.2.trans ht.2⟩
      have u0 := hu.1
      rw [sub_zero, pow_zero, mul_one]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * u)]
      have h1 := ha u hu'
      have h2 : 2 * u * |dir b ψ (crv z a b u)| ≤ 2 * 1 * N := by
        gcongr
        · exact hu'.2.trans hT
        · exact hb u hu'
      linarith
  simpa using this

/-- All words of length at most `k` in the two directions are bounded by `N` on the curve. -/
def Wd (z a b : F) (T N : ℝ) : ℕ → (F → ℝ) → Prop
  | 0, _ => True
  | k + 1, ψ => (∀ u ∈ Set.Icc 0 T, |dir a ψ (crv z a b u)| ≤ N) ∧
      (∀ u ∈ Set.Icc 0 T, |dir b ψ (crv z a b u)| ≤ N) ∧ Wd z a b T N k (dir a ψ) ∧ Wd z a b T N k (dir b ψ)

theorem Wd_mono {z a b : F} {T N : ℝ} (k : ℕ) {ψ : F → ℝ} (h : Wd z a b T N (k + 1) ψ) :
    Wd z a b T N k ψ := by
  induction k generalizing ψ with
  | zero => trivial
  | succ k ih => exact ⟨h.1, h.2.1, ih h.2.2.1, ih h.2.2.2⟩

theorem c1 {ψ : F → ℝ} (h : ContDiff ℝ ∞ ψ) {N : ℝ} (hT : T ≤ 1) (hw : Wd z a b T N 2 ψ) :
    ∀ t ∈ Set.Icc 0 T, |ψ (crv z a b t) - (ψ z + t * dir a ψ z)| ≤ 5 * N * t ^ 2 := fun t ht => by
  have N0 : 0 ≤ N := (abs_nonneg _).trans (hw.1 t ht)
  obtain ⟨w1, w2, w3, w4⟩ := hw
  refine gain (p' := fun _ => dir a ψ z) (C := 5 * N) 1 ht.1 (by positivity) (deriv_crv z a b h)
    (fun u => (((hasDerivAt_id' u).mul_const (dir a ψ z)).const_add (ψ z)).congr_deriv (one_mul _))
    (by simp [crv]) fun u hu => ?_
  have hu' : u ∈ Set.Icc 0 T := ⟨hu.1, hu.2.trans ht.2⟩
  have u0 := hu.1
  have k1 := abs_le.mp (c0 (contDiff_dir a h) hT w3.1 w3.2.1 u hu')
  have k2 := abs_le.mp (w2 u hu')
  have k3 := mul_le_mul_of_nonneg_left k2.1 (by positivity : 0 ≤ 2 * u)
  have k4 := mul_le_mul_of_nonneg_left k2.2 (by positivity : 0 ≤ 2 * u)
  exact abs_le.mpr ⟨by linarith [k1.1], by linarith [k1.2]⟩

theorem c2 {ψ : F → ℝ} (h : ContDiff ℝ ∞ ψ) {N : ℝ} (hT : T ≤ 1) (hw : Wd z a b T N 3 ψ) :
    ∀ t ∈ Set.Icc 0 T, |ψ (crv z a b t) - (ψ z + t * dir a ψ z +
      t ^ 2 * (1 / 2 * dir a (dir a ψ) z + dir b ψ z))| ≤ 11 * N * t ^ 3 := fun t ht => by
  have N0 : 0 ≤ N := (abs_nonneg _).trans (hw.1 t ht)
  obtain ⟨w1, w2, w3, w4⟩ := hw
  have hp : ∀ u : ℝ, HasDerivAt (fun t => ψ z + t * dir a ψ z +
      t ^ 2 * (1 / 2 * dir a (dir a ψ) z + dir b ψ z))
      (dir a ψ z + 2 * u * (1 / 2 * dir a (dir a ψ) z + dir b ψ z)) u := fun u => by
    have q : HasDerivAt (fun t : ℝ => t ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
    exact ((((hasDerivAt_id' u).mul_const (dir a ψ z)).const_add (ψ z)).add
      (q.mul_const (1 / 2 * dir a (dir a ψ) z + dir b ψ z))).congr_deriv (by ring)
  refine gain (C := 11 * N) 2 ht.1 (by positivity) (deriv_crv z a b h) hp (by simp [crv]) fun u hu => ?_
  have hu' : u ∈ Set.Icc 0 T := ⟨hu.1, hu.2.trans ht.2⟩
  have u0 := hu.1
  have k1 := abs_le.mp (c1 (contDiff_dir a h) hT w3 u hu')
  have k2 := abs_le.mp (c0 (contDiff_dir b h) hT w4.1 w4.2.1 u hu')
  have k3 := mul_le_mul_of_nonneg_left k2.1 (by positivity : 0 ≤ 2 * u)
  have k4 := mul_le_mul_of_nonneg_left k2.2 (by positivity : 0 ≤ 2 * u)
  exact abs_le.mpr ⟨by linarith [k1.1], by linarith [k1.2]⟩

theorem c3 {ψ : F → ℝ} (h : ContDiff ℝ ∞ ψ) {N : ℝ} (hT : T ≤ 1) (hw : Wd z a b T N 4 ψ) :
    ∀ t ∈ Set.Icc 0 T, |ψ (crv z a b t) - (ψ z + t * dir a ψ z +
      t ^ 2 * (1 / 2 * dir a (dir a ψ) z + dir b ψ z) +
      t ^ 3 * (1 / 6 * dir a (dir a (dir a ψ)) z + dir b (dir a ψ) z))| ≤ 21 * N * t ^ 4 := fun t ht => by
  have N0 : 0 ≤ N := (abs_nonneg _).trans (hw.1 t ht)
  obtain ⟨w1, w2, w3, w4⟩ := hw
  have hp : ∀ u : ℝ, HasDerivAt (fun t => ψ z + t * dir a ψ z +
      t ^ 2 * (1 / 2 * dir a (dir a ψ) z + dir b ψ z) +
      t ^ 3 * (1 / 6 * dir a (dir a (dir a ψ)) z + dir b (dir a ψ) z))
      (dir a ψ z + 2 * u * (1 / 2 * dir a (dir a ψ) z + dir b ψ z) +
        3 * u ^ 2 * (1 / 6 * dir a (dir a (dir a ψ)) z + dir b (dir a ψ) z)) u := fun u => by
    have q : HasDerivAt (fun t : ℝ => t ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
    have q' : HasDerivAt (fun t : ℝ => t ^ 3) (3 * u ^ 2) u := by simpa using hasDerivAt_pow 3 u
    exact ((((hasDerivAt_id' u).mul_const (dir a ψ z)).const_add (ψ z)).add
      (q.mul_const (1 / 2 * dir a (dir a ψ) z + dir b ψ z))).add
        (q'.mul_const (1 / 6 * dir a (dir a (dir a ψ)) z + dir b (dir a ψ) z)) |>.congr_deriv (by ring)
  refine gain (C := 21 * N) 3 ht.1 (by positivity) (deriv_crv z a b h) hp (by simp [crv]) fun u hu => ?_
  have hu' : u ∈ Set.Icc 0 T := ⟨hu.1, hu.2.trans ht.2⟩
  have u0 := hu.1
  have k1 := abs_le.mp (c2 (contDiff_dir a h) hT w3 u hu')
  have k2 := abs_le.mp (c1 (contDiff_dir b h) hT (Wd_mono 2 w4) u hu')
  rw [dir_symm h a b] at k2
  have k3 := mul_le_mul_of_nonneg_left k2.1 (by positivity : 0 ≤ 2 * u)
  have k4 := mul_le_mul_of_nonneg_left k2.2 (by positivity : 0 ≤ 2 * u)
  exact abs_le.mpr ⟨by linarith [k1.1], by linarith [k1.2]⟩

end curve

/-- Words are bounded through the derivatives. -/
theorem words {z a b : F} {T m N : ℝ} (ha : ‖a‖ ≤ m) (hb : ‖b‖ ≤ m) (hm : 1 ≤ m) (k : ℕ) {ψ : F → ℝ}
    (h : ContDiff ℝ ∞ ψ) (hN : ∀ u ∈ Set.Icc 0 T, m ^ k * dn k ψ (crv z a b u) ≤ N) :
    Wd z a b T N k ψ := by
  induction k generalizing ψ with
  | zero => trivial
  | succ k ih =>
    have key : ∀ c : F, ‖c‖ ≤ m → ∀ u ∈ Set.Icc 0 T, m ^ k * dn k (dir c ψ) (crv z a b u) ≤ N :=
      fun c hc u hu => by
        refine le_trans ?_ (hN u hu)
        rw [pow_succ, mul_assoc]
        gcongr
        exact (dn_dir c h k _).trans (by gcongr; exact dn_nonneg _ _ _)
    have one : ∀ c : F, ‖c‖ ≤ m → ∀ u ∈ Set.Icc 0 T, |dir c ψ (crv z a b u)| ≤ N := fun c hc u hu => by
      refine le_trans ?_ (key c hc u hu)
      refine (norm_le_dn k (dir c ψ) _).trans (le_mul_of_one_le_left (dn_nonneg _ _ _) (one_le_pow₀ hm))
    exact ⟨one a ha, one b hb, ih (contDiff_dir a h) (key a ha), ih (contDiff_dir b h) (key b hb)⟩

/-- **Expansion along the curve.** -/
theorem curve4 {ψ : F → ℝ} (h : ContDiff ℝ ∞ ψ) {z a b : F} {T m N : ℝ} (hT0 : 0 ≤ T) (hT : T ≤ 1)
    (ha : ‖a‖ ≤ m) (hb : ‖b‖ ≤ m) (hm : 1 ≤ m)
    (hN : ∀ u ∈ Set.Icc 0 T, m ^ 4 * dn 4 ψ (crv z a b u) ≤ N) :
    |ψ (z + (T • a + T ^ 2 • b)) - (ψ z + T * dir a ψ z +
      T ^ 2 * (1 / 2 * dir a (dir a ψ) z + dir b ψ z) +
      T ^ 3 * (1 / 6 * dir a (dir a (dir a ψ)) z + dir b (dir a ψ) z))| ≤ 21 * N * T ^ 4 :=
  c3 h hT (words ha hb hm 4 h hN) T (Set.right_mem_Icc.mpr hT0)

end RTS.CurveTaylor
