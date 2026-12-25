import RTS.Models.PoissonModels.SmoothTruncation

/-!
# Truncated potentials (family `MdlCut*`, see `MdlCutTrunc`)

For levels `1 ≤ r ≤ M` with `L ≤ M` on the ball `‖x‖² ≤ 2 r` the truncated potential is
`tru L M r x = trn M (L x) + (‖x‖² - trn r ‖x‖²)`.
It equals `L` where `‖x‖² ≤ r` and `‖x‖²` plus a constant far out, so its derivatives of order two and higher are bounded (`tru_force`).
* `sub_tru`: its derivatives grow more slowly than every exponential of `tru L M r`, with constants that do not depend on the levels.
* `tru_inward`: a field along which `L` and `‖x‖²` increase is also a field along which `tru L M r` increases.
-/

open MeasureTheory Real Finset Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace RTS.MdlCutPot

open DerivNorm MdlCutTrunc MdlDefs ChainBounds

section potential
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L : E → ℝ} {F : E → E} {M r : ℝ}

/-- Admissible levels. -/
structure Adm (L : E → ℝ) (M r : ℝ) : Prop where
  r1 : 1 ≤ r
  rM : r ≤ M
  ball : ∀ x, ‖x‖ ^ 2 ≤ 2 * r → L x ≤ M

theorem Adm.r0 (A : Adm L M r) : 0 < r := by linarith [A.r1]
theorem Adm.M1 (A : Adm L M r) : 1 ≤ M := A.r1.trans A.rM
theorem Adm.M0 (A : Adm L M r) : 0 < M := by linarith [A.M1]

/-- **The truncated potential.** -/
noncomputable def tru (L : E → ℝ) (M r : ℝ) (x : E) : ℝ := trn M (L x) + (‖x‖ ^ 2 - trn r (‖x‖ ^ 2))

theorem tru_smooth (hL : ContDiff ℝ ∞ L) (M r : ℝ) : ContDiff ℝ ∞ (tru L M r) :=
  ((trn_smooth M).comp hL).add ((contDiff_norm_sq ℝ).sub ((trn_smooth r).comp (contDiff_norm_sq ℝ)))

theorem tru_eq (A : Adm L M r) {x : E} (hx : ‖x‖ ^ 2 ≤ r) : tru L M r x = L x := by
  rw [tru, trn_id A.r0 hx, trn_id A.M0 (A.ball x (by linarith [A.r0]))]; ring

theorem rest_nonneg (A : Adm L M r) (x : E) : 0 ≤ ‖x‖ ^ 2 - trn r (‖x‖ ^ 2) :=
  sub_nonneg.mpr (trn_le A.r0 (sq_nonneg _))

theorem tru_le (A : Adm L M r) (h1 : ∀ x, 1 ≤ L x) (x : E) : tru L M r x ≤ L x + ‖x‖ ^ 2 := by
  have a := trn_le A.M0 (by linarith [h1 x] : 0 ≤ L x)
  have b : 0 ≤ trn r (‖x‖ ^ 2) := by
    rcases le_total (‖x‖ ^ 2) r with c | c
    · rw [trn_id A.r0 c]; positivity
    · linarith [le_trn A.r0 c, A.r0]
  unfold tru; linarith

theorem one_le_tru (A : Adm L M r) (h1 : ∀ x, 1 ≤ L x) (x : E) : 1 ≤ tru L M r x := by
  have b := rest_nonneg A x
  unfold tru
  rcases le_total (L x) M with c | c
  · rw [trn_id A.M0 c]; linarith [h1 x]
  · linarith [le_trn A.M0 c, A.M1]

/-- Where `L ≤ 2 M` the truncated potential is at least `L / 2`. -/
theorem tru_near (A : Adm L M r) (h1 : ∀ x, 1 ≤ L x) {x : E} (hx : L x ≤ 2 * M) : L x ≤ 2 * tru L M r x := by
  have := half_le A.M0 (by linarith [h1 x]) hx
  unfold tru; linarith [rest_nonneg A x]

/-- Where `L > 2 M` it is at least `‖x‖²`. -/
theorem tru_far (A : Adm L M r) {x : E} (hx : 2 * M < L x) : ‖x‖ ^ 2 ≤ tru L M r x := by
  have a : 2 * r < ‖x‖ ^ 2 := by
    by_contra c
    linarith [A.ball x (not_lt.mp c), A.M0]
  have c2 : 0 ≤ cap 2 := by have := half_le one_pos zero_le_two (by norm_num : (2 : ℝ) ≤ 2 * 1); rw [trn, div_one] at this; linarith
  rw [tru, trn_const A.M0 hx.le, trn_const A.r0 a.le]
  linarith [mul_le_mul_of_nonneg_right A.rM c2]

theorem trn_le_tru (A : Adm L M r) (x : E) : trn M (L x) ≤ tru L M r x := by
  unfold tru; linarith [rest_nonneg A x]

/-- The gradient of the truncated potential is a combination of `∇L` and `x` with nonnegative weights. -/
theorem tru_deriv (hL : ContDiff ℝ ∞ L) (A : Adm L M r) (x w : E) : fderiv ℝ (tru L M r) x w =
    chi (L x / M) * fderiv ℝ L x w + 2 * (1 - chi (‖x‖ ^ 2 / r)) * ⟪x, w⟫ := by
  have d1 : HasFDerivAt (fun x => trn M (L x)) (chi (L x / M) • fderiv ℝ L x) x :=
    (trn_deriv A.M0 (L x)).comp_hasFDerivAt x (hL.differentiable (by simp) x).hasFDerivAt
  have d2 : HasFDerivAt (fun x : E => ‖x‖ ^ 2) (2 • innerSL ℝ x) x := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have d3 : HasFDerivAt (trn r ∘ fun x : E => ‖x‖ ^ 2) (chi (‖x‖ ^ 2 / r) • (2 • innerSL ℝ x)) x :=
    (trn_deriv A.r0 (‖x‖ ^ 2)).comp_hasFDerivAt x d2
  have d : HasFDerivAt (tru L M r) _ x := d1.add (d2.sub d3)
  rw [d.fderiv]
  simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply, smul_eq_mul, innerSL_apply_apply, nsmul_eq_mul,
    Nat.cast_ofNat]
  ring

/-- **The field.** If `L` and `‖x‖² / 2` increase along `w` at least at the rate `R`, then so does the truncated potential. -/
theorem tru_inward (hL : ContDiff ℝ ∞ L) (A : Adm L M r) {R : ℝ} {x w : E} (h1 : R ≤ fderiv ℝ L x w) (h2 : R ≤ ⟪x, w⟫)
    (h3 : r < ‖x‖ ^ 2 → 0 ≤ R) : R ≤ fderiv ℝ (tru L M r) x w := by
  rw [tru_deriv hL A]
  have a0 := chi_nonneg (L x / M)
  have b0 := chi_le (‖x‖ ^ 2 / r)
  rcases le_or_gt (‖x‖ ^ 2) r with c | c
  · have a : chi (L x / M) = 1 := chi_one ((div_le_one A.M0).mpr (A.ball x (by linarith [A.r0])))
    have b : chi (‖x‖ ^ 2 / r) = 1 := chi_one ((div_le_one A.r0).mpr c)
    rw [a, b]; linarith
  · have R0 := h3 c
    have s : 1 ≤ chi (L x / M) + 2 * (1 - chi (‖x‖ ^ 2 / r)) := by
      rcases le_or_gt (‖x‖ ^ 2) (2 * r) with d | d
      · rw [chi_one ((div_le_one A.M0).mpr (A.ball x d))]; linarith
      · rw [chi_zero ((le_div_iff₀ A.r0).mpr d.le)]; linarith
    calc R ≤ (chi (L x / M) + 2 * (1 - chi (‖x‖ ^ 2 / r))) * R := le_mul_of_one_le_left R0 s
      _ = chi (L x / M) * R + 2 * (1 - chi (‖x‖ ^ 2 / r)) * R := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left h1 a0) (mul_le_mul_of_nonneg_left h2 (by linarith))

end potential

section growth
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L : E → ℝ} {F : E → E} {J : Type*} {M r : J → ℝ}

/-- The field `pos` of a model in terms of `Sub`. -/
theorem sub_norm (h : Model L F) : Sub L fun x => ‖x‖ := fun θ hθ => by
  obtain ⟨A, hA⟩ := h.pos θ hθ
  exact ⟨|A|, abs_nonneg _, fun x => by
    rw [abs_norm]; exact (hA x).trans (mul_le_mul_of_nonneg_right (le_abs_self A) (exp_pos _).le)⟩

/-- The field `slow` of a model in terms of `Sub`. -/
theorem sub_dn (h : Model L F) (k : ℕ) : Sub L (dn k L) := fun θ hθ => by
  choose A hA using fun i => h.slow i θ hθ
  refine ⟨∑ i ∈ range (k + 1), |A i|, sum_nonneg fun _ _ => abs_nonneg _, fun x => ?_⟩
  rw [abs_of_nonneg (dn_nonneg _ _ _), dn, sum_mul]
  exact sum_le_sum fun i _ => (hA i x).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (exp_pos _).le)

/-- The distance from the origin grows slowly relative to the truncated potentials, uniformly in the levels. -/
theorem sub_norm_tru (h : Model L F) (A : ∀ j, Adm L (M j) (r j)) :
    Sub (fun p : J × E => tru L (M p.1) (r p.1) p.2) fun p => ‖p.2‖ := by
  refine (sub_norm h).regions (fun p => p.2) two_pos (fun p => by linarith [one_le_tru (A p.1) h.one p.2]) fun p => ?_
  rcases le_or_gt (L p.2) (2 * M p.1) with a | a
  · exact .inl ⟨tru_near (A p.1) h.one a, le_rfl⟩
  · refine .inr ?_
    have b := tru_far (A p.1) a
    rw [abs_norm]; nlinarith [sq_nonneg (‖p.2‖ - 1), one_le_tru (A p.1) h.one p.2]

/-- **Derivatives of the truncated potentials** grow slowly, uniformly in the levels. -/
theorem sub_tru (h : Model L F) (A : ∀ j, Adm L (M j) (r j)) (k : ℕ) :
    Sub (fun p : J × E => tru L (M p.1) (r p.1) p.2) fun p => dn k (tru L (M p.1) (r p.1)) p.2 := by
  have cL := h.smooth
  have cS : ContDiff ℝ ∞ fun x : E => ‖x‖ ^ 2 := contDiff_norm_sq ℝ
  have L0 : ∀ x, 0 ≤ L x := fun x => by linarith [h.one x]
  have W1 : ∀ p : J × E, 1 ≤ tru L (M p.1) (r p.1) p.2 := fun p => one_le_tru (A p.1) h.one p.2
  have W0 : ∀ p : J × E, 0 ≤ tru L (M p.1) (r p.1) p.2 := fun p => by linarith [W1 p]
  obtain ⟨C, C0, hC⟩ := dn_trn (Z := E) k
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (k + 1) * 2 ^ k := ⟨_, rfl⟩
  have c0 : 0 ≤ c := by rw [hc]; positivity
  have sq := fun x : E => hc ▸ dn_sq (E := E) k x
  have n1 : Sub (fun p : J × E => tru L (M p.1) (r p.1) p.2) fun p => 1 + ‖p.2‖ := (Sub.const W0 1).add (sub_norm_tru h A)
  -- the part that contains `L`
  have s1 : Sub (fun p : J × E => tru L (M p.1) (r p.1) p.2) fun p => dn k (fun y => trn (M p.1) (L y)) p.2 := by
    have g : Sub L fun x => C * (1 + dn k L x) ^ (k + 1) :=
      (Sub.const L0 C).mul (((Sub.const L0 1).add (sub_dn h k)).pow L0 (k + 1))
    refine g.regions (fun p => p.2) two_pos W0 fun p => ?_
    rw [abs_of_nonneg (dn_nonneg _ _ _)]
    rcases le_or_gt (L p.2) (2 * M p.1) with a | a
    · exact .inl ⟨tru_near (A p.1) h.one a, (hC L cL _ (A p.1).M1 _ (L0 _) a).trans (le_abs_self _)⟩
    · refine .inr ?_
      rw [dn_trn_far cL.continuous (A p.1).M0 a]
      linarith [trn_le_tru (A p.1) p.2, W1 p]
  -- the square of the norm and its truncation
  have s2 : Sub (fun p : J × E => tru L (M p.1) (r p.1) p.2) fun p => dn k (fun y : E => ‖y‖ ^ 2) p.2 :=
    ((Sub.const W0 c).mul (n1.pow W0 2)).mono fun p => by
      rw [abs_of_nonneg (dn_nonneg _ _ _)]; exact (sq p.2).trans (le_abs_self _)
  have s3 : Sub (fun p : J × E => tru L (M p.1) (r p.1) p.2) fun p => dn k (fun y : E => trn (r p.1) (‖y‖ ^ 2)) p.2 :=
    (((Sub.const W0 C).mul (((Sub.const W0 1).add s2).pow W0 (k + 1))).add (n1.pow W0 2)).mono fun p => by
      have d0 := dn_nonneg k (fun y : E => ‖y‖ ^ 2) p.2
      have p1 : 0 ≤ C * (1 + dn k (fun y : E => ‖y‖ ^ 2) p.2) ^ (k + 1) := by positivity
      have p2 : 0 ≤ (1 + ‖p.2‖) ^ 2 := by positivity
      rw [abs_of_nonneg (dn_nonneg _ _ _), abs_of_nonneg (by positivity)]
      rcases le_or_gt (‖p.2‖ ^ 2) (2 * r p.1) with a | a
      · linarith [hC _ cS _ (A p.1).r1 p.2 (sq_nonneg _) a]
      · rw [dn_trn_far cS.continuous (A p.1).r0 a]
        have := trn_le (A p.1).r0 (sq_nonneg ‖p.2‖)
        nlinarith [norm_nonneg p.2]
  refine (s1.add (s2.add s3)).mono fun p => ?_
  have q1 := dn_nonneg k (fun y => trn (M p.1) (L y)) p.2
  have q2 := dn_nonneg k (fun y : E => ‖y‖ ^ 2) p.2
  have q3 := dn_nonneg k (fun y : E => trn (r p.1) (‖y‖ ^ 2)) p.2
  rw [abs_of_nonneg (dn_nonneg _ _ _), abs_of_nonneg (by positivity)]
  have c1 : ContDiff ℝ ∞ fun y => trn (M p.1) (L y) := (trn_smooth _).comp cL
  have c3 : ContDiff ℝ ∞ fun y : E => trn (r p.1) (‖y‖ ^ 2) := (trn_smooth _).comp cS
  exact (dn_add c1 (cS.sub c3) k p.2).trans (add_le_add le_rfl (dn_sub cS c3 k p.2))

end growth

section force
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {L U : E → ℝ} {F s : E → E}

/-- The force `-∇U`. -/
noncomputable def grd (U : E → ℝ) (x : E) : E := -(InnerProductSpace.toDual ℝ E).symm (fderiv ℝ U x)

theorem grd_eq (U : E → ℝ) (x w : E) : fderiv ℝ U x w = -⟪grd U x, w⟫ := by
  rw [grd, inner_neg_left, neg_neg, InnerProductSpace.toDual_symm_apply]

theorem eq_grd (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫) : s = grd U := funext fun x =>
  ext_inner_right ℝ fun w => by linarith [gr x w, grd_eq U x w]

theorem grd_congr {V : E → ℝ} {x : E} (h : U =ᶠ[𝓝 x] V) : grd U =ᶠ[𝓝 x] grd V := by
  filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
  rw [grd, grd, hy]

/-- The map from the derivative to the force. -/
noncomputable def riesz (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    (E →L[ℝ] ℝ) →ₗᵢ[ℝ] E where
  toFun T := (InnerProductSpace.toDual ℝ E).symm T
  map_add' := map_add _
  map_smul' c T := by simp
  norm_map' T := (InnerProductSpace.toDual ℝ E).symm.norm_map T

theorem grd_smooth (hU : ContDiff ℝ ∞ U) : ContDiff ℝ ∞ (grd U) :=
  ((riesz E).contDiff.comp (hU.fderiv_right (m := ∞) (by simp))).neg

/-- The derivatives of the force have the norms of the derivatives of the potential. -/
theorem norm_grd (hU : ContDiff ℝ ∞ U) (i : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ i (grd U) x‖ = ‖iteratedFDeriv ℝ (i + 1) U x‖ := by
  have d : ContDiff ℝ ∞ (fderiv ℝ U) := hU.fderiv_right (by simp)
  have e : grd U = fun x => (-1 : ℝ) • (riesz E ∘ fderiv ℝ U) x := funext fun x => by
    rw [neg_one_smul]; rfl
  rw [e, iteratedFDeriv_const_smul_apply' (ca ((riesz E).contDiff.comp d) i x), norm_smul, norm_neg, norm_one, one_mul,
    (riesz E).norm_iteratedFDeriv_comp_left (ca d i x) le_rfl, norm_iteratedFDeriv_fderiv]

/-- The derivatives of order one and higher of a linear map are bounded by its norm. -/
theorem iter_linear {Z G : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (T : Z →L[ℝ] G) {i : ℕ} (hi : 1 ≤ i) (w : Z) : ‖iteratedFDeriv ℝ i (fun x => T x) w‖ ≤ ‖T‖ := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [← norm_iteratedFDeriv_fderiv]
  have : fderiv ℝ (fun x => T x) = fun _ => T := funext fun x => T.fderiv
  rw [this]
  rcases i with _ | i
  · rw [norm_iteratedFDeriv_zero]
  · rw [iteratedFDeriv_succ_const]; simp

/-- **One truncated potential** has bounded derivatives of order two and higher. -/
theorem tru_force {M r : ℝ} (h : Model L F) (A : Adm L M r) : ∃ S', Force (grd (tru L M r)) S' := by
  have cU := tru_smooth h.smooth M r
  obtain ⟨a, ha⟩ := h.pos 1 one_pos
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = |a| * exp (2 * M) + (1 + 2 * r) := ⟨_, rfl⟩
  have r0 := A.r0
  have far : ∀ x : E, ρ < ‖x‖ → tru L M r x = ‖x‖ ^ 2 + (M * cap 2 - r * cap 2) := fun x hx => by
    have p0 : 0 ≤ |a| * exp (2 * M) := by positivity
    have a1 : 2 * M ≤ L x := by
      by_contra c
      have b : ‖x‖ ≤ |a| * exp (2 * M) := (ha x).trans (by
        have : exp (1 * L x) ≤ exp (2 * M) := exp_le_exp.mpr (by linarith [not_le.mp c])
        exact mul_le_mul (le_abs_self a) this (exp_pos _).le (abs_nonneg a))
      linarith
    have a2 : 2 * r ≤ ‖x‖ ^ 2 := by nlinarith
    rw [tru, trn_const A.M0 a1, trn_const A.r0 a2]; ring
  have bd : ∀ i : ℕ, ∃ B, 1 ≤ i → ∀ x, ‖iteratedFDeriv ℝ i (grd (tru L M r)) x‖ ≤ B := fun i => by
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : E) ρ).exists_bound_of_continuousOn
      (((grd_smooth cU).continuous_iteratedFDeriv (m := i) (by exact_mod_cast le_top)).norm.continuousOn)
    refine ⟨max B 2, fun hi x => ?_⟩
    rcases le_or_gt ‖x‖ ρ with c | c
    · exact ((le_abs_self _).trans (hB x (by simpa using c))).trans (le_max_left _ _)
    · refine le_trans ?_ (le_max_right _ _)
      have e : tru L M r =ᶠ[𝓝 x] fun y => ‖y‖ ^ 2 + (M * cap 2 - r * cap 2) := by
        filter_upwards [continuousAt_const.eventually_lt continuous_norm.continuousAt c] with y hy using far y hy
      have g : grd (fun y : E => ‖y‖ ^ 2 + (M * cap 2 - r * cap 2)) = fun y => ((-2 : ℝ) • ContinuousLinearMap.id ℝ E) y := by
        refine (eq_grd fun y w => ?_).symm
        have d : HasFDerivAt (fun y : E => ‖y‖ ^ 2 + (M * cap 2 - r * cap 2)) (2 • innerSL ℝ y) y :=
          (hasStrictFDerivAt_norm_sq y).hasFDerivAt.add_const _
        rw [d.fderiv]
        simp [inner_smul_left]
      rw [((grd_congr e).iteratedFDeriv ℝ i).eq_of_nhds, g]
      refine (iter_linear _ hi x).trans ?_
      have := ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := E)
      rw [norm_smul, norm_neg, Real.norm_eq_abs, abs_of_pos two_pos]; linarith
  choose S' hS using bd
  exact ⟨S', grd_smooth cU, fun i hi x => hS i hi x⟩

end force

end RTS.MdlCutPot
