import RTS.Directional.NoiseLimit.NoiseLimitRule
import RTS.Directional.StepRule.TwoHalvesDamping

/-!
# The limit of the noise theorem is one matrix (paper: `thm:noise-limit`)

`NoiseLimit.noise_limit` gives the limiting second moment of each linear function of the position. A pointwise limit of
second moments is a quadratic form (`form_of_limit`). So one symmetric matrix `S` gives all these limits, and every entry of
the matrix of second moments converges geometrically to the entry of `S` (`law_matrix`). `limit_matrix` is part (i) in this
form, and `general_limit` is part (iii), for any symmetric damping, with the hypotheses of the paper.
`halves_matrix` applies to the damping from two halves of a batch. -/

open Real Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace RTS.NfxForm

open DampCov DampLimit NoiseLimit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {B : Type*} [Fintype B]
variable {p : B → ℝ} {K : B → E →L[ℝ] E} {A H J V : E →L[ℝ] E} {n : B → E} {m : E} {h c s q : ℝ}

/-- The statement of the paper about a family of laws `F X k`, the law after `k` steps from the start `X`: the matrix of the
second moments of `x - m` converges geometrically to one symmetric matrix `S`, which does not depend on the start, and
`lo H⁻¹ ≤ S ≤ up H⁻¹`. The matrix `I` is the inverse of `H`. -/
def Range (m : E) (H : E →L[ℝ] E) (F : Measure (E × E) → ℕ → Measure (E × E)) (lo up : ℝ) : Prop :=
  ∃ I S : E →L[ℝ] E, (∀ x, H (I x) = x) ∧ (∀ x y, ⟪S x, y⟫ = ⟪x, S y⟫) ∧
    (∀ u, lo * ⟪u, I u⟫ ≤ ⟪u, S u⟫ ∧ ⟪u, S u⟫ ≤ up * ⟪u, I u⟫) ∧
    ∀ X : Measure (E × E), Fin2 m X → ∃ C ρ, 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ k x y,
      |∫ w, ⟪x, w.1 - m⟫ * ⟪y, w.1 - m⟫ ∂F X k - ⟪x, S y⟫| ≤ C * ρ ^ k * (⟪x, I x⟫ + ⟪y, I y⟫)

/-! ### Mixed second moments -/

/-- The mixed second moment of two coordinates of the position. -/
noncomputable def mix (m : E) (X : Measure (E × E)) (x y : E) : ℝ := ∫ w, ⟪x, w.1 - m⟫ * ⟪y, w.1 - m⟫ ∂X

section mixed

variable {X : Measure (E × E)}

theorem mem1 (hX : Fin2 m X) (x : E) : MemLp (fun w : E × E => ⟪x, w.1 - m⟫) 2 X := by
  have e : (fun w : E × E => ⟪x, w.1 - m⟫) = lin m (x, 0) := funext fun w => by simp [lin]
  rw [e]; exact hX.2 _

theorem mix_int (hX : Fin2 m X) (x y : E) : Integrable (fun w : E × E => ⟪x, w.1 - m⟫ * ⟪y, w.1 - m⟫) X :=
  (mem1 hX x).integrable_mul (mem1 hX y)

theorem mix_add (hX : Fin2 m X) (x x' y : E) : mix m X (x + x') y = mix m X x y + mix m X x' y := by
  rw [mix, mix, mix, ← integral_add (mix_int hX x y) (mix_int hX x' y)]
  exact integral_congr_ae (.of_forall fun w => by simp only [inner_add_left]; ring)

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem mix_smul (t : ℝ) (x y : E) : mix m X (t • x) y = t * mix m X x y := by
  rw [mix, mix, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun w => by simp only [real_inner_smul_left]; ring)

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem mix_comm (x y : E) : mix m X x y = mix m X y x := by
  rw [mix, mix]; exact integral_congr_ae (.of_forall fun w => mul_comm _ _)

/-- Polarization. -/
theorem mix_polar (hX : Fin2 m X) (x y : E) :
    mix m X x y = (∫ w, ⟪x + y, w.1 - m⟫ ^ 2 ∂X - ∫ w, ⟪x - y, w.1 - m⟫ ^ 2 ∂X) / 4 := by
  rw [← integral_sub (mem1 hX _).integrable_sq (mem1 hX _).integrable_sq, ← integral_div, mix]
  exact integral_congr_ae (.of_forall fun w => by simp only [inner_add_left, inner_sub_left]; ring)

end mixed

/-- **A pointwise limit of second moments is a quadratic form** (last step of the proof of `thm:noise-limit`(i)). -/
theorem form_of_limit {X : ℕ → Measure (E × E)} (hX : ∀ k, Fin2 m (X k)) {G : E → ℝ}
    (hG : ∀ u, Tendsto (fun k => ∫ w, ⟪u, w.1 - m⟫ ^ 2 ∂X k) atTop (𝓝 (G u))) :
    ∃ S : E →L[ℝ] E, (∀ x y, ⟪S x, y⟫ = ⟪x, S y⟫) ∧ (∀ u, ⟪u, S u⟫ = G u) ∧ ∀ x y, ⟪x, S y⟫ = (G (x + y) - G (x - y)) / 4 := by
  obtain ⟨F, hF⟩ : ∃ F : E → E → ℝ, ∀ x y, F x y = (G (x + y) - G (x - y)) / 4 := ⟨_, fun _ _ => rfl⟩
  have lim : ∀ x y, Tendsto (fun k => mix m (X k) x y) atTop (𝓝 (F x y)) := fun x y => by
    rw [hF]
    exact (((hG (x + y)).sub (hG (x - y))).div_const 4).congr fun k => (mix_polar (hX k) x y).symm
  have add : ∀ x x' y, F (x + x') y = F x y + F x' y := fun x x' y =>
    tendsto_nhds_unique (lim _ _) (((lim x y).add (lim x' y)).congr fun k => (mix_add (hX k) x x' y).symm)
  have smul : ∀ (t : ℝ) x y, F (t • x) y = t * F x y := fun t x y =>
    tendsto_nhds_unique (lim _ _) (((lim x y).const_mul t).congr fun k => (mix_smul t x y).symm)
  have comm : ∀ x y, F x y = F y x := fun x y =>
    tendsto_nhds_unique (lim x y) ((lim y x).congr fun k => mix_comm y x)
  have diag : ∀ u, F u u = G u := fun u => by
    refine tendsto_nhds_unique (lim u u) ((hG u).congr fun k => ?_)
    rw [mix]; exact integral_congr_ae (.of_forall fun w => sq _)
  let b := stdOrthonormalBasis ℝ E
  let L : E →ₗ[ℝ] E :=
    { toFun := fun y => ∑ i, F y (b i) • b i
      map_add' := fun y y' => by simp only [add, add_smul, sum_add_distrib]
      map_smul' := fun t y => by simp only [smul, mul_smul, smul_sum, RingHom.id_apply] }
  have val : ∀ x y, ⟪x, L y⟫ = F x y := fun x y => by
    let l : E →ₗ[ℝ] ℝ := ⟨⟨fun x => F x y, fun x x' => add x x' y⟩, fun t x => smul t x y⟩
    have e : l x = l (∑ i, ⟪b i, x⟫ • b i) := by rw [b.sum_repr']
    rw [map_sum] at e
    have e2 : ∀ i, l (⟪b i, x⟫ • b i) = ⟪b i, x⟫ * F (b i) y := fun i => smul _ _ _
    simp only [e2] at e
    change _ = l x
    rw [e]
    change ⟪x, ∑ i, F y (b i) • b i⟫ = _
    rw [inner_sum]
    exact sum_congr rfl fun i _ => by rw [real_inner_smul_right, comm y, real_inner_comm]; ring
  refine ⟨LinearMap.toContinuousLinearMap L, fun x y => ?_, fun u => ?_, fun x y => ?_⟩
  · change ⟪L x, y⟫ = ⟪x, L y⟫
    rw [real_inner_comm, val, val, comm]
  · exact (val u u).trans (diag u)
  · exact (val x y).trans (hF x y)

/-! ### Finite second moments of the chain, for any damping -/

/-- A continuous linear function of the centered state is one of the functions `lin`. -/
theorem functional (L : E × E →L[ℝ] ℝ) : ∃ z : E × E, ∀ w, lin m z w = L (w.1 - m, w.2) :=
  ⟨((InnerProductSpace.toDual ℝ E).symm (L.comp (.inl ℝ E E)), (InnerProductSpace.toDual ℝ E).symm (L.comp (.inr ℝ E E))),
    fun w => by
    simp only [lin, InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.inr_apply]
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]⟩

theorem fin2_nxt (p0 : ∀ b, 0 ≤ p b) (p1 : ∑ b, p b = 1) {X : Measure (E × E)} (hX : Fin2 m X) :
    Fin2 m (nxt p K H n m h c s X) := by
  have := hX.1
  have pm : ∀ b, Measurable (stp H m h c s (K b) (n b)) := fun b => stp_meas _ _
  have ml : ∀ b z, MemLp (fun w => lin m z (stp H m h c s (K b) (n b) w)) 2 (X.prod (stdGaussian E)) := fun b z => by
    let Y : E × E →L[ℝ] E := .fst ℝ E E + (h / 2) • .snd ℝ E E
    let V1 : E × E →L[ℝ] E := (K b).comp (.snd ℝ E E) - h • H.comp Y
    obtain ⟨z', hz⟩ := functional (m := m) ((innerSL ℝ z.1).comp (Y + (h / 2) • V1) + c • (innerSL ℝ z.2).comp V1)
    have j := (joint hX z' (h / 2 * h * ⟪z.1, n b⟫ + c * h * ⟪z.2, n b⟫) (s • z.2)).1
    have e : (fun w => lin m z (stp H m h c s (K b) (n b) w)) =
        fun w => lin m z' w.1 + (h / 2 * h * ⟪z.1, n b⟫ + c * h * ⟪z.2, n b⟫) + ⟪s • z.2, w.2⟫ := by
      funext ⟨⟨x, v⟩, ξ⟩
      rw [hz]
      obtain ⟨u, rfl⟩ : ∃ u, x = u + m := ⟨x - m, (sub_add_cancel x m).symm⟩
      have e1 : u + m + (h / 2) • v - m = u + (h / 2) • v := by abel
      have e2 : ∀ a : E, u + m + (h / 2) • v + a - m = u + (h / 2) • v + a := fun a => by abel
      have e3 : ((innerSL ℝ z.1).comp (Y + (h / 2) • V1) + c • (innerSL ℝ z.2).comp V1) (u + m - m, v) =
          ⟪z.1, (u + (h / 2) • v) + (h / 2) • (K b v - h • H (u + (h / 2) • v))⟫ +
            c * ⟪z.2, K b v - h • H (u + (h / 2) • v)⟫ := by
        rw [add_sub_cancel_right]; rfl
      change _ = ((innerSL ℝ z.1).comp (Y + (h / 2) • V1) + c • (innerSL ℝ z.2).comp V1) (u + m - m, v) + _ + _
      rw [e3]
      simp only [lin, stp, e1, e2]
      simp only [inner_add_right, inner_sub_right, inner_neg_right, real_inner_smul_right, real_inner_smul_left]
      ring
    rw [e]; exact j
  have ml' : ∀ b z, MemLp (lin m z) 2 ((X.prod (stdGaussian E)).map (stp H m h c s (K b) (n b))) := fun b z => by
    rw [memLp_map_measure_iff (lin_meas z).aestronglyMeasurable (pm b).aemeasurable]; exact ml b z
  have fin : ∀ b, IsProbabilityMeasure ((X.prod (stdGaussian E)).map (stp H m h c s (K b) (n b))) := fun b =>
    (Measure.isProbabilityMeasure_map_iff (pm b).aemeasurable).mpr inferInstance
  have in2 : ∀ b z, Integrable (fun w => lin m z w ^ 2)
      (ENNReal.ofReal (p b) • (X.prod (stdGaussian E)).map (stp H m h c s (K b) (n b))) :=
    fun b z => (ml' b z).integrable_sq.smul_measure ENNReal.ofReal_ne_top
  refine ⟨⟨?_⟩, fun z => ?_⟩
  · simp only [nxt, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun b _ => p0 b, p1, ENNReal.ofReal_one]
  · rw [memLp_two_iff_integrable_sq (lin_meas z).aestronglyMeasurable]
    exact integrable_finsetSum_measure.mpr fun b _ => in2 b z

theorem fin2_law (p0 : ∀ b, 0 ≤ p b) (p1 : ∑ b, p b = 1) {X : Measure (E × E)} (hX : Fin2 m X) (k : ℕ) :
    Fin2 m (law p K H n m h c s X k) := by
  induction k with
  | zero => exact hX
  | succ k ih => rw [law, Function.iterate_succ_apply']; exact fin2_nxt p0 p1 ih

/-- The start at the point `(m, 0)`. -/
theorem fin2_point : Fin2 m (Measure.dirac (m, (0 : E))) :=
  ⟨inferInstance, fun z => (memLp_const (lin m z (m, 0))).ae_eq (ae_eq_dirac (lin m z)).symm⟩

/-- **One matrix gives all limits.** If the second moment of every linear function of the position converges geometrically to a
number that does not depend on the start, then the matrix of second moments converges geometrically to one symmetric matrix. -/
theorem law_matrix (p0 : ∀ b, 0 ≤ p b) (p1 : ∑ b, p b = 1) {G : E → ℝ}
    (conv : ∀ X : Measure (E × E), Fin2 m X → ∃ C γ, 0 ≤ C ∧ 0 < γ ∧ γ < 1 ∧ ∀ k u,
      |∫ w, ⟪u, w.1 - m⟫ ^ 2 ∂law p K H n m h c s X k - G u| ≤ C * γ ^ k * ⟪u, J u⟫) :
    ∃ S : E →L[ℝ] E, (∀ x y, ⟪S x, y⟫ = ⟪x, S y⟫) ∧ (∀ u, ⟪u, S u⟫ = G u) ∧
      ∀ X : Measure (E × E), Fin2 m X → ∃ C γ, 0 ≤ C ∧ 0 < γ ∧ γ < 1 ∧ ∀ k x y,
        |∫ w, ⟪x, w.1 - m⟫ * ⟪y, w.1 - m⟫ ∂law p K H n m h c s X k - ⟪x, S y⟫| ≤ C * γ ^ k * (⟪x, J x⟫ + ⟪y, J y⟫) := by
  obtain ⟨C₀, γ₀, -, g0, g1, h₀⟩ := conv _ fin2_point
  obtain ⟨S, sS, dS, pS⟩ := form_of_limit (G := G)
    (fun k => fin2_law (K := K) (H := H) (n := n) (h := h) (c := c) (s := s) p0 p1 (fin2_point (m := m)) k) fun u => by
      rw [← tendsto_sub_nhds_zero_iff]
      refine squeeze_zero_norm (fun k => h₀ k u) ?_
      have := ((tendsto_pow_atTop_nhds_zero_of_lt_one g0.le g1).const_mul C₀).mul_const ⟪u, J u⟫
      simpa using this
  refine ⟨S, sS, dS, fun X hX => ?_⟩
  obtain ⟨C, γ, C0, γ0, γ1, hC⟩ := conv X hX
  refine ⟨C / 2, γ, by positivity, γ0, γ1, fun k x y => ?_⟩
  have e := mix_polar (fin2_law (K := K) (H := H) (n := n) (h := h) (c := c) (s := s) p0 p1 hX k) x y
  rw [mix] at e
  rw [e, pS]
  have a1 := abs_le.mp (hC k (x + y))
  have a2 := abs_le.mp (hC k (x - y))
  have par : ⟪x + y, J (x + y)⟫ + ⟪x - y, J (x - y)⟫ = 2 * (⟪x, J x⟫ + ⟪y, J y⟫) := by
    simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]; ring
  have t : C * γ ^ k * ⟪x + y, J (x + y)⟫ + C * γ ^ k * ⟪x - y, J (x - y)⟫ = 4 * (C / 2 * γ ^ k * (⟪x, J x⟫ + ⟪y, J y⟫)) := by
    rw [← mul_add, par]; ring
  exact abs_le.mpr ⟨by linarith [a1.1, a2.2], by linarith [a1.2, a2.1]⟩

/-! ### The theorem of the paper -/

/-- **`thm:noise-limit`, part (i).** Damping `1 - Z_b / 2` with an unbiased batch covariance `Z_b` of the kick noise,
`Z + h² H ≤ q`, `E (Z_b - Z)² ≤ ζ Z` and `q + ζ < 4`. From every start with finite second moments the matrix of second moments
converges geometrically to one matrix `S`, and `(1 - q / 4) H⁻¹ ≤ S ≤ (1 - ζ / (4 - q))⁻¹ H⁻¹`. -/
theorem limit_matrix {Zb : B → E →L[ℝ] E} {Z : E →L[ℝ] E} {ζ : ℝ} (p0 : ∀ b, 0 ≤ p b) (p1 : ∑ b, p b = 1)
    (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (h0 : 0 < h) (cs1 : c ^ 2 + s ^ 2 = 1) (s0 : 0 < s)
    (hZ : ∀ e, ∑ b, p b • Zb b e = Z e) (sZ : ∀ b x y, ⟪Zb b x, y⟫ = ⟪x, Zb b y⟫)
    (hn : ∑ b, p b • n b = 0) (cov : ∀ e, ⟪Z e, e⟫ = ∑ b, p b * (h * ⟪e, n b⟫) ^ 2)
    (q0 : 0 < q) (Qq : ∀ x, ⟪Z x, x⟫ + h ^ 2 * ⟪H x, x⟫ ≤ q * ‖x‖ ^ 2) (ζ0 : 0 ≤ ζ) (hq : q + ζ < 4)
    (sp : ∀ e, ∑ b, p b * ‖Zb b e - Z e‖ ^ 2 ≤ ζ * ⟪Z e, e⟫) :
    Range m H (law p (fun b => ContinuousLinearMap.id ℝ E - (1 / 2 : ℝ) • Zb b) H n m h c s)
      (1 - q / 4) (1 - ζ / (4 - q))⁻¹ := by
  obtain ⟨J, HJ, Γ, bd, conv⟩ := noise_limit (m := m) p0 p1 sH posH h0 cs1 s0 hZ sZ hn cov q0 Qq ζ0 hq sp
  obtain ⟨S, sS, dS, cS⟩ := law_matrix (G := fun u => Γ (u, 0)) p0 p1 conv
  exact ⟨J, S, HJ, sS, fun u => by rw [dS]; exact bd u, cS⟩

omit [MeasurableSpace E] [BorelSpace E] in
/-- The data of a step with any symmetric damping. -/
theorem data (p0 : ∀ b, 0 ≤ p b) (p1 : ∑ b, p b = 1) (mean : ∀ e, ∑ b, p b • K b e = A e)
    (sK : ∀ b x y, ⟪K b x, y⟫ = ⟪x, K b y⟫) (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (h0 : 0 < h)
    (cs1 : c ^ 2 + s ^ 2 = 1) (q0 : 0 < q) (q4 : q < 4) (R0 : ∀ x, 0 ≤ ⟪x - A x, x⟫)
    (Qq : ∀ x, 2 * ⟪x - A x, x⟫ + h ^ 2 * ⟪H x, x⟫ ≤ q * ‖x‖ ^ 2) : ∃ J V : E →L[ℝ] E, Step p K A H J V h c s q := by
  have H0 : ∀ e, 0 ≤ ⟪H e, e⟫ := fun e => by
    by_cases he : e = 0
    · simp [he]
    · exact (posH e he).le
  obtain ⟨J, HJ, JH⟩ := inverse H posH
  let M : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - (1 / 4 : ℝ) • ((2 : ℝ) • (ContinuousLinearMap.id ℝ E - A) + h ^ 2 • H)
  have Me : ∀ x, M x = x - (1 / 4 : ℝ) • ((2 : ℝ) • (x - A x) + h ^ 2 • H x) := fun x => rfl
  obtain ⟨V, hV, hV'⟩ := inverse M fun x hx => by
    have nz := norm_pos_iff.mpr hx
    have : ⟪M x, x⟫ = ‖x‖ ^ 2 - 1 / 4 * (2 * ⟪x - A x, x⟫ + h ^ 2 * ⟪H x, x⟫) := by
      rw [Me, inner_sub_left, inner_smul_left, inner_add_left, inner_smul_left, inner_smul_left,
        real_inner_self_eq_norm_sq]; simp
    rw [this]
    nlinarith [Qq x, pow_pos nz 2]
  exact ⟨J, V,
    { p0 := p0, p1 := p1, sH := sH, HJ := HJ, JH := JH, posH := posH, h0 := h0, cs1 := cs1, q4 := q4, q0 := q0,
      mean := mean, sK := sK
      Q0 := fun x => by have := R0 x; have := H0 x; positivity
      Qq := Qq, hV := fun x => hV x, hV' := fun x => hV' x }⟩

/-- **`thm:noise-limit`, part (iii).** Any symmetric damping `K b` computed from the batch, with mean `A`. With `R = 2 (1 -
A)`, `W = E (K - A)²` and the noise covariance `Z = h² E (n nᵀ)`, the conditions are `R + h² H ≤ q < 4`, `Z + a / (1 - q / 4)
W ≤ a R` and `a' (R - W) ≤ Z`. The limit satisfies `a' H⁻¹ ≤ S ≤ a H⁻¹`. -/
theorem general_limit (p0 : ∀ b, 0 ≤ p b) (p1 : ∑ b, p b = 1) (mean : ∀ e, ∑ b, p b • K b e = A e)
    (sK : ∀ b x y, ⟪K b x, y⟫ = ⟪x, K b y⟫) (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (h0 : 0 < h)
    (cs1 : c ^ 2 + s ^ 2 = 1) (s0 : 0 < s) (hn : ∑ b, p b • n b = 0) (q0 : 0 < q) (q4 : q < 4)
    (Qq : ∀ x, 2 * ⟪x - A x, x⟫ + h ^ 2 * ⟪H x, x⟫ ≤ q * ‖x‖ ^ 2) {a a' : ℝ} (a1 : 1 ≤ a)
    (up : ∀ e, ∑ b, p b * (h * ⟪e, n b⟫) ^ 2 + a / (1 - q / 4) * ∑ b, p b * ‖K b e - A e‖ ^ 2 ≤ a * (2 * ⟪e - A e, e⟫))
    (a0' : 0 ≤ a') (a1' : a' ≤ 1 - q / 4)
    (lo : ∀ e, a' * (2 * ⟪e - A e, e⟫ - ∑ b, p b * ‖K b e - A e‖ ^ 2) ≤ ∑ b, p b * (h * ⟪e, n b⟫) ^ 2) :
    Range m H (law p K H n m h c s) a' a := by
  have r : 0 < 1 - q / 4 := by linarith
  have R0 : ∀ x, 0 ≤ ⟪x - A x, x⟫ := fun x => by
    have t1 : 0 ≤ ∑ b, p b * (h * ⟪x, n b⟫) ^ 2 := sum_nonneg fun b _ => mul_nonneg (p0 b) (sq_nonneg _)
    have t2 : 0 ≤ ∑ b, p b * ‖K b x - A x‖ ^ 2 := sum_nonneg fun b _ => mul_nonneg (p0 b) (sq_nonneg _)
    have t3 : 0 ≤ a / (1 - q / 4) * ∑ b, p b * ‖K b x - A x‖ ^ 2 := by positivity
    by_contra hc
    have : a * (2 * ⟪x - A x, x⟫) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
    linarith [up x]
  obtain ⟨J, V, S⟩ := data (s := s) (c := c) p0 p1 mean sK sH posH h0 cs1 q0 q4 R0 Qq
  obtain ⟨Γ, bd, conv⟩ := second_moments (m := m) (n := n) S s0 hn a1 (fun e => by
    have : a * (chi p K A e / (1 - q / 4)) = a / (1 - q / 4) * ∑ b, p b * ‖K b e - A e‖ ^ 2 := by rw [chi]; ring
    rw [this]; exact up e) a0' a1' lo
  have g : ∀ u : E, Gs J V (u, 0) = ⟪u, J u⟫ := fun u => by simp [Gs]
  obtain ⟨S', sS, dS, cS⟩ := law_matrix (J := J) (G := fun u => Γ (u, 0)) p0 p1 fun X hX => by
    obtain ⟨C, γ, C0, γ0, γ1, hC⟩ := conv X hX
    refine ⟨C, γ, C0, γ0, γ1, fun k u => ?_⟩
    have := hC k (u, 0)
    rw [g] at this
    simpa only [lin, inner_zero_left, add_zero] using this
  exact ⟨J, S', S.HJ, sS, fun u => by rw [dS, ← g]; exact bd (u, 0), cS⟩

/-- The limit for the damping from two halves of a batch is one matrix. The hypothesis is the conclusion of
`CutSharp.half_gen` and of the theorems that follow from it. -/
theorem halves_matrix {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} {R : Ω → E →L[ℝ] E} {v : Ω → E} {ω lo up : ℝ} (ω0 : 0 < ω)
    (T : CutSharp.Half μ R v h) (lim : ∃ I : E →L[ℝ] E, (∀ x, H (I x) = x) ∧ ∃ Γ : E × E → ℝ,
      (∀ y, lo * ⟪y, I y⟫ ≤ Γ (y, 0) ∧ Γ (y, 0) ≤ up * ⟪y, I y⟫) ∧
      ∀ X : Measure (E × E), Fin2 m X → ∃ C ρ, 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ k y,
        |∫ x, ⟪y, x.1 - m⟫ ^ 2 ∂CutSharp.chain2 μ R v ω H m h c s X k - Γ (y, 0)| ≤ C * ρ ^ k * ⟪y, I y⟫) :
    Range m H (CutSharp.chain2 μ R v ω H m h c s) lo up := by
  obtain ⟨I, HI, Γ, bd, conv⟩ := lim
  have P := T.pair ω0
  obtain ⟨S, sS, dS, cS⟩ := law_matrix (J := I) (G := fun u => Γ (u, 0)) P.p0 P.p1 conv
  exact ⟨I, S, HI, sS, fun u => by rw [dS]; exact bd u, cS⟩

end RTS.NfxForm
