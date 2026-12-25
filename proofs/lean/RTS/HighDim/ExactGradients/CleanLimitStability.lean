import RTS.Concentration.LimitMap.CleanFixedOrbit

/-!
# The limit map as the limit of the DKD step, and its stability (paper: `thm:limit-chain`(i))

* `reduced`: one DKD step on `N(0, I_D)` acts on `(R, Q) = (|x|²/D, x·u/√D)` by `Fk κ h` with `κ = D/(D-1)`.
* `converges`: as `D → ∞` at fixed `h` this map converges to `F h`, locally uniformly in the state.
* `fixed_unique_closed`: `(R_c, 0)` is the only fixed point on `{Q² ≤ R}`.
* `power_bounded`: for `h < 2` the powers of the derivative at the fixed point are bounded.
* `marginal`: at `h = 2` the derivative has the eigenvalue `-1`.
* `unstable`: for `h > 2` the derivative has an eigenvalue below `-1`, and orbits that start arbitrarily close to the
  fixed point leave a fixed neighbourhood of it.
-/

open Real Filter Topology
open scoped RealInnerProductSpace Matrix

namespace RTS.LimitStability

open LimitOrbit

section reduction

/-- `ee` with the rapidity `κ h √r`. -/
noncomputable def ek (κ h r p : ℝ) : ℝ :=
  (p * cosh (κ * h * √r) - √r * sinh (κ * h * √r)) / (cosh (κ * h * √r) - p / √r * sinh (κ * h * √r))

/-- The reduced DKD step with the rapidity `κ h √r`, `κ = D/(D-1)`. -/
noncomputable def Fk (κ h : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (rr h z.1 z.2 + h * ek κ h (rr h z.1 z.2) (pp h z.2) + h ^ 2 / 4, ek κ h (rr h z.1 z.2) (pp h z.2) + h / 2)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- One DKD step on `N(0, I_D)` for the pair `(x, u)`: half drift, kick with rapidity `h |y| / (D-1)` toward the origin,
half drift. -/
noncomputable def dkd (D h : ℝ) (z : E × E) : E × E :=
  let y := z.1 + (h / 2) • z.2
  let v := kick (h * ‖y‖ / (D - 1)) (-(‖y‖⁻¹ • y)) z.2
  (y + (h / 2) • v, v)

/-- `(R, Q) = (|x|²/D, x·u/√D)`. -/
noncomputable def red (D : ℝ) (z : E × E) : ℝ × ℝ := (‖z.1‖ ^ 2 / D, ⟪z.1, z.2⟫ / √D)

/-- **The reduced step.** With `h = √D ĥ` one step acts on `(R, Q)` by `Fk (D/(D-1)) ĥ`. -/
theorem reduced {D h : ℝ} (hD : 1 < D) {x u : E} (hu : ‖u‖ = 1) (hy : x + (√D * h / 2) • u ≠ 0) :
    red D (dkd D (√D * h) (x, u)) = Fk (D / (D - 1)) h (red D (x, u)) := by
  obtain ⟨s, s0, rfl⟩ : ∃ s, 0 < s ∧ D = s ^ 2 :=
    ⟨√D, sqrt_pos.mpr (by linarith), (sq_sqrt (by linarith)).symm⟩
  have s1 : √(s ^ 2) = s := sqrt_sq s0.le
  have D1 : 0 < s ^ 2 - 1 := by linarith
  rw [s1] at hy ⊢
  obtain ⟨y, hyd⟩ : ∃ y, y = x + (s * h / 2) • u := ⟨_, rfl⟩
  rw [← hyd] at hy
  have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have uu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have yy : ‖y‖ ^ 2 = ‖x‖ ^ 2 + s * h * ⟪x, u⟫ + (s * h / 2) ^ 2 := by
    rw [hyd, norm_add_sq_real, inner_smul_right, norm_smul, hu, mul_one, norm_eq_abs, sq_abs]; ring
  have yu : ⟪y, u⟫ = ⟪x, u⟫ + s * h / 2 := by rw [hyd, inner_add_left, inner_smul_left, uu]; simp
  have hr : rr h (‖x‖ ^ 2 / s ^ 2) (⟪x, u⟫ / s) = (‖y‖ / s) ^ 2 := by
    rw [div_pow, yy, rr]; field_simp; ring
  have hp : pp h (⟪x, u⟫ / s) = ⟪y, u⟫ / s := by rw [yu, pp]; field_simp
  have hs : √((‖y‖ / s) ^ 2) = ‖y‖ / s := sqrt_sq (by positivity)
  have he : ‖-(‖y‖⁻¹ • y)‖ = 1 := by rw [norm_neg, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  obtain ⟨v, hv⟩ : ∃ v, v = kick (s * h * ‖y‖ / (s ^ 2 - 1)) (-(‖y‖⁻¹ • y)) u := ⟨_, rfl⟩
  have nv : ‖v‖ = 1 := by rw [hv]; exact norm_kick _ he hu
  have ue : ⟪u, -(‖y‖⁻¹ • y)⟫ = -(⟪y, u⟫ / ‖y‖) := by
    rw [inner_neg_right, inner_smul_right, real_inner_comm]; ring
  have hδ : s ^ 2 / (s ^ 2 - 1) * h * (‖y‖ / s) = s * h * ‖y‖ / (s ^ 2 - 1) := by
    field_simp
  have hZ := Z_pos (s * h * ‖y‖ / (s ^ 2 - 1)) he hu
  rw [Z, ue] at hZ
  have hq : ⟪y, v⟫ / s = ek (s ^ 2 / (s ^ 2 - 1)) h ((‖y‖ / s) ^ 2) (⟪y, u⟫ / s) := by
    have h1 := inner_kick (s * h * ‖y‖ / (s ^ 2 - 1)) (u := u) he
    rw [← hv, ue, Z, ue, inner_neg_right, inner_smul_right] at h1
    have h2 : ⟪y, v⟫ = -‖y‖ * -(‖y‖⁻¹ * ⟪v, y⟫) := by rw [real_inner_comm]; field_simp
    rw [h2, h1, ek, hs, hδ, show ⟪y, u⟫ / s / (‖y‖ / s) = ⟪y, u⟫ / ‖y‖ by field_simp]
    generalize cosh (s * h * ‖y‖ / (s ^ 2 - 1)) = a at hZ ⊢
    generalize sinh (s * h * ‖y‖ / (s ^ 2 - 1)) = b at hZ ⊢
    rw [mul_div_assoc', div_div, div_eq_div_iff (by positivity) (by linarith)]
    field_simp; ring
  have vv : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, nv]; norm_num
  have r1 : ‖y + (s * h / 2) • v‖ ^ 2 / s ^ 2 = (‖y‖ / s) ^ 2 + h * (⟪y, v⟫ / s) + h ^ 2 / 4 := by
    rw [norm_add_sq_real, inner_smul_right, norm_smul, nv, mul_one, norm_eq_abs, sq_abs, div_pow]
    field_simp; ring
  have r2 : ⟪y + (s * h / 2) • v, v⟫ / s = ⟪y, v⟫ / s + h / 2 := by
    rw [inner_add_left, inner_smul_left, vv]; simp only [conj_trivial]; field_simp
  simp only [red, dkd, s1, ← hyd, ← hv, Fk, hr, hp, r1, r2, hq]

theorem den_pos {r p : ℝ} (hr : 0 < r) (hp : p ^ 2 ≤ r) (a : ℝ) : 0 < cosh a - p / √r * sinh a := by
  have hs := sqrt_pos.mpr hr
  have h1 : |p / √r| ≤ 1 := by
    rw [abs_div, abs_of_pos hs, div_le_one hs]; exact abs_le_sqrt hp
  have h2 : |p / √r * sinh a| ≤ |sinh a| := by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) h1
  have h3 : |sinh a| < cosh a := by
    rw [abs_lt]
    have e1 := sinh_lt_cosh a
    have e2 := sinh_lt_cosh (-a)
    rw [sinh_neg, cosh_neg] at e2
    exact ⟨by linarith, e1⟩
  linarith [le_abs_self (p / √r * sinh a)]

theorem Fk_one (h : ℝ) (z : ℝ × ℝ) : Fk 1 h z = F h z := by simp only [Fk, F, ek, ee, one_mul]

/-- Joint continuity in `κ` and in the state. -/
theorem Fk_continuousAt {κ h : ℝ} {z : ℝ × ℝ} (hz : z.2 ^ 2 ≤ z.1) (hr : 0 < rr h z.1 z.2) :
    ContinuousAt (fun w : ℝ × (ℝ × ℝ) => Fk w.1 h w.2) (κ, z) := by
  have hp : pp h z.2 ^ 2 ≤ rr h z.1 z.2 := by unfold pp rr; nlinarith
  have hs : √(rr h z.1 z.2) ≠ 0 := (sqrt_pos.mpr hr).ne'
  have hd := (den_pos hr hp (κ * h * √(rr h z.1 z.2))).ne'
  have c1 : ContinuousAt (fun w : ℝ × (ℝ × ℝ) => rr h w.2.1 w.2.2) (κ, z) := by unfold rr; fun_prop
  have c2 : ContinuousAt (fun w : ℝ × (ℝ × ℝ) => pp h w.2.2) (κ, z) := by unfold pp; fun_prop
  have c3 : ContinuousAt (fun w : ℝ × (ℝ × ℝ) => ek w.1 h (rr h w.2.1 w.2.2) (pp h w.2.2)) (κ, z) := by
    have c4 : ContinuousAt (fun w : ℝ × (ℝ × ℝ) => √(rr h w.2.1 w.2.2)) (κ, z) := c1.sqrt
    have c5 : ContinuousAt (fun w : ℝ × (ℝ × ℝ) => w.1 * h * √(rr h w.2.1 w.2.2)) (κ, z) :=
      (continuousAt_fst.mul continuousAt_const).mul c4
    have c6 := (continuous_cosh.continuousAt (x := κ * h * √(rr h z.1 z.2))).comp
      (f := fun w : ℝ × (ℝ × ℝ) => w.1 * h * √(rr h w.2.1 w.2.2)) (x := (κ, z)) c5
    have c7 := (continuous_sinh.continuousAt (x := κ * h * √(rr h z.1 z.2))).comp
      (f := fun w : ℝ × (ℝ × ℝ) => w.1 * h * √(rr h w.2.1 w.2.2)) (x := (κ, z)) c5
    exact ((c2.mul c6).sub (c4.mul c7)).div (c6.sub ((c2.div c4 hs).mul c7)) hd
  unfold Fk
  fun_prop

/-- **The limit `D → ∞`** at fixed `h`: the reduced steps converge to `F h`, also along converging states. -/
theorem converges {h : ℝ} {z : ℝ × ℝ} (hz : z.2 ^ 2 ≤ z.1) (hr : 0 < rr h z.1 z.2) {w : ℕ → ℝ × ℝ}
    (hw : Tendsto w atTop (𝓝 z)) :
    Tendsto (fun D : ℕ => Fk ((D : ℝ) / (D - 1)) h (w D)) atTop (𝓝 (F h z)) := by
  have hk : Tendsto (fun D : ℕ => (D : ℝ) / (D - 1)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun D : ℕ => ((D : ℝ) - 1)⁻¹) atTop (𝓝 0) :=
      (tendsto_atTop_add_const_right _ (-1) tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    have h2 := h1.const_add 1
    rw [add_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with D hD
    have : (1 : ℝ) < D := by exact_mod_cast hD
    have : (D : ℝ) - 1 ≠ 0 := by linarith
    field_simp; ring
  have := (Fk_continuousAt (κ := 1) hz hr).tendsto.comp (hk.prodMk_nhds hw)
  simpa only [Fk_one, Function.comp_def] using this

end reduction

variable {h δ : ℝ}

/-- `thm:limit-chain`(i): the fixed point is unique on the whole state space `{Q² ≤ R}`. -/
theorem fixed_unique_closed (h0 : 0 < h) (d0 : 0 < δ) (hd : 2 * δ * tanh (δ / 2) = h ^ 2) {R Q : ℝ}
    (hm : Q ^ 2 ≤ R) (hF : F h (R, Q) = (R, Q)) : R = δ / sinh δ ∧ Q = 0 := by
  rcases hm.lt_or_eq with h1 | h1
  · exact fixed_unique h0 d0 hd h1 hF
  · exfalso
    have e1 := congrArg Prod.snd hF
    have e2 := congrArg Prod.fst hF
    simp only [F] at e1 e2
    have hQ : Q = 0 := by
      have : h * (2 * Q) = 0 := by
        have e4 : ee h (rr h R Q) (pp h Q) = Q - h / 2 := by linarith
        rw [e4, rr] at e2; linarith
      simpa [h0.ne'] using this
    subst hQ
    have hR : R = 0 := by simpa using h1.symm
    subst hR
    have r0 : rr h 0 0 = (h / 2) ^ 2 := by rw [rr]; ring
    have hs : √((h / 2) ^ 2) = h / 2 := sqrt_sq (by positivity)
    have hc := sinh_lt_cosh (h * (h / 2))
    have h2 : (h / 2 : ℝ) ≠ 0 := by positivity
    rw [r0, pp, ee, hs, zero_add, div_self h2, one_mul, ← mul_sub, mul_div_assoc,
      div_self (by linarith : cosh (h * (h / 2)) - sinh (h * (h / 2)) ≠ 0)] at e1
    linarith

/-- The quadratic form `-(κ/h) x² + h (2 + κ) y²` is invariant under the derivative. -/
theorem form (h0 : 0 < h) (x y : ℝ) :
    -(kap δ / h) * (J h δ 0 0 * x + J h δ 0 1 * y) ^ 2 + h * (2 + kap δ) * (J h δ 1 0 * x + J h δ 1 1 * y) ^ 2 =
      -(kap δ / h) * x ^ 2 + h * (2 + kap δ) * y ^ 2 := by
  simp only [J, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  field_simp; ring

theorem trace_eq : (J h δ).trace = 2 * (1 + kap δ) := by rw [J, Matrix.trace_fin_two_of]; ring

theorem kap_neg (d0 : 0 < δ) : kap δ < 0 := by
  have ht : 0 < tanh (δ / 2) := tanh_pos (by linarith)
  have h2 : 0 < 1 - tanh (δ / 2) ^ 2 := by linarith [tanh_sq_lt_one (δ / 2)]
  have : 0 < 2 * tanh (δ / 2) ^ 2 + δ * tanh (δ / 2) * (1 - tanh (δ / 2) ^ 2) := by positivity
  rw [kap]; linarith

/-- `thm:limit-chain`(i), linear stability: for `h < 2` the powers of the derivative at the fixed point are bounded. -/
theorem power_bounded (h0 : 0 < h) (d0 : 0 < δ) (hd : 2 * δ * tanh (δ / 2) = h ^ 2) (h2 : h < 2) :
    ∃ C : ℝ, ∀ (n : ℕ) (v : Fin 2 → ℝ), ‖(J h δ ^ n) *ᵥ v‖ ≤ C * ‖v‖ := by
  have k1 := kap_neg d0
  have k2 : -2 < kap δ := by
    have := (abs_lt.mp ((stable_iff h0 d0 hd).1.mpr h2)).1
    rw [trace_eq] at this; linarith
  obtain ⟨a, ha⟩ : ∃ a, a = -(kap δ / h) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = h * (2 + kap δ) := ⟨_, rfl⟩
  have a0 : 0 < a := by rw [ha]; have := div_neg_of_neg_of_pos k1 h0; linarith
  have b0 : 0 < b := by rw [hb]; exact mul_pos h0 (by linarith)
  have inv : ∀ (n : ℕ) (v : Fin 2 → ℝ), a * ((J h δ ^ n) *ᵥ v) 0 ^ 2 + b * ((J h δ ^ n) *ᵥ v) 1 ^ 2 =
      a * v 0 ^ 2 + b * v 1 ^ 2 := by
    intro n v
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← ih, pow_succ' (J h δ) n, ← Matrix.mulVec_mulVec]
      have := form (δ := δ) h0 (((J h δ ^ n) *ᵥ v) 0) (((J h δ ^ n) *ᵥ v) 1)
      rw [← ha, ← hb] at this
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  refine ⟨√((a + b) / a + (a + b) / b), fun n v => ?_⟩
  have v0 := norm_le_pi_norm v 0
  have v1 := norm_le_pi_norm v 1
  have e0 : v 0 ^ 2 ≤ ‖v‖ ^ 2 := by rw [← sq_abs, ← norm_eq_abs]; exact pow_le_pow_left₀ (norm_nonneg _) v0 2
  have e1 : v 1 ^ 2 ≤ ‖v‖ ^ 2 := by rw [← sq_abs, ← norm_eq_abs]; exact pow_le_pow_left₀ (norm_nonneg _) v1 2
  have q : a * v 0 ^ 2 + b * v 1 ^ 2 ≤ (a + b) * ‖v‖ ^ 2 := by nlinarith
  have i := inv n v
  generalize (J h δ ^ n) *ᵥ v = w at i ⊢
  have n0 := norm_nonneg v
  have t : ∀ s : ℝ, s ^ 2 ≤ ((a + b) / a + (a + b) / b) * ‖v‖ ^ 2 →
      ‖s‖ ≤ √((a + b) / a + (a + b) / b) * ‖v‖ := by
    intro s hs
    rw [norm_eq_abs]
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rwa [mul_pow, sq_sqrt (by positivity)]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => t _ ?_
  have p0 : 0 ≤ (a + b) / a * ‖v‖ ^ 2 := by positivity
  have p1 : 0 ≤ (a + b) / b * ‖v‖ ^ 2 := by positivity
  rw [add_mul]
  fin_cases j
  · have : w 0 ^ 2 ≤ (a + b) / a * ‖v‖ ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ a0]; nlinarith [sq_nonneg (w 1)]
    simp only [Fin.zero_eta, Fin.isValue]; linarith
  · have : w 1 ^ 2 ≤ (a + b) / b * ‖v‖ ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ b0]; nlinarith [sq_nonneg (w 0)]
    simp only [Fin.mk_one, Fin.isValue]; linarith

/-- `thm:limit-chain`(i): at `h = 2` the derivative is `[[-1, 0], [-1, -1]]`, with the eigenvalue `-1`. -/
theorem marginal (d0 : 0 < δ) (hd : 2 * δ * tanh (δ / 2) = 2 ^ 2) :
    J 2 δ = !![-1, 0; -1, -1] ∧ J 2 δ *ᵥ ![0, 1] = -![0, 1] := by
  have h1 := ((stable_iff two_pos d0 hd).2.1).mpr rfl
  rw [trace_eq] at h1
  have k : kap δ = -2 := by linarith
  have e : J 2 δ = !![-1, 0; -1, -1] := by
    rw [J, k]; ext i j; fin_cases i <;> fin_cases j <;> norm_num
  refine ⟨e, ?_⟩
  rw [e]; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- **Instability of a saddle.** `U` and `S` are linear functionals with `U ∘ A = l U`, `S ∘ A = m S`, `|l| > 1 ≥ |m|`. -/
theorem saddle {G : ℝ × ℝ → ℝ × ℝ} {c : ℝ × ℝ} (hc : G c = c) {A : ℝ × ℝ →L[ℝ] ℝ × ℝ} (hA : HasFDerivAt G A c)
    {U S : ℝ × ℝ →L[ℝ] ℝ} {l m : ℝ} (hl : 1 < |l|) (hm : |m| ≤ 1) (hU : ∀ v, U (A v) = l * U v)
    (hS : ∀ v, S (A v) = m * S v) {B : ℝ} (B0 : 0 ≤ B) (hB : ∀ v, ‖v‖ ≤ B * (|U v| + |S v|)) {w : ℝ × ℝ}
    (w1 : U w ≠ 0) (w2 : S w = 0) :
    ∃ ε, 0 < ε ∧ ∀ η, 0 < η → ∃ z n, dist z c < η ∧ ε ≤ dist (G^[n] z) c := by
  obtain ⟨M, M0, hM⟩ : ∃ M, 0 < M ∧ ∀ v, |U v| ≤ M * ‖v‖ ∧ |S v| ≤ M * ‖v‖ := by
    refine ⟨‖U‖ + ‖S‖ + 1, by positivity, fun v => ⟨(U.le_opNorm v).trans ?_, (S.le_opNorm v).trans ?_⟩⟩
    · gcongr; linarith [norm_nonneg S]
    · gcongr; linarith [norm_nonneg U]
  obtain ⟨e, he⟩ : ∃ e, e = (|l| - 1) / (4 * M * (B + 1)) := ⟨_, rfl⟩
  have l1 : 0 < |l| - 1 := by linarith
  have e0 : 0 < e := by rw [he]; positivity
  have eM : 4 * M * B * e ≤ |l| - 1 := by
    have : 4 * M * (B + 1) * e = |l| - 1 := by rw [he]; field_simp
    nlinarith [mul_pos M0 e0]
  obtain ⟨r, r0, hr⟩ := Metric.eventually_nhds_iff.mp (hA.isLittleO.def e0)
  refine ⟨r, r0, fun η η0 => ?_⟩
  by_contra hcon
  push Not at hcon
  have w0 : 0 < ‖w‖ := norm_pos_iff.mpr fun h => w1 (by rw [h, map_zero])
  obtain ⟨t, t0, ht⟩ : ∃ t : ℝ, 0 < t ∧ t * ‖w‖ < η := ⟨η / (2 * ‖w‖), by positivity, by field_simp; linarith⟩
  have hz : dist (c + t • w) c < η := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_eq_abs, abs_of_pos t0]; exact ht
  have near : ∀ n, dist (G^[n] (c + t • w)) c < r := fun n => hcon _ n hz
  obtain ⟨V, hV⟩ : ∃ V : ℕ → ℝ × ℝ, V = fun n => G^[n] (c + t • w) - c := ⟨_, rfl⟩
  have step : ∀ n, |S (V n)| ≤ |U (V n)| →
      |S (V (n + 1))| ≤ |U (V (n + 1))| ∧ (|l| + 1) / 2 * |U (V n)| ≤ |U (V (n + 1))| := by
    intro n hn
    have k := hr (near n)
    have eV : V (n + 1) = A (V n) + (G (G^[n] (c + t • w)) - G c - A (G^[n] (c + t • w) - c)) := by
      simp only [hV, Function.iterate_succ_apply', hc]; abel
    have eV' : G^[n] (c + t • w) - c = V n := by rw [hV]
    rw [eV'] at k eV
    generalize G (G^[n] (c + t • w)) - G c - A (V n) = q at k eV
    have bV : ‖V n‖ ≤ 2 * B * |U (V n)| := by
      refine (hB _).trans ?_
      nlinarith
    have bq : ‖q‖ ≤ 2 * B * e * |U (V n)| := k.trans (by nlinarith)
    have q1 : |U q| ≤ (|l| - 1) / 2 * |U (V n)| := by
      refine (hM q).1.trans ?_
      have := mul_le_mul_of_nonneg_left bq M0.le
      have := mul_le_mul_of_nonneg_right eM (abs_nonneg (U (V n)))
      nlinarith
    have q2 : |S q| ≤ (|l| - 1) / 2 * |U (V n)| := by
      refine (hM q).2.trans ?_
      have := mul_le_mul_of_nonneg_left bq M0.le
      have := mul_le_mul_of_nonneg_right eM (abs_nonneg (U (V n)))
      nlinarith
    have u1 : (|l| + 1) / 2 * |U (V n)| ≤ |U (V (n + 1))| := by
      rw [eV, map_add, hU]
      have := abs_sub_abs_le_abs_sub (l * U (V n)) (-(U q))
      rw [sub_neg_eq_add, abs_neg, abs_mul] at this
      linarith
    refine ⟨?_, u1⟩
    have s1 : |S (V (n + 1))| ≤ (|l| + 1) / 2 * |U (V n)| := by
      rw [eV, map_add, hS]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      have := mul_le_mul hm hn (abs_nonneg _) zero_le_one
      linarith
    exact s1.trans u1
  have V0 : V 0 = t • w := by simp [hV]
  have grow : ∀ n, |S (V n)| ≤ |U (V n)| ∧ ((|l| + 1) / 2) ^ n * |U (V 0)| ≤ |U (V n)| := by
    intro n
    induction n with
    | zero => exact ⟨by rw [V0, map_smul, w2, smul_zero, abs_zero]; exact abs_nonneg _, by simp⟩
    | succ n ih =>
      obtain ⟨g1, g2⟩ := step n ih.1
      refine ⟨g1, le_trans ?_ g2⟩
      rw [pow_succ, mul_comm (_ ^ n), mul_assoc]
      exact mul_le_mul_of_nonneg_left ih.2 (by positivity)
  have U0 : 0 < |U (V 0)| := by
    rw [V0, map_smul, smul_eq_mul]; exact abs_pos.mpr (mul_ne_zero t0.ne' w1)
  obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by linarith : 1 < (|l| + 1) / 2)).eventually_gt_atTop
    (M * r / |U (V 0)|)).exists
  rw [div_lt_iff₀ U0] at hn
  have b1 := (hM (V n)).1
  have b2 : ‖V n‖ < r := by have := near n; rw [dist_eq_norm] at this; rw [hV]; exact this
  have b3 := mul_lt_mul_of_pos_left b2 M0
  linarith [(grow n).2]

/-- `thm:limit-chain`(i), instability: for `h > 2` the derivative has an eigenvalue below `-1`, and the fixed point of the
limit map is unstable. -/
theorem unstable (h0 : 0 < h) (d0 : 0 < δ) (hd : 2 * δ * tanh (δ / 2) = h ^ 2) (h2 : 2 < h) :
    (∃ l : ℝ, l < -1 ∧ ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ J h δ *ᵥ v = l • v) ∧
    ∃ ε, 0 < ε ∧ ∀ η, 0 < η → ∃ z n, dist z (δ / sinh δ, 0) < η ∧ ε ≤ dist ((F h)^[n] z) (δ / sinh δ, 0) := by
  have k1 := kap_neg d0
  have k2 : kap δ < -2 := by
    have := (stable_iff h0 d0 hd).2.2.mpr h2
    rw [trace_eq] at this; linarith
  obtain ⟨D1, D2'⟩ := deriv h0 d0 hd
  have hf := fixed h0 d0 hd
  simp only [J, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at D1 D2'
  rw [J]
  generalize kap δ = k at *
  have kk : 0 < k * (k + 2) := mul_pos_of_neg_of_neg k1 (by linarith)
  obtain ⟨s, hs⟩ : ∃ s, s = √(k * (k + 2)) := ⟨_, rfl⟩
  have s0 : 0 < s := by rw [hs]; exact sqrt_pos.mpr kk
  have s2 : s ^ 2 = k * (k + 2) := by rw [hs]; exact sq_sqrt kk.le
  have l1 : 1 + k - s < -1 := by linarith
  have m1 : |1 + k + s| ≤ 1 := by
    have e : (1 + k - s) * (1 + k + s) = 1 := by nlinarith
    have e2 : |1 + k - s| * |1 + k + s| = 1 := by rw [← abs_mul, e, abs_one]
    have e3 : 1 < |1 + k - s| := by rw [abs_of_neg (by linarith)]; linarith
    nlinarith [abs_nonneg (1 + k + s)]
  refine ⟨⟨1 + k - s, l1, ![h * (2 + k), -s], fun e => ?_, ?_⟩, ?_⟩
  · have := congrFun e 1; simp at this; exact s0.ne' this
  · ext i
    fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; field_simp; nlinarith
  · have hA := HasFDerivAt.prodMk D1 D2'
    refine saddle (U := (k / h) • ContinuousLinearMap.fst ℝ ℝ ℝ - s • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (S := (k / h) • ContinuousLinearMap.fst ℝ ℝ ℝ + s • ContinuousLinearMap.snd ℝ ℝ ℝ) (l := 1 + k - s)
      (m := 1 + k + s) (B := h / (2 * -k) + 1 / (2 * s)) (w := (s, -(k / h))) hf hA ?_ m1 ?_ ?_ ?_ ?_ ?_ ?_
    · rw [abs_of_neg (by linarith)]; linarith
    · intro v
      simp only [_root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.prod_apply, _root_.add_apply, smul_eq_mul]
      field_simp; linear_combination (-(h * v.2)) * s2
    · intro v
      simp only [_root_.smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.prod_apply, _root_.add_apply, smul_eq_mul]
      field_simp; linear_combination (-(h * v.2)) * s2
    · have : 0 < -k := by linarith
      positivity
    · intro v
      simp only [_root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        _root_.add_apply, smul_eq_mul]
      have nk : 0 < -k := by linarith
      obtain ⟨a, ha⟩ : ∃ a, a = |k / h * v.1 - s * v.2| + |k / h * v.1 + s * v.2| := ⟨_, rfl⟩
      rw [← ha]
      have a1 : |2 * (k / h * v.1)| ≤ a := by
        rw [ha, show 2 * (k / h * v.1) = (k / h * v.1 - s * v.2) + (k / h * v.1 + s * v.2) by ring]
        exact abs_add_le _ _
      have a2 : |2 * (s * v.2)| ≤ a := by
        rw [ha, show 2 * (s * v.2) = (k / h * v.1 + s * v.2) - (k / h * v.1 - s * v.2) by ring, add_comm |_ - _|]
        exact abs_sub _ _
      have a0 : 0 ≤ a := (abs_nonneg _).trans a1
      have b1 : ‖v.1‖ ≤ h / (2 * -k) * a := by
        rw [abs_mul, abs_mul, abs_two, abs_div, abs_of_neg k1, abs_of_pos h0] at a1
        rw [norm_eq_abs, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        have := mul_le_mul_of_nonneg_left a1 h0.le
        calc |v.1| * (2 * -k) = h * (2 * (-k / h * |v.1|)) := by field_simp
          _ ≤ h * a := this
      have b2 : ‖v.2‖ ≤ 1 / (2 * s) * a := by
        rw [abs_mul, abs_mul, abs_two, abs_of_pos s0] at a2
        rw [norm_eq_abs, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        linarith
      have c1 : 0 ≤ h / (2 * -k) * a := by positivity
      have c2 : 0 ≤ 1 / (2 * s) * a := by positivity
      rw [Prod.norm_def, add_mul]
      exact max_le (by linarith) (by linarith)
    · simp only [_root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        smul_eq_mul]
      have : k / h ≠ 0 := div_ne_zero k1.ne h0.ne'
      intro e
      have : 2 * (s * (k / h)) = 0 := by linarith
      simp_all [s0.ne']
    · simp only [_root_.smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', _root_.add_apply,
        smul_eq_mul]
      ring

end RTS.LimitStability
