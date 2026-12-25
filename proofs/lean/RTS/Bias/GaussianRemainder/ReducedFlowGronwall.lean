import RTS.Dynamics.GaussianPlane.SturmReducedFlow
import RTS.Basics.Analysis.OdeInitialValue
import RTS.Dynamics.GaussianPlane.RadiusCosineChain

/-!
# Gronwall bounds for the reduced Gaussian flow (paper: `thm:gauss-clean`, `prop:sturm`)

`flowR c t p` solves `R' = 2q`, `q' = 1 - c (R - q²)`, and `vr c t p` solves its variational equation from `(0, 1)`. If
`|q| ≤ ϱ` on `[0, S]`, first and second differences of both in the start are bounded with the single constant
`M = e^{(2 + 2ϱ) S}`. The derivative of `R_S` in the angle of the start is a multiple of `vr`, and `prop:sturm` bounds it below.
-/

open Real Set Filter Topology

namespace RTS.CausticOde
open SturmFlow RadialChain

/-- Gronwall's inequality with a constant forcing. -/
theorem gw {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f f' : ℝ → V} {K a e T : ℝ} (K0 : 0 ≤ K) (a0 : 0 ≤ a) (e0 : 0 ≤ e)
    (hf : ∀ t, HasDerivAt f (f' t) t) (h0 : ‖f 0‖ ≤ a) (hb : ∀ t ∈ Ico 0 T, ‖f' t‖ ≤ K * ‖f t‖ + e) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖f t‖ ≤ (a + e * T) * exp (K * T) := by
  have h := norm_le_gronwallBound_of_norm_deriv_right_le (fun t _ => (hf t).continuousAt.continuousWithinAt)
    (fun t _ => (hf t).hasDerivWithinAt) h0 hb t ht
  rw [sub_zero] at h
  have t0 := ht.1
  have tT := ht.2
  have T0 : 0 ≤ T := t0.trans tT
  have e1 : exp (K * t) ≤ exp (K * T) := exp_le_exp.mpr (by nlinarith)
  have e6 : (a + e * t) * exp (K * t) ≤ (a + e * T) * exp (K * T) := by gcongr
  refine h.trans (le_trans ?_ e6)
  rcases K0.eq_or_lt with hK | hK
  · subst hK
    rw [gronwallBound_K0]
    simp
  · rw [gronwallBound_of_K_ne_0 hK.ne']
    have e3 : exp (K * t) - 1 ≤ K * t * exp (K * t) := by
      have := add_one_le_exp (-(K * t))
      have e4 : exp (-(K * t)) * exp (K * t) = 1 := by rw [← exp_add]; simp
      nlinarith [exp_pos (K * t)]
    have e5 : e / K * (exp (K * t) - 1) ≤ e * t * exp (K * t) := by
      calc _ ≤ e / K * (K * t * exp (K * t)) := mul_le_mul_of_nonneg_left e3 (by positivity)
        _ = _ := by field_simp
    calc _ ≤ a * exp (K * t) + e * t * exp (K * t) := by linarith
      _ = (a + e * t) * exp (K * t) := by ring

/-- The linear part of the variational equation. -/
def lin (c q : ℝ) (w : ℝ × ℝ) : ℝ × ℝ := (2 * w.2, -c * w.1 + 2 * c * q * w.2)

theorem lin_le {c q ϱ : ℝ} (c0 : 0 ≤ c) (c1 : c ≤ 1) (hq : |q| ≤ ϱ) (w : ℝ × ℝ) : ‖lin c q w‖ ≤ (2 + 2 * ϱ) * ‖w‖ := by
  have h1 := norm_fst_le w
  have h2 := norm_snd_le w
  rw [Real.norm_eq_abs] at h1 h2
  have n0 := norm_nonneg w
  have ϱ0 := (abs_nonneg q).trans hq
  refine norm_prod_le_iff.mpr ⟨?_, ?_⟩
  · simp only [lin, Real.norm_eq_abs, abs_mul, abs_two]
    nlinarith
  · simp only [lin, Real.norm_eq_abs]
    have e1 : |-c * w.1| ≤ ‖w‖ := by
      rw [abs_mul, abs_neg, abs_of_nonneg c0]; nlinarith [abs_nonneg w.1]
    have e2 : |2 * c * q * w.2| ≤ 2 * ϱ * ‖w‖ := by
      rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_nonneg c0]
      calc 2 * c * |q| * |w.2| ≤ 2 * 1 * ϱ * ‖w‖ := by gcongr
        _ = _ := by ring
    calc _ ≤ |-c * w.1| + |2 * c * q * w.2| := abs_add_le _ _
      _ ≤ _ := by nlinarith

/-- Gronwall for the variational equation with a forcing of the second component. -/
theorem gl {c ϱ S e : ℝ} (c0 : 0 ≤ c) (c1 : c ≤ 1) (ϱ0 : 0 ≤ ϱ) (e0 : 0 ≤ e) {f : ℝ → ℝ × ℝ} {q g : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt f (lin c (q t) (f t) + (0, g t)) t) (hq : ∀ t ∈ Icc 0 S, |q t| ≤ ϱ) (hg : ∀ t ∈ Icc 0 S, |g t| ≤ e) {t : ℝ}
    (ht : t ∈ Icc 0 S) : ‖f t‖ ≤ (‖f 0‖ + e * S) * exp ((2 + 2 * ϱ) * S) :=
  gw (by positivity) (norm_nonneg _) e0 hf le_rfl (fun t ht => by
    have ht' : t ∈ Icc 0 S := ⟨ht.1, ht.2.le⟩
    refine (norm_add_le _ _).trans (add_le_add (lin_le c0 c1 (hq t ht') _) ?_)
    exact norm_prod_le_iff.mpr ⟨by simpa using e0, by simpa using hg t ht'⟩) ht

theorem exists_var (c : ℝ) {p : ℝ × ℝ} (h : p.2 ^ 2 ≤ p.1) :
    ∃ w : ℝ → ℝ × ℝ, w 0 = (0, 1) ∧ ∀ t, HasDerivAt w (lin c (flowR c t p).2 (w t)) t := by
  have cz : Continuous fun t => flowR c t p := continuous_iff_continuousAt.mpr fun t => ((flowR_spec c h).2 t).continuousAt
  obtain ⟨w, w0, hw⟩ := FlowDiff.linear_exists ((field'_cont c).comp cz) ((0, 1) : ℝ × ℝ)
  exact ⟨w, w0, fun t => (hw t).congr_deriv (field'_apply c _ _)⟩

open Classical in
/-- The solution of the variational equation along the flow from `p`, with the start `(0, 1)`. -/
noncomputable def vr (c t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := if h : p.2 ^ 2 ≤ p.1 then (exists_var c h).choose t else 0

theorem vr_spec (c : ℝ) {p : ℝ × ℝ} (h : p.2 ^ 2 ≤ p.1) :
    vr c 0 p = (0, 1) ∧ ∀ t, HasDerivAt (fun t => vr c t p) (lin c (flowR c t p).2 (vr c t p)) t := by
  have s := (exists_var c h).choose_spec
  have e : (fun t => vr c t p) = (exists_var c h).choose := by funext t; simp only [vr, dif_pos h]
  exact ⟨(congrFun e 0).trans s.1, fun t => by rw [e, congrFun e t]; exact s.2 t⟩

/-- Starts whose trajectory keeps `|q| ≤ ϱ` on `[0, S]`. -/
def Bd (c S ϱ : ℝ) (p : ℝ × ℝ) : Prop := p.2 ^ 2 ≤ p.1 ∧ ∀ t ∈ Icc 0 S, |(flowR c t p).2| ≤ ϱ

section diff
variable {c S ϱ : ℝ} (c0 : 0 ≤ c) (c1 : c ≤ 1) (S0 : 0 ≤ S) (ϱ0 : 0 ≤ ϱ)
include c0 c1 ϱ0

theorem z1 {p p' : ℝ × ℝ} (h : Bd c S ϱ p) (h' : Bd c S ϱ p') {t : ℝ} (ht : t ∈ Icc 0 S) :
    ‖flowR c t p - flowR c t p'‖ ≤ ‖p - p'‖ * exp ((2 + 2 * ϱ) * S) := by
  have := gl c0 c1 ϱ0 le_rfl (f := fun t => flowR c t p - flowR c t p') (q := fun t => ((flowR c t p).2 + (flowR c t p').2) / 2)
    (g := fun _ => 0) (S := S) (fun t => (((flowR_spec c h.1).2 t).fun_sub ((flowR_spec c h'.1).2 t)).congr_deriv (by
      ext <;> simp [field, lin] <;> ring)) (fun t ht => by
      rw [abs_div, abs_two, div_le_iff₀ two_pos]
      linarith [abs_add_le (flowR c t p).2 (flowR c t p').2, h.2 t ht, h'.2 t ht]) (fun _ _ => by simp) ht
  simpa [(flowR_spec c h.1).1, (flowR_spec c h'.1).1] using this

theorem w0 {p : ℝ × ℝ} (h : Bd c S ϱ p) {t : ℝ} (ht : t ∈ Icc 0 S) : ‖vr c t p‖ ≤ exp ((2 + 2 * ϱ) * S) := by
  have := gl c0 c1 ϱ0 le_rfl (f := fun t => vr c t p) (q := fun t => (flowR c t p).2) (g := fun _ => 0) (S := S)
    (fun t => ((vr_spec c h.1).2 t).congr_deriv (by simp)) h.2 (fun _ _ => by simp) ht
  simpa [(vr_spec c h.1).1] using this

include S0

theorem w1 {p p' : ℝ × ℝ} (h : Bd c S ϱ p) (h' : Bd c S ϱ p') {t : ℝ} (ht : t ∈ Icc 0 S) :
    ‖vr c t p - vr c t p'‖ ≤ 2 * S * exp ((2 + 2 * ϱ) * S) ^ 3 * ‖p - p'‖ := by
  set M := exp ((2 + 2 * ϱ) * S)
  have M0 : 0 < M := exp_pos _
  have := gl c0 c1 ϱ0 (e := 2 * (‖p - p'‖ * M) * M) (by positivity) (f := fun t => vr c t p - vr c t p') (q := fun t => (flowR c t p).2)
    (g := fun t => 2 * c * ((flowR c t p).2 - (flowR c t p').2) * (vr c t p').2) (S := S)
    (fun t => (((vr_spec c h.1).2 t).fun_sub ((vr_spec c h'.1).2 t)).congr_deriv (by ext <;> simp [lin] <;> ring)) h.2 (fun t ht => by
      have a1 : |(flowR c t p).2 - (flowR c t p').2| ≤ ‖p - p'‖ * M := (norm_snd_le (flowR c t p - flowR c t p')).trans (z1 c0 c1 ϱ0 h h' ht)
      have a2 : |(vr c t p').2| ≤ M := (norm_snd_le (vr c t p')).trans (w0 c0 c1 ϱ0 h' ht)
      rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_nonneg c0]
      calc _ ≤ 2 * 1 * (‖p - p'‖ * M) * M := by gcongr
        _ = _ := by ring) ht
  simp only [(vr_spec c h.1).1, (vr_spec c h'.1).1, sub_self, norm_zero, zero_add] at this
  exact this.trans (le_of_eq (by ring))

theorem z2 {p p₁ p₂ : ℝ × ℝ} (h : Bd c S ϱ p) (h₁ : Bd c S ϱ p₁) (h₂ : Bd c S ϱ p₂) {t : ℝ} (ht : t ∈ Icc 0 S) :
    ‖flowR c t p₁ + flowR c t p₂ - (2 : ℝ) • flowR c t p‖ ≤ (‖p₁ + p₂ - (2 : ℝ) • p‖ +
      (‖p₁ - p‖ ^ 2 + ‖p₂ - p‖ ^ 2) * exp ((2 + 2 * ϱ) * S) ^ 2 * S) * exp ((2 + 2 * ϱ) * S) := by
  set M := exp ((2 + 2 * ϱ) * S)
  have M0 : 0 < M := exp_pos _
  have := gl c0 c1 ϱ0 (e := (‖p₁ - p‖ ^ 2 + ‖p₂ - p‖ ^ 2) * M ^ 2) (by positivity)
    (f := fun t => flowR c t p₁ + flowR c t p₂ - (2 : ℝ) • flowR c t p) (q := fun t => (flowR c t p).2)
    (g := fun t => c * (((flowR c t p₁).2 - (flowR c t p).2) ^ 2 + ((flowR c t p₂).2 - (flowR c t p).2) ^ 2)) (S := S)
    (fun t => ((((flowR_spec c h₁.1).2 t).fun_add ((flowR_spec c h₂.1).2 t)).fun_sub (((flowR_spec c h.1).2 t).const_smul (2 : ℝ))).congr_deriv
      (by ext <;> simp [field, lin] <;> ring)) h.2 (fun t ht => by
      have a1 : |(flowR c t p₁).2 - (flowR c t p).2| ≤ ‖p₁ - p‖ * M :=
        (norm_snd_le (flowR c t p₁ - flowR c t p)).trans (z1 c0 c1 ϱ0 h₁ h ht)
      have a2 : |(flowR c t p₂).2 - (flowR c t p).2| ≤ ‖p₂ - p‖ * M :=
        (norm_snd_le (flowR c t p₂ - flowR c t p)).trans (z1 c0 c1 ϱ0 h₂ h ht)
      have b1 := pow_le_pow_left₀ (abs_nonneg _) a1 2
      have b2 := pow_le_pow_left₀ (abs_nonneg _) a2 2
      rw [sq_abs] at b1 b2
      rw [abs_of_nonneg (by positivity)]
      calc _ ≤ 1 * (((flowR c t p₁).2 - (flowR c t p).2) ^ 2 + ((flowR c t p₂).2 - (flowR c t p).2) ^ 2) := by gcongr
        _ ≤ _ := by nlinarith) ht
  simpa [(flowR_spec c h.1).1, (flowR_spec c h₁.1).1, (flowR_spec c h₂.1).1] using this

theorem w2 {p p₁ p₂ : ℝ × ℝ} (h : Bd c S ϱ p) (h₁ : Bd c S ϱ p₁) (h₂ : Bd c S ϱ p₂) {t : ℝ} (ht : t ∈ Icc 0 S) :
    ‖vr c t p₁ + vr c t p₂ - (2 : ℝ) • vr c t p‖ ≤ 2 * S * exp ((2 + 2 * ϱ) * S) ^ 3 * ‖p₁ + p₂ - (2 : ℝ) • p‖ +
      6 * S ^ 2 * exp ((2 + 2 * ϱ) * S) ^ 5 * (‖p₁ - p‖ ^ 2 + ‖p₂ - p‖ ^ 2) := by
  set M := exp ((2 + 2 * ϱ) * S)
  have M1 : 1 ≤ M := one_le_exp (by positivity)
  have M0 : 0 < M := exp_pos _
  set D := ‖p₁ + p₂ - (2 : ℝ) • p‖
  set d := ‖p₁ - p‖ ^ 2 + ‖p₂ - p‖ ^ 2
  have := gl c0 c1 ϱ0 (e := 2 * ((D + d * M ^ 2 * S) * M * M + 2 * S * M ^ 4 * d)) (by positivity)
    (f := fun t => vr c t p₁ + vr c t p₂ - (2 : ℝ) • vr c t p) (q := fun t => (flowR c t p).2)
    (g := fun t => 2 * c * (((flowR c t p₁).2 + (flowR c t p₂).2 - 2 * (flowR c t p).2) * (vr c t p).2 +
      ((flowR c t p₁).2 - (flowR c t p).2) * ((vr c t p₁).2 - (vr c t p).2) +
      ((flowR c t p₂).2 - (flowR c t p).2) * ((vr c t p₂).2 - (vr c t p).2))) (S := S)
    (fun t => ((((vr_spec c h₁.1).2 t).fun_add ((vr_spec c h₂.1).2 t)).fun_sub (((vr_spec c h.1).2 t).const_smul (2 : ℝ))).congr_deriv
      (by ext <;> simp [lin] <;> ring)) h.2 (fun t ht => by
      have a1 : |(flowR c t p₁).2 - (flowR c t p).2| ≤ ‖p₁ - p‖ * M :=
        (norm_snd_le (flowR c t p₁ - flowR c t p)).trans (z1 c0 c1 ϱ0 h₁ h ht)
      have a2 : |(flowR c t p₂).2 - (flowR c t p).2| ≤ ‖p₂ - p‖ * M :=
        (norm_snd_le (flowR c t p₂ - flowR c t p)).trans (z1 c0 c1 ϱ0 h₂ h ht)
      have a3 : |(flowR c t p₁).2 + (flowR c t p₂).2 - 2 * (flowR c t p).2| ≤ (D + d * M ^ 2 * S) * M := by
        simpa using (norm_snd_le (flowR c t p₁ + flowR c t p₂ - (2 : ℝ) • flowR c t p)).trans (z2 c0 c1 S0 ϱ0 h h₁ h₂ ht)
      have a4 : |(vr c t p).2| ≤ M := (norm_snd_le (vr c t p)).trans (w0 c0 c1 ϱ0 h ht)
      have a5 : |(vr c t p₁).2 - (vr c t p).2| ≤ 2 * S * M ^ 3 * ‖p₁ - p‖ :=
        (norm_snd_le (vr c t p₁ - vr c t p)).trans (w1 c0 c1 S0 ϱ0 h₁ h ht)
      have a6 : |(vr c t p₂).2 - (vr c t p).2| ≤ 2 * S * M ^ 3 * ‖p₂ - p‖ :=
        (norm_snd_le (vr c t p₂ - vr c t p)).trans (w1 c0 c1 S0 ϱ0 h₂ h ht)
      rw [abs_mul, abs_mul, abs_two, abs_of_nonneg c0]
      calc _ ≤ 2 * 1 * ((D + d * M ^ 2 * S) * M * M + ‖p₁ - p‖ * M * (2 * S * M ^ 3 * ‖p₁ - p‖) +
            ‖p₂ - p‖ * M * (2 * S * M ^ 3 * ‖p₂ - p‖)) := by
            refine mul_le_mul (by linarith) ?_ (abs_nonneg _) (by norm_num)
            refine (abs_add_three _ _ _).trans ?_
            rw [abs_mul, abs_mul, abs_mul]
            gcongr
        _ = _ := by simp only [d]; ring) ht
  simp only [(vr_spec c h.1).1, (vr_spec c h₁.1).1, (vr_spec c h₂.1).1] at this
  have z : ((0, 1) + (0, 1) - (2 : ℝ) • (0, 1) : ℝ × ℝ) = 0 := by ext <;> norm_num
  rw [z, norm_zero, zero_add] at this
  refine this.trans ?_
  have d0 : 0 ≤ d := by positivity
  have D0 : 0 ≤ D := norm_nonneg _
  have e1 : 2 * ((D + d * M ^ 2 * S) * M * M + 2 * S * M ^ 4 * d) * S * M = 2 * S * M ^ 3 * D + 6 * S ^ 2 * M ^ 5 * d := by ring
  exact e1.le

end diff

/-! ### The start at the signed radius `r` and the angle `θ` -/

/-- `(R, q) = (r², r cos θ)`. -/
noncomputable def st0 (r θ : ℝ) : ℝ × ℝ := (r ^ 2, r * cos θ)

theorem st0_mem (r θ : ℝ) : (st0 r θ).2 ^ 2 ≤ (st0 r θ).1 := by
  simp only [st0]; nlinarith [cos_sq_le_one θ, sq_nonneg r]

/-- `|q| ≤ (b + 1) e^S` for `|r| ≤ b`. -/
theorem st0_bd (c : ℝ) {S b r : ℝ} (S0 : 0 ≤ S) (hr : |r| ≤ b) (θ : ℝ) : Bd c S ((b + 1) * exp S) (st0 r θ) := by
  refine ⟨st0_mem r θ, fun t ht => ?_⟩
  have b0 : 0 ≤ b := (abs_nonneg r).trans hr
  have h := flow_bound (z := fun t => flowR c t (st0 r θ)) (flowR_spec c (st0_mem r θ)).2
    (by simp only [(flowR_spec c (st0_mem r θ)).1]; exact st0_mem r θ) t
  simp only [(flowR_spec c (st0_mem r θ)).1] at h
  have r2 : r ^ 2 ≤ b ^ 2 := by rw [← sq_abs r]; gcongr
  have e1 : exp |t| ≤ exp S := exp_le_exp.mpr (by rw [abs_of_nonneg ht.1]; exact ht.2)
  have e2 : 1 ≤ exp S := one_le_exp S0
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  have h2 : (r ^ 2 + 1) * exp |t| ≤ (b + 1) ^ 2 * exp S := by gcongr; nlinarith
  have h3 : (b + 1) ^ 2 * exp S ≤ (b + 1) ^ 2 * exp S ^ 2 := by gcongr; nlinarith
  have h4 : (st0 r θ).1 = r ^ 2 := rfl
  rw [h4] at h
  rw [mul_pow]
  linarith [h.1, h.2]

theorem st0_r {b r r' : ℝ} (hr : |r| ≤ b) (hr' : |r'| ≤ b) (θ : ℝ) : ‖st0 r θ - st0 r' θ‖ ≤ (2 * b + 1) * |r - r'| := by
  have b0 : 0 ≤ b := (abs_nonneg r).trans hr
  refine norm_prod_le_iff.mpr ⟨?_, ?_⟩ <;> simp only [st0, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
  · rw [sq_sub_sq, abs_mul]
    have : |r + r'| ≤ 2 * b := (abs_add_le _ _).trans (by linarith)
    nlinarith [abs_nonneg (r - r')]
  · rw [← sub_mul, abs_mul]
    nlinarith [abs_nonneg (r - r'), abs_cos_le_one θ, mul_nonneg b0 (abs_nonneg (r - r'))]

theorem st0_t {b r : ℝ} (hr : |r| ≤ b) (θ θ' : ℝ) : ‖st0 r θ - st0 r θ'‖ ≤ b * |θ - θ'| := by
  have b0 : 0 ≤ b := (abs_nonneg r).trans hr
  refine norm_prod_le_iff.mpr ⟨?_, ?_⟩ <;> simp only [st0, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
  · rw [sub_self, abs_zero]; positivity
  · rw [← mul_sub, abs_mul]
    have : |cos θ - cos θ'| ≤ |θ - θ'| := by
      have := Real.lipschitzWith_cos.dist_le_mul θ θ'
      simpa [Real.dist_eq] using this
    gcongr

theorem st0_2 (r δ θ : ℝ) : ‖st0 (r + δ) θ + st0 (r - δ) θ - (2 : ℝ) • st0 r θ‖ ≤ 2 * δ ^ 2 := by
  refine norm_prod_le_iff.mpr ⟨?_, ?_⟩ <;> simp only [st0, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul, Real.norm_eq_abs]
  · rw [show (r + δ) ^ 2 + (r - δ) ^ 2 - 2 * r ^ 2 = 2 * δ ^ 2 by ring, abs_of_nonneg (by positivity)]
  · rw [show (r + δ) * cos θ + (r - δ) * cos θ - 2 * (r * cos θ) = 0 by ring, abs_zero]; positivity

/-- The derivative of the flow in the angle of the start. -/
theorem angle_deriv {c S : ℝ} (S0 : 0 ≤ S) (r θ : ℝ) :
    HasDerivAt (fun θ => (flowR c S (st0 r θ)).1) (-(r * sin θ * (vr c S (st0 r θ)).1)) θ := by
  have bd : ∀ s ∈ (univ : Set ℝ), ∀ t ∈ Icc 0 S, ‖flowR c t (st0 r s)‖ ≤ (r ^ 2 + 1) * exp S := fun s _ t ht => by
    have h := flow_bound (z := fun t => flowR c t (st0 r s)) (flowR_spec c (st0_mem r s)).2
      (by simp only [(flowR_spec c (st0_mem r s)).1]; exact st0_mem r s) t
    simp only [(flowR_spec c (st0_mem r s)).1] at h
    have h4 : (st0 r s).1 = r ^ 2 := rfl
    rw [h4] at h
    have e1 : (r ^ 2 + 1) * exp |t| ≤ (r ^ 2 + 1) * exp S := by gcongr; rw [abs_of_nonneg ht.1]; exact ht.2
    have R0 : 0 ≤ (flowR c t (st0 r s)).1 := (sq_nonneg _).trans h.1
    have B1 : 1 ≤ (r ^ 2 + 1) * exp S := by nlinarith [one_le_exp S0, sq_nonneg r]
    refine norm_prod_le_iff.mpr ⟨?_, ?_⟩
    · rw [Real.norm_eq_abs, abs_of_nonneg R0]; linarith
    · rw [Real.norm_eq_abs]
      refine abs_le_of_sq_le_sq ?_ (by positivity)
      nlinarith
  have w0' : (-(r * sin θ)) • vr c 0 (st0 r θ) = (0, -(r * sin θ)) := by rw [(vr_spec c (st0_mem r θ)).1]; ext <;> simp
  have main := FlowDiff.hasDerivWithinAt_initial (field_deriv c) (field'_cont c) (N := univ) (s₀ := θ) (mem_univ _) (T := S)
    (Z := fun s t => flowR c t (st0 r s)) bd (fun s _ t _ => ((flowR_spec c (st0_mem r s)).2 t).hasDerivWithinAt)
    (v := (0, -(r * sin θ))) (by
      have : HasDerivAt (fun s => st0 r s) ((0, r * -sin θ) : ℝ × ℝ) θ :=
        (hasDerivAt_const _ _).prodMk ((hasDerivAt_cos θ).const_mul r)
      refine HasDerivAt.hasDerivWithinAt ?_
      refine (this.congr_deriv (by rw [mul_neg])).congr_of_eventuallyEq (.of_forall fun s => ?_)
      exact (flowR_spec c (st0_mem r s)).1) (w := fun t => (-(r * sin θ)) • vr c t (st0 r θ)) w0'
    (fun t _ => ((((vr_spec c (st0_mem r θ)).2 t).const_smul (-(r * sin θ))).congr_deriv (by
      rw [map_smul, field'_apply]; rfl)).hasDerivWithinAt) (t := S) ⟨S0, le_rfl⟩
  rw [hasDerivWithinAt_univ] at main
  have := (hasFDerivAt_fst (𝕜 := ℝ) (p := flowR c S (st0 r θ))).comp_hasDerivAt θ main
  refine this.congr_deriv ?_
  simp

/-- **The Sturm bound** (`prop:sturm`) for `|r| ≤ b`, with an explicit constant. -/
theorem sturm_low {c S b r : ℝ} (hc : 0 < c) (c1 : c ≤ 1) (hS : S ∈ Ioo 0 (π / √(3 * c))) (hr : |r| ≤ b) (θ : ℝ) :
    2 / √(3 * c) * sin (√(3 * c) * S) * exp (-((b + 1) * exp S * S)) ≤ (vr c S (st0 r θ)).1 := by
  have hp := st0_mem r θ
  have S0 := hS.1.le
  have hz := (flowR_spec c hp).2
  have z0 := (flowR_spec c hp).1
  have hw := (vr_spec c hp).2
  have sb := sturm_bound hc (R := fun t => (flowR c t (st0 r θ)).1) (q := fun t => (flowR c t (st0 r θ)).2)
    (y := fun t => (vr c t (st0 r θ)).1) (p := fun t => (vr c t (st0 r θ)).2)
    (fun t => (sq_nonneg _).trans (flow_bound hz (by simpa [z0] using hp) t).1) (SturmFlow.fst_deriv hz) (SturmFlow.snd_deriv hz)
    (fun t => ((hasFDerivAt_fst (𝕜 := ℝ) (p := vr c t (st0 r θ))).comp_hasDerivAt t (hw t)).congr_deriv (by simp [lin]))
    (fun t => ((hasFDerivAt_snd (𝕜 := ℝ) (p := vr c t (st0 r θ))).comp_hasDerivAt t (hw t)).congr_deriv (by simp [lin]))
    (by simp [(vr_spec c hp).1]) (by simp [(vr_spec c hp).1]) hS
  refine le_trans ?_ sb.1
  have v0 := v_pos (k := √(3 * c)) (by positivity) hS
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) v0.le
  have bd := (st0_bd c S0 hr θ).2
  have dR : ‖(flowR c S (st0 r θ)).1 - (flowR c 0 (st0 r θ)).1‖ ≤ 2 * ((b + 1) * exp S) * (S - 0) := by
    refine norm_image_sub_le_of_norm_deriv_le_segment' (f := fun t => (flowR c t (st0 r θ)).1) (f' := fun t => 2 * (flowR c t (st0 r θ)).2)
      (fun t _ => (SturmFlow.fst_deriv hz t).hasDerivWithinAt) (fun t ht => ?_) S ⟨S0, le_rfl⟩
    rw [Real.norm_eq_abs, abs_mul, abs_two]
    linarith [bd t ⟨ht.1, ht.2.le⟩]
  rw [Real.norm_eq_abs, sub_zero] at dR
  have b0 : 0 ≤ b := (abs_nonneg r).trans hr
  have h1 := (abs_le.mp dR).1
  have h2 : 0 ≤ (b + 1) * exp S * S := by positivity
  nlinarith

end RTS.CausticOde
