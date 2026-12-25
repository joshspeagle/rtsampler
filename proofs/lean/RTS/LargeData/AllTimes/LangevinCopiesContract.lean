import RTS.Langevin.GeneralTargets.ReferenceChain
/-!
# Two copies of the reference chain come together (paper: `thm:long-langevin`)

The target is strongly log-concave in the form `|s x - s y + b (x - y)| ≤ Δ |x - y|` with `b = (M + m)/2` and `Δ = (M - m)/2`. Two copies of the
reference chain `GelRef.ref` use the same normal vector. With the difference `(X, V)` of their states let
`nf β ε X V = β/2 |X|² + 1/2 |V|² + ε X·V`, `β = b + ε γ`. If `Δ² ≤ 2 (γ - ε) ε m`, then one step shrinks `nf` by the factor `1 - rt h` for all
steps `h ≤ hr` (`two_step`). The numbers `rt` and `hr` contain only `m`, `M`, `γ` and `ε`.

* `flow_part`: the change of `nf` along the motion `x' = v`, `v' = s(x)`, compared with the difference at the start of the step.
* `fric_part`: the change of `nf` by the friction part of the step.
-/
open Real Set
open scoped RealInnerProductSpace

namespace RTS.LngTwo
open NearFlow GelRef

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {s : E → E} {m M γ β ε h : ℝ}

/-- The quadratic form for the difference of two copies. -/
noncomputable def nf (β ε : ℝ) (X V : E) : ℝ := β / 2 * ‖X‖ ^ 2 + 1 / 2 * ‖V‖ ^ 2 + ε * ⟪X, V⟫

/-- The bound for the derivative of `nf` along the motion. -/
noncomputable def qf (m M γ ε : ℝ) (X V : E) : ℝ := ε * γ * ⟪X, V⟫ + (M - m) / 2 * (‖X‖ * ‖V‖) + ε * ‖V‖ ^ 2 - ε * m * ‖X‖ ^ 2

/-- Products of close vectors are close. -/
theorem near_prod {X V X₀ V₀ : E} {R ρ : ℝ} (h1 : ‖X‖ ≤ R) (h2 : ‖V‖ ≤ R) (h3 : ‖X₀‖ ≤ R) (h4 : ‖V₀‖ ≤ R) (h5 : ‖X - X₀‖ ≤ ρ) (h6 : ‖V - V₀‖ ≤ ρ) :
    |⟪X, V⟫ - ⟪X₀, V₀⟫| ≤ 2 * ρ * R ∧ |‖X‖ * ‖V‖ - ‖X₀‖ * ‖V₀‖| ≤ 2 * ρ * R := by
  have R0 : 0 ≤ R := (norm_nonneg _).trans h1
  have r0 : 0 ≤ ρ := (norm_nonneg _).trans h5
  constructor
  · have e : ⟪X, V⟫ - ⟪X₀, V₀⟫ = ⟪X - X₀, V⟫ + ⟪X₀, V - V₀⟫ := by rw [inner_sub_left, inner_sub_right]; ring
    rw [e]
    have a := (abs_real_inner_le_norm (X - X₀) V).trans (mul_le_mul h5 h2 (norm_nonneg _) r0)
    have b := (abs_real_inner_le_norm X₀ (V - V₀)).trans (mul_le_mul h3 h6 (norm_nonneg _) R0)
    refine (abs_add_le _ _).trans ?_
    linarith
  · have e : ‖X‖ * ‖V‖ - ‖X₀‖ * ‖V₀‖ = (‖X‖ - ‖X₀‖) * ‖V‖ + ‖X₀‖ * (‖V‖ - ‖V₀‖) := by ring
    rw [e]
    have a : |(‖X‖ - ‖X₀‖) * ‖V‖| ≤ ρ * R := by
      rw [abs_mul, abs_norm]; exact mul_le_mul ((abs_norm_sub_norm_le X X₀).trans h5) h2 (norm_nonneg _) r0
    have b : |‖X₀‖ * (‖V‖ - ‖V₀‖)| ≤ R * ρ := by
      rw [abs_mul, abs_norm]; exact mul_le_mul h3 ((abs_norm_sub_norm_le V V₀).trans h6) (abs_nonneg _) R0
    refine (abs_add_le _ _).trans ?_
    linarith

theorem qf_near (ε0 : 0 ≤ ε) (γ0 : 0 ≤ γ) (m0 : 0 ≤ m) (mM : m ≤ M) {X V X₀ V₀ : E} {R ρ : ℝ} (h1 : ‖X‖ ≤ R) (h2 : ‖V‖ ≤ R) (h3 : ‖X₀‖ ≤ R)
    (h4 : ‖V₀‖ ≤ R) (h5 : ‖X - X₀‖ ≤ ρ) (h6 : ‖V - V₀‖ ≤ ρ) :
    qf m M γ ε X V ≤ qf m M γ ε X₀ V₀ + (ε * γ + (M - m) / 2 + ε + ε * m) * (2 * ρ * R) := by
  obtain ⟨a1, a2⟩ := near_prod h1 h2 h3 h4 h5 h6
  have b := (near_prod h2 h2 h4 h4 h6 h6).2
  have c := (near_prod h1 h1 h3 h3 h5 h5).2
  have p1 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans a1) (mul_nonneg ε0 γ0)
  have p2 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans a2) (by linarith : 0 ≤ (M - m) / 2)
  have p3 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans b) ε0
  have p4 := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans c) (mul_nonneg ε0 m0)
  unfold qf
  nlinarith

/-- **The derivative of the quadratic form along the motion.** -/
theorem drift (conv : ∀ x y, ‖s x - s y + ((M + m) / 2) • (x - y)‖ ≤ (M - m) / 2 * ‖x - y‖) (hβ : β = (M + m) / 2 + ε * γ) (ε0 : 0 ≤ ε)
    (x y V : E) : β * ⟪x - y, V⟫ + ⟪V, s x - s y⟫ + ε * (‖V‖ ^ 2 + ⟪x - y, s x - s y⟫) ≤ qf m M γ ε (x - y) V := by
  obtain ⟨X, hX⟩ : ∃ X, X = x - y := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = s x - s y + ((M + m) / 2) • (x - y) := ⟨_, rfl⟩
  have c := conv x y
  have e : s x - s y = F - ((M + m) / 2) • X := by rw [hF, hX]; abel
  rw [← hF, ← hX] at c
  rw [e, ← hX, inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm X V, hβ, qf]
  have a := (real_inner_le_norm V F).trans (mul_le_mul_of_nonneg_left c (norm_nonneg V))
  have b := (real_inner_le_norm X F).trans (mul_le_mul_of_nonneg_left c (norm_nonneg X))
  have b' := mul_le_mul_of_nonneg_left b ε0
  nlinarith

variable [FiniteDimensional ℝ E]

/-- The difference of two motions for a short time. -/
theorem sizes (H : Fld s M) (z z' : E × E) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1 / 2) :
    ‖fl s t z - fl s t z'‖ ≤ exp ((1 + M) / 2) * ‖z - z'‖ ∧
      ‖fl s t z - fl s t z' - (z - z')‖ ≤ t * ((1 + M) * exp ((1 + M) / 2)) * ‖z - z'‖ := by
  have M0 := H.M0
  have a : ∀ r, 0 ≤ r → r ≤ 1 / 2 → ‖fl s r z - fl s r z'‖ ≤ exp ((1 + M) / 2) * ‖z - z'‖ := fun r r0 r1 => by
    refine (fl_lip H r z z').trans ?_
    rw [mul_comm]
    have : exp ((1 + M) * |r|) ≤ exp ((1 + M) / 2) := by
      rw [abs_of_nonneg r0]; exact exp_le_exp.mpr (by nlinarith)
    gcongr
  refine ⟨a t t0 t1, ?_⟩
  have d : ∀ r, HasDerivAt (fun r => fl s r z - fl s r z') (ham s (fl s r z) - ham s (fl s r z')) r := fun r =>
    ((fl_spec H z).2 r).sub ((fl_spec H z').2 r)
  have k := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun r => fl s r z - fl s r z') (a := 0) (b := t)
    (C := (1 + M) * (exp ((1 + M) / 2) * ‖z - z'‖)) (fun r _ => (d r).hasDerivWithinAt)
    (fun r hr => (ham_lip H _ _).trans (mul_le_mul_of_nonneg_left (a r hr.1 (hr.2.le.trans t1)) (by linarith))) t ⟨t0, le_rfl⟩
  simp only [fl_zero H, sub_zero] at k
  linarith

/-- **The quadratic form along the motion**, compared with a reference difference `(X₀, V₀)` that stays close. -/
theorem flow_part (H : Fld s M) (conv : ∀ x y, ‖s x - s y + ((M + m) / 2) • (x - y)‖ ≤ (M - m) / 2 * ‖x - y‖) (hβ : β = (M + m) / 2 + ε * γ)
    (ε0 : 0 ≤ ε) (γ0 : 0 ≤ γ) (m0 : 0 ≤ m) (mM : m ≤ M) (z z' : E × E) {X₀ V₀ : E} {R ρ t : ℝ} (t0 : 0 ≤ t) (h3 : ‖X₀‖ ≤ R) (h4 : ‖V₀‖ ≤ R)
    (hR : ∀ r ∈ Icc 0 t, ‖fl s r z - fl s r z'‖ ≤ R) (hρ : ∀ r ∈ Icc 0 t, ‖fl s r z - fl s r z' - (X₀, V₀)‖ ≤ ρ) :
    nf β ε ((fl s t z).1 - (fl s t z').1) ((fl s t z).2 - (fl s t z').2) ≤ nf β ε (z.1 - z'.1) (z.2 - z'.2) +
      t * (qf m M γ ε X₀ V₀ + (ε * γ + (M - m) / 2 + ε + ε * m) * (2 * ρ * R)) := by
  have dX : ∀ r, HasDerivAt (fun r => (fl s r z).1 - (fl s r z').1) ((fl s r z).2 - (fl s r z').2) r := fun r => (fl_pos H z r).sub (fl_pos H z' r)
  have dV : ∀ r, HasDerivAt (fun r => (fl s r z).2 - (fl s r z').2) (s (fl s r z).1 - s (fl s r z').1) r := fun r => (fl_vel H z r).sub (fl_vel H z' r)
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, f = fun r => nf β ε ((fl s r z).1 - (fl s r z').1) ((fl s r z).2 - (fl s r z').2) := ⟨_, rfl⟩
  have d : ∀ r, HasDerivAt f (β * ⟪(fl s r z).1 - (fl s r z').1, (fl s r z).2 - (fl s r z').2⟫ +
      ⟪(fl s r z).2 - (fl s r z').2, s (fl s r z).1 - s (fl s r z').1⟫ +
        ε * (‖(fl s r z).2 - (fl s r z').2‖ ^ 2 + ⟪(fl s r z).1 - (fl s r z').1, s (fl s r z).1 - s (fl s r z').1⟫)) r := fun r => by
    have a := (((dX r).norm_sq.const_mul (β / 2)).add ((dV r).norm_sq.const_mul (1 / 2))).add (((dX r).inner ℝ (dV r)).const_mul ε)
    rw [hf]
    refine (a.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun r => rfl)
    rw [real_inner_self_eq_norm_sq]; ring
  have b : ∀ r ∈ interior (Icc 0 t), deriv f r ≤ qf m M γ ε X₀ V₀ + (ε * γ + (M - m) / 2 + ε + ε * m) * (2 * ρ * R) := fun r hr => by
    have hr' := interior_subset hr
    have u := hR r hr'
    have w := hρ r hr'
    rw [(d r).deriv]
    refine (drift conv hβ ε0 _ _ _).trans (qf_near ε0 γ0 m0 mM ((norm_fst_le _).trans u) ((norm_snd_le _).trans u) h3 h4 ?_ ?_)
    · exact (norm_fst_le (fl s r z - fl s r z' - (X₀, V₀))).trans w
    · exact (norm_snd_le (fl s r z - fl s r z' - (X₀, V₀))).trans w
  have k := (convex_Icc 0 t).image_sub_le_mul_sub_of_deriv_le (fun r _ => (d r).continuousAt.continuousWithinAt)
    (fun r _ => (d r).differentiableAt.differentiableWithinAt) b 0 ⟨le_rfl, t0⟩ t ⟨t0, le_rfl⟩ t0
  rw [hf] at k
  simp only [fl_zero H, sub_zero] at k
  linarith

omit [FiniteDimensional ℝ E] in
/-- **The friction part of the step.** -/
theorem fric_part (ε0 : 0 ≤ ε) (γ0 : 0 ≤ γ) (h0 : 0 ≤ h) {X V X₀ V₀ : E} {R ρ : ℝ} (h1 : ‖X‖ ≤ R) (h2 : ‖V‖ ≤ R) (h3 : ‖X₀‖ ≤ R) (h4 : ‖V₀‖ ≤ R)
    (h5 : ‖X - X₀‖ ≤ ρ) (h6 : ‖V - V₀‖ ≤ ρ) :
    nf β ε X (exp (-(γ * h)) • V) ≤ nf β ε X V + h * (-(γ * ‖V₀‖ ^ 2) - ε * γ * ⟪X₀, V₀⟫ + γ * (1 + ε) * (2 * ρ * R)) + h ^ 2 * (γ ^ 2 * (2 + ε) * R ^ 2) := by
  have R0 : 0 ≤ R := (norm_nonneg _).trans h1
  obtain ⟨c0, c1, -, c3, -, -⟩ := exp_facts γ0 h0
  obtain ⟨-, -, -, d3, -, -⟩ := exp_facts (mul_nonneg zero_le_two γ0) h0
  obtain ⟨c, hc⟩ : ∃ c, c = exp (-(γ * h)) := ⟨_, rfl⟩
  have e2 : exp (-(2 * γ * h)) = c ^ 2 := by rw [hc, ← exp_nat_mul]; congr 1; push_cast; ring
  rw [e2] at d3
  rw [← hc] at c0 c1 c3 ⊢
  obtain ⟨a1, -⟩ := near_prod h1 h2 h3 h4 h5 h6
  have b := (near_prod h2 h2 h4 h4 h6 h6).2
  have v2 : ‖V‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  have xv : |⟪X, V⟫| ≤ R ^ 2 := by
    have := (abs_real_inner_le_norm X V).trans (mul_le_mul h1 h2 (norm_nonneg _) R0); rwa [← sq] at this
  -- the coefficients of the friction
  have k1 : (c ^ 2 - 1) / 2 * ‖V‖ ^ 2 ≤ -(γ * h) * ‖V‖ ^ 2 + 2 * (γ * h) ^ 2 * R ^ 2 := by
    have := (abs_le.mp d3).2
    have p : (c ^ 2 - 1) / 2 ≤ -(γ * h) + 2 * (γ * h) ^ 2 := by nlinarith
    calc _ ≤ (-(γ * h) + 2 * (γ * h) ^ 2) * ‖V‖ ^ 2 := by gcongr
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left v2 (by positivity : 0 ≤ 2 * (γ * h) ^ 2)]
  have k2 : (c - 1) * ⟪X, V⟫ ≤ -(γ * h) * ⟪X, V⟫ + (γ * h) ^ 2 * R ^ 2 := by
    have : (c - 1 + γ * h) * ⟪X, V⟫ ≤ (γ * h) ^ 2 * R ^ 2 :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul c3 xv (abs_nonneg _) (by positivity))
    linarith
  have k3 : -(γ * h) * ‖V‖ ^ 2 ≤ -(γ * h) * ‖V₀‖ ^ 2 + γ * h * (2 * ρ * R) := by
    have := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans b) (mul_nonneg γ0 h0)
    nlinarith
  have k4 : -(γ * h) * ⟪X, V⟫ ≤ -(γ * h) * ⟪X₀, V₀⟫ + γ * h * (2 * ρ * R) := by
    have := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans a1) (mul_nonneg γ0 h0)
    nlinarith
  have k5 := mul_le_mul_of_nonneg_left (k2.trans (add_le_add_left k4 _)) ε0
  have e : nf β ε X (c • V) = nf β ε X V + (c ^ 2 - 1) / 2 * ‖V‖ ^ 2 + ε * ((c - 1) * ⟪X, V⟫) := by
    rw [nf, nf, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_right]; ring
  rw [e]
  nlinarith

/-! ### One step -/

/-- The bound for the changes of the difference during one step. -/
noncomputable def pc (M γ : ℝ) : ℝ := (1 + M) * exp ((1 + M) / 2) + γ * exp ((1 + M) / 2) + (1 + M) * exp ((1 + M) / 2) * exp ((1 + M) / 2)

/-- The constant of the second-order terms of one step. -/
noncomputable def kc (m M γ ε : ℝ) : ℝ :=
  ((ε * γ + (M - m) / 2 + ε + ε * m) + γ * (1 + ε)) * (2 * pc M γ * exp ((1 + M) / 2) ^ 2) + γ ^ 2 * (2 + ε) * (exp ((1 + M) / 2) ^ 2) ^ 2 + 1

/-- A quarter of the smaller one of the two damping rates. -/
noncomputable def dc (m γ ε : ℝ) : ℝ := min (γ - ε) (ε * m) / 4

/-- The largest step for which `two_step` is stated. -/
noncomputable def hr (m M γ ε : ℝ) : ℝ := min 1 (dc m γ ε / (2 * kc m M γ ε))

/-- The rate of the approach of two copies. -/
noncomputable def rt (m M γ ε : ℝ) : ℝ := dc m γ ε / (2 * ((M + m) / 2 + ε * γ + 1))

omit [FiniteDimensional ℝ E] in
theorem nf_le (ε0 : 0 ≤ ε) (ε1 : ε ^ 2 ≤ β / 2) (X V : E) : nf β ε X V ≤ (β + 1) * (‖X‖ ^ 2 + ‖V‖ ^ 2) := by
  have a := (le_abs_self _).trans (abs_real_inner_le_norm X V)
  have b := mul_le_mul_of_nonneg_left a ε0
  have c : ε * (‖X‖ * ‖V‖) ≤ (ε ^ 2 * ‖X‖ ^ 2 + ‖V‖ ^ 2) / 2 := by nlinarith [sq_nonneg (ε * ‖X‖ - ‖V‖)]
  have d := mul_le_mul_of_nonneg_right ε1 (sq_nonneg ‖X‖)
  have β0 : 0 ≤ β := by nlinarith [sq_nonneg ε]
  unfold nf
  nlinarith [mul_nonneg β0 (sq_nonneg ‖X‖), mul_nonneg β0 (sq_nonneg ‖V‖), sq_nonneg ‖X‖, sq_nonneg ‖V‖]

/-- The numbers of one step. -/
theorem consts (m0 : 0 < m) (mM : m ≤ M) (ε0 : 0 < ε) (ε1 : ε ≤ γ / 2) :
    0 < dc m γ ε ∧ 1 ≤ kc m M γ ε ∧ 0 < hr m M γ ε ∧ hr m M γ ε ≤ 1 ∧ 0 < rt m M γ ε ∧ rt m M γ ε ≤ 1 := by
  have M0 : 0 < M := by linarith
  have g0 : 0 < γ := by linarith
  have d0 : 0 < dc m γ ε := by unfold dc; have := lt_min (by linarith : 0 < γ - ε) (mul_pos ε0 m0); positivity
  have Mm : 0 ≤ (M - m) / 2 := by linarith
  have k1 : 1 ≤ kc m M γ ε := by unfold kc pc; exact le_add_of_nonneg_left (by positivity)
  have k0 : 0 < kc m M γ ε := by linarith
  have d1 : dc m γ ε ≤ (M + m) / 2 + ε * γ + 1 := by
    have a : dc m γ ε ≤ ε * m / 4 := by unfold dc; gcongr; exact min_le_right _ _
    have b : dc m γ ε ≤ (γ - ε) / 4 := by unfold dc; gcongr; exact min_le_left _ _
    rcases le_total ε 1 with c | c
    · nlinarith [mul_pos ε0 g0]
    · nlinarith [mul_pos ε0 g0]
  have b0 : 0 < (M + m) / 2 + ε * γ + 1 := by positivity
  refine ⟨d0, k1, ?_, min_le_left _ _, ?_, ?_⟩
  · unfold hr; exact lt_min one_pos (by positivity)
  · unfold rt; positivity
  · rw [rt, div_le_one (by positivity)]; linarith

omit [FiniteDimensional ℝ E] in
/-- The damping is stronger than the error of the linear part of the force. -/
theorem damp (m0 : 0 < m) (ε0 : 0 < ε) (ε1 : ε ≤ γ / 2) (hc : (M - m) ^ 2 ≤ 8 * ((γ - ε) * (ε * m))) {x v : ℝ} (x0 : 0 ≤ x) (v0 : 0 ≤ v) :
    (M - m) / 2 * (x * v) - (γ - ε) * v ^ 2 - ε * m * x ^ 2 ≤ -(dc m γ ε * (x ^ 2 + v ^ 2)) := by
  obtain ⟨p, hp⟩ : ∃ p, p = γ - ε := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = ε * m := ⟨_, rfl⟩
  have p0 : 0 < p := by rw [hp]; linarith
  have q0 : 0 < q := by rw [hq]; exact mul_pos ε0 m0
  have dp : dc m γ ε ≤ p / 4 := by rw [dc, hp]; gcongr; exact min_le_left _ _
  have dq : dc m γ ε ≤ q / 4 := by rw [dc, hq]; gcongr; exact min_le_right _ _
  rw [← hp, ← hq] at hc ⊢
  have y : (M - m) / 2 * (x * v) ≤ 3 / 4 * (p * v ^ 2 + q * x ^ 2) := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    have k : ((M - m) / 2 * (x * v)) ^ 2 = (M - m) ^ 2 / 4 * (x * v) ^ 2 := by ring
    have k2 : (M - m) ^ 2 / 4 * (x * v) ^ 2 ≤ 2 * (p * q) * (x * v) ^ 2 := by gcongr; linarith
    have k3 : 2 * (p * q) * (x * v) ^ 2 = 2 * ((p * v ^ 2) * (q * x ^ 2)) := by ring
    have a0 : 0 ≤ p * v ^ 2 := by positivity
    have b0 : 0 ≤ q * x ^ 2 := by positivity
    rw [k]
    nlinarith [sq_nonneg (p * v ^ 2 - q * x ^ 2), mul_nonneg a0 b0]
  have z1 := mul_le_mul_of_nonneg_right dp (sq_nonneg v)
  have z2 := mul_le_mul_of_nonneg_right dq (sq_nonneg x)
  linarith

/-- The state after the first motion and the friction. -/
noncomputable def md (s : E → E) (γ h : ℝ) (w : E × E) (ζ : E) : E × E :=
  ((fl s (h / 2) w).1, exp (-(γ * h)) • (fl s (h / 2) w).2 + √(1 - exp (-(2 * γ * h))) • ζ)

/-- During the first motion the difference of the two copies stays close to its start. -/
theorem first (H : Fld s M) (γ0 : 0 ≤ γ) (h0 : 0 ≤ h) (h1 : h ≤ 1) (w w' : E × E) {r : ℝ} (hr : r ∈ Icc 0 (h / 2)) :
    ‖fl s r w - fl s r w'‖ ≤ exp ((1 + M) / 2) ^ 2 * ‖w - w'‖ ∧ ‖fl s r w - fl s r w' - (w - w')‖ ≤ h * pc M γ * ‖w - w'‖ := by
  have M0 := H.M0
  obtain ⟨a, b⟩ := sizes H w w' hr.1 (hr.2.trans (by linarith))
  obtain ⟨e, he⟩ : ∃ e, e = exp ((1 + M) / 2) := ⟨_, rfl⟩
  have e1 : 1 ≤ e := by rw [he]; exact one_le_exp (by positivity)
  obtain ⟨G, hG⟩ : ∃ G, G = ‖w - w'‖ := ⟨_, rfl⟩
  have G0 : 0 ≤ G := by rw [hG]; exact norm_nonneg _
  rw [pc, ← he, ← hG]
  rw [← he, ← hG] at a b
  refine ⟨a.trans (by gcongr; nlinarith), b.trans ?_⟩
  have k : r * ((1 + M) * e) ≤ h * ((1 + M) * e + γ * e + (1 + M) * e * e) := by
    refine mul_le_mul (hr.2.trans (by linarith)) ?_ (by positivity) h0
    have : 0 ≤ γ * e + (1 + M) * e * e := by positivity
    linarith
  gcongr

/-- During the second motion the difference of the two copies stays close to the start of the step. -/
theorem second (H : Fld s M) (γ0 : 0 ≤ γ) (h0 : 0 ≤ h) (h1 : h ≤ 1) (w w' : E × E) (ζ : E) {r : ℝ} (hr : r ∈ Icc 0 (h / 2)) :
    ‖fl s r (md s γ h w ζ) - fl s r (md s γ h w' ζ)‖ ≤ exp ((1 + M) / 2) ^ 2 * ‖w - w'‖ ∧
      ‖fl s r (md s γ h w ζ) - fl s r (md s γ h w' ζ) - (w - w')‖ ≤ h * pc M γ * ‖w - w'‖ := by
  have M0 := H.M0
  have h2 : 0 ≤ h / 2 := by linarith
  obtain ⟨a, b⟩ := sizes H w w' h2 (by linarith)
  obtain ⟨p, q⟩ := sizes H (md s γ h w ζ) (md s γ h w' ζ) hr.1 (hr.2.trans (by linarith))
  obtain ⟨e, he⟩ : ∃ e, e = exp ((1 + M) / 2) := ⟨_, rfl⟩
  have e1 : 1 ≤ e := by rw [he]; exact one_le_exp (by positivity)
  obtain ⟨G, hG⟩ : ∃ G, G = ‖w - w'‖ := ⟨_, rfl⟩
  have G0 : 0 ≤ G := by rw [hG]; exact norm_nonneg _
  rw [pc, ← he, ← hG]
  rw [← he, ← hG] at a b
  rw [← he] at p q
  obtain ⟨c0, c1, c2, -, -, -⟩ := exp_facts γ0 h0
  obtain ⟨d, hd⟩ : ∃ d, d = fl s (h / 2) w - fl s (h / 2) w' := ⟨_, rfl⟩
  obtain ⟨d', hd'⟩ : ∃ d', d' = md s γ h w ζ - md s γ h w' ζ := ⟨_, rfl⟩
  rw [← hd] at a b
  rw [← hd'] at p q
  have eb : d' - d = (0, (exp (-(γ * h)) - 1) • d.2) := by
    rw [hd', hd, md, md]
    refine Prod.ext ?_ ?_
    · simp
    · simp only [Prod.snd_sub, sub_smul, one_smul, smul_sub]; abel
  have v1 : ‖d.2‖ ≤ e * G := (norm_snd_le d).trans a
  have v3 : ‖d' - d‖ ≤ γ * h * (e * G) := by
    rw [eb, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _), norm_smul, Real.norm_eq_abs]
    exact mul_le_mul c2 v1 (norm_nonneg _) (by positivity)
  have nb : ‖d'‖ ≤ e * G := by
    have f1 : d'.1 = d.1 := by rw [hd', hd, md, md]; simp
    have f2 : d'.2 = exp (-(γ * h)) • d.2 := by rw [hd', hd, md, md]; simp only [Prod.snd_sub, smul_sub]; abel
    refine norm_prod_le_iff.mpr ⟨?_, ?_⟩
    · rw [f1]; exact (norm_fst_le d).trans a
    · rw [f2, norm_smul, Real.norm_eq_abs, abs_of_pos c0]
      exact (mul_le_of_le_one_left (norm_nonneg _) c1).trans v1
  refine ⟨p.trans ?_, ?_⟩
  · calc e * ‖d'‖ ≤ e * (e * G) := by gcongr
      _ = _ := by ring
  · have q' : r * ((1 + M) * e) * ‖d'‖ ≤ h / 2 * ((1 + M) * e) * (e * G) := by gcongr; exact hr.2
    have t : fl s r (md s γ h w ζ) - fl s r (md s γ h w' ζ) - (w - w') =
        (fl s r (md s γ h w ζ) - fl s r (md s γ h w' ζ) - d') + (d' - d) + (d - (w - w')) := by abel
    rw [t]
    refine norm_add₃_le.trans ?_
    have p1 : 0 ≤ h / 2 * ((1 + M) * e) * (e * G) := by positivity
    have p2 : 0 ≤ h / 2 * ((1 + M) * e) * G := by positivity
    linarith

/-- The quadratic form after one step, before the damping is used. -/
theorem two_pre (H : Fld s M) (conv : ∀ x y, ‖s x - s y + ((M + m) / 2) • (x - y)‖ ≤ (M - m) / 2 * ‖x - y‖) (hβ : β = (M + m) / 2 + ε * γ)
    (m0 : 0 < m) (mM : m ≤ M) (ε0 : 0 ≤ ε) (γ0 : 0 ≤ γ) (h0 : 0 ≤ h) (h1 : h ≤ 1) (w w' : E × E) (ζ : E) :
    nf β ε ((ref s γ h w ζ).1 - (ref s γ h w' ζ).1) ((ref s γ h w ζ).2 - (ref s γ h w' ζ).2) ≤ nf β ε (w.1 - w'.1) (w.2 - w'.2) +
      h * ((M - m) / 2 * (‖w.1 - w'.1‖ * ‖w.2 - w'.2‖) - (γ - ε) * ‖w.2 - w'.2‖ ^ 2 - ε * m * ‖w.1 - w'.1‖ ^ 2) +
        h ^ 2 * ((kc m M γ ε - 1) * ‖w - w'‖ ^ 2) := by
  have M0 := H.M0
  have hh2 : 0 ≤ h / 2 := by linarith
  obtain ⟨R, hR⟩ : ∃ R, R = exp ((1 + M) / 2) ^ 2 * ‖w - w'‖ := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = h * pc M γ * ‖w - w'‖ := ⟨_, rfl⟩
  have s1 : ∀ r ∈ Icc 0 (h / 2), ‖fl s r w - fl s r w'‖ ≤ R ∧ ‖fl s r w - fl s r w' - (w.1 - w'.1, w.2 - w'.2)‖ ≤ ρ := fun r hr => by
    rw [hR, hρ]; exact first H γ0 h0 h1 w w' hr
  have s2 : ∀ r ∈ Icc 0 (h / 2), ‖fl s r (md s γ h w ζ) - fl s r (md s γ h w' ζ)‖ ≤ R ∧
      ‖fl s r (md s γ h w ζ) - fl s r (md s γ h w' ζ) - (w.1 - w'.1, w.2 - w'.2)‖ ≤ ρ := fun r hr => by
    rw [hR, hρ]; exact second H γ0 h0 h1 w w' ζ hr
  have z := (s1 0 ⟨le_rfl, hh2⟩).1
  rw [fl_zero H, fl_zero H] at z
  have hx : ‖w.1 - w'.1‖ ≤ R := (norm_fst_le (w - w')).trans z
  have hv : ‖w.2 - w'.2‖ ≤ R := (norm_snd_le (w - w')).trans z
  have f1 := flow_part H conv hβ ε0 γ0 m0.le mM w w' hh2 hx hv (fun r hr => (s1 r hr).1) (fun r hr => (s1 r hr).2)
  obtain ⟨sa, sb⟩ := s1 (h / 2) ⟨hh2, le_rfl⟩
  have f2 := fric_part (β := β) ε0 γ0 h0 ((norm_fst_le _).trans sa) ((norm_snd_le _).trans sa) hx hv
    ((norm_fst_le (fl s (h / 2) w - fl s (h / 2) w' - (w.1 - w'.1, w.2 - w'.2))).trans sb)
    ((norm_snd_le (fl s (h / 2) w - fl s (h / 2) w' - (w.1 - w'.1, w.2 - w'.2))).trans sb)
  have f3 := flow_part H conv hβ ε0 γ0 m0.le mM (md s γ h w ζ) (md s γ h w' ζ) hh2 hx hv (fun r hr => (s2 r hr).1) (fun r hr => (s2 r hr).2)
  have eb1 : (md s γ h w ζ).1 - (md s γ h w' ζ).1 = (fl s (h / 2) w - fl s (h / 2) w').1 := rfl
  have eb2 : (md s γ h w ζ).2 - (md s γ h w' ζ).2 = exp (-(γ * h)) • (fl s (h / 2) w - fl s (h / 2) w').2 := by
    simp only [md, Prod.snd_sub, smul_sub]; abel
  rw [eb1, eb2] at f3
  change nf β ε ((fl s (h / 2) (md s γ h w ζ)).1 - (fl s (h / 2) (md s γ h w' ζ)).1) ((fl s (h / 2) (md s γ h w ζ)).2 - (fl s (h / 2) (md s γ h w' ζ)).2) ≤ _
  refine (f3.trans (add_le_add_left (f2.trans (add_le_add_left (add_le_add_left f1 _) _)) _)).trans (le_of_eq ?_)
  rw [kc, qf, hR, hρ]; ring

/-- **Two copies of the reference chain with the same normal vector.** One step shrinks the quadratic form of their difference by a factor. -/
theorem two_step (H : Fld s M) (conv : ∀ x y, ‖s x - s y + ((M + m) / 2) • (x - y)‖ ≤ (M - m) / 2 * ‖x - y‖) (hβ : β = (M + m) / 2 + ε * γ)
    (m0 : 0 < m) (mM : m ≤ M) (ε0 : 0 < ε) (ε1 : ε ≤ γ / 2) (hc : (M - m) ^ 2 ≤ 8 * ((γ - ε) * (ε * m))) (h0 : 0 < h) (hh : h ≤ hr m M γ ε)
    (w w' : E × E) (ζ : E) :
    nf β ε ((ref s γ h w ζ).1 - (ref s γ h w' ζ).1) ((ref s γ h w ζ).2 - (ref s γ h w' ζ).2) ≤
      (1 - rt m M γ ε * h) * nf β ε (w.1 - w'.1) (w.2 - w'.2) := by
  obtain ⟨d0, k1, -, r1, rt0, -⟩ := consts m0 mM ε0 ε1
  have M0 : 0 < M := by linarith
  have g0 : 0 < γ := by linarith
  have a := two_pre H conv hβ m0 mM ε0.le g0.le h0.le (hh.trans r1) w w' ζ
  have b := damp m0 ε0 ε1 hc (norm_nonneg (w.1 - w'.1)) (norm_nonneg (w.2 - w'.2))
  have β0 : 0 < β := by rw [hβ]; positivity
  have e2 : ε ^ 2 ≤ β / 2 := by
    rw [hβ]
    have : ε * (2 * ε) ≤ ε * γ := mul_le_mul_of_nonneg_left (by linarith) ε0.le
    nlinarith
  have up := nf_le ε0.le e2 (w.1 - w'.1) (w.2 - w'.2)
  have GS : ‖w - w'‖ ^ 2 ≤ ‖w.1 - w'.1‖ ^ 2 + ‖w.2 - w'.2‖ ^ 2 := by
    have : ‖w - w'‖ = max ‖w.1 - w'.1‖ ‖w.2 - w'.2‖ := rfl
    rw [this]
    rcases max_cases ‖w.1 - w'.1‖ ‖w.2 - w'.2‖ with ⟨c, -⟩ | ⟨c, -⟩ <;> rw [c] <;> nlinarith [sq_nonneg ‖w.1 - w'.1‖, sq_nonneg ‖w.2 - w'.2‖]
  obtain ⟨S₀, hS₀⟩ : ∃ S₀, S₀ = ‖w.1 - w'.1‖ ^ 2 + ‖w.2 - w'.2‖ ^ 2 := ⟨_, rfl⟩
  have S0 : 0 ≤ S₀ := by rw [hS₀]; positivity
  rw [← hS₀] at b up GS
  have k2 : h * kc m M γ ε ≤ dc m γ ε / 2 := by
    have := hh.trans (min_le_right _ _)
    rw [le_div_iff₀ (by linarith)] at this
    linarith
  have q1 : h ^ 2 * ((kc m M γ ε - 1) * ‖w - w'‖ ^ 2) ≤ h * (dc m γ ε / 2 * S₀) := by
    calc _ ≤ h ^ 2 * (kc m M γ ε * S₀) := by gcongr; linarith
      _ = h * (h * kc m M γ ε * S₀) := by ring
      _ ≤ _ := by gcongr
  have q2 : rt m M γ ε * h * nf β ε (w.1 - w'.1) (w.2 - w'.2) ≤ h * (dc m γ ε / 2 * S₀) := by
    calc _ ≤ rt m M γ ε * h * ((β + 1) * S₀) := by gcongr
      _ = _ := by rw [rt, ← hβ]; field_simp
  have q3 := mul_le_mul_of_nonneg_left b h0.le
  linarith

end RTS.LngTwo
