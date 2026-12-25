import RTS.Langevin.FixedDimension.DefectCoefficients
/-!
# The defect of the tempered law, one kick (tool for `res:finiteD`(i))

`defect`: with `θ = (D-1) τ² / 12` the average of `Ψ θ a (τ ζ) u` over a standard Gaussian `ζ` equals one up to
`C (|a|³ + τ⁶) e^{2(D-1)|a|}`, uniformly in the direction `u`.
-/
open Real Filter Topology Asymptotics Finset MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ContDiff Nat ENNReal

namespace RTS.FinDDefect
open Sampler AvgKick AvgExpand AvgKickMean AvgMean AvgGauss FinDCoef

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
local notation "nn" => (cod E : ℝ)

/-- The difference to the case `a = 0`, in the scaled variables `((b, v), (u, e))` and `s`. -/
noncomputable def Fs (p : ((E × E) × (E × ℝ)) × ℝ) : ℝ :=
  Psi (p.2 ^ 2 * p.1.2.2) (p.2 ^ 2 • p.1.1.1) (p.2 • p.1.1.2) p.1.2.1 - Jt (p.2 • p.1.1.2) p.1.2.1
/-- Its even part, times two. -/
noncomputable def Ge (p : ((E × E) × (E × ℝ)) × ℝ) : ℝ := Fs p + Fs (p.1, -p.2)

theorem cd_Fs {k : WithTop ℕ∞} : ContDiff ℝ k (Fs : ((E × E) × (E × ℝ)) × ℝ → ℝ) := by
  have h1 : ContDiff ℝ k fun p : ((E × E) × (E × ℝ)) × ℝ => p.2 ^ 2 • p.1.1.1 + p.2 • p.1.1.2 := by fun_prop
  have h2 : ContDiff ℝ k fun p : ((E × E) × (E × ℝ)) × ℝ => p.2 • p.1.1.2 := by fun_prop
  have h3 : ContDiff ℝ k fun p : ((E × E) × (E × ℝ)) × ℝ => p.1.2.1 := by fun_prop
  have h4 := cd_Jt h1 h3
  have h5 := cd_Jt h2 h3
  have h6 := cd_Ut h1 h3
  have h7 : ContDiff ℝ k fun p : ((E × E) × (E × ℝ)) × ℝ =>
      nn / 2 * (1 - p.2 ^ 2 * p.1.2.2) * ⟪p.2 ^ 2 • p.1.1.1, p.1.2.1 + Ut (p.2 ^ 2 • p.1.1.1 + p.2 • p.1.1.2) p.1.2.1⟫ := by
    refine ContDiff.mul (by fun_prop) (ContDiff.inner ℝ (by fun_prop) (h3.add h6))
  exact (h4.mul h7.exp).sub h5

theorem cd_Ge {k : WithTop ℕ∞} : ContDiff ℝ k (Ge : ((E × E) × (E × ℝ)) × ℝ → ℝ) :=
  cd_Fs.add (cd_Fs.comp (contDiff_fst.prodMk contDiff_snd.neg))

theorem Ge_even (x : (E × E) × (E × ℝ)) (s : ℝ) : Ge (x, -s) = Ge (x, s) := by simp only [Ge, neg_neg]; ring

theorem Ge_O (b v : E) (u : Dir E) (e : ℝ) :
    (fun s => Ge (((b, v), ((u : E), e)), s) - 2 * c4 e b v u * s ^ 4) =O[𝓝 0] fun s : ℝ => s ^ 5 := by
  have hF : ∀ s : ℝ, Fs (((b, v), ((u : E), e)), s) = exp (expA b v u e s) - exp (expB v u s) := by
    intro s; rw [← Psi_exp, ← Jt_exp, Fs]
  have h1 := expand b v u e
  have h2 : (fun s => exp (expA b v u e (-s)) - exp (expB v u (-s)) -
      (-(nn / 2) * xx b v u * (-s) ^ 3 + c4 e b v u * (-s) ^ 4)) =O[𝓝 0] fun s : ℝ => (-s) ^ 5 := by
    have ht : Tendsto (fun s : ℝ => -s) (𝓝 0) (𝓝 0) := by simpa using (continuous_neg (G := ℝ)).tendsto 0
    exact h1.comp_tendsto ht
  have h3 : (fun s : ℝ => (-s) ^ 5) =O[𝓝 0] fun s : ℝ => s ^ 5 :=
    isBigO_of_le _ fun s => by rw [norm_pow, norm_neg, norm_pow]
  refine (h1.add (h2.trans h3)).congr_left fun s => ?_
  simp only [Ge, hF]; ring

theorem scaled : ∃ C, 0 ≤ C ∧ ∀ (b v : E) (u : Dir E) (e s : ℝ), ‖b‖ ≤ 1 → ‖v‖ ≤ 1 → |e| ≤ 1 → |s| ≤ 1 →
    |Ge (((b, v), ((u : E), e)), s) - 2 * c4 e b v u * s ^ 4| ≤ C * |s| ^ 6 := by
  obtain ⟨C, C0, hC⟩ := FinDTay.even_six (cd_Ge (E := E) (k := (6 : ℕ))) 1
  refine ⟨C, C0, fun b v u e s hb hv he hs => ?_⟩
  refine hC ((b, v), ((u : E), e)) _ ?_ (Ge_even _) (Ge_O b v u e) s hs
  simp only [Prod.norm_def, norm_dir, norm_eq_abs]
  exact max_le (max_le hb hv) (max_le le_rfl he)

theorem c4_scale (b v : E) (u : E) (e s : ℝ) : c4 (s ^ 2 * e) (s ^ 2 • b) (s • v) u = c4 e b v u * s ^ 4 := by
  simp only [c4, xx, pp, real_inner_smul_left, real_inner_smul_right, norm_smul, mul_pow, norm_eq_abs, sq_abs]
  ring

theorem pp_le (v : E) (u : Dir E) : |pp v u| ≤ ‖v‖ ^ 2 := by
  have h : ⟪(u : E), v⟫ ^ 2 ≤ ‖v‖ ^ 2 := by
    have := abs_real_inner_le_norm (u : E) v
    rw [norm_dir, one_mul] at this
    exact sq_le_sq' (abs_le.mp this).1 (abs_le.mp this).2
  rw [pp, abs_of_nonneg (by linarith)]
  linarith [sq_nonneg ⟪(u : E), v⟫]

theorem in_le (v : E) (u : Dir E) : |⟪(u : E), v⟫| ≤ ‖v‖ := by
  have := abs_real_inner_le_norm (u : E) v
  rwa [norm_dir, one_mul] at this

theorem xx_le (a v : E) (u : Dir E) : |xx a v u| ≤ 2 * (‖a‖ * ‖v‖) := by
  have h1 := abs_real_inner_le_norm a v
  have h2 : |⟪(u : E), a⟫ * ⟪(u : E), v⟫| ≤ ‖a‖ * ‖v‖ := by
    rw [abs_mul]; exact mul_le_mul (in_le a u) (in_le v u) (abs_nonneg _) (norm_nonneg _)
  have := abs_sub ⟪a, v⟫ (⟪(u : E), a⟫ * ⟪(u : E), v⟫)
  rw [xx]; linarith

theorem c4_le (θ : ℝ) (h0 : 0 ≤ θ) (a v : E) (u : Dir E) :
    |c4 θ a v u| ≤ (2 * nn + nn ^ 2) * (‖a‖ * (‖v‖ ^ 2 + θ)) := by
  have n0 : (0 : ℝ) ≤ nn := Nat.cast_nonneg _
  have a0 := norm_nonneg a
  have v0 := norm_nonneg v
  have h1 : |θ * ⟪(u : E), a⟫| ≤ θ * ‖a‖ := by
    rw [abs_mul, abs_of_nonneg h0]; exact mul_le_mul_of_nonneg_left (in_le a u) h0
  have h2 : |⟪(u : E), a⟫ * pp v u| ≤ ‖a‖ * ‖v‖ ^ 2 := by
    rw [abs_mul]; exact mul_le_mul (in_le a u) (pp_le v u) (abs_nonneg _) a0
  have h3 : |⟪(u : E), v⟫ * xx a v u| ≤ 2 * (‖a‖ * ‖v‖ ^ 2) := by
    rw [abs_mul]
    calc _ ≤ ‖v‖ * (2 * (‖a‖ * ‖v‖)) := mul_le_mul (in_le v u) (xx_le a v u) (abs_nonneg _) v0
      _ = _ := by ring
  have e : c4 θ a v u = nn * (-(θ * ⟪(u : E), a⟫) + (⟪(u : E), a⟫ * pp v u) / 12 + 5 / 12 * (⟪(u : E), v⟫ * xx a v u)) +
      nn ^ 2 / 2 * (⟪(u : E), v⟫ * xx a v u) := by rw [c4]; ring
  have k1 : |-(θ * ⟪(u : E), a⟫) + (⟪(u : E), a⟫ * pp v u) / 12 + 5 / 12 * (⟪(u : E), v⟫ * xx a v u)| ≤
      2 * (‖a‖ * (‖v‖ ^ 2 + θ)) := by
    have : 0 ≤ ‖a‖ * ‖v‖ ^ 2 := by positivity
    have : 0 ≤ θ * ‖a‖ := by positivity
    rw [abs_le] at *
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  have k2 : |⟪(u : E), v⟫ * xx a v u| ≤ 2 * (‖a‖ * (‖v‖ ^ 2 + θ)) := by
    have : 0 ≤ ‖a‖ * θ := by positivity
    linarith
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg n0, abs_of_nonneg (by positivity : (0 : ℝ) ≤ nn ^ 2 / 2)]
  have := mul_le_mul_of_nonneg_left k1 n0
  have := mul_le_mul_of_nonneg_left k2 (by positivity : (0 : ℝ) ≤ nn ^ 2 / 2)
  linarith

theorem Jt_le (w : E) (u : Dir E) : Jt w u ≤ exp (nn * ‖w‖) := by
  rw [Jt_dir, jac]
  have := (abs_le.mp (abs_log_ZK w u)).1
  have n0 : (0 : ℝ) ≤ nn := Nat.cast_nonneg _
  exact exp_le_exp.mpr (by nlinarith)

theorem Jt_pos' (w : E) (u : Dir E) : 0 < Jt w u := by rw [Jt_dir]; exact jac_pos w u

theorem Psi_pos (θ : ℝ) (a v : E) (u : Dir E) : 0 < Psi θ a v u := mul_pos (Jt_pos' _ u) (exp_pos _)

theorem Psi_le {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (a v : E) (u : Dir E) : Psi θ a v u ≤ exp (2 * nn * (‖a‖ + ‖v‖)) := by
  have n0 : (0 : ℝ) ≤ nn := Nat.cast_nonneg _
  have h2 : ⟪a, (u : E) + Ut (a + v) u⟫ ≤ 2 * ‖a‖ := by
    refine (real_inner_le_norm _ _).trans ?_
    have : ‖(u : E) + Ut (a + v) u‖ ≤ 2 := by
      refine (norm_add_le _ _).trans ?_
      rw [Ut_dir, norm_dir, norm_dir]; norm_num
    nlinarith [norm_nonneg a]
  have h3 : nn / 2 * (1 - θ) * ⟪a, (u : E) + Ut (a + v) u⟫ ≤ nn * ‖a‖ := by
    calc _ ≤ nn / 2 * (1 - θ) * (2 * ‖a‖) := mul_le_mul_of_nonneg_left h2 (by nlinarith)
      _ ≤ _ := by nlinarith [mul_nonneg n0 (norm_nonneg a), mul_nonneg (mul_nonneg n0 (norm_nonneg a)) h0]
  calc Psi θ a v u ≤ exp (nn * ‖a + v‖) * exp (nn * ‖a‖) :=
        mul_le_mul (Jt_le _ u) (exp_le_exp.mpr h3) (exp_pos _).le (exp_pos _).le
    _ = exp (nn * ‖a + v‖ + nn * ‖a‖) := (exp_add _ _).symm
    _ ≤ _ := exp_le_exp.mpr (by nlinarith [norm_add_le a v, norm_nonneg v, mul_nonneg n0 (norm_nonneg v)])

/-- The symmetrized difference for all fields and all noise vectors. -/
theorem point : ∃ C, 0 ≤ C ∧ ∀ (a v : E) (u : Dir E) (θ : ℝ), 0 ≤ θ → θ ≤ 1 →
    |(Psi θ a v u - Jt v u) + (Psi θ a (-v) u - Jt (-v) u) - 2 * c4 θ a v u| ≤
      C * (‖a‖ + ‖v‖ ^ 2 + θ) ^ 3 * exp (2 * nn * (‖a‖ + ‖v‖)) := by
  obtain ⟨C, C0, hC⟩ := scaled (E := E)
  have n0 : (0 : ℝ) ≤ nn := Nat.cast_nonneg _
  refine ⟨C + (4 + 4 * nn + 2 * nn ^ 2), by positivity, fun a v u θ h0 h1 => ?_⟩
  set r := ‖a‖ + ‖v‖ ^ 2 + θ with hr
  have a0 := norm_nonneg a
  have v0 := norm_nonneg v
  have r0 : 0 ≤ r := by positivity
  have X1 : 1 ≤ exp (2 * nn * (‖a‖ + ‖v‖)) := one_le_exp (by positivity)
  rcases eq_or_lt_of_le r0 with r00 | rpos
  · have ha : a = 0 := by rw [← norm_eq_zero]; nlinarith [sq_nonneg ‖v‖]
    have hv : v = 0 := by rw [← norm_eq_zero, ← sq_eq_zero_iff]; nlinarith [sq_nonneg ‖v‖]
    have ht : θ = 0 := by nlinarith [sq_nonneg ‖v‖]
    rw [← r00, ha, hv, ht]; simp [Psi_zero, c4]
  rcases le_or_gt r 1 with h | h
  · have s0 : 0 < √r := sqrt_pos.mpr rpos
    have s1 : √r ≤ 1 := sqrt_le_one.mpr h
    have ss : √r ^ 2 = r := sq_sqrt r0
    have hb : ‖r⁻¹ • a‖ ≤ 1 := by
      rw [norm_smul, norm_inv, norm_eq_abs, abs_of_pos rpos, inv_mul_le_one₀ rpos]; nlinarith [sq_nonneg ‖v‖]
    have hv : ‖(√r)⁻¹ • v‖ ≤ 1 := by
      rw [norm_smul, norm_inv, norm_eq_abs, abs_of_pos s0, inv_mul_le_one₀ s0]
      exact le_sqrt_of_sq_le (by linarith)
    have he : |θ / r| ≤ 1 := by
      rw [abs_of_nonneg (by positivity), div_le_one rpos]; nlinarith [sq_nonneg ‖v‖]
    have := hC (r⁻¹ • a) ((√r)⁻¹ • v) u (θ / r) (√r) hb hv he (by rwa [abs_of_pos s0])
    have e1 : √r ^ 2 • r⁻¹ • a = a := by rw [ss, smul_smul, mul_inv_cancel₀ rpos.ne', one_smul]
    have e2 : √r • (√r)⁻¹ • v = v := by rw [smul_smul, mul_inv_cancel₀ s0.ne', one_smul]
    have e3 : √r ^ 2 * (θ / r) = θ := by rw [ss]; field_simp
    have e4 : (-√r) • (√r)⁻¹ • v = -v := by rw [neg_smul, e2]
    have e5 := c4_scale (r⁻¹ • a) ((√r)⁻¹ • v) (u : E) (θ / r) (√r)
    rw [e1, e2, e3] at e5
    rw [mul_assoc, ← e5] at this
    simp only [Ge, Fs, neg_sq, e1, e2, e3, e4] at this
    refine this.trans ?_
    have e6 : |√r| ^ 6 = r ^ 3 := by rw [abs_of_pos s0, show (6 : ℕ) = 2 * 3 from rfl, pow_mul, ss]
    rw [e6]
    calc C * r ^ 3 = C * r ^ 3 * 1 := (mul_one _).symm
      _ ≤ (C + (4 + 4 * nn + 2 * nn ^ 2)) * r ^ 3 * exp (2 * nn * (‖a‖ + ‖v‖)) := by gcongr; nlinarith [sq_nonneg nn]
  · set X := exp (2 * nn * (‖a‖ + ‖v‖)) with hX
    have b1 := Psi_le h0 h1 a v u
    have b2 := Psi_le h0 h1 a (-v) u
    have p1 := Psi_pos θ a v u
    have p2 := Psi_pos θ a (-v) u
    have hJ : ∀ w : E, ‖w‖ = ‖v‖ → Jt w u ≤ X := fun w hw =>
        (Jt_le w u).trans (exp_le_exp.mpr (by rw [hw]; nlinarith [mul_nonneg n0 a0, mul_nonneg n0 v0]))
    have b3 := hJ v rfl
    have b4 := hJ (-v) (norm_neg v)
    have p3 := Jt_pos' v u
    have p4 := Jt_pos' (-v) u
    rw [norm_neg] at b2
    have b5 := c4_le θ h0 a v u
    have b6 : ‖a‖ * (‖v‖ ^ 2 + θ) ≤ r ^ 3 := by
      have : ‖a‖ * (‖v‖ ^ 2 + θ) ≤ r * r := by
        have : 0 ≤ ‖v‖ ^ 2 + θ := by positivity
        exact mul_le_mul (by nlinarith) (by nlinarith) this r0
      nlinarith
    have b7 : |c4 θ a v u| ≤ (2 * nn + nn ^ 2) * r ^ 3 := b5.trans (mul_le_mul_of_nonneg_left b6 (by positivity))
    have r1 : 1 ≤ r ^ 3 := one_le_pow₀ h.le
    have k0 : 0 ≤ (2 * nn + nn ^ 2) * r ^ 3 := by positivity
    have k1 : (2 * nn + nn ^ 2) * r ^ 3 ≤ (2 * nn + nn ^ 2) * r ^ 3 * X := le_mul_of_one_le_right k0 X1
    have k2 : X ≤ r ^ 3 * X := le_mul_of_one_le_left (by linarith) r1
    have k3 : 0 ≤ C * r ^ 3 * X := by positivity
    have e : (C + (4 + 4 * nn + 2 * nn ^ 2)) * r ^ 3 * X = C * r ^ 3 * X + 4 * (r ^ 3 * X) + 2 *
        ((2 * nn + nn ^ 2) * r ^ 3 * X) := by
      ring
    rw [e]
    rw [abs_le] at b7 ⊢
    constructor <;> linarith [b7.1, b7.2]

variable [MeasurableSpace E] [BorelSpace E]

theorem mean_c4 [Nontrivial E] (τ : ℝ) (a : E) (u : Dir E) :
    HasMean (fun ζ : E => c4 (nn * τ ^ 2 / 12) a (τ • ζ) u) 0 := by
  have h1 : HasMean (fun ζ : E => pp ζ u) nn := by
    refine ((m_norm (E := E)).sub (m_pair (u : E) (u : E))).congr (fun ζ => by rw [pp]; ring) ?_
    rw [dim_eq, uu]; ring
  have h2 : HasMean (fun ζ : E => ⟪(u : E), ζ⟫ * xx a ζ u) 0 := by
    refine ((m_pair (u : E) a).sub ((m_pair (u : E) (u : E)).mul ⟪(u : E), a⟫)).congr (fun ζ => by rw [xx]; ring) ?_
    rw [uu]; ring
  have hc : HasMean (fun _ : E => (1 : ℝ)) 1 := ⟨integrable_const _, by simp⟩
  refine (((hc.mul (-(nn * (nn * τ ^ 2 / 12) * ⟪(u : E), a⟫))).add (h1.mul (nn * ⟪(u : E), a⟫ * τ ^ 2 / 12))).add
    (h2.mul (τ ^ 2 * (nn * 5 / 12 + nn ^ 2 / 2)))).congr (fun ζ => ?_) (by ring)
  simp only [c4, xx, pp, real_inner_smul_right, norm_smul, mul_pow, norm_eq_abs, sq_abs]
  ring

theorem meas_Jt (u : Dir E) : Measurable fun w : E => Jt w u :=
  (cd_Jt (k := 0) contDiff_id contDiff_const).continuous.measurable

theorem meas_Psi (θ : ℝ) (a : E) (u : Dir E) : Measurable fun w : E => Psi θ a w u := by
  have h1 : ContDiff ℝ 0 fun w : E => a + w := by fun_prop
  have h2 := cd_Jt h1 (contDiff_const (c := (u : E)))
  have h3 := cd_Ut h1 (contDiff_const (c := (u : E)))
  have h4 : Continuous fun w : E => exp (nn / 2 * (1 - θ) * ⟪a, (u : E) + Ut (a + w) u⟫) := by
    have := h3.continuous
    fun_prop
  exact (h2.continuous.mul h4).measurable

/-- An exponential bound gives integrability against the Gaussian law. -/
theorem int_exp {f : E → ℝ} (mf : Measurable f) {A c : ℝ} (h : ∀ ζ, |f ζ| ≤ A * exp (c * ‖ζ‖)) :
    Integrable f (stdGaussian E) := by
  have h1 := (integrable_weight (E := E) 0 c).const_mul A
  refine h1.mono' mf.aestronglyMeasurable (Eventually.of_forall fun ζ => ?_)
  rw [norm_eq_abs]; simpa using h ζ

theorem int_Jt {τ : ℝ} (t0 : 0 ≤ τ) (u : Dir E) : Integrable (fun ζ : E => Jt (τ • ζ) u) (stdGaussian E) := by
  refine int_exp ((meas_Jt u).comp (measurable_const_smul τ)) (A := 1) (c := nn * τ) fun ζ => ?_
  rw [abs_of_pos (Jt_pos' _ u), one_mul]
  refine (Jt_le _ u).trans (le_of_eq ?_)
  rw [norm_smul, norm_eq_abs, abs_of_nonneg t0, mul_assoc]

theorem int_Psi {τ θ : ℝ} (t0 : 0 ≤ τ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (a : E) (u : Dir E) :
    Integrable (fun ζ : E => Psi θ a (τ • ζ) u) (stdGaussian E) := by
  refine int_exp ((meas_Psi θ a u).comp (measurable_const_smul τ)) (A := exp (2 * nn * ‖a‖)) (c := 2 * nn * τ) fun ζ => ?_
  rw [abs_of_pos (Psi_pos _ _ _ u)]
  refine (Psi_le h0 h1 a _ u).trans (le_of_eq ?_)
  rw [← exp_add, norm_smul, norm_eq_abs, abs_of_nonneg t0]; ring_nf

theorem mean_Jt [Nontrivial E] {τ : ℝ} (t0 : 0 ≤ τ) (u : Dir E) : ∫ ζ : E, Jt (τ • ζ) u ∂stdGaussian E = 1 := by
  have h := mean_one (E := E) τ u
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ζ => (Jt_pos' _ u).le)
    (int_Jt t0 u).aestronglyMeasurable]
  simp only [Jt_dir]
  rw [h]; simp

/-- **The defect of one kick.** -/
theorem defect [Nontrivial E] : ∃ C, 0 ≤ C ∧ ∀ (a : E) (u : Dir E) (τ : ℝ), 0 ≤ τ → τ ≤ 1 → nn * τ ^ 2 / 12 ≤ 1 →
    |∫ ζ, Psi (nn * τ ^ 2 / 12) a (τ • ζ) u ∂stdGaussian E - 1| ≤ C * (‖a‖ ^ 3 + τ ^ 6) * exp (2 * nn * ‖a‖) := by
  obtain ⟨C, C0, hC⟩ := point (E := E)
  have n0 : (0 : ℝ) ≤ nn := Nat.cast_nonneg _
  set M := ∫ ζ : E, (1 + ‖ζ‖) ^ 6 * exp (2 * nn * ‖ζ‖) ∂stdGaussian E with hM
  have M0 : 0 ≤ M := integral_nonneg fun ζ => by positivity
  refine ⟨1 / 2 * (C * (4 * (1 + nn) ^ 3)) * M, by positivity, fun a u τ t0 t1 h1 => ?_⟩
  set θ := nn * τ ^ 2 / 12 with hθ
  have h0 : 0 ≤ θ := by positivity
  have i1 := int_Psi t0 h0 h1 a u
  have i2 := int_Jt t0 u
  set f : E → ℝ := fun ζ => Psi θ a (τ • ζ) u - Jt (τ • ζ) u with hf
  have if1 : Integrable f (stdGaussian E) := i1.sub i2
  have if2 : Integrable (fun ζ => f (-ζ)) (stdGaussian E) := by
    have := if1
    rw [← map_neg (E := E)] at this
    exact this.comp_measurable measurable_neg
  have hc := mean_c4 τ a u
  have key : ∫ ζ, Psi θ a (τ • ζ) u ∂stdGaussian E - 1 =
      1 / 2 * ∫ ζ, (f ζ + f (-ζ) - 2 * c4 θ a (τ • ζ) u) ∂stdGaussian E := by
    have e1 : ∫ ζ, (f ζ + f (-ζ) - 2 * c4 θ a (τ • ζ) u) ∂stdGaussian E =
        ∫ ζ, (f ζ + f (-ζ)) ∂stdGaussian E - ∫ ζ, 2 * c4 θ a (τ • ζ) u ∂stdGaussian E :=
      integral_sub (if1.add if2) (hc.int.const_mul 2)
    have e2 : ∫ ζ, (f ζ + f (-ζ)) ∂stdGaussian E = ∫ ζ, f ζ ∂stdGaussian E + ∫ ζ, f (-ζ) ∂stdGaussian E :=
      integral_add if1 if2
    have e3 : ∫ ζ, 2 * c4 θ a (τ • ζ) u ∂stdGaussian E = 0 := by rw [integral_const_mul, hc.eq, mul_zero]
    have e4 : ∫ ζ, f ζ ∂stdGaussian E = ∫ ζ, Psi θ a (τ • ζ) u ∂stdGaussian E - 1 := by
      rw [← mean_Jt t0 u]; exact integral_sub i1 i2
    rw [e1, e2, e3, AvgGauss.integral_neg f, e4]
    ring
  rw [key, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hb : ∀ ζ : E, |f ζ + f (-ζ) - 2 * c4 θ a (τ • ζ) u| ≤
      C * (4 * (1 + nn) ^ 3) * ((‖a‖ ^ 3 + τ ^ 6) * exp (2 * nn * ‖a‖)) * ((1 + ‖ζ‖) ^ 6 * exp (2 * nn * ‖ζ‖)) := by
    intro ζ
    have h := hC a (τ • ζ) u θ h0 h1
    rw [← smul_neg] at h
    refine h.trans ?_
    have z0 := norm_nonneg ζ
    have a0 := norm_nonneg a
    have hn : ‖τ • ζ‖ = τ * ‖ζ‖ := by rw [norm_smul, norm_eq_abs, abs_of_nonneg t0]
    rw [hn]
    have k1 : ‖a‖ + (τ * ‖ζ‖) ^ 2 + θ ≤ ‖a‖ + (1 + nn) * (τ ^ 2 * (1 + ‖ζ‖) ^ 2) := by
      have e1 : (τ * ‖ζ‖) ^ 2 ≤ τ ^ 2 * (1 + ‖ζ‖) ^ 2 := by
        rw [mul_pow]; gcongr; linarith
      have e2 : θ ≤ nn * (τ ^ 2 * (1 + ‖ζ‖) ^ 2) := by
        have : τ ^ 2 * 1 ≤ τ ^ 2 * (1 + ‖ζ‖) ^ 2 := by gcongr; nlinarith
        have : nn * (τ ^ 2 * 1) ≤ nn * (τ ^ 2 * (1 + ‖ζ‖) ^ 2) := by gcongr
        have : 0 ≤ nn * τ ^ 2 := by positivity
        rw [hθ]; linarith
      linarith
    have k2 : ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → (p + q) ^ 3 ≤ 4 * (p ^ 3 + q ^ 3) := by
      intro p q hp hq; nlinarith [mul_nonneg (add_nonneg hp hq) (sq_nonneg (p - q))]
    have k3 : (‖a‖ + (τ * ‖ζ‖) ^ 2 + θ) ^ 3 ≤ 4 * (1 + nn) ^ 3 * ((‖a‖ ^ 3 + τ ^ 6) * (1 + ‖ζ‖) ^ 6) := by
      refine (pow_le_pow_left₀ (by positivity) k1 3).trans ((k2 _ _ a0 (by positivity)).trans ?_)
      have e1 : ((1 + nn) * (τ ^ 2 * (1 + ‖ζ‖) ^ 2)) ^ 3 = (1 + nn) ^ 3 * (τ ^ 6 * (1 + ‖ζ‖) ^ 6) := by ring
      have e2 : ‖a‖ ^ 3 ≤ (1 + nn) ^ 3 * (‖a‖ ^ 3 * (1 + ‖ζ‖) ^ 6) := by
        have o1 : (1 : ℝ) ≤ (1 + nn) ^ 3 := one_le_pow₀ (by linarith)
        have o2 : (1 : ℝ) ≤ (1 + ‖ζ‖) ^ 6 := one_le_pow₀ (by linarith)
        calc ‖a‖ ^ 3 ≤ ‖a‖ ^ 3 * (1 + ‖ζ‖) ^ 6 := le_mul_of_one_le_right (by positivity) o2
          _ ≤ _ := le_mul_of_one_le_left (by positivity) o1
      rw [e1]; linarith
    have k4 : exp (2 * nn * (‖a‖ + τ * ‖ζ‖)) ≤ exp (2 * nn * ‖a‖) * exp (2 * nn * ‖ζ‖) := by
      rw [← exp_add]
      refine exp_le_exp.mpr ?_
      have : τ * ‖ζ‖ ≤ ‖ζ‖ := mul_le_of_le_one_left z0 t1
      nlinarith
    calc C * (‖a‖ + (τ * ‖ζ‖) ^ 2 + θ) ^ 3 * exp (2 * nn * (‖a‖ + τ * ‖ζ‖)) ≤
          C * (4 * (1 + nn) ^ 3 * ((‖a‖ ^ 3 + τ ^ 6) * (1 + ‖ζ‖) ^ 6)) * (exp (2 * nn * ‖a‖) * exp (2 * nn * ‖ζ‖)) := by
          gcongr
      _ = _ := by ring
  have hi := (integrable_weight (E := E) 6 (2 * nn)).const_mul
    (C * (4 * (1 + nn) ^ 3) * ((‖a‖ ^ 3 + τ ^ 6) * exp (2 * nn * ‖a‖)))
  have := norm_integral_le_of_norm_le hi (Eventually.of_forall fun ζ => by rw [norm_eq_abs]; exact hb ζ)
  rw [norm_eq_abs, integral_const_mul] at this
  calc _ ≤ 1 / 2 * (C * (4 * (1 + nn) ^ 3) * ((‖a‖ ^ 3 + τ ^ 6) * exp (2 * nn * ‖a‖)) * M) := by gcongr
    _ = _ := by ring

end RTS.FinDDefect
