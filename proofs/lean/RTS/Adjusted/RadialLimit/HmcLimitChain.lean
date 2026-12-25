import RTS.Adjusted.RadialLimit.AdjustedLimitConvergence
import RTS.Dynamics.GaussianEnergy.HmcEnergyLimit

/-!
# The limit chain of adjusted HMC (paper: `res:radial-chain`)

`hmcK ℓ ϑ n` is one iteration of adjusted HMC on `N(0, I_D)`, `D = n + 1`, with a full refresh, seen in the position: the
momentum is standard Gaussian, `K = ⌊ϑ/h + 1/2⌋` DKD steps with `h = ℓ D^{-1/4}` lead to `(x_K, p_K)`, and `x_K` is accepted
with probability `min {1, e^{-W}}`, `W = H(x_K, p_K) - H(x, p)`. `rad_end` and `W_exact` are identities in every dimension.
As `D → ∞` the pairs `((|x|² - D)/√(2D), x_0)` along the chain converge in law to the limit chain `limK` with
`κ = √2 ℓ²/8`, `r = cos² ϑ` and the rotation by `ϑ` (`hmc_chain`).
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.LargeHmcChain

open Sampler GaussianStart LargeNoise LargeLimitChain LargeFeller ReversibleChain LargeRadialChain LargeRadialLimit
open HMCLimit (chi om hn Kn ang)

/-! ### The trajectory -/

/-- The kick field `-∇ L0`. -/
def fld {E : Type*} [Neg E] : Unit → E → E := fun _ x => -x

/-- The sub-moves: `K = ⌊ϑ/h + 1/2⌋` DKD steps of size `h = ℓ D^{-1/4}`, `D = n + 1`. -/
noncomputable def mvh (ℓ ϑ : ℝ) (n : ℕ) : List (Sub × Unit) := moves (DKD (hn ℓ (n + 1))) fun _ : Fin (Kn ℓ ϑ (n + 1)) => ()

/-- The end `(x_K, p_K)` of the trajectory. -/
noncomputable def trh (ℓ ϑ : ℝ) (n : ℕ) : Sp n × Sp n → Sp n × Sp n := runW (hact fld) (mvh ℓ ϑ n)

/-- The energy error `H(x_K, p_K) - H(x, p)`. -/
noncomputable def Wh (ℓ ϑ : ℝ) (n : ℕ) (z : Sp n × Sp n) : ℝ := ham L0 (trh ℓ ϑ n z) - ham L0 z

theorem measurable_trh (ℓ ϑ : ℝ) (n : ℕ) : Measurable (trh ℓ ϑ n) := by
  have hg : Measurable fun p : Sp n × Unit => fld p.2 p.1 := by unfold fld; fun_prop
  exact (measurable_word' (hmc_elem hg (measurable_L0 (E := Sp n))) (mvh ℓ ϑ n)).1

theorem measurable_Wh (ℓ ϑ : ℝ) (n : ℕ) : Measurable (Wh ℓ ϑ n) := by
  have h := measurable_ham (measurable_L0 (E := Sp n))
  exact (h.comp (measurable_trh ℓ ϑ n)).sub h

section verlet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- One DKD step. -/
noncomputable def vstep (h : ℝ) (z : E × E) : E × E := runW (hact fld) ((DKD h).map fun m => (m, ())) z

theorem runW_iter (h : ℝ) (K : ℕ) (z : E × E) : runW (hact fld) (moves (DKD h) fun _ : Fin K => ()) z = (vstep h)^[K] z := by
  induction K generalizing z with
  | zero => simp [moves, runW]
  | succ K ih =>
    have e : moves (DKD h) (fun _ : Fin (K + 1) => ()) =
        ((DKD h).map fun m => (m, ())) ++ moves (DKD h) fun _ : Fin K => () := by
      simp [moves, List.ofFn_succ]
    rw [e, runW_append, ih, Function.iterate_succ_apply]; rfl

end verlet

/-- The end of the trajectory is a linear map of the start: with `χ = (1 - h²/4)^{1/2}` and the angle `θ = K ω`,
`x_K = cos θ x + χ sin θ p` and `p_K = cos θ p - (sin θ/χ) x`. -/
theorem trh_eq {ℓ : ℝ} (ϑ : ℝ) (n : ℕ) (h0 : 0 < hn ℓ (n + 1)) (h2 : hn ℓ (n + 1) < 2) (z : Sp n × Sp n) :
    trh ℓ ϑ n z = (cos (ang ℓ ϑ (n + 1)) • z.1 + (chi (hn ℓ (n + 1)) * sin (ang ℓ ϑ (n + 1))) • z.2,
      cos (ang ℓ ϑ (n + 1)) • z.2 - (sin (ang ℓ ϑ (n + 1)) / chi (hn ℓ (n + 1))) • z.1) := by
  have semi : ∀ i, Function.Semiconj (fun z : Sp n × Sp n => (z.1 i, z.2 i)) (vstep (hn ℓ (n + 1)))
      (HMCLimit.verlet (hn ℓ (n + 1))) := fun i z => by
    simp only [vstep, DKD, List.map, runW, hact, fld, HMCLimit.verlet, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply,
        smul_eq_mul]
    refine Prod.ext ?_ ?_ <;> simp only <;> ring
  rw [trh, mvh, runW_iter]
  have h := fun i => ((semi i).iterate_right (Kn ℓ ϑ (n + 1))).eq z
  simp only [HMCLimit.verlet_iterate h0 h2] at h
  refine Prod.ext ?_ ?_
  · ext i
    have := congrArg Prod.fst (h i)
    simpa [ang] using this
  · ext i
    have := congrArg Prod.snd (h i)
    simpa [ang] using this

/-! ### The two exact identities -/

/-- `κ = √2 ℓ²/8`. -/
noncomputable def kaph (ℓ : ℝ) : ℝ := √2 * ℓ ^ 2 / 8

theorem norm_comb {n : ℕ} (a b : ℝ) (x p : Sp n) :
    ‖a • x + b • p‖ ^ 2 = a ^ 2 * ‖x‖ ^ 2 + 2 * a * b * ⟪x, p⟫ + b ^ 2 * ‖p‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right, mul_pow, mul_pow, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs]
  simp only [conj_trivial]; ring

theorem norm_rad (n : ℕ) (x : Sp n) : ‖x‖ ^ 2 = ((n : ℝ) + 1) + √(2 * ((n : ℝ) + 1)) * rad n x := by
  have : √(2 * ((n : ℝ) + 1)) ≠ 0 := (sqrt_pos.mpr (by positivity)).ne'
  rw [rad, mul_div_cancel₀ _ this]; ring

section exact

variable {ℓ : ℝ} (ϑ : ℝ) (n : ℕ) (h0 : 0 < hn ℓ (n + 1)) (h2 : hn ℓ (n + 1) < 2) (x p : Sp n)
include h0 h2

/-- The radial coordinate of the end point, in every dimension. -/
theorem rad_end : rad n (trh ℓ ϑ n (x, p)).1 = cos (ang ℓ ϑ (n + 1)) ^ 2 * rad n x +
    √2 * cos (ang ℓ ϑ (n + 1)) * sin (ang ℓ ϑ (n + 1)) * chi (hn ℓ (n + 1)) * (⟪x, p⟫ / √((n : ℝ) + 1)) +
    sin (ang ℓ ϑ (n + 1)) ^ 2 * chi (hn ℓ (n + 1)) ^ 2 * rad n p - kaph ℓ * sin (ang ℓ ϑ (n + 1)) ^ 2 := by
  have p0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have sD := sq_sqrt p0.le
  have sD0 := (sqrt_pos.mpr p0).ne'
  have s2 := sq_sqrt (two_pos : (0 : ℝ) < 2).le
  have s20 := (sqrt_pos.mpr (two_pos : (0 : ℝ) < 2)).ne'
  have t := sin_sq_add_cos_sq (ang ℓ ϑ (n + 1))
  have hh : hn ℓ (n + 1) ^ 2 * √((n : ℝ) + 1) = ℓ ^ 2 := by
    rw [HMCLimit.hn_sq]; push_cast; rw [inv_mul_cancel_right₀ sD0]
  have c := HMCLimit.chi_sq h0 h2
  rw [rad, trh_eq ϑ n h0 h2]
  simp only
  rw [norm_comb, norm_rad n x, norm_rad n p, sqrt_mul two_pos.le, kaph]
  generalize √((n : ℝ) + 1) = d at *
  generalize √(2 : ℝ) = q at *
  generalize cos (ang ℓ ϑ (n + 1)) = C at *
  generalize sin (ang ℓ ϑ (n + 1)) = s at *
  generalize chi (hn ℓ (n + 1)) = χ at *
  generalize hn ℓ (n + 1) = h at *
  rw [← sD, ← hh]
  field_simp
  linear_combination (-(8 * C * χ * s * ⟪x, p⟫) + d ^ 2 * s ^ 2 * h ^ 2) * s2 + 8 * d ^ 2 * s ^ 2 * c + 8 * d ^ 2 * t

/-- The energy error, in every dimension. -/
theorem W_exact : Wh ℓ ϑ n (x, p) = kaph ℓ * (kaph ℓ * sin (ang ℓ ϑ (n + 1)) ^ 2 / chi (hn ℓ (n + 1)) ^ 2 +
    sin (ang ℓ ϑ (n + 1)) ^ 2 * (rad n x / chi (hn ℓ (n + 1)) ^ 2 - rad n p) -
    √2 * cos (ang ℓ ϑ (n + 1)) * sin (ang ℓ ϑ (n + 1)) / chi (hn ℓ (n + 1)) * (⟪x, p⟫ / √((n : ℝ) + 1))) := by
  have p0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have sD := sq_sqrt p0.le
  have sD0 := (sqrt_pos.mpr p0).ne'
  have s2 := sq_sqrt (two_pos : (0 : ℝ) < 2).le
  have s20 := (sqrt_pos.mpr (two_pos : (0 : ℝ) < 2)).ne'
  have t := sin_sq_add_cos_sq (ang ℓ ϑ (n + 1))
  have hh : hn ℓ (n + 1) ^ 2 * √((n : ℝ) + 1) = ℓ ^ 2 := by
    rw [HMCLimit.hn_sq]; push_cast; rw [inv_mul_cancel_right₀ sD0]
  have c := HMCLimit.chi_sq h0 h2
  have c0 := (HMCLimit.chi_pos h0 h2).ne'
  have e : ∀ a b : ℝ, a • p - b • x = (-b) • x + a • p := fun a b => by rw [neg_smul]; abel
  rw [Wh, ham, ham, trh_eq ϑ n h0 h2]
  simp only [L0]
  rw [e, norm_comb, norm_comb, norm_rad n x, norm_rad n p, sqrt_mul two_pos.le, kaph]
  generalize √((n : ℝ) + 1) = d at *
  generalize √(2 : ℝ) = q at *
  generalize cos (ang ℓ ϑ (n + 1)) = C at *
  generalize sin (ang ℓ ϑ (n + 1)) = s at *
  generalize chi (hn ℓ (n + 1)) = χ at *
  generalize hn ℓ (n + 1) = h at *
  rw [← sD, ← hh]
  field_simp
  linear_combination (16 * χ * C * s * ⟪x, p⟫ * h ^ 2 - 2 * d ^ 2 * s ^ 2 * h ^ 4) * s2 +
    (128 * χ * C * s * ⟪x, p⟫ - 64 * d * q * rad n x * s ^ 2 + 64 * χ ^ 2 * d * q * rad n p * s ^ 2 +
      64 * d ^ 2 * s ^ 2 * (χ ^ 2 - 1 - h ^ 2 / 4)) * c +
    (64 * d * q * rad n x * χ ^ 2 + 64 * χ ^ 2 * d * q * rad n p + 128 * χ ^ 2 * d ^ 2) * t

end exact

/-! ### The limit of one trajectory -/

section det

variable {n : ℕ → ℕ} {x p : ∀ i, Sp (n i)}

/-- Along starts with `((|x|² - D)/√(2D), x_0) → s` and momenta with `(x·p/√D, p_0, (|p|² - D)/√(2D)) → v` the energy error
and the end converge. -/
theorem det {ℓ ϑ : ℝ} (hℓ : 0 < ℓ) (hϑ : 0 < ϑ) (hn' : Tendsto n atTop atTop) {s : R2} {v : R3}
    (hx : Tendsto (fun i => pr (n i) (x i)) atTop (𝓝 s)) (hp : Tendsto (fun i => tri (n i) (x i) (p i)) atTop (𝓝 v)) {r' : ℝ}
    (hr' : r' = -kaph ℓ + (s 0 + kaph ℓ) * cos ϑ ^ 2 + (√2 * sin ϑ * cos ϑ * v 0 + sin ϑ ^ 2 * v 2)) :
    Tendsto (fun i => Wh ℓ ϑ (n i) (x i, p i)) atTop (𝓝 (kaph ℓ * (s 0 - r'))) ∧
      Tendsto (fun i => pr (n i) (trh ℓ ϑ (n i) (x i, p i)).1) atTop (𝓝 !₂[r', cos ϑ * s 1 + sin ϑ * v 1]) := by
  have c0 : Tendsto (fun i => rad (n i) (x i)) atTop (𝓝 (s 0)) :=
    ((by fun_prop : Continuous fun v : R2 => v 0).tendsto s).comp hx
  have c1 : Tendsto (fun i => x i 0) atTop (𝓝 (s 1)) := ((by fun_prop : Continuous fun v : R2 => v 1).tendsto s).comp hx
  have g0 : Tendsto (fun i => ⟪x i, p i⟫ / √((n i : ℝ) + 1)) atTop (𝓝 (v 0)) :=
    ((by fun_prop : Continuous fun v : R3 => v 0).tendsto v).comp hp
  have g1 : Tendsto (fun i => p i 0) atTop (𝓝 (v 1)) := ((by fun_prop : Continuous fun v : R3 => v 1).tendsto v).comp hp
  have g2 : Tendsto (fun i => rad (n i) (p i)) atTop (𝓝 (v 2)) :=
    ((by fun_prop : Continuous fun v : R3 => v 2).tendsto v).comp hp
  have n1 : Tendsto (fun i => n i + 1) atTop atTop := (tendsto_add_atTop_nat 1).comp hn'
  have hh : Tendsto (fun i => hn ℓ (n i + 1)) atTop (𝓝 0) := (HMCLimit.hn_tendsto ℓ).comp n1
  have aa : Tendsto (fun i => ang ℓ ϑ (n i + 1)) atTop (𝓝 ϑ) := (HMCLimit.ang_tendsto hℓ hϑ).comp n1
  have C := (continuous_cos.tendsto _).comp aa
  have T := (continuous_sin.tendsto _).comp aa
  have X : Tendsto (fun i => chi (hn ℓ (n i + 1))) atTop (𝓝 1) := by
    have cc : Continuous chi := by unfold chi; fun_prop
    have := (cc.tendsto 0).comp hh
    have e : chi 0 = 1 := by simp [chi]
    rwa [e] at this
  have pos : ∀ i, 0 < hn ℓ (n i + 1) := fun i => HMCLimit.hn_pos hℓ (Nat.succ_pos _)
  have lt2 : ∀ᶠ i in atTop, hn ℓ (n i + 1) < 2 := hh.eventually (gt_mem_nhds two_pos)
  simp only [Function.comp_def] at C T
  constructor
  · have h := (((T.pow 2).const_mul (kaph ℓ)).div (X.pow 2) (by norm_num)).add
      ((T.pow 2).mul ((c0.div (X.pow 2) (by norm_num)).sub g2)) |>.sub (((C.const_mul √2).mul T |>.div X one_ne_zero).mul g0)
    have e : kaph ℓ * (kaph ℓ * sin ϑ ^ 2 / 1 ^ 2 + sin ϑ ^ 2 * (s 0 / 1 ^ 2 - v 2) - √2 * cos ϑ * sin ϑ / 1 * v 0) =
        kaph ℓ * (s 0 - r') := by
      rw [hr']; linear_combination (kaph ℓ * (kaph ℓ + s 0)) * sin_sq_add_cos_sq ϑ
    have h' := h.const_mul (kaph ℓ)
    rw [e] at h'
    refine h'.congr' ?_
    filter_upwards [lt2] with i hi
    exact (W_exact ϑ (n i) (pos i) hi (x i) (p i)).symm
  · have a1 : Tendsto (fun i => rad (n i) (trh ℓ ϑ (n i) (x i, p i)).1) atTop (𝓝 r') := by
      have h := ((((C.pow 2).mul c0).add ((((C.const_mul √2).mul T).mul X).mul g0)).add
        (((T.pow 2).mul (X.pow 2)).mul g2)).sub ((T.pow 2).const_mul (kaph ℓ))
      have e : cos ϑ ^ 2 * s 0 + √2 * cos ϑ * sin ϑ * 1 * v 0 + sin ϑ ^ 2 * 1 ^ 2 * v 2 - kaph ℓ * sin ϑ ^ 2 = r' := by
        rw [hr']; linear_combination (-kaph ℓ) * sin_sq_add_cos_sq ϑ
      rw [e] at h
      refine h.congr' ?_
      filter_upwards [lt2] with i hi
      exact (rad_end ϑ (n i) (pos i) hi (x i) (p i)).symm
    have a2 : Tendsto (fun i => (trh ℓ ϑ (n i) (x i, p i)).1 0) atTop (𝓝 (cos ϑ * s 1 + sin ϑ * v 1)) := by
      have h := (C.mul c1).add ((X.mul T).mul g1)
      rw [one_mul] at h
      refine h.congr' ?_
      filter_upwards [lt2] with i hi
      rw [trh_eq ϑ (n i) (pos i) hi]
      simp
    have h : Tendsto (fun i => ![rad (n i) (trh ℓ ϑ (n i) (x i, p i)).1, (trh ℓ ϑ (n i) (x i, p i)).1 0]) atTop
        (𝓝 ![r', cos ϑ * s 1 + sin ϑ * v 1]) := by
      rw [tendsto_pi_nhds]
      intro j
      fin_cases j
      · exact a1
      · exact a2
    exact ((PiLp.continuous_toLp 2 _).tendsto _).comp h

end det

/-! ### The kernel of one iteration and its limit -/

/-- The acceptance probability. -/
noncomputable def acH (ℓ ϑ : ℝ) (n : ℕ) (z : Sp n × Sp n) : ℝ≥0∞ := ENNReal.ofReal (min 1 (exp (-Wh ℓ ϑ n z)))

theorem measurable_acH (ℓ ϑ : ℝ) (n : ℕ) : Measurable (acH ℓ ϑ n) := by
  have := measurable_Wh ℓ ϑ n
  unfold acH; fun_prop

theorem acH_le (ℓ ϑ : ℝ) (n : ℕ) (z : Sp n × Sp n) : acH ℓ ϑ n z ≤ 1 := by
  rw [acH, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (min_le_left _ _)

/-- The position at the end of the trajectory. -/
noncomputable def eh (ℓ ϑ : ℝ) (n : ℕ) (z : Sp n × Sp n) : Sp n := (trh ℓ ϑ n z).1

theorem measurable_eh (ℓ ϑ : ℝ) (n : ℕ) : Measurable (eh ℓ ϑ n) := measurable_fst.comp (measurable_trh ℓ ϑ n)

/-- One iteration of adjusted HMC with a full refresh of the momentum, as a kernel for the position. -/
noncomputable def hmcK (ℓ ϑ : ℝ) (n : ℕ) : Kernel (Sp n) (Sp n) :=
  ExactChain.draw (stdGaussian (Sp n)) (acH ℓ ϑ n) (eh ℓ ϑ n) Prod.fst (measurable_acH ℓ ϑ n) (measurable_eh ℓ ϑ n)
    measurable_fst

instance (ℓ ϑ : ℝ) (n : ℕ) : IsMarkovKernel (hmcK ℓ ϑ n) := ExactChain.markov_draw _ _ _ (acH_le ℓ ϑ n)

/-- One step of adjusted HMC converges to one step of the limit chain, with `κ = √2 ℓ²/8` and `r = cos² ϑ`. -/
theorem hmc_step {ℓ ϑ : ℝ} (hℓ : 0 < ℓ) (hϑ : 0 < ϑ) :
    StepLimit (fun n => pr n) (hmcK ℓ ϑ) (limK (kaph ℓ) (cos ϑ ^ 2) (cos ϑ) (sin ϑ)) := by
  have t := sin_sq_add_cos_sq ϑ
  have s2 := sq_sqrt (two_pos : (0 : ℝ) < 2).le
  -- the direction of the noise
  obtain ⟨α, β, hαβ, hα, hβ⟩ : ∃ α β : ℝ, α ^ 2 + β ^ 2 = 1 ∧ √(1 - (cos ϑ ^ 2) ^ 2) * α = √2 * sin ϑ * cos ϑ ∧
      √(1 - (cos ϑ ^ 2) ^ 2) * β = sin ϑ ^ 2 := by
    have e : 1 - (cos ϑ ^ 2) ^ 2 = (√2 * sin ϑ * cos ϑ) ^ 2 + (sin ϑ ^ 2) ^ 2 := by
      linear_combination (-(sin ϑ ^ 2 * cos ϑ ^ 2)) * s2 - (sin ϑ ^ 2 + cos ϑ ^ 2 + 1) * t
    rcases eq_or_ne (1 - (cos ϑ ^ 2) ^ 2) 0 with h | h
    · have h1 : sin ϑ ^ 2 = 0 := by nlinarith [sq_nonneg (√2 * sin ϑ * cos ϑ), sq_nonneg (sin ϑ ^ 2), h ▸ e]
      have h2 : sin ϑ = 0 := pow_eq_zero_iff two_ne_zero |>.mp h1
      exact ⟨1, 0, by norm_num, by simp [h, h2], by simp [h2]⟩
    · have pos : 0 < 1 - (cos ϑ ^ 2) ^ 2 := lt_of_le_of_ne (by rw [e]; positivity) (Ne.symm h)
      have q := sq_sqrt pos.le
      have q0 := (sqrt_pos.mpr pos).ne'
      refine ⟨√2 * sin ϑ * cos ϑ / √(1 - (cos ϑ ^ 2) ^ 2), sin ϑ ^ 2 / √(1 - (cos ϑ ^ 2) ^ 2), ?_,
        mul_div_cancel₀ _ q0, mul_div_cancel₀ _ q0⟩
      rw [div_pow, div_pow, ← add_div, ← e, q, div_self h]
  refine step_limit_of (τ := fun n g => g) (fun n => measurable_id) (fun n => Measure.map_id) (w := fun n => Wh ℓ ϑ n)
    (measurable_eh ℓ ϑ) (fun n p => rfl) (measurable_acH ℓ ϑ) hαβ fun n x g s v hn hx hg => ?_
  have hr : prop (kaph ℓ) (cos ϑ ^ 2) (cos ϑ) (sin ϑ) (s, (α * v 0 + β * v 2, v 1)) 0 =
      -kaph ℓ + (s 0 + kaph ℓ) * cos ϑ ^ 2 + (√2 * sin ϑ * cos ϑ * v 0 + sin ϑ ^ 2 * v 2) := by
    change p0 _ _ _ = _
    rw [p0]
    simp only
    linear_combination (v 0) * hα + (v 2) * hβ
  have := det hℓ hϑ hn hx hg hr
  exact ⟨this.1, this.2⟩

variable {Ω : ℕ → Type*} {m0 : ∀ n, MeasurableSpace (Ω n)} {Q : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (Q n)]
  {ℱ : ∀ n, Filtration ℕ (m0 n)} {ν : ∀ n, Measure (Sp n)} [∀ n, IsProbabilityMeasure (ν n)]
  {x : ∀ n, ℕ → Ω n → Sp n} {Ω' : Type*} {m' : MeasurableSpace Ω'} {Q' : Measure Ω'} [IsProbabilityMeasure Q']
  {ℱ' : Filtration ℕ m'} {μ : Measure R2} [IsProbabilityMeasure μ] {ζ : ℕ → Ω' → R2}

/-- **`res:radial-chain` for adjusted HMC.** Let `x⁽ᴰ⁾` be the positions of adjusted HMC on `N(0, I_D)` with a full refresh in
every iteration, `h = ℓ D^{-1/4}` and `K = ⌊ϑ/h + 1/2⌋`, from starts for which `((|x_0|² - D)/√(2D), (x_0)_0)` converges in law
to `μ`. Then for every `m` the vectors of the pairs `((|x_k|² - D)/√(2D), (x_k)_0)`, `k ≤ m`, converge in law to
`(ζ_0, …, ζ_m)`, where `ζ` is the chain from `μ` with the proposal `m' = -κ + (m + κ) cos² ϑ + (1 - cos⁴ ϑ)^{1/2} ξ`,
`y' = y cos ϑ + η sin ϑ`, `κ = √2 ℓ²/8`, and the acceptance probability `min {1, e^{κ(m' - m)}}`. -/
theorem hmc_chain {ℓ ϑ : ℝ} (hℓ : 0 < ℓ) (hϑ : 0 < ϑ) (C : ∀ n, Chain (Q n) (ℱ n) (hmcK ℓ ϑ n) (ν n) (x n))
    (C' : Chain Q' ℱ' (limK (kaph ℓ) (cos ϑ ^ 2) (cos ϑ) (sin ϑ)) μ ζ)
    (h0 : TendstoInDistribution (fun n => pr n) atTop (id : R2 → R2) ν μ) (m : ℕ) :
    TendstoInDistribution (fun n ω => WithLp.toLp 2 fun k : Fin (m + 1) => pr n (x n k ω)) atTop
      (fun ω => WithLp.toLp 2 fun k : Fin (m + 1) => ζ k ω) Q Q' :=
  fdd C C' measurable_pr (hmc_step hℓ hϑ) (limK_feller _ _ _ _) h0 m

/-- `hmcK` is the position part of one full refresh of the momentum followed by the adjusted chain of `thm:exactness` for HMC
with the same sub-moves. -/
theorem hmcK_adjusted (ℓ ϑ : ℝ) (n : ℕ) : ∃ (m : ℕ) (s : Fin m → Sub) (_ : ∀ i, s (Fin.rev i) = s i)
    (_ : MeasurePreserving (fun ω : Fin m → Unit => ω ∘ Fin.rev) (dirac fun _ => ()) (dirac fun _ => ())),
    (List.ofFn fun i => (s i, ())) = mvh ℓ ϑ n ∧ ∃ h : Paired (hrho (L0 : Sp n → ℝ)) (dirac fun _ : Fin m => ())
      (fun ω => runW (hact fld) (List.ofFn fun i => (s i, ω i))) pflip (fun ω => ω ∘ Fin.rev)
      (fun ω z => ham L0 (runW (hact fld) (List.ofFn fun i => (s i, ω i)) z) - ham L0 z),
      ∀ z, ((ExactChain.adjusted h ∘ₖ refr (stdGaussian (Sp n))) z).map Prod.fst = hmcK ℓ ϑ n z.1 := by
  obtain ⟨l, hl⟩ : ∃ l, l = mvh ℓ ϑ n := ⟨_, rfl⟩
  have rv : l.reverse = l := by
    have hT : (DKD (hn ℓ (n + 1))).reverse = DKD (hn ℓ (n + 1)) := rfl
    rw [hl, mvh, ← moves_rev hT]
  let s : Fin l.length → Sub := fun i => (l.get i).1
  have hs : ∀ i, s (Fin.rev i) = s i := fun i => by
    have a : (Fin.rev i).1 = l.length - 1 - i.1 := by rw [Fin.val_rev]; omega
    have h1 : i.1 < l.reverse.length := by rw [List.length_reverse]; exact i.2
    have b : l.reverse[i.1] = l[(Fin.rev i).1] := by rw [List.getElem_reverse]; simp only [a]
    have c : l.reverse[i.1] = l[i.1] := by simp only [rv]
    simp only [s, List.get_eq_getElem]
    rw [← b, c]
  have mr : Measurable fun ω : Fin l.length → Unit => ω ∘ Fin.rev :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply (Fin.rev i)
  have hω : MeasurePreserving (fun ω : Fin l.length → Unit => ω ∘ Fin.rev) (dirac fun _ => ()) (dirac fun _ => ()) :=
    ⟨mr, Measure.map_dirac' mr _⟩
  have e0 : (List.ofFn fun i => (s i, ())) = l := by
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp [s]
  have hg : Measurable fun p : Sp n × Unit => fld p.2 p.1 := by unfold fld; fun_prop
  have h : Paired (hrho (L0 : Sp n → ℝ)) (dirac fun _ : Fin l.length => ())
      (fun ω => runW (hact fld) (List.ofFn fun i => (s i, ω i))) pflip (fun ω => ω ∘ Fin.rev)
      (fun ω z => ham L0 (runW (hact fld) (List.ofFn fun i => (s i, ω i)) z) - ham L0 z) := hmc_paired hg measurable_L0 hs hω
  have e1 : ∀ p : Sp n × Sp n, acH ℓ ϑ n p =
      ENNReal.ofReal (min 1 (exp (-(ham L0 (runW (hact fld) (List.ofFn fun i => (s i, ())) p) - ham L0 p)))) := fun p => by
    rw [e0, hl]; rfl
  have e2 : ∀ p : Sp n × Sp n, eh ℓ ϑ n p = (runW (hact fld) (List.ofFn fun i => (s i, ())) p).1 := fun p => by rw [e0, hl]; rfl
  refine ⟨l.length, s, hs, hω, e0.trans hl, h, fun z => ?_⟩
  exact position_law h (fun z => rfl) (measurable_acH ℓ ϑ n) (measurable_eh ℓ ϑ n) e1 e2 z

end RTS.LargeHmcChain
