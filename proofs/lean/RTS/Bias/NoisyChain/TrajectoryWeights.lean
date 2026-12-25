import RTS.Bias.NoisyChain.NoisyStepThirdOrder

/-!
# Weights along noisy trajectories (paper: `thm:gauss`, `res:tempering`)

`EW k b z = E[e^{-W_k} b(z_k)]` for a DKD trajectory of `k` noisy steps from `z` with the energy error `W_k`. The expectation splits at the first step
(`EW_first`) and at the last step (`EW_last`). The sum over the steps is `E e^{-W_K} - 1 = ∑_{k<K} E[e^{-W_k} (Q1 - 1)(z_k)]` (`telescope`), where
`Q1 - 1 = O(t³)` is the defect of the mean weight of one step. It gives `|E e^{-W_K} - 1| ≤ t² A e^{B|x|}` for all starts (`weight_bound`).
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace RTS.BiasExp

open Sampler FlowMap FlowSteps ShadowThm ShadowDensity BiasKernel BiasTame BiasOne BiasRun BiasPath AvgGauss

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "nn" => (cod E : ℝ)

/-! ### Exponential moments of the noise -/

theorem int_expn (θ : ℝ) : Integrable (fun ζ : E => exp (θ * ‖ζ‖)) (stdGaussian E) := by
  simpa using integrable_weight (E := E) 0 θ

theorem exp_convex {t y : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) : exp (t * y) ≤ 1 + t * exp y := by
  have h := convexOn_exp.2 (mem_univ y) (mem_univ 0) t0 (by linarith : 0 ≤ 1 - t) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, exp_zero, mul_one] at h
  linarith

variable (E) in
/-- The exponential moment of one noise vector. -/
noncomputable def em (θ : ℝ) : ℝ := ∫ ζ : E, exp (θ * ‖ζ‖) ∂stdGaussian E

theorem em_nonneg (θ : ℝ) : 0 ≤ em E θ := integral_nonneg fun _ => (exp_pos _).le

theorem prod_noise (f : E → ℝ) (hf : Integrable f (stdGaussian E)) (k : ℕ) :
    Integrable (fun ω : Fin k → E => ∏ i, f (ω i)) (noise E k) ∧ ∫ ω : Fin k → E, ∏ i, f (ω i) ∂noise E k = (∫ ζ, f ζ ∂stdGaussian E) ^ k := by
  constructor
  · exact Integrable.fintype_prod (f := fun _ : Fin k => f) fun _ => hf
  · have h := integral_fintype_prod_eq_pow (ι := Fin k) (μ := stdGaussian E) f
    rw [Fintype.card_fin] at h
    exact h

theorem exp_sum_noise (θ : ℝ) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (k : ℕ) :
    Integrable (fun ω : Fin k → E => exp (t * (θ * ∑ i, ‖ω i‖))) (noise E k) ∧
      ∫ ω, exp (t * (θ * ∑ i, ‖ω i‖)) ∂noise E k ≤ exp (k * t * em E θ) := by
  have e : (fun ω : Fin k → E => exp (t * (θ * ∑ i, ‖ω i‖))) = fun ω => ∏ i, exp (t * θ * ‖ω i‖) := funext fun ω => by
    rw [← exp_sum, ← Finset.mul_sum]; congr 1; ring
  have hi : Integrable (fun ζ : E => exp (t * θ * ‖ζ‖)) (stdGaussian E) := int_expn _
  obtain ⟨p1, p2⟩ := prod_noise (fun ζ : E => exp (t * θ * ‖ζ‖)) hi k
  rw [e]
  refine ⟨p1, ?_⟩
  rw [p2]
  have h1 : ∫ ζ : E, exp (t * θ * ‖ζ‖) ∂stdGaussian E ≤ 1 + t * em E θ := by
    have h2 : ∫ ζ : E, exp (t * θ * ‖ζ‖) ∂stdGaussian E ≤ ∫ ζ : E, (1 + t * exp (θ * ‖ζ‖)) ∂stdGaussian E :=
      integral_mono hi ((integrable_const _).add ((int_expn θ).const_mul t)) fun ζ => by
        rw [mul_assoc]; exact exp_convex t0 t1
    refine h2.trans (le_of_eq ?_)
    rw [integral_add (integrable_const _) ((int_expn θ).const_mul t), integral_const_mul, integral_const, probReal_univ, one_smul, em]
  have h3 : 1 + t * em E θ ≤ exp (t * em E θ) := by linarith [add_one_le_exp (t * em E θ)]
  calc _ ≤ exp (t * em E θ) ^ k := pow_le_pow_left₀ (integral_nonneg fun _ => (exp_pos _).le) (h1.trans h3) k
    _ = _ := by rw [← exp_nat_mul]; congr 1; ring

/-- The first noise vector and the others, for integrable functions. -/
theorem noise_first {k : ℕ} {f : (Fin (k + 1) → E) → ℝ} (hf : Integrable f (noise E (k + 1))) :
    ∫ ω, f ω ∂noise E (k + 1) = ∫ ζ, ∫ ω, f (Fin.cons ζ ω) ∂noise E k ∂stdGaussian E := by
  have mp := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => stdGaussian E) 0
  have e : ∀ ω : Fin (k + 1) → E, f ω = (fun q : E × (Fin k → E) => f (Fin.cons q.1 q.2)) (MeasurableEquiv.piFinSuccAbove (fun _ => E) 0 ω) := fun ω => by
    change f ω = f (Fin.cons (ω 0) fun j => ω (Fin.succAbove 0 j))
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · rfl
  have h1 : Integrable (fun q : E × (Fin k → E) => f (Fin.cons q.1 q.2)) ((stdGaussian E).prod (noise E k)) := by
    have h2 := (mp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _) (g := fun q : E × (Fin k → E) => f (Fin.cons q.1 q.2)))
    refine h2.mp (hf.congr (.of_forall fun ω => ?_))
    exact e ω
  have h3 := mp.integral_comp' (g := fun q : E × (Fin k → E) => f (Fin.cons q.1 q.2))
  have h4 : ∫ ω, f ω ∂noise E (k + 1) = ∫ q : E × (Fin k → E), f (Fin.cons q.1 q.2) ∂((stdGaussian E).prod (noise E k)) := by
    refine Eq.trans (integral_congr_ae (.of_forall fun ω => ?_)) h3
    exact e ω
  rw [h4, integral_prod _ h1]

/-! ### Trajectories -/

section defs

variable (L : E → ℝ) (sg : E → ℝ) (a t : ℝ)

/-- One DKD step with the noise vector `ζ`. -/
noncomputable def sp (ζ : E) (z : Phase E) : Phase E := st (gn (scr L) sg a ζ) (DKD t) z

/-- The energy error of one step. -/
noncomputable def wp (ζ : E) (z : Phase E) : ℝ := e1 L t z (gn (scr L) sg a ζ (z.1 + (t / 2) • (z.2 : E)))

/-- The end of `k` steps. -/
noncomputable def rn (k : ℕ) (ω : Fin k → E) (z : Phase E) : Phase E := run (gn (scr L) sg a) (moves (DKD t) ω) z

/-- The energy error of `k` steps. -/
noncomputable def we (k : ℕ) (ω : Fin k → E) (z : Phase E) : ℝ := energy L (gn (scr L) sg a) (moves (DKD t) ω) z

/-- The mean of `b` at the end of `k` steps with the weight `e^{-W}`. -/
noncomputable def EW (k : ℕ) (b : Phase E → ℝ) (z : Phase E) : ℝ :=
  ∫ ω, exp (-we L sg a t k ω z) * b (rn L sg a t k ω z) ∂noise E k

/-- The same for one step. -/
noncomputable def Q (b : Phase E → ℝ) (z : Phase E) : ℝ := ∫ ζ, exp (-wp L sg a t ζ z) * b (sp L sg a t ζ z) ∂stdGaussian E

end defs

variable {L : E → ℝ} {sg : E → ℝ} {a t : ℝ}

theorem rn_zero (ω : Fin 0 → E) (z : Phase E) : rn L sg a t 0 ω z = z := by rw [rn, moves_zero]; rfl

theorem we_zero (ω : Fin 0 → E) (z : Phase E) : we L sg a t 0 ω z = 0 := by
  rw [we, moves_zero]; simp [energy, run, tot]

theorem rn_succ {k : ℕ} (ω : Fin (k + 1) → E) (z : Phase E) :
    rn L sg a t (k + 1) ω z = rn L sg a t k (fun i => ω i.succ) (sp L sg a t (ω 0) z) := (run_succ (DKD t) ω z).1

theorem we_succ {k : ℕ} (ω : Fin (k + 1) → E) (z : Phase E) :
    we L sg a t (k + 1) ω z = wp L sg a t (ω 0) z + we L sg a t k (fun i => ω i.succ) (sp L sg a t (ω 0) z) := by
  obtain ⟨h1, h2⟩ := run_succ (g := gn (scr L) sg a) (DKD t) ω z
  rw [we, energy, h1, h2, wp, ← e1_st, we, energy, sp]
  ring

theorem disp_step (t0 : 0 ≤ t) (ζ : E) (z : Phase E) : ‖(sp L sg a t ζ z).1‖ ≤ ‖z.1‖ + t := by
  have h := st_disp (F := gn (scr L) sg a ζ) (DKD 1) t0 z
  rw [← DKD_scale] at h
  have hd : darc (DKD 1) = 1 := by simp only [DKD, darc]; norm_num
  rw [hd, mul_one] at h
  have := norm_le_norm_add_norm_sub' (sp L sg a t ζ z).1 z.1
  have h' : ‖(sp L sg a t ζ z).1 - z.1‖ ≤ t := h
  linarith

theorem disp_run (t0 : 0 ≤ t) : ∀ (k : ℕ) (ω : Fin k → E) (z : Phase E), ‖(rn L sg a t k ω z).1‖ ≤ ‖z.1‖ + k * t := by
  intro k
  induction k with
  | zero => intro ω z; rw [rn_zero]; simp
  | succ k ih =>
    intro ω z
    rw [rn_succ]
    refine (ih _ _).trans ?_
    have := disp_step (L := L) (sg := sg) (a := a) t0 (ω 0) z
    push_cast; linarith

/-! ### Measurability -/

theorem meas_run2 (mL : Measurable L) (ms : Measurable (scr L)) (mg : Measurable sg) (k : ℕ) :
    Measurable (fun p : Phase E × (Fin k → E) => rn L sg a t k p.2 p.1) ∧ Measurable (fun p : Phase E × (Fin k → E) => we L sg a t k p.2 p.1) := by
  obtain ⟨h1, h2⟩ := measurable_moves (meas_gn ms mg a) (DKD t) k
  refine ⟨h1, ?_⟩
  exact ((mL.comp (measurable_fst.comp h1)).sub (mL.comp (measurable_fst.comp measurable_fst))).add (h2.const_mul _)

theorem meas_step2 (mL : Measurable L) (ms : Measurable (scr L)) (mg : Measurable sg) :
    Measurable (fun p : Phase E × E => sp L sg a t p.2 p.1) ∧ Measurable (fun p : Phase E × E => wp L sg a t p.2 p.1) := by
  obtain ⟨h1, h2⟩ := meas_run2 (a := a) (t := t) mL ms mg 1
  have mc : Measurable fun p : Phase E × E => (p.1, fun _ : Fin 1 => p.2) := measurable_fst.prodMk (measurable_pi_iff.mpr fun _ => measurable_snd)
  constructor
  · have e : (fun p : Phase E × E => sp L sg a t p.2 p.1) = fun p => rn L sg a t 1 (fun _ => p.2) p.1 := funext fun p => by rw [rn_succ, rn_zero]
    rw [e]; exact h1.comp mc
  · have e : (fun p : Phase E × E => wp L sg a t p.2 p.1) = fun p => we L sg a t 1 (fun _ => p.2) p.1 := funext fun p => by
      rw [we_succ, we_zero, add_zero]
    have h3 := h2.comp mc
    rw [e]; exact h3

/-! ### Uniform bounds -/

/-- Admissible parameters of a noisy step. -/
structure Par (sg : E → ℝ) (a t sb Ls : ℝ) : Prop where
  lev : Lev sg sb Ls
  t0 : 0 ≤ t
  t1 : t ≤ 1
  a1 : |a - 1| ≤ 1

variable {m b M Γ γ sb Ls : ℝ}

theorem gn_eq (ζ x : E) : gn (scr L) sg a ζ x = (nn⁻¹ * (1 + (a - 1))) • (scr L x + sg x • ζ) := by
  rw [gn]; congr 1; ring

theorem wp_bd (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (sb0 : 0 ≤ sb) (Ls : ℝ) : ∃ C, 0 ≤ C ∧ ∀ sg a t, Par (E := E) sg a t sb Ls →
    ∀ ζ z, |wp L sg a t ζ z| ≤ t * (C * (1 + ‖z.1‖) + 2 * sb * ‖ζ‖) := by
  obtain ⟨C, C0, hC⟩ := e1_crude h hD sb0
  refine ⟨C, C0, fun sg a t p ζ z => ?_⟩
  rw [wp, gn_eq]
  exact hC t p.t0 p.t1 (a - 1) p.a1 _ (p.lev.bd _) z ζ

theorem we_bd (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (sb0 : 0 ≤ sb) (Ls : ℝ) : ∃ C, 0 ≤ C ∧ ∀ sg a t, Par (E := E) sg a t sb Ls →
    ∀ (k : ℕ) (ω : Fin k → E) (z : Phase E), |we L sg a t k ω z| ≤ t * (k * (C * (1 + ‖z.1‖ + k * t)) + 2 * sb * ∑ i, ‖ω i‖) := by
  obtain ⟨C, C0, hC⟩ := wp_bd h hD sb0 Ls
  refine ⟨C, C0, fun sg a t p k => ?_⟩
  have t0 := p.t0
  induction k with
  | zero => intro ω z; rw [we_zero]; simp
  | succ k ih =>
    intro ω z
    rw [we_succ, Fin.sum_univ_succ]
    have h1 := hC sg a t p (ω 0) z
    have h2 := ih (fun i => ω i.succ) (sp L sg a t (ω 0) z)
    have h3 := disp_step (L := L) (sg := sg) (a := a) t0 (ω 0) z
    refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ t0
    have k0 : (0 : ℝ) ≤ k := by positivity
    have kt : 0 ≤ ((k : ℝ) + 1) * t := by positivity
    have h4 : C * (1 + ‖(sp L sg a t (ω 0) z).1‖ + k * t) ≤ C * (1 + ‖z.1‖ + (k + 1) * t) := mul_le_mul_of_nonneg_left (by linarith) C0
    have h5 : C * (1 + ‖z.1‖) ≤ C * (1 + ‖z.1‖ + (k + 1) * t) := mul_le_mul_of_nonneg_left (by linarith) C0
    have h6 := mul_le_mul_of_nonneg_left h4 k0
    push_cast
    linarith

/-- Exponential moments of the energy error, uniform in the number of steps. -/
theorem mom (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (sb0 : 0 ≤ sb) (Ls : ℝ) {S : ℝ} (S0 : 0 ≤ S) {p : ℝ} (p0 : 0 ≤ p) :
    ∃ A B, 0 ≤ A ∧ 0 ≤ B ∧ ∀ sg a t, Par (E := E) sg a t sb Ls → ∀ k : ℕ, k * t ≤ S → ∀ z : Phase E,
      Integrable (fun ω => exp (p * |we L sg a t k ω z|)) (noise E k) ∧ ∫ ω, exp (p * |we L sg a t k ω z|) ∂noise E k ≤ A * exp (B * ‖z.1‖) := by
  obtain ⟨C, C0, hC⟩ := we_bd h hD sb0 Ls
  have e0 := em_nonneg (E := E) (2 * p * sb)
  refine ⟨exp (p * S * C * (1 + S)) * exp (S * em E (2 * p * sb)), p * S * C, by positivity, by positivity, fun sg a t pr k hk z => ?_⟩
  have t0 := pr.t0
  have k0 : (0 : ℝ) ≤ k := by positivity
  obtain ⟨i1, i2⟩ := exp_sum_noise (E := E) (2 * p * sb) t0 pr.t1 k
  have pt : ∀ ω : Fin k → E, exp (p * |we L sg a t k ω z|) ≤ exp (p * S * C * (1 + ‖z.1‖ + S)) * exp (t * (2 * p * sb * ∑ i, ‖ω i‖)) := fun ω => by
    rw [← exp_add]
    refine exp_le_exp.mpr ?_
    have h1 := mul_le_mul_of_nonneg_left (hC sg a t pr k ω z) p0
    refine h1.trans ?_
    have h2 : k * t * (C * (1 + ‖z.1‖ + k * t)) ≤ S * (C * (1 + ‖z.1‖ + S)) := by gcongr
    have h3 := mul_le_mul_of_nonneg_left h2 p0
    calc p * (t * (k * (C * (1 + ‖z.1‖ + k * t)) + 2 * sb * ∑ i, ‖ω i‖)) = p * (k * t * (C * (1 + ‖z.1‖ + k * t))) + t * (2 * p * sb * ∑ i, ‖ω i‖) := by ring
      _ ≤ p * (S * (C * (1 + ‖z.1‖ + S))) + t * (2 * p * sb * ∑ i, ‖ω i‖) := add_le_add h3 le_rfl
      _ = _ := by ring
  have mw : Measurable fun ω : Fin k → E => we L sg a t k ω z :=
    (meas_run2 h.smooth.continuous.measurable h.contScr.continuous.measurable pr.lev.meas k).2.comp measurable_prodMk_left
  have me : Measurable fun ω : Fin k → E => exp (p * |we L sg a t k ω z|) := ((mw.abs).const_mul p).exp
  have i3 := i1.const_mul (exp (p * S * C * (1 + ‖z.1‖ + S)))
  have i4 : Integrable (fun ω => exp (p * |we L sg a t k ω z|)) (noise E k) :=
    i3.mono' me.aestronglyMeasurable (.of_forall fun ω => by rw [Real.norm_of_nonneg (exp_pos _).le]; exact pt ω)
  refine ⟨i4, (integral_mono i4 i3 pt).trans ?_⟩
  rw [integral_const_mul]
  have e1 : exp (p * S * C * (1 + ‖z.1‖ + S)) = exp (p * S * C * (1 + S)) * exp (p * S * C * ‖z.1‖) := by rw [← exp_add]; congr 1; ring
  rw [e1]
  have h5 : ∫ ω, exp (t * (2 * p * sb * ∑ i, ‖ω i‖)) ∂noise E k ≤ exp (S * em E (2 * p * sb)) :=
    i2.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hk e0))
  calc _ ≤ exp (p * S * C * (1 + S)) * exp (p * S * C * ‖z.1‖) * exp (S * em E (2 * p * sb)) := mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = _ := by ring

/-! ### The weighted means -/

/-- Measurable functions of exponential growth. -/
def Gr (f : Phase E → ℝ) : Prop := Measurable f ∧ ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ z, |f z| ≤ A * exp (B * ‖z.1‖)

theorem gr_one : Gr (fun _ : Phase E => (1 : ℝ)) := ⟨measurable_const, 1, 0, by norm_num, le_rfl, fun z => by simp⟩

theorem Gr.sub {f g : Phase E → ℝ} (hf : Gr f) (hg : Gr g) : Gr fun z => f z - g z := by
  obtain ⟨mf, A, B, A0, B0, h1⟩ := hf
  obtain ⟨mg, A', B', A0', B0', h2⟩ := hg
  refine ⟨mf.sub mg, A + A', B + B', by positivity, by positivity, fun z => ?_⟩
  have n0 := norm_nonneg z.1
  have e1 : exp (B * ‖z.1‖) ≤ exp ((B + B') * ‖z.1‖) := exp_le_exp.mpr (by nlinarith)
  have e2 : exp (B' * ‖z.1‖) ≤ exp ((B + B') * ‖z.1‖) := exp_le_exp.mpr (by nlinarith)
  refine (abs_sub _ _).trans ((add_le_add (h1 z) (h2 z)).trans ?_)
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left e1 A0) (mul_le_mul_of_nonneg_left e2 A0')

theorem Gr.smul {f : Phase E → ℝ} (hf : Gr f) (c : ℝ) : Gr fun z => c * f z := by
  obtain ⟨mf, A, B, A0, B0, h1⟩ := hf
  refine ⟨mf.const_mul c, |c| * A, B, by positivity, B0, fun z => ?_⟩
  rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (h1 z) (abs_nonneg c)

theorem Gr.add {f g : Phase E → ℝ} (hf : Gr f) (hg : Gr g) : Gr fun z => f z + g z := by
  have := hf.sub (hg.smul (-1))
  refine ⟨hf.1.add hg.1, ?_⟩
  obtain ⟨-, A, B, A0, B0, h1⟩ := this
  exact ⟨A, B, A0, B0, fun z => by have h2 : |f z - -1 * g z| ≤ _ := h1 z; rwa [show f z - -1 * g z = f z + g z by ring] at h2⟩

theorem exp_abs (x : ℝ) : exp (-x) ≤ exp |x| := exp_le_exp.mpr (neg_le_abs x)

theorem EW_int (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (p : Par (E := E) sg a t sb Ls) (sb0 : 0 ≤ sb) (k : ℕ) {f : Phase E → ℝ}
    (hf : Gr f) (z : Phase E) : Integrable (fun ω => exp (-we L sg a t k ω z) * f (rn L sg a t k ω z)) (noise E k) := by
  obtain ⟨mf, A, B, A0, B0, hb⟩ := hf
  obtain ⟨A₁, B₁, -, -, H⟩ := mom h hD sb0 Ls (S := k * t) (mul_nonneg (by positivity) p.t0) (p := 1) zero_le_one
  have i1 := (H sg a t p k le_rfl z).1
  obtain ⟨m1, m2⟩ := meas_run2 (a := a) (t := t) h.smooth.continuous.measurable h.contScr.continuous.measurable p.lev.meas k
  have m3 : Measurable fun ω : Fin k → E => exp (-we L sg a t k ω z) * f (rn L sg a t k ω z) :=
    ((m2.comp measurable_prodMk_left).neg.exp).mul (mf.comp (m1.comp measurable_prodMk_left))
  refine (i1.mul_const (A * exp (B * (‖z.1‖ + k * t)))).mono' m3.aestronglyMeasurable (.of_forall fun ω => ?_)
  rw [norm_mul, Real.norm_of_nonneg (exp_pos _).le, one_mul, Real.norm_eq_abs]
  refine mul_le_mul (exp_abs _) ((hb _).trans ?_) (abs_nonneg _) (exp_pos _).le
  have := disp_run (L := L) (sg := sg) (a := a) p.t0 k ω z
  gcongr

/-- A bound of the weighted mean by the mean weight. -/
theorem EW_le (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (p : Par (E := E) sg a t sb Ls) (sb0 : 0 ≤ sb) (k : ℕ) {f : Phase E → ℝ}
    {z : Phase E} {B : ℝ} (hb : ∀ y : Phase E, ‖y.1‖ ≤ ‖z.1‖ + k * t → |f y| ≤ B) : |EW L sg a t k f z| ≤ B * EW L sg a t k (fun _ => 1) z := by
  have i1 := (EW_int h hD p sb0 k gr_one z).const_mul B
  rw [EW, EW, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le i1 (.of_forall fun ω => ?_)
  rw [norm_mul, Real.norm_of_nonneg (exp_pos _).le, Real.norm_eq_abs, mul_one, mul_comm B]
  exact mul_le_mul_of_nonneg_left (hb _ (disp_run p.t0 k ω z)) (exp_pos _).le

theorem EW_sub (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (p : Par (E := E) sg a t sb Ls) (sb0 : 0 ≤ sb) (k : ℕ) {f g : Phase E → ℝ}
    (hf : Gr f) (hg : Gr g) (z : Phase E) : EW L sg a t k (fun y => f y - g y) z = EW L sg a t k f z - EW L sg a t k g z := by
  rw [EW, EW, EW, ← integral_sub (EW_int h hD p sb0 k hf z) (EW_int h hD p sb0 k hg z)]
  exact integral_congr_ae (.of_forall fun ω => mul_sub _ _ _)

theorem EW_smul (k : ℕ) (c : ℝ) (f : Phase E → ℝ) (z : Phase E) : EW L sg a t k (fun y => c * f y) z = c * EW L sg a t k f z := by
  rw [EW, EW, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun ω => by simp only []; ring)

theorem EW_zero (f : Phase E → ℝ) (z : Phase E) : EW L sg a t 0 f z = f z := by
  rw [EW]; simp only [we_zero, rn_zero, neg_zero, exp_zero, one_mul, integral_const, probReal_univ, one_smul]

/-- The first step. -/
theorem EW_first (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (p : Par (E := E) sg a t sb Ls) (sb0 : 0 ≤ sb) (k : ℕ) {f : Phase E → ℝ}
    (hf : Gr f) (z : Phase E) : EW L sg a t (k + 1) f z = Q L sg a t (EW L sg a t k f) z := by
  rw [EW, noise_first (EW_int h hD p sb0 (k + 1) hf z), Q]
  refine integral_congr_ae (.of_forall fun ζ => ?_)
  simp only []
  rw [EW, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  simp only [we_succ, rn_succ, Fin.cons_zero, Fin.cons_succ, neg_add, exp_add, mul_assoc]

theorem Q_gr (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (p : Par (E := E) sg a t sb Ls) (sb0 : 0 ≤ sb) {f : Phase E → ℝ} (hf : Gr f) :
    Gr (Q L sg a t f) := by
  obtain ⟨mf, A, B, A0, B0, hb⟩ := hf
  obtain ⟨C, C0, hC⟩ := wp_bd h hD sb0 Ls
  obtain ⟨m1, m2⟩ := meas_step2 (a := a) (t := t) h.smooth.continuous.measurable h.contScr.continuous.measurable p.lev.meas
  have m3 : Measurable fun q : Phase E × E => exp (-wp L sg a t q.2 q.1) * f (sp L sg a t q.2 q.1) := (m2.neg.exp).mul (mf.comp m1)
  refine ⟨(m3.stronglyMeasurable.integral_prod_right' (ν := stdGaussian E)).measurable, A * exp (B + C) * em E (2 * sb), B + C,
    by have := em_nonneg (E := E) (2 * sb); positivity, by positivity, fun z => ?_⟩
  have pt : ∀ ζ : E, ‖exp (-wp L sg a t ζ z) * f (sp L sg a t ζ z)‖ ≤ A * exp (B + C) * exp ((B + C) * ‖z.1‖) * exp (2 * sb * ‖ζ‖) := fun ζ => by
    rw [norm_mul, Real.norm_of_nonneg (exp_pos _).le, Real.norm_eq_abs]
    have h1 : exp (-wp L sg a t ζ z) ≤ exp (C * (1 + ‖z.1‖) + 2 * sb * ‖ζ‖) := by
      refine (exp_abs _).trans (exp_le_exp.mpr ((hC sg a t p ζ z).trans ?_))
      exact mul_le_of_le_one_left (by positivity) p.t1
    have h2 : |f (sp L sg a t ζ z)| ≤ A * exp (B * (‖z.1‖ + 1)) := by
      refine (hb _).trans ?_
      have := disp_step (L := L) (sg := sg) (a := a) p.t0 ζ z
      have := p.t1
      gcongr; linarith
    refine (mul_le_mul h1 h2 (abs_nonneg _) (exp_pos _).le).trans (le_of_eq ?_)
    rw [exp_add (C * (1 + ‖z.1‖)), show (B + C) * ‖z.1‖ = B * ‖z.1‖ + C * ‖z.1‖ by ring, show C * (1 + ‖z.1‖) = C + C * ‖z.1‖ by ring,
      show B * (‖z.1‖ + 1) = B * ‖z.1‖ + B by ring]
    simp only [exp_add]; ring
  refine (norm_integral_le_of_norm_le ((int_expn (E := E) (2 * sb)).const_mul _) (.of_forall pt)).trans (le_of_eq ?_)
  rw [integral_const_mul, em]; ring

theorem EW_gr (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (p : Par (E := E) sg a t sb Ls) (sb0 : 0 ≤ sb) {f : Phase E → ℝ} (hf : Gr f) :
    ∀ k, Gr (EW L sg a t k f)
  | 0 => by rw [show EW L sg a t 0 f = f from funext (EW_zero f)]; exact hf
  | k + 1 => by rw [show EW L sg a t (k + 1) f = Q L sg a t (EW L sg a t k f) from funext (EW_first h hD p sb0 k hf)]; exact Q_gr h hD p sb0 (EW_gr h hD p sb0 hf k)

/-- The last step. -/
theorem EW_last (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (p : Par (E := E) sg a t sb Ls) (sb0 : 0 ≤ sb) {f : Phase E → ℝ}
    (hf : Gr f) : ∀ k z, EW L sg a t (k + 1) f z = EW L sg a t k (Q L sg a t f) z
  | 0, z => by
    rw [EW_first h hD p sb0 0 hf, EW_zero, show EW L sg a t 0 f = f from funext (EW_zero f)]
  | k + 1, z => by
    rw [EW_first h hD p sb0 (k + 1) hf, EW_first h hD p sb0 k (Q_gr h hD p sb0 hf)]
    congr 1
    exact funext (EW_last h hD p sb0 hf k)

/-- The defect of the mean weight of one step. -/
theorem Q_one (z : Phase E) : Q L sg a t (fun _ => 1) z = mE L t (a - 1) (sg (z.1 + (t / 2) • (z.2 : E))) z := by
  rw [Q, mE]
  refine integral_congr_ae (.of_forall fun ζ => ?_)
  simp only [mul_one, wp, gn_eq]

/-- **The sum over the steps.** -/
theorem telescope (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (p : Par (E := E) sg a t sb Ls) (sb0 : 0 ≤ sb) (K : ℕ) (z : Phase E) :
    EW L sg a t K (fun _ => 1) z - 1 = ∑ k ∈ Finset.range K, EW L sg a t k (fun y => Q L sg a t (fun _ => 1) y - 1) z := by
  have e := Finset.sum_range_sub (fun k => EW L sg a t k (fun _ => 1) z) K
  rw [EW_zero] at e
  rw [← e]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [EW_last h hD p sb0 gr_one, ← EW_sub h hD p sb0 k (Q_gr h hD p sb0 gr_one) gr_one]

/-- **The mean weight of a trajectory** differs from one by at most `t² A e^{B|x|}`. -/
theorem weight_bound (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (sb0 : 0 ≤ sb) (Ls : ℝ) {S X : ℝ} (S0 : 0 ≤ S) (X0 : 0 ≤ X) :
    ∃ A B, 0 ≤ A ∧ 0 ≤ B ∧ ∀ sg a t, Par (E := E) sg a t sb Ls → |a - 1| ≤ X * t ^ 2 → ∀ k : ℕ, k * t ≤ S → ∀ z : Phase E,
      EW L sg a t k (fun _ => 1) z ≤ A * exp (B * ‖z.1‖) ∧ |EW L sg a t k (fun _ => 1) z - 1| ≤ t ^ 2 * (A * exp (B * ‖z.1‖)) := by
  obtain ⟨A, B, A0, B0, hA⟩ := mean_one h hD sb0 X0
  obtain ⟨A', B', A0', B0', H⟩ := mom h hD sb0 Ls S0 (p := 1) zero_le_one
  have le1 : ∀ sg a t, Par (E := E) sg a t sb Ls → ∀ k : ℕ, k * t ≤ S → ∀ z : Phase E, EW L sg a t k (fun _ => 1) z ≤ A' * exp (B' * ‖z.1‖) :=
    fun sg a t p k hk z => by
      obtain ⟨i1, i2⟩ := H sg a t p k hk z
      refine (integral_mono (EW_int h hD p sb0 k gr_one z) i1 fun ω => ?_).trans i2
      simp only [mul_one, one_mul]; exact exp_abs _
  refine ⟨A' + S * A * exp (B * S) * A', B + B', by positivity, by positivity, fun sg a t p hX k hk z => ?_⟩
  have t0 := p.t0
  have n0 := norm_nonneg z.1
  have q0 : 0 ≤ S * A * exp (B * S) * A' := by positivity
  have eB : exp (B' * ‖z.1‖) ≤ exp ((B + B') * ‖z.1‖) := exp_le_exp.mpr (by nlinarith)
  constructor
  · refine (le1 sg a t p k hk z).trans ?_
    rw [add_mul]
    have := mul_le_mul_of_nonneg_left eB A0'
    have : 0 ≤ S * A * exp (B * S) * A' * exp ((B + B') * ‖z.1‖) := by positivity
    linarith
  · rw [telescope h hD p sb0]
    have one : ∀ j ∈ Finset.range k, |EW L sg a t j (fun y => Q L sg a t (fun _ => 1) y - 1) z| ≤
        t ^ 3 * (A * exp (B * (‖z.1‖ + S)) * (A' * exp (B' * ‖z.1‖))) := fun j hj => by
      have jk : (j : ℝ) * t ≤ S := (mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_range.mp hj).le) t0).trans hk
      refine (EW_le h hD p sb0 j (B := t ^ 3 * (A * exp (B * (‖z.1‖ + S)))) fun y hy => ?_).trans ?_
      · rw [Q_one]
        refine (hA t t0 p.t1 (a - 1) p.a1 hX _ (p.lev.bd _) y).trans ?_
        have : ‖y.1‖ ≤ ‖z.1‖ + S := by linarith
        gcongr
      · rw [mul_assoc]
        have := le1 sg a t p j jk z
        gcongr
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum one).trans ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have e2 : exp (B * (‖z.1‖ + S)) * exp (B' * ‖z.1‖) = exp (B * S) * exp ((B + B') * ‖z.1‖) := by
      rw [← exp_add, ← exp_add]; congr 1; ring
    calc (k : ℝ) * (t ^ 3 * (A * exp (B * (‖z.1‖ + S)) * (A' * exp (B' * ‖z.1‖)))) =
          t ^ 2 * (k * t * (A * A' * (exp (B * (‖z.1‖ + S)) * exp (B' * ‖z.1‖)))) := by ring
      _ ≤ t ^ 2 * (S * (A * A' * (exp (B * (‖z.1‖ + S)) * exp (B' * ‖z.1‖)))) := by gcongr
      _ = t ^ 2 * (S * A * exp (B * S) * A' * exp ((B + B') * ‖z.1‖)) := by rw [e2]; ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le) (by positivity)
        linarith

end RTS.BiasExp
