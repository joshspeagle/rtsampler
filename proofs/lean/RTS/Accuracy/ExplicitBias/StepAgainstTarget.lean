import RTS.Accuracy.ExplicitBias.MeanLocalError
import RTS.Accuracy.ExplicitBias.StepErrorsToBias

/-!
# One step of the algorithm against the target (paper: `thm:explicit-bias`)

`Fs` is a step of the algorithm. `Btc` collects what is used of the batch and `Tf` is the class of the test functions, with a local
Lipschitz constant in the midpoint and in the velocity that may have the weight `e^{ϑ E / 2}` with the energy `E`. `one_step` bounds the
difference between the mean of a test function after a step from the target and its mean under the target. The bound has the order `h³`.

The proof goes to the middle `(X, V)` of the step. There the step is the motion for the time `h / 2`, the damping and the noise, again the
motion for the time `h / 2`, and the refresh, up to the errors of `NearPath.step_err`. The motion and the refresh preserve the target, and
damping and noise preserve it up to the error of the mixture lemma.
-/

open Finset Real MeasureTheory Measure ProbabilityTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace RTS.NearStep

open RateTarget RatePair RateEnergy RateKernel KineticRefresh RandomStep NearFlow NearLiou NearPath NearMix NearOp NearAvg NearErr
open ChainStep (mid)

/-- A local Lipschitz bound gives continuity. -/
theorem cont_loc {X : Type*} [SeminormedAddCommGroup X] {f : X → ℝ} (h : ∀ w, ∃ C, ∀ z, |f z - f w| ≤ C * ‖z - w‖) : Continuous f := by
  refine continuous_iff_continuousAt.mpr fun w => ?_
  obtain ⟨C, hC⟩ := h w
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) hC ?_
  have : Tendsto (fun z => C * ‖z - w‖) (𝓝 w) (𝓝 (C * ‖w - w‖)) := (by fun_prop : Continuous fun z => C * ‖z - w‖).tendsto w
  simpa using this

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {β : Type*} [Fintype β] {p : β → ℝ} {n : β → E → E} {K : β → E → E →L[ℝ] E}
variable {U : E → ℝ} {s : E → E} {Ds : E → E →L[ℝ] E} {m M M₃ h c σ k ϑ Lx Lv B η L ℓ ε₁ : ℝ} {x₀ : E} {g : E × E → ℝ}

/-- **The test functions.** -/
structure Tf (U : E → ℝ) (k h ϑ Lx Lv B : ℝ) (g : E × E → ℝ) : Prop where
  bd : ∀ z, |g z| ≤ B
  x0 : 0 ≤ Lx
  v0 : 0 ≤ Lv
  lip : ∀ z w, |g z - g w| ≤ (Lx * ‖mid h z - mid h w‖ + Lv * ‖z.2 - w.2‖) * exp (ϑ / 2 * En U k h w)

theorem mid_sub (h0 : 0 ≤ h) (z w : E × E) : ‖mid h z - mid h w‖ ≤ ‖z.1 - w.1‖ + h / 2 * ‖z.2 - w.2‖ := by
  have e : mid h z - mid h w = (z.1 - w.1) + (h / 2) • (z.2 - w.2) := by unfold mid; module
  rw [e]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [norm_smul, norm_of_nonneg (by linarith : 0 ≤ h / 2)]

theorem Tf.cont (G : Tf U k h ϑ Lx Lv B g) (h0 : 0 ≤ h) : Continuous g := cont_loc fun w =>
  ⟨(Lx * (1 + h / 2) + Lv) * exp (ϑ / 2 * En U k h w), fun z => by
    refine (G.lip z w).trans ?_
    have h1 : ‖z.1 - w.1‖ ≤ ‖z - w‖ := norm_fst_le (z - w)
    have h2 : ‖z.2 - w.2‖ ≤ ‖z - w‖ := norm_snd_le (z - w)
    have h3 := mid_sub h0 z w
    have h4 : ‖mid h z - mid h w‖ ≤ (1 + h / 2) * ‖z - w‖ := by nlinarith
    have g1 := G.x0
    have g2 := G.v0
    calc _ ≤ (Lx * ((1 + h / 2) * ‖z - w‖) + Lv * ‖z - w‖) * exp (ϑ / 2 * En U k h w) := by gcongr
      _ = _ := by ring⟩

/-- **What is used of the batch**: its properties at a fixed position, and Lipschitz constants of the damping and of the noise. -/
structure Btc [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (p : β → ℝ) (n : β → E → E) (K : β → E → E →L[ℝ] E) (h η L ℓ : ℝ) :
    Prop where
  η0 : 0 ≤ η
  L0 : 0 ≤ L
  ℓ0 : 0 ≤ ℓ
  nz : ∀ x, Nz p (fun b => n b x) (fun b => K b x) h η
  cn : ∀ b, Continuous (n b)
  cK : ∀ b, Continuous (K b)
  lipK : ∀ x y v, ∑ b, p b * ‖K b x v - K b y v‖ ^ 2 ≤ (L * ‖v‖ * ‖x - y‖) ^ 2
  lipn : ∀ x y, ∑ b, p b * ‖n b x - n b y‖ ^ 2 ≤ ℓ ^ 2 * ‖x - y‖ ^ 2

/-- The state before the refresh. -/
noncomputable def Y (s : E → E) (n : β → E → E) (K : β → E → E →L[ℝ] E) (h : ℝ) (b : β) (z : E × E) : E × E :=
  (mid h z + (h / 2) • vk s n K h b (mid h z) z.2, vk s n K h b (mid h z) z.2)

omit [Fintype β] in
theorem Y_cont (cs : Continuous s) (cn : ∀ b, Continuous (n b)) (cK : ∀ b, Continuous (K b)) (b : β) : Continuous (Y s n K h b) := by
  have cm : Continuous fun z : E × E => mid h z := by unfold mid; fun_prop
  have cv : Continuous fun z : E × E => vk s n K h b (mid h z) z.2 := by
    unfold vk
    exact (((cK b).comp cm).clm_apply continuous_snd).add (((cs.comp cm).add ((cn b).comp cm)).const_smul h)
  exact (cm.add (cv.const_smul _)).prodMk cv

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The mean of `g` after a refresh of the velocity. -/
noncomputable def Rf (g : E × E → ℝ) (c σ : ℝ) (z : E × E) : ℝ := ∫ ζ, g (mv z c σ ζ) ∂stdGaussian E

theorem Rf_bd (hB : ∀ z, |g z| ≤ B) (z : E × E) : |Rf g c σ z| ≤ B := by
  have := norm_integral_le_of_norm_le_const (μ := stdGaussian E) (f := fun ζ => g (mv z c σ ζ)) (.of_forall fun ζ => hB _)
  rwa [probReal_univ, mul_one, Real.norm_eq_abs] at this

/-- The mean after a refresh is locally Lipschitz at the end of a motion. -/
theorem Tf.rf (G : Tf U k h ϑ Lx Lv B g) (Q : Pot U s Ds m M M₃ x₀) (h0 : 0 ≤ h) (hM : M * h ^ 2 ≤ 1 / 2) (c0 : 0 ≤ c) (c1 : c ≤ 1)
    (hσ : σ ^ 2 = 1 - c ^ 2) (k0 : 0 ≤ k) (k1 : k ≤ 5 / 8) (θ0 : 0 ≤ ϑ) (θ1 : 32 * ϑ ≤ 1) (z : E × E) (x u : E) :
    |Rf g c σ z - Rf g c σ (fl s (h / 2) (x, u))| ≤
      (Lx * (‖z.1 - (fl s (h / 2) (x, u)).1‖ + h / 2 * ‖z.2 - (fl s (h / 2) (x, u)).2‖) + Lv * ‖z.2 - (fl s (h / 2) (x, u)).2‖) *
        (exp (ϑ * Module.finrank ℝ E) * (exp (ϑ * U x) * exp (ϑ / 2 * ‖u‖ ^ 2))) := by
  have en := fun ζ => Q.energy h0 hM c0 hσ k0 k1 x u ζ
  obtain ⟨z', hz'⟩ : ∃ z', z' = fl s (h / 2) (x, u) := ⟨_, rfl⟩
  rw [← hz'] at en ⊢
  have cg := G.cont h0
  have cm : ∀ z : E × E, Continuous fun ζ => g (mv z c σ ζ) := fun z => cg.comp (by unfold mv; fun_prop)
  have i : ∀ z, Integrable (fun ζ => g (mv z c σ ζ)) (stdGaussian E) := fun z => NearTele.int_bdd (cm z).measurable fun _ => G.bd _
  obtain ⟨A, hA⟩ : ∃ A, A = Lx * (‖z.1 - z'.1‖ + h / 2 * ‖z.2 - z'.2‖) + Lv * ‖z.2 - z'.2‖ := ⟨_, rfl⟩
  have A0 : 0 ≤ A := by rw [hA]; have := G.x0; have := G.v0; positivity
  obtain ⟨j, e⟩ := NearWgt.gexp (E := E) (t := ϑ / 2) (by linarith) (by linarith)
  have pt : ∀ ζ, ‖g (mv z c σ ζ) - g (mv z' c σ ζ)‖ ≤ A * (exp (ϑ * U x) * exp (ϑ / 2 * ‖u‖ ^ 2)) * exp (ϑ / 2 * ‖ζ‖ ^ 2) := fun ζ => by
    refine (G.lip _ _).trans ?_
    have e1 : (mv z c σ ζ).1 - (mv z' c σ ζ).1 = z.1 - z'.1 := rfl
    have e2 : (mv z c σ ζ).2 - (mv z' c σ ζ).2 = c • (z.2 - z'.2) := by unfold mv; module
    have e3 : ‖(mv z c σ ζ).2 - (mv z' c σ ζ).2‖ ≤ ‖z.2 - z'.2‖ := by
      rw [e2, norm_smul, norm_of_nonneg c0]; exact mul_le_of_le_one_left (norm_nonneg _) c1
    have e4 := mid_sub h0 (mv z c σ ζ) (mv z' c σ ζ)
    rw [e1] at e4
    have g1 := G.x0
    have g2 := G.v0
    have e5 : ‖mid h (mv z c σ ζ) - mid h (mv z' c σ ζ)‖ ≤ ‖z.1 - z'.1‖ + h / 2 * ‖z.2 - z'.2‖ := e4.trans (by gcongr)
    have e6 : exp (ϑ / 2 * En U k h (mv z' c σ ζ)) ≤ exp (ϑ * U x) * exp (ϑ / 2 * ‖u‖ ^ 2) * exp (ϑ / 2 * ‖ζ‖ ^ 2) := by
      rw [← exp_add, ← exp_add]
      refine exp_le_exp.mpr ?_
      nlinarith [mul_le_mul_of_nonneg_left (en ζ) θ0]
    rw [mul_assoc]
    refine mul_le_mul ?_ e6 (exp_pos _).le A0
    rw [hA]; gcongr
  have b := norm_integral_le_of_norm_le (j.const_mul (A * (exp (ϑ * U x) * exp (ϑ / 2 * ‖u‖ ^ 2)))) (.of_forall pt)
  rw [integral_sub (i z) (i z'), integral_const_mul, Real.norm_eq_abs] at b
  refine b.trans ?_
  rw [← hA]
  calc _ ≤ A * (exp (ϑ * U x) * exp (ϑ / 2 * ‖u‖ ^ 2)) * exp (2 * (ϑ / 2) * Module.finrank ℝ E) := by gcongr
    _ = _ := by rw [show 2 * (ϑ / 2) * (Module.finrank ℝ E : ℝ) = ϑ * Module.finrank ℝ E by ring]; ring

theorem Tf.rf_cont (G : Tf U k h ϑ Lx Lv B g) (Q : Pot U s Ds m M M₃ x₀) (h0 : 0 ≤ h) (hM : M * h ^ 2 ≤ 1 / 2) (c0 : 0 ≤ c) (c1 : c ≤ 1)
    (hσ : σ ^ 2 = 1 - c ^ 2) (k0 : 0 ≤ k) (k1 : k ≤ 5 / 8) (θ0 : 0 ≤ ϑ) (θ1 : 32 * ϑ ≤ 1) : Continuous (Rf g c σ) := cont_loc fun w => by
  obtain ⟨⟨x, u⟩, hq⟩ : ∃ q : E × E, fl s (-(h / 2)) w = q := ⟨_, rfl⟩
  have e : fl s (h / 2) (x, u) = w := by rw [← hq]; exact fl_inv Q.fld _ w
  refine ⟨(Lx * (1 + h / 2) + Lv) * (exp (ϑ * Module.finrank ℝ E) * (exp (ϑ * U x) * exp (ϑ / 2 * ‖u‖ ^ 2))), fun z => ?_⟩
  have b := G.rf Q h0 hM c0 c1 hσ k0 k1 θ0 θ1 z x u
  rw [e] at b
  refine b.trans ?_
  have h1 : ‖z.1 - w.1‖ ≤ ‖z - w‖ := norm_fst_le (z - w)
  have h2 : ‖z.2 - w.2‖ ≤ ‖z - w‖ := norm_snd_le (z - w)
  have g1 := G.x0
  have g2 := G.v0
  calc _ ≤ (Lx * (‖z - w‖ + h / 2 * ‖z - w‖) + Lv * ‖z - w‖) * (exp (ϑ * Module.finrank ℝ E) * (exp (ϑ * U x) * exp (ϑ / 2 * ‖u‖ ^ 2))) := by
        gcongr
    _ = _ := by ring

/-- **The refresh preserves the normal law of the velocity.** -/
theorem rf_inv {pr : Measure E} [IsProbabilityMeasure pr] (hσ : σ ^ 2 = 1 - c ^ 2) (cg : Continuous g) (hB : ∀ z, |g z| ≤ B)
    (cR : Continuous (Rf g c σ)) : ∫ w, Rf g c σ w ∂pr.prod (stdGaussian E) = ∫ w, g w ∂pr.prod (stdGaussian E) := by
  rw [integral_prod _ (NearTele.int_bdd cR.measurable (Rf_bd hB)), integral_prod _ (NearTele.int_bdd cg.measurable hB)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have G := NearGauss.gauss_sum (A := c • ContinuousLinearMap.id ℝ E) (B := σ • ContinuousLinearMap.id ℝ E) (fun x y => by
    simp [real_inner_smul_left, real_inner_smul_right]) (fun x y => by simp [real_inner_smul_left, real_inner_smul_right]) fun x => by
      simp only [_root_.smul_apply, ContinuousLinearMap.id_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hσ]; ring
  have cx : Continuous fun v => g (x, v) := cg.comp (by fun_prop)
  have cp : Continuous fun q : E × E => (c • ContinuousLinearMap.id ℝ E) q.1 + (σ • ContinuousLinearMap.id ℝ E) q.2 := by fun_prop
  have cq : Continuous fun q : E × E => g (x, (c • ContinuousLinearMap.id ℝ E) q.1 + (σ • ContinuousLinearMap.id ℝ E) q.2) := cx.comp cp
  calc ∫ v, Rf g c σ (x, v) ∂stdGaussian E = ∫ v, ∫ ζ, g (x, (c • ContinuousLinearMap.id ℝ E) v + (σ • ContinuousLinearMap.id ℝ E) ζ)
        ∂stdGaussian E ∂stdGaussian E := rfl
    _ = ∫ q : E × E, g (x, (c • ContinuousLinearMap.id ℝ E) q.1 + (σ • ContinuousLinearMap.id ℝ E) q.2) ∂(stdGaussian E).prod (stdGaussian E) :=
        (integral_prod _ (NearTele.int_bdd cq.measurable fun _ => hB _)).symm
    _ = ∫ v, g (x, v) ∂((stdGaussian E).prod (stdGaussian E)).map
          fun q : E × E => (c • ContinuousLinearMap.id ℝ E) q.1 + (σ • ContinuousLinearMap.id ℝ E) q.2 :=
        (integral_map cp.measurable.aemeasurable cx.aestronglyMeasurable).symm
    _ = _ := by rw [G]

/-- **The local error for one batch.** -/
theorem diff_b (Q : Pot U s Ds m M M₃ x₀) (N : Btc p n K h η L ℓ) (G : Tf U k h ϑ Lx Lv B g) (h0 : 0 ≤ h) (hM : M * h ^ 2 ≤ 1 / 2)
    (c0 : 0 ≤ c) (c1 : c ≤ 1) (hσ : σ ^ 2 = 1 - c ^ 2) (k0 : 0 ≤ k) (k1 : k ≤ 5 / 8) (θ0 : 0 ≤ ϑ) (θ1 : 32 * ϑ ≤ 1) (b : β) (X V : E)
    {y : E} (hy : y = mid h (fl s (-(h / 2)) (X, V))) {kx ky : ℝ} (hkx : ∀ a, ‖a - K b X a‖ ≤ kx * ‖a‖) (ky0 : 0 ≤ ky)
    (hky : ∀ a, ‖a - K b y a‖ ≤ ky * ‖a‖) (hε : ϑ * ‖h • n b X‖ ^ 2 ≤ ε₁) :
    ‖X - y‖ ≤ Sb M (h / 2) ‖s X‖ ‖V‖ * ((h / 2) ^ 2 / 2) ∧
    |Rf g c σ (Y s n K h b (fl s (-(h / 2)) (X, V))) - Rf g c σ (fl s (h / 2) (X, K b X V + h • n b X))| ≤
      ((h * Lx + Lv) * Eb M M₃ h ‖s X‖ ‖V‖ ‖n b X‖ ‖K b X V - K b y V‖ ‖n b X - n b y‖ kx ky + Lx * Pb M h ‖s X‖ ‖V‖ ‖n b X‖) *
        (exp (ϑ * Module.finrank ℝ E + ε₁) * (exp (ϑ * U X) * exp (ϑ * ‖V‖ ^ 2))) := by
  have F := Q.fld
  have M0 := Q.T.M0.le
  have g1 := G.x0
  have g2 := G.v0
  have τ0 : 0 ≤ h / 2 := by linarith
  have τM : M * (h / 2) ^ 2 ≤ 1 / 8 := by nlinarith
  have h2 : 2 * (h / 2) = h := by ring
  obtain ⟨V', hV'⟩ : ∃ V', V' = K b X V + h • n b X := ⟨_, rfl⟩
  have S1 : Seg s (fun r => (fl s r (X, -V)).1) (fun r => (fl s r (X, -V)).2) := ⟨fun r => fl_pos F _ r, fun r => fl_vel F _ r⟩
  have S2 : Seg s (fun r => (fl s r (X, V')).1) (fun r => (fl s r (X, V')).2) := ⟨fun r => fl_pos F _ r, fun r => fl_vel F _ r⟩
  have e0 := fl_neg F (h / 2) (X, V)
  have hy2 : y = (fl s (h / 2) (X, -V)).1 - (h / 2) • (fl s (h / 2) (X, -V)).2 := by rw [hy, e0]; unfold mid; module
  have hw : vk s n K h b y (fl s (-(h / 2)) (X, V)).2 = K b y (-(fl s (h / 2) (X, -V)).2) + (2 * (h / 2)) • (s y + n b y) := by
    rw [e0, h2]; rfl
  obtain ⟨r1, r2, r3⟩ := step_err S1 S2 M0 Q.hs Q.h3 Q.M30 Q.hM Q.lip τ0 τM (X := X) (V := V) (V' := V') (n := n b X) (n' := n b y)
    (K := K b X) (K' := K b y) (k := ky) (by simp only [fl_zero F]) (by simp only [fl_zero F]) (by simp only [fl_zero F]) (by simp only [fl_zero F])
    (by rw [hV', h2]) hy2 hw ky0 hky rfl rfl rfl rfl
  obtain ⟨w, hw'⟩ : ∃ w, w = vk s n K h b y (fl s (-(h / 2)) (X, V)).2 := ⟨_, rfl⟩
  rw [← hw'] at r2 r3
  refine ⟨r1, ?_⟩
  have yY : Y s n K h b (fl s (-(h / 2)) (X, V)) = (y + (h / 2) • w, w) := by rw [hw', hy]; rfl
  have b0 := G.rf Q h0 hM c0 c1 hσ k0 k1 θ0 θ1 (y + (h / 2) • w, w) X V'
  rw [yY, ← hV']
  -- the sizes
  have n0 := norm_nonneg (n b X)
  have v1 : ‖V'‖ ≤ ‖V‖ + h * ‖n b X‖ := by
    rw [hV']
    refine (norm_add_le _ _).trans (add_le_add ((N.nz X).K1 b V) (le_of_eq ?_))
    rw [norm_smul, norm_of_nonneg h0]
  have v2 : ‖V' - V‖ ≤ kx * ‖V‖ + h * ‖n b X‖ := by
    have e : V' - V = h • n b X - (V - K b X V) := by rw [hV']; abel
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_of_nonneg h0]
    linarith [hkx V]
  have a0 := norm_nonneg (s X)
  have v0 := norm_nonneg V
  have Sm : Sb M (h / 2) ‖s X‖ ‖V'‖ ≤ Sb M (h / 2) ‖s X‖ (‖V‖ + h * ‖n b X‖) := by unfold Sb; gcongr
  have Um : Ub M (h / 2) ‖s X‖ ‖V'‖ ≤ Ub M (h / 2) ‖s X‖ (‖V‖ + h * ‖n b X‖) := by unfold Ub; gcongr
  have U0 := Ub_nonneg M0 τ0 a0 (norm_nonneg V')
  have U1 := Ub_nonneg M0 τ0 a0 v0
  have M30 := Q.M30
  have ev : ‖(fl s (h / 2) (X, V')).2 - w‖ ≤ Eb M M₃ h ‖s X‖ ‖V‖ ‖n b X‖ ‖K b X V - K b y V‖ ‖n b X - n b y‖ kx ky := by
    refine r2.trans ?_
    have d : ‖(K b X - K b y) V‖ = ‖K b X V - K b y V‖ := rfl
    unfold Eb
    rw [d, h2]
    gcongr
  have ep : ‖(fl s (h / 2) (X, V')).1 - (y + (h / 2) • w)‖ ≤ h / 2 * Eb M M₃ h ‖s X‖ ‖V‖ ‖n b X‖ ‖K b X V - K b y V‖ ‖n b X - n b y‖ kx ky +
      Pb M h ‖s X‖ ‖V‖ ‖n b X‖ := by
    refine r3.trans (add_le_add (mul_le_mul_of_nonneg_left ev τ0) ?_)
    unfold Pb; gcongr
  simp only at b0
  rw [norm_sub_rev, norm_sub_rev w] at b0
  obtain ⟨e, he⟩ : ∃ e, e = Eb M M₃ h ‖s X‖ ‖V‖ ‖n b X‖ ‖K b X V - K b y V‖ ‖n b X - n b y‖ kx ky := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = Pb M h ‖s X‖ ‖V‖ ‖n b X‖ := ⟨_, rfl⟩
  rw [← he] at ev ep ⊢
  rw [← hq] at ep ⊢
  have e00 : 0 ≤ e := (norm_nonneg _).trans ev
  have q00 : 0 ≤ q := by rw [hq]; have := Ub_nonneg M0 τ0 a0 (by positivity : 0 ≤ ‖V‖ + h * ‖n b X‖); unfold Pb; positivity
  refine b0.trans (mul_le_mul ?_ ?_ (by positivity) (by positivity))
  · calc _ ≤ Lx * ((h / 2 * e + q) + h / 2 * e) + Lv * e := by gcongr
      _ = _ := by ring
  · have v3 : ϑ / 2 * ‖V'‖ ^ 2 ≤ ϑ * ‖V‖ ^ 2 + ε₁ := by
      have := pow_le_pow_left₀ (norm_nonneg _) v1 2
      rw [norm_smul, norm_of_nonneg h0] at hε
      have k2 : ‖V'‖ ^ 2 ≤ 2 * ‖V‖ ^ 2 + 2 * (h * ‖n b X‖) ^ 2 := by nlinarith [sq_nonneg (‖V‖ - h * ‖n b X‖)]
      nlinarith [mul_le_mul_of_nonneg_left k2 θ0]
    rw [← exp_add, ← exp_add, ← exp_add, ← exp_add]
    exact exp_le_exp.mpr (by linarith)

/-- **Damping and noise at a fixed position.** -/
theorem mix_x (Q : Pot U s Ds m M M₃ x₀) (N : Btc p n K h η L ℓ) (G : Tf U k h ϑ Lx Lv B g) (h0 : 0 ≤ h) (hM : M * h ^ 2 ≤ 1 / 2)
    (c0 : 0 ≤ c) (c1 : c ≤ 1) (hσ : σ ^ 2 = 1 - c ^ 2) (k0 : 0 ≤ k) (k1 : k ≤ 5 / 8) (θ0 : 0 ≤ ϑ) (θ1 : 32 * ϑ ≤ 1)
    (D1 : (1 : ℝ) ≤ Module.finrank ℝ E) (hε : ∀ b x, ϑ * ‖h • n b x‖ ^ 2 ≤ ε₁) (x : E) :
    |∑ b, p b * ∫ u, Rf g c σ (fl s (h / 2) (x, K b x u + h • n b x)) ∂stdGaussian E - ∫ u, Rf g c σ (fl s (h / 2) (x, u)) ∂stdGaussian E| ≤
      14 * (h * Lx + Lv) * (h ^ 3 * η ^ 3) * exp (10 * ϑ * Module.finrank ℝ E + 2 * ε₁) * exp (ϑ * U x) := by
  have F := Q.fld
  have g1 := G.x0
  have g2 := G.v0
  have η0 := N.η0
  have τ0 : 0 ≤ h / 2 := by linarith
  have τM : M * (h / 2) ^ 2 ≤ 1 / 8 := by nlinarith
  have hW : ∀ y z, |Rf g c σ (fl s (h / 2) (x, y)) - Rf g c σ (fl s (h / 2) (x, z))| ≤
      ‖y - z‖ * ((11 / 10 * h * Lx + 17 / 15 * Lv) * (exp (ϑ * Module.finrank ℝ E) * exp (ϑ * U x)) * exp (ϑ / 2 * ‖z‖ ^ 2)) := fun y z => by
    refine (G.rf Q h0 hM c0 c1 hσ k0 k1 θ0 θ1 (fl s (h / 2) (x, y)) x z).trans ?_
    have S1 : Seg s (fun r => (fl s r (x, y)).1) (fun r => (fl s r (x, y)).2) := ⟨fun r => fl_pos F _ r, fun r => fl_vel F _ r⟩
    have S2 : Seg s (fun r => (fl s r (x, z)).1) (fun r => (fl s r (x, z)).2) := ⟨fun r => fl_pos F _ r, fun r => fl_vel F _ r⟩
    obtain ⟨a1, a2⟩ := start_sep S1 S2 (by simp only [fl_zero F]) Q.T.M0.le Q.lip τ0 τM
    simp only [fl_zero F] at a1 a2
    calc _ ≤ (Lx * (16 / 15 * (h / 2) * ‖y - z‖ + h / 2 * (17 / 15 * ‖y - z‖)) + Lv * (17 / 15 * ‖y - z‖)) *
          (exp (ϑ * Module.finrank ℝ E) * (exp (ϑ * U x) * exp (ϑ / 2 * ‖z‖ ^ 2))) := by gcongr
      _ = _ := by ring
  have cφ : Continuous fun u => Rf g c σ (fl s (h / 2) (x, u)) :=
    cont_loc fun z => ⟨_, fun y => (hW y z).trans (le_of_eq (mul_comm _ _))⟩
  have r := (N.nz x).mix (ε := 9 * ϑ * Module.finrank ℝ E + 2 * ε₁) cφ (fun u => Rf_bd G.bd _) (by positivity) θ0 θ1 hW fun b => by
    have := hε b x
    nlinarith [mul_le_mul_of_nonneg_left D1 θ0]
  refine r.trans ?_
  have e : exp (10 * ϑ * Module.finrank ℝ E + 2 * ε₁) = exp (ϑ * Module.finrank ℝ E) * exp (9 * ϑ * Module.finrank ℝ E + 2 * ε₁) := by
    rw [← exp_add]; congr 1; ring
  rw [e]
  have q0 : 0 ≤ h ^ 3 * η ^ 3 * (exp (ϑ * Module.finrank ℝ E) * exp (9 * ϑ * Module.finrank ℝ E + 2 * ε₁) * exp (ϑ * U x)) := by positivity
  have q1 : 12 * (11 / 10 * h * Lx + 17 / 15 * Lv) ≤ 14 * (h * Lx + Lv) := by nlinarith [mul_nonneg h0 g1]
  calc _ = 12 * (11 / 10 * h * Lx + 17 / 15 * Lv) *
        (h ^ 3 * η ^ 3 * (exp (ϑ * Module.finrank ℝ E) * exp (9 * ϑ * Module.finrank ℝ E + 2 * ε₁) * exp (ϑ * U x))) := by ring
    _ ≤ 14 * (h * Lx + Lv) * (h ^ 3 * η ^ 3 * (exp (ϑ * Module.finrank ℝ E) * exp (9 * ϑ * Module.finrank ℝ E + 2 * ε₁) * exp (ϑ * U x))) :=
        mul_le_mul_of_nonneg_right q1 q0
    _ = _ := by ring

/-- The bound on the error of one step without the weight. -/
noncomputable def del (M M₃ h η L ℓ D Lx Lv : ℝ) : ℝ :=
  h ^ 3 * ((h * Lx + Lv) * (M * √(M * D) / 3 + 2 / 5 * (M₃ * D) + 3 / 5 * (η ^ 2 * √(M * D)) + ℓ * √(M * D) / 5 + 14 * η ^ 3) + M * √D * Lx / 6) +
    2 / 9 * (h * Lx + Lv) * (L * (√(M * D) * √D)) * h ^ 2

/-- **One step from the target.** The mean of a test function after one step differs from its mean under the target by at most `del`, up to the
factor of the weight, which is one for `ϑ = 0`. -/
theorem one_step [MeasurableSpace β] [MeasurableSingletonClass β] {ν : Measure β} [IsProbabilityMeasure ν] {pr : Measure E}
    (Q : Pot U s Ds m M M₃ x₀) (hp : pr = volume.tilted fun x => -U x) (N : Btc (fun b => ν.real {b}) n K h η L ℓ) (G : Tf U k h ϑ Lx Lv B g)
    (h0 : 0 ≤ h) (hM : M * h ^ 2 ≤ 1 / 2) (hη : h * η ≤ 1) (c0 : 0 ≤ c) (c1 : c ≤ 1) (hσ : σ ^ 2 = 1 - c ^ 2) (k0 : 0 ≤ k) (k1 : k ≤ 5 / 8)
    (θ0 : 0 ≤ ϑ) (θ1 : 32 * ϑ ≤ 1) (D1 : (1 : ℝ) ≤ Module.finrank ℝ E) (ε0 : 0 ≤ ε₁) (hε : ∀ b x, ϑ * ‖h • n b x‖ ^ 2 ≤ ε₁) :
    |∫ z, (∫ y, g y ∂rk (ν.prod (stdGaussian E)) (Fs s n K h c σ) z) ∂pr.prod (stdGaussian E) - ∫ z, g z ∂pr.prod (stdGaussian E)| ≤
      exp (12 * ϑ * Module.finrank ℝ E + 2 * ε₁) * del M M₃ h η L ℓ (Module.finrank ℝ E) Lx Lv := by
  haveI := NearMom.prob Q.T Q.zero Q.gr hp
  have F := Q.fld
  have cs := Q.T.cont
  have M0 := Q.T.M0
  have g1 := G.x0
  have g2 := G.v0
  have cg := G.cont h0
  have cR := G.rf_cont Q h0 hM c0 c1 hσ k0 k1 θ0 θ1
  have bR := Rf_bd (c := c) (σ := σ) G.bd
  have p0 := (N.nz x₀).p0
  have p1 := (N.nz x₀).p1
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = pr.prod (stdGaussian E) := ⟨_, rfl⟩
  haveI : IsProbabilityMeasure ρ := by rw [hρ]; infer_instance
  have me := mean_err Q hp (P := h * Lx + Lv) (Lx := Lx) θ0 θ1 D1 h0 N.η0 N.L0 N.ℓ0 (by positivity) g1 hM hη
  rw [← hρ] at me ⊢
  have mF := Fs_meas (h := h) (c := c) (σ := σ) cs N.cn N.cK
  have e1 : ∀ z, ∫ y, g y ∂rk (ν.prod (stdGaussian E)) (Fs s n K h c σ) z = ∑ b, ν.real {b} * Rf g c σ (Y s n K h b z) := fun z => by
    have mz : Measurable fun o : β × E => g (Fs s n K h c σ (z, o)) := cg.measurable.comp (mF.comp measurable_prodMk_left)
    rw [int_rk mF cg.measurable, integral_prod _ (NearTele.int_bdd mz fun _ => G.bd _), integral_fintype .of_finite]
    rfl
  have flow : ∀ (t : ℝ) {f : E × E → ℝ}, Measurable f → ∫ w, f (fl s t w) ∂ρ = ∫ w, f w ∂ρ := fun t f mf => by
    have P := fl_pres F Q.gr hp t
    rw [← hρ] at P
    calc _ = ∫ y, f y ∂(ρ.map (fl s t)) := (integral_map P.measurable.aemeasurable mf.aestronglyMeasurable).symm
      _ = _ := by rw [P.map_eq]
  have cY : Continuous fun z => ∑ b, ν.real {b} * Rf g c σ (Y s n K h b z) :=
    continuous_finsetSum _ fun b _ => (cR.comp (Y_cont cs N.cn N.cK b)).const_mul _
  have cB : ∀ b, Continuous fun w : E × E => Rf g c σ (fl s (h / 2) (w.1, K b w.1 w.2 + h • n b w.1)) := fun b =>
    cR.comp ((fl_cont F _).comp (continuous_fst.prodMk ((((N.cK b).comp continuous_fst).clm_apply continuous_snd).add
      (((N.cn b).comp continuous_fst).const_smul h))))
  have cSB : Continuous fun w : E × E => ∑ b, ν.real {b} * Rf g c σ (fl s (h / 2) (w.1, K b w.1 w.2 + h • n b w.1)) :=
    continuous_finsetSum _ fun b _ => (cB b).const_mul _
  have cH : Continuous fun w => Rf g c σ (fl s (h / 2) w) := cR.comp (fl_cont F _)
  have bS : ∀ f : β → ℝ, (∀ b, |f b| ≤ B) → |∑ b, ν.real {b} * f b| ≤ B := fun f hf => by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ b, ν.real {b} * B := sum_le_sum fun b _ => by rw [abs_mul, abs_of_nonneg (p0 b)]; exact mul_le_mul_of_nonneg_left (hf b) (p0 b)
      _ = B := by rw [← sum_mul, p1, one_mul]
  have iA : Integrable (fun w => ∑ b, ν.real {b} * Rf g c σ (Y s n K h b (fl s (-(h / 2)) w))) ρ :=
    NearTele.int_bdd (a := ρ) (cY.comp (fl_cont F (-(h / 2)))).measurable fun w => bS _ fun b => bR _
  have iB := NearTele.int_bdd (a := ρ) cSB.measurable fun w => bS _ fun b => bR _
  have iH := NearTele.int_bdd (a := ρ) cH.measurable fun w => bR _
  have e2 : ∫ z, (∫ y, g y ∂rk (ν.prod (stdGaussian E)) (Fs s n K h c σ) z) ∂ρ =
      ∫ w, ∑ b, ν.real {b} * Rf g c σ (Y s n K h b (fl s (-(h / 2)) w)) ∂ρ := by
    simp only [e1]
    exact (flow (-(h / 2)) cY.measurable).symm
  have e3 : ∫ z, g z ∂ρ = ∫ w, Rf g c σ (fl s (h / 2) w) ∂ρ := by
    rw [flow (h / 2) cR.measurable, hρ]; exact (rf_inv hσ cg G.bd cR).symm
  -- the error along the motion
  have q1 : |∫ w, ∑ b, ν.real {b} * Rf g c σ (Y s n K h b (fl s (-(h / 2)) w)) ∂ρ -
      ∫ w : E × E, ∑ b, ν.real {b} * Rf g c σ (fl s (h / 2) (w.1, K b w.1 w.2 + h • n b w.1)) ∂ρ| ≤ exp (ϑ * Module.finrank ℝ E + ε₁) *
      (((h * Lx + Lv) * (h ^ 3 * (M * √(M * Module.finrank ℝ E) / 3 + 2 / 5 * (M₃ * Module.finrank ℝ E) +
        3 / 5 * (η ^ 2 * √(M * Module.finrank ℝ E)) + ℓ * √(M * Module.finrank ℝ E) / 5) +
        2 / 9 * (L * (√(M * Module.finrank ℝ E) * √(Module.finrank ℝ E))) * h ^ 2) +
        Lx * (h ^ 3 * (M * √(Module.finrank ℝ E) / 6))) * exp (4 * ϑ * Module.finrank ℝ E)) := by
    rw [← integral_sub iA iB, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (me.1.const_mul (exp (ϑ * Module.finrank ℝ E + ε₁))) (.of_forall fun w => ?_)).trans ?_
    · obtain ⟨X, V⟩ := w
      obtain ⟨y, hy⟩ : ∃ y, y = mid h (fl s (-(h / 2)) (X, V)) := ⟨_, rfl⟩
      obtain ⟨kx, kx0, kx1, kx2⟩ := (N.nz X).k
      obtain ⟨ky, ky0, ky1, ky2⟩ := (N.nz y).k
      have d := fun b => diff_b Q N G h0 hM c0 c1 hσ k0 k1 θ0 θ1 b X V hy (kx1 b) (ky0 b) (ky1 b) (hε b X)
      obtain ⟨b₀⟩ : Nonempty β := by
        by_contra hn
        rw [not_nonempty_iff] at hn
        simp at p1
      have v1 := sum_ev (M₃ := M₃) p0 p1 (norm_nonneg (s X)) (norm_nonneg V) M0.le Q.M30 h0 N.η0 N.L0 N.ℓ0 hM (N := fun b => ‖n b X‖)
        (dK := fun b => ‖K b X V - K b y V‖) (dn := fun b => ‖n b X - n b y‖) (fun b => norm_nonneg _) (N.nz X).n2 kx2 ky2
        (norm_nonneg (X - y)) (d b₀).1 (N.lipK X y V) (N.lipn X y)
      have v2 := sum_pv (a := ‖s X‖) p0 p1 (norm_nonneg V) M0.le h0 N.η0 hM (N := fun b => ‖n b X‖) (fun b => norm_nonneg _) (N.nz X).n2
      obtain ⟨W, hW⟩ : ∃ W, W = exp (ϑ * Module.finrank ℝ E + ε₁) * (exp (ϑ * U X) * exp (ϑ * ‖V‖ ^ 2)) := ⟨_, rfl⟩
      have W0 : 0 ≤ W := by rw [hW]; positivity
      rw [← sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      calc _ ≤ ∑ b, ((h * Lx + Lv) * W * (ν.real {b} * Eb M M₃ h ‖s X‖ ‖V‖ ‖n b X‖ ‖K b X V - K b y V‖ ‖n b X - n b y‖ (kx b) (ky b)) +
            Lx * W * (ν.real {b} * Pb M h ‖s X‖ ‖V‖ ‖n b X‖)) := sum_le_sum fun b _ => by
              rw [← mul_sub, norm_mul, norm_of_nonneg (p0 b), Real.norm_eq_abs]
              have := mul_le_mul_of_nonneg_left (d b).2 (p0 b)
              rw [← hW] at this
              refine this.trans (le_of_eq (by ring))
        _ = (h * Lx + Lv) * W * ∑ b, ν.real {b} * Eb M M₃ h ‖s X‖ ‖V‖ ‖n b X‖ ‖K b X V - K b y V‖ ‖n b X - n b y‖ (kx b) (ky b) +
            Lx * W * ∑ b, ν.real {b} * Pb M h ‖s X‖ ‖V‖ ‖n b X‖ := by rw [sum_add_distrib, mul_sum, mul_sum]
        _ ≤ (h * Lx + Lv) * W * Ev M M₃ h η L ℓ ‖s X‖ ‖V‖ + Lx * W * Pv M h η ‖s X‖ ‖V‖ := by gcongr
        _ = _ := by rw [hW]; ring
    · rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left me.2 (exp_pos _).le
  -- damping and noise
  obtain ⟨iU, bU⟩ := Q.exp_U hp (t := ϑ) θ0 (by linarith)
  have q2 : |∫ w : E × E, ∑ b, ν.real {b} * Rf g c σ (fl s (h / 2) (w.1, K b w.1 w.2 + h • n b w.1)) ∂ρ - ∫ w, Rf g c σ (fl s (h / 2) w) ∂ρ| ≤
      14 * (h * Lx + Lv) * (h ^ 3 * η ^ 3) * exp (10 * ϑ * Module.finrank ℝ E + 2 * ε₁) * exp (2 * ϑ * Module.finrank ℝ E) := by
    have jB := iB
    have jH := iH
    rw [hρ] at jB jH ⊢
    rw [integral_prod _ jB, integral_prod _ jH, ← integral_sub jB.integral_prod_left jH.integral_prod_left, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (iU.const_mul (14 * (h * Lx + Lv) * (h ^ 3 * η ^ 3) * exp (10 * ϑ * Module.finrank ℝ E + 2 * ε₁)))
      (.of_forall fun x => ?_)).trans ?_
    · have k := mix_x Q N G h0 hM c0 c1 hσ k0 k1 θ0 θ1 D1 hε x
      have i : ∀ b, Integrable (fun u => ν.real {b} * Rf g c σ (fl s (h / 2) (x, K b x u + h • n b x))) (stdGaussian E) := fun b =>
        (NearTele.int_bdd ((cB b).comp (by fun_prop : Continuous fun u : E => (x, u))).measurable fun _ => bR _).const_mul _
      have e : ∫ u, ∑ b, ν.real {b} * Rf g c σ (fl s (h / 2) (x, K b x u + h • n b x)) ∂stdGaussian E =
          ∑ b, ν.real {b} * ∫ u, Rf g c σ (fl s (h / 2) (x, K b x u + h • n b x)) ∂stdGaussian E := by
        rw [integral_finsetSum _ fun b _ => i b]
        exact sum_congr rfl fun b _ => integral_const_mul _ _
      rw [Real.norm_eq_abs]
      change |∫ u, ∑ b, ν.real {b} * Rf g c σ (fl s (h / 2) (x, K b x u + h • n b x)) ∂stdGaussian E -
        ∫ u, Rf g c σ (fl s (h / 2) (x, u)) ∂stdGaussian E| ≤ _
      rw [e]; exact k
    · rw [integral_const_mul]
      have := N.η0
      exact mul_le_mul_of_nonneg_left bU (by positivity)
  rw [e2, e3]
  refine (abs_sub_le _ _ _).trans ((add_le_add q1 q2).trans ?_)
  have η0 := N.η0
  have L0 := N.L0
  have ℓ0 := N.ℓ0
  have M30 := Q.M30
  obtain ⟨P, hP⟩ : ∃ P, P = h ^ 3 * ((h * Lx + Lv) * (M * √(M * Module.finrank ℝ E) / 3 + 2 / 5 * (M₃ * Module.finrank ℝ E) +
      3 / 5 * (η ^ 2 * √(M * Module.finrank ℝ E)) + ℓ * √(M * Module.finrank ℝ E) / 5) + M * √(Module.finrank ℝ E) * Lx / 6) +
      2 / 9 * (h * Lx + Lv) * (L * (√(M * Module.finrank ℝ E) * √(Module.finrank ℝ E))) * h ^ 2 := ⟨_, rfl⟩
  have P0 : 0 ≤ P := by rw [hP]; positivity
  have x1 : exp (ϑ * Module.finrank ℝ E + ε₁) * exp (4 * ϑ * Module.finrank ℝ E) ≤ exp (12 * ϑ * Module.finrank ℝ E + 2 * ε₁) := by
    rw [← exp_add]; exact exp_le_exp.mpr (by nlinarith [mul_nonneg θ0 (by linarith : (0 : ℝ) ≤ Module.finrank ℝ E)])
  have x2 : exp (10 * ϑ * Module.finrank ℝ E + 2 * ε₁) * exp (2 * ϑ * Module.finrank ℝ E) = exp (12 * ϑ * Module.finrank ℝ E + 2 * ε₁) := by
    rw [← exp_add]; congr 1; ring
  calc _ = exp (ϑ * Module.finrank ℝ E + ε₁) * exp (4 * ϑ * Module.finrank ℝ E) * P + 14 * (h * Lx + Lv) * (h ^ 3 * η ^ 3) *
        (exp (10 * ϑ * Module.finrank ℝ E + 2 * ε₁) * exp (2 * ϑ * Module.finrank ℝ E)) := by rw [hP]; ring
    _ ≤ exp (12 * ϑ * Module.finrank ℝ E + 2 * ε₁) * P + 14 * (h * Lx + Lv) * (h ^ 3 * η ^ 3) * exp (12 * ϑ * Module.finrank ℝ E + 2 * ε₁) := by
        rw [x2]; exact add_le_add_left (mul_le_mul_of_nonneg_right x1 P0) _
    _ = _ := by rw [hP]; unfold del; ring

end RTS.NearStep
