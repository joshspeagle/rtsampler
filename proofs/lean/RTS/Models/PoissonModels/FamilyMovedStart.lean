import RTS.Models.PoissonModels.FamilyLogDensityMoments

/-!
# Derivatives of the expectation from a moved start, for a family (paper: `lem:poisson`)

Fourth module for `MdlDrv`. The expectation from the start `z + w` is `E[exp (Lam(w)) φ(z_n, w)]` (`KineticChain.integral_moved`).

* `diff_moved` is qualitative and concerns one force with bounded derivatives: this function is smooth at `w = 0`, and all derivatives
  pass under the expectation. The bounds of the force are used for the domination only.
* `estimate` is quantitative, with a constant that does not depend on the force. At `w = 0` the log-density vanishes, so its exponential
  moments are not needed, and polynomial moments of its derivatives (`MdlDrvLam.Lam_moment`) are enough.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal ContDiff

namespace RTS.MdlDrvDiff

open ShiftedNoise KineticChain DerivNorm SmoothTools ChainBounds ChainSmooth MdlDrvLam

/-- The constant of `dn_exp_mul`. -/
noncomputable def Cx (k : ℕ) : ℝ := (k + 1) * 2 ^ k * ((k + 1) * k.factorial)

theorem Cx_nonneg (k : ℕ) : 0 ≤ Cx k := by unfold Cx; positivity

/-- Derivatives of `exp f · g`. -/
theorem dn_exp_mul {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {f g : Z → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (k : ℕ) (w : Z) :
    dn k (fun w => exp (f w) * g w) w ≤ Cx k * (exp (f w) * (1 + dn k f w) ^ k * dn k g w) := by
  refine (dn_mul (Real.contDiff_exp.comp hf) hg k w).trans ?_
  have d1 := dn_nonneg k g w
  calc _ ≤ (k + 1) * 2 ^ k * (((k + 1) * k.factorial * (exp (f w) * (1 + dn k f w) ^ k)) * dn k g w) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (dn_exp hf k w) d1) (by positivity)
    _ = _ := by rw [Cx]; ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {s : E → E} {S : ℕ → ℝ} {γ : ℝ}

set_option maxHeartbeats 1000000 in
/-- **Differentiation under the expectation** for one force with bounded derivatives. `φ z' w` stands for the test function at the end
point `z'` moved by the end of the schedule, and `W` dominates its derivatives for `‖w‖ < 1`. -/
theorem diff_moved (hs : Force s S) (hγ : 0 < γ) {n : ℕ} {h M : ℝ} (h0 : 0 < h) (h1 : h ≤ 1) (hn : n * h ≤ 1) (hM : 0 ≤ M)
    {a c : ℕ → (E × E) →L[ℝ] E} (hG : Good n h M a c) (z : E × E) {φ : E × E → E × E → ℝ} {W : E × E → ℝ}
    (mφ : ∀ w, Measurable fun z' => φ z' w) (cφ : ∀ z', ContDiff ℝ ∞ (φ z')) (mW : Measurable W)
    (hA : ∀ i, ∃ A, 0 ≤ A ∧ ∀ z', ∀ w ∈ Metric.ball (0 : E × E) 1, dn i (φ z') w ≤ A * W z')
    (hW : ∫⁻ o, ENNReal.ofReal (W (pth s γ h z n o) ^ 2) ∂PN E < ⊤) :
    ContDiffAt ℝ ∞ (fun w => ∫ o, exp (Lam s γ h a c z w n o) * φ (pth s γ h z n o) w ∂PN E) 0 ∧
      ∀ i, iteratedFDeriv ℝ i (fun w => ∫ o, exp (Lam s γ h a c z w n o) * φ (pth s γ h z n o) w ∂PN E) 0 =
        ∫ o, iteratedFDeriv ℝ i (fun w => exp (Lam s γ h a c z w n o) * φ (pth s γ h z n o) w) 0 ∂PN E := by
  have cL := fun o => contDiff_Lam (γ := γ) hs h a c z n o
  have cG : ∀ o, ContDiff ℝ ∞ fun w => exp (Lam s γ h a c z w n o) * φ (pth s γ h z n o) w := fun o =>
    (Real.contDiff_exp.comp (cL o)).mul (cφ _)
  have mp : Measurable (pth s γ h z n) := (measurable_pth hs.smooth.continuous z n).mono (past_le n) le_rfl
  have mG : ∀ w, Measurable fun o => exp (Lam s γ h a c z w n o) * φ (pth s γ h z n o) w := fun w =>
    ((measurable_Lam hs.smooth.continuous z w n).mono (past_le n) le_rfl).exp.mul ((mφ w).comp mp)
  choose A A0 hA using hA
  have dom : ∀ i, ∃ (Q : ℝ) (T : ℝ), 0 ≤ Q ∧ ∀ o, ∀ w ∈ Metric.ball (0 : E × E) 1,
      ‖iteratedFDeriv ℝ i (fun w => exp (Lam s γ h a c z w n o) * φ (pth s γ h z n o) w) w‖ ≤
        Q * (exp (T * ∑ j ∈ range n, ‖o j‖) + W (pth s γ h z n o) ^ 2) := by
    intro i
    have C0 := Ce_nonneg (γ := γ) hs hγ hM i
    have X0 := Cx_nonneg i
    have Ai := A0 i
    refine ⟨Cx i * i.factorial * exp (1 + Cq S γ M i * 4) * A i, 2 * (4 * ((i + 1) * Ce S γ M i)), by positivity, ?_⟩
    intro o w hw
    have w1 : 1 + ‖w‖ ≤ 2 := by have := mem_ball_zero_iff.mp hw; linarith
    have w0 := norm_nonneg w
    obtain ⟨G₀, hG₀⟩ : ∃ G₀, G₀ = ∑ j ∈ range n, ‖o j‖ := ⟨_, rfl⟩
    have G0 : 0 ≤ G₀ := by rw [hG₀]; exact sum_nonneg fun _ _ => norm_nonneg _
    have m1 : dn i (Mar s γ h a c z n o) w ≤ (i + 1) * Ce S γ M i * 2 * G₀ :=
      (Mar_crude hs hγ h0 h1 hM hG z o i w).trans (by rw [← hG₀]; gcongr)
    have m2 : dn i (Qua s γ h a c z n o) w ≤ Cq S γ M i * 4 :=
      (Qua_bound hs hγ h0 hn hM hG z o i w).trans (by
        have : (1 + ‖w‖) ^ 2 ≤ 4 := by nlinarith
        have : 0 ≤ Cq S γ M i := by unfold Cq; positivity
        gcongr)
    have m3 : Lam s γ h a c z w n o ≤ (i + 1) * Ce S γ M i * 2 * G₀ :=
      (Lam_le h a c z w n o).trans ((neg_le_abs _).trans ((norm_le_dn i _ w).trans m1))
    have m4 := (dn_Lam (γ := γ) hs h a c z n o i w).trans (add_le_add m1 m2)
    have d0 := dn_nonneg i (fun w => Lam s γ h a c z w n o) w
    have d1 := dn_nonneg i (φ (pth s γ h z n o)) w
    refine (le_dn le_rfl _ w).trans ((dn_exp_mul (cL o) (cφ _) i w).trans ?_)
    have x : exp (Lam s γ h a c z w n o) * (1 + dn i (fun w => Lam s γ h a c z w n o) w) ^ i ≤
        i.factorial * exp (1 + Cq S γ M i * 4) * exp (4 * ((i + 1) * Ce S γ M i) * G₀) := by
      calc _ ≤ exp (Lam s γ h a c z w n o) * (i.factorial * exp (1 + dn i (fun w => Lam s γ h a c z w n o) w)) := by
            gcongr; exact pow_le_exp d0 i
        _ = i.factorial * exp (Lam s γ h a c z w n o + (1 + dn i (fun w => Lam s γ h a c z w n o) w)) := by
            rw [exp_add (Lam s γ h a c z w n o)]; ring
        _ ≤ i.factorial * exp ((1 + Cq S γ M i * 4) + 4 * ((i + 1) * Ce S γ M i) * G₀) :=
            mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by positivity)
        _ = _ := by rw [exp_add (1 + Cq S γ M i * 4)]; ring
    have y := hA i (pth s γ h z n o) w hw
    have sqe : exp (2 * (4 * ((i + 1) * Ce S γ M i)) * G₀) = exp (4 * ((i + 1) * Ce S γ M i) * G₀) ^ 2 := by
      rw [← exp_natCast_mul]; congr 1; push_cast; ring
    rw [← hG₀, sqe]
    have u0 := exp_pos (4 * ((i + 1) * Ce S γ M i) * G₀)
    generalize exp (4 * ((i + 1) * Ce S γ M i) * G₀) = u at x u0 ⊢
    calc _ ≤ Cx i * (i.factorial * exp (1 + Cq S γ M i * 4) * u * (A i * W (pth s γ h z n o))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul x y d1 (by positivity)) X0
      _ = (Cx i * i.factorial * exp (1 + Cq S γ M i * 4) * A i) * (u * W (pth s γ h z n o)) := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          nlinarith [sq_nonneg (u - W (pth s γ h z n o)), sq_nonneg u, sq_nonneg (W (pth s γ h z n o))]
  choose Q T Q0 hQ using dom
  have hi : ∀ i, Integrable (fun o => Q i * (exp (T i * ∑ j ∈ range n, ‖o j‖) + W (pth s γ h z n o) ^ 2)) (PN E) := by
    intro i
    have ms : Measurable fun o : ℕ → E => ∑ j ∈ range n, ‖o j‖ :=
      Finset.measurable_fun_sum _ fun j _ => (measurable_pi_apply j).norm
    have i1 : Integrable (fun o : ℕ → E => Real.exp (T i * ∑ j ∈ range n, ‖o j‖)) (PN E) := by
      refine ⟨(ms.const_mul (T i)).exp.aestronglyMeasurable, ?_⟩
      exact (hasFiniteIntegral_iff_ofReal (.of_forall fun o => (Real.exp_pos _).le)).mpr (exp_norm_sum (T i) n)
    have i2 : Integrable (fun o : ℕ → E => W (pth s γ h z n o) ^ 2) (PN E) := by
      refine ⟨((mW.comp mp).pow_const 2).aestronglyMeasurable, ?_⟩
      exact (hasFiniteIntegral_iff_ofReal (.of_forall fun o => sq_nonneg _)).mpr hW
    exact (i1.add i2).const_mul _
  exact smooth_integral (μ := PN E) (F := fun o w => exp (Lam s γ h a c z w n o) * φ (pth s γ h z n o) w) mG cG hi
    (x := 0) hQ

variable (E) in
/-- **All derivatives of the expectation from a moved start**, with a constant that does not depend on the force. The function `g ≥ 1`
bounds the derivatives of the force up to the order `k`. Its moment of order `4k + 4` along the path and the second moment of `U`
at the end point are at most `Y`. -/
theorem estimate (hγ : 0 < γ) {M : ℝ} (hM : 0 ≤ M) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : E → E) (S : ℕ → ℝ), Force s S →
    ∀ (n : ℕ) (h : ℝ) (a c : ℕ → (E × E) →L[ℝ] E) (z : E × E), 0 < h → h ≤ 1 → n * h ≤ 1 → Good n h M a c →
    ∀ (g : E × E → ℝ) (Y : ℝ), Measurable g → (∀ z', 1 ≤ g z') →
      (∀ i, 1 ≤ i → i ≤ k → ∀ z' : E × E, ‖iteratedFDeriv ℝ i s z'.1‖ ≤ g z') → 1 ≤ Y →
      (∀ j < n, ∫⁻ o, ENNReal.ofReal (g (pth s γ h z j o) ^ (2 * (2 * k + 2))) ∂PN E ≤ ENNReal.ofReal Y) →
    ∀ (φ : E × E → E × E → ℝ) (W U : E × E → ℝ) (A : ℝ), (∀ w, Measurable fun z' => φ z' w) →
      (∀ z', ContDiff ℝ ∞ (φ z')) → Measurable W → Measurable U → 0 ≤ A →
      (∀ i, ∃ B, 0 ≤ B ∧ ∀ z', ∀ w ∈ Metric.ball (0 : E × E) 1, dn i (φ z') w ≤ B * W z') →
      ∫⁻ o, ENNReal.ofReal (W (pth s γ h z n o) ^ 2) ∂PN E < ⊤ →
      (∀ z', dn k (φ z') 0 ≤ A * U z') →
      ∫⁻ o, ENNReal.ofReal (U (pth s γ h z n o) ^ 2) ∂PN E ≤ ENNReal.ofReal Y →
      ContDiffAt ℝ ∞ (fun w => ∫ o, exp (Lam s γ h a c z w n o) * φ (pth s γ h z n o) w ∂PN E) 0 ∧
        dn k (fun w => ∫ o, exp (Lam s γ h a c z w n o) * φ (pth s γ h z n o) w ∂PN E) 0 ≤ C * A * Y := by
  obtain ⟨C₁, C10, hC₁⟩ := Lam_moment E hγ hM k k
  have X0 := Cx_nonneg k
  refine ⟨(k + 1) * (Cx k * (C₁ + 1)), by positivity, ?_⟩
  intro s S hs n h a c z h0 h1 hn hG g Y mg g1 hg Y1 hY φ W U A mφ cφ mW mU A0 hB hW hU hY2
  obtain ⟨sm, der⟩ := diff_moved hs hγ h0 h1 hn hM hG z mφ cφ mW hB hW
  refine ⟨sm, ?_⟩
  have Y0 : 0 ≤ Y := by linarith
  have cL := fun o => contDiff_Lam (γ := γ) hs h a c z n o
  have mp : Measurable (pth s γ h z n) := (measurable_pth hs.smooth.continuous z n).mono (past_le n) le_rfl
  have mU2 : Measurable fun o => ENNReal.ofReal (U (pth s γ h z n o) ^ 2) :=
    ((mU.comp mp).pow_const 2).ennreal_ofReal
  rw [show (k + 1) * (Cx k * (C₁ + 1)) * A * Y = (k + 1) * (Cx k * A * (C₁ * Y + Y)) by ring]
  refine dn_le fun i hik => ?_
  rw [der i]
  refine (norm_integral_le_lintegral_norm _).trans ?_
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  calc _ ≤ ∫⁻ o, ENNReal.ofReal (Cx k * A) * (ENNReal.ofReal ((1 + dn k (fun w => Lam s γ h a c z w n o) 0) ^
        (2 * k + 2)) + ENNReal.ofReal (U (pth s γ h z n o) ^ 2)) ∂PN E := by
        refine lintegral_mono fun o => ?_
        have d0 := dn_nonneg k (fun w => Lam s γ h a c z w n o) 0
        have u := hU (pth s γ h z n o)
        have b := (le_dn hik _ 0).trans (dn_exp_mul (cL o) (cφ (pth s γ h z n o)) k 0)
        rw [Lam_zero, exp_zero, one_mul] at b
        rw [← ENNReal.ofReal_add (by positivity) (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal (b.trans ?_)
        generalize dn k (fun w => Lam s γ h a c z w n o) 0 = m at d0 ⊢
        generalize U (pth s γ h z n o) = v at u ⊢
        have p1 : ((1 + m) ^ k) ^ 2 ≤ (1 + m) ^ (2 * k + 2) := by
          rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by omega)
        calc _ ≤ Cx k * ((1 + m) ^ k * (A * v)) := by gcongr
          _ = Cx k * A * ((1 + m) ^ k * v) := by ring
          _ ≤ _ := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              nlinarith [sq_nonneg ((1 + m) ^ k - v), sq_nonneg v, sq_nonneg ((1 + m) ^ k)]
    _ = ENNReal.ofReal (Cx k * A) * (∫⁻ o, ENNReal.ofReal ((1 + dn k (fun w => Lam s γ h a c z w n o) 0) ^
        (2 * k + 2)) ∂PN E + ∫⁻ o, ENNReal.ofReal (U (pth s γ h z n o) ^ 2) ∂PN E) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_right _ mU2]
    _ ≤ ENNReal.ofReal (Cx k * A) * (ENNReal.ofReal (C₁ * Y) + ENNReal.ofReal Y) := by
        gcongr
        exact hC₁ s S hs n h a c z h0 h1 hn hG g Y mg g1 hg Y1 hY
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) Y0, ← ENNReal.ofReal_mul (by positivity)]

end RTS.MdlDrvDiff
