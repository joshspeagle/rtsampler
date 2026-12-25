import RTS.Accuracy.Epochs.FixedBatchStep

/-!
# The energy decreases in every step of an epoch (paper: `thm:epochs`)

The bound of `ChainLyap.lyap_Pk` holds for the step with any given batch. The proof there treats the batches one by one, so
that no mean over the batches is needed.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal

namespace RTS.EpoDrift

open StepLyap ChainLyap KineticChain Schedules ChainStep StepSplitting RefreshExpansion KineticRefresh EpoStep

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {s g : E → E} {W : E → ℝ} {γ a κ K L C : ℝ}
  {Γ : Set E} {β : Type*} [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] {n : β → E → E}
  {S : β → E → E →L[ℝ] E} {Kh : ℝ → β → E → E →L[ℝ] E} {h₀ R : ℝ}

set_option maxHeartbeats 1000000 in
/-- **The energy decreases for every batch**, with constants that do not depend on the batch. -/
theorem lyap (H : Conf s g W γ a κ K L C) (N : Reg (Vq a W) Γ s n S Kh h₀ R) (h00 : 0 < h₀) {l : ℝ} (l0 : 0 ≤ l)
    (hl : ∀ x y, ‖s x - s y‖ ≤ l * ‖x - y‖) :
    ∃ κ' K' θ₀ h₁ : ℝ, 0 < κ' ∧ κ' ≤ 1 ∧ 0 ≤ K' ∧ 0 < θ₀ ∧ 0 < h₁ ∧ h₁ ≤ 1 ∧ h₁ ≤ h₀ ∧
    ∀ h, 0 < h → h ≤ h₁ → ∀ θ, 0 ≤ θ → θ ≤ θ₀ → ∀ (b : β) (z : E × E),
      ∫⁻ y, ENNReal.ofReal (exp (θ * Vq a W y)) ∂Pk s n (dirac b) Kh γ h z ≤
        ENNReal.ofReal (exp (θ * ((1 - κ' * h) * Vq a W z + K' * h))) := by
  have C0 := H.C0
  have γ0 := H.γ0
  have R0 := N.R0
  let M := 1 + C
  have M0 : 0 ≤ M := by positivity
  let R₁ := 2 * R * M + (M + l * M + R)
  have R10 : 0 ≤ R₁ := by positivity
  let R₂ := R + R₁ + γ ^ 2 * M + 2 * R * M + l * M + γ * (M + R)
  have R20 : 0 ≤ R₂ := by positivity
  obtain ⟨κ', K', θ₀, h₁, κ0, κ1, K0, θ00, h10, h11, F⟩ := step_lyap H R20
  refine ⟨κ', K', θ₀, min h₁ h₀, κ0, κ1, K0, θ00, by positivity, (min_le_left _ _).trans h11, min_le_right _ _,
    fun h hp hh θ θ0 θ1 b z => ?_⟩
  have hh1 := hh.trans (min_le_left _ _)
  have hh0 := hh.trans (min_le_right _ _)
  have h1 := hh1.trans h11
  have h2 : h ^ 2 ≤ h := by nlinarith
  have h4 : h ^ 4 ≤ h ^ 2 := by nlinarith [pow_nonneg hp.le 2, pow_le_one₀ (n := 2) hp.le h1]
  have mV := (Vq_cont H).measurable
  rw [lint_Pb N h b (by fun_prop)]
  obtain ⟨q1, tq⟩ := root H z
  obtain ⟨q, hq⟩ : ∃ q, q = √(1 + Vq a W z) := ⟨_, rfl⟩
  have nv := tq (H.bv z)
  have ns := tq (H.bs z)
  rw [← hq] at q1 nv ns
  have q0 : 0 ≤ q := by linarith
  have ca1 := ca_mem γ0 hp.le
  -- the decay factor
  have ca2 : |ca γ h - 1 + γ * h| ≤ γ ^ 2 * h ^ 2 := by
    have u0 : 0 ≤ γ * h := by positivity
    have lo := add_one_le_exp (-γ * h)
    have hi : exp (-γ * h) ≤ 1 - γ * h + (γ * h) ^ 2 := by
      rw [neg_mul, exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
      have x := add_one_le_exp (γ * h)
      have y : 0 ≤ 1 - γ * h + (γ * h) ^ 2 := by nlinarith [sq_nonneg (γ * h - 1)]
      calc 1 ≤ (1 - γ * h + (γ * h) ^ 2) * (γ * h + 1) := by nlinarith [pow_nonneg u0 3]
        _ ≤ _ := by gcongr
    unfold ca
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (γ * h)], by linarith⟩
  have ca3 : |ca γ h - 1| ≤ γ * h := by
    have lo := add_one_le_exp (-γ * h)
    have : ca γ h = exp (-γ * h) := rfl
    exact abs_le.mpr ⟨by linarith, by linarith [ca1.2, mul_pos γ0 hp]⟩
  obtain ⟨y, hy⟩ : ∃ y, y = mid h z := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = ChainStep.nv s n Kh h b z := ⟨_, rfl⟩
  have K1 := N.near hp hh0 h1 b y
  obtain ⟨k, hk⟩ : ∃ k, k = (Kh h b y - (1 : E →L[ℝ] E)) z.2 := ⟨_, rfl⟩
  have nk : ‖k‖ ≤ 2 * R * h ^ 2 * (M * q) := by
    rw [hk]; exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)
  have yx : ‖s y - s z.1‖ ≤ l * (h * (M * q)) := by
    refine (hl _ _).trans ?_
    gcongr
    have : y - z.1 = (h / 2) • z.2 := by rw [hy, mid]; abel
    rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc _ ≤ h / 2 * (M * q) := by gcongr
      _ ≤ _ := by have : 0 ≤ h * (M * q) := by positivity
                  linarith
  have nn := N.bn b y
  have ew : w = z.2 + k + h • (s y + n b y) := by
    rw [hw, ChainStep.nv, ← hy, hk, _root_.sub_apply]; simp
  have nw : ‖w - z.2‖ ≤ R₁ * h * q := by
    have : w - z.2 = k + h • (s z.1 + (s y - s z.1) + n b y) := by rw [ew]; module
    rw [this]
    have x1 := norm_add_le k (h • (s z.1 + (s y - s z.1) + n b y))
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp] at x1
    have x2 := norm_add₃_le (a := s z.1) (b := s y - s z.1) (c := n b y)
    have x3 : l * (h * (M * q)) ≤ l * (1 * (M * q)) := by gcongr
    have x4 : R ≤ R * q := le_mul_of_one_le_right R0 q1
    have x5 : h * ‖s z.1 + (s y - s z.1) + n b y‖ ≤ h * ((M + l * M + R) * q) := by
      gcongr; linarith
    have x6 : 2 * R * h ^ 2 * (M * q) ≤ 2 * R * h * (M * q) := by gcongr
    simp only [R₁]; linarith
  have rx : ‖(h / 2) • (w - z.2)‖ ≤ R₂ * h ^ 2 * q := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc _ ≤ h * (R₁ * h * q) := by gcongr; linarith
      _ = R₁ * h ^ 2 * q := by ring
      _ ≤ _ := by
        gcongr; simp only [R₂]
        have : 0 ≤ R + γ ^ 2 * M + 2 * R * M + l * M + γ * (M + R) := by positivity
        linarith
  obtain ⟨rv, hrv⟩ : ∃ rv, rv = (ca γ h - 1 + γ * h) • z.2 + ca γ h • k + (ca γ h * h) • (s y - s z.1) +
      ((ca γ h - 1) * h) • (s z.1 + n b y) := ⟨_, rfl⟩
  have nrv : ‖rv‖ ≤ R₂ * h ^ 2 * q := by
    rw [hrv]
    refine (norm_add₄_le).trans ?_
    rw [norm_smul, norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg ca1.1, abs_of_pos hp]
    have x1 : |ca γ h - 1 + γ * h| * ‖z.2‖ ≤ γ ^ 2 * h ^ 2 * (M * q) := by gcongr
    have x2 : ca γ h * ‖k‖ ≤ 1 * (2 * R * h ^ 2 * (M * q)) := by gcongr; exact ca1.2
    have x3 : ca γ h * h * ‖s y - s z.1‖ ≤ 1 * h * (l * (h * (M * q))) := by gcongr; exact ca1.2
    have x5 : ‖s z.1 + n b y‖ ≤ (M + R) * q := by
      have x4 : R ≤ R * q := le_mul_of_one_le_right R0 q1
      linarith [norm_add_le (s z.1) (n b y)]
    have x4 : |ca γ h - 1| * h * ‖s z.1 + n b y‖ ≤ γ * h * h * ((M + R) * q) := by gcongr
    have : 0 ≤ (R + R₁) * h ^ 2 * q := by positivity
    simp only [R₂]; linarith
  have σ2 : cs γ h ^ 2 ≤ 2 * γ * h := by
    have e : cs γ h ^ 2 = 1 - exp (-2 * γ * h) := by
      rw [cs, sq_sqrt]
      have : exp (-2 * γ * h) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [mul_pos γ0 hp])
      linarith
    rw [e]; linarith [add_one_le_exp (-2 * γ * h)]
  have := F h hp hh1 θ θ0 θ1 z (n b y) ((h / 2) • (w - z.2)) rv (cs γ h) 0
    (nn.trans (by simp only [R₂]
                  have : 0 ≤ R₁ + γ ^ 2 * M + 2 * R * M + l * M + γ * (M + R) := by positivity
                  linarith)) (by rw [← hq]; exact rx) (by rw [← hq]; exact nrv) (cs_mem γ h).1 σ2 le_rfl zero_le_one
  refine le_of_eq_of_le ?_ this
  refine lintegral_congr fun ξ => ?_
  congr 4
  refine Prod.ext ?_ ?_
  · simp only [mv, GG]; rw [← hw, mid]; module
  · simp only [mv, GG]; rw [← hw, ew, hrv]; module

end RTS.EpoDrift
