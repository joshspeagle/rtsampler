import RTS.Langevin.FixedDimension.FarDriftChain
/-!
# The drift for the pair `(|x|², x·u)` (part of `res:finiteD`(i))

The kernel `QK` of the pair is the image of the kernel `PK`, also for its powers (`QK_pow`). The drift of `FinDDrift.over_time`
becomes a drift of the pair with the weight `VQ` (`pair_drift`).
-/
open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.FinDPair
open Sampler NoisyStep StepMoments TextNoiseSym FinDBase FinDDrift BiasHarris

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {u n : Dir E}

theorem sec_obs_sec (hun : ⟪(u : E), (n : E)⟫ = 0) (z : ℝ × ℝ) : sec u n (obs (sec u n z)) = sec u n z := by
  rcases le_total (z.2 ^ 2) z.1 with h | h
  · rw [obs_sec hun h]
  · have h0 : √(z.1 - z.2 ^ 2) = 0 := sqrt_eq_zero_of_nonpos (by linarith)
    have h1 : obs (sec u n z) = (z.2 ^ 2, z.2) := by
      have : sec u n z = (z.2 • (u : E), u) := by rw [sec, h0, zero_smul, add_zero]
      rw [this, obs]
      simp only [norm_smul, norm_dir, inner_smul_left, real_inner_self_eq_norm_sq]
      simp
    rw [h1, sec, sec, h0]; simp

/-- One step of the pair from any point. -/
theorem QK_one (hun : ⟪(u : E), (n : E)⟫ = 0) (h τ b : ℝ) (z : ℝ × ℝ) :
    QK u n h τ b z = (PK E h τ b (sec u n z)).map obs := by
  rw [PK_obs hun]
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lint_QK u n h τ b hf, lint_QK u n h τ b hf, sec_obs_sec hun]

theorem QK_pow (hun : ⟪(u : E), (n : E)⟫ = 0) (h τ b : ℝ) (r : ℕ) (z : ℝ × ℝ) :
    (QK u n h τ b ^ (r + 1)) z = ((PK E h τ b ^ (r + 1)) (sec u n z)).map obs := by
  rw [PK_pow_obs hun, BiasHarris.pow_apply, BiasHarris.pow_apply, QK_one hun, ← PK_obs hun]

/-- The weight on pairs. -/
noncomputable def VQ (u n : Dir E) (lam : ℝ) (z : ℝ × ℝ) : ℝ := W lam (sec u n z)

theorem measurable_VQ (lam : ℝ) : Measurable (VQ u n lam) := (measurable_W lam).comp (measurable_sec u n)

theorem norm_sec_obs (hun : ⟪(u : E), (n : E)⟫ = 0) (s : E × Dir E) : ‖(sec u n (obs s)).1‖ = ‖s.1‖ := by
  have h := congrArg Prod.fst (obs_sec hun (z := obs s) (obs_valid s))
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

theorem VQ_obs (hun : ⟪(u : E), (n : E)⟫ = 0) (lam : ℝ) (s : E × Dir E) : VQ u n lam (obs s) = W lam s := by
  rw [VQ, W, W, norm_sec_obs hun]

theorem measurable_oVQ (lam : ℝ) : Measurable fun y : ℝ × ℝ => ENNReal.ofReal (VQ u n lam y) :=
  ENNReal.measurable_ofReal.comp (measurable_VQ lam)

theorem lint_pow (hun : ⟪(u : E), (n : E)⟫ = 0) (lam h τ b : ℝ) (r : ℕ) (z : ℝ × ℝ) :
    ∫⁻ y, ENNReal.ofReal (VQ u n lam y) ∂(QK u n h τ b ^ (r + 1)) z =
      ∫⁻ y, ENNReal.ofReal (W lam y) ∂(PK E h τ b ^ (r + 1)) (sec u n z) := by
  rw [QK_pow hun, lintegral_map (measurable_oVQ lam) measurable_obs]
  simp only [VQ_obs hun]

/-- **The drift of the pair.** -/
theorem pair_drift (hE : 2 ≤ Module.finrank ℝ E) (hun : ⟪(u : E), (n : E)⟫ = 0) {g κ : ℝ} (g0 : 0 < g) (κ0 : 0 < κ) :
    ∃ T lam h₀ q K S : ℝ, 0 < T ∧ 0 < lam ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧ 0 ≤ q ∧ q < 1 ∧ 0 < K ∧ 0 ≤ S ∧ ∀ h, 0 < h → h ≤ h₀ →
      Drift (QK u n h √(g * h) (κ * h) ^ ⌈T / h⌉₊) (VQ u n lam) q K ∧
      ∀ r ≤ ⌈T / h⌉₊, ∀ z, ∫⁻ y, ENNReal.ofReal (VQ u n lam y) ∂(QK u n h √(g * h) (κ * h) ^ r) z ≤
          ENNReal.ofReal (S * VQ u n lam z) := by
  obtain ⟨T, lam, h₀, q, K, S, T0, l0, h00, h01, q0, q1, K0, S1, H⟩ := over_time hE g0 κ0
  refine ⟨T, lam, h₀, q, K, S, T0, l0, h00, h01, q0, q1, K0,
      by linarith, fun h h0 hh => ⟨⟨measurable_VQ lam, fun z => ?_, q0, q1, K0,
    fun z => ?_⟩, fun r hr z => ?_⟩⟩
  · exact one_le_exp (by positivity)
  · obtain ⟨N, hN⟩ : ∃ N, ⌈T / h⌉₊ = N + 1 := ⟨⌈T / h⌉₊ - 1, by have := Nat.ceil_pos.mpr (by positivity : 0 < T / h); omega⟩
    have := (H h h0 hh).1 (sec u n z)
    rw [hN] at this ⊢
    rwa [lint_pow hun]
  · rcases r with - | r
    · have : (QK u n h √(g * h) (κ * h) ^ 0) z = dirac z := Kernel.id_apply z
      rw [this, lintegral_dirac' _ (measurable_oVQ lam)]
      refine ENNReal.ofReal_le_ofReal ?_
      have : 0 ≤ VQ u n lam z := (exp_pos _).le
      nlinarith
    · rw [lint_pow hun]; exact (H h h0 hh).2 _ hr _

end RTS.FinDPair
