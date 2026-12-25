import RTS.Optimality.BoundAttained.NearTargetsKernelExpansion
import RTS.Optimality.BoundAttained.NearTargetsEnergy
import RTS.Optimality.BoundAttained.NearTargetsWeight
import RTS.Optimality.FrictionMatrix.FrictionPoissonTheorem

/-!
# The conditions of the averages theorem for a step with random kicks (paper: `thm:optimal`)

`kit` is the end of this group of modules. For every target of class (b), every bounded smooth shift `p`, every symmetric friction matrix `G` with bounded
derivatives and a positive lower bound, and all random kicks that satisfy `LamDefs.KickM`, the kernels of one step satisfy `LamDefs.KitP` with the generator
`genM s G`, the shift `p` and errors of the order `e²` in the generator. The parts are:
* the energy `V` (`LamEn.energy`), which is comparable to `1 + |z|²`;
* exponential moments of the energy after one step (`LamTame.tame`);
* the expansion of the kernel on test functions (`LamStep.expand`);
* the solutions of the Poisson equation (`FripMain.friction`), which grow more slowly than every `exp (θ |z|²)` and hence than every `exp (θ V)`;
* the contraction of the weight (`LamDrift.drift`).
`test_genM` and `test_Hp` say that the generator and its change with the target act on the test functions.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.LamGo

open LamDefs LamTame LamStep StepExpansion StepSplitting KineticRefresh DuoMatrix ExplGrad
open CovaStep (hv_apply lv_apply refM_eq)
open CutSharp (BD)
open MinibatchInstances (slow_swap test_swap)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {V φ : E × E → ℝ} {s p : E → E} {G : E → E →L[ℝ] E} {c₀ C₀ Cv : ℝ}

omit [FiniteDimensional ℝ E] in
/-- The energy satisfies the growth conditions of the older modules. -/
theorem quad (H : En V s p G c₀ C₀) : Quad V (1 + C₀ + C₀ ^ 2 * (1 + C₀)) := by
  have C0 := C0_nonneg H
  refine ⟨H.smooth.continuous, H.V0, by positivity, fun z w => ?_, fun z => ?_⟩
  · have v := H.V0 z
    obtain ⟨N, hN⟩ : ∃ N, N = √(1 + ‖z‖ ^ 2) := ⟨_, rfl⟩
    have N0 : 0 ≤ N := by rw [hN]; positivity
    have N2 : N ^ 2 ≤ (1 + C₀) * (1 + V z) := by rw [hN, sq_sqrt (by positivity)]; exact N_le H z
    have a := (abs_le.mp (H.second z w)).2
    have b : fderiv ℝ V z w ≤ C₀ * N * ‖w‖ := by
      rw [hN]; exact ((le_abs_self _).trans ((fderiv ℝ V z).le_opNorm w)).trans (by gcongr; exact H.grad z)
    have c : C₀ * N * ‖w‖ ≤ 1 + V z + C₀ ^ 2 * (1 + C₀) * ‖w‖ ^ 2 := by
      have k : (1 + C₀) * (C₀ * N * ‖w‖) ≤ (1 + C₀) * (1 + V z + C₀ ^ 2 * (1 + C₀) * ‖w‖ ^ 2) := by
        nlinarith [sq_nonneg (N - (1 + C₀) * C₀ * ‖w‖), sq_nonneg ((1 + C₀) * C₀ * ‖w‖)]
      exact le_of_mul_le_mul_left k (by linarith)
    have q : 0 ≤ C₀ ^ 2 * (1 + C₀) := by positivity
    nlinarith [sq_nonneg ‖w‖]
  · have v := H.V0 z
    have a : ‖z.2‖ ^ 2 ≤ ‖z‖ ^ 2 := by gcongr; exact norm_snd_le z
    have q : 0 ≤ (1 + C₀ ^ 2 * (1 + C₀)) * (1 + V z) := by positivity
    linarith [H.low z]

omit [FiniteDimensional ℝ E] in
/-- Every function is unchanged by the translation by zero. -/
theorem inv_zero (f : E × E → ℝ) : ChainDecay.Inv ({0} : Set E) f := fun g hg z => by
  rw [Set.mem_singleton_iff.mp hg, show ((0 : E), (0 : E)) = 0 from rfl, add_zero]

/-- **The generator acts on the test functions.** -/
theorem test_genM (Q : Quad V Cv) (scs : SC V fun z : E × E => s z.1) (scG : SC V fun z : E × E => G z.1) (h : Test V {0} φ) :
    Test V {0} (genM s G φ) := by
  refine ⟨?_, inv_zero _⟩
  have V0 := Q.nonneg
  have h1 := h.1.fderiv
  have a : SC V fun z : E × E => fderiv ℝ φ z (z.2, s z.1) := HypoBoch.T_sc Q scs h.1
  have b : SC V fun z : E × E => ∑ i, fderiv ℝ (fderiv ℝ φ) z (0, stdOrthonormalBasis ℝ E i) (0, G z.1 (stdOrthonormalBasis ℝ E i)) :=
    SC.sum _ V0 fun i _ => SC.app (SC.app h1.fderiv (SC.const V0 ((0 : E), stdOrthonormalBasis ℝ E i)))
      (SC.up V0 (SC.app scG (SC.const V0 (stdOrthonormalBasis ℝ E i))))
  have c : SC V fun z : E × E => fderiv ℝ φ z (0, G z.1 z.2) := SC.app h1 (SC.up V0 (SC.app scG (SC_snd Q)))
  have := (a.add b).add (c.smul (-1))
  convert this using 1
  funext z
  rw [genM, refM_eq V0 h.1, smul_eq_mul, lv_apply]
  simp only [hv_apply]
  ring

/-- **The change of the generator with the target acts on the test functions.** -/
theorem test_Hp (V0 : ∀ z, 0 ≤ V z) (scp : SC V fun z : E × E => p z.1) (h : Test V {0} φ) : Test V {0} (Hp p φ) := by
  refine ⟨?_, inv_zero _⟩
  have := (SC_inner V0 scp (SC_gv V0 h.1)).smul (-1)
  convert this using 1
  funext z
  rw [Hp, smul_eq_mul]; ring

variable [MeasurableSpace E] [BorelSpace E] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {q : Ω → ℝ} {r₁ r₂ : ℝ → ℝ → E × E → Ω → E}
  {U : E → ℝ} {e₀ R l g₀ : ℝ}

/-- **The conditions of the averages theorem hold for every step with random kicks as in `KickM`.** The target is of class (b), the shift `p` and the friction matrix
`G` are smooth with bounded derivatives, and `G` is symmetric with a positive lower bound. The function `V` is comparable to `1 + |z|²`, and all constants are uniform at
the targets with the scores `s - t p`, `|t| ≤ 1`. -/
theorem kit (T : InfoValue.Target U s) (bp : BD p) (bG : BD G) (sG : ∀ x a b, ⟪G x a, b⟫ = ⟪a, G x b⟫) (g0 : 0 < g₀)
    (lo : ∀ x b, g₀ * ‖b‖ ^ 2 ≤ ⟪b, G x b⟫) [IsProbabilityMeasure P] (K : KickM P q r₁ r₂ s p G e₀ R l) :
    ∃ V : E × E → ℝ, ∃ d, 0 < d ∧ (∀ z, V z ≤ d * (1 + ‖z‖ ^ 2)) ∧ (∀ z, ‖z‖ ^ 2 ≤ d * (1 + V z)) ∧ ∃ e₁,
      KitP V ((volume.tilted fun x => -U x).prod (stdGaussian E)) (fun t e => kern P e (r₁ t e) (r₂ t e)) (genM s G) p e₁ 2 := by
  obtain ⟨S, hs⟩ := T.force
  obtain ⟨α, ζ, α0, inw⟩ := T.inward
  obtain ⟨Gm, -, hi⟩ := bG.bound
  obtain ⟨V, c₀, C₀, H⟩ := LamEn.energy T bp g0 lo hi
  have Ls := MinibatchTheorem.lip_of hs.smooth (hs.bound 1 le_rfl)
  obtain ⟨L, C⟩ := coef Ls bp bG
  have C0 := C0_nonneg H
  have V0 := H.V0
  have d0 : 0 < 1 + C₀ := by linarith
  have q1 : ∀ z : E × E, V z ≤ (1 + C₀) * (1 + ‖z‖ ^ 2) := fun z => (H.top z).trans (by gcongr; linarith)
  have q2 : ∀ z : E × E, ‖z‖ ^ 2 ≤ (1 + C₀) * (1 + V z) := fun z => by linarith [N_le H z]
  have scs : SC V fun z : E × E => s z.1 := ⟨(HypoBoch.scs_space hs).1, fun k => slow_swap d0 q2 ((HypoBoch.scs_space hs).2 k)⟩
  have hS := (FripMain.friction T.smooth T.grad hs α0 inw bG (fun x a c => by rw [← sG, real_inner_comm]) g0 lo).1
  exact ⟨V, 1 + C₀, d0, q1, q2, e₀, ⟨K.e0, K.e1, le_rfl, V0, H.smooth.continuous, bp, fun t e => kern_markov P (K.m₁ t e) (K.m₂ t e), tame K H,
    fun φ h => test_genM (quad H) scs (CovaCost.SC_bd V0 bG) h, fun φ h => test_Hp V0 (CovaCost.SC_bd V0 bp) h,
    fun φ h θ θ0 => expand K H C h.1 θ0, CovaKit.solv_swap hS d0 q1 q2, LamDrift.drift K H Ls⟩⟩

end RTS.LamGo
