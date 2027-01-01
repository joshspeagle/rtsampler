import RTS.Optimality.StrongBatchNoise.StrongNoiseAlgorithm
import RTS.Concentration.Coordinates.KrylovBogoliubov

/-!
# Existence of a stationary law with strong noise (paper: `thm:strong-general`)

`exists_weight` is the Krylov-Bogoliubov argument of `CoordExist.exists_stat` for a weight that contracts in one step. Without refresh the
chain of the algorithm has no Gaussian part, and the argument uses only that one step is continuous in the state (`move_cont`).
`CovaStat.exists_law` applies it to the algorithm with score noise of order `h ^ (-1/2)`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.StrnStat

open StepExpansion StepBias ChainStep StepSplitting ChainGenerator ChainBounds MinibatchBias MinibatchTheorem MinibatchInstances
  CutSharp BatchVar GrowData GrowKernel GrowRuns GrowBatch GrowScores GrowWeight StrnBatch StrnSpace StrnAlgo
open StepLyap (Vq)
open CoordPath (Op measurable_Op)

/-- **A continuous chain with a contracting weight has a stationary law.** -/
theorem exists_weight {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω] [MetricSpace S] [BorelSpace S] [SecondCountableTopology S]
    {Φ : S × Ω → S} {N : Measure Ω} [IsProbabilityMeasure N] (mΦ : Measurable Φ) (ct : ∀ x, Continuous fun s => Φ (s, x))
    {w : S → ℝ} (mw : Measurable w) (w0 : ∀ s, 0 ≤ w s) (cpt : ∀ n : ℕ, ∃ K : Set S, IsCompact K ∧ ∀ s, w s < n → s ∈ K)
    {ρ D : ℝ} (ρ0 : 0 ≤ ρ) (ρ1 : ρ < 1) (D0 : 0 ≤ D)
    (dr : ∀ s, ∫⁻ x, ENNReal.ofReal (w (Φ (s, x))) ∂N ≤ ENNReal.ofReal (ρ * w s + D)) (s₀ : S) :
    ∃ μ : Measure S, IsProbabilityMeasure μ ∧ CoordPath.Stat Φ N μ := by
  obtain ⟨G, hG⟩ : ∃ G : S → ℝ≥0∞, G = fun s => ENNReal.ofReal (w s) := ⟨_, rfl⟩
  have mG : Measurable G := by rw [hG]; exact mw.ennreal_ofReal
  obtain ⟨b, hb⟩ : ∃ b, b = D / (1 - ρ) := ⟨_, rfl⟩
  have r0 : 0 < 1 - ρ := by linarith
  have b0 : 0 ≤ b := by rw [hb]; positivity
  have be : D + ρ * b = b := by rw [hb]; field_simp; ring
  have h1 : Op Φ N G ≤ fun s => ENNReal.ofReal D + ENNReal.ofReal ρ * G s := fun s => by
    have a := dr s
    rw [add_comm, ENNReal.ofReal_add D0 (mul_nonneg ρ0 (w0 s)), ENNReal.ofReal_mul ρ0] at a
    rw [hG]; exact a
  have it : ∀ (n : ℕ) (s : S), (Op Φ N)^[n] G s ≤ ENNReal.ofReal (ρ ^ n * w s + b) := by
    intro n
    induction n with
    | zero => intro s; rw [hG]; exact ENNReal.ofReal_le_ofReal (by rw [pow_zero]; linarith)
    | succ n ih =>
      intro s
      rw [Function.iterate_succ_apply]
      calc _ ≤ (Op Φ N)^[n] (fun s => ENNReal.ofReal D + ENNReal.ofReal ρ * G s) s := CoordExist.Op_iter_mono h1 n s
        _ = ENNReal.ofReal D + ENNReal.ofReal ρ * (Op Φ N)^[n] G s :=
            congrFun (CoordExist.Op_iter_affine mΦ ENNReal.ofReal_ne_top n) s
        _ ≤ ENNReal.ofReal D + ENNReal.ofReal ρ * ENNReal.ofReal (ρ ^ n * w s + b) := by gcongr; exact ih s
        _ = _ := by
            have := w0 s
            rw [← ENNReal.ofReal_mul ρ0, ← ENNReal.ofReal_add D0 (by positivity)]; congr 1
            linear_combination be
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 2 by norm_num) ρ1
  have hm : ρ ^ (n + 1) ≤ 1 / 2 := by
    rw [pow_succ]; exact (mul_le_of_le_one_right (by positivity) ρ1.le).trans hn.le
  refine CoordExist.exists_stat mΦ (fun s => .of_forall fun x => (ct x).continuousAt) mG (fun k => ?_) (Nat.succ_ne_zero n)
    (ENNReal.ofReal_ne_top (r := b)) (fun s => ?_) s₀ fun j _ => ((it j s₀).trans_lt ENNReal.ofReal_lt_top).ne
  · obtain ⟨K, cK, hK⟩ := cpt k
    refine ⟨K, cK, fun s hs => hK s (lt_of_not_ge fun h => ?_)⟩
    rw [hG] at hs
    have := ENNReal.ofReal_le_ofReal h
    rw [ENNReal.ofReal_natCast] at this
    exact absurd hs (not_lt.mpr this)
  · refine (it (n + 1) s).trans ?_
    have e2 : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal 2⁻¹ := by rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
    have := w0 s
    rw [hG, e2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add b0 (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := mul_le_mul_of_nonneg_right hm (w0 s)
    linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] {s : E → E} {ξ : ι → E → E}

omit [MeasurableSpace E] [BorelSpace E] in
/-- One step is continuous in the state. -/
theorem move_cont (hN : 2 ≤ Fintype.card J) {ζ : ι → E → E} (hs : Continuous s) (hζ : ∀ i, Continuous (ζ i)) (h γ κ : ℝ)
    (w : ((J → ι) × (J → ι)) × E) : Continuous fun z : E × E => move h γ κ (fun i y => s y + ζ i y) z w := by
  have ne : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  have e : (fun z : E × E => move h γ κ (fun i y => s y + ζ i y) z w) = fun z =>
      KineticRefresh.mv (GG s (fun b x => CutSharp.nv (av fun i => ζ i x) b) (Kx κ fun a x => Rb (fun i => ζ i x) 1 a) h w.1 z)
        (RefreshExpansion.ca γ h) (RefreshExpansion.cs γ h) w.2 := by
    funext z; exact algo2_step (κ := κ) hN s h γ w.1 z.1 z.2 w.2
  rw [e]
  have c1 : Continuous (Kx κ (fun a x => Rb (fun i => ζ i x) 1 a) h w.1) := Kx_cont (fun a => Rb_cont hζ a) fun a y => Rb_sy
  have a : ∀ a : J → ι, Continuous fun y => av (fun i => ζ i y) a := fun a =>
    (continuous_finsetSum _ fun j _ => hζ (a j)).const_smul _
  have c2 : Continuous fun x => CutSharp.nv (av fun i => ζ i x) w.1 := ((a w.1.1).add (a w.1.2)).const_smul (1 / 2 : ℝ)
  have cm : Continuous fun z : E × E => mid h z := by unfold mid; fun_prop
  have cn : Continuous fun z : E × E => ChainStep.nv s (fun b x => CutSharp.nv (av fun i => ζ i x) b)
      (Kx κ fun a x => Rb (fun i => ζ i x) 1 a) h w.1 z :=
    ((c1.comp cm).clm_apply continuous_snd).add (((hs.comp cm).add (c2.comp cm)).const_smul h)
  exact (cm.add (cn.const_smul (h / 2))).prodMk ((cn.const_smul _).add continuous_const)

end RTS.StrnStat
