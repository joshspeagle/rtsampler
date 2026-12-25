import RTS.Optimality.StrongBatchNoise.StrongNoiseAlgorithm
import RTS.Concentration.Coordinates.KrylovBogoliubov

/-!
# Existence of a stationary law with strong noise (paper: `thm:strong-general`)

`exists_weight` is the Krylov-Bogoliubov argument of `CoordExist.exists_stat` for a weight that contracts in one step. `exists_law`
applies it to the algorithm with score noise of order `h ^ (-1/2)`, for every refresh friction `γr ≥ 0`. Without refresh the chain
has no Gaussian part, and the argument uses only that one step is continuous in the state.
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

variable [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))] {ν : Measure ((J → ι) × (J → ι))}
  [IsProbabilityMeasure ν] {κ γr γn : ℝ}

/-- **A stationary law exists** for every small step, with the hypotheses of `StrnAlgo.algo`. The refresh friction may be zero. -/
theorem exists_law {w : ι → ℝ} {U : E → ℝ} {S : ℕ → ℝ} {α ζ : ℝ} (g1 : 0 ≤ γr) (g2 : 0 < γn) (hU : ContDiff ℝ ∞ U)
    (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫) (hs : Force s S) (α0 : 0 < α) (inw : ∀ x, ⟪x, s x⟫ ≤ -α * ‖x‖ ^ 2 + ζ) (κ0 : 0 < κ)
    (hN : 2 ≤ Fintype.card J) (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∀ i, BD (ξ i)) (m0 : ∀ x, ∑ i, w i • ξ i x = 0)
    (iso : ∀ x e, ∑ i, w i • ⟪ξ i x, e⟫ • ξ i x = e) (hν : ∀ b, ν.real {b} = pp (pr w) b) :
    ∃ h₂, 0 < h₂ ∧ ∀ h, 0 < h → h ≤ h₂ → ∃ μ : Measure (E × E), IsProbabilityMeasure μ ∧
      Stat {0} (Pk s (nB (J := J) (loud J γn ξ h)) ν (KB κ fun _ => loud J γn ξ h) γr h) μ := by
  obtain ⟨M, h₀, R, B, ib⟩ := StrnAlgo.batch (J := J) κ0 hN w0 w1 hξ m0 iso hν
  obtain ⟨c, hc⟩ : ∃ c, c = √(2 * (2 * Fintype.card J) * γn) := ⟨_, rfl⟩
  have N0 : (0 : ℝ) < Fintype.card J := by have : 0 < Fintype.card J := by omega
                                           exact_mod_cast this
  have c0 : 0 < c := by rw [hc]; positivity
  obtain ⟨u, g, W, S', a, κ', K, L, C, d, T, hd, q1, q2⟩ := good_space (γ := γr + c ^ 2 * (1 / (2 * Fintype.card J)) / 2)
    (by positivity) hU gr hs α0 inw
  obtain ⟨e₀, ce, P, -, X⟩ := kit T B ib (by positivity) g1 c0 (.inl rfl)
  obtain ⟨θ, θ0, H⟩ := X.drift
  obtain ⟨e₁, e10, e11, c₁, c10, D, D0, dr⟩ := H θ θ0 le_rfl
  obtain ⟨e₂, he₂⟩ : ∃ e, e = min (min e₀ e₁) (1 / (c₁ + 1)) := ⟨_, rfl⟩
  have e20 : 0 < e₂ := by rw [he₂]; have := X.e0; positivity
  refine ⟨e₂ ^ 2, by positivity, fun h h0 h1 => ?_⟩
  have s0 : 0 < √h := sqrt_pos.mpr h0
  have q : √h ^ 2 = h := sq_sqrt h0.le
  have s1 : √h ≤ e₂ := by rw [← sqrt_sq e20.le]; exact sqrt_le_sqrt h1
  have s2 : √h ≤ e₀ := s1.trans (by rw [he₂]; exact (min_le_left _ _).trans (min_le_left _ _))
  have s3 : √h ≤ e₁ := s1.trans (by rw [he₂]; exact (min_le_left _ _).trans (min_le_right _ _))
  have s4 : c₁ * h ≤ 1 := by
    have a1 : √h ≤ 1 / (c₁ + 1) := s1.trans (by rw [he₂]; exact min_le_right _ _)
    have a2 := (le_div_iff₀ (by positivity)).mp a1
    have a3 := s3.trans e11
    calc c₁ * h = c₁ * √h * √h := by rw [mul_assoc, ← sq, q]
      _ ≤ 1 * 1 := by gcongr; nlinarith
      _ = 1 := one_mul 1
  have V0 := X.V0
  have cl : ∀ i, Continuous (loud J γn ξ h i) := fun i => (hξ i).1.continuous.const_smul _
  have ms := msr_cont (J := J) hs.smooth.continuous cl κ h
  have mm := move_meas (γ := γr) (ξ := fun _ => loud J γn ξ h) hN ms
  -- the kernel of the algorithm
  have ek : Pk s (nB (J := J) (loud J γn ξ h)) ν (KB κ fun _ => loud J γn ξ h) γr h = StrnExpand.Sk s (nB ξ) ν (small h₀ (KB κ fun _ => ξ)) c γr √h := by
    rw [loud_eq g2, ← hc, Pk_big h0]
    unfold StrnExpand.Sk; rw [small_eq (by positivity) ((by gcongr : c * √h ≤ c * e₀).trans ce)]
  have kt : ∀ (z : E × E) {F : E × E → ℝ≥0∞}, Measurable F →
      ∫⁻ y, F y ∂Pk s (nB (J := J) (loud J γn ξ h)) ν (KB κ fun _ => loud J γn ξ h) γr h z =
        ∫⁻ x, F (move h γr κ (fun i y => s y + loud J γn ξ h i y) z x) ∂ν.prod (stdGaussian E) := fun z F mF => by
    rw [← GrowMain.trans_eq (ν := ν) (γ := γr) (ξ := fun _ => loud J γn ξ h) hN ms]
    exact lintegral_map mF (mm.comp (measurable_const.prodMk measurable_id))
  have mW : Measurable fun z => wt θ h (Vq a W z) := (wt_meas θ h).comp X.cV.measurable
  -- the sets on which the weight is small are bounded
  have cpt : ∀ n : ℕ, ∃ K : Set (E × E), IsCompact K ∧ ∀ z, wt θ h (Vq a W z) < n → z ∈ K := fun n => by
    refine ⟨Metric.closedBall 0 (√(d * (1 + (n : ℝ) ^ (h / θ) / h))), isCompact_closedBall _ _, fun z hz => ?_⟩
    rw [mem_closedBall_zero_iff]
    refine le_sqrt_of_sq_le ((q2 z).trans ?_)
    have v := V0 z
    have b1 : 1 + h * Vq a W z ≤ (n : ℝ) ^ (h / θ) := by
      have : (1 + h * Vq a W z) = (wt θ h (Vq a W z)) ^ (h / θ) := by
        unfold wt; rw [← rpow_mul (by positivity), div_mul_div_cancel₀ h0.ne', div_self θ0.ne', rpow_one]
      rw [this]; exact rpow_le_rpow (wt_pos h0 v).le hz.le (by positivity)
    have b2 : Vq a W z ≤ (n : ℝ) ^ (h / θ) / h := by rw [le_div_iff₀ h0]; nlinarith
    gcongr
  have dr' : ∀ z, ∫⁻ x, ENNReal.ofReal (wt θ h (Vq a W (move h γr κ (fun i y => s y + loud J γn ξ h i y) z x)))
      ∂ν.prod (stdGaussian E) ≤ ENNReal.ofReal ((1 - c₁ * h) * wt θ h (Vq a W z) + D * h) := fun z => by
    have := dr √h s0 s3 z
    rw [← ek, q, kt z mW.ennreal_ofReal] at this
    exact this
  obtain ⟨μ, hμ, sμ⟩ := exists_weight (N := ν.prod (stdGaussian E)) mm
    (fun x => move_cont hN hs.smooth.continuous cl h γr κ x) mW (fun z => (wt_pos h0 (V0 z)).le) cpt
    (ρ := 1 - c₁ * h) (D := D * h) (by linarith) (by nlinarith) (by positivity) dr' 0
  refine ⟨μ, hμ, fun f mf _ => ?_⟩
  rw [sμ.lint mm mf]
  exact lintegral_congr fun z => kt z mf

end RTS.StrnStat
