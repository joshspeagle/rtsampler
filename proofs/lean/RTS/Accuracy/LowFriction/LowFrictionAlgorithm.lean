import RTS.Accuracy.LowFriction.LowFrictionClean
import RTS.Accuracy.Contraction.AlgorithmContracts

/-!
# The mini-batch algorithm at low friction (paper: `prop:low-friction`, `alg:directional`)

`bat_algo`: the damping from two halves of the batch satisfies the conditions `Bat`. `low_add`: with errors that do not depend on the
position the chain has one stationary law, every law approaches it at the rate `1 - rat`, and the autocorrelations have an explicit sum.
-/

open Finset Real MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.ExplLowAlgo

open AlgoTwo BatchVar RateTarget RateEnergy RateKernel RateTransport RateCut RateBatch RateAlgo RateEss RandomStep RefreshExpansion ExplCircle
  ExplStep ExplLow ExplNum ExplClean
open ChainStep (mid)

section batch

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] {w : ι → ℝ} {ξ : ι → E → E}

/-- **The batch of the algorithm.** `Am / 2` is one minus the mean damping. -/
theorem bat_algo (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (m0 : ∀ x, ∑ i, w i • ξ i x = 0) (hN : 2 ≤ Fintype.card J) {S2 : ℝ}
    (hS : ∀ x e, ⟪Cv w (fun i => ξ i x) e, e⟫ ≤ S2 * ‖e‖ ^ 2) (S0 : 0 ≤ S2) (h : ℝ) :
    Bat (CutSharp.pp (pr (J := J) w)) (fun x => (1 / 2 : ℝ) • Am w ξ J h x) (nb ξ) (Kb ξ h)
      (19 / 32 * min (h ^ 2 * S2 / (2 * Fintype.card J)) (3 / 2)) := by
  letI : MeasurableSpace E := borel E
  haveI : BorelSpace E := ⟨rfl⟩
  have T := fun x => halves (J := J) w0 w1 m0 hN x
  have P := fun x => (half_scale (T x) h).pair (ω := 3 / 2) (by norm_num)
  have F := fun x => Am_mem (J := J) (h := h) w0 w1 m0 hN hS x
  have N0 : (0 : ℝ) < Fintype.card J := by have : 0 < Fintype.card J := by omega
                                           exact_mod_cast this
  have p0 : ∀ b, 0 ≤ CutSharp.pp (pr w) b := (P 0).p0
  have p1 : ∑ b, CutSharp.pp (pr w) b = 1 := (P 0).p1
  have bar : ∀ x v, ∑ b, CutSharp.pp (pr w) b • Kb (J := J) ξ h b x v = v - ((1 / 2 : ℝ) • Am w ξ J h x) v := fun x v => by
    have k : ∀ b, CutSharp.pp (pr w) b • Kb (J := J) ξ h b x v = CutSharp.pp (pr w) b • v - (1 / 2 : ℝ) • (CutSharp.pp (pr w) b •
        CutSharp.Xm (CutSharp.cutm (3 / 2) (h ^ 2 • CutSharp.Rb (fun i => ξ i x) 1 b.1))
          (CutSharp.cutm (3 / 2) (h ^ 2 • CutSharp.Rb (fun i => ξ i x) 1 b.2)) v) := fun b => by
      change CutSharp.pp (pr w) b • (v - (1 / 2 : ℝ) • CutSharp.Xm (CutSharp.cutm (3 / 2) (h ^ 2 • CutSharp.Rb (fun i => ξ i x) 1 b.1))
        (CutSharp.cutm (3 / 2) (h ^ 2 • CutSharp.Rb (fun i => ξ i x) 1 b.2)) v) = _
      module
    simp only [k]
    rw [sum_sub_distrib, ← sum_smul, p1, one_smul, ← smul_sum, _root_.smul_apply, Am, CutSharp.XM_apply]
  exact
    { p0 := p0
      p1 := p1
      mean := fun x => (T x).noise_mean
      bar := bar
      firm := fun x v => by
        have k : ∀ b, CutSharp.pp (pr w) b * ‖v - Kb (J := J) ξ h b x v‖ ^ 2 ≤
            CutSharp.pp (pr w) b * ‖v‖ ^ 2 - ⟪CutSharp.pp (pr w) b • Kb (J := J) ξ h b x v, v⟫ := fun b => by
          have f : ‖Kb (J := J) ξ h b x v‖ ^ 2 ≤ ⟪Kb (J := J) ξ h b x v, v⟫ := firm_one (P x) (by norm_num) b v
          rw [real_inner_smul_left, ← mul_sub]
          refine mul_le_mul_of_nonneg_left ?_ (p0 b)
          rw [norm_sub_sq_real, real_inner_comm]; linarith
        refine (sum_le_sum fun b _ => k b).trans (le_of_eq ?_)
        rw [sum_sub_distrib, ← sum_mul, p1, one_mul, ← sum_inner, bar, inner_sub_left, real_inner_self_eq_norm_sq]; ring
      sym := fun x a b => by
        rw [_root_.smul_apply, _root_.smul_apply, real_inner_smul_left, real_inner_smul_right, (F x).1]
      pos := fun x v => by
        have := (F x).2.1 v
        rw [_root_.smul_apply, real_inner_smul_left]; positivity
      top := fun x v => by
        have := (F x).2.2 v
        rw [_root_.smul_apply, real_inner_smul_left]; linarith
      α0 := mul_nonneg (by norm_num) (le_min (by positivity) (by norm_num)) }

omit [FiniteDimensional ℝ E] in
/-- The trace of the covariance. -/
theorem trace_le [FiniteDimensional ℝ E] {ζ : ι → E} {S2 : ℝ} (hS : ∀ e, ⟪Cv w ζ e, e⟫ ≤ S2 * ‖e‖ ^ 2) :
    ∑ i, w i * ‖ζ i‖ ^ 2 ≤ Module.finrank ℝ E * S2 := by
  let e := stdOrthonormalBasis ℝ E
  have k : ∀ i, ‖ζ i‖ ^ 2 = ∑ j, ⟪ζ i, e j⟫ ^ 2 := fun i => by
    rw [← e.sum_sq_norm_inner_left (ζ i)]
    exact sum_congr rfl fun j _ => by rw [norm_eq_abs, sq_abs]
  calc ∑ i, w i * ‖ζ i‖ ^ 2 = ∑ j, ⟪Cv w ζ (e j), e j⟫ := by
        simp only [k, mul_sum, Cv_form]
        exact sum_comm
    _ ≤ ∑ j, S2 * ‖e j‖ ^ 2 := sum_le_sum fun j _ => hS (e j)
    _ = _ := by simp [e.orthonormal.1]

end batch

section chain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {β : Type*} [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] {n : β → E → E} {K : β → E → E →L[ℝ] E}
  {A : E → E →L[ℝ] E} {s : E → E} {b c h σ r₀ m M α : ℝ} {ν : Measure β} [IsProbabilityMeasure ν]

/-- The contraction and the drift when the batch does not depend on the position. -/
theorem add_low (H : Num E b c h r₀ m M) (N : Bat (fun i => ν.real {i}) A n K α) (T : Tgt s m M) (hK : ∀ i x y, K i x = K i y)
    (hn : ∀ i x y, n i x = n i y) {x₀ : E} (hx : s x₀ = 0) {r C V₀ : ℝ} (r0 : 0 ≤ r) (hr : r₀ + 4 / 3 * α ≤ r)
    (hV : ∑ i, ν.real {i} * ‖n i x₀‖ ^ 2 ≤ V₀)
    (hC : 5 * (h * (1 + c) / 2) ^ 2 * (h ^ 2 * V₀) + σ ^ 2 * Module.finrank ℝ E * (h ^ 2 / 4 * (1 + 2 * b / c + 1 / c)) ≤ C) :
    (∀ p, ∫⁻ q, ENNReal.ofReal (Vz b c h (q.1 - q.2)) ∂rk (ν.prod (stdGaussian E)) (twin (Fs s n K h c σ)) p ≤
      ENNReal.ofReal r * ENNReal.ofReal (Vz b c h (p.1 - p.2))) ∧
    ∀ z, ∫⁻ w, ENNReal.ofReal (Vz b c h (w - (x₀, 0))) ∂rk (ν.prod (stdGaussian E)) (Fs s n K h c σ) z ≤
      ENNReal.ofReal (r * Vz b c h (z - (x₀, 0)) + C) := by
  have cK : ∀ i, Continuous (K i) := fun i => by
    have : K i = fun _ => K i 0 := funext fun x => hK i x 0
    rw [this]; exact continuous_const
  have cn : ∀ i, Continuous (n i) := fun i => by
    have : n i = fun _ => n i 0 := funext fun x => hn i x 0
    rw [this]; exact continuous_const
  have V0 : ∀ z : E × E, 0 ≤ Vz b c h z := fun z => Wf_nonneg H.bc.le _ _
  constructor
  · intro p
    refine (mean_low (σ := σ) H N T cn cK p).trans ?_
    rw [← ENNReal.ofReal_mul r0]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : ∀ i, (K i (mid h p.1) p.2.2 - K i (mid h p.2) p.2.2) + h • (n i (mid h p.1) - n i (mid h p.2)) = 0 := fun i => by
      rw [hK i (mid h p.1) (mid h p.2), hn i (mid h p.1) (mid h p.2)]; simp
    simp only [e1, smul_zero, sum_const_zero, inner_zero_right, mul_zero, add_zero, norm_zero]
    have := mul_le_mul_of_nonneg_right hr (V0 (p.1 - p.2))
    simpa using this
  · intro z
    refine (drift_low (σ := σ) H N T cn cK hx z).trans (ENNReal.ofReal_le_ofReal ?_)
    simp only [hn _ (mid h z) x₀]
    have a1 := mul_le_mul_of_nonneg_right hr (V0 (z - (x₀, 0)))
    have a2 : 5 * (h * (1 + c) / 2) ^ 2 * (h ^ 2 * ∑ i, ν.real {i} * ‖n i x₀‖ ^ 2) ≤ 5 * (h * (1 + c) / 2) ^ 2 * (h ^ 2 * V₀) := by gcongr
    linarith

end chain

section algo

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] {w : ι → ℝ} {s : E → E} {h γ : ℝ}
  [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))]
  {ν : Measure ((J → ι) × (J → ι))} [IsProbabilityMeasure ν] {m M : ℝ} {x₀ : E}

/-- **The algorithm at low friction with errors that do not depend on the position.** `S2` bounds the covariance of the errors, the batch
has two halves of `J` draws, and `rat γ h m M` is the rate. The last part is the sum of the autocorrelations of an observable `f` of the
position with Lipschitz constant one and variance `v`. -/
theorem low_add {ζ : ι → E} (T : Tgt s m M) (hx : s x₀ = 0) (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (m0 : ∑ i, w i • ζ i = 0)
    (hN : 2 ≤ Fintype.card J) (hν : ∀ b, ν.real {b} = CutSharp.pp (pr w) b) (h0 : 0 < h) (γ0 : 0 < γ) (G0 : 0 < gap γ h m M)
    (hg : γ * h ≤ 1) (hM : 2 * M * h ≤ γ) {S2 : ℝ} (hS : ∀ e, ⟪Cv w ζ e, e⟫ ≤ S2 * ‖e‖ ^ 2) (S0 : 0 ≤ S2)
    (hz : h ^ 2 * S2 / (2 * Fintype.card J) ≤ rat γ h m M) :
    ∃ μs : Measure (E × E), IsProbabilityMeasure μs ∧ Pa ν s (fun i _ => ζ i) h γ ∘ₘ μs = μs ∧
      (∀ μ' : Measure (E × E), IsProbabilityMeasure μ' → Pa ν s (fun i _ => ζ i) h γ ∘ₘ μ' = μ' → μ' = μs) ∧
      ∫⁻ q, ENNReal.ofReal (‖q.1 - x₀‖ ^ 2) ∂μs ≤
        ENNReal.ofReal (54 * γ * h * Module.finrank ℝ E / (Wt γ m M * rat γ h m M)) ∧
      (∀ (x v : E) (k : ℕ), ∃ Q ∈ Cpl μs ((Pa ν s (fun i _ => ζ i) h γ ^ k) (x, v)),
        ∫⁻ p, ENNReal.ofReal (‖p.1.1 - p.2.1‖ ^ 2) ∂Q ≤ ENNReal.ofReal ((1 - rat γ h m M) ^ k * (108 / Wt γ m M *
          (γ * h * Module.finrank ℝ E / rat γ h m M + 3 * Wt γ m M * ‖x + (h / 2) • v - x₀‖ ^ 2 + ‖v‖ ^ 2)))) ∧
      ∀ f : E → ℝ, (∀ x y, |f x - f y| ≤ ‖x - y‖) → ∀ v : ℝ, v = ∫ z, (f z.1 - ∫ w, f w.1 ∂μs) ^ 2 ∂μs → 0 < v → ∀ k : ℕ,
        1 + 2 * ∑ j ∈ range k, |acov (Pa ν s (fun i _ => ζ i) h γ) μs (fun q => f q.1) (j + 1)| / v ≤
          3 + 4 / rat γ h m M + 2 / rat γ h m M *
            max 0 (log (108 * γ * h * Module.finrank ℝ E / (Wt γ m M * rat γ h m M * v))) := by
  obtain ⟨ρ0, ρ1, c0, c1, b, H, D1, D2⟩ := num_low E γ0 h0 T.m0 T.mM G0 hg hM
  have W0 := Wt_pos (γ := γ) T.m0 T.mM
  have nm := fun w : E × E => low_num (b := b) h0 W0 c0 c1 H.bc D1 D2 w
  have N0 : (0 : ℝ) < Fintype.card J := by have : 0 < Fintype.card J := by omega
                                           exact_mod_cast this
  have eν : CutSharp.pp (pr w) = fun b => ν.real {b} := funext fun b => (hν b).symm
  have N := bat_algo (J := J) (ξ := fun i (_ : E) => ζ i) w0 w1 (fun _ => m0) hN (fun _ => hS) S0 h
  rw [eν] at N
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = rat γ h m M := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = Wt γ m M := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = Module.finrank ℝ E := ⟨_, rfl⟩
  have D0 : 0 ≤ D := by rw [hD]; exact Nat.cast_nonneg _
  rw [← hρ] at ρ0 ρ1 hz H ⊢
  rw [← hW] at W0 nm ⊢
  rw [← hD]
  have ρ6 : ρ ≤ 1 / 6 := by linarith
  have hr : (1 - ρ) ^ 2 + 4 / 3 * (19 / 32 * min (h ^ 2 * S2 / (2 * Fintype.card J)) (3 / 2)) ≤ 1 - ρ := by
    have := (min_le_left (h ^ 2 * S2 / (2 * Fintype.card J)) (3 / 2)).trans hz
    nlinarith
  -- the noise at the mode
  have hV : ∑ b, ν.real {b} * ‖nb (J := J) (fun i (_ : E) => ζ i) b x₀‖ ^ 2 ≤ D * S2 / (2 * Fintype.card J) := by
    simp only [hν]
    rw [nb_sq (ξ := fun i (_ : E) => ζ i) w0 w1 (fun _ => m0) hN x₀, hD]
    gcongr
    exact trace_le hS
  have hC : 5 * (h * (1 + ca γ h) / 2) ^ 2 * (h ^ 2 * (D * S2 / (2 * Fintype.card J))) +
      cs γ h ^ 2 * Module.finrank ℝ E * (h ^ 2 / 4 * (1 + 2 * b / ca γ h + 1 / ca γ h)) ≤ 3 * (γ * h) * h ^ 2 * D := by
    have a := drift_num c0 c1 (one_sub_ca γ h) H.b1 ρ1
    have k1 : h ^ 2 * (D * S2 / (2 * Fintype.card J)) ≤ D * ρ := by
      calc _ = D * (h ^ 2 * S2 / (2 * Fintype.card J)) := by ring
        _ ≤ _ := by gcongr
    rw [cs_sq γ0 h0.le, ← hD]
    calc _ ≤ 5 * (h * (1 + ca γ h) / 2) ^ 2 * (D * ρ) + (1 - ca γ h ^ 2) * D * (h ^ 2 / 4 * (1 + 2 * b / ca γ h + 1 / ca γ h)) := by gcongr
      _ = h ^ 2 * D * (5 * ((1 + ca γ h) / 2) ^ 2 * ρ + (1 - ca γ h ^ 2) * (1 / 4 * (1 + 2 * b / ca γ h + 1 / ca γ h))) := by ring
      _ ≤ h ^ 2 * D * (3 * (γ * h)) := by gcongr
      _ = _ := by ring
  obtain ⟨G2, dr⟩ := add_low (σ := cs γ h) H N T (fun _ _ _ => rfl) (fun _ _ _ => rfl) hx (by linarith) hr hV hC
  have eP : Pa ν s (fun i _ => ζ i) h γ = rk (ν.prod (stdGaussian E)) (Fs s (nb fun i _ => ζ i) (Kb (fun i _ => ζ i) h) h (ca γ h) (cs γ h)) := by
    rw [Pa, step_eq hN]
  have cK : ∀ b, Continuous (Kb (J := J) (fun i (_ : E) => ζ i) h b) := fun b => by
    have : Kb (J := J) (fun i (_ : E) => ζ i) h b = fun _ => Kb (J := J) (fun i (_ : E) => ζ i) h b 0 := rfl
    rw [this]; exact continuous_const
  have cn : ∀ b, Continuous (nb (J := J) (fun i (_ : E) => ζ i) b) := fun b => by
    have : nb (J := J) (fun i (_ : E) => ζ i) b = fun _ => nb (J := J) (fun i (_ : E) => ζ i) b 0 := rfl
    rw [this]; exact continuous_const
  have mF : Measurable (Fs s (nb (J := J) fun i (_ : E) => ζ i) (Kb (fun i (_ : E) => ζ i) h) h (ca γ h) (cs γ h)) := Fs_meas T.cont cn cK
  have cF : ∀ ω, Continuous fun z => Fs s (nb (J := J) fun i (_ : E) => ζ i) (Kb (fun i (_ : E) => ζ i) h) h (ca γ h) (cs γ h) (z, ω) := fun ω =>
    (Fs_cont T.cont cn cK ω.1).comp (continuous_id.prodMk continuous_const)
  obtain ⟨A, S⟩ := Vz_sq (E := E) H.c0 h0 H.bc
  have C0 : 0 ≤ 3 * (γ * h) * h ^ 2 * D := by positivity
  obtain ⟨μs, pμ, inv, mom, uni, con⟩ := ExplMix.mix S mF cF (r := 1 - ρ) (by linarith) (by linarith) C0 dr G2
  rw [sub_sub_cancel] at mom con
  rw [eP]
  have mV : Measurable fun q : E × E => ENNReal.ofReal (Vz b (ca γ h) h (q - (x₀, 0))) :=
    (Vz_cont.comp (continuous_id.sub continuous_const)).measurable.ennreal_ofReal
  have mV2 : Measurable fun p : (E × E) × (E × E) => ENNReal.ofReal (Vz b (ca γ h) h (p.1 - p.2)) :=
    (Vz_cont.comp (continuous_fst.sub continuous_snd)).measurable.ennreal_ofReal
  have l0 : 0 ≤ 18 / (W * h ^ 2) := by positivity
  refine ⟨μs, pμ, inv, uni, ?_, fun x v k => ?_, fun f hf v hv v0 k => ?_⟩
  · have k1 : ∀ q : E × E, ENNReal.ofReal (‖q.1 - x₀‖ ^ 2) ≤ ENNReal.ofReal (18 / (W * h ^ 2)) * ENNReal.ofReal (Vz b (ca γ h) h (q - (x₀, 0))) :=
      fun q => by rw [← ENNReal.ofReal_mul l0]; exact ENNReal.ofReal_le_ofReal (nm (q - (x₀, 0))).1
    refine (lintegral_mono k1).trans ?_
    rw [lintegral_const_mul _ mV]
    refine (mul_le_mul_right mom _).trans ?_
    rw [← ENNReal.ofReal_mul l0]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by field_simp; ring))
  · obtain ⟨Q, hQ, B⟩ := con (x, v) k
    refine ⟨Q, hQ, ?_⟩
    have k1 : ∀ p : (E × E) × (E × E), ENNReal.ofReal (‖p.1.1 - p.2.1‖ ^ 2) ≤
        ENNReal.ofReal (18 / (W * h ^ 2)) * ENNReal.ofReal (Vz b (ca γ h) h (p.1 - p.2)) :=
      fun p => by rw [← ENNReal.ofReal_mul l0]; exact ENNReal.ofReal_le_ofReal (nm (p.1 - p.2)).1
    refine (lintegral_mono k1).trans ?_
    rw [lintegral_const_mul _ mV2]
    refine (mul_le_mul_right B _).trans ?_
    rw [← ENNReal.ofReal_mul l0]
    refine ENNReal.ofReal_le_ofReal ?_
    have up := (nm ((x, v) - (x₀, 0))).2
    have e1 : mid h (((x, v) : E × E) - (x₀, 0)) = x + (h / 2) • v - x₀ := by simp [mid]; abel
    rw [e1, Prod.snd_sub, sub_zero] at up
    have q0 : 0 ≤ (1 - ρ) ^ k := pow_nonneg (by linarith) k
    calc _ ≤ 18 / (W * h ^ 2) * ((1 - ρ) ^ k * (2 * (3 * (γ * h) * h ^ 2 * D / ρ) +
          2 * (8 * (W * h ^ 2) * ‖x + (h / 2) • v - x₀‖ ^ 2 + 13 / 5 * h ^ 2 * ‖v‖ ^ 2))) := by gcongr
      _ = (1 - ρ) ^ k * (108 / W * (γ * h * D / ρ + 8 / 3 * W * ‖x + (h / 2) • v - x₀‖ ^ 2 + 13 / 15 * ‖v‖ ^ 2)) := by field_simp; ring
      _ ≤ (1 - ρ) ^ k * (108 / W * (γ * h * D / ρ + 3 * W * ‖x + (h / 2) • v - x₀‖ ^ 2 + 1 * ‖v‖ ^ 2)) := by gcongr <;> norm_num
      _ = _ := by rw [one_mul]
  · have cf : Continuous f := (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by
      rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul]; exact hf x y).continuous
    have key := ExplMix.ess S mF (r := 1 - ρ) (B := 3 * (γ * h) * h ^ 2 * D / ρ) (by linarith) (by linarith) (by positivity) G2 inv mom
      (f := fun q => f q.1) (cf.comp continuous_fst).measurable l0 (fun p => by
        refine le_trans ?_ (nm (p.1 - p.2)).1
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hf _ _) 2) hv v0 k
    rw [sub_sub_cancel] at key
    refine key.trans (le_of_eq ?_)
    have : 2 * (18 / (W * h ^ 2)) * (3 * (γ * h) * h ^ 2 * D / ρ) / v = 108 * γ * h * D / (W * ρ * v) := by field_simp; ring
    rw [this]

end algo

end RTS.ExplLowAlgo
