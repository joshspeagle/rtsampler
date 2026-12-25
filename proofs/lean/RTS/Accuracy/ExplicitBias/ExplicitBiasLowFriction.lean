import RTS.Accuracy.ExplicitBias.ExplicitBiasPosition
import RTS.Accuracy.LowFriction.LowFrictionAlgorithmGeneral

/-!
# The bias of the algorithm at lower frictions (paper: `thm:explicit-bias`, settings of `prop:low-friction`(iii) and (iv))

The cost is the form `ExplLow.Vz`, which contracts at the rate `ExplCircle.rat` without the condition `5 h √M ≤ 1 - e^{-γ h}`. `low` treats
errors that do not depend on the position and `low_gen` errors that do. `D` is the dimension.
-/

open Finset Real MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.NearLow

open AlgoTwo BatchVar RateTarget RatePair RateEnergy RateKernel RateTransport RateMixing RateCut RateBatch RateAlgo RateGeneral RandomStep
  RefreshExpansion ExplCircle ExplStep ExplLow ExplNum ExplClean ExplLowAlgo ExplLowGen ExplLowFull NearAvg NearStep NearBias NearAdd NearWtd
open ChainStep (mid)

section numbers

/-- The rate is small against the curvature: `ρ² W ≤ M² h² / 12`. -/
theorem rat_W {γ h m M : ℝ} (γ0 : 0 < γ) (h0 : 0 < h) (m0 : 0 < m) (mM : m ≤ M) (r0 : 0 < rat γ h m M) (r1 : rat γ h m M ≤ γ * h / 6) :
    rat γ h m M ^ 2 * Wt γ m M ≤ (M * h) ^ 2 / 12 := by
  have M0 : 0 < M := m0.trans_le mM
  obtain ⟨g, hg⟩ : ∃ g, g = √(m * M) := ⟨_, rfl⟩
  have g0 : 0 < g := by rw [hg]; exact Real.sqrt_pos.mpr (mul_pos m0 M0)
  have g2 : g ^ 2 = m * M := by rw [hg]; exact Real.sq_sqrt (mul_pos m0 M0).le
  have gM : g ≤ M := abs_le_of_sq_le_sq' (by rw [g2]; nlinarith) M0.le |>.2
  have r2 : rat γ h m M ≤ M * h / (3 * γ) := by
    unfold rat
    rw [← hg]
    calc _ ≤ g * (2 * g * h ^ 2) / (3 * (m + M) * (γ * h)) := by gcongr; exact min_le_right _ _
      _ = 2 * g ^ 2 * h / (3 * (m + M) * γ) := by field_simp
      _ ≤ M * h / (3 * γ) := by
          rw [g2, div_le_div_iff₀ (by positivity) (by positivity)]
          have : 2 * (m * M) ≤ M * (m + M) := by nlinarith
          calc _ = 2 * (m * M) * (h * (3 * γ)) := by ring
            _ ≤ M * (m + M) * (h * (3 * γ)) := by gcongr
            _ = _ := by ring
  obtain ⟨r, hr⟩ : ∃ r, r = rat γ h m M := ⟨_, rfl⟩
  rw [← hr] at r0 r1 r2 ⊢
  have a1 : r * γ ≤ M * h / 3 := by
    calc _ ≤ M * h / (3 * γ) * γ := by gcongr
      _ = _ := by field_simp
  have a2 : (r * γ) ^ 2 ≤ (M * h / 3) ^ 2 := pow_le_pow_left₀ (by positivity) a1 2
  have a3 : r * r ≤ γ * h / 6 * (M * h / (3 * γ)) := mul_le_mul r1 r2 r0.le (by positivity)
  have a4 : γ * h / 6 * (M * h / (3 * γ)) = M * h ^ 2 / 18 := by field_simp; norm_num
  rw [a4] at a3
  have a5 : r * r * g ≤ M * h ^ 2 / 18 * M := mul_le_mul a3 gM g0.le (by positivity)
  unfold Wt
  rw [← hg]
  nlinarith

/-- The local error with the constants of the form. `P` is the part without the velocity. -/
theorem arith_low {h γ Q P : ℝ} (h0 : 0 < h) (γ0 : 0 < γ) (g1 : γ * h ≤ 1) (Q0 : 0 ≤ Q) :
    h ^ 3 * ((h * 12 + 137 / 10 / γ) * Q + P * 12) ≤ h ^ 3 / γ * (257 / 10 * Q + 12 * γ * P) := by
  have e : h ^ 3 * ((h * 12 + 137 / 10 / γ) * Q + P * 12) = h ^ 3 / γ * ((12 * (γ * h) + 137 / 10) * Q + 12 * γ * P) := by field_simp
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have := mul_le_mul_of_nonneg_right g1 Q0
  linarith

end numbers

section form

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The form against the distances of the midpoints and of the velocities. -/
theorem form_hi {h γ m M b : ℝ} (h0 : 0 < h) (γ0 : 0 < γ) (m0 : 0 < m) (mM : m ≤ M)
    (up : ∀ z : E × E, Vz b (ca γ h) h z ≤ 8 * (Wt γ m M * h ^ 2) * ‖mid h z‖ ^ 2 + 13 / 5 * h ^ 2 * ‖z.2‖ ^ 2) (p : (E × E) × (E × E)) :
    18 / (Wt γ m M * h ^ 2) * Vz b (ca γ h) h (p.1 - p.2) ≤ (12 * ‖mid h p.1 - mid h p.2‖ + 137 / 10 / γ * ‖p.1.2 - p.2.2‖) ^ 2 := by
  have W0 := Wt_pos (γ := γ) m0 mM
  have W1 : γ ^ 2 / 4 ≤ Wt γ m M := by unfold Wt; linarith [Real.sqrt_nonneg (m * M)]
  have a := up (p.1 - p.2)
  rw [ExplLow.mid_sub, Prod.snd_sub] at a
  obtain ⟨d, hd⟩ : ∃ d, d = ‖mid h p.1 - mid h p.2‖ := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f, f = ‖p.1.2 - p.2.2‖ := ⟨_, rfl⟩
  have d0 : 0 ≤ d := by rw [hd]; positivity
  have f0 : 0 ≤ f := by rw [hf]; positivity
  rw [← hd, ← hf] at a ⊢
  have a1 : 234 / 5 / Wt γ m M ≤ (137 / 10 / γ) ^ 2 := by
    rw [div_pow, div_le_div_iff₀ W0 (by positivity)]
    nlinarith
  calc _ ≤ 18 / (Wt γ m M * h ^ 2) * (8 * (Wt γ m M * h ^ 2) * d ^ 2 + 13 / 5 * h ^ 2 * f ^ 2) := mul_le_mul_of_nonneg_left a (by positivity)
    _ = 144 * d ^ 2 + 234 / 5 / Wt γ m M * f ^ 2 := by field_simp; ring
    _ ≤ 144 * d ^ 2 + (137 / 10 / γ) ^ 2 * f ^ 2 := by gcongr
    _ ≤ _ := by
        have : 0 ≤ 12 * d * (137 / 10 / γ * f) := by positivity
        nlinarith

end form

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] {w : ι → ℝ} [MeasurableSpace (J → ι)]
  [MeasurableSingletonClass ((J → ι) × (J → ι))] {ν : Measure ((J → ι) × (J → ι))} [IsProbabilityMeasure ν]
variable {U : E → ℝ} {s : E → E} {Ds : E → E →L[ℝ] E} {m M M₃ h γ η : ℝ} {x₀ : E}

set_option maxHeartbeats 800000 in
/-- **The bias at lower frictions for errors that do not depend on the position.** The conditions on the step and on the covariance `S2` of
the errors are those of `ExplLowAlgo.low_add`, `rat γ h m M` is the rate, and `E ‖ζ‖⁴ ≤ (2 (N - 1) η²)²` with `h η ≤ 1`. For the exact
gradient `S2 = η = 0`. -/
theorem low {ζ : ι → E} (Q : Pot U s Ds m M M₃ x₀) (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (m0 : ∑ i, w i • ζ i = 0) (hN : 2 ≤ Fintype.card J)
    (hν : ∀ b, ν.real {b} = CutSharp.pp (BatchVar.pr w) b) (h0 : 0 < h) (γ0 : 0 < γ) (G0 : 0 < gap γ h m M) (hg : γ * h ≤ 1) (hM : 2 * M * h ≤ γ)
    {S2 : ℝ} (hS : ∀ e, ⟪Cv w ζ e, e⟫ ≤ S2 * ‖e‖ ^ 2) (S0 : 0 ≤ S2) (hz : h ^ 2 * S2 / (2 * Fintype.card J) ≤ rat γ h m M) (η0 : 0 ≤ η)
    (hη : ∑ i, w i * ‖ζ i‖ ^ 4 ≤ (2 * (Fintype.card J - 1) * η ^ 2) ^ 2) (n2 : h * η ≤ 1)
    {μs : Measure (E × E)} [IsProbabilityMeasure μs] (inv : Pa ν s (fun i _ => ζ i) h γ ∘ₘ μs = μs) {f : E → ℝ}
    (hf : ∀ x y, |f x - f y| ≤ ‖x - y‖) :
    |∫ q, f q.1 ∂μs - ∫ x, f x ∂volume.tilted fun x => -U x| ≤ h ^ 3 / (γ * rat γ h m M) * (4 * (γ * M * √(Module.finrank ℝ E)) +
      18 * (M * √(M * Module.finrank ℝ E)) + 21 * (M₃ * Module.finrank ℝ E) + 31 * (η ^ 2 * √(M * Module.finrank ℝ E)) + 720 * η ^ 3) := by
  have mM := Q.T.mM
  have mp := Q.T.m0
  have M0 := Q.T.M0
  have M30 := Q.M30
  obtain ⟨ρ0, ρ1, c0, c1, b, H, D1, D2⟩ := num_low E γ0 h0 mp mM G0 hg hM
  have W0 := Wt_pos (γ := γ) mp mM
  have nm := fun w : E × E => low_num (b := b) h0 W0 c0 c1 H.bc D1 D2 w
  have DE : (1 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast Module.finrank_pos (R := ℝ) (M := E)
  have eν : (fun b => ν.real {b}) = CutSharp.pp (BatchVar.pr w) := funext hν
  have N := bat_algo (J := J) (ξ := fun i (_ : E) => ζ i) w0 w1 (fun _ => m0) hN (fun _ => hS) S0 h
  rw [← eν] at N
  obtain ⟨μ', p', inv', uni, mom, con, -⟩ := low_add (ν := ν) (ζ := ζ) Q.T Q.zero w0 w1 m0 hN hν h0 γ0 G0 hg hM hS S0 hz
  obtain rfl := uni μs inferInstance inv
  have B : Btc (fun b => ν.real {b}) (nb (J := J) fun i (_ : E) => ζ i) (Kb (fun i (_ : E) => ζ i) h) h η 0 0 := by
    rw [eν]
    refine NearBatch.btc w0 w1 (fun _ => m0) (fun _ => continuous_const) hN h0.le η0 (fun _ => hη) le_rfl le_rfl (fun x y v => ?_) fun x y => ?_
    · have : ∀ b : (J → ι) × (J → ι), Kb (fun i (_ : E) => ζ i) h b x v - Kb (fun i (_ : E) => ζ i) h b y v = 0 := fun b => sub_self _
      simp [this]
    · have : ∀ b : (J → ι) × (J → ι), nb (fun i (_ : E) => ζ i) b x - nb (fun i (_ : E) => ζ i) b y = 0 := fun b => sub_self _
      simp [this]
  have eP : Pa ν s (fun i _ => ζ i) h γ = rk (ν.prod (stdGaussian E)) (Fs s (nb fun i _ => ζ i) (Kb (fun i _ => ζ i) h) h (ca γ h) (cs γ h)) := by
    rw [Pa, step_eq hN]
  have up := fun z => (nm z).2
  have lo := fun z => (nm z).1
  have fh := form_hi (E := E) (b := b) h0 γ0 mp mM up
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = rat γ h m M := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = Wt γ m M := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = Module.finrank ℝ E := ⟨_, rfl⟩
  rw [← hρ] at ρ0 ρ1 hz H con ⊢
  rw [← hW] at W0 lo fh con
  have ρ6 : ρ ≤ 1 / 6 := by linarith
  have hr : (1 - ρ) ^ 2 + 4 / 3 * (19 / 32 * min (h ^ 2 * S2 / (2 * Fintype.card J)) (3 / 2)) ≤ 1 - ρ := by
    have := (min_le_left (h ^ 2 * S2 / (2 * Fintype.card J)) (3 / 2)).trans hz
    nlinarith
  have ct := (add_low (σ := cs γ h) H N Q.T (fun _ _ _ => rfl) (fun _ _ _ => rfl) Q.zero (r := 1 - ρ) (by linarith) hr le_rfl le_rfl).1
  have mV : Measurable fun p : (E × E) × (E × E) => Vz b (ca γ h) h (p.1 - p.2) :=
    (Vz_cont.comp (continuous_fst.sub continuous_snd)).measurable
  have a0 : 0 < 18 / (W * h ^ 2) := by positivity
  have Mh : M * h ^ 2 ≤ 1 / 2 := by
    have : 2 * M * h * h ≤ γ * h := by gcongr
    linarith
  have fin := bias_sq (Lx := 12) (Lv := 137 / 10 / γ) (r := ρ) (V := fun p => 18 / (W * h ^ 2) * Vz b (ca γ h) h (p.1 - p.2)) Q rfl B h0.le Mh n2
    (by linarith) c1 (cs_sq γ0 h0.le) DE (by norm_num) (by positivity) (mV.const_mul _) ρ0 (by linarith)
    (fun p => by
      simp only [ENNReal.ofReal_mul a0.le]
      rw [lintegral_const_mul _ mV.ennreal_ofReal, mul_left_comm]
      exact mul_le_mul_right (ct p) _)
    fh (fun p => lo (p.1 - p.2)) (μs := μs)
    (fun x => by
      refine ⟨1 - ρ, 108 / W * (γ * h * Module.finrank ℝ E / ρ + 3 * W * ‖x.1 + (h / 2) • x.2 - x₀‖ ^ 2 + ‖x.2‖ ^ 2), by linarith, by linarith,
        by positivity, fun j => ?_⟩
      obtain ⟨T, hT, b⟩ := con x.1 x.2 j
      exact ⟨T, by rw [← eP]; exact hT, b⟩)
    mom hf
  refine fin.trans ?_
  rw [← hD] at DE ⊢
  obtain ⟨Y, hY⟩ : ∃ Y, Y = M * √(M * D) / 3 + 2 / 5 * (M₃ * D) + 3 / 5 * (η ^ 2 * √(M * D)) + 14 * η ^ 3 := ⟨_, rfl⟩
  have Y0 : 0 ≤ Y := by rw [hY]; positivity
  have e2 : del M M₃ h η 0 0 D 12 (137 / 10 / γ) = h ^ 3 * ((h * 12 + 137 / 10 / γ) * Y + M * √D / 6 * 12) := by
    rw [hY]; unfold del; ring
  rw [e2]
  refine (mul_le_mul_of_nonneg_left (arith_low h0 γ0 hg Y0) (by positivity)).trans ?_
  have t1 : 0 ≤ γ * M * √D := by positivity
  have t2 : 0 ≤ M₃ * D := by positivity
  have t3 : 0 ≤ η ^ 2 * √(M * D) := by positivity
  have t4 : 0 ≤ η ^ 3 := by positivity
  have t5 : 0 ≤ M * √(M * D) := by positivity
  calc _ = h ^ 3 / (γ * ρ) * (2 * (257 / 10 * Y + 12 * γ * (M * √D / 6))) := by field_simp
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [hY]; linarith

set_option maxHeartbeats 1600000 in
/-- **The bias at lower frictions for errors that depend on the position.** The conditions on the errors and on the step are those of
`ExplLowFull.low_gen`, and `E ‖ξ x‖⁴ ≤ (2 (N - 1) η²)²` at every `x` with `h η ≤ 1`. -/
theorem low_gen {ξ : ι → E → E} (Q : Pot U s Ds m M M₃ x₀) {Bn ℓd S2 : ℝ} (H : Err w ξ Bn ℓd S2) (hN : 2 ≤ Fintype.card J)
    (hν : ∀ b, ν.real {b} = CutSharp.pp (BatchVar.pr w) b) (h0 : 0 < h) (γ0 : 0 < γ)
    (C : SmallL h γ m M Bn ℓd S2 (Fintype.card J) (Module.finrank ℝ E)) (η0 : 0 ≤ η)
    (hη : ∀ x, ∑ i, w i * ‖ξ i x‖ ^ 4 ≤ (2 * (Fintype.card J - 1) * η ^ 2) ^ 2) (n2 : h * η ≤ 1)
    {μs : Measure (E × E)} [IsProbabilityMeasure μs] (inv : Pa ν s ξ h γ ∘ₘ μs = μs) {f : E → ℝ} (hf : ∀ x y, |f x - f y| ≤ ‖x - y‖) :
    |∫ q, f q.1 ∂μs - ∫ x, f x ∂volume.tilted fun x => -U x| ≤ h ^ 3 / (γ * rat γ h m M) * (14 * (γ * M * √(Module.finrank ℝ E)) +
      59 * (M * √(M * Module.finrank ℝ E)) + 70 * (M₃ * Module.finrank ℝ E) + 105 * (η ^ 2 * √(M * Module.finrank ℝ E)) +
      35 * (ℓd / √(2 * Fintype.card J) * √(M * Module.finrank ℝ E)) + 2450 * η ^ 3) := by
  have mM := Q.T.mM
  have mp := Q.T.m0
  have M0 := Q.T.M0
  have M30 := Q.M30
  have hg := C.g1
  have g2 := C.g2
  obtain ⟨ρ0, ρ1, c0, c1, b, Hn, D1, D2⟩ := num_low E γ0 h0 mp mM C.gap0 hg g2
  have W0 := Wt_pos (γ := γ) mp mM
  have nm := fun w : E × E => low_num (b := b) h0 W0 c0 c1 Hn.bc D1 D2 w
  have N2 : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hN
  have DE : (1 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast Module.finrank_pos (R := ℝ) (M := E)
  have eν : (fun b => ν.real {b}) = CutSharp.pp (BatchVar.pr w) := funext hν
  have N := bat_algo (J := J) (ξ := ξ) H.w0 H.w1 H.mean hN H.cov H.S0 h
  rw [← eν] at N
  have N' := ref_dmp (ν := ν) H hN hν h
  have B := btc_err (ν := ν) H hN hν h0 η0 hη
  obtain ⟨μ', p', inv', uni, mom, con⟩ := ExplLowFull.low_gen (ν := ν) Q.T Q.zero Q.gr Q.pos H hN hν h0 γ0 C
  obtain rfl := uni μs inferInstance inv
  have eP : Pa ν s ξ h γ = rk (ν.prod (stdGaussian E)) (Fs s (nb ξ) (Kb ξ h) h (ca γ h) (cs γ h)) := by rw [Pa, step_eq hN]
  have up := fun z => (nm z).2
  have lo := fun z => (nm z).1
  have fh := form_hi (E := E) (b := b) h0 γ0 mp mM up
  have rW := rat_W γ0 h0 mp mM ρ0 ρ1
  have rc := rat_c γ0 h0 mp mM C.gap0
  have hc := half_c (by positivity : 0 < γ * h) hg
  have cov := C.cov
  have lip := C.lip
  have small := C.small
  obtain ⟨X, hX⟩ : ∃ X, X = Bn * ℓd / (Fintype.card J - 1) := ⟨_, rfl⟩
  have X0 : 0 ≤ X := by rw [hX]; exact div_nonneg (mul_nonneg H.B0 H.ℓ0) (by linarith)
  have lipK := N'.lipK
  have lipn := N'.lipn
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = rat γ h m M := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = Wt γ m M := ⟨_, rfl⟩
  rw [← hX] at lipK small B
  rw [← hρ] at ρ0 ρ1 cov lip small Hn rc rW con ⊢
  rw [← hW] at W0 lo fh lip small D1 rW con
  have ρ6 : ρ ≤ 1 / 6 := by linarith
  have c1' : ca γ h < 1 := by have := mul_pos γ0 h0; linarith
  have cp : 0 < ca γ h := by linarith
  have q0 : 0 < 1 - ca γ h ^ 2 := by nlinarith
  have qρ : 11 / 2 * ρ ≤ 1 - ca γ h ^ 2 := by
    have a1 : 3 * ρ * (1 + ca γ h) * (1 + ca γ h) ≤ (1 - ca γ h) * (1 + ca γ h) := by gcongr
    have a2 : 46 / 25 * ρ ≤ (1 + ca γ h) * (1 + ca γ h) * ρ := by gcongr; nlinarith
    linarith
  have hr : (1 - ρ) ^ 2 + 4 / 3 * (19 / 32 * min (h ^ 2 * S2 / (2 * Fintype.card J)) (3 / 2)) ≤ 1 - 25 / 24 * ρ := by
    have := (min_le_left (h ^ 2 * S2 / (2 * Fintype.card J)) (3 / 2)).trans cov
    nlinarith
  have hK : ∀ b x v, ‖Kb (J := J) ξ h b x v‖ ≤ ‖v‖ := fun b x v =>
    norm_Ks_le ((half_scale (halves (J := J) H.w0 H.w1 H.mean hN x) h).pair (ω := 3 / 2) (by norm_num)) (by norm_num) b v
  have Mh' : M * h ^ 2 ≤ γ * h / 2 := by
    have : 2 * M * h * h ≤ γ * h := by gcongr
    linarith
  -- the contraction
  obtain ⟨Cg, hCg⟩ : ∃ Cg, Cg = Cin (ca γ h) h Bn (Module.finrank ℝ E) (4 / (1 - ca γ h ^ 2)) := ⟨_, rfl⟩
  obtain ⟨ϑ, hϑ⟩ : ∃ ϑ, ϑ = ρ / 2 / (4 * Cg) := ⟨_, rfl⟩
  have pay := pay_num cp h0 γ0 W0 ρ0 ρ6 (by linarith) hc hCg small
  have tot : (1 - ρ) ^ 2 + 4 / 3 * (19 / 32 * min (h ^ 2 * S2 / (2 * Fintype.card J)) (3 / 2)) + ρ / 4 +
      10 * h ^ 2 * (h ^ 2 * (ℓd / √(2 * Fintype.card J)) ^ 2) / (W * h ^ 2 / 12) ≤ 1 - ρ / 2 := by
    have : 10 * h ^ 2 * (h ^ 2 * (ℓd / √(2 * Fintype.card J)) ^ 2) / (W * h ^ 2 / 12) ≤ ρ / 4 := by
      rw [div_pow, Real.sq_sqrt (by positivity), div_le_iff₀ (by positivity)]
      calc _ = 240 * h ^ 2 * ℓd ^ 2 * (h ^ 2 / (48 * Fintype.card J)) := by field_simp; ring
        _ ≤ Fintype.card J * (W * ρ) * (h ^ 2 / (48 * Fintype.card J)) := by gcongr
        _ = _ := by field_simp; ring
    linarith
  have ct := contr_gen (σ := cs γ h) (U := U) (nb := Bn) (Λ := ρ / 2) (C := Cg) (ϑ := ϑ) (κ := W * h ^ 2 / 12) (a' := ρ / 4) Hn
    (by nlinarith) N Q.T B.cn B.cK (by positivity) (by positivity) D1 (by positivity) lipK lipn Q.Uc Q.smooth (cs_sq γ0 h0.le)
    (fun b x => nb_le hN H.bd b x) hK (fun x v => N'.quarter x v) (by linarith) c1' H.B0 DE (by positivity) (by linarith) (by linarith) hCg hϑ tot pay
    (sq_nonneg _)
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = Module.finrank ℝ E := ⟨_, rfl⟩
  have DE' : 1 ≤ D := by rw [hD]; exact DE
  rw [← hD] at hCg small
  have C1 : 3 / 2 * (1 - ca γ h ^ 2) * D + 5 * (h ^ 2 * Bn ^ 2) ≤ Cg := by
    rw [hCg, Cin]
    have a1 : 4 ≤ 4 / (1 - ca γ h ^ 2) := by rw [le_div_iff₀ q0]; nlinarith
    have a2 : 4 * (h ^ 2 * Bn ^ 2) ≤ 4 / (1 - ca γ h ^ 2) * (h ^ 2 * Bn ^ 2) := by gcongr
    linarith
  have C2 : 0 < 3 / 2 * (1 - ca γ h ^ 2) * D := by positivity
  have C3 : 0 < Cg := lt_of_lt_of_le (by positivity) C1
  have θ0 : 0 ≤ ϑ := by rw [hϑ]; positivity
  have θ1 : ϑ * D ≤ 1 / 66 := by
    rw [hϑ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have : 11 / 2 * ρ * D ≤ (1 - ca γ h ^ 2) * D := by gcongr
    have : 0 ≤ h ^ 2 * Bn ^ 2 := by positivity
    linarith
  have θ2 : 32 * ϑ ≤ 1 := by nlinarith
  have θ3 : ∀ (b : (J → ι) × (J → ι)) x, ϑ * ‖h • nb ξ b x‖ ^ 2 ≤ 1 / 240 := fun b x => by
    have a1 : ‖h • nb ξ b x‖ ^ 2 ≤ h ^ 2 * Bn ^ 2 := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      have := nb_le hN H.bd b x
      gcongr
    refine (mul_le_mul_of_nonneg_left a1 θ0).trans ?_
    rw [hϑ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have a2 : ρ * (h ^ 2 * Bn ^ 2) ≤ 1 / 6 * (h ^ 2 * Bn ^ 2) := by gcongr
    linarith
  have kz := kc_bd cp.le c1
  have mV : Measurable fun p : (E × E) × (E × E) => Vz b (ca γ h) h (p.1 - p.2) :=
    (Vz_cont.comp (continuous_fst.sub continuous_snd)).measurable
  have fin := bias_wgt (Lx := 12) (Lv := 137 / 10 / γ) (Λ := ρ / 2) (a := 18 / (W * h ^ 2)) (ϑ := ϑ) (k := kc (ca γ h)) (ε₁ := 1 / 240)
    (V := fun p => Vz b (ca γ h) h (p.1 - p.2)) Q rfl B h0.le (by linarith) n2 cp.le c1 (cs_sq γ0 h0.le) kz.1.le kz.2 θ0 θ2 DE (by norm_num) θ3
    (by norm_num) (by positivity) mV (by positivity) (by positivity) ct fh (fun p => lo (p.1 - p.2)) (μs := μs)
    (fun x => by
      refine ⟨exp (-(3 / 16 * ρ)), √(108 / W * (γ * h * Module.finrank ℝ E / ρ + 3 * W * ‖x.1 + (h / 2) • x.2 - x₀‖ ^ 2 + ‖x.2‖ ^ 2) *
        exp ((U (x.1 + (h / 2) • x.2) + ‖x.2‖ ^ 2) / (36 * Module.finrank ℝ E))), (exp_pos _).le, by rw [exp_lt_one_iff]; linarith,
        Real.sqrt_nonneg _, fun j => ?_⟩
      obtain ⟨T, hT, b⟩ := con x.1 x.2 j
      exact ⟨T, by rw [← eP]; exact hT, b⟩)
    mom hf
  rw [← hD] at fin ⊢
  refine fin.trans ?_
  -- the constants
  obtain ⟨l, hl⟩ : ∃ l, l = ℓd / √(2 * Fintype.card J) := ⟨_, rfl⟩
  have l0 : 0 ≤ l := by rw [hl]; exact div_nonneg H.ℓ0 (Real.sqrt_nonneg _)
  rw [← hl]
  have x1 : 384 * (h * X * √D) ≤ M := by
    have a1 : (384 * (h ^ 2 * X * √D)) ^ 2 = 147456 * ((h ^ 2 * X) ^ 2 * D) := by rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]; ring
    have a2 : 0 ≤ (h ^ 2 * X) ^ 2 * (14 * Bn ^ 2 / γ ^ 2) := by positivity
    have a3 : 0 ≤ (h ^ 2 * X) ^ 2 * D := by positivity
    have a4 : (384 * (h ^ 2 * X * √D)) ^ 2 ≤ (M * h) ^ 2 := by rw [a1]; linarith
    have a5 := (abs_le_of_sq_le_sq' a4 (by positivity)).2
    have a6 : h * (384 * (h * X * √D)) ≤ h * M := by linarith
    exact le_of_mul_le_mul_left a6 h0
  obtain ⟨Y, hY⟩ : ∃ Y, Y = M * √(M * D) / 3 + 2 / 5 * (M₃ * D) + 3 / 5 * (η ^ 2 * √(M * D)) + l * √(M * D) / 5 + 14 * η ^ 3 +
    11 / 72 * (h * X * √D) * √(M * D) := ⟨_, rfl⟩
  have Y0 : 0 ≤ Y := by rw [hY]; positivity
  have e2 : del M M₃ h η (11 / 16 * h ^ 2 * X) l D 12 (137 / 10 / γ) = h ^ 3 * ((h * 12 + 137 / 10 / γ) * Y + M * √D / 6 * 12) := by
    rw [hY]; unfold del; ring
  have r1 : exp (12 * ϑ * D + 2 * (1 / 240)) * (8 / 3 * (1 + 3 / 8 * (ρ / 2)) / (ρ / 2)) ≤ 34 / 5 / ρ := by
    have a1 : exp (12 * ϑ * D + 2 * (1 / 240)) ≤ 1320 / 1069 := exp_small (by linarith) (by norm_num)
    have a2 : 8 / 3 * (1 + 3 / 8 * (ρ / 2)) / (ρ / 2) ≤ 11 / 2 / ρ := by
      calc _ ≤ 8 / 3 * (33 / 32) / (ρ / 2) := by gcongr; linarith
        _ = _ := by field_simp; norm_num
    calc _ ≤ 1320 / 1069 * (11 / 2 / ρ) := mul_le_mul a1 a2 (by positivity) (by norm_num)
      _ = 7260 / 1069 / ρ := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (by norm_num) ρ0.le
  have p0 : 0 ≤ h ^ 3 * ((h * 12 + 137 / 10 / γ) * Y + M * √D / 6 * 12) := by positivity
  rw [e2]
  refine (mul_le_mul_of_nonneg_right r1 p0).trans ((mul_le_mul_of_nonneg_left (arith_low h0 γ0 hg Y0) (by positivity)).trans ?_)
  have t0 : h * X * √D * √(M * D) ≤ 1 / 384 * (M * √(M * D)) := by
    have : h * X * √D ≤ 1 / 384 * M := by linarith
    calc _ ≤ 1 / 384 * M * √(M * D) := by gcongr
      _ = _ := by ring
  have t1 : 0 ≤ γ * M * √D := by positivity
  have t2 : 0 ≤ M₃ * D := by positivity
  have t3 : 0 ≤ η ^ 2 * √(M * D) := by positivity
  have t4 : 0 ≤ η ^ 3 := by positivity
  have t5 : 0 ≤ l * √(M * D) := by positivity
  have t6 : 0 ≤ M * √(M * D) := by positivity
  calc _ = h ^ 3 / (γ * ρ) * (34 / 5 * (257 / 10 * Y + 12 * γ * (M * √D / 6))) := by field_simp
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [hY]; linarith

end RTS.NearLow
