import RTS.Accuracy.LowFriction.LowFrictionErrorsGeneral

/-!
# The mini-batch algorithm at low friction with errors that depend on the position (paper: `prop:low-friction`)

`SmallL` collects the conditions on the step. `low_gen`: one stationary law, and every law approaches it at the rate `3 ρ / 16` in the mean
distance, where `ρ = rat γ h m M`. `smallL_all`: all small steps satisfy the conditions if `√M - √m < γ`.
-/

open Finset Real MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.ExplLowFull

open AlgoTwo BatchVar RateTarget RatePair RateEnergy RateKernel RateTransport RateMixing RateCut RateBatch RateAlgo RateGeneral
  RandomStep RefreshExpansion ExplCircle ExplStep ExplLow ExplNum ExplClean ExplLowAlgo ExplMix ExplLowGen
open ChainStep (mid)

/-- **The conditions on the step** for halves of `N` draws in dimension `D`. -/
structure SmallL (h γ m M Bn ℓd S2 N D : ℝ) : Prop where
  g1 : γ * h ≤ 1
  g2 : 2 * M * h ≤ γ
  gap0 : 0 < gap γ h m M
  cov : h ^ 2 * S2 / (2 * N) ≤ rat γ h m M
  lip : 240 * h ^ 2 * ℓd ^ 2 ≤ N * (Wt γ m M * rat γ h m M)
  small : 12342 * (h ^ 2 * (Bn * ℓd / (N - 1))) ^ 2 * (D + 14 * Bn ^ 2 / γ ^ 2) ≤ Wt γ m M * rat γ h m M ^ 2

/-- The rate against the friction. -/
theorem rat_c {γ h m M : ℝ} (γ0 : 0 < γ) (h0 : 0 < h) (m0 : 0 < m) (mM : m ≤ M) (G0 : 0 < gap γ h m M) :
    3 * rat γ h m M * (1 + ca γ h) ≤ 1 - ca γ h := by
  obtain ⟨-, ρ1, -⟩ := cir_rate γ0 h0 m0 mM G0
  have ec : ca γ h = exp (-(γ * h / 2)) ^ 2 := by unfold ca; rw [← exp_nat_mul]; congr 1; push_cast; ring
  have t := tanh_q (γ * h / 2)
  rw [← ec] at t
  have c0 : 0 < 1 + ca γ h := by have := (ca_lt γ0 h0).1; linarith
  rw [t] at ρ1
  have : (1 - ca γ h) / (1 + ca γ h) * (1 + ca γ h) = 1 - ca γ h := by field_simp
  calc 3 * rat γ h m M * (1 + ca γ h) ≤ (1 - ca γ h) / (1 + ca γ h) * (1 + ca γ h) := by gcongr; linarith
    _ = _ := this

theorem half_c {γ h : ℝ} (g0 : 0 < γ * h) (g1 : γ * h ≤ 1) : γ * h / 2 ≤ 1 - ca γ h := by
  have a : ca γ h ≤ 1 / (1 + γ * h) := by
    unfold ca
    rw [show -γ * h = -(γ * h) by ring, Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by linarith [add_one_le_exp (γ * h)])
  have b : 1 / (1 + γ * h) ≤ 1 - γ * h / 2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  linarith

/-- The condition `pay` of the contraction. -/
theorem pay_num {c h γ X Bn D W ρ C : ℝ} (c0 : 0 < c) (h0 : 0 < h) (γ0 : 0 < γ) (W0 : 0 < W) (ρ0 : 0 < ρ) (ρ1 : ρ ≤ 1 / 6) (D0 : 0 ≤ D)
    (c1 : γ * h / 2 ≤ 1 - c) (hC : C = Cin c h Bn D (4 / (1 - c ^ 2)))
    (small : 12342 * (h ^ 2 * X) ^ 2 * (D + 14 * Bn ^ 2 / γ ^ 2) ≤ W * ρ ^ 2) :
    128 * (h ^ 2 / (W * h ^ 2 / 12) * (1 / (ρ / 4) + 10) * (11 / 16 * h ^ 2 * X) ^ 2) * C ≤ ρ / 2 * (1 - c ^ 2) := by
  have y0 : 0 < γ * h / 2 := by positivity
  have g0 : 0 < 1 - c := by linarith
  have g2 : 0 < 1 - c ^ 2 := by nlinarith
  have g3 : 1 - c ≤ 1 - c ^ 2 := by nlinarith
  have k1 : C ≤ (1 - c ^ 2) * (20 * Bn ^ 2 / γ ^ 2 + 3 / 2 * D) := by
    have t1 : 1 + 4 / (1 - c ^ 2) ≤ 5 / (1 - c ^ 2) := by
      rw [show 1 + 4 / (1 - c ^ 2) = (1 - c ^ 2 + 4) / (1 - c ^ 2) by field_simp]; gcongr; nlinarith
    have t2 : 5 / (1 - c ^ 2) * h ^ 2 ≤ (1 - c ^ 2) * (20 / γ ^ 2) := by
      rw [div_mul_eq_mul_div, mul_div_assoc', div_le_div_iff₀ g2 (by positivity)]
      have : (γ * h / 2) ^ 2 ≤ (1 - c ^ 2) ^ 2 := pow_le_pow_left₀ y0.le (c1.trans g3) 2
      nlinarith
    rw [hC, Cin]
    calc _ ≤ 5 / (1 - c ^ 2) * (h ^ 2 * Bn ^ 2) + 3 / 2 * (1 - c ^ 2) * D := by gcongr
      _ = 5 / (1 - c ^ 2) * h ^ 2 * Bn ^ 2 + 3 / 2 * (1 - c ^ 2) * D := by ring
      _ ≤ (1 - c ^ 2) * (20 / γ ^ 2) * Bn ^ 2 + 3 / 2 * (1 - c ^ 2) * D := by gcongr
      _ = _ := by ring
  have k2 : 1 / (ρ / 4) + 10 ≤ 17 / 3 / ρ := by
    rw [show 1 / (ρ / 4) + 10 = (4 + 10 * ρ) / ρ by field_simp]; gcongr; linarith
  have k3 : h ^ 2 / (W * h ^ 2 / 12) = 12 / W := by field_simp
  have k4 : 0 ≤ Bn ^ 2 / γ ^ 2 := by positivity
  have k5 : 20 * Bn ^ 2 / γ ^ 2 + 3 / 2 * D ≤ 3 / 2 * (D + 14 * Bn ^ 2 / γ ^ 2) := by
    have e1 : 20 * Bn ^ 2 / γ ^ 2 = 20 * (Bn ^ 2 / γ ^ 2) := by ring
    have e2 : 14 * Bn ^ 2 / γ ^ 2 = 14 * (Bn ^ 2 / γ ^ 2) := by ring
    rw [e1, e2]; linarith
  have C0 : 0 ≤ C := by rw [hC, Cin]; positivity
  rw [k3]
  calc _ ≤ 128 * (12 / W * (17 / 3 / ρ) * (11 / 16 * h ^ 2 * X) ^ 2) * ((1 - c ^ 2) * (3 / 2 * (D + 14 * Bn ^ 2 / γ ^ 2))) := by
        gcongr
        exact k1.trans (by gcongr)
    _ = (1 - c ^ 2) / (2 * W * ρ) * (12342 * (h ^ 2 * X) ^ 2 * (D + 14 * Bn ^ 2 / γ ^ 2)) := by field_simp; ring
    _ ≤ (1 - c ^ 2) / (2 * W * ρ) * (W * ρ ^ 2) := by gcongr
    _ = _ := by field_simp

/-- The last step of the bound for the distance. -/
theorem fin_num {W h ρ γ D V y v e e' q : ℝ} (W0 : 0 < W) (h0 : 0 < h) (ρ0 : 0 < ρ) (γ0 : 0 < γ) (D0 : 0 ≤ D) (V0 : 0 ≤ V)
    (up : V ≤ 8 * (W * h ^ 2) * y ^ 2 + 13 / 5 * h ^ 2 * v ^ 2) (e0 : 0 ≤ e) (ee : e ≤ e') (q0 : 0 ≤ q) :
    √(18 / (W * h ^ 2)) * (q * √((2 * (3 * (γ * h) * h ^ 2 * D / ρ) + 2 * V) * e)) ≤
      q * √(108 / W * (γ * h * D / ρ + 3 * W * y ^ 2 + v ^ 2) * e') := by
  have l0 : 0 ≤ 18 / (W * h ^ 2) := by positivity
  have k : 18 / (W * h ^ 2) * (2 * (3 * (γ * h) * h ^ 2 * D / ρ) + 2 * V) ≤ 108 / W * (γ * h * D / ρ + 3 * W * y ^ 2 + v ^ 2) := by
    calc _ ≤ 18 / (W * h ^ 2) * (2 * (3 * (γ * h) * h ^ 2 * D / ρ) + 2 * (8 * (W * h ^ 2) * y ^ 2 + 13 / 5 * h ^ 2 * v ^ 2)) := by gcongr
      _ = 108 / W * (γ * h * D / ρ + 8 / 3 * W * y ^ 2 + 13 / 15 * v ^ 2) := by field_simp; ring
      _ ≤ 108 / W * (γ * h * D / ρ + 3 * W * y ^ 2 + 1 * v ^ 2) := by gcongr <;> norm_num
      _ = _ := by rw [one_mul]
  have e1 : √(18 / (W * h ^ 2)) * (q * √((2 * (3 * (γ * h) * h ^ 2 * D / ρ) + 2 * V) * e)) =
      q * √(18 / (W * h ^ 2) * (2 * (3 * (γ * h) * h ^ 2 * D / ρ) + 2 * V) * e) := by
    rw [mul_assoc (18 / (W * h ^ 2)), Real.sqrt_mul l0]; ring
  rw [e1]
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) q0
  exact mul_le_mul k ee e0 (by positivity)

section algo

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] {w : ι → ℝ} {s : E → E} {ξ : ι → E → E} {h γ : ℝ}
  [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))]
  {ν : Measure ((J → ι) × (J → ι))} [IsProbabilityMeasure ν] {m M : ℝ} {x₀ : E}

set_option maxHeartbeats 1600000 in
/-- **The algorithm at low friction with errors that depend on the position.** `x₀` is the mode and `U` the potential. -/
theorem low_gen (T : Tgt s m M) (hx : s x₀ = 0) {U : E → ℝ} (gr : ∀ x, HasGradientAt U (-(s x)) x) (U0 : ∀ x, 0 ≤ U x)
    {Bn ℓd S2 : ℝ} (H : Err w ξ Bn ℓd S2) (hN : 2 ≤ Fintype.card J) (hν : ∀ b, ν.real {b} = CutSharp.pp (pr w) b) (h0 : 0 < h) (γ0 : 0 < γ)
    (C : SmallL h γ m M Bn ℓd S2 (Fintype.card J) (Module.finrank ℝ E)) :
    ∃ μs : Measure (E × E), IsProbabilityMeasure μs ∧ Pa ν s ξ h γ ∘ₘ μs = μs ∧
      (∀ μ' : Measure (E × E), IsProbabilityMeasure μ' → Pa ν s ξ h γ ∘ₘ μ' = μ' → μ' = μs) ∧
      ∫⁻ q, ENNReal.ofReal (‖q.1 - x₀‖ ^ 2) ∂μs ≤
        ENNReal.ofReal (54 * γ * h * Module.finrank ℝ E / (Wt γ m M * rat γ h m M)) ∧
      ∀ (x v : E) (k : ℕ), ∃ Q ∈ Cpl μs ((Pa ν s ξ h γ ^ k) (x, v)),
        ∫⁻ p, ENNReal.ofReal ‖p.1.1 - p.2.1‖ ∂Q ≤ ENNReal.ofReal (exp (-(3 / 16 * rat γ h m M)) ^ k *
          √(108 / Wt γ m M * (γ * h * Module.finrank ℝ E / rat γ h m M + 3 * Wt γ m M * ‖x + (h / 2) • v - x₀‖ ^ 2 + ‖v‖ ^ 2) *
            exp ((U (x + (h / 2) • v) + ‖v‖ ^ 2) / (36 * Module.finrank ℝ E)))) := by
  obtain ⟨ρ0, ρ1, c0, c1, b, Hn, D1, D2⟩ := num_low E γ0 h0 T.m0 T.mM C.gap0 C.g1 C.g2
  have W0 := Wt_pos (γ := γ) T.m0 T.mM
  have nm := fun w : E × E => low_num (b := b) h0 W0 c0 c1 Hn.bc D1 D2 w
  have N2 : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hN
  have N0 : (0 : ℝ) < Fintype.card J := by linarith
  have eν : CutSharp.pp (pr w) = fun b => ν.real {b} := funext fun b => (hν b).symm
  have N := bat_algo (J := J) (ξ := ξ) H.w0 H.w1 H.mean hN H.cov H.S0 h
  rw [eν] at N
  have N' := ref_dmp (ν := ν) H hN hν h
  have g0 : 0 < γ * h := by positivity
  have rc := rat_c γ0 h0 T.m0 T.mM C.gap0
  have hc := half_c g0 C.g1
  have Dp : (1 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast Module.finrank_pos (R := ℝ) (M := E)
  have cov := C.cov
  have lip := C.lip
  have small := C.small
  have g2 := C.g2
  obtain ⟨X, hX⟩ : ∃ X, X = Bn * ℓd / (Fintype.card J - 1) := ⟨_, rfl⟩
  have X0 : 0 ≤ X := by rw [hX]; exact div_nonneg (mul_nonneg H.B0 H.ℓ0) (by linarith)
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = rat γ h m M := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = Wt γ m M := ⟨_, rfl⟩
  have lipK := N'.lipK
  have lipn := N'.lipn
  rw [← hX] at lipK small
  rw [← hρ] at ρ0 ρ1 cov lip small Hn rc ⊢
  rw [← hW] at W0 nm lip small D1 ⊢
  have ρ6 : ρ ≤ 1 / 6 := by have := C.g1; linarith
  have c1' : ca γ h < 1 := by linarith
  have cp : 0 < ca γ h := by linarith
  have q0 : 0 < 1 - ca γ h ^ 2 := by nlinarith
  have qρ : 3 * ρ ≤ 1 - ca γ h ^ 2 := by
    have : 3 * ρ * (1 + ca γ h) * (1 + ca γ h) ≤ (1 - ca γ h) * (1 + ca γ h) := by gcongr
    nlinarith [mul_pos ρ0 cp, mul_pos (mul_pos ρ0 cp) cp]
  have hr : (1 - ρ) ^ 2 + 4 / 3 * (19 / 32 * min (h ^ 2 * S2 / (2 * Fintype.card J)) (3 / 2)) ≤ 1 - 25 / 24 * ρ := by
    have := (min_le_left (h ^ 2 * S2 / (2 * Fintype.card J)) (3 / 2)).trans cov
    nlinarith
  have cK : ∀ b, Continuous (Kb (J := J) ξ h b) := fun b =>
    Kx_cont (halves (J := J) H.w0 H.w1 H.mean hN) (by norm_num) (fun a => Rb_cont H.cont a) h b
  have cn : ∀ b, Continuous (nb (J := J) ξ b) := fun b =>
    ((av_cont H.cont b.1).add (av_cont H.cont b.2)).const_smul (1 / 2 : ℝ)
  have cU : Continuous U := continuous_iff_continuousAt.mpr fun x => (gr x).continuousAt
  have hK : ∀ b x v, ‖Kb (J := J) ξ h b x v‖ ≤ ‖v‖ := fun b x v =>
    norm_Ks_le ((half_scale (halves (J := J) H.w0 H.w1 H.mean hN x) h).pair (ω := 3 / 2) (by norm_num)) (by norm_num) b v
  have sq := cs_sq γ0 h0.le
  -- the contraction
  have Mh : M * h ^ 2 ≤ 1 - ca γ h := by
    have : 2 * M * h * h ≤ γ * h := by gcongr
    linarith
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
  have G1 := contr_gen (σ := cs γ h) (U := U) (nb := Bn) (Λ := ρ / 2) (C := Cg) (ϑ := ϑ) (κ := W * h ^ 2 / 12) (a' := ρ / 4) Hn
    (by nlinarith) N T cn cK (by positivity) (by positivity) D1 (by positivity) lipK lipn cU (smooth_of T gr) sq (fun b x => nb_le hN H.bd b x) hK
    (fun x v => N'.quarter x v) Mh c1' H.B0 Dp (by positivity) (by linarith) (by linarith) hCg hϑ tot pay (sq_nonneg _)
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = Module.finrank ℝ E := ⟨_, rfl⟩
  rw [← hD] at hCg Dp ⊢
  have Cg1 : 18 * ρ * D ≤ 4 * Cg := by
    have a1 : 0 ≤ (1 + 4 / (1 - ca γ h ^ 2)) * (h ^ 2 * Bn ^ 2) := by positivity
    have a2 : 3 * ρ * D ≤ (1 - ca γ h ^ 2) * D := by gcongr
    rw [hCg, Cin]; linarith
  have Cg0 : 0 < 4 * Cg := lt_of_lt_of_le (by positivity) Cg1
  have ϑ0 : 0 ≤ ϑ := by rw [hϑ]; positivity
  have ϑ1 : ϑ ≤ 1 / (36 * D) := by
    rw [hϑ]
    calc _ ≤ ρ / 2 / (18 * ρ * D) := by gcongr
      _ = _ := by field_simp; norm_num
  -- the drift
  have hV : ∀ y, ∑ b, ν.real {b} * ‖nb (J := J) ξ b y‖ ^ 2 ≤ D * S2 / (2 * Fintype.card J) := fun y => by
    simp only [hν]
    rw [nb_sq H.w0 H.w1 H.mean hN y, hD]
    gcongr
    exact trace_le (H.cov y)
  have kz := kc_bd cp.le c1
  have En0 : ∀ z : E × E, 0 ≤ En U (kc (ca γ h)) h z := fun z => by unfold En; have := U0 (mid h z); have := kz.1; positivity
  have dr : ∀ z, ∫⁻ q, ENNReal.ofReal (Vz b (ca γ h) h (q - (x₀, 0))) ∂rk (ν.prod (stdGaussian E))
      (Fs s (nb (J := J) ξ) (Kb ξ h) h (ca γ h) (cs γ h)) z ≤
        ENNReal.ofReal ((1 - ρ) * Vz b (ca γ h) h (z - (x₀, 0)) + 3 * (γ * h) * h ^ 2 * D) := fun z => by
    refine (drift_low (σ := cs γ h) Hn N T cn cK hx z).trans (ENNReal.ofReal_le_ofReal ?_)
    have V0 : 0 ≤ Vz b (ca γ h) h (z - (x₀, 0)) := Wf_nonneg Hn.bc.le _ _
    have a := drift_num c0 c1 (one_sub_ca γ h) Hn.b1 ρ1
    have k0 : ((1 - ρ) ^ 2 + 4 / 3 * (19 / 32 * min (h ^ 2 * S2 / (2 * Fintype.card J)) (3 / 2))) * Vz b (ca γ h) h (z - (x₀, 0)) ≤
        (1 - ρ) * Vz b (ca γ h) h (z - (x₀, 0)) := by gcongr; linarith
    have k1 : h ^ 2 * (D * S2 / (2 * Fintype.card J)) ≤ D * ρ := by
      calc _ = D * (h ^ 2 * S2 / (2 * Fintype.card J)) := by ring
        _ ≤ _ := by gcongr
    rw [sq, ← hD]
    have k2 : 5 * (h * (1 + ca γ h) / 2) ^ 2 * (h ^ 2 * ∑ i, ν.real {i} * ‖nb (J := J) ξ i (mid h z)‖ ^ 2) +
        (1 - ca γ h ^ 2) * D * (h ^ 2 / 4 * (1 + 2 * b / ca γ h + 1 / ca γ h)) ≤ 3 * (γ * h) * h ^ 2 * D := by
      calc _ ≤ 5 * (h * (1 + ca γ h) / 2) ^ 2 * (D * ρ) + (1 - ca γ h ^ 2) * D * (h ^ 2 / 4 * (1 + 2 * b / ca γ h + 1 / ca γ h)) :=
            add_le_add (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (hV (mid h z)) (sq_nonneg h)).trans k1) (by positivity)) le_rfl
        _ = h ^ 2 * D * (5 * ((1 + ca γ h) / 2) ^ 2 * ρ + (1 - ca γ h ^ 2) * (1 / 4 * (1 + 2 * b / ca γ h + 1 / ca γ h))) := by ring
        _ ≤ h ^ 2 * D * (3 * (γ * h)) := by gcongr
        _ = _ := by ring
    linarith
  have eP : Pa ν s ξ h γ = rk (ν.prod (stdGaussian E)) (Fs s (nb ξ) (Kb ξ h) h (ca γ h) (cs γ h)) := by rw [Pa, step_eq hN]
  have mF : Measurable (Fs s (nb (J := J) ξ) (Kb ξ h) h (ca γ h) (cs γ h)) := Fs_meas T.cont cn cK
  have cF : ∀ ω, Continuous fun z => Fs s (nb (J := J) ξ) (Kb ξ h) h (ca γ h) (cs γ h) (z, ω) := fun ω =>
    (Fs_cont T.cont cn cK ω.1).comp (continuous_id.prodMk continuous_const)
  obtain ⟨A, S⟩ := Vz_sq (E := E) Hn.c0 h0 Hn.bc
  obtain ⟨μs, pμ, inv, mom, uni, con⟩ := mixw S mF cF (r := 1 - ρ) (C := 3 * (γ * h) * h ^ 2 * D) (by linarith) (by linarith) (by positivity) dr
    (g := fun z => exp (ϑ * En U (kc (ca γ h)) h z)) (wgt_cont cU ϑ _ h) (fun z => one_le_exp (mul_nonneg ϑ0 (En0 z)))
    (q := exp (-(3 / 8 * (ρ / 2)))) (exp_pos _).le (by rw [exp_lt_one_iff]; linarith) G1
  rw [sub_sub_cancel] at mom con
  rw [eP]
  have mV : Measurable fun q : E × E => ENNReal.ofReal (Vz b (ca γ h) h (q - (x₀, 0))) :=
    (Vz_cont.comp (continuous_id.sub continuous_const)).measurable.ennreal_ofReal
  have mV2 : Measurable fun p : (E × E) × (E × E) => ENNReal.ofReal √(Vz b (ca γ h) h (p.1 - p.2)) :=
    (Vz_cont.comp (continuous_fst.sub continuous_snd)).measurable.sqrt.ennreal_ofReal
  have l0 : 0 ≤ 18 / (W * h ^ 2) := by positivity
  refine ⟨μs, pμ, inv, uni, ?_, fun x v k => ?_⟩
  · have k1 : ∀ q : E × E, ENNReal.ofReal (‖q.1 - x₀‖ ^ 2) ≤ ENNReal.ofReal (18 / (W * h ^ 2)) * ENNReal.ofReal (Vz b (ca γ h) h (q - (x₀, 0))) :=
      fun q => by rw [← ENNReal.ofReal_mul l0]; exact ENNReal.ofReal_le_ofReal (nm (q - (x₀, 0))).1
    refine (lintegral_mono k1).trans ?_
    rw [lintegral_const_mul _ mV]
    refine (mul_le_mul_right mom _).trans ?_
    rw [← ENNReal.ofReal_mul l0]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by field_simp; ring))
  · obtain ⟨Q, hQ, B⟩ := con (x, v) k
    refine ⟨Q, hQ, ?_⟩
    have k1 : ∀ p : (E × E) × (E × E), ENNReal.ofReal ‖p.1.1 - p.2.1‖ ≤
        ENNReal.ofReal √(18 / (W * h ^ 2)) * ENNReal.ofReal √(Vz b (ca γ h) h (p.1 - p.2)) := fun p => by
      rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← Real.sqrt_mul l0]
      exact ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le (nm (p.1 - p.2)).1)
    refine (lintegral_mono k1).trans ?_
    rw [lintegral_const_mul _ mV2]
    refine (mul_le_mul_right B _).trans ?_
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have up := (nm ((x, v) - (x₀, 0))).2
    have e1 : mid h (((x, v) : E × E) - (x₀, 0)) = x + (h / 2) • v - x₀ := by simp [mid]; abel
    rw [e1, Prod.snd_sub, sub_zero] at up
    have V0 : 0 ≤ Vz b (ca γ h) h (((x, v) : E × E) - (x₀, 0)) := Wf_nonneg Hn.bc.le _ _
    have t2 : ϑ * En U (kc (ca γ h)) h (x, v) ≤ (U (x + (h / 2) • v) + ‖v‖ ^ 2) / (36 * D) := by
      have a1 : En U (kc (ca γ h)) h (x, v) ≤ U (x + (h / 2) • v) + ‖v‖ ^ 2 := by
        unfold En
        change U (x + (h / 2) • v) + kc (ca γ h) * ‖v‖ ^ 2 ≤ _
        nlinarith [sq_nonneg ‖v‖, kz.2]
      have a2 := En0 (x, v)
      calc _ ≤ 1 / (36 * D) * (U (x + (h / 2) • v) + ‖v‖ ^ 2) := by gcongr
        _ = _ := by ring
    have e3 : -(3 / 8 * (ρ / 2)) = -(3 / 16 * ρ) := by ring
    rw [e3]
    exact fin_num W0 h0 ρ0 γ0 (by linarith) V0 up (exp_pos _).le (exp_le_exp.mpr t2) (pow_nonneg (exp_pos _).le k)

end algo

/-- **All small steps satisfy the conditions** when the friction is above `√M - √m`. -/
theorem smallL_all {γ m M : ℝ} (m0 : 0 < m) (mM : m ≤ M) (γ0 : 0 < γ) (hγ : √M - √m < γ) (Bn ℓd : ℝ) {S2 N D : ℝ} (S0 : 0 ≤ S2) (D0 : 0 ≤ D)
    (N2 : 2 ≤ N) : ∃ h₀ > 0, ∀ h, 0 < h → h ≤ h₀ → SmallL h γ m M Bn ℓd S2 N D := by
  have M0 : 0 < M := m0.trans_le mM
  have N0 : 0 < N := by linarith
  have W0 := Wt_pos (γ := γ) m0 mM
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = γ ^ 2 - (√M - √m) ^ 2 := ⟨_, rfl⟩
  have δ0 : 0 < δ := by
    have a : 0 ≤ √M - √m := sub_nonneg.mpr (Real.sqrt_le_sqrt mM)
    rw [hδ]; nlinarith
  have g0 : 0 < √(m * M) := by positivity
  obtain ⟨r, hr⟩ : ∃ r, r = √(m * M) * min δ (4 * √(m * M)) / (6 * (m + M) * γ) := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr]; positivity
  have key : ∀ (A c : ℝ), 0 ≤ A → 0 < c → ∃ d > 0, ∀ h, 0 < h → h ≤ d → A * h ≤ c := fun A c A0 c0 => by
    refine ⟨c / (A + 1), by positivity, fun h h0 hh => ?_⟩
    rw [le_div_iff₀ (by positivity)] at hh
    nlinarith
  obtain ⟨X, hX⟩ : ∃ X, X = 12342 * (Bn * ℓd / (N - 1)) ^ 2 * (D + 14 * Bn ^ 2 / γ ^ 2) := ⟨_, rfl⟩
  have X0 : 0 ≤ X := by rw [hX]; positivity
  obtain ⟨d1, d10, k1⟩ := key γ 1 γ0.le one_pos
  obtain ⟨d2, d20, k2⟩ := key (2 * M) γ (by positivity) γ0
  obtain ⟨d3, d30, k3⟩ := key (γ ^ 2 * (γ ^ 2 + √(m * M))) (2 * δ) (by positivity) (by positivity)
  obtain ⟨d4, d40, k4⟩ := key (S2 / (2 * N)) r (by positivity) r0
  obtain ⟨d5, d50, k5⟩ := key (240 * ℓd ^ 2) (N * (Wt γ m M * r)) (by positivity) (by positivity)
  obtain ⟨d6, d60, k6⟩ := key X (Wt γ m M * r ^ 2) X0 (by positivity)
  refine ⟨min (min (min d1 d2) (min d3 d4)) (min (min d5 d6) 1), by positivity, fun h h0 hh => ?_⟩
  simp only [le_min_iff] at hh
  obtain ⟨⟨⟨e1, e2⟩, e3, e4⟩, ⟨e5, e6⟩, e7⟩ := hh
  have sq : h ^ 2 ≤ h := by nlinarith
  have hs : γ ^ 2 * (γ ^ 2 + √(m * M)) * h ^ 2 ≤ 2 * (γ ^ 2 - (√M - √m) ^ 2) := by
    rw [← hδ]; exact le_trans (by gcongr) (k3 h h0 e3)
  have R := rat_small γ0 h0 m0 mM hs
  rw [← hδ, ← hr] at R
  have G := gap_small m0 mM hs
  rw [← hδ] at G
  refine ⟨k1 h h0 e1, k2 h h0 e2, lt_of_lt_of_le (by positivity) G, ?_, ?_, ?_⟩
  · calc _ = S2 / (2 * N) * h * h := by ring
      _ ≤ r * h := by gcongr; exact k4 h h0 e4
      _ ≤ _ := R
  · calc _ = 240 * ℓd ^ 2 * h * h := by ring
      _ ≤ N * (Wt γ m M * r) * h := mul_le_mul_of_nonneg_right (k5 h h0 e5) h0.le
      _ = N * (Wt γ m M * (r * h)) := by ring
      _ ≤ _ := by gcongr
  · calc _ = X * h ^ 2 * h ^ 2 := by rw [hX]; ring
      _ ≤ X * h * h ^ 2 := by gcongr
      _ ≤ Wt γ m M * r ^ 2 * h ^ 2 := mul_le_mul_of_nonneg_right (k6 h h0 e6) (sq_nonneg h)
      _ = Wt γ m M * (r * h) ^ 2 := by ring
      _ ≤ _ := by gcongr

end RTS.ExplLowFull
