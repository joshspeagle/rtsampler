import RTS.Accuracy.ExplicitBias.ExplicitBiasAdditive

/-!
# The bias of the algorithm when the errors depend on the position (paper: `thm:explicit-bias`, setting of `thm:contraction`(iii))

`bias_wgt` is `NearBias.bias` for a squared cost that is multiplied by an exponential of the energy. `general` applies it to the weighted
distance of `RateMixing`. `D` is the dimension.
-/

open Finset Real MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.NearWtd

open AlgoTwo BatchVar RateForm RateTarget RatePair RateEnergy RateKernel RateDrift RateTransport RateMixing RateCut RateBatch RateAlgo RateGeneral
  RandomStep RefreshExpansion NearAvg NearStep NearBias NearAdd
open ChainStep (mid)

section weighted

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {β : Type*} [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] {ν : Measure β} [IsProbabilityMeasure ν]
variable {n : β → E → E} {K : β → E → E →L[ℝ] E} {pr : Measure E}
variable {U : E → ℝ} {s : E → E} {Ds : E → E →L[ℝ] E} {m M M₃ h c σ k ϑ Lx Lv η L ℓ ε₁ : ℝ} {x₀ : E}

/-- **The bias from the contraction of a weighted distance** with the factor `exp (- 3 Λ / 8)`. -/
theorem bias_wgt (Q : Pot U s Ds m M M₃ x₀) (hp : pr = volume.tilted fun x => -U x) (N : Btc (fun b => ν.real {b}) n K h η L ℓ)
    (h0 : 0 ≤ h) (hM : M * h ^ 2 ≤ 1 / 2) (hη : h * η ≤ 1) (c0 : 0 ≤ c) (c1 : c ≤ 1) (hσ : σ ^ 2 = 1 - c ^ 2) (k0 : 0 ≤ k) (k1 : k ≤ 5 / 8)
    (θ0 : 0 ≤ ϑ) (θ1 : 32 * ϑ ≤ 1) (D1 : (1 : ℝ) ≤ Module.finrank ℝ E) (ε0 : 0 ≤ ε₁) (hε : ∀ b x, ϑ * ‖h • n b x‖ ^ 2 ≤ ε₁)
    (x0 : 0 ≤ Lx) (v0 : 0 ≤ Lv) {V : (E × E) × (E × E) → ℝ} (mV : Measurable V) {a Λ : ℝ} (a0 : 0 < a) (l0 : 0 < Λ)
    (con : ∀ p, ∫⁻ q, ENNReal.ofReal √(V q * exp (ϑ * En U k h q.2)) ∂rk (ν.prod (stdGaussian E)) (twin (Fs s n K h c σ)) p ≤
      ENNReal.ofReal (exp (-(3 / 8 * Λ))) * ENNReal.ofReal √(V p * exp (ϑ * En U k h p.2)))
    (hi : ∀ p, a * V p ≤ (Lx * ‖mid h p.1 - mid h p.2‖ + Lv * ‖p.1.2 - p.2.2‖) ^ 2) (lo : ∀ p, ‖p.1.1 - p.2.1‖ ^ 2 ≤ a * V p)
    {μs : Measure (E × E)} [IsProbabilityMeasure μs]
    (lim : ∀ z, ∃ ρ C : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ 0 ≤ C ∧ ∀ j : ℕ, ∃ R ∈ Cpl μs ((rk (ν.prod (stdGaussian E)) (Fs s n K h c σ) ^ j :
      Kernel (E × E) (E × E)) z), ∫⁻ p, ENNReal.ofReal ‖p.1.1 - p.2.1‖ ∂R ≤ ENNReal.ofReal (ρ ^ j * C))
    {R₀ : ℝ} (i1 : ∫⁻ q, ENNReal.ofReal (‖q.1 - x₀‖ ^ 2) ∂μs ≤ ENNReal.ofReal R₀) {f : E → ℝ} (hf : ∀ x y, |f x - f y| ≤ ‖x - y‖) :
    |∫ z, f z.1 ∂μs - ∫ x, f x ∂pr| ≤
      exp (12 * ϑ * Module.finrank ℝ E + 2 * ε₁) * (8 / 3 * (1 + 3 / 8 * Λ) / Λ) * del M M₃ h η L ℓ (Module.finrank ℝ E) Lx Lv := by
  have V0 : ∀ p, 0 ≤ V p := fun p => nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (lo p)) a0
  have cU := Q.Uc
  have cE : Continuous fun z : E × E => exp (ϑ * En U k h z) := by unfold En mid; fun_prop
  have mE : Measurable fun p : (E × E) × (E × E) => exp (ϑ * En U k h p.2) := (cE.comp continuous_snd).measurable
  have mG : Measurable fun p : (E × E) × (E × E) => √(V p * exp (ϑ * En U k h p.2)) := (mV.mul mE).sqrt
  have En0 : ∀ z : E × E, 0 ≤ En U k h z := fun z => by unfold En; have := Q.pos (mid h z); positivity
  have d0 := del_nonneg (M₃ := M₃) (Lx := Lx) (Lv := Lv) (D := Module.finrank ℝ E) Q.T.M0.le Q.M30 h0 N.η0 N.L0 N.ℓ0 (by linarith) x0 v0
  have e0 : ∀ p : (E × E) × (E × E), √a * √(V p * exp (ϑ * En U k h p.2)) = √(a * V p) * exp (ϑ / 2 * En U k h p.2) := fun p => by
    rw [← Real.sqrt_mul a0.le, ← mul_assoc, Real.sqrt_mul (mul_nonneg a0.le (V0 p)), ← Real.exp_half]
    congr 2; ring
  obtain ⟨x, hx⟩ : ∃ x, x = 3 / 8 * Λ := ⟨_, rfl⟩
  have x1 : 0 < x := by rw [hx]; positivity
  have q1 : x / (1 + x) ≤ 1 - exp (-x) := by
    have a1 : exp (-x) ≤ 1 / (1 + x) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by linarith) (by linarith [Real.add_one_le_exp x])
    have : x / (1 + x) = 1 - 1 / (1 + x) := by field_simp; ring
    linarith
  have q2 : 0 < x / (1 + x) := by positivity
  have b := bias Q hp N h0 hM hη c0 c1 hσ k0 k1 θ0 θ1 D1 ε0 hε x0 v0 (G := fun p => √a * √(V p * exp (ϑ * En U k h p.2)))
    (mG.const_mul _) (q := exp (-(3 / 8 * Λ))) (exp_pos _).le (by rw [← hx]; linarith)
    (fun p => by
      simp only [ENNReal.ofReal_mul (Real.sqrt_nonneg a)]
      rw [lintegral_const_mul _ mG.ennreal_ofReal, mul_left_comm]
      exact mul_le_mul_right (con p) _)
    (fun p => by
      change √a * √(V p * exp (ϑ * En U k h p.2)) ≤ _
      rw [e0 p]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨by positivity, hi p⟩) (exp_pos _).le)
    (fun p => by
      change _ ≤ √a * √(V p * exp (ϑ * En U k h p.2))
      rw [e0 p]
      exact (Real.le_sqrt_of_sq_le (lo p)).trans (le_mul_of_one_le_right (Real.sqrt_nonneg _)
        (one_le_exp (mul_nonneg (by linarith) (En0 _))))) (μs := μs) lim (int_fst i1) hf
  refine b.trans ?_
  rw [← hx]
  calc _ ≤ exp (12 * ϑ * Module.finrank ℝ E + 2 * ε₁) * del M M₃ h η L ℓ (Module.finrank ℝ E) Lx Lv / (x / (1 + x)) :=
        div_le_div_of_nonneg_left (mul_nonneg (exp_pos _).le d0) q2 q1
    _ = _ := by rw [hx]; field_simp

/-- A small exponent. -/
theorem exp_small {t u : ℝ} (h : t ≤ 1 - 1 / u) (u0 : 0 < u) : exp t ≤ u := by
  have a := Real.add_one_le_exp (-t)
  have b : 1 / u ≤ exp (-t) := by linarith
  rw [Real.exp_neg, ← one_div] at b
  exact (one_div_le_one_div u0 (exp_pos t)).mp b

end weighted

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] {w : ι → ℝ} [MeasurableSpace (J → ι)]
  [MeasurableSingletonClass ((J → ι) × (J → ι))] {ν : Measure ((J → ι) × (J → ι))} [IsProbabilityMeasure ν]
variable {U : E → ℝ} {s : E → E} {Ds : E → E →L[ℝ] E} {m M M₃ h γ η : ℝ} {x₀ : E} {ξ : ι → E → E}

/-- The batch of the algorithm under the conditions `Err`. -/
theorem btc_err {Bn ℓd S2 : ℝ} (H : Err w ξ Bn ℓd S2) (hN : 2 ≤ Fintype.card J) (hν : ∀ b, ν.real {b} = CutSharp.pp (BatchVar.pr w) b) (h0 : 0 < h)
    (η0 : 0 ≤ η) (hη : ∀ x, ∑ i, w i * ‖ξ i x‖ ^ 4 ≤ (2 * (Fintype.card J - 1) * η ^ 2) ^ 2) :
    Btc (fun b => ν.real {b}) (nb (J := J) ξ) (Kb ξ h) h η (11 / 16 * h ^ 2 * (Bn * ℓd / (Fintype.card J - 1))) (ℓd / √(2 * Fintype.card J)) := by
  have N2 : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hN
  have N := ref_dmp (ν := ν) H hN hν h
  have e : (fun b => ν.real {b}) = CutSharp.pp (BatchVar.pr w) := funext hν
  have lK := N.lipK
  have ln := N.lipn
  simp only [hν] at lK ln
  rw [e]
  exact NearBatch.btc H.w0 H.w1 H.mean H.cont hN h0.le η0 hη
    (mul_nonneg (by positivity) (div_nonneg (mul_nonneg H.B0 H.ℓ0) (by linarith))) (div_nonneg H.ℓ0 (Real.sqrt_nonneg _)) lK ln

set_option maxHeartbeats 1000000 in
/-- **The bias for errors that depend on the position.** The conditions on the errors and on the step are those of the convergence theorem
`RateGeneral.mixing_general`, and `E ‖ξ x‖⁴ ≤ (2 (N - 1) η²)²` at every `x` with `h η ≤ 1`. The number `ℓd / √(2 N)` is the Lipschitz
constant in mean square of the error of the batch. -/
theorem general (Q : Pot U s Ds m M M₃ x₀) {Bn ℓd S2 : ℝ} (H : Err w ξ Bn ℓd S2) (hN : 2 ≤ Fintype.card J)
    (hν : ∀ b, ν.real {b} = CutSharp.pp (BatchVar.pr w) b) (h0 : 0 < h) (γ0 : 0 < γ)
    (C : Small h γ m M Bn ℓd S2 (Fintype.card J) (Module.finrank ℝ E)) (η0 : 0 ≤ η)
    (hη : ∀ x, ∑ i, w i * ‖ξ i x‖ ^ 4 ≤ (2 * (Fintype.card J - 1) * η ^ 2) ^ 2) (n2 : h * η ≤ 1)
    {μs : Measure (E × E)} [IsProbabilityMeasure μs] (inv : Pa ν s ξ h γ ∘ₘ μs = μs) {f : E → ℝ} (hf : ∀ x y, |f x - f y| ≤ ‖x - y‖) :
    |∫ q, f q.1 ∂μs - ∫ x, f x ∂volume.tilted fun x => -U x| ≤ h ^ 2 / m * (8 * (γ * M * √(Module.finrank ℝ E)) +
      29 * (M₃ * Module.finrank ℝ E) + 43 * (η ^ 2 * √(M * Module.finrank ℝ E)) +
      15 * (ℓd / √(2 * Fintype.card J) * √(M * Module.finrank ℝ E)) + 1000 * η ^ 3) := by
  obtain ⟨c0, c1⟩ := ca_lt γ0 h0
  have e1 : exp (-γ * h) = ca γ h := rfl
  have N2 : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hN
  haveI : Nonempty (Fin (Module.finrank ℝ E)) := Fin.pos_iff_nonempty.mp Module.finrank_pos
  have D1 : (1 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast Module.finrank_pos (R := ℝ) (M := E)
  have g0 : 0 < 1 - ca γ h := by linarith
  have g2 : 0 < 1 - ca γ h ^ 2 := by nlinarith
  have P := ref_par (E := E) γ0 h0
  have N := ref_dmp (ν := ν) H hN hν h
  have Co := ref_cond (E := E) hN h0 γ0 C
  have W := ref_wgt (E := E) hN h0 γ0 Q.T.m0 Q.T.mM H.B0 C
  have B := btc_err (ν := ν) H hN hν h0 η0 hη
  have lm := lam_mem P Co Q.T.m0 Q.T.mM
  have kz := kc_bd c0.le c1.le
  have hK : ∀ b x v, ‖Kb (J := J) ξ h b x v‖ ≤ ‖v‖ := fun b x v =>
    norm_Ks_le ((half_scale (halves (J := J) H.w0 H.w1 H.mean hN x) h).pair (ω := 3 / 2) (by norm_num)) (by norm_num) b v
  have eP : Pa ν s ξ h γ = rk (ν.prod (stdGaussian E)) (Fs s (nb ξ) (Kb ξ h) h (ca γ h) (cs γ h)) := by rw [Pa, step_eq hN]
  -- the stationary law
  obtain ⟨μ', p', inv', uni, mom, con⟩ := mixing_general (ν := ν) Q.T Q.zero Q.gr Q.pos H hN hν h0 γ0 C rfl
  obtain rfl := uni μs inferInstance inv
  -- the exponent of the weight
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = lam (ca γ h) (h * (1 + ca γ h) / 2) h 1 m := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = Module.finrank ℝ E := ⟨_, rfl⟩
  obtain ⟨ϑ, hϑ⟩ : ∃ ϑ, ϑ = tw (ca γ h) h 1 m Bn D (4 / (1 - ca γ h ^ 2)) := ⟨_, rfl⟩
  have eϑ : ϑ = Λ / (4 * Cin (ca γ h) h Bn D (4 / (1 - ca γ h ^ 2))) := by rw [hϑ, tw, hΛ]
  rw [← hΛ] at lm
  have D0 : 1 ≤ D := by rw [hD]; exact D1
  have C1 : 3 / 2 * (1 - ca γ h ^ 2) * D + h ^ 2 * Bn ^ 2 ≤ Cin (ca γ h) h Bn D (4 / (1 - ca γ h ^ 2)) := by
    unfold Cin
    have : 0 ≤ 4 / (1 - ca γ h ^ 2) * (h ^ 2 * Bn ^ 2) := by positivity
    linarith
  have C2 : 0 < 3 / 2 * (1 - ca γ h ^ 2) * D := by positivity
  have C3 : 0 < Cin (ca γ h) h Bn D (4 / (1 - ca γ h ^ 2)) := lt_of_lt_of_le (by positivity) C1
  have θ0 : 0 ≤ ϑ := by rw [eϑ]; have := lm.1; positivity
  have θ1 : ϑ * D ≤ 1 / 360 := by
    have a := lm.2.1
    rw [mul_one] at a
    have b : 60 * Λ ≤ 1 - ca γ h ^ 2 := by nlinarith
    rw [eϑ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have : 60 * Λ * D ≤ (1 - ca γ h ^ 2) * D := by gcongr
    have : 0 ≤ h ^ 2 * Bn ^ 2 := by positivity
    linarith
  have θ2 : 32 * ϑ ≤ 1 := by nlinarith
  have θ3 : ∀ (b : (J → ι) × (J → ι)) x, ϑ * ‖h • nb ξ b x‖ ^ 2 ≤ 1 / 240 := fun b x => by
    have a1 : ‖h • nb ξ b x‖ ^ 2 ≤ h ^ 2 * Bn ^ 2 := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      have := nb_le hN H.bd b x
      gcongr
    refine (mul_le_mul_of_nonneg_left a1 θ0).trans ?_
    rw [eϑ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have a2 : Λ * (h ^ 2 * Bn ^ 2) ≤ 1 / 60 * (h ^ 2 * Bn ^ 2) := by have := lm.2.2; gcongr
    linarith
  have mN : Measurable (NZ (eb (0 : E →L[ℝ] E)) (fun i => 1 - ev (0 : E →L[ℝ] E) i / 2) (ca γ h) h 1) := NZ_cont.measurable
  have θp : 0 < h * (1 + ca γ h) / 2 := by positivity
  have c' := bias_wgt (Lx := 31 / 16) (Lv := 253 / 40 * (h * (1 + ca γ h) / 2 / (1 - ca γ h))) (Λ := Λ) (a := 10 / (3 * (1 - ca γ h))) (ϑ := ϑ)
    (k := kc (ca γ h)) (ε₁ := 1 / 240)
    (V := NZ (eb (0 : E →L[ℝ] E)) (fun i => 1 - ev (0 : E →L[ℝ] E) i / 2) (ca γ h) h 1)
    Q rfl B h0.le (by have := C.geo; rw [e1] at this; nlinarith [mul_nonneg c0.le g0.le]) n2 c0.le c1.le (cs_sq γ0 h0.le) kz.1.le kz.2
    θ0 θ2 D1 (by norm_num) θ3 (by norm_num) (by positivity) mN (by positivity) lm.1
    (fun p => by
      have := contr1 (σ := cs γ h) (U := U) P N Q.T Co B.cn B.cK Q.Uc Q.smooth (cs_sq γ0 h0.le) (fun b x => nb_le hN H.bd b x) hK
        (fun x v => N.quarter x v) W p
      unfold GW at this
      rw [← hD, ← hϑ, ← hΛ] at this
      exact this)
    (fun p => cost_hi (R := 1) (lx := 31 / 16) P (by linarith) (by norm_num) (by norm_num) p)
    (fun p => by
      have := (dist_NZ (e := eb (0 : E →L[ℝ] E)) P zero_le_one h0 p).1
      rwa [mul_one] at this) (μs := μs)
    (fun x => by
      have := Q.T.m0
      refine ⟨exp (-(3 * h * m / (40 * γ))), √(20 / (3 * (1 - exp (-γ * h))) * Cs h γ m 0 ((∑ i, w i * ‖ξ i x₀‖ ^ 2) / (2 * Fintype.card J))
        (Module.finrank ℝ E) x₀ x.1 x.2 * exp ((U (x.1 + (h / 2) • x.2) + ‖x.2‖ ^ 2) / (360 * Module.finrank ℝ E))), (exp_pos _).le, by rw [exp_lt_one_iff]; exact neg_lt_zero.mpr (by positivity), Real.sqrt_nonneg _,
        fun j => ?_⟩
      obtain ⟨T, hT, b⟩ := con x.1 x.2 j
      exact ⟨T, by rw [← eP]; exact hT, b⟩)
    mom hf
  rw [← hD] at c' ⊢
  refine c'.trans ?_
  -- the constants
  have M0 := Q.T.M0
  have M30 := Q.M30
  have m0 := Q.T.m0
  obtain ⟨X, hX⟩ : ∃ X, X = Bn * ℓd / (Fintype.card J - 1) := ⟨_, rfl⟩
  have X0 : 0 ≤ X := by rw [hX]; exact div_nonneg (mul_nonneg H.B0 H.ℓ0) (by linarith)
  obtain ⟨l, hl⟩ : ∃ l, l = ℓd / √(2 * Fintype.card J) := ⟨_, rfl⟩
  have l0 : 0 ≤ l := by rw [hl]; exact div_nonneg H.ℓ0 (Real.sqrt_nonneg _)
  have sm := C.small
  rw [← hX, ← hD] at sm
  rw [← hX, ← hl]
  have x1 : 104 * (h * X * √D) ≤ m := by
    refine (abs_le_of_sq_le_sq' ?_ m0.le).2
    have a1 : (104 * (h * X * √D)) ^ 2 = 10816 * ((h * X) ^ 2 * D) := by rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]; ring
    have a2 : 0 ≤ (h * X) ^ 2 * (36300 * h ^ 2 * Bn ^ 2 / (1 - exp (-γ * h)) ^ 2) := by positivity
    have a3 : 0 ≤ (h * X) ^ 2 * D := by positivity
    rw [a1]; linarith
  have fr := fric (D := D) M0.le (by linarith) h0 γ0 C.geo
  obtain ⟨Y, hY⟩ : ∃ Y, Y = M * √(M * D) / 3 + 2 / 5 * (M₃ * D) + 3 / 5 * (η ^ 2 * √(M * D)) + l * √(M * D) / 5 + 14 * η ^ 3 +
    11 / 72 * (h * X * √D) * √(M * D) := ⟨_, rfl⟩
  have Y0 : 0 ≤ Y := by rw [hY]; positivity
  have r1 : exp (12 * ϑ * D + 2 * (1 / 240)) * (8 / 3 * (1 + 3 / 8 * Λ) / Λ) ≤ 7 / 5 * (2 / Λ) := by
    have a1 : exp (12 * ϑ * D + 2 * (1 / 240)) ≤ 24 / 23 := exp_small (by linarith) (by norm_num)
    have a2 : 8 / 3 * (1 + 3 / 8 * Λ) / Λ ≤ 8 / 3 * (161 / 160) / Λ := by have := lm.1; gcongr; linarith [lm.2.2]
    calc _ ≤ 24 / 23 * (8 / 3 * (161 / 160) / Λ) := mul_le_mul a1 a2 (by have := lm.1; positivity) (by norm_num)
      _ = _ := by ring
  have ar := arith (g := 1 - ca γ h) (w := 1 - ca γ h) (θ := h * (1 + ca γ h) / 2) (γ := γ) (Q := Y) (P := M * √D / 6) (R := 1) (lx := 31 / 16)
    g0 g0 θp h0 m0 Y0 (by positivity) (by norm_num) (by norm_num) (by linarith) (by nlinarith) (by
      have := RateSharp.tanh_bound (x := γ * h / 2) (by positivity)
      have e : exp (-(γ * h / 2)) ^ 2 = ca γ h := by rw [← Real.exp_nat_mul, ca]; congr 1; push_cast; ring
      rw [e] at this
      linarith)
  have e2 : del M M₃ h η (11 / 16 * h ^ 2 * X) l D (31 / 16) (253 / 40 * (h * (1 + ca γ h) / 2 / (1 - ca γ h))) =
      h ^ 3 * ((h * (31 / 16) + 253 / 40 * (h * (1 + ca γ h) / 2 / (1 - ca γ h))) * Y + M * √D / 6 * (31 / 16)) := by
    rw [hY]; unfold del; ring
  have e3 : Λ = 2 / 5 * (h * (1 + ca γ h) / 2 * h * m) / (1 - ca γ h) := by rw [hΛ, lam, mul_one]
  rw [e2]
  have p0 : 0 ≤ h ^ 3 * ((h * (31 / 16) + 253 / 40 * (h * (1 + ca γ h) / 2 / (1 - ca γ h))) * Y + M * √D / 6 * (31 / 16)) := by positivity
  refine (mul_le_mul_of_nonneg_right r1 p0).trans ?_
  rw [mul_assoc, e3]
  refine (mul_le_mul_of_nonneg_left ar (by norm_num)).trans ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have t0 : h * X * √D * √(M * D) ≤ 1 / 104 * (M * √(M * D)) := by
    have : h * X * √D ≤ 1 / 104 * M := by linarith [Q.T.mM]
    calc _ ≤ 1 / 104 * M * √(M * D) := by gcongr
      _ = _ := by ring
  have t1 : 0 ≤ γ * M * √D := by positivity
  have t2 : 0 ≤ M₃ * D := by positivity
  have t3 : 0 ≤ η ^ 2 * √(M * D) := by positivity
  have t4 : 0 ≤ η ^ 3 := by positivity
  have t5 : 0 ≤ l * √(M * D) := by positivity
  rw [hY]
  linarith

end RTS.NearWtd
