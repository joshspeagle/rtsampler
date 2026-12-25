import RTS.Accuracy.Contraction.AlgorithmContracts

/-!
# The mini-batch algorithm with errors that depend on the position (paper: `thm:contraction`, `alg:directional`)

`ξ i x` is the error of the score of the `i`-th datum at the position `x`. It is bounded by `Bn` and has the Lipschitz constant `ℓd` in mean
square. The damping of a batch then depends on the position. `mixing_general` gives one stationary law and geometric convergence at the rate
`3 h m / (40 γ)` under explicit conditions. `cov` limits the noise, `lip` its Lipschitz constant, and `small` the change of the damping.
-/

open Finset Real MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.RateGeneral

open AlgoTwo BatchVar RateForm RateTarget RatePair RateEnergy RateKernel RateDrift RateTransport RateMixing RateLaw RateCut RateBatch
  RandomStep RefreshExpansion RateAlgo
open ChainStep (mid)

section tools

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {s : E → E} {m M : ℝ}

/-- The norm of a positive symmetric matrix is its largest eigenvalue. -/
theorem norm_le_form {Q : E →L[ℝ] E} {q : ℝ} (sy : ∀ x y, ⟪Q x, y⟫ = ⟪x, Q y⟫) (Q0 : ∀ x, 0 ≤ ⟪Q x, x⟫)
    (hq : ∀ x, ⟪Q x, x⟫ ≤ q * ‖x‖ ^ 2) (q0 : 0 ≤ q) (x : E) : ‖Q x‖ ≤ q * ‖x‖ := by
  refine le_of_forall_pos_le_add fun ε ε0 => ?_
  obtain ⟨δ, δ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * ‖x‖ ≤ ε := ⟨ε / (‖x‖ + 1), by positivity, by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith [norm_nonneg x]⟩
  have hq' : ∀ x, ⟪Q x, x⟫ ≤ (q + δ) * ‖x‖ ^ 2 := fun x => (hq x).trans (by gcongr; linarith)
  have a := DampCov.cs sy Q0 hq' (by linarith) x
  have b : ‖Q x‖ ≤ (q + δ) * ‖x‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    calc _ ≤ _ := a
      _ ≤ (q + δ) * ((q + δ) * ‖x‖ ^ 2) := by gcongr; exact hq' x
      _ = _ := by ring
  linarith

/-- A potential with the gradient `-s` is smooth in the integrated form. -/
theorem smooth_of [CompleteSpace E] (T : Tgt s m M) {U : E → ℝ} (gr : ∀ x, HasGradientAt U (-(s x)) x) : Smooth U s M := by
  intro y w
  let φ : ℝ → ℝ := fun t => U (y + t • w) + t * ⟪s y, w⟫ - M / 2 * t ^ 2 * ‖w‖ ^ 2
  have dl : ∀ t : ℝ, HasDerivAt (fun t : ℝ => y + t • w) w t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const w).const_add y
  have dU : ∀ t : ℝ, HasDerivAt (fun t : ℝ => U (y + t • w)) (-⟪s (y + t • w), w⟫) t := fun t => by
    have : HasDerivAt (fun t : ℝ => U (y + t • w)) _ t := (gr (y + t • w)).hasFDerivAt.comp_hasDerivAt t (dl t)
    exact this.congr_deriv (by rw [InnerProductSpace.toDual_apply_apply, inner_neg_left])
  have dφ : ∀ t : ℝ, HasDerivAt φ (-⟪s (y + t • w), w⟫ + ⟪s y, w⟫ - M * t * ‖w‖ ^ 2) t := fun t => by
    have h1 := (hasDerivAt_id t).mul_const ⟪s y, w⟫
    have h2 := (((hasDerivAt_pow 2 t).const_mul (M / 2)).mul_const (‖w‖ ^ 2))
    refine (((dU t).add h1).sub h2).congr_deriv ?_
    have k : (2 - 1 : ℕ) = 1 := rfl
    rw [k]; push_cast; ring
  have anti : AntitoneOn φ (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) (fun t _ => (dφ t).continuousAt.continuousWithinAt)
      (fun t _ => (dφ t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(dφ t).deriv]
    have a : ⟪s y - s (y + t • w), w⟫ ≤ M * (t * ‖w‖) * ‖w‖ := by
      refine (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      have := T.lip (y + t • w) y
      rwa [add_sub_cancel_left, norm_smul, norm_eq_abs, abs_of_pos ht.1] at this
    rw [inner_sub_left] at a
    nlinarith
  have := anti (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [φ, one_smul, zero_smul, add_zero, one_mul, zero_mul, one_pow, mul_one] at this
  norm_num at this
  linarith

end tools

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] {w : ι → ℝ} {ξ : ι → E → E} {s : E → E} {h γ : ℝ}
  [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))]
  {ν : Measure ((J → ι) × (J → ι))} [IsProbabilityMeasure ν] {m M : ℝ} {x₀ : E}

/-- **The conditions on the errors of the scores**: mean zero, the bound `Bn`, the Lipschitz constant `ℓd` in mean square, and the bound `S2`
of the covariance. -/
structure Err (w : ι → ℝ) (ξ : ι → E → E) (Bn ℓd S2 : ℝ) : Prop where
  w0 : ∀ i, 0 ≤ w i
  w1 : ∑ i, w i = 1
  mean : ∀ x, ∑ i, w i • ξ i x = 0
  cont : ∀ i, Continuous (ξ i)
  B0 : 0 ≤ Bn
  ℓ0 : 0 ≤ ℓd
  S0 : 0 ≤ S2
  bd : ∀ i x, ‖ξ i x‖ ≤ Bn
  lip : ∀ x y, ∑ i, w i * ‖ξ i x - ξ i y‖ ^ 2 ≤ ℓd ^ 2 * ‖x - y‖ ^ 2
  cov : ∀ x e, ⟪Cv w (fun i => ξ i x) e, e⟫ ≤ S2 * ‖e‖ ^ 2

/-- **The conditions on the step** for halves of `N` draws in dimension `D`. -/
structure Small (h γ m M Bn ℓd S2 N D : ℝ) : Prop where
  geo : 25 * (h ^ 2 * M) ≤ (1 - exp (-γ * h)) ^ 2
  cov : 46 * (h ^ 2 * S2 / (2 * N)) ^ 2 ≤ h ^ 2 * m
  lip : 180 * (h ^ 2 * ℓd ^ 2 / N) ≤ m * (1 - exp (-γ * h))
  small : (h * (Bn * ℓd / (N - 1))) ^ 2 * (36300 * h ^ 2 * Bn ^ 2 / (1 - exp (-γ * h)) ^ 2 + 10890 * D) ≤ m ^ 2

/-- The reference damping is the identity. -/
theorem ref_par (γ0 : 0 < γ) (h0 : 0 < h) :
    Par (ca γ h) (h * (1 + ca γ h) / 2) 1 1 (fun i => 1 - ev (0 : E →L[ℝ] E) i / 2) := by
  obtain ⟨c0, c1⟩ := ca_lt γ0 h0
  exact par c0.le c1 (by positivity) (fun x y => by simp) (fun e => by simp) zero_le_one fun e => by simp

/-- The conditions of the coupling. -/
theorem ref_dmp {Bn ℓd S2 : ℝ} (H : Err w ξ Bn ℓd S2) (hN : 2 ≤ Fintype.card J) (hν : ∀ b, ν.real {b} = CutSharp.pp (pr w) b) (h : ℝ) :
    Dmp (fun b => ν.real {b}) (eb (0 : E →L[ℝ] E)) (fun i => 1 - ev (0 : E →L[ℝ] E) i / 2) (nb ξ) (Kb (J := J) ξ h)
      (19 / 32 * (h ^ 2 * S2 / (2 * Fintype.card J))) (11 / 16 * h ^ 2 * (Bn * ℓd / (Fintype.card J - 1)))
      (ℓd / √(2 * Fintype.card J)) := by
  have N2 : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hN
  have this : (fun b => ν.real {b}) = CutSharp.pp (pr w) := funext hν
  have z0 : 0 ≤ h ^ 2 * S2 / (2 * Fintype.card J) := by have := H.S0; positivity
  rw [this]
  have k := dmp (h := h) (A₀ := (0 : E →L[ℝ] E)) (χ := 19 / 32 * (h ^ 2 * S2 / (2 * Fintype.card J))) (Ls := Bn * ℓd / (Fintype.card J - 1))
    (ℓ := ℓd / √(2 * Fintype.card J)) (halves (J := J) H.w0 H.w1 H.mean hN) (ω := 3 / 2) (by norm_num) (by norm_num) (fun x y => by simp)
    (by positivity) (div_nonneg (mul_nonneg H.B0 H.ℓ0) (by linarith)) (fun x e => by
      obtain ⟨a1, a2, a3⟩ := Am_mem (J := J) (h := h) H.w0 H.w1 H.mean hN H.cov x
      change ‖Am w ξ J h x e - (0 : E)‖ ≤ _
      rw [sub_zero]
      have := norm_le_form (q := 19 / 16 * (h ^ 2 * S2 / (2 * Fintype.card J))) a1 a2 (fun e => (a3 e).trans (by
        gcongr; exact min_le_left _ _)) (by positivity) e
      exact this.trans (le_of_eq (by ring)))
    (fun x y => est_lip H.w0 H.w1 hN H.B0 H.bd H.lip x y)
    (fun x y => (av_lip H.w1 H.mean (by omega) H.lip x y).trans (le_of_eq (by
      rw [div_pow, Real.sq_sqrt (by positivity)]; field_simp)))
  have e : (1 / 2 + 3 / 2 / 8 : ℝ) = 11 / 16 := by norm_num
  rw [e] at k
  exact k

theorem ref_cond {Bn ℓd S2 : ℝ} (hN : 2 ≤ Fintype.card J) (h0 : 0 < h) (γ0 : 0 < γ)
    (C : Small h γ m M Bn ℓd S2 (Fintype.card J) (Module.finrank ℝ E)) :
    Cond (ca γ h) (h * (1 + ca γ h) / 2) h 1 m M (19 / 32 * (h ^ 2 * S2 / (2 * Fintype.card J))) (ℓd / √(2 * Fintype.card J)) := by
  obtain ⟨c0, c1⟩ := ca_lt γ0 h0
  have N2 : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hN
  have e1 : exp (-γ * h) = ca γ h := rfl
  refine ⟨h0, by nlinarith, by nlinarith, by rw [mul_one, ← e1]; exact C.geo, ?_, ?_⟩
  · have := C.cov
    have := sq_nonneg (h ^ 2 * S2 / (2 * Fintype.card J))
    rw [mul_pow]; linarith
  · have a := C.lip
    rw [e1] at a
    rw [mul_one, div_pow, Real.sq_sqrt (by positivity)]
    calc _ = 180 * (h ^ 2 * ℓd ^ 2 / Fintype.card J) := by field_simp; ring
      _ ≤ _ := a

theorem ref_wgt {Bn ℓd S2 : ℝ} (hN : 2 ≤ Fintype.card J) (h0 : 0 < h) (γ0 : 0 < γ) (m0 : 0 < m) (mM : m ≤ M) (B0 : 0 ≤ Bn)
    (C : Small h γ m M Bn ℓd S2 (Fintype.card J) (Module.finrank ℝ E)) :
    Wgt (ca γ h) h 1 1 m M (1 / 4) (11 / 16 * h ^ 2 * (Bn * ℓd / (Fintype.card J - 1))) Bn (Module.finrank ℝ E) (4 / (1 - ca γ h ^ 2)) := by
  haveI : Nonempty (Fin (Module.finrank ℝ E)) := Fin.pos_iff_nonempty.mp Module.finrank_pos
  obtain ⟨c0, c1⟩ := ca_lt γ0 h0
  have H := ref_cond (E := E) hN h0 γ0 C
  have l := lam_mem (ref_par (E := E) γ0 h0) H m0 mM
  have e1 : exp (-γ * h) = ca γ h := rfl
  have a := C.small
  have b := C.geo
  have D1 : (1 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast Module.finrank_pos (R := ℝ) (M := E)
  rw [e1] at a b
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = lam (ca γ h) (h * (1 + ca γ h) / 2) h 1 m := ⟨_, rfl⟩
  have hΛ' : Λ * (1 - ca γ h) = 1 / 5 * (h ^ 2 * m * (1 + ca γ h)) := by
    have : (1 - ca γ h) ≠ 0 := by linarith
    rw [hΛ, lam, mul_one]; field_simp
  rw [← hΛ] at l
  obtain ⟨c, hc⟩ : ∃ c, c = ca γ h := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = Bn * ℓd / (Fintype.card J - 1) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = Module.finrank ℝ E := ⟨_, rfl⟩
  rw [← hc, ← hX, ← hD] at a
  rw [← hc] at b l hΛ' c0 c1 hΛ
  rw [← hD] at D1
  rw [← hc, ← hX, ← hD]
  have g0 : 0 < 1 - c := by linarith
  have g2 : 0 < 1 - c ^ 2 := by nlinarith
  have g3 : 1 - c ≤ 1 - c ^ 2 := by nlinarith
  refine ⟨by nlinarith, B0, D1, by positivity, by field_simp; norm_num, by rw [← hΛ]; linarith [l.2.1], ?_⟩
  rw [← hΛ]
  have k1 : Cin c h Bn D (4 / (1 - c ^ 2)) ≤ (1 - c ^ 2) * (5 * h ^ 2 * Bn ^ 2 / (1 - c) ^ 2 + 3 / 2 * D) := by
    have t1 : 1 + 4 / (1 - c ^ 2) ≤ 5 / (1 - c ^ 2) := by
      rw [show 1 + 4 / (1 - c ^ 2) = (1 - c ^ 2 + 4) / (1 - c ^ 2) by field_simp]; gcongr; nlinarith
    have t2 : 5 / (1 - c ^ 2) ≤ (1 - c ^ 2) * (5 / (1 - c) ^ 2) := by
      rw [mul_div_assoc', div_le_div_iff₀ g2 (by positivity)]
      have : (1 - c) ^ 2 ≤ (1 - c ^ 2) ^ 2 := by gcongr
      nlinarith
    unfold Cin
    calc _ ≤ (1 - c ^ 2) * (5 / (1 - c) ^ 2) * (h ^ 2 * Bn ^ 2) + 3 / 2 * (1 - c ^ 2) * D := by gcongr; exact t1.trans t2
      _ = _ := by ring
  have k2 : 0 ≤ 3072 * (11 / 16 * h ^ 2 * X) ^ 2 := by positivity
  calc _ ≤ 3072 * (11 / 16 * h ^ 2 * X) ^ 2 * ((1 - c ^ 2) * (5 * h ^ 2 * Bn ^ 2 / (1 - c) ^ 2 + 3 / 2 * D)) := by gcongr
    _ = h ^ 2 * (1 - c ^ 2) * (1452 * ((h * X) ^ 2 * (5 * h ^ 2 * Bn ^ 2 / (1 - c) ^ 2 + 3 / 2 * D))) := by ring
    _ ≤ h ^ 2 * (1 - c ^ 2) * (1 / 5 * m ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have : 1452 * ((h * X) ^ 2 * (5 * h ^ 2 * Bn ^ 2 / (1 - c) ^ 2 + 3 / 2 * D)) =
            1 / 5 * ((h * X) ^ 2 * (36300 * h ^ 2 * Bn ^ 2 / (1 - c) ^ 2 + 10890 * D)) := by ring
        rw [this]; linarith
    _ ≤ h ^ 2 * (1 - c ^ 2) * (1 / 5 * m ^ 2) * (1 + c) := le_mul_of_one_le_right (by positivity) (by linarith)
    _ = m * (1 / 5 * (h ^ 2 * m * (1 + c))) * (1 - c ^ 2) := by ring
    _ = _ := by rw [← hΛ']; ring

/-- **The algorithm with errors that depend on the position.** One stationary law, and a coupling with the law after `k` steps whose mean
distance decreases like `exp (- 3 h m k / (40 γ))`. -/
theorem mixing_general (T : Tgt s m M) (hx : s x₀ = 0) {U : E → ℝ} (gr : ∀ x, HasGradientAt U (-(s x)) x) (U0 : ∀ x, 0 ≤ U x)
    {Bn ℓd S2 : ℝ} (H : Err w ξ Bn ℓd S2) (hN : 2 ≤ Fintype.card J) (hν : ∀ b, ν.real {b} = CutSharp.pp (pr w) b) (h0 : 0 < h) (γ0 : 0 < γ)
    (C : Small h γ m M Bn ℓd S2 (Fintype.card J) (Module.finrank ℝ E)) {V : ℝ}
    (hV : V = (∑ i, w i * ‖ξ i x₀‖ ^ 2) / (2 * Fintype.card J)) :
    ∃ μs : Measure (E × E), IsProbabilityMeasure μs ∧ Pa ν s ξ h γ ∘ₘ μs = μs ∧
      (∀ μ' : Measure (E × E), IsProbabilityMeasure μ' → Pa ν s ξ h γ ∘ₘ μ' = μ' → μ' = μs) ∧
      ∫⁻ q, ENNReal.ofReal (‖q.1 - x₀‖ ^ 2) ∂μs ≤ ENNReal.ofReal (10 / (3 * (1 - exp (-γ * h))) *
        (5 * (γ * h) / m * (11 * Module.finrank ℝ E + 72 * h ^ 2 * V / (1 - exp (-γ * h))))) ∧
      ∀ (x v : E) (k : ℕ), ∃ Q ∈ Cpl μs ((Pa ν s ξ h γ ^ k) (x, v)),
        ∫⁻ p, ENNReal.ofReal ‖p.1.1 - p.2.1‖ ∂Q ≤ ENNReal.ofReal (exp (-(3 * h * m / (40 * γ))) ^ k *
          √(20 / (3 * (1 - exp (-γ * h))) * Cs h γ m 0 V (Module.finrank ℝ E) x₀ x v *
            exp ((U (x + (h / 2) • v) + ‖v‖ ^ 2) / (360 * Module.finrank ℝ E)))) := by
  obtain ⟨c0, c1⟩ := ca_lt γ0 h0
  have e1 : exp (-γ * h) = ca γ h := rfl
  haveI : Nonempty (Fin (Module.finrank ℝ E)) := Fin.pos_iff_nonempty.mp Module.finrank_pos
  have N2 : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hN
  have V0 : 0 ≤ V := by rw [hV]; exact div_nonneg (sum_nonneg fun i _ => mul_nonneg (H.w0 i) (sq_nonneg _)) (by positivity)
  have g0 : 0 < 1 - ca γ h := by linarith
  have P := ref_par (E := E) γ0 h0
  have N := ref_dmp (ν := ν) H hN hν h
  have Co := ref_cond (E := E) hN h0 γ0 C
  have W := ref_wgt (E := E) hN h0 γ0 T.m0 T.mM H.B0 C
  have cK : ∀ b, Continuous (Kb (J := J) ξ h b) := fun b =>
    Kx_cont (halves (J := J) H.w0 H.w1 H.mean hN) (by norm_num) (fun a => Rb_cont H.cont a) h b
  have cn : ∀ b, Continuous (nb (J := J) ξ b) := fun b =>
    ((av_cont H.cont b.1).add (av_cont H.cont b.2)).const_smul (1 / 2 : ℝ)
  have v0 : ∑ b, ν.real {b} * ‖nb ξ b x₀‖ ^ 2 ≤ V := by
    simp only [hν]; rw [nb_sq H.w0 H.w1 H.mean hN x₀, hV]
  have cU : Continuous U := continuous_iff_continuousAt.mpr fun x => (gr x).continuousAt
  have hK : ∀ b x v, ‖Kb (J := J) ξ h b x v‖ ≤ ‖v‖ := fun b x v =>
    norm_Ks_le ((half_scale (halves (J := J) H.w0 H.w1 H.mean hN x) h).pair (ω := 3 / 2) (by norm_num)) (by norm_num) b v
  have sq := cs_sq γ0 h0.le
  obtain ⟨μs, pμ, inv, mom, uni, con⟩ := mixing1 (σ := cs γ h) (U := U) (nb := Bn) (η := 1 / 4) (r := 4 / (1 - ca γ h ^ 2)) P N T Co cn cK hx v0 cU U0
    (smooth_of T gr) sq (fun b x => nb_le hN H.bd b x) hK (fun x v => N.quarter x v) W
  have eP : Pa ν s ξ h γ = rk (ν.prod (stdGaussian E)) (Fs s (nb ξ) (Kb ξ h) h (ca γ h) (cs γ h)) := by rw [Pa, step_eq hN]
  have r01 := rho_le (z := 0) γ0 h0 T.m0 le_rfl
  have cv := CV_le (z := 0) γ0 h0 T.m0 le_rfl V0 (Nat.cast_nonneg (Module.finrank ℝ E))
  have lm := lam_mem P Co T.m0 T.mM
  have ez : (1 - 19 / 32 * 0 : ℝ) = 1 := by norm_num
  have ew : γ * h + 19 / 32 * 0 = γ * h := by ring
  rw [ez] at r01 cv
  rw [ew] at cv
  obtain ⟨r0, r1⟩ := r01
  have er : rho h γ m 0 = h * m / (5 * γ) := by unfold rho; field_simp; ring
  rw [er] at r0 r1
  refine ⟨μs, pμ, by rw [eP]; exact inv, fun μ' p' i' => uni μ' p' (by rw [← eP]; exact i'), ?_, fun x v k => ?_⟩
  · have k1 : ∀ q : E × E, ENNReal.ofReal (‖q.1 - x₀‖ ^ 2) ≤ ENNReal.ofReal (10 / (3 * (1 - ca γ h))) *
        ENNReal.ofReal (Vr (eb (0 : E →L[ℝ] E)) (fun i => 1 - ev (0 : E →L[ℝ] E) i / 2) (ca γ h) h 1 x₀ q) := fun q => by
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have := (dist_NZ (e := eb (0 : E →L[ℝ] E)) P zero_le_one h0 (q, (x₀, 0))).1
      rw [mul_one] at this
      refine this.trans (le_of_eq ?_)
      congr 1
      simp [NZ, Vr, mid]
    refine (lintegral_mono k1).trans ?_
    rw [lintegral_const_mul _ (Vr_cont.measurable.ennreal_ofReal), e1, ENNReal.ofReal_mul (by positivity)]
    gcongr
    exact mom.trans (ENNReal.ofReal_le_ofReal cv)
  · obtain ⟨Q, hQ, b⟩ := con (x, v) k
    refine ⟨Q, by rw [eP]; exact hQ, ?_⟩
    have k1 : ∀ p : (E × E) × (E × E), ENNReal.ofReal ‖p.1.1 - p.2.1‖ ≤ ENNReal.ofReal √(10 / (3 * (1 - ca γ h))) *
        ENNReal.ofReal √(NZ (eb (0 : E →L[ℝ] E)) (fun i => 1 - ev (0 : E →L[ℝ] E) i / 2) (ca γ h) h 1 p) := fun p => by
      rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← Real.sqrt_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le ?_)
      have := (dist_NZ (e := eb (0 : E →L[ℝ] E)) P zero_le_one h0 p).1
      rwa [mul_one] at this
    refine (lintegral_mono k1).trans ?_
    rw [lintegral_const_mul _ (NZ_cont.measurable.sqrt.ennreal_ofReal)]
    refine (mul_le_mul_right b _).trans ?_
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), e1]
    refine ENNReal.ofReal_le_ofReal ?_
    have vr := Vr_le (x₀ := x₀) (e := eb (0 : E →L[ℝ] E)) (z := 0) γ0 h0 le_rfl (by norm_num) P x v
    have vr0 := Vr_nonneg (x₀ := x₀) (e := eb (0 : E →L[ℝ] E)) P (x, v)
    have cv0 := CV_nonneg (σ := cs γ h) P V0 (Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E))
    obtain ⟨D, hD⟩ : ∃ D : ℝ, D = Module.finrank ℝ E := ⟨_, rfl⟩
    have D1 : 1 ≤ D := by rw [hD]; exact_mod_cast Module.finrank_pos (R := ℝ) (M := E)
    rw [← hD] at cv cv0 ⊢
    obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = lam (ca γ h) (h * (1 + ca γ h) / 2) h 1 m := ⟨_, rfl⟩
    rw [← hΛ] at lm cv r1 ⊢
    have g2 : 0 < 1 - ca γ h ^ 2 := by nlinarith
    have t1 : tw (ca γ h) h 1 m Bn D (4 / (1 - ca γ h ^ 2)) ≤ 1 / (360 * D) := by
      unfold tw
      rw [← hΛ]
      have a : 3 / 2 * (1 - ca γ h ^ 2) * D ≤ Cin (ca γ h) h Bn D (4 / (1 - ca γ h ^ 2)) := by
        unfold Cin
        have : 0 ≤ (1 + 4 / (1 - ca γ h ^ 2)) * (h ^ 2 * Bn ^ 2) := by positivity
        linarith
      have a0 : 0 < 3 / 2 * (1 - ca γ h ^ 2) * D := by positivity
      calc _ ≤ 1 / 60 * (1 - ca γ h ^ 2) / (4 * (3 / 2 * (1 - ca γ h ^ 2) * D)) := by
            gcongr
            have := lm.2.1
            rw [mul_one] at this
            exact this.trans (by nlinarith)
        _ = _ := by field_simp; norm_num
    have t2 : En U (kc (ca γ h)) h (x, v) ≤ U (x + (h / 2) • v) + ‖v‖ ^ 2 := by
      have := (kc_bd c0.le c1.le).2
      unfold En
      change U (x + (h / 2) • v) + kc (ca γ h) * ‖v‖ ^ 2 ≤ _
      nlinarith [sq_nonneg ‖v‖]
    have t3 : 0 ≤ En U (kc (ca γ h)) h (x, v) := by
      have := (kc_bd c0.le c1.le).1
      have := U0 (mid h (x, v))
      unfold En; positivity
    have t4 : tw (ca γ h) h 1 m Bn D (4 / (1 - ca γ h ^ 2)) * En U (kc (ca γ h)) h (x, v) ≤ (U (x + (h / 2) • v) + ‖v‖ ^ 2) / (360 * D) := by
      calc _ ≤ 1 / (360 * D) * (U (x + (h / 2) • v) + ‖v‖ ^ 2) := by gcongr
        _ = _ := by ring
    have tot : 2 * (CV (ca γ h) (cs γ h) h 1 V D / Λ) +
        2 * Vr (eb (0 : E →L[ℝ] E)) (fun i => 1 - ev (0 : E →L[ℝ] E) i / 2) (ca γ h) h 1 x₀ (x, v) ≤ 2 * Cs h γ m 0 V D x₀ x v := by
      unfold Cs; rw [ew] at vr ⊢; linarith
    have tot0 : 0 ≤ 2 * (CV (ca γ h) (cs γ h) h 1 V D / Λ) +
        2 * Vr (eb (0 : E →L[ℝ] E)) (fun i => 1 - ev (0 : E →L[ℝ] E) i / 2) (ca γ h) h 1 x₀ (x, v) := by
      have := lm.1
      positivity
    have cs0 : 0 ≤ Cs h γ m 0 V D x₀ x v := by linarith
    have q1 : exp (-(3 / 8 * Λ)) ^ k ≤ exp (-(3 * h * m / (40 * γ))) ^ k := by
      refine pow_le_pow_left₀ (exp_pos _).le (exp_le_exp.mpr ?_) k
      have : 3 * h * m / (40 * γ) = 3 / 8 * (h * m / (5 * γ)) := by field_simp; ring
      rw [this]; linarith
    calc _ = exp (-(3 / 8 * Λ)) ^ k * √(10 / (3 * (1 - ca γ h)) * ((2 * (CV (ca γ h) (cs γ h) h 1 V D / Λ) +
          2 * Vr (eb (0 : E →L[ℝ] E)) (fun i => 1 - ev (0 : E →L[ℝ] E) i / 2) (ca γ h) h 1 x₀ (x, v)) *
            exp (tw (ca γ h) h 1 m Bn D (4 / (1 - ca γ h ^ 2)) * En U (kc (ca γ h)) h (x, v)))) := by
          rw [Real.sqrt_mul (by positivity) (_ * _)]; ring
      _ ≤ exp (-(3 * h * m / (40 * γ))) ^ k * √(10 / (3 * (1 - ca γ h)) * ((2 * Cs h γ m 0 V D x₀ x v) *
            exp ((U (x + (h / 2) • v) + ‖v‖ ^ 2) / (360 * D)))) := by gcongr
      _ = _ := by congr 2; ring

end RTS.RateGeneral
