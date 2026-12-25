import RTS.Accuracy.Contraction.BatchConstants

/-!
# The mini-batch algorithm contracts (paper: `thm:contraction`, `alg:directional`)

`step` is one step of the algorithm `CutSharp.algo2` with the cut `3/2`: the scores of the data are `s + ξ i`, the batch has two halves of
`J ≥ 2` independent draws, and the refresh has the rate `γ`. The target is strongly log-concave with curvature between `m` and `M`.

* `mixing_additive`: the errors of the scores do not depend on the position. If `5 h √M ≤ 1 - e^{-γh}`, then the chain has one stationary
  law and every law approaches it geometrically. No condition limits the size of the noise. The rate is at least
  `h² m / (5 (γ h + (19/32) z))`, where `z ≤ 3/2` bounds the compensated noise.
* `mixing_general`: the errors depend on the position with the Lipschitz constant `ℓd`. Three more conditions limit the size of the noise and
  its change with the position.
-/

open Finset Real MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.RateAlgo

open AlgoTwo BatchVar RateForm RateTarget RatePair RateEnergy RateKernel RateDrift RateTransport RateMixing RateLaw RateCut RateBatch
  RandomStep RefreshExpansion
open ChainStep (mid)

/-! ### The rate -/

/-- The rate in terms of the step, the refresh rate, the curvature and the compensated noise. -/
noncomputable def rho (h γ m z : ℝ) : ℝ := h ^ 2 * m / (5 * (γ * h + 19 / 32 * z))

theorem one_sub_ca (γ h : ℝ) : 1 - ca γ h ≤ γ * h := by
  have := add_one_le_exp (-γ * h)
  unfold ca; linarith

theorem ca_lt {γ h : ℝ} (γ0 : 0 < γ) (h0 : 0 < h) : 0 < ca γ h ∧ ca γ h < 1 :=
  ⟨exp_pos _, exp_lt_one_iff.mpr (by nlinarith)⟩

theorem rho_le {h γ m z : ℝ} (γ0 : 0 < γ) (h0 : 0 < h) (m0 : 0 < m) (z0 : 0 ≤ z) :
    0 < rho h γ m z ∧ rho h γ m z ≤ lam (ca γ h) (h * (1 + ca γ h) / 2) h (1 - 19 / 32 * z) m := by
  obtain ⟨c0, c1⟩ := ca_lt γ0 h0
  have a := one_sub_ca γ h
  obtain ⟨c, hc⟩ : ∃ c, c = ca γ h := ⟨_, rfl⟩
  rw [← hc] at a c0 c1 ⊢
  have g0 : 0 < γ * h := mul_pos γ0 h0
  have w : 1 - c * (1 - 19 / 32 * z) ≤ γ * h + 19 / 32 * z := by nlinarith
  have w0 : 0 < 1 - c * (1 - 19 / 32 * z) := by nlinarith
  refine ⟨by unfold rho; positivity, ?_⟩
  unfold rho lam
  rw [div_le_div_iff₀ (by positivity) w0]
  have k : h ^ 2 * m * (1 - c * (1 - 19 / 32 * z)) ≤ h ^ 2 * m * (γ * h + 19 / 32 * z) := by gcongr
  have k2 : 0 ≤ h ^ 2 * m * (γ * h + 19 / 32 * z) * c := by positivity
  calc _ ≤ h ^ 2 * m * (γ * h + 19 / 32 * z) * (1 + c) := by linarith
    _ = _ := by ring

/-! ### The step of the algorithm -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] {w : ι → ℝ} {ξ : ι → E → E} {s : E → E} {h γ : ℝ}

/-- **One step of the algorithm** from the state `q.1` with the halves `q.2.1` and the refresh noise `q.2.2`. -/
noncomputable def step (s : E → E) (ξ : ι → E → E) (h γ : ℝ) (q : (E × E) × (((J → ι) × (J → ι)) × E)) : E × E :=
  CutSharp.algo2 h γ (3 / 2) (fun y j => s y + ξ (q.2.1.1 j) y) (fun y j => s y + ξ (q.2.1.2 j) y) q.1.1 q.1.2 q.2.2

/-- The error of the mean score of the batch. -/
noncomputable def nb (ξ : ι → E → E) (b : (J → ι) × (J → ι)) (x : E) : E := CutSharp.nv (av fun i => ξ i x) b

/-- The damping of the batch. -/
noncomputable def Kb (ξ : ι → E → E) (h : ℝ) (b : (J → ι) × (J → ι)) (x : E) : E →L[ℝ] E :=
  CutSharp.Kx (3 / 2) (fun a x => CutSharp.Rb (fun i => ξ i x) 1 a) h b x

omit [DecidableEq J] in
theorem step_eq (hN : 2 ≤ Fintype.card J) (s : E → E) (ξ : ι → E → E) (h γ : ℝ) :
    step (J := J) s ξ h γ = Fs s (nb ξ) (Kb ξ h) h (ca γ h) (cs γ h) := by
  have : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  classical
  exact funext fun q => CutSharp.algo2_step (κ := 3 / 2) hN s h γ q.2.1 q.1.1 q.1.2 q.2.2

/-- The mean damping matrix at the position `x`. -/
noncomputable def Am (w : ι → ℝ) (ξ : ι → E → E) (J : Type*) [Fintype J] [DecidableEq J] (h : ℝ) (x : E) : E →L[ℝ] E :=
  CutSharp.XM (CutSharp.pp (pr w)) (fun b : (J → ι) × (J → ι) => CutSharp.cutm (3 / 2) (h ^ 2 • CutSharp.Rb (fun i => ξ i x) 1 b.1))
    fun b => CutSharp.cutm (3 / 2) (h ^ 2 • CutSharp.Rb (fun i => ξ i x) 1 b.2)

section facts

variable (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (m0 : ∀ x, ∑ i, w i • ξ i x = 0) (hN : 2 ≤ Fintype.card J)
include w0 w1 m0 hN

omit [FiniteDimensional ℝ E] in
theorem halves (x : E) : CutSharp.Half (pr w) (fun β : J → ι => CutSharp.Rb (fun i => ξ i x) 1 β) (av fun i => ξ i x) 1 :=
  CutSharp.half_batch w0 w1 (m0 x) hN

/-- The mean damping matrix is symmetric with eigenvalues between `0` and `(19/16) z`. -/
theorem Am_mem {S2 : ℝ} (hS : ∀ x e, ⟪Cv w (fun i => ξ i x) e, e⟫ ≤ S2 * ‖e‖ ^ 2) (x : E) :
    (∀ a b, ⟪Am w ξ J h x a, b⟫ = ⟪a, Am w ξ J h x b⟫) ∧ (∀ e, 0 ≤ ⟪Am w ξ J h x e, e⟫) ∧
      ∀ e, ⟪Am w ξ J h x e, e⟫ ≤ 19 / 16 * min (h ^ 2 * S2 / (2 * Fintype.card J)) (3 / 2) * ‖e‖ ^ 2 := by
  letI : MeasurableSpace E := borel E
  haveI : BorelSpace E := ⟨rfl⟩
  have T := half_scale (halves w0 w1 m0 hN x) h
  have P := T.pair (ω := 3 / 2) (by norm_num)
  have N2 : (0 : ℝ) < Fintype.card J := by have : 0 < Fintype.card J := by omega
                                           exact_mod_cast this
  have a : ∀ e, ⟪CutSharp.Cm (pr w) (fun β : J → ι => h ^ 2 • CutSharp.Rb (fun i => ξ i x) 1 β) (3 / 2) e, e⟫ ≤
      min (h ^ 2 * S2 / (2 * Fintype.card J)) (3 / 2) * ‖e‖ ^ 2 := fun e => by
    rw [min_mul_of_nonneg _ _ (sq_nonneg _)]
    refine le_min ((T.below e).trans ?_) (CutSharp.Half.top T.p0 T.p1 e)
    simp only [CutSharp.Rb_scale]
    rw [CutSharp.half_cov w0 w1 (m0 x) hN, real_inner_smul_left]
    calc _ ≤ h ^ 2 / (2 * Fintype.card J) * (S2 * ‖e‖ ^ 2) := by gcongr; exact hS x e
      _ = _ := by ring
  refine ⟨XM_sym P, fun e => (XM_mem P a e).1, fun e => (XM_mem P a e).2.trans (le_of_eq (by norm_num))⟩

/-- The mean square of the error of the batch. -/
theorem nb_sq (x : E) : ∑ b : (J → ι) × (J → ι), CutSharp.pp (pr w) b * ‖nb ξ b x‖ ^ 2 =
    (∑ i, w i * ‖ξ i x‖ ^ 2) / (2 * Fintype.card J) := by
  have T := halves w0 w1 m0 hN x
  unfold nb
  rw [half_noise T.p1 T.hv, av_sq w1 (m0 x) (by omega)]
  field_simp

end facts

omit [FiniteDimensional ℝ E] [Fintype ι] in
theorem nb_le {B : ℝ} (hN : 2 ≤ Fintype.card J) (hn : ∀ i x, ‖ξ i x‖ ≤ B) (b : (J → ι) × (J → ι)) (x : E) : ‖nb ξ b x‖ ≤ B := by
  have N0 : (0 : ℝ) < Fintype.card J := by have : 0 < Fintype.card J := by omega
                                           exact_mod_cast this
  have a : ∀ β : J → ι, ‖av (fun i => ξ i x) β‖ ≤ B := fun β => by
    rw [av, norm_smul, norm_inv, norm_eq_abs, abs_of_pos N0, inv_mul_le_iff₀ N0]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun j _ => hn (β j) x).trans (le_of_eq ?_))
    rw [sum_const, card_univ, nsmul_eq_mul]
  rw [nb, CutSharp.nv, norm_smul, norm_eq_abs, abs_of_pos (by norm_num)]
  have := norm_add_le (av (fun i => ξ i x) b.1) (av (fun i => ξ i x) b.2)
  linarith [a b.1, a b.2]

/-! ### Mixing -/

variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E] [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))]
  {ν : Measure ((J → ι) × (J → ι))} [IsProbabilityMeasure ν] {m M : ℝ} {x₀ : E}

/-- The kernel of the algorithm. -/
noncomputable def Pa (ν : Measure ((J → ι) × (J → ι))) (s : E → E) (ξ : ι → E → E) (h γ : ℝ) : Kernel (E × E) (E × E) :=
  rk (ν.prod (stdGaussian E)) (step s ξ h γ)

/-- The start in the convergence. `V` is the mean square of the error of the batch at the mode `x₀`, `D` the dimension, and `z` bounds the
compensated noise. -/
noncomputable def Cs (h γ m z V D : ℝ) (x₀ x v : E) : ℝ :=
  5 * (γ * h + 19 / 32 * z) / m * (11 * D + 72 * h ^ 2 * V / (1 - exp (-γ * h))) +
    9 / 8 * (γ * h + 19 / 32 * z) * ‖x + (h / 2) • v - x₀‖ ^ 2 + 12 * (h ^ 2 / (1 - exp (-γ * h))) * ‖v‖ ^ 2

section constants

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem CV_le (γ0 : 0 < γ) (h0 : 0 < h) (m1 : 0 < m) {z V D : ℝ} (z0 : 0 ≤ z) (V0 : 0 ≤ V) (D0 : 0 ≤ D) :
    CV (ca γ h) (cs γ h) h 1 V D / lam (ca γ h) (h * (1 + ca γ h) / 2) h (1 - 19 / 32 * z) m ≤
      5 * (γ * h + 19 / 32 * z) / m * (11 * D + 72 * h ^ 2 * V / (1 - exp (-γ * h))) := by
  obtain ⟨c0, c1⟩ := ca_lt γ0 h0
  obtain ⟨r0, r1⟩ := rho_le (z := z) γ0 h0 m1 z0
  have sq := cs_sq γ0 h0.le
  have e1 : exp (-γ * h) = ca γ h := rfl
  rw [e1]
  obtain ⟨c, hc⟩ : ∃ c, c = ca γ h := ⟨_, rfl⟩
  rw [← hc] at c0 c1 r1 sq ⊢
  obtain ⟨g, hg⟩ : ∃ g, g = 1 - c := ⟨_, rfl⟩
  have g0 : 0 < g := by linarith
  have g1 : g ≤ 1 := by linarith
  have w0 : 0 < γ * h + 19 / 32 * z := by have := mul_pos γ0 h0; positivity
  have a : CV c (cs γ h) h 1 V D ≤ h ^ 2 * (11 * D + 72 * h ^ 2 * V / g) := by
    unfold CV
    rw [sq, mul_one, ← hg]
    have t1 : (h * (1 + c) / 2) ^ 2 / g ≤ h ^ 2 / g := by gcongr; nlinarith
    have t2 : 1 - c ^ 2 ≤ 2 * g := by nlinarith
    have t3 : 0 ≤ 1 - c ^ 2 := by nlinarith
    calc _ ≤ 72 * (h ^ 2 / g) * (h ^ 2 * V) + 2 * g * D * (h ^ 2 / 2 + 5 * (h ^ 2 / g)) := by gcongr
      _ = 72 * (h ^ 2 / g) * (h ^ 2 * V) + 10 * h ^ 2 * D + g * (D * h ^ 2) := by field_simp; ring
      _ ≤ 72 * (h ^ 2 / g) * (h ^ 2 * V) + 10 * h ^ 2 * D + 1 * (D * h ^ 2) := by gcongr
      _ = _ := by ring
  have b : 0 ≤ h ^ 2 * (11 * D + 72 * h ^ 2 * V / g) := by positivity
  rw [← hg]
  calc _ ≤ h ^ 2 * (11 * D + 72 * h ^ 2 * V / g) / rho h γ m z := by gcongr
    _ = _ := by unfold rho; field_simp

theorem Vr_le {κ₀ z : ℝ} {ι' : Type*} [Fintype ι'] {e : OrthonormalBasis ι' ℝ E} {κ : ι' → ℝ} (γ0 : 0 < γ) (h0 : 0 < h) (z0 : 0 ≤ z)
    (hκ : κ₀ = 1 - 19 / 32 * z) (P : Par (ca γ h) (h * (1 + ca γ h) / 2) κ₀ 1 κ) (x v : E) :
    Vr e κ (ca γ h) h 1 x₀ (x, v) ≤ 9 / 8 * (γ * h + 19 / 32 * z) * ‖x + (h / 2) • v - x₀‖ ^ 2 +
      12 * (h ^ 2 / (1 - exp (-γ * h))) * ‖v‖ ^ 2 := by
  obtain ⟨c0, c1⟩ := ca_lt γ0 h0
  have a := one_sub_ca γ h
  have e1 : exp (-γ * h) = ca γ h := rfl
  have b := MM_le (e := e) P (mid h (x, v) - x₀) v
  rw [e1]
  obtain ⟨c, hc⟩ : ∃ c, c = ca γ h := ⟨_, rfl⟩
  rw [← hc] at c0 c1 a b ⊢
  have g0 : 0 < 1 - c := by linarith
  have w : 1 - c * κ₀ ≤ γ * h + 19 / 32 * z := by rw [hκ]; nlinarith
  rw [mul_one] at b
  refine b.trans ?_
  have t1 : (h * (1 + c) / 2) ^ 2 / (1 - c) ≤ h ^ 2 / (1 - c) := by gcongr; nlinarith
  change 9 / 8 * (1 - c * κ₀) * ‖x + (h / 2) • v - x₀‖ ^ 2 + _ ≤ _
  gcongr

end constants

/-- **The algorithm with errors that do not depend on the position.** One stationary law, and a coupling with the law after `k` steps
whose mean square distance decreases like `(1 - ρ) ^ k`. -/
theorem mixing_additive {ζ : ι → E} (T : Tgt s m M) (hx : s x₀ = 0) (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (m0 : ∑ i, w i • ζ i = 0)
    (hN : 2 ≤ Fintype.card J) (hν : ∀ b, ν.real {b} = CutSharp.pp (pr w) b) (h0 : 0 < h) (γ0 : 0 < γ)
    (geo : 25 * (h ^ 2 * M) ≤ (1 - exp (-γ * h)) ^ 2) {S2 z V : ℝ} (hS : ∀ e, ⟪Cv w ζ e, e⟫ ≤ S2 * ‖e‖ ^ 2)
    (hz : z = min (h ^ 2 * S2 / (2 * Fintype.card J)) (3 / 2)) (S0 : 0 ≤ S2) (hV : V = (∑ i, w i * ‖ζ i‖ ^ 2) / (2 * Fintype.card J)) :
    ∃ μs : Measure (E × E), IsProbabilityMeasure μs ∧ Pa ν s (fun i _ => ζ i) h γ ∘ₘ μs = μs ∧
      (∀ μ' : Measure (E × E), IsProbabilityMeasure μ' → Pa ν s (fun i _ => ζ i) h γ ∘ₘ μ' = μ' → μ' = μs) ∧
      ∫⁻ q, ENNReal.ofReal (‖q.1 - x₀‖ ^ 2) ∂μs ≤ ENNReal.ofReal (10 / (3 * (1 - exp (-γ * h))) *
        (5 * (γ * h + 19 / 32 * z) / m * (11 * Module.finrank ℝ E + 72 * h ^ 2 * V / (1 - exp (-γ * h))))) ∧
      ∀ (x v : E) (k : ℕ), ∃ Q ∈ Cpl μs ((Pa ν s (fun i _ => ζ i) h γ ^ k) (x, v)),
        ∫⁻ p, ENNReal.ofReal (‖p.1.1 - p.2.1‖ ^ 2) ∂Q ≤ ENNReal.ofReal ((1 - rho h γ m z) ^ k *
          (20 / (3 * (1 - exp (-γ * h))) * Cs h γ m z V (Module.finrank ℝ E) x₀ x v)) := by
  obtain ⟨c0, c1⟩ := ca_lt γ0 h0
  have e1 : exp (-γ * h) = ca γ h := rfl
  have N0 : (0 : ℝ) < Fintype.card J := by have : 0 < Fintype.card J := by omega
                                           exact_mod_cast this
  haveI : Nonempty (Fin (Module.finrank ℝ E)) := Fin.pos_iff_nonempty.mp Module.finrank_pos
  have z0 : 0 ≤ z := by rw [hz]; exact le_min (by positivity) (by norm_num)
  have z1 : z ≤ 3 / 2 := by rw [hz]; exact min_le_right _ _
  have V0 : 0 ≤ V := by rw [hV]; exact div_nonneg (sum_nonneg fun i _ => mul_nonneg (w0 i) (sq_nonneg _)) (by positivity)
  have H := halves (ξ := fun i (_ : E) => ζ i) w0 w1 (fun _ => m0) hN
  obtain ⟨sA, A0, A1⟩ := Am_mem (ξ := fun i (_ : E) => ζ i) (h := h) w0 w1 (fun _ => m0) hN (S2 := S2) (fun _ => hS) 0
  rw [← hz] at A1
  have g0 : 0 < 1 - ca γ h := by linarith
  have P : Par (ca γ h) (h * (1 + ca γ h) / 2) (1 - 19 / 32 * z) 1 (fun i => 1 - ev (Am w (fun i (_ : E) => ζ i) J h 0) i / 2) :=
    par c0.le c1 (by positivity) sA A0 (by linarith) fun e => (A1 e).trans (le_of_eq (by ring))
  have N : Dmp (fun b => ν.real {b}) (eb (Am w (fun i (_ : E) => ζ i) J h 0)) (fun i => 1 - ev (Am w (fun i (_ : E) => ζ i) J h 0) i / 2)
      (nb fun i (_ : E) => ζ i) (Kb (fun i (_ : E) => ζ i) h) 0 0 0 := by
    have : (fun b => ν.real {b}) = CutSharp.pp (pr w) := funext hν
    rw [this]
    have := dmp (h := h) (A₀ := Am w (fun i (_ : E) => ζ i) J h 0) (χ := 0) (Ls := 0) (ℓ := 0) H (ω := 3 / 2) (by norm_num) (by norm_num) sA
      le_rfl le_rfl (fun x e => by
        change ‖Am w (fun i (_ : E) => ζ i) J h 0 e - Am w (fun i (_ : E) => ζ i) J h 0 e‖ ≤ _
        rw [sub_self, norm_zero]; simp)
      (fun x y => by simp [hs]) (fun x y => by simp)
    rw [mul_zero] at this
    exact this
  have C : Cond (ca γ h) (h * (1 + ca γ h) / 2) h 1 m M 0 0 :=
    ⟨h0, by nlinarith, by nlinarith, by rw [mul_one, ← e1]; exact geo, by have := T.m0; norm_num; positivity,
      by rw [mul_one]; have := mul_pos T.m0 g0; norm_num; linarith⟩
  have cK : ∀ b, Continuous (Kb (J := J) (fun i (_ : E) => ζ i) h b) := fun b => by
    have : Kb (J := J) (fun i (_ : E) => ζ i) h b = fun _ => Kb (J := J) (fun i (_ : E) => ζ i) h b 0 := rfl
    rw [this]; exact continuous_const
  have cn : ∀ b, Continuous (nb (J := J) (fun i (_ : E) => ζ i) b) := fun b => by
    have : nb (J := J) (fun i (_ : E) => ζ i) b = fun _ => nb (J := J) (fun i (_ : E) => ζ i) b 0 := rfl
    rw [this]; exact continuous_const
  have v0 : ∑ b, ν.real {b} * ‖nb (fun i (_ : E) => ζ i) b x₀‖ ^ 2 ≤ V := by
    simp only [hν]; rw [nb_sq (ξ := fun i (_ : E) => ζ i) w0 w1 (fun _ => m0) hN x₀, hV]
  obtain ⟨μs, pμ, inv, mom, uni, con⟩ := mixing2 (σ := cs γ h) P N T C cn cK hx v0
  have eP : Pa ν s (fun i _ => ζ i) h γ = rk (ν.prod (stdGaussian E)) (Fs s (nb fun i _ => ζ i) (Kb (fun i _ => ζ i) h) h (ca γ h) (cs γ h)) := by
    rw [Pa, step_eq hN]
  obtain ⟨r0, r1⟩ := rho_le (z := z) γ0 h0 T.m0 z0
  have l1 := (lam_mem P C T.m0 T.mM).2.2
  have cv := CV_le γ0 h0 T.m0 z0 V0 (Nat.cast_nonneg (Module.finrank ℝ E))
  refine ⟨μs, pμ, by rw [eP]; exact inv, fun μ' p' i' => uni μ' p' (by rw [← eP]; exact i'), ?_, fun x v k => ?_⟩
  · have k1 : ∀ q : E × E, ENNReal.ofReal (‖q.1 - x₀‖ ^ 2) ≤ ENNReal.ofReal (10 / (3 * (1 - ca γ h))) *
        ENNReal.ofReal (Vr (eb (Am w (fun i (_ : E) => ζ i) J h 0)) (fun i => 1 - ev (Am w (fun i (_ : E) => ζ i) J h 0) i / 2)
          (ca γ h) h 1 x₀ q) := fun q => by
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have := (dist_NZ (e := eb (Am w (fun i (_ : E) => ζ i) J h 0)) P zero_le_one h0 (q, (x₀, 0))).1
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
    have k1 : ∀ p : (E × E) × (E × E), ENNReal.ofReal (‖p.1.1 - p.2.1‖ ^ 2) ≤ ENNReal.ofReal (10 / (3 * (1 - ca γ h))) *
        ENNReal.ofReal (NZ (eb (Am w (fun i (_ : E) => ζ i) J h 0)) (fun i => 1 - ev (Am w (fun i (_ : E) => ζ i) J h 0) i / 2)
          (ca γ h) h 1 p) := fun p => by
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have := (dist_NZ (e := eb (Am w (fun i (_ : E) => ζ i) J h 0)) P zero_le_one h0 p).1
      rwa [mul_one] at this
    refine (lintegral_mono k1).trans ?_
    rw [lintegral_const_mul _ (NZ_cont.measurable.ennreal_ofReal)]
    refine (mul_le_mul_right b _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), e1]
    refine ENNReal.ofReal_le_ofReal ?_
    have vr := Vr_le (x₀ := x₀) (e := eb (Am w (fun i (_ : E) => ζ i) J h 0)) γ0 h0 z0 rfl P x v
    have vr0 := Vr_nonneg (x₀ := x₀) (e := eb (Am w (fun i (_ : E) => ζ i) J h 0)) P (x, v)
    have q0 : 0 ≤ 1 - lam (ca γ h) (h * (1 + ca γ h) / 2) h (1 - 19 / 32 * z) m := by linarith
    have cv0 := CV_nonneg (σ := cs γ h) P V0 (Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E))
    have l0 := (lam_mem P C T.m0 T.mM).1
    have pk : (1 - lam (ca γ h) (h * (1 + ca γ h) / 2) h (1 - 19 / 32 * z) m) ^ k ≤ (1 - rho h γ m z) ^ k :=
      pow_le_pow_left₀ q0 (by linarith) k
    have tot : 2 * (CV (ca γ h) (cs γ h) h 1 V (Module.finrank ℝ E) / lam (ca γ h) (h * (1 + ca γ h) / 2) h (1 - 19 / 32 * z) m) +
        2 * Vr (eb (Am w (fun i (_ : E) => ζ i) J h 0)) (fun i => 1 - ev (Am w (fun i (_ : E) => ζ i) J h 0) i / 2) (ca γ h) h 1 x₀ (x, v) ≤
        2 * Cs h γ m z V (Module.finrank ℝ E) x₀ x v := by
      unfold Cs; linarith
    have tot0 : 0 ≤ 2 * (CV (ca γ h) (cs γ h) h 1 V (Module.finrank ℝ E) / lam (ca γ h) (h * (1 + ca γ h) / 2) h (1 - 19 / 32 * z) m) +
        2 * Vr (eb (Am w (fun i (_ : E) => ζ i) J h 0)) (fun i => 1 - ev (Am w (fun i (_ : E) => ζ i) J h 0) i / 2) (ca γ h) h 1 x₀ (x, v) := by
      positivity
    calc _ ≤ 10 / (3 * (1 - ca γ h)) * ((1 - rho h γ m z) ^ k * (2 * Cs h γ m z V (Module.finrank ℝ E) x₀ x v)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul pk tot tot0 (pow_nonneg (by linarith) k)
      _ = _ := by ring

end RTS.RateAlgo
