import RTS.Accuracy.Contraction.VisitedCurvatureSteps

/-!
# Curvature at the visited states (paper: `prop:visited`)

The chain is the mini-batch algorithm `RateAlgo.step`, driven by independent batches and refresh vectors. `mids z ω k` is the midpoint of
its step `k + 1`. The bounds on the curvature are assumed at the visited midpoints only.

* `visited`: errors that do not depend on the position. As long as the midpoints stay in a set where the mean Hessian between the mode and
  the midpoint lies in `[m, M]`, the mean square of the distance to the mode is bounded for all times.
* `leaves`: the probability that the chain leaves this set within `n` steps, if the set contains a ball.
* `energy_path`: any potential `U ≥ 0` and any errors. As long as the curvature between consecutive midpoints is at most `M`, the energy
  grows at most linearly in the number of steps.

`RateStay` states the first two bounds in the units of the relaxation time. The examples are in `RateQuartic`.
-/

open Finset Real MeasureTheory Measure ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.RateVisited

open AlgoTwo BatchVar RateForm RateTarget RatePair RateEnergy RateKernel RateDrift RateMixing RateLaw RateCut RateBatch RateAlgo RateGeneral
  RateVisit RefreshExpansion CoordPath
open ChainStep (mid)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] {w : ι → ℝ} {ξ : ι → E → E} {s : E → E} {h γ : ℝ}

/-- The midpoint of step `k + 1` of the chain that starts in `z` and uses the batches and refresh vectors `ω`. -/
noncomputable def mids (s : E → E) (ξ : ι → E → E) (h γ : ℝ) (z : E × E) (ω : ℕ → ((J → ι) × (J → ι)) × E) (k : ℕ) : E :=
  mid h (run (step s ξ h γ) z ω k)

variable [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))] {ν : Measure ((J → ι) × (J → ι))} [IsProbabilityMeasure ν]

theorem mid_cont (h : ℝ) : Continuous fun z : E × E => mid h z := by unfold mid; fun_prop

section additive

variable [Nontrivial E] {m M : ℝ} {x₀ : E} {ζ : ι → E}

/-- What the initial state adds to the bounds. -/
noncomputable def start (h γ z : ℝ) (x₀ x v : E) : ℝ :=
  9 / 8 * (γ * h + 19 / 32 * z) * ‖x + (h / 2) • v - x₀‖ ^ 2 + 12 * (h ^ 2 / (1 - exp (-γ * h))) * ‖v‖ ^ 2

/-- The drift towards the mode from the states whose midpoint satisfies the bounds. -/
theorem drift_set (cs' : Continuous s) (m1 : 0 < m) (mM : m ≤ M) (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (mz : ∑ i, w i • ζ i = 0)
    (hN : 2 ≤ Fintype.card J) (hν : ∀ b, ν.real {b} = CutSharp.pp (pr w) b) (h0 : 0 < h) (γ0 : 0 < γ)
    (geo : 25 * (h ^ 2 * M) ≤ (1 - exp (-γ * h)) ^ 2) {S2 z V : ℝ} (hS : ∀ e, ⟪Cv w ζ e, e⟫ ≤ S2 * ‖e‖ ^ 2)
    (hz : z = min (h ^ 2 * S2 / (2 * Fintype.card J)) (3 / 2)) (S0 : 0 ≤ S2) (hV : V = (∑ i, w i * ‖ζ i‖ ^ 2) / (2 * Fintype.card J)) :
    ∃ (G : E × E → ℝ) (r : ℝ), Continuous G ∧ (∀ q, 0 ≤ G q) ∧ 0 ≤ r ∧ r ≤ 1 - rho h γ m z ∧ (∀ q, 3 / 4 * (1 - exp (-γ * h)) * ‖mid h q - x₀‖ ^ 2 ≤ G q) ∧
      (∀ x v, G (x, v) ≤ start h γ z x₀ x v) ∧ Measurable (step (J := J) s (fun i _ => ζ i) h γ) ∧
      ∃ C, 0 ≤ C ∧ C ≤ h ^ 2 * (11 * Module.finrank ℝ E + 72 * h ^ 2 * V / (1 - exp (-γ * h))) ∧
        C / (1 - r) ≤ 5 * (γ * h + 19 / 32 * z) / m * (11 * Module.finrank ℝ E + 72 * h ^ 2 * V / (1 - exp (-γ * h))) ∧
        ∀ q, m * ‖mid h q - x₀‖ ^ 2 ≤ -⟪mid h q - x₀, s (mid h q)⟫ → ‖s (mid h q)‖ ^ 2 ≤ M * -⟪mid h q - x₀, s (mid h q)⟫ →
          ∫⁻ o, ENNReal.ofReal (G (step s (fun i _ => ζ i) h γ (q, o))) ∂ν.prod (stdGaussian E) ≤ ENNReal.ofReal (r * G q + C) := by
  obtain ⟨c0, c1⟩ := ca_lt γ0 h0
  have e1 : exp (-γ * h) = ca γ h := rfl
  have N0 : (0 : ℝ) < Fintype.card J := by have : 0 < Fintype.card J := by omega
                                           exact_mod_cast this
  haveI : Nonempty (Fin (Module.finrank ℝ E)) := Fin.pos_iff_nonempty.mp Module.finrank_pos
  have z0 : 0 ≤ z := by rw [hz]; exact le_min (by positivity) (by norm_num)
  have V0 : 0 ≤ V := by rw [hV]; exact div_nonneg (sum_nonneg fun i _ => mul_nonneg (w0 i) (sq_nonneg _)) (by positivity)
  have z1 : z ≤ 3 / 2 := by rw [hz]; exact min_le_right _ _
  have H := halves (ξ := fun i (_ : E) => ζ i) w0 w1 (fun _ => mz) hN
  obtain ⟨sA, A0, A1⟩ := Am_mem (ξ := fun i (_ : E) => ζ i) (h := h) w0 w1 (fun _ => mz) hN (S2 := S2) (fun _ => hS) 0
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
    ⟨h0, by nlinarith, by nlinarith, by rw [mul_one, ← e1]; exact geo, by norm_num; positivity,
      by rw [mul_one]; have := mul_pos m1 g0; norm_num; linarith⟩
  have cK : ∀ b, Continuous (Kb (J := J) (fun i (_ : E) => ζ i) h b) := fun b => by
    have : Kb (J := J) (fun i (_ : E) => ζ i) h b = fun _ => Kb (J := J) (fun i (_ : E) => ζ i) h b 0 := rfl
    rw [this]; exact continuous_const
  have cn : ∀ b, Continuous (nb (J := J) (fun i (_ : E) => ζ i) b) := fun b => by
    have : nb (J := J) (fun i (_ : E) => ζ i) b = fun _ => nb (J := J) (fun i (_ : E) => ζ i) b 0 := rfl
    rw [this]; exact continuous_const
  have v0 : ∀ y : E, ∑ b, ν.real {b} * ‖nb (fun i (_ : E) => ζ i) b y‖ ^ 2 = V := fun y => by
    simp only [hν]; rw [nb_sq (ξ := fun i (_ : E) => ζ i) w0 w1 (fun _ => mz) hN y, hV]
  have eS : step (J := J) s (fun i _ => ζ i) h γ = Fs s (nb fun i _ => ζ i) (Kb (fun i _ => ζ i) h) h (ca γ h) (cs γ h) := step_eq hN s _ h γ
  have mS : Measurable (step (J := J) s (fun i _ => ζ i) h γ) := by rw [eS]; exact Fs_meas cs' cn cK
  obtain ⟨r0, r1⟩ := rho_le (z := z) γ0 h0 m1 z0
  have l1 := (lam_mem P C m1 mM).2.2
  have l0 := (lam_mem P C m1 mM).1
  have D0 : (0 : ℝ) ≤ Module.finrank ℝ E := Nat.cast_nonneg _
  obtain ⟨R, hR⟩ : ∃ R, R = cs γ h ^ 2 * Module.finrank ℝ E * (h ^ 2 / 2 + 5 * ((h * (1 + ca γ h) / 2) ^ 2 / (1 - ca γ h * 1))) := ⟨_, rfl⟩
  have R0 : 0 ≤ R := by have := P.gap; rw [hR]; positivity
  refine ⟨Vr (eb (Am w (fun i (_ : E) => ζ i) J h 0)) (fun i => 1 - ev (Am w (fun i (_ : E) => ζ i) J h 0) i / 2) (ca γ h) h 1 x₀,
    1 - lam (ca γ h) (h * (1 + ca γ h) / 2) h (1 - 19 / 32 * z) m, Vr_cont, Vr_nonneg P, by linarith, by linarith, fun q => ?_,
    fun x v => Vr_le γ0 h0 z0 rfl P x v, mS, CV (ca γ h) (cs γ h) h 1 V (Module.finrank ℝ E), CV_nonneg P V0 D0, ?_, ?_, fun q lo hi => ?_⟩
  · have := pos_le (e := eb (Am w (fun i (_ : E) => ζ i) J h 0)) P (mid h q - x₀) q.2
    rwa [mul_one] at this
  · have sq := cs_sq γ0 h0.le
    rw [e1]
    unfold CV
    rw [sq, mul_one]
    obtain ⟨c, hc⟩ : ∃ c, c = ca γ h := ⟨_, rfl⟩
    rw [← hc] at c0 c1 g0 ⊢
    obtain ⟨g, hg⟩ : ∃ g, g = 1 - c := ⟨_, rfl⟩
    rw [← hg] at g0 ⊢
    have t1 : (h * (1 + c) / 2) ^ 2 / g ≤ h ^ 2 / g := by gcongr; nlinarith
    have t2 : 1 - c ^ 2 ≤ 2 * g := by nlinarith
    have t4 : 1 - c ^ 2 ≤ 1 := by nlinarith
    have t3 : 0 ≤ 1 - c ^ 2 := by nlinarith
    have t5 : (1 - c ^ 2) * (h ^ 2 / g) ≤ 2 * h ^ 2 := by
      calc _ ≤ 2 * g * (h ^ 2 / g) := by gcongr
        _ = _ := by field_simp
    calc _ ≤ 72 * (h ^ 2 / g) * (h ^ 2 * V) + (1 - c ^ 2) * Module.finrank ℝ E * (h ^ 2 / 2 + 5 * (h ^ 2 / g)) := by gcongr
      _ = 72 * (h ^ 2 / g) * (h ^ 2 * V) + Module.finrank ℝ E * ((1 - c ^ 2) * (h ^ 2 / 2) + 5 * ((1 - c ^ 2) * (h ^ 2 / g))) := by ring
      _ ≤ 72 * (h ^ 2 / g) * (h ^ 2 * V) + Module.finrank ℝ E * (1 * (h ^ 2 / 2) + 5 * (2 * h ^ 2)) := by gcongr
      _ ≤ _ := by
        have : 0 ≤ (Module.finrank ℝ E : ℝ) * h ^ 2 := by positivity
        have e : 72 * (h ^ 2 / g) * (h ^ 2 * V) = h ^ 2 * (72 * h ^ 2 * V / g) := by ring
        rw [e]; linarith
  · have := CV_le (V := V) γ0 h0 m1 z0 V0 D0
    rwa [sub_sub_cancel]
  · have f0 : Measurable fun y : E × E => ENNReal.ofReal (Vr (eb (Am w (fun i (_ : E) => ζ i) J h 0))
        (fun i => 1 - ev (Am w (fun i (_ : E) => ζ i) J h 0) i / 2) (ca γ h) h 1 x₀ y) := Vr_cont.measurable.ennreal_ofReal
    rw [eS, ← RandomStep.lint_rk (Fs_meas cs' cn cK) f0, lint_F cs' cn cK f0]
    have one : ∀ b, ν {b} * ∫⁻ x, ENNReal.ofReal (Vr (eb (Am w (fun i (_ : E) => ζ i) J h 0))
        (fun i => 1 - ev (Am w (fun i (_ : E) => ζ i) J h 0) i / 2) (ca γ h) h 1 x₀
          (Fs s (nb fun i _ => ζ i) (Kb (fun i _ => ζ i) h) h (ca γ h) (cs γ h) (q, (b, x)))) ∂stdGaussian E ≤
        ENNReal.ofReal (ν.real {b} * (MM (eb (Am w (fun i (_ : E) => ζ i) J h 0)) (fun i => 1 - ev (Am w (fun i (_ : E) => ζ i) J h 0) i / 2)
          (ca γ h) (h * (1 + ca γ h) / 2) 1
          (mid h q - x₀ + (h * (1 + ca γ h) / 2) • vk s (nb fun i _ => ζ i) (Kb (fun i _ => ζ i) h) h b (mid h q) q.2)
          (ca γ h • vk s (nb fun i _ => ζ i) (Kb (fun i _ => ζ i) h) h b (mid h q) q.2) + R)) := fun b => by
      rw [ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal]
      gcongr
      refine le_trans (le_of_eq (lintegral_congr fun ζ => ?_)) ((MM_ref P h (cs γ h) _ _).trans (le_of_eq (by rw [hR])))
      rw [Vr, Fs_mid, Fs_vel]
      congr 2; abel
    refine (sum_le_sum fun b _ => one b).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun b _ => mul_nonneg measureReal_nonneg (add_nonneg (MM_nonneg P _ _) R0)]
    refine ENNReal.ofReal_le_ofReal ?_
    have sp : ∀ X : (J → ι) × (J → ι) → ℝ, ∑ b, ν.real {b} * (X b + R) = ∑ b, ν.real {b} * X b + R := fun X => by
      rw [← one_mul R, ← weights ν, sum_mul, ← sum_add_distrib]
      exact sum_congr rfl fun b _ => by rw [← sum_mul, weights]; ring
    rw [sp]
    have := rest_at (x₀ := x₀) (V₀ := V) (s := s) P C m1 mM le_rfl N.p0 N.p1 V0 (N.firm (mid h q)) (N.bar (mid h q)) (N.mean (mid h q))
      (by rw [v0]; norm_num; linarith) lo hi q.2
    rw [CV, ← hR, Vr]
    linarith

/-- **As long as the visited midpoints stay in `A` the chain is stable.** `A` is any measurable set of positions such that the mean Hessian
between the mode `x₀` and `y ∈ A` lies in `[m, M]`. Nothing is assumed about the curvature elsewhere. The bound does not grow with `n`. -/
theorem visited (cs' : Continuous s) (m1 : 0 < m) (mM : m ≤ M) (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (mz : ∑ i, w i • ζ i = 0)
    (hN : 2 ≤ Fintype.card J) (hν : ∀ b, ν.real {b} = CutSharp.pp (pr w) b) (h0 : 0 < h) (γ0 : 0 < γ)
    (geo : 25 * (h ^ 2 * M) ≤ (1 - exp (-γ * h)) ^ 2) {S2 z V : ℝ} (hS : ∀ e, ⟪Cv w ζ e, e⟫ ≤ S2 * ‖e‖ ^ 2)
    (hz : z = min (h ^ 2 * S2 / (2 * Fintype.card J)) (3 / 2)) (S0 : 0 ≤ S2) (hV : V = (∑ i, w i * ‖ζ i‖ ^ 2) / (2 * Fintype.card J))
    {A : Set E} (mA : MeasurableSet A) (lo : ∀ y ∈ A, m * ‖y - x₀‖ ^ 2 ≤ -⟪y - x₀, s y⟫) (hi : ∀ y ∈ A, ‖s y‖ ^ 2 ≤ M * -⟪y - x₀, s y⟫)
    (x v : E) (n : ℕ) :
    ∫⁻ ω in {ω | ∀ k < n, mids (J := J) s (fun i _ => ζ i) h γ (x, v) ω k ∈ A},
        ENNReal.ofReal (‖mids (J := J) s (fun i _ => ζ i) h γ (x, v) ω n - x₀‖ ^ 2) ∂seqL (ν.prod (stdGaussian E)) ≤
      ENNReal.ofReal (4 / (3 * (1 - exp (-γ * h))) * ((1 - rho h γ m z) ^ n * start h γ z x₀ x v +
        5 * (γ * h + 19 / 32 * z) / m * (11 * Module.finrank ℝ E + 72 * h ^ 2 * V / (1 - exp (-γ * h))))) := by
  have c1 : 0 < 1 - exp (-γ * h) := by have := (ca_lt γ0 h0).2; unfold ca at this; linarith
  obtain ⟨G, r, cG, G0, r0, r1, Gp, Gs, mS, C, C0, -, C2, dr⟩ := drift_set (x₀ := x₀) (s := s) (ν := ν) cs' m1 mM w0 w1 mz hN hν h0 γ0 geo hS hz S0 hV
  have ρ0 : 0 < rho h γ m z := (rho_le γ0 h0 m1 (by rw [hz]; exact le_min (by positivity) (by norm_num))).1
  let A' : Set ((E × E) × (E × E)) := {p | mid h p.1 ∈ A}
  have mA' : MeasurableSet A' := ((mid_cont h).measurable.comp measurable_fst) mA
  have mG : Measurable fun q => ENNReal.ofReal (G q) := cG.measurable.ennreal_ofReal
  have k := kept (N := ν.prod (stdGaussian E)) mS mA' mG (ρ := ENNReal.ofReal r) (C := ENNReal.ofReal C) (fun q => ?_) n (x, v)
  swap
  · by_cases hq : mid h q ∈ A
    · refine (lintegral_mono fun o => Set.indicator_le_self _ _ _).trans ((dr q (lo _ hq) (hi _ hq)).trans ?_)
      rw [ENNReal.ofReal_add (mul_nonneg r0 (G0 q)) C0, ENNReal.ofReal_mul r0]
    · have : ∀ o, A'.indicator (fun p => ENNReal.ofReal (G p.2)) (q, step (J := J) s (fun i _ => ζ i) h γ (q, o)) = 0 := fun o =>
        Set.indicator_of_notMem (show (q, step (J := J) s (fun i _ => ζ i) h γ (q, o)) ∉ A' from hq) _
      simp only [this, lintegral_zero]; exact bot_le
  have pt : ∀ ω, ENNReal.ofReal (‖mids (J := J) s (fun i _ => ζ i) h γ (x, v) ω n - x₀‖ ^ 2) ≤
      ENNReal.ofReal (4 / (3 * (1 - exp (-γ * h)))) * ENNReal.ofReal (G (run (step (J := J) s (fun i _ => ζ i) h γ) (x, v) ω n)) := fun ω => by
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := mul_le_mul_of_nonneg_left (Gp (run (step (J := J) s (fun i _ => ζ i) h γ) (x, v) ω n)) (show 0 ≤ 4 / (3 * (1 - exp (-γ * h))) by positivity)
    have e3 : ∀ g X : ℝ, 0 < g → 4 / (3 * g) * (3 / 4 * g * X) = X := fun g X hg => by field_simp
    rw [e3 _ _ c1] at this
    exact this
  refine (lintegral_mono pt).trans ?_
  have m5 : Measurable fun ω => ENNReal.ofReal (G (run (step (J := J) s (fun i _ => ζ i) h γ) (x, v) ω n)) :=
    mG.comp (IatPath.measurable_from mS (x, v) n)
  rw [lintegral_const_mul _ m5, ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul' le_rfl (k.trans ?_)
  have gs : ∑ k ∈ range n, r ^ k ≤ 1 / (1 - r) := by
    rw [le_div_iff₀ (by linarith), geom_sum_mul_neg]
    have := pow_nonneg r0 n; linarith
  have e : ENNReal.ofReal r ^ n * ENNReal.ofReal (G (x, v)) + ENNReal.ofReal C * ∑ k ∈ range n, ENNReal.ofReal r ^ k =
      ENNReal.ofReal (r ^ n * G (x, v) + C * ∑ k ∈ range n, r ^ k) := by
    rw [ENNReal.ofReal_add (mul_nonneg (pow_nonneg r0 n) (G0 _)) (mul_nonneg C0 (sum_nonneg fun k _ => pow_nonneg r0 k)),
      ENNReal.ofReal_mul (pow_nonneg r0 n), ENNReal.ofReal_mul C0, ENNReal.ofReal_sum_of_nonneg fun k _ => pow_nonneg r0 k, ENNReal.ofReal_pow r0]
    simp only [ENNReal.ofReal_pow r0]
  rw [e]
  refine ENNReal.ofReal_le_ofReal (add_le_add ?_ ?_)
  · have st0 : 0 ≤ start h γ z x₀ x v := (G0 _).trans (Gs x v)
    calc _ ≤ r ^ n * start h γ z x₀ x v := by have := pow_nonneg r0 n; gcongr; exact Gs x v
      _ ≤ _ := by gcongr
  · calc _ ≤ C * (1 / (1 - r)) := by gcongr
      _ = C / (1 - r) := by ring
      _ ≤ _ := C2

/-- **The probability of leaving the region** where the curvature bounds hold, if it contains the ball of radius `r` around the mode. -/
theorem leaves (cs' : Continuous s) (m1 : 0 < m) (mM : m ≤ M) (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (mz : ∑ i, w i • ζ i = 0)
    (hN : 2 ≤ Fintype.card J) (hν : ∀ b, ν.real {b} = CutSharp.pp (pr w) b) (h0 : 0 < h) (γ0 : 0 < γ)
    (geo : 25 * (h ^ 2 * M) ≤ (1 - exp (-γ * h)) ^ 2) {S2 z V : ℝ} (hS : ∀ e, ⟪Cv w ζ e, e⟫ ≤ S2 * ‖e‖ ^ 2)
    (hz : z = min (h ^ 2 * S2 / (2 * Fintype.card J)) (3 / 2)) (S0 : 0 ≤ S2) (hV : V = (∑ i, w i * ‖ζ i‖ ^ 2) / (2 * Fintype.card J))
    {A : Set E} (mA : MeasurableSet A) (lo : ∀ y ∈ A, m * ‖y - x₀‖ ^ 2 ≤ -⟪y - x₀, s y⟫) (hi : ∀ y ∈ A, ‖s y‖ ^ 2 ≤ M * -⟪y - x₀, s y⟫)
    {r : ℝ} (r0 : 0 < r) (hr : ∀ y ∉ A, r ≤ ‖y - x₀‖) (x v : E) (n : ℕ) :
    (seqL (ν.prod (stdGaussian E))).real {ω | ∃ k < n, mids (J := J) s (fun i _ => ζ i) h γ (x, v) ω k ∉ A} ≤
      (start h γ z x₀ x v + n * (h ^ 2 * (11 * Module.finrank ℝ E + 72 * h ^ 2 * V / (1 - exp (-γ * h))))) /
        (3 / 4 * (1 - exp (-γ * h)) * r ^ 2) := by
  have c1 : 0 < 1 - exp (-γ * h) := by have := (ca_lt γ0 h0).2; unfold ca at this; linarith
  obtain ⟨G, q, cG, G0, q0, q1, Gp, Gs, mS, C, C0, C1, -, dr⟩ := drift_set (x₀ := x₀) (s := s) (ν := ν) cs' m1 mM w0 w1 mz hN hν h0 γ0 geo hS hz S0 hV
  have ρ0 : 0 < rho h γ m z := (rho_le γ0 h0 m1 (by rw [hz]; exact le_min (by positivity) (by norm_num))).1
  have k := exits (N := ν.prod (stdGaussian E)) mS (A := {q | mid h q ∈ A}) ((mid_cont h).measurable mA) (f := fun q => ENNReal.ofReal (G q))
    cG.measurable.ennreal_ofReal (C := ENNReal.ofReal C) (R := ENNReal.ofReal (3 / 4 * (1 - exp (-γ * h)) * r ^ 2)) (fun q hq => ?_)
    (fun q hq => ?_) n (x, v)
  rotate_left
  · refine (dr q (lo _ hq) (hi _ hq)).trans ?_
    rw [← ENNReal.ofReal_add (G0 q) C0]
    refine ENNReal.ofReal_le_ofReal (add_le_add ?_ le_rfl)
    have := G0 q; nlinarith
  · refine ENNReal.ofReal_le_ofReal (le_trans ?_ (Gp q))
    have := hr _ hq
    gcongr
  rw [le_div_iff₀ (by positivity), mul_comm]
  have fin : seqL (ν.prod (stdGaussian E)) {ω | ∃ k < n, run (step (J := J) s (fun i _ => ζ i) h γ) (x, v) ω k ∉ {q | mid h q ∈ A}} ≠ ⊤ :=
    measure_ne_top _ _
  rw [← ENNReal.ofReal_toReal fin, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n),
    ← ENNReal.ofReal_add (G0 _) (mul_nonneg (Nat.cast_nonneg n) C0), ENNReal.ofReal_le_ofReal_iff (add_nonneg (G0 _) (mul_nonneg (Nat.cast_nonneg n) C0))] at k
  refine le_trans k (add_le_add (Gs x v) ?_)
  gcongr

end additive

section energy

variable {U : E → ℝ} {M N₂ : ℝ}

/-- **The pairs of consecutive midpoints** that the energy bound needs: the potential at the second point stays below the quadratic model of
curvature `M` at the first, and the score and the noise at the first point are bounded. -/
def Good (U : E → ℝ) (s : E → E) (w : ι → ℝ) (ξ : ι → E → E) (B M N₂ : ℝ) : Set (E × E) :=
  {p | U p.2 ≤ U p.1 - ⟪s p.1, p.2 - p.1⟫ + M / 2 * ‖p.2 - p.1‖ ^ 2 ∧ ‖s p.1‖ ^ 2 ≤ 2 * M * U p.1 ∧ (∑ i, w i * ‖ξ i p.1‖ ^ 2) / B ≤ N₂}

omit [FiniteDimensional ℝ E] in
theorem good_meas [SecondCountableTopology E] (cU : Continuous U) (cs' : Continuous s) (cξ : ∀ i, Continuous (ξ i)) (B : ℝ) :
    MeasurableSet (Good U s w ξ B M N₂) := by
  have a : IsClosed (Good U s w ξ B M N₂) := by
    refine IsClosed.and (isClosed_le (by fun_prop) (by fun_prop)) (IsClosed.and (isClosed_le (by fun_prop) (by fun_prop)) (isClosed_le ?_ continuous_const))
    exact (continuous_finsetSum _ fun i _ => continuous_const.mul (((cξ i).comp continuous_fst).norm.pow 2)).div_const _
  exact a.measurableSet

/-- **As long as the curvature between consecutive midpoints is at most `M`, the energy grows at most linearly.** The potential `U ≥ 0` need
not be convex, and the errors may depend on the position. -/
theorem energy_path (cU : Continuous U) (U0 : ∀ x, 0 ≤ U x) (cs' : Continuous s) (cξ : ∀ i, Continuous (ξ i)) (w0 : ∀ i, 0 ≤ w i)
    (w1 : ∑ i, w i = 1) (mz : ∀ x, ∑ i, w i • ξ i x = 0) (hN : 2 ≤ Fintype.card J) (hν : ∀ b, ν.real {b} = CutSharp.pp (pr w) b) (h0 : 0 < h)
    (γ0 : 0 < γ) (M0 : 0 < M) (hM : M * h ^ 2 ≤ 1 - exp (-γ * h)) (z : E × E) (n : ℕ) :
    ∫⁻ ω in {ω | ∀ k < n, (mids (J := J) s ξ h γ z ω k, mids (J := J) s ξ h γ z ω (k + 1)) ∈ Good U s w ξ (2 * Fintype.card J) M N₂},
        ENNReal.ofReal (U (mids (J := J) s ξ h γ z ω n) + 1 / 4 * ‖(run (step (J := J) s ξ h γ) z ω n).2‖ ^ 2) ∂seqL (ν.prod (stdGaussian E)) ≤
      ENNReal.ofReal (U (mid h z) + 5 / 8 * ‖z.2‖ ^ 2 +
        n * (3 / 4 * (1 - exp (-γ * h) ^ 2) * Module.finrank ℝ E + (1 / 2 + 1 / (1 - exp (-γ * h))) * (h ^ 2 * |N₂|))) := by
  obtain ⟨c0, c1⟩ := ca_lt γ0 h0
  obtain ⟨k0, k1⟩ := kc_bd c0.le c1.le
  have k2 : 1 / 4 ≤ kc (ca γ h) := by
    have : 0 ≤ 1 - ca γ h ^ 2 := by nlinarith
    unfold kc; nlinarith [mul_nonneg c0.le this]
  have cK : ∀ b, Continuous (Kb (J := J) ξ h b) := fun b =>
    Kx_cont (halves (J := J) w0 w1 mz hN) (by norm_num) (fun a => Rb_cont cξ a) h b
  have cn : ∀ b, Continuous (nb (J := J) ξ b) := fun b => ((av_cont cξ b.1).add (av_cont cξ b.2)).const_smul (1 / 2 : ℝ)
  have hK : ∀ b x v, ‖Kb (J := J) ξ h b x v‖ ≤ ‖v‖ := fun b x v =>
    norm_Ks_le ((half_scale (halves (J := J) w0 w1 mz hN x) h).pair (ω := 3 / 2) (by norm_num)) (by norm_num) b v
  have eS : step (J := J) s ξ h γ = Fs s (nb ξ) (Kb ξ h) h (ca γ h) (cs γ h) := step_eq hN s ξ h γ
  have mS : Measurable (step (J := J) s ξ h γ) := by rw [eS]; exact Fs_meas cs' cn cK
  let G := Good U s w ξ (2 * Fintype.card J) M N₂
  have mG : MeasurableSet G := good_meas cU cs' cξ _
  let A' : Set ((E × E) × (E × E)) := {p | (mid h p.1, mid h p.2) ∈ G}
  have mA' : MeasurableSet A' :=
    (((mid_cont h).measurable.comp measurable_fst).prodMk ((mid_cont h).measurable.comp measurable_snd)) mG
  have cE : Continuous (En U (kc (ca γ h)) h) := by
    unfold En; exact (cU.comp (mid_cont h)).add (continuous_const.mul (continuous_snd.norm.pow 2))
  have mE : Measurable fun q => ENNReal.ofReal (En U (kc (ca γ h)) h q) := cE.measurable.ennreal_ofReal
  have E0 : ∀ q, 0 ≤ En U (kc (ca γ h)) h q := fun q => add_nonneg (U0 _) (mul_nonneg k0.le (sq_nonneg _))
  obtain ⟨C, hC⟩ : ∃ C, C = 3 / 4 * (1 - ca γ h ^ 2) * Module.finrank ℝ E + (1 / 2 + 1 / (1 - ca γ h)) * (h ^ 2 * |N₂|) := ⟨_, rfl⟩
  have C0 : 0 ≤ C := by
    have a1 : 0 ≤ 1 - ca γ h ^ 2 := by nlinarith
    have a2 : 0 < 1 - ca γ h := by linarith
    rw [hC]; positivity
  have k := kept (N := ν.prod (stdGaussian E)) mS mA' mE (ρ := 1) (C := ENNReal.ofReal C) (fun q => ?_) n z
  swap
  · by_cases hq : ‖s (mid h q)‖ ^ 2 ≤ 2 * M * U (mid h q) ∧ (∑ i, w i * ‖ξ i (mid h q)‖ ^ 2) / (2 * Fintype.card J) ≤ N₂
    · have pt : ∀ o, A'.indicator (fun p => ENNReal.ofReal (En U (kc (ca γ h)) h p.2)) (q, step (J := J) s ξ h γ (q, o)) ≤
          ENNReal.ofReal (model (U (mid h q)) M (mid h q) (s (mid h q)) (mid h (step (J := J) s ξ h γ (q, o))) +
            kc (ca γ h) * ‖(step (J := J) s ξ h γ (q, o)).2‖ ^ 2) := fun o => by
        by_cases ho : (q, step (J := J) s ξ h γ (q, o)) ∈ A'
        · rw [Set.indicator_of_mem ho]
          exact ENNReal.ofReal_le_ofReal (add_le_add ho.1 le_rfl)
        · rw [Set.indicator_of_notMem ho]; exact bot_le
      refine (lintegral_mono pt).trans ?_
      have cm : Continuous fun y : E × E => model (U (mid h q)) M (mid h q) (s (mid h q)) (mid h y) + kc (ca γ h) * ‖y.2‖ ^ 2 := by
        unfold model; have := mid_cont (E := E) h; fun_prop
      rw [eS, ← RandomStep.lint_rk (Fs_meas cs' cn cK) cm.measurable.ennreal_ofReal, lint_F cs' cn cK cm.measurable.ennreal_ofReal]
      have t := energy_at (c := ca γ h) (σ := cs γ h) (h := h) (fun b => (measureReal_nonneg : 0 ≤ ν.real {b})) (weights ν) (a := U (mid h q)) (N₂ := |N₂|)
        M0 hM c0.le c1 (cs_sq γ0 h0.le) (y := mid h q) (v := q.2) (g := s (mid h q)) hq.1 (x := fun b => Kb (J := J) ξ h b (mid h q) q.2)
        (w := fun b => nb (J := J) ξ b (mid h q)) (fun b => hK b _ _) (by simp only [hν]; rw [nb_sq w0 w1 mz hN]; exact hq.2.trans (le_abs_self _))
      refine le_trans (sum_le_sum fun b _ => ?_) (t.trans ?_)
      · rw [ofReal_measureReal]
        refine mul_le_mul' le_rfl (lintegral_mono fun ζ => ENNReal.ofReal_le_ofReal (le_of_eq ?_))
        rw [Fs_mid, Fs_vel]
        have ev : vk s (nb ξ) (Kb ξ h) h b (mid h q) q.2 = Kb (J := J) ξ h b (mid h q) q.2 + h • nb ξ b (mid h q) + h • s (mid h q) := by
          simp only [vk]; module
        rw [ev]
      · rw [one_mul, ← ENNReal.ofReal_add (E0 q) C0, hC]
        exact le_rfl
    · have : ∀ o, A'.indicator (fun p => ENNReal.ofReal (En U (kc (ca γ h)) h p.2)) (q, step (J := J) s ξ h γ (q, o)) = 0 := fun o =>
        Set.indicator_of_notMem (show (q, step (J := J) s ξ h γ (q, o)) ∉ A' from fun k => hq (show _ ∈ G from k).2) _
      simp only [this, lintegral_zero]; exact bot_le
  refine le_trans (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ?_) (k.trans ?_)
  · unfold En mids
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right k2 (sq_nonneg _))
  · simp only [one_pow, one_mul, sum_const, card_range, nsmul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul C0, ← ENNReal.ofReal_add (E0 z) (mul_nonneg C0 (Nat.cast_nonneg n))]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : exp (-γ * h) = ca γ h := rfl
    rw [e1, ← hC, mul_comm C]
    unfold En
    have := mul_le_mul_of_nonneg_right k1 (sq_nonneg ‖z.2‖)
    linarith

end energy

end RTS.RateVisited
