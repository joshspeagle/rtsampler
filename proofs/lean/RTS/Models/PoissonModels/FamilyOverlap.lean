import RTS.Models.PoissonModels.FamilyFosterDrift

/-!
# Overlap of the laws after unit time, uniform over a family (second part of `MdlDec`)

`exit`: the energy stays below the level `l` for `n` steps, except with probability `(exp (θ V z) + K) / exp (θ l)`.
`lower`: if a function `0 ≤ u ≤ 1` has mean at least `1/2` after `n` steps from `z`, then its mean from the start `z + w` is at least
`exp (-C²) / 16`, where `C √h` bounds the shifts of the noise at states with energy at most `l`. The change of noise
(`KineticChain.integral_moved`) holds for every continuous force. Only its density has to be bounded from below, and only on the event
that the path from `z` keeps its energy below `l`. So local bounds of the force are enough.
`overlap`: from two starts with energy at most `R` the laws after `n` steps of size `1/n` overlap. The constant depends on the family,
on `γ` and on `R`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal

namespace RTS.MdlDecOver

open ShiftedNoise KineticChain Schedules MdlDefs MdlDecFoster ChainBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The largest energy before step `m` (at least `0`). -/
noncomputable def top (s : E → E) (γ h : ℝ) (V : E × E → ℝ) (z : E × E) : ℕ → (ℕ → E) → ℝ
  | 0, _ => 0
  | m + 1, o => max (top s γ h V z m o) (V (pth s γ h z m o))

variable {s : E → E} {γ : ℝ} {V : E × E → ℝ} {θ κ K : ℝ} {n₀ : ℕ}

theorem le_top {h : ℝ} (z : E × E) (o : ℕ → E) {j m : ℕ} (hj : j < m) : V (pth s γ h z j o) ≤ top s γ h V z m o := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
    · exact (ih h).trans (le_max_left _ _)
    · exact le_max_right _ _

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem measurable_top (cs : Continuous s) (cV : Continuous V) (h : ℝ) (z : E × E) (m : ℕ) :
    Measurable[past E m] (top s γ h V z m) ∧ Measurable[past E m] (top s γ h V z (m + 1)) := by
  have step : ∀ m, Measurable[past E m] (top s γ h V z m) → Measurable[past E m] (top s γ h V z (m + 1)) := fun m hm => by
    have g : Measurable fun p : ℝ × (E × E) => max p.1 (V p.2) := measurable_fst.max (cV.measurable.comp measurable_snd)
    exact g.comp (hm.prodMk (measurable_pth cs z m))
  have all : ∀ m, Measurable[past E m] (top s γ h V z m) := fun m => by
    induction m with
    | zero => exact measurable_const
    | succ m ih => exact (step m ih).mono (past_mono m.le_succ) le_rfl
  exact ⟨all m, step m (all m)⟩

/-- The weight stopped at the level `l` grows on average by at most `K / n` in one step. -/
theorem stopped (F : Foster s γ V θ κ K n₀) {n : ℕ} (hn : n₀ ≤ n) (z : E × E) (l : ℝ) (m : ℕ) :
    ∫⁻ o, (if top s γ (1 / n) V z m o ≤ l then ENNReal.ofReal (exp (θ * V (pth s γ (1 / n) z m o)))
      else ENNReal.ofReal (exp (θ * l))) ∂PN E ≤ ENNReal.ofReal (exp (θ * V z) + m * (K / n)) := by
  have n0 := F.pos hn
  obtain ⟨q0, q1⟩ := F.rate hn
  have Kn : 0 ≤ K / n := div_nonneg F.K0 n0.le
  have θ0 := F.θ0
  have mV := F.cV.measurable
  have ms := (continuous_stp (γ := γ) (h := 1 / n) F.cs).measurable
  induction m with
  | zero =>
    have e : ∀ o : ℕ → E, (if top s γ (1 / n) V z 0 o ≤ l then ENNReal.ofReal (exp (θ * V (pth s γ (1 / n) z 0 o)))
        else ENNReal.ofReal (exp (θ * l))) ≤ ENNReal.ofReal (exp (θ * V z)) := fun o => by
      split_ifs with h
      · exact le_rfl
      · refine ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ θ0.le))
        have : ¬ (0 : ℝ) ≤ l := h
        linarith [F.V0 z]
    exact (lintegral_mono e).trans (by simp)
  | succ m ih =>
    have mf : Measurable fun p : (ℝ × (E × E)) × E => if p.1.1 ≤ l then ENNReal.ofReal (exp (θ * V (stp s γ (1 / n) p.1.2 p.2)))
        else ENNReal.ofReal (exp (θ * l)) := by
      refine Measurable.ite (measurableSet_le (measurable_fst.comp measurable_fst) measurable_const) ?_ measurable_const
      exact ((mV.comp (ms.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).const_mul θ).exp.ennreal_ofReal
    have key := lintegral_next ((measurable_top (γ := γ) F.cs F.cV (1 / n) z m).2.prodMk
      (measurable_pth (γ := γ) (h := 1 / n) F.cs z m)) mf
    simp only at key
    have mm := F.measurable_pth' n z m
    have mt := (measurable_top (γ := γ) F.cs F.cV (1 / n) z m).1.mono (past_le m) le_rfl
    calc _ = _ := key
      _ ≤ ∫⁻ o, ((if top s γ (1 / n) V z m o ≤ l then ENNReal.ofReal (exp (θ * V (pth s γ (1 / n) z m o)))
          else ENNReal.ofReal (exp (θ * l))) + ENNReal.ofReal (K / n)) ∂PN E := by
          refine lintegral_mono fun o => ?_
          by_cases h1 : top s γ (1 / n) V z m o ≤ l
          · by_cases h2 : V (pth s γ (1 / n) z m o) ≤ l
            · have h3 : top s γ (1 / n) V z (m + 1) o ≤ l := max_le h1 h2
              simp only [h1, h3, ite_true]
              refine (F.drift n hn _).trans ?_
              rw [← ENNReal.ofReal_add (exp_pos _).le Kn]
              refine ENNReal.ofReal_le_ofReal (add_le_add ?_ le_rfl)
              exact mul_le_of_le_one_left (exp_pos _).le q1
            · have h3 : ¬ top s γ (1 / n) V z (m + 1) o ≤ l := fun h => h2 ((le_max_right _ _).trans h)
              simp only [h1, h3, ite_true, ite_false, lintegral_const, measure_univ, mul_one]
              refine le_add_of_le_of_nonneg (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr
                (mul_le_mul_of_nonneg_left (not_le.mp h2).le θ0.le))) zero_le
          · have h3 : ¬ top s γ (1 / n) V z (m + 1) o ≤ l := fun h => h1 ((le_max_left _ _).trans h)
            simp only [h1, h3, ite_false, lintegral_const, measure_univ, mul_one]
            exact le_add_of_nonneg_right zero_le
      _ = ∫⁻ o, (if top s γ (1 / n) V z m o ≤ l then ENNReal.ofReal (exp (θ * V (pth s γ (1 / n) z m o)))
          else ENNReal.ofReal (exp (θ * l))) ∂PN E + ENNReal.ofReal (K / n) := by
          rw [lintegral_add_right _ measurable_const]; simp
      _ ≤ ENNReal.ofReal (exp (θ * V z) + m * (K / n)) + ENNReal.ofReal (K / n) := by gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_add (by positivity) Kn]; congr 1; push_cast; ring

/-- **Exit probability.** The energy exceeds the level `l` within unit time with probability at most `(exp (θ V z) + K) / exp (θ l)`. -/
theorem exit (F : Foster s γ V θ κ K n₀) {n : ℕ} (hn : n₀ ≤ n) (z : E × E) (l : ℝ) :
    (PN E).real {o | l < top s γ (1 / n) V z n o} ≤ (exp (θ * V z) + K) / exp (θ * l) := by
  have n0 := F.pos hn
  have mt := (measurable_top (γ := γ) F.cs F.cV (1 / n) z n).1.mono (past_le n) le_rfl
  have p : 0 ≤ exp (θ * V z) + K := add_nonneg (exp_pos _).le F.K0
  have h := stopped F hn z l n
  rw [mul_div_cancel₀ _ n0.ne'] at h
  have ms : MeasurableSet {o | l < top s γ (1 / n) V z n o} := measurableSet_lt measurable_const mt
  have b : ENNReal.ofReal (exp (θ * l)) * PN E {o | l < top s γ (1 / n) V z n o} ≤ ENNReal.ofReal (exp (θ * V z) + K) := by
    refine le_trans ?_ h
    rw [← setLIntegral_const, ← lintegral_indicator ms]
    refine lintegral_mono fun o => ?_
    by_cases ho : l < top s γ (1 / n) V z n o
    · rw [Set.indicator_of_mem (show o ∈ {o | l < top s γ (1 / n) V z n o} from ho), ite_eq_right (not_le.mpr ho)]
    · rw [Set.indicator_of_notMem (show o ∉ {o | l < top s γ (1 / n) V z n o} from ho)]; exact zero_le
  rw [le_div_iff₀ (exp_pos _), mul_comm]
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top b
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (exp_pos _).le, ENNReal.toReal_ofReal p] at this

/-- **A lower bound for the mean from a moved start.** The shifts of the noise are bounded only at states with energy at most `l`. -/
theorem lower (F : Foster s γ V θ κ K n₀) (hγ : 0 < γ) {n : ℕ} (hn : n₀ ≤ n) (z w : E × E) {l C : ℝ} (C0 : 0 ≤ C)
    (hC : ∀ j < n, ∀ x : E × E, V x ≤ l → ‖eta s γ (1 / n) (ma n) (mc n) j x.1 w‖ ≤ C * √(1 / n))
    (he : (exp (θ * V z) + K) / exp (θ * l) ≤ 1 / 4) {u : E × E → ℝ} (mu : Measurable u) (u0 : ∀ z, 0 ≤ u z)
    (u1 : ∀ z, u z ≤ 1) (hu : 1 / 2 ≤ Ex s γ n u n z) : exp (-C ^ 2) / 16 ≤ Ex s γ n u n (z + w) := by
  have cs := F.cs
  have n2 : 2 ≤ n := F.n2.trans hn
  have n0 := F.pos hn
  have h0 : 0 < 1 / (n : ℝ) := by positivity
  have hG := merge_good (E := E) n2
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = fun o => exp (Lam s γ (1 / n) (ma n) (mc n) z w n o) := ⟨_, rfl⟩
  have mL : Measurable Λ := by rw [hΛ]; exact ((measurable_Lam cs z w n).mono (past_le n) le_rfl).exp
  have Λ0 : ∀ o, 0 ≤ Λ o := fun o => by rw [hΛ]; exact (exp_pos _).le
  -- the density is integrable, and it gives the mean from the moved start
  have iL : Integrable Λ (PN E) := by
    refine ⟨mL.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (.of_forall Λ0)).mpr ?_⟩
    have := lintegral_moved (s := s) h0 hγ cs hG.sched z w n (f := fun _ => (1 : ℝ≥0∞)) measurable_const
    simp only [lintegral_const, measure_univ, mul_one] at this
    rw [hΛ, ← this]; exact ENNReal.one_lt_top
  have mp := F.measurable_pth' n z n
  have mX := mu.comp mp
  have e : Ex s γ n u n (z + w) = ∫ o, Λ o * u (pth s γ (1 / n) z n o) ∂PN E := by
    rw [Ex, integral_moved (s := s) h0 hγ cs hG.sched z w n mu, hΛ]
    have me := merge_end n2 w
    have z0 : ((0 : E), (0 : E)) = 0 := rfl
    simp only [me.1, me.2, z0, add_zero]
  have iX : Integrable (fun o => u (pth s γ (1 / n) z n o)) (PN E) :=
    (integrable_const (1 : ℝ)).mono' mX.aestronglyMeasurable (.of_forall fun o => by
      rw [Real.norm_eq_abs, abs_of_nonneg (u0 _)]; exact u1 _)
  have iLX : Integrable (fun o => Λ o * u (pth s γ (1 / n) z n o)) (PN E) :=
    iL.mono (mL.mul mX).aestronglyMeasurable (.of_forall fun o => by
      rw [norm_mul]; refine mul_le_of_le_one_right (norm_nonneg _) ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (u0 _)]; exact u1 _)
  -- shifts that are bounded everywhere
  let b : ℕ → E × E → E := fun j x => if V x ≤ l then eta s γ (1 / n) (ma n) (mc n) j x.1 w else 0
  have mb : ∀ j, Measurable (b j) := fun j => Measurable.ite (measurableSet_le F.cV.measurable measurable_const)
    ((continuous_eta cs j w).comp continuous_fst).measurable measurable_const
  have bb : ∀ j < n, ∀ x, ‖b j x‖ ≤ C * √(1 / n) := fun j hj x => by
    by_cases h : V x ≤ l
    · simp only [b, h, ite_true]; exact hC j hj x h
    · simp only [b, h, ite_false, norm_zero]; positivity
  let M : (ℕ → E) → ℝ := fun o => ∑ j ∈ range n, ⟪o j, b j (pth s γ (1 / n) z j o)⟫
  have mM : Measurable M := Finset.measurable_fun_sum _ fun j _ =>
    (measurable_pi_apply j).inner ((mb j).comp (F.measurable_pth' n z j))
  have sq : (n : ℝ) * ((C * √(1 / n)) ^ 2 / 2) = C ^ 2 / 2 := by
    rw [mul_pow, sq_sqrt h0.le]; field_simp
  have mart : ∫⁻ o, ENNReal.ofReal (exp (M o)) ∂PN E ≤ ENNReal.ofReal (exp (C ^ 2 / 2)) := by
    have := exp_martingale (E := E) (e := fun j o => b j (pth s γ (1 / n) z j o))
      (fun j => (mb j).comp (measurable_pth cs z j)) (c := C * √(1 / n)) n fun j hj o => bb j hj _
    rwa [sq] at this
  have iM : Integrable (fun o => exp (M o)) (PN E) := ⟨mM.exp.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (.of_forall fun o => (exp_pos _).le)).mpr (mart.trans_lt ENNReal.ofReal_lt_top)⟩
  have IM : ∫ o, exp (M o) ∂PN E ≤ exp (C ^ 2 / 2) := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun o => (exp_pos _).le) mM.exp.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (exp_pos _).le mart
  -- the density on the event that the energy stays below `l`
  have mt := (measurable_top (γ := γ) cs F.cV (1 / n) z n).1.mono (past_le n) le_rfl
  let B : Set (ℕ → E) := {o | l < top s γ (1 / n) V z n o}
  have mB : MeasurableSet B := measurableSet_lt measurable_const mt
  have hB : (PN E).real B ≤ 1 / 4 := (exit F hn z l).trans he
  have dens : ∀ o, o ∉ B → exp (-(C ^ 2 / 2)) * exp (-M o) ≤ Λ o := fun o ho => by
    have ho : top s γ (1 / n) V z n o ≤ l := not_lt.mp ho
    have eq : ∀ j ∈ range n, b j (pth s γ (1 / n) z j o) = eta s γ (1 / n) (ma n) (mc n) j (pth s γ (1 / n) z j o).1 w :=
      fun j hj => ite_eq_left ((le_top z o (mem_range.mp hj)).trans ho)
    rw [hΛ, ← exp_add]
    refine exp_le_exp.mpr ?_
    have a1 : Lam s γ (1 / n) (ma n) (mc n) z w n o =
        -M o - ∑ j ∈ range n, ‖b j (pth s γ (1 / n) z j o)‖ ^ 2 / 2 := by
      simp only [Lam, M]
      rw [← sum_neg_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun j hj => by rw [eq j hj]
    have a2 : ∑ j ∈ range n, ‖b j (pth s γ (1 / n) z j o)‖ ^ 2 / 2 ≤ C ^ 2 / 2 := by
      rw [← sq]
      refine (sum_le_card_nsmul _ _ ((C * √(1 / n)) ^ 2 / 2) fun j hj => ?_).trans (by simp)
      have := bb j (mem_range.mp hj) (pth s γ (1 / n) z j o)
      gcongr
    rw [a1]; linarith
  -- comparison in the mean
  obtain ⟨t, ht⟩ : ∃ t, t = exp (-(C ^ 2 / 2)) / 4 := ⟨_, rfl⟩
  have t0 : 0 < t := by rw [ht]; positivity
  have pt : ∀ o, exp (-(C ^ 2 / 2)) * (2 * t * (u (pth s γ (1 / n) z n o) - B.indicator (fun _ => (1 : ℝ)) o) -
      t ^ 2 * exp (M o)) ≤ Λ o * u (pth s γ (1 / n) z n o) := fun o => by
    have c0 := exp_pos (-(C ^ 2 / 2))
    have U0 := u0 (pth s γ (1 / n) z n o)
    have U1 := u1 (pth s γ (1 / n) z n o)
    have EM := exp_pos (M o)
    by_cases ho : o ∈ B
    · rw [Set.indicator_of_mem ho]
      refine le_trans (mul_nonpos_of_nonneg_of_nonpos c0.le ?_) (mul_nonneg (Λ0 o) U0)
      have : 2 * t * (u (pth s γ (1 / n) z n o) - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      have : 0 ≤ t ^ 2 * exp (M o) := by positivity
      linarith
    · rw [Set.indicator_of_notMem ho, sub_zero]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (dens o ho) U0)
      rw [mul_assoc (exp (-(C ^ 2 / 2))) (exp (-M o))]
      refine mul_le_mul_of_nonneg_left ?_ c0.le
      have inv : exp (-M o) * exp (M o) = 1 := by rw [← exp_add]; simp
      have a : 2 * t - t ^ 2 * exp (M o) ≤ exp (-M o) := by
        have : 0 ≤ exp (-M o) * (1 - t * exp (M o)) ^ 2 := mul_nonneg (exp_pos _).le (sq_nonneg _)
        have e : exp (-M o) * (1 - t * exp (M o)) ^ 2 = exp (-M o) - (2 * t - t ^ 2 * exp (M o)) * (exp (-M o) * exp (M o)) := by ring
        rw [e, inv] at this; linarith
      calc _ ≤ 2 * t * u (pth s γ (1 / n) z n o) - t ^ 2 * exp (M o) * u (pth s γ (1 / n) z n o) := by
            have := mul_le_of_le_one_right (by positivity : 0 ≤ t ^ 2 * exp (M o)) U1
            linarith
        _ = (2 * t - t ^ 2 * exp (M o)) * u (pth s γ (1 / n) z n o) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right a U0
  have iB : Integrable (B.indicator fun _ => (1 : ℝ)) (PN E) := (integrable_const _).indicator mB
  have i1 : Integrable (fun o => 2 * t * (u (pth s γ (1 / n) z n o) - B.indicator (fun _ => (1 : ℝ)) o)) (PN E) :=
    (iX.sub iB).const_mul _
  have i2 : Integrable (fun o => t ^ 2 * exp (M o)) (PN E) := iM.const_mul _
  have I := integral_mono ((i1.sub i2).const_mul (exp (-(C ^ 2 / 2)))) iLX pt
  rw [← e, integral_const_mul] at I
  simp only [Pi.sub_apply] at I
  rw [integral_sub i1 i2, integral_const_mul, integral_const_mul, integral_sub iX iB, integral_indicator_const _ mB] at I
  refine le_trans ?_ I
  have hu' : 1 / 2 ≤ ∫ o, u (pth s γ (1 / n) z n o) ∂PN E := hu
  have c1 : exp (-(C ^ 2 / 2)) * exp (C ^ 2 / 2) = 1 := by rw [← exp_add]; simp
  have c2 : exp (-C ^ 2) = exp (-(C ^ 2 / 2)) * exp (-(C ^ 2 / 2)) := by rw [← exp_add]; congr 1; ring
  have p0 := exp_pos (-(C ^ 2 / 2))
  have k1 : 2 * t * (1 / 4) ≤ 2 * t * (∫ o, u (pth s γ (1 / n) z n o) ∂PN E - (PN E).real B • (1 : ℝ)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [smul_eq_mul, mul_one]; linarith
  have k2 : t ^ 2 * ∫ o, exp (M o) ∂PN E ≤ t ^ 2 * exp (C ^ 2 / 2) := mul_le_mul_of_nonneg_left IM (sq_nonneg t)
  have k3 : t ^ 2 * exp (C ^ 2 / 2) = t / 4 := by
    calc _ = t * ((exp (-(C ^ 2 / 2)) * exp (C ^ 2 / 2)) / 4) := by rw [ht]; ring
      _ = _ := by rw [c1]; ring
  calc exp (-C ^ 2) / 16 = exp (-(C ^ 2 / 2)) * (t / 4) := by rw [c2, ht]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) p0.le

/-! ### Constants from the family -/

/-- On a ball the force is Lipschitz, with a constant from the family. -/
theorem lip {c : Con} (h : Mem c γ s V) {R : ℝ} {x y : E} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖s y - s x‖ ≤ |c.S 1 1| * exp (c.b R) * ‖y - x‖ := by
  obtain ⟨S', hS⟩ := h.force
  refine (convex_closedBall (0 : E) R).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := s)
    (fun x _ => hS.smooth.differentiable (by simp) x) (fun x hx => ?_) (mem_closedBall_zero_iff.mpr hx)
    (mem_closedBall_zero_iff.mpr hy)
  have hx := mem_closedBall_zero_iff.mp hx
  have R0 : 0 ≤ R := (norm_nonneg x).trans hx
  have n : ‖((x, 0) : E × E)‖ ≤ R := max_le hx (by simpa using R0)
  rw [← norm_iteratedFDeriv_one]
  refine (h.slow 1 1 one_pos (x, 0)).trans ?_
  rw [one_mul]
  exact mul_le_mul (le_abs_self _) (exp_le_exp.mpr (h.low R (x, 0) n)) (exp_pos _).le (abs_nonneg _)

/-- The constant for the shifts of the noise at states with energy at most `l`, for a schedule with the bound `M` and a start moved by at
most `R`. -/
noncomputable def Cs (c : Con) (γ M l R : ℝ) : ℝ :=
  (√(2 * γ))⁻¹ * (M * (1 + γ + |c.S 1 1| * exp (c.b (c.r l + M * R))) * R)

theorem eta_le {c : Con} (h : Mem c γ s V) (hγ : 0 < γ) {n : ℕ} {d M : ℝ} (d0 : 0 < d) (M0 : 0 ≤ M)
    {a c' : ℕ → (E × E) →L[ℝ] E} (hG : Good n d M a c') {R l : ℝ} {w : E × E} (hw : ‖w‖ ≤ R) {j : ℕ} (hj : j < n)
    {x : E × E} (hx : V x ≤ l) : ‖eta s γ d a c' j x.1 w‖ ≤ Cs c γ M l R * √d := by
  have w0 := norm_nonneg w
  have R0 : 0 ≤ R := w0.trans hw
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = |c.S 1 1| * exp (c.b (c.r l + M * R)) := ⟨_, rfl⟩
  have Λ0 : 0 ≤ Λ := by rw [hΛ]; positivity
  have MR : 0 ≤ M * R := mul_nonneg M0 R0
  have na : ‖a j w‖ ≤ M * R := ((a j).le_opNorm w).trans (mul_le_mul (hG.ha j hj.le) hw w0 M0)
  have nc : ‖c' j w‖ ≤ M * R := ((c' j).le_opNorm w).trans (mul_le_mul (hG.hc j hj.le) hw w0 M0)
  have nd : ‖c' (j + 1) w - c' j w‖ ≤ M * d * R :=
    ((c' (j + 1) - c' j).le_opNorm w).trans (mul_le_mul (hG.hd j hj) hw w0 (by positivity))
  have x1 : ‖x.1‖ ≤ c.r l := (norm_fst_le x).trans (h.high l x hx)
  have ns : ‖s (x.1 + a j w) - s x.1‖ ≤ Λ * (M * R) := by
    have := lip h (R := c.r l + M * R) (x := x.1) (y := x.1 + a j w) (by linarith) ((norm_add_le _ _).trans (by linarith))
    rw [add_sub_cancel_left, ← hΛ] at this
    exact this.trans (mul_le_mul_of_nonneg_left na Λ0)
  have e : c' (j + 1) w - (1 - γ * d) • c' j w - d • (s (x.1 + a j w) - s x.1) =
      (c' (j + 1) w - c' j w) + (γ * d) • c' j w - d • (s (x.1 + a j w) - s x.1) := by module
  have total : ‖c' (j + 1) w - (1 - γ * d) • c' j w - d • (s (x.1 + a j w) - s x.1)‖ ≤
      d * (M * (1 + γ + Λ) * R) := by
    rw [e]
    refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos d0, abs_of_pos (by positivity : 0 < γ * d)]
    have a1 := mul_le_mul_of_nonneg_left nc (by positivity : 0 ≤ γ * d)
    have a2 := mul_le_mul_of_nonneg_left ns d0.le
    linarith
  have sq : (√(2 * γ * d))⁻¹ * d = (√(2 * γ))⁻¹ * √d := by
    rw [sqrt_mul (by positivity), mul_inv, mul_assoc]
    congr 1
    rw [inv_mul_eq_div, div_eq_iff (sqrt_pos.mpr d0).ne', mul_self_sqrt d0.le]
  rw [eta, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc _ ≤ (√(2 * γ * d))⁻¹ * (d * (M * (1 + γ + Λ) * R)) := mul_le_mul_of_nonneg_left total (by positivity)
    _ = ((√(2 * γ * d))⁻¹ * d) * (M * (1 + γ + Λ) * R) := by ring
    _ = _ := by rw [sq, Cs, ← hΛ]; ring

variable (E) in
/-- **Overlap, uniform over the family.** The laws after unit time from two starts with energy at most `R` have a common part. Its size
depends on the constants of the family, on `γ`, on the exponent `θ` and on `R`. -/
theorem overlap {c : Con} (hc : c.Ok) (hγ : 0 < γ) (h0 : 0 < θ) (h1 : θ ≤ c.θ₀) (R : ℝ) : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧
    ∀ (s : E → E) (V : E × E → ℝ), Mem c γ s V → ∀ n₀, Foster s γ V θ (c.κ θ) (c.K θ) n₀ → ∀ n ≥ n₀, ∀ z z' : E × E,
      V z ≤ R → V z' ≤ R → ∀ f : E × E → ℝ, Measurable f → (∀ z, |f z| ≤ 1) →
        |Ex s γ n f n z - Ex s γ n f n z'| ≤ 2 * (1 - ε) := by
  have K0 := hc.K0 θ h0 h1
  obtain ⟨P, hP⟩ : ∃ P, P = 4 * (exp (θ * R) + c.K θ) := ⟨_, rfl⟩
  have P0 : 0 < P := by rw [hP]; positivity
  obtain ⟨l, hl⟩ : ∃ l, l = log P / θ := ⟨_, rfl⟩
  have el : exp (θ * l) = P := by rw [hl, mul_div_cancel₀ _ h0.ne', exp_log P0]
  obtain ⟨C, hC⟩ : ∃ C, C = Cs c γ 14 l (2 * |c.r R|) := ⟨_, rfl⟩
  have C0 : 0 ≤ C := by rw [hC, Cs]; positivity
  have e1 : exp (-C ^ 2) ≤ 1 := exp_le_one_iff.mpr (by linarith [sq_nonneg C])
  refine ⟨exp (-C ^ 2) / 16, by positivity, by linarith, ?_⟩
  intro s V h n₀ F n hn
  have n2 : 2 ≤ n := F.n2.trans hn
  -- one side, for all functions
  have side : ∀ z z' : E × E, V z ≤ R → V z' ≤ R → ∀ f : E × E → ℝ, Measurable f → (∀ z, |f z| ≤ 1) →
      Ex s γ n f n z' - Ex s γ n f n z ≤ 2 * (1 - exp (-C ^ 2) / 16) := by
    intro z z' hz hz' f mf hf
    have nw : ‖z - z'‖ ≤ 2 * |c.r R| := (norm_sub_le _ _).trans (by
      linarith [h.high R z hz, h.high R z' hz', le_abs_self (c.r R)])
    have hi : ∀ z, Integrable (fun o => f (pth s γ (1 / n) z n o)) (PN E) := fun z =>
      (integrable_const (1 : ℝ)).mono' (mf.comp (F.measurable_pth' n z n)).aestronglyMeasurable (.of_forall fun o => hf _)
    have eu : ∀ z, Ex s γ n (fun z => (1 + f z) / 2) n z = (1 + Ex s γ n f n z) / 2 := fun z => by
      rw [Ex, integral_div, integral_add (integrable_const _) (hi z)]; simp [Ex]
    have ab : ∀ z, |Ex s γ n f n z| ≤ 1 := fun z =>
      (norm_integral_le_of_norm_le_const (μ := PN E) (f := fun o => f (pth s γ (1 / n) z n o)) (C := 1)
        (.of_forall fun o => hf _)).trans (by simp)
    have b1 := abs_le.mp (ab z)
    have b2 := abs_le.mp (ab z')
    by_cases hu : 1 / 2 ≤ Ex s γ n (fun z => (1 + f z) / 2) n z'
    · have he : (exp (θ * V z') + c.K θ) / exp (θ * l) ≤ 1 / 4 := by
        have : exp (θ * V z') ≤ exp (θ * R) := exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz' h0.le)
        rw [el, div_le_iff₀ P0, hP]; linarith
      have n0 : 0 < 1 / (n : ℝ) := by have := F.pos hn; positivity
      have := lower F hγ hn z' (z - z') C0 (fun j hj x hx => by
        rw [hC]; exact eta_le h hγ n0 (by norm_num) (merge_good n2) nw hj hx) he
        ((mf.const_add 1).div_const 2) (fun z => by linarith [(abs_le.mp (hf z)).1])
        (fun z => by linarith [(abs_le.mp (hf z)).2]) hu
      rw [add_sub_cancel, eu] at this
      linarith [b2.2]
    · rw [eu] at hu
      linarith [b1.1]
  intro z z' hz hz' f mf hf
  refine abs_le.mpr ⟨?_, side z' z hz' hz f mf hf⟩
  linarith [side z z' hz hz' f mf hf]

end RTS.MdlDecOver
