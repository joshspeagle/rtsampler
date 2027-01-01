import RTS.LargeData.AllTimes.LangevinCopiesContract
import RTS.LargeData.AllTimes.LongLangevinLyapunov
import RTS.LargeData.AllTimes.ShrinkingWhileSmall
/-!
# The reference chain forgets its start (paper: `thm:long-langevin`)

Two copies of the reference chain `refP` use the same random input. The target is strongly log-concave, and `ε` is the number of `LngDefs.Num`.

* `run_dst`: the squared distance of the two copies after `n` steps is at most `cF (1 - rt h)^n` times the one of the starts, for every step
  `h ≤ hr`.
* `stat_dst`: two independent states with the law `π ⊗ N(0, I)` have a mean squared distance of at most `cD · D`.
* `forget`: so a start with a density of at most `κ` is forgotten at the rate `rt`.
-/
open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal Nat

namespace RTS.LngFor
open Sampler GelScore GelRef GelPrRay LngDefs LngTwo LngRec
open GelRun (run_joint run_pres)
open CostSequential (draws)
open GrowRuns (run)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "dd" => (Module.finrank ℝ E : ℝ)

/-- The squared distance of two states of the reference chain, divided by the dimension. -/
noncomputable def dst (w w' : E × E) : ℝ := (‖w.1 - w'.1‖ ^ 2 + ‖w.2 - w'.2‖ ^ 2) / dd

/-- The factor between the quadratic form and the squared distance. -/
noncomputable def cF (k : LngDefs.Num) : ℝ := (k.b + 1) / (min k.b 1 / 8)

/-- The bound for the mean squared distance of two independent states. -/
noncomputable def cD (m M : ℝ) : ℝ := 16 * M / m ^ 2 + 16

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {s : E → E} {U : E → ℝ} {m M γ h c₁ c₂ : ℝ} {k : LngDefs.Num}

theorem dst_meas : Measurable fun q : (E × E) × (E × E) => dst q.1 q.2 := by unfold dst; fun_prop

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The coefficient of the quadratic form for two copies. -/
theorem nums (ok : k.Ok m M γ) (m0 : 0 < m) (M0 : 0 < M) (g0 : 0 < γ) : 0 < k.b ∧ k.ε ^ 2 ≤ k.b / 2 := by
  have e0 := ok.ε0
  constructor
  · rw [ok.hb]; positivity
  · rw [ok.hb]; nlinarith [mul_le_mul_of_nonneg_left ok.ε1 e0.le]

/-- The number `rt h` is a rate. -/
theorem rate_le (ok : k.Ok m M γ) (m0 : 0 < m) (mM : m ≤ M) (h0 : 0 < h) (hh : h ≤ hr m M γ k.ε) :
    0 < rt m M γ k.ε * h ∧ rt m M γ k.ε * h ≤ 1 := by
  obtain ⟨-, -, -, r1, t0, t1⟩ := consts m0 mM ok.ε0 ok.ε1
  exact ⟨by positivity, by nlinarith [hh.trans r1]⟩

/-- **Two copies of the reference chain** with the same random input come together at every start and for every input. -/
theorem run_dst (T : CTar U s m M) (g0 : 0 < γ) (ok : k.Ok m M γ) (h0 : 0 < h) (hh : h ≤ hr m M γ k.ε) (w w' : E × E) (ω : ℕ → E × E) (n : ℕ) :
    dst (run (refP s γ h c₁ c₂) w ω n) (run (refP s γ h c₁ c₂) w' ω n) ≤ cF k * (1 - rt m M γ k.ε * h) ^ n * dst w w' := by
  obtain ⟨-, r1⟩ := rate_le ok T.m0 T.mM h0 hh
  obtain ⟨b0, e2⟩ := nums ok T.m0 T.M0 g0
  have lo0 : 0 < min k.b 1 / 8 := div_pos (lt_min b0 one_pos) (by norm_num)
  have a : ∀ n, nf k.b k.ε ((run (refP s γ h c₁ c₂) w ω n).1 - (run (refP s γ h c₁ c₂) w' ω n).1)
      ((run (refP s γ h c₁ c₂) w ω n).2 - (run (refP s γ h c₁ c₂) w' ω n).2) ≤
        (1 - rt m M γ k.ε * h) ^ n * nf k.b k.ε (w.1 - w'.1) (w.2 - w'.2) := fun n => by
    induction n with
    | zero => rw [pow_zero, one_mul]; exact le_rfl
    | succ n ih =>
      refine (two_step T.toTar.fld T.conv ok.hb T.m0 T.mM ok.ε0 ok.ε1 ok.ref h0 hh _ _ (c₁ • (ω n).1 + c₂ • (ω n).2)).trans ?_
      rw [pow_succ']
      refine (mul_le_mul_of_nonneg_left ih (by linarith)).trans (le_of_eq ?_)
      ring
  have lower : ∀ X V : E, min k.b 1 / 8 * (‖X‖ ^ 2 + ‖V‖ ^ 2) ≤ nf k.b k.ε X V := fun X V => by
    have := LngForm.phi_ge b0 e2 le_rfl X V 0
    simp only [LngForm.phi, zero_div, zero_mul, add_zero] at this
    exact this
  have x := (lower _ _).trans ((a n).trans (mul_le_mul_of_nonneg_left (nf_le ok.ε0.le e2 (w.1 - w'.1) (w.2 - w'.2)) (pow_nonneg (by linarith) n)))
  have y : ‖(run (refP s γ h c₁ c₂) w ω n).1 - (run (refP s γ h c₁ c₂) w' ω n).1‖ ^ 2 +
      ‖(run (refP s γ h c₁ c₂) w ω n).2 - (run (refP s γ h c₁ c₂) w' ω n).2‖ ^ 2 ≤
        cF k * (1 - rt m M γ k.ε * h) ^ n * (‖w.1 - w'.1‖ ^ 2 + ‖w.2 - w'.2‖ ^ 2) := by
    have e : cF k * (1 - rt m M γ k.ε * h) ^ n * (‖w.1 - w'.1‖ ^ 2 + ‖w.2 - w'.2‖ ^ 2) =
        (1 - rt m M γ k.ε * h) ^ n * ((k.b + 1) * (‖w.1 - w'.1‖ ^ 2 + ‖w.2 - w'.2‖ ^ 2)) / (min k.b 1 / 8) := by rw [cF]; ring
    rw [e, le_div_iff₀ lo0]; linarith
  have D0 : (0 : ℝ) ≤ dd := Nat.cast_nonneg _
  calc _ ≤ cF k * (1 - rt m M γ k.ε * h) ^ n * (‖w.1 - w'.1‖ ^ 2 + ‖w.2 - w'.2‖ ^ 2) / dd := div_le_div_of_nonneg_right y D0
    _ = _ := by rw [dst]; ring

/-- The positions are at most as far apart as the scores, up to the factor `1/m`. -/
theorem far (T : CTar U s m M) (x y : E) : ‖x - y‖ ^ 2 ≤ 2 / m ^ 2 * (‖s x‖ ^ 2 + ‖s y‖ ^ 2) := by
  have m0 := T.m0
  have a := T.conv x y
  have b : ‖((M + m) / 2) • (x - y)‖ ≤ ‖s x - s y + ((M + m) / 2) • (x - y)‖ + ‖s x - s y‖ := by
    have := norm_sub_le (s x - s y + ((M + m) / 2) • (x - y)) (s x - s y)
    rwa [add_sub_cancel_left] at this
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by have := T.M0; positivity)] at b
  have c : m * ‖x - y‖ ≤ ‖s x‖ + ‖s y‖ := by linarith [norm_sub_le (s x) (s y)]
  have d : (m * ‖x - y‖) ^ 2 ≤ 2 * (‖s x‖ ^ 2 + ‖s y‖ ^ 2) := by
    refine (pow_le_pow_left₀ (by positivity) c 2).trans ?_
    nlinarith [sq_nonneg (‖s x‖ - ‖s y‖)]
  have e : 2 / m ^ 2 * (‖s x‖ ^ 2 + ‖s y‖ ^ 2) = 2 * (‖s x‖ ^ 2 + ‖s y‖ ^ 2) / m ^ 2 := by ring
  rw [e, le_div_iff₀ (by positivity)]
  calc _ = (m * ‖x - y‖) ^ 2 := by ring
    _ ≤ _ := d

/-- **Two independent stationary states** have a squared distance of the order of the dimension. -/
theorem stat_dst (T : CTar U s m M) (hD : 2 ≤ Module.finrank ℝ E) :
    ∫⁻ q, ENNReal.ofReal (dst q.1 q.2) ∂((law U).prod (stdGaussian E)).prod ((law U).prod (stdGaussian E)) ≤ ENNReal.ofReal (cD m M) := by
  haveI := T.prob
  have m0 := T.m0
  have M0 := T.M0
  have cs := T.cont
  have D0 : (0 : ℝ) < dd := by exact_mod_cast (by omega : 0 < Module.finrank ℝ E)
  obtain ⟨Pi, hPi⟩ : ∃ Pi, Pi = (law U).prod (stdGaussian E) := ⟨_, rfl⟩
  haveI : IsProbabilityMeasure Pi := by rw [hPi]; infer_instance
  obtain ⟨g, hg⟩ : ∃ g : E × E → ℝ, g = fun w => 2 / m ^ 2 * (‖s w.1‖ ^ 2 / dd) + 2 * (‖w.2‖ ^ 2 / dd) := ⟨_, rfl⟩
  have g0 : ∀ w, 0 ≤ g w := fun w => by rw [hg]; positivity
  have mg : Measurable g := by rw [hg]; fun_prop
  have a : ∀ q : (E × E) × (E × E), ENNReal.ofReal (dst q.1 q.2) ≤ ENNReal.ofReal (g q.1) + ENNReal.ofReal (g q.2) := fun q => by
    rw [← ENNReal.ofReal_add (g0 _) (g0 _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have x := far T q.1.1 q.2.1
    have y : ‖q.1.2 - q.2.2‖ ^ 2 ≤ 2 * (‖q.1.2‖ ^ 2 + ‖q.2.2‖ ^ 2) := by
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
      nlinarith [sq_nonneg (‖q.1.2‖ - ‖q.2.2‖)]
    calc dst q.1 q.2 ≤ (2 / m ^ 2 * (‖s q.1.1‖ ^ 2 + ‖s q.2.1‖ ^ 2) + 2 * (‖q.1.2‖ ^ 2 + ‖q.2.2‖ ^ 2)) / dd := by unfold dst; gcongr
      _ = _ := by rw [hg]; ring
  have one : ∫⁻ w, ENNReal.ofReal (g w) ∂Pi ≤ ENNReal.ofReal (8 * M / m ^ 2 + 8) := by
    have ms : Measurable fun x : E => ENNReal.ofReal (‖s x‖ ^ 2 / dd) := by fun_prop
    have mv : Measurable fun x : E => ENNReal.ofReal (‖x‖ ^ 2 / dd) := by fun_prop
    have e : ∀ w : E × E, ENNReal.ofReal (g w) = ENNReal.ofReal (2 / m ^ 2) * ENNReal.ofReal (‖s w.1‖ ^ 2 / dd) +
        ENNReal.ofReal 2 * ENNReal.ofReal (‖w.2‖ ^ 2 / dd) := fun w => by
      rw [hg, ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
    have n1 : Measurable fun w : E × E => ENNReal.ofReal (‖s w.1‖ ^ 2 / dd) := ms.comp measurable_fst
    have n2 : Measurable fun w : E × E => ENNReal.ofReal (‖w.2‖ ^ 2 / dd) := mv.comp measurable_snd
    simp only [e]
    rw [lintegral_add_left (n1.const_mul _), lintegral_const_mul _ n1, lintegral_const_mul _ n2, hPi]
    have p1 : ∫⁻ w : E × E, ENNReal.ofReal (‖s w.1‖ ^ 2 / dd) ∂(law U).prod (stdGaussian E) = ∫⁻ x, ENNReal.ofReal (‖s x‖ ^ 2 / dd) ∂law U :=
      measurePreserving_fst.lintegral_comp ms
    have p2 : ∫⁻ w : E × E, ENNReal.ofReal (‖w.2‖ ^ 2 / dd) ∂(law U).prod (stdGaussian E) = ∫⁻ x : E, ENNReal.ofReal (‖x‖ ^ 2 / dd) ∂stdGaussian E :=
      measurePreserving_snd.lintegral_comp mv
    have q1 := mom T.toTar hD 1
    have q2 := gauss_mom (E := E) hD 1
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, one_mul] at q1 q2
    rw [p1, p2]
    refine (add_le_add (mul_le_mul_right q1 _) (mul_le_mul_right q2 _)).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  have mG := mg.ennreal_ofReal
  rw [← hPi]
  refine (lintegral_mono a).trans ?_
  have f1 : ∫⁻ q : (E × E) × (E × E), ENNReal.ofReal (g q.1) ∂Pi.prod Pi = ∫⁻ w, ENNReal.ofReal (g w) ∂Pi := measurePreserving_fst.lintegral_comp mG
  have f2 : ∫⁻ q : (E × E) × (E × E), ENNReal.ofReal (g q.2) ∂Pi.prod Pi = ∫⁻ w, ENNReal.ofReal (g w) ∂Pi := measurePreserving_snd.lintegral_comp mG
  have m1 : Measurable fun q : (E × E) × (E × E) => ENNReal.ofReal (g q.1) := mG.comp measurable_fst
  rw [lintegral_add_left m1, f1, f2]
  refine (add_le_add one one).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), cD]
  congr 1; ring

theorem cF_pos (ok : k.Ok m M γ) (m0 : 0 < m) (M0 : 0 < M) (g0 : 0 < γ) : 0 < cF k := by
  obtain ⟨b0, -⟩ := nums ok m0 M0 g0
  have := lt_min b0 one_pos
  unfold cF; positivity

theorem cD_pos (m0 : 0 < m) (M0 : 0 < M) : 0 < cD m M := by unfold cD; positivity

/-- **The start is forgotten.** The start `w` of the first copy has a density of at most `κ`, and the second copy starts from the stationary law and
independently of the first one. -/
theorem forget (T : CTar U s m M) (hD : 2 ≤ Module.finrank ℝ E) (g0 : 0 < γ) (ok : k.Ok m M γ) (h0 : 0 < h) (hh : h ≤ hr m M γ k.ε) {κ : ℝ≥0∞}
    {ρ : Measure (E × E)} [SFinite ρ] (hρ : ρ ≤ κ • (law U).prod (stdGaussian E)) (n : ℕ) :
    ∫⁻ q, ∫⁻ ω, ENNReal.ofReal (dst (run (refP s γ h c₁ c₂) q.1 ω n) (run (refP s γ h c₁ c₂) q.2 ω n)) ∂draws ((stdGaussian E).prod (stdGaussian E))
        ∂ρ.prod ((law U).prod (stdGaussian E)) ≤ κ * ENNReal.ofReal (cF k * cD m M * (1 - rt m M γ k.ε * h) ^ n) := by
  haveI := T.prob
  have c0 := cF_pos ok T.m0 T.M0 g0
  obtain ⟨-, r1⟩ := rate_le ok T.m0 T.mM h0 hh
  have p0 : 0 ≤ (1 - rt m M γ k.ε * h) ^ n := pow_nonneg (by linarith) n
  have a : ∀ q : (E × E) × (E × E), ∫⁻ ω, ENNReal.ofReal (dst (run (refP s γ h c₁ c₂) q.1 ω n) (run (refP s γ h c₁ c₂) q.2 ω n))
      ∂draws ((stdGaussian E).prod (stdGaussian E)) ≤ ENNReal.ofReal (cF k * (1 - rt m M γ k.ε * h) ^ n) * ENNReal.ofReal (dst q.1 q.2) := fun q => by
    refine (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (run_dst T g0 ok h0 hh q.1 q.2 ω n)).trans ?_
    rw [lintegral_const, measure_univ, mul_one, ENNReal.ofReal_mul (by positivity)]
  refine (lintegral_mono a).trans ?_
  rw [lintegral_const_mul _ dst_meas.ennreal_ofReal]
  have b : ∫⁻ q, ENNReal.ofReal (dst q.1 q.2) ∂ρ.prod ((law U).prod (stdGaussian E)) ≤ κ * ENNReal.ofReal (cD m M) := by
    refine (lintegral_mono' (Measure.prod_mono hρ le_rfl) le_rfl).trans ?_
    rw [Measure.prod_smul_left, lintegral_smul_measure, smul_eq_mul]
    exact mul_le_mul_right (stat_dst T hD) κ
  refine (mul_le_mul_right b _).trans (le_of_eq ?_)
  rw [mul_left_comm, ← ENNReal.ofReal_mul (by positivity)]
  congr 2; ring

end RTS.LngFor
