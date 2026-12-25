import RTS.LargeData.AllTimes.LangevinReferenceOnePath
import RTS.Langevin.GeneralTargets.LangevinInvariantLaw
/-!
# The reference chain stays close to the Langevin equation for all times (paper: `thm:long-langevin`)

The target is strongly log-concave and the step is at most `hr`. The solution of the Langevin equation and the reference chain have the same start
and the same Brownian motion. The mean of the squared distance at the time `n h` is at most `κ C h² D` for every `n`, and `C` depends only on `m`,
`M`, `γ` and `ε` (`sde_dst`). In `GelLang.chain_sde` the constant grows exponentially with the length of time.

* `stat_sde`: the start has the law `π ⊗ N(0, I)`, which the equation keeps. The recursion is `LngPath.sol_diff`.
* `sde_dst`: every start with a density of at most `κ` with respect to this law.
-/
open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal

namespace RTS.LngSde
open GelScore GelRef GelRun GelOde GelBm GelPath GelErr GelMean NearFlow LngDefs LngTwo LngDisc LngPath
open CostSequential (draws)
open GrowRuns (run)

/-- The mean of a linear combination. -/
theorem lin2 {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ} (mf : Measurable f) (f0 : ∀ x, 0 ≤ f x) (g0 : ∀ x, 0 ≤ g x)
    {a b A B : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (A0 : 0 ≤ A) (B0 : 0 ≤ B) (hf : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ ENNReal.ofReal A)
    (hg : ∫⁻ x, ENNReal.ofReal (g x) ∂μ ≤ ENNReal.ofReal B) : ∫⁻ x, ENNReal.ofReal (a * f x + b * g x) ∂μ ≤ ENNReal.ofReal (a * A + b * B) := by
  have e : ∀ x, ENNReal.ofReal (a * f x + b * g x) = ENNReal.ofReal a * ENNReal.ofReal (f x) + ENNReal.ofReal b * ENNReal.ofReal (g x) := fun x => by
    rw [ENNReal.ofReal_add (mul_nonneg a0 (f0 x)) (mul_nonneg b0 (g0 x)), ENNReal.ofReal_mul a0, ENNReal.ofReal_mul b0]
  simp only [e]
  rw [lintegral_add_left (mf.ennreal_ofReal.const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_add (mul_nonneg a0 A0) (mul_nonneg b0 B0), ENNReal.ofReal_mul a0,
    ENNReal.ofReal_mul b0]
  gcongr

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {s : E → E} {U : E → ℝ} {m M γ β ε h : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : Ω → ℝ → E}
local notation "dd" => (Module.finrank ℝ E : ℝ)

theorem An_meas (H : BM W P) (n : ℕ) : Measurable fun ω => An γ h (W ω) n := by
  have m1 : Measurable fun ω => dis (1 - h) (fun j : ℕ => ic (W ω) h (j * h)) n := dis_meas (fun j => ic_meas H h (j * h)) n
  have m2 : Measurable fun ω => dis (1 - h) (fun j : ℕ => W ω (j * h + h) - W ω (j * h)) n := dis_meas (fun j => inc_meas H (j * h) h) n
  unfold An lin
  exact ((m1.const_smul _).sub (m2.const_smul _)).prodMk ((m2.const_smul _).sub (m1.const_smul _))

/-- **The discounted sum of the leading parts** has a mean square of the order `h² D` at all times. -/
theorem An_mean [SFinite P] (H : BM W P) (g0 : 0 ≤ γ) (h0 : 0 < h) (h1 : h ≤ 1) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (‖An γ h (W ω) n‖ ^ 2) ∂P ≤ ENNReal.ofReal (8 * γ * (1 + γ) ^ 2 * (h ^ 2 * dd)) := by
  have D0 : (0 : ℝ) ≤ dd := Nat.cast_nonneg _
  have e : h * (dd / (1 - (1 - h))) = dd := by rw [sub_sub_cancel]; field_simp
  have a := ic_dis H (by linarith : 0 ≤ 1 - h) (by linarith) h0 n
  have b := inc_dis H (by linarith : 0 ≤ 1 - h) (by linarith) h0.le le_rfl n
  rw [e] at a b
  have m1 : Measurable fun ω => ‖dis (1 - h) (fun j : ℕ => ic (W ω) h (j * h)) n‖ ^ 2 := (dis_meas (fun j => ic_meas H h (j * h)) n).norm.pow_const 2
  have c := lin2 (μ := P) m1 (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) (by positivity : 0 ≤ 4 * γ * (1 + γ) ^ 2)
    (by positivity : 0 ≤ 4 * γ * (1 + γ) ^ 2 * h ^ 2) (by positivity) D0 a b
  refine (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ((lin_sq g0 h0 _ _).trans (le_of_eq ?_))).trans (c.trans (le_of_eq ?_))
  · ring
  · congr 1; ring

/-- The constant of the error of one step. -/
noncomputable def cK (m M γ ε β : ℝ) : ℝ :=
  (β + 1) / rt m M γ ε * (96 * (pc M γ + 1) ^ 2 * (γ * (1 + γ) ^ 2) + 48 * dk M γ ^ 2 * (3 + 6 * M))

/-- **The constant of `sde_dst`.** -/
noncomputable def cE (m M γ ε β : ℝ) : ℝ := 16 * γ * (1 + γ) ^ 2 + 4 * cK m M γ ε β / (rt m M γ ε * (min β 1 / 8))

/-- The numbers in the recursion. -/
theorem nums (T : CTar U s m M) (g0 : 0 < γ) (hβ : β = (M + m) / 2 + ε * γ) (ε0 : 0 < ε) (ε1 : ε ≤ γ / 2) :
    0 < β ∧ ε ^ 2 ≤ β / 2 ∧ 0 < rt m M γ ε ∧ rt m M γ ε ≤ 1 ∧ 0 ≤ cK m M γ ε β ∧ 0 ≤ pc M γ := by
  obtain ⟨-, -, -, -, rt0, rt1⟩ := consts T.m0 T.mM ε0 ε1
  have M0 := T.M0
  have m0 := T.m0
  have b0 : 0 < β := by rw [hβ]; positivity
  have pc0 : 0 ≤ pc M γ := by unfold pc; positivity
  refine ⟨b0, ?_, rt0, rt1, ?_, pc0⟩
  · rw [hβ]
    have : ε * (2 * ε) ≤ ε * γ := mul_le_mul_of_nonneg_left (by linarith) ε0.le
    nlinarith
  · unfold cK; positivity

/-- The factors of the two parts of the error. -/
noncomputable def f1 (m M γ ε β h : ℝ) : ℝ := 12 * (β + 1) / (rt m M γ ε * h) * (h * (pc M γ + 1)) ^ 2

noncomputable def f2 (m M γ ε β h : ℝ) : ℝ := 12 * (β + 1) / (rt m M γ ε * h) * (4 * (dk M γ * h) ^ 2)

/-- The error of one step for the discounted sum `A`, the state `y`, the normal vector `ζ` and the integral `i`. -/
noncomputable def Er (s : E → E) (m M γ ε β h : ℝ) (A y : E × E) (ζ : E) (i : ℝ) : ℝ :=
  f1 m M γ ε β h * ‖A‖ ^ 2 + f2 m M γ ε β h * (h ^ 2 * (1 * (‖y.2‖ ^ 2 + ‖s y.1‖ ^ 2) + 1 * ‖ζ‖ ^ 2) + 1 * i ^ 2)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The error in `LngPath.sol_diff` in terms of squares. -/
theorem err_sq (b0 : 0 < β) (rt0 : 0 < rt m M γ ε) (h0 : 0 < h) (A y : E × E) (ζ : E) (i : ℝ) :
    12 * (β + 1) / (rt m M γ ε * h) * ((h * (pc M γ + 1) * ‖A‖) ^ 2 + (dk M γ * h * (h * (‖y.2‖ + ‖s y.1‖ + ‖ζ‖) + i)) ^ 2) ≤
      Er s m M γ ε β h A y ζ i := by
  rw [Er, f1, f2]
  obtain ⟨V, hV⟩ : ∃ V, V = ‖y.2‖ := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = ‖s y.1‖ := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ‖ζ‖ := ⟨_, rfl⟩
  rw [← hV, ← hX, ← hZ]
  have q : (h * (V + X + Z) + i) ^ 2 ≤ 4 * (h ^ 2 * (1 * (V ^ 2 + X ^ 2) + 1 * Z ^ 2) + 1 * i ^ 2) := by
    nlinarith [sq_nonneg (h * V - h * X), sq_nonneg (h * V - h * Z), sq_nonneg (h * V - i), sq_nonneg (h * X - h * Z), sq_nonneg (h * X - i),
      sq_nonneg (h * Z - i)]
  have k : 0 ≤ 12 * (β + 1) / (rt m M γ ε * h) := by positivity
  have q' := mul_le_mul_of_nonneg_left q (mul_nonneg k (sq_nonneg (dk M γ * h)))
  calc _ = 12 * (β + 1) / (rt m M γ ε * h) * (h * (pc M γ + 1)) ^ 2 * ‖A‖ ^ 2 +
        12 * (β + 1) / (rt m M γ ε * h) * (dk M γ * h) ^ 2 * (h * (V + X + Z) + i) ^ 2 := by ring
    _ ≤ _ := by linarith

omit [FiniteDimensional ℝ E] in
/-- **The mean of the error of one step** is of the order `h³ D`. -/
theorem err_mean {X : Type*} [MeasurableSpace X] {R : Measure X} (M0 : 0 < M) (g0 : 0 < γ) (b0 : 0 < β) (rt0 : 0 < rt m M γ ε) (h0 : 0 < h)
    (h1 : h ≤ 1) {A y : X → E × E} {ζ : X → E} {i : X → ℝ} (mA : Measurable fun p => ‖A p‖ ^ 2) (mS : Measurable fun p => ‖(y p).2‖ ^ 2 + ‖s (y p).1‖ ^ 2)
    (mz : Measurable fun p => ‖ζ p‖ ^ 2) (hA : ∫⁻ p, ENNReal.ofReal (‖A p‖ ^ 2) ∂R ≤ ENNReal.ofReal (8 * γ * (1 + γ) ^ 2 * (h ^ 2 * dd)))
    (hS : ∫⁻ p, ENNReal.ofReal (‖(y p).2‖ ^ 2 + ‖s (y p).1‖ ^ 2) ∂R ≤ ENNReal.ofReal ((1 + 6 * M) * dd))
    (hz : ∫⁻ p, ENNReal.ofReal (‖ζ p‖ ^ 2) ∂R ≤ ENNReal.ofReal dd) (hi : ∫⁻ p, ENNReal.ofReal (i p ^ 2) ∂R ≤ ENNReal.ofReal (h ^ 2 * (h * dd))) :
    ∫⁻ p, ENNReal.ofReal (Er s m M γ ε β h (A p) (y p) (ζ p) (i p)) ∂R ≤ ENNReal.ofReal (h ^ 3 * dd * cK m M γ ε β) := by
  have D0 : (0 : ℝ) ≤ dd := Nat.cast_nonneg _
  have a10 : 0 ≤ f1 m M γ ε β h := by unfold f1; positivity
  have a20 : 0 ≤ f2 m M γ ε β h := by unfold f2; positivity
  have i1 := lin2 (μ := R) mS (fun _ => by positivity) (fun _ => sq_nonneg _) zero_le_one zero_le_one (by positivity) D0 hS hz
  have m1 : Measurable fun p => 1 * (‖(y p).2‖ ^ 2 + ‖s (y p).1‖ ^ 2) + 1 * ‖ζ p‖ ^ 2 := (mS.const_mul 1).add (mz.const_mul 1)
  have i2 := lin2 (μ := R) m1 (fun _ => by positivity) (fun _ => sq_nonneg _) (sq_nonneg h) zero_le_one (by positivity) (by positivity) i1 hi
  have i3 := lin2 (μ := R) mA (fun _ => sq_nonneg _) (fun _ => by positivity) a10 a20 (by positivity) (by positivity) hA i2
  refine i3.trans (ENNReal.ofReal_le_ofReal ?_)
  have j1 : f1 m M γ ε β h * (8 * γ * (1 + γ) ^ 2 * (h ^ 2 * dd)) =
      h ^ 3 * dd * ((β + 1) / rt m M γ ε * (96 * (pc M γ + 1) ^ 2 * (γ * (1 + γ) ^ 2))) := by
    rw [f1]; field_simp; ring
  have j2 : f2 m M γ ε β h * (h ^ 2 * (1 * ((1 + 6 * M) * dd) + 1 * dd) + 1 * (h ^ 2 * (h * dd))) =
      h ^ 3 * dd * ((β + 1) / rt m M γ ε * (48 * dk M γ ^ 2 * (2 + 6 * M + h))) := by
    rw [f2]; field_simp; ring
  have j3 : h ^ 3 * dd * ((β + 1) / rt m M γ ε * (48 * dk M γ ^ 2 * (2 + 6 * M + h))) ≤
      h ^ 3 * dd * ((β + 1) / rt m M γ ε * (48 * dk M γ ^ 2 * (3 + 6 * M))) := by
    have : 2 + 6 * M + h ≤ 3 + 6 * M := by linarith
    gcongr
  rw [j1, j2]
  calc _ ≤ _ := add_le_add_right j3 _
    _ = _ := by rw [cK]; ring

/-- **A recursion with a factor below one** in the mean. -/
theorem geo_mean {X : Type*} [MeasurableSpace X] {R : Measure X} {F e : ℕ → X → ℝ} {θ G Z : ℝ} (t1 : θ ≤ 1) (G0 : 0 ≤ G) (Z0 : 0 ≤ Z)
    (hG : Z ≤ θ * G) (F0 : ∀ n p, 0 ≤ F n p) (e0 : ∀ n p, 0 ≤ e n p) (me : ∀ n, Measurable (e n)) (z : ∀ p, F 0 p = 0)
    (step : ∀ n p, F (n + 1) p ≤ (1 - θ) * F n p + e n p) (he : ∀ n, ∫⁻ p, ENNReal.ofReal (e n p) ∂R ≤ ENNReal.ofReal Z) (n : ℕ) :
    ∫⁻ p, ENNReal.ofReal (F n p) ∂R ≤ ENNReal.ofReal G := by
  have t0 : 0 ≤ 1 - θ := by linarith
  induction n with
  | zero => simp only [z, ENNReal.ofReal_zero, lintegral_zero, zero_le]
  | succ n ih =>
    have a : ∀ p, ENNReal.ofReal (F (n + 1) p) ≤ ENNReal.ofReal (1 - θ) * ENNReal.ofReal (F n p) + ENNReal.ofReal (e n p) := fun p => by
      rw [← ENNReal.ofReal_mul t0, ← ENNReal.ofReal_add (mul_nonneg t0 (F0 n p)) (e0 n p)]
      exact ENNReal.ofReal_le_ofReal (step n p)
    refine (lintegral_mono a).trans ?_
    rw [lintegral_add_right _ (me n).ennreal_ofReal, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (add_le_add (mul_le_mul_right ih _) (he n)).trans ?_
    rw [← ENNReal.ofReal_mul t0, ← ENNReal.ofReal_add (mul_nonneg t0 G0) Z0]
    exact ENNReal.ofReal_le_ofReal (by linarith)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The leading part and the rest. -/
theorem parts (b0 : 0 < β) (e2 : ε ^ 2 ≤ β / 2) (A B : E × E) : ‖A + B‖ ^ 2 ≤ 2 * ‖A‖ ^ 2 + 2 / (min β 1 / 8) * nf β ε B.1 B.2 := by
  have lo0 : 0 < min β 1 / 8 := by have := lt_min b0 one_pos; positivity
  have a := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le A B) 2
  have b : ‖B‖ ^ 2 ≤ ‖B.1‖ ^ 2 + ‖B.2‖ ^ 2 := by
    have : ‖B‖ = max ‖B.1‖ ‖B.2‖ := rfl
    rw [this]
    rcases max_cases ‖B.1‖ ‖B.2‖ with ⟨c, -⟩ | ⟨c, -⟩ <;> rw [c] <;> nlinarith [sq_nonneg ‖B.1‖, sq_nonneg ‖B.2‖]
  have c := nf_ge b0 e2 B.1 B.2
  have d : ‖B‖ ^ 2 ≤ nf β ε B.1 B.2 / (min β 1 / 8) := by
    rw [le_div_iff₀ lo0]; nlinarith [mul_le_mul_of_nonneg_left b lo0.le]
  have f : 2 / (min β 1 / 8) * nf β ε B.1 B.2 = 2 * (nf β ε B.1 B.2 / (min β 1 / 8)) := by ring
  rw [f]
  nlinarith [sq_nonneg (‖A‖ - ‖B‖)]

/-- The means of the four parts of the error, for the stationary start. -/
theorem four [IsProbabilityMeasure P] (T : CTar U s m M) (hD : 1 ≤ Module.finrank ℝ E) (g0 : 0 < γ) (H : BM W P) (h0 : 0 < h) (h1 : h ≤ 1)
    {Y : (E × E) × Ω → ℝ → E × E} (hY : ∀ p, Sol s γ √(2 * γ) (W p.2) (fun t => (Y p t).1) (fun t => (Y p t).2) ∧ Y p 0 = p.1)
    (mY : ∀ t, Measurable fun p => Y p t) (n : ℕ) {R : Measure ((E × E) × Ω)} (hR : R = ((law U).prod (stdGaussian E)).prod P) :
    ∫⁻ p, ENNReal.ofReal (‖An γ h (W p.2) n‖ ^ 2) ∂R ≤ ENNReal.ofReal (8 * γ * (1 + γ) ^ 2 * (h ^ 2 * dd)) ∧
      ∫⁻ p, ENNReal.ofReal (‖(Y p (n * h)).2‖ ^ 2 + ‖s (Y p (n * h)).1‖ ^ 2) ∂R ≤ ENNReal.ofReal ((1 + 6 * M) * dd) ∧
      ∫⁻ p, ENNReal.ofReal (‖nz h (W p.2) n‖ ^ 2) ∂R ≤ ENNReal.ofReal dd ∧
      ∫⁻ p, ENNReal.ofReal (ib (W p.2) h (n * h) ^ 2) ∂R ≤ ENNReal.ofReal (h ^ 2 * (h * dd)) := by
  haveI := T.prob
  have cs := T.cont
  have snd : ∀ {g : Ω → ℝ≥0∞}, Measurable g → ∫⁻ p, g p.2 ∂R = ∫⁻ ω, g ω ∂P := fun {g} mg => by
    rw [hR]; exact (measurePreserving_snd (μ := (law U).prod (stdGaussian E)) (ν := P)).lintegral_comp mg
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [snd (g := fun ω => ENNReal.ofReal (‖An γ h (W ω) n‖ ^ 2)) (((An_meas H n).norm.pow_const 2).ennreal_ofReal)]
    exact An_mean H g0.le h0 h1 n
  · have l : (((law U).prod (stdGaussian E)).prod P).map (fun p => Y p (n * h)) = (law U).prod (stdGaussian E) :=
      GelStat.lang_law T.toTar hD g0.le H (Q := (law U).prod (stdGaussian E)) (w₀ := id) measurable_id Measure.map_id
        (y := fun z ω => Y (z, ω)) (fun z ω => hY (z, ω)) (by positivity : (0 : ℝ) ≤ n * h) (mY (n * h))
    have mg : Measurable fun z : E × E => ENNReal.ofReal (‖z.2‖ ^ 2 + ‖s z.1‖ ^ 2) := by fun_prop
    have c := lintegral_map mg (mY (n * h)) (μ := R)
    rw [← c, hR, l]; exact size_mean T.toTar hD
  · rw [snd (g := fun ω => ENNReal.ofReal (‖nz h (W ω) n‖ ^ 2))
      ((((measurable_pi_apply n).comp (H.nz_law h0).measurable).norm.pow_const 2).ennreal_ofReal)]
    exact (nz_mean H h0 n).le
  · rw [snd (g := fun ω => ENNReal.ofReal (ib (W ω) h (n * h) ^ 2)) (((ib_meas H h (n * h)).pow_const 2).ennreal_ofReal)]
    exact ib_mean H h0 n

/-- **The stationary start.** `Y` is the solution of the Langevin equation as a function of the start and of the path. -/
theorem stat_sde [IsProbabilityMeasure P] (T : CTar U s m M) (hD : 1 ≤ Module.finrank ℝ E) (g0 : 0 < γ) (H : BM W P)
    (hβ : β = (M + m) / 2 + ε * γ) (ε0 : 0 < ε) (ε1 : ε ≤ γ / 2) (hc : (M - m) ^ 2 ≤ 8 * ((γ - ε) * (ε * m))) (h0 : 0 < h) (hh : h ≤ hr m M γ ε)
    {Y : (E × E) × Ω → ℝ → E × E} (hY : ∀ p, Sol s γ √(2 * γ) (W p.2) (fun t => (Y p t).1) (fun t => (Y p t).2) ∧ Y p 0 = p.1)
    (mY : ∀ t, Measurable fun p => Y p t) (n : ℕ) :
    ∫⁻ p, ENNReal.ofReal (‖Y p (n * h) - run (ref s γ h) p.1 (nz h (W p.2)) n‖ ^ 2) ∂((law U).prod (stdGaussian E)).prod P ≤
      ENNReal.ofReal (cE m M γ ε β * (h ^ 2 * dd)) := by
  have M0 := T.M0
  have h1 : h ≤ 1 := hh.trans (min_le_left _ _)
  have D0 : (0 : ℝ) ≤ dd := Nat.cast_nonneg _
  have cs := T.cont
  obtain ⟨b0, e2, rt0, rt1, K0, pc0⟩ := nums T g0 hβ ε0 ε1
  have lo0 : 0 < min β 1 / 8 := by have := lt_min b0 one_pos; positivity
  obtain ⟨R, hR⟩ : ∃ R, R = ((law U).prod (stdGaussian E)).prod P := ⟨_, rfl⟩
  rw [← hR]
  obtain ⟨B, hB⟩ : ∃ B : ℕ → (E × E) × Ω → E × E, ∀ n p, B n p = Y p (n * h) - run (ref s γ h) p.1 (nz h (W p.2)) n - An γ h (W p.2) n :=
    ⟨_, fun _ _ => rfl⟩
  have mA : ∀ n, Measurable fun p : (E × E) × Ω => ‖An γ h (W p.2) n‖ ^ 2 := fun n => (((An_meas H n).comp measurable_snd).norm).pow_const 2
  have mS : ∀ n : ℕ, Measurable fun p => ‖(Y p (n * h)).2‖ ^ 2 + ‖s (Y p (n * h)).1‖ ^ 2 := fun n => by
    have := mY (n * h)
    exact (this.snd.norm.pow_const 2).add ((cs.measurable.comp this.fst).norm.pow_const 2)
  have mz : ∀ n, Measurable fun p : (E × E) × Ω => ‖nz h (W p.2) n‖ ^ 2 := fun n =>
    ((((measurable_pi_apply n).comp (H.nz_law h0).measurable).comp measurable_snd).norm).pow_const 2
  have mi : ∀ n : ℕ, Measurable fun p : (E × E) × Ω => ib (W p.2) h (n * h) ^ 2 := fun n => ((ib_meas H h (n * h)).comp measurable_snd).pow_const 2
  obtain ⟨G, hG⟩ : ∃ G, G = 2 * cK m M γ ε β / rt m M γ ε * (h ^ 2 * dd) := ⟨_, rfl⟩
  have G0 : 0 ≤ G := by rw [hG]; positivity
  have reco := geo_mean (R := R) (F := fun n p => nf β ε (B n p).1 (B n p).2)
    (e := fun (n : ℕ) p => Er s m M γ ε β h (An γ h (W p.2) n) (Y p (n * h)) (nz h (W p.2) n) (ib (W p.2) h (n * h)))
    (θ := rt m M γ ε * h / 2) (G := G) (Z := h ^ 3 * dd * cK m M γ ε β) (by nlinarith) G0 (by positivity)
    (le_of_eq (by rw [hG]; field_simp)) (fun _ _ => nf_nonneg b0 e2 _ _) (fun _ _ => by unfold Er f1 f2; positivity)
    (fun n => ((mA n).const_mul _).add (((((mS n).const_mul 1).add ((mz n).const_mul 1)).const_mul (h ^ 2)).add ((mi n).const_mul 1) |>.const_mul _))
    (fun p => by
      have : B 0 p = 0 := by
        rw [hB]
        change Y p ((0 : ℕ) * h) - p.1 - An γ h (W p.2) 0 = 0
        rw [An_zero, Nat.cast_zero, zero_mul, (hY p).2]; abel
      simp only [this]; simp [nf])
    (fun n p => by
      have a := sol_diff T.toTar.fld T.conv hβ T.m0 T.mM ε0 ε1 hc h0 hh (hY p).1 (H.cont p.2) n (run (ref s γ h) p.1 (nz h (W p.2)) n)
      have e : ((n + 1 : ℕ) : ℝ) * h = n * h + h := by push_cast; ring
      simp only [hB, e]
      exact a.trans (add_le_add_right (err_sq b0 rt0 h0 _ _ _ _) _))
    (fun n => by
      obtain ⟨m1, m2, m3, m4⟩ := four T hD g0 H h0 h1 hY mY n hR
      exact err_mean M0 g0 b0 rt0 h0 h1 (mA n) (mS n) (mz n) m1 m2 m3 m4) n
  have last : ∀ p, ‖Y p (n * h) - run (ref s γ h) p.1 (nz h (W p.2)) n‖ ^ 2 ≤
      2 * ‖An γ h (W p.2) n‖ ^ 2 + 2 / (min β 1 / 8) * nf β ε (B n p).1 (B n p).2 := fun p => by
    have e : Y p (n * h) - run (ref s γ h) p.1 (nz h (W p.2)) n = An γ h (W p.2) n + B n p := by rw [hB]; abel
    rw [e]; exact parts b0 e2 _ _
  refine (lintegral_mono fun p => ENNReal.ofReal_le_ofReal (last p)).trans ?_
  refine (lin2 (μ := R) (mA n) (fun _ => sq_nonneg _) (fun _ => nf_nonneg b0 e2 _ _) zero_le_two (by positivity) (by positivity) G0
    (four T hD g0 H h0 h1 hY mY n hR).1 reco).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  rw [hG, cE]; field_simp; ring

/-- **The reference chain and the Langevin equation for all times.** The start has a density of at most `κ` with respect to `π ⊗ N(0, I)`. -/
theorem sde_dst [IsProbabilityMeasure P] (T : CTar U s m M) (hD : 1 ≤ Module.finrank ℝ E) (g0 : 0 < γ) (H : BM W P)
    (hβ : β = (M + m) / 2 + ε * γ) (ε0 : 0 < ε) (ε1 : ε ≤ γ / 2) (hc : (M - m) ^ 2 ≤ 8 * ((γ - ε) * (ε * m))) (h0 : 0 < h) (hh : h ≤ hr m M γ ε)
    {A : Type*} [MeasurableSpace A] {Q : Measure A} {w₀ : A → E × E} (mw : Measurable w₀) {κ : ℝ≥0∞}
    (hw : Q.map w₀ ≤ κ • (law U).prod (stdGaussian E)) {y : A → Ω → ℝ → E × E}
    (hy : ∀ a ω, Sol s γ √(2 * γ) (W ω) (fun t => (y a ω t).1) (fun t => (y a ω t).2) ∧ y a ω 0 = w₀ a) (n : ℕ) :
    ∫⁻ a, ∫⁻ ω, ENNReal.ofReal (‖y a ω (n * h) - run (ref s γ h) (w₀ a) (nz h (W ω)) n‖ ^ 2) ∂P ∂Q ≤
      κ * ENNReal.ofReal (cE m M γ ε β * (h ^ 2 * dd)) := by
  haveI := T.prob
  obtain ⟨Y, hY, mY⟩ := exists_sol (γ := γ) (c := √(2 * γ)) T.M0.le T.lip (A := (E × E) × Ω) (z := Prod.fst) (w := fun p => W p.2) measurable_fst
    (fun p => H.cont p.2) (fun p => H.zero p.2) fun t => (H.meas t).comp measurable_snd
  obtain ⟨g, hg⟩ : ∃ g : (E × E) × Ω → ℝ≥0∞, g = fun p => ENNReal.ofReal (‖Y p (n * h) - run (ref s γ h) p.1 (nz h (W p.2)) n‖ ^ 2) := ⟨_, rfl⟩
  have mg : Measurable g := by
    have a := (run_joint (ref_cont T.toTar.fld γ h).measurable n).comp (measurable_fst.prodMk ((H.nz_law h0).measurable.comp measurable_snd) :
      Measurable fun p : (E × E) × Ω => (p.1, nz h (W p.2)))
    rw [hg]; exact (((mY (n * h)).sub a).norm.pow_const 2).ennreal_ofReal
  have e : ∀ a ω, ENNReal.ofReal (‖y a ω (n * h) - run (ref s γ h) (w₀ a) (nz h (W ω)) n‖ ^ 2) = g (w₀ a, ω) := fun a ω => by
    obtain ⟨S1, z1⟩ := hy a ω
    obtain ⟨S2, z2⟩ := hY (w₀ a, ω)
    have z : y a ω 0 = Y (w₀ a, ω) 0 := by rw [z1, z2]
    have u := sol_unique T.M0.le T.lip S1 S2 (congrArg Prod.fst z) (congrArg Prod.snd z) (by positivity : (0 : ℝ) ≤ n * h)
    have : y a ω (n * h) = Y (w₀ a, ω) (n * h) := Prod.ext u.1 u.2
    rw [this, hg]
  simp only [e]
  have mG : Measurable fun z : E × E => ∫⁻ ω, g (z, ω) ∂P := mg.lintegral_prod_right'
  rw [← lintegral_map mG mw]
  refine (lintegral_mono' hw le_rfl).trans ?_
  rw [lintegral_smul_measure, smul_eq_mul, ← lintegral_prod _ mg.aemeasurable, hg]
  exact mul_le_mul_right (stat_sde T hD g0 H hβ ε0 ε1 hc h0 hh hY mY n) κ

end RTS.LngSde
