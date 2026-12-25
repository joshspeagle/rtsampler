import RTS.LargeData.AllTimes.ShrinkingWhileSmall
import RTS.LargeData.AllTimes.OneStepErrorInEquilibrium
/-!
# From one step to all times (paper: `thm:long-langevin`)

`close`: a chain `F` on `E × S^{D-1}` and a chain `G` on `E × E` use the same random input, `G` keeps the law `π ⊗ N(0, I)`, and the numbers `k` give
the inequality of `LngDefs.Num.Step` for one step of both. Then the mean of `min 1 gap` is at most `κ (cA (1/D + h²) + cB p · n h · (1/D + h²)^p)`
after `n` steps, for every `n` and every power `p ≥ 1`. The constants contain only `k`, `M` and `p`.

* `start_mom`: the moments of the distance of the two starts, which differ by the length of a normal vector.
* `trunc`: from the Lyapunov function to the distance `gap`.
-/
open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal Nat

namespace RTS.LngClose
open Sampler GelScore GelRay LngDefs LngMom LngMean LngRec
open GelRun (gap_meas)
open GelMain (start start_meas start_law)
open CostSequential (draws)
open GrowRuns (run)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {s : E → E} {U : E → ℝ} {M h : ℝ}

local notation "dd" => (Module.finrank ℝ E : ℝ)

/-- The distance of the starts is the square of the error of the speed at most. -/
theorem start_le (D0 : 0 < dd) (z : Phase E) (g : E) : gap z (start (z, g)) ≤ (1 - ‖g‖ ^ 2 / dd) ^ 2 := by
  have q0 : 0 < √dd := sqrt_pos.mpr D0
  have q2 : √dd ^ 2 = dd := sq_sqrt D0.le
  have e : √dd • (z.2 : E) - ‖g‖ • (z.2 : E) = (√dd - ‖g‖) • (z.2 : E) := by rw [sub_smul]
  have k : gap z (start (z, g)) = (√dd - ‖g‖) ^ 2 / dd := by
    rw [gap, start]
    dsimp only
    rw [sub_self, norm_zero, e, norm_smul, norm_dir, mul_one, Real.norm_eq_abs, sq_abs]; norm_num
  have f : (1 - ‖g‖ ^ 2 / dd) ^ 2 = (√dd - ‖g‖) ^ 2 * (√dd + ‖g‖) ^ 2 / dd ^ 2 := by
    have : (√dd - ‖g‖) ^ 2 * (√dd + ‖g‖) ^ 2 = (dd - ‖g‖ ^ 2) ^ 2 := by
      calc _ = (√dd ^ 2 - ‖g‖ ^ 2) ^ 2 := by ring
        _ = _ := by rw [q2]
    rw [this]; field_simp
  rw [k, f, div_le_div_iff₀ D0 (by positivity)]
  have : dd ≤ (√dd + ‖g‖) ^ 2 := by nlinarith [norm_nonneg g, mul_nonneg q0.le (norm_nonneg g)]
  calc (√dd - ‖g‖) ^ 2 * dd ^ 2 = (√dd - ‖g‖) ^ 2 * dd * dd := by ring
    _ ≤ (√dd - ‖g‖) ^ 2 * (√dd + ‖g‖) ^ 2 * dd := by gcongr

/-- **From the Lyapunov function to the distance.** -/
theorem trunc {g f lo δ : ℝ} (g0 : 0 ≤ g) (l0 : 0 < lo) (δ0 : 0 < δ) (h : lo * g ≤ f) : min 1 g ≤ (1 / lo + 1 / δ) * min f δ := by
  have f0 : 0 ≤ f := (by positivity : 0 ≤ lo * g).trans h
  rcases le_total f δ with c | c
  · rw [min_eq_left c]
    calc min 1 g ≤ g := min_le_right _ _
      _ ≤ 1 / lo * f := by rw [one_div, inv_mul_eq_div, le_div_iff₀ l0]; linarith
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)
  · rw [min_eq_right c]
    calc min 1 g ≤ 1 := min_le_left _ _
      _ = 1 / δ * δ := by field_simp
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (by positivity)

/-- The constant for the start. -/
noncomputable def cs (k : LngDefs.Num) (q : ℕ) : ℝ := 4 * (2 * q)! * (16 * k.hi) ^ q

/-- The constant of the stationary error. It does not depend on the power `p`. -/
noncomputable def cA (k : LngDefs.Num) (M : ℝ) : ℝ := (1 / k.lo + 1 / k.δ) * (2 * cs k 1 + k.C 1 * mJ M 1 (k.r 1) * (1 / k.c + 1))

/-- The constant of the error that grows with the time. -/
noncomputable def cB (k : LngDefs.Num) (M : ℝ) (p : ℕ) : ℝ := (1 / k.lo + 1 / k.δ) * (k.δ / k.δ ^ p * (cs k p + k.C p * mJ M p (k.r p)))

/-- The numbers that the theorem needs. -/
structure Good (k : LngDefs.Num) : Prop where
  lo0 : 0 < k.lo
  hi0 : 0 ≤ k.hi
  c0 : 0 < k.c
  c1 : k.c ≤ 1
  δ0 : 0 < k.δ
  C0 : ∀ q, 0 ≤ k.C q

theorem cs_nonneg {k : LngDefs.Num} (g : Good k) (q : ℕ) : 0 ≤ cs k q := by have := g.hi0; unfold cs; positivity

theorem cA_nonneg {k : LngDefs.Num} (g : Good k) (M0 : 0 ≤ M) : 0 ≤ cA k M := by
  have := g.lo0; have := g.δ0; have := g.c0; have := g.C0 1; have := cs_nonneg g 1; have := mJ_pos M0 1 (k.r 1)
  unfold cA; positivity

theorem cB_nonneg {k : LngDefs.Num} (g : Good k) (M0 : 0 ≤ M) (p : ℕ) : 0 ≤ cB k M p := by
  have := g.lo0; have := g.δ0; have := g.C0 p; have := cs_nonneg g p; have := mJ_pos M0 p (k.r p)
  unfold cB; positivity

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **The moments of the distance of the starts.** -/
theorem start_mom (hD : 2 ≤ Module.finrank ℝ E) (z : Phase E) (q : ℕ) :
    ∫⁻ g, ENNReal.ofReal (gap z (start (z, g)) ^ q) ∂stdGaussian E ≤ ENNReal.ofReal (4 * (2 * q)! * 16 ^ q / dd ^ q) := by
  have D0 : (0 : ℝ) < dd := by exact_mod_cast (by omega : 0 < Module.finrank ℝ E)
  refine (lintegral_mono fun g => ENNReal.ofReal_le_ofReal ?_).trans (chi_mom hD q)
  rw [pow_mul]
  exact pow_le_pow_left₀ (gap_nonneg _ _) (start_le D0 z g) q

variable {N : Type*} [MeasurableSpace N] {η : Measure N} [IsProbabilityMeasure η] {F : Phase E → N → Phase E} {G : E × E → N → E × E}

/-- **From one step to all times.** -/
theorem close (T : Tar U s M) (hD : 2 ≤ Module.finrank ℝ E) (h0 : 0 < h) (h1 : h ≤ 1) (mF : Measurable fun q : Phase E × N => F q.1 q.2)
    (mG : Measurable fun q : (E × E) × N => G q.1 q.2)
    (pG : MeasurePreserving (fun q : (E × E) × N => G q.1 q.2) (((law U).prod (stdGaussian E)).prod η) ((law U).prod (stdGaussian E)))
    {k : LngDefs.Num} (g : Good k) (ge : ∀ (z : Phase E) (w : E × E), k.lo * gap z w ≤ lyap k.β k.ε k.η z w)
    (le : ∀ (z : Phase E) (w : E × E), lyap k.β k.ε k.η z w ≤ k.hi * gap z w)
    (stp : ∀ (z : Phase E) (w : E × E), lyap k.β k.ε k.η z w ≤ k.δ → ∀ q : ℕ, 1 ≤ q →
      ∫⁻ ω, ENNReal.ofReal (lyap k.β k.ε k.η (F z ω) (G w ω) ^ q) ∂η ≤
        ENNReal.ofReal ((1 - k.c * h) * lyap k.β k.ε k.η z w ^ q + k.C q * h * J s M h q (k.r q) w))
    {κ : ℝ≥0∞} {μ : Measure (Phase E)} [SFinite μ] (hμ : μ ≤ κ • (law U).prod (unif E)) {p : ℕ} (p1 : 1 ≤ p) (n : ℕ) :
    ∫⁻ q, ∫⁻ ω, ENNReal.ofReal (min 1 (gap (run F q.1 ω n) (run G (start q) ω n))) ∂draws η ∂μ.prod (stdGaussian E) ≤
      κ * ENNReal.ofReal (cA k M * (1 / dd + h ^ 2) + cB k M p * (n * h) * (1 / dd + h ^ 2) ^ p) := by
  haveI := T.prob
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have D0 : (0 : ℝ) < dd := by exact_mod_cast (by omega : 0 < Module.finrank ℝ E)
  have M0 := T.M0
  obtain ⟨lo0, hi0, c0, c1, δ0, C0⟩ := g
  obtain ⟨e, he⟩ : ∃ e, e = 1 / dd + h ^ 2 := ⟨_, rfl⟩
  have e0 : 0 < e := by rw [he]; positivity
  have de : ∀ k : ℕ, 1 / dd ^ k ≤ e ^ k := fun k => by
    rw [← one_div_pow]; exact pow_le_pow_left₀ (by positivity) (by rw [he]; nlinarith [sq_nonneg h]) k
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Phase E × (E × E) → ℝ, Λ = fun q => lyap k.β k.ε k.η q.1 q.2 := ⟨_, rfl⟩
  have mΛ : Measurable Λ := by rw [hΛ]; exact lyap_meas _ _ _
  have Λ0 : ∀ q, 0 ≤ Λ q := fun q => by rw [hΛ]; exact (mul_nonneg lo0.le (gap_nonneg _ _)).trans (ge _ _)
  obtain ⟨Pi, hPi⟩ : ∃ Pi, Pi = (law U).prod (stdGaussian E) := ⟨_, rfl⟩
  haveI : IsProbabilityMeasure Pi := by rw [hPi]; infer_instance
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : Phase E × E → Phase E × (E × E), s₀ = fun q => (q.1, start q) := ⟨_, rfl⟩
  have m₀ : Measurable s₀ := by rw [hs₀]; exact measurable_fst.prodMk start_meas
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = (μ.prod (stdGaussian E)).map s₀ := ⟨_, rfl⟩
  haveI : SFinite ρ := by rw [hρ]; infer_instance
  have mT := two_meas (N := N) mF mG
  have mass : μ Set.univ ≤ κ := (hμ Set.univ).trans (le_of_eq (by rw [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]))
  -- the start of the second chain
  have hw : ρ.map Prod.snd ≤ κ • Pi := by
    have a : ρ.map Prod.snd = (μ.prod (stdGaussian E)).map start := by rw [hρ, map_map measurable_snd m₀, hs₀]; rfl
    rw [a, hPi]
    refine (map_mono (Measure.prod_mono hμ le_rfl) start_meas).trans (le_of_eq ?_)
    rw [Measure.prod_smul_left, Measure.map_smul (hf := start_meas.aemeasurable), (start_law (law U)).map_eq]
  rw [← hPi] at pG
  -- the errors of the steps
  have err : ∀ (q m : ℕ), ∫⁻ x, ENNReal.ofReal (k.C q * h * J s M h q (k.r q) x.2) ∂lawAt (two F G) η ρ m ≤
      κ * ENNReal.ofReal (k.C q * h * (mJ M q (k.r q) * e ^ q)) := fun q m => by
    have Cq := C0 q
    have mJ' := (J_meas T.cont M h q (k.r q)).ennreal_ofReal
    have a := snd_mean (F := fun w => ENNReal.ofReal (k.C q * h * J s M h q (k.r q) w)) mF mG pG hw
      ((J_meas T.cont M h q (k.r q)).const_mul _).ennreal_ofReal m
    refine a.trans (mul_le_mul_right ?_ κ)
    have ex : ∀ w, ENNReal.ofReal (k.C q * h * J s M h q (k.r q) w) = ENNReal.ofReal (k.C q * h) * ENNReal.ofReal (J s M h q (k.r q) w) :=
      fun w => ENNReal.ofReal_mul (by positivity)
    simp only [ex]
    rw [lintegral_const_mul _ mJ', ENNReal.ofReal_mul (by positivity : 0 ≤ k.C q * h), hPi, he]
    exact mul_le_mul_right (J_mean T hD h q (k.r q)) _
  -- the start
  have sta : ∀ q : ℕ, ∫⁻ x, ENNReal.ofReal (Λ x ^ q) ∂ρ ≤ κ * ENNReal.ofReal (cs k q * e ^ q) := fun q => by
    rw [hρ, lintegral_map (mΛ.pow_const q).ennreal_ofReal m₀, lintegral_prod (fun a : Phase E × E => ENNReal.ofReal (Λ (s₀ a) ^ q))
      (((mΛ.pow_const q).comp m₀).ennreal_ofReal).aemeasurable]
    have z : ∀ z, ∫⁻ y, ENNReal.ofReal (Λ (s₀ (z, y)) ^ q) ∂stdGaussian E ≤ ENNReal.ofReal (cs k q * e ^ q) := fun z => by
      have a : ∀ y, ENNReal.ofReal (Λ (s₀ (z, y)) ^ q) ≤ ENNReal.ofReal (k.hi ^ q) * ENNReal.ofReal (gap z (start (z, y)) ^ q) := fun y => by
        rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow]
        refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (Λ0 _) ?_ q)
        rw [hΛ, hs₀]; exact le _ _
      refine (lintegral_mono a).trans ?_
      have mg : Measurable fun y : E => ENNReal.ofReal (gap z (start (z, y)) ^ q) :=
        ((gap_meas.comp (measurable_const.prodMk (start_meas.comp (measurable_const.prodMk measurable_id)))).pow_const q).ennreal_ofReal
      rw [lintegral_const_mul _ mg]
      refine (mul_le_mul_right (start_mom hD z q) _).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc k.hi ^ q * (4 * (2 * q)! * 16 ^ q / dd ^ q) = cs k q * (1 / dd ^ q) := by rw [cs, mul_pow]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (de q) (cs_nonneg ⟨lo0, hi0, c0, c1, δ0, C0⟩ q)
    refine (lintegral_mono z).trans ?_
    rw [lintegral_const, mul_comm]
    exact mul_le_mul_left mass _
  -- one step
  have step : ∀ q : ℕ, 1 ≤ q → ∀ x, Λ x ≤ k.δ → ∫⁻ ζ, ENNReal.ofReal (Λ (two F G x ζ) ^ q) ∂η ≤
      ENNReal.ofReal ((1 - k.c * h) * Λ x ^ q) + ENNReal.ofReal (k.C q * h * J s M h q (k.r q) x.2) := fun q hq x hx => by
    have a := stp x.1 x.2 (by rw [hΛ] at hx; exact hx) q hq
    have Cq := C0 q
    have j0 := J_nonneg s M h q (k.r q) x.2
    have ch : 0 ≤ 1 - k.c * h := by nlinarith
    rw [← ENNReal.ofReal_add (mul_nonneg ch (pow_nonneg (Λ0 x) q)) (by positivity)]
    simp only [hΛ, two]
    exact a
  have ch0 : 0 ≤ k.c * h := by positivity
  have ch1 : k.c * h ≤ 1 := by nlinarith
  have C1 := C0 1
  have Cp := C0 p
  have J1 := mJ_pos M0.le 1 (k.r 1)
  have Jp := mJ_pos M0.le p (k.r p)
  have s1 := cs_nonneg ⟨lo0, hi0, c0, c1, δ0, C0⟩ 1
  have sp := cs_nonneg ⟨lo0, hi0, c0, c1, δ0, C0⟩ p
  have K1 : ∀ m < n, ∫⁻ x, ENNReal.ofReal (k.C 1 * h * J s M h 1 (k.r 1) x.2) ∂lawAt (two F G) η ρ m ≤
      ENNReal.ofReal (k.c * h) * (κ * ENNReal.ofReal (k.C 1 * mJ M 1 (k.r 1) / k.c * e)) := fun m _ => by
    refine (err 1 m).trans (le_of_eq ?_)
    rw [mul_left_comm (ENNReal.ofReal (k.c * h)), ← ENNReal.ofReal_mul ch0]
    congr 2; field_simp
  have start1 : ∫⁻ x, ENNReal.ofReal (Λ x) ∂ρ ≤ κ * ENNReal.ofReal (cs k 1 * e) := by simpa only [pow_one] using sta 1
  have L : ∀ q : ℕ, 1 ≤ q → ∫⁻ x, ENNReal.ofReal (min (Λ x) k.δ) ∂lawAt (two F G) η ρ n ≤
      κ * ENNReal.ofReal (cs k 1 * e) + κ * ENNReal.ofReal (k.C 1 * mJ M 1 (k.r 1) / k.c * e) +
        κ * ENNReal.ofReal (k.δ / k.δ ^ q * (cs k q * e ^ q + n * (k.C q * h * (mJ M q (k.r q) * e ^ q)))) := fun q hq => by
    have Cq := C0 q
    have Jq := mJ_pos M0.le q (k.r q)
    have sq := cs_nonneg ⟨lo0, hi0, c0, c1, δ0, C0⟩ q
    have a := long (n := n) (μ := ρ) (q := q) (j₁ := fun x => ENNReal.ofReal (k.C 1 * h * J s M h 1 (k.r 1) x.2))
      (jq := fun x => ENNReal.ofReal (k.C q * h * J s M h q (k.r q) x.2)) mT mΛ Λ0 δ0 ch0 ch1
      (fun x hx => by simpa only [pow_one] using step 1 le_rfl x hx)
      (fun x hx => (step q hq x hx).trans (by
        gcongr
        nlinarith [mul_nonneg ch0 (pow_nonneg (Λ0 x) q)]))
      K1 (fun m _ => err q m)
    refine a.trans (add_le_add (add_le_add start1 le_rfl) ?_)
    refine (mul_le_mul_right (ENNReal.div_le_div_right (add_le_add_left (sta q) _) _) _).trans (le_of_eq ?_)
    have dq : 0 < k.δ ^ q := by positivity
    rw [← ENNReal.ofReal_natCast n, mul_left_comm (ENNReal.ofReal (n : ℝ)), ← ENNReal.ofReal_mul (Nat.cast_nonneg n), ← mul_add,
      ← ENNReal.ofReal_add (by positivity) (by positivity), mul_div_assoc, ← ENNReal.ofReal_div_of_pos dq, mul_left_comm,
      ← ENNReal.ofReal_mul δ0.le]
    congr 2; ring
  -- the two cases
  have both : ∫⁻ x, ENNReal.ofReal (min (Λ x) k.δ) ∂lawAt (two F G) η ρ n ≤
      κ * ENNReal.ofReal ((2 * cs k 1 + k.C 1 * mJ M 1 (k.r 1) * (1 / k.c + 1)) * e +
        k.δ / k.δ ^ p * (cs k p + k.C p * mJ M p (k.r p)) * (n * h) * e ^ p) := by
    have join : ∀ {x y z w : ℝ}, 0 ≤ x → 0 ≤ y → 0 ≤ z → x + y + z ≤ w →
        κ * ENNReal.ofReal x + κ * ENNReal.ofReal y + κ * ENNReal.ofReal z ≤ κ * ENNReal.ofReal w := fun {x y z w} hx hy hz hw => by
      rw [← mul_add, ← mul_add, ← ENNReal.ofReal_add hx hy, ← ENNReal.ofReal_add (by positivity) hz]
      exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hw) κ
    have nh0 : 0 ≤ (n : ℝ) * h := by positivity
    rcases le_total ((n : ℝ) * h) 1 with c | c
    · refine (L 1 le_rfl).trans (join (by positivity) (by positivity) (by positivity) ?_)
      have a : k.δ / k.δ ^ 1 = 1 := by rw [pow_one, div_self δ0.ne']
      have b : (n : ℝ) * (k.C 1 * h * (mJ M 1 (k.r 1) * e ^ 1)) ≤ k.C 1 * mJ M 1 (k.r 1) * e := by
        calc _ = n * h * (k.C 1 * mJ M 1 (k.r 1) * e) := by ring
          _ ≤ 1 * _ := by gcongr
          _ = _ := one_mul _
      have d : 0 ≤ k.δ / k.δ ^ p * (cs k p + k.C p * mJ M p (k.r p)) * (n * h) * e ^ p := by positivity
      rw [a, one_mul]
      calc _ ≤ cs k 1 * e + k.C 1 * mJ M 1 (k.r 1) / k.c * e + (cs k 1 * e ^ 1 + k.C 1 * mJ M 1 (k.r 1) * e) := by gcongr
        _ = (2 * cs k 1 + k.C 1 * mJ M 1 (k.r 1) * (1 / k.c + 1)) * e := by ring
        _ ≤ _ := le_add_of_nonneg_right d
    · refine (L p p1).trans (join (by positivity) (by positivity) (by positivity) ?_)
      have b : cs k p * e ^ p ≤ cs k p * (n * h) * e ^ p := by
        calc cs k p * e ^ p = cs k p * 1 * e ^ p := by ring
          _ ≤ _ := by gcongr
      have d : 0 ≤ cs k 1 * e + k.C 1 * mJ M 1 (k.r 1) * e := by positivity
      calc _ ≤ cs k 1 * e + k.C 1 * mJ M 1 (k.r 1) / k.c * e +
            k.δ / k.δ ^ p * (cs k p * (n * h) * e ^ p + n * (k.C p * h * (mJ M p (k.r p) * e ^ p))) := by gcongr
        _ = cs k 1 * e + k.C 1 * mJ M 1 (k.r 1) / k.c * e + k.δ / k.δ ^ p * (cs k p + k.C p * mJ M p (k.r p)) * (n * h) * e ^ p := by ring
        _ ≤ _ := by
          have : (2 * cs k 1 + k.C 1 * mJ M 1 (k.r 1) * (1 / k.c + 1)) * e =
            cs k 1 * e + k.C 1 * mJ M 1 (k.r 1) / k.c * e + (cs k 1 * e + k.C 1 * mJ M 1 (k.r 1) * e) := by ring
          linarith
  -- the distance
  have mgap : Measurable fun x : Phase E × (E × E) => ENNReal.ofReal (min 1 (gap x.1 x.2)) := (measurable_const.min gap_meas).ennreal_ofReal
  have conv : ∫⁻ q, ∫⁻ ω, ENNReal.ofReal (min 1 (gap (run F q.1 ω n) (run G (start q) ω n))) ∂draws η ∂μ.prod (stdGaussian E) =
      ∫⁻ x, ENNReal.ofReal (min 1 (gap x.1 x.2)) ∂lawAt (two F G) η ρ n := by
    rw [hρ, ← lawAt_run mT m₀ n mgap]
    simp only [run_two, hs₀]
  have l0 : 0 ≤ 1 / k.lo + 1 / k.δ := by positivity
  rw [conv]
  calc _ ≤ ∫⁻ x, ENNReal.ofReal (1 / k.lo + 1 / k.δ) * ENNReal.ofReal (min (Λ x) k.δ) ∂lawAt (two F G) η ρ n := by
        refine lintegral_mono fun x => ?_
        rw [← ENNReal.ofReal_mul l0]
        exact ENNReal.ofReal_le_ofReal (trunc (gap_nonneg _ _) lo0 δ0 (by rw [hΛ]; exact ge _ _))
    _ = ENNReal.ofReal (1 / k.lo + 1 / k.δ) * ∫⁻ x, ENNReal.ofReal (min (Λ x) k.δ) ∂lawAt (two F G) η ρ n :=
        lintegral_const_mul _ (mΛ.min measurable_const).ennreal_ofReal
    _ ≤ ENNReal.ofReal (1 / k.lo + 1 / k.δ) * _ := mul_le_mul_right both _
    _ = _ := by
        rw [mul_left_comm, ← ENNReal.ofReal_mul l0, ← he, cA, cB]
        congr 2; ring

end RTS.LngClose
