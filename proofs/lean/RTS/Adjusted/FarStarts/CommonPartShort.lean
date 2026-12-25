import RTS.Adjusted.FarStarts.KdkFarTrajectories
import RTS.Adjusted.FarStarts.RandomListInvariance
import RTS.Bias.RandomLength.NearShortLength
import RTS.Bias.ShortTrajectories.ShortNoisyDoeblin

/-!
# A common part of a few steps for short trajectories, any list of sub-moves (paper: `prop:kdk-ergodic`, `prop:short`,
`prop:random-length`)

* `list_short`: a trajectory with nonnegative arcs and the total arc `S ≤ S₀` of the drifts and of the kicks has the properties
  `GapSteer.Short`, with constants that do not depend on the list.
* `minor_len`: for a random list whose length lies in the window `[T₀, (1 + κ/4) T₀]` with a probability of at least `g`, a
  fixed number of steps of the unadjusted chain has a common part on a ball. The constants depend on `T₀`, `g` and the ball
  only.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal

namespace RTS.KergShort

open Sampler FlowSteps ShadowThm ShadowDensity BiasKernel BiasMain BiasTame BiasSource BiasRun BiasPath BiasDrift BiasGauss
  GapSteer
  GapNoisePath GapNoiseDoeblin MixtWord KergFar KergRev

universe u

section paths

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {L : E → ℝ} {m b M Γ γ : ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem posT_list {T : List Sub} (hT : Pos T) : PosT (T.map fun s => (s, ())) := by
  have := posT_word hT zero_le_one ()
  rwa [scale_one] at this

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem list_ex (T : List Sub) (g q : ℝ) : ex (fun _ : Unit => g) (fun _ => q) (T.map fun s => (s, ())) = darc T +
    karc T * (2 * g + q) ∧
    arcs (T.map fun s => (s, ())) = darc T ∧ net (T.map fun s => (s, ())) = dsum T := by
  have := word_ex (fun _ : Unit => g) (fun _ => q) T zero_le_one ()
  simpa only [scale_one, one_mul] using this

theorem gn_clean (ζ : E) : gn (scr L) (fun _ => 0) 1 ζ = fld (scr L) := by
  funext x; unfold gn fld; rw [zero_smul, add_zero, one_mul]

/-- **Short trajectories.** Every list of sub-moves with nonnegative arcs and with the total arc `S ≤ S₀` of the drifts and of
the kicks gives a trajectory with the properties `Short`. The constants do not depend on the list. -/
theorem list_short [Nontrivial E] (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {κ : ℝ} (κ0 : 0 < κ) :
    ∃ S₀ μ δ : ℝ, 0 < S₀ ∧ S₀ ≤ 1 ∧ 0 < μ ∧ 0 < δ ∧ ∀ S, 0 < S → S ≤ S₀ → ∀ T : List Sub, Pos T → dsum T = S → ksum T = S →
      ∀ r : ℝ,
      Short (fun x u => (st (fld (scr L)) T (x, u)).1) S κ r (μ * S) δ := by
  have m0 := h.m0
  have M0 := h.M0
  have c0 : (0:ℝ) ≤ (cod E : ℝ)⁻¹ := by positivity
  have c1 := cod_inv (E := E) hD
  obtain ⟨ν, hν⟩ : ∃ ν, ν = min 1 (m / (4 * M)) := ⟨_, rfl⟩
  have ν0 : 0 < ν := by rw [hν]; positivity
  have ν1 : ν ≤ 1 := by rw [hν]; exact min_le_left _ _
  have ν2 : ν ≤ m / (4 * M) := by rw [hν]; exact min_le_right _ _
  obtain ⟨r₀, hr⟩ : ∃ r₀, r₀ = max (max 1 (4 * b / m)) (max (‖scr L 0‖ / M) (1 / ν)) := ⟨_, rfl⟩
  have r1 : 1 ≤ r₀ := by rw [hr]; exact (le_max_left _ _).trans (le_max_left _ _)
  have r2 : 4 * b / m ≤ r₀ := by rw [hr]; exact (le_max_right _ _).trans (le_max_left _ _)
  have r3 : ‖scr L 0‖ / M ≤ r₀ := by rw [hr]; exact (le_max_left _ _).trans (le_max_right _ _)
  have r4 : 1 / ν ≤ r₀ := by rw [hr]; exact (le_max_right _ _).trans (le_max_right _ _)
  have lz : Lev (fun _ : E => (0 : ℝ)) 0 0 := lev_zero
  have F : ∀ R : ℝ, 0 ≤ R → ∃ C, 0 ≤ C ∧ (∀ y, ‖y‖ ≤ R → ‖fld (scr L) y‖ ≤ C) ∧ ∀ y y', ‖fld (scr L) y - fld (scr L) y'‖ ≤
    C * ‖y - y'‖ :=
    fun R R0 => by
    obtain ⟨C, C0, F⟩ := field_bd h hD (R := R) R0 le_rfl le_rfl
    have := F (fun _ => 0) lz.bd lz.lip 1 zero_le_one one_le_two 0
    simp only [gn_clean, norm_zero, add_zero, mul_one] at this
    exact ⟨C, C0, this⟩
  obtain ⟨C₁, C10, F₁, F₁'⟩ := F 5 (by norm_num)
  obtain ⟨C₂, C20, F₂, -⟩ := F (r₀ + 1) (by linarith)
  obtain ⟨Q₁, hQ₁⟩ : ∃ Q₁, Q₁ = 1 + 3 * C₁ := ⟨_, rfl⟩
  obtain ⟨Q₂, hQ₂⟩ : ∃ Q₂, Q₂ = 1 + 2 * C₂ := ⟨_, rfl⟩
  obtain ⟨Q₃, hQ₃⟩ : ∃ Q₃, Q₃ = 1 + 2 * M := ⟨_, rfl⟩
  have Q10 : 0 < Q₁ := by rw [hQ₁]; positivity
  have Q20 : 0 < Q₂ := by rw [hQ₂]; positivity
  have Q30 : 0 < Q₃ := by rw [hQ₃]; positivity
  obtain ⟨S₀, hS₀⟩ : ∃ S₀, S₀ = min (min 1 (κ / (Q₁ * exp Q₁))) (min (1 / (16 * Q₂)) (ν ^ 2 / (64 * Q₃))) := ⟨_, rfl⟩
  have b1 : S₀ ≤ 1 := by rw [hS₀]; exact (min_le_left _ _).trans (min_le_left _ _)
  have b2 : S₀ ≤ κ / (Q₁ * exp Q₁) := by rw [hS₀]; exact (min_le_left _ _).trans (min_le_right _ _)
  have b3 : S₀ ≤ 1 / (16 * Q₂) := by rw [hS₀]; exact (min_le_right _ _).trans (min_le_left _ _)
  have b4 : S₀ ≤ ν ^ 2 / (64 * Q₃) := by rw [hS₀]; exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨S₀, ν / 4, min (1 / 16) (ν / 8),
    by rw [hS₀]; positivity, b1, by positivity, by positivity, fun S S0 hS T₁ hT dT kT r => ?_⟩
  have S1 : S ≤ 1 := hS.trans b1
  have q1 : S * (Q₁ * exp Q₁) ≤ κ := by have := hS.trans b2; rwa [le_div_iff₀ (by positivity)] at this
  have q2 : S * Q₂ ≤ 1 / 16 := by have := hS.trans b3; rw [le_div_iff₀ (by positivity)] at this; linarith
  have q3 : S * Q₃ ≤ ν ^ 2 / 64 := by have := hS.trans b4; rw [le_div_iff₀ (by positivity)] at this; linarith
  have Qe : S * Q₁ ≤ S * (Q₁ * exp Q₁) := by gcongr; exact le_mul_of_one_le_right Q10.le (one_le_exp Q10.le)
  -- the trajectory
  have da : darc T₁ = S := by rw [hT.dsum, dT]
  have ka : karc T₁ = S := by rw [karc_pos hT, kT]
  obtain ⟨T, hT'⟩ : ∃ T, T = T₁.map fun s => (s, ()) := ⟨_, rfl⟩
  have PT : PosT T := by rw [hT']; exact posT_list hT
  have aT : arcs T = S := by rw [hT', (list_ex T₁ 0 0).2.1, da]
  have nT : net T = S := by rw [hT', (list_ex T₁ 0 0).2.2, dT]
  have eX : ∀ (x : E) (u : Dir E), (st (fld (scr L)) T₁ (x, u)).1 = (Sampler.run (fun _ : Unit => fld (scr L)) T (x, u)).1 :=
    fun x u => by rw [hT']; rfl
  have E₁ : ex (fun _ : Unit => C₁) (fun _ => C₁) T = S * Q₁ := by rw [hT', (list_ex T₁ C₁ C₁).1, da, ka, hQ₁]; ring
  have E₁' : ex (fun _ : Unit => C₁) (fun _ => 0) T ≤ S * Q₁ := by
    rw [hT', (list_ex T₁ C₁ 0).1, da, ka, hQ₁]; have := mul_nonneg S0.le C10; linarith
  have E₂ : ex (fun _ : Unit => C₂) (fun _ => 0) T = S * Q₂ := by rw [hT', (list_ex T₁ C₂ 0).1, da, ka, hQ₂]; ring
  have E₃ : ex (fun _ : Unit => (0:ℝ)) (fun _ => 2 * M) T = S * Q₃ := by rw [hT', (list_ex T₁ 0 (2 * M)).1, da, ka, hQ₃]; ring
  refine ⟨((meas_word h T₁).1.fst).comp (f := fun p : E × Dir E => ((p.1, p.2) : Phase E)) (by fun_prop), fun x u hx => ?_,
    fun x x' u u' hx hx' => ?_, fun x _ => ?_⟩
  · -- close to a straight line
    rw [eX]
    have s := (straight (fun _ => C10) (x₀ := 0) (ρ := 5) (fun _ y hy => F₁ y (by rwa [sub_zero] at hy)) T (x, u)
      (by rw [sub_zero, aT]; simp only; linarith)).2
    rw [aT, nT] at s
    refine s.trans ?_
    rw [mul_comm]
    gcongr
    exact E₁'.trans (Qe.trans q1)
  · -- differences
    rw [eX, eX]
    have s := (run_dev (fun _ => C10) (fun _ => C10) (x₀ := 0) (ρ := 5) (fun _ y hy => F₁ y (by rwa [sub_zero] at hy))
      (fun _ y y' _ _ => F₁' y y') T (x, u) (x', u')
      (by rw [sub_zero, aT]; simp only; linarith) (by rw [sub_zero, aT]; simp only; linarith)).2.1
    rw [aT, nT, E₁] at s
    refine s.trans ?_
    have SQ0 : 0 ≤ S * Q₁ := by positivity
    have ee : exp (S * Q₁) - 1 ≤ κ := by
      have a1 := exp_sub_one (S * Q₁)
      rw [abs_of_nonneg SQ0] at a1
      have a2 : exp (S * Q₁) ≤ exp Q₁ := exp_le_exp.mpr (mul_le_of_le_one_left Q10.le S1)
      calc _ ≤ S * Q₁ * exp (S * Q₁) := (le_abs_self _).trans a1
        _ ≤ S * Q₁ * exp Q₁ := by gcongr
        _ ≤ κ := by linarith
    have n0 := norm_nonneg (x - x')
    have n1 := norm_nonneg ((u : E) - u')
    have e0 : 0 ≤ exp (S * Q₁) - 1 := by have := one_le_exp SQ0; linarith
    calc S * ((exp (S * Q₁) - 1) * (‖x - x'‖ + ‖(u : E) - u'‖)) ≤ S * (κ * (‖x - x'‖ + ‖(u : E) - u'‖)) := by gcongr
      _ = κ * (S * ‖x - x'‖ + S * ‖(u : E) - u'‖) := by ring
      _ ≤ κ * (1 * ‖x - x'‖ + S * ‖(u : E) - u'‖) := by gcongr
      _ = _ := by ring
  · -- inwards
    rcases le_total r₀ ‖x‖ with hx0 | hx0
    · have x0 : 0 < ‖x‖ := by linarith
      obtain ⟨f1, f2⟩ := far h (r1.trans hx0) (by have := r2.trans hx0; rwa [div_le_iff₀ m0] at this)
        (by have := r3.trans hx0; rwa [div_le_iff₀ M0] at this) ν0 ν2
      have sn : 0 < ‖scr L x‖ := lt_of_lt_of_le (by positivity) f1
      let e : Dir E := ⟨‖scr L x‖⁻¹ • scr L x, by simp [norm_smul, inv_mul_cancel₀ sn.ne']⟩
      have he : ‖(e : E)‖ = 1 := norm_dir e
      have se : ‖scr L x‖ • (e : E) = scr L x := by
        change ‖scr L x‖ • (‖scr L x‖⁻¹ • scr L x) = scr L x
        rw [smul_smul, mul_inv_cancel₀ sn.ne', one_smul]
      refine ⟨e, fun u hu => le_max_of_le_right ?_⟩
      have hu8 : ‖(u : E) - e‖ ≤ ν / 8 := hu.trans (min_le_right _ _)
      have dvu : dv (e : E) u ≤ ν ^ 2 / 64 := by
        have : ‖(u : E) - e‖ ^ 2 = 2 * dv (e : E) u := by rw [norm_sub_sq_real, norm_dir, norm_dir]; unfold dv; ring
        have : ‖(u : E) - e‖ ^ 2 ≤ (ν / 8) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu8 2
        nlinarith
      have st' := (steer he (g := fun _ : Unit => fld (scr L)) (ε := fun _ => 2 * M) (fun _ => by positivity) (x₀ := x) (ρ :=
        S) (fun _ y hy => by
        have nd := near_dir h hD lz zero_le_one one_le_two se 0 y (hy.trans S1)
        rw [gn_clean, norm_zero, add_zero, add_zero, mul_one] at nd
        exact ⟨1 * (cod E : ℝ)⁻¹ * ‖scr L x‖, mul_nonneg (mul_nonneg zero_le_one c0) (norm_nonneg _), nd⟩) T PT (x, u)
          (by rw [sub_self, norm_zero, zero_add, aT])).2
      rw [nT, ← eX, E₃] at st'
      have dl : ‖(st (fld (scr L)) T₁ (x, u)).1 - x‖ ≤ S := by rw [← da]; exact st_move _ T₁ (x, u)
      have sh := shorten (x := x) he S0 ν0 ν1 (by
        refine le_trans ?_ (r4.trans hx0); gcongr) f2 dl (st'.trans (by
          have : dv (e : E) u + S * Q₃ ≤ ν ^ 2 / 32 := by linarith
          calc _ ≤ S * (ν ^ 2 / 32) := by gcongr
            _ = _ := by ring))
      rw [add_sub_cancel] at sh
      linarith
    · obtain ⟨e, he⟩ := BiasShoot.direction x
      refine ⟨-e, fun u hu => ?_⟩
      have p := (straight (fun _ => C20) (x₀ := 0) (ρ := r₀ + 1) (fun _ y hy => F₂ y (by rwa [sub_zero] at hy)) T (x, u)
        (by rw [sub_zero, aT]; simp only; linarith)).2
      rw [aT, nT, ← eX, E₂] at p
      have g : ‖(st (fld (scr L)) T₁ (x, u)).1 - x - S • (u : E)‖ ≤ 1 / 16 * S := by
        refine p.trans ?_
        rw [mul_comm]; gcongr
      have w : ‖x - S • (e : E)‖ = |‖x‖ - S| := by
        conv_lhs => rw [he]
        rw [← sub_smul, norm_smul, norm_dir, mul_one, Real.norm_eq_abs]
      have hu' : ‖(u : E) + e‖ ≤ 1 / 16 := by
        have : (u : E) - ((-e : Dir E) : E) = u + e := by change (u : E) - (-(e : E)) = _; abel
        rw [this] at hu; exact hu.trans (min_le_left _ _)
      have n : ‖(st (fld (scr L)) T₁ (x, u)).1‖ ≤ ‖(st (fld (scr L)) T₁ (x, u)).1 - x - S • (u : E)‖ + ‖x - S • (e : E)‖ +
        ‖S • ((u : E) + e)‖ := by
        calc ‖(st (fld (scr L)) T₁ (x, u)).1‖ = ‖((st (fld (scr L)) T₁ (x, u)).1 - x - S • (u : E)) + (x - S • (e : E)) +
               S • ((u : E) + e)‖ := by congr 1; module
          _ ≤ _ := norm_add₃_le
      rw [norm_smul, Real.norm_of_nonneg S0.le, w] at n
      have w2 : S * ‖(u : E) + e‖ ≤ S * (1 / 16) := by gcongr
      rcases le_total S ‖x‖ with hs | hs
      · rw [abs_of_nonneg (by linarith)] at n
        refine le_max_of_le_right ?_
        have : ν / 4 * S ≤ 1 / 4 * S := by gcongr
        linarith
      · rw [abs_of_nonpos (by linarith)] at n
        exact le_max_of_le_left (by linarith [norm_nonneg x])

end paths

section minor

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [Nontrivial E] {L : E → ℝ} {m b M Γ γ : ℝ}

/-- **A common part of a few steps**, for random lists whose length lies in a window with a positive probability. -/
theorem minor_len (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) : ∃ κ S₀ : ℝ, 0 < κ ∧ κ ≤ 1 / 8 ∧ 0 < S₀ ∧ ∀ T₀,
    0 < T₀ → T₀ ≤ S₀ →
    ∀ r g : ℝ, 5 / 4 * T₀ ≤ r → 0 < g → ∃ (n₀ : ℕ) (ε : ℝ), 1 ≤ n₀ ∧ 0 < ε ∧ ∀ (ι : Type u) [MeasurableSpace ι] [Countable ι]
      [MeasurableSingletonClass ι] (P : Measure ι) [IsProbabilityMeasure P] (T : ι → List Sub), (∀ i, Pos (T i) ∧ ksum (T i)
        = dsum (T i)) →
        ENNReal.ofReal g ≤ P {i | T₀ ≤ dsum (T i) ∧ dsum (T i) ≤ (1 + κ / 4) * T₀} →
          ∃ ν : Measure E, ENNReal.ofReal ε ≤ ν univ ∧ ∀ x, ‖x‖ ≤ r → ν ≤ (ker ((unif E).prod P) (wF L T) ^ n₀) x := by
  obtain ⟨κ, κ0, κ8, dob⟩ := doeblin_noise (E := E) hD
  obtain ⟨S₀, μ, δ, S0, S1, μ0, δ0, F⟩ := list_short h hD (show 0 < κ / 4 by positivity)
  refine ⟨κ, S₀ / 2, κ0, κ8, by positivity, fun T₀ T0 hT₀ r g hr g0 => ?_⟩
  obtain ⟨n₀, ε, n1, ε0, H⟩ := dob r (min μ (1 / 2) * T₀) (min δ (1 / 16)) g (by linarith) (by positivity) (by positivity) g0
  refine ⟨n₀, ε, n1, ε0, fun ι _ _ _ P _ T hT hP => ?_⟩
  refine H ι P T₀ (fun i x u => (st (fld (scr L)) (T i) (x, u)).1) _ T0 hr (meas_w h T).1 (Set.to_countable _).measurableSet hP
    fun i hi => ?_
  obtain ⟨h1, h2⟩ := hi
  have h3 : κ / 4 * T₀ ≤ 1 * T₀ := by gcongr; linarith
  exact VaryShort.shift κ0 κ8 μ0 T0 h1 h2 (F _ (T0.trans_le h1) (by linarith) (T i) (hT i).1 rfl (hT i).2 r)

end minor

end RTS.KergShort
