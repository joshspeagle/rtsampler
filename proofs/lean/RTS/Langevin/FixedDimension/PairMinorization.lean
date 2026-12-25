import RTS.Langevin.FixedDimension.ReachOneBall
/-!
# The uniform lower bound for the pair (part of `res:finiteD`(i))

There is a number of steps `j ≤ J/h` after which the law of the pair dominates one measure of mass at least `ε` for all starts
with `e^{λ|x|} ≤ R`. The constants `J`, `ε` do not depend on `h ≤ h₀` (`minor`).
-/
open MeasureTheory Measure Real ProbabilityTheory Metric
open scoped RealInnerProductSpace ENNReal

namespace RTS.FinDMinor
open Sampler AvgKick BiasHarris FinDBase FinDCoord FinDLoc FinDLocal FinDChain FinDPole FinDPair FinDReach
  NoisyStep TextNoiseSym FinDDrift

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem sin_at (Q : ℝ) {G : ℝ} (G0 : 0 < G) : √(Q ^ 2 + G) * sin (arctan (Q / √G)) = Q := by
  have r : 0 < √G := sqrt_pos.mpr G0
  have e : 1 + (Q / √G) ^ 2 = (Q ^ 2 + G) / G := by rw [div_pow, sq_sqrt G0.le]; field_simp; ring
  have k : 0 < Q ^ 2 + G := by positivity
  have k1 := (sqrt_pos.mpr k).ne'
  rw [sin_arctan, e, sqrt_div k.le]
  field_simp

/-- A state away from the poles in the coordinates `(ψ, R)`. -/
theorem obs_ch {y : E × Dir E} (h : 0 < qs y) : obs y = ch (arctan (Qs y / √(qs y)), ‖y.1‖ ^ 2) := by
  have e : ‖y.1‖ ^ 2 = Qs y ^ 2 + qs y := by unfold qs; ring
  have : ch (arctan (Qs y / √(qs y)), ‖y.1‖ ^ 2) = (‖y.1‖ ^ 2, Qs y) := by
    rw [ch]; simp only
    rw [e, sin_at _ h]
  rw [this]; rfl

theorem angle {y : E × Dir E} {c M : ℝ} (c0 : 0 < c) (h : c ≤ qs y) (hM : ‖y.1‖ ≤ M) : |arctan (Qs y / √(qs y))| ≤
    arctan (M / √c) := by
  have s0 := sqrt_pos.mpr c0
  have s1 : √c ≤ √(qs y) := sqrt_le_sqrt h
  have a : |Qs y / √(qs y)| ≤ M / √c := by
    rw [abs_div, abs_of_pos (s0.trans_le s1)]
    have := (abs_Qs y).trans hM
    have := (abs_nonneg _).trans this
    gcongr
  obtain ⟨a1, a2⟩ := abs_le.mp a
  rw [abs_le, ← arctan_neg]
  exact ⟨arctan_strictMono.monotone a1, arctan_strictMono.monotone a2⟩

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {u n : Dir E}

/-- **Uniform lower bound.** -/
theorem minor (hE : 2 ≤ Module.finrank ℝ E) (hun : ⟪(u : E), (n : E)⟫ = 0) {g κ lam : ℝ} (g0 : 0 < g) (κ0 : 0 ≤ κ) (l0 : 0 < lam)
    (R : ℝ) :
    ∃ J ε h₀ : ℝ, 0 ≤ J ∧ 0 < ε ∧ 0 < h₀ ∧ ∀ h, 0 < h → h ≤ h₀ → ∃ j : ℕ, (j : ℝ) ≤ J / h ∧ ∃ ν : Measure (ℝ × ℝ),
        ENNReal.ofReal ε ≤ ν Set.univ ∧
      ∀ z, VQ u n lam z ≤ R → ν ≤ (QK u n h √(g * h) (κ * h) ^ j) z := by
  obtain ⟨ϱ, hϱ⟩ : ∃ ϱ, ϱ = |Real.log R| / lam := ⟨_, rfl⟩
  have ϱ0 : 0 ≤ ϱ := by rw [hϱ]; positivity
  obtain ⟨ra, pl, hl, ra0, pl0, hl0, hl1, LV⟩ := leave hE κ0 g0 ϱ0
  obtain ⟨rb, hrb⟩ : ∃ rb, rb = (ϱ + 2) ^ 2 + ra := ⟨_, rfl⟩
  have hab : ra ≤ rb := by rw [hrb]; linarith [sq_nonneg (ϱ + 2)]
  have rb0 : 0 < rb := ra0.trans_le hab
  obtain ⟨ψ₁, hψ₁⟩ : ∃ ψ₁, ψ₁ = arctan ((ϱ + 2) / √ra) := ⟨_, rfl⟩
  have s0 := sqrt_pos.mpr ra0
  have ψ0 : 0 ≤ ψ₁ := by rw [hψ₁]; exact arctan_nonneg.mpr (by positivity)
  have ψ1 : ψ₁ < π / 2 := by rw [hψ₁]; exact arctan_lt_pi_div_two _
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = min ((π / 2 - ψ₁) / 4) (ra / 8) := ⟨_, rfl⟩
  have μ0 : 0 < μ := by rw [hμ]; exact lt_min (by linarith) (by linarith)
  have μ1 : μ ≤ (π / 2 - ψ₁) / 4 := by rw [hμ]; exact min_le_left _ _
  have μ2 : μ ≤ ra / 8 := by rw [hμ]; exact min_le_right _ _
  obtain ⟨ε, θ₀, ε0, θ00, θ01, LM⟩ := local_min hun (by omega) g0 κ (ψ₂ := (ψ₁ + π / 2) / 2) (Ra := ra / 4) (Rb := 4 * rb)
      (by linarith)
    (by linarith) (by linarith) (by linarith) μ0
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = Lp ra rb := ⟨_, rfl⟩
  have Λ0 : 1 ≤ Λ := by
    have : 0 ≤ 2 * (1 / √(ra / 2) + √(2 * rb)) := by positivity
    have e : Λ = 1 + 2 * (1 / √(ra / 2) + √(2 * rb)) := hΛ
    rw [e]; linarith
  have sb := sqrt_pos.mpr (by linarith : 0 < 2 * rb)
  obtain ⟨θ₁, hθ₁⟩ : ∃ θ₁, θ₁ = min (θ₀ / 2) (min (μ / 2) (ra / ((16 * ψ₁ + 16) * √(2 * rb)))) := ⟨_, rfl⟩
  have t0 : 0 < θ₁ := by rw [hθ₁]; positivity
  have t1 : 2 * θ₁ ≤ θ₀ := by
    have : θ₁ ≤ θ₀ / 2 := by rw [hθ₁]; exact min_le_left _ _
    linarith
  have t2 : 2 * θ₁ ≤ μ := by
    have : θ₁ ≤ μ / 2 := by rw [hθ₁]; exact (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have t3 : θ₁ * ((16 * ψ₁ + 16) * √(2 * rb)) ≤ ra := by
    have : θ₁ ≤ ra / ((16 * ψ₁ + 16) * √(2 * rb)) := by rw [hθ₁]; exact (min_le_right _ _).trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity)] at this
  have t4 : θ₁ ≤ 1 := by linarith
  obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = ⌈2 * ψ₁ / θ₁⌉₊ + 1 := ⟨_, rfl⟩
  obtain ⟨M₂, hM₂⟩ : ∃ M₂, M₂ = ⌈4 * rb / θ₁ ^ 3⌉₊ + 1 := ⟨_, rfl⟩
  have a1 : 2 * ψ₁ ≤ M₁ * θ₁ := by
    have := Nat.le_ceil (2 * ψ₁ / θ₁)
    rw [div_le_iff₀ t0] at this
    rw [hM₁]; push_cast; linarith
  have a2 : M₁ * θ₁ ≤ 2 * ψ₁ + 2 * θ₁ := by
    have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * ψ₁ / θ₁)).le
    have h5 := mul_le_mul_of_nonneg_right this t0.le
    have e : (2 * ψ₁ / θ₁ + 1) * θ₁ = 2 * ψ₁ + θ₁ := by field_simp
    rw [e] at h5
    rw [hM₁]; push_cast; linarith
  have a3 : 4 * rb ≤ M₂ * θ₁ ^ 3 := by
    have := Nat.le_ceil (4 * rb / θ₁ ^ 3)
    rw [div_le_iff₀ (by positivity)] at this
    have k : 0 < θ₁ ^ 3 := by positivity
    rw [hM₂]; push_cast; linarith
  refine ⟨2 * (M₂ + M₁) + 2, pl * (ε / (Λ + 1) ^ 2) ^ (M₁ + M₂), min hl (θ₁ ^ 4),
      by positivity, by positivity, by positivity, fun h h0 hh => ?_⟩
  have h1 : h ≤ hl := hh.trans (min_le_left _ _)
  have h2 : h ≤ θ₁ ^ 4 := hh.trans (min_le_right _ _)
  have h3 : h ≤ θ₁ ^ 2 := by
    refine h2.trans ?_
    calc θ₁ ^ 4 = θ₁ ^ 2 * θ₁ ^ 2 := by ring
      _ ≤ θ₁ ^ 2 * 1 := by gcongr; exact pow_le_one₀ t0.le t4
      _ = _ := mul_one _
  -- the scale
  obtain ⟨N, hN⟩ : ∃ N, N = ⌈θ₁ ^ 2 / h⌉₊ := ⟨_, rfl⟩
  have n1 : θ₁ ^ 2 ≤ N * h := by
    have := Nat.le_ceil (θ₁ ^ 2 / h)
    rwa [div_le_iff₀ h0, ← hN] at this
  have n2 : N * h ≤ 2 * θ₁ ^ 2 := by
    have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ θ₁ ^ 2 / h)).le
    have h5 := mul_le_mul_of_nonneg_right this h0.le
    have e : (θ₁ ^ 2 / h + 1) * h = θ₁ ^ 2 + h := by field_simp
    rw [e, ← hN] at h5; linarith
  have Nh0 : 0 < N * h := lt_of_lt_of_le (by positivity) n1
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = √(N * h) := ⟨_, rfl⟩
  have θ0 : 0 < θ := by rw [hθ]; exact sqrt_pos.mpr Nh0
  have θ2 : N * h = θ ^ 2 := by rw [hθ, sq_sqrt Nh0.le]
  have b1 : θ₁ ≤ θ := by rw [hθ]; exact le_sqrt_of_sq_le n1
  have b2 : θ ≤ 2 * θ₁ := by
    rw [hθ]; refine sqrt_le_iff.mpr ⟨by positivity, n2.trans ?_⟩
    rw [mul_pow]; linarith [sq_nonneg θ₁]
  have b3 : θ ≤ 1 := by linarith
  have h4 : h ≤ θ ^ 4 := h2.trans (by gcongr)
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = θ / (2 * (Λ + 1)) := ⟨_, rfl⟩
  have δ0 : 0 < δ := by rw [hδ]; positivity
  have δ1 : (Λ + 1) * δ = θ / 2 := by rw [hδ]; field_simp
  have δ2 : δ ≤ μ := by nlinarith
  have one := fun c c' (hc : Adm ψ₁ ra rb θ c) (hcc : ‖c' - tg θ c‖ ≤ θ / 2) =>
    one_go (P := QK u n h √(g * h) (κ * h) ^ N) (ψ₂ := (ψ₁ + π / 2) / 2) (μ := μ) θ0 b3 ra0 hab δ0.le
        (by rw [← hΛ]; exact δ1.le) δ2 (by linarith)
      (by linarith) (LM θ θ0 (b2.trans t1) N h h0 θ2 h4) hc hcc
  have c1 : ψ₁ ≤ M₁ * (θ / 2) := by
    have : M₁ * θ₁ ≤ M₁ * θ := by gcongr
    linarith
  have c2 : M₁ * (θ ^ 2 * (2 * √(2 * rb))) ≤ ra / 2 := by
    calc _ = M₁ * θ ^ 2 * (2 * √(2 * rb)) := by ring
      _ ≤ M₁ * (2 * θ₁ ^ 2) * (2 * √(2 * rb)) := by gcongr; rw [← θ2]; exact n2
      _ = (M₁ * θ₁) * θ₁ * (4 * √(2 * rb)) := by ring
      _ ≤ (2 * ψ₁ + 2 * θ₁) * θ₁ * (4 * √(2 * rb)) := by gcongr
      _ ≤ (2 * ψ₁ + 2 * 1) * θ₁ * (4 * √(2 * rb)) := by gcongr
      _ = θ₁ * ((16 * ψ₁ + 16) * √(2 * rb)) / 2 := by ring
      _ ≤ _ := by gcongr
  have c3 : 2 * rb ≤ θ ^ 2 * (M₂ * (θ / 2)) := by
    have : M₂ * θ₁ ^ 3 ≤ M₂ * θ ^ 3 := by gcongr
    have e : θ ^ 2 * (M₂ * (θ / 2)) = M₂ * θ ^ 3 / 2 := by ring
    rw [e]; linarith
  have M10 : 1 ≤ M₁ := by omega
  have M20 : 1 ≤ M₂ := by omega
  have all := fun ψ R' (hψ : |ψ| ≤ ψ₁) (r1 : ra ≤ R') (r2 : R' ≤ rb) => go_all θ0 ra0 hab δ0.le ψ0 one M10 M20 c1 c2 c3 hψ r1 r2
  obtain ⟨e, he⟩ : ∃ e, e = ENNReal.ofReal (ε / θ ^ 2) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = ENNReal.ofReal (4 * δ ^ 2) := ⟨_, rfl⟩
  rw [← he, ← hv] at all
  obtain ⟨ν₀, hν₀⟩ : ∃ ν₀, ν₀ = (kp e v M₁ * v * kp e v M₂) •
      ((volume.restrict (closedBall ((0 : ℝ), ra / θ ^ 2) δ)).map (chs θ)) := ⟨_, rfl⟩
  rw [← hν₀] at all
  obtain ⟨N₁, hN₁⟩ : ∃ N₁, N₁ = ⌈1 / h⌉₊ := ⟨_, rfl⟩
  have N10 : 0 < N₁ := by rw [hN₁]; exact Nat.ceil_pos.mpr (by positivity)
  have N11 : N₁ * h ≤ 2 := by
    have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 1 / h)).le
    have h5 := mul_le_mul_of_nonneg_right this h0.le
    have e : (1 / h + 1) * h = 1 + h := by field_simp
    rw [e, ← hN₁] at h5; linarith
  refine ⟨N * (M₂ + M₁) + N₁, ?_, ENNReal.ofReal pl • ν₀, ?_, fun z hz => ?_⟩
  · rw [le_div_iff₀ h0]
    push_cast
    have : θ₁ ^ 2 ≤ 1 := pow_le_one₀ t0.le t4
    have k : (N * h) * ((M₂ : ℝ) + M₁) ≤ 2 * (M₂ + M₁) := by gcongr; linarith
    calc _ = (N * h) * ((M₂ : ℝ) + M₁) + N₁ * h := by ring
      _ ≤ _ := by linarith
  · have m : ν₀ Set.univ = (e * v) ^ (M₁ + M₂) := by
      rw [hν₀, Measure.smul_apply, Measure.map_apply (measurable_chs θ) MeasurableSet.univ, Set.preimage_univ,
          Measure.restrict_apply_univ,
        vol_ball _ δ0.le, ← hv, smul_eq_mul, kp_add _ _ M10 M20]
    have ev : e * v = ENNReal.ofReal (ε / (Λ + 1) ^ 2) := by
      rw [he, hv, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [hδ]; field_simp; norm_num
    rw [Measure.smul_apply, m, ev, smul_eq_mul, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul pl0.le]
  · -- the start is bounded
    have hz' : ‖(sec u n z).1‖ ≤ ϱ := by
      have k : exp (lam * ‖(sec u n z).1‖) ≤ R := hz
      have R0 : 0 < R := (exp_pos _).trans_le k
      have := (le_log_iff_exp_le R0).mpr k
      rw [hϱ, le_div_iff₀ l0]
      linarith [le_abs_self (Real.log R)]
    have lv := LV h h0 h1 (sec u n z) hz'
    rw [← hN₁] at lv
    obtain ⟨r, hr⟩ : ∃ r, N₁ = r + 1 := ⟨N₁ - 1, by omega⟩
    have im : (QK u n h √(g * h) (κ * h) ^ N₁) z = ((PK E h √(g * h) (κ * h) ^ N₁) (sec u n z)).map obs := by
      rw [hr]; exact QK_pow hun h _ _ r z
    rw [pow_add_apply, pow_mul, im]
    refine Measure.le_iff.mpr fun A hA => ?_
    have mk : Measurable fun z => ((QK u n h √(g * h) (κ * h) ^ N) ^ (M₂ + M₁)) z A := Kernel.measurable_coe _ hA
    rw [Measure.bind_apply hA (Kernel.aemeasurable _), lintegral_map mk StepMoments.measurable_obs, Measure.smul_apply,
        smul_eq_mul]
    obtain ⟨G, hG⟩ : ∃ G : Set (E × Dir E), G = {y | ra ≤ qs y ∧ ‖y.1‖ ≤ ϱ + 2} := ⟨_, rfl⟩
    have mG : MeasurableSet G := by
      rw [hG]
      exact (measurableSet_le measurable_const measurable_qs).inter (measurableSet_le measurable_fst.norm measurable_const)
    rw [← hG] at lv
    calc _ ≤ (PK E h √(g * h) (κ * h) ^ N₁) (sec u n z) G * ν₀ A := by gcongr
      _ = ∫⁻ _y in G, ν₀ A ∂(PK E h √(g * h) (κ * h) ^ N₁) (sec u n z) := by rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ y in G, ((QK u n h √(g * h) (κ * h) ^ N) ^ (M₂ + M₁)) (obs y) A ∂(PK E h √(g * h) (κ * h) ^ N₁) (sec u n z) := by
        refine setLIntegral_mono' mG fun y hy => ?_
        rw [hG] at hy
        rw [obs_ch (ra0.trans_le hy.1)]
        refine all _ _ ?_ (hy.1.trans (qs_le y)) ?_ A
        · rw [hψ₁]; exact angle ra0 hy.1 hy.2
        · rw [hrb]
          have := pow_le_pow_left₀ (norm_nonneg _) hy.2 2
          linarith
      _ ≤ _ := setLIntegral_le_lintegral _ _

end RTS.FinDMinor
