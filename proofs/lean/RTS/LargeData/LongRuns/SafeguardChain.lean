import RTS.LargeData.LongRuns.GuardedChainEveryNumber

/-!
# The chain with a safeguard (paper: `prop:long-runs`)

The safeguard is a rule that the user of the algorithm can apply. The chain returns to the point `q₀`, with velocity zero, when its midpoint leaves the ball of radius `r'` around `q₀`.
The point `q₀` is within `C e` of the mode.

* `veloc`: the fourth moment of the velocity;
* `guarded`: the fourth moments of the chain with the safeguard, for every number of steps, and the probability that the safeguard is used in the next `j` steps.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal

namespace RTS.BigLongSafe

open BigDefs BigLongPos BigLongDrift BigLongGuard BigLongRun GrowRuns
open ChainStep (mid)
open CostSequential (draws)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {C α b₀ l : ℝ}

/-- The fourth moment of the velocity of the guarded chain after `k` steps. -/
theorem veloc (α0 : 0 < α) : ∃ L₂ : ℝ, 0 ≤ L₂ ∧
    ∀ {B : Type*} [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B] {p : B → ℝ} {H : E →L[ℝ] E} {s : E → E} {n : B → E → E} {K : B → E → E →L[ℝ] E}
    {m q₀ : E} {h c σ e : ℝ}, Cmp p H s n K m q₀ h c σ e C α → ∀ (ν : Measure B) [IsProbabilityMeasure ν], (∀ b, ν.real {b} = p b) → ∀ {S : Set (E × E)}, MeasurableSet S →
    ∀ {F : E × E → B × E → E × E}, (Measurable fun q : (E × E) × (B × E) => F q.1 q.2) → (∀ z ∈ S, ∀ w, F z w = F1 s n K h c σ z w) →
    ∀ {R : ℝ}, 0 ≤ R → ∀ (μ : Measure (E × E)) [IsProbabilityMeasure μ] {i : E × E → E × E}, Measurable i → (∀ z, ‖(i z).2‖ ≤ R) → ∀ k : ℕ,
    ∫⁻ o, ENNReal.ofReal (‖(run (gd S (q₀, 0) F) (i o.1) o.2 k).2‖ ^ 4) ∂μ.prod (draws (ν.prod (stdGaussian E))) ≤ ENNReal.ofReal ((1 - α / 4) ^ k * R ^ 4 + L₂) := by
  obtain ⟨L, L0, vl⟩ := BigLongPow.vel (E := E) 2 (C := C) α0
  refine ⟨L / (α / 4), by positivity, ?_⟩
  intro B _ _ _ p H s n K m q₀ h c σ e D ν _ hν S mS F mF hF R R0 μ _ i mi hi k
  have a1 := D.α1
  exact moments (z₀ := ((q₀, 0) : E × E)) (V := fun z : E × E => ‖z.2‖ ^ 4) (a := α / 4) (b := L) (G₀ := R ^ 4) mS mF (continuous_snd.norm.pow 4).measurable
    (fun z => by positivity) (by simp) (by positivity) (by linarith) L0 (by positivity) (fun z hz => by simp only [hF z hz]; exact vl D ν hν z) mi (by
      calc _ ≤ ∫⁻ _ω, ENNReal.ofReal (R ^ 4) ∂μ := lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hi ω) 4)
        _ = _ := by rw [lintegral_const, measure_univ, mul_one]) k

/-- **The chain with a safeguard, for every number of steps.** The numbers `r`, `a` and `A₀` depend on `q`, on the dimension and on the constants of the comparison. The radius `r'` of
the safeguard is at most `r`, and its square is at least `A₀ e`. The start is in the ball of radius `r'` around `q₀`, its midpoint is within `R e` of the mode, and its velocity is at most
`R`. Let `X = (1 + R) ^ (4 (q + 1))`.
* After `k` steps the fourth moments are at most `A₀ (1 + X (1 - a e ^ 2) ^ k)`.
* A run of `j` steps from the law after `k` steps uses the safeguard with a probability of at most `A₀ (1 + X (1 - a e ^ 2) ^ k) j (e / r') ^ (2 (q + 1))`.
* A run of `j` steps from the start uses the safeguard with a probability of at most `A₀ (1 + X) j (e / r') ^ (2 (q + 1))`. -/
theorem guarded (q : ℕ) (hq : 1 ≤ q) (α0 : 0 < α) (b0 : 0 < b₀) (l0 : 0 < l) : ∃ r a A₀ : ℝ, 0 < r ∧ r ≤ 1 ∧ 0 < a ∧ a ≤ 1 ∧ 1 ≤ A₀ ∧
    ∀ {B : Type*} [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B] {p : B → ℝ} {H : E →L[ℝ] E} {s : E → E} {n : B → E → E} {K : B → E → E →L[ℝ] E}
    {m q₀ : E} {h c σ e : ℝ}, Cmp p H s n K m q₀ h c σ e C α → Low H h e b₀ l → ∀ (ν : Measure B) [IsProbabilityMeasure ν], (∀ b, ν.real {b} = p b) →
    ∀ r' : ℝ, 0 < r' → r' ≤ r → A₀ * e ≤ r' ^ 2 →
    ∀ {F : E × E → B × E → E × E}, (Measurable fun q : (E × E) × (B × E) => F q.1 q.2) → (∀ z ∈ ball h m (2 * r'), ∀ w, F z w = F1 s n K h c σ z w) →
    ∀ {R : ℝ}, 0 ≤ R → ∀ (μ : Measure (E × E)) [IsProbabilityMeasure μ] {i : E × E → E × E}, Measurable i → (∀ z, i z ∈ reg h q₀ m r' R e) →
    (∀ k : ℕ, ∫⁻ o, ENNReal.ofReal ((‖mid h (run (gd (ball h q₀ r') (q₀, 0) F) (i o.1) o.2 k) - m‖ / e) ^ 4 +
        ‖(run (gd (ball h q₀ r') (q₀, 0) F) (i o.1) o.2 k).2‖ ^ 4) ∂μ.prod (draws (ν.prod (stdGaussian E))) ≤
          ENNReal.ofReal (A₀ * (1 + (1 + R) ^ (4 * (q + 1)) * (1 - a * e ^ 2) ^ k))) ∧
    (∀ k j : ℕ, (((μ.prod (draws (ν.prod (stdGaussian E)))).map fun o => run (gd (ball h q₀ r') (q₀, 0) F) (i o.1) o.2 k).prod (draws (ν.prod (stdGaussian E))))
        {o | run F o.1 o.2 j ≠ run (gd (ball h q₀ r') (q₀, 0) F) o.1 o.2 j} ≤
          ENNReal.ofReal (A₀ * (1 + (1 + R) ^ (4 * (q + 1)) * (1 - a * e ^ 2) ^ k) * j * (e / r') ^ (2 * (q + 1)))) ∧
    ∀ j : ℕ, μ.prod (draws (ν.prod (stdGaussian E))) {o | run F (i o.1) o.2 j ≠ run (gd (ball h q₀ r') (q₀, 0) F) (i o.1) o.2 j} ≤
          ENNReal.ofReal (A₀ * (1 + (1 + R) ^ (4 * (q + 1))) * j * (e / r') ^ (2 * (q + 1))) := by
  by_cases C1 : 1 ≤ C
  swap
  · exact ⟨1, 1, 1, one_pos, le_rfl, one_pos, le_rfl, le_rfl, fun D => absurd D.C1 C1⟩
  have C0 : 0 < C := by linarith
  obtain ⟨r, Λ, c₂, C₂, r0, r1, Λ1, c20, c2a, C20, dr⟩ := drift (E := E) q (C := C) α0 b0 l0
  obtain ⟨L₂, L20, vl⟩ := veloc (E := E) (C := C) α0
  have Λ0 : 0 ≤ Λ := by linarith
  obtain ⟨M₁, hM₁⟩ : ∃ M₁ : ℝ, M₁ = 2 ^ (2 * (q + 1)) * ((1 / l) ^ (q + 1) + (C / α) ^ (2 * (q + 1))) := ⟨_, rfl⟩
  have M10 : 0 ≤ M₁ := by rw [hM₁]; positivity
  obtain ⟨G₀, hG₀⟩ : ∃ G₀ : ℝ, G₀ = (C * (1 + C / α) ^ 2) ^ (q + 1) + Λ := ⟨_, rfl⟩
  have G00 : 0 ≤ G₀ := by rw [hG₀]; positivity
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = G₀ * (1 + C) ^ (4 * (q + 1)) := ⟨_, rfl⟩
  have g0 : 0 ≤ g := by rw [hg]; positivity
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = 4 * (C₂ / c₂) + 1 := ⟨_, rfl⟩
  have κ0 : 0 ≤ κ := by rw [hκ]; positivity
  obtain ⟨D₀, hD₀⟩ : ∃ D₀ : ℝ, D₀ = M₁ * 2 ^ (2 * (q + 1)) := ⟨_, rfl⟩
  have D00 : 0 ≤ D₀ := by rw [hD₀]; positivity
  obtain ⟨A₀, hA₀⟩ : ∃ A₀, A₀ = 1 + 2 * C + 4 * (g * D₀) / c₂ + (M₁ * κ + M₁ + 1 + L₂ + M₁ * G₀) + D₀ * (2 * κ + C₂ + 1 + G₀) := ⟨_, rfl⟩
  have p1 : 0 ≤ 4 * (g * D₀) / c₂ := by positivity
  have p2 : 0 ≤ D₀ * (2 * κ + C₂ + 1 + G₀) := by positivity
  have p3 : 0 ≤ M₁ * κ := by positivity
  have p4 : 0 ≤ M₁ * G₀ := by positivity
  have A1 : 1 ≤ A₀ := by rw [hA₀]; linarith
  have A2 : 2 * C ≤ A₀ := by rw [hA₀]; linarith
  have A3 : 4 * (g * D₀) ≤ A₀ * c₂ := by rw [← div_le_iff₀ c20, hA₀]; linarith
  have A4 : D₀ * (2 * κ + C₂ + 1 + G₀) ≤ A₀ := by rw [hA₀]; linarith
  have A5 : M₁ * κ + M₁ + 1 + L₂ ≤ A₀ := by rw [hA₀]; linarith
  have A6 : M₁ * G₀ + 1 ≤ A₀ := by rw [hA₀]; linarith
  refine ⟨r / 2, min (c₂ / 2) 1, A₀, by positivity, by linarith, lt_min (by positivity) one_pos, min_le_right _ _, A1, ?_⟩
  intro B _ _ _ p H s n K m q₀ h c σ e D L ν _ hν r' r'0 r'r he F mF hF R R0 μ _ i mi hi
  have e0 := D.e0
  have a1 := D.α1
  have e2 : e ^ 2 ≤ 1 := pow_le_one₀ e0.le D.e1
  have ce : c₂ * e ^ 2 ≤ α / 8 * 1 := by gcongr
  have c21 : min (c₂ / 2) 1 = c₂ / 2 := min_eq_left (by linarith)
  rw [c21]
  have r'1 : r' ≤ 1 := by linarith
  have he1 : C * e ≤ r' / 2 := by
    have k1 := mul_le_mul_of_nonneg_right A2 e0.le
    have k2 : r' ^ 2 ≤ r' * 1 := by rw [sq]; gcongr
    linarith
  -- the assumptions on the function and on the ball
  obtain ⟨V, hV⟩ : ∃ V, V = Vq p H K m h c e q Λ := ⟨_, rfl⟩
  have mS := ball_meas h q₀ r'
  have h0 := mode_mem h q₀ r'0.le
  have sub : ∀ z ∈ ball h q₀ r', z ∈ ball h m (2 * r') := fun z hz => ball_sub (by linarith [D.hq]) hz
  have mV : Measurable V := by rw [hV]; exact Vq_meas D q
  have V0 : ∀ z, 0 ≤ V z := by rw [hV]; exact Vq_nonneg L Λ0 q
  have Vz : V (q₀, 0) ≤ g := by
    rw [hV, hg, hG₀]
    exact top D L Λ0 q C0.le (by rw [mid_zero]; exact D.hq) (by change ‖(0 : E)‖ ≤ C; rw [norm_zero]; exact C0.le)
  obtain ⟨X, hX⟩ : ∃ X, X = (1 + R) ^ (4 * (q + 1)) := ⟨_, rfl⟩
  have X1 : 1 ≤ X := by rw [hX]; exact one_le_pow₀ (by linarith)
  rw [← hX]
  have start : ∫⁻ z, ENNReal.ofReal (V (i z)) ∂μ ≤ ENNReal.ofReal (G₀ * X) := by
    calc _ ≤ ∫⁻ _z, ENNReal.ofReal (G₀ * X) ∂μ := lintegral_mono fun z => ENNReal.ofReal_le_ofReal (by rw [hV, hX, hG₀]; exact top D L Λ0 q R0 (hi z).2.1 (hi z).2.2)
      _ = _ := by rw [lintegral_const, measure_univ, mul_one]
  have dr' : ∀ z ∈ ball h q₀ r', ∫⁻ w, ENNReal.ofReal (V (F z w)) ∂ν.prod (stdGaussian E) ≤ ENNReal.ofReal ((1 - c₂ * e ^ 2) * V z + C₂ * e ^ 2) := fun z hz => by
    simp only [hF z (sub z hz), hV]
    exact dr D L ν hν z (le_trans (sub z hz) (by linarith))
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = D₀ * (e / r') ^ (2 * (q + 1)) := ⟨_, rfl⟩
  have δ0 : 0 ≤ δ := by rw [hδ]; positivity
  have out : ∀ z, z ∉ ball h q₀ r' → 1 ≤ δ * (V z + 1) := fun z hz => by
    rw [hδ, hD₀, hM₁, hV]; exact far D L Λ1 q r'0 he1 hz
  have sm : g * δ ≤ c₂ * e ^ 2 / 4 := by
    rw [hδ, ← mul_assoc]; exact small hq e0 r'0 r'1 A1 he A3 c20.le
  have ba : 4 * (C₂ * e ^ 2) / (c₂ * e ^ 2) + 1 = κ := by rw [hκ]; field_simp
  have mg := gd_meas (z₀ := ((q₀, 0) : E × E)) mS mF
  obtain ⟨b, hb⟩ : ∃ b, b = 1 - c₂ / 2 * e ^ 2 := ⟨_, rfl⟩
  have x0 : 0 ≤ c₂ / 2 * e ^ 2 := by positivity
  have b0' : 0 ≤ b := by rw [hb]; linarith
  have b1' : b ≤ 1 := by rw [hb]; linarith
  rw [← hb]
  have mom : ∀ (μ' : Measure (E × E)) [IsProbabilityMeasure μ'] {i' : E × E → E × E}, Measurable i' → ∀ {G' : ℝ}, 0 ≤ G' →
      ∫⁻ z, ENNReal.ofReal (V (i' z)) ∂μ' ≤ ENNReal.ofReal G' → ∀ j, ∫⁻ o, ENNReal.ofReal (V (run (gd (ball h q₀ r') (q₀, 0) F) (i' o.1) o.2 j)) ∂μ'.prod (draws (ν.prod (stdGaussian E))) ≤
        ENNReal.ofReal (b ^ j * G' + κ) := fun μ' _ i' mi' G' G'0 st j => by
    have mo := moments' (z₀ := ((q₀, 0) : E × E)) mS mF mV V0 Vz δ0 sm out (by positivity) (by linarith) (by positivity) G'0 dr' mi' st j
    rw [ba, show c₂ * e ^ 2 / 2 = c₂ / 2 * e ^ 2 by ring, ← hb] at mo
    exact mo
  -- the probability that the safeguard is used
  have ex : ∀ (μ' : Measure (E × E)) [IsProbabilityMeasure μ'] {i' : E × E → E × E}, Measurable i' → (∀ᵐ z ∂μ', i' z ∈ ball h q₀ r') → ∀ {G' Y : ℝ}, 0 ≤ G' →
      G' ≤ κ + G₀ * Y → 0 ≤ Y → ∫⁻ z, ENNReal.ofReal (V (i' z)) ∂μ' ≤ ENNReal.ofReal G' → ∀ j : ℕ,
      μ'.prod (draws (ν.prod (stdGaussian E))) {o | run F (i' o.1) o.2 j ≠ run (gd (ball h q₀ r') (q₀, 0) F) (i' o.1) o.2 j} ≤
        ENNReal.ofReal (A₀ * (1 + Y) * j * (e / r') ^ (2 * (q + 1))) := fun μ' _ i' mi' in' G' Y G'0 GY Y0 st j => by
    have hM : ∀ j', ∫⁻ o, ENNReal.ofReal (V (run (gd (ball h q₀ r') (q₀, 0) F) (i' o.1) o.2 j')) ∂μ'.prod (draws (ν.prod (stdGaussian E))) ≤ ENNReal.ofReal (G' + κ) := fun j' => by
      refine (mom μ' mi' G'0 st j').trans (ENNReal.ofReal_le_ofReal ?_)
      have := mul_le_mul_of_nonneg_right (pow_le_one₀ b0' b1' : b ^ j' ≤ 1) G'0
      linarith
    refine (exits (z₀ := ((q₀, 0) : E × E)) h0 mS mF mV V0 (by positivity) (by linarith) (by positivity) dr' mi' in' (by positivity) hM δ0 out j).trans (ENNReal.ofReal_le_ofReal ?_)
    have j1 : C₂ * e ^ 2 ≤ C₂ * 1 := by gcongr
    have j3 : G' + κ + C₂ * e ^ 2 + 1 ≤ (2 * κ + C₂ + 1 + G₀) * (1 + Y) := by
      have : 0 ≤ (2 * κ + C₂ + 1) * Y := by positivity
      linarith
    rw [hδ]
    calc (j : ℝ) * (D₀ * (e / r') ^ (2 * (q + 1)) * (G' + κ + C₂ * e ^ 2 + 1)) ≤ j * (D₀ * (e / r') ^ (2 * (q + 1)) * ((2 * κ + C₂ + 1 + G₀) * (1 + Y))) := by gcongr
      _ = D₀ * (2 * κ + C₂ + 1 + G₀) * ((1 + Y) * j * (e / r') ^ (2 * (q + 1))) := by ring
      _ ≤ A₀ * ((1 + Y) * j * (e / r') ^ (2 * (q + 1))) := by gcongr
      _ = _ := by ring
  have mr : ∀ k, Measurable fun o : (E × E) × (ℕ → B × E) => run (gd (ball h q₀ r') (q₀, 0) F) (i o.1) o.2 k := fun k => BigIter.run_meas2 mg mi k
  refine ⟨fun k => ?_, fun k j => ?_, fun j => ex μ mi (.of_forall fun z => (hi z).1) (by positivity) (by linarith) (by linarith) start j⟩
  · -- the fourth moments
    have mv : Measurable fun z : E × E => ‖z.2‖ ^ 4 := (continuous_snd.norm.pow 4).measurable
    have ve := vl D ν hν (q₀ := q₀) mS mF (fun z hz => hF z (sub z hz)) R0 μ mi (fun z => (hi z).2.2) k
    have mo := mom μ mi (by positivity) start k
    have mVr : Measurable fun o : (E × E) × (ℕ → B × E) => ENNReal.ofReal (V (run (gd (ball h q₀ r') (q₀, 0) F) (i o.1) o.2 k)) := (mV.comp (mr k)).ennreal_ofReal
    have mvr : Measurable fun o : (E × E) × (ℕ → B × E) => ENNReal.ofReal (‖(run (gd (ball h q₀ r') (q₀, 0) F) (i o.1) o.2 k).2‖ ^ 4) := (mv.comp (mr k)).ennreal_ofReal
    have pt : ∀ z : E × E, ENNReal.ofReal ((‖mid h z - m‖ / e) ^ 4 + ‖z.2‖ ^ 4) ≤
        (ENNReal.ofReal M₁ * ENNReal.ofReal (V z) + ENNReal.ofReal (M₁ + 1)) + ENNReal.ofReal (‖z.2‖ ^ 4) := fun z => by
      have k2 := Vq_low D L Λ1 q z
      rw [← hM₁, ← hV] at k2
      have k3 := V0 z
      have k4 := quart (show 0 ≤ ‖mid h z - m‖ / e by positivity) hq
      rw [← ENNReal.ofReal_mul M10, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    calc _ ≤ ∫⁻ o, ((ENNReal.ofReal M₁ * ENNReal.ofReal (V (run (gd (ball h q₀ r') (q₀, 0) F) (i o.1) o.2 k)) + ENNReal.ofReal (M₁ + 1)) +
          ENNReal.ofReal (‖(run (gd (ball h q₀ r') (q₀, 0) F) (i o.1) o.2 k).2‖ ^ 4)) ∂μ.prod (draws (ν.prod (stdGaussian E))) := lintegral_mono fun o => pt _
      _ = ENNReal.ofReal M₁ * ∫⁻ o, ENNReal.ofReal (V (run (gd (ball h q₀ r') (q₀, 0) F) (i o.1) o.2 k)) ∂μ.prod (draws (ν.prod (stdGaussian E))) +
          ENNReal.ofReal (M₁ + 1) + ∫⁻ o, ENNReal.ofReal (‖(run (gd (ball h q₀ r') (q₀, 0) F) (i o.1) o.2 k).2‖ ^ 4) ∂μ.prod (draws (ν.prod (stdGaussian E))) := by
          rw [lintegral_add_right _ mvr, lintegral_add_right _ measurable_const, lintegral_const_mul _ mVr, lintegral_const, measure_univ, mul_one]
      _ ≤ ENNReal.ofReal M₁ * ENNReal.ofReal (b ^ k * (G₀ * X) + κ) + ENNReal.ofReal (M₁ + 1) + ENNReal.ofReal ((1 - α / 4) ^ k * R ^ 4 + L₂) := by gcongr
      _ ≤ _ := by
          have b2 : 0 ≤ b ^ k := by positivity
          have b3 : 0 ≤ (1 - α / 4) ^ k := pow_nonneg (by linarith) k
          rw [← ENNReal.ofReal_mul M10, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have j1 : (1 - α / 4) ^ k * R ^ 4 ≤ b ^ k * X := by
            refine mul_le_mul (pow_le_pow_left₀ (by linarith) (by rw [hb]; linarith) k) ?_ (by positivity) b2
            rw [hX]
            exact (pow_le_pow_left₀ R0 (by linarith) 4).trans (pow_le_pow_right₀ (by linarith) (by omega))
          have j2 : (M₁ * G₀ + 1) * (X * b ^ k) ≤ A₀ * (X * b ^ k) := by gcongr
          linarith
  · -- the safeguard after `k` steps
    obtain ⟨η, hη⟩ : ∃ η, η = (μ.prod (draws (ν.prod (stdGaussian E)))).map fun o => run (gd (ball h q₀ r') (q₀, 0) F) (i o.1) o.2 k := ⟨_, rfl⟩
    have pη : IsProbabilityMeasure η := by rw [hη]; exact (isProbabilityMeasure_map_iff (mr k).aemeasurable).mpr inferInstance
    have b2 : 0 ≤ b ^ k := by positivity
    have sη : ∫⁻ z, ENNReal.ofReal (V z) ∂η ≤ ENNReal.ofReal (b ^ k * (G₀ * X) + κ) := by
      rw [hη, lintegral_map mV.ennreal_ofReal (mr k)]; exact mom μ mi (by positivity) start k
    have iη : ∀ᵐ z ∂η, z ∈ ball h q₀ r' := by
      rw [hη]
      exact (ae_map_iff (p := fun z => z ∈ ball h q₀ r') (mr k).aemeasurable mS).mpr (.of_forall fun o => run_mem h0 F (hi o.1).1 o.2 k)
    rw [← hη]
    exact ex η (i' := fun z => z) measurable_id iη (by positivity) (by linarith) (by positivity) sη j

end RTS.BigLongSafe
