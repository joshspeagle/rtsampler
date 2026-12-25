import RTS.LargeData.AllTimes.LangevinLongTimes
import RTS.LargeData.AllTimes.OneStepNearReference
import RTS.LargeData.AllTimes.StronglyLogConcaveTargets
/-!
# Long runs on strongly log-concave targets (paper: `thm:long-langevin`)

The target `π ∝ e^{-U}` on a space of dimension `D ≥ 2` has a score `s = -∇U` with the Lipschitz constant `M`, and the Hessian of `U` is at least
`m > 0`. One step of the ray tracer (`chn`) is a DKD step of arc `h √D` with the noisy score `s + σ ζ`, `σ² = 2 a/h`, followed by a partial refresh
of the size `ν`, `ν² = 2 b h/D`. So the friction `γ = a + b` has a part from the noise and a part from the refresh. If `γ ≥ thr m M`, then
the following holds for all times with constants that do not depend on the dimension, the target, the step and the time (`long_langevin`):

1. the ray tracer stays close to the Langevin equation with the same noise;
2. a run from the start `π ⊗ Unif` has a small bias at every time;
3. a run from a start with a density of at most `κ` forgets the start at an exponential rate;
4. the average of a test function along such a run has a mean squared error of the size of the bias plus `C/(N h)`.

The size of the error is `bd C B p D h t = C (1/D + h²) + B p t (1/D + h²)^p` at the time `t`, for every power `p ≥ 1`. So it is of the order
`1/D + h²` up to times of the order of any given power of `1/(1/D + h²)` (`bd_le`).
-/
open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal NNReal
universe u v

namespace RTS.LngTop
open Sampler GelScore GelRay GelOde GelBm LngDefs LngClose LngMain LngFor LngCor LngAvg LngTwo LngLang
open GelMain (start)
open GelPrRay (rayP)
open GelPrLang (nz2 BM2 nu_eq split)
open CostSequential (draws)
open GrowRuns (run)

/-- **The size of the error** at the time `t`, for the power `p`. -/
noncomputable def bd (C : ℝ) (B : ℕ → ℝ) (p : ℕ) (D h t : ℝ) : ℝ := C * (1 / D + h ^ 2) + B p * t * (1 / D + h ^ 2) ^ p

/-- **Long times.** If `t (1/D + h²)^{p-1} ≤ 1`, the error at the time `t` is of the order `1/D + h²`. -/
theorem bd_le {C D h t : ℝ} {B : ℕ → ℝ} {p : ℕ} (p1 : 1 ≤ p) (B0 : 0 ≤ B p) (D0 : 0 ≤ D) (ht : t * (1 / D + h ^ 2) ^ (p - 1) ≤ 1) :
    bd C B p D h t ≤ (C + B p) * (1 / D + h ^ 2) := by
  have z : 0 ≤ 1 / D + h ^ 2 := by positivity
  have e : (1 / D + h ^ 2) ^ p = (1 / D + h ^ 2) ^ (p - 1) * (1 / D + h ^ 2) := by rw [← pow_succ, Nat.sub_add_cancel p1]
  rw [bd, e]
  nlinarith [mul_le_mul_of_nonneg_left ht (mul_nonneg B0 z)]

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **One step of the ray tracer** with the friction `a` from the noise of the score and the friction `b` from the partial refresh. -/
noncomputable def chn (s : E → E) (a b h : ℝ) : Phase E → E × E → Phase E :=
  rayP s h √(2 * a / h) √(2 * b * h / (Module.finrank ℝ E : ℝ))

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **The four statements** about a target, for one step length and one pair of frictions. The numbers `C`, `c` and `B p` are the constants. -/
structure Long (U : E → ℝ) (s : E → E) (C c : ℝ) (B : ℕ → ℝ) (a b h : ℝ) : Prop where
  /-- The ray tracer and the solution `y` of the Langevin equation `dX = V dt`, `dV = s(X) dt - γ V dt + √(2 γ) dW` with
  `W = √(a/γ) W₁ + √(b/γ) W₂`. The start of the ray tracer has a density of at most `κ` with respect to `π ⊗ Unif`. The solution starts at
  `(x₀, |ζ₀| u₀)`. The noise vectors of the ray tracer are the scaled increments of `W₁` and `W₂`. -/
  lang : ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W₁ W₂ : Ω → ℝ → E), BM2 W₁ W₂ P →
    ∀ (κ : ℝ≥0∞) (μ : Measure (Phase E)) [SFinite μ], μ ≤ κ • (law U).prod (unif E) → ∀ y : Phase E × E → Ω → ℝ → E × E,
      (∀ q ω, Sol s (a + b) √(2 * (a + b)) (fun t => √(a / (a + b)) • W₁ ω t + √(b / (a + b)) • W₂ ω t) (fun t => (y q ω t).1)
        (fun t => (y q ω t).2) ∧ y q ω 0 = start q) → ∀ p n : ℕ, 1 ≤ p →
          ∫⁻ q, ∫⁻ ω, ENNReal.ofReal (min 1 (gap (run (chn s a b h) q.1 (nz2 h (W₁ ω) (W₂ ω)) n) (y q ω (n * h)))) ∂P ∂μ.prod (stdGaussian E) ≤
            κ * ENNReal.ofReal (bd C B p (Module.finrank ℝ E) h (n * h))
  /-- The bias of a run from the start `π ⊗ Unif`, for the test functions `Obs`. -/
  stat : ∀ f : E → ℝ, Obs f → ∀ p n : ℕ, 1 ≤ p →
    (∫ q, f (run (chn s a b h) q.1 q.2 n).1 ∂((law U).prod (unif E)).prod (draws ((stdGaussian E).prod (stdGaussian E))) - ∫ x, f x ∂law U) ^ 2 ≤
      bd C B p (Module.finrank ℝ E) h (n * h)
  /-- The bias of a run from any start with a density of at most `κ`. -/
  any : ∀ (κ : ℝ≥0∞) (μ : Measure (Phase E)) [IsProbabilityMeasure μ], μ ≤ κ • (law U).prod (unif E) → ∀ f : E → ℝ, Obs f → ∀ p n : ℕ, 1 ≤ p →
    ENNReal.ofReal ((∫ q, f (run (chn s a b h) q.1 q.2 n).1 ∂μ.prod (draws ((stdGaussian E).prod (stdGaussian E))) - ∫ x, f x ∂law U) ^ 2) ≤
      κ * ENNReal.ofReal (bd C B p (Module.finrank ℝ E) h (n * h) + C * exp (-(c * (n * h))))
  /-- The mean squared error of an average over the steps `1, …, N`. -/
  avg : ∀ (κ : ℝ≥0∞) (μ : Measure (Phase E)) [IsProbabilityMeasure μ], μ ≤ κ • (law U).prod (unif E) → ∀ f : E → ℝ, Obs f → ∀ p N : ℕ, 1 ≤ p →
    1 ≤ N → ∫⁻ q, ENNReal.ofReal (((∑ j ∈ range N, f (run (chn s a b h) q.1 q.2 (j + 1)).1) / N - ∫ x, f x ∂law U) ^ 2)
      ∂μ.prod (draws ((stdGaussian E).prod (stdGaussian E))) ≤ κ * ENNReal.ofReal (bd C B p (Module.finrank ℝ E) h (N * h) + C / (N * h))

theorem cE_pos {m M γ : ℝ} {k : LngDefs.Num} (ok : k.Ok m M γ) (m0 : 0 < m) (mM : m ≤ M) (g0 : 0 < γ) : 0 ≤ LngSde.cE m M γ k.ε k.β := by
  obtain ⟨-, -, -, -, rt0, -⟩ := consts m0 mM ok.ε0 ok.ε1
  have M0 : 0 < M := m0.trans_le mM
  have b0 : 0 < k.β := (LngForm.ok_facts ok m0 M0 g0).1
  have pc0 : 0 ≤ pc M γ := by unfold pc; positivity
  have K0 : 0 ≤ LngSde.cK m M γ k.ε k.β := by unfold LngSde.cK; positivity
  have := lt_min b0 one_pos
  unfold LngSde.cE; positivity

/-- **Long runs on strongly log-concave targets.** For every friction `γ ≥ thr m M` there are constants `C`, `c` and `B p`, which depend only on
`m`, `M`, `γ` and the power `p`, such that `Long` holds on every space of dimension at least two, for every target with a Hessian between `m` and
`M`, for every pair of frictions with the sum `γ` and for every step `h ≤ 1`. -/
theorem long_langevin {m M γ : ℝ} (m0 : 0 < m) (mM : m ≤ M) (g0 : 0 < γ) (hγ : thr m M ≤ γ) :
    ∃ (C c : ℝ) (B : ℕ → ℝ), 0 < C ∧ 0 < c ∧ (∀ p, 0 ≤ B p) ∧
      ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
        (U : E → ℝ) (s : E → E), CTar U s m M → 2 ≤ Module.finrank ℝ E → ∀ a b h : ℝ, 0 ≤ a → 0 ≤ b → a + b = γ → 0 < h → h ≤ 1 →
          Long.{u, v} U s C c B a b h := by
  have M0 : 0 < M := m0.trans_le mM
  obtain ⟨k, ok, st⟩ := LngStep.one_step.{u} m0 mM g0 hγ
  have g := good ok m0 M0 g0
  have a0 := cA_nonneg g M0.le
  have f0 := cF_pos ok m0 M0 g0
  have d0 := cD_pos m0 M0
  obtain ⟨-, -, r0, -, rt0, -⟩ := consts m0 mM ok.ε0 ok.ε1
  have hr0 : 0 ≤ 1 / hr m M γ k.ε ^ 2 := by positivity
  have e0 := cE_pos ok m0 mM g0
  have v0 : 0 ≤ cV k m M γ := by unfold cV; positivity
  obtain ⟨C, hC⟩ : ∃ C, C = 2 * cA k M + 4 * LngSde.cE m M γ k.ε k.β + 1 / hr m M γ k.ε ^ 2 + 2 * (cF k * cD m M) + cV k m M γ := ⟨_, rfl⟩
  have fd : 0 < 2 * (cF k * cD m M) := by positivity
  have C1 : cA k M ≤ C := by rw [hC]; linarith
  have C2 : cT k m M γ ≤ C := by rw [hC, cT]; linarith
  have C3 : 2 * (cF k * cD m M) ≤ C := by rw [hC]; linarith
  have C4 : cV k m M γ ≤ C := by rw [hC]; linarith
  have C5 : cW k m M γ ≤ C := by rw [hC, cW]; linarith
  refine ⟨C, rt m M γ k.ε, fun p => 2 * cB k M p, fd.trans_le C3, rt0, fun p => mul_nonneg zero_le_two (cB_nonneg g M0.le p), ?_⟩
  intro E _ _ _ _ _ U s T hD a b h ha hb hab h0 h1
  have D0 : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := by exact_mod_cast (by omega : 0 < Module.finrank ℝ E)
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = 1 / (Module.finrank ℝ E : ℝ) + h ^ 2 := ⟨_, rfl⟩
  have Z0 : 0 ≤ Z := by rw [hZ]; positivity
  -- the shares of the friction
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = √(a / (a + b)) := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c₂, c₂ = √(b / (a + b)) := ⟨_, rfl⟩
  have c10 : 0 ≤ c₁ := by rw [hc₁]; exact sqrt_nonneg _
  have c20 : 0 ≤ c₂ := by rw [hc₂]; exact sqrt_nonneg _
  have q1 : c₁ ^ 2 * γ = a := by rw [hc₁, sq_sqrt (by rw [hab]; positivity), hab]; field_simp
  have q2 : c₂ ^ 2 * γ = b := by rw [hc₂, sq_sqrt (by rw [hab]; positivity), hab]; field_simp
  have hs : c₁ ^ 2 + c₂ ^ 2 = 1 := by
    have : (c₁ ^ 2 + c₂ ^ 2) * γ = 1 * γ := by rw [add_mul, q1, q2, hab, one_mul]
    exact mul_right_cancel₀ g0.ne' this
  have ec : chn s a b h = rayP s h √(2 * (c₁ ^ 2 * γ) / h) (c₂ * (√(2 * γ * h) / √(Module.finrank ℝ E : ℝ))) := by
    rw [nu_eq c20 _ D0.le, q1, q2, chn]
  have le1 : ∀ (C' : ℝ) (p : ℕ) (t : ℝ), C' ≤ C → C' * (1 / (Module.finrank ℝ E : ℝ) + h ^ 2) +
      2 * cB k M p * t * (1 / (Module.finrank ℝ E : ℝ) + h ^ 2) ^ p ≤ bd C (fun p => 2 * cB k M p) p (Module.finrank ℝ E) h t := fun C' p t hC' => by
    rw [bd, ← hZ]; exact add_le_add_left (mul_le_mul_of_nonneg_right hC' Z0) _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Ω _ P _ W₁ W₂ H κ μ _ hμ y hy p n p1
    have hy' : ∀ q ω, Sol s γ √(2 * γ) (fun t => c₁ • W₁ ω t + c₂ • W₂ ω t) (fun t => (y q ω t).1) (fun t => (y q ω t).2) ∧ y q ω 0 = start q := by
      rw [hc₁, hc₂, ← hab]; exact hy
    rw [ec]
    exact (lang_of T hD g0 ok st h0 h1 c10 hs H hμ hy' p1 n).trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal (le1 _ p _ C5)) κ)
  · intro f hf p n p1
    rw [ec]
    refine (stat_of T hD g0 ok st h0 h1 c10 hs hf p1 n).trans (le_trans ?_ (le1 _ p _ C1))
    have b0 := cB_nonneg g M0.le p
    have : 0 ≤ cB k M p * (n * h) * (1 / (Module.finrank ℝ E : ℝ) + h ^ 2) ^ p := by positivity
    linarith
  · intro κ μ _ hμ f hf p n p1
    rw [ec]
    refine (start_of T hD g0 ok st h0 h1 c10 hs hμ hf p1 n).trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) κ)
    exact add_le_add (le1 _ p _ C2) (mul_le_mul_of_nonneg_right C3 (exp_pos _).le)
  · intro κ μ _ hμ f hf p N p1 hN
    rw [ec]
    refine (avg_of T hD g0 ok st h0 h1 c10 hs hμ hf p1 hN).trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) κ)
    exact add_le_add (le1 _ p _ C2) (div_le_div_of_nonneg_right C4 (by positivity))

/-! ### Examples -/

/-- **The standard normal law.** Every positive friction is enough, and the constants are the same in all dimensions. -/
theorem gauss_long {γ : ℝ} (g0 : 0 < γ) : ∃ (C c : ℝ) (B : ℕ → ℝ), 0 < C ∧ 0 < c ∧ (∀ p, 0 ≤ B p) ∧
    ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
      2 ≤ Module.finrank ℝ E → ∀ a b h : ℝ, 0 ≤ a → 0 ≤ b → a + b = γ → 0 < h → h ≤ 1 →
        Long.{u, v} (fun x : E => ‖x‖ ^ 2 / 2) (fun x => -x) C c B a b h := by
  obtain ⟨C, c, B, h1, h2, h3, k⟩ := long_langevin.{u, v} one_pos le_rfl g0 (by rw [LngEx.thr_self one_pos]; exact g0.le)
  exact ⟨C, c, B, h1, h2, h3, fun E _ _ _ _ _ hD => k E _ _ LngEx.gauss_ctar hD⟩

/-- **Logistic regression with a normal prior** of precision `r`. The vector `x i` is the row `i` of the design matrix times the sign of its label, and
`Λ` is an upper bound for the eigenvalues of `∑ i, x i (x i)ᵀ`. The constants are the same for all data sets in all dimensions with this bound. -/
theorem logistic_long {r Λ γ : ℝ} (r0 : 0 < r) (Λ0 : 0 ≤ Λ) (g0 : 0 < γ) (hγ : thr r (r + Λ / 4) ≤ γ) :
    ∃ (C c : ℝ) (B : ℕ → ℝ), 0 < C ∧ 0 < c ∧ (∀ p, 0 ≤ B p) ∧
      ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
        (N : ℕ) (μ₀ : E) (x : Fin N → E), (∀ v, ∑ i, ⟪x i, v⟫ ^ 2 ≤ Λ * ‖v‖ ^ 2) → 2 ≤ Module.finrank ℝ E → ∀ a b h : ℝ, 0 ≤ a → 0 ≤ b → a + b = γ →
          0 < h → h ≤ 1 → Long.{u, v} (RateExample.pot r μ₀ x) (RateExample.scr r μ₀ x) C c B a b h := by
  obtain ⟨C, c, B, h1, h2, h3, k⟩ := long_langevin.{u, v} r0 (by linarith : r ≤ r + Λ / 4) g0 hγ
  exact ⟨C, c, B, h1, h2, h3, fun E _ _ _ _ _ N μ₀ x hx hD => k E _ _ (LngEx.log_ctar r0 μ₀ x hx Λ0) hD⟩

/-- **The objects of the first statement exist**: for every target there are two independent Brownian motions and a solution of the Langevin equation
from every start. So the first statement is not empty. -/
theorem lang_exists {U : E → ℝ} {s : E → E} {m M C c a b h : ℝ} {B : ℕ → ℝ} (T : CTar U s m M) (L : Long.{u, 0} U s C c B a b h) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (W₁ W₂ : Ω → ℝ → E) (y : Phase E × E → Ω → ℝ → E × E),
      IsProbabilityMeasure P ∧ BM2 W₁ W₂ P ∧
        (∀ q ω, Sol s (a + b) √(2 * (a + b)) (fun t => √(a / (a + b)) • W₁ ω t + √(b / (a + b)) • W₂ ω t) (fun t => (y q ω t).1)
          (fun t => (y q ω t).2) ∧ y q ω 0 = start q) ∧ ∀ p n : ℕ, 1 ≤ p →
            ∫⁻ q, ∫⁻ ω, ENNReal.ofReal (min 1 (gap (run (chn s a b h) q.1 (nz2 h (W₁ ω) (W₂ ω)) n) (y q ω (n * h)))) ∂P
              ∂((law U).prod (unif E)).prod (stdGaussian E) ≤ ENNReal.ofReal (bd C B p (Module.finrank ℝ E) h (n * h)) := by
  haveI := T.prob
  obtain ⟨Ω, i, P, W₁, W₂, y, hP, H, hy, -⟩ := GelPrLang.exists_langevin T.toTar (a + b) √(a / (a + b)) √(b / (a + b))
  refine ⟨Ω, i, P, W₁, W₂, y, hP, H, hy, fun p n p1 => ?_⟩
  have := L.lang Ω P W₁ W₂ H 1 ((law U).prod (unif E)) (by rw [one_smul]) y hy p n p1
  rwa [one_mul] at this

end RTS.LngTop
