import RTS.LargeData.Logistic.LogisticIndependentData
import RTS.LargeData.Window.StationaryCovPosterior
import RTS.LargeData.Window.WindowTheorem

/-!
# Large data sets with a convex loss, and logistic regression (paper: `thm:large-data`, `prop:ld-logistic`)

All parts of the theorem in one statement. The conclusions are collected in a few definitions.

* `Normal`: the posterior is close to `N(m, (N H)⁻¹)`.
* `Setup`: the point `q₀`, the law of the batches, the step, the friction and the start are in the range of the theorem.
* `Close`: for `T N` steps the algorithm is close to the reference chain.
* `Chain`: the statements about the algorithm, which are `Close` and the closeness to the stationary law between `T₀ N` and `T N` steps. The second moments of this law are compared
  with `(N H)⁻¹` and with the covariance of the posterior.
* `convex_main`: the theorem for every convex loss.
* `main`: logistic regression. The constants depend only on the bound `A` of the features, of the mode and of the prior precision, on the constant `lam` of the design, and on
  the ranges in `Setup`.
* `iid_main`: logistic regression with independent data. Almost surely the conclusions hold for the first `N` data for all large `N`.
-/

open MeasureTheory Measure Real Finset Set ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.BigLogit

open BigDefs BigPostGen BigPost GrowRuns
open BigWin (Win)
open ChainStep (mid)
open BatchVar (pr)
open CutSharp (pp)

universe u

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The features of the first `N` data of a sequence. -/
def fts {Ω : Type*} (X : ℕ → Ω → E × ℝ) (ω : Ω) (N : ℕ) : Fin N → E := fun i => (X i ω).1

/-- The labels of the first `N` data of a sequence. -/
def lbs {Ω : Type*} (X : ℕ → Ω → E × ℝ) (ω : Ω) (N : ℕ) : Fin N → ℝ := fun i => (X i ω).2

/-- **The posterior is close to `N(m, (N H)⁻¹)`**: in total variation up to `ε`, in the mean up to `ε / √N`, and in the covariance up to the factors `1 - ε` and `1 + ε`. -/
def Normal (P : Measure E) (N : ℝ) (m : E) (H : E →L[ℝ] E) (ε : ℝ) : Prop :=
  IsProbabilityMeasure P ∧ (∀ S, MeasurableSet S → |P.real S - (gauss (N • H) m).real S| ≤ ε) ∧ √N * ‖∫ x, (x - m) ∂P‖ ≤ ε ∧
    ∀ I : E →L[ℝ] E, (∀ x, H (I x) = x) → ∀ u, (1 - ε) * ⟪u, I u⟫ ≤ N * Var[fun x => ⟪u, x⟫; P] ∧ N * Var[fun x => ⟪u, x⟫; P] ≤ (1 + ε) * ⟪u, I u⟫

variable {J : Type*} [Fintype J]

section defs

variable {ι : Type*} [Fintype ι] [MeasurableSpace (J → ι)]

/-- **The range of the theorem** for `N` data. The point `q₀` is within `C₀ / √N` of the mode. The law `ν` is that of two independent halves of a batch, whose data are drawn
uniformly with replacement. The step is between `β₀ / N` and `β₁ / N` and the friction between `γ₀` and `γ₁`. In units of `1 / √N` the first midpoint has a fourth moment around
the mode that is at most `C₀` together with the fourth moment of the first velocity. -/
structure Setup (m q₀ : E) (ν : Measure ((J → ι) × (J → ι))) (h γ : ℝ) (μ : Measure (E × E)) (β₀ β₁ γ₀ γ₁ C₀ : ℝ) : Prop where
  point : √(Fintype.card ι) * ‖q₀ - m‖ ≤ C₀
  batch : ∀ b, ν.real {b} = pp (pr (unif ι)) b
  step0 : β₀ ≤ Fintype.card ι * h
  step1 : Fintype.card ι * h ≤ β₁
  friction0 : γ₀ ≤ γ
  friction1 : γ ≤ γ₁
  start : ∫⁻ z, ENNReal.ofReal ((√(Fintype.card ι) * ‖mid h z - m‖) ^ 4 + ‖z.2‖ ^ 4) ∂μ ≤ ENNReal.ofReal C₀

/-- **The algorithm is close to the reference chain** for `T N` steps: all positions at once up to `ε / √N`, every velocity up to `ε`, and the averages of the positions up to
`ε / √N`, each except with probability `ε`. -/
def Close (g : ι → E → E) (m : E) (H : E →L[ℝ] E) (q₀ : E) (ν : Measure ((J → ι) × (J → ι))) [IsProbabilityMeasure ν] (h γ : ℝ) (μ : Measure (E × E)) (ε T : ℝ) : Prop :=
  (paths μ ν).real {o | ∃ k : ℕ, k ≤ T * Fintype.card ι ∧
      ε ≤ √(Fintype.card ι) * ‖(run (alg g h γ) o.1 o.2 k).1 - (run (ref g H m q₀ h γ) o.1 o.2 k).1‖} ≤ ε ∧
    ∀ k : ℕ, k ≤ T * Fintype.card ι →
      (paths μ ν).real {o | ε ≤ ‖(run (alg g h γ) o.1 o.2 k).2 - (run (ref g H m q₀ h γ) o.1 o.2 k).2‖} ≤ ε ∧
      (paths μ ν).real {o | ε ≤ √(Fintype.card ι) *
        ‖(k : ℝ)⁻¹ • ∑ j ∈ range k, ((run (alg g h γ) o.1 o.2 (j + 1)).1 - (run (ref g H m q₀ h γ) o.1 o.2 (j + 1)).1)‖} ≤ ε

variable [DecidableEq J]

/-- **The statements about the algorithm** for the loss `L` with the gradients `g`. For `T N` steps the algorithm stays close to the reference chain. Between `T₀ N` and `T N`
steps it is close to the stationary law of this chain, whose mean is the mode. The second moments of this law are between 0.514 and `a₁` times `(N H)⁻¹`, between 0.841 and 1.146
times `(N H)⁻¹` under the step rule, and between 0.716 and 1.267 times `(N H)⁻¹` under the relaxed rule of the warm-up. Up to `ε` the same factors hold for the covariance of the
posterior in place of `(N H)⁻¹`. -/
def Chain (L : E → ℝ) (g : ι → E → E) (m : E) (H : E →L[ℝ] E) (q₀ : E) (ν : Measure ((J → ι) × (J → ι))) [IsProbabilityMeasure ν] (h γ : ℝ) (μ : Measure (E × E))
    (a₁ ε T₀ T : ℝ) : Prop :=
  Close g m H q₀ ν h γ μ ε T ∧
    (Win g m H q₀ ν h γ μ 0.514 a₁ ε T₀ T ∧ Cov (post L) g m H q₀ ν h γ (0.514 - ε) (a₁ + ε)) ∧
    (HalvesRule.Rule J (unif ι) (fun i => err g i q₀) γ h →
      Win g m H q₀ ν h γ μ 0.841 1.146 ε T₀ T ∧ Cov (post L) g m H q₀ ν h γ (0.841 - ε) (1.146 + ε)) ∧
    (WarmRule.Relax (pr (unif ι)) (HalvesRule.both (J := J) fun i => err g i q₀) (HalvesRule.top fun i => err g i q₀) (1 / 4) γ h →
      Win g m H q₀ ν h γ μ 0.716 1.267 ε T₀ T ∧ Cov (post L) g m H q₀ ν h γ (0.716 - ε) (1.267 + ε))

end defs

variable [DecidableEq J]

/-- The comparison with the reference chain, from the bounds of the order `1 / N` in `BigAlgo.path`. -/
theorem close_path (hJ : 2 ≤ Fintype.card J) {κ l ς r β₀ β₁ γ₁ T C₀ ε : ℝ} (β0 : 0 < β₀) (ε0 : 0 < ε) : ∃ N₀ : ℕ, ∀ {ι : Type u} [Fintype ι]
    [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))], N₀ ≤ Fintype.card ι → ∀ {g : ι → E → E} {m : E} {H : E →L[ℝ] E}, Data g m H κ l ς r →
    ∀ (q₀ : E) (ν : Measure ((J → ι) × (J → ι))) [IsProbabilityMeasure ν] (h γ γ₀ : ℝ) (μ : Measure (E × E)) [IsProbabilityMeasure μ], 0 < γ₀ →
      Setup m q₀ ν h γ μ β₀ β₁ γ₀ γ₁ C₀ → Close g m H q₀ ν h γ μ ε T := by
  obtain ⟨M, N₁, M0, N10, h1⟩ := BigAlgo.path.{u} (E := E) (J := J) (κ := κ) (l := l) (ς := ς) (r := r) (β₁ := β₁) (γ₁ := γ₁) (T := T) (C₀ := C₀) hJ β0
  obtain ⟨N₂, h2⟩ := BigAlgo.close.{u} (E := E) (J := J) (κ := κ) (l := l) (ς := ς) (r := r) (β₁ := β₁) (γ₁ := γ₁) (T := T) (C₀ := C₀) hJ β0 ε0
  obtain ⟨η, hη⟩ : ∃ η, η = min ε 1 := ⟨_, rfl⟩
  have η0 : 0 < η := by rw [hη]; positivity
  have ηε : η ≤ ε := hη ▸ min_le_left _ _
  refine ⟨max (max N₁ N₂) ⌈M / (ε * η ^ 4)⌉₊, fun {ι} _ _ _ hN {g m H} D q₀ ν _ h γ γ₀ μ _ γ0 U => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨⟨n1, n2⟩, n3⟩ := hN
  have N0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast N10.trans_le n1
  have g0 := γ0.trans_le U.friction0
  obtain ⟨p1, -⟩ := h1 n1 D q₀ U.point ν U.batch h γ U.step0 U.step1 g0 U.friction1 μ U.start η η0 (hη ▸ min_le_right _ _)
  refine ⟨(measureReal_mono fun o => ?_).trans (p1.trans ?_), fun k hk => (h2 n2 D q₀ U.point ν U.batch h γ U.step0 U.step1 g0 U.friction1 μ U.start k hk).2⟩
  · rintro ⟨k, hk, ho⟩; exact ⟨k, hk, ηε.trans ho⟩
  · have h3 : M / (ε * η ^ 4) ≤ Fintype.card ι := (Nat.le_ceil _).trans (by exact_mod_cast n3)
    rw [div_le_iff₀ (by positivity)] at h3 ⊢
    linarith

/-- **Large data sets with a convex loss**, all parts in one statement. The number `a₁` depends on the constants of the data set and on the ranges of the step, of the friction
and of the start, the time `T₀` depends on these and on `ε`, and the number `N₀` on these and on `T`. -/
theorem convex_main (hJ : 2 ≤ Fintype.card J) {κ l ς r β₀ β₁ γ₀ γ₁ C₀ : ℝ} (β0 : 0 < β₀) (γ0 : 0 < γ₀) : ∃ a₁ : ℝ, ∀ ε : ℝ, 0 < ε → ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T : ℝ, ∃ N₀ : ℕ,
    ∀ {ι : Type u} [Fintype ι] [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))], N₀ ≤ Fintype.card ι →
    ∀ {g : ι → E → E} {m : E} {H : E →L[ℝ] E}, Data g m H κ l ς r → ∀ {L : E → ℝ}, (∀ x, HasGradientAt L (∑ i, g i x) x) → ConvexOn ℝ univ L →
      Normal (post L) (Fintype.card ι) m H ε ∧
      ∀ (q₀ : E) (ν : Measure ((J → ι) × (J → ι))) [IsProbabilityMeasure ν] (h γ : ℝ) (μ : Measure (E × E)) [IsProbabilityMeasure μ],
        Setup m q₀ ν h γ μ β₀ β₁ γ₀ γ₁ C₀ → Chain L g m H q₀ ν h γ μ a₁ ε T₀ T := by
  obtain ⟨a₁, h1⟩ := BigWin.window.{u} (E := E) (J := J) (κ := κ) (l := l) (ς := ς) (r := r) (β₁ := β₁) (γ₁ := γ₁) (C₀ := C₀) hJ β0 γ0
  refine ⟨max a₁ 1, fun ε ε0 => ?_⟩
  obtain ⟨T₀, T0, h2⟩ := h1 ε ε0
  refine ⟨T₀, T0, fun T => ?_⟩
  obtain ⟨N₁, h3⟩ := h2 T
  obtain ⟨N₂, h4⟩ := close_path.{u} (E := E) (J := J) (κ := κ) (l := l) (ς := ς) (r := r) (β₁ := β₁) (γ₁ := γ₁) (T := T) (C₀ := C₀) hJ β0 ε0
  obtain ⟨N₃, h5⟩ := cov_of_win.{u} (E := E) (J := J) κ l ς r (max (max a₁ 1) 2) ε0
  obtain ⟨N₄, h6⟩ := posterior.{u} (E := E) κ l ς r ε0
  obtain ⟨N₅, h7⟩ := relative.{u} (E := E) κ l ς r ε0
  refine ⟨max (max N₁ N₂) (max (max N₃ N₄) (max N₅ 1)), fun {ι} _ _ _ hN {g m H} D {L} hL cv => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨⟨n1, n2⟩, ⟨n3, n4⟩, n5, n6⟩ := hN
  have ne : Nonempty ι := Fintype.card_pos_iff.1 n6
  obtain ⟨p1, -, p3, -, p5⟩ := h6 n4 D hL cv
  refine ⟨⟨p1, p3, p5, h7 n5 D hL cv⟩, fun q₀ ν _ h γ μ _ U => ?_⟩
  obtain ⟨w1, w2, w3⟩ := h3 n1 D q₀ U.point ν U.batch h γ U.step0 U.step1 U.friction0 U.friction1 μ U.start
  have w1' : Win g m H q₀ ν h γ μ 0.514 (max a₁ 1) ε T₀ T := win_mono D.l0.le D.low (le_max_left _ _) w1
  refine ⟨h4 n2 D q₀ ν h γ γ₀ μ γ0 U, ⟨w1', ?_⟩, fun hR => ⟨w2 hR, ?_⟩, fun hR => ⟨w3 hR, ?_⟩⟩
  · exact h5 n3 D hL cv (by norm_num) ((by norm_num : (0.514 : ℝ) ≤ 1).trans (le_max_right _ _)) (le_max_left _ _) w1'
  · exact h5 n3 D hL cv (by norm_num) (by norm_num) ((by norm_num : (1.146 : ℝ) ≤ 2).trans (le_max_right _ _)) (w2 hR)
  · exact h5 n3 D hL cv (by norm_num) (by norm_num) ((by norm_num : (1.267 : ℝ) ≤ 2).trans (le_max_right _ _)) (w3 hR)

/-- **Logistic regression with many data.** Let the features, the mode and the prior precision be bounded by `A`, and let the mean of `(a i · x)²` be at least `lam |x|²`.
Then for every accuracy `ε`, every time `T` and all data sets with at least `N₀` data the posterior is close to `N(m, (N H)⁻¹)`, the algorithm with a step of the order `1 / N`
stays close to the reference chain for `T N` steps, and between `T₀ N` and `T N` steps it is close to the stationary law of this chain. -/
theorem main (hJ : 2 ≤ Fintype.card J) {A lam β₀ β₁ γ₀ γ₁ C₀ : ℝ} (β0 : 0 < β₀) (γ0 : 0 < γ₀) : ∃ a₁ : ℝ, ∀ ε : ℝ, 0 < ε → ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T : ℝ, ∃ N₀ : ℕ,
    ∀ {ι : Type u} [Fintype ι] [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))], N₀ ≤ Fintype.card ι →
    ∀ {a : ι → E} {y : ι → ℝ} {τ : ℝ} {m : E}, Design a y τ m A lam →
      Normal (post (nll a y τ)) (Fintype.card ι) m (hess a τ m) ε ∧
      ∀ (q₀ : E) (ν : Measure ((J → ι) × (J → ι))) [IsProbabilityMeasure ν] (h γ : ℝ) (μ : Measure (E × E)) [IsProbabilityMeasure μ],
        Setup m q₀ ν h γ μ β₀ β₁ γ₀ γ₁ C₀ → Chain (nll a y τ) (grad a y τ) m (hess a τ m) q₀ ν h γ μ a₁ ε T₀ T := by
  obtain ⟨a₁, h1⟩ := convex_main.{u} (E := E) hJ (κ := 2 * A ^ 4) (l := low A lam) (ς := low A lam / 4) (r := 1) (β₁ := β₁) (γ₁ := γ₁) (C₀ := C₀) β0 γ0
  refine ⟨a₁, fun ε ε0 => ?_⟩
  obtain ⟨T₀, T0, h2⟩ := h1 ε ε0
  refine ⟨T₀, T0, fun T => ?_⟩
  obtain ⟨N₁, h3⟩ := h2 T
  refine ⟨max N₁ (max ⌈4 * A ^ 4 / low A lam⌉₊ 1), fun {ι} _ _ _ hN {a y τ m} D => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨n1, n2, n3⟩ := hN
  have ne : Nonempty ι := Fintype.card_pos_iff.1 n3
  exact h3 n1 (data D ((Nat.le_ceil _).trans (by exact_mod_cast n2))) (nll_grad a y τ) (nll_convex D.label D.τ0)

/-- **Logistic regression with independent data.** The pairs of features and labels are independent draws from one law with bounded features, for which every hyperplane through the
origin has data on the wrong side with positive probability. The prior precision is at most `τ₁`. Then almost surely for all large `N` the posterior of the first `N` data has a mode
`m`, and the conclusions of `main` hold. The numbers `a₁` and `T₀` do not depend on the draw. -/
theorem iid_main {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q] {X : ℕ → Ω → E × ℝ} {ρ : Measure (E × ℝ)} [IsProbabilityMeasure ρ] {A : ℝ}
    (P : BigLogitIid.Pop ρ A) (mX : ∀ i, Measurable (X i)) (ind : iIndepFun X Q) (law : ∀ i, Q.map (X i) = ρ) (hJ : 2 ≤ Fintype.card J) {τ₁ β₀ β₁ γ₀ γ₁ C₀ : ℝ} (β0 : 0 < β₀) (γ0 : 0 < γ₀) :
    ∃ a₁ : ℝ, ∀ ε : ℝ, 0 < ε → ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T : ℝ, ∀ᵐ ω ∂Q, ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → ∀ τ, 0 ≤ τ → τ ≤ τ₁ →
      ∃ m, (∀ θ, nll (fts X ω N) (lbs X ω N) τ m ≤ nll (fts X ω N) (lbs X ω N) τ θ) ∧
        Normal (post (nll (fts X ω N) (lbs X ω N) τ)) N m (hess (fts X ω N) τ m) ε ∧
        ∀ (q₀ : E) (ν : Measure ((J → Fin N) × (J → Fin N))) [IsProbabilityMeasure ν] (h γ : ℝ) (μ : Measure (E × E)) [IsProbabilityMeasure μ],
          Setup m q₀ ν h γ μ β₀ β₁ γ₀ γ₁ C₀ →
            Chain (nll (fts X ω N) (lbs X ω N) τ) (grad (fts X ω N) (lbs X ω N) τ) m (hess (fts X ω N) τ m) q₀ ν h γ μ a₁ ε T₀ T := by
  obtain ⟨A', lam, -, hd⟩ := BigLogitIid.design P mX ind law τ₁
  obtain ⟨a₁, h1⟩ := main.{0} (E := E) hJ (A := A') (lam := lam) (β₁ := β₁) (γ₁ := γ₁) (C₀ := C₀) β0 γ0
  refine ⟨a₁, fun ε ε0 => ?_⟩
  obtain ⟨T₀, T0, h2⟩ := h1 ε ε0
  refine ⟨T₀, T0, fun T => ?_⟩
  obtain ⟨N₁, h3⟩ := h2 T
  filter_upwards [hd] with ω hω
  obtain ⟨N₂, h4⟩ := hω
  refine ⟨max N₁ N₂, fun N hN τ τ0 hτ => ?_⟩
  obtain ⟨m, D⟩ := h4 N ((le_max_right _ _).trans hN) τ τ0 hτ
  obtain ⟨h5, h6⟩ := h3 (ι := Fin N) (by rw [Fintype.card_fin]; exact (le_max_left _ _).trans hN) D
  rw [Fintype.card_fin] at h5
  exact ⟨m, D.mode, h5, h6⟩

end RTS.BigLogit
