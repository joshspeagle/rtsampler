import RTS.Accuracy.Epochs.EpochBiasMoments
import RTS.Directional.MiniBatchBias.MiniBatchOnePoisson

/-!
# The stationary law of a sampler that passes through the data in epochs (paper: `thm:epochs`)

`Bat` has the conditions of `thm:minibatch` on the batches without those on the means, which concern the law of a batch. An
epoch uses a random word of `m` batches. `epochs` is the theorem for a target on the whole space (`target_space`) or on a torus
(`target_torus`): for small steps the chain of epochs has one stationary law, and the mean of a function `f(x)` under it is
`E f + h c + h² b + O(h³)` with explicit coefficients.

The other modules are cases of this theorem. `EpoCases` has zero-sum epochs, `EpoData` the blocks of a list of the data and the
algorithm, `EpoRand` and `EpoShuffle` the coefficient of `h²` without damping, `EpoOne` independent batches, `EpoRec` the states
inside an epoch, `EpoEx` the standard normal target and `EpoBayes` Bayesian models.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.EpoMain

open StepLyap ChainLyap ChainStep StepSplitting SplitStep KineticRefresh RefreshExpansion StepExpansion StepBias ChainDecay ChainBounds
  ChainPoisson ChainGenerator Schedules StationaryLaw TargetLaw BiasFormula MinibatchBias DerivNorm MinibatchTheorem
  MinibatchInstances EpoStep EpoWord EpoCoeff EpoLaw EpoBias
open CutSharp (BatchP small small_eq)
open NfxBias (One Order2)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {β Ω : Type*} {Γ : Set E} {n : β → E → E} {Sh : β → E → E →L[ℝ] E}
  {Kh : ℝ → β → E → E →L[ℝ] E} {M : ℕ → ℝ} {h₀ R γ : ℝ}

/-- **The conditions on the batches**: errors `n b`, estimates `Sh b` and dampings `Kh h b = 1 - h²/2 Sh b + O(h⁴)`. These are
the conditions of `thm:minibatch` without the two on means over the law of a batch. -/
structure Bat (Γ : Set E) (n : β → E → E) (Sh : β → E → E →L[ℝ] E) (Kh : ℝ → β → E → E →L[ℝ] E) (M : ℕ → ℝ)
    (h₀ R : ℝ) : Prop where
  h0 : 0 < h₀
  R0 : 0 ≤ R
  sn : ∀ b, ContDiff ℝ ∞ (n b)
  sS : ∀ b, ContDiff ℝ ∞ (Sh b)
  dn : ∀ b k x, ‖iteratedFDeriv ℝ k (n b) x‖ ≤ M k
  dS : ∀ b k x, ‖iteratedFDeriv ℝ k (Sh b) x‖ ≤ M k
  pn : ∀ b, ∀ g ∈ Γ, ∀ x, n b (x + g) = n b x
  pS : ∀ b, ∀ g ∈ Γ, ∀ x, Sh b (x + g) = Sh b x
  pK : ∀ h, 0 < h → h ≤ h₀ → ∀ b, ∀ g ∈ Γ, ∀ x, Kh h b (x + g) = Kh h b x
  damp : ∀ h, 0 < h → h ≤ h₀ → ∀ b x, ‖Kh h b x - (1 - (h ^ 2 / 2) • Sh b x)‖ ≤ R * h ^ 4
  lipK : ∀ h, 0 < h → h ≤ h₀ → ∀ b x y, ‖Kh h b x - Kh h b y‖ ≤ R * h * ‖x - y‖

theorem Bat.of_batchP [Fintype β] [MeasurableSpace β] {ν : Measure β} (B : BatchP Γ n Sh ν Kh M h₀ R) :
    Bat Γ n Sh Kh M h₀ R :=
  ⟨B.h0, B.R0, B.sn, B.sS, B.dn, B.dS, B.pn, B.pS, B.pK, B.damp, B.lipK⟩

theorem Bat.small_pK (B : Bat Γ n Sh Kh M h₀ R) (h : ℝ) (b : β) :
    ∀ g ∈ Γ, ∀ x, small h₀ Kh h b (x + g) = small h₀ Kh h b x := fun g hg x => by
  by_cases k : 0 < h ∧ h ≤ h₀
  · rw [small_eq k.1 k.2]; exact B.pK h k.1 k.2 b g hg x
  · simp only [small, if_neg k]

/-- The stationary mean of `f(x)` under the kernel `k h` is `E f + h c + h² b + O(h³)` for `h ≤ h₁`. -/
def Order12 [MeasurableSpace E] (Γ : Set E) (pr : Measure E) (k : ℝ → Kernel (E × E) (E × E)) (h₁ : ℝ) (f : E → ℝ)
    (c b : ℝ) : Prop :=
  ∃ D, 0 ≤ D ∧ ∀ h, 0 < h → h ≤ h₁ → ∀ μ : Measure (E × E), IsProbabilityMeasure μ → Stat Γ (k h) μ →
    Integrable (fun z => f z.1) μ ∧ |∫ z, f z.1 ∂μ - (∫ x, f x ∂pr + h * c + h ^ 2 * b)| ≤ D * h ^ 3

theorem Order12.order2 [MeasurableSpace E] {pr : Measure E} {k : ℝ → Kernel (E × E) (E × E)} {h₁ : ℝ} {f : E → ℝ} {b : ℝ}
    (H : Order12 Γ pr k h₁ f 0 b) : Order2 Γ pr k h₁ f b := by
  obtain ⟨D, D0, hD⟩ := H
  refine ⟨D, D0, fun h h0 h1 μ hμ sμ => ⟨(hD h h0 h1 μ hμ sμ).1, ?_⟩⟩
  have := (hD h h0 h1 μ hμ sμ).2
  rwa [mul_zero, add_zero] at this

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {r : E → E} {μ₀ : Measure E} {U : E → ℝ} {s g : E → E}
  {W : E → ℝ} {S : ℕ → ℝ} {a κ K L C : ℝ}

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem reg [FiniteDimensional ℝ E] [BorelSpace E] (T : Space Γ r μ₀ U s g W S γ a κ K L C) (B : Bat Γ n Sh Kh M h₀ R) :
    ∃ R' l, Reg (Vq a W) Γ s n Sh (small h₀ Kh) (min h₀ 1) R' ∧ Lip s n (small h₀ Kh) (min h₀ 1) R' l ∧
      ∀ x y, ‖s x - s y‖ ≤ l * ‖x - y‖ := by
  have V0 := Vq_nonneg T.conf
  have C0 := T.conf.C0
  have R0 := B.R0
  have S1 : 0 ≤ S 1 := (norm_nonneg _).trans (T.force.bound 1 le_rfl 0)
  have b1 : ∀ b x, ‖n b x‖ ≤ |M 0| := fun b x => by
    have := B.dn b 0 x; rw [norm_iteratedFDeriv_zero] at this; exact this.trans (le_abs_self _)
  have b2 : ∀ b x, ‖Sh b x‖ ≤ |M 0| := fun b x => by
    have := B.dS b 0 x; rw [norm_iteratedFDeriv_zero] at this; exact this.trans (le_abs_self _)
  have M0 := abs_nonneg (M 0)
  have M1 := abs_nonneg (M 1)
  have cn : ∀ {G : Type _} [NormedAddCommGroup G] {f : E → G}, (∀ x, ‖f x‖ ≤ |M 0|) →
      Slow (Vq a W) fun z : E × E => ‖f z.1‖ := fun {G _ f} hf =>
    (Slow.const V0 |M 0|).mono fun z => by rw [abs_norm, abs_abs]; exact hf _
  refine ⟨C + R + |M 0|, S 1 + |M 1|, ⟨by positivity, scs T, fun b => ?_, fun b => ?_, T.ps, B.pn, B.pS, fun z => ?_,
    fun b x => ?_, fun b x => ?_, fun h h0 h1 b x => ?_, fun h b => ?_⟩, ⟨by positivity, fun b x y => ?_,
    fun h h0 h1 b x y => ?_⟩, fun x y => ?_⟩
  · exact SC_pos V0 (B.sn b) (cn (b1 b)) fun i _ => B.dn b i
  · exact SC_pos V0 (B.sS b) (cn (b2 b)) fun i _ => B.dS b i
  · refine (T.conf.bs z).trans ?_
    have := V0 z
    gcongr; linarith
  · linarith [b1 b x]
  · linarith [b2 b x]
  · rw [small_eq h0 (h1.trans (min_le_left _ _))]
    refine (B.damp h h0 (h1.trans (min_le_left _ _)) b x).trans ?_
    gcongr; linarith
  · by_cases k : 0 < h ∧ h ≤ h₀
    · rw [small_eq k.1 k.2]
      have : LipschitzWith (Real.toNNReal (R * h)) (Kh h b) := LipschitzWith.of_dist_le_mul fun x y => by
        rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (mul_nonneg R0 k.1.le)]
        exact B.lipK h k.1 k.2 b x y
      exact this.continuous
    · have : small h₀ Kh h b = fun _ => 1 := by funext x; simp only [small, if_neg k]
      rw [this]; exact continuous_const
  · have e : (s x + n b x) - (s y + n b y) = (s x - s y) + (n b x - n b y) := by abel
    rw [e, add_mul]
    refine (norm_add_le _ _).trans (add_le_add (lip_of T.force.smooth (T.force.bound 1 le_rfl) x y) ?_)
    exact lip_of (B.sn b) (fun x => (B.dn b 1 x).trans (le_abs_self _)) x y
  · rw [small_eq h0 (h1.trans (min_le_left _ _))]
    refine (B.lipK h h0 (h1.trans (min_le_left _ _)) b x y).trans ?_
    gcongr; linarith
  · refine (lip_of T.force.smooth (T.force.bound 1 le_rfl) x y).trans ?_
    gcongr; linarith

/-- A stationary law of the chain and one of its palindromic form have the same positions. -/
theorem same_mean {V : E × E → ℝ} (mV : Measurable V) {f : E → ℝ} (hf : Test V Γ fun z : E × E => f z.1) {θ B h : ℝ} (θ0 : 0 < θ)
    {μ μ' : Measure (E × E)} (bμ : ∫⁻ z, ENNReal.ofReal (exp (θ * V z)) ∂μ ≤ ENNReal.ofReal B)
    (bμ' : ∫⁻ z, ENNReal.ofReal (exp (θ * V z)) ∂μ' ≤ ENNReal.ofReal B)
    (eq : ∀ g : E × E → ℝ≥0∞, Measurable g → InvE Γ g → ∫⁻ z, ∫⁻ y, g y ∂refresh E (γ / 2) h z ∂μ' = ∫⁻ z, g z ∂μ) :
    Integrable (fun z : E × E => f z.1) μ ∧ ∫ z, f z.1 ∂μ = ∫ z, f z.1 ∂μ' := by
  have mf : Measurable f := hf.1.1.continuous.measurable.comp (measurable_prodMk_right (y := (0 : E)))
  have i1 : Integrable (fun z : E × E => f z.1) μ := slow_int (mf.comp measurable_fst) mV hf.1.slow' θ0
    ENNReal.ofReal_ne_top bμ
  have i2 : Integrable (fun z : E × E => f z.1) μ' := slow_int (mf.comp measurable_fst) mV hf.1.slow' θ0
    ENNReal.ofReal_ne_top bμ'
  have pf : ∀ g ∈ Γ, ∀ x, f (x + g) = f x := fun g hg x => by simpa using hf.2 g hg (x, 0)
  have pos : ∀ F : E → ℝ≥0∞, Measurable F → (∀ g ∈ Γ, ∀ x, F (x + g) = F x) → ∫⁻ z : E × E, F z.1 ∂μ = ∫⁻ z, F z.1 ∂μ' :=
    fun F mF pF => by
      rw [← eq (fun z => F z.1) (by fun_prop) fun g hg z => by simp only [Prod.fst_add, pF g hg]]
      refine lintegral_congr fun z => ?_
      rw [lint_O (γ / 2) h (by fun_prop)]
      simp [mv]
  refine ⟨i1, ?_⟩
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part i1, integral_eq_lintegral_pos_part_sub_lintegral_neg_part i2]
  rw [pos (fun x => ENNReal.ofReal (f x)) (by fun_prop) fun g hg x => by simp only [pf g hg x],
    pos (fun x => ENNReal.ofReal (-f x)) (by fun_prop) fun g hg x => by simp only [pf g hg x]]

variable [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] [Fintype Ω] {p : Ω → ℝ} {w : Ω → List β} {m : ℕ}

/-- The theorem for the damping `small h₀ Kh`. -/
theorem epochsS (T : Space Γ r μ₀ U s g W S γ a κ K L C) (B : Bat Γ n Sh Kh M h₀ R) (hp : Wt p) (m0 : 0 < m)
    (hm : ∀ i, (w i).length = m) (zero : ∀ x, ∑ i, p i • nS n (w i) x = 0) :
    ∃ h₁, 0 < h₁ ∧ (∀ h, 0 < h → h ≤ h₁ → One Γ (epoch s n (small h₀ Kh) γ p w h)) ∧
      ∀ f : E → ℝ, Test (Vq a W) Γ (fun z : E × E => f z.1) → ∀ φ, Test (Vq a W) Γ φ →
        (∀ z, gen s γ φ z = f z.1 - ∫ x, f x ∂μ₀.tilted fun x => -U x) →
        (∃ v, Test (Vq a W) Γ v ∧ Corr (μ₀.tilted fun x => -U x) s n Sh γ m p w φ v) ∧
        ∀ v, Test (Vq a W) Γ v → Corr (μ₀.tilted fun x => -U x) s n Sh γ m p w φ v →
          Order12 Γ (μ₀.tilted fun x => -U x) (epoch s n (small h₀ Kh) γ p w) h₁ f
            (cool (μ₀.tilted fun x => -U x) m p w n Sh φ) (hsq (μ₀.tilted fun x => -U x) s n Sh γ m p w φ v) := by
  obtain ⟨κ', K', θ₀, Cv, n₀, Y⟩ := sys T
  obtain ⟨R', l, N, Li, hl⟩ := reg T B
  have hh : 0 < min h₀ 1 := lt_min B.h0 one_pos
  have mp : (0 : ℝ) < m := by exact_mod_cast m0
  have hw : ∀ i, w i ≠ [] := fun i h => by have := hm i; rw [h] at this; simp at this; omega
  obtain ⟨h₁, θ, A, h10, h11, θ0, A0, F⟩ := law T.conf N hh (min_le_right _ _) Li hl B.small_pK T.pV T.recur T.red hp hw
  obtain ⟨θ', θ'0, iV⟩ := T.iV
  have P : Prd (Vq a W) Γ s (μ₀.tilted fun x => -U x) :=
    prd (quad_of_sys Y) T.base T.smooth T.grad T.pU T.iU (scs T) θ'0 iV
  have pp := P.prob
  have mV := (Vq_cont T.conf).measurable
  refine ⟨min h₁ ((m : ℝ)⁻¹ * min h₀ 1), by positivity, fun h h0 h1 => (F h h0 (h1.trans (min_le_left _ _))).1,
    fun f hf φ t e => ⟨corr_exists Y P N hh (min_le_right _ _) hp m0 hm zero t, fun v tv ev => ?_⟩⟩
  have ef : ∫ z : E × E, f z.1 ∂(μ₀.tilted fun x => -U x).prod (stdGaussian E) = ∫ x, f x ∂μ₀.tilted fun x => -U x := by
    rw [integral_fun_fst (μ := μ₀.tilted fun x => -U x) (ν := stdGaussian E) f]; simp
  rw [← ef] at e
  obtain ⟨D, D0, hD⟩ := bias_with Y P N hh (min_le_right _ _) hp m0 hm zero θ0 A0 hf t e tv ev
  rw [ef] at hD
  refine ⟨D, D0, fun h h0 h1 μ hμ sμ => ?_⟩
  obtain ⟨μ', hμ', sμ', bμ, bμ', eq⟩ := (F h h0 (h1.trans (min_le_left _ _))).2 μ hμ sμ
  obtain ⟨i1, this⟩ := same_mean mV hf θ0 bμ bμ' eq
  refine ⟨i1, ?_⟩
  rw [this]
  refine hD h h0 ?_ μ' hμ' sμ' bμ'
  calc (m : ℝ) * h ≤ m * ((m : ℝ)⁻¹ * min h₀ 1) := by gcongr; exact h1.trans (min_le_right _ _)
    _ = _ := by field_simp

/-- **The setting**: `pr` is the target, `s` its score, `N` measures growth and `Γ` holds the translations. The cases are
`target_space` and `target_torus`. -/
def Target (N : E × E → ℝ) (Γ : Set E) (pr : Measure E) (s : E → E) (γ : ℝ) : Prop :=
  ∃ r μ₀ U, Good N Γ r μ₀ U s γ ∧ μ₀.tilted (fun x => -U x) = pr

/-- **The whole space**, for a potential whose score points inward. -/
theorem target_space (hγ : 0 < γ) (hU : ContDiff ℝ ∞ U) (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫) (hs : Force s S) {α ζ : ℝ}
    (α0 : 0 < α) (inw : ∀ x, ⟪x, s x⟫ ≤ -α * ‖x‖ ^ 2 + ζ) :
    Target (fun z : E × E => ‖z‖ ^ 2) {0} (volume.tilted fun x => -U x) s γ := by
  obtain ⟨c, G⟩ := good_space hγ hU gr hs α0 inw
  exact ⟨_, _, _, G, tilt_const _ _ _⟩

/-- **A torus.** -/
theorem target_torus {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E) (hγ : 0 < γ) (hU : ContDiff ℝ ∞ U) (hs : ContDiff ℝ ∞ s)
    (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫) (pU : ∀ g ∈ lat b, ∀ x, U (x + g) = U x) :
    Target (fun z : E × E => ‖z.2‖ ^ 2) (lat b) ((volume.restrict (ZSpan.fundamentalDomain b)).tilted fun x => -U x) s γ :=
  ⟨_, _, _, good_torus b hγ hU hs gr pU, rfl⟩

/-- **The statement on the chain of epochs.** For every small step size it has exactly one stationary law. The Poisson equation
for a function `f(x)` has a solution, and every solution `φ` gives the mean `E f + h c + h² b + O(h³)` of `f` under the
stationary law, with `c = cool φ` and `b = hsq φ v`, where `v` is a corrector of `φ`. `N` measures growth. -/
def Statement (N : E × E → ℝ) (Γ : Set E) (pr : Measure E) (s : E → E) (n : β → E → E) (Sh : β → E → E →L[ℝ] E)
    (Kh : ℝ → β → E → E →L[ℝ] E) (γ : ℝ) (m : ℕ) (p : Ω → ℝ) (w : Ω → List β) : Prop :=
  ∃ h₁, 0 < h₁ ∧ (∀ h, 0 < h → h ≤ h₁ → One Γ (epoch s n Kh γ p w h)) ∧
    ∀ f : E → ℝ, Test N Γ (fun z : E × E => f z.1) →
      (∃ φ, Test N Γ φ ∧ ∀ z, gen s γ φ z = f z.1 - ∫ x, f x ∂pr) ∧
      ∀ φ, Test N Γ φ → (∀ z, gen s γ φ z = f z.1 - ∫ x, f x ∂pr) →
        (∃ v, Test N Γ v ∧ Corr pr s n Sh γ m p w φ v) ∧
        ∀ v, Test N Γ v → Corr pr s n Sh γ m p w φ v →
          Order12 Γ pr (epoch s n Kh γ p w) h₁ f (cool pr m p w n Sh φ) (hsq pr s n Sh γ m p w φ v)

/-- **The stationary law of the chain of epochs.** The law of the word of `m` batches is arbitrary, up to the condition that the
sum of the errors over an epoch has mean zero. -/
theorem epochs {N : E × E → ℝ} {pr : Measure E} (G : Target N Γ pr s γ) (B : Bat Γ n Sh Kh M h₀ R) (hp : Wt p) (m0 : 0 < m)
    (hm : ∀ i, (w i).length = m) (zero : ∀ x, ∑ i, p i • nS n (w i) x = 0) : Statement N Γ pr s n Sh Kh γ m p w := by
  obtain ⟨r, μ₀, U, G, rfl⟩ := G
  have G' := G
  obtain ⟨g, W, S, a, κ, K, L, C, c, T, hc, q1, q2⟩ := G
  obtain ⟨h₁, h10, F1, F2⟩ := epochsS T B hp m0 hm zero
  have e : ∀ h, 0 < h → h ≤ min h₁ h₀ → epoch s n (small h₀ Kh) γ p w h = epoch s n Kh γ p w h := fun h k1 k2 => by
    have : kF s n (small h₀ Kh) h = kF s n Kh h := by unfold kF; rw [small_eq k1 (k2.trans (min_le_right _ _))]
    unfold epoch Pk kK; rw [this]
  refine ⟨min h₁ h₀, lt_min h10 B.h0, fun h k1 k2 => ?_, fun f hf => ⟨?_, fun φ t q => ?_⟩⟩
  · have := F1 h k1 (k2.trans (min_le_left _ _))
    rwa [e h k1 k2] at this
  · obtain ⟨φ, t, q⟩ := G'.solvable _ hf
    have pp : IsProbabilityMeasure (μ₀.tilted fun x => -U x) := by
      obtain ⟨κ', K', θ₀, Cv, n₀, Y⟩ := sys T
      obtain ⟨θ, θ0, iV⟩ := T.iV
      exact (prd (quad_of_sys Y) T.base T.smooth T.grad T.pU T.iU (scs T) θ0 iV).prob
    have ef : ∫ z : E × E, f z.1 ∂(μ₀.tilted fun x => -U x).prod (stdGaussian E) = ∫ x, f x ∂μ₀.tilted fun x => -U x := by
      rw [integral_fun_fst (μ := μ₀.tilted fun x => -U x) (ν := stdGaussian E) f]; simp
    rw [ef] at q
    exact ⟨φ, t, q⟩
  · obtain ⟨⟨v, tv, ev⟩, F⟩ := F2 f (test_swap hc q2 hf) φ (test_swap hc q2 t) q
    refine ⟨⟨v, test_swap hc q1 tv, ev⟩, fun v tv ev => ?_⟩
    obtain ⟨D, D0, hD⟩ := F v (test_swap hc q2 tv) ev
    refine ⟨D, D0, fun h k1 k2 => ?_⟩
    have := hD h k1 (k2.trans (min_le_left _ _))
    rwa [e h k1 k2] at this

end RTS.EpoMain
