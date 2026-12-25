import RTS.Bias.RandomLength.MixedSchemeBias
import RTS.Bias.ShortTrajectories.SplittingStepBound

/-!
# A random scheme for every step (paper: `prop:random-scheme`)

* `random_scheme`: parts (i) and (ii) for a radial regular target in dimension `D ≥ 3` and finitely many palindromic
  compositions of drifts and exact kicks with nonnegative arcs.
* `random_gauss`: part (iii). On the Gaussian the coefficient of `h²` is `∑ p_j 12 β₂(l j)` times that of DKD.
* `Mk_steps`: the chain in words. Draw the velocity, make `K` random steps, each with a scheme that is drawn afresh
  (`stepK`), and keep the position.
* `Mk_same`: if all compositions agree, the chain is that of `thm:gauss-clean`.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal

namespace RTS.MixtMain

open FlowSteps hiding Pot
open Sampler FlowMap ShadowThm ShadowDensity ShadowWord ShadowGauss BiasHarris BiasAbstract BiasKernel BiasMain BiasTame
  BiasSource BiasRun BiasErgodic BiasDrift BiasGauss GaussianStart MixtWord MixtErg MixtBias
open BiasNoise (Pot)

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {J : Type} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J] {L : E → ℝ} {l : J → List Sub} {m b M Γ γ : ℝ}

/-! ### The chain -/

/-- One step of size `t` from the state `z`, with a scheme that is drawn from `P`. -/
noncomputable def stepK (L : E → ℝ) (l : J → List Sub) (P : Measure J) (t : ℝ) : Kernel (Phase E) (Phase E) :=
  ker P fun p : Phase E × J => st (fld (scr L)) ((l p.2).map (scale t)) p.1

theorem meas_stepK (h : Tame L m b M Γ γ) (t : ℝ) :
    Measurable fun p : Phase E × J => st (fld (scr L)) ((l p.2).map (scale t)) p.1 :=
  measurable_from_prod_countable_left fun j => (meas_word h ((l j).map (scale t))).1

theorem meas_steps (h : Tame L m b M Γ γ) (t : ℝ) (K : ℕ) :
    Measurable fun p : Phase E × (Fin K → J) => st (fld (scr L)) (mw l t (List.ofFn p.2)) p.1 :=
  measurable_from_prod_countable_left fun ω => (meas_word h (mw l t (List.ofFn ω))).1

/-- `K` random steps are one pass through a random word. -/
theorem steps (P : Measure J) [IsProbabilityMeasure P] (h : Tame L m b M Γ γ) (t : ℝ) (K : ℕ) :
    ker (Measure.pi fun _ : Fin K => P) (fun p : Phase E × (Fin K → J) => st (fld (scr L)) (mw l t (List.ofFn p.2)) p.1) =
        stepK L l P t ^ K := by
  induction K with
  | zero =>
    ext1 z
    refine Measure.ext_of_lintegral _ fun g hg => ?_
    have e0 : stepK L l P t ^ 0 = Kernel.id := pow_zero _
    rw [lintegral_ker (meas_steps h t 0) hg, e0, Kernel.id_apply, lintegral_dirac' _ hg]
    simp [mw_nil, st, run]
  | succ K ih =>
    ext1 z
    refine Measure.ext_of_lintegral _ fun g hg => ?_
    have m1 := meas_steps (l := l) h t K
    have e1 : stepK L l P t ^ (K + 1) = (stepK L l P t ^ K) ∘ₖ stepK L l P t := pow_succ _ _
    rw [lintegral_ker (meas_steps h t (K + 1)) hg, e1, ← ih, Kernel.lintegral_comp _ _ _ hg, stepK,
      lintegral_ker (meas_stepK h t) hg.lintegral_kernel]
    have mp := measurePreserving_piFinSuccAbove (fun _ : Fin (K + 1) => P) 0
    have m2 : Measurable fun q : J × (Fin K → J) => g (st (fld (scr L)) (mw l t (q.1 :: List.ofFn q.2)) z) :=
        measurable_of_countable _
    have e := mp.lintegral_comp m2
    have e2 : ∀ ω : Fin (K + 1) → J, g (st (fld (scr L)) (mw l t (List.ofFn ω)) z) =
        g (st (fld (scr L))
            (mw l t
                ((MeasurableEquiv.piFinSuccAbove (fun _ => J) 0 ω).1 :: List.ofFn
                    (MeasurableEquiv.piFinSuccAbove (fun _ => J) 0 ω).2)) z) := fun ω => by
      rw [List.ofFn_succ]; rfl
    simp only [e2]
    rw [e, lintegral_prod _ m2.aemeasurable]
    refine lintegral_congr fun j => ?_
    rw [lintegral_ker m1 hg]
    simp only [mw_cons, st_append]

/-- **The chain**: from `x` draw the velocity, make `K` random steps of size `S/K`, and keep the position. -/
theorem Mk_steps [Nontrivial E] (P : Measure J) [IsProbabilityMeasure P] (h : Tame L m b M Γ γ) (S : ℝ) (K : ℕ) (x : E) :
    Mk L l P S K x = ((stepK L l P (S / K) ^ K) ∘ₘ (unif E).map fun u => (x, u)).map Prod.fst := by
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  have m1 := (meas_mix h l S K).1
  have m2 := meas_steps (l := l) h (S / K) K
  have m3 : Measurable fun u : Dir E => (x, u) := measurable_prodMk_left
  have hg' : Measurable fun z : Phase E => g z.1 := hg.comp measurable_fst
  have m4 : Measurable fun θ : Dir E × (Fin K → J) => g (mF L l S K (x, θ)) := hg.comp (m1.comp measurable_prodMk_left)
  rw [Mk, lintegral_ker m1 hg, lintegral_map hg measurable_fst,
      Measure.lintegral_bind (Kernel.aemeasurable _) hg'.aemeasurable,
    lintegral_map hg'.lintegral_kernel m3, lintegral_prod _ m4.aemeasurable]
  refine lintegral_congr fun u => ?_
  rw [← steps P h, lintegral_ker m2 hg']
  rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J] in
theorem st_same {l₀ : List Sub} (hl : ∀ j, l j = l₀) (F : E → E) (t : ℝ) (w : List J) (z : Phase E) :
    st F (mw l t w) z = (st F (l₀.map (scale t)))^[w.length] z := by
  induction w generalizing z with
  | nil => rfl
  | cons j w ih => rw [mw_cons, st_append, ih, List.length_cons, Function.iterate_succ_apply, hl]

/-- If all compositions agree, this is the chain of `thm:gauss-clean`. -/
theorem Mk_same [Nontrivial E] (P : Measure J) [IsProbabilityMeasure P] (h : Tame L m b M Γ γ) {l₀ : List Sub}
    (hl : ∀ j, l j = l₀) (S : ℝ) (K : ℕ) :
    Mk L l P S K = Tk L l₀ S K := by
  ext1 x
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  have m1 := (meas_mix h l S K).1
  have m2 : Measurable (cF L l₀ S K) := measurable_fst.comp (meas_wend h l₀ S K).1
  have m4 : Measurable fun θ : Dir E × (Fin K → J) => g (mF L l S K (x, θ)) := hg.comp (m1.comp measurable_prodMk_left)
  rw [Mk, Tk, lintegral_ker m1 hg, lintegral_ker m2 hg, lintegral_prod _ m4.aemeasurable]
  refine lintegral_congr fun u => ?_
  have e : ∀ ω : Fin K → J, mF L l S K (x, (u, ω)) = cF L l₀ S K (x, u) := fun ω => by
    rw [mF, st_same hl, List.length_ofFn]; rfl
  simp only [e, lintegral_const, measure_univ, mul_one]

/-! ### The theorem -/

variable [Nontrivial E] (P : Measure J) [IsProbabilityMeasure P]

/-- **`prop:random-scheme`(i), (ii).** Every step draws its composition `l j` with probability `P {j}`, independently of
everything else. -/
theorem random_scheme (hrot : ∀ (g : E ≃ₗᵢ[ℝ] E) x, L (g x) = L x) (h : Tame L m b M Γ γ) (hD : 3 ≤ Module.finrank ℝ E)
    (hp : ∀ j, Pos (l j)) (hl : ∀ j, (l j).reverse = l j) (hd : ∀ j, dsum (l j) = 1) (hk : ∀ j, ksum (l j) = 1)
    {S lam : ℝ} (S0 : 0 < S) (l0 : 0 < lam) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → Measure E, ∃ a : J → E → ℝ,
      (∀ K ≥ K₀, Erg (Mk L l P S K) (wt lam) C ρ M' (μ K) ∧ ∀ g : E ≃ₗᵢ[ℝ] E, (μ K).map g = μ K) ∧
      (∀ j, Pot L S lam (src L (l j) S) (a j)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ K : ℕ in atTop, ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ y, f y ∂μ K - ∫ y, f y ∂pos L - (S / K) ^ 2 * ∑ j, P.real {j} * ∫ x, a j x * f x ∂pos L| ≤ ε * (S / K) ^ 2 :=
  radial_mix P hrot h hD (fun j => GapWord.scheme h (by omega) (hp j) (hl j) (hd j) (hk j)) S0 l0

/-- **`prop:random-scheme`(iii).** On the Gaussian the coefficient is the mean of `12 β₂` times that of DKD, for every
`S > 0`. -/
theorem random_gauss (hD : 3 ≤ Module.finrank ℝ E) (hp : ∀ j, Pos (l j)) (hl : ∀ j, (l j).reverse = l j)
    (hd : ∀ j, dsum (l j) = 1) (hk : ∀ j, ksum (l j) = 1) {S lam : ℝ} (S0 : 0 < S) (l0 : 0 < lam) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ ν : ℕ → Measure E, ∃ a : E → ℝ,
      (∀ K ≥ K₀, Erg (Tk L0 (DKD 1) S K) (wt lam) C ρ M' (μ K) ∧ Erg (Mk L0 l P S K) (wt lam) C ρ M' (ν K)) ∧
      Pot (L0 : E → ℝ) S lam (src L0 (DKD 1) S) a ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ K : ℕ in atTop, ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ y, f y ∂μ K - ∫ y, f y ∂stdGaussian E - (S / K) ^ 2 * ∫ x, a x * f x ∂stdGaussian E| ≤ ε * (S / K) ^ 2 ∧
        |∫ y, f y ∂ν K - ∫ y, f y ∂stdGaussian E -
          (S / K) ^ 2 * ((∑ j, P.real {j} * (12 * beta (l j))) * ∫ x, a x * f x ∂stdGaussian E)| ≤ ε * (S / K) ^ 2 := by
  have hD2 : 2 ≤ Module.finrank ℝ E := by omega
  obtain ⟨C, ρ, M', K₀, ν, b, e1, e2, e3⟩ := random_scheme (L := (L0 : E → ℝ)) P rot_L0 tame_L0 hD hp hl hd hk S0 l0
  obtain ⟨C₁, ρ₁, M₁, K₁, μ, a, d1, -, d3, d4, d5, d6, -, d7⟩ :=
    radial_clean (L := (L0 : E → ℝ)) rot_L0 tame_L0 hD (scheme_DKD tame_L0 hD2) S0 l0
  have pa : Pot (L0 : E → ℝ) S lam (src L0 (DKD 1) S) a := ⟨d3, d4, d5, d6⟩
  have eb : ∀ j, b j = fun x => 12 * beta (l j) * a x := fun j => by
    refine same rot_L0 tame_L0 hD S0 l0 (e2 j) ⟨continuous_const.mul pa.cont, ?_, fun x => ?_, ?_⟩
    · obtain ⟨A, hA⟩ := pa.bd
      refine ⟨|12 * beta (l j)| * A, fun x => ?_⟩
      rw [abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hA x) (abs_nonneg _)
    · rw [integral_const_mul, src_gauss (l j), ← pa.eq x]; ring
    · rw [integral_const_mul, pa.mean, mul_zero]
  refine ⟨max C₁ C, max ρ₁ ρ, max M₁ M', max K₁ K₀, μ, ν, a, fun K hK => ?_, pa, fun ε ε0 => ?_⟩
  · have h1 := (d1 K ((le_max_left _ _).trans hK)).1
    have h2 := (e1 K ((le_max_right _ _).trans hK)).1
    have r : max ρ₁ ρ < 1 := max_lt h1.r1 h2.r1
    exact ⟨weaken (one_le_wt l0.le) h1 (le_max_left _ _) (le_max_left _ _) r (le_max_left _ _),
      weaken (one_le_wt l0.le) h2 (le_max_right _ _) (le_max_right _ _) r (le_max_right _ _)⟩
  · filter_upwards [d7 ε ε0, e3 ε ε0] with K h1 h2 f mf hf
    have g1 := h1 f mf hf
    have g2 := h2 f mf hf
    rw [pos_L0] at g1 g2
    refine ⟨g1, ?_⟩
    have e : ∑ j, P.real {j} * ∫ x, b j x * f x ∂stdGaussian E =
        (∑ j, P.real {j} * (12 * beta (l j))) * ∫ x, a x * f x ∂stdGaussian E := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [eb j]
      simp only [mul_assoc]
      rw [integral_const_mul, integral_const_mul]
    rwa [e] at g2

end RTS.MixtMain
