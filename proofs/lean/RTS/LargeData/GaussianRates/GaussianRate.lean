import RTS.LargeData.GaussianRates.AlgorithmRateHypotheses
import RTS.LargeData.GaussianRates.GaussianCoupling

/-!
# The rate of the algorithm on Gaussian targets at every friction (paper: `prop:gauss-rate`)

`gauss_rate` is the statement of the paper for the algorithm with two halves and the cut `3/2`: two copies, the stationary law, the approach to it and
the autocorrelations, with one explicit rate `r`. It uses `GsrStep` (the algorithm satisfies the hypotheses) and `GsrCore` (the consequences).
-/

open Finset Real MeasureTheory Measure ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.GsrMain

open CutSharp AlgoTwo BatchVar DampCov NoiseLimit HalvesRule RandomStep RateAlgo RateTransport RateEss GsrForm GsrPair GsrLaw GsrStep GsrCore

section rms

variable {Z : Type*} [MeasurableSpace Z] {a b : Measure Z} [IsProbabilityMeasure a]

/-- A coupling bounds the difference of the root mean squares of a function. -/
theorem rms_le {Q : Measure (Z × Z)} (hQ : Q ∈ Cpl a b) {f : Z → ℝ} (mf : Measurable f) (fa : MemLp f 2 a) (fb : MemLp f 2 b) {D : ℝ} (D0 : 0 ≤ D)
    (hD : ∫⁻ o, ENNReal.ofReal ((f o.1 - f o.2) ^ 2) ∂Q ≤ ENNReal.ofReal D) : |√(∫ x, f x ^ 2 ∂a) - √(∫ x, f x ^ 2 ∂b)| ≤ √D := by
  have pQ : IsProbabilityMeasure Q := cpl_prob hQ
  have X2 : MemLp (fun o : Z × Z => f o.1) 2 Q := by
    have := fa; rw [← hQ.1] at this; exact this.comp_of_map measurable_fst.aemeasurable
  have Y2 : MemLp (fun o : Z × Z => f o.2) 2 Q := by
    have := fb; rw [← hQ.2] at this; exact this.comp_of_map measurable_snd.aemeasurable
  have e1 : ∫ x, f x ^ 2 ∂a = ∫ o, f o.1 ^ 2 ∂Q := by
    rw [← hQ.1, integral_map measurable_fst.aemeasurable (mf.pow_const 2).aestronglyMeasurable]
  have e2 : ∫ x, f x ^ 2 ∂b = ∫ o, f o.2 ^ 2 ∂Q := by
    rw [← hQ.2, integral_map measurable_snd.aemeasurable (mf.pow_const 2).aestronglyMeasurable]
  have iXY : Integrable (fun o : Z × Z => f o.1 * f o.2) Q := X2.integrable_mul Y2
  obtain ⟨A, hA⟩ : ∃ A, A = ∫ o, f o.1 ^ 2 ∂Q := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = ∫ o, f o.2 ^ 2 ∂Q := ⟨_, rfl⟩
  have A0 : 0 ≤ A := by rw [hA]; exact integral_nonneg fun _ => sq_nonneg _
  have B0 : 0 ≤ B := by rw [hB]; exact integral_nonneg fun _ => sq_nonneg _
  have d : ∫ o, (f o.1 - f o.2) ^ 2 ∂Q = A + B + -2 * ∫ o, f o.1 * f o.2 ∂Q := by
    have : ∀ o : Z × Z, (f o.1 - f o.2) ^ 2 = f o.1 ^ 2 + f o.2 ^ 2 + -2 * (f o.1 * f o.2) := fun o => by ring
    simp only [this]
    rw [int3 X2.integrable_sq Y2.integrable_sq (iXY.const_mul _), integral_const_mul, hA, hB]
  have d2 : ∫ o, (f o.1 - f o.2) ^ 2 ∂Q ≤ D := by
    have L2 : MemLp (fun o : Z × Z => f o.1 - f o.2) 2 Q := X2.sub Y2
    rw [← ENNReal.ofReal_le_ofReal_iff D0, ofReal_integral_eq_lintegral_ofReal L2.integrable_sq (.of_forall fun _ => sq_nonneg _)]
    exact hD
  have cs := cs2 X2 Y2
  rw [← hA, ← hB] at cs
  have c1 : ∫ o, f o.1 * f o.2 ∂Q ≤ √A * √B := by
    rw [← sqrt_mul A0]; exact (le_abs_self _).trans (abs_le_sqrt cs)
  rw [e1, e2, ← hA, ← hB]
  refine abs_le_sqrt ?_
  calc (√A - √B) ^ 2 = A + B + -2 * (√A * √B) := by
        have := sq_sqrt A0; have := sq_sqrt B0; ring_nf; linarith
    _ ≤ D := by linarith

end rms

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] {w : ι → ℝ} {ξ : ι → E} {H : E →L[ℝ] E} {m : E} {h γ l : ℝ}
variable [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))] {ν : Measure ((J → ι) × (J → ι))} [IsProbabilityMeasure ν]

/-- The kernel of the algorithm on the target `N(m, H⁻¹)` when the errors of the scores are `ξ i`. -/
noncomputable abbrev Pg (ν : Measure ((J → ι) × (J → ι))) (ξ : ι → E) (H : E →L[ℝ] E) (m : E) (h γ : ℝ) : Kernel (E × E) (E × E) :=
  Pa ν (fun y => -H (y - m)) (fun i _ => ξ i) h γ

/-- The kernel of two copies of the algorithm that use the same batches and the same refresh vectors. -/
noncomputable abbrev Pg2 (ν : Measure ((J → ι) × (J → ι))) (ξ : ι → E) (H : E →L[ℝ] E) (m : E) (h γ : ℝ) :
    Kernel ((E × E) × (E × E)) ((E × E) × (E × E)) :=
  rk (ν.prod (stdGaussian E)) (twin (step (fun y => -H (y - m)) (fun i _ => ξ i) h γ))

/-- **`prop:gauss-rate`.** The target is `N(m, H⁻¹)` with `l ≤ H` and `h² H ≤ 0.16`, the friction `γ` is any positive number, and the errors of the scores do
not depend on the position. `S2` is the largest eigenvalue of their covariance and `2 card J` the size of the batch. The rate is `r`. The bounds `a'` and `a` of
the second moments are those of `thm:step-rule`, without or with the step rule.

(i) Two copies with the same batches and refresh vectors, from every joint start. (ii) There is exactly one stationary law. Its mean is `m`, its second moments
are between `a'` and `a` times those of the target, and the law after `k` steps has a coupling with it with an explicit distance. (iii) The sum of the
autocorrelations of a linear function of the position, and of a function with Lipschitz constant one. -/
theorem gauss_rate (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (hξ : ∑ x, w x • ξ x = 0) (hN : 2 ≤ Fintype.card J)
    (hν : ∀ b, ν.real {b} = pp (pr w) b) (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (l0 : 0 < l) (hl : ∀ x, l * ‖x‖ ^ 2 ≤ ⟪H x, x⟫) (h0 : 0 < h) (hγ : 0 < γ)
    (hH : ∀ x, h ^ 2 * ⟪H x, x⟫ ≤ 0.16 * ‖x‖ ^ 2) {S2 z c r Q a a' : ℝ} (hS : ∀ e, ⟪Cv w ξ e, e⟫ ≤ S2 * ‖e‖ ^ 2) (S0 : 0 ≤ S2)
    (hz : z = min (h ^ 2 * S2 / (2 * Fintype.card J)) (3 / 2)) (hc : c = exp (-γ * h)) (hQ : Q = (1 - c) * (1 - c + 19 / 32 * z) / (h ^ 2 * l))
    (hr : r = (1 - c ^ 2) / (4.375 + 2.5 * Q))
    (ha : a' = 0.514 ∧ a = max 1.485 (1 + 0.944 * (exc J w ξ h / tanh (γ * h / 2))) ∨ a' = 0.841 ∧ a = 1.146 ∧ Rule J w ξ γ h) :
    0 < r ∧ r < 1 ∧ ∃ I : E →L[ℝ] E, (∀ x, H (I x) = x) ∧
      (∀ (P : Measure ((E × E) × (E × E))) (N : ℝ), 0 ≤ N →
        ∫⁻ o, ENNReal.ofReal (⟪H (o.1.1 - o.2.1), o.1.1 - o.2.1⟫ + 5 / 3 * ‖o.1.2 - o.2.2‖ ^ 2) ∂P ≤ ENNReal.ofReal N → ∀ (k : ℕ) (u : E),
        ∫⁻ o, ENNReal.ofReal (⟪u, o.1.1 - o.2.1⟫ ^ 2) ∂((Pg2 ν ξ H m h γ ^ k : Kernel _ _) ∘ₘ P) ≤
          ENNReal.ofReal ((1.1 + 0.4 * Q) * (1 - r) ^ k * ⟪u, I u⟫ * N)) ∧
      ∃ μs : Measure (E × E), Fin2 m μs ∧ Pg ν ξ H m h γ ∘ₘ μs = μs ∧
        (∀ μ' : Measure (E × E), IsProbabilityMeasure μ' → Pg ν ξ H m h γ ∘ₘ μ' = μ' → μ' = μs) ∧ (∀ y, ∫ o, ⟪y, o.1⟫ ∂μs = ⟪y, m⟫) ∧
        (∀ y, a' * ⟪y, I y⟫ ≤ ∫ o, ⟪y, o.1 - m⟫ ^ 2 ∂μs ∧ ∫ o, ⟪y, o.1 - m⟫ ^ 2 ∂μs ≤ a * ⟪y, I y⟫) ∧
        (∀ (X : Measure (E × E)) (N : ℝ), Fin2 m X → 0 ≤ N →
          ∫⁻ o, ENNReal.ofReal (⟪H (o.1 - m), o.1 - m⟫ + 5 / 3 * ‖o.2‖ ^ 2) ∂X ≤ ENNReal.ofReal N → ∀ k : ℕ,
          (∃ C ∈ Cpl μs (run J w ξ H m h γ X k), ∀ u : E, ∫⁻ o, ENNReal.ofReal (⟪u, o.1.1 - o.2.1⟫ ^ 2) ∂C ≤
            ENNReal.ofReal ((1.1 + 0.4 * Q) * (1 - r) ^ k * ⟪u, I u⟫ * (5 / 3 * a + N))) ∧
          ∀ u : E, |√(∫ o, ⟪u, o.1 - m⟫ ^ 2 ∂μs) - √(∫ o, ⟪u, o.1 - m⟫ ^ 2 ∂run J w ξ H m h γ X k)| ≤
            √((1.1 + 0.4 * Q) * (1 - r) ^ k * ⟪u, I u⟫ * (5 / 3 * a + N))) ∧
        (∀ u : E, u ≠ 0 → ∀ v : ℝ, v = ∫ o, (⟪u, o.1⟫ - ∫ q, ⟪u, q.1⟫ ∂μs) ^ 2 ∂μs → ∀ k : ℕ,
          1 + 2 * ∑ j ∈ range k, |acov (Pg ν ξ H m h γ) μs (fun o => ⟪u, o.1⟫) (j + 1)| / v ≤
            3 + 4 / r + 2 / r * log (5 / 3 * (a / a') * (1.1 + 0.4 * Q))) ∧
        ∀ f : E → ℝ, (∀ x y, |f x - f y| ≤ ‖x - y‖) → ∀ v : ℝ, v = ∫ o, (f o.1 - ∫ q, f q.1 ∂μs) ^ 2 ∂μs → 0 < v → ∀ k : ℕ,
          1 + 2 * ∑ j ∈ range k, |acov (Pg ν ξ H m h γ) μs (fun o => f o.1) (j + 1)| / v ≤
            3 + 4 / r + 2 / r * max 0 (log (5 / 3 * a * (1.1 + 0.4 * Q) *
              (∑ i, ⟪stdOrthonormalBasis ℝ E i, I (stdOrthonormalBasis ℝ E i)⟫) / v)) := by
  -- the two cases give the same data
  obtain ⟨q, I, V, D, Γ, b1, l1⟩ : ∃ (q : ℝ) (I V : E →L[ℝ] E), Dat (pp (pr w)) (Kg J ξ h) (Ag J w ξ h) H I V h (exp (-γ * h)) √(1 - exp (-2 * γ * h)) q
      (19 / 32 * min (h ^ 2 * S2 / (2 * Fintype.card J)) (3 / 2)) l ∧ ∃ Γ : E × E → ℝ, (∀ z, a' * Gs I V z ≤ Γ z ∧ Γ z ≤ a * Gs I V z) ∧
      ∀ X : Measure (E × E), Fin2 m X → ∃ C' ρ, 0 ≤ C' ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ k z,
        |∫ x, lin m z x ^ 2 ∂run J w ξ H m h γ X k - Γ z| ≤ C' * ρ ^ k * Gs I V z := by
    rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl, hR⟩
    · obtain ⟨I, V, t⟩ := algo_dat (m := m) w0 w1 hξ hN sH l0 hl h0 hγ hH hS S0; exact ⟨_, I, V, t⟩
    · obtain ⟨I, V, t⟩ := algo_rule (m := m) w0 w1 hξ hN sH l0 hl h0 hγ hH hS S0 hR; exact ⟨_, I, V, t⟩
  have a0 : 0 < a' ∧ a' ≤ a := by
    rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl, -⟩
    · exact ⟨by norm_num, le_trans (by norm_num) (le_max_left _ _)⟩
    · constructor <;> norm_num
  have a1 : 0 ≤ a := a0.1.le.trans a0.2
  have hn := (half_batch (J := J) (h := h) w0 w1 hξ hN).noise_mean
  rw [← hz, ← hc] at D
  have eQ : Qh h c (19 / 32 * z) l = Q := by rw [hQ]; rfl
  have er : rg h c (19 / 32 * z) l = r := by rw [hr, rg, eQ]
  have eK : kap h c (19 / 32 * z) l = 1.1 + 0.4 * Q := by rw [kap, eQ]
  obtain ⟨r0, r1⟩ := D.rg_mem
  have Q0 := D.Qh0
  rw [eQ] at Q0
  have eP : Pg ν ξ H m h γ = Pc ν (Kg J ξ h) H (nv (av ξ)) m h c √(1 - exp (-2 * γ * h)) := by rw [hc]; exact pa_eq hN
  have eP2 : Pg2 ν ξ H m h γ = P2 ν (Kg J ξ h) H (nv (av ξ)) m h c √(1 - exp (-2 * γ * h)) := by
    have : step (J := J) (fun y => -H (y - m)) (fun i (_ : E) => ξ i) h γ = Gm (Kg J ξ h) H (nv (av ξ)) m h c √(1 - exp (-2 * γ * h)) :=
      funext fun o => by rw [hc]; exact algo2_eq hN o.2.1 o.1.1 o.1.2 o.2.2
    rw [Pg2, this]
  obtain ⟨μs, pμ, inv, f2, uni⟩ := law_exists (n := nv (av ξ)) (m := m) D hν
  have lim : ∀ X : Measure (E × E), Fin2 m X → ∃ C γ', 0 ≤ C ∧ 0 < γ' ∧ γ' < 1 ∧ ∀ k z,
      |∫ w, lin m z w ^ 2 ∂law (pp (pr w)) (Kg J ξ h) H (nv (av ξ)) m h c √(1 - exp (-2 * γ * h)) X k - Γ z| ≤ C * γ' ^ k * Gs I V z := fun X hX => by
    obtain ⟨C, ρ, h1, h2, h3, k⟩ := l1 X hX
    exact ⟨C, ρ, h1, h2, h3, fun j z => by rw [hc, ← run_law hN]; exact k j z⟩
  have mom := stat_moments hν lim f2 inv
  have top : ∀ z, ∫ w, lin m z w ^ 2 ∂μs ≤ a * Gs I V z := fun z => by rw [mom]; exact (b1 z).2
  have pos : ∀ y : E, ∫ o, ⟪y, o.1 - m⟫ ^ 2 ∂μs = Γ (y, 0) := fun y => by rw [← mom]; simp [lin]
  have gs : ∀ y : E, Gs I V (y, 0) = ⟪y, I y⟫ := fun y => by simp [Gs]
  have lx : ∀ u : E, (fun o : E × E => ⟪u, o.1 - m⟫) = lin m (u, 0) := fun u => funext fun o => by simp [lin]
  have mean : ∀ u, ∫ q, ⟪u, q.1⟫ ∂μs = ⟪u, m⟫ := fun u => by
    have k0 := stat_mean D hν hn a1 f2 inv top (u, 0)
    have i1 : Integrable (fun q : E × E => ⟪u, q.1 - m⟫) μs := by
      rw [lx]; exact (f2.2 (u, 0)).integrable one_le_two
    have e1 : ∫ q, ⟪u, q.1 - m⟫ ∂μs = 0 := by simpa [lin] using k0
    have e2 : ∀ q : E × E, ⟪u, q.1⟫ = ⟪u, q.1 - m⟫ + ⟪u, m⟫ := fun q => by rw [inner_sub_right]; ring
    simp only [e2]
    rw [integral_add i1 (integrable_const _), e1, integral_const, probReal_univ, one_smul, zero_add]
  have run_f2 : ∀ X, Fin2 m X → ∀ k, Fin2 m (run J w ξ H m h γ X k) := fun X hX k => by
    rw [run_law hN, ← hc]
    induction k with
    | zero => exact hX
    | succ k ih => rw [law, Function.iterate_succ_apply', ← law]; exact (moments D.st hn ih).1
  refine ⟨er ▸ r0, er ▸ r1, I, D.st.HJ, fun P N N0 hP k u => ?_, μs, f2, by rw [eP]; exact inv, fun μ' p' i' => uni μ' p' (by rw [eP] at i'; exact i'),
    mean, fun y => ?_, fun X N fX N0 hX k => ?_, fun u hu v hv k => ?_, fun f hf v hv v0 k => ?_⟩
  · rw [eP2, ← er, ← eK]
    exact pos_le D hν N0 (pair_start D N0 hP) k u
  · rw [pos, ← gs]; exact b1 _
  · have pX := fX.1
    obtain ⟨C, hC, b⟩ := couple D hν hn a1 f2 inv top fX N0 hX k
    have eL : (Pc ν (Kg J ξ h) H (nv (av ξ)) m h c √(1 - exp (-2 * γ * h)) ^ k : Kernel _ _) ∘ₘ X = run J w ξ H m h γ X k := by
      rw [run_law hN, ← hc, law_eq hν]
    rw [eL] at hC
    rw [er, eK] at b
    refine ⟨⟨C, hC, b⟩, fun u => ?_⟩
    have mu : Measurable fun o : E × E => ⟪u, o.1 - m⟫ := (by fun_prop : Continuous fun o : E × E => ⟪u, o.1 - m⟫).measurable
    have L : ∀ Y, Fin2 m Y → MemLp (fun o : E × E => ⟪u, o.1 - m⟫) 2 Y := fun Y hY => by rw [lx]; exact hY.2 (u, 0)
    refine rms_le hC mu (L _ f2) (L _ (run_f2 X fX k)) ?_ ?_
    · have := D.U0 u; have : 0 ≤ (1 - r) ^ k := pow_nonneg (by linarith) k; positivity
    · have e : ∀ o : (E × E) × (E × E), ⟪u, o.1.1 - m⟫ - ⟪u, o.2.1 - m⟫ = ⟪u, o.1.1 - o.2.1⟫ := fun o => by
        rw [← inner_sub_right]; congr 1; abel
      simp only [e]; exact b u
  · -- a linear function
    have iu : 0 < ⟪u, I u⟫ := by
      have n0 : I u ≠ 0 := fun k0 => hu (by rw [← D.st.HJ u, k0, map_zero])
      have := D.st.posH _ n0; rwa [D.st.HJ] at this
    have ev : v = Γ (u, 0) := by
      rw [hv, mean u, ← pos]; simp only [inner_sub_right]
    have v1 : a' * ⟪u, I u⟫ ≤ v := by rw [ev, ← gs]; exact (b1 _).1
    have v0 : 0 < v := lt_of_lt_of_le (mul_pos a0.1 iu) v1
    have := ess_core D hν hn a1 f2 inv top (fun _ : Unit => u) (f := fun x => ⟪u, x⟫) (by fun_prop : Continuous fun x : E => ⟪u, x⟫).measurable
      (fun x y => by simp [inner_sub_right]) hv v0 k
    rw [er, eK, ← eP] at this
    refine this.trans ?_
    simp only [univ_unique, sum_singleton]
    have big : 1 ≤ 5 / 3 * (a / a') * (1.1 + 0.4 * Q) := by
      have : 1 ≤ a / a' := by rw [le_div_iff₀ a0.1]; linarith [a0.2]
      nlinarith
    have le : 5 / 3 * a * (1.1 + 0.4 * Q) * ⟪u, I u⟫ / v ≤ 5 / 3 * (a / a') * (1.1 + 0.4 * Q) := by
      rw [div_le_iff₀ v0]
      calc 5 / 3 * a * (1.1 + 0.4 * Q) * ⟪u, I u⟫ = 5 / 3 * (a / a') * (1.1 + 0.4 * Q) * (a' * ⟪u, I u⟫) := by
            have := a0.1.ne'; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left v1 (by linarith)
    have r0' : 0 < r := er ▸ r0
    have lg : max 0 (log (5 / 3 * a * (1.1 + 0.4 * Q) * ⟪u, I u⟫ / v)) ≤ log (5 / 3 * (a / a') * (1.1 + 0.4 * Q)) :=
      max_le (log_nonneg big) (by
        by_cases k0 : 0 < 5 / 3 * a * (1.1 + 0.4 * Q) * ⟪u, I u⟫ / v
        · exact log_le_log k0 le
        · have : 5 / 3 * a * (1.1 + 0.4 * Q) * ⟪u, I u⟫ / v = 0 := le_antisymm (not_lt.mp k0) (by positivity)
          rw [this, log_zero]; exact log_nonneg big)
    gcongr
  · -- a Lipschitz function
    have cf : Continuous f := (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by simpa [dist_eq_norm] using hf x y).continuous
    have := ess_core D hν hn a1 f2 inv top (fun i => stdOrthonormalBasis ℝ E i) (f := f) cf.measurable (fun x y => by
      have e : ∑ i, ⟪stdOrthonormalBasis ℝ E i, x - y⟫ ^ 2 = ‖x - y‖ ^ 2 := by
        rw [← (stdOrthonormalBasis ℝ E).sum_sq_norm_inner_right (x - y)]
        exact sum_congr rfl fun i _ => by rw [norm_eq_abs, sq_abs]
      rw [e, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hf x y) 2) hv v0 k
    rwa [er, eK, ← eP] at this

end RTS.GsrMain
